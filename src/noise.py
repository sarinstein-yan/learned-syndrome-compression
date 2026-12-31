"""Common odds scaling, fixed-cardinality sampling and matching control variate."""

from functools import lru_cache
from types import SimpleNamespace

import numpy as np
import pymatching
import stim
from scipy.special import betaincinv

from certificates import Certificates, certified_messages
from enumeration import blocks, unique_messages
from faults import channels, exclusions, library
from harness import FAST, decode, pack, prediction
from records import interval

LEVELS = (
    0.01,
    0.02,
    0.03,
    0.04,
    0.05,
    0.075,
    0.08,
    0.1,
    0.16,
    0.2,
    0.25,
    0.32,
    0.4,
    0.5,
    0.75,
    1.0,
    1.25,
    1.5,
)
COUNT = np.array([i.bit_count() for i in range(256)], "u1")


def calibrated(c, lam):
    out = stim.Circuit()
    for inst in c.circuit.flattened():
        prob = channels(inst)
        if prob:
            q = lam / (1 + lam * sum(prob.values()))
            out.append(inst.name, inst.targets_copy(), [p * q for p in inst.gate_args_copy()])
        else:
            out.append(inst)
    dem = out.detector_error_model(decompose_errors=True, approximate_disjoint_errors=True)
    return pymatching.Matching.from_detector_error_model(dem)


def probabilities(odds, lam, cap):
    # Last bin is the entire tail beyond cap. No subtraction near one.
    z = np.zeros(cap + 2)
    z[0] = 1.0
    for rate in odds:
        q = lam * rate / (1 + lam * rate)
        z[-1] += q * z[-2]
        z[1:-1] = (1 - q) * z[1:-1] + q * z[:-2]
        z[0] *= 1 - q
    assert np.isclose(z.sum(), 1)
    return z


def draw(a, k, n, rng):
    # iid Pauli draws conditioned on distinct sites give k! times product masses.
    if k == 0:
        return np.zeros((n, a.n // 8 + 1), "u1")
    ready = 0
    out = np.empty((n, a.n // 8 + 1), "u1")
    cdf = np.cumsum(a.a)
    while ready < n:
        ids = np.searchsorted(cdf, rng.random((min(max(32, n - ready), 4096), k)) * cdf[-1])
        ok = np.all(np.diff(np.sort(a.site[ids], axis=1), axis=1) > 0, axis=1)
        valid = ids[ok][: n - ready]
        out[ready : ready + len(valid)] = np.bitwise_xor.reduce(a.packed[a.sig[valid]], axis=1)
        ready += len(valid)
    return out


def direct(a, lam, n, rng):
    # Independent site Bernoulli draws and one conditional Pauli per active site.
    prob = lam * a.odds / (1 + lam * a.odds)
    cum = np.cumsum(a.a)
    offset = np.r_[0.0, cum[np.flatnonzero(np.diff(a.site))]]
    rows = []
    for j in range(0, n, 256):
        size = min(256, n - j)
        idx, sites = np.where(rng.random((size, len(prob))) < prob)
        alt = np.searchsorted(
            cum, offset[sites] + rng.random(len(sites)) * a.odds[sites], side="right"
        )
        assert np.array_equal(a.site[alt], sites)
        state = np.zeros((size, a.n // 8 + 1), "u1")
        np.bitwise_xor.at(state, idx, a.packed[a.sig[alt]])
        rows.append((state, np.bincount(idx, minlength=size)))
    return np.vstack([x for x, w in rows]), np.concatenate([w for x, w in rows])


def few_table(a, records):
    table = {int.from_bytes(row[:-1], "little"): int(row[-1]) for row in a.packed}
    support = [[] for _ in range(a.n)]
    maxw = max(s.bit_count() for s in table)
    for s in table:
        x = s
        while x:
            support[(x & -x).bit_length() - 1].append(s)
            x &= x - 1

    # Any repeated-location products reduce to a single allowed branch for these full Pauli channels.
    @lru_cache(maxsize=100000)
    def find(x, t):
        if x in table:
            return table[x]
        if t == 1 or x.bit_count() > maxw * t:
            return 2
        remaining = x
        candidates = None
        while remaining:
            options = support[(remaining & -remaining).bit_length() - 1]
            if candidates is None or len(options) < len(candidates):
                candidates = options
            remaining &= remaining - 1
        for s in candidates:
            if (x ^ s).bit_count() > maxw * (t - 1):
                continue
            v = find(x ^ s, t - 1)
            if v < 2:
                return v ^ table[s]
        return 2

    out = np.full(len(records), 2, "u1")
    for j in np.flatnonzero(COUNT[records].sum(1) <= maxw * a.t):
        out[j] = find(int.from_bytes(records[j], "little"), a.t)
    return out


def projected(c, a):
    a = SimpleNamespace(**vars(a))
    # Keep original detector indices. Replace all unmeasured detectors with zero.
    keep = np.zeros(a.n + 1, bool)
    keep[c.measured] = True
    keep[-1] = True
    b = a.bits.copy()
    b[:, ~keep] = 0
    values, inv = np.unique(pack(b), axis=0, return_inverse=True)
    n = len(values)
    a.sig = inv.ravel()[a.sig]
    assert np.all(a.unit % 100 == 0)
    a.unit = a.unit // 100
    a.weight = np.bincount(a.sig, a.unit, minlength=n).astype("i8")
    a.count = np.bincount(a.sig, minlength=n)
    v = np.stack((np.ones(len(a.site), "i8"), a.unit))
    freq = np.stack((a.count, a.weight))
    assert int(freq.max()) ** 3 < 2**63
    l, r = exclusions(a)
    cross = np.zeros((2, n, n), "i8")
    for q in range(2):
        np.add.at(cross[q], (a.sig[l], a.sig[r]), v[q, l] * v[q, r])
    end = np.cumsum(np.bincount(a.site))
    start = np.r_[0, end[:-1]]
    return SimpleNamespace(
        a=a, n=n, freq=freq, cross=cross, alt=v, begin=start, end=end, packed=values
    )


def correction(d, i):
    # At fixed smallest signature i, restore twice the mass of each all-one-site ordered product.
    sig = d.a.sig
    jj = []
    kk = []
    mass = []
    for q in np.flatnonzero(sig == i):
        site = d.a.site[q]
        choices = np.arange(d.begin[site], d.end[site])
        choices = choices[sig[choices] >= i]
        l = np.repeat(choices, len(choices))
        r = np.tile(choices, len(choices))
        sel = sig[l] <= sig[r]
        l, r = l[sel], r[sel]
        jj.extend(sig[l])
        kk.extend(sig[r])
        mass.append(2 * d.alt[:, q, None] * d.alt[:, l] * d.alt[:, r])
    return (
        np.array(jj, dtype="i8"),
        np.array(kk, dtype="i8"),
        np.hstack(mass) if mass else np.empty((2, 0), "i8"),
    )


def strips(d, i):
    n = d.n
    jj, kk, values = correction(d, i)
    for first in range(i, n, 64):
        rows = np.arange(first, min(first + 64, n))
        start = np.cumsum(n - rows) - (n - rows)
        j = np.repeat(rows, n - rows)
        k = np.arange(len(j)) - np.repeat(start, n - rows) + j
        freq = d.freq
        M = freq[:, i, None] * freq[:, j] * freq[:, k]
        M -= d.cross[:, i, j] * freq[:, k]
        M -= d.cross[:, i, k] * freq[:, j]
        M -= d.cross[:, j, k] * freq[:, i, None]
        use = (jj >= first) & (jj < first + 64)
        if np.any(use):
            idx = start[jj[use] - first] + kk[use] - jj[use]
            assert np.array_equal(j[idx], jj[use]) and np.array_equal(k[idx], kk[use])
            np.add.at(M.T, idx, values[:, use].T)
        div = np.where((j == i) & (j == k), 6, np.where((j == i) | (j == k), 2, 1))
        assert not np.any(M % div) and np.all(M >= 0)
        M //= div
        valid = M[0] > 0
        assert np.array_equal(valid, M[1] > 0)
        yield j[valid], k[valid], M[:, valid]


def control(c, a, matchers):
    """Exact F3 of matching after zeroing all non-measured inputs."""
    d = projected(c, a)
    total = 0
    errors = np.zeros(len(matchers), "i8")
    for i in range(d.n):
        for j, k, weights in strips(d, i):
            if not len(j):
                continue
            x = d.packed[i] ^ d.packed[j] ^ d.packed[k]
            total += int(weights[1].sum())
            for l, m in enumerate(matchers):
                bad = decode(m, x[:, :-1]) != x[:, -1]
                errors[l] += weights[1, bad].sum()
    # Third elementary symmetric polynomial in the integer site rates.
    sums = [1, 0, 0, 0]
    for unit in np.bincount(a.site, d.a.unit):
        for k in range(3, 0, -1):
            sums[k] += sums[k - 1] * int(unit)
    assert sums[3] == total
    return errors / total


def exact(h, a, k, matchers, cert):
    m0 = h.case.matcher()
    total = 0
    errors = np.zeros((len(matchers), 4), "i8")
    networks = k < 2 or h.name != FAST
    for x, _, mass, _ in blocks(a, k):
        s, o = x[:, :-1], x[:, -1]
        total += int(mass.sum())
        remaining, frame, _, _ = cert.apply(s)
        assert not remaining.any() and np.array_equal(frame, o)
        errors[:, 3] += mass[frame != o].sum()
        if networks:
            released = prediction(m0, unique_messages(h, s))
            errors[:, 1] += mass[released != o].sum()
            held = unique_messages(h, s, 2)
        for l, m in enumerate(matchers):
            errors[l, 0] += mass[decode(m, s) != o].sum()
            if networks:
                errors[l, 2] += mass[prediction(m, held) != o].sum()
    return errors / total


def trials(h, a, k, n, rng, matchers, cert):
    c = h.case
    m0 = c.matcher()
    mask = pack(np.isin(np.arange(c.n), c.measured))
    errors = np.zeros((len(matchers), 4), "i8")
    proxy = np.zeros(len(matchers), "i8")
    discord = np.zeros_like(proxy)
    for start in range(0, n, 8192):
        x = draw(a, k, min(n - start, 8192), rng)
        s, o = x[:, :-1], x[:, -1]
        released = prediction(m0, unique_messages(h, s))
        held = unique_messages(h, s, 2)
        rem, f, _, _ = cert.apply(s)
        verified = certified_messages(h, rem, f)
        if k == 2:
            assert not rem.any() and np.array_equal(f, o)
        errors[:, 1] += (released != o).sum()
        for l, m in enumerate(matchers):
            raw = decode(m, s)
            errors[l, 0] += (raw != o).sum()
            errors[l, 2] += (prediction(m, held) != o).sum()
            errors[l, 3] += (prediction(m, verified) != o).sum()
            if k == 3:
                z = decode(m, s & mask)
                proxy[l] += (z != o).sum()
                discord[l] += (z != raw).sum()
    return errors, proxy, discord


def curve(h, seed):
    c = h.case
    a = library(c.circuit)
    cert = Certificates(c)
    rng = np.random.default_rng(seed)
    matchers = [calibrated(c, l) for l in LEVELS]
    weights = np.stack([probabilities(a.odds, l, 27) for l in LEVELS])
    mu = np.array([(l * a.odds / (1 + l * a.odds)).sum() for l in LEVELS])
    rates = np.zeros((len(LEVELS), 4, 28))
    variance = np.zeros_like(rates)
    for k in range(3):
        rates[:, :, k] = exact(h, a, k, matchers, cert)
    for k in range(2 if h.name == FAST else 3, 28):
        n = 1048576 if k <= 5 else 131072
        err, proxy, discord = trials(h, a, k, n, rng, matchers, cert)
        cols = slice(1, 3) if k == 2 else slice(None)
        r = err[:, cols] / n
        rates[:, cols, k] = r
        variance[:, cols, k] = r * (1 - r) / (n - 1)
        if k == 3:
            delta = (err[:, 0] - proxy) / n
            rates[:, 0, k] = control(c, a, matchers) + delta
            variance[:, 0, k] = 0
            guard = weights[:, 3] * (np.abs(delta) + betaincinv(discord + 1, n - discord, 0.99))
    assert np.all((rates >= 0) & (rates <= 1))
    results = []
    for i, l in enumerate(LEVELS):
        wt = weights[i, :-1]
        tail = weights[i, -1]
        for j, label in enumerate(("matching", "released", "margin", "certificate")):
            pf = wt @ rates[i, j]
            half = (2.053748910631823 if j == 0 else 1.959963984540054) * np.sqrt(
                wt**2 @ variance[i, j]
            )
            if j == 0:
                half += guard[i]
            results.append(
                {
                    "p": l * 0.001,
                    "method": label,
                    "error": pf,
                    "lo": max(0.0, pf - half),
                    "hi": min(1.0, pf + half + tail),
                    "tail": tail,
                    "resolved": bool(
                        half + tail < 0.15 * pf and tail < 0.001 * pf and rates[i, j, 1:4].any()
                    ),
                    "slope": wt @ (rates[i, j] * np.arange(28)) / pf - mu[i] if pf else None,
                    "conditional": rates[i, j].tolist(),
                }
            )
    return results


def volume(c, p, n, seed):
    a = library(c.circuit)
    a.t = 2
    x, k = direct(a, p / 0.010005, n, np.random.default_rng(seed))
    s, o = x[:, :-1], x[:, -1]
    r, f, _, _ = Certificates(c).apply(s)
    table = few_table(a, s)
    assert not r[k <= 2].any() and np.array_equal(f[k <= 2], o[k <= 2])
    assert np.array_equal(o[k <= 2], table[k <= 2])
    return {
        label: {"settled": int(z.sum()), "shots": n, "ci": interval(int(z.sum()), n)}
        for label, z in [("table", table < 2), ("certificate", ~r.any(axis=1))]
    }


def high_noise(h, p, n, seed):
    c = h.case
    a = library(c.circuit)
    lam = p / 0.010005
    x, _ = direct(a, lam, n, np.random.default_rng(seed))
    s, o = x[:, :-1], x[:, -1]
    m = calibrated(c, lam)
    original = c.matcher()
    base = prediction(original, h.messages(s)) != o
    rem, f, _, _ = Certificates(c).apply(s)
    verified = prediction(m, certified_messages(h, rem, f)) != o
    result = {
        method: {"errors": int(z.sum()), "ci": interval(int(z.sum()), n)}
        for method, z in [
            ("released", base),
            ("matching", decode(m, s) != o),
            ("certificate", verified),
        ]
    }
    # Combine exact low-order mass with the sampled total failure rate.
    prob = probabilities(a.odds, lam, 2)
    low = 0.0
    for k in range(3):
        total = bad = 0
        for z, _, mass, _ in blocks(a, k):
            wrong = prediction(original, unique_messages(h, z[:, :-1])) != z[:, -1]
            total += int(mass.sum())
            bad += int(mass[wrong].sum())
        low += prob[k] * bad / total
    result.update(
        shots=n,
        low_mass=low,
        low_fraction=low / base.mean() if base.any() else None,
    )
    return result
