"""Exact signature census with distinct physical locations and integer masses."""

from collections import Counter

import numpy as np

from faults import DEN, exclusions, force, library
from harness import decode, pack, prediction, unpack
from witnesses import REPLAY_PAIRS, WITNESSES


def inventory(a):
    n = len(a.site)
    group = np.bincount(a.site)
    return {"singles": n, "pairs": (n * n - int(group @ group)) // 2}


def frequencies(a):
    return (
        np.bincount(a.sig, minlength=len(a.bits)),
        np.bincount(a.sig, a.unit, minlength=len(a.bits)).astype("i8"),
    )


def blocks(a, k, chunk=65536):
    """Yield packed (s,o), multiplicities, integer mass and signature indices."""
    if k == 0:
        yield a.packed[:1], np.ones(1, "i8"), np.ones(1, "i8"), np.empty((1, 0), int)
        return
    freq, wt = frequencies(a)
    if k == 1:
        keep = np.flatnonzero(freq)
        yield a.packed[keep], freq[keep], wt[keep], keep[:, None]
        return
    assert k == 2
    n = len(freq)
    l, r = exclusions(a)
    # Subtract all ordered products within a channel. Divide diagonal cells by two.
    i, j = a.sig[l], a.sig[r]
    take = i <= j
    order = np.argsort(i[take])
    i, j, p = (v[take][order] for v in (i, j, a.unit[l] * a.unit[r]))
    total = 0
    step = max(1, chunk // n)
    for start in range(0, n, step):
        rows = np.arange(start, min(n, start + step))
        offsets = np.cumsum(n - rows) - (n - rows)
        left = np.repeat(rows, n - rows)
        right = left + np.arange(len(left)) - np.repeat(offsets, n - rows)
        count = freq[left] * freq[right]
        mass = wt[left] * wt[right]
        sl = slice(*np.searchsorted(i, [start, start + len(rows)]))
        idx = offsets[i[sl] - start] + j[sl] - i[sl]
        np.subtract.at(count, idx, 1)
        np.subtract.at(mass, idx, p[sl])
        for v in (count, mass):
            assert not np.any(v[offsets] % 2) and np.all(v >= 0)
            v[offsets] //= 2
        valid = count > 0
        assert np.array_equal(valid, mass > 0)
        total += int(count.sum())
        left, right = left[valid], right[valid]
        yield a.packed[left] ^ a.packed[right], count[valid], mass[valid], np.c_[left, right]
    assert total == inventory(a)["pairs"]


def physical(a, sigs):
    if len(sigs) < 2:
        return [int(np.flatnonzero(a.sig == s)[0]) for s in sigs]
    return next(
        [int(i), int(j)]
        for i in np.flatnonzero(a.sig == sigs[0])
        for j in np.flatnonzero(a.sig == sigs[1])
        if a.site[i] != a.site[j]
    )


def unique_messages(h, x, margin=0):
    rows, inv = np.unique(x, axis=0, return_inverse=True)
    return h.messages(rows, margin)[inv.ravel()]


def collision(msg, y, w, mass):
    """Least cost and mass on each side, then the minority contribution."""
    _, group = np.unique(msg, axis=0, return_inverse=True)
    group = group.ravel()
    idx = 2 * group + y
    cost = np.full(2 * (int(group.max()) + 1), 255, "u1")
    np.minimum.at(cost, idx, w)
    best = cost.reshape(-1, 2).max(1)
    nu = int(best.min())
    if nu == 255:
        return None
    first = w == cost[idx]
    units = np.zeros(len(cost), "i8")
    np.add.at(units, idx[first], mass[first])
    sides = units.reshape(-1, 2)
    # A lower power always dominates the other side as the noise vanishes.
    relevant = best == nu
    terms = np.where(cost.reshape(-1, 2)[relevant] == nu, sides[relevant], np.iinfo("i8").max)
    g = best.argmin()
    ids = [int(np.flatnonzero(first & (idx == 2 * g + j))[0]) for j in (0, 1)]
    return nu, int(terms.min(1).sum()), ids


def verify(h, a, histories, kind="rf"):
    c = h.case
    rows = [force(c, a, v) for v in histories]
    x = pack(np.stack(rows))
    msg = h.messages(x[:, :-1])
    y = x[:, -1]
    if kind == "rf":
        assert np.array_equal(msg[0], msg[1]) and y[0] != y[1]
    elif kind == "r":
        assert np.array_equal(msg[0, :-1], msg[1, :-1]) and len(set(y ^ msg[:, -1])) == 2
    else:
        assert prediction(c.matcher(), msg)[0] != y[0]
    return [
        {
            "faults": [
                {
                    "tick": a.loc[a.site[i]][2],
                    "pauli": str(a.pauli[i]),
                    "qubits": a.loc[a.site[i]][4],
                }
                for i in ids
            ],
            "events": np.flatnonzero(row[:-1]).tolist(),
            "o": int(row[-1]),
            "r": np.flatnonzero(unpack(z[:-1], c.n)).tolist(),
            "f": int(z[-1]),
        }
        for ids, row, z in zip(histories, rows, msg)
    ]


def example(h, name, a=None):
    c = h.case
    ids = WITNESSES[c.name == "willow", c.d, c.basis, name]
    return verify(h, a or library(c.circuit), ids)


def failures(h, chunk=65536):
    """Count failing pairs of distinct single-fault records, for the pipeline and matching alone.
    An entry repeated in the error model counts once per repetition in the second number.
    """
    c = h.case
    a = library(c.circuit)
    m = c.matcher()
    entries = Counter(
        tuple(sorted(v.val if v.is_relative_detector_id() else c.n for v in e.targets_copy()))
        for e in c.circuit.detector_error_model(approximate_disjoint_errors=True).flattened()
        if e.type == "error"
    )
    # The first signature is the blank record.
    repeats = np.array([entries[tuple(np.flatnonzero(row))] for row in a.bits[1:]])
    assert repeats.all() and repeats.sum() == entries.total()
    left, right = np.triu_indices(len(repeats), 1)
    out = {k: [0, 0] for k in ("pipeline", "matching")}
    for start in range(0, len(left), chunk):
        i, j = left[start : start + chunk], right[start : start + chunk]
        x = a.packed[i + 1] ^ a.packed[j + 1]
        s, o = x[:, :-1], x[:, -1]
        for k, guess in (("pipeline", prediction(m, h.messages(s))), ("matching", decode(m, s))):
            bad = guess != o
            out[k][0] += int(bad.sum())
            out[k][1] += int((repeats[i] * repeats[j])[bad].sum())
    return {"pairs": len(left), "entries": int(repeats.sum()), **out}


def geometry(c, a):
    """Coordinates and single-fault events for the projected two-history diagram."""
    history = []
    for pair in WITNESSES[True, 7, "Z", "QAdapt"]:
        for j in pair:
            qs = a.loc[a.site[j]][4]
            (q,) = [u for u, p in zip(qs, a.pauli[j], strict=True) if p != "I"]
            row = a.bits[a.sig[j]]
            history.append((q, int(a.site[j]), np.flatnonzero(row[:-1]).tolist(), int(row[-1])))
    coords = c.circuit.get_final_qubit_coordinates()
    detectors = {k: v[:3] for k, v in c.circuit.get_detector_coordinates().items() if v[2] >= 7}
    return coords, detectors, history


def ends(h, a):
    c = h.case
    x = a.packed
    count, wt = frequencies(a)
    hit = a.bits[:, c.perm[-(c.d * c.d - 1) // 2 :]].any(axis=1)
    out = {}
    no_fault = np.prod(1 / (1 + a.odds))
    for b in (0, c.d // 2):
        bad = prediction(c.matcher(), h.messages(x[:, :-1], b)) != x[:, -1]
        out[b] = {
            "failing": int(count[bad].sum()),
            "final": int(count[bad & hit].sum()),
            "leading_mass": int(wt[bad].sum()) / DEN,
            "nominal_single_probability": no_fault * int(wt[bad].sum()) / DEN,
            "final_mass": int(wt[bad & hit].sum()) / DEN,
        }
    return out


def census(h, name, through):
    c = h.case
    a = library(c.circuit)
    m = c.matcher()
    upper = c.d // 2 + 1
    out = dict(**inventory(a), through=through)
    if c.name == "willow":
        out["logical_path"] = hidden_path(c, a)
    else:
        assert not a.bits[:, c.perm[-(c.d * c.d - 1) // 2 :]].any()
    if c.name == "willow" and c.d == 5:
        out["margin"] = ends(h, a)
    if c.name == "willow" and c.d in (5, 7):
        out["pair_example"] = example(h, name, a)
        if (c.d, c.basis, name) == (7, "Z", "QAdapt"):
            out["geometry"] = geometry(c, a)
        upper = 2
    rows = []
    failures = []
    for k in range(through + 1):
        total = 0
        for x, count, mass, sigs in blocks(a, k):
            msg = unique_messages(h, x[:, :-1])
            y = x[:, -1]
            err = prediction(m, msg) != y
            total += int(count[err].sum())
            rows.append(
                (msg, y, np.full(len(x), k, "u1"), mass, np.pad(sigs, ((0, 0), (0, 2 - k))), err)
            )
        failures.append(total)
    out["pipeline_failures"] = failures
    msg, y, w, mass, sigs, wrong = (np.concatenate(v) for v in zip(*rows))
    for kind, residual, target in [
        ("rf", msg, y),
        ("r", msg[:, :-1], y ^ msg[:, -1]),
        ("pipeline", None, None),
    ]:
        if kind == "pipeline":
            result = None
            if wrong.any():
                j = int(np.flatnonzero(wrong)[0])
                result = int(w[j]), int(mass[wrong & (w == w[j])].sum()), [j]
        else:
            result = collision(residual, target, w, mass)
        if result is None:
            assert through < upper
            out[kind] = {"lower": through + 1, "upper": upper}
        else:
            nu, units, ids = result
            assert nu <= upper
            histories = [physical(a, sigs[i, : w[i]]) for i in ids]
            out[kind] = {
                "lower": nu,
                "upper": nu,
                "coefficient": units / DEN**nu,
                "witness": verify(h, a, histories, kind),
            }
            upper = nu
    if (c.name, c.d, name) == ("T0", 7, "replay"):
        pair = REPLAY_PAIRS[c.basis]
        assert out["pipeline"]["lower"] == 2
        out["pipeline"].update(upper=2, witness=verify(h, a, [pair], "pipeline"))
    return out


def hidden_path(c, a):
    """A length-d open logical path whose sole final-layer vertex is at t+1."""
    hidden = set(c.perm[-(c.d**2 - 1) // 2 :])
    edges = {}
    for row in a.bits:
        ends = tuple(c.measured[row[c.measured] != 0])
        if not ends:
            continue
        assert len(ends) <= 2
        i, j = ends if len(ends) == 2 else (ends[0], None)
        for u, v in ((i, j), (j, i)):
            edges.setdefault(u, set()).add((v, int(row[-1])))
    state = {(None, 0): []}
    for step in range(1, c.d + 1):
        nxt = {}
        for (u, z), path in state.items():
            for v, b in edges[u]:
                if (step == c.d) != (v is None):
                    continue
                if (step == c.d // 2 + 1) != (v in hidden):
                    continue
                nxt[v, z ^ b] = path + [(v, b)]
        state = nxt
    path = state[None, 1]
    assert len({v for v, _ in path}) == c.d
    return [int(v) for v, _ in path[:-1]]
