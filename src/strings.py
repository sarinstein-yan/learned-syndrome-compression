"""Straight strings, measured gap response and the restricted collision search."""

import itertools
import re
from collections import defaultdict
from functools import lru_cache
from math import prod

import numpy as np
import stim

from harness import Harness, case, indices, native_name, pack, prediction, unpack


def layers(c):
    targets = list(range(c.d**2))
    pauli = "Z" if c.basis == "X" else "X"
    flat = c.circuit.flattened()
    support = [
        i
        for i, g in enumerate(flat)
        if g.name in (pauli + "_ERROR", "PAULI_CHANNEL_1")
        and [t.value for t in g.targets_copy()] == targets
    ]
    assert len(support) >= c.d
    return flat, pauli, support


def inject(c, u, qubits):
    flat, p, support = layers(c)
    assert u in support and len(set(qubits)) == len(qubits)
    trial = flat[:u].without_noise()
    trial.append(p + "_ERROR", qubits, 1.0)
    trial += flat[u + 1 :].without_noise()
    s, y = trial.compile_detector_sampler(seed=2).sample(shots=8, separate_observables=True)
    assert (s == s[0]).all() and (y == y[0]).all()
    return np.r_[s[0], y[0]].astype("u1")


def times(d):
    return [0, 1, d // 2, d - 2, d - 1]


def native_lines(c, full=False):
    """Assert each qubit's exact DEM signature and path orientation, incl. label."""
    flat, p, support = layers(c)
    d = c.d
    assert len(support) == d + 1
    chosen = list(range(d)) if full else times(d)
    layers0 = [support[i] for i in chosen + [d]]
    reduced = stim.Circuit()
    lut = {}
    last = 0
    for j, u in enumerate(layers0):
        g = flat[u]
        assert g.gate_args_copy()[0 if p == "X" or g.name != "PAULI_CHANNEL_1" else 2] > 0
        reduced += flat[last:u].without_noise()
        lut[len(reduced)] = j
        reduced.append(p + "_ERROR", list(range(d * d)), 0.001)
        last = u + 1
    reduced += flat[last:].without_noise()
    signatures = {}
    for err in reduced.explain_detector_error_model_errors():
        ends = frozenset(
            v.dem_target.val if v.dem_target.is_relative_detector_id() else c.n
            for v in err.dem_error_terms
        )
        for loc in err.circuit_error_locations:
            j = lut[loc.stack_frames[-1].instruction_offset]
            q = loc.flipped_pauli_product[0].gate_target.value
            signatures[j, q] = ends
    assert len(signatures) == len(layers0) * d * d
    qs = np.arange(d * d).reshape(d, d)
    if c.basis == "X":
        qs = qs.T
    det = np.empty((len(chosen), d, d - 1), np.int32)
    measured = c.measured.reshape(d + 1, -1)
    for j, t in enumerate(chosen):
        for r, line in enumerate(qs):
            cur = {c.n}
            for k, q in enumerate(line):
                cur = cur ^ signatures[j, q]
                if k < d - 1:
                    (z,) = cur
                    det[j, r, k] = z
                else:
                    assert not cur
            assert len(set(det[j, r])) == d - 1
        assert set(det[j].flat) == set(measured[t])
    assert all(signatures[len(chosen) - 1, q] == signatures[len(chosen), q] for q in range(d * d))
    return {"qs": qs, "det": det, "inst": np.array(layers0[:-1]), "pauli": p}


def bits(mask):
    while mask:
        m = mask & -mask
        yield m.bit_length() - 1
        mask ^= m


def ends(d, mask):
    return tuple(bits((mask ^ (mask >> 1)) & ((1 << (d - 1)) - 1)))


def strip(start, n):
    return ((1 << n) - 1) << start


def patterns(d):
    for g, L in itertools.product(range(1, 6), range(1, 9)):
        for start in range(d - 2 * L - g + 1):
            loc = start + L
            gap = strip(loc, g)
            yield "inner", g, L, start, strip(start, 2 * L + g) ^ gap, gap
        if g + L <= d:
            for start in (0, d - g):
                gap = strip(start, g)
                yield "boundary", g, L, start, strip(g if start == 0 else start - L, L), gap


def expand(det, masks):
    """Return sorted unique active detector tuples and back references [pattern,time,line]."""
    _, lines, width = det.shape
    d = width + 1
    keys = {}
    idx = np.empty((len(masks), len(det), lines), np.int32)
    for i, mask in enumerate(masks):
        rows = det[:, :, ends(d, mask)]
        if not rows.size:
            idx[i].fill(keys.setdefault((), len(keys)))
            continue
        rows = np.sort(rows, axis=-1).reshape(len(det) * lines, -1).tolist()
        idx[i].flat[:] = [keys.setdefault(tuple(y), len(keys)) for y in rows]
    return list(keys), idx


def dense(keys, n):
    s = np.zeros((len(keys), n), "u1")
    for j, key in enumerate(keys):
        s[j, list(key)] = 1
    return s


def nu(d, m, l):
    return next(w for w in range(d + 1) if w + m * (w // (l + 1)) > d // 2)


GRID = [(0, 0)] + list(itertools.product(range(1, 6), range(1, 9)))
CLASSES = {"early": [0, 1], "bulk": [2], "late": [3, 4]}


def rule(d, events, m, l):
    """Unique path certificate in the budget, if either path solution fits."""
    clusters = []
    for v in events:
        if not clusters or v - clusters[-1][-1] > l:
            clusters.append([])
        clusters[-1].append(v)
    keep = []
    frame = 0
    for a in clusters:
        # Solution with edge 0 absent. Toggle all edges after each event.
        x = 0
        for v in a:
            x ^= strip(v, d - v)
        w = x.bit_count()
        if w <= m:
            continue
        if d - w <= m:
            frame ^= 1
        else:
            keep += a
    return tuple(keep), frame


@lru_cache(None)
def expected(d):
    rows = []
    for *_, mask, gap in patterns(d):
        s = tuple(x + 1 for x in ends(d, mask))
        target = (tuple(x + 1 for x in ends(d, mask ^ gap)), gap & 1)
        gap_ends = {x + 1 for x in ends(d, gap)}
        predictions = [rule(d, s, m, l) for m, l in GRID]
        rows.append(
            [(p == target, gap_ends.isdisjoint(p[0]) and p[1] == target[1]) for p in predictions]
        )
    return np.array(rows, dtype=bool)


def evaluate(h, keys):
    return np.vstack(
        [h.messages(pack(dense(keys[i : i + 1024], h.case.n))) for i in range(0, len(keys), 1024)]
    )


def gap_cells(h):
    d = h.case.d
    det = native_lines(h.case)["det"]
    cases = list(patterns(d))
    keys, idx = expand(det, [m for *_, m, _ in cases])
    msg = evaluate(h, keys)
    # Access only the required detector coordinates of the packed *full* residual.
    pop = np.unpackbits(np.arange(256, dtype="u1")[:, None], axis=1).sum(axis=1)
    size = pop[msg[:, :-1]].sum(axis=1)
    vanish = np.empty_like(idx, dtype=bool)
    ok = np.empty_like(vanish)
    strict = np.empty_like(vanish)
    cell = defaultdict(list)
    for k, (variant, g, L, start, m, gap) in enumerate(cases):
        refs = idx[k]

        def allbits(mask, value, refs=refs):
            ds = det[:, :, ends(d, mask)]
            return (((msg[refs[:, :, None], ds // 8] >> (ds % 8)) & 1) == value).all(axis=2)

        vanish[k] = allbits(gap, 0)
        ok[k] = vanish[k] & (msg[refs, -1] == (gap & 1))
        strict[k] = ok[k] & allbits(m ^ gap, 1) & (size[refs] == len(ends(d, m ^ gap)))
        cell[variant, g, L].append(k)
    assert np.all(strict <= ok) and np.all(ok <= vanish)
    pred = expected(d)

    for tc, js in CLASSES.items():
        for (kind, g, L), p in cell.items():
            n = len(js) * len(p) * d
            y = np.stack([strict[p][:, js], ok[p][:, js]], axis=2).mean(axis=1)
            err = np.where(pred[p, :, :, None], 1 - y[:, None, :, :], y[:, None, :, :]).mean(
                axis=(0, 3)
            )
            yield (
                {
                    "d": d,
                    "basis": h.case.basis,
                    "time": tc,
                    "variant": kind,
                    "g": g,
                    "L": L,
                    "placements": n,
                    "commits": int(strict[p][:, js].sum()),
                },
                err,
            )


def fit(model, device, batch):
    rows = []
    errors = []
    for d, b in itertools.product((13, 21), "XZ"):
        h = Harness(model, case(native_name(model), d, b), device, batch)
        for row, err in gap_cells(h):
            rows.append(row)
            errors.append(err)
    out = {"cells": rows, "model": model}
    for cap in (3, 5):
        ix = [i for i, row in enumerate(rows) if row["g"] <= cap]
        loss = np.mean(np.asarray(errors)[ix], axis=0)
        out[f"gaps_to_{cap}"] = {
            "placements": sum(rows[i]["placements"] for i in ix),
            "grid": [
                {"m": m, "ell": ell, "strict": a, "relaxed": b}
                for (m, ell), (a, b) in zip(GRID, loss)
            ],
        }
    return out


def motif_map(b, calibration):
    rates = defaultdict(lambda: [0, 0])
    for r in calibration["cells"]:
        if r["d"] == 13 and r["basis"] == b:
            v = rates[r["variant"], r["g"], r["L"]]
            v[0] += r["commits"]
            v[1] += r["placements"]
    return {key: (v + 1) / (n + 2) for key, (v, n) in rates.items()}


def mirror(d, m):
    return int(f"{m:0{d}b}"[::-1], 2)


def gaps_of(d, mask):
    word = f"{mask:0{d}b}"[::-1].rstrip("0")
    return [len(s) for s in re.findall("0+", word)]


@lru_cache(None)
def candidates(d):
    # All gap counts in a central or one-off arm. Score by the distance to
    # the nearest *other* event around each gap (a virtual endpoint is absent).
    n = d // 2 + 1
    result = []
    for span in range(n - 2, n + 2):
        for m in range(1 << (span - 1), 1 << span):
            w = m.bit_count()
            if not 1 <= w < n:
                continue
            word = f"{m:0{span}b}"[::-1]
            if "0000" in word:
                continue
            gaps = []
            for chunk in re.finditer("0+", word):
                a, b = chunk.span()
                g = b - a
                stop = word.find("0", b)
                L = (span if stop < 0 else stop) - b
                prev = word.rfind("0", 0, a)
                if prev != -1:
                    L = min(L, a - prev - 1)
                kind = "boundary" if a == 0 else "inner"
                limit = 8 if a == 0 else (13 - g) // 2
                gaps.append((kind, g, min(limit, L)))
            if gaps:
                result.append((span, w, m, tuple(gaps)))
    return result


def arm_set(d, b, calibration):
    n = d // 2 + 1
    masks = {strip(0, k) for k in range(n + 1)}
    # Scan one or two isolated omissions through distance 13.
    if d <= 13:
        for length in range(1, n + 2):
            for count in (1, 2):
                for js in itertools.combinations(range(length - 1), count):
                    if count == 2 and js[1] - js[0] == 1:
                        continue
                    m = strip(0, length) ^ sum(1 << j for j in js)
                    if m.bit_count() <= n:
                        masks.add(m)
    for span in (n - 1, n):
        for g in (1, 2, 3):
            for start in range(span - g):
                masks.add(strip(0, span) ^ strip(start, g))
    # Gap construction for every m,ell under comparison, including short links
    # as probes only. Include both orders of unequal gap widths.
    for budget, ell in itertools.product(range(1, 4), repeat=2):
        u = nu(d, budget, ell)
        for span in (n - 1, n):
            if span <= u:
                continue
            save = span - u
            k = (save + budget - 1) // budget
            gs = [budget] * (k - 1) + [save - budget * (k - 1)]
            for gaps in [gs, gs[::-1]]:
                pos = u - k * (ell + 1)
                assert pos >= 0
                mask = strip(0, span)
                for g in gaps:
                    mask ^= strip(pos, g)
                    pos += g + ell + 1
                assert pos == span and mask.bit_count() == u
                masks.add(mask)
    # Keep the highest-scoring multigap arms by weight and span. No cut on gap count.
    pool = defaultdict(list)
    rates = motif_map(b, calibration)
    for span, w, m, gaps in candidates(d):
        if len(gaps) < 2:
            continue
        score = prod(rates[g] for g in gaps)
        pool[span, w].append((-score, m))
    for (span, w), rows in pool.items():
        top = 3 if span in (n - 1, n) else 1
        masks.update(m for _, m in sorted(rows)[:top])
    return masks


def collapse(masks, idx, det):
    # The same detector list may occur on adjacent paths, or on complementary arms.
    # Catalog least weight per (s,o), retaining both labels when appropriate.
    seen = set()
    candidates = []
    keys = []
    for a, mask in enumerate(masks):
        for j, r in itertools.product(range(len(det)), range(det.shape[1])):
            x = int(idx[a, j, r])
            key = (x, mask & 1)
            if key in seen:
                continue
            seen.add(key)
            candidates.append((mask, j, r))
            keys.append(x)
    return candidates, np.array(keys)


def masks_for(d, b, model, calibration):
    assert calibration["model"] == model
    a = arm_set(d, b, calibration)
    masks = a | {mirror(d, m) for m in a}

    def eligible(m):
        return (
            m.bit_count() <= d // 2 + 1
            and min(max(gaps_of(d, u), default=0) for u in (m, mirror(d, m))) <= 3
        )

    wide = (d, b, model) == (7, "X", "HTNet-T0-best")
    if wide:
        masks.update(m for m in range(1 << d) if m.bit_count() <= 3 and eligible(m))
    if d in (13, 21):
        masks.update(m for *_, m, _ in patterns(d) if eligible(m))
    assert all(eligible(m) for m in masks)
    return sorted(masks, key=lambda m: (m.bit_count(), m)), wide


def replay(h, t, record, key):
    mask, j, line = record
    qs = t["qs"][line, list(bits(mask))].tolist()
    z = inject(h.case, int(t["inst"][j]), qs) if qs else np.zeros(h.case.n + 1, "u1")
    assert tuple(np.flatnonzero(z[:-1])) == key and z[-1] == (mask & 1)
    msg = h.messages(pack(z[None, :-1]))[0]
    return msg, {
        "qubits": qs,
        "instruction": int(t["inst"][j]),
        "pauli": t["pauli"],
        "events": list(key),
        "o": int(z[-1]),
        "r": indices(unpack(msg[:-1], h.case.n)),
        "f": int(msg[-1]),
    }


def search(h, calibration):
    c = h.case
    d = c.d
    masks, wide = masks_for(d, c.basis, h.name, calibration)
    t = native_lines(c, wide)
    keys, idx = expand(t["det"], masks)
    records, ix = collapse(masks, idx, t["det"])
    msg = evaluate(h, keys)[ix]
    y = np.array([m & 1 for m, _, _ in records], "u1")
    target = y ^ msg[:, -1]
    failures = prediction(c.matcher(), msg) != y
    result = {"histories": len(records), "full": d // 2 + 1, "law": nu(d, 2, 3)}
    for interface, data, labels in [
        ("rf", msg, y),
        ("r", msg[:, :-1], target),
        ("pipeline", None, None),
    ]:
        seen = defaultdict(list)
        for j, (mask, _, _) in enumerate(records):
            if interface == "pipeline":
                pairs = [(j,)] if failures[j] else []
            else:
                key = data[j].tobytes()
                label = int(labels[j])
                pairs = [(i, j) for i in seen[key, 1 - label]]
                seen[key, label].append(j)
            for pair in pairs:
                check = [replay(h, t, records[i], keys[ix[i]]) for i in pair]
                if all(np.array_equal(msg[i], z) for i, (z, _) in zip(pair, check)):
                    result[interface] = {
                        "upper": mask.bit_count(),
                        "witness": [row for _, row in check],
                    }
                    break
            if interface in result:
                break
        else:
            raise ValueError("No verified witness in the selected family")
    return result


def forced(h):
    """One omitted edge beyond an isolated center, at the first loss distance."""
    c = h.case
    d = c.d
    t = native_lines(c)
    mid = d // 2
    masks = [strip(0, mid), strip(mid, mid)]
    keys, idx = expand(t["det"], masks)
    for j, r in itertools.product((2, 0, 1, 3, 4), sorted(range(d), key=lambda a: abs(a - mid))):
        pair = [replay(h, t, (m, j, r), keys[idx[i, j, r]]) for i, m in enumerate(masks)]
        if np.array_equal(pair[0][0], pair[1][0]):
            return [row for _, row in pair]
    raise ValueError("No common full message")
