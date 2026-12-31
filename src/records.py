"""Archived shots. The patch and basis stay part of the observation."""

import json
import math
from collections import Counter

import numpy as np
import stim
from scipy.optimize import brentq
from scipy.special import betaincinv, xlog1py, xlogy

from certificates import Certificates, certified_messages
from harness import WILLOW, Harness, case, decode, prediction, provider


def validate_grid(c):
    p, d, b, t = c.path, c.d, c.basis, c.T
    meta = json.loads((p / "metadata.json").read_text())
    ideal = stim.Circuit.from_file(p / "circuit_ideal.stim").flattened()
    maps = provider()._build_stab_maps(d, "XV")
    hx, hz = (maps[k + "_i32"].numpy() for k in ("Hx", "Hz"))
    coords = meta["data_qubit_coords"]
    qubits = {tuple(v): q for q, v in ideal.get_final_qubit_coordinates().items()}
    qid = np.zeros(d * d, dtype=int)
    for coord in coords:
        x, y = provider()._google_to_xv_coordinate(
            coord,
            min_difference=min(x - y for x, y in coords),
            min_sum=min(x + y for x, y in coords),
        )
        qid[(x - 1) // 2 * d + (y - 1) // 2] = qubits[tuple(coord)]
    assert len(set(qid)) == d * d
    n = c.n
    half = (d * d - 1) // 2
    inv = c.inv
    source = stim.Circuit()
    marks = {}
    bulk = 0
    final = 0
    qmap = {v: j for j, v in enumerate(qid)}
    for g in ideal:
        tagged = g.name in ("M", "MX", "MY", "Y") and {
            u.value for u in g.targets_copy() if u.is_qubit_target
        } == set(qid)
        if tagged and g.name != "Y":
            marks[len(source)] = (-1, "final")
            source.append("X_ERROR", list(qid), 0.001)
            final += 1
        source.append(g)
        if tagged and g.name == "Y":
            marks[len(source)] = (bulk, "bulk")
            source.append("DEPOLARIZE1", list(qid), 0.001)
            bulk += 1
    assert final == 1
    assert bulk == t - 1
    errors = {"final": 0, "bulk": 0}
    observed = set()
    for e in source.explain_detector_error_model_errors():
        s = tuple(
            sorted(
                int(inv[v.dem_target.val])
                for v in e.dem_error_terms
                if v.dem_target.is_relative_detector_id()
            )
        )
        o = any(v.dem_target.is_logical_observable_id() for v in e.dem_error_terms)
        for loc in e.circuit_error_locations:
            off = loc.stack_frames[-1].instruction_offset
            layer, kind = marks[off]
            target = loc.flipped_pauli_product[0].gate_target
            p = target.pauli_type
            j = qmap[target.value]
            row, col = divmod(j, d)
            observed.add((off, j, p))
            if kind == "final":
                expected = np.flatnonzero((hx if b == "X" else hz)[:, j]) + n - half
                truth = row == 0 if b == "X" else col == 0
            else:
                odd = (row + col) % 2
                px = p == "Y" or p == ("Z" if odd else "X")
                pz = p == "Y" or p == ("X" if odd else "Z")
                offset = half * (1 + 2 * layer)
                expected = []
                if pz:
                    expected.extend(np.flatnonzero(hx[:, j]) + offset)
                if px:
                    expected.extend(np.flatnonzero(hz[:, j]) + offset + half)
                truth = (b == "X" and pz and row == 0) or (b == "Z" and px and col == 0)
            errors[kind] += int(tuple(expected) != s or truth != o)
    assert len(observed) == d * d * (1 + 3 * bulk)
    assert not any(errors.values()), errors


def minority(msg, o):
    _, ids = np.unique(msg, axis=0, return_inverse=True)
    ids = ids.ravel()
    a = np.bincount(ids, o)
    return int(np.minimum(a, np.bincount(ids) - a).sum())


def limit(x, n, pooled, lower, alpha=0.05):
    if lower and x == 0:
        return 0.0
    if not lower and x == n:
        return 1.0
    if not pooled:
        return betaincinv(x, n - x + 1, alpha) if lower else betaincinv(x + 1, n - x, 1 - alpha)
    # Invert the multiplicative Chernoff bound exp(-n D(observed||mean)).
    u = x / n

    def fn(p):
        return n * (
            xlogy(u, u) - xlogy(u, p) + xlogy(1 - u, 1 - u) - xlog1py(1 - u, -p)
        ) + math.log(alpha)

    return brentq(fn, 0, u) if lower else brentq(fn, u, 1)


def interval(k, n):
    return limit(k, n, False, True, 0.025), limit(k, n, False, False, 0.025)


def report(a, t, pooled):
    n = a["shots"]
    result = {"counts": dict(a)}
    for name, v in a.items():
        if name.startswith("errors_"):
            out = name.removeprefix("errors_")

            def rate(p):
                # A confidence interval can extend beyond the physical half range.
                return (1 - (1 - 2 * p) ** (1 / t)) / 2 if p <= 0.5 else None

            result[out] = {"per_round": rate(v / n), "ci": [rate(x) for x in interval(v, n)]}
            if "fixed_" + out in a:
                fixed, added = a["fixed_" + out], a["added_" + out]
                delta = fixed - added
                assert a["errors_released"] - v == delta
                if n > 2 * v:
                    q = delta / (n - 2 * v)
                    # Paired normal approximation with the observed denominator held fixed.
                    se = math.sqrt(fixed + added - delta**2 / n) / (n - 2 * v)
                    result[out].update(q=q, q_ci=[q - 1.96 * se, q + 1.96 * se])
    for key in ("rf", "r"):
        if key not in a:
            continue
        # Two pooled full-message bounds and one Libra bound. In each of the 18
        # conditions compare both interfaces for all four networks.
        if pooled and key == "r":
            continue
        for lab, alpha in (
            [("pooled", 0.05 / 3)] if pooled else [("joint", 0.025), ("family", 0.05 / (18 * 9))]
        ):
            lo = limit(a[key], n, pooled, True, alpha)
            hi = limit(a["errors_libra"], n, pooled, False, alpha)
            result[key + "_" + lab] = {"lower": lo, "libra_upper": hi, "above": lo > hi}
    if a["events"]:
        result["explained"] = 1 - a["remaining"] / a["events"]
    result["settled"] = a["clear"] / n
    return result


def analyze(c, h, n):
    validate_grid(c)

    def read(name, width):
        data = np.fromfile(c.path / name, "u1", count=n * width)
        return data.reshape(n, width)

    x = read("detection_events.b8", c.n // 8)
    y = read("obs_flips_actual.b8", 1)[:, 0]
    libra = read(
        "decoding_results/libra_decoder_with_rl_optimized_prior/obs_flips_predicted.b8", 1
    )[:, 0]
    assert max(libra.max(), y.max()) <= 1
    m = c.matcher()
    t = c.d // 2
    remaining, f, before, after = Certificates(c).apply(x)
    a = Counter(shots=n, events=before, remaining=after, clear=int((~remaining.any(1)).sum()))
    msg = h.messages(x)
    base = prediction(m, msg) != y

    def score(name, z):
        bad = z != y
        a["errors_" + name] = int(bad.sum())
        if name in ("start", "middle", "margin"):
            a["fixed_" + name] = int((base & ~bad).sum())
            a["added_" + name] = int((~base & bad).sum())

    score("matching", decode(m, x))
    score("libra", libra)
    if c.T == 10:
        corr = c.matcher(correlated=True)
        score(
            "correlated",
            corr.decode_batch(x, bit_packed_shots=True, enable_correlations=True)[:, 0],
        )
    if (c.d, c.T) == (3, 10):
        a["rf"] = minority(msg, y)
        a["r"] = minority(msg[:, :-1], y ^ msg[:, -1])
        assert a["rf"] <= a["r"]
    a["errors_released"] = int(base.sum())
    score("margin", prediction(m, h.messages(x, t)))
    score("certificate", prediction(m, certified_messages(h, remaining, f)))
    score("both", prediction(m, certified_messages(h, remaining, f, t)))
    if c.d == 7:
        for where in ("start", "middle"):
            score(where, prediction(m, h.messages(x, 3, where)))
    return a


def records(d, t, model, device, batch, n):
    patches = sorted(WILLOW.glob(f"d{d}_at_*"))
    assert len(patches) == {3: 9, 5: 4, 7: 1}[d]
    results = {}
    total = Counter()
    for b in "XZ":
        for patch in patches:
            c = case("willow", d, b, t, patch / b / f"r{t}")
            h = Harness(model, c, device, batch)
            counts = analyze(c, h, n)
            total.update(counts)
            results[patch.name + "_" + b] = report(counts, t, False)
    results["pooled"] = report(total, t, True)
    return results
