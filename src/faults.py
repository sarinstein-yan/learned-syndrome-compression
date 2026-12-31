"""Resolve each nonidentity branch at each physical location, including silent ones."""

from collections import defaultdict
from itertools import product
from types import SimpleNamespace

import numpy as np
import stim

from harness import pack


def channels(i):
    g = i.name
    p = i.gate_args_copy()
    if not p or not stim.gate_data(g).is_noisy_gate:
        return {}
    if g in ("X_ERROR", "Y_ERROR", "Z_ERROR"):
        return {g[0]: p[0]}
    if g in ("M", "MR", "MX", "MRX", "MY", "MRY"):
        return {"M": p[0]}
    if g in ("DEPOLARIZE1", "DEPOLARIZE2", "PAULI_CHANNEL_1", "PAULI_CHANNEL_2"):
        states = ["".join(x) for x in product("IXYZ", repeat=int(g[-1]))][1:]
        if len(p) == 1:
            p = [p[0] / len(states)] * len(states)
        return dict(zip(states, p, strict=True))
    raise ValueError(g)


def library(circuit):
    c = circuit.flattened()
    lookup = {}
    loc = []
    tick = 0
    for u, i in enumerate(c):
        tick += int(i.name == "TICK")
        dist = channels(i)
        if not dist:
            continue
        width = len(next(iter(dist)))
        targets = i.targets_copy()
        for j in range(0, len(targets), width):
            qs = [q.value for q in targets[j : j + width]]
            site = len(loc)
            loc.append((u, j, tick, i.name, qs))
            for label, p in dist.items():
                if p:
                    term = (
                        tuple((q, v) for q, v in zip(qs, label) if v != "I") if label != "M" else ()
                    )
                    key = (u, j, term)
                    assert key not in lookup
                    lookup[key] = [site, label, p, 0]
    events = [()]
    for err in c.explain_detector_error_model_errors():
        bits = tuple(
            t.dem_target.val if t.dem_target.is_relative_detector_id() else c.num_detectors
            for t in err.dem_error_terms
        )
        if not bits:
            continue
        events.append(bits)
        for l in err.circuit_error_locations:
            key = (
                l.stack_frames[-1].instruction_offset,
                l.instruction_targets.target_range_start,
                tuple(
                    (v.gate_target.value, v.gate_target.pauli_type) for v in l.flipped_pauli_product
                ),
            )
            assert lookup[key][3] == 0
            lookup[key][3] = len(events) - 1
    assert len(set(events)) == len(events)
    bits = np.zeros((len(events), c.num_detectors + 1), dtype="u1")
    for j, event in enumerate(events):
        bits[j, list(event)] = 1
    site, pauli, a, sig = map(np.array, zip(*lookup.values()))
    assert np.all(site[:-1] <= site[1:])
    unit = np.rint(a * DEN).astype("i8")
    assert np.allclose(a, unit / DEN, atol=1e-15, rtol=0)
    return SimpleNamespace(
        n=c.num_detectors,
        packed=pack(bits),
        unit=unit,
        bits=bits,
        site=site,
        pauli=pauli,
        a=a,
        sig=sig,
        loc=loc,
        odds=np.bincount(site, a),
    )


DEN = 3_000_000


def exclusions(a):
    # All ordered same-location combinations, including an alternative with itself.
    counts = np.bincount(a.site)
    pos = np.arange(len(a.site))
    start = np.cumsum(counts) - counts
    lhs = np.repeat(pos, counts[a.site])
    idx = np.arange(len(lhs)) - np.repeat(
        np.cumsum(counts[a.site]) - counts[a.site], counts[a.site]
    )
    rhs = start[a.site[lhs]] + idx
    assert np.array_equal(a.site[lhs], a.site[rhs])
    return lhs, rhs


def force(c, a, ids):
    """Rebuild a noiseless flattened circuit with deterministic channel changes at the displayed sites."""
    ids = np.asarray(ids, dtype=int)
    assert len(set(a.site[ids])) == len(ids)
    flat = c.circuit.flattened()
    chosen = defaultdict(list)
    for alt in ids:
        u, j, _, gate, qubits = a.loc[a.site[alt]]
        pauli = str(a.pauli[alt])
        g = flat[u]
        assert g.name == gate and abs(channels(g)[pauli] - a.a[alt]) < 1e-15
        assert [t.value for t in g.targets_copy()[j : j + len(qubits)]] == qubits
        chosen[u].append((j, pauli, qubits))
    trial = stim.Circuit()
    offset = 0
    for u, group in sorted(chosen.items()):
        trial += flat[offset:u].without_noise()
        g = flat[u]
        if g.name in ("M", "MX", "MY", "MR", "MRX", "MRY"):
            # Flip the reported result, including for reset measurements, with no change to the post-measurement state.
            active = {j for j, p, q in group}
            assert all(p == "M" for j, p, q in group)
            for j, q in enumerate(g.targets_copy()):
                trial.append(g.name, [q], float(j in active))
        else:
            assert not len(flat[u : u + 1].without_noise()), g
            for j, pauli, qubits in group:
                for p, q in zip(pauli, qubits, strict=True):
                    if p != "I":
                        trial.append(p + "_ERROR", [q], 1.0)
        offset = u + 1
    trial += flat[offset:].without_noise()
    s, o = trial.compile_detector_sampler(seed=1).sample(16, separate_observables=True)
    assert np.all(s == s[:1]) and np.all(o == o[:1])
    bits = np.r_[s[0], o[0]].astype("u1")
    expect = np.bitwise_xor.reduce(a.bits[a.sig[ids]], axis=0, initial=0)
    assert np.array_equal(bits, expect), ids
    return bits
