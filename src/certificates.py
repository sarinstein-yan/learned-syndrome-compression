"""Projected graph, packed certificate solver and single-record latency."""

import ctypes as ct
from pathlib import Path

import numpy as np
import stim

from harness import pack, unpack

lib = ct.CDLL(str(Path(__file__).with_name("certify.so")))
ptr = ct.c_void_p
lib.distances.argtypes = [ct.c_int] * 2 + [ptr] * 6
lib.distances.restype = None
lib.rules.argtypes = [ct.c_int] * 4 + [ptr] * 5
lib.rules.restype = None
lib.timed.argtypes = [ct.c_int] * 4 + [ptr] * 6
lib.timed.restype = None


def pointers(*arrays):
    assert all(x.flags.c_contiguous for x in arrays)
    return [x.ctypes.data for x in arrays]


def bank(dem, indices):
    mapping = {u: i for i, u in enumerate(indices)}
    edges = {}
    for e in dem.flattened():
        if e.type != "error":
            continue
        targets = e.targets_copy()
        s = tuple(
            sorted(
                mapping[x.val] for x in targets if x.is_relative_detector_id() and x.val in mapping
            )
        )
        o = int(any(x.is_logical_observable_id() for x in targets))
        if not s:
            assert not o
            continue
        assert 1 <= len(s) <= 2
        p = e.args_copy()[0]
        if s in edges:
            prior, q = edges[s]
            assert prior == o
            p = p + q - 2 * p * q
        edges[s] = o, p
    return edges


class Graph:
    def __init__(self, n, edges, t):
        self.n = n

        self.t = t
        assert 1 <= t <= 8

        adj = [[] for _ in range(n)]
        end = np.full(n, 255, "u1")
        for s, (o, _) in edges.items():
            if len(s) == 1:
                end[s[0]] = o
            else:
                u, v = s
                adj[u].append((v, o))
                adj[v].append((u, o))
        offsets = np.cumsum([0] + list(map(len, adj)), dtype="i4")
        to, labels = zip(*(e for row in adj for e in row))
        to = np.array(to, "i4")
        labels = np.array(labels, "u1")
        self.D = np.empty((n, n), "u1")
        self.B = np.empty(n, "u1")
        lib.distances(n, t, *pointers(offsets, to, labels, end, self.D, self.B))

    def apply(self, s):

        x = np.ascontiguousarray(s, dtype="u1")
        assert x.shape == (len(x), (self.n + 7) // 8)
        if self.n % 8:
            assert not np.any(x[:, -1] >> (self.n % 8))
        r = np.empty_like(x)
        f = np.empty(len(x), "u1")
        lib.rules(self.n, len(x), self.t, self.t, *pointers(self.D, self.B, x, r, f))
        return r, f


def rotated(d, T, p=0.001):
    # Project BEFORE extracting the DEM. This keeps the measured-sector marginal.
    c = stim.Circuit.generated(
        "surface_code:rotated_memory_z",
        distance=d,
        rounds=T,
        after_clifford_depolarization=p,
        before_round_data_depolarization=p,
        after_reset_flip_probability=p,
        before_measure_flip_probability=p,
    ).flattened()
    m = stim.Circuit()
    measured = set()
    for i in c:
        if i.name == "DETECTOR":
            x, y, z = i.gate_args_copy()
            if z == 0:
                measured.add((x, y))
            if (x, y) not in measured:
                continue
        m.append(i)
    assert m.num_detectors == (T + 1) * (d * d - 1) // 2
    dem = m.detector_error_model()
    return dem, bank(dem, range(m.num_detectors))


def sample_dem(n, edges, p):
    out = stim.DetectorErrorModel()
    for s, (o, a) in edges.items():
        tg = [stim.target_relative_detector_id(int(v)) for v in s]
        if o:
            tg.append(stim.target_logical_observable_id(0))
        out.append("error", p * a / (1 + p * a), tg)
    assert out.num_detectors == n
    return out


def timing(d, p, n, seed):
    dem, base = rotated(d, d)
    edges = {s: (o, q / (1 - q) / 0.001) for s, (o, q) in base.items()}
    g = Graph(dem.num_detectors, edges, d // 2)
    x = sample_dem(g.n, edges, p).compile_sampler(seed=seed).sample(n, bit_packed=True)[0]
    r = np.empty_like(x)
    f = np.empty(n, "u1")
    ns = np.empty(n, "u8")
    args = pointers(g.D, g.B, x, r, f, ns)
    for count in (min(512, n), n):
        lib.timed(g.n, count, g.t, g.t, *args)
    assert all(np.array_equal(a, b) for a, b in zip((r, f), g.apply(x)))
    return {
        "median_us": np.median(ns) / 1000,
        "p99_us": np.quantile(ns, 0.99) / 1000,
        "table_bytes": g.D.nbytes + g.B.nbytes,
    }


class Certificates:
    def __init__(self, c):
        self.c = c
        dem = c.circuit.detector_error_model(approximate_disjoint_errors=True)
        self.graph = Graph(len(c.measured), bank(dem, c.measured), c.d // 2)

    def apply(self, x):
        c = self.c
        s = unpack(x, c.n)
        before = s[:, c.measured]
        r, f = self.graph.apply(pack(before))
        after = unpack(r, len(c.measured))
        s[:, c.measured] = after
        s[~r.any(axis=1)] = 0
        return pack(s), f, int(before.sum()), int(after.sum())


def certified_messages(h, remaining, frame, margin=0):
    # Bypass the network entirely when no measured event survives.
    use = remaining.any(axis=1)
    msg = np.zeros((len(remaining), remaining.shape[1] + 1), "u1")
    if use.any():
        msg[use] = h.messages(remaining[use], margin)
    msg[:, -1] ^= frame
    return msg
