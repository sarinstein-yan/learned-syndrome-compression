"""Interventions on the input and thresholded corrections."""

import numpy as np
import torch

from harness import Harness, case, native_name
from strings import native_lines, times


@torch.inference_mode()
def visibility(h):
    """Mask all corrections and trace which one-hot events reach the model."""
    c = h.case
    seen = []
    retained = []

    def intercept(_, args, z):
        seen.append(args[0][:, :2].flatten(1).any(1).cpu().numpy())
        return torch.full_like(z, -1e4)

    handle = h.module.model.register_forward_hook(intercept)
    try:
        x = torch.eye(c.n, dtype=torch.uint8, device=h.device)
        for batch in x.split(h.batch):
            r, f = h.tensor(batch)
            assert not f.any()
            retained.append((r == batch).all(1).cpu().numpy())
    finally:
        handle.remove()
    width = (c.d * c.d - 1) // 2

    def totals(v):
        return np.concatenate(v)[c.perm].reshape(-1, width).sum(1).tolist()

    return {"seen": totals(seen), "retained": totals(retained)}


@torch.inference_mode()
def heads(h, x, channel=None):
    values = []

    def hook(_, args, z):
        z = z if channel is None else z[:, channel]
        values.append((z >= 0).cpu().numpy().reshape(len(z), -1))

    handle = h.module.model.register_forward_hook(hook)
    try:
        for batch in torch.as_tensor(x, device=h.device).split(h.batch):
            h.tensor(batch)
    finally:
        handle.remove()
    return np.vstack(values)


def context(h, t, j, line, mask):
    """Directed distant responses and joint responses for each separation of two switched events."""
    d = len(mask) + 1
    det = t["det"][j, line]
    s = np.zeros((d, h.case.n), "u1")
    s[:, det] = mask
    s[np.arange(1, d), det] ^= 1
    z = heads(h, s, int(h.case.basis == "Z"))
    moves = z[1:] ^ z[0]
    near = moves[:, d * d * times(d)[j] + t["qs"][line]]
    results = []
    for sep in range(1, d - 1):
        left = np.arange(d - 1 - sep)
        right = left + sep
        far = (near[right, left] | near[right, left + 1]).sum() + (
            near[left, right] | near[left, right + 1]
        ).sum()
        joint = (moves[left] & moves[right]).any(axis=1).sum()
        results.append((far, joint))
    return results


def toggles(model, device, batch, n, seed):
    d = 21
    rng = np.random.default_rng(seed)
    data = []
    for b in "XZ":
        h = Harness(model, case(native_name(model), d, b), device, batch)
        t = native_lines(h.case)
        data.append(
            [
                context(
                    h, t, rng.integers(5), rng.integers(d), rng.integers(2, size=d - 1, dtype="u1")
                )
                for _ in range(n)
            ]
        )
    a = np.asarray(data)
    # Resample complete contexts within each basis, retaining all directed tests.
    hits = a[:, :, 12:, 0].sum(axis=2)
    count = 2 * n * sum(2 * (d - 1 - k) for k in range(13, d - 1))
    weights = rng.multinomial(n, np.full(n, 1 / n), size=(4000, 2))
    rates = np.einsum("ijk,jk->i", weights, hits) / count
    joint = a[..., 1].sum(axis=(0, 1))
    return {
        "distant": hits.sum() / count,
        "ci": np.quantile(rates, [0.025, 0.975]).tolist(),
        # Pairs of events, by separation from one, that share a responding correction.
        "joint": joint.tolist(),
        "reach": int(np.flatnonzero(joint)[-1]) + 1,
    }


def pair_response(h):
    """Compare two simultaneous events to the XOR of the two isolated responses."""
    t = native_lines(h.case)
    d = h.case.d
    i, j = np.triu_indices(d - 1, 1)
    counts = np.zeros(d - 2, "i8")
    for det in t["det"][2]:
        s = np.zeros((d - 1, h.case.n), "u1")
        s[np.arange(d - 1), det] = 1
        singles = heads(h, s)
        pairs = heads(h, s[i] ^ s[j])
        differs = (pairs ^ singles[i] ^ singles[j]).any(axis=1)
        counts += np.bincount(j - i - 1, weights=differs, minlength=d - 2).astype("i8")
    return counts.tolist()
