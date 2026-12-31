"""Predecoder harness. Arrays always use the circuit detector order, uint8, LSB first."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import sys
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import stim
import torch

ROOT = Path(__file__).resolve().parents[1]
IN = Path(os.environ.get("QEC_INPUTS", ROOT / "inputs")).resolve()
WILLOW = IN / "willow/google_105Q_surface_code_d3_d5_d7"
PATCH = {3: "d3_at_q2_7", 5: "d5_at_q6_5", 7: "d7_at_q6_7"}
Q = IN / "qadapt/v2"
QS = IN / "quantispect"
NV = IN / "nvidia"
EWC, FAST, RF = "H_EWC", "Ising-Fast-T0-best", "QuantiSpect"
NVF, NVA = "Ising-Fast", "Ising-Accurate"
OFFICIAL = (NVF, NVA)


def weight_files():
    return {e["role"]: e for e in json.loads((Q / "weights_manifest.json").read_text())["weights"]}


WEIGHTS = weight_files() if (Q / "weights_manifest.json").is_file() else {}
WEIGHTS[RF] = {
    "file": "Quantispect_RF13_v1.0.10.pt",
    "sha": "c899ee6674d1d78bb7570c5284086b4dfc5a2d3aba63fbac6ded0beaecfb831e",
}
WEIGHTS[NVF] = {
    "file": "Fast/ising_decoder_surface_code_1_fast_r9_v1.0.77_fp16.safetensors",
    "model_id": 1,
    "sha": "22db7ad25b584d7588493d6ef815381c8d1263cfb29f212391a591b285ad0a05",
}
WEIGHTS[NVA] = {
    "file": "Accurate/ising_decoder_surface_code_1_accurate_r13_v1.0.86_fp16.safetensors",
    "model_id": 4,
    "sha": "a78bc059543aca37a56ca6c7c4ebb791df7830f274a3bfc773e6605ce07e925b",
}
MODELS = {
    "QAdapt": EWC,
    NVF: NVF,
    NVA: NVA,
    "Fast-T0": FAST,
    RF: RF,
    "initial-c0": "C0",
    "t0-only": "H_T0",
    "seq": "H_SEQ",
    "mix-total": "H_MIX_TOTAL",
    "mix-exposure": "H_MIX_EXPOSURE",
    "replay": "H_REPLAY",
    "htnet-t0-best": "HTNet-T0-best",
}
sys.path.insert(0, str(IN / "ising/code"))
os.environ.setdefault("PREDECODER_TORCH_COMPILE", "0")


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def pack(x):
    return np.packbits(x, axis=-1, bitorder="little")


def unpack(x, n):
    return np.unpackbits(x, axis=-1, bitorder="little", count=n)


def indices(x):
    return " ".join(map(str, np.flatnonzero(x)))


def provider():
    from scripts.providers import google_qec_decoder_benchmark

    return google_qec_decoder_benchmark


def native(d, basis, rounds=None, noise="T0"):
    import yaml
    from qec.noise_model import NoiseModel
    from qec.surface_code.memory_circuit import MemoryCircuit

    config = {
        "NV": IN / "ising/conf/config_public.yaml",
        "O1": QS / "conf/config_public.yaml",
        "T0": IN / "ising/conf/examples/qadapt_v2/T0.yaml",
    }[noise]
    rates = yaml.safe_load(config.read_text())["data"]["noise_model"]
    params = NoiseModel.from_config_dict({k: float(v) for k, v in rates.items()})
    return MemoryCircuit(
        d,
        0.003,
        0.003,
        0.003,
        0.002,
        rounds or d,
        basis=basis,
        code_rotation="XV",
        noise_model=params,
        add_boundary_detectors=True,
    ).stim_circuit


@dataclass
class Case:
    name: str
    d: int
    basis: str
    T: int
    circuit: stim.Circuit
    perm: np.ndarray
    path: Path | None = None

    def __post_init__(self):
        self.n = self.circuit.num_detectors
        assert self.n == (self.d**2 - 1) * self.T and self.circuit.num_observables == 1
        assert np.array_equal(np.sort(self.perm), np.arange(self.n))
        self.inv = np.argsort(self.perm)
        h = (self.d**2 - 1) // 2
        x = np.arange(self.n)
        self.measured = self.perm[
            (x < h) | (x >= self.n - h) | (((x // h) % 2) == int(self.basis == "X"))
        ]
        assert len(self.measured) == h * (self.T + 1)

    def matcher(self, correlated=False):
        import pymatching

        dem = self.circuit.detector_error_model(
            decompose_errors=True, approximate_disjoint_errors=True
        )
        return pymatching.Matching.from_detector_error_model(dem, enable_correlations=correlated)


def case(name, d, basis, T=None, path=None):
    if name == "willow":
        T = T or 10
        p = Path(path) if path else WILLOW / PATCH[d] / basis / f"r{T}"
        meta = json.loads((p / "metadata.json").read_text())
        assert (int(meta["distance"]), meta["basis"], int(meta["rounds"])) == (d, basis, T)
        perm = provider().build_detector_permutation(
            stim.Circuit.from_file(p / "circuit_ideal.stim"), meta
        )
        return Case(
            name,
            d,
            basis,
            T,
            stim.Circuit.from_file(p / "circuit_noisy_si1000.stim"),
            np.asarray(perm),
            p,
        )
    T = T or d
    c = native(d, basis, T, name)
    return Case(name, d, basis, T, c, np.arange(c.num_detectors))


def native_name(model):
    """Noise supplied with the weights."""
    return "NV" if model in OFFICIAL else "O1" if model == RF else "T0"


def load(name, c, device, bs):
    from omegaconf import OmegaConf

    p = provider()
    item = WEIGHTS[name]
    path = {RF: QS, NVF: NV, NVA: NV}.get(name, Q) / item["file"]
    assert sha(path) == item.get("safetensors_sha256", item.get("sha"))
    if name == RF:
        spec = importlib.util.spec_from_file_location(
            "qs_official", QS / "code/model/predecoder_fasthyper_rf13_v1.py"
        )
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        params = dict(OmegaConf.load(QS / "conf/config_public.yaml").model)
        params.pop("version")
        model = module.PredecoderFastHyperRF13V1(**params)
        model.load_state_dict(torch.load(path, map_location="cpu", weights_only=True), strict=True)
        cfg = SimpleNamespace(
            distance=c.d,
            data=SimpleNamespace(code_rotation="XV"),
            enable_fp16=False,
            test=SimpleNamespace(
                n_rounds=c.T,
                meas_basis_test=c.basis,
                th_data=0.0,
                th_syn=0.0,
                sampling_mode="threshold",
            ),
        )
    else:
        spec = p.BenchmarkModel(name, item["model_id"], path)
        google = p.GoogleQECCase(c.path or ROOT, c.name, c.d, c.basis, c.T, 50000)
        cfg = p.build_model_cfg(
            spec, google, config_name="examples/qadapt_v2/T0", batch_size=bs, latency_shots=0
        )
        if name in OFFICIAL:
            from export.safetensors_utils import load_safetensors

            model, meta = load_safetensors(str(path), None, str(device))
            assert int(meta["model_id"]) == item["model_id"] and meta["quant_format"] == "fp16"
            # Run in half precision as released. The CPU uses the same weights in single precision.
            cfg.enable_fp16 = device.type == "cuda"
            model = model.half() if cfg.enable_fp16 else model.float()
        else:
            model = p.load_model_checkpoint(
                cfg,
                checkpoint=path,
                model_id=item["model_id"],
                distributed=SimpleNamespace(rank=0, device=device),
            )
    assert cfg.data.code_rotation == "XV", cfg.data.code_rotation
    maps = p._build_stab_maps(c.d, cfg.data.code_rotation)
    mod = p.PreDecoderMemoryEvalModule(model.to(device).eval(), cfg, maps, device).to(device).eval()
    assert mod.sampling_mode == "threshold" and mod.th_data == mod.th_syn == 0
    return mod


class Harness:
    def __init__(self, name, c, device="cpu", batch=512):

        self.device = torch.device(device)
        if self.device.type == "cuda":
            torch.backends.cudnn.allow_tf32 = False
            torch.backends.cuda.matmul.allow_tf32 = False
        self.name, self.case, self.batch = name, c, batch
        self.module = load(name, c, self.device, batch)
        self.perm = torch.as_tensor(c.perm, dtype=torch.long, device=self.device)
        self.inv = torch.as_tensor(c.inv, dtype=torch.long, device=self.device)

    def tensor(self, s):
        x = self.module(s.index_select(1, self.perm)).to(dtype=s.dtype)
        return x[:, 1:].index_select(1, self.inv), x[:, 0]

    @torch.inference_mode()
    def messages(self, x, margin=0, position="end"):
        """Packed residual in circuit order, followed by a byte for the frame."""
        assert 0 <= margin <= self.case.T and x.shape[1] * 8 == self.case.n
        t = self.case.T
        start = {"end": t - margin, "start": 0, "middle": (t - margin) // 2}[position]

        def mute(model, args, z):
            masked = z.clone()
            masked[:, :, start : start + margin] = -1e4
            return masked

        hook = self.module.model.register_forward_hook(mute) if margin else None
        out = np.empty((len(x), self.case.n // 8 + 1), dtype="u1")
        try:
            for i in range(0, len(x), self.batch):
                sl = slice(i, i + self.batch)
                s = torch.as_tensor(unpack(x[sl], self.case.n), device=self.device)
                r, f = self.tensor(s)
                out[sl, :-1] = pack(r.cpu().numpy())
                out[sl, -1] = f.cpu().numpy()
        finally:
            if hook is not None:
                hook.remove()
        return out


def decode(m, x):
    return m.decode_batch(np.ascontiguousarray(x), bit_packed_shots=True)[:, 0]


def prediction(m, msg):
    return decode(m, msg[:, :-1]) ^ msg[:, -1]
