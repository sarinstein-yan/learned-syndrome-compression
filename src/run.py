"""Numerical experiments for learned syndrome compression."""

import argparse
import json
from pathlib import Path

from certificates import timing
from enumeration import census, example, failures
from harness import EWC, FAST, MODELS, NVA, NVF, OFFICIAL, RF, Harness, case, native_name
from noise import curve, high_noise, volume
from probes import pair_response, toggles, visibility
from records import records
from strings import fit, forced, search
from witnesses import WITNESSES


def run(p, a):
    task, d, b = a.task, a.distance, a.basis
    model = MODELS[a.model]
    device = a.device
    batch = a.batch or (2 if task in ("forced", "fit", "search", "toggles", "pairs") else 512)

    def require(ok, reason):
        if not ok:
            p.error(reason)

    require(a.batch != 0 and a.contexts > 0 and a.seed >= 0, "Invalid batch, context count or seed")
    require(batch > 0 and (a.shots is None or a.shots > 0), "Use positive sample and batch sizes")
    require(d >= 3 and d % 2 == 1, "Choose an odd distance of at least three")
    require(
        a.shots is None or task in ("records", "high", "volume", "timing"),
        "This task has no shot override",
    )
    if task == "timing":
        require(
            d in (5, 7, 9, 13) and a.p in (0.001, 0.003), "Timing uses d=5,7,9,13 and p=.001,.003"
        )
        return timing(d, a.p, a.shots or 131072, a.seed)
    if task == "records":
        require(model in (EWC, FAST, *OFFICIAL), "Select QAdapt or one of the three Ising networks")
        require(
            d in (3, 5, 7) and a.rounds in (10, 30, 50) and (a.shots or 50000) <= 50000,
            "Select an archived setting with at most 50000 shots",
        )
        return records(d, a.rounds, model, device, batch, a.shots or 50000)
    if task == "fit":
        return fit(model, device, batch)
    if task == "toggles":
        require(
            model in (EWC, RF, *OFFICIAL), "Use Ising-Fast, Ising-Accurate, QAdapt or QuantiSpect"
        )
        return toggles(model, device, batch, a.contexts, a.seed)
    if task == "volume":
        require(
            d == 5 and a.rounds in (5, 10, 20, 40) and a.p in (0.001, 0.003),
            "Volume uses d=5, T=5,10,20,40 and p=.001,.003",
        )
        return volume(case("T0", 5, b, a.rounds), a.p, a.shots or 16384, a.seed)
    if task in ("curve", "high"):
        require(model in (EWC, FAST) and d == 5, "Choose QAdapt or Fast-T0 at d=5")
    if task == "high":
        require(a.p in (0.005, 0.01), "Choose p=.005 or .01")
    if task == "forced":
        # The receptive fields first force a loss at these distances.
        require(
            d == {NVF: 19, FAST: 19, NVA: 27}.get(model),
            "Use Ising-Fast or Fast-T0 at d=19, or Ising-Accurate at d=27",
        )
    if task == "pairs":
        require(model == FAST and d == 21, "Use Fast-T0 at d=21")
    if task == "failures":
        require(model in OFFICIAL and d == 5, "Use Ising-Fast or Ising-Accurate at d=5")
    if task == "search":
        limit = 23 if model == NVA else 21 if model in (EWC, FAST, NVF, RF) else 13
        require(a.fit and 7 <= d <= limit, f"Supply --fit and a distance between 7 and {limit}")
        calibration = json.loads(a.fit.read_text())
    if task in ("census", "example", "visibility"):
        require(d in (3, 5, 7), "Choose d=3,5,7")
    willow = task in ("curve", "visibility") or a.willow
    require(
        not a.willow or task in ("census", "example", "visibility", "curve", "records"),
        "This experiment uses native circuits",
    )
    if task == "example":
        require((willow, d, b, a.model) in WITNESSES, "Choose a case listed in witnesses.py")
    c = case("willow" if willow else native_name(model), d, b)
    h = Harness(model, c, device, batch)
    if task == "visibility":
        return visibility(h)
    if task == "example":
        return example(h, a.model)
    if task == "curve":
        return curve(h, a.seed)
    if task == "high":
        return high_noise(h, a.p, a.shots or 200000, a.seed)
    if task == "forced":
        return forced(h)
    if task == "search":
        return search(h, calibration)
    if task == "pairs":
        return pair_response(h)
    if task == "failures":
        return failures(h)
    # On Willow a verified pair plus the singles census closes the bound.
    through = 2 if not willow and (d == 5 or d == 7 and model in OFFICIAL) else 1
    return census(h, a.model, through)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "task",
        choices=[
            "example",
            "census",
            "failures",
            "records",
            "visibility",
            "curve",
            "volume",
            "high",
            "timing",
            "fit",
            "search",
            "forced",
            "pairs",
            "toggles",
        ],
    )
    p.add_argument("--model", choices=MODELS, default="QAdapt")
    p.add_argument("-d", "--distance", type=int, default=5)
    p.add_argument("-b", "--basis", choices=["X", "Z"], default="Z")
    p.add_argument("--willow", action="store_true")
    p.add_argument("-T", "--rounds", type=int, default=10, help="records and volume only")
    p.add_argument("--p", type=float, default=0.003, help="volume, high and timing only")
    p.add_argument("--device", default="cpu")
    p.add_argument("--batch", type=int)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--shots", type=int, help="records, high, volume and timing only")
    p.add_argument("--contexts", type=int, default=128, help="per basis for toggles")
    p.add_argument("--fit", type=Path, help="JSON from fit for this model")
    p.add_argument("-o", type=Path, help="output JSON")
    args = p.parse_args()
    if not __debug__:
        p.error("Run with assertions enabled")
    result = run(p, args)
    data = json.dumps(result, default=lambda x: x.item(), allow_nan=False, indent=2)
    if args.o:
        args.o.write_text(data + "\n")
    else:
        print(data)


if __name__ == "__main__":
    main()
