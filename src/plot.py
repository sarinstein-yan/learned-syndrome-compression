"""Build the paper figures from run.py JSON results. Print jobs without running them."""

import argparse
import json
import shlex
from functools import lru_cache
from itertools import product
from pathlib import Path

from artwork import FIGURES, fonts
from harness import MODELS

ROOT = Path("results")
PRIMARY = ("QAdapt", "Ising-Fast")
THREE = (*PRIMARY, "QuantiSpect")
DISTANCES = (3, 5, 7)
# Names in the paper for the methods in the JSON results
LABEL = {
    "released": "Released",
    "margin": "Buffer",
    "certificate": "Cluster rule",
    "both": "Both",
    "table": "Table",
}


def filename(cmd):
    return ROOT / ("_".join(cmd.split()) + ".json")


def census(name, d, b, willow):
    return f"census --model {name} -d {d} -b {b}" + (" --willow" if willow else "")


def search(name, d, b):
    return f"search --model {name} -d {d} -b {b}"


def records(name, d, t=10):
    return f"records --model {name} -d {d} -T {t}"


def jobs(i):
    if i == 1:
        yield "example --willow -d 3 -b Z --model QAdapt"
    if i == 2:
        for name, d, b, willow in product(MODELS, DISTANCES, "XZ", (True, False)):
            yield census(name, d, b, willow)
        for name in PRIMARY:
            yield records(name, 3)
    if i == 3:
        for name, d, b in product(THREE, DISTANCES, "XZ"):
            yield census(name, d, b, False)
    if i in (2, 3):
        for name in MODELS if i == 2 else THREE:
            yield f"fit --model {name}"
            for d, b in product((7,) if i == 2 else range(7, 22, 2), "XZ"):
                yield search(name, d, b)
    if i in (4, 5, 6):
        for name, d in product(("QAdapt",) if i == 5 else PRIMARY, DISTANCES):
            yield records(name, d)
            if i == 4 and d == 7:
                for t in (30, 50):
                    yield records(name, d, t)
    if i == 6:
        yield "curve --model QAdapt -b Z"
        for name, d, b in product(MODELS, DISTANCES, "XZ"):
            yield census(name, d, b, True)
        for p, t, b in product((0.001, 0.003), (5, 10, 20, 40), "XZ"):
            yield f"volume --p {p} -T {t} -b {b} --seed {2 * t + int(b == 'Z')}"
        for d in (5, 7, 9, 13):
            yield f"timing -d {d} --p .003"


@lru_cache(None)
def load(cmd):
    return json.loads(filename(cmd).read_text())


def order(name, d, b, willow, key):
    if d < 7 or willow:
        r = load(census(name, d, b, willow))[key]
        return r["lower"], r["upper"]
    upper = load(search(name, d, b))[key]["upper"]
    if d == 7:
        r = load(census(name, d, b, False))[key]
        assert r["lower"] <= upper
        return r["lower"], min(r["upper"], upper)
    return 0, upper


def collision():
    return [(r["o"], r["events"], r["f"], r["r"]) for r in load(next(jobs(1)))]


def bounds():
    data = []
    for name, d, b, willow in product(MODELS, DISTANCES, "XZ", (False, True)):
        for key, stage in (("rf", "Message"), ("r", "Residual"), ("pipeline", "Pipeline")):
            lo, hi = order(name, d, b, willow, key)
            data.append(
                {
                    "circuit": "Willow" if willow else "Native",
                    "distance": d,
                    "stage": stage,
                    "lower": lo,
                    "upper": hi,
                }
            )
    pairs = []
    for name in PRIMARY:
        table = load(records(name, 3))
        for k in sorted(set(table) - {"pooled"}):
            item = table[k]["rf_joint"]
            pairs.append(
                {
                    "model": name,
                    "Libra_upper_pct": 100 * item["libra_upper"],
                    "message_lower_pct": 100 * item["lower"],
                }
            )
    coords, detectors, history = load(census("QAdapt", 7, "Z", True))["geometry"]
    return (
        data,
        pairs,
        {int(k): v for k, v in coords.items()},
        {int(k): v for k, v in detectors.items()},
        history,
    )


def locality():
    points = []
    for name, d in product(THREE, range(3, 22, 2)):
        # The smaller exponent of the two bases.
        lo, hi = map(min, zip(*(order(name, d, b, False, "rf") for b in "XZ")))
        points.append(
            {
                "model": name,
                "distance": d,
                "exponent": hi,
                "status": "exact" if lo == hi else "upper",
            }
        )
    gaps = []
    for name in THREE:
        cells = load(f"fit --model {name}")["cells"]
        for g, L in product((1, 3), range(1, 9)):
            group = [
                r
                for r in cells
                if (r["d"], r["time"], r["variant"], r["g"], r["L"])
                == (13, "bulk", "boundary", g, L)
            ]
            assert sum(r["placements"] for r in group) == 52
            gaps.append(
                {"model": name, "gap": g, "length": L, "filled": sum(r["commits"] for r in group)}
            )
    return points, gaps


def pooled(name, d, t=10):
    return load(records(name, d, t))["pooled"]


def windows():
    rates = []
    positions = []
    for name, d in product(PRIMARY, DISTANCES):
        for k in ("matching", "released", "margin"):
            if name != PRIMARY[0] and k == "matching":
                continue
            row = pooled(name, d)[k]
            rates.append(
                {
                    "series": "Matching" if k == "matching" else f"{name} {LABEL[k].lower()}",
                    "distance": d,
                    "percent": 100 * row["per_round"],
                    "low95": 100 * row["ci"][0],
                    "high95": 100 * row["ci"][1],
                }
            )
    for name, t, k in product(PRIMARY, (10, 30, 50), ("start", "middle", "end")):
        row = pooled(name, 7, t)["margin" if k == "end" else k]
        positions.append(
            {
                "series": f"{name} {k}",
                "rounds": t,
                "percent": 100 * row["q"],
                "low95": 100 * row["q_ci"][0],
                "high95": 100 * row["q_ci"][1],
            }
        )
    return rates, positions


def coverage():
    return [
        {
            "distance": d,
            "events": 100 * pooled("QAdapt", d)["explained"],
            "records": 100 * pooled("QAdapt", d)["settled"],
        }
        for d in DISTANCES
    ]


def safeguards():
    out = {k: {} for k in "abcdef"}

    def point(panel, key, x, y):
        out[panel].setdefault(key, []).append((x, y))

    for method in ("released", "margin", "certificate"):
        for r in load("curve --model QAdapt -b Z"):
            if (
                r["method"] == method
                and r["resolved"]
                and round(r["p"] * 1e6) in (10, 20, 40, 100, 200, 400, 1000)
            ):
                point("a", LABEL[method], r["p"], r["error"])
    for d in DISTANCES:
        ((v, hi),) = {order(model, d, b, True, "pipeline") for model, b in product(MODELS, "XZ")}
        assert v == hi
        point("b", "Released", d, v)
        point("b", "Cluster rule", d, (d + 1) // 2)
    for key, p, t in product(("certificate", "table"), (0.001, 0.003), (5, 10, 20, 40)):
        rows = [
            load(f"volume --p {p} -T {t} -b {b} --seed {2 * t + int(b == 'Z')}")[key] for b in "XZ"
        ]
        point(
            "c",
            f"{LABEL[key]} {100 * p:.1f}%",
            t,
            100 * sum(r["settled"] for r in rows) / sum(r["shots"] for r in rows),
        )
    for d in (5, 7, 9, 13):
        row = load(f"timing -d {d} --p .003")
        point("d", "Median", d, row["median_us"])
        point("d", "99% of records", d, row["p99_us"])
    for panel, name in zip("ef", PRIMARY):
        for d in DISTANCES:
            counts = pooled(name, d)["counts"]
            for k in ("margin", "certificate", "both"):
                reduction = 1 - counts["errors_" + k] / counts["errors_released"]
                point(panel, LABEL[k], d, 100 * reduction)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("figures", nargs="*", type=int, help="Numbers 1 to 6")
    parser.add_argument(
        "--commands",
        action="store_true",
        help="List the numerical commands needed to render the selected figures",
    )
    args = parser.parse_args()
    ids = args.figures or range(1, 7)
    if not all(1 <= i <= 6 for i in ids):
        parser.error("Choose figures 1 through 6")
    if args.commands:
        print(f"mkdir -p {ROOT}")
        for cmd in dict.fromkeys(cmd for i in ids for cmd in jobs(i)):
            extra = []
            if cmd.startswith("search "):
                extra = ["--fit", str(filename(f"fit --model {cmd.split()[2]}"))]
            print(
                shlex.join(["python", "src/run.py", *cmd.split(), *extra, "-o", str(filename(cmd))])
            )
        return
    fonts()
    generators = (collision, bounds, locality, windows, coverage, safeguards)
    for i in ids:
        FIGURES[i - 1](ROOT / f"Fig{i}.pdf", generators[i - 1]())


if __name__ == "__main__":
    main()
