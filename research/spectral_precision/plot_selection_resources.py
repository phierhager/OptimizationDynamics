"""Plot the fixed-geometry scale sweep; error bars retain all three raw jobs."""

from __future__ import annotations

import argparse
import gzip
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

HERE = Path(__file__).resolve().parent
STYLES = (
    ("direct-physical", "direct physical (accuracy)", "#333333", "o"),
    ("uniform-one", "uniform one (accuracy)", "#8172B2", "s"),
    ("uniform-two", "uniform two (gap checks)", "#C44E52", "^"),
    ("adaptive-gap", "adaptive from 8 bits (gap checks)", "#DD8452", "D"),
    ("word-gap", "word budget (gap checks)", "#4C72B0", "v"),
)


def plot(ledger: dict, output: Path) -> None:
    if matplotlib.__version__ != "3.10.8":
        raise ValueError("reproduction requires matplotlib 3.10.8")
    if ledger["protocol"] != "selection-precision-resources-v1":
        raise ValueError("unknown ledger protocol")
    rows = ledger["measurements"][2:5]
    scales = [128, 1024, 4096]
    if [r["name"] for r in rows] != [f"irregular-32-s2202-g{s}" for s in scales]:
        raise ValueError("fixed scale sweep differs")
    plt.rcParams.update(
        {"svg.hashsalt": "selection-precision-v1", "font.size": 10, "axes.spines.top": False}
    )
    fig, (bits, time) = plt.subplots(1, 2, figsize=(10.4, 4.5))
    for method, label, color, marker in STYLES:
        configs = [r["configurations"][method] for r in rows]
        costs = [c["runs3"][0]["worker"]["audit"]["decision_cost_bound_bits"] for c in configs]
        medians = [c["wall_seconds_median3"] for c in configs]
        ranges = [[r["wall_seconds"] for r in c["runs3"]] for c in configs]
        bits.plot(scales, costs, label=label, color=color, marker=marker)
        time.errorbar(
            scales,
            medians,
            yerr=[
                [m - min(rs) for m, rs in zip(medians, ranges, strict=True)],
                [max(rs) - m for m, rs in zip(medians, ranges, strict=True)],
            ],
            color=color,
            marker=marker,
            capsize=3,
        )
    bits.set_yscale("log", base=2)
    bits.set_ylabel("Conservative DP cost bound (bits)")
    bits.set_title("Decision arithmetic separates from output")
    time.set_ylabel("Complete worker wall time (seconds)")
    time.set_title("Extra exact-selection evidence has a cost")
    time.set_ylim(bottom=0)
    for ax in (bits, time):
        ax.set_xscale("log", base=2)
        ax.set_xticks(scales)
        ax.xaxis.set_major_formatter(ScalarFormatter())
        ax.set_xlim(90, 5800)
        ax.set_xlabel("Common complex-factor parameter L")
        ax.grid(alpha=0.2)
    handles, labels = bits.get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=2, frameon=False)
    fig.suptitle("32 sites, fixed primitive geometry, absolute tolerance 1/64")
    fig.tight_layout(rect=(0, 0.21, 1, 0.95))
    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / "selection_precision_resources.png", dpi=180)
    svg = output / "selection_precision_resources.svg"
    fig.savefig(svg, metadata={"Date": None})
    svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--ledger", type=Path, default=HERE / "results" / "selection_precision_resources.json.gz"
    )
    parser.add_argument("--output", type=Path, default=HERE / "results")
    args = parser.parse_args()
    plot(json.loads(gzip.decompress(args.ledger.read_bytes())), args.output)
