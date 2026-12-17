"""Plot admitted complete-worker timings and full proof sizes, retaining all raw ranges."""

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
    ("direct-physical", "direct physical", "#333333", "o"),
    ("uniform-one", "uniform onefold", "#8172B2", "s"),
    ("word-gap", "twofold strict", "#C44E52", "^"),
    ("halfopen-word", "twofold half-open", "#CC6677", "P"),
    ("robust-word", "onefold word budget", "#4C72B0", "v"),
    ("robust-eight", "onefold from 8 bits", "#55A868", "D"),
    ("robust-zero", "onefold from 0 bits", "#DD8452", "X"),
)


def plot(ledger: dict, output: Path) -> None:
    """Render the fixed scale cohort with raw timing ranges and full proof sizes."""
    if matplotlib.__version__ != "3.10.8":
        raise ValueError("reproduction requires matplotlib 3.10.8")
    if ledger["protocol"] != "robust-selection-resources-v1":
        raise ValueError("unknown robust resource protocol")
    rows = ledger["measurements"][2:5]
    scales = [128, 1024, 4096]
    if [r["name"] for r in rows] != [f"irregular-32-s2202-g{s}" for s in scales]:
        raise ValueError("fixed scale cohort differs")
    plt.rcParams.update(
        {"svg.hashsalt": "robust-selection-v1", "font.size": 10, "axes.spines.top": False}
    )
    fig, (sweep, frontier) = plt.subplots(1, 2, figsize=(11.2, 5.0))
    for method, label, color, marker in STYLES:
        configs = [r["configurations"][method] for r in rows]
        medians = [c["wall_seconds_median3"] for c in configs]
        runs = [[r["wall_seconds"] for r in c["runs3"]] for c in configs]
        errors = [
            [m - min(rs) for m, rs in zip(medians, runs, strict=True)],
            [max(rs) - m for m, rs in zip(medians, runs, strict=True)],
        ]
        audit = configs[-1]["proof"]["audit"]
        exact = audit["exact_selection_quotas"] == audit["quotas_certified"]
        face = color if exact else "white"
        sweep.errorbar(
            scales,
            medians,
            yerr=errors,
            label=label,
            color=color,
            marker=marker,
            markerfacecolor=face,
            capsize=2,
        )
        proof_kib = configs[-1]["runs3"][0]["worker"]["proof_json_bytes"] / 1024
        frontier.errorbar(
            [medians[-1]],
            [proof_kib],
            xerr=[[errors[0][-1]], [errors[1][-1]]],
            color=color,
            marker=marker,
            markerfacecolor=face,
            markersize=7,
            capsize=3,
        )
    sweep.set_xscale("log", base=2)
    sweep.set_xticks(scales)
    sweep.xaxis.set_major_formatter(ScalarFormatter())
    sweep.set_xlim(90, 5800)
    sweep.set_ylim(bottom=0)
    sweep.set_xlabel("Common complex-factor parameter L")
    sweep.set_ylabel("Complete worker wall time (seconds)")
    sweep.set_title("Fixed primitive geometry, growing common scale")
    frontier.set_yscale("log", base=2)
    frontier.set_xlim(left=0)
    frontier.set_xlabel("Complete worker wall time (seconds)")
    frontier.set_ylabel("Full mathematical proof payload (KiB)")
    frontier.set_title("Proof size versus time at L=4096")
    for ax in (sweep, frontier):
        ax.grid(alpha=0.2)
    handles, labels = sweep.get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, frameon=False, fontsize=9)
    fig.suptitle("32 sites, tolerance 1/64; filled markers certify an optimum at every quota")
    fig.tight_layout(rect=(0, 0.21, 1, 0.94))
    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / "robust_selection_resources.png", dpi=180)
    svg = output / "robust_selection_resources.svg"
    fig.savefig(svg, metadata={"Date": None})
    svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--ledger", type=Path, default=HERE / "results" / "robust_selection_resources.json.gz"
    )
    parser.add_argument("--output", type=Path, default=HERE / "results")
    args = parser.parse_args()
    plot(json.loads(gzip.decompress(args.ledger.read_bytes())), args.output)
