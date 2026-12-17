"""Plot the complete-worker proof, time and memory comparison on the largest near tie."""

from __future__ import annotations

import argparse
import gzip
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
STYLES = (
    ("direct-physical", "direct physical", "#333333", "o"),
    ("uniform-one", "uniform onefold", "#8172B2", "s"),
    ("word-gap", "twofold strict", "#C44E52", "^"),
    ("halfopen-word", "twofold half-open", "#CC6677", "P"),
    ("robust-word", "onefold word", "#4C72B0", "v"),
    ("robust-eight", "onefold from 8 bits", "#55A868", "D"),
    ("robust-zero", "onefold from 0 bits", "#DD8452", "X"),
    ("squared-word", "exact products, word", "#332288", "h"),
    ("squared-eight", "exact products, 8 bits", "#88CCEE", "<"),
    ("squared-zero", "exact products, 0 bits", "#117733", "*"),
    ("squared-uniform", "exact products, full accuracy + reuse", "#AA4499", "p"),
)


def plot(ledger: dict, output: Path) -> None:
    """Retain every policy, all raw ranges and the distinction between accuracy and exactness."""
    if matplotlib.__version__ != "3.10.8":
        raise ValueError("reproduction requires matplotlib 3.10.8")
    if ledger["protocol"] != "squared-selection-resources-v1":
        raise ValueError("unknown squared resource protocol")
    row = ledger["measurements"][11]
    if row["name"] != "integer-band-runners-H4096-n256" or row["receivers"] != 256:
        raise ValueError("largest fixed near-tie cohort differs")
    plt.rcParams.update(
        {"svg.hashsalt": "squared-selection-v1", "font.size": 10, "axes.spines.top": False}
    )
    fig, (proof, memory) = plt.subplots(1, 2, figsize=(13.0, 5.8))
    for method, label, color, marker in STYLES:
        config = row["configurations"][method]
        audit = config["proof"]["audit"]
        exact = audit["exact_selection_quotas"] == audit["quotas_certified"]
        jobs = config["runs3"]
        times = [r["wall_seconds"] for r in jobs]
        median = config["wall_seconds_median3"]
        xerr = [[median - min(times)], [max(times) - median]]
        common = {
            "color": color,
            "marker": marker,
            "markerfacecolor": color if exact else "white",
            "markersize": 7,
            "capsize": 3,
        }
        proof.errorbar(
            [median],
            [jobs[0]["worker"]["proof_json_bytes"] / 2**20],
            xerr=xerr,
            label=label,
            **common,
        )
        samples = [r["worker"]["sampled_executable_hwm_bytes"] / 2**20 for r in jobs]
        center = config["sampled_hwm_bytes_median3"] / 2**20
        memory.errorbar(
            [median],
            [center],
            xerr=xerr,
            yerr=[[center - min(samples)], [max(samples) - center]],
            **common,
        )
    for ax in (proof, memory):
        ax.set_xlim(left=0)
        ax.set_ylim(bottom=0)
        ax.set_xlabel("Complete worker wall time (seconds)")
        ax.grid(alpha=0.2)
    configs = row["configurations"].values()
    proof.set_ylim(
        0, 1.1 * max(c["runs3"][0]["worker"]["proof_json_bytes"] for c in configs) / 2**20
    )
    memory.set_ylim(
        0,
        1.1
        * max(r["worker"]["sampled_executable_hwm_bytes"] for c in configs for r in c["runs3"])
        / 2**20,
    )
    proof.set_ylabel("Full mathematical proof payload (MiB)")
    proof.set_title("Proof size versus time")
    memory.set_ylabel("Sampled executable VmHWM (MiB)")
    memory.set_title("Sampled memory versus time")
    handles, labels = proof.get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, frameon=False, fontsize=9)
    fig.suptitle(
        "256 receivers at two locations, anchor zero; x = 2^4096 + 7, tolerance 1/(64x)\n"
        "Filled markers certify an optimum at every quota; bars retain all three raw runs"
    )
    fig.tight_layout(rect=(0, 0.25, 1, 0.87))
    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / "squared_selection_resources.png", dpi=180)
    svg = output / "squared_selection_resources.svg"
    fig.savefig(svg, metadata={"Date": None})
    svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--ledger", type=Path, default=HERE / "results" / "squared_selection_resources.json.gz"
    )
    parser.add_argument("--output", type=Path, default=HERE / "results")
    args = parser.parse_args()
    plot(json.loads(gzip.decompress(args.ledger.read_bytes())), args.output)
