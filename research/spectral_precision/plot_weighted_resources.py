"""Render a reproducible scientific comparison from the independently audited ledger."""

from __future__ import annotations

import argparse
import gzip
import json
import os
import tempfile
from pathlib import Path

from audit_weighted_resources import POLICIES, audit_ledger

HERE = Path(__file__).resolve().parent
LABELS = (
    "Uniform + orientation",
    "Primitive Gaussian",
    "Oriented Gaussian",
    "Distance, original frame",
    "Distance, oriented frame",
    "Joint costs + frame",
    "Fixed bit budget",
    "One extra bit",
)
MARKERS = ("s", "o", "^", "D", "P", "X", "v", "*")


def plot(ledger: dict, target: Path, preview: Path | None = None) -> None:
    audit_ledger(ledger)
    os.environ.setdefault(
        "MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "optimizationdynamics-matplotlib")
    )
    import matplotlib as mpl

    mpl.use("Agg")
    from matplotlib import pyplot as plt
    from matplotlib.lines import Line2D
    from matplotlib.ticker import StrMethodFormatter

    mpl.rcParams.update(
        {
            "svg.hashsalt": "weighted-frame-resources-v1",
            "svg.fonttype": "none",
            "font.family": "DejaVu Sans",
            "font.size": 9,
        }
    )
    row = ledger["measurements"][3]
    configs = row["configurations"]
    fig, (left, right) = plt.subplots(1, 2, figsize=(12, 5.5))
    fig.subplots_adjust(left=0.075, right=0.98, top=0.85, bottom=0.29, wspace=0.30)
    fig.suptitle("Reanchored 32-site common-radical instance", fontsize=14, y=0.97)
    for ax in (left, right):
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(axis="y", alpha=0.18)
        ax.set_axisbelow(True)
    left.set_title("Fewer roots can retain more labels", fontsize=11, pad=12)
    one = configs["content-oriented"]["runs3"][0]["worker"]["audit"]
    primitive = configs["primitive"]["runs3"][0]["worker"]["audit"]
    fixed = configs["budget"]["runs3"][0]["worker"]["audit"]
    left.scatter(
        [one["frame_roots"], primitive["frame_roots"], fixed["frame_roots"]],
        [one["label_records"], primitive["label_records"], fixed["label_records"]],
        c=["#0072B2", "#E69F00", "#D55E00"],
        s=70,
        zorder=3,
    )
    left.annotate(
        "Six one-root policies\n4,960 labels; 16–23 coordinate bits",
        xy=(1, 4960),
        xytext=(1.25, 12500),
        fontsize=8.7,
        arrowprops={"arrowstyle": "-", "color": "#777777"},
    )
    left.annotate(
        "Primitive frame\n8 roots; 28,405 labels; 15 bits",
        xy=(8, 28405),
        xytext=(8.2, 33500),
        ha="right",
        fontsize=8.7,
        arrowprops={"arrowstyle": "-", "color": "#777777"},
    )
    left.annotate(
        "Fixed bit budget, with reflection\n7 roots; 44,730 labels; 15 bits",
        xy=(7, 44730),
        xytext=(8.2, 52500),
        ha="right",
        fontsize=8.7,
        arrowprops={"arrowstyle": "-", "color": "#777777"},
    )
    left.set(
        xlabel="Number of path roots", ylabel="Retained labels", xlim=(0.5, 8.7), ylim=(0, 60000)
    )
    left.set_xticks(range(1, 9))
    left.yaxis.set_major_formatter(StrMethodFormatter("{x:,.0f}"))
    right.set_title("Complete-job time and full proof size", fontsize=11, pad=12)
    colors = plt.get_cmap("tab10").colors
    handles = []
    for i, method in enumerate(POLICIES):
        configuration = configs[method]
        runs = configuration["runs3"]
        median = configuration["wall_seconds_median3"]
        lo, hi = min(r["wall_seconds"] for r in runs), max(r["wall_seconds"] for r in runs)
        kib = runs[0]["worker"]["proof_json_bytes"] / 1024
        right.errorbar(
            median,
            kib,
            xerr=[[median - lo], [hi - median]],
            marker=MARKERS[i],
            color=colors[i],
            linestyle="none",
            markersize=7,
            capsize=2,
            alpha=0.9,
        )
        handles.append(
            Line2D([], [], marker=MARKERS[i], color=colors[i], linestyle="none", markersize=7)
        )
    right.set(xlabel="Wall time (seconds), median of three", ylabel="Proof + resource audit (KiB)")
    fig.legend(
        handles,
        LABELS,
        loc="lower center",
        bbox_to_anchor=(0.5, 0.075),
        ncol=4,
        frameon=False,
        fontsize=8.6,
    )
    fig.text(
        0.5,
        0.035,
        "Same numeric tolerance: 2⁻⁸⁰. Range bars show all three observed wall times, not confidence intervals.",
        ha="center",
        fontsize=8,
    )
    fig.text(
        0.5,
        0.009,
        "The uniform control certifies approximate selections; the seven arithmetic policies also certify exact selections here.",
        ha="center",
        fontsize=8,
    )
    target.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(
        target,
        metadata={
            "Date": None,
            "Description": "Audited weighted-frame-resources-v1, 32-site reanchored input",
        },
    )
    target.write_text(
        "\n".join(line.rstrip() for line in target.read_text(encoding="utf-8").splitlines()) + "\n",
        encoding="utf-8",
    )
    if preview is not None:
        fig.savefig(preview, dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preview", type=Path)
    args = parser.parse_args()
    data = json.loads(
        gzip.decompress((HERE / "results" / "weighted_frame_resources.json.gz").read_bytes())
    )
    plot(data, HERE / "figures" / "weighted_frame_resources.svg", args.preview)
