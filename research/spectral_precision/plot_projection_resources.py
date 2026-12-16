"""Plot admitted full-job, proof-size and bit-height controls under complex scaling."""

from __future__ import annotations

import argparse
import gzip
import json
import os
import tempfile
from pathlib import Path

from audit_projection_resources import POLICIES, audit_ledger

HERE = Path(__file__).resolve().parent
LABELS = (
    "Oriented distance",
    "Joint Gaussian",
    "Projected distance",
    "Projected real gcd",
    "Projected Gaussian",
    "Projected signed Gram",
)


def plot(ledger: dict, target: Path, preview: Path | None = None) -> None:
    audit_ledger(ledger)
    os.environ.setdefault(
        "MPLCONFIGDIR", str(Path(tempfile.gettempdir()) / "optimizationdynamics-matplotlib")
    )
    import matplotlib as mpl

    mpl.use("Agg")
    from matplotlib import pyplot as plt

    mpl.rcParams.update(
        {
            "svg.hashsalt": "projected-gram-resources-v1",
            "svg.fonttype": "none",
            "font.family": "DejaVu Sans",
            "font.size": 9,
        }
    )
    rows = ledger["measurements"][4:7]
    exponents = (128, 512, 2048)
    fig, axes = plt.subplots(1, 3, figsize=(13.5, 5.4))
    fig.subplots_adjust(left=0.06, right=0.985, top=0.78, bottom=0.30, wspace=0.33)
    fig.suptitle("Matched quota work under growing common complex factors", fontsize=14, y=0.97)
    fig.text(
        0.5,
        0.90,
        "32 sites, 31 receivers, one root, 4,960 labels and absolute tolerance 1/64 in every control",
        ha="center",
        fontsize=10,
    )
    colors = ("#777777", "#CC79A7", "#E69F00", "#009E73", "#0072B2", "#D55E00")
    markers = ("s", "^", "o", "D", "P", "X")
    for ax, title, ylabel in zip(
        axes,
        ("Complete worker", "Certificate and audit", "Transient checker coordinates"),
        ("Wall seconds, median of three", "Full proof JSON (KiB)", "Maximum coordinate bit height"),
        strict=True,
    ):
        ax.set_title(title, fontsize=11, pad=12)
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(axis="y", alpha=0.18)
        ax.set_axisbelow(True)
        ax.set_yscale("log")
        ax.set_xscale("log", base=2)
        ax.set_ylabel(ylabel)
        ax.set_xticks(exponents, ("128", "512", "2048"))
        ax.set_xlabel("Added factor exponent L (log scale)")
    for i, method in enumerate(POLICIES):
        configs = [row["configurations"][method] for row in rows]
        reports = [c["runs3"][0]["worker"]["audit"] for c in configs]
        medians = [c["wall_seconds_median3"] for c in configs]
        lows = [
            m - min(r["wall_seconds"] for r in c["runs3"])
            for m, c in zip(medians, configs, strict=True)
        ]
        highs = [
            max(r["wall_seconds"] for r in c["runs3"]) - m
            for m, c in zip(medians, configs, strict=True)
        ]
        style = {
            "color": colors[i],
            "marker": markers[i],
            "linestyle": "--" if i < 2 else "-",
            "markersize": 5,
            "linewidth": 1.2,
        }
        axes[0].errorbar(
            exponents, medians, yerr=[lows, highs], capsize=2, label=LABELS[i], **style
        )
        axes[1].plot(
            exponents,
            [c["runs3"][0]["worker"]["proof_json_bytes"] / 1024 for c in configs],
            **style,
        )
        axes[2].plot(exponents, [r["verification_coordinate_bits"] for r in reports], **style)
    for ax in axes:
        ax.set_xlim(exponents[0] / 1.15, exponents[-1] * 1.15)
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(
        handles,
        labels,
        loc="lower center",
        bbox_to_anchor=(0.5, 0.105),
        ncol=3,
        frameon=False,
        fontsize=9,
    )
    fig.text(
        0.5,
        0.065,
        "Bars show observed timing ranges, not confidence intervals. All methods certify exact quota selections.",
        ha="center",
        fontsize=8,
    )
    fig.text(
        0.5,
        0.025,
        "Input and numerical-output bit heights still grow with L. Synthetic shared-host observations; setup excluded.",
        ha="center",
        fontsize=8,
    )
    target.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(
        target,
        metadata={
            "Date": None,
            "Description": "Audited projected-gram-resources-v1, matched 32-site complex-scale controls",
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
    ledger = json.loads(
        gzip.decompress((HERE / "results" / "projected_gram_resources.json.gz").read_bytes())
    )
    plot(ledger, HERE / "figures" / "projected_gram_resources.svg", args.preview)
