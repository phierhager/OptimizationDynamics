"""Plot complete-worker times and proof sizes with every retained policy."""

from __future__ import annotations

import gzip
import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from audit_root_evaluation_resources import POLICIES, SHARED_POLICIES, audit_ledger

HERE = Path(__file__).resolve().parent


def main() -> None:
    """Use linear zero-origin axes and raw three-worker ranges, not confidence intervals."""
    data = json.loads(
        gzip.decompress((HERE / "results/root_evaluation_resources.json.gz").read_bytes())
    )
    audit_ledger(data)
    labels = ("L8", "LF", "E8", "EF", "C8", "CF", "A8", "AF", "GP", "GO")
    colors = (
        "#6c757d",
        "#adb5bd",
        "#0077b6",
        "#90c4e4",
        "#9d4edd",
        "#cfb0ee",
        "#20875b",
        "#8ed4b2",
        "#c76a20",
        "#e5b88f",
    )
    fig, axes = plt.subplots(2, 2, figsize=(12, 7), constrained_layout=True)
    for row_index, case_index in enumerate((13, 15)):
        row = data["measurements"][case_index]
        policies = [p for p in (*POLICIES, *SHARED_POLICIES) if p in row["configurations"]]
        configs = [row["configurations"][p] for p in policies]
        names, palette = labels[: len(configs)], colors[: len(configs)]
        times = [c["wall_seconds_median3"] for c in configs]
        ranges = np.array(
            [
                [
                    m - min(r["wall_seconds"] for r in c["runs3"])
                    for m, c in zip(times, configs, strict=True)
                ],
                [
                    max(r["wall_seconds"] for r in c["runs3"]) - m
                    for m, c in zip(times, configs, strict=True)
                ],
            ]
        )
        ax = axes[row_index, 0]
        ax.bar(names, times, color=palette, yerr=ranges, capsize=3)
        ax.set_ylabel("Complete wall time (seconds)")
        ax.set_title(row["name"])
        ax.set_ylim(bottom=0)
        ax = axes[row_index, 1]
        sizes = [c["runs3"][0]["worker"]["proof_json_bytes"] / (1 << 20) for c in configs]
        ax.bar(names, sizes, color=palette)
        ax.set_ylabel("Complete canonical proof (MiB)")
        ax.set_title(row["name"])
        ax.set_ylim(bottom=0)
    for ax in axes.flat:
        ax.grid(axis="y", alpha=0.2)
        ax.set_axisbelow(True)
    fig.suptitle(
        "Cached root evaluation: full optimizer and independent admission\n"
        "L: legacy; E: expanded GMP; C: coordinate residual GMP; A: arithmetic transfer GMP\n"
        "8: adaptive eight-bit start; F: full-accuracy matrix/output reuse; "
        "GP/GO: earlier shared-scalar frames\n"
        "Shared-scalar controls unavailable at fine tolerance under their existing 512-bit cap",
        fontsize=11,
    )
    fig.savefig(HERE / "results/root_evaluation_resources.png", dpi=160)
    svg = HERE / "results/root_evaluation_resources.svg"
    fig.savefig(svg, metadata={"Date": None})
    svg.write_text("\n".join(line.rstrip() for line in svg.read_text().splitlines()) + "\n")
    plt.close(fig)


if __name__ == "__main__":
    main()
