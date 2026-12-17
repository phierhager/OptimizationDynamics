"""Plot complete numerical worker costs against explicit arithmetic and sampled memory."""

from __future__ import annotations

import gzip
import json
from pathlib import Path

import matplotlib.pyplot as plt
from audit_residual_resources import audit_ledger

HERE = Path(__file__).resolve().parent
LABELS = {
    "expanded-math": "Expanded / Python",
    "expanded-gmp": "Expanded / GMP",
    "seeded-math": "Seed recovery / Python",
    "seeded-gmp": "Seed recovery / GMP",
    "structured-residual": "Supplied seed / residual",
}
COLORS = ("#64748b", "#d97706", "#9333ea", "#0891b2", "#15803d")


def main() -> None:
    """Admit the saved ledger before plotting its largest declared magnitude band."""
    ledger = json.loads(
        gzip.decompress((HERE / "results/residual_root_resources.json.gz").read_bytes())
    )
    audit_ledger(ledger)
    row = ledger["measurements"][4]
    fig, axes = plt.subplots(1, 2, figsize=(11, 4.8), layout="constrained")
    largest_time = largest_bits = largest_memory = 0.0
    for (method, label), color in zip(LABELS.items(), COLORS, strict=True):
        config = row["configurations"][method]
        audit = config["proof"]["audit"]
        times = [1000 * run["wall_seconds"] for run in config["runs3"]]
        median = 1000 * config["wall_seconds_median3"]
        memory = config["sampled_hwm_bytes_median3"] / 1e6
        memory_values = [
            run["worker"]["sampled_executable_hwm_bytes"] / 1e6 for run in config["runs3"]
        ]
        bits = audit["combined_arithmetic_bits"] / 1000
        errors = [[median - min(times)], [max(times) - median]]
        axes[0].errorbar(bits, median, yerr=errors, fmt="o", color=color, capsize=3, label=label)
        axes[1].errorbar(
            memory,
            median,
            xerr=[[memory - min(memory_values)], [max(memory_values) - memory]],
            yerr=errors,
            fmt="o",
            color=color,
            capsize=3,
        )
        largest_time = max(largest_time, *times)
        largest_bits = max(largest_bits, bits)
        largest_memory = max(largest_memory, *memory_values)
    for axis in axes:
        axis.set_ylim(0, largest_time * 1.15)
        axis.set_ylabel("Complete worker time (milliseconds)")
        axis.grid(alpha=0.2)
        axis.set_axisbelow(True)
    axes[0].set_xlim(0, largest_bits * 1.12)
    axes[0].set_xlabel("Largest named arithmetic operand (thousand bits)")
    axes[0].set_title("Explicit precision, including admission")
    axes[1].set_xlim(0, largest_memory * 1.12)
    axes[1].set_xlabel("Sampled process VmHWM (MB, decimal)")
    axes[1].set_title("Sampled process memory")
    axes[0].legend(loc="upper left", fontsize=8)
    fig.suptitle(
        "128 certified near-square roots, H = 16,384\n"
        "Medians and raw min-max ranges of three fresh workers"
    )
    for extension in ("svg", "png"):
        target = HERE / "results" / f"residual_root_resources.{extension}"
        fig.savefig(target, dpi=180)
        if extension == "svg":
            target.write_text(
                "\n".join(line.rstrip() for line in target.read_text().splitlines()) + "\n"
            )
    plt.close(fig)


if __name__ == "__main__":
    main()
