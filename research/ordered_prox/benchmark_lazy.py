"""Equal-law eager/lazy sampling with charged arithmetic and backend bits."""

from __future__ import annotations

import json
import math
import platform
import time
import tracemalloc
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from benchmark import median_time
from lazy_learning import run_implicit
from learning import loss_blob, make_losses
from verify_lazy import expected_regret_interval, verify


def workload(kind: str, n: int, horizon: int) -> tuple[np.ndarray, int]:
    """Include dense convex geometry as well as sparse/nonconvex policies."""
    if kind == "quadratic":
        scale = 2 * (n - 1)
        rows = [
            [(i - int((n - 1) * (0.5 + 0.25 * math.sin(t / 13)))) ** 2 for i in range(n)]
            for t in range(horizon)
        ]
        return np.array(rows, dtype=np.uint16), scale
    return make_losses(kind, n, horizon, 20261229), 16


def run() -> dict:
    """Record all sampler modes at the same cap and the same exact scores."""
    cap, horizon = 24, 64
    eta = Q(round(math.sqrt(8 * math.log(2) / horizon) * 2**20), 2**20)
    specifications = [
        (kind, n)
        for kind in ("alternating_reverse", "nonconvex_wells", "quadratic")
        for n in (16, 64, 256)
    ]
    specifications += [("rough_lipschitz", 256), ("moving_absolute", 1024)]
    cases = []
    for kind, n in specifications:
        losses, scale = workload(kind, n, horizon)
        data = loss_blob(losses) | {"scale": scale}
        row = {"name": f"{kind}_n{n}", "input": data, "eta": str(eta), "methods": {}}
        for method, lazy, rounded in (
            ("eager", False, False),
            ("lazy_exact", True, False),
            ("lazy_rounded", True, True),
        ):
            seconds, actor = median_time(
                lambda lazy=lazy, rounded=rounded, losses=losses, scale=scale: run_implicit(
                    losses, scale, eta, cap, 20261228, lazy=lazy, rounded=rounded
                )
            )
            before = time.perf_counter()
            checked = verify(data, actor)
            verification_seconds = time.perf_counter() - before
            tracemalloc.start()
            run_implicit(losses, scale, eta, cap, 20261228, lazy=lazy, rounded=rounded)
            _, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            row["methods"][method] = {
                "actor": actor,
                "audit": checked,
                "online_seconds_median3": seconds,
                "verifier_seconds_one_run": verification_seconds,
                "peak_traced_online_allocation_bytes_one_run": peak,
                "trace_json_bytes": len(json.dumps(actor).encode()),
                "mean_requested_bits_per_round": actor["requested_bits"] / horizon,
                "region_cdf_calls_per_round": actor["stats"]["cdf_evaluations"] / horizon,
            }
        before = time.perf_counter()
        expected = expected_regret_interval(data, eta, cap)
        row["expected_policy_interval"] = expected
        row["expected_interval_audit_seconds"] = time.perf_counter() - before
        support = expected["max_active_support"]
        row["expected_bit_bound_from_max_support"] = min(
            cap, math.ceil(math.log2(3 * (support - 1))) + 2
        )
        row["common_feedback_input_bytes"] = int(losses.nbytes)
        cases.append(row)
        print(
            row["name"],
            {
                m: (
                    round(v["mean_requested_bits_per_round"], 3),
                    round(v["online_seconds_median3"] * 1000, 3),
                )
                for m, v in row["methods"].items()
            },
            flush=True,
        )
    cpu_info = Path("/proc/cpuinfo")
    cpu_lines = cpu_info.read_text().splitlines() if cpu_info.exists() else []
    return {
        "date": "2026-12-16",
        "base_research_commit": "d0490fe",
        "python": platform.python_version(),
        "platform": platform.platform(),
        "cpu_model": next(
            (line.split(":", 1)[1].strip() for line in cpu_lines if line.startswith("model name")),
            "unknown",
        ),
        "numpy": np.__version__,
        "cap": cap,
        "scope": (
            "same implicit finite perturbation law for all modes; "
            "requested and backend-generated bits distinguished"
        ),
        "precision_scope": (
            "exact scores; CDF input rounding covered by sigmoid 1/4 Lipschitz bound"
        ),
        "timing_scope": (
            "three-run medians including certificate construction; "
            "independent audits and one-run allocation peaks separate"
        ),
        "wire_scope": "existing action-only transcript, feedback and proof transport separate",
        "literal_table_scope": (
            "8*2^cap byte count is calculated for an int64 array, "
            "not an allocated/measured baseline"
        ),
        "stats_scope": (
            "CDF calls/orders/fraction sizes instrument winning-region queries only; "
            "quantile internals are included in time and traced allocations but not those counters"
        ),
        "cases": cases,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "lazy_frontiers.json"
    target.write_text(json.dumps(run(), indent=2) + "\n")
