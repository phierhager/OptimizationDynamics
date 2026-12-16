"""Canonical-policy benchmarks with rotated timing order and exact audits."""

from __future__ import annotations

import json
import math
import platform
import statistics
import time
import tracemalloc
from fractions import Fraction as Q
from functools import partial
from pathlib import Path

import numpy as np
from lazy_learning import run_implicit
from learning import loss_blob, make_losses
from verify_hybrid import cutoff_bounds, geometry_bounds
from verify_lazy import expected_regret_interval, verify

MODES = (
    ("rational_eager", False, 0, "rational"),
    ("dyadic_eager", False, 0, "dyadic"),
    ("dyadic_lazy", True, 24, "dyadic"),
    ("dyadic_cut4", True, 4, "dyadic"),
)


def workload(kind: str, n: int, horizon: int, seed: int) -> tuple[np.ndarray, int]:
    """Keep complete uint16 numerators, including a small-amplitude dense case."""
    if kind in ("quadratic", "flat_quadratic"):
        rows = [
            [
                (i - int((n - 1) * (0.5 + 0.25 * math.sin((t + seed % 23) / 13)))) ** 2
                for i in range(n)
            ]
            for t in range(horizon)
        ]
        scale = 2 * (n - 1) * (2**16 if kind == "flat_quadratic" else 1)
        return np.array(rows, dtype=np.uint16), scale
    return make_losses(kind, n, horizon, seed), 16


def run() -> dict:
    """Compare four equal-law samplers; no runtime-based tuning or mode selection."""
    cap = 24
    specifications = [
        ("alternating_reverse", 256, 64),
        ("nonconvex_wells", 256, 64),
        ("quadratic", 256, 64),
        ("rough_lipschitz", 256, 64),
        ("moving_absolute", 1024, 64),
        ("flat_quadratic", 256, 64),
        ("nonconvex_wells", 256, 256),
        ("quadratic", 64, 256),
    ]
    cases = []
    for kind, n, horizon in specifications:
        for seed_index in range(2):
            seed = 20261231 + 17 * seed_index
            action_seed = 20261230 + 19 * seed_index
            losses, scale = workload(kind, n, horizon, seed)
            eta = Q(round(math.sqrt(8 * math.log(2) / horizon) * 2**20), 2**20)
            data = loss_blob(losses) | {"scale": scale}
            row = {
                "name": f"{kind}_n{n}_t{horizon}_s{seed_index}",
                "input": data,
                "eta": str(eta),
                "input_seed": seed,
                "action_seed": action_seed,
                "methods": {},
            }
            elapsed = {name: [] for name, *_ in MODES}
            actors = {}

            execute = partial(run_implicit, losses, scale, eta, cap, action_seed, rounded=False)

            for repeat in range(3):
                offset = (repeat + len(cases)) % len(MODES)
                order = MODES[offset:] + MODES[:offset]
                for name, lazy, cutoff, arithmetic in order:
                    start = time.perf_counter()
                    actor = execute(lazy=lazy, cutoff=cutoff, arithmetic=arithmetic)
                    elapsed[name].append(time.perf_counter() - start)
                    if name in actors and actor != actors[name]:
                        raise AssertionError("nondeterministic actor on repeated seed")
                    actors[name] = actor
            for name, lazy, cutoff, arithmetic in MODES:
                actor = actors[name]
                start = time.perf_counter()
                audited = verify(data, actor)
                audit_seconds = time.perf_counter() - start
                tracemalloc.start()
                execute(lazy=lazy, cutoff=cutoff, arithmetic=arithmetic)
                _, peak = tracemalloc.get_traced_memory()
                tracemalloc.stop()
                row["methods"][name] = {
                    "actor": actor,
                    "audit": audited,
                    "online_seconds_runs3": elapsed[name],
                    "online_seconds_median3": statistics.median(elapsed[name]),
                    "verification_seconds_one_run": audit_seconds,
                    "peak_traced_online_allocation_bytes_one_run": peak,
                    "mean_requested_bits_per_round": actor["requested_bits"] / horizon,
                    "trace_json_bytes": len(json.dumps(actor).encode()),
                }
            start = time.perf_counter()
            expected = expected_regret_interval(data, eta, cap, include_geometry=True)
            row["expected_policy_interval"] = expected
            row["expected_interval_audit_seconds"] = time.perf_counter() - start
            start = time.perf_counter()
            for name, _, cutoff, _ in MODES:
                row["methods"][name]["cutoff_tail_bounds"] = cutoff_bounds(
                    cap, cutoff, expected["max_active_support"]
                )
                row["methods"][name]["geometry_cutoff_bounds"] = geometry_bounds(
                    cap, cutoff, expected["round_geometry"]
                )
            row["resource_bound_audit_seconds"] = time.perf_counter() - start
            # The standalone verifier repeats this complete check separately.
            a, b = actors["rational_eager"], actors["dyadic_eager"]
            if a["action_packet_hex"] != b["action_packet_hex"]:
                raise AssertionError("canonical eager policy changed")
            cases.append(row)
            print(
                row["name"],
                {
                    name: (
                        round(v["mean_requested_bits_per_round"], 3),
                        round(v["online_seconds_median3"] * 1000, 3),
                    )
                    for name, v in row["methods"].items()
                },
                flush=True,
            )
    cpu_info = Path("/proc/cpuinfo")
    cpu_lines = cpu_info.read_text().splitlines() if cpu_info.exists() else []
    return {
        "date": "2026-12-16",
        "base_research_commit": "d35d413",
        "python": platform.python_version(),
        "numpy": np.__version__,
        "platform": platform.platform(),
        "cpu_model": next(
            (line.split(":", 1)[1].strip() for line in cpu_lines if line.startswith("model name")),
            "unknown",
        ),
        "cap": cap,
        "canonical_rounding_counterexample": {
            "bits": 24,
            "index": 13463174,
            "canonical_numerator": 24082563700,
            "correct_log_numerator": 24082563701,
            "log_reference_order": 40,
            "eta": "2",
            "warmup_loss_gap": str(Q(2 * 24082563700 + 1, 2**36)),
        },
        "timing_scope": "three rotated-order runs, certificates and instrumentation included",
        "setup_scope": "no literal table or training; interpreter and imports common and excluded",
        "audit_scope": (
            "independent canonical-leaf and CDF-reference checks; expected-policy intervals"
        ),
        "verification_timing_scope": (
            "one fresh invocation per saved actor with the final canonical checker; "
            "actor timing unchanged"
        ),
        "sampling_scope": (
            "two seeded streams per input family; no expected-bit confidence interval"
        ),
        "precision_scope": "exact CDF input and exact score state; directed dyadic arithmetic",
        "geometry_audit_scope": (
            "rational hull-crossing spans and conditional expected-bit bounds; "
            "derived after actor timing"
        ),
        "stats_scope": (
            "dyadic integer products and work grids include quantile CDF and region CDF calls; "
            "log-series integer products reported separately; not whole-program maximum precision"
        ),
        "cases": cases,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "hybrid_frontiers.json"
    target.write_text(json.dumps(run(), indent=2) + "\n")
