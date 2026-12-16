"""Shared-draw baseline against fresh eager/lazy MPFR on unchanged inputs.

The contract is expected external regret on oblivious full-information input.
Shared and fresh trajectories need not agree. Three rotated warm, verified,
and complete fresh-process runs are retained, including all proof costs.
"""

from __future__ import annotations

import hashlib
import json
import platform
import statistics
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path

from benchmark_mpfr import encoded, fresh_job

MODES = ("fresh_eager", "fresh_lazy", "shared")


def run() -> dict:
    """Use exactly the cycle-7 inputs, rates, bit cap, and action seeds."""
    import gmpy2 as g
    import numpy as np
    from lazy_learning import run_implicit
    from shared_learning import run_shared
    from verify_lazy import verify as verify_fresh
    from verify_learning import decode_losses
    from verify_shared import verify as verify_one_time

    source = Path(__file__).parent / "results" / "hybrid_frontiers.json"
    source_bytes = source.read_bytes()
    previous = json.loads(source_bytes)
    cap, cases = previous["cap"], []
    with tempfile.TemporaryDirectory(prefix="optimization-shared-") as temporary:
        for original in previous["cases"]:
            case = {k: original[k] for k in ("name", "input", "eta", "action_seed")}
            data, eta, seed = case["input"], Q(case["eta"]), case["action_seed"]
            losses = np.array(decode_losses(data), dtype=np.uint16)
            case["expected_policy_interval"] = original["expected_policy_interval"]

            def actor_for(mode: str, losses=losses, data=data, eta=eta, seed=seed) -> dict:
                if mode == "shared":
                    return run_shared(losses, data["scale"], eta, cap, seed)
                return run_implicit(
                    losses,
                    data["scale"],
                    eta,
                    cap,
                    seed,
                    lazy=mode == "fresh_lazy",
                    rounded=False,
                    arithmetic="mpfr",
                )

            actors = {}
            elapsed = {name: [] for name in MODES}
            pipelines = {name: [] for name in MODES}
            cold_runs = {name: [] for name in MODES}
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(MODES)
                for mode in MODES[offset:] + MODES[:offset]:
                    before = time.perf_counter()
                    actor = actor_for(mode)
                    elapsed[mode].append(time.perf_counter() - before)
                    actors[mode] = actor
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(MODES)
                for mode in MODES[offset:] + MODES[:offset]:
                    before = time.perf_counter()
                    actor = actor_for(mode)
                    auditor = verify_one_time if mode == "shared" else verify_fresh
                    auditor(data, actor)
                    pipelines[mode].append(time.perf_counter() - before)
                    if actor != actors[mode]:
                        raise AssertionError("verified pipeline changed the actor")
            for repeat in range(3):
                offset = (repeat + len(cases)) % len(MODES)
                for mode in MODES[offset:] + MODES[:offset]:
                    cold, wall = fresh_job(
                        case, cap, mode == "fresh_lazy", "mpfr", temporary, shared=mode == "shared"
                    )
                    if cold["actor_sha256"] != hashlib.sha256(encoded(actors[mode])).hexdigest():
                        raise AssertionError("cold and warm actors disagree")
                    if (
                        cold["policy_sha256"]
                        != hashlib.sha256(encoded(case["expected_policy_interval"])).hexdigest()
                    ):
                        raise AssertionError("oblivious expected-policy audit changed")
                    cold_runs[mode].append({"wall_seconds": wall, "worker": cold})
            case["methods"] = {}
            for mode in MODES:
                actor = actors[mode]
                case["methods"][mode] = {
                    "actor": actor,
                    "audit": cold_runs[mode][0]["worker"]["audit"],
                    "online_seconds_runs3": elapsed[mode],
                    "online_seconds_median3": statistics.median(elapsed[mode]),
                    "verified_pipeline_seconds_runs3": pipelines[mode],
                    "verified_pipeline_seconds_median3": statistics.median(pipelines[mode]),
                    "cold_runs3": cold_runs[mode],
                    "cold_complete_job_seconds_median3": statistics.median(
                        row["wall_seconds"] for row in cold_runs[mode]
                    ),
                }
            cases.append(case)
            print(
                case["name"],
                {
                    mode: (
                        round(case["methods"][mode]["online_seconds_median3"] * 1000, 3),
                        round(case["methods"][mode]["cold_complete_job_seconds_median3"], 3),
                    )
                    for mode in MODES
                },
                flush=True,
            )
    return {
        "date": "2026-12-16",
        "base_research_commit": "ade5955",
        "source_cases_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "python": platform.python_version(),
        "numpy": np.__version__,
        "gmpy2": g.version(),
        "gmp": g.mp_version(),
        "mpfr": g.mpfr_version(),
        "platform": platform.platform(),
        "cpu_model": next(
            (
                line.split(":", 1)[1].strip()
                for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")
            ),
            "unknown",
        ),
        "cap": cap,
        "accuracy_contract": "expected external regret on oblivious full-information losses",
        "online_scope": "three rotated warm runs including certificates and counters",
        "pipeline_scope": "three rotated warm actor plus independent trace-audit runs",
        "cold_scope": (
            "three rotated fresh processes per method/case; parent input staging, interpreter, "
            "imports, decode, actor, trace and common policy/resource audits, serialization/hashes"
        ),
        "memory_scope": "current-executable /proc/self/status VmHWM after proof serialization",
        "randomness_scope": (
            "requested ideal bits and generated seeded PRNG words counted separately"
        ),
        "risk_scope": "shared actions are correlated; no adaptive or high-probability equivalence",
        "timing_limitations": (
            "shared virtualized host; no CPU pinning or isolation; no concurrent local "
            "proof builds or audits during this final timing run; no confidence intervals"
        ),
        "cases": cases,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "shared_frontiers.json"
    target.write_text(json.dumps(run(), indent=2) + "\n")
