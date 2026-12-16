"""Standard-library audit of external-kernel sampling and full-job resource records.

No actor, GMP, MPFR, NumPy or benchmark module is imported. CDF envelopes and
canonical coordinates are checked by the existing independent rational proof
code. Timings/RSS are observations; their summaries and identities are checked.
"""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import sys
from fractions import Fraction as Q
from pathlib import Path

from verify_hybrid import cutoff_bounds, geometry_bounds
from verify_lazy import expected_regret_interval, verify

MODES = (
    ("dyadic_eager", False, "dyadic"),
    ("gmp_exact_eager", False, "gmp_exact"),
    ("mpfr_eager", False, "mpfr"),
    ("mpfr_lazy", True, "mpfr"),
    ("mpfr_envelope_eager", False, "mpfr_envelope"),
)


def encoded(value: object) -> bytes:
    """The documented canonical JSON proof representation."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def duration(value: object) -> bool:
    """An observational duration must be finite and nonnegative."""
    return type(value) in (int, float) and math.isfinite(value) and value >= 0


def check_cold(
    data: dict, actor: dict, audit: dict, expected: dict, budgets: dict, cold: dict, wall: float
) -> None:
    """Check a complete fresh-process proof and its observational resource record."""
    if cold["audit"] != audit:
        raise ValueError("incorrect cold/warm trace-audit identity")
    phases = cold["phases_seconds"]
    if not all(duration(v) for v in phases.values()) or not duration(cold["worker_seconds"]):
        raise ValueError("invalid fresh-process timing phases")
    if abs(sum(phases.values()) - cold["worker_seconds"]) > 1e-6:
        raise ValueError("fresh-process phase durations do not cover the worker")
    if not duration(wall) or wall < cold["worker_seconds"]:
        raise ValueError("complete process timing excludes worker time")
    if type(cold["peak_process_rss_bytes"]) is not int or cold["peak_process_rss_bytes"] <= 0:
        raise ValueError("invalid native process RSS observation")
    if cold["memory_source"] != "/proc/self/status after proof serialization":
        raise ValueError("RSS is not measured in the current executable's address space")
    current = cold["resident_after_serialization_bytes"]
    if type(current) is not int or not 0 < current <= cold["peak_process_rss_bytes"]:
        raise ValueError("invalid current address-space RSS observation")
    if cold["budgets"] != budgets:
        raise ValueError("incorrect resource certificates")
    core = {
        "input": data,
        "actor": actor,
        "audit": audit,
        "policy": expected,
        "budgets": budgets,
    }
    payload = encoded(core)
    if (
        hashlib.sha256(encoded(actor)).hexdigest() != cold["actor_sha256"]
        or hashlib.sha256(encoded(expected)).hexdigest() != cold["policy_sha256"]
        or hashlib.sha256(payload).hexdigest() != cold["proof_sha256"]
        or len(payload) != cold["proof_json_bytes"]
    ):
        raise ValueError("incorrect complete proof size, hash or cross-process identity")


def verify_case(case: dict, cap: int) -> dict:
    """Reconstruct all mathematical certificates and check the recorded job contracts."""
    expected = expected_regret_interval(case["input"], Q(case["eta"]), cap, include_geometry=True)
    if expected != case["expected_policy_interval"]:
        raise ValueError("incorrect common expected-policy audit")
    packets = []
    for mode, lazy, arithmetic in MODES:
        row, actor = case["methods"][mode], case["methods"][mode]["actor"]
        if (
            actor["cap"],
            Q(actor["eta"]),
            actor["seed"],
            actor["lazy"],
            actor["arithmetic"],
            actor["rounded_comparisons"],
            actor["cutoff"],
        ) != (
            cap,
            Q(case["eta"]),
            case["action_seed"],
            lazy,
            arithmetic,
            False,
            cap if lazy else 0,
        ):
            raise ValueError("inconsistent external comparison mode")
        audit = verify(case["input"], actor)
        cold = row["cold"]
        if audit != row["audit"] or audit != cold["audit"]:
            raise ValueError("incorrect trace audit or cold/warm identity")
        if (
            row["mean_requested_bits_per_round"]
            != audit["requested_bits"] / case["input"]["horizon"]
        ):
            raise ValueError("incorrect bit summary")
        if not lazy:
            packets.append(actor["action_packet_hex"])
        for prefix in ("online", "verified_pipeline"):
            runs, median = row[f"{prefix}_seconds_runs3"], row[f"{prefix}_seconds_median3"]
            if (
                len(runs) != 3
                or not all(duration(v) for v in runs)
                or statistics.median(runs) != median
            ):
                raise ValueError("incorrect timing repetitions or median")
        cutoff = cap if lazy else 0
        budgets = {
            "support": cutoff_bounds(cap, cutoff, expected["max_active_support"]),
            "geometry": geometry_bounds(cap, cutoff, expected["round_geometry"]),
        }
        check_cold(
            case["input"],
            actor,
            audit,
            expected,
            budgets,
            cold,
            row["cold_complete_job_seconds_one_run"],
        )
    if len(set(packets)) != 1:
        raise ValueError("external eager arithmetic changed finite action semantics")
    return {k: v for k, v in expected.items() if k != "round_geometry"}


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for case in artifact["cases"]:
        result = verify_case(case, artifact["cap"])
        print(case["name"], json.dumps(result, sort_keys=True))
