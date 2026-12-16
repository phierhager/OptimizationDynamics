"""Standard-library audit of a minimax interval's complete-job resource records.

Mathematical cases use the unchanged generic causal-game verifier. This file
checks the interval contract and benchmark identities; time and RSS remain
observations, not mathematical conclusions.
"""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import sys
from fractions import Fraction as Q
from pathlib import Path

from verify_causal_pep import verify_case

PARAMETERS = {
    "periodic": {},
    "weights_tight": {"representation": "weights", "tolerance": 1e-9},
    "prefix_default": {"representation": "prefix", "tolerance": 1e-7},
}


def finite_duration(value: object) -> bool:
    return type(value) in (float, int) and math.isfinite(value) and value >= 0


def verify_measurement(row: dict) -> dict:
    horizon, epsilon = row["horizon"], Q(row["epsilon"])
    if type(horizon) is not int or not 1 <= horizon <= 64 or epsilon <= 0:
        raise ValueError("invalid interval problem")
    if set(row["configurations"]) != set(PARAMETERS):
        raise ValueError("incomplete interval comparison")
    lower, upper, accepted = [], [], {}
    for name, config in row["configurations"].items():
        if config["parameters"] != PARAMETERS[name]:
            raise ValueError("incorrect comparison parameters")
        case, audit = config["case"], None
        if case is not None:
            audit = verify_case(case)
            if case["horizon"] != horizon or Q(case["upper"]) - Q(case["lower"]) > epsilon:
                raise ValueError("certificate missed the requested interval accuracy")
            expected_rep = "weights" if name == "weights_tight" else "prefix"
            if case["representation"] != expected_rep:
                raise ValueError("incorrect mass basis")
            if (
                name != "periodic"
                and case["requested_solver_tolerance"] != PARAMETERS[name]["tolerance"]
            ):
                raise ValueError("incorrect requested solver tolerance")
            if name == "periodic" and case["construction"] != (
                "four periodic policies and one bilateral geometric law; no LP solve"
            ):
                raise ValueError("incorrect explicit construction record")
            lower.append(Q(case["lower"]))
            upper.append(Q(case["upper"]))
        runs = config["runs3"]
        if len(runs) != 3:
            raise ValueError("three fresh runs required")
        count = 0
        for run in runs:
            worker = run["worker"]
            phases = worker["phases_seconds"]
            if not all(
                finite_duration(x)
                for x in (run["wall_seconds"], worker["worker_seconds"], *phases.values())
            ):
                raise ValueError("invalid duration observation")
            if abs(sum(phases.values()) - worker["worker_seconds"]) > 1e-6 or (
                run["wall_seconds"] < worker["worker_seconds"]
            ):
                raise ValueError("incomplete worker timing")
            if not 0 < worker["resident_bytes"] <= worker["peak_process_rss_bytes"]:
                raise ValueError("invalid native memory observation")
            if worker["status"] == "certified":
                count += 1
                if audit is None or worker["audit"] != audit:
                    raise ValueError("incorrect mathematical audit record")
                payload = json.dumps(
                    {"case": case, "audit": audit}, sort_keys=True, separators=(",", ":")
                ).encode()
                if len(payload) != worker["proof_json_bytes"] or (
                    hashlib.sha256(payload).hexdigest() != worker["proof_sha256"]
                ):
                    raise ValueError("incorrect proof hash or size")
                if worker["memory_source"] != "/proc/self/status after proof serialization":
                    raise ValueError("incorrect native memory scope")
            elif worker["status"] == "rejected":
                if not worker["reason"] or worker["memory_source"] != (
                    "/proc/self/status after exact certificate rejection"
                ):
                    raise ValueError("incorrect rejection record")
            else:
                raise ValueError("unknown certificate status")
        if not count and case is not None:
            raise ValueError("proof has no successful recorded run")
        if statistics.median(x["wall_seconds"] for x in runs) != config["cold_seconds_median3"]:
            raise ValueError("incorrect complete-job median")
        accepted[name] = count
    if not lower or max(lower) > min(upper):
        raise ValueError("certified minimax intervals do not intersect")
    return {
        "horizon": horizon,
        "epsilon": str(epsilon),
        "certified_runs_of_three": accepted,
        "intersection": [str(max(lower)), str(min(upper))],
    }


if __name__ == "__main__":
    artifact = json.loads(Path(sys.argv[1]).read_text())
    for row in artifact["measurements"]:
        print(json.dumps(verify_measurement(row), sort_keys=True))
