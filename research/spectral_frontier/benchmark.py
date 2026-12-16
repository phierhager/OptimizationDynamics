"""Matched all-quota polygon jobs with and without count-label dominance.

Six declared instances, three rotated fresh-process repetitions. Complete
wall time includes imports, construction, independent audit and JSON output.
The parent re-audits every result outside the per-job clock.
"""

from __future__ import annotations

import hashlib
import json
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

from frontier import solve
from instances import cases, make_case
from verify_frontier import verify

HERE = Path(__file__).resolve().parent
SOURCES = ("grid.py", "frontier.py", "instances.py", "verify_frontier.py", "benchmark.py")


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def worker(index: int, mode: str) -> dict:
    start = time.perf_counter()
    instance, epsilon = make_case(index)
    staged = time.perf_counter()
    case = solve(instance, epsilon, mode)
    constructed = time.perf_counter()
    audit = verify(case)
    checked = time.perf_counter()
    proof = encoded({"case": case, "audit": audit})
    digest = hashlib.sha256(proof).hexdigest()
    serialized = time.perf_counter()
    memory = dict(
        line.split(":", 1)
        for line in Path("/proc/self/status").read_text().splitlines()
        if ":" in line
    )
    return {
        "case": case,
        "audit": audit,
        "proof_sha256": digest,
        "proof_json_bytes": len(proof),
        "worker_seconds": serialized - start,
        "phases_seconds": {
            "instances": staged - start,
            "construction": constructed - staged,
            "independent_audit": checked - constructed,
            "serialization_and_hash": serialized - checked,
        },
        "sampled_executable_hwm_bytes": int(memory["VmHWM"].split()[0]) * 1024,
        "resident_bytes": int(memory["VmRSS"].split()[0]) * 1024,
        "memory_source": "/proc/self/status after proof serialization, before worker output",
    }


def run() -> dict:
    measurements = []
    for index, (instance, epsilon) in enumerate(cases()):
        methods = {mode: [] for mode in ("pareto", "all-labels")}
        for repetition in range(3):
            order = ("pareto", "all-labels") if repetition % 2 == 0 else ("all-labels", "pareto")
            for mode in order:
                start = time.perf_counter()
                process = subprocess.run(
                    [sys.executable, str(Path(__file__)), "--worker", str(index), mode],
                    capture_output=True,
                    check=True,
                    timeout=300,
                )
                wall = time.perf_counter() - start
                if process.stderr:
                    raise RuntimeError(process.stderr.decode())
                result = json.loads(process.stdout)
                if verify(result["case"]) != result["audit"]:
                    raise ArithmeticError("parent independent audit mismatch")
                methods[mode].append(
                    {
                        "wall_seconds": wall,
                        "worker_output_bytes": len(process.stdout),
                        "worker": result,
                    }
                )
        signatures = {
            encoded(
                {
                    "instance": job["worker"]["case"]["instance"],
                    "grid": job["worker"]["case"]["grid"],
                    "frontier": [
                        (p["up_to"], p["perimeter_units"], p["lower"], p["upper"])
                        for p in job["worker"]["case"]["profiles"]
                    ],
                }
            )
            for jobs in methods.values()
            for job in jobs
        }
        if len(signatures) != 1:
            raise ArithmeticError("methods disagree on all-quota bounds/coordinate precision")
        measurements.append(
            {
                "name": instance["name"],
                "receivers": len(instance["points"]),
                "epsilon": str(epsilon),
                "matching_all_quota_bounds": True,
                "configurations": {
                    mode: {
                        "runs3": jobs,
                        "wall_seconds_median3": statistics.median(j["wall_seconds"] for j in jobs),
                        "sampled_hwm_bytes_median3": statistics.median(
                            j["worker"]["sampled_executable_hwm_bytes"] for j in jobs
                        ),
                    }
                    for mode, jobs in methods.items()
                },
            }
        )
    return {
        "protocol": "all-quota-resources-v1",
        "date": "2026-12-16",
        "base_research_commit": "9a6e560f58360d07165246bbe1a5725931f60370",
        "scope": "classical all-quota polygon DP; Pareto dominance versus all exact-count labels",
        "setup_scope": (
            "installation/Lean setup excluded; imports, construction, audit and output included"
        ),
        "hardware": {"platform": platform.platform(), "python": sys.version},
        "implementation_sha256": {
            name: hashlib.sha256((HERE / name).read_bytes()).hexdigest() for name in SOURCES
        },
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(int(sys.argv[2]), sys.argv[3])))
    else:
        target = HERE / "results" / "frontier_resources.json"
        target.parent.mkdir(exist_ok=True)
        target.write_text(json.dumps(run(), indent=2) + "\n")
