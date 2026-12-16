"""Matched coverage/chain graphs, with complete adaptive query costs.

Six predeclared synthetic cases, two representations and three rotated fresh
process repetitions. Both methods use the same integer max-flow backend and
the same independent arithmetic checker. All refinement attempts are charged.
"""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
import platform
import statistics
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

from instances import make
from selection import solve
from verify import verify_case

HERE = Path(__file__).resolve().parent
SOURCES = ("geometry.py", "instances.py", "selection.py", "verify.py", "benchmark.py")


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def worker(mode: str, size: int, kind: str) -> dict:
    start = time.perf_counter()
    instance = make(size, kind)
    staged = time.perf_counter()
    case = solve(instance, Q(1, 32), mode)
    constructed = time.perf_counter()
    audit = verify_case(case)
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
            "instance_generation": staged - start,
            "adaptive_construction_and_native_imports": constructed - staged,
            "independent_audit": checked - constructed,
            "serialization_and_hash": serialized - checked,
        },
        "peak_process_rss_bytes": int(memory["VmHWM"].split()[0]) * 1024,
        "resident_bytes": int(memory["VmRSS"].split()[0]) * 1024,
        "memory_source": "/proc/self/status after proof serialization",
    }


def run() -> dict:
    measurements = []
    for size in (48, 192, 512):
        for kind in ("one-cluster", "two-clusters"):
            methods = {mode: [] for mode in ("chain", "coverage")}
            for repetition in range(3):
                order = ("chain", "coverage") if repetition % 2 == 0 else ("coverage", "chain")
                for mode in order:
                    start = time.perf_counter()
                    process = subprocess.run(
                        [sys.executable, str(Path(__file__)), "--worker", mode, str(size), kind],
                        capture_output=True,
                        check=True,
                        timeout=300,
                    )
                    wall = time.perf_counter() - start
                    if process.stderr:
                        raise RuntimeError(process.stderr.decode())
                    result = json.loads(process.stdout)
                    verify_case(result["case"])
                    methods[mode].append(
                        {
                            "wall_seconds": wall,
                            "worker_output_bytes": len(process.stdout),
                            "worker": result,
                        }
                    )
            signatures = set()
            for jobs in methods.values():
                for job in jobs:
                    case = job["worker"]["case"]
                    signatures.add(
                        (
                            tuple(case["selected"]),
                            case["lower"],
                            case["upper"],
                            tuple((a["resolution"], a["capacity_bits"]) for a in case["attempts"]),
                        )
                    )
            if len(signatures) != 1:
                raise ArithmeticError(
                    "representations changed the selected set, interval or refinement schedule"
                )
            measurements.append(
                {
                    "size": size,
                    "kind": kind,
                    "epsilon": "1/32",
                    "matching_selection_bounds_and_refinements": True,
                    "configurations": {
                        mode: {
                            "runs3": jobs,
                            "wall_seconds_median3": statistics.median(
                                j["wall_seconds"] for j in jobs
                            ),
                            "peak_rss_bytes_median3": statistics.median(
                                j["worker"]["peak_process_rss_bytes"] for j in jobs
                            ),
                        }
                        for mode, jobs in methods.items()
                    },
                }
            )
    return {
        "date": "2026-12-16",
        "base_research_commit": "3d261bb",
        "scope": "matched approximate tensor-price selection; classical coverage min-cut baseline",
        "setup_scope": (
            "installation/Lean setup excluded; adaptive graph queries and native imports included"
        ),
        "hardware": {
            "platform": platform.platform(),
            "python": sys.version,
            "numpy": importlib.metadata.version("numpy"),
            "scipy": importlib.metadata.version("scipy"),
        },
        "implementation_sha256": {
            name: hashlib.sha256((HERE / name).read_bytes()).hexdigest() for name in SOURCES
        },
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(sys.argv[2], int(sys.argv[3]), sys.argv[4])))
    else:
        target = HERE / "results" / "selection_resources.json"
        target.parent.mkdir(exist_ok=True)
        target.write_text(json.dumps(run(), indent=2) + "\n")
