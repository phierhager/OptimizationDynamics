"""Complete fresh-process comparison of two LP bases and two solver tolerances."""

from __future__ import annotations

import hashlib
import json
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

CONFIGURATIONS = (
    ("weights_default", "weights", 1e-7),
    ("prefix_default", "prefix", 1e-7),
    ("weights_tight", "weights", 1e-9),
    ("prefix_tight", "prefix", 1e-9),
)


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def memory() -> dict:
    fields = {}
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith(("VmHWM:", "VmRSS:")):
            name, number = line.split(":", 1)
            fields[name] = int(number.split()[0]) * 1024
    return fields


def worker(path: Path) -> None:
    start = time.perf_counter()
    from causal_pep import solve
    from verify_causal_pep import verify_case

    imported = time.perf_counter()
    spec = json.loads(path.read_text())
    try:
        case = solve(spec["horizon"], spec["representation"], spec["tolerance"])
    except ValueError as error:
        if not str(error).startswith("rational reconstruction"):
            raise
        rejected = time.perf_counter()
        rss = memory()
        print(
            json.dumps(
                {
                    "status": "rejected",
                    "reason": str(error),
                    "worker_seconds": rejected - start,
                    "phases_seconds": {
                        "imports": imported - start,
                        "rejected_attempt": rejected - imported,
                    },
                    "peak_process_rss_bytes": rss["VmHWM"],
                    "resident_bytes": rss["VmRSS"],
                    "memory_source": "/proc/self/status after exact certificate rejection",
                }
            )
        )
        return
    proposed = time.perf_counter()
    audit = verify_case(case)
    verified = time.perf_counter()
    case = {k: v for k, v in case.items() if k != "seconds"}
    core = {"case": case, "audit": audit}
    payload = encoded(core)
    proof_hash = hashlib.sha256(payload).hexdigest()
    serialized = time.perf_counter()
    rss = memory()
    print(
        json.dumps(
            {
                "status": "certified",
                "case": case,
                "audit": audit,
                "proof_sha256": proof_hash,
                "proof_json_bytes": len(payload),
                "peak_process_rss_bytes": rss["VmHWM"],
                "resident_bytes": rss["VmRSS"],
                "memory_source": "/proc/self/status after proof serialization",
                "phases_seconds": {
                    "imports": imported - start,
                    "discovery_and_exact_reconstruction": proposed - imported,
                    "independent_audit": verified - proposed,
                    "serialization_and_hash": serialized - verified,
                },
                "worker_seconds": serialized - start,
            }
        )
    )


def run() -> dict:
    import numpy as np
    import scipy

    rows = []
    with tempfile.TemporaryDirectory(prefix="optimization-causal-pep-") as folder:
        path = Path(folder) / "job.json"
        for horizon in (8, 16, 24, 32):
            entries = {name: [] for name, _, _ in CONFIGURATIONS}
            proofs = {}
            for repeat in range(3):
                offset = (repeat + len(rows)) % len(CONFIGURATIONS)
                for name, representation, tolerance in (
                    CONFIGURATIONS[offset:] + CONFIGURATIONS[:offset]
                ):
                    before = time.perf_counter()
                    path.write_text(
                        json.dumps(
                            {
                                "horizon": horizon,
                                "representation": representation,
                                "tolerance": tolerance,
                            }
                        )
                    )
                    result = subprocess.run(
                        [sys.executable, str(Path(__file__).resolve()), "--worker", str(path)],
                        check=True,
                        capture_output=True,
                        text=True,
                    )
                    record = json.loads(result.stdout)
                    wall = time.perf_counter() - before
                    if record["status"] == "certified":
                        case = record.pop("case")
                        if name in proofs and proofs[name] != case:
                            raise ArithmeticError("repeated numerical certificate changed")
                        proofs[name] = case
                    entries[name].append({"wall_seconds": wall, "worker": record})
            row = {
                "horizon": horizon,
                "configurations": {
                    name: {
                        "representation": rep,
                        "requested_solver_tolerance": tol,
                        "case": proofs.get(name),
                        "runs3": entries[name],
                        "cold_seconds_median3": statistics.median(
                            x["wall_seconds"] for x in entries[name]
                        ),
                    }
                    for name, rep, tol in CONFIGURATIONS
                },
            }
            rows.append(row)
            print(
                horizon,
                {
                    name: (r["runs3"][0]["worker"]["status"], round(r["cold_seconds_median3"], 3))
                    for name, r in row["configurations"].items()
                },
                flush=True,
            )
    return {
        "date": "2026-12-16",
        "base_research_commit": "0cf0475",
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "platform": platform.platform(),
        "cpu_model": next(
            (
                x.split(":", 1)[1].strip()
                for x in Path("/proc/cpuinfo").read_text().splitlines()
                if x.startswith("model name")
            ),
            "unknown",
        ),
        "scope": (
            "three rotated fresh processes per configuration/horizon; interpreter, imports, "
            "LP assembly/solve, exact reconstruction, audit, serialization and parent staging"
        ),
        "precision_scope": (
            "float64 solver proposals; exact rational verification with no tolerance; "
            "10000000 denominator cap; feasibility tolerances are not arithmetic bits"
        ),
        "memory_scope": (
            "current-executable VmHWM including native libraries; not kernel-only memory"
        ),
        "timing_limitations": (
            "shared virtualized host, no CPU isolation or confidence intervals; "
            "no concurrent local proof builds or audits during final timing run"
        ),
        "implementation_sha256": {
            name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
            for name in ("causal_pep.py", "verify_causal_pep.py", "benchmark_causal_pep.py")
        },
        "measurements": rows,
    }


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--worker":
        worker(Path(sys.argv[2]))
    else:
        target = Path(__file__).parent / "results" / "causal_pep_resources.json"
        target.write_text(json.dumps(run(), indent=2) + "\n")
