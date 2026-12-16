"""Complete-job interval certificates: an explicit construction versus two LPs."""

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

from benchmark_causal_pep import encoded, memory

CONFIGURATIONS = {
    "periodic": {},
    "weights_tight": {"representation": "weights", "tolerance": 1e-9},
    "prefix_default": {"representation": "prefix", "tolerance": 1e-7},
}


def worker(path: Path) -> None:
    started = time.perf_counter()
    from causal_pep import solve
    from periodic_pep import construct
    from verify_causal_pep import verify_case

    imported = time.perf_counter()
    spec = json.loads(path.read_text())
    try:
        case = (
            construct(spec["horizon"])
            if spec["method"] == "periodic"
            else solve(spec["horizon"], spec["representation"], spec["tolerance"])
        )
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
                    "phases_seconds": {
                        "imports": imported - started,
                        "rejected_attempt": rejected - imported,
                    },
                    "worker_seconds": rejected - started,
                    "peak_process_rss_bytes": rss["VmHWM"],
                    "resident_bytes": rss["VmRSS"],
                    "memory_source": "/proc/self/status after exact certificate rejection",
                }
            )
        )
        return
    proposed = time.perf_counter()
    audit = verify_case(case)
    from fractions import Fraction as Q

    if Q(case["upper"]) - Q(case["lower"]) > Q(spec["epsilon"]):
        raise ArithmeticError("constructed proof missed the predeclared interval contract")
    audited = time.perf_counter()
    case = {k: v for k, v in case.items() if k != "seconds"}
    payload = encoded({"case": case, "audit": audit})
    digest = hashlib.sha256(payload).hexdigest()
    serialized = time.perf_counter()
    rss = memory()
    print(
        json.dumps(
            {
                "status": "certified",
                "case": case,
                "audit": audit,
                "proof_sha256": digest,
                "proof_json_bytes": len(payload),
                "peak_process_rss_bytes": rss["VmHWM"],
                "resident_bytes": rss["VmRSS"],
                "memory_source": "/proc/self/status after proof serialization",
                "worker_seconds": serialized - started,
                "phases_seconds": {
                    "imports": imported - started,
                    "construction_and_exact_checks": proposed - imported,
                    "independent_audit": audited - proposed,
                    "serialization_and_hash": serialized - audited,
                },
            }
        )
    )


def run() -> dict:
    from fractions import Fraction as Q

    import numpy as np
    import scipy

    names = list(CONFIGURATIONS)
    measurements = []
    with tempfile.TemporaryDirectory(prefix="optimization-periodic-pep-") as directory:
        path = Path(directory) / "job.json"
        for horizon in (16, 24, 32):
            epsilon = str(Q(1, 2 ** max(0, (horizon - 2) // 3)))
            jobs, proofs = {name: [] for name in names}, {}
            for repeat in range(3):
                offset = (repeat + len(measurements)) % len(names)
                for name in names[offset:] + names[:offset]:
                    started = time.perf_counter()
                    path.write_text(
                        json.dumps(
                            {
                                "method": name,
                                "horizon": horizon,
                                "epsilon": epsilon,
                                **CONFIGURATIONS[name],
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
                    wall = time.perf_counter() - started
                    if record["status"] == "certified":
                        case = record.pop("case")
                        if name in proofs and proofs[name] != case:
                            raise ArithmeticError("repeated certificate changed")
                        proofs[name] = case
                    jobs[name].append({"wall_seconds": wall, "worker": record})
            row = {
                "horizon": horizon,
                "epsilon": epsilon,
                "configurations": {
                    name: {
                        "parameters": CONFIGURATIONS[name],
                        "case": proofs.get(name),
                        "runs3": jobs[name],
                        "cold_seconds_median3": statistics.median(
                            job["wall_seconds"] for job in jobs[name]
                        ),
                    }
                    for name in names
                },
            }
            measurements.append(row)
            print(
                horizon,
                epsilon,
                {
                    name: round(x["cold_seconds_median3"], 4)
                    for name, x in row["configurations"].items()
                },
                flush=True,
            )
    sources = (
        "causal_pep.py",
        "verify_causal_pep.py",
        "benchmark_causal_pep.py",
        "periodic_pep.py",
        "benchmark_periodic_pep.py",
        "verify_periodic_pep.py",
    )
    root = Path(__file__).parent
    return {
        "date": "2026-12-16",
        "base_research_commit": "6f38976",
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "platform": platform.platform(),
        "cpu_model": next(
            (
                line.split(":", 1)[1].strip()
                for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")
            ),
            "unknown",
        ),
        "contract": "a valid minimax interval of width at most the predeclared epsilon",
        "accuracy_scope": (
            "LPs often return a stronger exact value; periodic intervals are not exact"
        ),
        "time_scope": (
            "fresh process, imports, staging, construction, audit, serialization and capture"
        ),
        "memory_scope": "current-executable VmHWM sampled after proof serialization or rejection",
        "limitations": (
            "shared virtual host, three rotated runs, no isolation or confidence intervals"
        ),
        "timing_conditions": "no concurrent local proof builds or audits during final timing jobs",
        "implementation_sha256": {
            name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in sources
        },
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        worker(Path(sys.argv[2]))
    else:
        target = Path(__file__).parent / "results" / "periodic_pep_resources.json"
        target.write_text(json.dumps(run(), indent=2) + "\n")
