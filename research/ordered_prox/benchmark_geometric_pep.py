"""Matched interval jobs plus separately observed universal-theory kernel setup."""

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

ROOT = Path(__file__).resolve().parents[2]
KERNEL_ROOTS = [
    "OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation",
    "OptimizationDynamics.Convergence.OnlineLearning.GeometricPerturbation",
    "OptimizationDynamicsTest.GeometricPerturbation",
]
PROOF_SOURCES = [
    "OptimizationDynamics/Dynamics/OnlineLearning/SharedPerturbation.lean",
    "OptimizationDynamics/Dynamics/OnlineLearning/PeriodicScalar.lean",
    "OptimizationDynamics/Dynamics/OnlineLearning/GeometricScalar.lean",
    "OptimizationDynamics/Dynamics/OnlineLearning/GeometricBellman.lean",
    "OptimizationDynamics/LowerBound/OnlineLearning/ScalarTracking.lean",
    "OptimizationDynamics/LowerBound/OnlineLearning/PeriodicPerturbation.lean",
    "OptimizationDynamics/Convergence/OnlineLearning/GeometricPerturbation.lean",
    "OptimizationDynamicsTest/GeometricPerturbation.lean",
]


def descendant_status(root_pid: int) -> list[dict]:
    """Use exposed PPid fields; this runtime omits task/*/children files."""
    statuses, children = {}, {}
    for entry in Path("/proc").iterdir():
        if not entry.name.isdecimal():
            continue
        try:
            status = (entry / "status").read_text()
            fields = dict(line.split(":", 1) for line in status.splitlines() if ":" in line)
            pid, parent = int(fields["Pid"]), int(fields["PPid"])
            statuses[pid] = fields
            children.setdefault(parent, []).append(pid)
        except (FileNotFoundError, ProcessLookupError, PermissionError, KeyError):
            pass
    pending, seen, result = [root_pid], set(), []
    while pending:
        pid = pending.pop()
        if pid in seen:
            continue
        seen.add(pid)
        if pid in statuses:
            result.append(statuses[pid])
            pending.extend(children.get(pid, []))
    return result


def worker(path: Path) -> None:
    started = time.perf_counter()
    spec = json.loads(path.read_text())
    if spec["method"] not in ("analytic", "graph"):
        raise ValueError("unsupported interval constructor")
    from fractions import Fraction as Q

    if spec["method"] == "analytic":
        from geometric_pep import construct
        from verify_geometric_pep import expand_bounds, verify_case
    else:
        from periodic_pep import construct
        from verify_causal_pep import verify_case
    imported = time.perf_counter()
    case = (
        construct(spec["horizon"], spec["accuracy_bits"])
        if spec["method"] == "analytic"
        else construct(spec["horizon"])
    )
    proposed = time.perf_counter()
    audit = verify_case(case)
    lower, upper = (
        expand_bounds(case)
        if spec["method"] == "analytic"
        else (Q(case["lower"]), Q(case["upper"]))
    )
    if upper - lower > Q(1, 2 ** spec["accuracy_bits"]):
        raise ArithmeticError("the matched job missed its width contract")
    bounds = [str(lower), str(upper)]
    audited = time.perf_counter()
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
                "bounds": bounds,
                "proof_sha256": digest,
                "proof_json_bytes": len(payload),
                "peak_process_rss_bytes": rss["VmHWM"],
                "resident_bytes": rss["VmRSS"],
                "memory_source": "/proc/self/status after proof serialization",
                "worker_seconds": serialized - started,
                "phases_seconds": {
                    "staging_and_imports": imported - started,
                    "construction": proposed - imported,
                    "independent_audit_and_small_bound_adapter": audited - proposed,
                    "serialization_and_hash": serialized - audited,
                },
            }
        )
    )


def theory_replay() -> dict:
    build_command = ["lake", "build", "--wfail", *KERNEL_ROOTS]
    build_started = time.perf_counter()
    build = subprocess.run(build_command, cwd=ROOT, capture_output=True, check=True)
    build_seconds = time.perf_counter() - build_started
    command = ["lake", "env", "leanchecker", "-v", *KERNEL_ROOTS]
    runs = []
    for repeat in range(3):
        start = time.perf_counter()
        process = subprocess.Popen(
            command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE
        )
        peak, samples, checker_pids = 0, 0, set()
        while process.poll() is None:
            if not checker_pids:
                checker_pids = {
                    int(fields["Pid"])
                    for fields in descendant_status(process.pid)
                    if fields.get("Name", "").strip() == "leanchecker"
                }
            for pid in tuple(checker_pids):
                try:
                    status = Path(f"/proc/{pid}/status").read_text()
                    fields = dict(line.split(":", 1) for line in status.splitlines() if ":" in line)
                    if fields.get("Name", "").strip() == "leanchecker" and "VmHWM" in fields:
                        peak = max(peak, int(fields["VmHWM"].split()[0]) * 1024)
                        samples += 1
                except (FileNotFoundError, ProcessLookupError):
                    checker_pids.discard(pid)
            time.sleep(0.02)
        stdout, stderr = process.communicate()
        duration = time.perf_counter() - start
        if process.returncode != 0:
            raise RuntimeError(f"kernel replay failed: {stderr.decode()}")
        if samples == 0:
            raise RuntimeError("kernel replay passed but the checker image was not sampled")
        output = stdout + stderr
        runs.append(
            {
                "wall_seconds": duration,
                "returncode": process.returncode,
                "sampled_leanchecker_vmhwm_bytes": peak,
                "memory_samples": samples,
                "output": output.decode(),
                "output_sha256": hashlib.sha256(output).hexdigest(),
            }
        )
        print("kernel replay", repeat + 1, round(duration, 3), flush=True)
    manifest = (ROOT / "lake-manifest.json").read_bytes()
    return {
        "build_validation": {
            "command": build_command,
            "wall_seconds": build_seconds,
            "returncode": build.returncode,
            "output": (build.stdout + build.stderr).decode(),
        },
        "command": command,
        "runs3": runs,
        "wall_seconds_median3": statistics.median(row["wall_seconds"] for row in runs),
        "memory_scope": "sampled VmHWM of the live leanchecker image, 20ms polling",
        "compilation_scope": (
            "cached build validation timed; clean compilation and installation not measured"
        ),
        "per_certificate_replay": False,
        "proof_source_sha256": {
            path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest() for path in PROOF_SOURCES
        },
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lake_manifest_sha256": hashlib.sha256(manifest).hexdigest(),
        "lake_manifest_text": manifest.decode(),
    }


def run() -> dict:
    import numpy as np
    import scipy

    setup = theory_replay()
    names = ["analytic", "graph"]
    measurements = []
    with tempfile.TemporaryDirectory(prefix="optimization-geometric-pep-") as directory:
        path = Path(directory) / "job.json"
        for horizon, bits in ((16, 4), (24, 7), (32, 10)):
            jobs, proofs, common_bounds = {name: [] for name in names}, {}, None
            for repeat in range(3):
                offset = (repeat + len(measurements)) % 2
                for name in names[offset:] + names[:offset]:
                    started = time.perf_counter()
                    path.write_text(
                        json.dumps(
                            {
                                "horizon": horizon,
                                "accuracy_bits": bits,
                                "method": name,
                            }
                        )
                    )
                    process = subprocess.run(
                        [sys.executable, str(Path(__file__).resolve()), "--worker", str(path)],
                        capture_output=True,
                        check=True,
                        text=True,
                    )
                    result = json.loads(process.stdout)
                    wall = time.perf_counter() - started
                    case = result.pop("case")
                    if name in proofs and proofs[name] != case:
                        raise ArithmeticError("repeated certificate changed")
                    proofs[name] = case
                    if common_bounds is not None and common_bounds != result["bounds"]:
                        raise ArithmeticError("the compared intervals are not identical")
                    common_bounds = result["bounds"]
                    jobs[name].append(
                        {
                            "wall_seconds": wall,
                            "worker_output_bytes": len(process.stdout.encode()),
                            "worker": result,
                        }
                    )
            row = {
                "horizon": horizon,
                "accuracy_bits": bits,
                "identical_bounds": common_bounds,
                "configurations": {
                    name: {
                        "case": proofs[name],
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
                {
                    name: round(row["configurations"][name]["cold_seconds_median3"], 5)
                    for name in names
                },
                flush=True,
            )
    sources = (
        "geometric_pep.py",
        "verify_geometric_pep.py",
        "benchmark_geometric_pep.py",
        "periodic_pep.py",
        "causal_pep.py",
        "verify_causal_pep.py",
        "benchmark_causal_pep.py",
    )
    return {
        "date": "2026-12-16",
        "base_research_commit": "a78868b",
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
        "contract": "identical minimax intervals and predeclared dyadic width limits",
        "time_scope": (
            "fresh process, imports, construction, independent audit, small bound adapter, "
            "serialization, staging and capture"
        ),
        "theory_scope": (
            "analytic jobs reuse fixed verified theorems; cached build check and replay "
            "are measured separately; clean compilation is not measured"
        ),
        "memory_scope": (
            "current worker VmHWM sampled after proof serialization; setup sampled separately"
        ),
        "limitations": (
            "shared virtual host, three rotated runs, no isolation/confidence intervals; "
            "no energy measurements"
        ),
        "timing_conditions": "no concurrent local proof builds or audits during final timing jobs",
        "implementation_sha256": {
            name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
            for name in sources
        },
        "universal_theory": setup,
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        worker(Path(sys.argv[2]))
    else:
        target = Path(__file__).parent / "results" / "geometric_pep_resources.json"
        target.write_text(json.dumps(run(), indent=2) + "\n")
