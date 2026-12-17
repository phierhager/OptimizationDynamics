"""Complete jobs for direct, uniform and gap-separated numerical precision."""

from __future__ import annotations

import datetime as dt
import gzip
import hashlib
import json
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

from benchmark_gaussian import encoded
from benchmark_projection import source_hashes as earlier_hashes
from physical_precision import solve as solve_direct
from selection_cases import POLICIES, make_case
from selection_precision import solve
from verify_selection_precision import verify_any

HERE = Path(__file__).resolve().parent
NEW_SOURCES = (
    "runner_paths.py",
    "verify_runner.py",
    "selection_precision.py",
    "verify_selection_precision.py",
    "physical_precision.py",
    "verify_physical.py",
    "selection_cases.py",
    "benchmark_selection.py",
)
FORMAL_FILES = (
    *(
        f"OptimizationDynamics/ForMathlib/NumberTheory/GaussianInt/{name}.lean"
        for name in ("Content", "Height", "HeightBudget", "Gram")
    ),
    "OptimizationDynamics/Complexity/Certificates/TwoCover.lean",
    "OptimizationDynamics/Complexity/Precision/RunnerIsolation.lean",
)


def source_hashes() -> dict:
    return {
        **earlier_hashes(),
        **{
            f"spectral_precision/{name}": hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in NEW_SOURCES
        },
    }


def formal_hashes() -> dict:
    return {
        name: hashlib.sha256((HERE.parent.parent / name).read_bytes()).hexdigest()
        for name in FORMAL_FILES
    }


def worker(index: int, method: str) -> dict:
    start = time.perf_counter()
    instance, epsilon = make_case(index)
    staged = time.perf_counter()
    certificate = (
        solve_direct(instance, epsilon)
        if method == "direct-physical"
        else solve(instance, epsilon, method)
    )
    constructed = time.perf_counter()
    audit = verify_any(certificate)
    checked = time.perf_counter()
    proof = encoded({"case": certificate, "audit": audit})
    digest = hashlib.sha256(proof).hexdigest()
    serialized = time.perf_counter()
    memory = dict(
        line.split(":", 1)
        for line in Path("/proc/self/status").read_text().splitlines()
        if ":" in line
    )
    return {
        "case": certificate,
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
    hashes, formal = source_hashes(), formal_hashes()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    paths = [*(f"research/{name}" for name in hashes), *formal]
    subprocess.run(
        ["git", "ls-files", "--error-unmatch", "--", *paths],
        cwd=HERE.parent.parent,
        check=True,
        stdout=subprocess.DEVNULL,
    )
    subprocess.run(
        ["git", "diff", "--exit-code", "HEAD", "--", *paths],
        cwd=HERE.parent.parent,
        check=True,
        stdout=subprocess.DEVNULL,
    )
    measurements = []
    for index in range(7):
        instance, epsilon = make_case(index)
        methods = {method: [] for method in POLICIES}
        for repetition in range(3):
            for method in POLICIES[repetition:] + POLICIES[:repetition]:
                start = time.perf_counter()
                process = subprocess.run(
                    [sys.executable, str(Path(__file__)), "--worker", str(index), method],
                    capture_output=True,
                    check=True,
                    timeout=300,
                )
                wall = time.perf_counter() - start
                if process.stderr:
                    raise RuntimeError(process.stderr.decode())
                result = json.loads(process.stdout)
                if verify_any(result["case"]) != result["audit"]:
                    raise ArithmeticError("parent separated-selection audit mismatch")
                methods[method].append(
                    {
                        "wall_seconds": wall,
                        "worker_output_bytes": len(process.stdout),
                        "worker": result,
                    }
                )
                print(
                    f"case {index + 1}/7, repetition {repetition + 1}/3, {method}: {wall:.4f}s",
                    file=sys.stderr,
                    flush=True,
                )
        measurements.append(
            {
                "name": instance["name"],
                "instance": instance,
                "epsilon": str(epsilon),
                "receivers": len(instance["points"]),
                "configurations": {
                    method: {
                        "runs3": jobs,
                        "wall_seconds_median3": statistics.median(j["wall_seconds"] for j in jobs),
                        "sampled_hwm_bytes_median3": statistics.median(
                            j["worker"]["sampled_executable_hwm_bytes"] for j in jobs
                        ),
                    }
                    for method, jobs in methods.items()
                },
            }
        )
    if source_hashes() != hashes or formal_hashes() != formal:
        raise RuntimeError("experiment sources changed during measurement")
    return {
        "protocol": "selection-precision-resources-v1",
        "date": dt.datetime.now(dt.UTC).date().isoformat(),
        "base_source_commit": commit,
        "implementation_sha256": hashes,
        "formal_support_sha256": formal,
        "scope": "same geometry and compact path certificates; direct physical root reuse, normalized uniform one/two-best, 8-bit trial and 60-bit-cost-word adaptive gap selection; common-scale, tie and Pell controls",
        "setup_scope": "installation/Lean setup excluded; imports, generation, normalization, projection, every attempted solve, numeric evaluation, compact cost reconstruction, independent checking and serialization included; parent re-audits and archival gzip excluded",
        "hardware": {"platform": platform.platform(), "python": sys.version},
        "policy_order": list(POLICIES),
        "run_order": [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(int(sys.argv[2]), sys.argv[3])))
    else:
        target = HERE / "results" / "selection_precision_resources.json.gz"
        target.write_bytes(gzip.compress((json.dumps(run(), indent=2) + "\n").encode(), mtime=0))
