"""Matched geometry/weight and complete bit-budget resource experiment."""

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
from benchmark_gaussian import source_hashes as earlier_hashes
from content_oracle import solve
from gaussian_cases import make_case
from gaussian_oracle import oriented_uniform
from gaussian_oracle import solve as gaussian_solve
from verify_content import verify_any

HERE = Path(__file__).resolve().parent
POLICIES = (
    "oriented-uniform",
    "primitive",
    "oriented",
    "content-raw",
    "content-oriented",
    "joint",
    "budget",
    "budget-plus-one",
)
NEW_SOURCES = (
    "content_oracle.py",
    "verify_content.py",
    "budget_frames.py",
    "verify_budget.py",
    "benchmark_content.py",
)
FORMAL_FILES = tuple(
    f"OptimizationDynamics/ForMathlib/NumberTheory/GaussianInt/{name}.lean"
    for name in ("Content", "Height", "HeightBudget")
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
    if method == "oriented-uniform":
        certificate = oriented_uniform(instance, epsilon)
    elif method in ("primitive", "oriented"):
        certificate = gaussian_solve(instance, epsilon, method)
    else:
        certificate = solve(instance, epsilon, method.removeprefix("content-"))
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
    for index in range(6):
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
                    raise ArithmeticError("parent weighted-path audit mismatch")
                methods[method].append(
                    {
                        "wall_seconds": wall,
                        "worker_output_bytes": len(process.stdout),
                        "worker": result,
                    }
                )
                print(
                    f"case {index + 1}/6, repetition {repetition + 1}/3, {method}: {wall:.4f}s",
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
        "protocol": "weighted-frame-resources-v1",
        "date": dt.datetime.now(dt.UTC).date().isoformat(),
        "base_source_commit": commit,
        "implementation_sha256": hashes,
        "formal_support_sha256": formal,
        "scope": "same path recurrence; distance-only, Gaussian, joint costs and complete coordinate-bit-budget frames; both orientations searched in budget frames",
        "setup_scope": "installation/Lean setup excluded; imports, generation, recognition, all candidates and queries, Bezout witness, scalar output, audit and serialization included; parent re-audits excluded",
        "hardware": {"platform": platform.platform(), "python": sys.version},
        "policy_order": list(POLICIES),
        "run_order": [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(int(sys.argv[2]), sys.argv[3])))
    else:
        target = HERE / "results" / "weighted_frame_resources.json.gz"
        target.write_bytes(gzip.compress((json.dumps(run(), indent=2) + "\n").encode(), mtime=0))
