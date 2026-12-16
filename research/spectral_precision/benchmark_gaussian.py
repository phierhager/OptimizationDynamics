"""Matched complete-job measurements of Gaussian frames and orientation controls."""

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

from gaussian_cases import POLICIES, make_case
from gaussian_oracle import oriented_uniform, solve
from precision_oracle import solve as legacy_solve
from verify_gaussian import verify_any

HERE = Path(__file__).resolve().parent
LOCAL = (
    "gaussian_frames.py",
    "gaussian_oracle.py",
    "verify_gaussian.py",
    "gaussian_cases.py",
    "benchmark_gaussian.py",
    "placements.py",
    "cases.py",
    "precision_oracle.py",
    "verify_precision.py",
)
CORE = ("grid.py", "frontier.py", "instances.py", "verify_frontier.py", "benchmark.py")


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def source_hashes() -> dict:
    paths = [
        *(f"spectral_precision/{name}" for name in LOCAL),
        *(f"spectral_frontier/{name}" for name in CORE),
    ]
    return {name: hashlib.sha256((HERE.parent / name).read_bytes()).hexdigest() for name in paths}


def worker(index: int, method: str) -> dict:
    start = time.perf_counter()
    instance, epsilon = make_case(index)
    staged = time.perf_counter()
    if method in ("uniform", "witness"):
        certificate = legacy_solve(instance, epsilon, method)
    elif method == "oriented-uniform":
        certificate = oriented_uniform(instance, epsilon)
    else:
        certificate = solve(instance, epsilon, method)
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
    hashes = source_hashes()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    paths = [f"research/{name}" for name in hashes]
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
            # Cyclic order is fixed before timing and retained in the ledger.
            order = POLICIES[repetition:] + POLICIES[:repetition]
            for method in order:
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
                    raise ArithmeticError("parent independent audit mismatch")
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
    if source_hashes() != hashes:
        raise RuntimeError("benchmark sources changed during measurement")
    return {
        "protocol": "gaussian-quota-resources-v1",
        "date": dt.datetime.now(dt.UTC).date().isoformat(),
        "base_source_commit": commit,
        "scope": "fixed quota engine; two anchor conventions, two sizes, negative recognition cases; raw precision and orientation-aware controls",
        "setup_scope": "installation/Lean setup excluded; imports, generation, arithmetic recognition, all queries, orientation, output precision, audit and serialization included; parent re-audits excluded",
        "hardware": {"platform": platform.platform(), "python": sys.version},
        "policy_order": list(POLICIES),
        "run_order": [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "implementation_sha256": hashes,
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(int(sys.argv[2]), sys.argv[3])))
    else:
        target = HERE / "results" / "gaussian_resources.json.gz"
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(gzip.compress((json.dumps(run(), indent=2) + "\n").encode(), mtime=0))
