"""Measure complete numerical-root workers, including admission and literal output.

These batches isolate a numerical component; they are not optimization-solver
jobs. Earlier all-quota ledgers and their measured source closures are intact.
"""

from __future__ import annotations

import datetime as dt
import gzip
import hashlib
import importlib
import json
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

from residual_cases import make_case
from residual_roots import METHODS, solve
from verify_residual_roots import verify

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FILES = tuple(
    f"research/spectral_precision/{name}"
    for name in (
        "residual_roots.py",
        "verify_residual_roots.py",
        "residual_cases.py",
        "benchmark_residual.py",
    )
)
FORMAL = ("OptimizationDynamics/Complexity/Precision/ResidualRoot.lean",)


def encoded(value: dict) -> bytes:
    """Canonical UTF-8 proof encoding, with ordinary literal hexadecimal integers."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def hashes(paths: tuple[str, ...]) -> dict:
    """Pin the full executable source and the supporting formal interface."""
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in paths}


def worker(index: int, method: str) -> dict:
    """Construct, admit, serialize and hash one complete numerical certificate."""
    start = time.perf_counter()
    instance = make_case(index)
    staged = time.perf_counter()
    if method.endswith("-gmp") and any(
        row["remainder"] != "0" and row["bits"] > 0 for row in instance["roots"]
    ):
        importlib.import_module("gmpy2")
    native_ready = time.perf_counter()
    case = solve(instance, method)
    constructed = time.perf_counter()
    audit = verify(case)
    checked = time.perf_counter()
    payload = {"case": case, "audit": audit}
    proof = encoded(payload)
    digest = hashlib.sha256(proof).hexdigest()
    serialized = time.perf_counter()
    memory = dict(
        line.split(":", 1)
        for line in Path("/proc/self/status").read_text().splitlines()
        if ":" in line
    )
    native = sys.modules.get("gmpy2")
    return {
        "proof": payload,
        "proof_sha256": digest,
        "proof_json_bytes": len(proof),
        "worker_seconds": serialized - start,
        "phases_seconds": {
            "instances": staged - start,
            "native_setup": native_ready - staged,
            "construction": constructed - native_ready,
            "independent_audit": checked - constructed,
            "serialization_and_hash": serialized - checked,
        },
        "sampled_executable_hwm_bytes": int(memory["VmHWM"].split()[0]) * 1024,
        "resident_bytes": int(memory["VmRSS"].split()[0]) * 1024,
        "memory_source": "/proc/self/status after proof serialization, before worker output",
        "native_versions": {"gmpy2": native.version(), "gmp": native.mp_version()}
        if native
        else {},
    }


def run() -> dict:
    """Retain every policy, three rotated fresh processes and all proof bytes."""
    sources, formal = hashes(FILES), hashes(FORMAL)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    for args in (
        ["git", "ls-files", "--error-unmatch", "--", *FILES, *FORMAL],
        ["git", "diff", "--exit-code", "HEAD", "--", *FILES, *FORMAL],
    ):
        subprocess.run(args, cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    rows = []
    for index in range(9):
        instance = make_case(index)
        proofs, runs, orders = {}, {m: [] for m in METHODS}, []
        for repetition in range(3):
            offset = (index + 2 * repetition) % len(METHODS)
            order = METHODS[offset:] + METHODS[:offset]
            orders.append(list(order))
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
                proof = result.pop("proof")
                serialized = encoded(proof)
                if (
                    hashlib.sha256(serialized).hexdigest() != result["proof_sha256"]
                    or len(serialized) != result["proof_json_bytes"]
                ):
                    raise ArithmeticError("worker proof differs from its byte receipt")
                if method in proofs and encoded(proofs[method]) != serialized:
                    raise ArithmeticError("repetitions changed a numerical proof")
                if method not in proofs:
                    if verify(proof["case"]) != proof["audit"]:
                        raise ArithmeticError("parent numerical admission differs")
                    proofs[method] = proof
                runs[method].append(
                    {
                        "wall_seconds": wall,
                        "worker_output_bytes": len(process.stdout),
                        "worker_output_sha256": hashlib.sha256(process.stdout).hexdigest(),
                        "worker": result,
                    }
                )
                print(
                    f"batch {index + 1}/9, repetition {repetition + 1}/3, {method}: {wall:.6f}s",
                    file=sys.stderr,
                    flush=True,
                )
        rows.append(
            {
                "instance": instance,
                "input_sha256": hashlib.sha256(encoded(instance)).hexdigest(),
                "run_order": orders,
                "configurations": {
                    method: {
                        "proof": proofs[method],
                        "runs3": jobs,
                        "wall_seconds_median3": statistics.median(j["wall_seconds"] for j in jobs),
                        "sampled_hwm_bytes_median3": statistics.median(
                            j["worker"]["sampled_executable_hwm_bytes"] for j in jobs
                        ),
                    }
                    for method, jobs in runs.items()
                },
            }
        )
    if hashes(FILES) != sources or hashes(FORMAL) != formal:
        raise RuntimeError("numerical sources changed during measurement")
    return {
        "protocol": "near-square-resources-v1",
        "recorded_utc": dt.datetime.now(dt.UTC).isoformat(),
        "base_source_commit": commit,
        "implementation_sha256": sources,
        "formal_support_sha256": formal,
        "python_version": platform.python_version(),
        "platform": platform.platform(),
        "policies": list(METHODS),
        "measurements": rows,
    }


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--worker":
        sys.stdout.buffer.write(encoded(worker(int(sys.argv[2]), sys.argv[3])))
    elif len(sys.argv) == 1:
        target = HERE / "results" / "residual_root_resources.json.gz"
        if target.exists():
            raise FileExistsError(
                "retain existing evidence; choose a separately versioned experiment"
            )
        result = encoded(run())
        target.write_bytes(gzip.compress(result, mtime=0))
        print(json.dumps({"bytes": len(result), "sha256": hashlib.sha256(result).hexdigest()}))
    else:
        raise SystemExit("usage: benchmark_residual.py [--worker INDEX METHOD]")
