"""Complete-worker comparison of interval refinement and exact two-root products."""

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
from benchmark_robust import FORMAL_FILES as EARLIER_FORMAL
from benchmark_robust import source_hashes as earlier_sources
from physical_precision import solve as physical
from robust_precision import solve as robust
from selection_precision import solve as previous
from squared_cases import POLICIES, make_case
from verify_robust_precision import verify_any

HERE = Path(__file__).resolve().parent
FORMAL_FILES = (
    *EARLIER_FORMAL,
    "OptimizationDynamics/Complexity/Certificates/RadicalOrder.lean",
    "OptimizationDynamics/Complexity/Precision/RootIntervalOrder.lean",
)


def source_hashes() -> dict:
    """Bind every imported executable source, including the historical kernels."""
    return {
        **earlier_sources(),
        **{
            f"spectral_precision/{name}": hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in ("squared_cases.py", "benchmark_squared.py")
        },
    }


def formal_hashes() -> dict:
    """Bind the unchanged support lemmas and both new formal interfaces."""
    return {
        p: hashlib.sha256((HERE.parent.parent / p).read_bytes()).hexdigest() for p in FORMAL_FILES
    }


def worker(index: int, method: str) -> dict:
    """Construct, independently admit and fully serialize one cold worker proof."""
    start = time.perf_counter()
    instance, epsilon = make_case(index)
    staged = time.perf_counter()
    if method == "direct-physical":
        certificate = physical(instance, epsilon)
    elif method in ("uniform-one", "word-gap"):
        certificate = previous(instance, epsilon, method)
    else:
        certificate = robust(instance, epsilon, method)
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
    """Retain all twelve inputs, eleven policies and three rotated cold repetitions."""
    sources, formal = source_hashes(), formal_hashes()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    paths = [*(f"research/{p}" for p in sources), *formal]
    for args in (
        ["git", "ls-files", "--error-unmatch", "--", *paths],
        ["git", "diff", "--exit-code", "HEAD", "--", *paths],
    ):
        subprocess.run(args, cwd=HERE.parent.parent, check=True, stdout=subprocess.DEVNULL)
    measurements = []
    for index in range(12):
        instance, epsilon = make_case(index)
        runs = {method: [] for method in POLICIES}
        payloads, fingerprints, orders = {}, {}, []
        for repetition in range(3):
            offset = (index + 2 * repetition) % len(POLICIES)
            order = POLICIES[offset:] + POLICIES[:offset]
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
                payload = {"case": result.pop("case"), "audit": result.pop("audit")}
                serialized = encoded(payload)
                if (
                    hashlib.sha256(serialized).hexdigest() != result["proof_sha256"]
                    or len(serialized) != result["proof_json_bytes"]
                ):
                    raise ArithmeticError("worker proof hash or byte count differs")
                if method in fingerprints:
                    if serialized != fingerprints[method]:
                        raise ArithmeticError("repetitions changed the mathematical proof")
                else:
                    if verify_any(payload["case"]) != payload["audit"]:
                        raise ArithmeticError("parent squared admission differs")
                    payloads[method], fingerprints[method] = payload, serialized
                runs[method].append(
                    {
                        "wall_seconds": wall,
                        "worker_output_bytes": len(process.stdout),
                        "worker_output_sha256": hashlib.sha256(process.stdout).hexdigest(),
                        "worker": result,
                    }
                )
                print(
                    f"case {index + 1}/12, repetition {repetition + 1}/3, {method}: {wall:.4f}s",
                    file=sys.stderr,
                    flush=True,
                )
        measurements.append(
            {
                "name": instance["name"],
                "instance": instance,
                "epsilon": str(epsilon),
                "receivers": len(instance["points"]),
                "run_order": orders,
                "configurations": {
                    method: {
                        "proof": payloads[method],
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
    if source_hashes() != sources or formal_hashes() != formal:
        raise RuntimeError("measured sources changed during execution")
    return {
        "protocol": "squared-selection-resources-v1",
        "date": dt.datetime.now(dt.UTC).date().isoformat(),
        "base_source_commit": commit,
        "implementation_sha256": sources,
        "formal_support_sha256": formal,
        "scope": (
            "same normalized geometry, compact paths and output; seven earlier controls plus "
            "three adaptive two-root policies and a one-pass exact-selection accuracy control; "
            "all refinements retained"
        ),
        "setup_scope": (
            "installation/Lean setup excluded; imports, generation, normalization, projection, "
            "all solves/screens, exact products, numerical output, independent checking and "
            "complete proof serialization included; parent admission and archival sharing/gzip "
            "excluded"
        ),
        "archive_scope": (
            "one identical proof payload per configuration and three complete reconstructable "
            "worker receipts; full proof serialized in every worker"
        ),
        "hardware": {"platform": platform.platform(), "python": sys.version},
        "policy_order": list(POLICIES),
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(int(sys.argv[2]), sys.argv[3])))
    else:
        target = HERE / "results" / "squared_selection_resources.json.gz"
        target.write_bytes(gzip.compress((json.dumps(run(), indent=2) + "\n").encode(), mtime=0))
