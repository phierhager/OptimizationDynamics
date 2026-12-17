"""Cold complete-optimizer comparison of cached root-evaluation backends."""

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
from benchmark_squared import FORMAL_FILES as EARLIER_FORMAL
from benchmark_squared import source_hashes as earlier_sources
from gaussian_oracle import solve as shared_scalar
from robust_precision import solve
from root_evaluation_cases import CASE_COUNT, POLICIES, SHARED_POLICIES, make_case, policies_for
from verify_gaussian import verify_any as verify_shared
from verify_robust_precision import verify_any

HERE = Path(__file__).resolve().parent
FORMAL_FILES = (
    *EARLIER_FORMAL,
    "OptimizationDynamics/Complexity/Precision/ResidualRoot.lean",
    "OptimizationDynamics/Complexity/Precision/RootProductSeed.lean",
)


def source_hashes() -> dict:
    """Bind the earlier shared solver and each new executable dependency."""
    return {
        **earlier_sources(),
        **{
            f"spectral_precision/{name}": hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in (
                "root_evaluation.py",
                "verify_root_evaluation.py",
                "root_evaluation_cases.py",
                "benchmark_root_evaluation.py",
            )
        },
    }


def formal_hashes() -> dict:
    """Bind component guarantees separately from executable evidence."""
    return {
        p: hashlib.sha256((HERE.parent.parent / p).read_bytes()).hexdigest() for p in FORMAL_FILES
    }


def worker(index: int, method: str) -> dict:
    """Include generation, lazy native setup, admission and full proof serialization."""
    start = time.perf_counter()
    instance, epsilon = make_case(index)
    staged = time.perf_counter()
    if method in SHARED_POLICIES:
        certificate = shared_scalar(instance, epsilon, method.removeprefix("gaussian-"))
    elif ":" in method:
        backend, decision = method.split(":", 1)
        certificate = solve(instance, epsilon, decision, root_method=backend)
    else:
        certificate = solve(instance, epsilon, method)
    constructed = time.perf_counter()
    audit = verify_shared(certificate) if method in SHARED_POLICIES else verify_any(certificate)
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
    """Keep all sixteen predeclared inputs and three rotated fresh repetitions."""
    import gmpy2  # noqa: PLC0415 — parent version record; workers import lazily.

    sources, formal = source_hashes(), formal_hashes()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    paths = [*(f"research/{p}" for p in sources), *formal]
    for args in (
        ["git", "ls-files", "--error-unmatch", "--", *paths],
        ["git", "diff", "--exit-code", "HEAD", "--", *paths],
    ):
        subprocess.run(args, cwd=HERE.parent.parent, check=True, stdout=subprocess.DEVNULL)
    measurements = []
    for index in range(CASE_COUNT):
        instance, epsilon = make_case(index)
        policies = policies_for(index)
        runs = {method: [] for method in policies}
        payloads, fingerprints, orders = {}, {}, []
        for repetition in range(3):
            offset = (index + 2 * repetition) % len(policies)
            order = policies[offset:] + policies[:offset]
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
                    admitted = (
                        verify_shared(payload["case"])
                        if method in SHARED_POLICIES
                        else verify_any(payload["case"])
                    )
                    if admitted != payload["audit"]:
                        raise ArithmeticError("parent root-evaluation admission differs")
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
                    f"case {index + 1}/{CASE_COUNT}, repetition {repetition + 1}/3, "
                    f"{method}: {wall:.4f}s",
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
        "protocol": "root-evaluation-resources-v1",
        "date": dt.datetime.now(dt.UTC).date().isoformat(),
        "base_source_commit": commit,
        "implementation_sha256": sources,
        "formal_support_sha256": formal,
        "scope": (
            "same normalized path optimizer and cached unique roots; two uninstrumented "
            "legacy controls and six versioned GMP/provider configurations; twelve earlier "
            "inputs plus two shared-square-factor placements at two tolerances; both earlier "
            "Gaussian shared-scalar routes retained on the two cap-compatible controls"
        ),
        "setup_scope": (
            "installation/Lean setup excluded; interpreter/imports, generation, normalization, "
            "canonical coordinate seed discovery, lazy native setup and conversions, all "
            "solves/screens, numerical output, independent admission, full serialization/hash "
            "and stdout transport included; parent admission and archival sharing/gzip excluded"
        ),
        "archive_scope": (
            "one deterministic proof per configuration; three full reconstructable worker "
            "receipts; complete proof serialized in every worker"
        ),
        "hardware": {
            "platform": platform.platform(),
            "python": sys.version,
            "gmpy2": gmpy2.version(),
            "gmp": gmpy2.mp_version(),
        },
        "policy_order": list(POLICIES),
        "shared_scalar_policy_order": list(SHARED_POLICIES),
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        print(json.dumps(worker(int(sys.argv[2]), sys.argv[3])))
    else:
        target = HERE / "results" / "root_evaluation_resources.json.gz"
        if target.exists():
            raise FileExistsError("refusing to overwrite an existing measurement ledger")
        target.write_bytes(gzip.compress((json.dumps(run(), indent=2) + "\n").encode(), mtime=0))
