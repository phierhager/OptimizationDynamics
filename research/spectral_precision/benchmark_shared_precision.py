"""Complete-worker common-scalar comparison with matched fine-accuracy controls."""

from __future__ import annotations

import datetime as dt
import gzip
import hashlib
import json
import platform
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

from benchmark_root_evaluation import FORMAL_FILES as EARLIER_FORMAL
from benchmark_root_evaluation import source_hashes as earlier_sources
from complete_workers import collect, measure_worker
from gaussian_oracle import solve as legacy
from robust_precision import solve as general
from shared_cases import BASE_POLICIES, CASE_COUNT, LEGACY_POLICIES, make_case, policies_for
from shared_precision import solve
from verify_gaussian import verify_any as verify_legacy
from verify_robust_precision import verify_any as verify_general
from verify_shared_precision import verify as verify_shared

HERE = Path(__file__).resolve().parent
FORMAL_FILES = (*EARLIER_FORMAL, "OptimizationDynamics/Complexity/Precision/RationalRoot.lean")


def source_hashes() -> dict:
    """Bind the complete unchanged solver closure and the new numerical wrapper."""
    return {
        **earlier_sources(),
        **{
            f"spectral_precision/{name}": hashlib.sha256((HERE / name).read_bytes()).hexdigest()
            for name in (
                "shared_precision.py",
                "verify_shared_precision.py",
                "shared_cases.py",
                "complete_workers.py",
                "benchmark_shared_precision.py",
            )
        },
    }


def formal_hashes() -> dict:
    """Record component guarantees without implying a full program formalization."""
    return {
        p: hashlib.sha256((HERE.parent.parent / p).read_bytes()).hexdigest() for p in FORMAL_FILES
    }


def construct(instance: dict, epsilon: Q, method: str) -> dict:
    """Keep both prior exact routes and the general path comparator unchanged."""
    if method in LEGACY_POLICIES:
        return legacy(instance, epsilon, method.removeprefix("gaussian-"))
    if method == "path-arithmetic-uniform":
        return general(instance, epsilon, "squared-uniform", root_method="arithmetic-gmp")
    return solve(instance, epsilon, method)


def admit(case: dict) -> dict:
    """Use the independent checker associated with each declared protocol."""
    if case["protocol"] == "shared-scalar-selection-v1":
        return verify_shared(case)
    if case["protocol"] == "gaussian-quota-v1":
        return verify_legacy(case)
    return verify_general(case)


def run() -> dict:
    """Freeze the full cohort, including failed filters and earlier numerical routes."""
    import gmpy2  # noqa: PLC0415 — parent version record; cold workers load lazily.

    sources, formal = source_hashes(), formal_hashes()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE, text=True).strip()
    paths = [*(f"research/{p}" for p in sources), *formal]
    for command in (
        ["git", "ls-files", "--error-unmatch", "--", *paths],
        ["git", "diff", "--exit-code", "HEAD", "--", *paths],
    ):
        subprocess.run(command, cwd=HERE.parent.parent, check=True, stdout=subprocess.DEVNULL)
    measurements = collect(Path(__file__), CASE_COUNT, make_case, policies_for, admit)
    if source_hashes() != sources or formal_hashes() != formal:
        raise RuntimeError("measured sources changed during execution")
    return {
        "protocol": "shared-scalar-resources-v1",
        "date": dt.datetime.now(dt.UTC).date().isoformat(),
        "base_source_commit": commit,
        "implementation_sha256": sources,
        "formal_support_sha256": formal,
        "scope": (
            "recognized common-radical domain only; one shared scalar over the existing "
            "algebraic quota certificate, four numerical policies, unchanged general path "
            "control and both earlier exact routes where their 512-bit cap permits; all "
            "ordinary/fine/excess-accuracy, exact-scalar and zero-price inputs retained"
        ),
        "setup_scope": (
            "installation/Lean setup excluded; interpreter/imports, generation, normalization, "
            "algebraic optimization, seed discovery, lazy native setup/conversions, scalar "
            "enclosure tests including failures, output, independent admission, complete "
            "serialization/hash and stdout included; parent admission and archive sharing/gzip "
            "excluded"
        ),
        "archive_scope": (
            "one deterministic proof per configuration; three reconstructible complete workers"
        ),
        "hardware": {
            "platform": platform.platform(),
            "python": sys.version,
            "gmpy2": gmpy2.version(),
            "gmp": gmpy2.mp_version(),
        },
        "policy_order": list(BASE_POLICIES),
        "legacy_policy_order": list(LEGACY_POLICIES),
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        index, method = int(sys.argv[2]), sys.argv[3]
        print(
            json.dumps(
                measure_worker(
                    lambda: make_case(index), lambda i, e: construct(i, e, method), admit
                )
            )
        )
    else:
        target = HERE / "results/shared_scalar_resources.json.gz"
        if target.exists():
            raise FileExistsError("refusing to overwrite an existing measurement ledger")
        target.write_bytes(gzip.compress((json.dumps(run(), indent=2) + "\n").encode(), mtime=0))
