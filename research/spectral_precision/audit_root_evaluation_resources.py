"""Admit every whole-optimizer root witness and reconstruct every worker receipt."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import re
import statistics
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from archived_sources import admit_source
from audit_gaussian_resources import encoded
from audit_robust_resources import restore_worker
from audit_squared_resources import COHORT as EARLIER_COHORT
from audit_squared_resources import EXPECTED_SOURCES as EARLIER_SOURCES
from audit_squared_resources import FORMAL_FILES as EARLIER_FORMAL
from verify_gaussian import same
from verify_gaussian import verify_any as verify_shared
from verify_precision import require
from verify_robust_precision import verify_any

HERE = Path(__file__).resolve().parent
DECISIONS = ("squared-eight", "squared-uniform")
POLICIES = (
    *DECISIONS,
    *(f"{b}:{d}" for b in ("expanded-gmp", "geometric-gmp", "arithmetic-gmp") for d in DECISIONS),
)
SHARED_POLICIES = ("gaussian-primitive", "gaussian-oriented")
EXPECTED_SOURCES = EARLIER_SOURCES | {
    f"spectral_precision/{name}"
    for name in (
        "root_evaluation.py",
        "verify_root_evaluation.py",
        "root_evaluation_cases.py",
        "benchmark_root_evaluation.py",
    )
}
FORMAL_FILES = EARLIER_FORMAL | {
    "OptimizationDynamics/Complexity/Precision/ResidualRoot.lean",
    "OptimizationDynamics/Complexity/Precision/RootProductSeed.lean",
}
COHORT = (
    *EARLIER_COHORT,
    (
        "integral-circle-16-g1024",
        15,
        "1/64",
        "0e0e25db521aa16e3d3a4003a371005379b6118f75560689a95e10bfce718799",
    ),
    (
        "integral-circle-32-g4096",
        31,
        "1/64",
        "07781756efef17b7f1027afbc95da6b915a8c70accb7b2e5e976a5ca49c29784",
    ),
    (
        "integral-circle-16-g1024-fine",
        15,
        str(Q(1, 64 * (1 << 1024))),
        "f6388fa21f84e9394a2e6fb34c3b6c02fab2f771238e3bfd2b1f2c262c326b49",
    ),
    (
        "integral-circle-32-g4096-fine",
        31,
        str(Q(1, 64 * (1 << 4096))),
        "2813e57ec0e35add8c627a1fd46e6bb8539b4cbcf8465197bfe5381da4609307",
    ),
)


def admit_receipt(config: dict, run: dict) -> None:
    """Bind clock phases, proof bytes, sampled memory and raw stdout to one worker."""
    require("case" not in run["worker"] and "audit" not in run["worker"], "duplicated proof")
    worker = restore_worker(config, run)
    proof = encoded(config["proof"])
    require(
        type(worker["proof_json_bytes"]) is int
        and worker["proof_json_bytes"] == len(proof)
        and worker["proof_sha256"] == hashlib.sha256(proof).hexdigest(),
        "proof digest or byte count differs",
    )
    phases = worker["phases_seconds"]
    require(
        set(phases) == {"instances", "construction", "independent_audit", "serialization_and_hash"},
        "incorrect complete-worker clock phases",
    )
    clocks = [*phases.values(), worker["worker_seconds"], run["wall_seconds"]]
    require(
        all(type(t) in (float, int) and math.isfinite(t) and t >= 0 for t in clocks),
        "invalid worker clock",
    )
    require(
        math.isclose(sum(phases.values()), worker["worker_seconds"], abs_tol=1e-8)
        and run["wall_seconds"] >= worker["worker_seconds"],
        "inconsistent worker clocks",
    )
    require(
        type(worker["sampled_executable_hwm_bytes"]) is int
        and type(worker["resident_bytes"]) is int
        and worker["sampled_executable_hwm_bytes"] >= worker["resident_bytes"] > 0,
        "invalid sampled memory",
    )
    require(
        worker["memory_source"]
        == "/proc/self/status after proof serialization, before worker output",
        "incorrect memory scope",
    )
    output = (json.dumps(worker) + "\n").encode()
    require(
        run["worker_output_bytes"] == len(output)
        and run["worker_output_sha256"] == hashlib.sha256(output).hexdigest(),
        "raw worker stdout differs",
    )


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    """Check fixed inputs, shared proofs, provider equivalence and every cold repetition."""
    protocol = "root-evaluation-resources-v1"
    require(ledger["protocol"] == protocol, "unknown root-evaluation resource protocol")
    same(ledger["policy_order"], list(POLICIES), "incorrect root-evaluation policy cohort")
    same(
        ledger["shared_scalar_policy_order"],
        list(SHARED_POLICIES),
        "missing shared-scalar controls",
    )
    require(set(ledger["implementation_sha256"]) == EXPECTED_SOURCES, "incorrect source closure")
    require(set(ledger["formal_support_sha256"]) == FORMAL_FILES, "incorrect formal closure")
    commit = ledger["base_source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid source commit")
    require(
        all(
            isinstance(ledger["hardware"][v], str) and ledger["hardware"][v]
            for v in ("python", "gmpy2", "gmp", "platform")
        ),
        "missing runtime versions",
    )
    if check_sources:
        require(
            subprocess.run(
                ["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=HERE, check=False
            ).returncode
            == 0,
            "measured source is not an ancestor",
        )
        paths = {
            **{f"research/{p}": h for p, h in ledger["implementation_sha256"].items()},
            **ledger["formal_support_sha256"],
        }
        for path, digest in paths.items():
            admit_source(HERE.parent.parent, path, digest, commit, protocol)
    rows = ledger["measurements"]
    require(len(rows) == len(COHORT), "missing root-evaluation workload")
    jobs = unique = quotas = exact = roots = products = residuals = factors = fallbacks = 0
    largest = Q()
    for index, (row, (name, n, tolerance, digest)) in enumerate(zip(rows, COHORT, strict=True)):
        require(
            row["name"] == name and row["receivers"] == n == len(row["instance"]["points"]),
            "incorrect workload name or size",
        )
        require(hashlib.sha256(encoded(row["instance"])).hexdigest() == digest, "input changed")
        epsilon = Q(tolerance)
        require(Q(row["epsilon"]) == epsilon, "tolerance changed")
        policies = (*POLICIES, *SHARED_POLICIES) if index in (12, 13) else POLICIES
        order = [
            list(
                policies[(index + 2 * r) % len(policies) :]
                + policies[: (index + 2 * r) % len(policies)]
            )
            for r in range(3)
        ]
        same(row["run_order"], order, "incorrect rotated run order")
        configs = row["configurations"]
        require(set(configs) == set(policies), "missing comparison policy")
        for method, config in configs.items():
            require(set(config["proof"]) == {"case", "audit"}, "invalid proof payload")
            certificate, saved = config["proof"]["case"], config["proof"]["audit"]
            shared = method in SHARED_POLICIES
            audit = verify_shared(certificate) if shared else verify_any(certificate)
            same(saved, audit, "independent certificate admission differs")
            same(certificate["instance"], row["instance"], "worker input differs")
            require(Q(certificate["epsilon"]) == epsilon, "worker tolerance differs")
            if shared:
                require(
                    certificate["protocol"] == "gaussian-quota-v1"
                    and certificate["frame_kind"] == method.removeprefix("gaussian-")
                    and certificate["output"] == "interval"
                    and audit["exact_selection"],
                    "incorrect shared-scalar route",
                )
                control = configs["squared-uniform"]["proof"]["case"]["profiles"]
                require(
                    all(
                        max(Q(x["lower"]), Q(y["lower"])) <= min(Q(x["upper"]), Q(y["upper"]))
                        for x, y in zip(certificate["profiles"], control, strict=True)
                    ),
                    "shared-scalar route certifies disjoint prices",
                )
            else:
                require(
                    certificate["method"] == method
                    and certificate["protocol"]
                    == ("robust-selection-v3" if ":" in method else "robust-selection-v2"),
                    "incorrect worker method or protocol",
                )
            require(audit["quotas_certified"] == n + 1, "missing output quota")
            require(Q(audit["max_interval_width"]) <= epsilon, "numeric accuracy contract failed")
            unique += 1
            largest = max(largest, Q(audit["max_interval_width"]))
            if ":" in method:
                decision = method.split(":", 1)[1]
                control = configs[decision]["proof"]
                same(certificate["profiles"], control["case"]["profiles"], "backend changed prices")
                for field in ("selection_sha256", "decision_sha256", "reused_numeric_edge_roots"):
                    same(
                        audit[field], control["audit"][field], "backend changed selection or reuse"
                    )
                provider = audit["root_provider"]
                roots += provider["root_records"]
                products += provider["root_product_records"]
                residuals += provider["root_residual_records"]
                residuals += provider["root_factor_residual_records"]
                factors += provider["root_factor_residual_records"]
                fallbacks += provider["root_fallbacks"]
                require(
                    audit["root_verification"]["verification_root_kernel_calls"] == 0,
                    "provider checker used roots",
                )
            runs = config["runs3"]
            require(len(runs) == 3, "incorrect worker repetition count")
            for run in runs:
                admit_receipt(config, run)
                jobs += 1
                quotas += audit["quotas_certified"]
                exact += n + 1 if shared else audit["exact_selection_quotas"]
            same(
                config["wall_seconds_median3"],
                statistics.median(r["wall_seconds"] for r in runs),
                "time median differs",
            )
            same(
                config["sampled_hwm_bytes_median3"],
                statistics.median(r["worker"]["sampled_executable_hwm_bytes"] for r in runs),
                "memory median differs",
            )
    return {
        "jobs": jobs,
        "unique_proofs": unique,
        "quotas_certified": quotas,
        "exact_selection_quotas": exact,
        "largest_interval_width": str(largest),
        "unique_provider_root_records": roots,
        "unique_product_transfers": products,
        "unique_residual_roots": residuals,
        "unique_factor_residual_roots": factors,
        "unique_provider_fallbacks": fallbacks,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger",
        nargs="?",
        type=Path,
        default=HERE / "results" / "root_evaluation_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
