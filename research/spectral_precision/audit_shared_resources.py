"""Admit fixed common-scalar workloads, exact quota certificates and full workers."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
import statistics
import subprocess
from fractions import Fraction as Q
from pathlib import Path

from archived_sources import admit_source
from audit_gaussian_resources import encoded
from audit_root_evaluation_resources import EXPECTED_SOURCES as EARLIER_SOURCES
from audit_root_evaluation_resources import FORMAL_FILES as EARLIER_FORMAL
from audit_root_evaluation_resources import admit_receipt
from verify_gaussian import same
from verify_gaussian import verify_any as verify_legacy
from verify_precision import require
from verify_robust_precision import verify_any as verify_general
from verify_shared_precision import verify as verify_shared

HERE = Path(__file__).resolve().parent
BASE_POLICIES = (
    "expanded-python",
    "expanded-gmp",
    "arithmetic-gmp",
    "rational-auto",
    "path-arithmetic-uniform",
)
LEGACY_POLICIES = ("gaussian-primitive", "gaussian-oriented")
EXPECTED_SOURCES = EARLIER_SOURCES | {
    f"spectral_precision/{name}"
    for name in (
        "shared_precision.py",
        "verify_shared_precision.py",
        "shared_cases.py",
        "complete_workers.py",
        "benchmark_shared_precision.py",
    )
}
FORMAL_FILES = EARLIER_FORMAL | {"OptimizationDynamics/Complexity/Precision/RationalRoot.lean"}

# Fixed input identities; no producer or instance generator is imported.
COHORT = (
    (
        "shared-integral-circle-16-g8-ordinary",
        15,
        "38b6d26ddfec1c2d1ad7c8b78341cd268f8a9ea69ae125731b96c2b522e7b653",
    ),
    (
        "shared-integral-circle-16-g8-fine",
        15,
        "e9efc56bc7bbac8e4c64a68fbca426371a7872af5a957e83a159a4aafce75b46",
    ),
    (
        "shared-integral-circle-16-g8-excess",
        15,
        "e54b809108405fd18271a3b5cd37999dea6a8c9d4d1df594869d8f113cbbcdee",
    ),
    (
        "shared-integral-circle-32-g8-ordinary",
        31,
        "19b896011b7993d055303ee170cf6f43c99ea9f700b468db93ceec36ece20240",
    ),
    (
        "shared-integral-circle-32-g8-fine",
        31,
        "512d79e5b3f836268e6376df987e9e0a41baa94f6f8bf6ca21370b7adb00845b",
    ),
    (
        "shared-integral-circle-32-g8-excess",
        31,
        "1966fa103a56d7096ee709b8a53e75843107250b3cbb5805e3085a8b8d455b77",
    ),
    (
        "shared-integral-circle-16-g128-ordinary",
        15,
        "48036b5ca2cf154a8bd85ddb1fbe4152b3034801bef8348dcdd9a90497710682",
    ),
    (
        "shared-integral-circle-16-g128-fine",
        15,
        "4bb43059c609e0573db45da12bcb8c10f227d0922be2478f1cb7c4a958b2e9d2",
    ),
    (
        "shared-integral-circle-16-g128-excess",
        15,
        "297c27963ee71b1d5259d5f399b14a72a916b3eb52b45f705587dd9d3a59eb58",
    ),
    (
        "shared-integral-circle-32-g128-ordinary",
        31,
        "b30aa8d3189a48e55db622a38d88e941faa201f4bc9fe9e82f036f8705c2aa7f",
    ),
    (
        "shared-integral-circle-32-g128-fine",
        31,
        "8b1210df4ade9834d90302efaa2da36b1d7bd436a1a91805c6ba9645de360aa6",
    ),
    (
        "shared-integral-circle-32-g128-excess",
        31,
        "6f880b3ef89bc0b2d17487f8e3f9ce99bd84ecc88e0a8790bb899711a3030d13",
    ),
    (
        "shared-integral-circle-16-g1024-ordinary",
        15,
        "2e5a11e8ee2694e03d477fce3426605c8be56002553eb510a53a9ad1636e43c0",
    ),
    (
        "shared-integral-circle-16-g1024-fine",
        15,
        "9175d274a0107e8e3e86229759821bf8ca4e83841678463d7e7416b5f22ea623",
    ),
    (
        "shared-integral-circle-16-g1024-excess",
        15,
        "413d450ac3ea134ef6e73a0975d2bd1ea28f0bc4a2a9fd1627036aae0ac1d41c",
    ),
    (
        "shared-integral-circle-32-g1024-ordinary",
        31,
        "c0acb0acbeb84fe447367e3398984294fc5899143561f7a702207144a16cbd38",
    ),
    (
        "shared-integral-circle-32-g1024-fine",
        31,
        "a0f23d53b3aaef871268a1b9dcfa07aefb2f3fa9bf3cfa1e2be836e349422bc9",
    ),
    (
        "shared-integral-circle-32-g1024-excess",
        31,
        "f1cdfc7e64fbbafbc812f9a3164560edd54c70c330c36160ac59a01fcc940792",
    ),
    (
        "shared-integral-circle-16-g4096-ordinary",
        15,
        "c772b56db1b1cb588498336ca3d4749ff8bc5c9dafc0c39739919c610693d168",
    ),
    (
        "shared-integral-circle-16-g4096-fine",
        15,
        "6a89305b3aee6fb850164a57df388d105eff9bb5302f82d99c92673f06da4af7",
    ),
    (
        "shared-integral-circle-16-g4096-excess",
        15,
        "e78f4ac4fa81d30aff2aa148a4116d4d9f2061d46791d1202fb7ea909a4f3b04",
    ),
    (
        "shared-integral-circle-32-g4096-ordinary",
        31,
        "034e06d79d97ef99ea746e292ca1466c8c04392ff4150398b1cf2890f3a71a37",
    ),
    (
        "shared-integral-circle-32-g4096-fine",
        31,
        "d13bb6e4255cbaa4f075083ce053e2d5469683eb5fe68d015ffcb929a61da157",
    ),
    (
        "shared-integral-circle-32-g4096-excess",
        31,
        "3cd38f1b2931b5452dc3adbbe0616ac1a6af9c3ab751b5d3da08f8722427a320",
    ),
    (
        "shared-integral-circle-32-g4096-exact",
        31,
        "d87dad656a56508a685c445c4b2264bf4ea1e7f863472bd930be4505cb5e6b47",
    ),
    ("shared-zero-4", 3, "d9179269f8ad3a2a62ed5247cc45227d6b4762424b54c59fa30bb7131d7ec8b7"),
)


def tolerance(index: int) -> Q:
    """Pin the predeclared ordinary/fine/excess absolute tolerances independently."""
    if index == 25:
        return Q(1, 64)
    if index == 24:
        return Q(1, 64 * (1 << 8192))
    height = (8, 128, 1024, 4096)[index // 6]
    precision = (0, height, 2 * height)[index % 3]
    return Q(1, 64 * (1 << precision))


def intervals(case: dict, n: int) -> list:
    """Expand only the earlier certified compressed quota representation."""
    profiles = case["profiles"]
    if case["protocol"] == "gaussian-quota-v1":
        return [
            next((Q(p["lower"]), Q(p["upper"])) for p in profiles if p["up_to"] >= q)
            for q in range(n + 1)
        ]
    require(len(profiles) == n + 1, "missing literal quota prices")
    return [(Q(p["lower"]), Q(p["upper"])) for p in profiles]


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    """Check all methods, all roots, source history and three full cold repetitions."""
    protocol = "shared-scalar-resources-v1"
    require(ledger["protocol"] == protocol, "unknown shared scalar resource protocol")
    same(ledger["policy_order"], list(BASE_POLICIES), "incorrect shared scalar policy cohort")
    same(ledger["legacy_policy_order"], list(LEGACY_POLICIES), "missing legacy scalar controls")
    require(set(ledger["implementation_sha256"]) == EXPECTED_SOURCES, "incorrect source closure")
    require(set(ledger["formal_support_sha256"]) == FORMAL_FILES, "incorrect formal closure")
    commit = ledger["base_source_commit"]
    require(
        isinstance(commit, str) and bool(re.fullmatch(r"[0-9a-f]{40}", commit)),
        "invalid source revision",
    )
    for name in ("platform", "python", "gmpy2", "gmp"):
        require(
            isinstance(ledger["hardware"][name], str) and ledger["hardware"][name],
            "missing runtime version",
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
    require(len(rows) == len(COHORT), "missing shared scalar workload")
    jobs = proofs = quotas = roots = rational_tests = rational_accepts = 0
    maximum_width = Q()
    for index, (row, (name, n, digest)) in enumerate(zip(rows, COHORT, strict=True)):
        epsilon = tolerance(index)
        require(
            row["name"] == name and row["receivers"] == n == len(row["instance"]["points"]),
            "incorrect input identity or size",
        )
        require(
            hashlib.sha256(encoded(row["instance"])).hexdigest() == digest, "fixed input changed"
        )
        require(Q(row["epsilon"]) == epsilon, "requested tolerance changed")
        legacy = index in (24, 25) or index < 12 or index % 3 == 0
        policies = (*BASE_POLICIES, *LEGACY_POLICIES) if legacy else BASE_POLICIES
        orders = [
            list(
                policies[(index + 2 * r) % len(policies) :]
                + policies[: (index + 2 * r) % len(policies)]
            )
            for r in range(3)
        ]
        same(row["run_order"], orders, "incorrect rotated worker order")
        configs = row["configurations"]
        require(set(configs) == set(policies), "missing matched comparison policy")
        reference = configs["expanded-python"]["proof"]["case"]["algebraic"]
        price_intervals = [[] for _ in range(n + 1)]
        for method, config in configs.items():
            require(set(config["proof"]) == {"case", "audit"}, "invalid shared proof payload")
            certificate = config["proof"]["case"]
            if method in BASE_POLICIES[:-1]:
                require(
                    certificate["protocol"] == "shared-scalar-selection-v1"
                    and certificate["method"] == method,
                    "incorrect scalar policy",
                )
                audit = verify_shared(certificate)
                base = certificate["algebraic"]
                same(base, reference, "scalar methods changed the algebraic optimization")
                require(base["frame_kind"] == "primitive", "shared scalar frame changed")
                rational_tests += audit["rational_tests"]
                rational_accepts += audit["rational_accepted"]
                provider = audit["root_provider"]
                roots += 0 if provider is None else provider["root_records"]
            elif method == "path-arithmetic-uniform":
                require(
                    certificate["protocol"] == "robust-selection-v3"
                    and certificate["method"] == "arithmetic-gmp:squared-uniform",
                    "incorrect general path control",
                )
                audit, base = verify_general(certificate), certificate
            else:
                require(
                    certificate["protocol"] == "gaussian-quota-v1"
                    and certificate["frame_kind"] == method.removeprefix("gaussian-")
                    and certificate["output"] == "interval",
                    "incorrect historical shared scalar route",
                )
                audit, base = verify_legacy(certificate), certificate
                require(audit["exact_selection"], "legacy route is not exact")
                if method == "gaussian-primitive":
                    for key in ("inner", "frame", "recognition"):
                        same(base[key], reference[key], "legacy and new primitive geometry differ")
            same(base["instance"], row["instance"], "worker input differs")
            require(Q(base["epsilon"]) == epsilon, "worker tolerance differs")
            same(config["proof"]["audit"], audit, "independent scalar admission differs")
            require(audit["quotas_certified"] == n + 1, "missing certified quota")
            require(audit.get("exact_selection_quotas", n + 1) == n + 1, "inexact quota selection")
            require(Q(audit["max_interval_width"]) <= epsilon, "numerical accuracy contract failed")
            maximum_width = max(maximum_width, Q(audit["max_interval_width"]))
            proofs += 1
            for q, interval in enumerate(intervals(certificate, n)):
                price_intervals[q].append(interval)
            runs = config["runs3"]
            require(len(runs) == 3, "incorrect complete-worker repetition count")
            for run in runs:
                admit_receipt(config, run)
                jobs += 1
                quotas += n + 1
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
        require(
            all(
                max(lo for lo, _ in group) <= min(hi for _, hi in group)
                for group in price_intervals
            ),
            "comparison methods certify disjoint prices",
        )
    return {
        "jobs": jobs,
        "unique_proofs": proofs,
        "exact_quota_outputs": quotas,
        "unique_shared_root_records": roots,
        "rational_tests": rational_tests,
        "rational_accepts": rational_accepts,
        "largest_interval_width": str(maximum_width),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger", nargs="?", type=Path, default=HERE / "results/shared_scalar_resources.json.gz"
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
