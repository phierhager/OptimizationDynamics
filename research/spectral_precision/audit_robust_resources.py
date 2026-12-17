"""Independently admit shared proof payloads and every complete worker record."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import re
import statistics
import subprocess
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

from audit_gaussian_resources import encoded
from audit_selection_resources import EXPECTED_SOURCES as OLD_SOURCES
from verify_gaussian import same
from verify_precision import require
from verify_robust_precision import verify_any

HERE = Path(__file__).resolve().parent
HISTORICAL_POLICY_COMMIT = "9c61d6237569d7a2c9e814b05dc0286df0ce0252"
EVOLVABLE_POLICY_FILES = {
    f"research/spectral_precision/{name}"
    for name in (
        "robust_paths.py",
        "verify_robust_paths.py",
        "robust_precision.py",
        "verify_robust_precision.py",
    )
}
POLICIES = (
    "direct-physical",
    "uniform-one",
    "word-gap",
    "halfopen-word",
    "robust-word",
    "robust-eight",
    "robust-zero",
)
EXPECTED_SOURCES = OLD_SOURCES | {
    f"spectral_precision/{name}"
    for name in (
        "robust_paths.py",
        "verify_robust_paths.py",
        "robust_precision.py",
        "verify_robust_precision.py",
        "robust_cases.py",
        "benchmark_robust.py",
    )
}
FORMAL_FILES = {
    *(
        f"OptimizationDynamics/ForMathlib/NumberTheory/GaussianInt/{name}.lean"
        for name in ("Content", "Height", "HeightBudget", "Gram")
    ),
    "OptimizationDynamics/Complexity/Certificates/TwoCover.lean",
    "OptimizationDynamics/Complexity/Precision/RunnerIsolation.lean",
    "OptimizationDynamics/Complexity/Certificates/Dominance.lean",
    "OptimizationDynamics/Complexity/Certificates/RadicalClasses.lean",
    "OptimizationDynamics/Complexity/Certificates/SignedBounds.lean",
    "OptimizationDynamics/Complexity/Precision/HalfOpenRounding.lean",
    "OptimizationDynamics/Complexity/Precision/RootSeparation.lean",
}
COHORT = (
    (
        "irregular-16-s2201",
        15,
        "1/64",
        "b700fdd6d551ae2c9204a39b848f4b5e15b646fcb2d6dd37b0ef6ddfa24b8458",
    ),
    (
        "irregular-32-s2202",
        31,
        "1/64",
        "b7f38ad19258a696b159cd96fd716b2a708803ad89173d1479bf7402792dc7ff",
    ),
    (
        "irregular-32-s2202-g128",
        31,
        "1/64",
        "71a91925cf972932efe9494580ebb94fd0f6b2f5bf96f88cacabce3ccba74f57",
    ),
    (
        "irregular-32-s2202-g1024",
        31,
        "1/64",
        "8be4da0087cb6ba2447bd96909218b134429588617b86b5e5639c588dd7dc733",
    ),
    (
        "irregular-32-s2202-g4096",
        31,
        "1/64",
        "c8a8ef52c5011cd00eac23a9c4e3f3d9612c0431b74c701f7e483746b4a2ec49",
    ),
    (
        "square-irrational-ties-g128",
        3,
        "1/64",
        "29b6091a914b7674adbe0d3eaca0c756d5a25dba6895d1ae6ab060cac9cfc6f4",
    ),
    (
        "pell-runner-x3363",
        2,
        "1/215232",
        "3a7fa5dac0a9bd60816a8563c8029a5e1d05189fdc603ca402863da269b1d672",
    ),
    (
        "irrational-runner-H16",
        2,
        "1/4194304",
        "8a19af653a633fafa74883e4171db65097c726106734c1fb434555d273f0a7af",
    ),
    (
        "irrational-runner-H128",
        2,
        "1/21778071482940061661655974875633165533184",
        "2454ef444880edff54e6ff58e32e7f8bf6953ba078d99f0ba01caf39c1a8ef0e",
    ),
    (
        "proportional-radical-tie",
        7,
        "1/64",
        "fa425f2b56f13b240b14d78acad6a72ab025455974ebd55776540b38f2061348",
    ),
)


@dataclass(frozen=True)
class ResourceStudy:
    """Pin the protocol, policy cohort and complete source closure of one study."""

    protocol: str
    policies: tuple[str, ...]
    sources: frozenset[str]
    formal: frozenset[str]
    cohort: tuple[tuple[str, int, str, str], ...]
    historical_commit: str | None = None


ROBUST_STUDY = ResourceStudy(
    "robust-selection-resources-v1",
    POLICIES,
    frozenset(EXPECTED_SOURCES),
    frozenset(FORMAL_FILES),
    COHORT,
    HISTORICAL_POLICY_COMMIT,
)


def restore_worker(config: dict, run: dict) -> dict:
    """Rebuild the exact full worker whose JSON was measured and received."""
    return {**config["proof"], **run["worker"]}


def audit_ledger(
    ledger: dict, *, check_sources: bool = True, study: ResourceStudy = ROBUST_STUDY
) -> dict:
    """Check source provenance, all shared proofs and every raw worker receipt."""
    require(
        ledger["protocol"] == study.protocol,
        "unknown selection resource protocol",
    )
    same(ledger["policy_order"], list(study.policies), "incorrect selection policy cohort")
    require(
        set(ledger["implementation_sha256"]) == study.sources,
        "incorrect selection source closure",
    )
    require(set(ledger["formal_support_sha256"]) == study.formal, "incorrect formal source closure")
    commit = ledger["base_source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid selection source commit")
    if study.historical_commit is not None:
        require(commit == study.historical_commit, "historical study source revision changed")
    if check_sources:
        require(
            subprocess.run(
                ["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=HERE, check=False
            ).returncode
            == 0,
            "selection source is not an ancestor",
        )
        paths = {
            **{f"research/{p}": h for p, h in ledger["implementation_sha256"].items()},
            **ledger["formal_support_sha256"],
        }
        for name, digest in paths.items():
            # This measured revision remains reproducible from immutable Git
            # blobs while its four policy modules acquire versioned extensions.
            # Frozen dependencies and every other revision still match live files.
            historical_policy = (
                commit == study.historical_commit == HISTORICAL_POLICY_COMMIT
                and name in EVOLVABLE_POLICY_FILES
            )
            if not historical_policy:
                require(
                    hashlib.sha256((HERE.parent.parent / name).read_bytes()).hexdigest() == digest,
                    f"selection source changed: {name}",
                )
            blob = subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=HERE)
            require(
                hashlib.sha256(blob).hexdigest() == digest, "immutable selection source differs"
            )
    rows = ledger["measurements"]
    require(len(rows) == len(study.cohort), "missing selection workload")
    jobs, quotas, exact_jobs, exact_quotas, unique, largest = 0, 0, 0, 0, 0, Q()
    for index, (row, (name, n, tolerance, digest)) in enumerate(
        zip(rows, study.cohort, strict=True)
    ):
        require(
            row["name"] == name and row["receivers"] == n == len(row["instance"]["points"]),
            "incorrect selection case size",
        )
        require(
            hashlib.sha256(encoded(row["instance"])).hexdigest() == digest,
            "selection case input changed",
        )
        epsilon = Q(tolerance)
        require(Q(row["epsilon"]) == epsilon, "selection case tolerance changed")
        order = [
            list(
                study.policies[(index + 2 * r) % len(study.policies) :]
                + study.policies[: (index + 2 * r) % len(study.policies)]
            )
            for r in range(3)
        ]
        same(row["run_order"], order, "incorrect complete-worker run order")
        configs = row["configurations"]
        require(set(configs) == set(study.policies), "missing selection comparison")
        quota_intervals = [[] for _ in range(n + 1)]
        for method, config in configs.items():
            runs = config["runs3"]
            require(len(runs) == 3, "selection repetition count differs")
            require(
                set(config["proof"]) == {"case", "audit"}, "invalid shared mathematical payload"
            )
            certificate = config["proof"]["case"]
            audit = verify_any(certificate)
            same(config["proof"]["audit"], audit, "independent robust proof admission differs")
            unique += 1
            fingerprints = set()
            for run in runs:
                require(
                    "case" not in run["worker"] and "audit" not in run["worker"],
                    "duplicated archival proof payload",
                )
                worker = restore_worker(config, run)
                same(certificate["instance"], row["instance"], "selection worker input differs")
                require(Q(certificate["epsilon"]) == epsilon, "selection worker tolerance differs")
                require(
                    certificate["protocol"]
                    == (
                        "physical-selection-v1"
                        if method == "direct-physical"
                        else "separated-selection-v1"
                        if method in ("uniform-one", "word-gap")
                        else "robust-selection-v2"
                        if method.startswith("squared-")
                        else "robust-selection-v1"
                    )
                    and certificate["method"] == method,
                    "incorrect separated-selection policy",
                )
                same(worker["audit"], audit, "shared mathematical proof differs")
                require(
                    not certificate["recognition"]["accepted"],
                    "cohort lost its nonexact-edge control",
                )
                proof = encoded({"case": certificate, "audit": audit})
                require(
                    type(worker["proof_json_bytes"]) is int
                    and worker["proof_json_bytes"] == len(proof)
                    and worker["proof_sha256"] == hashlib.sha256(proof).hexdigest(),
                    "selection proof bytes or digest differ",
                )
                fingerprints.add(worker["proof_sha256"])
                phases = worker["phases_seconds"]
                require(
                    set(phases)
                    == {"instances", "construction", "independent_audit", "serialization_and_hash"},
                    "incorrect selection clock phases",
                )
                clocks = [*phases.values(), worker["worker_seconds"], run["wall_seconds"]]
                require(
                    all(type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in clocks),
                    "invalid selection clock",
                )
                require(
                    math.isclose(sum(phases.values()), worker["worker_seconds"], abs_tol=1e-8)
                    and run["wall_seconds"] >= worker["worker_seconds"],
                    "inconsistent selection clocks",
                )
                require(
                    type(worker["sampled_executable_hwm_bytes"]) is int
                    and type(worker["resident_bytes"]) is int
                    and worker["sampled_executable_hwm_bytes"] >= worker["resident_bytes"] > 0,
                    "invalid selection memory observation",
                )
                require(
                    worker["memory_source"]
                    == "/proc/self/status after proof serialization, before worker output",
                    "incorrect selection memory scope",
                )
                require(
                    run["worker_output_bytes"] == len((json.dumps(worker) + "\n").encode())
                    and run["worker_output_sha256"]
                    == hashlib.sha256((json.dumps(worker) + "\n").encode()).hexdigest(),
                    "incorrect selection worker byte count",
                )
                require(
                    audit["max_interval_width"] is not None
                    and Q(audit["max_interval_width"]) <= epsilon,
                    "selection numeric contract missing",
                )
                for quota, intervals in enumerate(quota_intervals):
                    p = certificate["profiles"][quota]
                    intervals.append((Q(p["lower"]), Q(p["upper"])))
                jobs += 1
                quotas += audit["quotas_certified"]
                exact_jobs += int(audit["exact_selection_quotas"] == n + 1)
                exact_quotas += audit["exact_selection_quotas"]
                largest = max(largest, Q(audit["max_interval_width"]))
            require(
                len(fingerprints) == 1,
                "selection repetitions changed the mathematical certificate",
            )
            same(
                config["wall_seconds_median3"],
                statistics.median(r["wall_seconds"] for r in runs),
                "incorrect selection time median",
            )
            same(
                config["sampled_hwm_bytes_median3"],
                statistics.median(r["worker"]["sampled_executable_hwm_bytes"] for r in runs),
                "incorrect selection memory median",
            )
        require(
            all(max(lo for lo, _ in ps) <= min(hi for _, hi in ps) for ps in quota_intervals),
            "comparison policies certify disjoint quota prices",
        )
        robust = configs["robust-word"]["proof"]
        if index in (2, 3, 4):
            require(
                robust["audit"]["exact_selection_quotas"] == n + 1
                and robust["audit"]["oracle_queries"] == 1
                and robust["audit"]["decision_cost_bound_bits"] <= 60
                and robust["audit"]["screen_sum_bound_bits"] <= 61,
                "intrinsic onefold certificate or arithmetic bound changed",
            )
            same(
                robust["case"]["attempts"],
                rows[2]["configurations"]["robust-word"]["proof"]["case"]["attempts"],
                "common scale changed the onefold decision certificate",
            )
        if index == 1:
            require(
                robust["audit"]["exact_selection_quotas"] == 32
                and robust["audit"]["decision_edge_bits"] == 12,
                "unscaled local certificate disappeared",
            )
            require(
                configs["halfopen-word"]["proof"]["audit"]["exact_selection_quotas"] == 31,
                "global twofold control changed",
            )
        if index == 4:
            for config in configs.values():
                a = config["proof"]["audit"]
                require(
                    a["numeric_root_input_bits"] > 8192
                    and a["output_numerator_bits"] > 4096
                    and a["output_denominator_bits"] <= 9,
                    "large input/output precision was hidden",
                )
            require(
                robust["audit"]["label_records"] == 4960
                and configs["halfopen-word"]["proof"]["audit"]["label_records"] == 9020,
                "onefold/twofold path cohort changed",
            )
        if index == 5:
            zero = configs["robust-zero"]["proof"]
            require(
                zero["audit"]["decision_edge_bits"] == 0
                and zero["audit"]["exact_selection_quotas"] == 4
                and zero["case"]["attempts"][0]["screen"]["terminal"]["cancelled"] == 3,
                "square cancellation certificate disappeared",
            )
            require(
                configs["halfopen-word"]["proof"]["case"]["profiles"][2]["status"] == "rounded",
                "twofold tie fallback disappeared",
            )
        if index == 6:
            require(
                configs["robust-zero"]["proof"]["audit"]["decision_edge_bits"] == 0,
                "Pell zero-bit endpoint control changed",
            )
        if index == 8:
            require(
                robust["audit"]["decision_edge_bits"] == 128
                and robust["audit"]["exact_selection_quotas"] == 3
                and robust["audit"]["decision_cost_bound_bits"] > 256,
                "intrinsic near-tie precision or its charge disappeared",
            )
            require(
                configs["halfopen-word"]["proof"]["audit"]["decision_edge_bits"] == 128
                and configs["halfopen-word"]["proof"]["audit"]["exact_selection_quotas"] == 3,
                "half-open twofold near-tie control changed",
            )
            require(
                configs["word-gap"]["proof"]["audit"]["exact_selection_quotas"] == 3
                and configs["word-gap"]["proof"]["audit"]["decision_edge_bits"] == 137,
                "strict endpoint comparison stopped representing its limitation",
            )
        if index == 9:
            require(
                robust["audit"]["exact_selection_quotas"] == 8
                and robust["audit"]["class_pair_tests"] > 0
                and robust["case"]["attempts"][-1]["screen"]["terminal"]["class_cancelled"] > 0,
                "proportional-radical tie certificate disappeared",
            )
            require(
                configs["halfopen-word"]["proof"]["case"]["profiles"][3]["status"] == "rounded",
                "global twofold tie control changed",
            )
    return {
        "jobs": jobs,
        "unique_proofs": unique,
        "quotas_certified": quotas,
        "exact_selection_jobs": exact_jobs,
        "exact_selection_quotas": exact_quotas,
        "largest_interval_width": str(largest),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger",
        nargs="?",
        type=Path,
        default=HERE / "results" / "robust_selection_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
