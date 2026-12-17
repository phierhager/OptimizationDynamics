"""Independent admission of separated-selection precision and strong direct controls."""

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

from audit_gaussian_resources import encoded
from audit_projection_resources import EXPECTED_SOURCES as OLD_SOURCES
from verify_gaussian import same
from verify_precision import require
from verify_selection_precision import verify_any

HERE = Path(__file__).resolve().parent
POLICIES = ("direct-physical", "uniform-one", "uniform-two", "adaptive-gap", "word-gap")
EXPECTED_SOURCES = OLD_SOURCES | {
    f"spectral_precision/{name}"
    for name in (
        "runner_paths.py",
        "verify_runner.py",
        "selection_precision.py",
        "verify_selection_precision.py",
        "physical_precision.py",
        "verify_physical.py",
        "selection_cases.py",
        "benchmark_selection.py",
    )
}
FORMAL_FILES = {
    *(
        f"OptimizationDynamics/ForMathlib/NumberTheory/GaussianInt/{name}.lean"
        for name in ("Content", "Height", "HeightBudget", "Gram")
    ),
    "OptimizationDynamics/Complexity/Certificates/TwoCover.lean",
    "OptimizationDynamics/Complexity/Precision/RunnerIsolation.lean",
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
)


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    require(
        ledger["protocol"] == "selection-precision-resources-v1",
        "unknown selection resource protocol",
    )
    same(ledger["policy_order"], list(POLICIES), "incorrect selection policy cohort")
    same(
        ledger["run_order"],
        [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "incorrect selection run order",
    )
    require(
        set(ledger["implementation_sha256"]) == EXPECTED_SOURCES,
        "incorrect selection source closure",
    )
    require(set(ledger["formal_support_sha256"]) == FORMAL_FILES, "incorrect formal source closure")
    commit = ledger["base_source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid selection source commit")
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
            require(
                hashlib.sha256((HERE.parent.parent / name).read_bytes()).hexdigest() == digest,
                f"selection source changed: {name}",
            )
            blob = subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=HERE)
            require(
                hashlib.sha256(blob).hexdigest() == digest, "immutable selection source differs"
            )
    rows = ledger["measurements"]
    require(len(rows) == len(COHORT), "missing selection workload")
    jobs, quotas, exact_jobs, exact_quotas, largest = 0, 0, 0, 0, Q()
    for index, (row, (name, n, tolerance, digest)) in enumerate(zip(rows, COHORT, strict=True)):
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
        configs = row["configurations"]
        require(set(configs) == set(POLICIES), "missing selection comparison")
        quota_intervals = [[] for _ in range(n + 1)]
        for method, config in configs.items():
            runs = config["runs3"]
            require(len(runs) == 3, "selection repetition count differs")
            fingerprints = set()
            for run in runs:
                worker = run["worker"]
                certificate = worker["case"]
                same(certificate["instance"], row["instance"], "selection worker input differs")
                require(Q(certificate["epsilon"]) == epsilon, "selection worker tolerance differs")
                require(
                    certificate["protocol"]
                    == (
                        "physical-selection-v1"
                        if method == "direct-physical"
                        else "separated-selection-v1"
                    )
                    and certificate["method"] == method,
                    "incorrect separated-selection policy",
                )
                audit = verify_any(certificate)
                same(worker["audit"], audit, "independent separated audit differs")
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
                    run["worker_output_bytes"] == len((json.dumps(worker) + "\n").encode()),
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
        gap = configs["adaptive-gap"]["runs3"][0]["worker"]
        if index in (2, 3, 4):
            word = configs["word-gap"]["runs3"][0]["worker"]
            word_reference = rows[2]["configurations"]["word-gap"]["runs3"][0]["worker"]
            require(
                word["audit"]["exact_selection_quotas"] == n + 1
                and word["audit"]["oracle_queries"] == 1
                and word["audit"]["decision_cost_bound_bits"] <= 60,
                "cost-word gap policy lost its one-pass certificate",
            )
            same(
                word["case"]["attempts"],
                word_reference["case"]["attempts"],
                "common scale changed the cost-word decision certificate",
            )
            require(
                gap["audit"]["exact_selection_quotas"] == n + 1,
                "scaled strict-gap input was not exactly selected",
            )
            require(
                len(
                    {c["runs3"][0]["worker"]["audit"]["selection_sha256"] for c in configs.values()}
                )
                == 1,
                "scaled controls selected different hulls",
            )
            base = rows[1]["configurations"]["adaptive-gap"]["runs3"][0]["worker"]["case"]
            same(
                gap["case"]["recognition"]["quotient_sites"],
                base["recognition"]["quotient_sites"],
                "common complex scale changed primitive geometry",
            )
            reference = rows[2]["configurations"]["adaptive-gap"]["runs3"][0]["worker"]
            same(
                gap["case"]["attempts"],
                reference["case"]["attempts"],
                "common scale changed decision certificate",
            )
            require(gap["audit"]["decision_cost_bound_bits"] < 64, "intrinsic DP word bound grew")
        if index == 4:
            for method, config in configs.items():
                report = config["runs3"][0]["worker"]["audit"]
                require(
                    report["numeric_root_input_bits"] > 8192
                    and report["output_numerator_bits"] > 4096
                    and report["output_denominator_bits"] <= 9,
                    "large numerical output or ordinary grid was hidden",
                )
                if method not in ("adaptive-gap", "word-gap"):
                    require(
                        report["decision_cost_bound_bits"] > 4096, "uniform high-bit DP disappeared"
                    )
        if index == 5:
            require(
                gap["case"]["profiles"][2]["status"] == "rounded"
                and gap["audit"]["oracle_queries"] > 1
                and gap["audit"]["decision_edge_bits"] == gap["case"]["absolute_decision_bits"],
                "irrational tie fallback disappeared",
            )
        if index == 6:
            require(
                [a["paths"]["edge_bits"] for a in gap["case"]["attempts"]] == [8, 16]
                and gap["audit"]["exact_selection_quotas"] == 3,
                "Pell gap threshold or refinement changed",
            )
    return {
        "jobs": jobs,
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
        default=HERE / "results" / "selection_precision_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
