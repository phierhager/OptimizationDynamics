"""Independent admission for projected, Gaussian and signed-Gram resource controls."""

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

from audit_gaussian_resources import COHORT as OLD_COHORT
from audit_gaussian_resources import encoded
from audit_weighted_resources import EXPECTED_SOURCES as OLD_SOURCES
from verify_gaussian import same
from verify_precision import require
from verify_projection import verify_any

HERE = Path(__file__).resolve().parent
POLICIES = (
    "content-oriented",
    "joint",
    "projected-distance",
    "projected-real-gcd",
    "projected-gaussian",
    "projected-gram",
)
EXPECTED_SOURCES = OLD_SOURCES | {
    f"spectral_precision/{name}"
    for name in (
        "projection_oracle.py",
        "verify_projection.py",
        "projection_cases.py",
        "benchmark_projection.py",
    )
}
FORMAL_FILES = {
    f"OptimizationDynamics/ForMathlib/NumberTheory/GaussianInt/{name}.lean"
    for name in ("Content", "Height", "HeightBudget", "Gram")
}
COHORT = (
    *OLD_COHORT[:4],
    (
        "radical-circle-32-coprime-g128",
        31,
        "16058df0b0595df7e30dd4d435a7f38cf6ad2b2b6ba97069535225623028985a",
    ),
    (
        "radical-circle-32-coprime-g512",
        31,
        "4d3e16729162d79a0326f05299d5ccc29ec490f11b6911ba48cf0c5b39486ab0",
    ),
    (
        "radical-circle-32-coprime-g2048",
        31,
        "9c8a952b7472dcfa0babc7d301ee0d03ff103cf1d17d31a54ae5bcee56b9437b",
    ),
    *OLD_COHORT[4:],
)


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    require(
        ledger["protocol"] == "projected-gram-resources-v1", "unknown projection resource protocol"
    )
    same(ledger["policy_order"], list(POLICIES), "incorrect projection policy cohort")
    same(
        ledger["run_order"],
        [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "incorrect projection run order",
    )
    require(
        set(ledger["implementation_sha256"]) == EXPECTED_SOURCES,
        "incorrect projection source closure",
    )
    require(set(ledger["formal_support_sha256"]) == FORMAL_FILES, "incorrect formal source closure")
    commit = ledger["base_source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid projection source commit")
    if check_sources:
        require(
            subprocess.run(
                ["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=HERE, check=False
            ).returncode
            == 0,
            "projection source is not an ancestor",
        )
        paths = {
            **{f"research/{p}": h for p, h in ledger["implementation_sha256"].items()},
            **ledger["formal_support_sha256"],
        }
        for name, digest in paths.items():
            require(
                hashlib.sha256((HERE.parent.parent / name).read_bytes()).hexdigest() == digest,
                f"projection source changed: {name}",
            )
            blob = subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=HERE)
            require(
                hashlib.sha256(blob).hexdigest() == digest, "immutable projection source differs"
            )
    rows = ledger["measurements"]
    require(len(rows) == len(COHORT), "missing projection workload")
    jobs, quotas, exact_jobs, largest = 0, 0, 0, Q()
    for index, (row, (name, n, digest)) in enumerate(zip(rows, COHORT, strict=True)):
        require(
            row["name"] == name and row["receivers"] == n == len(row["instance"]["points"]),
            "incorrect projection case size",
        )
        require(
            hashlib.sha256(encoded(row["instance"])).hexdigest() == digest,
            "projection case input changed",
        )
        epsilon = Q(1, 1 << 80) if index < 4 else Q(1, 64)
        require(Q(row["epsilon"]) == epsilon, "projection case tolerance changed")
        configs = row["configurations"]
        require(set(configs) == set(POLICIES), "missing projection comparison")
        quota_intervals = [[] for _ in range(n + 1)]
        for method, config in configs.items():
            runs = config["runs3"]
            require(len(runs) == 3, "projection repetition count differs")
            fingerprints = set()
            for run in runs:
                worker = run["worker"]
                certificate = worker["case"]
                same(certificate["instance"], row["instance"], "projection worker input differs")
                require(Q(certificate["epsilon"]) == epsilon, "projection worker tolerance differs")
                if method in ("content-oriented", "joint"):
                    require(
                        certificate["protocol"] == "content-quota-v1"
                        and certificate["frame_kind"] == method.removeprefix("content-")
                        and certificate["output"] == "interval",
                        "incorrect prior weighted control",
                    )
                else:
                    require(
                        certificate["protocol"] == "projected-quota-v1"
                        and certificate["frame_kind"] == method.removeprefix("projected-")
                        and certificate["output"] == "interval",
                        "incorrect projected policy",
                    )
                audit = verify_any(certificate)
                same(worker["audit"], audit, "projection independent audit differs")
                require(
                    audit["exact_selection"] == (index < 7),
                    "unexpected exact-selection class",
                )
                proof = encoded({"case": certificate, "audit": audit})
                require(
                    type(worker["proof_json_bytes"]) is int
                    and worker["proof_json_bytes"] == len(proof)
                    and worker["proof_sha256"] == hashlib.sha256(proof).hexdigest(),
                    "projection proof bytes or digest differ",
                )
                fingerprints.add(worker["proof_sha256"])
                phases = worker["phases_seconds"]
                require(
                    set(phases)
                    == {"instances", "construction", "independent_audit", "serialization_and_hash"},
                    "incorrect projection clock phases",
                )
                clocks = [*phases.values(), worker["worker_seconds"], run["wall_seconds"]]
                require(
                    all(type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in clocks),
                    "invalid projection clock",
                )
                require(
                    math.isclose(sum(phases.values()), worker["worker_seconds"], abs_tol=1e-8)
                    and run["wall_seconds"] >= worker["worker_seconds"],
                    "inconsistent projection clocks",
                )
                require(
                    type(worker["sampled_executable_hwm_bytes"]) is int
                    and type(worker["resident_bytes"]) is int
                    and worker["sampled_executable_hwm_bytes"] >= worker["resident_bytes"] > 0,
                    "invalid projection memory observation",
                )
                require(
                    worker["memory_source"]
                    == "/proc/self/status after proof serialization, before worker output",
                    "incorrect projection memory scope",
                )
                require(
                    run["worker_output_bytes"] == len((json.dumps(worker) + "\n").encode()),
                    "incorrect projection worker byte count",
                )
                require(
                    audit["max_interval_width"] is not None
                    and Q(audit["max_interval_width"]) <= epsilon,
                    "projection numeric contract missing",
                )
                for quota, intervals in enumerate(quota_intervals):
                    p = next(p for p in certificate["profiles"] if p["up_to"] >= quota)
                    intervals.append((Q(p["lower"]), Q(p["upper"])))
                jobs += 1
                quotas += audit["quotas_certified"]
                exact_jobs += int(audit["exact_selection"])
                largest = max(largest, Q(audit["max_interval_width"]))
            require(
                len(fingerprints) == 1,
                "projection repetitions changed the mathematical certificate",
            )
            same(
                config["wall_seconds_median3"],
                statistics.median(r["wall_seconds"] for r in runs),
                "incorrect projection time median",
            )
            same(
                config["sampled_hwm_bytes_median3"],
                statistics.median(r["worker"]["sampled_executable_hwm_bytes"] for r in runs),
                "incorrect projection memory median",
            )
        require(
            all(max(lo for lo, _ in ps) <= min(hi for _, hi in ps) for ps in quota_intervals),
            "comparison policies certify disjoint quota prices",
        )
        if index < 7:
            reports = [config["runs3"][0]["worker"]["audit"] for config in configs.values()]
            require(
                len({r["path_structure_sha256"] for r in reports}) == 1
                and reports[0]["path_structure_sha256"] is not None,
                "control policies changed normalized edges, path labels or quota profiles",
            )
            for r in reports:
                require(r["frame_roots"] == 1, "strict-vertex control has extra roots")
                require(
                    r["label_records"] == (560 if index < 2 else 4960),
                    "matched path work changed",
                )
            for method in ("projected-distance", "projected-real-gcd", "projected-gram"):
                require(
                    configs[method]["runs3"][0]["worker"]["audit"]["gcd_divisions"] == 0,
                    "Gaussian gcd work appeared in an independent control",
                )
        if index in (1, 3):
            report = configs["projected-gaussian"]["runs3"][0]["worker"]["audit"]
            bits = 10 if index == 1 else 15
            require(
                report["frame_coordinate_bits"] == bits
                and report["verification_coordinate_bits"] > bits,
                "projection-domain counterexample or charged checker height differs",
            )
        if index in (4, 5, 6):
            base = rows[3]["configurations"]
            for method in ("projected-gaussian", "projected-gram"):
                old_case = base[method]["runs3"][0]["worker"]["case"]
                new_case = configs[method]["runs3"][0]["worker"]["case"]
                same(old_case["frame"], new_case["frame"], "complex scale changed normalized frame")
            for method, config in configs.items():
                report = config["runs3"][0]["worker"]["audit"]
                old_report = base[method]["runs3"][0]["worker"]["audit"]
                require(
                    report["path_structure_sha256"] == old_report["path_structure_sha256"],
                    "complex scale changed intrinsic path work",
                )
                bits = (128, 512, 2048)[index - 4]
                require(
                    report["input_coordinate_bits"] > bits
                    and report["output_numerator_bits"] > bits
                    and report["root_units_bits"] > bits
                    and report["input_coordinate_gcd_bits"] == 3,
                    "large input, output or coprime-factor accounting differs",
                )
                if method in ("projected-distance", "projected-real-gcd"):
                    require(
                        report["frame_coordinate_bits"] > bits
                        and report["verification_coordinate_bits"] > 2 * bits,
                        "raw-frame high-bit work disappeared",
                    )
    return {
        "jobs": jobs,
        "quotas_certified": quotas,
        "exact_selection_jobs": exact_jobs,
        "largest_interval_width": str(largest),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger",
        nargs="?",
        type=Path,
        default=HERE / "results" / "projected_gram_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
