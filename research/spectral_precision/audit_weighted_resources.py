"""Independent admission for coordinate, weight and complete-budget measurements."""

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

from audit_gaussian_resources import COHORT, SOURCES, encoded
from verify_content import verify_any
from verify_gaussian import same
from verify_precision import require

HERE = Path(__file__).resolve().parent
POLICIES = (
    "oriented-uniform",
    "primitive",
    "oriented",
    "content-raw",
    "content-oriented",
    "joint",
    "budget",
    "budget-plus-one",
)
EXPECTED_SOURCES = SOURCES | {
    f"spectral_precision/{name}"
    for name in (
        "content_oracle.py",
        "verify_content.py",
        "budget_frames.py",
        "verify_budget.py",
        "benchmark_content.py",
    )
}
FORMAL_FILES = {
    f"OptimizationDynamics/ForMathlib/NumberTheory/GaussianInt/{name}.lean"
    for name in ("Content", "Height", "HeightBudget")
}


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    require(
        ledger["protocol"] == "weighted-frame-resources-v1", "unknown weighted resource protocol"
    )
    same(ledger["policy_order"], list(POLICIES), "incorrect weighted policy cohort")
    same(
        ledger["run_order"],
        [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "incorrect weighted run order",
    )
    require(
        set(ledger["implementation_sha256"]) == EXPECTED_SOURCES,
        "incorrect weighted source closure",
    )
    require(set(ledger["formal_support_sha256"]) == FORMAL_FILES, "incorrect formal source closure")
    commit = ledger["base_source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid weighted source commit")
    if check_sources:
        require(
            subprocess.run(
                ["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=HERE, check=False
            ).returncode
            == 0,
            "weighted source is not an ancestor",
        )
        paths = {
            **{f"research/{p}": h for p, h in ledger["implementation_sha256"].items()},
            **ledger["formal_support_sha256"],
        }
        for name, digest in paths.items():
            require(
                hashlib.sha256((HERE.parent.parent / name).read_bytes()).hexdigest() == digest,
                f"weighted source changed: {name}",
            )
            blob = subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=HERE)
            require(hashlib.sha256(blob).hexdigest() == digest, "immutable weighted source differs")
    rows = ledger["measurements"]
    require(len(rows) == len(COHORT), "missing weighted workload")
    jobs, quotas, exact_jobs, largest = 0, 0, 0, Q()
    for index, (row, (name, n, digest)) in enumerate(zip(rows, COHORT, strict=True)):
        require(
            row["name"] == name and row["receivers"] == n == len(row["instance"]["points"]),
            "incorrect weighted case size",
        )
        require(
            hashlib.sha256(encoded(row["instance"])).hexdigest() == digest,
            "weighted case input changed",
        )
        epsilon = Q(1, 1 << 80) if index < 4 else Q(1, 64)
        require(Q(row["epsilon"]) == epsilon, "weighted case tolerance changed")
        configs = row["configurations"]
        require(set(configs) == set(POLICIES), "missing weighted comparison")
        quota_intervals = [[] for _ in range(n + 1)]
        for method, config in configs.items():
            runs = config["runs3"]
            require(len(runs) == 3, "weighted repetition count differs")
            fingerprints = set()
            for run in runs:
                worker = run["worker"]
                certificate = worker["case"]
                same(certificate["instance"], row["instance"], "weighted worker input differs")
                require(Q(certificate["epsilon"]) == epsilon, "weighted worker tolerance differs")
                if method == "oriented-uniform":
                    require(
                        certificate["protocol"] == "oriented-quota-control-v1",
                        "incorrect uniform orientation control",
                    )
                elif method in ("primitive", "oriented"):
                    require(
                        certificate["protocol"] == "gaussian-quota-v1"
                        and certificate["frame_kind"] == method
                        and certificate["output"] == "interval",
                        "incorrect Gaussian comparison",
                    )
                else:
                    require(
                        certificate["protocol"] == "content-quota-v1"
                        and certificate["frame_kind"] == method.removeprefix("content-")
                        and certificate["output"] == "interval",
                        "incorrect weighted policy",
                    )
                audit = verify_any(certificate)
                same(worker["audit"], audit, "weighted independent audit differs")
                require(
                    audit["exact_selection"] == (index < 4 and method != "oriented-uniform"),
                    "unexpected exact-selection class",
                )
                proof = encoded({"case": certificate, "audit": audit})
                require(
                    type(worker["proof_json_bytes"]) is int
                    and worker["proof_json_bytes"] == len(proof)
                    and worker["proof_sha256"] == hashlib.sha256(proof).hexdigest(),
                    "weighted proof bytes or digest differ",
                )
                fingerprints.add(worker["proof_sha256"])
                phases = worker["phases_seconds"]
                require(
                    set(phases)
                    == {"instances", "construction", "independent_audit", "serialization_and_hash"},
                    "incorrect weighted clock phases",
                )
                clocks = [*phases.values(), worker["worker_seconds"], run["wall_seconds"]]
                require(
                    all(type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in clocks),
                    "invalid weighted clock",
                )
                require(
                    math.isclose(sum(phases.values()), worker["worker_seconds"], abs_tol=1e-8)
                    and run["wall_seconds"] >= worker["worker_seconds"],
                    "inconsistent weighted clocks",
                )
                require(
                    type(worker["sampled_executable_hwm_bytes"]) is int
                    and type(worker["resident_bytes"]) is int
                    and worker["sampled_executable_hwm_bytes"] >= worker["resident_bytes"] > 0,
                    "invalid weighted memory observation",
                )
                require(
                    worker["memory_source"]
                    == "/proc/self/status after proof serialization, before worker output",
                    "incorrect weighted memory scope",
                )
                require(
                    run["worker_output_bytes"] == len((json.dumps(worker) + "\n").encode()),
                    "incorrect weighted worker byte count",
                )
                require(
                    audit["max_interval_width"] is not None
                    and Q(audit["max_interval_width"]) <= epsilon,
                    "weighted numeric contract missing",
                )
                for quota, intervals in enumerate(quota_intervals):
                    p = next(p for p in certificate["profiles"] if p["up_to"] >= quota)
                    intervals.append((Q(p["lower"]), Q(p["upper"])))
                jobs += 1
                quotas += audit["quotas_certified"]
                exact_jobs += int(audit["exact_selection"])
                largest = max(largest, Q(audit["max_interval_width"]))
            require(
                len(fingerprints) == 1, "weighted repetitions changed the mathematical certificate"
            )
            same(
                config["wall_seconds_median3"],
                statistics.median(r["wall_seconds"] for r in runs),
                "incorrect weighted time median",
            )
            same(
                config["sampled_hwm_bytes_median3"],
                statistics.median(r["worker"]["sampled_executable_hwm_bytes"] for r in runs),
                "incorrect weighted memory median",
            )
        require(
            all(max(lo for lo, _ in ps) <= min(hi for _, hi in ps) for ps in quota_intervals),
            "comparison policies certify disjoint quota prices",
        )
        if index < 4:
            old = configs["oriented"]["runs3"][0]["worker"]["case"]
            joint = configs["joint"]["runs3"][0]["worker"]["case"]
            same(joint["frame"], old["frame"], "joint control changed coordinates")
            for key in (
                "frame_coordinate_bits",
                "frame_roots",
                "label_records",
                "transition_relaxations",
            ):
                require(
                    old["resources"][key] == joint["resources"][key],
                    "cost normalization changed geometric work",
                )
            factor = old["frame"]["length_scale"]
            expected_edges = [
                [factor * v for v in r] for r in joint["inner"]["geometry"]["edge_units"]
            ]
            same(old["inner"]["grid"]["edge_units"], expected_edges, "incorrect joint cost factor")
        if index in (1, 3):
            fixed = configs["budget"]["runs3"][0]["worker"]["audit"]
            extra = configs["budget-plus-one"]["runs3"][0]["worker"]["audit"]
            bits, roots = (10, 3) if index == 1 else (15, 7)
            require(
                fixed["frame_coordinate_bits"] == bits
                and fixed["frame_roots"] == roots
                and fixed["budget_candidates"] == 40,
                "fixed-budget frontier differs",
            )
            require(
                extra["frame_coordinate_bits"] == bits + 1
                and extra["frame_roots"] == 1
                and extra["budget_candidates"] == 192,
                "one-bit frontier differs",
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
        default=HERE / "results" / "weighted_frame_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
