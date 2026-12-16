"""Independent source, certificate and clock admission for Gaussian resource data."""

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

from verify_gaussian import same, verify_any
from verify_precision import require

HERE = Path(__file__).resolve().parent
POLICIES = ("uniform", "witness", "oriented-uniform", "primitive", "oriented")
SOURCES = {
    *(
        f"spectral_precision/{name}"
        for name in (
            "gaussian_frames.py",
            "gaussian_oracle.py",
            "verify_gaussian.py",
            "gaussian_cases.py",
            "benchmark_gaussian.py",
            "placements.py",
            "cases.py",
            "precision_oracle.py",
            "verify_precision.py",
        )
    ),
    *(
        f"spectral_frontier/{name}"
        for name in ("grid.py", "frontier.py", "instances.py", "verify_frontier.py", "benchmark.py")
    ),
}
COHORT = (
    (
        "radical-circle-16-inherited",
        15,
        "907390c74a1f945720565f5a312d4dfa5d2b192b5f2f953849e29cdaf931f025",
    ),
    (
        "radical-circle-16-reanchored",
        15,
        "36033176b405f4d0a70f6dec6c4b96e09c5906f77a8d34fa1f3b0841f6d28a9c",
    ),
    (
        "radical-circle-32-inherited",
        31,
        "9ab71d00d298cd5817405fb78c9b194f3143c272f879fce3fa5be6f54a5d2d68",
    ),
    (
        "radical-circle-32-reanchored",
        31,
        "7f93ce57d1d8725cbf1ae9aa8439c8144475d1d9170ffa1fab449d66ad222849",
    ),
    ("pell-polygon-20-p5", 19, "6830b26fceb79a6e88b48de28bac3a3001d728c5d2168bd4178a44ed728761ba"),
    ("integer-cloud-16", 16, "1c9849e67375f1904c1cc287cfc9ac1d8e9dd05b50640cdbc420f4e268ad2fb1"),
)


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    require(ledger["protocol"] == "gaussian-quota-resources-v1", "unknown resource protocol")
    same(ledger["policy_order"], list(POLICIES), "incorrect policy cohort")
    same(
        ledger["run_order"],
        [list(POLICIES[r:] + POLICIES[:r]) for r in range(3)],
        "incorrect rotated run order",
    )
    require(set(ledger["implementation_sha256"]) == SOURCES, "incorrect implementation closure")
    commit = ledger["base_source_commit"]
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid immutable source commit")
    if check_sources:
        require(
            subprocess.run(
                ["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=HERE, check=False
            ).returncode
            == 0,
            "source checkpoint is not an ancestor",
        )
        for name, digest in ledger["implementation_sha256"].items():
            require(
                hashlib.sha256((HERE.parent / name).read_bytes()).hexdigest() == digest,
                f"source differs from measurement: {name}",
            )
            source = subprocess.check_output(["git", "show", f"{commit}:research/{name}"], cwd=HERE)
            require(hashlib.sha256(source).hexdigest() == digest, "immutable source differs")
    rows = ledger["measurements"]
    require(len(rows) == len(COHORT), "missing workload")
    jobs, quotas, exact_jobs, largest = 0, 0, 0, Q()
    for index, (row, (name, receivers, digest)) in enumerate(zip(rows, COHORT, strict=True)):
        require(
            row["name"] == name and row["receivers"] == receivers == len(row["instance"]["points"]),
            "incorrect workload size or name",
        )
        require(
            hashlib.sha256(encoded(row["instance"])).hexdigest() == digest, "incorrect fixed input"
        )
        epsilon = Q(1, 1 << 80) if index < 4 else Q(1, 64)
        require(Q(row["epsilon"]) == epsilon, "incorrect workload tolerance")
        configurations = row["configurations"]
        require(set(configurations) == set(POLICIES), "missing comparison policy")
        for method, configuration in configurations.items():
            runs = configuration["runs3"]
            require(len(runs) == 3, "incorrect repetition count")
            fingerprints = set()
            for run in runs:
                worker, certificate = run["worker"], run["worker"]["case"]
                same(certificate["instance"], row["instance"], "mismatched comparison input")
                require(Q(certificate["epsilon"]) == epsilon, "mismatched comparison tolerance")
                if method in ("uniform", "witness"):
                    require(
                        certificate["protocol"] == "arithmetic-quota-precision-v1"
                        and certificate["method"] == method,
                        "incorrect precision control",
                    )
                elif method == "oriented-uniform":
                    require(
                        certificate["protocol"] == "oriented-quota-control-v1",
                        "incorrect orientation control",
                    )
                else:
                    require(
                        certificate["protocol"] == "gaussian-quota-v1"
                        and certificate["frame_kind"] == method
                        and certificate["output"] == "interval",
                        "incorrect Gaussian policy",
                    )
                    require(
                        certificate["recognition"]["accepted"] == (index < 4),
                        "incorrect recognition class",
                    )
                audit = verify_any(certificate)
                same(worker["audit"], audit, "saved independent audit mismatch")
                proof = encoded({"case": certificate, "audit": audit})
                require(
                    type(worker["proof_json_bytes"]) is int
                    and worker["proof_json_bytes"] == len(proof)
                    and worker["proof_sha256"] == hashlib.sha256(proof).hexdigest(),
                    "incorrect proof bytes or digest",
                )
                fingerprints.add(worker["proof_sha256"])
                phases = worker["phases_seconds"]
                require(
                    set(phases)
                    == {"instances", "construction", "independent_audit", "serialization_and_hash"},
                    "incorrect phase labels",
                )
                clocks = [*phases.values(), worker["worker_seconds"], run["wall_seconds"]]
                require(
                    all(type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in clocks),
                    "invalid clock",
                )
                require(
                    math.isclose(sum(phases.values()), worker["worker_seconds"], abs_tol=1e-8)
                    and run["wall_seconds"] >= worker["worker_seconds"],
                    "inconsistent clocks",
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
                    "incorrect memory sampling scope",
                )
                require(
                    run["worker_output_bytes"] == len((json.dumps(worker) + "\n").encode()),
                    "incorrect worker output bytes",
                )
                require(
                    audit["max_interval_width"] is not None
                    and Q(audit["max_interval_width"]) <= epsilon,
                    "missing numeric accuracy contract",
                )
                jobs += 1
                quotas += audit["quotas_certified"]
                exact_jobs += int(audit["exact_selection"])
                largest = max(largest, Q(audit["max_interval_width"]))
            require(len(fingerprints) == 1, "repetition changed the mathematical certificate")
            same(
                configuration["wall_seconds_median3"],
                statistics.median(r["wall_seconds"] for r in runs),
                "incorrect complete-job median",
            )
            same(
                configuration["sampled_hwm_bytes_median3"],
                statistics.median(r["worker"]["sampled_executable_hwm_bytes"] for r in runs),
                "incorrect memory median",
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
        "ledger", nargs="?", type=Path, default=HERE / "results" / "gaussian_resources.json.gz"
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
