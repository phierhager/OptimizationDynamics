"""Independent admission checks for the saved arithmetic-precision resource ledger."""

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

from verify_precision import require, verify

HERE = Path(__file__).resolve().parent
SOURCES = {
    *(
        f"spectral_precision/{name}"
        for name in (
            "placements.py",
            "precision_oracle.py",
            "verify_precision.py",
            "cases.py",
            "benchmark_precision.py",
        )
    ),
    *(
        f"spectral_frontier/{name}"
        for name in ("grid.py", "frontier.py", "instances.py", "verify_frontier.py", "benchmark.py")
    ),
}


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    require(ledger["protocol"] == "arithmetic-precision-resources-v1", "unknown resource protocol")
    require(set(ledger["implementation_sha256"]) == SOURCES, "incorrect source closure")
    if check_sources:
        commit = ledger["base_source_commit"]
        require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "invalid immutable source commit")
        for name, digest in ledger["implementation_sha256"].items():
            require(
                hashlib.sha256((HERE.parent / name).read_bytes()).hexdigest() == digest,
                f"source differs from measurement: {name}",
            )
            source = subprocess.check_output(
                ["git", "show", f"{commit}:research/{name}"],
                cwd=HERE.parent.parent,
            )
            require(hashlib.sha256(source).hexdigest() == digest, "immutable source differs")
    expected = [
        ("integral-circle-16", 15),
        ("integral-circle-32", 31),
        ("integral-circle-64", 63),
        ("mixed-right-triangle", 3),
        ("pell-polygon-20-p5", 19),
        ("integer-cloud-16", 16),
    ]
    require(
        [(row["name"], row["receivers"]) for row in ledger["measurements"]] == expected,
        "incorrect workload cohort",
    )
    jobs, quotas, worst_width = 0, 0, Q()
    for index, row in enumerate(ledger["measurements"]):
        epsilon = Q(1, 1 << 80) if index < 4 else Q(1, 64)
        require(Q(row["epsilon"]) == epsilon, "incorrect workload tolerance")
        require(row["receivers"] == len(row["instance"]["points"]), "incorrect receiver count")
        configurations = row["configurations"]
        require(set(configurations) == {"uniform", "witness"}, "missing comparison policy")
        normalizations, final_precisions = [], {}
        for method, configuration in configurations.items():
            runs = configuration["runs3"]
            require(len(runs) == 3, "incorrect repetition count")
            fingerprints = set()
            for run in runs:
                worker = run["worker"]
                certificate = worker["case"]
                require(
                    certificate["instance"] == row["instance"]
                    and certificate["method"] == method
                    and Q(certificate["epsilon"]) == epsilon,
                    "mismatched comparison input",
                )
                audit = verify(certificate)
                require(audit == worker["audit"], "saved audit mismatch")
                proof = encoded({"case": certificate, "audit": audit})
                require(
                    len(proof) == worker["proof_json_bytes"]
                    and hashlib.sha256(proof).hexdigest() == worker["proof_sha256"],
                    "incorrect proof byte count or digest",
                )
                fingerprints.add(worker["proof_sha256"])
                phases = list(worker["phases_seconds"].values())
                require(
                    set(worker["phases_seconds"])
                    == {
                        "instances",
                        "construction",
                        "independent_audit",
                        "serialization_and_hash",
                    },
                    "incorrect phase labels",
                )
                require(
                    len(phases) == 4
                    and all(
                        type(t) in (int, float) and math.isfinite(t) and t >= 0 for t in phases
                    ),
                    "invalid phase clock",
                )
                require(
                    math.isclose(sum(phases), worker["worker_seconds"], abs_tol=1e-8),
                    "phase clocks do not sum to the worker clock",
                )
                require(
                    math.isfinite(run["wall_seconds"])
                    and run["wall_seconds"] >= worker["worker_seconds"] >= 0,
                    "invalid complete-job clock",
                )
                require(
                    worker["sampled_executable_hwm_bytes"] >= worker["resident_bytes"] > 0,
                    "invalid sampled memory",
                )
                require(
                    run["worker_output_bytes"] > worker["proof_json_bytes"],
                    "invalid worker output byte count",
                )
                normalizations.append(encoded(certificate["normalization"]))
                final_precisions[method] = audit["extra_edge_bits"]
                jobs += 1
                quotas += audit["quotas_certified"]
                worst_width = max(worst_width, Q(audit["max_interval_width"]))
            require(len(fingerprints) == 1, "repetitions changed the mathematical certificate")
            require(
                configuration["wall_seconds_median3"]
                == statistics.median(run["wall_seconds"] for run in runs),
                "incorrect wall-time median",
            )
            require(
                configuration["sampled_hwm_bytes_median3"]
                == statistics.median(run["worker"]["sampled_executable_hwm_bytes"] for run in runs),
                "incorrect memory median",
            )
        require(len(set(normalizations)) == 1, "comparison used different coordinate normalization")
        require(
            final_precisions["witness"] <= final_precisions["uniform"],
            "adaptive precision exceeded the uniform stopping bound",
        )
    return {"jobs": jobs, "quotas_certified": quotas, "largest_interval_width": str(worst_width)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger", type=Path, nargs="?", default=HERE / "results" / "arithmetic_resources.json.gz"
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
