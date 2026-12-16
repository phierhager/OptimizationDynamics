"""Independent admission of source-bound all-quota resource observations."""

from __future__ import annotations

import gzip
import hashlib
import json
import math
import statistics
import sys
from pathlib import Path

from verify_frontier import verify


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def positive(value: object) -> bool:
    return type(value) in (float, int) and math.isfinite(value) and value > 0


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def verify_artifact(artifact: dict, directory: Path | None = None) -> dict:
    here = Path(__file__).parent if directory is None else directory
    sources = {"grid.py", "frontier.py", "instances.py", "verify_frontier.py", "benchmark.py"}
    require(artifact["protocol"] == "all-quota-resources-v1", "unknown resource protocol")
    require(
        set(artifact["implementation_sha256"]) == sources
        and all(
            hashlib.sha256((here / name).read_bytes()).hexdigest() == digest
            for name, digest in artifact["implementation_sha256"].items()
        ),
        "a timed source changed",
    )
    identities, admitted = [], 0
    for row in artifact["measurements"]:
        identities.append(row["name"])
        signatures = set()
        require(set(row["configurations"]) == {"pareto", "all-labels"}, "incorrect methods")
        for mode, config in row["configurations"].items():
            jobs, hashes = config["runs3"], set()
            require(len(jobs) == 3, "three repetitions required")
            for job in jobs:
                worker = job["worker"]
                case, audit = worker["case"], worker["audit"]
                require(
                    verify(case) == audit
                    and case["mode"] == mode
                    and case["epsilon"] == row["epsilon"],
                    "invalid/mismatched all-quota certificate",
                )
                require(
                    len(case["instance"]["points"]) == row["receivers"]
                    and case["instance"]["name"] == row["name"],
                    "incorrect case identity",
                )
                proof = encoded({"case": case, "audit": audit})
                digest = hashlib.sha256(proof).hexdigest()
                hashes.add(digest)
                require(
                    worker["proof_sha256"] == digest and worker["proof_json_bytes"] == len(proof),
                    "proof digest/bytes mismatch",
                )
                require(
                    job["worker_output_bytes"] == len(json.dumps(worker).encode()) + 1,
                    "worker output bytes mismatch",
                )
                phases = worker["phases_seconds"]
                require(
                    set(phases)
                    == {"instances", "construction", "independent_audit", "serialization_and_hash"},
                    "invalid phases",
                )
                require(
                    all(positive(v) for v in phases.values())
                    and positive(job["wall_seconds"])
                    and positive(worker["worker_seconds"])
                    and job["wall_seconds"] >= worker["worker_seconds"]
                    and math.isclose(sum(phases.values()), worker["worker_seconds"], abs_tol=1e-10),
                    "inconsistent duration",
                )
                require(
                    type(worker["resident_bytes"]) is int
                    and type(worker["sampled_executable_hwm_bytes"]) is int
                    and 0 < worker["resident_bytes"] <= worker["sampled_executable_hwm_bytes"]
                    and worker["memory_source"]
                    == "/proc/self/status after proof serialization, before worker output",
                    "invalid RSS observation",
                )
                signatures.add(
                    encoded(
                        {
                            "instance": case["instance"],
                            "grid": case["grid"],
                            "frontier": [
                                (p["up_to"], p["perimeter_units"], p["lower"], p["upper"])
                                for p in case["profiles"]
                            ],
                        }
                    )
                )
                admitted += 1
            require(len(hashes) == 1, "repetitions produced different proofs")
            require(
                config["wall_seconds_median3"] == statistics.median(j["wall_seconds"] for j in jobs)
                and config["sampled_hwm_bytes_median3"]
                == statistics.median(j["worker"]["sampled_executable_hwm_bytes"] for j in jobs),
                "incorrect medians",
            )
        require(
            len(signatures) == 1 and row["matching_all_quota_bounds"] is True,
            "methods disagree on interval frontier",
        )
    require(
        identities
        == [
            "cloud-12-17",
            "cloud-20-17",
            "cloud-28-17",
            "weighted-16-29",
            "weighted-24-29",
            "weighted-32-29",
        ],
        "declared workload list differs",
    )
    return {
        "matched_instances": len(identities),
        "jobs": admitted,
        "all_quota_certificates_audited": True,
        "source_hashes_match": True,
        "observations": (
            "clocks and sampled current-executable RSS; mathematics checked independently"
        ),
    }


if __name__ == "__main__":
    source = Path(sys.argv[1])
    data = gzip.decompress(source.read_bytes()) if source.suffix == ".gz" else source.read_bytes()
    print(json.dumps(verify_artifact(json.loads(data)), sort_keys=True))
