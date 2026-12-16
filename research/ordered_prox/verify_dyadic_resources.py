"""Independent audit of saved matched ordinary-output resource jobs.

Arithmetic/proof hashes and record consistency are checkable here. Timings
and Linux RSS observations are recorded measurements, not kernel theorems.
"""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import sys
from pathlib import Path

from verify_dyadic_pep import verify_case


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def positive(value: object) -> bool:
    return type(value) in (float, int) and math.isfinite(value) and value > 0


def verify_artifact(artifact: dict, directory: Path | None = None) -> dict:
    here = Path(__file__).parent if directory is None else directory
    expected_sources = {
        "dyadic_pep.py",
        "verify_dyadic_pep.py",
        "benchmark_dyadic_pep.py",
        "geometric_pep.py",
        "verify_geometric_pep.py",
    }
    if set(artifact["implementation_sha256"]) != expected_sources or any(
        hashlib.sha256((here / name).read_bytes()).hexdigest() != digest
        for name, digest in artifact["implementation_sha256"].items()
    ):
        raise ValueError("timed implementation changed")
    count = 0
    horizons = []
    for row in artifact["measurements"]:
        horizon, bits = int(row["horizon"]), row["accuracy_bits"]
        horizons.append(horizon)
        if set(row["configurations"]) != {"direct", "expanded"}:
            raise ValueError("missing matched method")
        common_proof = None
        for name, configuration in row["configurations"].items():
            jobs = configuration["runs3"]
            if len(jobs) != 3:
                raise ValueError("three repetitions are required")
            for job in jobs:
                worker = job["worker"]
                case, audit = worker["case"], worker["audit"]
                if audit != verify_case(case) or (
                    int(audit["horizon"]),
                    int(audit["accuracy_bits"]),
                ) != (
                    horizon,
                    bits,
                ):
                    raise ValueError("incorrect independent audit or job identity")
                proof = encoded({"case": case, "audit": audit})
                digest = hashlib.sha256(proof).hexdigest()
                if (
                    digest != worker["proof_sha256"]
                    or digest != row["identical_proof_sha256"]
                    or len(proof) != worker["proof_json_bytes"]
                    or (common_proof is not None and proof != common_proof)
                ):
                    raise ValueError("different ordinary output or incorrect proof bytes")
                common_proof = proof
                if job["worker_output_bytes"] != len(json.dumps(worker).encode()) + 1:
                    raise ValueError("incorrect complete worker-output bytes")
                phases = worker["phases_seconds"]
                if set(phases) != {
                    "dispatch",
                    "construction",
                    "independent_audit",
                    "serialization_and_hash",
                }:
                    raise ValueError("incorrect phase accounting")
                if (
                    not all(positive(v) for v in phases.values())
                    or not positive(job["wall_seconds"])
                    or not positive(worker["worker_seconds"])
                    or not math.isclose(
                        sum(phases.values()), worker["worker_seconds"], abs_tol=1e-10
                    )
                    or job["wall_seconds"] < worker["worker_seconds"]
                ):
                    raise ValueError("inconsistent measured duration")
                if not (
                    type(worker["resident_bytes"]) is int
                    and type(worker["peak_process_rss_bytes"]) is int
                    and 0 < worker["resident_bytes"] <= worker["peak_process_rss_bytes"]
                    and worker["memory_source"] == "/proc/self/status after proof serialization"
                ):
                    raise ValueError("invalid observed executable memory")
                exponent = int(case["analytic_interval"]["upper"]["correction_power_two"])
                expanded_bits = worker["exact_upper_denominator_bits_materialized"]
                if type(expanded_bits) is not int or expanded_bits != (
                    0 if name == "direct" else exponent + 1
                ):
                    raise ValueError("incorrect expanded representation record")
                count += 1
            if configuration["wall_seconds_median3"] != statistics.median(
                j["wall_seconds"] for j in jobs
            ):
                raise ValueError("incorrect median duration")
            if configuration["peak_rss_bytes_median3"] != statistics.median(
                j["worker"]["peak_process_rss_bytes"] for j in jobs
            ):
                raise ValueError("incorrect median RSS")
    if not horizons or horizons != sorted(set(horizons)):
        raise ValueError("duplicate or unordered resource jobs")
    return {
        "jobs": count,
        "matched_outputs": len(horizons),
        "source_hashes_match": True,
        "all_ordinary_brackets_audited": True,
        "clocks_and_rss": "observed, with consistency checked",
        "theory_setup": "reused and excluded for both methods",
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
