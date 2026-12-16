"""Independent admission of saved selection jobs and observed resource costs."""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import sys
from pathlib import Path

from verify import verify_case


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def positive(value: object) -> bool:
    return type(value) in (float, int) and math.isfinite(value) and value > 0


def verify_artifact(artifact: dict, directory: Path | None = None) -> dict:
    here = Path(__file__).parent if directory is None else directory
    sources = {"geometry.py", "instances.py", "selection.py", "verify.py", "benchmark.py"}
    if set(artifact["implementation_sha256"]) != sources or any(
        hashlib.sha256((here / name).read_bytes()).hexdigest() != digest
        for name, digest in artifact["implementation_sha256"].items()
    ):
        raise ValueError("a timed implementation changed")
    admitted, identities = 0, []
    for row in artifact["measurements"]:
        identities.append((row["size"], row["kind"]))
        signatures = set()
        if set(row["configurations"]) != {"chain", "coverage"} or row["epsilon"] != "1/32":
            raise ValueError("incorrect matched configurations or accuracy")
        for mode, configuration in row["configurations"].items():
            jobs = configuration["runs3"]
            if len(jobs) != 3:
                raise ValueError("three repetitions are required")
            method_hashes = set()
            for job in jobs:
                worker = job["worker"]
                case, audit = worker["case"], worker["audit"]
                if (
                    audit != verify_case(case)
                    or case["representation"] != mode
                    or case["epsilon"] != row["epsilon"]
                ):
                    raise ValueError("invalid or mismatched selection admission")
                if (
                    len(case["instance"]["points"]) != row["size"]
                    or case["instance"]["name"] != f"{row['kind']}-{row['size']}"
                ):
                    raise ValueError("incorrect benchmark instance identity")
                proof = encoded({"case": case, "audit": audit})
                digest = hashlib.sha256(proof).hexdigest()
                method_hashes.add(digest)
                if digest != worker["proof_sha256"] or len(proof) != worker["proof_json_bytes"]:
                    raise ValueError("incorrect proof hash or bytes")
                if job["worker_output_bytes"] != len(json.dumps(worker).encode()) + 1:
                    raise ValueError("incorrect complete worker-output bytes")
                phases = worker["phases_seconds"]
                if set(phases) != {
                    "instance_generation",
                    "adaptive_construction_and_native_imports",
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
                    raise ValueError("inconsistent observed duration")
                if not (
                    type(worker["resident_bytes"]) is int
                    and type(worker["peak_process_rss_bytes"]) is int
                    and 0 < worker["resident_bytes"] <= worker["peak_process_rss_bytes"]
                    and worker["memory_source"] == "/proc/self/status after proof serialization"
                ):
                    raise ValueError("invalid executable memory observation")
                attempts = case["attempts"]
                schedule = [(a["resolution"], a["capacity_bits"]) for a in attempts]
                if not schedule or schedule[0] != (1, 8):
                    raise ValueError("incorrect refinement start")
                for (n, p), (nn, pp) in zip(schedule, schedule[1:], strict=False):
                    if (nn, pp) not in ((2 * n, p), (n, p + 4)):
                        raise ValueError("invalid geometric/precision refinement step")
                signatures.add(
                    (tuple(case["selected"]), case["lower"], case["upper"], tuple(schedule))
                )
                admitted += 1
            if len(method_hashes) != 1:
                raise ValueError("nondeterministic repeated proof outputs")
            if configuration["wall_seconds_median3"] != statistics.median(
                j["wall_seconds"] for j in jobs
            ):
                raise ValueError("incorrect median duration")
            if configuration["peak_rss_bytes_median3"] != statistics.median(
                j["worker"]["peak_process_rss_bytes"] for j in jobs
            ):
                raise ValueError("incorrect median RSS")
        if len(signatures) != 1 or row["matching_selection_bounds_and_refinements"] is not True:
            raise ValueError("the methods differ in output or refinement contract")
    if not identities or identities != sorted(set(identities)):
        raise ValueError("duplicate or unordered workloads")
    return {
        "jobs": admitted,
        "matched_instances": len(identities),
        "all_discrete_selection_certificates_audited": True,
        "source_hashes_match": True,
        "observations": "clocks/RSS and intermediate instrumentation; final mathematics checked",
        "setup_scope": "installation and Lean setup excluded; all adaptive queries included",
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
