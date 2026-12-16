"""Audit matched interval jobs and the separately recorded theory-setup ledger."""

from __future__ import annotations

import hashlib
import json
import math
import statistics
import sys
from fractions import Fraction as Q
from pathlib import Path

from verify_causal_pep import verify_case as verify_graph
from verify_geometric_pep import expand_bounds, verify_case

ROOT = Path(__file__).resolve().parents[2]


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def duration(value: object) -> None:
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
        raise ValueError("invalid observed duration")


def dependency_pins_match(recorded_text: str, current_text: str) -> bool:
    recorded = json.loads(recorded_text)["packages"]
    current = {p["name"]: p for p in json.loads(current_text)["packages"]}
    return all(
        p["name"] in current
        and (current[p["name"]].get("url"), current[p["name"]].get("rev")) == (p["url"], p["rev"])
        for p in recorded
    )


def verify_measurement(row: dict) -> dict:
    horizon, bits = row["horizon"], row["accuracy_bits"]
    if type(horizon) is not int or type(bits) is not int or not 3 <= horizon <= 64 or bits < 0:
        raise ValueError("invalid matched horizon/width")
    if set(row["configurations"]) != {"analytic", "graph"}:
        raise ValueError("incomplete matched comparison")
    bounds = []
    for name, config in row["configurations"].items():
        case = config["case"]
        if name == "analytic":
            audit = verify_case(case)
            if (case["horizon"], case["accuracy_bits"]) != (str(horizon), str(bits)):
                raise ValueError("symbolic certificate has a different contract")
            lower, upper = expand_bounds(case)
        else:
            audit = verify_graph(case)
            if case["horizon"] != horizon:
                raise ValueError("graph certificate has a different horizon")
            lower, upper = Q(case["lower"]), Q(case["upper"])
        if upper - lower > Q(1, 2**bits):
            raise ValueError("matched width contract failed")
        actual = [str(lower), str(upper)]
        bounds.append(actual)
        if row["identical_bounds"] != actual or len(config["runs3"]) != 3:
            raise ValueError("intervals differ or repetitions are incomplete")
        payload = encoded({"case": case, "audit": audit})
        digest = hashlib.sha256(payload).hexdigest()
        for job in config["runs3"]:
            worker = job["worker"]
            if worker["status"] != "certified" or worker["audit"] != audit:
                raise ValueError("incorrect independent audit record")
            if (
                worker["bounds"] != actual
                or worker["proof_sha256"] != digest
                or (worker["proof_json_bytes"] != len(payload))
            ):
                raise ValueError("incorrect bound or serialized proof record")
            if set(worker["phases_seconds"]) != {
                "staging_and_imports",
                "construction",
                "independent_audit_and_small_bound_adapter",
                "serialization_and_hash",
            }:
                raise ValueError("incorrect timed phases")
            for value in (
                job["wall_seconds"],
                worker["worker_seconds"],
                *worker["phases_seconds"].values(),
            ):
                duration(value)
            if abs(sum(worker["phases_seconds"].values()) - worker["worker_seconds"]) > 1e-6 or (
                job["wall_seconds"] < worker["worker_seconds"]
            ):
                raise ValueError("inconsistent complete-job duration")
            if (
                worker["memory_source"] != "/proc/self/status after proof serialization"
                or any(
                    type(worker[key]) is not int or worker[key] <= 0
                    for key in ("peak_process_rss_bytes", "resident_bytes")
                )
                or worker["peak_process_rss_bytes"] < worker["resident_bytes"]
            ):
                raise ValueError("incorrect sampled native memory record")
            full_output = {**worker, "case": case}
            if job["worker_output_bytes"] != len(json.dumps(full_output).encode()) + 1:
                raise ValueError("incorrect captured worker-output size")
        expected = statistics.median(job["wall_seconds"] for job in config["runs3"])
        if config["cold_seconds_median3"] != expected:
            raise ValueError("incorrect complete-job median")
    if bounds[0] != bounds[1]:
        raise ValueError("different mathematical intervals")
    return {"horizon": horizon, "jobs": 6, "identical_bounds": bounds[0]}


def verify_theory(setup: dict) -> dict:
    roots = [
        "OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation",
        "OptimizationDynamics.Convergence.OnlineLearning.GeometricPerturbation",
        "OptimizationDynamicsTest.GeometricPerturbation",
    ]
    if setup["command"] != ["lake", "env", "leanchecker", "-v", *roots] or (
        setup["build_validation"]["command"] != ["lake", "build", "--wfail", *roots]
    ):
        raise ValueError("theory verification uses different roots or commands")
    build = setup["build_validation"]
    duration(build["wall_seconds"])
    if build["returncode"] != 0 or "Build completed successfully" not in build["output"]:
        raise ValueError("cached proof build did not pass")
    if setup["per_certificate_replay"] is not False or len(setup["runs3"]) != 3:
        raise ValueError("incorrect theory reuse or replay repetitions")
    for run in setup["runs3"]:
        duration(run["wall_seconds"])
        if run["returncode"] != 0 or set(run["output"].splitlines()) != {
            f"replaying {root}" for root in roots
        }:
            raise ValueError("kernel replay did not check the intended roots")
        if hashlib.sha256(run["output"].encode()).hexdigest() != run["output_sha256"]:
            raise ValueError("incorrect kernel replay transcript digest")
        if any(
            type(run[key]) is not int or run[key] <= 0
            for key in ("memory_samples", "sampled_leanchecker_vmhwm_bytes")
        ):
            raise ValueError("invalid sampled kernel memory record")
    median = statistics.median(run["wall_seconds"] for run in setup["runs3"])
    if setup["wall_seconds_median3"] != median:
        raise ValueError("incorrect kernel setup median")
    sources = {
        "OptimizationDynamics/Dynamics/OnlineLearning/SharedPerturbation.lean",
        "OptimizationDynamics/Dynamics/OnlineLearning/PeriodicScalar.lean",
        "OptimizationDynamics/Dynamics/OnlineLearning/GeometricScalar.lean",
        "OptimizationDynamics/Dynamics/OnlineLearning/GeometricBellman.lean",
        "OptimizationDynamics/LowerBound/OnlineLearning/ScalarTracking.lean",
        "OptimizationDynamics/LowerBound/OnlineLearning/PeriodicPerturbation.lean",
        "OptimizationDynamics/Convergence/OnlineLearning/GeometricPerturbation.lean",
        "OptimizationDynamicsTest/GeometricPerturbation.lean",
    }
    if set(setup["proof_source_sha256"]) != sources:
        raise ValueError("incomplete proof-source binding")
    for path in sources:
        if (
            hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            != setup["proof_source_sha256"][path]
        ):
            raise ValueError("proof source changed since measured replay")
    if (
        hashlib.sha256(setup["lake_manifest_text"].encode()).hexdigest()
        != (setup["lake_manifest_sha256"])
    ):
        raise ValueError("archived dependency manifest digest is incorrect")
    if (ROOT / "lean-toolchain").read_text().strip() != setup["lean_toolchain"] or not (
        dependency_pins_match(
            setup["lake_manifest_text"], (ROOT / "lake-manifest.json").read_text()
        )
    ):
        raise ValueError("theory dependencies differ from the replay record")
    return {
        "replay_records": 3,
        "cached_build_seconds": build["wall_seconds"],
        "kernel_seconds_median3": median,
        "observation_scope": "transcript/source consistency; clocks and RSS remain observations",
    }


def verify_artifact(artifact: dict) -> dict:
    source_names = {
        "geometric_pep.py",
        "verify_geometric_pep.py",
        "benchmark_geometric_pep.py",
        "periodic_pep.py",
        "causal_pep.py",
        "verify_causal_pep.py",
        "benchmark_causal_pep.py",
    }
    if set(artifact["implementation_sha256"]) != source_names:
        raise ValueError("incomplete measured source binding")
    for name in source_names:
        actual = hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
        if actual != artifact["implementation_sha256"][name]:
            raise ValueError("measured implementation changed")
    if artifact["timing_conditions"] != (
        "no concurrent local proof builds or audits during final timing jobs"
    ):
        raise ValueError("unexpected measurement conditions")
    theory = verify_theory(artifact["universal_theory"])
    measurements = [verify_measurement(row) for row in artifact["measurements"]]
    if [(row["horizon"], row["accuracy_bits"]) for row in artifact["measurements"]] != [
        (16, 4),
        (24, 7),
        (32, 10),
    ]:
        raise ValueError("incomplete matched-width measurements")
    return {
        "jobs": sum(row["jobs"] for row in measurements),
        "theory": theory,
        "all_intervals_identical_and_certified": True,
    }


if __name__ == "__main__":
    print(json.dumps(verify_artifact(json.loads(Path(sys.argv[1]).read_text())), sort_keys=True))
