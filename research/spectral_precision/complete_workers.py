"""Reusable complete-worker clocks, deterministic proof sharing and raw receipts."""

from __future__ import annotations

import hashlib
import json
import statistics
import subprocess
import sys
import time
from collections.abc import Callable
from pathlib import Path


def encoded(value: object) -> bytes:
    """Canonical proof serialization, independently reproduced by the auditors."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def measure_worker(
    stage: Callable[[], tuple], construct: Callable[..., dict], admit: Callable[[dict], dict]
) -> dict:
    """Measure generation, construction, checking and full serialization inside one worker."""
    start = time.perf_counter()
    inputs = stage()
    staged = time.perf_counter()
    certificate = construct(*inputs)
    constructed = time.perf_counter()
    audit = admit(certificate)
    checked = time.perf_counter()
    proof = encoded({"case": certificate, "audit": audit})
    digest = hashlib.sha256(proof).hexdigest()
    serialized = time.perf_counter()
    memory = dict(
        line.split(":", 1)
        for line in Path("/proc/self/status").read_text().splitlines()
        if ":" in line
    )
    return {
        "case": certificate,
        "audit": audit,
        "proof_sha256": digest,
        "proof_json_bytes": len(proof),
        "worker_seconds": serialized - start,
        "phases_seconds": {
            "instances": staged - start,
            "construction": constructed - staged,
            "independent_audit": checked - constructed,
            "serialization_and_hash": serialized - checked,
        },
        "sampled_executable_hwm_bytes": int(memory["VmHWM"].split()[0]) * 1024,
        "resident_bytes": int(memory["VmRSS"].split()[0]) * 1024,
        "memory_source": "/proc/self/status after proof serialization, before worker output",
    }


def collect(
    script: Path,
    count: int,
    make_case: Callable[[int], tuple],
    policies_for: Callable[[int], tuple],
    admit: Callable[[dict], dict],
) -> list:
    """Retain three rotated fresh repetitions of every predeclared applicable policy."""
    measurements = []
    for index in range(count):
        instance, epsilon = make_case(index)
        policies = policies_for(index)
        runs = {method: [] for method in policies}
        payloads, fingerprints, orders = {}, {}, []
        for repetition in range(3):
            offset = (index + 2 * repetition) % len(policies)
            order = policies[offset:] + policies[:offset]
            orders.append(list(order))
            for method in order:
                start = time.perf_counter()
                process = subprocess.run(
                    [sys.executable, str(script), "--worker", str(index), method],
                    capture_output=True,
                    check=True,
                    timeout=300,
                )
                wall = time.perf_counter() - start
                if process.stderr:
                    raise RuntimeError(process.stderr.decode())
                result = json.loads(process.stdout)
                payload = {"case": result.pop("case"), "audit": result.pop("audit")}
                proof = encoded(payload)
                if (
                    hashlib.sha256(proof).hexdigest() != result["proof_sha256"]
                    or len(proof) != result["proof_json_bytes"]
                ):
                    raise ArithmeticError("worker proof digest or byte count differs")
                if method in fingerprints:
                    if proof != fingerprints[method]:
                        raise ArithmeticError("repetitions changed the mathematical proof")
                else:
                    if admit(payload["case"]) != payload["audit"]:
                        raise ArithmeticError("parent mathematical admission differs")
                    payloads[method], fingerprints[method] = payload, proof
                runs[method].append(
                    {
                        "wall_seconds": wall,
                        "worker_output_bytes": len(process.stdout),
                        "worker_output_sha256": hashlib.sha256(process.stdout).hexdigest(),
                        "worker": result,
                    }
                )
                print(
                    f"case {index + 1}/{count}, repetition {repetition + 1}/3, "
                    f"{method}: {wall:.4f}s",
                    file=sys.stderr,
                    flush=True,
                )
        measurements.append(
            {
                "name": instance["name"],
                "instance": instance,
                "epsilon": str(epsilon),
                "receivers": len(instance["points"]),
                "run_order": orders,
                "configurations": {
                    method: {
                        "proof": payloads[method],
                        "runs3": jobs,
                        "wall_seconds_median3": statistics.median(r["wall_seconds"] for r in jobs),
                        "sampled_hwm_bytes_median3": statistics.median(
                            r["worker"]["sampled_executable_hwm_bytes"] for r in jobs
                        ),
                    }
                    for method, jobs in runs.items()
                },
            }
        )
    return measurements
