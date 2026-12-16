"""Matched ordinary-output jobs: sparse rounding versus full exact expansion.

Both actors return identical bit-minimal dyadic brackets and pass the same
independent checker. Three rotated fresh-process repetitions, with process
wall time and current-executable VmHWM. Fixed universal theorem setup is
reused in both methods and excluded, explicitly, from these query timings.
"""

from __future__ import annotations

import hashlib
import json
import platform
import statistics
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

from dyadic_pep import construct as direct
from geometric_pep import construct as analytic
from verify_dyadic_pep import verify_case

HERE = Path(__file__).resolve().parent
SOURCES = (
    "dyadic_pep.py",
    "verify_dyadic_pep.py",
    "benchmark_dyadic_pep.py",
    "geometric_pep.py",
    "verify_geometric_pep.py",
)


def encoded(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def expanded(horizon: int, bits: int) -> tuple[dict, int]:
    if type(horizon) is not int or not 3 <= horizon <= 10**9:
        raise ValueError("full-expansion comparison is capped at one billion rounds")
    capsule = analytic(horizon, bits)
    center = int(capsule["lower"]["numerator"])
    remainder = capsule["upper"]
    exponent = int(remainder["correction_power_two"])
    lo = Fraction(center, 6)
    hi = lo + Fraction(remainder["correction_numerator"], 3 * (1 << exponent))
    for p in (bits, bits + 1):
        denominator = 1 << p
        lower = lo.numerator * denominator // lo.denominator
        upper = -((-hi.numerator * denominator) // hi.denominator)
        if upper - lower <= 1 << (p - bits):
            return {
                "protocol": "geometric-dyadic-enclosure-v1",
                "analytic_interval": capsule,
                "grid_precision_bits": p,
                "lower_numerator": str(lower),
                "upper_numerator": str(upper),
                "denominator": str(denominator),
            }, hi.denominator.bit_length()
    raise ArithmeticError("the one-guard-bit enclosure theorem failed")


def memory() -> dict:
    fields = dict(
        line.split(":", 1)
        for line in Path("/proc/self/status").read_text().splitlines()
        if ":" in line
    )
    return {
        "peak_process_rss_bytes": int(fields["VmHWM"].split()[0]) * 1024,
        "resident_bytes": int(fields["VmRSS"].split()[0]) * 1024,
    }


def worker(method: str, horizon: int, bits: int, started: float) -> dict:
    imported = time.perf_counter()
    if method == "direct":
        case, expanded_bits = direct(horizon, bits), 0
    elif method == "expanded":
        case, expanded_bits = expanded(horizon, bits)
    else:
        raise ValueError("unknown rounding actor")
    constructed = time.perf_counter()
    audit = verify_case(case)
    checked = time.perf_counter()
    proof = encoded({"case": case, "audit": audit})
    digest = hashlib.sha256(proof).hexdigest()
    serialized = time.perf_counter()
    return {
        "case": case,
        "audit": audit,
        "proof_sha256": digest,
        "proof_json_bytes": len(proof),
        "exact_upper_denominator_bits_materialized": expanded_bits,
        "phases_seconds": {
            "dispatch": imported - started,
            "construction": constructed - imported,
            "independent_audit": checked - constructed,
            "serialization_and_hash": serialized - checked,
        },
        "worker_seconds": serialized - started,
        **memory(),
        "memory_source": "/proc/self/status after proof serialization",
    }


def run() -> dict:
    pairs = ((10_003, 64), (1_000_003, 64), (100_000_003, 64), (1_000_000_000, 64))
    measurements = []
    for horizon, bits in pairs:
        methods = {name: [] for name in ("direct", "expanded")}
        for repetition in range(3):
            order = ("direct", "expanded") if repetition % 2 == 0 else ("expanded", "direct")
            for name in order:
                start = time.perf_counter()
                process = subprocess.run(
                    [
                        sys.executable,
                        str(Path(__file__)),
                        "--worker",
                        name,
                        str(horizon),
                        str(bits),
                    ],
                    check=True,
                    capture_output=True,
                    timeout=120,
                )
                elapsed = time.perf_counter() - start
                if process.stderr:
                    raise RuntimeError(process.stderr.decode())
                result = json.loads(process.stdout)
                verify_case(result["case"])
                methods[name].append(
                    {
                        "wall_seconds": elapsed,
                        "worker_output_bytes": len(process.stdout),
                        "worker": result,
                    }
                )
        hashes = {job["worker"]["proof_sha256"] for jobs in methods.values() for job in jobs}
        if len(hashes) != 1:
            raise ArithmeticError("matched actors returned different ordinary certificates")
        measurements.append(
            {
                "horizon": str(horizon),
                "accuracy_bits": bits,
                "identical_proof_sha256": hashes.pop(),
                "configurations": {
                    name: {
                        "runs3": jobs,
                        "wall_seconds_median3": statistics.median(j["wall_seconds"] for j in jobs),
                        "peak_rss_bytes_median3": statistics.median(
                            j["worker"]["peak_process_rss_bytes"] for j in jobs
                        ),
                    }
                    for name, jobs in methods.items()
                },
            }
        )
    return {
        "date": "2026-12-16",
        "base_research_commit": "069ff9c",
        "scope": "matched approximate ordinary outputs; exact minimax remains unknown",
        "setup_scope": "fixed theorem reused by both; build/replay/installation excluded",
        "hardware": {"platform": platform.platform(), "python": sys.version},
        "implementation_sha256": {
            name: hashlib.sha256((HERE / name).read_bytes()).hexdigest() for name in SOURCES
        },
        "measurements": measurements,
    }


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        # Whole-process wall includes imports; phase clocks start after imports.
        start = time.perf_counter()
        print(json.dumps(worker(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), start)))
    else:
        target = HERE / "results" / "dyadic_pep_resources.json"
        target.write_text(json.dumps(run(), indent=2) + "\n")
