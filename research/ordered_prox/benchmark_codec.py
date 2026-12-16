"""Reproduce complete-packet and exact finite-output resource measurements."""

from __future__ import annotations

import json
import platform
import time
import tracemalloc
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path

from benchmark import make_case, median_time
from codec import decode, encode_rational, plan_bits_heap, reconstruct
from verify_codec import verify
from wire import unpack


def objective_gap(certificate: dict) -> Decimal:
    """Independently evaluate the actual finite-output objective at 100 digits."""
    with localcontext() as ctx:
        ctx.prec = 100

        def dec(x: Q) -> Decimal:
            return Decimal(x.numerator) / Decimal(x.denominator)

        positions = list(map(Q, certificate["positions"]))
        result = Decimal(0)
        for block, probability in zip(
            certificate["blocks"], certificate["output_cumulative"], strict=True
        ):
            r, p = dec(Q(block["mean"])), dec(Q(probability))
            a = max(r, Decimal(0)) + (1 + (-abs(r)).exp()).ln()
            entropy = (p * p.ln() if p else Decimal(0)) + (
                (1 - p) * (1 - p).ln() if p < 1 else Decimal(0)
            )
            result += dec(positions[block["stop"]] - positions[block["start"]]) * (
                a - r * p + entropy
            )
        return +result


def components(values: tuple[Q, ...]) -> int:
    """Count logical rational numerator/denominator bits, excluding objects."""
    return sum(max(1, abs(q.numerator).bit_length()) + q.denominator.bit_length() for q in values)


def run() -> dict:
    """Compare uniform and mixed versions of the same specified wire format."""
    rows = []
    for dense in (False, True):
        for n in (16, 64, 256, 1024):
            problem = make_case(n, dense)
            row = {
                "name": ("dense_uneven" if dense else "sparse_random") + f"_n{n}",
                "labels": n,
                "shared_geometry_rational_component_bits": components(problem.positions),
            }
            for mode in ("mixed", "uniform"):
                uniform = mode == "uniform"
                seconds, data = median_time(
                    lambda problem=problem, uniform=uniform: encode_rational(
                        problem, 24, uniform=uniform
                    )
                )
                raw = bytes.fromhex(data["packet_hex"])
                decode_seconds, result = median_time(
                    lambda raw=raw, problem=problem: decode(raw, problem.positions)
                )
                tracemalloc.start()
                decode(raw, problem.positions)
                _, peak = tracemalloc.get_traced_memory()
                tracemalloc.stop()
                before = time.perf_counter()
                checked = verify(data)
                verify_seconds = time.perf_counter() - before
                packet, cumulative = result
                heap_seconds, heap_result = median_time(
                    lambda raw=raw, problem=problem: reconstruct(
                        unpack(raw, problem.positions, plan_bits_heap)
                    )
                )
                if heap_result != cumulative:
                    raise ArithmeticError("fast and per-bit greedy plans disagree")
                gap = objective_gap(data)
                if gap < 0 or Q(str(gap)) > Q(data["gap_envelope"]):
                    raise ArithmeticError(
                        "independent decimal check violates the finite-output bound"
                    )
                row[mode] = {
                    "certificate": data,
                    "verification": checked,
                    "encoder_seconds_median3": seconds,
                    "decoder_seconds_median3": decode_seconds,
                    "decoder_with_per_bit_heap_plan_seconds_median3": heap_seconds,
                    "decoder_peak_traced_bytes_one_run": peak,
                    "independent_verifier_seconds_one_run": verify_seconds,
                    "output_cumulative_rational_component_bits": components(cumulative),
                    "output_original_pools": len(packet.stops),
                    "output_distinct_cumulative_values": len(set(cumulative)),
                    "actual_gap_decimal100": str(gap),
                }
            mixed, uniform = (
                row["mixed"]["certificate"]["packet_bits"],
                row["uniform"]["certificate"]["packet_bits"],
            )
            row["saved_packet_bits"] = uniform - mixed
            row["packet_savings_percent"] = 100 * (uniform - mixed) / uniform
            rows.append(row)
            print(f"{row['name']}: {mixed} vs {uniform} complete packet bits", flush=True)
    return {
        "date": "2026-12-16",
        "base_research_commit": "5b3353a",
        "python": platform.python_version(),
        "accuracy_target": "1/16777216",
        "scope": (
            "finite rational CDF output; shared exact ordered sites; natural-log objective gap"
        ),
        "comparison": (
            "same specified codec and conservative analytic bound, mixed vs uniform precision"
        ),
        "wire_includes": (
            "79 bytes header/digests, partition, every endpoint/index bit, padding; "
            "plan regenerated"
        ),
        "wire_excludes": (
            "shared site setup, source input scores, separate research certificate, "
            "application transport framing"
        ),
        "timing": "three-run medians except one-run verification and traced Python allocation peak",
        "cases": rows,
    }


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "rational_frontiers.json"
    target.write_text(json.dumps(run(), indent=2) + "\n")
