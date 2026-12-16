"""Exact rounding reference, minimum grids, large powers and forged evidence."""

from __future__ import annotations

import copy
import hashlib
import json
import unittest
from fractions import Fraction
from pathlib import Path

from benchmark_dyadic_pep import expanded
from dyadic_pep import construct
from geometric_pep import construct as analytic
from verify_dyadic_pep import shifted_le, verify_case
from verify_dyadic_resources import encoded, verify_artifact
from verify_geometric_pep import expand_bounds


def synthetic_resources() -> dict:
    """Invented clocks and RSS for rejection tests; never benchmark evidence."""
    case = construct(32, 8)
    audit = verify_case(case)
    proof = encoded({"case": case, "audit": audit})
    digest = hashlib.sha256(proof).hexdigest()
    methods = {}
    for name in ("direct", "expanded"):
        worker = {
            "case": case,
            "audit": audit,
            "proof_sha256": digest,
            "proof_json_bytes": len(proof),
            "exact_upper_denominator_bits_materialized": (
                0
                if name == "direct"
                else int(case["analytic_interval"]["upper"]["correction_power_two"]) + 1
            ),
            "phases_seconds": dict.fromkeys(
                ("dispatch", "construction", "independent_audit", "serialization_and_hash"), 0.1
            ),
            "worker_seconds": 0.4,
            "peak_process_rss_bytes": 1000,
            "resident_bytes": 900,
            "memory_source": "/proc/self/status after proof serialization",
        }
        job = {
            "wall_seconds": 0.5,
            "worker_output_bytes": len(json.dumps(worker).encode()) + 1,
            "worker": worker,
        }
        methods[name] = {
            "runs3": [copy.deepcopy(job) for _ in range(3)],
            "wall_seconds_median3": 0.5,
            "peak_rss_bytes_median3": 1000,
        }
    names = (
        "dyadic_pep.py",
        "verify_dyadic_pep.py",
        "benchmark_dyadic_pep.py",
        "geometric_pep.py",
        "verify_geometric_pep.py",
    )
    return {
        "implementation_sha256": {
            name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
            for name in names
        },
        "measurements": [
            {
                "horizon": "32",
                "accuracy_bits": 8,
                "identical_proof_sha256": digest,
                "configurations": methods,
            }
        ],
    }


class DyadicPEPTests(unittest.TestCase):
    def test_resource_audit_rejects_an_impossible_wall_clock(self) -> None:
        artifact = synthetic_resources()
        self.assertEqual(verify_artifact(artifact)["jobs"], 6)
        artifact["measurements"][0]["configurations"]["direct"]["runs3"][0]["wall_seconds"] = 0.2
        with self.assertRaisesRegex(ValueError, "duration"):
            verify_artifact(artifact)

    def test_resource_audit_rejects_changed_code_and_proof_bytes(self) -> None:
        artifact = synthetic_resources()
        artifact["implementation_sha256"]["dyadic_pep.py"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "implementation"):
            verify_artifact(artifact)
        artifact = synthetic_resources()
        job = artifact["measurements"][0]["configurations"]["expanded"]["runs3"][0]
        job["worker"]["proof_json_bytes"] += 1
        with self.assertRaisesRegex(ValueError, "proof"):
            verify_artifact(artifact)

    def test_exact_reference_and_every_coarser_grid(self) -> None:
        count = 0
        for horizon in range(3, 130):
            lower, upper = expand_bounds(analytic(horizon))
            for bits in range(int(analytic(horizon)["accuracy_bits"]) + 1):
                case = construct(horizon, bits)
                audit = verify_case(case)
                p = case["grid_precision_bits"]
                d = int(case["denominator"])
                self.assertEqual(int(case["lower_numerator"]), (lower * d).__floor__())
                self.assertEqual(int(case["upper_numerator"]), (upper * d).__ceil__())
                self.assertEqual(
                    Fraction(int(case["upper_numerator"]) - int(case["lower_numerator"]), d),
                    Fraction(1, 1 << bits),
                )
                for coarser in range(p):
                    width = (upper * (1 << coarser)).__ceil__() - (
                        lower * (1 << coarser)
                    ).__floor__()
                    self.assertGreater(Fraction(width, 1 << coarser), Fraction(1, 1 << bits))
                self.assertEqual(audit["minimum_grid_precision_bits"], p)
                count += 1
        self.assertGreater(count, 2500)

    def test_large_horizons_need_only_the_requested_output_bits(self) -> None:
        for horizon in (10**9, 10**100, 10**1000):
            for bits in (0, 8, 64, 4096):
                case = construct(horizon, bits)
                audit = verify_case(case)
                self.assertLessEqual(
                    audit["ordinary_integer_bits"], 2 * horizon.bit_length() + 3 * bits + 10
                )
                self.assertFalse(audit["geometric_power_expanded"])

    def test_sparse_comparison_handles_both_shift_directions(self) -> None:
        for a in range(1, 13):
            for b in range(-1, 13):
                for p in range(6):
                    for e in range(6):
                        self.assertEqual(shifted_le(a, p, b, e), a * 2**p <= b * 2**e)
        self.assertTrue(shifted_le(13, 64, 1, 10**100))
        self.assertFalse(shifted_le(13, 10**100, 1, 64))

    def test_full_expansion_baseline_returns_identical_output(self) -> None:
        for horizon in (3, 4, 5, 6, 7, 8, 16, 24, 32, 10003):
            top = int(analytic(horizon)["accuracy_bits"])
            for bits in sorted({0, min(top, 8), min(top, 64)}):
                case, materialized = expanded(horizon, bits)
                self.assertEqual(case, construct(horizon, bits))
                self.assertEqual(
                    materialized, int(analytic(horizon)["upper"]["correction_power_two"]) + 1
                )

    def test_guard_bits_include_the_zero_bit_terminal_exceptions(self) -> None:
        for horizon in range(3, 30):
            self.assertEqual(
                verify_case(construct(horizon, 0))["guard_bits"], int(horizon in (3, 5, 7))
            )
        self.assertEqual(verify_case(construct(32, 10))["guard_bits"], 1)
        self.assertEqual(verify_case(construct(32, 9))["guard_bits"], 0)

    def test_forged_containment_and_tightness_are_rejected(self) -> None:
        case = construct(32, 10)
        for key in ("lower_numerator", "upper_numerator"):
            for increment in (-1, 1):
                bad = copy.deepcopy(case)
                bad[key] = str(int(bad[key]) + increment)
                with self.assertRaises(ValueError):
                    verify_case(bad)

    def test_sufficient_but_nonminimal_guard_is_rejected(self) -> None:
        case = construct(32, 8)
        case["grid_precision_bits"] += 1
        case["denominator"] = str(int(case["denominator"]) * 2)
        case["lower_numerator"] = str(int(case["lower_numerator"]) * 2)
        case["upper_numerator"] = str(int(case["upper_numerator"]) * 2)
        with self.assertRaises(ValueError):
            verify_case(case)

    def test_invalid_integer_encodings_and_output_caps_are_rejected(self) -> None:
        for bits in (True, -1, 4097, 3.0):
            with self.assertRaises(ValueError):
                construct(10**9, bits)
        for value in (True, "03", "+3", "３", "0" * 2501):
            case = construct(32, 8)
            case["denominator"] = value
            with self.assertRaises(ValueError):
                verify_case(case)
        with self.assertRaises(ValueError):
            construct(32, 11)

    def test_horizon_cap_leaves_room_for_the_retained_capsule_fields(self) -> None:
        accepted = 10**1023 - 1
        verify_case(construct(accepted, 4096))
        with self.assertRaisesRegex(ValueError, "1023"):
            construct(10**1023, 64)


if __name__ == "__main__":
    unittest.main()
