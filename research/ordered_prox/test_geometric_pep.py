"""Closed values, succinct representation, public responses and forged proofs."""

from __future__ import annotations

import copy
import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

from benchmark_geometric_pep import descendant_status
from geometric_pep import construct
from geometric_response import Controller, trace
from verify_geometric_pep import at_most_shifted, expand_bounds, natural, verify_case
from verify_geometric_resources import dependency_pins_match, encoded, verify_measurement
from verify_geometric_response import value_reference
from verify_geometric_response import verify_case as verify_response

RESULTS = Path(__file__).parent / "results"


def synthetic_measurement() -> dict:
    """Mathematical test fixtures with invented clocks, never benchmark evidence."""
    from verify_causal_pep import verify_case as verify_graph

    graph = next(
        case
        for case in json.loads((RESULTS / "periodic_pep.json").read_text())["cases"]
        if case["horizon"] == 8
    )
    configs = {}
    bounds = None
    for name, case in (("analytic", construct(8, 2)), ("graph", graph)):
        audit = verify_case(case) if name == "analytic" else verify_graph(case)
        lower, upper = (
            expand_bounds(case) if name == "analytic" else (Q(case["lower"]), Q(case["upper"]))
        )
        bounds = [str(lower), str(upper)]
        payload = encoded({"case": case, "audit": audit})
        import hashlib

        worker = {
            "status": "certified",
            "audit": audit,
            "bounds": bounds,
            "proof_sha256": hashlib.sha256(payload).hexdigest(),
            "proof_json_bytes": len(payload),
            "peak_process_rss_bytes": 1000,
            "resident_bytes": 900,
            "memory_source": "/proc/self/status after proof serialization",
            "worker_seconds": 0.4,
            "phases_seconds": {
                "staging_and_imports": 0.1,
                "construction": 0.1,
                "independent_audit_and_small_bound_adapter": 0.1,
                "serialization_and_hash": 0.1,
            },
        }
        job = {
            "wall_seconds": 0.5,
            "worker": worker,
            "worker_output_bytes": len(json.dumps({**worker, "case": case}).encode()) + 1,
        }
        configs[name] = {
            "case": case,
            "runs3": [copy.deepcopy(job) for _ in range(3)],
            "cold_seconds_median3": 0.5,
        }
    return {"horizon": 8, "accuracy_bits": 2, "identical_bounds": bounds, "configurations": configs}


class GeometricPEPTests(unittest.TestCase):
    def test_memory_sampler_follows_a_live_launcher_child(self) -> None:
        child = "import sys; sys.stdin.read(1)"
        parent = (
            "import subprocess,sys; p=subprocess.Popen([sys.executable,'-c',sys.argv[1]]); "
            "print(p.pid,flush=True); p.wait()"
        )
        process = subprocess.Popen(
            [sys.executable, "-c", parent, child],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
        try:
            child_pid = process.stdout.readline().strip()
            records = descendant_status(process.pid)
            pids = {record["Pid"].strip() for record in records}
            self.assertIn(str(process.pid), pids)
            self.assertIn(child_pid, pids)
        finally:
            process.communicate("\n", timeout=10)

    def test_unrelated_dependency_is_allowed_but_changed_pin_is_rejected(self) -> None:
        original = {"packages": [{"name": "mathlib", "url": "repo", "rev": "pin"}]}
        extended = copy.deepcopy(original)
        extended["packages"].append({"name": "other", "type": "path", "dir": "extra"})
        self.assertTrue(dependency_pins_match(json.dumps(original), json.dumps(extended)))
        extended["packages"][0]["rev"] = "different"
        self.assertFalse(dependency_pins_match(json.dumps(original), json.dumps(extended)))

    def test_matched_resource_contract_and_forged_clock(self) -> None:
        row = synthetic_measurement()
        self.assertEqual(verify_measurement(row)["jobs"], 6)
        row["configurations"]["analytic"]["runs3"][0]["wall_seconds"] = 0.2
        with self.assertRaisesRegex(ValueError, "duration"):
            verify_measurement(row)

    def test_forged_proof_size_and_median_are_rejected(self) -> None:
        row = synthetic_measurement()
        bad = copy.deepcopy(row)
        bad["configurations"]["graph"]["runs3"][0]["worker"]["proof_json_bytes"] += 1
        with self.assertRaisesRegex(ValueError, "proof"):
            verify_measurement(bad)
        row["configurations"]["analytic"]["cold_seconds_median3"] = 0.1
        with self.assertRaisesRegex(ValueError, "median"):
            verify_measurement(row)

    def test_closed_upper_matches_saved_generic_dp_and_periodic_lower(self) -> None:
        cases = json.loads((RESULTS / "periodic_pep.json").read_text())["cases"]
        for case in cases:
            t = case["horizon"]
            if t < 3:
                continue
            lower, upper = expand_bounds(construct(t))
            self.assertEqual(upper, Q(case["upper"]))
            if t >= 8:
                self.assertEqual(lower, Q(case["lower"]))

    def test_maximum_recurrence_and_reduced_denominator(self) -> None:
        for t in range(3, 257):
            case = construct(t)
            _, upper = expand_bounds(case)
            self.assertEqual(upper, value_reference(t))
            exponent = int(case["upper"]["correction_power_two"])
            self.assertEqual(upper.denominator, 2**exponent)
            self.assertEqual(upper.numerator % 2, 1)

    def test_huge_horizon_stays_symbolic(self) -> None:
        case = construct(10**100)
        checked = verify_case(case)
        self.assertFalse(checked["rational_bound_expanded"])
        self.assertFalse(checked["kernel_replayed_per_certificate"])
        self.assertLess(len(json.dumps(case)), 4096)
        self.assertGreater(int(case["upper"]["correction_power_two"]), 10**90)

    def test_expansion_requires_a_small_exponent(self) -> None:
        with self.assertRaisesRegex(ValueError, "expansion"):
            expand_bounds(construct(10**9))

    def test_shift_comparison_against_integer_ground_truth(self) -> None:
        for left in range(1, 60):
            for right in range(1, 10):
                for shift in range(8):
                    self.assertEqual(at_most_shifted(left, right, shift), left <= right * 2**shift)
        self.assertTrue(at_most_shifted(13, 3, 10**100))

    def test_noncanonical_decimal_fields_are_rejected(self) -> None:
        for value in (True, 3, 3.0, "03", "+3", "-3", " 3", "３", "", "0" * 1025):
            with self.assertRaises(ValueError):
                natural(value)

    def test_forged_width_is_rejected(self) -> None:
        case = construct(32)
        case["accuracy_bits"] = "11"
        with self.assertRaisesRegex(ValueError, "width"):
            verify_case(case)
        with self.assertRaisesRegex(ValueError, "width"):
            construct(32, 11)

    def test_forged_center_is_rejected(self) -> None:
        case = construct(24)
        case["lower"]["numerator"] = str(int(case["lower"]["numerator"]) + 1)
        with self.assertRaisesRegex(ValueError, "center"):
            verify_case(case)

    def test_forged_recurrence_specialization_is_rejected(self) -> None:
        case = construct(32)
        for numerator in (True, 13, 7, 6):
            bad = copy.deepcopy(case)
            bad["upper"]["correction_numerator"] = numerator
            with self.assertRaises(ValueError):
                verify_case(bad)

    def test_different_law_and_theorem_are_rejected(self) -> None:
        case = construct(24)
        bad = copy.deepcopy(case)
        bad["learner_law"]["depth_cap"] = "22"
        with self.assertRaisesRegex(ValueError, "learner law"):
            verify_case(bad)
        case["theorems"]["upper"] = "Unproved.Claim"
        with self.assertRaisesRegex(ValueError, "theorems"):
            verify_case(case)

    def test_extra_records_and_fake_resource_fields_are_rejected(self) -> None:
        case = construct(32)
        bad = copy.deepcopy(case)
        bad["weights"] = ["1/2", "1/2"]
        with self.assertRaisesRegex(ValueError, "records"):
            verify_case(bad)
        case["resources"]["upper_denominator_bits_if_expanded"] = "10"
        with self.assertRaisesRegex(ValueError, "resource"):
            verify_case(case)

    def test_input_scope_rejects_small_horizons_and_boolean_parameters(self) -> None:
        for t in (True, 0, 1, 2, 3.0):
            with self.assertRaises(ValueError):
                construct(t)
        with self.assertRaises(ValueError):
            construct(32, True)

    def test_public_response_and_affine_reflection(self) -> None:
        for t in range(1, 17):
            for cell in range(1 - t, t + 1):
                a, b = trace(t, cell, True), trace(t, 1 - cell, False)
                self.assertEqual(a["losses"], [-d for d in b["losses"]])
                self.assertEqual(verify_response(a), verify_response(b))

    def test_final_query_and_private_peeking_are_checked(self) -> None:
        case = trace(2, 0, True)
        self.assertEqual(case["losses"], [-1, -1])
        case["losses"][1] = 1
        with self.assertRaisesRegex(ValueError, "public"):
            verify_response(case)
        case = trace(1, 1, True)
        case["losses"] = [1]
        with self.assertRaisesRegex(ValueError, "public"):
            verify_response(case)

    def test_controller_state_contains_only_public_data(self) -> None:
        controller = Controller(True)
        self.assertTrue(controller.prediction(8))
        controller.observe(True, True)
        self.assertFalse(controller.prediction(7))
        controller.observe(False, False)
        self.assertEqual((controller.lower, controller.upper), (-1, 0))
        self.assertTrue(controller.prediction(6))


if __name__ == "__main__":
    unittest.main()
