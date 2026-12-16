"""Subset comparisons, arithmetic edge cases and forged frame certificates."""

from __future__ import annotations

import copy
import random
import unittest
from fractions import Fraction as Q

from gaussian_cases import rotated_circle
from gaussian_frames import mul, recognize
from gaussian_oracle import oriented_uniform, solve
from placements import integral_circle
from test_precision import subset_bounds
from verify_gaussian import check_recognition, verify


class GaussianTests(unittest.TestCase):
    def test_exact_selections_and_intervals_against_all_subsets(self):
        base = integral_circle(2)
        for multiplier, denominator in (((1, 1), 1), ((2, 3), 7), ((3, -4), 5)):

            def transform(point, multiplier=multiplier, denominator=denominator):
                z = mul(tuple(map(int, point)), multiplier)
                return [str(Q(z[0], denominator) + Q(2, 7)), str(Q(z[1], denominator) - Q(3, 5))]

            instance = {
                "name": "rational-similarity",
                "anchor": transform(base["anchor"]),
                "points": [transform(p) for p in base["points"]],
            }
            truth = subset_bounds(instance)
            for policy in ("primitive", "oriented", "control"):
                certificate = (
                    oriented_uniform(instance, Q(1, 1 << 80))
                    if policy == "control"
                    else solve(instance, Q(1, 1 << 80), policy)
                )
                audit = verify(certificate)
                for quota, (lower, upper) in enumerate(truth):
                    row = next(row for row in certificate["profiles"] if row["up_to"] >= quota)
                    self.assertLessEqual(Q(row["lower"]), lower)
                    self.assertLessEqual(upper, Q(row["upper"]))
                if policy != "control":
                    self.assertTrue(audit["exact_selection"])
                    self.assertEqual(audit["internal_edge_bits"], 0)

    def test_general_inputs_and_duplicates_against_subsets(self):
        rng = random.Random(2619)
        for i in range(10):
            points = [
                [str(Q(rng.randrange(-4, 5), 3)), str(Q(rng.randrange(-4, 5), 5))] for _ in range(5)
            ]
            instance = {
                "name": f"general-{i}",
                "anchor": ["0", "0"],
                "points": points + [points[0]],
            }
            certificate = solve(instance, Q(1, 64))
            verify(certificate)
            for quota, (lo, hi) in enumerate(subset_bounds(instance)):
                row = next(row for row in certificate["profiles"] if row["up_to"] >= quota)
                self.assertLessEqual(Q(row["lower"]), lo)
                self.assertLessEqual(hi, Q(row["upper"]))

    def test_algebraic_and_interval_outputs_are_distinct(self):
        instance = {"name": "radical-segment", "anchor": ["0", "0"], "points": [["1", "1"]]}
        algebraic = solve(instance, Q(), output="algebraic")
        audit = verify(algebraic)
        self.assertIsNone(audit["max_interval_width"])
        self.assertEqual(algebraic["radical"], 2)
        self.assertEqual(algebraic["profiles"][-1]["coefficient"], 1)
        interval = solve(instance, Q(1, 1 << 80))
        self.assertEqual(verify(interval)["output_root_bits"], 80)
        self.assertEqual(verify(interval)["internal_edge_bits"], 0)
        with self.assertRaises(ValueError):
            solve(instance, Q())
        with self.assertRaises(ValueError):
            solve(instance, Q(1, 1 << 1024))
        self.assertEqual(verify(solve(integral_circle(1), Q()))["max_interval_width"], "0")

    def test_recognizer_is_sufficient_not_necessary_for_exact_quotas(self):
        instance = {
            "name": "mixed",
            "anchor": ["0", "0"],
            "points": [["1", "0"], ["3", "0"], ["0", "4"]],
        }
        certificate = solve(instance, Q(1, 128))
        audit = verify(certificate)
        self.assertFalse(certificate["recognition"]["accepted"])
        self.assertEqual(audit["max_interval_width"], "0")
        with self.assertRaises(ValueError):
            solve(instance, Q(), output="algebraic")

    def test_content_identity_on_integer_configurations(self):
        rng = random.Random(2620)
        for _ in range(200):
            points = [
                [str(rng.randrange(-30, 31)), str(rng.randrange(-30, 31))]
                for _ in range(rng.randrange(1, 9))
            ]
            instance = {"anchor": ["0", "0"], "points": points}
            receipt = recognize(instance)
            check_recognition(instance, receipt)
            self.assertEqual(sum(v * v for v in receipt["raw_gcd"]), receipt["content"])

    def test_coordinate_height_does_not_minimize_payload(self):
        for k in range(1, 30):
            primitive = [(1 << k, 1 << k), (1, 0)]
            transformed = [mul((1, 1), z) for z in primitive]

            def height(ps):
                return max(abs(v).bit_length() for z in ps for v in z)

            def payload(ps):
                return sum(abs(v).bit_length() for z in ps for v in z)

            self.assertEqual(height(transformed), height(primitive) + 1)
            self.assertEqual(payload(primitive) - payload(transformed), k - 1)

    def test_orientation_changes_root_cost_and_is_not_precision(self):
        instance = rotated_circle(3, True)
        primitive = solve(instance, Q(1, 128), "primitive")
        oriented = solve(instance, Q(1, 128), "oriented")
        a, b = verify(primitive), verify(oriented)
        self.assertGreater(a["frame_roots"], b["frame_roots"])
        self.assertGreater(b["frame_coordinate_bits"], a["frame_coordinate_bits"])
        self.assertGreater(b["orientation_candidates"], 0)
        self.assertEqual(a["internal_edge_bits"], b["internal_edge_bits"])
        self.assertEqual(a["internal_edge_bits"], 0)

    def test_zero_collinear_interior_anchor_and_site_limit(self):
        cases = [
            {"anchor": ["2/7", "-3/5"], "points": [["2/7", "-3/5"]] * 5},
            {"anchor": ["0", "0"], "points": [["-1", "-1"], ["2", "2"], ["2", "2"]]},
            {"anchor": ["0", "0"], "points": [["3", "4"], ["-3", "4"], ["0", "-4"]]},
        ]
        for instance in cases:
            verify(solve(instance, Q(1, 64)))
            verify(oriented_uniform(instance, Q(1, 64)))
        large = {"anchor": ["0", "0"], "points": [[str(Q(i, 1000)), "0"] for i in range(1, 66)]}
        certificate = solve(large, Q(1000))
        self.assertEqual(certificate["recognition"]["kind"], "site-limit")
        verify(certificate)

    def test_forged_certificates_are_rejected(self):
        certificate = solve(rotated_circle(3, True), Q(1, 128))
        paths = [
            ("recognition", "content"),
            ("recognition", "divisor", 0),
            ("recognition", "gcd_trace", 1, "quotients", 0, 0),
            ("recognition", "recognition_tests"),
            ("frame", "length_scale"),
            ("frame", "attempts", 0, "sqrt_floor"),
            ("frame", "attempts", 0, "points_tested"),
            ("frame", "sites", 0, 0),
            ("radical",),
            ("price_denominator",),
            ("root", "bits"),
            ("root", "lower_units"),
            ("profiles", -1, "coefficient"),
            ("resources", "label_records"),
            ("inner", "grid", "edge_units", 0, 1),
        ]
        for path in paths:
            broken = copy.deepcopy(certificate)
            target = broken
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] += 1
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify(broken)
        control = oriented_uniform(rotated_circle(2), Q(1, 128))
        control["unit"][0] += 1
        with self.assertRaises(ValueError):
            verify(control)

    def test_input_and_representation_validation(self):
        for points in ([], [[1.0, 1]], [[True, 1]], [[1, 2, 3]]):
            with self.assertRaises(ValueError):
                solve({"anchor": [0, 0], "points": points}, Q(1, 64))
        with self.assertRaises(ValueError):
            solve(integral_circle(1), Q(-1))
        with self.assertRaises(ValueError):
            solve(integral_circle(1), Q(1), "unknown")


if __name__ == "__main__":
    unittest.main()
