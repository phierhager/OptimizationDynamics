"""Projection transport, signed-Gram invariance and independently enumerated quotas."""

from __future__ import annotations

import copy
import random
import unittest
from fractions import Fraction as Q
from unittest.mock import patch

from content_oracle import recognize
from gaussian_cases import make_case, rotated_circle
from gaussian_frames import mul
from projection_cases import make_case as projection_case
from projection_oracle import gram_frame, solve
from test_precision import subset_bounds
from verify_content import check_recognition
from verify_projection import check_frame, verify


class ProjectionTests(unittest.TestCase):
    def test_one_root_without_coordinate_realization(self):
        for factors, bits in ((3, 10), (4, 15)):
            certificate = solve(rotated_circle(factors, True), Q(1, 128), "gaussian")
            audit = verify(certificate)
            self.assertEqual(audit["frame_coordinate_bits"], bits)
            self.assertEqual(audit["frame_roots"], 1)
            self.assertGreater(audit["verification_coordinate_bits"], bits)

    def test_prices_against_independent_subsets(self):
        instance = rotated_circle(2, True)
        instance["anchor"] = [str(Q(v) / 7) for v in instance["anchor"]]
        instance["points"] = [[str(Q(v) / 7) for v in p] for p in instance["points"]]
        truth = subset_bounds(instance)
        structures = set()
        for kind in ("distance", "real-gcd", "gaussian", "gram"):
            certificate = solve(instance, Q(1, 1 << 80), kind)
            self.assertTrue(verify(certificate)["exact_selection"])
            structures.add(verify(certificate)["path_structure_sha256"])
            for quota, (lo, hi) in enumerate(truth):
                row = next(p for p in certificate["profiles"] if p["up_to"] >= quota)
                self.assertLessEqual(Q(row["lower"]), lo)
                self.assertLessEqual(hi, Q(row["upper"]))
        self.assertEqual(len(structures), 1)

    def test_distance_and_gram_do_not_execute_gaussian_gcd(self):
        for kind in ("distance", "real-gcd", "gram"):
            with patch(
                "gaussian_frames.gaussian_gcd",
                side_effect=AssertionError("unexpected Gaussian gcd"),
            ):
                verify(solve(rotated_circle(3), Q(1, 128), kind))

    def test_signed_gram_invariant_under_coprime_complex_factor(self):
        original, _ = make_case(3)
        expected = gram_frame(recognize(original))
        for bits in (8, 128, 512):
            a = (1 << bits) + 1, 3 * (1 << bits) - 1

            def transform(p, a=a):
                return [str(v) for v in mul(a, tuple(map(int, p)))]

            instance = {
                "anchor": transform(original["anchor"]),
                "points": [transform(p) for p in original["points"]],
            }
            self.assertEqual(gram_frame(recognize(instance)), expected)
            self.assertEqual(verify(solve(instance, Q(1, 64), "gram"))["frame_roots"], 1)

    def test_integral_gram_on_arbitrary_planar_integer_frames(self):
        rng = random.Random(2623)
        for _ in range(100):
            instance = {
                "anchor": ["0", "0"],
                "points": [
                    [str(rng.randrange(-20, 21)), str(rng.randrange(-20, 21))] for _ in range(6)
                ],
            }
            receipt = recognize(instance)
            check_recognition(instance, receipt)
            check_frame(receipt, gram_frame(receipt), "gram")

    def test_collinear_interior_zero_and_duplicate_sites(self):
        for points in (
            [["0", "0"]] * 4,
            [["-2", "0"], ["1", "0"], ["1", "0"]],
            [["3", "0"], ["0", "4"], ["-3", "0"]],
        ):
            instance = {"anchor": ["0", "0"], "points": points}
            for kind in ("distance", "real-gcd", "gaussian", "gram"):
                verify(solve(instance, Q(1, 64), kind))
        exact = {"anchor": ["0", "0"], "points": [["1", "1"]]}
        self.assertIsNone(verify(solve(exact, Q(), "gram", "algebraic"))["max_interval_width"])
        with self.assertRaises(ValueError):
            solve(exact, Q(), "gram")

    def test_negative_cohort_retains_fallback_and_big_output_bits(self):
        for i in (7, 8):
            instance, eps = projection_case(i)
            for kind in ("distance", "real-gcd", "gaussian", "gram"):
                self.assertFalse(verify(solve(instance, eps, kind))["exact_selection"])
        instance, eps = projection_case(4)
        audit = verify(solve(instance, eps, "gram"))
        self.assertGreater(audit["output_numerator_bits"], 128)
        self.assertLess(audit["frame_coordinate_bits"], 64)

    def test_forged_projection_metric_and_reference_rejected(self):
        certificate = solve(rotated_circle(3, True), Q(1, 128), "gram")
        for path in (
            ("frame", "reference_index"),
            ("frame", "metric_factor"),
            ("frame", "coordinate_divisor"),
            ("frame", "sites", 0, 0),
            ("projection", "direction", 0),
            ("projection", "point_tests"),
            ("inner", "geometry", "vertices", 0, 0),
            ("inner", "geometry", "edge_units", 0, 1),
            ("root", "bits"),
            ("profiles", -1, "coefficient"),
            ("resources", "gram_point_products"),
        ):
            broken = copy.deepcopy(certificate)
            target = broken
            for key in path[:-1]:
                target = target[key]
            if target[path[-1]] is None:
                target[path[-1]] = 0
            else:
                target[path[-1]] += 1
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify(broken)


if __name__ == "__main__":
    unittest.main()
