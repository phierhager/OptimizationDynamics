"""Check weighted normalization independently of arithmetic coordinate frames."""

from __future__ import annotations

import copy
import random
import unittest
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from unittest.mock import patch

from budget_frames import budget_frame
from content_oracle import solve
from gaussian_cases import make_case, rotated_circle
from gaussian_frames import recognize as gaussian_recognize
from gaussian_oracle import solve as gaussian_solve
from placements import integral_circle
from precision_oracle import COUNT_ENGINE
from test_precision import subset_bounds
from verify_budget import check_budget_frame
from verify_content import verify


class ContentTests(unittest.TestCase):
    def test_all_subset_prices_under_rational_similarity(self):
        base = integral_circle(2)
        for denominator in (1, 7):

            def transform(p, denominator=denominator):
                x, y = map(Q, p)
                return [
                    str((2 * x - 3 * y) / denominator + Q(2, 7)),
                    str((3 * x + 2 * y) / denominator - Q(3, 5)),
                ]

            instance = {
                "anchor": transform(base["anchor"]),
                "points": [transform(p) for p in base["points"]],
            }
            truth = subset_bounds(instance)
            for frame in ("raw", "oriented", "joint", "budget", "budget-plus-one"):
                certificate = solve(instance, Q(1, 1 << 80), frame)
                self.assertTrue(verify(certificate)["exact_selection"])
                for quota, (lo, hi) in enumerate(truth):
                    row = next(r for r in certificate["profiles"] if r["up_to"] >= quota)
                    self.assertLessEqual(Q(row["lower"]), lo)
                    self.assertLessEqual(hi, Q(row["upper"]))

    def test_distance_controls_execute_without_gaussian_gcd(self):
        for frame in ("raw", "oriented"):
            with patch(
                "gaussian_frames.gaussian_gcd", side_effect=AssertionError("Gaussian gcd used")
            ):
                certificate = solve(rotated_circle(3, True), Q(1, 128), frame)
                self.assertTrue(verify(certificate)["exact_selection"])
                self.assertEqual(certificate["resources"]["gcd_divisions"], 0)

    def test_joint_normalization_removes_orientation_cost_inflation(self):
        instance = rotated_circle(3, True)
        previous = gaussian_solve(instance, Q(1, 128))
        joint = solve(instance, Q(1, 128), "joint")
        a, b = previous["resources"], verify(joint)
        self.assertLess(b["edge_units_bits"], a["edge_units_bits"])
        for key in (
            "label_records",
            "transition_relaxations",
            "frame_roots",
            "frame_coordinate_bits",
        ):
            self.assertEqual(a[key], b[key])
        divisor = previous["frame"]["length_scale"]
        self.assertGreater(divisor, 1)
        for old, new in zip(
            previous["inner"]["grid"]["edge_units"],
            joint["inner"]["geometry"]["edge_units"],
            strict=True,
        ):
            self.assertEqual(old, [divisor * v for v in new])

    def test_existing_kernel_plan_and_parallel_calls_are_preserved(self):
        previous = COUNT_ENGINE.plan
        instance = rotated_circle(2)
        with ThreadPoolExecutor(max_workers=3) as pool:
            certificates = list(
                pool.map(lambda mode: solve(instance, Q(1, 64), mode), ("raw", "oriented", "joint"))
            )
        self.assertIs(COUNT_ENGINE.plan, previous)
        for certificate in certificates:
            verify(certificate)

    def test_declared_cohort_all_policies(self):
        for index in range(6):
            instance, epsilon = make_case(index)
            for frame in ("raw", "oriented", "joint", "budget", "budget-plus-one"):
                audit = verify(solve(instance, epsilon, frame))
                self.assertEqual(audit["exact_selection"], index < 4)

    def test_generic_fallbacks_against_all_subsets(self):
        rng = random.Random(2621)
        for i in range(8):
            instance = {
                "name": f"content-cloud-{i}",
                "anchor": ["0", "0"],
                "points": [
                    [str(Q(rng.randrange(-4, 5), 3)), str(Q(rng.randrange(-4, 5), 5))]
                    for _ in range(5)
                ],
            }
            certificate = solve(instance, Q(1, 64))
            verify(certificate)
            for quota, (lo, hi) in enumerate(subset_bounds(instance)):
                row = next(r for r in certificate["profiles"] if r["up_to"] >= quota)
                self.assertLessEqual(Q(row["lower"]), lo)
                self.assertLessEqual(hi, Q(row["upper"]))

    def test_representation_zero_duplicates_and_caps(self):
        irrational = {"anchor": ["0", "0"], "points": [["1", "1"], ["1", "1"]]}
        for frame in ("raw", "oriented", "joint", "budget", "budget-plus-one"):
            algebraic = solve(irrational, Q(), frame, "algebraic")
            self.assertIsNone(verify(algebraic)["max_interval_width"])
            with self.assertRaises(ValueError):
                solve(irrational, Q(), frame)
            with self.assertRaises(ValueError):
                solve(irrational, Q(1, 1 << 1024), frame)
            zero = {"anchor": ["2/7", "-3/5"], "points": [["2/7", "-3/5"]] * 4}
            self.assertEqual(verify(solve(zero, Q(), frame))["max_interval_width"], "0")
        large = {"anchor": ["0", "0"], "points": [[str(Q(i, 1000)), "0"] for i in range(1, 66)]}
        self.assertFalse(verify(solve(large, Q(1000)))["exact_selection"])

    def test_forged_physical_and_path_evidence(self):
        certificate = solve(rotated_circle(2), Q(1, 128))
        mutations = [
            ("recognition", "content"),
            ("recognition", "recognition_tests"),
            ("unit", 0),
            ("frame", "length_scale"),
            ("radical",),
            ("price_denominator",),
            ("root", "bits"),
            ("root", "lower_units"),
            ("profiles", -1, "coefficient"),
            ("inner", "geometry", "edge_units", 0, 1),
            ("inner", "geometry", "mass", 0),
            ("inner", "roots", 0, "states", 0, "labels", 0, 2),
            ("resources", "label_records"),
        ]
        for path in mutations:
            broken = copy.deepcopy(certificate)
            target = broken
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] += 1
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify(broken)
        broken = copy.deepcopy(certificate)
        broken["inner"]["roots"].pop(0)
        with self.assertRaises(ValueError):
            verify(broken)

    def test_one_extra_bit_is_necessary_and_sufficient_for_one_root(self):
        for factors, bits, roots in ((3, 10, 3), (4, 15, 7)):
            instance = rotated_circle(factors, True)
            fixed = verify(solve(instance, Q(1, 128), "budget"))
            extra = verify(solve(instance, Q(1, 128), "budget-plus-one"))
            self.assertEqual(fixed["budget_candidates"], 40)
            self.assertEqual(extra["budget_candidates"], 192)
            self.assertEqual(fixed["frame_coordinate_bits"], bits)
            self.assertEqual(extra["frame_coordinate_bits"], bits + 1)
            self.assertEqual(fixed["frame_roots"], roots)
            self.assertEqual(extra["frame_roots"], 1)
            self.assertGreater(fixed["label_records"], extra["label_records"])

    def test_norm_five_multipliers_cannot_be_omitted(self):
        instance = {"anchor": ["0", "0"], "points": [["1", "0"], ["9", "3"]]}
        receipt = gaussian_recognize(instance)
        frame = budget_frame(receipt)
        work = check_budget_frame(receipt, frame, 0)
        candidate = next(c for c in frame["candidates"] if c[:2] == [2, 1])
        self.assertTrue(candidate[6])
        self.assertEqual(work["budget_candidates"], 40)

    def test_primitive_witness_on_arbitrary_integer_frames(self):
        rng = random.Random(2622)
        for _ in range(100):
            instance = {
                "anchor": ["0", "0"],
                "points": [
                    [str(rng.randrange(-30, 31)), str(rng.randrange(-30, 31))] for _ in range(6)
                ],
            }
            receipt = gaussian_recognize(instance)
            frame = budget_frame(receipt)
            check_budget_frame(receipt, frame, 0)

    def test_forged_complete_search_and_primitive_witness(self):
        certificate = solve(rotated_circle(2), Q(1, 128), "budget")
        for path in (
            ("frame", "norm_factor"),
            ("frame", "extra_bits"),
            ("frame", "candidates", 0, 4),
            ("frame", "bezout", "multiplications"),
            ("resources", "budget_point_products"),
        ):
            broken = copy.deepcopy(certificate)
            target = broken
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] += 1
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify(broken)
        broken = copy.deepcopy(certificate)
        broken["frame"]["candidates"].pop()
        with self.assertRaises(ValueError):
            verify(broken)
        broken = copy.deepcopy(certificate)
        term = next(t for t in broken["frame"]["bezout"]["terms"] if t["point"] != [0, 0])
        term["coefficient"][0] += 1
        with self.assertRaises(ValueError):
            verify(broken)


if __name__ == "__main__":
    unittest.main()
