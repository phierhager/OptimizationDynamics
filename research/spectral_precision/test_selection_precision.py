"""Independent subset prices, gap invariance, ties and charged large outputs."""

from __future__ import annotations

import copy
import math
import random
import unittest
from fractions import Fraction as Q

from physical_precision import solve as direct
from selection_cases import make_case, multiply, polygon
from selection_precision import solve
from test_precision import subset_bounds
from verify_selection_precision import verify_any

POLICIES = ("direct-physical", "uniform-one", "uniform-two", "adaptive-gap", "word-gap")


def produce(instance: dict, epsilon: Q, method: str) -> dict:
    return (
        direct(instance, epsilon)
        if method == "direct-physical"
        else solve(instance, epsilon, method)
    )


class SelectionPrecisionTests(unittest.TestCase):
    def test_strict_endpoint_gap_is_not_an_optimality_lower_bound(self):
        x, y = 1, 0
        for _ in range(6):
            x, y = 3 * x + 4 * y, 2 * x + 3 * y
            square = 2 * y * y
            floor = math.isqrt(square)
            between = math.isqrt((x - y) ** 2 + y * y)
            self.assertEqual(x * x - square, 1)
            self.assertLess(floor * floor, square)
            self.assertLess(square, (floor + 1) ** 2)
            # All three feasible hulls for the singleton quota, at p=0.
            perimeters = sorted((2 * floor, 2 * x, floor + x + between))
            first, second = perimeters[:2]
            self.assertEqual(first + 2, second)
            self.assertEqual(second, 2 * x)
            self.assertFalse(first + 2 < second)
            # The first true perimeter is STRICTLY below this common endpoint.
            # A closed-endpoint strict-gap rejection therefore does not show
            # that more bits are necessary to certify an optimal selection.
            self.assertEqual(floor + 1, x)

    def test_all_quotas_against_independent_exact_subsets(self):
        rng = random.Random(2222)
        cases = [
            {
                "anchor": [0, 0],
                "points": [
                    [str(Q(rng.randrange(-10, 11), 7)), str(Q(rng.randrange(-10, 11), 7))]
                    for _ in range(6)
                ],
            }
            for _ in range(8)
        ]
        cases += [
            {"anchor": [0, 0], "points": [[0, 0]] * 3},
            {"anchor": [0, 0], "points": [[-2, 0], [1, 0], [3, 0], [3, 0]]},
        ]
        for i, x in enumerate(cases):
            truth = subset_bounds(x)
            for method in POLICIES:
                with self.subTest(case=i, method=method):
                    z = produce(x, Q(1, 128), method)
                    verify_any(z)
                    for row, (lo, hi) in zip(z["profiles"], truth, strict=True):
                        self.assertLessEqual(Q(row["lower"]), lo)
                        self.assertLessEqual(hi, Q(row["upper"]))
                        self.assertLessEqual(Q(row["upper"]) - Q(row["lower"]), Q(1, 128))

    def test_common_scale_preserves_exact_decision_certificate(self):
        x = polygon(8, 2203)
        base = solve(x, Q(1, 1 << 20))
        a = verify_any(base)
        self.assertEqual(a["exact_selection_quotas"], 8)
        for bits in (64, 256):
            z = solve(multiply(x, bits), Q(1, 1 << 20))
            report = verify_any(z)
            self.assertEqual(
                [r["paths"] for r in z["attempts"]], [r["paths"] for r in base["attempts"]]
            )
            self.assertGreater(report["numeric_root_bits"], bits)
            self.assertGreater(report["output_numerator_bits"], bits)
            self.assertLessEqual(report["output_denominator_bits"], z["output_grid_bits"] + 1)

    def test_scaled_rational_prices_against_independent_subsets(self):
        instance = multiply(polygon(6, 2204), 64)
        instance["anchor"] = [str(Q(v) / 7) for v in instance["anchor"]]
        instance["points"] = [[str(Q(v) / 7) for v in p] for p in instance["points"]]
        truth = subset_bounds(instance)
        for method in POLICIES:
            certificate = produce(instance, Q(1, 128), method)
            audit = verify_any(certificate)
            self.assertGreater(audit["numeric_root_input_bits"], 128)
            for row, (lo, hi) in zip(certificate["profiles"], truth, strict=True):
                self.assertLessEqual(Q(row["lower"]), lo)
                self.assertLessEqual(hi, Q(row["upper"]))

    def test_equal_irrational_hulls_retain_accuracy_fallback(self):
        x, eps = make_case(5)
        z = solve(x, eps)
        audit = verify_any(z)
        self.assertGreater(audit["oracle_queries"], 1)
        self.assertEqual(z["profiles"][2]["status"], "rounded")
        self.assertEqual(audit["decision_edge_bits"], z["absolute_decision_bits"])
        self.assertGreater(audit["decision_cost_bound_bits"], 128)
        self.assertLessEqual(audit["output_denominator_bits"], z["output_grid_bits"] + 1)
        self.assertLess(audit["output_numerator_bits"], 160)

    def test_pell_isolation_threshold_and_actual_refinement(self):
        x, y = 1, 0
        for _ in range(6):
            x, y = 3 * x + 4 * y, 2 * x + 3 * y
            self.assertEqual(x * x - 2 * y * y, 1)
            for p in range((2 * x).bit_length() + 2):
                floor = math.isqrt((x * x - 1) << (2 * p))
                self.assertEqual(floor + 1 < x * (1 << p), 1 << p >= 2 * x)
        instance, eps = make_case(6)
        z = solve(instance, eps)
        audit = verify_any(z)
        self.assertEqual([a["paths"]["edge_bits"] for a in z["attempts"]], [8, 16])
        self.assertEqual(audit["exact_selection_quotas"], 3)

    def test_forged_gap_roots_grid_and_resources_rejected(self):
        x, eps = make_case(5)
        certificate = solve(x, eps)
        mutations = [("status",), ("root",), ("grid",), ("resource",), ("runner",)]
        for (kind,) in mutations:
            broken = copy.deepcopy(certificate)
            if kind == "status":
                broken["attempts"][-1]["statuses"][2] = "gap"
            elif kind == "root":
                broken["numeric_edges"][0][0] += 1
            elif kind == "grid":
                broken["output_grid_bits"] -= 1
            elif kind == "resource":
                broken["resources"]["verification_matrix_roots"] = 0
            else:
                # Duplicating a competitor must not manufacture a valid two-cover.
                states = [s for r in broken["attempts"][-1]["paths"]["roots"] for s in r["states"]]
                row = next(s for s in states if len(s["labels"]) >= 2)
                row["labels"][1] = copy.deepcopy(row["labels"][0])
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                verify_any(broken)

    def test_compact_costs_and_root_reuse_in_direct_control(self):
        x, eps = make_case(0)
        z = direct(x, eps)
        audit = verify_any(z)
        self.assertEqual(z["paths"]["protocol"], "runner-paths-compact-v1")
        self.assertNotIn("edge_units", z["paths"]["geometry"])
        self.assertEqual(audit["numeric_edge_roots"], 0)
        self.assertLessEqual(audit["decision_matrix_roots"], 16 * 15 // 2)
        self.assertEqual(audit["verification_matrix_roots"], audit["decision_matrix_roots"])
        word = produce(multiply(x, 128), eps, "word-gap")
        word_audit = verify_any(word)
        self.assertEqual(word_audit["oracle_queries"], 1)
        self.assertEqual(word_audit["exact_selection_quotas"], 16)
        self.assertLessEqual(word_audit["decision_cost_bound_bits"], 60)


if __name__ == "__main__":
    unittest.main()
