"""Independent subset truth, incomplete comparisons, ties and forged covers."""

from __future__ import annotations

import copy
import math
import random
import unittest
from fractions import Fraction as Q

from gaussian_frames import recognize
from projection_oracle import projection
from robust_cases import make_case as comparison_case
from robust_paths import screen
from robust_precision import POLICIES, solve
from runner_paths import pack_paths, solve_paths
from selection_cases import make_case
from test_precision import subset_bounds
from verify_robust_paths import RootBounds, verify_paths
from verify_robust_precision import verify_any


def low_certificate(instance: dict, bits: int) -> tuple:
    receipt = recognize(instance)
    points = [tuple(z) for z in receipt["quotient_sites"]]
    direction = projection(points)["direction"]
    a, b = direction
    vertices = sorted({(0, 0), *points}, key=lambda z: (a * z[0] + b * z[1], a * z[1] - b * z[0]))
    raw = solve_paths(
        vertices, [vertices.index(z) for z in points], vertices.index((0, 0)), bits, 1
    )
    return raw, points, direction


class RobustPrecisionTests(unittest.TestCase):
    def test_large_intrinsic_gap_is_not_a_constant_word_bound(self):
        instance, epsilon = comparison_case(8)
        certificate = solve(instance, epsilon, "robust-word")
        audit = verify_any(certificate)
        self.assertEqual(
            [a["paths"]["edge_bits"] for a in certificate["attempts"]],
            [0, 1, 2, 4, 8, 16, 32, 64, 128],
        )
        self.assertEqual(audit["exact_selection_quotas"], 3)
        self.assertGreater(audit["decision_cost_bound_bits"], 256)
        self.assertEqual(audit["nominal_cost_word_bits"], 60)
        control = solve(instance, epsilon, "halfopen-word")
        report = verify_any(control)
        self.assertEqual(report["exact_selection_quotas"], 3)
        self.assertEqual(report["decision_edge_bits"], 128)

    def test_all_policies_against_independent_subsets(self):
        rng = random.Random(2301)
        cases = [
            {
                "anchor": [0, 0],
                "points": [
                    [str(Q(rng.randrange(-9, 10), 7)), str(Q(rng.randrange(-9, 10), 7))]
                    for _ in range(6)
                ],
            }
            for _ in range(8)
        ]
        cases += [
            {"anchor": [0, 0], "points": [[0, 0]] * 3},
            {"anchor": [0, 0], "points": [[-2, 0], [1, 0], [3, 0], [3, 0]]},
        ]
        for index, instance in enumerate(cases):
            truth = subset_bounds(instance)
            for method in POLICIES:
                with self.subTest(case=index, method=method):
                    result = solve(instance, Q(1, 128), method)
                    verify_any(result)
                    for row, (lo, hi) in zip(result["profiles"], truth, strict=True):
                        self.assertLessEqual(Q(row["lower"]), lo)
                        self.assertLessEqual(hi, Q(row["upper"]))
                        self.assertLessEqual(Q(row["upper"]) - Q(row["lower"]), Q(1, 128))

    def test_independent_local_cover_and_real_ambiguity(self):
        instance, _ = make_case(1)
        for bits, proved in ((8, False), (12, True)):
            raw, points, direction = low_certificate(instance, bits)
            expected = screen(raw)
            actual = verify_paths(pack_paths(raw), points, direction)["screen"]
            self.assertEqual(expected, actual)
            self.assertEqual(actual["local_covered"], proved)
            self.assertEqual(actual["quota_covered"], [proved] * 32)
            self.assertEqual(actual["local"]["unresolved"], 0 if proved else 6)

    def test_square_ties_certify_by_cancellation(self):
        instance, epsilon = make_case(5)
        certificate = solve(instance, epsilon, "robust-zero")
        audit = verify_any(certificate)
        self.assertEqual(audit["oracle_queries"], 1)
        self.assertEqual(audit["decision_edge_bits"], 0)
        self.assertEqual(audit["exact_selection_quotas"], 4)
        self.assertEqual(certificate["profiles"][2]["status"], "covered")
        self.assertEqual(certificate["attempts"][0]["screen"]["terminal"]["cancelled"], 3)
        control = solve(instance, epsilon, "halfopen-word")
        verify_any(control)
        self.assertEqual(control["profiles"][2]["status"], "rounded")

    def test_pell_zero_bits_and_nonconstant_irrational_control(self):
        instance, epsilon = make_case(6)
        audit = verify_any(solve(instance, epsilon, "robust-zero"))
        self.assertEqual(audit["decision_edge_bits"], 0)
        self.assertEqual(audit["exact_selection_quotas"], 3)
        for h in range(1, 11):
            x = 1 << h
            instance = {"anchor": [0, 0], "points": [[x, 1], [x, 2]]}
            below, points, direction = low_certificate(instance, h - 1)
            at, _, _ = low_certificate(instance, h)
            self.assertFalse(
                verify_paths(pack_paths(below), points, direction)["screen"]["quota_covered"][1]
            )
            self.assertTrue(
                verify_paths(pack_paths(at), points, direction)["screen"]["quota_covered"][1]
            )

    def test_accuracy_fallback_does_not_claim_exact_selection(self):
        x = 1 << 20
        instance = {"anchor": [0, 0], "points": [[x, 1], [x, 2]]}
        truth = subset_bounds(instance)
        certificate = solve(instance, Q(1, 4), "robust-word")
        report = verify_any(certificate)
        self.assertEqual(certificate["profiles"][1]["status"], "rounded")
        self.assertLess(report["decision_edge_bits"], 20)
        self.assertEqual(report["decision_edge_bits"], certificate["absolute_decision_bits"])
        for row, (lo, hi) in zip(certificate["profiles"], truth, strict=True):
            self.assertLessEqual(Q(row["lower"]), lo)
            self.assertLessEqual(hi, Q(row["upper"]))
        changed = copy.deepcopy(certificate)
        changed["profiles"][1]["status"] = "covered"
        with self.assertRaises(ValueError):
            verify_any(changed)

    def test_proportional_roots_certify_without_factoring(self):
        vertices = [[0, 0], [1, 1], [2, 2]]
        bits = 8
        edges = [
            [math.isqrt(((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2) << (2 * bits)) for b in vertices]
            for a in vertices
        ]
        bounds = RootBounds(vertices, edges, bits, 1)
        # sqrt(8)=2sqrt(2), despite distinct radicand signatures.
        self.assertTrue(bounds.compare((0, 2), (0, 1, 2), False, "local"))
        self.assertEqual(bounds.counts["local"]["class_cancelled"], 1)
        self.assertEqual(bounds.class_pairs, 1)

    def test_distinct_radical_perimeters_on_valid_hulls(self):
        instance, epsilon = comparison_case(9)
        certificate = solve(instance, epsilon, "robust-word")
        audit = verify_any(certificate)
        self.assertEqual(certificate["recognition"]["content"], 1)
        self.assertEqual(audit["exact_selection_quotas"], 8)
        self.assertGreater(audit["class_pair_tests"], 0)
        self.assertEqual(
            audit["verification_class_root_tests"], 2 * audit["producer_class_root_tests"]
        )
        self.assertGreater(certificate["attempts"][-1]["screen"]["terminal"]["class_cancelled"], 0)
        # Segment 2sqrt(18) and rectangle 2sqrt(2)+2sqrt(8) tie.
        # Marginal directed root intervals cannot certify this equality.
        for bits in (0, 8, 32):
            roots = {q: math.isqrt(q << (2 * bits)) for q in (2, 8, 18)}
            self.assertLess(2 * roots[18] - 2 * (roots[2] + 1) - 2 * (roots[8] + 1), 0)
            self.assertLess(2 * roots[2] + 2 * roots[8] - 2 * (roots[18] + 1), 0)
        control = solve(instance, epsilon, "halfopen-word")
        verify_any(control)
        self.assertEqual(control["profiles"][3]["status"], "rounded")
        truth = subset_bounds(instance)
        for row, (lo, hi) in zip(certificate["profiles"], truth, strict=True):
            self.assertLessEqual(Q(row["lower"]), lo)
            self.assertLessEqual(hi, Q(row["upper"]))

    def test_forged_cover_status_resources_and_paths(self):
        instance, epsilon = make_case(0)
        original = solve(instance, epsilon, "robust-zero")
        mutations = [
            lambda c: c["attempts"][0]["screen"].update(
                local_covered=not c["attempts"][0]["screen"]["local_covered"]
            ),
            lambda c: c["attempts"][-1]["screen"]["terminal"].update(interval=0),
            lambda c: c["resources"].update(screen_comparisons=0),
            lambda c: c["resources"].update(screen_sum_bound_bits=1),
            lambda c: c["resources"].update(screening_geometry_replays=0),
            lambda c: c["resources"].update(verification_class_root_tests=-1),
            lambda c: c["numeric_edges"].clear(),
            lambda c: c["attempts"][-1]["paths"]["roots"][0]["states"][0]["labels"][0][2].clear(),
        ]
        for mutate in mutations:
            changed = copy.deepcopy(original)
            mutate(changed)
            with self.subTest(mutation=mutate), self.assertRaises(ValueError):
                verify_any(changed)


if __name__ == "__main__":
    unittest.main()
