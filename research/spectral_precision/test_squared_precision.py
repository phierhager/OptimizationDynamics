"""Check exact two-root decisions, fallback soundness and versioned receipts."""

from __future__ import annotations

import copy
import random
import unittest
from fractions import Fraction as Q

from robust_paths import Bounds
from robust_precision import SQUARED_POLICIES, solve
from runner_paths import solve_paths
from selection_cases import make_case
from test_precision import subset_bounds
from test_robust_precision import low_certificate
from verify_robust_paths import RootBounds
from verify_robust_precision import verify_any


class SquaredPrecisionTests(unittest.TestCase):
    """Compare against independent geometry and reject false exactness or work claims."""

    def test_both_orders_and_weighted_equality(self) -> None:
        """Check positive, negative and zero two-term differences independently."""
        x = 1 << 32
        raw, _, _ = low_certificate({"anchor": [0, 0], "points": [[x, 1], [x, 2]]}, 0)
        grid = raw["geometry"]
        anchor = grid["anchor_index"]
        near = next(i for i, z in enumerate(grid["vertices"]) if sum(v * v for v in z) == x * x + 1)
        far = next(i for i, z in enumerate(grid["vertices"]) if sum(v * v for v in z) == x * x + 4)
        producer = Bounds(raw, squared=True)
        checker = RootBounds(grid["vertices"], grid["edge_units"], 0, 1, squared=True)
        for a, b, expected in (
            ((anchor, far), (anchor, near), True),
            ((anchor, near), (anchor, far), False),
        ):
            self.assertEqual(producer.cancelled_bound(a, b, True, "terminal"), expected)
            self.assertEqual(checker.compare(a, b, True, "terminal"), expected)
        self.assertEqual(producer.counts["terminal"]["squared"], 1)
        self.assertEqual(producer.counts["terminal"]["squared_reversed"], 1)
        raw = solve_paths([(0, 0), (1, 1), (2, 2)], [1, 2], 0, 0, 1)
        producer = Bounds(raw, squared=True)
        checker = RootBounds(
            raw["geometry"]["vertices"], raw["geometry"]["edge_units"], 0, 1, squared=True
        )
        # Scalar signature test only; a collinear three-vertex list is not a hull certificate.
        self.assertTrue(producer.cancelled_bound((0, 1, 2), (0, 2), False, "local"))
        self.assertTrue(checker.compare((0, 1, 2), (0, 2), False, "local"))
        self.assertEqual(producer.class_pairs, 0)
        self.assertEqual(producer.square_tests, 1)

    def test_zero_fractional_bits_across_dyadic_bands(self) -> None:
        """Certify all three hull quotas while interval precision would grow with H."""
        for h in (1, 2, 4, 8, 16, 128):
            for offset in (0, (1 << h) - 1):
                x = (1 << h) + offset
                instance = {"anchor": [0, 0], "points": [[str(x), 1], [str(x), 2]]}
                certificate = solve(instance, Q(1, 64 * x), "squared-zero")
                audit = verify_any(certificate)
                with self.subTest(height=h, offset=offset):
                    self.assertEqual(audit["oracle_queries"], 1)
                    self.assertEqual(audit["decision_edge_bits"], 0)
                    self.assertEqual(audit["exact_selection_quotas"], 3)
                    self.assertEqual(audit["squared_comparisons"], 1)
                    self.assertEqual(audit["class_pair_tests"], 0)
                    self.assertGreater(audit["squared_product_bits"], 2 * h)
                    self.assertLessEqual(
                        audit["squared_product_bits"], audit["squared_product_bits_bound"]
                    )

    def test_high_bit_weighted_receiver_quotas(self) -> None:
        """Keep all quota and high-integer work visible on repeated-location inputs."""
        for h, copies in ((1024, 32), (4096, 128)):
            x = (1 << h) + 1
            instance = {"anchor": [0, 0], "points": [[str(x), 1]] * copies + [[str(x), 2]] * copies}
            certificate = solve(instance, Q(1, 64 * x), "squared-zero")
            audit = verify_any(certificate)
            with self.subTest(height=h, copies=copies):
                self.assertEqual(audit["oracle_queries"], 1)
                self.assertEqual(audit["exact_selection_quotas"], 2 * copies + 1)
                self.assertEqual(audit["squared_comparisons"], copies)
                self.assertEqual(audit["producer_squared_products"], 2 * copies)
                self.assertEqual(audit["verification_squared_products"], 2 * copies)
                self.assertEqual(audit["decision_matrix_roots"], 3)
                self.assertGreater(audit["decision_cost_bound_bits"], h)
                self.assertGreater(audit["squared_product_bits"], 2 * h)
                self.assertGreater(audit["numeric_root_input_bits"], 4 * h)

    def test_all_policies_against_independent_subsets(self) -> None:
        """Check random rational hull prices using exhaustive receiver subsets."""
        rng = random.Random(2401)
        for index in range(8):
            instance = {
                "anchor": [0, 0],
                "points": [
                    [str(Q(rng.randrange(-12, 13), 7)), str(Q(rng.randrange(-12, 13), 7))]
                    for _ in range(6)
                ],
            }
            truth = subset_bounds(instance)
            for method in SQUARED_POLICIES:
                certificate = solve(instance, Q(1, 128), method)
                verify_any(certificate)
                with self.subTest(case=index, method=method):
                    for row, (lo, hi) in zip(certificate["profiles"], truth, strict=True):
                        self.assertLessEqual(Q(row["lower"]), lo)
                        self.assertLessEqual(hi, Q(row["upper"]))
                        self.assertLessEqual(Q(row["upper"]) - Q(row["lower"]), Q(1, 128))

    def test_accuracy_fallback_remains_necessary(self) -> None:
        """Do not promote unresolved multiradical comparisons at the accuracy cap."""
        instance, _ = make_case(1)
        certificate = solve(instance, Q(1000), "squared-zero")
        audit = verify_any(certificate)
        self.assertEqual(audit["oracle_queries"], 1)
        self.assertLess(audit["exact_selection_quotas"], 32)
        self.assertIn("rounded", certificate["attempts"][-1]["statuses"])

    def test_single_pass_accuracy_control_also_certifies_optima(self) -> None:
        """Include a matched exact-selection baseline without repeated refinement."""
        x = (1 << 128) + 7
        instance = {"anchor": [0, 0], "points": [[str(x), 1], [str(x), 2]]}
        certificate = solve(instance, Q(1, 64 * x), "squared-uniform")
        audit = verify_any(certificate)
        self.assertEqual(audit["oracle_queries"], 1)
        self.assertEqual(audit["decision_edge_bits"], certificate["absolute_decision_bits"])
        self.assertEqual(audit["exact_selection_quotas"], 3)
        self.assertGreater(audit["decision_edge_bits"], 128)
        self.assertEqual(audit["reused_numeric_edge_roots"], 3)
        self.assertEqual(audit["numeric_edge_roots"], 0)
        self.assertEqual(audit["verification_numeric_roots"], 0)

    def test_protocol_and_integer_work_forgeries(self) -> None:
        """Reject cross-version claims and understated products or comparison work."""
        x = (1 << 128) + 7
        certificate = solve(
            {"anchor": [0, 0], "points": [[str(x), 1], [str(x), 2]]}, Q(1, 64 * x), "squared-zero"
        )
        verify_any(certificate)
        mutations = [
            lambda c: c.update(protocol="robust-selection-v1"),
            lambda c: c.update(method="robust-zero"),
            lambda c: c["resources"].update(squared_comparisons=0),
            lambda c: c["resources"].update(squared_product_bits=1),
            lambda c: c["resources"].update(squared_product_bits_bound=1),
            lambda c: c["resources"].update(producer_squared_products=0),
            lambda c: c["resources"].update(verification_squared_products=0),
            lambda c: c["resources"].update(reused_numeric_edge_roots=1),
            lambda c: c["attempts"][0]["screen"]["terminal"].update(squared=0),
        ]
        for index, mutate in enumerate(mutations):
            forged = copy.deepcopy(certificate)
            mutate(forged)
            with self.subTest(mutation=index), self.assertRaises(ValueError):
                verify_any(forged)


if __name__ == "__main__":
    unittest.main()
