"""Check common-scalar wrappers by independent square bounds and exact certificates."""

from __future__ import annotations

import copy
import unittest
from fractions import Fraction as Q

from robust_precision import solve as reference
from shared_cases import CASE_COUNT, make_case
from shared_precision import METHODS, solve
from verify_shared_precision import verify


class SharedPrecisionTests(unittest.TestCase):
    """Preserve exact quota decisions and reject altered numerical or source bindings."""

    def test_full_cohort_all_backends_and_independent_squares(self) -> None:
        """Every literal interval brackets its algebraically certified physical price."""
        for index in range(CASE_COUNT):
            instance, epsilon = make_case(index)
            for method in METHODS:
                with self.subTest(index=index, method=method):
                    case = solve(instance, epsilon, method)
                    report = verify(case)
                    base = case["algebraic"]
                    self.assertEqual(report["exact_selection_quotas"], len(instance["points"]) + 1)
                    self.assertLessEqual(Q(report["max_interval_width"]), epsilon)
                    for p in case["profiles"]:
                        a = next(r for r in base["profiles"] if r["up_to"] >= p["quota"])
                        lo, hi = (
                            Q(p["lower"]) * base["price_denominator"],
                            Q(p["upper"]) * base["price_denominator"],
                        )
                        target = a["coefficient"] ** 2 * base["radical"]
                        self.assertGreaterEqual(lo, 0)
                        self.assertLessEqual(lo * lo, target)
                        self.assertLessEqual(target, hi * hi)

    def test_matched_general_optimizer_intervals(self) -> None:
        """Shared and general routes certify overlapping prices at both fine accuracies."""
        for index in (13, 17, 22, 23):
            instance, epsilon = make_case(index)
            control = reference(instance, epsilon, "squared-uniform", root_method="arithmetic-gmp")
            for method in METHODS:
                case = solve(instance, epsilon, method)
                self.assertTrue(
                    all(
                        max(Q(p["lower"]), Q(q["lower"])) <= min(Q(p["upper"]), Q(q["upper"]))
                        for p, q in zip(case["profiles"], control["profiles"], strict=True)
                    )
                )

    def test_rational_acceptance_boundary_and_fallback(self) -> None:
        """The exact width test accepts equality and charges a failed shortcut."""
        instance = {"anchor": [0, 0], "points": [[1, 1], [2, 2]]}
        accepted = solve(instance, Q(1, 3), "rational-auto")
        self.assertEqual(accepted["scalar"], {"kind": "rational"})
        self.assertEqual(verify(accepted)["max_interval_width"], "1/3")
        failed = solve(instance, Q(1, 3) - Q(1, 1024), "rational-auto")
        self.assertEqual(failed["scalar"]["kind"], "dyadic")
        audit = verify(failed)
        self.assertEqual(audit["rational_tests"], 1)
        self.assertEqual(audit["rational_accepted"], 0)
        self.assertGreater(audit["root_provider"]["root_fallbacks"], 0)

    def test_exact_and_zero_scalars_ignore_unneeded_precision(self) -> None:
        """All controls share shortcuts instead of constructing a gratuitous fine grid."""
        for index, kind in ((24, "exact"), (25, "zero")):
            instance, epsilon = make_case(index)
            for method in METHODS:
                case = solve(instance, epsilon, method)
                self.assertEqual(case["scalar"], {"kind": kind})
                self.assertEqual(verify(case)["max_interval_width"], "0")

    def test_duplicate_and_anchor_receivers_keep_every_quota(self) -> None:
        """Compressed algebraic ranges expand to the dense numerical quota contract."""
        for points in ([[0, 0], [3, 0], [3, 0]], [[3, 0], [3, 0], [6, 0]]):
            instance = {"anchor": [0, 0], "points": points}
            case = solve(instance, Q(1, 64), "rational-auto")
            self.assertLess(len(case["algebraic"]["profiles"]), len(case["profiles"]))
            self.assertEqual(verify(case)["quotas_certified"], 4)
            control = reference(instance, Q(1, 64), "squared-uniform")
            self.assertEqual(
                [(r["lower"], r["upper"]) for r in case["profiles"]],
                [(r["lower"], r["upper"]) for r in control["profiles"]],
            )

    def test_changed_algebraic_root_prices_and_accounting_rejected(self) -> None:
        """No change to the scalar certificate or its algebraic binding can admit."""
        instance, epsilon = make_case(22)
        case = solve(instance, epsilon, "rational-auto")
        changes = (
            (("method",), "unknown"),
            (("algebraic", "radical"), 1),
            (("algebraic", "output"), "interval"),
            (("scalar", "kind"), "exact"),
            (("root_receipts", 0, "bits"), -1),
            (("profiles", 1, "upper"), "0"),
            (("resources", "scalar_operand_bits"), 0),
            (("resources", "rational_tests"), 0),
        )
        for path, value in changes:
            bad = copy.deepcopy(case)
            target = bad
            for p in path[:-1]:
                target = target[p]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify(bad)

    def test_rejected_inputs_and_numerical_contracts(self) -> None:
        """The wrapper claims only the existing recognized exact algebraic domain."""
        instance = {"anchor": [0, 0], "points": [[1, 0], [1, 1]]}
        with self.assertRaises(ValueError):
            solve(instance, Q(1, 64), "arithmetic-gmp")
        for epsilon, method, frame in (
            (Q(0), "expanded-python", "primitive"),
            (Q(1), "unknown", "primitive"),
            (Q(1), "expanded-python", "unknown"),
        ):
            with self.assertRaises(ValueError):
                solve({"anchor": [0, 0], "points": [[3, 0]]}, epsilon, method, frame)

    def test_precision_witness_is_checked_for_sufficiency_and_minimality(self) -> None:
        """Direct inequalities reject both underprecision and an unnecessarily large grid."""
        instance = {"anchor": [0, 0], "points": [[1, 1], [2, 2]]}
        case = solve(instance, Q(1, 1 << 1024), "expanded-python")
        p = case["scalar"]["fractional_bits"]
        for changed, message in (
            (p - 1, "insufficient"),
            (p + 1, "not minimal"),
            (True, "invalid"),
        ):
            bad = copy.deepcopy(case)
            bad["scalar"]["fractional_bits"] = changed
            with self.subTest(precision=changed), self.assertRaisesRegex(ValueError, message):
                verify(bad)


if __name__ == "__main__":
    unittest.main()
