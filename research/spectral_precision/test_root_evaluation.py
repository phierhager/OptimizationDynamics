"""Check whole-optimizer root providers against independent square certificates."""

from __future__ import annotations

import copy
import importlib.util
import math
import random
import unittest
from fractions import Fraction

from gaussian_oracle import solve as shared_scalar
from robust_precision import solve
from root_evaluation import METHODS, RootBook
from root_evaluation_cases import make_case as factor_case
from squared_cases import make_case
from verify_gaussian import verify_any as verify_shared
from verify_robust_precision import verify_any
from verify_root_evaluation import CheckRootBook

AVAILABLE = tuple(m for m in METHODS if not m.endswith("-gmp") or importlib.util.find_spec("gmpy2"))


class RootEvaluationTests(unittest.TestCase):
    """Validate enclosures, arithmetic transfer, caching and untouched legacy behavior."""

    def test_random_norms_all_backends_and_wide_precisions(self) -> None:
        """Independent square checks and the standard root oracle agree on every value."""
        rng = random.Random(2603)
        for _ in range(8):
            vertices = [(0, 0), *(tuple(rng.randrange(-8, 9) for _ in range(2)) for _ in range(5))]
            divisor = [rng.randrange(1, 8), rng.randrange(-6, 7)]
            metric = sum(v * v for v in divisor)
            norms = sorted(
                {(x[0] - y[0]) ** 2 + (x[1] - y[1]) ** 2 for x in vertices for y in vertices}
            )
            for method in AVAILABLE:
                book = RootBook(vertices, divisor, metric, method)
                queries = [(q, 0, 1) for q in norms] + [(1, 0, metric)]
                queries += [(q, p, c) for p in (1, 7, 21) for q in norms for c in (1, metric)]
                for q, p, c in queries:
                    floor, error = book.value(q, p, c)
                    target = q * c << (2 * p)
                    self.assertEqual(floor, math.isqrt(target))
                    self.assertEqual(error, floor * floor != target)
                checker = CheckRootBook(vertices, divisor, metric, method, book.receipts())
                for q, p, c in queries:
                    self.assertEqual(checker.value(q, p, c), book.value(q, p, c))
                self.assertEqual(checker.resources(), book.resources())
                self.assertEqual(checker.finish()["verification_root_kernel_calls"], 0)

    def test_existing_shared_scalar_controls_and_their_cap(self) -> None:
        """Earlier exact routes agree on every quota and retain their actual cap."""
        for index in (12, 13):
            instance, epsilon = factor_case(index)
            control = solve(instance, epsilon, "squared-uniform")
            for frame in ("primitive", "oriented"):
                case = shared_scalar(instance, epsilon, frame)
                self.assertTrue(verify_shared(case)["exact_selection"])
                self.assertTrue(
                    all(
                        max(Fraction(x["lower"]), Fraction(y["lower"]))
                        <= min(Fraction(x["upper"]), Fraction(y["upper"]))
                        for x, y in zip(case["profiles"], control["profiles"], strict=True)
                    )
                )
        instance, epsilon = factor_case(14)
        with self.assertRaisesRegex(ValueError, "512-bit cap"):
            shared_scalar(instance, epsilon, "primitive")

    def test_known_square_transfer_and_its_exact_boundary(self) -> None:
        """The shared scale helps a non-axis vector only within its proven budget."""
        vertices, divisor = [(0, 0), (3, 4)], [2048, 1]
        metric = sum(v * v for v in divisor)
        books = {}
        for method in AVAILABLE:
            book = RootBook(vertices, divisor, metric, method)
            book.value(25, 0)
            book.value(1, 0, metric)
            book.value(25, 9, metric)
            checker = CheckRootBook(vertices, divisor, metric, method, book.receipts())
            for q, p, c in ((25, 0, 1), (1, 0, metric), (25, 9, metric)):
                checker.value(q, p, c)
            checker.finish()
            books[method] = book
            self.assertEqual(
                book.resources()["root_product_records"], int(method.startswith("arithmetic-"))
            )
        self.assertLess(books["arithmetic-python"].kernels, books["geometric-python"].kernels)

        # For k=2,s=8,D=1 the exact zero-correction threshold is t=8.
        boundary = RootBook([(0, 0), (0, 2)], [8, 1], 65, "arithmetic-python")
        boundary.value(4, 0)
        boundary.value(1, 0, 65)
        self.assertEqual(boundary.value(4, 3, 65), (128, True))
        self.assertEqual(boundary.value(4, 4, 65), (257, True))

    def test_full_optimizer_prices_and_decisions_match_existing_control(self) -> None:
        """Backend choices change arithmetic rather than the mathematical optimizer output."""
        for index in (5, 7, 10):
            instance, epsilon = make_case(index)
            for decision in ("squared-eight", "squared-uniform"):
                previous = solve(instance, epsilon, decision)
                reference = verify_any(previous)
                for method in AVAILABLE:
                    case = solve(instance, epsilon, decision, root_method=method)
                    audit = verify_any(case)
                    with self.subTest(index=index, decision=decision, method=method):
                        self.assertEqual(case["profiles"], previous["profiles"])
                        self.assertEqual(audit["selection_sha256"], reference["selection_sha256"])
                        self.assertEqual(audit["decision_sha256"], reference["decision_sha256"])
                        self.assertNotIn("numeric_root_input_bits", audit)
                        self.assertIn(
                            "hypothetical_numeric_argument_bits", audit["root_value_model"]
                        )

    def test_full_accuracy_matrix_is_reused_without_additional_receipts(self) -> None:
        """Uniform evaluation preserves the strong matrix/output reuse control."""
        instance, epsilon = make_case(10)
        case = solve(instance, epsilon, "squared-uniform", root_method="arithmetic-python")
        audit = verify_any(case)
        self.assertEqual(audit["reused_numeric_edge_roots"], 3)
        self.assertEqual(audit["root_value_model"]["additional_numeric_values"], 0)
        self.assertEqual(audit["root_provider"]["root_kernel_calls"], 0)
        self.assertLessEqual(
            audit["root_verification"]["verification_root_operand_bits"], 2 * 1024 + 22
        )

    def test_shared_factor_controls_isolate_arithmetic_information(self) -> None:
        """Charge classification and bypass only the certified physical root calls."""
        for index in (12, 13):
            instance, epsilon = factor_case(index)
            for decision in ("squared-eight", "squared-uniform"):
                control = solve(instance, epsilon, decision)
                books = {}
                for backend in ("expanded-gmp", "geometric-gmp", "arithmetic-gmp"):
                    if backend not in AVAILABLE:
                        continue
                    case = solve(instance, epsilon, decision, root_method=backend)
                    audit = verify_any(case)
                    self.assertEqual(case["profiles"], control["profiles"])
                    books[backend] = audit["root_provider"]
                if "arithmetic-gmp" in books:
                    arithmetic, geometric = books["arithmetic-gmp"], books["geometric-gmp"]
                    self.assertGreater(arithmetic["root_product_records"], 0)
                    self.assertLess(arithmetic["root_kernel_input_bits"], 32)
                    self.assertLess(
                        arithmetic["root_kernel_input_bit_total"],
                        geometric["root_kernel_input_bit_total"],
                    )

    def test_shared_factor_residuals_beyond_zero_correction(self) -> None:
        """A balanced vector can use a factored seed even when zero correction fails."""
        height = 1024
        divisor = [1 << height, 1]
        metric = sum(v * v for v in divisor)
        for backend in AVAILABLE:
            book = RootBook([(0, 0), (3, 4)], divisor, metric, backend)
            book.value(25, 0)
            book.value(1, 0, metric)
            floor, error = book.value(25, height + 9, metric)
            self.assertEqual(floor, math.isqrt((25 * metric) << (2 * (height + 9))))
            self.assertTrue(error)
            checker = CheckRootBook([(0, 0), (3, 4)], divisor, metric, backend, book.receipts())
            for q, p, c in ((25, 0, 1), (1, 0, metric), (25, height + 9, metric)):
                checker.value(q, p, c)
            self.assertEqual(checker.resources(), book.resources())
            checker.finish()
            stats = book.resources()
            self.assertEqual(
                stats["root_factor_residual_records"], int(backend.startswith("arithmetic-"))
            )
            self.assertEqual(stats["root_product_records"], 0)
            if backend.startswith("arithmetic-"):
                self.assertLess(stats["root_operand_bits"], 2 * height + 30)

        for index in (14, 15):
            instance, epsilon = factor_case(index)
            control = solve(instance, epsilon, "squared-uniform")
            case = solve(instance, epsilon, "squared-uniform", root_method="arithmetic-python")
            audit = verify_any(case)
            self.assertEqual(case["profiles"], control["profiles"])
            self.assertGreater(audit["root_provider"]["root_factor_residual_records"], 0)
            factor = next(r for r in case["root_receipts"] if r["kind"] == "factor_residual")
            factor["correction"] += 1
            with self.assertRaises(ValueError):
                verify_any(case)

    def test_mutated_root_bindings_output_and_accounting_are_rejected(self) -> None:
        """No changed witness or resource receipt can bypass independent path admission."""
        instance, epsilon = make_case(7)
        case = solve(instance, epsilon, "squared-eight", root_method="geometric-python")
        residual = next(i for i, r in enumerate(case["root_receipts"]) if r["kind"] == "residual")
        changes = (
            (("root_receipts", residual, "correction"), 999),
            (("root_receipts", residual, "physical"), True),
            (("root_receipts", residual, "bits"), -1),
            (("root_receipts", residual, "kind"), "product"),
            (("resources", "root_provider", "root_operand_bits"), 0),
            (("resources", "root_provider", "root_kernel_calls"), 1),
            (("profiles", 1, "upper"), "0"),
            (("method",), "expanded-python:squared-eight"),
        )
        for path, value in changes:
            bad = copy.deepcopy(case)
            target = bad
            for part in path[:-1]:
                target = target[part]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                verify_any(bad)

    def test_unused_or_missing_root_witnesses_are_rejected(self) -> None:
        """A valid but unneeded root cannot inflate or hide the claimed work."""
        vertices = [(0, 0), (7, 1)]
        book = RootBook(vertices, [1, 0], 1, "geometric-python")
        book.value(50, 0)
        book.value(50, 8)
        checker = CheckRootBook(vertices, [1, 0], 1, "geometric-python", book.receipts())
        checker.value(50, 0)
        with self.assertRaises(ValueError):
            checker.finish()
        with self.assertRaises(ValueError):
            checker.value(50, 9)

    def test_zero_instance_and_invalid_policy_contract(self) -> None:
        """Zero geometry retains valid quotas and a versioned root-only policy is explicit."""
        instance = {"name": "zero", "anchor": [0, 0], "points": [[0, 0]]}
        for method in AVAILABLE:
            audit = verify_any(
                solve(instance, Fraction(1, 64), "squared-eight", root_method=method)
            )
            self.assertEqual(audit["max_interval_width"], "0")
            self.assertEqual(audit["root_provider"]["root_kernel_calls"], 0)
        with self.assertRaises(ValueError):
            solve(instance, Fraction(1, 64), "halfopen-word", root_method="geometric-python")


if __name__ == "__main__":
    unittest.main()
