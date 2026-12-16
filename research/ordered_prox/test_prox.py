"""Independent checks of the spectral bridge, rounding repair, and bit optima."""

from __future__ import annotations

import copy
import itertools
import math
import random
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q

import numpy as np
from prox import OrderedProblem, allocate_bits, encode, expand, pool, probabilities, round_logit
from scipy.integrate import quad
from scipy.optimize import isotonic_regression
from scipy.special import xlogy
from verify import verify


def precise_gap(data: dict) -> Decimal:
    """Evaluate the mathematical logit gap independently at 70-digit precision."""
    with localcontext() as ctx:
        ctx.prec = 70

        def dec(value: str | Q) -> Decimal:
            q = Q(value)
            return Decimal(q.numerator) / Decimal(q.denominator)

        total = Decimal(0)
        positions = list(map(Q, data["positions"]))
        for block, approximate in zip(data["blocks"], data["repaired_logits"], strict=True):
            weight = dec(positions[block["stop"]] - positions[block["start"]])
            truth, approx = dec(block["mean"]), dec(approximate)
            a_truth = (1 + truth.exp()).ln()
            a_approx = (1 + approx.exp()).ln()
            probability = 1 / (1 + (-approx).exp())
            total += weight * (a_truth - a_approx - probability * (truth - approx))
        return +total


class OrderedProxTests(unittest.TestCase):
    def test_singleton_and_pair(self) -> None:
        one = OrderedProblem((Q(7),), (Q(3),))
        self.assertEqual(one.value(one.solve()), 3)
        self.assertEqual(probabilities(one.solve()), (1.0,))
        self.assertEqual(verify(encode(one, Q(1, 100)))["fractional_bit_cost"], 0)
        pair = OrderedProblem((Q(0), Q(2)), (Q(1), Q(-1)))
        self.assertAlmostEqual(pair.value(pair.solve()), -1 + 2 * math.log1p(math.e))

    def test_interior_site_can_have_exactly_zero_mass(self) -> None:
        problem = OrderedProblem((Q(-1), Q(0), Q(1)), (Q(0), Q(-1), Q(0)))
        self.assertEqual(probabilities(problem.solve()), (0.5, 0.0, 0.5))
        self.assertAlmostEqual(problem.value(problem.solve()), 2 * math.log(2))

    def test_exact_pooling_against_scipy_and_entropy_objective(self) -> None:
        rng = random.Random(20261216)
        for _ in range(35):
            n = rng.randrange(2, 36)
            x = [Q(0)]
            for _i in range(n - 1):
                x.append(x[-1] + Q(rng.randrange(1, 33), 16))
            t = tuple(Q(rng.randrange(-50, 51), 8) for _ in range(n))
            problem = OrderedProblem(tuple(x), t)
            blocks = problem.solve()
            weights = np.array(list(map(float, problem.weights)))
            raw = np.array(
                [float(a / w) for a, w in zip(problem.increments, problem.weights, strict=True)]
            )
            scipy_fit = isotonic_regression(raw, weights=weights).x
            np.testing.assert_allclose(list(map(float, expand(blocks))), scipy_fit, atol=1e-12)
            p = np.array(probabilities(blocks))
            cumulative = np.cumsum(p)[:-1]
            regularizer = np.sum(
                weights * (xlogy(cumulative, cumulative) + xlogy(1 - cumulative, 1 - cumulative))
            )
            objective = np.array(list(map(float, t))) @ p - regularizer
            self.assertAlmostEqual(objective, problem.value(blocks), places=10)
            self.assertTrue(verify(encode(problem, Q(1, 2**20)))["pooling_optimal"])

    def test_logistic_expected_max_against_quadrature(self) -> None:
        cases = (
            OrderedProblem(
                (Q(-2), Q(-1, 3), Q(0), Q(7, 5), Q(2)), (Q(3, 10), Q(-1), Q(-7, 10), Q(2), Q(-3, 5))
            ),
            OrderedProblem((Q(0), Q(1), Q(2), Q(4)), (Q(0), Q(2), Q(-1), Q(3))),
        )
        for problem in cases:
            blocks = problem.solve()
            x, t = (
                np.array(list(map(float, problem.positions))),
                np.array(list(map(float, problem.scores))),
            )
            breaks = sorted(set(np.cumsum(probabilities(blocks))[:-1]))
            value, error = quad(
                lambda u, t=t, x=x: float(np.max(t + x * math.log(u / (1 - u)))),
                0,
                1,
                points=[u for u in breaks if 0 < u < 1],
                epsabs=1e-11,
            )
            self.assertLess(abs(value - problem.value(blocks)), max(1e-10, 5 * error))

    def test_mixed_precision_needs_monotone_repair(self) -> None:
        truth = (Q(13, 50), Q(3, 10))
        rounded = (round_logit(truth[0], 1), round_logit(truth[1], 4))
        self.assertGreater(rounded[0], rounded[1])
        repaired = expand(pool(rounded, (Q(1), Q(1))))
        self.assertLessEqual(repaired[0], repaired[1])
        self.assertLessEqual(
            sum((q - r) ** 2 for q, r in zip(repaired, truth, strict=True)),
            sum((q - r) ** 2 for q, r in zip(rounded, truth, strict=True)),
        )

    def test_gap_certificate_against_high_precision_transcendentals(self) -> None:
        x = tuple(Q(i * i, 64) for i in range(12))
        t = tuple(Q((i * 37) % 29 - 14, 4) for i in range(12))
        data = encode(OrderedProblem(x, t), Q(1, 2**24))
        verify(data)
        actual_gap = precise_gap(data)
        bound = Q(data["gap_envelope"])
        with localcontext() as ctx:
            ctx.prec = 70
            self.assertGreaterEqual(actual_gap, Decimal("-1e-60"))
            self.assertLessEqual(actual_gap, Decimal(bound.numerator) / Decimal(bound.denominator))

    def test_budget_is_optimal_against_enumeration(self) -> None:
        for weights in ((Q(1), Q(4)), (Q(1, 64), Q(1), Q(7))):
            tolerance = Q(1, 1024)
            bits = allocate_bits(weights, tolerance)
            budget = sum(bits)
            self.assertLessEqual(
                sum(w / (32 * 4**b) for w, b in zip(weights, bits, strict=True)), tolerance
            )
            for other in itertools.product(range(budget), repeat=len(weights)):
                if sum(other) < budget:
                    error = sum(w / (32 * 4**b) for w, b in zip(weights, other, strict=True))
                    self.assertGreater(error, tolerance)

    def test_refinement_invariance_and_score_translation(self) -> None:
        original = OrderedProblem((Q(0), Q(2)), (Q(1), Q(-1)))
        refined = OrderedProblem((Q(0), Q(1), Q(2)), (Q(1), Q(-1, 10), Q(-1)))
        self.assertAlmostEqual(original.value(original.solve()), refined.value(refined.solve()))
        shifted = OrderedProblem(refined.positions, tuple(v + 7 for v in refined.scores))
        self.assertEqual(probabilities(refined.solve()), probabilities(shifted.solve()))
        self.assertAlmostEqual(shifted.value(shifted.solve()), refined.value(refined.solve()) + 7)

    def test_bad_inputs_and_tampered_certificates(self) -> None:
        with self.assertRaises(ValueError):
            OrderedProblem((Q(0), Q(0)), (Q(0), Q(1)))
        problem = OrderedProblem((Q(-1), Q(0), Q(1)), (Q(0), Q(-1), Q(0)))
        data = encode(problem, Q(1, 1024))
        corrupt = copy.deepcopy(data)
        corrupt["blocks"][0]["mean"] = "1"
        with self.assertRaises(ValueError):
            verify(corrupt)
        corrupt = copy.deepcopy(data)
        corrupt["repaired_logits"][0] = "10"
        with self.assertRaises(ValueError):
            verify(corrupt)
        corrupt = copy.deepcopy(data)
        corrupt["fractional_bit_cost"] += 1
        with self.assertRaises(ValueError):
            verify(corrupt)

    def test_sharp_l1_curvature_construction(self) -> None:
        weights = (Q(1, 2), Q(1, 8), Q(3, 8))
        direction = tuple(Q((-1) ** i) / w for i, w in enumerate(weights))
        variation = sum(abs(v - u) for u, v in itertools.pairwise((Q(0), *direction, Q(0))))
        sharp = 1 / sum((1 / w for w in weights), Q(0))
        ratios = []
        for epsilon in (Q(1, 16), Q(1, 64), Q(1, 1024)):
            cumulative = (Q(1, 2) - epsilon, Q(1, 2), Q(1, 2) + epsilon)
            hessian = sum(
                (
                    w * v * v / (p * (1 - p))
                    for w, v, p in zip(weights, direction, cumulative, strict=True)
                ),
                Q(0),
            )
            ratios.append(hessian / variation**2)
        self.assertTrue(all(ratio >= sharp for ratio in ratios))
        self.assertGreater(ratios[0], ratios[1])
        self.assertLess(float(ratios[-1] - sharp), 1e-6)


if __name__ == "__main__":
    unittest.main()
