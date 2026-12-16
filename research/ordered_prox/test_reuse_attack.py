"""Continuous-noise and comparator checks for the candidate refresh obstruction."""

from __future__ import annotations

import copy
import json
import random
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from reuse_attack import block_paths
from verify_reuse_attack import verify_case


class ReuseAttackTests(unittest.TestCase):
    def setUp(self) -> None:
        self.cases = json.loads(
            (Path(__file__).parent / "results" / "reuse_adversaries.json").read_text()
        )["cases"]

    def test_exact_continuous_paths_and_global_comparator(self) -> None:
        checked = [verify_case(case) for case in self.cases]
        self.assertEqual(sum(row["continuous_paths_checked"] for row in checked), 1445)
        self.assertEqual(Q(checked[-1]["expected_regret"]), 2)
        self.assertGreater(Q(checked[-2]["expected_regret"]), 16)

    def test_two_round_learner_loss_constant_is_attained(self) -> None:
        paths = block_paths(2, 0, Q(1, 2), Q(1))
        self.assertEqual(sum((Q(p["probability"]) * p["loss"] for p in paths), Q(0)), Q(5, 4))

    def test_modified_posterior_decision_is_rejected(self) -> None:
        bad = copy.deepcopy(self.cases[0])
        bad["transitions"][0]["0"][0]["loss"] -= 1
        with self.assertRaisesRegex(ValueError, "continuous-noise block path or causal loss"):
            verify_case(bad)

    def test_sharp_pair_witness_includes_cdf_ties(self) -> None:
        law = [Q(-1, 2), Q(0), Q(1, 2), Q(1)]
        costs = []
        for z in law:
            first_left = z <= 0
            posterior = [u for u in law if (u <= 0) == first_left]
            second_left_probability = Q(sum(u <= Q(-1, 2) for u in posterior), len(posterior))
            second_predict_left = second_left_probability >= Q(1, 2)
            costs.append(int(first_left) + int(second_predict_left == (z <= Q(-1, 2))))
        self.assertEqual(costs, [2, 1, 1, 1])
        self.assertEqual(Q(sum(costs), len(law)), Q(5, 4))
        values = []
        for first, left, right in product((-1, 1), repeat=3):
            total = Q(0)
            for z in law:
                first_left = z <= 0
                second = left if first_left else right
                cost = max(-first, 0) if first_left else max(first, 0)
                cost += max(-second, 0) if z <= Q(first, 2) else max(second, 0)
                total += Q(cost, len(law))
            values.append(total)
        self.assertEqual(max(values), Q(5, 4))

    def test_random_global_comparator_cannot_be_replaced_by_half_horizon(self) -> None:
        bad = copy.deepcopy(self.cases[0])
        bad["expected_comparator"] = "32"
        with self.assertRaisesRegex(ValueError, "global adaptive regret or comparator"):
            verify_case(bad)

    def test_exact_four_band_pep_value_and_small_support_sharpness(self) -> None:
        rng = random.Random(20261216)
        laws = [([Q(-1, 2), Q(0), Q(1, 2), Q(1)][:m], [1] * m) for m in range(1, 5)] + [
            (
                [Q(rng.randrange(-4, 5), 4) for _ in range(m)],
                [rng.randrange(1, 10) for _ in range(m)],
            )
            for m in range(1, 8)
        ]
        for index, (sites, weights) in enumerate(laws):
            normalizer = sum(weights)
            bands = [0] * 4
            for z, weight in zip(sites, weights, strict=True):
                band = 0 if z <= Q(-1, 2) else 1 if z <= 0 else 2 if z <= Q(1, 2) else 3
                bands[band] += weight
            values = []
            for first, left, right in product((-1, 1), repeat=3):
                total = 0
                for z, weight in zip(sites, weights, strict=True):
                    second = left if z <= 0 else right
                    cost = max(-first, 0) if z <= 0 else max(first, 0)
                    cost += max(-second, 0) if z <= Q(first, 2) else max(second, 0)
                    total += weight * cost
                values.append(Q(total, normalizer))
            self.assertEqual(max(values), 1 + Q(max(bands), normalizer))
            self.assertGreaterEqual(max(values), 1 + Q(1, min(len(sites), 4)))
            if index < 4:
                self.assertEqual(max(values), 1 + Q(1, index + 1))

    def test_learner_loss_sharpness_does_not_optimize_actual_regret(self) -> None:
        laws = ([Q(-1, 2), Q(0), Q(1, 2), Q(1)], [Q(-1, 4), Q(1, 4)], [Q(0)])
        maxima = []
        for sites in laws:
            bands = [0] * 4
            for z in sites:
                band = 0 if z <= Q(-1, 2) else 1 if z <= 0 else 2 if z <= Q(1, 2) else 3
                bands[band] += 1
            regrets, costs = [], []
            for first, left, right in product((-1, 1), repeat=3):
                regret = cost = 0
                for z in sites:
                    second = left if z <= 0 else right
                    realized = max(-first, 0) if z <= 0 else max(first, 0)
                    realized += max(-second, 0) if z <= Q(first, 2) else max(second, 0)
                    comparator = min(
                        max(-first, 0) + max(-second, 0),
                        max(first, 0) + max(second, 0),
                    )
                    cost += realized
                    regret += realized - comparator
                regrets.append(Q(regret, len(sites)))
                costs.append(Q(cost, len(sites)))
            a, b, c, d = (Q(v, len(sites)) for v in bands)
            self.assertEqual(max(regrets), max(2 * a + b, c + 2 * d))
            maxima.append((max(costs), max(regrets)))
        self.assertEqual(maxima, [(Q(5, 4), Q(3, 4)), (Q(3, 2), Q(1, 2)), (Q(2), Q(1))])


if __name__ == "__main__":
    unittest.main()
