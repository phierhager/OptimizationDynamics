"""Continuous-noise and comparator checks for the candidate refresh obstruction."""

from __future__ import annotations

import copy
import json
import unittest
from fractions import Fraction as Q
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
        law = [Q(-1, 2), Q(0), Q(1, 2), Q(1, 2)]
        costs = []
        for z in law:
            first_left = z <= 0
            posterior = [u for u in law if (u <= 0) == first_left]
            second_left_probability = Q(sum(u <= Q(-1, 2) for u in posterior), len(posterior))
            second_predict_left = second_left_probability >= Q(1, 2)
            costs.append(int(first_left) + int(second_predict_left == (z <= Q(-1, 2))))
        self.assertEqual(costs, [2, 1, 1, 1])
        self.assertEqual(Q(sum(costs), len(law)), Q(5, 4))

    def test_random_global_comparator_cannot_be_replaced_by_half_horizon(self) -> None:
        bad = copy.deepcopy(self.cases[0])
        bad["expected_comparator"] = "32"
        with self.assertRaisesRegex(ValueError, "global adaptive regret or comparator"):
            verify_case(bad)


if __name__ == "__main__":
    unittest.main()
