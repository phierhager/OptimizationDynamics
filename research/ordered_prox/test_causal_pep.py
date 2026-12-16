"""Exhaustive small causal games, exact certificates and model counterexamples."""

from __future__ import annotations

import copy
import unittest
from fractions import Fraction as Q
from itertools import product

from causal_pep import graph, law_value, solve
from tracking_attack import generate
from verify_causal_pep import verify_case
from verify_tracking import verify_case as verify_tracking


def normal_form(horizon: int, probabilities: list[Q], adaptive: bool = True) -> Q:
    """Enumerate every deterministic adversary, with its own pathwise comparator."""
    nodes = 2**horizon - 1 if adaptive else horizon
    best = None
    for strategy in product((-1, 1), repeat=nodes):
        mean = Q(0)
        for i, probability in enumerate(probabilities):
            z, signed, learner, history = i - horizon + 1, 0, 0, 0
            for t in range(horizon):
                change = strategy[history] if adaptive else strategy[t]
                action = z <= signed
                learner += int(action == (change < 0))
                signed += change
                history = 2 * history + (1 if action else 2)
            comparator = (horizon - abs(signed)) // 2
            mean += probability * (learner - comparator)
        best = mean if best is None else max(best, mean)
    return best


class CausalPEPTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.fixture = solve(3)

    def test_bellman_matches_all_eight_two_round_and_128_three_round_strategies(self) -> None:
        for horizon, weights in ((2, [1, 2, 3, 4]), (3, [1, 4, 2, 5, 3, 1])):
            probabilities = [Q(x, sum(weights)) for x in weights]
            self.assertEqual(
                law_value(horizon, probabilities, graph(horizon)),
                normal_form(horizon, probabilities),
            )

    def test_causal_history_changes_the_worst_case(self) -> None:
        probabilities = [Q(0), Q(0), Q(1, 2), Q(1, 2), Q(0), Q(0)]
        self.assertEqual(normal_form(3, probabilities, adaptive=False), 1)
        self.assertEqual(normal_form(3, probabilities), Q(3, 2))
        self.assertEqual(law_value(3, probabilities, graph(3)), Q(3, 2))

    def test_both_coordinate_systems_certify_the_same_minimax_values(self) -> None:
        for horizon, target in enumerate((Q(1, 2), Q(1, 2), Q(5, 4), Q(3, 2)), start=1):
            for mode in ("weights", "prefix"):
                case = solve(horizon, mode)
                self.assertEqual(Q(case["lower"]), target)
                self.assertEqual(verify_case(case)["exact_minimax"], True)

    def test_two_atom_tie_preference_has_the_claimed_worst_regret(self) -> None:
        for horizon in range(1, 13):
            law = [Q(0)] * (2 * horizon)
            law[horizon - 1] = law[horizon] = Q(1, 2)
            target = Q(horizon - 1, 2) if horizon % 2 == 0 else Q(horizon, 2)
            self.assertEqual(law_value(horizon, law, graph(horizon)), target)

    def test_reachable_posteriors_and_cubic_state_bound(self) -> None:
        for horizon in range(1, 13):
            nodes = graph(horizon)
            self.assertLessEqual(len(nodes), (6 * horizon - 3) * horizon * (horizon + 1) // 2)
            for t, signed, a, b in nodes:
                self.assertTrue(a == 0 or b == 2 * horizon or b == a + 1)
                self.assertLessEqual(abs(signed), t)
                self.assertEqual((signed - t) % 2, 0)

    def test_no_tolerance_in_exact_flow_check(self) -> None:
        bad = copy.deepcopy(self.fixture)
        bad["dual"][0]["flow"][0] = str(Q(bad["dual"][0]["flow"][0]) + Q(1, 10**12))
        with self.assertRaisesRegex(ValueError, "conserve causal reach"):
            verify_case(bad)

    def test_forged_primal_value_and_resource_counter_are_rejected(self) -> None:
        bad = copy.deepcopy(self.fixture)
        bad["upper"] = "0"
        with self.assertRaisesRegex(ValueError, "minimax value"):
            verify_case(bad)
        bad = copy.deepcopy(self.fixture)
        bad["resources"]["inequality_nonzero_coefficients"] -= 1
        with self.assertRaisesRegex(ValueError, "resource record"):
            verify_case(bad)

    def test_tracking_all_cells_and_sharp_tracker_constants(self) -> None:
        for horizon in (*range(1, 13), 32):
            result = verify_tracking(generate(horizon))
            self.assertLessEqual(result["max_mistakes"], 2)
            if horizon >= 6 and horizon % 2 == 0:
                self.assertEqual(Q(result["minimum_paired_regret"]), Q(horizon, 2) - Q(3, 2))

    def test_tracking_branchwise_comparator_is_required(self) -> None:
        bad = generate(6)
        bad["records"][0]["executions"][0]["comparator"] = 3
        with self.assertRaisesRegex(ValueError, "branchwise comparator"):
            verify_tracking(bad)


if __name__ == "__main__":
    unittest.main()
