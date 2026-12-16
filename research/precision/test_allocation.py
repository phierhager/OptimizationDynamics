"""Check optimizer soundness against independent finite enumeration and bad witnesses."""

from __future__ import annotations

import itertools
import math
import random
import unittest
from fractions import Fraction as Q

from allocation import (
    Certificate,
    Problem,
    coordinate_minimum,
    greedy_schedule,
    record,
    solve,
    sqrt_upper,
)
from verify import verify


class AllocationTests(unittest.TestCase):
    def test_coordinate_minimum_including_ties(self) -> None:
        for cost in (1, 2, 7):
            for h in (Q(0), Q(1, 3), Q(2), Q(17, 3), Q(1000)):
                value, bit = coordinate_minimum(cost, h)
                brute = min(cost * k + h / 2**k for k in range(24))
                self.assertEqual(value, brute)
                self.assertEqual(value, cost * bit + h / 2**bit)

    def test_sqrt_enclosures(self) -> None:
        for q in (Q(0), Q(1), Q(2), Q(2, 7), Q(10**20, 3)):
            bound = sqrt_upper(q, 100)
            self.assertGreaterEqual(bound**2, q)
            if bound:
                self.assertLess((bound - Q(1, 100)) ** 2, q)

    def test_two_modes_exact_frontier(self) -> None:
        problem = Problem(((Q(1), Q(0)), (Q(0), Q(1))), (Q(0), Q(0)), Q(5, 8), (1, 1))
        solution = solve(problem)
        self.assertEqual(problem.cost(solution.bits), 3)
        self.assertTrue(solution.optimal(problem))
        self.assertTrue(verify(record(problem, solution))["optimal_by_certificate"])

    def test_random_small_frontiers_against_enumeration(self) -> None:
        rng = random.Random(20261216)
        for _ in range(12):
            columns = tuple(tuple(Q(rng.randint(-2, 2), 2) for _ in range(2)) for _ in range(3))
            costs = tuple(rng.randint(1, 3) for _ in columns)
            problem = Problem(columns, (Q(1, 16), Q(-1, 16)), Q(3, 4), costs)
            solution = solve(problem)
            upper = problem.cost(solution.bits)
            optimum = min(
                problem.cost(bits)
                for bits in itertools.product(*(range(upper // c + 1) for c in costs))
                if problem.cost(bits) <= upper and problem.feasible(bits)
            )
            self.assertEqual(upper, optimum)
            self.assertTrue(solution.optimal(problem))
            checked = verify(record(problem, solution))
            self.assertLessEqual(checked["integer_lower_bound"], optimum)

    def test_zero_generators_and_empty_oracle(self) -> None:
        for columns in ((), ((Q(0), Q(0)),) * 2):
            problem = Problem(columns, (Q(1, 4), Q(0)), Q(1, 2), (1,) * len(columns))
            solution = solve(problem)
            self.assertEqual(solution.bits, (0,) * len(columns))
            self.assertTrue(verify(record(problem, solution))["optimal_by_certificate"])

    def test_invalid_inputs_and_certificates(self) -> None:
        problem = Problem(((Q(1), Q(0)),), (Q(0), Q(0)), Q(1, 2), (1,))
        for bits in ((), (-1,), (True,), (1, 1)):
            with self.assertRaises(ValueError):
                problem.feasible(bits)
        for witness in (
            Certificate(((Q(2), Q(0)),), (Q(1),)),
            Certificate(((Q(1), Q(0)),), (Q(-1),)),
            Certificate(((Q(1),),), (Q(1),)),
            Certificate(((Q(1), Q(0)),), ()),
        ):
            with self.assertRaises(ValueError):
                witness.lower_bound(problem)

    def test_arbitrary_valid_dual_is_sound(self) -> None:
        problem = Problem(((Q(1), Q(1)), (Q(0), Q(1))), (Q(1, 8), Q(0)), Q(3, 4), (2, 1))
        incumbent = greedy_schedule(problem)
        witness = Certificate(((Q(3, 5), Q(4, 5)), (Q(-1), Q(0))), (Q(17, 3), Q(5, 7)))
        bound = math.ceil(witness.lower_bound(problem))
        for bits in itertools.product(range(8), repeat=2):
            if problem.feasible(bits):
                self.assertGreaterEqual(problem.cost(bits), bound)
        self.assertGreaterEqual(problem.cost(incumbent), bound)

    def test_tampering_is_rejected(self) -> None:
        problem = Problem(((Q(1), Q(0)),), (Q(0), Q(0)), Q(1, 4), (1,))
        data = record(problem, solve(problem))
        data["bits"] = [0]
        with self.assertRaises(ValueError):
            verify(data)
        data = record(problem, solve(problem))
        data["dual_lower_bound"] = "1000"
        with self.assertRaises(ValueError):
            verify(data)

    def test_node_limit_does_not_assert_optimality(self) -> None:
        from unittest.mock import patch

        problem = Problem(((Q(1), Q(0)), (Q(0), Q(1))), (Q(0), Q(0)), Q(5, 8), (1, 1))
        with patch("allocation.discover_certificate", return_value=Certificate((), ())):
            solution = solve(problem, max_nodes=0)
        self.assertTrue(problem.feasible(solution.bits))
        self.assertFalse(solution.exhausted)
        self.assertFalse(solution.optimal(problem))

    def test_completed_search_without_a_discovered_dual(self) -> None:
        from unittest.mock import patch

        problem = Problem(((Q(1), Q(0)), (Q(0), Q(1))), (Q(0), Q(0)), Q(5, 8), (1, 1))
        with patch("allocation.discover_certificate", return_value=Certificate((), ())):
            solution = solve(problem)
        self.assertTrue(solution.exhausted)
        self.assertGreater(solution.nodes, 0)
        self.assertEqual(problem.cost(solution.bits), 3)
        # A verifier does not trust a saved claim that search completed.
        self.assertFalse(verify(record(problem, solution))["optimal_by_certificate"])

    def test_quadratic_dynamics_realize_the_error_model(self) -> None:
        from benchmark import examples, simulate_gradient

        for name, problem in examples():
            if name.startswith("gradient_"):
                bits = greedy_schedule(problem)
                error_sq, gap = simulate_gradient(name, problem, bits)
                self.assertEqual(error_sq, problem.worst_vertex(bits)[0])
                self.assertLessEqual(error_sq, problem.tolerance**2)
                self.assertLessEqual(gap, Q(3, 8) * problem.tolerance**2)

    def test_maxcut_embedding(self) -> None:
        edges = ((0, 1), (1, 2), (0, 2))
        columns = tuple(tuple(Q((i == u) - (i == v)) for u, v in edges) for i in range(3))
        problem = Problem(columns, (Q(0),) * len(edges), Q(4), (1,) * 3)
        maxcut = max(
            sum(signs[u] != signs[v] for u, v in edges)
            for signs in itertools.product((-1, 1), repeat=3)
        )
        self.assertEqual(problem.worst_vertex((0,) * 3)[0], 4 * maxcut)


if __name__ == "__main__":
    unittest.main()
