"""Exact small-subset references, geometric guards and sparse-flow rejection."""

from __future__ import annotations

import copy
import hashlib
import itertools
import json
import math
import unittest
from fractions import Fraction as Q
from pathlib import Path

from geometry import generators, polygon, price
from instances import make, rounding_witness
from selection import integer_flow, solve, solve_at
from verify import read_polygon, verify_case
from verify_resources import encoded, verify_artifact


def synthetic_resources() -> dict:
    """Invented clocks and RSS for rejection tests, never benchmark evidence."""
    methods = {}
    for mode in ("chain", "coverage"):
        case = solve(make(8, "one-cluster"), Q(1, 32), mode)
        audit = verify_case(case)
        proof = encoded({"case": case, "audit": audit})
        worker = {
            "case": case,
            "audit": audit,
            "proof_sha256": hashlib.sha256(proof).hexdigest(),
            "proof_json_bytes": len(proof),
            "worker_seconds": 0.4,
            "phases_seconds": dict.fromkeys(
                (
                    "instance_generation",
                    "adaptive_construction_and_native_imports",
                    "independent_audit",
                    "serialization_and_hash",
                ),
                0.1,
            ),
            "peak_process_rss_bytes": 1000,
            "resident_bytes": 900,
            "memory_source": "/proc/self/status after proof serialization",
        }
        job = {
            "wall_seconds": 0.5,
            "worker_output_bytes": len(json.dumps(worker).encode()) + 1,
            "worker": worker,
        }
        methods[mode] = {
            "runs3": [copy.deepcopy(job) for _ in range(3)],
            "wall_seconds_median3": 0.5,
            "peak_rss_bytes_median3": 1000,
        }
    return {
        "implementation_sha256": {
            name: hashlib.sha256((Path(__file__).parent / name).read_bytes()).hexdigest()
            for name in ("geometry.py", "instances.py", "selection.py", "verify.py", "benchmark.py")
        },
        "measurements": [
            {
                "size": 8,
                "kind": "one-cluster",
                "epsilon": "1/32",
                "matching_selection_bounds_and_refinements": True,
                "configurations": methods,
            }
        ],
    }


def cross(a: tuple, b: tuple, c: tuple) -> Q:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points: list[tuple]) -> list[tuple]:
    ordered = sorted(set(points))
    if len(ordered) <= 1:
        return ordered
    chains = []
    for sequence in (ordered, ordered[::-1]):
        stack = []
        for point in sequence:
            while len(stack) >= 2 and cross(stack[-2], stack[-1], point) <= 0:
                stack.pop()
            stack.append(point)
        chains.append(stack[:-1])
    return chains[0] + chains[1]


def root_bounds(value: Q, bits: int = 80) -> tuple[Q, Q]:
    numerator, denominator = math.isqrt(value.numerator), math.isqrt(value.denominator)
    if numerator**2 == value.numerator and denominator**2 == value.denominator:
        exact = Q(numerator, denominator)
        return exact, exact
    scaled = value.numerator << (2 * bits)
    integer = math.isqrt(scaled // value.denominator)
    lower = Q(integer, 1 << bits)
    upper = lower if integer * integer * value.denominator == scaled else Q(integer + 1, 1 << bits)
    return lower, upper


def width_bounds(points: list[tuple]) -> tuple[Q, Q]:
    vertices = hull(points)
    if len(vertices) <= 1:
        return Q(), Q()
    low, high = Q(), Q()
    for a, b in zip(vertices, vertices[1:] + vertices[:1], strict=True):
        pair = root_bounds((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)
        low += pair[0] / 2
        high += pair[1] / 2
    return low, high


class SelectionTests(unittest.TestCase):
    def test_both_representations_remove_zero_rounded_thresholds(self) -> None:
        instance = {
            "name": "zero-thresholds",
            "points": [["1/10", "0"]],
            "anchor": ["0", "0"],
            "rewards": ["1"],
            "penalty": "1",
        }
        for mode in ("chain", "coverage"):
            case = solve_at(instance, 8, 0, mode)
            verify_case(case)
            self.assertGreater(case["resources"]["positive_projection_levels"], 0)
            self.assertEqual(case["resources"]["retained_thresholds"], 0)
            self.assertEqual(case["resources"]["nodes"], 3)
            self.assertEqual(case["resources"]["positive_capacity_arcs"], 1)

    def test_resource_admission_and_forged_clock(self) -> None:
        artifact = synthetic_resources()
        self.assertEqual(verify_artifact(artifact)["jobs"], 6)
        artifact["measurements"][0]["configurations"]["chain"]["runs3"][0]["wall_seconds"] = 0.1
        with self.assertRaisesRegex(ValueError, "duration"):
            verify_artifact(artifact)

    def test_forged_source_and_proof_resource_records(self) -> None:
        artifact = synthetic_resources()
        artifact["implementation_sha256"]["geometry.py"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "implementation"):
            verify_artifact(artifact)
        artifact = synthetic_resources()
        artifact["measurements"][0]["configurations"]["coverage"]["runs3"][0]["worker"][
            "proof_json_bytes"
        ] += 1
        with self.assertRaisesRegex(ValueError, "proof"):
            verify_artifact(artifact)

    def test_rounding_loss_bound_is_sharp_on_collinear_sites(self) -> None:
        for n in (1, 2, 3, 4):
            instance = rounding_witness(3, n, 16)
            case = solve_at(instance, n, 16)
            verify_case(case)
            self.assertEqual(case["selected"], [0, 1, 2])
            self.assertEqual(Q(case["dual_gap"]), Q(3 * (2 * n - 1), 2**16))
            radius = Q(instance["points"][-1][0])
            true_objective = radius - sum((Q(r) for r in instance["rewards"]), Q())
            self.assertEqual(true_objective, Q(3 * (2 * n - 2), 2**16))

    def test_rational_inradius_and_unit_circle_membership(self) -> None:
        for n in (1, 2, 3, 4, 8, 16, 32):
            vertices = polygon(n)
            self.assertEqual(
                read_polygon([[str(x), str(y)] for x, y in vertices], n), generators(vertices)
            )

    def test_polygon_order_and_inradius_forgeries(self) -> None:
        vertices = [[str(x), str(y)] for x, y in polygon(4)]
        bad = copy.deepcopy(vertices)
        bad[1], bad[2] = bad[2], bad[1]
        with self.assertRaisesRegex(ValueError, "angular"):
            read_polygon(bad, 4)
        vertices[1][0] = "1/2"
        with self.assertRaisesRegex(ValueError, "circle"):
            read_polygon(vertices, 4)
        # A valid coarse diamond cannot certify a much finer polygon budget.
        with self.assertRaises(ValueError):
            read_polygon([[str(x), str(y)] for x, y in polygon(1)] * 4, 4)

    def test_true_price_sandwich_against_independent_perimeter(self) -> None:
        points = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(1, 3), Q(2, 3)), (Q(-1, 2), Q(1, 4))]
        for n in (1, 2, 4, 8):
            vectors = generators(polygon(n))
            for mask in range(1, 1 << len(points)):
                subset = [p for i, p in enumerate(points) if mask & (1 << i)]
                low, high = width_bounds(subset)
                approximate = price(subset, vectors)
                self.assertLessEqual(approximate, high)
                self.assertGreaterEqual(approximate * Q(2 * n * n + 1, 2 * n * n), low)

    def test_every_discrete_selection_has_the_certified_lower_bound(self) -> None:
        for kind in ("one-cluster", "two-clusters"):
            instance = make(7, kind)
            case = solve(instance, Q(1, 32))
            verify_case(case)
            points = [tuple(Q(x) for x in p) for p in instance["points"]]
            rewards = [Q(x) for x in instance["rewards"]]
            optimal_low = None
            for mask in range(1 << len(points)):
                chosen = [i for i in range(len(points)) if mask & (1 << i)]
                low, _ = width_bounds([(Q(), Q()), *(points[i] for i in chosen)])
                bound = low - sum((rewards[i] for i in chosen), Q())
                optimal_low = bound if optimal_low is None else min(optimal_low, bound)
                self.assertLessEqual(Q(case["lower"]), bound)
            chosen = [(Q(), Q()), *(points[i] for i in case["selected"])]
            _, high = width_bounds(chosen)
            candidate_high = high - sum((rewards[i] for i in case["selected"]), Q())
            self.assertGreaterEqual(Q(case["upper"]), candidate_high)
            self.assertLessEqual(candidate_high - optimal_low, Q(case["epsilon"]))

    def test_chain_and_coverage_have_identical_discrete_objective(self) -> None:
        for kind in ("one-cluster", "two-clusters"):
            instance = make(12, kind)
            compact, explicit = (solve(instance, Q(1, 32), mode) for mode in ("chain", "coverage"))
            for case in (compact, explicit):
                verify_case(case)
            for key in ("selected", "lower", "upper", "resolution", "capacity_bits"):
                self.assertEqual(compact[key], explicit[key])
            self.assertEqual(
                [(a["resolution"], a["capacity_bits"]) for a in compact["attempts"]],
                [(a["resolution"], a["capacity_bits"]) for a in explicit["attempts"]],
            )
            self.assertLess(
                compact["resources"]["positive_capacity_arcs"],
                explicit["resources"]["positive_capacity_arcs"],
            )

    def test_empty_zero_cost_and_coincident_points(self) -> None:
        for reward, penalty in (("0", "1"), ("1/2", "0"), ("1/2", "1")):
            instance = {
                "name": "coincident",
                "anchor": ["0", "0"],
                "points": [["0", "0"], ["0", "0"]],
                "rewards": [reward, reward],
                "penalty": penalty,
            }
            case = solve(instance, Q(1, 100))
            self.assertEqual(verify_case(case)["gap"], "0")

    def test_native_precision_guard_uses_exact_large_integer_fallback(self) -> None:
        for capacity in (100, 2**30, 2**35):
            value, flow, reachable, backend = integer_flow(2, [(0, 1, capacity)])
            self.assertEqual(value, capacity)
            self.assertEqual(flow, [(0, 1, capacity)])
            self.assertEqual(reachable, {0})
            self.assertEqual("python-integer" in backend, capacity > 2**31 - 1)

    def test_flow_capacity_conservation_and_missing_arc_forgeries(self) -> None:
        original = solve(make(8, "one-cluster"), Q(1, 32))
        self.assertTrue(original["flow"])
        for kind in ("capacity", "conservation", "arc"):
            case = copy.deepcopy(original)
            if kind == "capacity":
                case["flow"][0][2] = str(1 << 100)
            elif kind == "conservation":
                case["flow"][0][2] = str(int(case["flow"][0][2]) + 1)
            else:
                case["flow"][0][0:2] = [1, 0]
            with self.assertRaises(ValueError):
                verify_case(case)

    def test_rounded_objective_precision_and_resource_forgeries(self) -> None:
        original = solve(make(8, "two-clusters"), Q(1, 32))
        for field, value in (("upper", "-100"), ("epsilon", "1/1000000"), ("capacity_bits", True)):
            case = copy.deepcopy(original)
            case[field] = value
            with self.assertRaises(ValueError):
                verify_case(case)
        case = copy.deepcopy(original)
        case["resources"]["positive_capacity_arcs"] += 1
        with self.assertRaises(ValueError):
            verify_case(case)

    def test_anchoring_is_needed_for_submodularity(self) -> None:
        # Unanchored singleton prices vanish, whereas the two-site price is one.
        a, b = (Q(), Q()), (Q(1), Q())
        self.assertEqual(width_bounds([a]), (0, 0))
        self.assertEqual(width_bounds([b]), (0, 0))
        self.assertEqual(width_bounds([a, b]), (1, 1))
        points = [a, b, (Q(), Q(1))]
        vectors = generators(polygon(2))

        def f(mask: int) -> Q:
            return price([a, *(p for i, p in enumerate(points) if mask & (1 << i))], vectors)

        for aa, bb in itertools.product(range(8), repeat=2):
            self.assertGreaterEqual(f(aa) + f(bb), f(aa | bb) + f(aa & bb))

    def test_perimeter_penalties_do_not_solve_fixed_cardinality(self) -> None:
        origin, a, b = (Q(), Q()), (Q(1), Q()), (Q(7, 25), Q(24, 25))
        self.assertEqual(width_bounds([origin, a]), (1, 1))
        self.assertEqual(width_bounds([origin, b]), (1, 1))
        self.assertEqual(width_bounds([origin, a, b]), (Q(8, 5), Q(8, 5)))
        for penalty in (Q(), Q(1, 2), Q(1), Q(2), Q(10)):
            self.assertLess(min(Q(), Q(8, 5) * penalty - 2), penalty - 1)


if __name__ == "__main__":
    unittest.main()
