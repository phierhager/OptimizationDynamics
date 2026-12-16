"""Independent subset enumeration for the count-constrained polygon DP."""

from __future__ import annotations

import copy
import math
import random
import unittest
from fractions import Fraction as Q

from frontier import solve
from grid import rounded
from query import select
from verify_frontier import verify


def hull_indices(vertices: list, indices: set[int]) -> list[int]:
    ordered = sorted(indices, key=lambda i: vertices[i])
    if len(ordered) <= 1:
        return ordered

    def turn(a: int, b: int, c: int) -> int:
        x, y, z = vertices[a], vertices[b], vertices[c]
        return (y[0] - x[0]) * (z[1] - x[1]) - (y[1] - x[1]) * (z[0] - x[0])

    chains = []
    for sequence in (ordered, ordered[::-1]):
        chain = []
        for i in sequence:
            while len(chain) >= 2 and turn(chain[-2], chain[-1], i) <= 0:
                chain.pop()
            chain.append(i)
        chains.extend(chain[:-1])
    return chains


def brute_units(case: dict) -> list[int]:
    grid, n = case["grid"], len(case["instance"]["points"])
    best = [None] * (n + 1)
    for mask in range(1 << n):
        support = {grid["anchor_index"]}
        support.update(grid["locations"][i] for i in range(n) if mask & (1 << i))
        hull = hull_indices(grid["vertices"], support)
        value = (
            sum(grid["edge_units"][u][v] for u, v in zip(hull, hull[1:] + hull[:1], strict=True))
            if len(hull) > 1
            else 0
        )
        for k in range(mask.bit_count() + 1):
            best[k] = value if best[k] is None else min(best[k], value)
    return best


class FrontierTests(unittest.TestCase):
    def assert_matches(self, instance: dict, epsilon: Q = Q(1, 16)) -> None:
        a, b = (solve(instance, epsilon, mode) for mode in ("pareto", "all-labels"))
        for result in (a, b):
            self.assertEqual(verify(result)["quotas_certified"], len(instance["points"]) + 1)
        grid = a["grid"]
        span = sum(
            max(v[j] for v in grid["vertices"]) - min(v[j] for v in grid["vertices"])
            for j in (0, 1)
        )
        cost_cap = (2 * span) << (grid["edge_bits"] - grid["coordinate_bits"])
        label_cap = min(len(instance["points"]) + 1, cost_cap + 1)
        for root in a["roots"]:
            for state in root["states"]:
                for flag in (0, 1):
                    costs = [cost for _, bit, cost in state["labels"] if bit == flag]
                    self.assertEqual(len(costs), len(set(costs)))
                    self.assertLessEqual(len(costs), label_cap)
                    self.assertTrue(all(0 <= cost <= cost_cap for cost in costs))
        self.assertLessEqual(len(a["profiles"]), label_cap)
        self.assertEqual(
            [(x["up_to"], x["perimeter_units"]) for x in a["profiles"]],
            [(x["up_to"], x["perimeter_units"]) for x in b["profiles"]],
        )
        reference = brute_units(a)
        for k, expected in enumerate(reference):
            profile = next(row for row in a["profiles"] if row["up_to"] >= k)
            self.assertEqual(profile["perimeter_units"], expected, (instance, k))
            self.assertLessEqual(Q(profile["upper"]) - Q(profile["lower"]), epsilon)
            self.assertEqual(len(select(a, k)), k)

    def test_random_all_quotas_against_subsets(self) -> None:
        random_source = random.Random(1701)
        for n in range(1, 8):
            for _ in range(8):
                points = [
                    [
                        str(Q(random_source.randrange(-12, 13), 8)),
                        str(Q(random_source.randrange(-12, 13), 8)),
                    ]
                    for _ in range(n)
                ]
                self.assert_matches({"name": "random", "anchor": ["0", "0"], "points": points})

    def test_unsupported_middle_cardinality_is_recovered(self) -> None:
        case = {
            "name": "unsupported",
            "anchor": ["0", "0"],
            "points": [["1", "0"], ["7/25", "24/25"]],
        }
        self.assert_matches(case, Q(1, 32))
        result = solve(case, Q(1, 32))
        one = next(row for row in result["profiles"] if row["up_to"] >= 1)
        self.assertLessEqual(Q(one["lower"]), 1)
        self.assertGreaterEqual(Q(one["upper"]), 1)
        self.assertLess(Q(one["upper"]), Q(8, 5))

    def test_anchor_inside_hull_and_collinear_boundaries(self) -> None:
        for points in (
            [["-2", "-1"], ["2", "-1"], ["0", "2"]],
            [["-2", "0"], ["-1", "0"], ["1", "0"], ["2", "0"]],
            [["-1", "-1"], ["1", "-1"], ["1", "1"], ["-1", "1"], ["0", "-1"], ["0", "0"]],
        ):
            self.assert_matches({"name": "boundary", "anchor": ["0", "0"], "points": points})

    def test_coincident_cells_preserve_counts(self) -> None:
        for n in (1, 3, 7):
            self.assert_matches(
                {"name": "duplicates", "anchor": ["0", "0"], "points": [["0", "0"]] * n}
            )
        self.assert_matches(
            {
                "name": "weights",
                "anchor": ["0", "0"],
                "points": [["-1", "0"]] * 3 + [["1", "0"]] * 4,
            }
        )

    def test_original_rational_optima_in_every_interval(self) -> None:
        random_source = random.Random(1717)
        for _ in range(30):
            points = [
                [
                    str(Q(random_source.randrange(-25, 26), 25)),
                    str(Q(random_source.randrange(-25, 26), 25)),
                ]
                for _ in range(6)
            ]
            instance = {"name": "rational", "anchor": ["3/7", "-2/9"], "points": points}
            case = solve(instance, Q(1, 8))
            vertices = [
                tuple(Q(x) for x in instance["anchor"]),
                *(tuple(Q(x) for x in p) for p in points),
            ]
            lower, upper = [None] * 7, [None] * 7
            scale = 1 << 80
            for mask in range(64):
                polygon = hull_indices(vertices, {0, *(i + 1 for i in range(6) if mask & (1 << i))})
                lo = Q()
                for u, v in zip(polygon, polygon[1:] + polygon[:1], strict=True):
                    square = sum((vertices[u][j] - vertices[v][j]) ** 2 for j in (0, 1))
                    lo += Q(
                        math.isqrt(square.numerator * scale * scale // square.denominator),
                        2 * scale,
                    )
                hi = lo + Q(len(polygon), 2 * scale)
                for k in range(mask.bit_count() + 1):
                    lower[k] = lo if lower[k] is None else min(lower[k], lo)
                    upper[k] = hi if upper[k] is None else min(upper[k], hi)
            for k in range(7):
                profile = next(r for r in case["profiles"] if r["up_to"] >= k)
                self.assertLessEqual(Q(profile["lower"]), lower[k])
                self.assertGreaterEqual(Q(profile["upper"]), upper[k])
                selected_hull = hull_indices(vertices, {0, *(i + 1 for i in select(case, k))})
                selected_upper = Q()
                for u, v in zip(selected_hull, selected_hull[1:] + selected_hull[:1], strict=True):
                    square = sum((vertices[u][j] - vertices[v][j]) ** 2 for j in (0, 1))
                    selected_upper += Q(
                        math.isqrt(square.numerator * scale * scale // square.denominator) + 1,
                        2 * scale,
                    )
                self.assertLessEqual(selected_upper, Q(profile["upper"]))

    def test_checker_rejects_certificate_mutations(self) -> None:
        original = solve(
            {
                "name": "mutations",
                "anchor": ["0", "0"],
                "points": [["-2", "-1"], ["2", "-1"], ["0", "2"], ["1/4", "1/4"]],
            },
            Q(1, 16),
        )
        mutations = []
        case = copy.deepcopy(original)
        case["roots"][-1]["states"].pop()
        mutations.append(case)
        case = copy.deepcopy(original)
        case["grid"]["edge_units"][0][1] += 1
        mutations.append(case)
        case = copy.deepcopy(original)
        case["grid"]["mass"][0] += 1
        mutations.append(case)
        case = copy.deepcopy(original)
        case["profiles"][-1]["polygon"] = [case["grid"]["anchor_index"]]
        mutations.append(case)
        case = copy.deepcopy(original)
        case["profiles"][-1]["lower"] = "0"
        mutations.append(case)
        case = copy.deepcopy(original)
        case["roots"] = case["roots"][1:]
        mutations.append(case)
        case = copy.deepcopy(original)
        case["resources"]["label_records"] += 1
        mutations.append(case)
        for case in mutations:
            with self.assertRaises(ValueError):
                verify(case)

    def test_floored_edge_cost_is_not_a_metric(self) -> None:
        # A segment has lower-unit perimeter 28; enclosing it in the triangle
        # with (2,3) lowers that perimeter to 27, although true price increases.
        case = solve(
            {"name": "nonmetric", "anchor": ["0", "0"], "points": [["10", "10"], ["2", "3"]]}, Q(2)
        )
        edges, vertices = case["grid"]["edge_units"], case["grid"]["vertices"]
        a, b, c = (vertices.index(p) for p in ([0, 0], [2, 3], [10, 10]))
        self.assertEqual(edges[a][c], 14)
        self.assertEqual(edges[a][b] + edges[b][c], 13)
        self.assertLess(sum(edges[u][v] for u, v in ((a, b), (b, c), (c, a))), 2 * edges[a][c])
        self.assert_matches(case["instance"], Q(2))

    def test_displacement_box_bound_is_attainable(self) -> None:
        for eta in (Q(1, 4), Q(1, 100), Q(1, 10000)):
            radius = Q(1, 2) - eta
            instance = {
                "anchor": ["0", "0"],
                "points": [[str(x * radius), str(y * radius)] for x in (-1, 1) for y in (-1, 1)],
            }
            data = rounded(instance, 0)
            self.assertEqual(data["vertices"], [(0, 0)])
            # Half the original square perimeter equals this error bound.
            self.assertEqual(data["delta"], 4 * radius)

    def test_prototype_cell_limit_is_explicit(self) -> None:
        with self.assertRaisesRegex(ValueError, "at most 64"):
            solve({"anchor": ["0", "0"], "points": [[str(i), "1"] for i in range(65)]}, Q(1))

    def test_balanced_coordinate_budget_avoids_precision_cancellation(self) -> None:
        for height in (40, 80, 140):
            near = Q(1, 32) - Q(1, 1 << height)
            instance = {
                "name": "precision-cancellation",
                "anchor": ["0", "0"],
                "points": [[str(near), "0"], ["1", "0"]],
            }
            # At b=0 the first-acceptable-grid rule has m=2 and remainder
            # 2^(1-height), requiring height-1 edge bits. The balanced rule
            # instead refines the coordinates and uses at most five bits.
            case = solve(instance, Q(1, 16))
            self.assertEqual(verify(case)["quotas_certified"], 3)
            self.assertLessEqual(case["grid"]["coordinate_bits"], 5)
            self.assertLessEqual(case["grid"]["edge_bits"], 5)
            for quota, value in ((1, near), (2, Q(1))):
                row = next(p for p in case["profiles"] if p["up_to"] >= quota)
                self.assertLessEqual(Q(row["lower"]), value)
                self.assertGreaterEqual(Q(row["upper"]), value)


if __name__ == "__main__":
    unittest.main()
