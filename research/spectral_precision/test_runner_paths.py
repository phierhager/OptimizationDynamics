"""Exhaustive hull prices and the necessity of distinct twofold covers."""

from __future__ import annotations

import copy
import random
import unittest

from projection_oracle import projection
from runner_paths import solve_paths
from verify_gaussian import CHECKER
from verify_runner import _CostCover, verify_paths


def geometry(points: list) -> tuple:
    direction = projection(points)["direction"]
    vx, vy = direction
    vertices = sorted(
        {(0, 0), *(tuple(p) for p in points)},
        key=lambda p: (vx * p[0] + vy * p[1], vx * p[1] - vy * p[0]),
    )
    locations = [vertices.index(tuple(p)) for p in points]
    return vertices, locations, direction


def exhaustive(vertices: list, locations: list, edges: list, direction: list) -> list:
    vx, vy = direction
    transported = [(vx * x + vy * y, vx * y - vy * x) for x, y in vertices]
    anchor = vertices.index((0, 0))
    others = [i for i in range(len(vertices)) if i != anchor]
    mass = [locations.count(i) for i in range(len(vertices))]
    checker = CHECKER.AuditGeometry(transported, mass, anchor)
    candidates = set()
    for mask in range(1 << len(others)):
        support = [anchor] + [v for i, v in enumerate(others) if mask & (1 << i)]
        path = tuple(CHECKER.hull(transported, support))
        count, seen = checker.polygon_mass(list(path))
        assert seen
        cost = (
            sum(edges[u][v] for u, v in zip(path, path[1:] + path[:1], strict=True))
            if len(path) > 1
            else 0
        )
        candidates.add((cost, path, count))
    return [
        sorted({(cost, path) for cost, path, count in candidates if count >= q})[:2]
        for q in range(len(locations) + 1)
    ]


class RunnerPathsTests(unittest.TestCase):
    def test_suffix_thresholds_match_distinct_cardinality_specification(self):
        rng = random.Random(2230)
        for _ in range(100):
            labels = [
                (rng.randrange(8), bool(rng.randrange(2)), rng.randrange(12), (i,))
                for i in range(rng.randrange(1, 16))
            ]
            for k in (1, 2):
                cover = _CostCover(labels, k)
                for count, flag, cost, path in [
                    (rng.randrange(10), bool(rng.randrange(2)), rng.randrange(15), (99,))
                    for _ in range(20)
                ]:
                    expected = (
                        len(
                            {
                                p
                                for c, f, v, p in labels
                                if c >= count and (not flag or f) and v <= cost
                            }
                        )
                        >= k
                    )
                    self.assertEqual(cover.dominates(count, flag, cost, path), expected)

    def test_both_multiplicities_against_all_subsets(self):
        rng = random.Random(2202)
        cases = [
            [[0, 0]] * 3,
            [[-3, 0], [1, 0], [1, 0], [4, 0]],
            [[2, 0], [0, 3], [-2, 0], [0, -4], [1, 1], [0, 0]],
        ]
        cases += [
            [[rng.randrange(-12, 13), rng.randrange(-12, 13)] for _ in range(6)] for _ in range(10)
        ]
        for i, points in enumerate(cases):
            v, loc, d = geometry(points)
            for bits in (0, 5, 13):
                for k in (1, 2):
                    with self.subTest(case=i, bits=bits, multiplicity=k):
                        z = solve_paths(v, loc, v.index((0, 0)), bits, k)
                        verify_paths(z, points, d)
                        truth = exhaustive(v, loc, z["geometry"]["edge_units"], d)
                        self.assertEqual(
                            [[c for c, _ in p["best"]] for p in z["profiles"]],
                            [[c for c, _ in row[:k]] for row in truth],
                        )

    def test_single_cover_cannot_be_relabelled_twofold(self):
        points = [[1, 4], [2, -2], [4, 3], [5, 1], [7, 6], [9, 0], [11, 4]]
        v, loc, d = geometry(points)
        z = solve_paths(v, loc, v.index((0, 0)), 8, 1)
        z["multiplicity"] = 2
        with self.assertRaisesRegex(ValueError, "multiplicity cover"):
            verify_paths(z, points, d)

    def test_forged_attainment_and_duplicate_identity_rejected(self):
        points = [[1, 4], [2, -2], [4, 3], [5, 1], [7, 6], [9, 0], [11, 4]]
        v, loc, d = geometry(points)
        z = solve_paths(v, loc, v.index((0, 0)), 8, 2)
        row = next(s for r in z["roots"] for s in r["states"] if len(s["labels"]) >= 2)
        for change in ("duplicate", "cost", "count"):
            broken = copy.deepcopy(z)
            target = next(
                s for r in broken["roots"] for s in r["states"] if s["state"] == row["state"]
            )
            if change == "duplicate":
                target["labels"][1] = copy.deepcopy(target["labels"][0])
            elif change == "cost":
                target["labels"][0][2] += 1
            else:
                target["labels"][0][0] += 1
            with self.subTest(change=change), self.assertRaises(ValueError):
                verify_paths(broken, points, d)


if __name__ == "__main__":
    unittest.main()
