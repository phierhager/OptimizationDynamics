"""Independent subset, arithmetic-family and certificate-admission tests."""

from __future__ import annotations

import copy
import gzip
import itertools
import json
import math
import random
import unittest
from fractions import Fraction as Q
from pathlib import Path

from audit_resources import audit_ledger
from placements import integral_circle, pell_polygon
from precision_oracle import solve
from verify_precision import CHECKER, verify


def sqrt_interval(value: Q) -> tuple[Q, Q]:
    numerator, denominator = math.isqrt(value.numerator), math.isqrt(value.denominator)
    if numerator**2 == value.numerator and denominator**2 == value.denominator:
        exact = Q(numerator, denominator)
        return exact, exact
    scale = 1 << 256
    floor = math.isqrt(value.numerator * scale * scale // value.denominator)
    return Q(floor, scale), Q(floor + 1, scale)


def subset_bounds(instance: dict) -> list[tuple[Q, Q]]:
    anchor = tuple(Q(v) for v in instance["anchor"])
    points = [tuple(Q(v) for v in row) for row in instance["points"]]
    vertices = sorted({anchor, *points})
    lower, upper = [None] * (len(points) + 1), [None] * (len(points) + 1)
    for k in range(len(points) + 1):
        for chosen in itertools.combinations(range(len(points)), k):
            support = [vertices.index(anchor), *(vertices.index(points[i]) for i in chosen)]
            hull = CHECKER.hull(vertices, support)
            lo, hi = Q(), Q()
            if len(hull) > 1:
                for u, v in zip(hull, hull[1:] + hull[:1], strict=True):
                    square = sum((vertices[u][j] - vertices[v][j]) ** 2 for j in (0, 1))
                    a, b = sqrt_interval(square)
                    lo, hi = lo + a / 2, hi + b / 2
            lower[k] = lo if lower[k] is None else min(lower[k], lo)
            upper[k] = hi if upper[k] is None else min(upper[k], hi)
    return list(zip(lower, upper, strict=True))


class PrecisionTests(unittest.TestCase):
    def test_all_quotas_against_independent_subsets(self):
        rng = random.Random(2618)
        for index in range(12):
            points = [
                [str(Q(rng.randrange(-5, 6), 3)), str(Q(rng.randrange(-5, 6), 3))] for _ in range(7)
            ]
            instance = {"name": f"small-{index}", "anchor": ["0", "0"], "points": points}
            truth = subset_bounds(instance)
            for method in ("uniform", "witness"):
                certificate = solve(instance, Q(1, 128), method)
                verify(certificate)
                profiles = certificate["attempts"][-1]["profiles"]
                for quota, (lower, upper) in enumerate(truth):
                    row = next(row for row in profiles if row["up_to"] >= quota)
                    self.assertLessEqual(Q(row["lower"]), lower)
                    self.assertLessEqual(upper, Q(row["upper"]))

    def test_zero_precision_on_integral_gaussian_circles(self):
        for factors in (1, 2, 3, 4, 5):
            instance = integral_circle(factors)
            certificate = solve(instance, Q(), "witness")
            audit = verify(certificate)
            self.assertEqual(audit["extra_edge_bits"], 0)
            self.assertEqual(audit["oracle_queries"], 1)
            self.assertEqual(audit["max_interval_width"], "0")
            self.assertEqual(certificate["normalization"]["kind"], "exact-distance")
            self.assertGreater(audit["normalized_coordinate_bits"], 0)

    def test_unused_irrational_edges_do_not_prevent_an_exact_frontier(self):
        instance = {
            "name": "mixed-right-triangle",
            "anchor": ["0", "0"],
            "points": [["1", "0"], ["3", "0"], ["0", "4"]],
        }
        self.assertNotEqual(math.isqrt(17) ** 2, 17)
        certificate = solve(instance, Q(), "witness")
        self.assertEqual(verify(certificate)["max_interval_width"], "0")
        self.assertEqual(certificate["normalization"]["kind"], "exact-coordinates")
        profiles = certificate["attempts"][-1]["profiles"]
        self.assertEqual([Q(row["lower"]) for row in profiles], [0, 1, 3, 6])

    def test_nonzero_exact_rational_coordinate_scale_is_charged(self):
        instance = integral_circle(2)
        instance["anchor"] = [str(Q(v) / 7) for v in instance["anchor"]]
        instance["points"] = [[str(Q(v) / 7) for v in row] for row in instance["points"]]
        certificate = solve(instance, Q(), "witness")
        self.assertEqual(verify(certificate)["coordinate_scale_bits"], 3)
        self.assertEqual(certificate["normalization"]["scale"], 7)
        for quota, (_, upper) in enumerate(subset_bounds(instance)):
            row = next(
                row for row in certificate["attempts"][-1]["profiles"] if row["up_to"] >= quota
            )
            self.assertEqual(Q(row["lower"]), upper)

    def test_pell_rounding_loss_is_near_the_uniform_edge_budget(self):
        for size, precision in ((0, 0), (1, 3), (2, 7)):
            record = pell_polygon(size, precision)
            parameters = record["parameters"]
            x, y, kappa = parameters["X"], parameters["Y"], parameters["kappa"]
            self.assertEqual(x * x - 2 * y * y, 1)
            self.assertEqual(math.isqrt(2 * (kappa * y) ** 2), kappa * x - 1)
            lo, hi = sqrt_interval(Q(2 * (kappa * y) ** 2))
            self.assertGreater(lo - (kappa * x - 1), 1 - Q(parameters["eta"]))
            self.assertLess(hi - (kappa * x - 1), 1)
            points = [
                (Q(), Q()),
                *(tuple(Q(v) for v in row) for row in record["instance"]["points"]),
            ]
            # The actual generated coordinates, including its translated anchor,
            # are checked separately for convexity and their common edge norm.
            actual = [tuple(Q(v) for v in record["instance"]["anchor"])] + points[1:]
            vertices = sorted(set(actual))
            hull = CHECKER.hull(vertices, list(range(len(vertices))))
            self.assertEqual(len(hull), 8 * size + 4)
            expected = Q(2 * 5 ** (2 * size) * y * y)
            for u, v in zip(hull, hull[1:] + hull[:1], strict=True):
                self.assertEqual(
                    sum((vertices[u][j] - vertices[v][j]) ** 2 for j in (0, 1)), expected
                )

    def test_failed_initial_query_is_retained_and_charged(self):
        instance = pell_polygon(1, 5)["instance"]
        uniform = solve(instance, Q(1, 64), "uniform")
        witness = solve(instance, Q(1, 64), "witness")
        a, b = verify(uniform), verify(witness)
        self.assertEqual(b["oracle_queries"], 2)
        self.assertEqual(a["extra_edge_bits"], b["extra_edge_bits"])
        self.assertGreater(b["count_labels_all_attempts"], a["count_labels_all_attempts"])
        broken = copy.deepcopy(witness)
        broken["attempts"].pop(0)
        with self.assertRaises(ValueError):
            verify(broken)

    def test_certificate_mutations_are_rejected(self):
        instance = pell_polygon(0, 2)["instance"]
        certificate = solve(instance, Q(1, 32), "witness")
        mutations = []
        a = copy.deepcopy(certificate)
        a["attempts"][-1]["profiles"][-1]["irrational_edges"] = 0
        mutations.append(a)
        a = copy.deepcopy(certificate)
        a["attempts"][-1]["profiles"][-1]["upper"] = "0"
        mutations.append(a)
        a = copy.deepcopy(certificate)
        a["normalization"]["sites"][0][0] += 1
        mutations.append(a)
        a = copy.deepcopy(certificate)
        a["attempts"][-1]["inner"]["grid"]["edge_units"][0][1] += 1
        mutations.append(a)
        a = copy.deepcopy(certificate)
        a["resources"]["count_labels_all_attempts"] -= 1
        mutations.append(a)
        for broken in mutations:
            with self.assertRaises(ValueError):
                verify(broken)

    def test_coincident_receivers_and_exact_mode_rejection(self):
        instance = {
            "name": "coincident",
            "anchor": ["2/7", "-3/5"],
            "points": [["2/7", "-3/5"]] * 5,
        }
        for method in ("uniform", "witness"):
            self.assertEqual(verify(solve(instance, Q(), method))["quotas_certified"], 6)
        nonexact = {"name": "irrational-segment", "anchor": ["0", "0"], "points": [["1", "1"]]}
        with self.assertRaises(ValueError):
            solve(nonexact, Q(), "witness")

    def test_precision_cap_rejects_before_an_unbounded_refinement_loop(self):
        instance = {"name": "high-precision-segment", "anchor": ["0", "0"], "points": [["1", "1"]]}
        for method in ("uniform", "witness"):
            with self.assertRaises(ValueError):
                solve(instance, Q(1, 1 << 256), method)

    def test_saved_resource_source_and_clock_forgeries_are_rejected(self):
        path = Path(__file__).resolve().parent / "results" / "arithmetic_resources.json.gz"
        ledger = json.loads(gzip.decompress(path.read_bytes()))
        broken = copy.deepcopy(ledger)
        name = next(iter(broken["implementation_sha256"]))
        broken["implementation_sha256"][name] = "0" * 64
        with self.assertRaises(ValueError):
            audit_ledger(broken)
        ledger["measurements"][0]["configurations"]["uniform"]["runs3"][0]["wall_seconds"] = -1
        with self.assertRaises(ValueError):
            audit_ledger(ledger)


if __name__ == "__main__":
    unittest.main()
