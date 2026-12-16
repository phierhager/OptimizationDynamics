"""Exact reference containment, canonical law preservation and cutoff tails."""

from __future__ import annotations

import copy
import json
import math
import random
import unittest
from fractions import Fraction as Q
from pathlib import Path

import dyadic_math
import numpy as np
from lazy_learning import run_implicit, sample_lazy, stats_init
from learning import loss_blob, make_losses, quantile_entry
from test_lazy import WordTape
from verify_codec import interval
from verify_hybrid import check_rounding_counterexample, cutoff_bounds, verify_case
from verify_lazy import canonical_numerator, cdf_enclosure, verify
from verify_learning import lower_hull


class DyadicTests(unittest.TestCase):
    def test_outward_cdf_contains_independent_reference(self) -> None:
        for z in (Q(0), Q(1, 10000), Q(-1, 3), Q(1, 2), Q(-16), Q(30), Q(64)):
            for order, work in ((1, 8), (8, 24), (12, 48), (16, 64)):
                lo, hi, witness = dyadic_math.sigmoid_dyadic(z, order, work)
                a, b = interval(z, order)
                self.assertLessEqual(lo, a)
                self.assertLessEqual(b, hi)
                self.assertEqual(cdf_enclosure(z, witness), (lo, hi))
                reduced, power = abs(z), 1
                while reduced > Q(1, 2):
                    reduced /= 2
                    power *= 2
                width_bound = power * reduced**order / (4 * math.factorial(order + 1))
                width_bound += Q(power * (order + 1) + 2, 2**work)
                self.assertLessEqual(hi - lo, width_bound)

    def test_canonical_coordinates_and_orders(self) -> None:
        rng = random.Random(20261230)
        for bits in (0, 1, 4, 6, 12, 24, 32):
            indices = list(range(2**bits)) if bits <= 6 else [0, 2**bits - 1]
            indices += [rng.randrange(2**bits) for _ in range(24)]
            for j in indices:
                numerator, witness = dyadic_math.quantile_entry(bits, j)
                self.assertEqual(numerator, quantile_entry(bits, j)[0])
                self.assertEqual(numerator, canonical_numerator(bits, j, witness["log_order"]))
        with self.assertRaises(ValueError):
            canonical_numerator(24, 100, 4)

    def test_cutoffs_preserve_every_small_full_word(self) -> None:
        values = [16, 0, 8, 24, 9, 0, 24, 32]
        cumulative = np.array(values, dtype=np.int64)
        cap = 5
        for cutoff in (0, 1, 3, 5):
            for j in range(2**cap):
                num = quantile_entry(cap, j)[0]
                action = max(
                    range(8),
                    key=lambda i: -Q(3, 8) * values[i] / 16 + i * Q(num, 2 ** (cap + 10)),
                )
                step = sample_lazy(
                    cumulative,
                    Q(3, 8),
                    16,
                    cap,
                    WordTape(j, cap),
                    stats_init(),
                    cutoff=cutoff,
                    entry=dyadic_math.quantile_entry,
                    bounds=dyadic_math.cdf_bounds,
                )
                self.assertEqual(step["action"], action)
                self.assertTrue(step["kind"] == "leaf" or step["depth"] <= cutoff)

    def test_cutoff_tail_budget_against_complete_trees(self) -> None:
        cap = 6
        values = [16, 0, 8, 24, 9, 0, 24, 32]
        support = len(lower_hull(values))
        for cutoff in (0, 1, 4, cap):
            depths = [
                sample_lazy(
                    np.array(values, dtype=np.int64),
                    Q(3, 8),
                    16,
                    cap,
                    WordTape(j, cap),
                    stats_init(),
                    cutoff=cutoff,
                    entry=dyadic_math.quantile_entry,
                    bounds=dyadic_math.cdf_bounds,
                )["depth"]
                for j in range(2**cap)
            ]
            bound = cutoff_bounds(cap, cutoff, support)
            self.assertLessEqual(Q(sum(depths), 2**cap), Q(bound["expected_requested_bits_upper"]))

    def test_eager_trajectories_match_and_hybrids_verify(self) -> None:
        for n in (16, 64):
            losses = make_losses("nonconvex_wells", n, 24, 20261230)
            data = loss_blob(losses) | {"scale": 16}
            actors = [
                run_implicit(losses, 16, Q(39, 128), 24, 14, lazy=False, arithmetic=a)
                for a in ("rational", "dyadic")
            ]
            self.assertEqual(actors[0]["action_packet_hex"], actors[1]["action_packet_hex"])
            for cutoff in (0, 1, 4, 24):
                actor = run_implicit(
                    losses, 16, Q(39, 128), 24, 14, lazy=True, cutoff=cutoff, arithmetic="dyadic"
                )
                verify(data, actor)

    def test_rejects_noncanonical_but_cdf_local_leaf(self) -> None:
        losses = make_losses("alternating_reverse", 16, 4, 14)
        actor = run_implicit(losses, 16, Q(1, 4), 24, 14, lazy=False, arithmetic="dyadic")
        bad = copy.deepcopy(actor)
        step = bad["trace"][0]
        step["numerator"] += 1
        z = Q(step["numerator"], 2**34)
        _, _, witness = dyadic_math.sigmoid_dyadic(z, 16, 64)
        step.update(witness)
        with self.assertRaisesRegex(ValueError, "canonical"):
            verify(loss_blob(losses) | {"scale": 16}, bad)

    def test_rejects_forged_dyadic_enclosure(self) -> None:
        _, _, witness = dyadic_math.sigmoid_dyadic(Q(1, 3), 12, 48)
        witness["dyadic"]["lower"] = witness["dyadic"]["upper"]
        with self.assertRaises(ValueError):
            cdf_enclosure(Q(1, 3), witness)

    def test_exact_fallback_at_a_canonical_rounding_boundary(self) -> None:
        # A bounded search found this case; no random search runs in the test.
        stats = {}
        value, witness = dyadic_math.canonical_coordinate(24, 13463174, stats)
        self.assertEqual(stats["log_exact_fallbacks"], 1)
        self.assertEqual(value, 24082563700)
        self.assertEqual(value, canonical_numerator(24, 13463174, witness["log_order"]))
        check_rounding_counterexample(
            {
                "bits": 24,
                "index": 13463174,
                "canonical_numerator": value,
                "correct_log_numerator": value + 1,
                "log_reference_order": 40,
                "eta": "2",
                "warmup_loss_gap": str(Q(2 * value + 1, 2**36)),
            }
        )

    def test_exact_reference_denominator_growth(self) -> None:
        for z in (Q(3, 2), Q(31, 8), Q(9, 2)):
            reduced, power = z, 1
            while reduced > Q(1, 2):
                reduced /= 2
                power *= 2
            p = reduced.denominator.bit_length() - 1
            for order in (1, 4, 8):
                factorial = math.factorial(order)
                valuation = (factorial & -factorial).bit_length() - 1
                exact_lower = interval(z, order)[0]
                exponent = power * (p * order + valuation)
                self.assertGreaterEqual(exact_lower.denominator.bit_length(), exponent + 1)
                lo, hi, _ = dyadic_math.sigmoid_dyadic(z, order, 32)
                self.assertLessEqual(max(lo.denominator, hi.denominator), 2**32)

    def test_cluster_bound_improves_dense_support_bound(self) -> None:
        # All eight quadratic sites are active, but their crossings cluster.
        n, cap, eta, scale = 8, 8, Q(1, 2**16), 16
        values = [i * i for i in range(n)]
        self.assertEqual(len(lower_hull(values)), n)
        span = eta * Q(n - 2, 2 * scale)
        depths = [
            sample_lazy(
                np.array(values, dtype=np.int64),
                eta,
                scale,
                cap,
                WordTape(j, cap),
                stats_init(),
                entry=dyadic_math.quantile_entry,
                bounds=dyadic_math.cdf_bounds,
            )["depth"]
            for j in range(2**cap)
        ]
        bound = cutoff_bounds(cap, cap, n, span)
        naive = cutoff_bounds(cap, cap, n)
        self.assertLessEqual(Q(sum(depths), 2**cap), Q(bound["expected_requested_bits_upper"]))
        self.assertLess(
            Q(bound["expected_requested_bits_upper"]), Q(naive["expected_requested_bits_upper"])
        )
        self.assertLess(Q(bound["expected_requested_bits_upper"]), Q(4))

    def test_bundle_rejects_forged_median_and_geometry(self) -> None:
        case = json.loads(
            (Path(__file__).parent / "results" / "hybrid_frontiers.json").read_text()
        )["cases"][0]
        verify_case(case, 24)
        bad = copy.deepcopy(case)
        bad["methods"]["dyadic_eager"]["online_seconds_median3"] += 1
        with self.assertRaises(ValueError):
            verify_case(bad, 24)
        bad = copy.deepcopy(case)
        bad["expected_policy_interval"]["round_geometry"][0]["boundary_span_upper"] = "1"
        with self.assertRaises(ValueError):
            verify_case(bad, 24)


if __name__ == "__main__":
    unittest.main()
