"""Exhaustive capped-policy equivalence and independent numerical certificates."""

from __future__ import annotations

import copy
import json
import random
import unittest
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

import numpy as np
from lazy_learning import BitReservoir, exact_argmax, run_implicit, sample_lazy, stats_init
from learning import build_table, loss_blob, make_losses, quantile_entry
from verify_lazy import expected_regret_interval, query_interval, verify, verify_case
from verify_learning import lower_hull


class WordTape:
    """Reveal only a requested prefix of a predetermined full word for testing."""

    def __init__(self, value: int, width: int):
        self.value, self.remaining = value, width

    def getrandbits(self, count: int) -> int:
        if count > self.remaining:
            raise AssertionError("read past the cap")
        self.remaining -= count
        return (self.value >> self.remaining) & (2**count - 1)


class LazyTests(unittest.TestCase):
    def test_literal_and_implicit_entries_match(self) -> None:
        for bits in (0, 1, 4, 6):
            table = build_table(bits)
            for j in range(2**bits):
                self.assertEqual(
                    quantile_entry(bits, j),
                    (table["dyadic_numerators"][j], table["sigmoid_orders"][j]),
                )
        for bits, j in ((24, 0), (24, 2**24 - 1), (32, 2**31)):
            k, _ = quantile_entry(bits, j)
            self.assertIsInstance(k, int)
        # Compare with the pre-refactor, saved cycle-4 table as well as the
        # literal constructor, which now delegates to the implicit routine.
        fixture = json.loads(
            (Path(__file__).parent / "results" / "learning_frontiers.json").read_text()
        )["table"]
        self.assertEqual(build_table(fixture["random_bits"]), fixture)

    def test_reservoir_reuses_backend_padding(self) -> None:
        source = BitReservoir(14)
        rng = random.Random(14)
        expected = "".join(format(rng.getrandbits(64), "064b") for _ in range(3))
        actual = "".join(format(source.getrandbits(b), f"0{b}b") for b in (3, 24, 1, 64, 17))
        self.assertEqual(actual, expected[:109])
        self.assertEqual(source.requested, 109)
        self.assertEqual(source.generated, 128)

    def test_all_words_match_exact_finite_policy(self) -> None:
        rng = random.Random(20261227)
        for n in (2, 5, 16):
            cumulative = np.array([rng.randrange(100) for _ in range(n)], dtype=np.int64)
            for cap in (2, 5):
                for j in range(2**cap):
                    numerator, _ = quantile_entry(cap, j)
                    expected = max(
                        range(n),
                        key=lambda i: (
                            -Q(3, 8) * int(cumulative[i]) / 16 + i * Q(numerator, 2 ** (cap + 10))
                        ),
                    )
                    for rounded in (False, True):
                        step = sample_lazy(
                            cumulative,
                            Q(3, 8),
                            16,
                            cap,
                            WordTape(j, cap),
                            stats_init(),
                            rounded=rounded,
                        )
                        self.assertEqual(step["action"], expected)
        # A finite-law atom can coincide exactly with a score crossing.
        numerator, _ = quantile_entry(3, 4)
        step = sample_lazy(
            np.arange(4, dtype=np.int64),
            Q(numerator, 2**13),
            1,
            3,
            WordTape(4, 3),
            stats_init(),
        )
        self.assertEqual(step["action"], 0)

    def test_exact_depth_tail_bound_on_small_complete_trees(self) -> None:
        cap = 7
        for values in ([0] * 8, [16, 0, 8, 24, 9, 0, 24, 32], [i * i for i in range(8)]):
            cumulative = np.array(values, dtype=np.int64)
            support = len(lower_hull(values))
            depths = [
                sample_lazy(cumulative, Q(3, 8), 16, cap, WordTape(j, cap), stats_init())["depth"]
                for j in range(2**cap)
            ]
            for depth in range(1, cap):
                self.assertLessEqual(
                    sum(d > depth for d in depths),
                    min(2**cap, 3 * (support - 1) * 2 ** (cap - depth)),
                )

    def test_wrong_float_proposals_are_rejected(self) -> None:
        cumulative = np.array([30, 0, 20, 40], dtype=np.int64)
        stats = stats_init()
        with patch("lazy_learning.propose_float", return_value=0):
            step = sample_lazy(cumulative, Q(1), 16, 8, WordTape(250, 8), stats)
        numerator, _ = quantile_entry(8, 250)
        expected = exact_argmax(cumulative, Q(1), 16, numerator, 18, stats_init())
        self.assertEqual(step["action"], expected)
        self.assertGreater(stats["exact_proposal_fallbacks"], 0)

    def test_prefix_certificates_and_causality(self) -> None:
        losses = make_losses("nonconvex_wells", 16, 24, 14)
        data = loss_blob(losses) | {"scale": 16}
        for lazy, rounded in ((False, False), (True, False), (True, True)):
            actor = run_implicit(losses, 16, Q(37, 128), 24, 17, lazy=lazy, rounded=rounded)
            checked = verify(data, actor)
            self.assertTrue(checked["all_prefixes_certified"])
            altered = losses.copy()
            altered[12:] = 0
            other = run_implicit(altered, 16, Q(37, 128), 24, 17, lazy=lazy, rounded=rounded)
            self.assertEqual(actor["trace"][:13], other["trace"][:13])

    def test_expected_policy_interval_contains_full_enumeration(self) -> None:
        losses = make_losses("rough_lipschitz", 16, 12, 14)
        data = loss_blob(losses) | {"scale": 16}
        eta, cap = Q(1, 4), 5
        bounds = expected_regret_interval(data, eta, cap)
        cumulative = [0] * 16
        total = 0
        for row in losses:
            for j in range(2**cap):
                numerator, _ = quantile_entry(cap, j)
                a = max(
                    range(16),
                    key=lambda i: -eta * cumulative[i] / 16 + i * Q(numerator, 2 ** (cap + 10)),
                )
                total += int(row[a])
            cumulative = [a + int(b) for a, b in zip(cumulative, row, strict=True)]
        actual = Q(total, 2**cap * 16 * 15) - Q(min(cumulative), 16 * 15)
        self.assertLessEqual(Q(bounds["expected_regret_lower"]), actual)
        self.assertLessEqual(actual, Q(bounds["expected_regret_upper"]))

    def test_tampering_and_precision_radius(self) -> None:
        losses = make_losses("alternating_reverse", 16, 12, 14)
        data = loss_blob(losses) | {"scale": 16}
        actor = run_implicit(losses, 16, Q(37, 128), 24, 17, lazy=True)
        bad = copy.deepcopy(actor)
        bad["trace"][0]["action"] = 7
        with self.assertRaises(ValueError):
            verify(data, bad)
        bad = copy.deepcopy(actor)
        bad["requested_bits"] += 1
        with self.assertRaises(ValueError):
            verify(data, bad)
        with self.assertRaises(ValueError):
            query_interval(Q(1), {"precision": 2, "numerator": 0, "order": 0}, 1)
        # Four guard bits can spend the entire width allowance on input
        # rounding at a tie, leaving no room for any finite series remainder.
        with self.assertRaises(ValueError):
            query_interval(Q(3, 64), {"precision": 5, "numerator": 2, "order": 8}, 1)

    def test_big_integer_fallback_includes_zero_state(self) -> None:
        stats = stats_init()
        result = exact_argmax(np.zeros(4, dtype=np.int64), Q(2**100), 16, 1, 10, stats)
        self.assertEqual(result, 3)
        self.assertEqual(stats["bigint_argmax_fallbacks"], 1)

    def test_loss_denominator_can_exceed_uint16_range(self) -> None:
        losses = np.array([[i * i for i in range(256)]], dtype=np.uint16)
        actor = run_implicit(losses, 510, Q(1, 4), 24, 17, lazy=True)
        verify(loss_blob(losses) | {"scale": 510}, actor)

    def test_uint64_losses_keep_exact_signed_state(self) -> None:
        losses = make_losses("nonconvex_wells", 16, 8, 14)
        narrow = run_implicit(losses, 16, Q(1, 4), 24, 17, lazy=True)
        wide = run_implicit(losses.astype(np.uint64), 16, Q(1, 4), 24, 17, lazy=True)
        self.assertEqual(narrow, wide)
        verify(loss_blob(losses) | {"scale": 16}, wide)

    def test_bundle_rejects_mismatched_policy_and_mean_bits(self) -> None:
        case = json.loads((Path(__file__).parent / "results" / "lazy_frontiers.json").read_text())[
            "cases"
        ][0]
        verify_case(case, 24)
        bad = copy.deepcopy(case)
        bad["eta"] = "1/4"
        with self.assertRaises(ValueError):
            verify_case(bad, 24)
        bad = copy.deepcopy(case)
        bad["methods"]["lazy_rounded"]["mean_requested_bits_per_round"] = 1
        with self.assertRaises(ValueError):
            verify_case(bad, 24)


if __name__ == "__main__":
    unittest.main()
