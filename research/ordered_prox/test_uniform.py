"""Exhaustive small-word tests of exact uniform policies and bit-depth certificates."""

from __future__ import annotations

import copy
import random
import unittest
from fractions import Fraction as Q

import numpy as np
from learning import loss_blob, pack_actions
from test_lazy import WordTape
from uniform_learning import horizon_rate, run_uniform, sample_count
from verify_uniform import count_at, expected_policy, verify


class UniformTests(unittest.TestCase):
    def test_atom_counts_include_ties(self) -> None:
        for cap in range(6):
            size = 2**cap
            self.assertEqual(count_at(Q(-2), cap), 0)
            self.assertEqual(count_at(Q(2), cap), size)
            for j in range(size):
                z = Q(2 * j + 1 - size, size)
                self.assertEqual(count_at(z, cap), j + 1)
                self.assertEqual(count_at(z - Q(1, 2 * size), cap), j)

    def test_all_binary_words_have_minimal_prefix_depth(self) -> None:
        for cap in range(6):
            size = 2**cap
            for count in range(size + 1):
                total = 0
                for j in range(size):
                    action, depth, prefix = sample_count(cap, count, WordTape(j, cap))
                    self.assertEqual(action, int(j >= count))
                    self.assertEqual(prefix, j >> (cap - depth))
                    if depth:
                        parent, width = prefix // 2, 2 ** (cap - depth + 1)
                        self.assertTrue(parent * width < count < (parent + 1) * width)
                    total += depth
                if 0 < count < size:
                    trailing = (count & -count).bit_length() - 1
                    d = cap - trailing
                    self.assertEqual(Q(total, size), 2 - Q(1, 2 ** (d - 1)))
                else:
                    self.assertEqual(total, 0)

    def test_public_dyadic_rate_needs_no_loss_data(self) -> None:
        for t in (1, 2, 3, 4, 17, 64, 256, 4096):
            eta = horizon_rate(t)
            self.assertLessEqual(eta * eta * t, 1)
            self.assertGreaterEqual(4 * eta * eta * t, 1)

    def test_cell_and_binary_paths_match_with_same_bitstream(self) -> None:
        rng = random.Random(118)
        losses = np.array(
            [[rng.randrange(17), rng.randrange(17)] for _ in range(48)], dtype=np.uint64
        )
        data = loss_blob(losses) | {"scale": 16}
        for cap in (0, 1, 5, 24):
            for seed in range(12):
                a = run_uniform(losses, 16, Q(3, 10), cap, seed, mode="cell")
                b = run_uniform(losses, 16, Q(3, 10), cap, seed, mode="binary")
                self.assertEqual(a["trace"], b["trace"])
                self.assertEqual(a["action_packet_hex"], b["action_packet_hex"])
                verify(data, a)
                verify(data, b)

    def test_full_policy_and_expected_bits_match_exhaustive_enumeration(self) -> None:
        rng = random.Random(480)
        rows = []
        for _ in range(7):
            row = [rng.randrange(8)]
            for _ in range(7):
                row.append(max(0, min(49, row[-1] + rng.randrange(-7, 8))))
            rows.append(row)
        losses = np.array(rows, dtype=np.uint16)
        data, eta = loss_blob(losses) | {"scale": 7}, Q(3, 10)
        for cap in range(5):
            result = expected_policy(data, eta, cap)
            size, cumulative, expected, bits = 2**cap, [0] * 8, Q(0), Q(0)
            for row in rows:
                policy = [
                    max(
                        range(8),
                        key=lambda i, j=j: (
                            -eta * Q(cumulative[i], 7) + i * Q(2 * j + 1 - size, size)
                        ),
                    )
                    for j in range(size)
                ]
                expected += Q(sum(row[i] for i in policy), size)
                for j in range(size):
                    for depth in range(cap + 1):
                        width = 2 ** (cap - depth)
                        start = (j // width) * width
                        if len(set(policy[start : start + width])) == 1:
                            bits += Q(depth, size)
                            break
                cumulative = [a + b for a, b in zip(cumulative, row, strict=True)]
            self.assertEqual(Q(result["expected_regret_exact"]), (expected - min(cumulative)) / 49)
            self.assertEqual(Q(result["optimal_prefix_expected_total_bits"]), bits)
            for mode in ("eager", "cell", "shared"):
                verify(data, run_uniform(losses, 7, eta, cap, 44, mode=mode))

    def test_uint64_and_bigint_fallback(self) -> None:
        losses = np.array([[0, 1, 2], [2, 1, 0], [1, 0, 1]], dtype=np.uint64)
        data = loss_blob(losses) | {"scale": 1}
        for mode in ("eager", "cell", "shared"):
            a = run_uniform(losses, 1, Q(2**90, 3), 24, 21, mode=mode)
            b = run_uniform(losses.astype(np.int64), 1, Q(2**90, 3), 24, 21, mode=mode)
            self.assertEqual(a, b)
            self.assertFalse(a["numpy_int64_scores"])
            verify(data, a)

    def test_valid_but_late_prefix_is_rejected(self) -> None:
        losses = np.array([[0, 1]], dtype=np.uint16)
        data = loss_blob(losses) | {"scale": 1}
        actor = run_uniform(losses, 1, Q(1, 2), 3, 19, mode="cell")
        self.assertEqual(actor["trace"][0]["depth"], 1)
        bad = copy.deepcopy(actor)
        bad["trace"][0]["depth"] = 2
        bad["trace"][0]["prefix"] = random.Random(19).getrandbits(64) >> 62
        with self.assertRaisesRegex(ValueError, "first pure prefix"):
            verify(data, bad)

    def test_forged_action_and_resource_count_are_rejected(self) -> None:
        losses = np.array([[0, 1]], dtype=np.uint16)
        data = loss_blob(losses) | {"scale": 1}
        actor = run_uniform(losses, 1, Q(1, 2), 24, 11)
        bad = copy.deepcopy(actor)
        bad["requested_bits"] -= 1
        with self.assertRaisesRegex(ValueError, "resource counters"):
            verify(data, bad)
        bad = copy.deepcopy(actor)
        other = 1 - actor["trace"][0]["action"]
        bad["trace"][0]["action"] = other
        bad["action_packet_hex"] = pack_actions([other], 2).hex()
        with self.assertRaisesRegex(ValueError, "not pure"):
            verify(data, bad)


if __name__ == "__main__":
    unittest.main()
