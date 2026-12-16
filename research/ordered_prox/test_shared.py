"""Semantic and adversarial checks for one-time scalar FPL."""

from __future__ import annotations

import copy
import json
import random
import unittest
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from learning import loss_blob, pack_actions, quantile_entry
from shared_learning import run_shared
from verify_adaptive_attack import verify_case as verify_attack
from verify_shared import verify, verify_case


class SharedPolicyTests(unittest.TestCase):
    def test_all_small_words_and_oblivious_expectation(self) -> None:
        bits, eta = 4, Q(3, 8)
        seeds = {}
        for seed in range(4096):
            seeds.setdefault(random.Random(seed).getrandbits(64) >> (64 - bits), seed)
        self.assertEqual(len(seeds), 2**bits)
        losses = np.array([[0, 1], [1, 0], [1, 0], [0, 1], [0, 1], [0, 0]], dtype=np.uint16)
        data = loss_blob(losses) | {"scale": 1}
        sites = [Q(quantile_entry(bits, j)[0], 2 ** (bits + 10)) for j in range(2**bits)]
        mean = Q(0)
        for j, seed in seeds.items():
            actor = run_shared(losses, 1, eta, bits, seed, arithmetic="dyadic")
            audit = verify(data, actor)
            self.assertEqual(actor["quantile"]["prefix"], j)
            self.assertEqual(actor["requested_bits"], bits)
            mean += Q(audit["realized_regret_exact"]) / 2**bits
        cumulative, expected = [0, 0], Q(0)
        for row in losses:
            p = Q(sum(z <= eta * (cumulative[1] - cumulative[0]) for z in sites), len(sites))
            expected += p * int(row[0]) + (1 - p) * int(row[1])
            cumulative = [a + int(b) for a, b in zip(cumulative, row, strict=True)]
        self.assertEqual(mean, expected - min(cumulative))

    def test_integer_overflow_fallback_and_uint64(self) -> None:
        losses = np.array([[0, 1, 2], [2, 1, 0], [1, 0, 1]], dtype=np.uint64)
        eta = Q(2**90, 3)
        data = loss_blob(losses) | {"scale": 1}
        actor = run_shared(losses, 1, eta, 6, 9, arithmetic="dyadic")
        verify(data, actor)
        self.assertEqual(actor["stats"]["bigint_argmax_fallbacks"], 3)
        signed = run_shared(losses.astype(np.int64), 1, eta, 6, 9, arithmetic="dyadic")
        self.assertEqual(actor, signed)

    def test_rejects_resampling_and_corrupt_actions_or_quantiles(self) -> None:
        losses = np.array([[0, 1], [1, 0], [0, 1]], dtype=np.uint16)
        data = loss_blob(losses) | {"scale": 1}
        actor = run_shared(losses, 1, Q(1, 2), 6, 13, arithmetic="dyadic")
        bad = copy.deepcopy(actor)
        bad["requested_bits"] *= 3
        with self.assertRaisesRegex(ValueError, "one-time randomness"):
            verify(data, bad)
        bad = copy.deepcopy(actor)
        bad["quantile"]["numerator"] += 1
        with self.assertRaisesRegex(ValueError, "canonical"):
            verify(data, bad)
        bad = copy.deepcopy(actor)
        raw = bytes.fromhex(actor["action_packet_hex"])
        first = int.from_bytes(raw[12:14], "big")
        # A valid checksum cannot rescue an incorrect exact score comparison.
        bad["action_packet_hex"] = pack_actions([1 - first, first, first], 2).hex()
        with self.assertRaisesRegex(ValueError, "exact score maximum"):
            verify(data, bad)

    def test_invalid_inputs_are_rejected(self) -> None:
        for loss in (np.array([[0.5, 1.0]]), np.array([[-1, 0]]), np.array([[0, 2]])):
            with self.assertRaises(ValueError):
                run_shared(loss, 1, Q(1, 2), 6, 0, arithmetic="dyadic")
        valid = np.array([[0, 1]], dtype=np.uint16)
        actor = run_shared(valid, 1, Q(1, 2), 6, 0, arithmetic="dyadic")
        out_of_range = loss_blob(np.array([[0, 2]], dtype=np.uint16)) | {"scale": 1}
        with self.assertRaisesRegex(ValueError, "input loss scale or range"):
            verify(out_of_range, actor)


class SharedAttackTests(unittest.TestCase):
    def setUp(self) -> None:
        self.cases = json.loads(
            (Path(__file__).parent / "results" / "shared_adaptive_attack.json").read_text()
        )["cases"]

    def test_every_atom_and_fresh_feedback_history(self) -> None:
        for case in self.cases:
            checked = verify_attack(case)
            self.assertEqual(checked["fresh_probability_sum"], "1")
            self.assertGreater(
                Q(checked["shared_expected_regret"]), 10 * Q(checked["fresh_expected_regret"])
            )

    def test_noncausal_or_incorrect_feedback_is_rejected(self) -> None:
        bad = copy.deepcopy(self.cases[0])
        history = bad["shared_paths"][0]["history"]
        bad["shared_paths"][0]["history"] = ("0" if history[0] == "1" else "1") + history[1:]
        with self.assertRaisesRegex(ValueError, "observed past action"):
            verify_attack(bad)

    def test_fresh_comparator_and_tree_expectation_are_checked(self) -> None:
        bad = copy.deepcopy(self.cases[0])
        bad["fresh_expected_regret"] = str(Q(bad["fresh_expected_regret"]) + Q(1, 2))
        with self.assertRaisesRegex(ValueError, "causal fresh-noise expectation"):
            verify_attack(bad)


class SharedArtifactTests(unittest.TestCase):
    def test_complete_repeated_job_and_bit_contract(self) -> None:
        path = Path(__file__).parent / "results" / "shared_frontiers.json"
        case = json.loads(path.read_text())["cases"][0]
        verify_case(case, 24)
        bad = copy.deepcopy(case)
        bad["methods"]["shared"]["cold_runs3"][1]["worker"]["budgets"]["requested_total"] *= 64
        with self.assertRaisesRegex(ValueError, "resource certificates"):
            verify_case(bad, 24)


if __name__ == "__main__":
    unittest.main()
