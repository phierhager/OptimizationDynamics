"""Tie, setup, identification, public causality and coverage for exported traces."""

from __future__ import annotations

import copy
import unittest

from verify_periodic_trace import geometric_information, replay_case, verify_artifact, verify_case


class PeriodicTraceTests(unittest.TestCase):
    def test_equal_comparison_histories_do_not_preserve_latent_seed_entropy(self) -> None:
        rows = [
            {
                "horizon": 1,
                "cell": cell,
                "first": True,
                "mode": 0,
                "losses": [-1],
                "final_score": -1,
                "mistakes": int(cell > 0),
            }
            for cell in (0, 1)
        ]
        replayed = {(1, row["cell"], True, 0): replay_case(row) for row in rows}
        profile = geometric_information(replayed, 1, True, 0)
        self.assertEqual(profile["history_entropy_bits"], "1")
        self.assertEqual(profile["capped_seed_entropy_bits"], "1")
        self.assertEqual(profile["infinite_seed_entropy_bits"], "3")
        self.assertEqual(profile["probability_no_action_change"], "1")

    def test_setup_overshoot_and_affine_reflection(self) -> None:
        for row in (
            {
                "horizon": 2,
                "cell": 0,
                "first": True,
                "mode": 1,
                "losses": [-1, -1],
                "final_score": -2,
                "mistakes": 1,
            },
            {
                "horizon": 2,
                "cell": 1,
                "first": False,
                "mode": 1,
                "losses": [1, 1],
                "final_score": 2,
                "mistakes": 1,
            },
            {
                "horizon": 3,
                "cell": 0,
                "first": False,
                "mode": 0,
                "losses": [1, -1, -1],
                "final_score": -1,
                "mistakes": 1,
            },
        ):
            self.assertEqual(verify_case(row), 1)

    def test_first_prediction_cannot_use_current_action(self) -> None:
        bad = {
            "horizon": 1,
            "cell": 1,
            "first": True,
            "mode": 0,
            "losses": [1],
            "final_score": 1,
            "mistakes": 0,
        }
        with self.assertRaisesRegex(ValueError, "public controller"):
            verify_case(bad)

    def test_identified_cell_controls_subsequent_predictions(self) -> None:
        bad = {
            "horizon": 3,
            "cell": 0,
            "first": True,
            "mode": 0,
            "losses": [-1, 1, 1],
            "final_score": 1,
            "mistakes": 1,
        }
        with self.assertRaisesRegex(ValueError, "public controller"):
            verify_case(bad)

    def test_forged_mistake_counter_is_rejected(self) -> None:
        bad = {
            "horizon": 2,
            "cell": 0,
            "first": True,
            "mode": 1,
            "losses": [-1, -1],
            "final_score": -2,
            "mistakes": 0,
        }
        with self.assertRaisesRegex(ValueError, "mistake count"):
            verify_case(bad)

    def test_incomplete_mixture_is_rejected(self) -> None:
        cases = [
            {
                "horizon": 1,
                "cell": cell,
                "first": first,
                "mode": mode,
                "losses": [-1 if first else 1],
                "final_score": -1 if first else 1,
                "mistakes": int(first != (cell <= 0)),
            }
            for cell in (0, 1)
            for first in (True, False)
            for mode in (0, 1)
        ]
        valid = {"protocol": "lean-periodic-controller-traces-v1", "horizons": [1], "cases": cases}
        self.assertEqual(verify_artifact(valid)["executions"], 8)
        bad = copy.deepcopy(valid)
        bad["cases"].pop()
        with self.assertRaisesRegex(ValueError, "coverage"):
            verify_artifact(bad)


if __name__ == "__main__":
    unittest.main()
