"""Exact ties, public descent, counterfactual cut certificates and forgeries."""

from __future__ import annotations

import copy
import unittest
from fractions import Fraction as Q
from itertools import product

from expert_tracking import execute, predict
from learning import pack_actions
from verify_expert_tracking import verify_case, verify_execution


class ExpertTrackingTests(unittest.TestCase):
    def test_exhaustive_small_tied_and_fractional_offsets(self) -> None:
        for n in (2, 3):
            for vector in product((Q(-1, 3), Q(0), Q(1, 3)), repeat=n):
                case = {
                    "experts": n,
                    "horizon": 24,
                    "private_offsets": list(map(str, vector)),
                    "executions": [execute(list(vector), 24, first) for first in range(n)],
                }
                verify_case(case)

    def test_public_predictor_has_no_offset_argument(self) -> None:
        costs = [1, 0, 0]
        knowledge = {(0, 1): (0, 1, 1)}
        self.assertEqual(predict(costs, knowledge, 0, 0), 1)

    def test_far_private_offsets_require_no_numeric_knowledge_in_controller(self) -> None:
        vector = [Q(10**100), Q(-(10**100)), Q(0)]
        row = execute(vector, 32, 1)
        case = {"experts": 3, "horizon": 32, "private_offsets": list(map(str, vector))}
        result = verify_execution(case, row)
        self.assertEqual(result["mistakes"], 1)
        self.assertEqual(result["regret"], 31)

    def test_first_prediction_cannot_use_current_action(self) -> None:
        case = {"experts": 3, "horizon": 8, "private_offsets": ["0", "0", "0"]}
        row = execute([Q(0)] * 3, 8, 0)
        payload = bytes.fromhex(row["loss_index_packet_hex"])
        indices = [int.from_bytes(payload[12 + 2 * t : 14 + 2 * t], "big") for t in range(8)]
        indices[0] = 1
        bad = copy.deepcopy(row)
        packet = pack_actions(indices, 3)
        bad["loss_index_packet_hex"] = packet.hex()
        with self.assertRaisesRegex(ValueError, "public initial choice"):
            verify_execution(case, bad)

    def test_actual_comparator_summary_is_checked(self) -> None:
        case = {"experts": 3, "horizon": 16, "private_offsets": ["0", "1/3", "-1/3"]}
        row = execute([Q(0), Q(1, 3), Q(-1, 3)], 16, 0)
        row["regret"] += 1
        with self.assertRaisesRegex(ValueError, "comparator summary"):
            verify_execution(case, row)


if __name__ == "__main__":
    unittest.main()
