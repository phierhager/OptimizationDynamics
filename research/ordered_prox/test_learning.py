"""Independent checks of finite perturbations, exact decisions, and regret audits."""

from __future__ import annotations

import copy
import itertools
import math
import random
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q

from benchmark_learning import baseline, tree_action
from finite_lower import construct
from learning import build_table, log_interval, loss_blob, make_losses, run_scalar
from verify_finite_lower import verify as verify_lower
from verify_learning import audit, decisions, verify_table


class LearningTests(unittest.TestCase):
    def test_lower_adversary_replays_in_the_integer_actor(self) -> None:
        import numpy as np

        for bits in (0, 2, 4, 6):
            table = build_table(bits)
            law = tuple(
                (Q(z, 2 ** table["precision"]), Q(1, 2**bits)) for z in table["dyadic_numerators"]
            )
            adversary = construct(law, Q(1, 8), 256)
            losses = [tuple(map(Q, pair)) for pair in adversary["losses"]]
            scale = math.lcm(*(x.denominator for pair in losses for x in pair))
            self.assertLessEqual(scale, 65535)
            integer_losses = np.array(
                [[int(x * scale) for x in pair] for pair in losses], dtype=np.uint16
            )
            actor = run_scalar(integer_losses, scale, Q(1, 8), table, 12)
            checked = audit(loss_blob(integer_losses) | {"scale": scale}, actor, table)
            self.assertEqual(
                checked["expected_regret_exact"], verify_lower(adversary)["expected_regret_exact"]
            )

    def test_universal_finite_law_adversary(self) -> None:
        rng = random.Random(20261225)
        for _ in range(60):
            count = rng.randrange(1, 12)
            weights = [rng.randrange(1, 20) for _ in range(count)]
            total = sum(weights)
            law = tuple((Q(rng.randrange(-100, 101), 8), Q(w, total)) for w in weights)
            eta = Q(rng.randrange(1, 10), 8)
            for horizon in (4, 8, 32):
                verify_lower(construct(law, eta, horizon))

    def test_logarithm_enclosures(self) -> None:
        with localcontext() as ctx:
            ctx.prec = 100
            for x in (Q(1), Q(2), Q(1, 31), Q(31), Q(17, 9), Q(255, 257)):
                lo, hi = log_interval(x, 12)
                truth = (Decimal(x.numerator) / Decimal(x.denominator)).ln()
                self.assertLessEqual(Decimal(lo.numerator) / Decimal(lo.denominator), truth)
                self.assertLessEqual(truth, Decimal(hi.numerator) / Decimal(hi.denominator))

    def test_table_discrepancy_and_symmetry(self) -> None:
        for bits in (0, 1, 3, 6):
            table = build_table(bits)
            values, bound = verify_table(table)
            self.assertEqual(values, tuple(-x for x in reversed(values)))
            self.assertGreaterEqual(bound, Q(1, 2 * len(values)))
            self.assertEqual(bound / Q(1, 2 * len(values)), Q(129, 128))

    def test_hull_verifier_against_exhaustive_maximization(self) -> None:
        rng = random.Random(20261224)
        table = build_table(4)
        perturbations, _ = verify_table(table)
        for _ in range(60):
            values = [rng.randrange(-20, 21) for _ in range(17)]
            eta = Q(rng.randrange(1, 9), 8)
            expected = [
                max(range(17), key=lambda i, z=z: -eta * values[i] / 16 + i * z)
                for z in perturbations
            ]
            self.assertEqual(decisions(values, eta, 16, perturbations), expected)

    def test_exact_trajectory_and_expected_loss(self) -> None:
        table = build_table(3)
        perturbations, _ = verify_table(table)
        losses = make_losses("nonconvex_wells", 16, 20, 16)
        data = loss_blob(losses) | {"scale": 16}
        actor = run_scalar(losses, 16, Q(1, 4), table, 12)
        checked = audit(data, actor, table)
        cumulative = [0] * 16
        total = 0
        for loss in losses:
            for z in perturbations:
                a = max(range(16), key=lambda i, z=z: -Q(cumulative[i], 4 * 16) + i * z)
                total += int(loss[a])
            cumulative = [a + int(b) for a, b in zip(cumulative, loss, strict=True)]
        regret = Q(total, len(perturbations) * 16 * 15) - Q(min(cumulative), 16 * 15)
        self.assertEqual(Q(checked["expected_regret_exact"]), regret)

    def test_prefix_causality(self) -> None:
        table = build_table(2)
        losses = make_losses("rough_lipschitz", 16, 20, 12)
        altered = losses.copy()
        altered[10:] = 0
        a = run_scalar(losses, 16, Q(1, 8), table, 42)["actions"]
        b = run_scalar(altered, 16, Q(1, 8), table, 42)["actions"]
        self.assertEqual(a[:11], b[:11])

    def test_baselines_and_matched_wire_budget(self) -> None:
        losses = make_losses("alternating_linear", 16, 20, 1)
        table = build_table(3)
        expected_bits = run_scalar(losses, 16, Q(1, 4), table, 20261223)["action_packet_bits"]
        for name in ("hedge", "coarse_hedge", "hierarchical_hedge", "ftl"):
            result = baseline(losses, 16, 3, name, Q(1), audit_policy=True)
            plain = baseline(losses, 16, 3, name, Q(1), audit_policy=False)
            self.assertEqual(result["actions"], plain["actions"])
            self.assertEqual(result["action_packet_bits"], expected_bits)

    def test_adversarial_losses_small_exhaustive_cohort(self) -> None:
        table = build_table(2)
        import numpy as np

        for signs in itertools.product((0, 1), repeat=5):
            losses = np.array([[16 * s, 16 * (1 - s)] for s in signs], dtype=np.uint16)
            data = loss_blob(losses) | {"scale": 16}
            actor = run_scalar(losses, 16, Q(1, 2), table, 4)
            audit(data, actor, table)

    def test_float_tree_path_and_flat_cdf_need_not_agree(self) -> None:
        import numpy as np

        left = np.full(255, 0.5)
        left[0] = np.nextafter(0.5, 1.0)
        weights = np.ones(1)
        for level in range(8):
            segment = left[2**level - 1 : 2 ** (level + 1) - 1]
            weights = np.column_stack((weights * segment, weights * (1 - segment))).ravel()
        u = 56.5 / 64
        self.assertEqual(tree_action(left, u, 256), 226)
        self.assertEqual(int(np.searchsorted(np.cumsum(weights), u, side="right")), 225)

    def test_tampering_and_overflow(self) -> None:
        table = build_table(2)
        bad = copy.deepcopy(table)
        bad["dyadic_numerators"][0] += 2 ** table["precision"]
        with self.assertRaises(ValueError):
            verify_table(bad)
        losses = make_losses("rough_lipschitz", 16, 20, 12)
        data = loss_blob(losses) | {"scale": 16}
        actor = run_scalar(losses, 16, Q(1, 8), table, 42)
        bad = copy.deepcopy(actor)
        bad["actions"][0] = 7
        with self.assertRaises(ValueError):
            audit(data, bad, table)
        with self.assertRaises(OverflowError):
            run_scalar(losses, 16, Q(2**63), table, 42)


if __name__ == "__main__":
    unittest.main()
