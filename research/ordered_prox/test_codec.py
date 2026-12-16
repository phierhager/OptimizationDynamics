"""Finite-output tests independent of the earlier ideal-sigmoid certificates."""

from __future__ import annotations

import copy
import hashlib
import itertools
import random
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import pairwise

from benchmark import make_case
from benchmark_codec import objective_gap
from codec import (
    decode,
    encode_rational,
    logistic_interval,
    plan_bits,
    plan_bits_heap,
    quantize_logit,
    square_odds,
)
from prox import OrderedProblem, expand, pool
from verify_codec import interval, verify
from wire import HEADER, pack


def dec(x: Q) -> Decimal:
    """Convert a rational under the caller's decimal precision context."""
    return Decimal(x.numerator) / Decimal(x.denominator)


class RationalCodecTests(unittest.TestCase):
    def test_exact_transcendental_enclosures(self) -> None:
        with localcontext() as ctx:
            ctx.prec = 110
            for z in (Q(0), Q(1, 1000), Q(1, 2), Q(2), Q(20), Q(-2), Q(-20)):
                for order in (8, 12, 16):
                    lo, hi = logistic_interval(z, order)
                    self.assertEqual((lo, hi), interval(z, order))
                    truth = 1 / (1 + (-dec(z)).exp())
                    self.assertLessEqual(dec(lo), truth)
                    self.assertLessEqual(truth, dec(hi))
            for z in (Q(100), Q(-100)):
                lo, hi = interval(z, -64)
                truth = 1 / (1 + (-dec(z)).exp())
                self.assertLessEqual(dec(lo), truth)
                self.assertLessEqual(truth, dec(hi))

    def test_grid_bound_at_endpoints_and_maximal_radius(self) -> None:
        with localcontext() as ctx:
            ctx.prec = 90
            for b in range(7):
                m = 2**b
                for j in range(m + 1):
                    u = Q(j, m)
                    for offset in (Q(-9, 16), Q(-1, 2), Q(0), Q(1, 2), Q(9, 16)):
                        w = u + offset / m
                        if not 0 < w < 1:
                            continue
                        p, v = dec(square_odds(u)), dec(square_odds(w))
                        loss = (p * (p / v).ln() if p else Decimal(0)) + (
                            (1 - p) * ((1 - p) / (1 - v)).ln() if p < 1 else Decimal(0)
                        )
                        self.assertLessEqual(loss, Decimal(16) / m**2)

    def test_probability_pooling_contracts_kl(self) -> None:
        rng = random.Random(20261217)
        with localcontext() as ctx:
            ctx.prec = 80
            for _ in range(40):
                raw = tuple(Q(rng.randrange(17), 16) for _ in range(8))
                weights = tuple(Q(rng.randrange(1, 17), 16) for _ in raw)
                truth = sorted(Q(rng.randrange(1, 64), 64) for _ in raw)
                repaired = expand(pool(raw, weights))

                def loss(probabilities: tuple[Q, ...], truth=truth, weights=weights) -> Decimal:
                    total = Decimal(0)
                    for u, v, weight in zip(probabilities, truth, weights, strict=True):
                        p, q = dec(u), dec(v)
                        total += dec(weight) * (
                            (p * (p / q).ln() if p else Decimal(0))
                            + ((1 - p) * ((1 - p) / (1 - q)).ln() if p < 1 else Decimal(0))
                        )
                    return total

                self.assertLessEqual(loss(repaired), loss(raw) + Decimal("1e-70"))

    def test_packet_roundtrip_and_exact_simplex(self) -> None:
        cases = [OrderedProblem((Q(7),), (Q(-4),))]
        cases += [make_case(n, dense) for dense in (False, True) for n in (2, 16, 64)]
        for problem in cases:
            for uniform in (False, True):
                data = encode_rational(problem, 24, uniform=uniform)
                checked = verify(data)
                self.assertTrue(checked["exact_rational_simplex_output"])
                packet, cumulative = decode(bytes.fromhex(data["packet_hex"]), problem.positions)
                self.assertEqual(cumulative, tuple(map(Q, data["output_cumulative"])))
                starts = (0, *packet.stops[:-1]) if packet.stops else ()
                cuts = tuple(
                    p
                    for a, b, p in zip(starts, packet.stops, cumulative, strict=True)
                    for _ in range(a, b)
                )
                probabilities = tuple(b - a for a, b in pairwise((Q(0), *cuts, Q(1))))
                self.assertEqual(len(probabilities), len(problem.positions))
                self.assertEqual(sum(probabilities), 1)
                self.assertTrue(all(p >= 0 for p in probabilities))
                gap = objective_gap(data)
                self.assertGreaterEqual(gap, Decimal("-1e-85"))
                self.assertLessEqual(gap, dec(Q(data["gap_envelope"])))

    def test_extreme_scores_use_small_finite_witnesses(self) -> None:
        huge = Q(10**100)
        problem = OrderedProblem((Q(0), Q(1), Q(2)), (Q(0), huge, Q(0)))
        data = encode_rational(problem, 60)
        verify(data)
        self.assertTrue(all(-128 < k < 0 for k in data["witness_orders"]))
        _, cumulative = decode(bytes.fromhex(data["packet_hex"]), problem.positions)
        self.assertEqual(cumulative, (Q(0), Q(1)))

    def test_zero_and_tie_codes_terminate(self) -> None:
        for b in (0, 1, 24, 80):
            j, order = quantize_logit(Q(0), b)
            self.assertEqual(order, 0)
            self.assertLessEqual(abs(Q(j, 2**b) - Q(1, 2)), Q(9, 16 * 2**b))
        problem = OrderedProblem((Q(0), Q(1)), (Q(0), Q(0)))
        verify(encode_rational(problem, 0))

    def test_mixed_envelope_optimality_by_enumeration(self) -> None:
        weights = (Q(1, 256), Q(1, 32), Q(1, 4))
        bits = plan_bits(weights, 0, False)
        budget = sum(bits)
        self.assertLessEqual(sum(16 * w / 4**b for w, b in zip(weights, bits, strict=True)), 1)
        for other in itertools.product(range(budget), repeat=len(weights)):
            if sum(other) < budget:
                self.assertGreater(
                    sum(16 * w / 4**b for w, b in zip(weights, other, strict=True)), 1
                )

    def test_water_filling_matches_canonical_heap_plan(self) -> None:
        rng = random.Random(20261218)
        for _ in range(80):
            weights = tuple(Q(rng.randrange(1, 100), 2 ** rng.randrange(0, 60)) for _ in range(20))
            k = rng.randrange(0, 80)
            self.assertEqual(plan_bits(weights, k, False), plan_bits_heap(weights, k, False))
        self.assertEqual(plan_bits((Q(1), Q(1)), 4, False), plan_bits_heap((Q(1), Q(1)), 4, False))

    def test_corruption_and_wrong_shared_geometry(self) -> None:
        problem = make_case(16, True)
        data = encode_rational(problem, 24)
        raw = bytes.fromhex(data["packet_hex"])
        with self.assertRaises(ValueError):
            decode(raw[:-1], problem.positions)
        wrong = (Q(-1), *problem.positions[1:])
        with self.assertRaises(ValueError):
            decode(raw, wrong)
        payload = bytearray(raw[:-32])
        payload[12] = 128  # Unknown format flags, with a fresh valid checksum.
        corrupt = bytes(payload) + hashlib.sha256(payload).digest()
        with self.assertRaises(ValueError):
            decode(corrupt, problem.positions)
        payload = raw[:-32] + b"\x00"
        with self.assertRaises(ValueError):
            decode(payload + hashlib.sha256(payload).digest(), problem.positions)
        self.assertEqual(HEADER.size, 15)

    def test_tampered_mathematical_certificates(self) -> None:
        problem = make_case(16, True)
        data = encode_rational(problem, 24)
        for key, value in (("gap_envelope", "0"), ("packet_bits", 1)):
            corrupt = copy.deepcopy(data)
            corrupt[key] = value
            with self.assertRaises(ValueError):
                verify(corrupt)
        corrupt = copy.deepcopy(data)
        corrupt["witness_orders"][0] = 0
        with self.assertRaises(ValueError):
            verify(corrupt)
        corrupt = copy.deepcopy(data)
        corrupt["output_cumulative"][0] = "1"
        with self.assertRaises(ValueError):
            verify(corrupt)
        packet, _ = decode(bytes.fromhex(data["packet_hex"]), problem.positions)
        indices = list(packet.indices)
        indices[0] = 2 ** packet.bits[0]
        corrupt = copy.deepcopy(data)
        corrupt["packet_hex"] = pack(
            problem.positions, packet.stops, packet.bits, tuple(indices), 24, False
        ).hex()
        with self.assertRaisesRegex(ValueError, "rounding radius"):
            verify(corrupt)

    def test_equal_cost_plan_must_match_decoder_tie_rule(self) -> None:
        problem = OrderedProblem((Q(0), Q(3, 4), Q(3, 2)), (Q(0), Q(0), Q(-3, 4)))
        data = encode_rational(problem, 0)
        self.assertEqual(data["bits"], [3, 2])
        bad = copy.deepcopy(data)
        bad["bits"] = [2, 3]
        indices = tuple(quantize_logit(r, b)[0] for r, b in zip((Q(0), Q(1)), (2, 3), strict=True))
        bad["packet_hex"] = pack(problem.positions, (1, 2), (2, 3), indices, 0, False).hex()
        with self.assertRaisesRegex(ValueError, "canonical tie rule"):
            verify(bad)

    def test_invalid_codec_parameters(self) -> None:
        for k in (-1, 257, True):
            with self.assertRaises(ValueError):
                plan_bits((Q(1),), k, False)
        with self.assertRaises(ValueError):
            interval(Q(0), -1)
        with self.assertRaises(ValueError):
            interval(Q(1), 0)


if __name__ == "__main__":
    unittest.main()
