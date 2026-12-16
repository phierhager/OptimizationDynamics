"""Optional external arithmetic baselines, checked by exact independent certificates."""

from __future__ import annotations

import copy
import importlib.util
import json
import random
import unittest
from fractions import Fraction as Q
from functools import partial
from pathlib import Path
from unittest.mock import patch

import numpy as np
from lazy_learning import run_implicit, sample_lazy, stats_init
from learning import loss_blob, make_losses, quantile_entry
from test_lazy import WordTape
from verify_lazy import canonical_numerator, cdf_enclosure, verify
from verify_mpfr import verify_case

AVAILABLE = importlib.util.find_spec("gmpy2") is not None
if AVAILABLE:
    import gmpy2 as g
    import mpfr_math as maths


@unittest.skipUnless(AVAILABLE, "optional GMP/MPFR requirements not installed")
class ExternalArithmeticTests(unittest.TestCase):
    def test_preserves_canonical_logarithm_midpoints(self) -> None:
        rng = random.Random(20270101)
        for bits in (0, 1, 6, 24, 32):
            indices = list(range(2**bits)) if bits <= 6 else [0, 2**bits - 1]
            indices += [rng.randrange(2**bits) for _ in range(12)]
            for j in indices:
                numerator, witness = maths.canonical_coordinate(bits, j)
                self.assertEqual(numerator, quantile_entry(bits, j)[0])
                self.assertEqual(numerator, canonical_numerator(bits, j, witness["log_order"]))
        self.assertEqual(maths.canonical_coordinate(24, 13463174)[0], 24082563700)

    def test_padded_cdf_contains_independent_reference(self) -> None:
        for r in (Q(0), Q(1, 3), Q(-1, 3), Q(64), Q(-64), Q(1, 2**80), Q(31, 2)):
            for backend in ("gmp_exact", "mpfr", "mpfr_envelope"):
                for work in (24, 36):
                    lo, hi, witness = maths.cdf(r, work, backend)
                    self.assertEqual(cdf_enclosure(r, witness), (lo, hi))
                    self.assertLessEqual(hi - lo, Q(6, 2**work))

    def test_context_is_explicit_and_restored(self) -> None:
        before = (g.get_context().precision, g.get_context().round)
        with g.context(precision=19, round=g.RoundDown):
            lo, hi, witness = maths.cdf(Q(1, 3), 36, "mpfr")
            self.assertEqual(cdf_enclosure(Q(1, 3), witness), (lo, hi))
            self.assertEqual((g.get_context().precision, g.get_context().round), (19, g.RoundDown))
            self.assertEqual(maths.canonical_coordinate(24, 13463174)[0], 24082563700)
        self.assertEqual((g.get_context().precision, g.get_context().round), before)

    def test_corrupted_external_function_is_rejected(self) -> None:
        with patch("mpfr_math.g.exp", return_value=g.mpfr(0)):
            _, _, witness = maths.cdf(Q(1, 3), 36, "mpfr")
        with self.assertRaises(ValueError):
            cdf_enclosure(Q(1, 3), witness)

    def test_minimum_degree_is_independently_checked(self) -> None:
        for r in (Q(1, 3), Q(3), Q(-7, 2)):
            lo, hi, witness = maths.cdf(r, 24, "mpfr_envelope")
            a, b, _ = maths.cdf(r, 24, "mpfr")
            self.assertEqual((lo, hi), (a, b))
            cdf_enclosure(r, witness)
            bad = copy.deepcopy(witness)
            bad["order"] += 1
            with self.assertRaisesRegex(ValueError, "minimal"):
                cdf_enclosure(r, bad)

    def test_all_small_words_and_full_eager_trajectories(self) -> None:
        cumulative = np.array([16, 0, 8, 24, 9, 0, 24, 32], dtype=np.int64)
        cap = 5
        for backend in ("gmp_exact", "mpfr", "mpfr_envelope"):
            for j in range(2**cap):
                numerator = quantile_entry(cap, j)[0]
                expected = max(
                    range(8),
                    key=lambda i: (
                        -Q(3, 8) * int(cumulative[i]) / 16 + i * Q(numerator, 2 ** (cap + 10))
                    ),
                )
                step = sample_lazy(
                    cumulative,
                    Q(3, 8),
                    16,
                    cap,
                    WordTape(j, cap),
                    stats_init(),
                    entry=partial(maths.quantile_entry, backend=backend),
                    bounds=partial(maths.cdf_bounds, backend=backend),
                )
                self.assertEqual(step["action"], expected)
        losses = make_losses("nonconvex_wells", 32, 24, 14)
        data = loss_blob(losses) | {"scale": 16}
        baseline = run_implicit(losses, 16, Q(39, 128), 24, 14, lazy=False, arithmetic="dyadic")
        for backend in ("gmp_exact", "mpfr", "mpfr_envelope"):
            eager = run_implicit(losses, 16, Q(39, 128), 24, 14, lazy=False, arithmetic=backend)
            self.assertEqual(eager["action_packet_hex"], baseline["action_packet_hex"])
            verify(data, eager)
            lazy = run_implicit(losses, 16, Q(39, 128), 24, 14, lazy=True, arithmetic=backend)
            verify(data, lazy)


class ExternalArtifactTests(unittest.TestCase):
    def test_complete_job_hash_and_memory_source_are_checked(self) -> None:
        case = json.loads((Path(__file__).parent / "results" / "mpfr_frontiers.json").read_text())[
            "cases"
        ][0]
        verify_case(case, 24)
        bad = copy.deepcopy(case)
        bad["methods"]["mpfr_eager"]["cold"]["proof_json_bytes"] += 1
        with self.assertRaisesRegex(ValueError, "proof size"):
            verify_case(bad, 24)
        bad = copy.deepcopy(case)
        bad["methods"]["mpfr_eager"]["cold"]["memory_source"] = "resource.getrusage"
        with self.assertRaisesRegex(ValueError, "address space"):
            verify_case(bad, 24)


if __name__ == "__main__":
    unittest.main()
