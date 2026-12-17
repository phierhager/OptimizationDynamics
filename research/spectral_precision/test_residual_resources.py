"""Reject changes to saved numerical conclusions, source attribution and worker receipts."""

from __future__ import annotations

import gzip
import json
import unittest
from pathlib import Path

from audit_residual_resources import audit_ledger


class ResidualResourceTests(unittest.TestCase):
    """Admit every measured numerical certificate and preserve its complete costs."""

    @classmethod
    def setUpClass(cls) -> None:
        """Read the committed numerical ledger with shared mathematical payloads."""
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent / "results/residual_root_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_every_saved_proof_source_and_complete_worker(self) -> None:
        """Check all five controls, nine batches and three rotated fresh repetitions."""
        self.assertEqual(
            audit_ledger(self.ledger),
            {
                "jobs": 135,
                "unique_proofs": 45,
                "certified_roots": 4160,
                "fast_certificates": 1902,
                "fallback_certificates": 402,
                "trivial_certificates": 320,
            },
        )

    def test_forged_sources_and_pre_setup_source_commit(self) -> None:
        """Reject old worker code and changed numerical/formal hash attestations."""
        for field, name in (
            ("implementation_sha256", "research/spectral_precision/benchmark_residual.py"),
            (
                "formal_support_sha256",
                "OptimizationDynamics/Complexity/Precision/ResidualRoot.lean",
            ),
        ):
            hashes = self.ledger[field]
            before = hashes[name]
            try:
                hashes[name] = "0" * 64
                with self.subTest(source=name), self.assertRaises(ValueError):
                    audit_ledger(self.ledger)
            finally:
                hashes[name] = before
        before = self.ledger["base_source_commit"]
        try:
            self.ledger["base_source_commit"] = "8798990d7c45b661121cc1a9fc7d16d251d1ebca"
            with self.assertRaises(ValueError):
                audit_ledger(self.ledger)
        finally:
            self.ledger["base_source_commit"] = before

    def test_forged_root_clocks_costs_and_output_receipts(self) -> None:
        """Reject understated words, native setup, proof bytes and literal results."""
        row = self.ledger["measurements"][4]
        config = row["configurations"]["structured-residual"]
        run, proof = config["runs3"][0], config["proof"]
        worker = run["worker"]
        native = row["configurations"]["expanded-gmp"]["runs3"][0]["worker"]
        changes = (
            (run, "wall_seconds", -1),
            (run, "worker_output_sha256", "0" * 64),
            (run, "worker_output_bytes", 1),
            (worker["phases_seconds"], "construction", float("nan")),
            (native["phases_seconds"], "native_setup", -1),
            (native["native_versions"], "gmpy2", "0.0"),
            (worker, "proof_json_bytes", 0),
            (worker, "sampled_executable_hwm_bytes", 0),
            (config, "wall_seconds_median3", 0),
            (proof["audit"], "combined_arithmetic_bits", 0),
            (proof["case"]["resources"], "root_calls", 1),
            (proof["case"]["values"][0], "floor", "0"),
            (proof["case"]["values"][0]["witness"], "correction", "fff"),
            (row, "input_sha256", "0" * 64),
        )
        for target, key, changed in changes:
            before = target[key]
            try:
                target[key] = changed
                with self.subTest(field=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger, check_sources=False)
            finally:
                target[key] = before


if __name__ == "__main__":
    unittest.main()
