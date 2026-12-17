"""Reject altered whole-optimizer root certificates and complete worker receipts."""

from __future__ import annotations

import gzip
import json
import unittest
from pathlib import Path

from audit_root_evaluation_resources import audit_ledger


class RootEvaluationResourceTests(unittest.TestCase):
    """Retain every control and bind measured claims to independent admission."""

    @classmethod
    def setUpClass(cls) -> None:
        """Read the immutable shared-proof ledger without regenerating measurements."""
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent / "results/root_evaluation_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_all_sources_proofs_and_complete_workers(self) -> None:
        """All fixed workloads, backends, quota intervals and raw receipts admit."""
        result = audit_ledger(self.ledger)
        self.assertEqual(result["jobs"], 396)
        self.assertEqual(result["unique_proofs"], 132)
        self.assertEqual(result["quotas_certified"], 14280)
        self.assertGreater(result["unique_product_transfers"], 0)
        self.assertGreater(result["unique_factor_residual_roots"], 0)
        self.assertGreater(result["unique_provider_fallbacks"], 0)

    def test_source_forgery_and_revision_predating_the_backend(self) -> None:
        """Changed provider/formal bytes and old source attribution are rejected."""
        for field, name in (
            ("implementation_sha256", "spectral_precision/root_evaluation.py"),
            ("implementation_sha256", "spectral_precision/robust_precision.py"),
            (
                "formal_support_sha256",
                "OptimizationDynamics/Complexity/Precision/RootProductSeed.lean",
            ),
        ):
            target = self.ledger[field]
            before = target[name]
            try:
                target[name] = "0" * 64
                with self.subTest(source=name), self.assertRaises(ValueError):
                    audit_ledger(self.ledger)
            finally:
                target[name] = before
        before = self.ledger["base_source_commit"]
        try:
            self.ledger["base_source_commit"] = "00090f1c85e189825afd795d9e244789a4378440"
            with self.assertRaises(ValueError):
                audit_ledger(self.ledger)
        finally:
            self.ledger["base_source_commit"] = before

    def test_changed_clocks_memory_price_and_root_receipts(self) -> None:
        """Understated arithmetic and broken raw-output bindings cannot admit."""
        row = self.ledger["measurements"][0]
        config = row["configurations"]["arithmetic-gmp:squared-eight"]
        run, proof = config["runs3"][0], config["proof"]
        worker = run["worker"]
        changes = (
            (run, "wall_seconds", -1),
            (run, "worker_output_sha256", "0" * 64),
            (run, "worker_output_bytes", 1),
            (worker["phases_seconds"], "independent_audit", float("nan")),
            (worker, "proof_json_bytes", 0),
            (worker, "sampled_executable_hwm_bytes", 0),
            (config, "wall_seconds_median3", 0),
            (proof["audit"]["root_provider"], "root_kernel_calls", -1),
            (proof["case"]["resources"]["root_provider"], "root_kernel_input_bit_total", 0),
            (proof["case"]["root_receipts"][0], "bits", -1),
            (proof["case"]["profiles"][1], "upper", "0"),
            (row, "epsilon", "1"),
        )
        for target, key, value in changes:
            before = target[key]
            try:
                self.assertNotEqual(before, value)
                target[key] = value
                with self.subTest(field=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger, check_sources=False)
            finally:
                target[key] = before


if __name__ == "__main__":
    unittest.main()
