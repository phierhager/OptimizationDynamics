"""Admit the complete measured frontier and reject altered versioned receipts."""

from __future__ import annotations

import gzip
import json
import unittest
from pathlib import Path

from audit_squared_resources import audit_ledger


class SquaredResourceTests(unittest.TestCase):
    """Keep source versions, exactness claims and complete worker accounting auditable."""

    @classmethod
    def setUpClass(cls) -> None:
        """Load the committed-format ledger with its shared mathematical payloads."""
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent
                    / "results"
                    / "squared_selection_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_saved_sources_every_proof_and_every_worker(self) -> None:
        """Admit all policies, quotas, repeats and independently established optima."""
        self.assertEqual(
            audit_ledger(self.ledger),
            {
                "jobs": 396,
                "unique_proofs": 132,
                "quotas_certified": 16071,
                "exact_selection_jobs": 306,
                "exact_selection_quotas": 13203,
                "largest_interval_width": "3/256",
            },
        )

    def test_source_hashes_and_older_implementation_forgeries(self) -> None:
        """Reject changed hashes and attribution of the result to code predating reuse."""
        for key, name in (
            ("implementation_sha256", "spectral_precision/robust_precision.py"),
            ("implementation_sha256", "spectral_precision/squared_cases.py"),
            (
                "formal_support_sha256",
                "OptimizationDynamics/Complexity/Certificates/RadicalOrder.lean",
            ),
        ):
            hashes = self.ledger[key]
            before = hashes[name]
            try:
                hashes[name] = "0" * 64
                with self.subTest(source=name), self.assertRaises(ValueError):
                    audit_ledger(self.ledger)
            finally:
                hashes[name] = before
        before = self.ledger["base_source_commit"]
        try:
            self.ledger["base_source_commit"] = "1ffd1d307eb473f61251e25dccf1ba5952ccce3f"
            with self.assertRaises(ValueError):
                audit_ledger(self.ledger)
        finally:
            self.ledger["base_source_commit"] = before

    def test_clocks_output_bytes_reuse_and_precision_forgeries(self) -> None:
        """Reject invalid clocks, stale worker bytes and understated arithmetic costs."""
        row = self.ledger["measurements"][0]
        direct = row["configurations"]["direct-physical"]
        run = direct["runs3"][0]
        worker = run["worker"]
        proof = direct["proof"]
        squared = row["configurations"]["squared-word"]["proof"]
        mutations = [
            (run, "wall_seconds", -1),
            (worker["phases_seconds"], "construction", float("nan")),
            (worker, "proof_json_bytes", worker["proof_json_bytes"] - 1),
            (run, "worker_output_sha256", "0" * 64),
            (run, "worker_output_bytes", run["worker_output_bytes"] - 1),
            (worker, "sampled_executable_hwm_bytes", 0),
            (direct, "wall_seconds_median3", direct["wall_seconds_median3"] * 2),
            (proof["audit"], "output_numerator_bits", 0),
            (proof["case"]["resources"], "label_records", 0),
            (proof["case"]["profiles"][1], "upper", "0"),
            (squared["audit"], "squared_comparisons", -1),
            (squared["audit"], "squared_product_bits_bound", -1),
            (squared["case"]["resources"], "reused_numeric_edge_roots", -1),
            (row["instance"], "anchor", ["1", "1"]),
        ]
        for target, key, changed in mutations:
            before = target[key]
            try:
                self.assertNotEqual(before, changed)
                target[key] = changed
                with self.subTest(field=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger, check_sources=False)
            finally:
                target[key] = before


if __name__ == "__main__":
    unittest.main()
