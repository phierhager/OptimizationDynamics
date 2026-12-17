"""Admit all saved gap certificates and reject altered resource evidence."""

from __future__ import annotations

import gzip
import json
import unittest
from pathlib import Path

from audit_selection_resources import audit_ledger


class SelectionResourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent
                    / "results"
                    / "selection_precision_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_saved_sources_and_every_quota(self):
        self.assertEqual(
            audit_ledger(self.ledger),
            {
                "jobs": 105,
                "quotas_certified": 2265,
                "exact_selection_jobs": 45,
                "exact_selection_quotas": 1389,
                "largest_interval_width": "3/256",
            },
        )

    def test_formal_and_executable_source_forgeries(self):
        for key in ("implementation_sha256", "formal_support_sha256"):
            hashes = self.ledger[key]
            name = next(iter(hashes))
            before = hashes[name]
            try:
                hashes[name] = "0" * 64
                with self.subTest(closure=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger)
            finally:
                hashes[name] = before

    def test_clock_bytes_counts_and_output_forgeries(self):
        row = self.ledger["measurements"][0]
        run = row["configurations"]["direct-physical"]["runs3"][0]
        worker = run["worker"]
        mutations = [
            (run, "wall_seconds", -1),
            (worker["phases_seconds"], "construction", float("nan")),
            (worker, "proof_json_bytes", worker["proof_json_bytes"] - 1),
            (worker["audit"], "exact_selection_quotas", 16),
            (worker["audit"], "decision_cost_bound_bits", 1),
            (worker["audit"], "numeric_root_input_bits", 0),
            (worker["audit"], "output_numerator_bits", 0),
            (worker["audit"], "output_denominator_bits", 0),
            (worker["case"]["resources"], "label_records", 0),
            (worker["case"]["profiles"][1], "upper", "0"),
            (row["instance"], "anchor", ["1", "1"]),
        ]
        for target, key, changed in mutations:
            before = target[key]
            try:
                target[key] = changed
                with self.subTest(key=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger, check_sources=False)
            finally:
                target[key] = before


if __name__ == "__main__":
    unittest.main()
