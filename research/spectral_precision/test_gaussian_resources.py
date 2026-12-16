"""Reject altered source, input, clock and certificate resource evidence."""

from __future__ import annotations

import gzip
import json
import unittest
from pathlib import Path

from audit_gaussian_resources import audit_ledger


class GaussianResourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent / "results" / "gaussian_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_saved_source_and_all_quotas(self):
        audit = audit_ledger(self.ledger)
        self.assertEqual(audit["jobs"], 90)
        self.assertEqual(audit["quotas_certified"], 1995)
        self.assertEqual(audit["exact_selection_jobs"], 24)

    def test_mutated_source_and_run_order(self):
        hashes = self.ledger["implementation_sha256"]
        name = next(iter(hashes))
        digest = hashes[name]
        try:
            hashes[name] = "0" * 64
            with self.assertRaises(ValueError):
                audit_ledger(self.ledger)
        finally:
            hashes[name] = digest
        order = self.ledger["run_order"]
        first = order[0]
        try:
            order[0] = first[::-1]
            with self.assertRaises(ValueError):
                audit_ledger(self.ledger, check_sources=False)
        finally:
            order[0] = first

    def test_mutated_clock_proof_size_and_certificate(self):
        row = self.ledger["measurements"][0]
        run = row["configurations"]["uniform"]["runs3"][0]
        worker = run["worker"]
        mutations = [
            (run, "wall_seconds", -1),
            (worker, "proof_json_bytes", worker["proof_json_bytes"] - 1),
            (worker["phases_seconds"], "instances", float("nan")),
            (worker["audit"], "label_records", 0),
            (worker["case"]["resources"], "count_labels_all_attempts", 0),
            (row["instance"], "anchor", ["0", "0"]),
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
