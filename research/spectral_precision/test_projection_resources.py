"""Reject forged projection source, clock, byte and precision evidence."""

from __future__ import annotations

import gzip
import json
import unittest
from pathlib import Path

from audit_projection_resources import audit_ledger


class ProjectionResourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent / "results" / "projected_gram_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_saved_sources_and_all_quotas(self):
        audit = audit_ledger(self.ledger)
        self.assertEqual(audit["jobs"], 162)
        self.assertEqual(audit["quotas_certified"], 4122)
        self.assertEqual(audit["exact_selection_jobs"], 126)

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

    def test_clock_bytes_and_precision_forgeries(self):
        row = self.ledger["measurements"][0]
        run = row["configurations"]["projected-gram"]["runs3"][0]
        worker = run["worker"]
        mutations = [
            (run, "wall_seconds", -1),
            (worker["phases_seconds"], "construction", float("nan")),
            (worker, "proof_json_bytes", worker["proof_json_bytes"] - 1),
            (worker["audit"], "frame_roots", 0),
            (worker["case"]["resources"], "label_records", 0),
            (worker["audit"], "verification_coordinate_bits", 0),
            (worker["audit"], "path_structure_sha256", "0" * 64),
            (worker["case"]["frame"], "coordinate_divisor", 0),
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

    def test_large_input_and_output_bits_remain_charged(self):
        worker = self.ledger["measurements"][6]["configurations"]["projected-gaussian"]["runs3"][0][
            "worker"
        ]
        for key in ("input_coordinate_bits", "output_numerator_bits", "root_units_bits"):
            before = worker["audit"][key]
            try:
                worker["audit"][key] = 15
                with self.subTest(key=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger, check_sources=False)
            finally:
                worker["audit"][key] = before


if __name__ == "__main__":
    unittest.main()
