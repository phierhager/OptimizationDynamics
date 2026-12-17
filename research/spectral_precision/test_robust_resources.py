"""Admit saved true-cost covers and reject forged complete-worker evidence."""

from __future__ import annotations

import gzip
import json
import unittest
from fractions import Fraction
from pathlib import Path

from audit_gaussian_resources import encoded
from audit_robust_resources import audit_ledger
from robust_precision import solve
from verify_robust_precision import verify_any


class RobustResourceTests(unittest.TestCase):
    """Exercise immutable source binding and independent resource admission."""

    @classmethod
    def setUpClass(cls) -> None:
        """Load the saved, shared-payload resource ledger once."""
        cls.ledger = json.loads(
            gzip.decompress(
                (
                    Path(__file__).resolve().parent
                    / "results"
                    / "robust_selection_resources.json.gz"
                ).read_bytes()
            )
        )

    def test_saved_sources_and_every_shared_proof(self) -> None:
        """Admit all complete runs, quotas and exact-selection claims."""
        self.assertEqual(
            audit_ledger(self.ledger),
            {
                "jobs": 210,
                "unique_proofs": 70,
                "quotas_certified": 3465,
                "exact_selection_jobs": 132,
                "exact_selection_quotas": 2517,
                "largest_interval_width": "3/256",
            },
        )

    def test_formal_and_executable_source_forgeries(self) -> None:
        """Reject a changed executable or supporting mathematical source."""
        for key in ("implementation_sha256", "formal_support_sha256"):
            hashes = self.ledger[key]
            names = [next(iter(hashes))]
            if key == "implementation_sha256":
                names.append("spectral_precision/robust_paths.py")
            for name in names:
                before = hashes[name]
                try:
                    hashes[name] = "0" * 64
                    with self.subTest(closure=key, source=name), self.assertRaises(ValueError):
                        audit_ledger(self.ledger)
                finally:
                    hashes[name] = before

    def test_current_producer_replays_historical_payloads(self) -> None:
        """Keep old policy semantics byte-identical on scaled, tied and near-tied inputs."""
        for index, method in ((2, "robust-word"), (8, "robust-word"), (9, "robust-zero")):
            row = self.ledger["measurements"][index]
            expected = row["configurations"][method]["proof"]
            actual = solve(row["instance"], Fraction(row["epsilon"]), method)
            with self.subTest(case=row["name"], method=method):
                self.assertEqual(
                    encoded({"case": actual, "audit": verify_any(actual)}), encoded(expected)
                )

    def test_clocks_raw_bytes_status_and_resource_forgeries(self) -> None:
        """Reject forged metrics, output bytes, cover statuses and arithmetic work."""
        row = self.ledger["measurements"][0]
        config = row["configurations"]["direct-physical"]
        run = config["runs3"][0]
        worker = run["worker"]
        proof = config["proof"]
        robust = row["configurations"]["robust-word"]["proof"]
        mutations = [
            (self.ledger, "base_source_commit", "0" * 40),
            (run, "wall_seconds", -1),
            (worker["phases_seconds"], "construction", float("nan")),
            (worker, "proof_json_bytes", worker["proof_json_bytes"] - 1),
            (worker, "proof_sha256", "0" * 64),
            (run, "worker_output_bytes", run["worker_output_bytes"] - 1),
            (run, "worker_output_sha256", "0" * 64),
            (worker, "sampled_executable_hwm_bytes", 0),
            (proof["audit"], "exact_selection_quotas", 16),
            (proof["audit"], "numeric_root_input_bits", 0),
            (proof["audit"], "output_numerator_bits", 0),
            (proof["case"]["resources"], "label_records", 0),
            (proof["case"]["profiles"][1], "upper", "0"),
            (robust["audit"], "screen_sum_bound_bits", 0),
            (robust["audit"], "class_pair_tests", -1),
            (robust["case"]["profiles"][1], "status", "rounded"),
            (row["instance"], "anchor", ["1", "1"]),
        ]
        for target, key, changed in mutations:
            before = target[key]
            try:
                self.assertNotEqual(before, changed)
                target[key] = changed
                with self.subTest(key=key), self.assertRaises(ValueError):
                    audit_ledger(self.ledger, check_sources=False)
            finally:
                target[key] = before


if __name__ == "__main__":
    unittest.main()
