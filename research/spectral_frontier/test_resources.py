"""Reject forged source, byte and clock records in the retained cost ledger."""

from __future__ import annotations

import copy
import gzip
import json
import unittest
from pathlib import Path

from verify_resources import verify_artifact


class ResourceTests(unittest.TestCase):
    def test_admission_rejects_resource_and_source_forgeries(self) -> None:
        source = Path(__file__).parent / "results" / "frontier_resources.json.gz"
        artifact = json.loads(gzip.decompress(source.read_bytes()))
        bad = {
            **artifact,
            "implementation_sha256": {**artifact["implementation_sha256"], "grid.py": "0" * 64},
        }
        with self.assertRaisesRegex(ValueError, "timed source"):
            verify_artifact(bad)
        for field, value in (("wall_seconds", 0), ("worker_output_bytes", 1)):
            first = copy.deepcopy(artifact["measurements"][0])
            first["configurations"]["pareto"]["runs3"][0][field] = value
            bad = {**artifact, "measurements": [first, *artifact["measurements"][1:]]}
            with self.assertRaises(ValueError):
                verify_artifact(bad)
        first = copy.deepcopy(artifact["measurements"][0])
        first["configurations"]["pareto"]["wall_seconds_median3"] = 0
        bad = {**artifact, "measurements": [first, *artifact["measurements"][1:]]}
        with self.assertRaisesRegex(ValueError, "medians"):
            verify_artifact(bad)


if __name__ == "__main__":
    unittest.main()
