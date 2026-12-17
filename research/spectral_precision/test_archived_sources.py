"""Preserve original source attribution when root-provider APIs acquire versions."""

from __future__ import annotations

import gzip
import hashlib
import json
import subprocess
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

from archived_sources import ARCHIVES, admit_source
from robust_precision import solve as robust
from selection_precision import solve as selection
from verify_robust_precision import verify_any

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent


def digest_at(commit: str, path: str) -> str:
    """Read the actual immutable archived source, rather than an invented fixture."""
    return hashlib.sha256(
        subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT)
    ).hexdigest()


def encoded(value: dict) -> bytes:
    """Compare complete historical mathematical payloads in their original format."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


class ArchivedSourceTests(unittest.TestCase):
    """Exercise the narrow historical exception and replay old mathematical payloads."""

    def test_enumerated_historical_files_can_evolve(self) -> None:
        """Changed live bytes never replace the required original Git blob."""
        for protocol, (commit, paths) in ARCHIVES.items():
            for path in paths:
                digest = digest_at(commit, path)
                with (
                    self.subTest(protocol=protocol, path=path),
                    patch.object(Path, "read_bytes", return_value=b"different live API"),
                ):
                    admit_source(ROOT, path, digest, commit, protocol)

    def test_forged_archived_hashes_are_rejected(self) -> None:
        """A whitelisted path cannot authorize a different historical proof source."""
        for protocol, (commit, paths) in ARCHIVES.items():
            path = sorted(paths)[0]
            with self.subTest(protocol=protocol), self.assertRaises(ValueError):
                admit_source(ROOT, path, "0" * 64, commit, protocol)

    def test_other_paths_protocols_and_revisions_still_match_live(self) -> None:
        """The exception is scoped by the complete study, revision and file triple."""
        protocol = "selection-precision-resources-v1"
        commit = ARCHIVES[protocol][0]
        runner = "research/spectral_precision/runner_paths.py"
        other = "research/spectral_precision/precision_oracle.py"
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        cases = (
            (runner, commit, "future-root-study-v1"),
            (runner, head, protocol),
            (other, commit, protocol),
        )
        for path, revision, study in cases:
            digest = digest_at(revision, path)
            with (
                self.subTest(path=path, study=study),
                patch.object(Path, "read_bytes", return_value=b"different live API"),
                self.assertRaises(ValueError),
            ):
                admit_source(ROOT, path, digest, revision, study)

    def test_unmodified_current_sources_keep_both_bindings(self) -> None:
        """An unrecognized future protocol gets the normal live-plus-Git check."""
        path = "research/spectral_precision/precision_oracle.py"
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        admit_source(ROOT, path, digest_at(commit, path), commit, "future-root-study-v1")

    def test_selection_and_squared_payloads_replay_byte_identically(self) -> None:
        """Current default APIs retain original decisions, output intervals and accounting."""
        for filename, plans, solve in (
            (
                "selection_precision_resources.json.gz",
                ((2, "uniform-two"), (6, "word-gap")),
                selection,
            ),
            (
                "squared_selection_resources.json.gz",
                ((5, "squared-word"), (10, "squared-eight"), (11, "squared-uniform")),
                robust,
            ),
        ):
            ledger = json.loads(gzip.decompress((HERE / "results" / filename).read_bytes()))
            for index, method in plans:
                row = ledger["measurements"][index]
                config = row["configurations"][method]
                expected = config.get("proof", config["runs3"][0]["worker"])
                expected = {"case": expected["case"], "audit": expected["audit"]}
                certificate = solve(row["instance"], Fraction(row["epsilon"]), method)
                actual = {"case": certificate, "audit": verify_any(certificate)}
                with self.subTest(batch=index, method=method):
                    self.assertEqual(encoded(actual), encoded(expected))


if __name__ == "__main__":
    unittest.main()
