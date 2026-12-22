"""Tests for `scripts/audit_formathlib_upstream.py` (`27.04`)."""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from audit_formathlib_upstream import audit_formathlib, strip_lean_comments


def test_strip_lean_comments_nested() -> None:
    src = "/- outer /- inner sorry -/ still outer -/\n-- axiom foo\ntheorem ok := rfl\n"
    cleaned = strip_lean_comments(src)
    assert "sorry" not in cleaned
    assert "axiom" not in cleaned
    assert "theorem ok := rfl" in cleaned


def test_audit_formathlib_synthetic_classification() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        fm = root / "OptimizationDynamics" / "Foundations" / "Analysis"
        fm.mkdir(parents=True)

        (fm / "Pure.lean").write_text(
            "/- SPDX-License-Identifier: Apache-2.0 -/\n"
            "module\nimport Mathlib.Data.Real.Basic\n"
            "/-- May admit a minimizer. -/\ntheorem p := rfl\n",
            encoding="utf-8",
        )
        (fm / "Meta.lean").write_text(
            "/- SPDX-License-Identifier: Apache-2.0 -/\n"
            "module\nimport OptimizationDynamics.Meta.Provenance\ntheorem m := rfl\n",
            encoding="utf-8",
        )
        (fm / "Upward.lean").write_text(
            "/- SPDX-License-Identifier: Apache-2.0 -/\n"
            "module\nimport OptimizationDynamics.Prox.RobinsonUrsescu\ntheorem u := rfl\n",
            encoding="utf-8",
        )

        report = audit_formathlib(root / "OptimizationDynamics" / "Foundations", root)
        assert report["total_files"] == 3
        assert report["missing_spdx"] == []
        assert report["missing_module"] == []
        assert report["forbidden_code_hits"] == []
        assert report["pure_mathlib_ready_count"] == 1
        assert report["metadata_only_count"] == 1
        assert report["upward_blocker_count"] == 1
        assert report["upward_blockers"][0]["imports"] == [
            "OptimizationDynamics.Prox.RobinsonUrsescu"
        ]


def test_audit_formathlib_repository_hygiene() -> None:
    report = audit_formathlib()
    assert report["total_files"] >= 294
    assert report["upward_blocker_count"] == 0
    assert report["missing_spdx"] == []
    assert report["missing_module"] == []
    assert report["forbidden_code_hits"] == []
    assert (
        report["pure_mathlib_ready_count"]
        + report["metadata_only_count"]
        + report["upward_blocker_count"]
        == report["total_files"]
    )
