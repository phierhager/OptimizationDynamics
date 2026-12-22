#!/usr/bin/env python3
"""Audit `OptimizationDynamics/Foundations/` for mathlib4 upstream staging (`27.04`).

Verifies every `.lean` module under `OptimizationDynamics/Foundations/`:
1. Apache-2.0 SPDX license header and Lean `module` declaration.
2. Zero forbidden code tokens (`sorry`, `admit`, `axiom`, `implemented_by`, `unsafe`)
   after stripping nested block comments and line comments.
3. Exact classification of non-`Foundations` `OptimizationDynamics.*` imports into:
   - `pure_mathlib_ready`: imports only `Mathlib.*` / `Foundations.*` (zero project dependencies)
   - `metadata_only`: imports only `OptimizationDynamics.Meta.Provenance` outside `Foundations`
   - `mathematical_upward`: imports another `OptimizationDynamics.*` module (blocker list)
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
FORMATHLIB_DIR = ROOT / "OptimizationDynamics" / "Foundations"
METADATA_IMPORTS = {"OptimizationDynamics.Meta.Provenance"}
FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|axiom|implemented_by|unsafe)\b")
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+(OptimizationDynamics\.\S+)", re.MULTILINE)
MODULE_RE = re.compile(r"^module\s*$", re.MULTILINE)


def strip_lean_comments(text: str) -> str:
    """Strip nested Lean block comments (`/- ... -/`) and line comments (`-- ...`)."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth > 0:
            if i + 1 < n and text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif i + 1 < n and text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif i + 1 < n and text[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def audit_formathlib(base_dir: Path = FORMATHLIB_DIR, repo_root: Path = ROOT) -> dict[str, Any]:
    """Return a structured upstream-readiness audit report for `Foundations/`."""
    files = sorted(base_dir.rglob("*.lean"))
    missing_spdx: list[str] = []
    missing_module: list[str] = []
    forbidden_code_hits: list[dict[str, str]] = []
    pure_ready: list[str] = []
    metadata_only: list[str] = []
    upward_blockers: list[dict[str, object]] = []
    category_counts: Counter[str] = Counter()
    non_formathlib_import_counts: Counter[str] = Counter()

    for path in files:
        rel = str(path.relative_to(repo_root))
        rel_fm = path.relative_to(base_dir)
        category = "/".join(rel_fm.parts[:2]) if len(rel_fm.parts) >= 2 else rel_fm.parts[0]
        category_counts[category] += 1

        text = path.read_text(encoding="utf-8")
        if "SPDX-License-Identifier: Apache-2.0" not in text:
            missing_spdx.append(rel)
        if not MODULE_RE.search(text):
            missing_module.append(rel)

        code = strip_lean_comments(text)
        m = FORBIDDEN_TOKEN_RE.search(code)
        if m:
            forbidden_code_hits.append({"file": rel, "token": m.group(1)})

        external = sorted(
            {
                imp
                for imp in IMPORT_RE.findall(code)
                if not imp.startswith("OptimizationDynamics.Foundations.")
            }
        )
        for imp in external:
            non_formathlib_import_counts[imp] += 1

        math_upward = [imp for imp in external if imp not in METADATA_IMPORTS]
        if not external:
            pure_ready.append(rel)
        elif not math_upward:
            metadata_only.append(rel)
        else:
            upward_blockers.append({"file": rel, "imports": math_upward})

    return {
        "total_files": len(files),
        "missing_spdx": missing_spdx,
        "missing_module": missing_module,
        "forbidden_code_hits": forbidden_code_hits,
        "pure_mathlib_ready_count": len(pure_ready),
        "metadata_only_count": len(metadata_only),
        "upward_blocker_count": len(upward_blockers),
        "upward_blockers": upward_blockers,
        "non_formathlib_import_counts": dict(sorted(non_formathlib_import_counts.items())),
        "category_counts": dict(sorted(category_counts.items())),
    }


def main(argv: list[str] | None = None) -> int:
    """Run the `Foundations/` upstream staging audit CLI."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Exit nonzero on hygiene errors.")
    parser.add_argument("--json", action="store_true", help="Print full JSON report.")
    args = parser.parse_args(argv)

    report = audit_formathlib()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(
            f"Foundations audit: total={report['total_files']} "
            f"pure_ready={report['pure_mathlib_ready_count']} "
            f"metadata_only={report['metadata_only_count']} "
            f"upward_blockers={report['upward_blocker_count']} "
            f"missing_spdx={len(report['missing_spdx'])} "
            f"missing_module={len(report['missing_module'])} "
            f"forbidden_code_hits={len(report['forbidden_code_hits'])}"
        )
        for item in report["upward_blockers"]:
            print(f"  upward: {item['file']} -> {', '.join(item['imports'])}")

    if args.check and (
        report["missing_spdx"] or report["missing_module"] or report["forbidden_code_hits"]
    ):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
