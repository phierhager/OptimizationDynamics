#!/usr/bin/env bash
# Run the local quality gates. CI runs the Python tooling separately.
set -euo pipefail
cd "$(dirname "$0")/.."

PY=python3
if [[ -x .venv/bin/python ]]; then PY=.venv/bin/python; fi

step() { printf '\n==> %s\n' "$*"; }

step "project metadata (version, toolchain, citation)"
"$PY" scripts/project_metadata.py check

step "SPDX headers"
"$PY" scripts/lean_headers.py

step "umbrella coverage and import layering (including private imports)"
module_list=$("$PY" scripts/check_imports.py --list-modules)
mapfile -t modules <<< "$module_list"
step "default import and getting-started proof"
lake build --wfail
lake env lean docs/GettingStarted.lean
step "complete library, examples, and regression tests (warnings are errors)"
lake build --wfail +OptimizationDynamics.All OptimizationDynamicsExamples OptimizationDynamicsTest
step "environment linters (batteries + provenance)"
lake lint -- OptimizationDynamics.All
step "minimal imports (every library module)"
lake shake "${modules[@]}"
step "axiom audit (only propext, Classical.choice, Quot.sound)"
lake exe audit
step "citations, bibliography, and literature names"
"$PY" scripts/check_citations.py
step "pinned statements are up to date"
"$PY" scripts/pin_statements.py --check
step "citable theorem registry (fresh statements and axiom evidence)"
"$PY" scripts/result_registry.py validate --verify
lake env lean scripts/ResultsTest.lean
lake env lean scripts/RegistryScopeTest.lean

if [[ "${1:-}" != "--lean-only" ]]; then
  step "ruff, mypy --strict, pytest"
  "$PY" -m ruff check scripts
  "$PY" -m ruff format --check scripts
  "$PY" -m mypy
  "$PY" -m pytest -q
fi

printf '\nAll requested quality gates passed.\n'
