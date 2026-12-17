/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Lake
open Lake DSL

/-!
# Lake configuration for `OptimizationDynamics`

The option set mirrors mathlib's own (`Mathlib/lakefile.lean`): the mathlib standard linter set is
enabled for every module, auto-bound implicits are disabled, and warnings are turned into errors in
CI via `lake build --wfail`.
-/

/-- Options applied to every module of the library and the test suite. -/
abbrev libraryLeanOptions : Array LeanOption := #[
  ⟨`pp.unicode.fun, true⟩,
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`maxSynthPendingDepth, .ofNat 3⟩,
  ⟨`weak.linter.mathlibStandardSet, true⟩,
  -- The repository checks its SPDX notices and module headers in scripts/check_all.sh.
  ⟨`weak.linter.style.header, false⟩,
  ⟨`weak.linter.style.longFile, .ofNat 1500⟩
]

package OptimizationDynamics where
  version := v!"0.2.0"
  leanOptions := libraryLeanOptions
  testDriver := "OptimizationDynamicsTest"
  lintDriver := "batteries/runLinter"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.34.1"

require «fixed-point-theorems» from git
  "https://github.com/harfe/fixed-point-theorems-lean4.git" @
    "d9c3aba7340f21a13df59c61d92bfe9622e40da2"

/-- The core library. -/
@[default_target]
lean_lib OptimizationDynamics where
  leanOptions := libraryLeanOptions

/-- Regression tests: `#guard_msgs` checks pinning the statements of headline results. -/
lean_lib OptimizationDynamicsTest where
  globs := #[.submodules `OptimizationDynamicsTest]
  leanOptions := libraryLeanOptions

/-- Standalone examples using targeted imports. -/
lean_lib OptimizationDynamicsExamples where
  globs := #[.submodules `OptimizationDynamicsExamples]
  leanOptions := libraryLeanOptions

/-- `lake exe audit` checks every library and `FixedPointTheorems` declaration against
`propext`, `Classical.choice` and `Quot.sound` (this catches `sorry` and `native_decide`). -/
lean_exe audit where
  srcDir := "scripts"
  root := `Audit
  supportInterpreter := true

/-- `lake exe citations` prints every provenance record of the library as JSON. -/
lean_exe citations where
  srcDir := "scripts"
  root := `Citations
  supportInterpreter := true

/-- `lake exe results` exports elaborated theorem statements for the citable result registry. -/
lean_exe results where
  srcDir := "scripts"
  root := `Results
  supportInterpreter := true

/-- `lake exe knowledgegraph` exports the compiled declaration dependency graph of the library and
mathlib for the interactive knowledge graph (`scripts/knowledge_graph.py`). -/
lean_exe knowledgegraph where
  srcDir := "scripts"
  root := `KnowledgeGraph
  supportInterpreter := true
