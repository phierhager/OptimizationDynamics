/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Results

open Lean
open ResultRegistry

-- Binder renaming and metadata must not change the structural statement representation.
#guard expressionKey [] (.forallE `x (.sort .zero) (.bvar 0) .default) ==
  expressionKey [] (.forallE `y (.sort .zero) (.bvar 0) .default)
#guard expressionKey [] (.mdata {} (.const `Nat [])) ==
  expressionKey [] (.const `Nat [])
#guard expressionKey [`u] (.sort (.param `u)) ==
  expressionKey [`v] (.sort (.param `v))
-- Mathematical constants and implicitness remain visible to the fingerprint.
#guard expressionKey [] (.const `Nat []) != expressionKey [] (.const `Int [])
#guard expressionKey [] (.forallE `x (.sort .zero) (.bvar 0) .default) !=
  expressionKey [] (.forallE `x (.sort .zero) (.bvar 0) .implicit)
