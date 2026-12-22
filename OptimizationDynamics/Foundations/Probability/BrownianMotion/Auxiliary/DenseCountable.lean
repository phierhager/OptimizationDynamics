/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from BrownianMotion/Auxiliary/DenseCountable.lean in RemyDegenne/brownian-motion,
commit 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (see [brownian2026]).
Source: https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/DenseCountable.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes: project import paths; Lean/mathlib v4.34.1 theorem names and measurability;
explicit nonnegative exponent facts where required by the pinned congruence tactic.
Native conditional, measure and topology APIs are reused.
-/

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Topology.Bases

/-!
# A dense countable subset of a second-countable topological space

-/

@[expose] public section

/-- A countable dense subset of a second-countable topological space. -/
noncomputable def denseCountable (T : Type*) [TopologicalSpace T] [SecondCountableTopology T] :
    Set T :=
  (TopologicalSpace.exists_countable_dense T).choose

lemma dense_denseCountable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    Dense (denseCountable T) :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.2

lemma countable_denseCountable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    (denseCountable T).Countable :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.1
