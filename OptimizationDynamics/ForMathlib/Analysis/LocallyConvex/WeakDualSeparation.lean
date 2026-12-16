/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/VariationalAnalysis/WeakStarCone.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026j]).
Changes: only evaluation separation on the existing WeakDual space, without introducing
weak-star closure or cone definitions; Lean/mathlib v4.34.1 imports and provenance.
-/

module

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Evaluation separates weak-star closed convex sets

Weak-star continuous linear functionals are evaluations at points of the original space.
Combining that existing mathlib representation with Hahn–Banach gives strict evaluation
separation without reflexivity or finite dimensionality.
-/

@[expose] public section

namespace WeakDual

/-- **Weak-star evaluation separation.** A point outside a closed convex subset of `WeakDual`
is strictly separated by evaluation at a vector of the original seminormed space.
This differs from [paperlib2026j] by stating the result directly on the existing weak dual,
without a second weak-star closure definition. -/
@[main_result, cite paperlib2026j (relation := adapted)]
theorem exists_eval_strict_sep_of_not_mem {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (WeakDual ℝ E)} (hS : Convex ℝ S) (hclosed : IsClosed S)
    {ξ : WeakDual ℝ E} (hξ : ξ ∉ S) :
    ∃ (v : E) (a : ℝ), (∀ η ∈ S, η v < a) ∧ a < ξ v := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E)))
  obtain ⟨φ, a, hlt, hgt⟩ := geometric_hahn_banach_closed_point hS hclosed hξ
  obtain ⟨v, rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) φ
  exact ⟨v, a, hlt, hgt⟩

end WeakDual
