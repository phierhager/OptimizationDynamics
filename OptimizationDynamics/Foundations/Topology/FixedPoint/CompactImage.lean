/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le

Adapted from FixedPoint/Schauder/CompactImage.lean in lean4-fixed-point,
commit 5f650f00b1db63837a452696331a98ca886b94a8 (see [vule2026]).
Changes: project imports and namespaces; finite-dimensional fixed points use the pinned
harfe proof through `OptimizationDynamics.brouwer_fixedPoint`.
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Foundations.Topology.FixedPoint.Schauder
import OptimizationDynamics.Meta.Provenance

/-!
# Schauder for a relatively compact image

In a real Banach space, the closed convex hull of a totally bounded set is compact by Mazur.
A continuous self-map of a nonempty closed convex domain with relatively compact image
therefore has a fixed point. This ports the reduction of [vule2026].
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Mazur's theorem**: in a real Banach space, the closed convex hull of a totally bounded set,
for instance of a relatively compact set, is compact. -/
theorem isCompact_closedConvexHull {t : Set E} (ht : TotallyBounded t) :
    IsCompact (closedConvexHull ℝ t) := by
  rw [closedConvexHull_eq_closure_convexHull]
  exact ht.convexHull.closure.isCompact_of_isClosed isClosed_closure

/-- **Schauder's fixed-point theorem**, second form: in a real Banach space, a map that is
continuous on a nonempty closed convex set `s`, maps `s` into itself and has a relatively compact
image `f '' s` has a fixed point in `s`, as in [vule2026]. -/
@[main_result, cite vule2026
  "Schauder/CompactImage.lean, exists_fixedPoint_of_isCompact_closure_image"]
theorem schauder_fixedPoint_of_isCompact_closure_image {s : Set E} (hconv : Convex ℝ s)
    (hcl : IsClosed s) (hne : s.Nonempty) {f : E → E} (hmaps : MapsTo f s s)
    (hf : ContinuousOn f s) (himg : IsCompact (closure (f '' s))) : ∃ x ∈ s, f x = x := by
  have hKs : closedConvexHull ℝ (f '' s) ⊆ s :=
    closedConvexHull_min (image_subset_iff.2 hmaps) hconv hcl
  have hfK : MapsTo f (closedConvexHull ℝ (f '' s)) (closedConvexHull ℝ (f '' s)) :=
    fun x hx ↦ subset_closedConvexHull (mem_image_of_mem f (hKs hx))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hfy⟩ := schauder_fixedPoint convex_closedConvexHull
    (isCompact_closedConvexHull (himg.totallyBounded.subset subset_closure))
    ⟨f x, subset_closedConvexHull (mem_image_of_mem f hx)⟩ hfK (hf.mono hKs)
  exact ⟨y, hKs hy, hfy⟩

end OptimizationDynamics
