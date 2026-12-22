/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le

Adapted from FixedPoint/Brouwer/Polytope.lean in lean4-fixed-point,
commit 5f650f00b1db63837a452696331a98ca886b94a8 (see [vule2026]).
Changes: project imports and namespaces; finite-dimensional fixed points use the pinned
harfe proof through `OptimizationDynamics.brouwer_fixedPoint`.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance

/-!
# Brouwer on finite convex hulls in arbitrary normed spaces

The finite-dimensional span of a finite set carries the compact convex domain. This is the
finite-dimensional reduction of [vule2026], with the Brouwer proof supplied by [harfe2026].
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Brouwer's fixed-point theorem** for the convex hull of a nonempty finite set in a real
normed space of any dimension, following the finite-span reduction in [vule2026]. -/
@[main_result, cite vule2026 "Brouwer/Polytope.lean, exists_fixedPoint_convexHull_of_finite"]
theorem brouwer_fixedPoint_convexHull {t : Set E} (ht : t.Finite) (hne : t.Nonempty)
    {f : E → E} (hmaps : MapsTo f (convexHull ℝ t) (convexHull ℝ t))
    (hf : ContinuousOn f (convexHull ℝ t)) :
    ∃ x ∈ convexHull ℝ t, f x = x := by
  classical
  let W := Submodule.span ℝ t
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ ht
  have hKW : convexHull ℝ t ⊆ W := convexHull_min Submodule.subset_span W.convex
  let s : Set W := (↑) ⁻¹' convexHull ℝ t
  have himg : ((↑) : W → E) '' s = convexHull ℝ t :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  have hconv : Convex ℝ s := (convex_convexHull ℝ t).linear_preimage W.subtype
  have hcomp : IsCompact s := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact ht.isCompact_convexHull ℝ
  have hsne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, Submodule.subset_span hx⟩, subset_convexHull ℝ t hx⟩
  let g : W → W := fun w ↦ if h : f w ∈ W then ⟨f w, h⟩ else w
  have hg : ∀ w ∈ s, (g w : E) = f w := fun w hw ↦ by
    have h : f w ∈ W := hKW (hmaps hw)
    simp [g, h]
  have hgmaps : MapsTo g s s := fun w hw ↦ by
    change (g w : E) ∈ convexHull ℝ t
    rw [hg w hw]
    exact hmaps hw
  have hgcont : ContinuousOn g s := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hf.comp continuous_subtype_val.continuousOn fun w hw ↦ hw).congr fun w hw ↦ hg w hw
  obtain ⟨w, hw, hgw⟩ := brouwer_fixedPoint hconv hcomp hsne hgmaps hgcont
  exact ⟨w, hw, by rw [← hg w hw, hgw]⟩

end OptimizationDynamics
