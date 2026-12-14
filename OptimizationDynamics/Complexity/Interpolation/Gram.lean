/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Complexity.Interpolation.Smooth

/-!
# Gram form of the smooth convex interpolation test

With point and gradient vectors stacked into one family, each inequality is
linear in the Gram entries and the function values. The test can be used to
check finite first-order data without expanding their vector coordinates.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The smooth convex interpolation inequality written in an indexed Gram matrix. The left
    indices refer to query points and the right indices to the corresponding gradients. -/
def SmoothInterpolationGramConstraint (L : ℝ) (v : I → ℝ)
    (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) (i j : I) : Prop :=
  v i + (G (.inr i) (.inl j) - G (.inr i) (.inl i)) +
    L⁻¹ / 2 * (G (.inr j) (.inr j) - 2 * G (.inr j) (.inr i) + G (.inr i) (.inr i)) ≤ v j

/-- **Gram certificate for finite smooth convex data.** The Gram form of [taylor2017],
    Section 3, applied to the Gram matrix of the prescribed query points and gradients. -/
@[main_result, cite taylor2017 "Section 3, Gram reformulation" (relation := specializes)]
theorem smoothConvex_gramInterpolation_iff [CompleteSpace H] [Finite I] [Nonempty I]
    {L : NNReal} (hL : 0 < (L : ℝ)) (x g : I → H) (v : I → ℝ) :
    (∃ (f : H → ℝ) (F : H → H), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧ LipschitzWith L F ∧
      (∀ i, f (x i) = v i ∧ F (x i) = g i)) ↔
    ∀ i j, SmoothInterpolationGramConstraint L v (Matrix.gram ℝ (Sum.elim x g)) i j := by
  rw [smoothConvex_interpolation_iff hL]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [norm_sub_sq_real (g j) (g i)]
  simp only [SmoothInterpolationGramConstraint, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
    inner_sub_right, ← real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith only [h]

alias smoothConvex_interpolation_iff_gram := smoothConvex_gramInterpolation_iff

@[deprecated (since := "2026-12-13")]
alias exists_smoothConvex_interpolant_iff_gram :=
  OptimizationDynamics.smoothConvex_gramInterpolation_iff

end OptimizationDynamics
