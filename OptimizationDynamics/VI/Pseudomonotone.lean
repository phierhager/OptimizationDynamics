/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Pseudomonotone variational inequalities

Pairwise pseudomonotonicity transfers the sign of a feasible directional
pairing between its two endpoints. It implies the Stampacchia-to-Minty
direction and therefore gives a convex solution set under hemicontinuity.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → StrongDual ℝ E} {s : Set E} {x : E}

/-- Pairwise pseudomonotonicity of the operator on a set, in the sense used
for finite-dimensional VIs in [facchinei2004]. -/
def IsPseudomonotoneOn (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → 0 ≤ F x (y - x) → 0 ≤ F y (y - x)

/-- A positive margin variant of pairwise pseudomonotonicity. -/
def IsStronglyPseudomonotoneOn (μ : ℝ) (F : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → 0 ≤ F x (y - x) → μ * ‖y - x‖ ^ 2 ≤ F y (y - x)

theorem _root_.OptimizationDynamics.IsMonotoneOn.isPseudomonotoneOn (hF : IsMonotoneOn F s) :
    IsPseudomonotoneOn F s := by
  intro x hx y hy h
  have hm := hF hy hx
  simp only [sub_apply] at hm
  linarith

theorem IsStronglyPseudomonotoneOn.isPseudomonotoneOn {μ : ℝ}
    (hF : IsStronglyPseudomonotoneOn μ F s) (hμ : 0 ≤ μ) :
    IsPseudomonotoneOn F s :=
  fun _ hx _ hy h ↦ (mul_nonneg hμ (sq_nonneg _)).trans (hF hx hy h)

theorem IsPseudomonotoneOn.isMintySolution (hF : IsPseudomonotoneOn F s)
    (hx : IsVISolution F s x) : IsMintySolution F s x :=
  ⟨hx.mem, fun _ hy ↦ hF hx.mem hy (hx.2 hy)⟩

/-- The Stampacchia and Minty inequalities have the same solutions for a
hemicontinuous, pseudomonotone field on a convex set. See [facchinei2004]
for the generalized monotonicity hypotheses. -/
@[main_result, cite facchinei2004 "Minty formulation under pseudomonotonicity"
  (relation := generalizes)]
theorem isVISolution_iff_isMintySolution_of_isPseudomonotoneOn
    (hs : Convex ℝ s) (hF : IsPseudomonotoneOn F s) (hc : IsHemicontinuousOn F s) :
    IsVISolution F s x ↔ IsMintySolution F s x :=
  ⟨hF.isMintySolution, IsMintySolution.isVISolution hs hc⟩

/-- The Minty solution set is the intersection of the feasible set with closed half-spaces. -/
theorem mintySolutionSet_eq_inter :
    {x | IsMintySolution F s x} = s ∩ ⋂ y : s, {x | F y x ≤ F y y} := by
  ext x
  simp only [mem_ofPred_eq, IsMintySolution, mem_inter_iff, mem_iInter, map_sub, sub_nonneg]
  exact and_congr_right (fun _ ↦ ⟨fun h y ↦ h y.prop, fun h y hy ↦ h ⟨y, hy⟩⟩)

/-- The closed convex solution set property for the pseudomonotone VI in
[facchinei2004], obtained through its Minty formulation. -/
@[main_result, cite facchinei2004 "Convexity of pseudomonotone VI solution sets"
  (relation := generalizes)]
theorem _root_.OptimizationDynamics.pseudomonotoneVI_solutionSet_closedConvex
    (hs : Convex ℝ s) (hclosed : IsClosed s)
    (hF : IsPseudomonotoneOn F s) (hc : IsHemicontinuousOn F s) :
    IsClosed {x | IsVISolution F s x} ∧ Convex ℝ {x | IsVISolution F s x} := by
  have heq : {x | IsVISolution F s x} = {x | IsMintySolution F s x} :=
    Set.ext fun _ ↦ isVISolution_iff_isMintySolution_of_isPseudomonotoneOn hs hF hc
  rw [heq, mintySolutionSet_eq_inter]
  exact ⟨hclosed.inter (isClosed_iInter fun y ↦ isClosed_le (F y).continuous continuous_const),
    hs.inter (convex_iInter fun y ↦ (convex_Iic (F y y)).linear_preimage (F y).toLinearMap)⟩

/-- A strongly pseudomonotone field gives a quadratic Minty margin at each VI
solution. This gives uniqueness even when the field is only pseudomonotone
in the sense of [facchinei2004] away from the solution. -/
@[main_result, cite facchinei2004 "Strong pseudomonotonicity and uniqueness"
  (relation := generalizes)]
theorem _root_.OptimizationDynamics.vi_unique_of_strongPseudomonotonicity {μ : ℝ} {y : E}
    (hF : IsStronglyPseudomonotoneOn μ F s) (hμ : 0 < μ)
    (hx : IsVISolution F s x) (hy : IsVISolution F s y) : x = y := by
  have h := hF hx.mem hy.mem (hx.2 hy.mem)
  have ho := hy.2 hx.mem
  rw [← neg_sub y x, map_neg] at ho
  have hz : ‖y - x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    (h.trans (neg_nonneg.mp ho)) hμ
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hz (sq_nonneg _))))).symm

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (IsPseudomonotoneOn IsStronglyPseudomonotoneOn
  isVISolution_iff_isMintySolution_of_isPseudomonotoneOn mintySolutionSet_eq_inter)

namespace IsPseudomonotoneOn
export VI.IsPseudomonotoneOn (isMintySolution)
end IsPseudomonotoneOn

namespace IsStronglyPseudomonotoneOn
export VI.IsStronglyPseudomonotoneOn (isPseudomonotoneOn)
end IsStronglyPseudomonotoneOn

@[deprecated (since := "2026-12-13")]
alias VI.IsStronglyPseudomonotoneOn.eq_of_isVISolution :=
  vi_unique_of_strongPseudomonotonicity

@[deprecated (since := "2026-12-13")]
alias IsStronglyPseudomonotoneOn.eq_of_isVISolution :=
  vi_unique_of_strongPseudomonotonicity

@[deprecated (since := "2026-12-13")]
alias VI.isClosed_convex_viSolutionSet_of_isPseudomonotoneOn :=
  pseudomonotoneVI_solutionSet_closedConvex

@[deprecated (since := "2026-12-13")]
alias isClosed_convex_viSolutionSet_of_isPseudomonotoneOn :=
  pseudomonotoneVI_solutionSet_closedConvex

end OptimizationDynamics
