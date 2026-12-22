/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Meta.Provenance

/-!
# An intrinsic KL example with actual subgradients

The norm has a local subdifferential KL inequality at every point of every real normed
space, with the identity desingularizer. Hahn–Banach supplies actual subgradients;
convexity gives the unit lower bound away from zero.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace OptimizationDynamics.VariationalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convex_epigraph_norm :
    Convex ℝ {p : E × ℝ | (‖p.1‖ : EReal) ≤ (p.2 : EReal)} := by
  have h : ConvexOn ℝ (univ : Set E) (fun x ↦ ‖x‖) := convexOn_univ_norm
  simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using h.convex_epigraph

/-- Every norm-limiting subgradient of the norm at a nonzero point has norm at least one. -/
theorem one_le_norm_of_mem_limitingSubdiff_norm {x : E} (hx : x ≠ 0)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ limitingSubdiff (fun y : E ↦ (‖y‖ : EReal)) x) :
    1 ≤ ‖ξ‖ := by
  rw [limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph convex_epigraph_norm] at hξ
  have hs := (mem_frechetSubdiff_iff_of_convex_epigraph convex_epigraph_norm).mp hξ |>.2.2 0
  simp only [EReal.toReal_coe, zero_sub, map_neg, norm_zero, EReal.coe_le_coe_iff] at hs
  have hsupport : ‖x‖ ≤ ξ x := by linarith
  have hupper := (Real.le_norm_self (ξ x)).trans (ξ.le_opNorm x)
  nlinarith [norm_pos_iff.mpr hx]

/-- Hahn–Banach constructs a norm-limiting subgradient of the norm at every point. -/
theorem nonempty_limitingSubdiff_norm (x : E) :
    (limitingSubdiff (fun y : E ↦ (‖y‖ : EReal)) x).Nonempty := by
  obtain ⟨ξ, hξ, hx⟩ := (isLocallyLipschitzWithAt_norm (0 : E)).exists_mem_clarkeSubdiff_apply_eq x
  rw [clarkeDirDeriv_norm_zero, EReal.coe_eq_coe_iff] at hx
  have hnorm := (isLocallyLipschitzWithAt_norm (0 : E)).norm_le_of_mem_clarkeSubdiff hξ
  refine ⟨ξ, frechetSubdiff_subset_limitingSubdiff _ _
    (mem_frechetSubdiff_of_subgradient (by simp) (by simp) fun y ↦ ?_)⟩
  simp only [EReal.toReal_coe, map_sub, hx, EReal.coe_le_coe_iff]
  have hy := ((Real.le_norm_self (ξ y)).trans (ξ.le_opNorm y)).trans
    ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg y)).trans_eq (one_mul _))
  linarith

/-- **KL property of the norm.** Every point of any real normed space has the intrinsic
norm-limiting KL property for the norm, with identity desingularizer. The subdifferentials
are nonempty by `nonempty_limitingSubdiff_norm`; the estimate is nonvacuous in nonzero
spaces and requires no finite dimensionality or completeness. -/
@[main_result, folklore]
theorem hasLocalSubdiffKLAt_norm (x : E) :
    HasLocalSubdiffKLAt (fun y : E ↦ (‖y‖ : EReal)) x := by
  refine ⟨by simp, by simp, univ, univ_mem, 1, id, isDesingularizingOn_id one_pos,
    fun y _ _ _ hy ξ hξ ↦ ?_⟩
  have hyne : y ≠ 0 := by
    intro hzero
    simp only [hzero, norm_zero, EReal.toReal_coe] at hy
    exact (not_lt_of_ge (norm_nonneg x)) hy.1
  simpa only [deriv_id, one_mul] using one_le_norm_of_mem_limitingSubdiff_norm hyne hξ

end OptimizationDynamics.VariationalAnalysis
