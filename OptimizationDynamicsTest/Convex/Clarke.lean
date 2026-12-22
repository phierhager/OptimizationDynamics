/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Prox.ClarkeConvex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonsmooth Clarke gradients and attained mean values

The concave cusp has a nontrivial Clarke gradient even though its existing convex
subdifferential is empty. A mean-value functional for the norm on a segment crossing zero
has a genuinely fractional slope. Weak-star compactness does not assert norm compactness
in an infinite-dimensional dual. Strict differentiability collapses the gradient, while
ordinary continuity does not even imply the local Lipschitz hypotheses.
-/

noncomputable section

open Set Filter Topology
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.Clarke

-- A nonconvex local maximum has the full interval of dual slopes, not a singleton.
example : clarkeSubdiff (fun x : ℝ ↦ -|x|) 0 =
      {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Icc (-1) 1} ∧
    OptimizationDynamics.subdifferentialOn (fun x : ℝ ↦ -|x|) univ 0 = ∅ := by
  refine ⟨clarkeSubdiff_neg_abs_zero, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hpos := hv.2 1 (mem_univ _)
  have hneg := hv.2 (-1) (mem_univ _)
  norm_num at hpos hneg
  linarith

-- The nonsmooth norm attains a mean-value dual functional with slope one third.
example : ∃ z ∈ Ioo (-1 : ℝ) 2, ∃ ξ ∈ clarkeSubdiff (fun x : ℝ ↦ ‖x‖) z,
    ξ 1 = 1 / 3 := by
  obtain ⟨z, hz, ξ, hξ, hmean⟩ := exists_mem_openSegment_clarkeSubdiff_eq
    (f := fun x : ℝ ↦ ‖x‖) (by norm_num : (-1 : ℝ) ≠ 2)
    (fun x _ ↦ (isLocallyLipschitzWithAt_norm x).isLocallyLipschitzAt)
  refine ⟨z, ?_, ξ, hξ, ?_⟩
  · simpa [openSegment_eq_Ioo (by norm_num : (-1 : ℝ) < 2)] using hz
  · have hξ3 : ξ (3 : ℝ) = 3 * ξ 1 := by
      simpa only [smul_eq_mul, mul_one] using ξ.map_smul (3 : ℝ) (1 : ℝ)
    norm_num at hmean
    rw [hξ3] at hmean
    linarith

-- Every direction of a supremum-norm plane has an actually attained dual support.
example : ∃ ξ ∈ clarkeSubdiff (fun p : ℝ × ℝ ↦ ‖p‖) 0,
    ‖ξ‖ ≤ 1 ∧ ξ (3, -4) = 4 := by
  have hnorm := isLocallyLipschitzWithAt_norm (0 : ℝ × ℝ)
  obtain ⟨ξ, hξ, heq⟩ := hnorm.exists_mem_clarkeSubdiff_apply_eq (3, -4)
  refine ⟨ξ, hξ, (isLocallyLipschitzWithAt_norm 0).norm_le_of_mem_clarkeSubdiff hξ, ?_⟩
  rw [clarkeDirDeriv_norm_zero, EReal.coe_eq_coe_iff] at heq
  norm_num [Prod.norm_def] at heq
  exact heq

-- An infinite-dimensional continuous dual gives weak-star, rather than norm, compactness.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ (StrongDual ℝ E)) :
    IsCompact (WeakDual.toStrongDual ⁻¹' clarkeSubdiff (fun x : E ↦ ‖x‖) 0 :
      Set (WeakDual ℝ E)) ∧ ¬ IsCompact (clarkeSubdiff (fun x : E ↦ ‖x‖) 0) := by
  refine ⟨(isLocallyLipschitzWithAt_norm 0).isCompact_weakDual_clarkeSubdiff, ?_⟩
  rw [clarkeSubdiff_norm_zero_eq_closedBall]
  intro hc
  exact hinf (FiniteDimensional.of_isCompact_closedBall ℝ (by norm_num) hc)

-- Strictly differentiable maps collapse to their unique actual derivative.
example (x : ℝ) : clarkeSubdiff (fun y : ℝ ↦ y ^ 2) x =
    {ContinuousLinearMap.toSpanSingleton ℝ (2 * x)} := by
  have h := (hasStrictDerivAt_id x).pow 2
  convert! h.hasStrictFDerivAt.clarkeSubdiff_eq_singleton using 1
  simp

-- The existing convex graph and the new gradient agree for a nonsmooth convex norm.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : H) :
    v ∈ OptimizationDynamics.subdifferentialOn (fun x : H ↦ ‖x‖) univ 0 ↔
      ‖innerSL ℝ v‖ ≤ 1 := by
  rw [OptimizationDynamics.Prox.mem_subdifferentialOn_univ_iff_mem_clarkeSubdiff
    (convexOn_norm (s := univ) convex_univ) continuous_norm.continuousAt,
    clarkeSubdiff_norm_zero]
  rfl

-- A norm is not strictly differentiable at zero in any nontrivial normed space.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ ∃ f' : E →L[ℝ] ℝ, HasStrictFDerivAt (fun x : E ↦ ‖x‖) f' 0 := by
  rintro ⟨f', hf'⟩
  have hnt := nontrivial_clarkeSubdiff_norm_zero (E := E)
  rw [hf'.clarkeSubdiff_eq_singleton] at hnt
  exact (subsingleton_singleton.not_nontrivial hnt)

-- Continuity alone does not meet the local Lipschitz condition, even on the real line.
example : Continuous (fun x : ℝ ↦ Real.sqrt ‖x‖) ∧
    ¬ IsLocallyLipschitzAt (fun x : ℝ ↦ Real.sqrt ‖x‖) 0 :=
  ⟨Real.continuous_sqrt.comp continuous_norm, not_isLocallyLipschitzAt_sqrt_norm_zero⟩

end OptimizationDynamicsTest.Clarke
