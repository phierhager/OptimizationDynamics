/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.BregmanResolvent
import OptimizationDynamics.Operator.VariableMetricSplitting
import OptimizationDynamics.Dynamics.ProjectedFlow.HypomonotoneResolvent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries

/-!
# Verification tests for Section 7.15–7.17

Tests `BregmanResolvent`, `VariableMetricSplitting`, and `HypomonotoneResolvent`.

Concrete non-vacuous witnesses on `ℝ` (including the non-Euclidean exponential Bregman potential,
non-constant summable-drift variable metric `M k = (1 + 1 / (k + 1)²) • id`, and the sharp
nonmonotone `-id` cohypomonotone resolvent) plus `#print axioms` on all 12 `@[main_result]`
declarations.
-/

namespace OptimizationDynamicsTest.BregmanHypoChecked

open Set Filter
open OptimizationDynamics OptimizationDynamics.SetValuedOperator
open OptimizationDynamics.VariableMetric
open scoped Topology InnerProductSpace

/-! ### `7.15`: non-Euclidean exponential Legendre potential on `ℝ` -/

private lemma isLegendreOn_exp : IsLegendreOn (univ : Set ℝ) Real.exp where
  nonempty := univ_nonempty
  isOpen := isOpen_univ
  strictConvexOn := strictConvexOn_exp
  differentiableOn := Real.differentiable_exp.differentiableOn
  essentiallySmooth _ _ _ hx := by simp [frontier_univ] at hx

example (x : ℝ) :
    x ∈ bregmanResolvent (BanachSetValued.ofFDerivOn (univ : Set ℝ) fun u ↦ u ^ 2 / 2)
      (BregmanRegularizerOn.ofDifferentiableConvex isOpen_univ
        strictConvexOn_exp.convexOn Real.differentiable_exp.differentiableOn) 1 x ↔ x = 0 := by
  have hconv_sq : ConvexOn ℝ (univ : Set ℝ) (fun u : ℝ ↦ u ^ 2 / 2) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
    change (s * a + t * b) ^ 2 / 2 ≤ s * (a ^ 2 / 2) + t * (b ^ 2 / 2)
    have ht_eq : t = 1 - s := by linarith
    rw [ht_eq]
    have h1 : 0 ≤ s * (1 - s) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hs (by linarith)) (sq_nonneg (a - b))
    linarith
  have hmono : (BanachSetValued.ofFDerivOn (univ : Set ℝ) fun u ↦ u ^ 2 / 2).IsMonotone :=
    BanachSetValued.isMonotone_ofFDerivOn isOpen_univ hconv_sq
      (((differentiable_id.pow 2).div_const 2).differentiableOn)
  rw [(bregman_resolvent_single_valued_and_fixed_points isLegendreOn_exp hmono one_pos).2
    x (mem_univ x)]
  simp only [BanachSetValued.zeros, BanachSetValued.ofFDerivOn, mem_univ, ↓reduceIte,
    mem_singleton_iff]
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
    have := (hasDerivAt_pow 2 x).div_const 2
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using this
  constructor
  · intro h
    have h1 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) h
    rw [zero_apply, hd.hasFDerivAt.fderiv] at h1
    simpa using h1.symm
  · rintro rfl
    change 0 = fderiv ℝ (fun u : ℝ ↦ u ^ 2 / 2) 0
    rw [hd.hasFDerivAt.fderiv]
    ext; simp

/-! ### `7.16`: non-constant summable-drift variable metric on `ℝ` -/

private noncomputable def driftMetric (k : ℕ) : ℝ →L[ℝ] ℝ :=
  (1 + ((k + 1 : ℝ) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ

private lemma isSPD_driftMetric (k : ℕ) : IsSPDMetric (driftMetric k) 1 2 where
  symm x y := by
    simp only [driftMetric, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  αlo_pos := one_pos
  lower x := by
    simp only [metricNormSq, driftMetric, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul]
    have hnn : 0 ≤ ((k + 1 : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith [sq_nonneg x, mul_nonneg hnn (sq_nonneg x),
      mul_nonneg (mul_nonneg hnn hnn) (sq_nonneg x)]
  upper x := by
    simp only [metricNormSq, driftMetric, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : ((k + 1 : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
    nlinarith [sq_nonneg x]

private lemma hasSummableDrift_driftMetric :
    HasSummableMetricDrift driftMetric (fun k ↦ ((k + 1 : ℝ) ^ 2)⁻¹) where
  nonneg k := by positivity
  summable := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hs := (summable_nat_add_iff 1).mpr h
    refine hs.congr fun k ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  step k x := by
    simp only [metricNormSq, driftMetric, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    have hanti : (((k + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹ ≤ ((k + 1 : ℝ) ^ 2)⁻¹ := by
      gcongr
      omega
    have hnn : 0 ≤ ((k + 1 : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith [sq_nonneg x, mul_nonneg hnn (sq_nonneg x),
      mul_nonneg (mul_nonneg hnn hnn) (sq_nonneg x)]

example : (∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦ metricNormSq (driftMetric k) ((0 : ℝ) - 0))
    atTop (𝓝 L)) := by
  have hmono : (ofFunction (fun x : ℝ ↦ x)).IsMonotone := by
    rintro x y _ _ rfl rfl
    simp [sq_nonneg]
  exact (variable_metric_ppa_convergence isSPD_driftMetric hasSummableDrift_driftMetric hmono
    (fun _ ↦ one_pos) (x := fun _ ↦ 0) (fun k ↦ by
      simp [metricResolvent, ofFunction]) (z := 0) (by simp [zeros, ofFunction])).2.1

/-! ### `7.17`: nonmonotone `-id` operator hitting exact `2 ρ` sharpness -/

example : (ofFunction (fun x : ℝ ↦ -x)).IsCohypomonotone 1 ∧
    ¬ (ofFunction (fun x : ℝ ↦ -x)).IsMonotone ∧
    (∀ α, α < 1 → ¬ IsAveraged α (fun x : ℝ ↦ -x)) := by
  have h := cohypomonotone_sharp_nonexpansive_witness (H := ℝ) (μ := 1) one_pos
  have heq : (fun x : ℝ ↦ (-1 : ℝ) • x) = fun x : ℝ ↦ -x := funext fun x ↦ by simp
  rw [heq, inv_one] at h
  exact ⟨h.1, h.2.1, h.2.2.1.2.2⟩

#print axioms OptimizationDynamics.bregman_resolvent_firmly_nonexpansive
#print axioms OptimizationDynamics.bregman_resolvent_single_valued_and_fixed_points
#print axioms OptimizationDynamics.bregman_prox_eq_subdiff_resolvent
#print axioms OptimizationDynamics.bregman_proximal_point_fejer_and_sublinear
#print axioms OptimizationDynamics.VariableMetric.variable_metric_resolvent_firmly_nonexpansive
#print axioms OptimizationDynamics.VariableMetric.variable_metric_quasi_fejer_convergence
#print axioms OptimizationDynamics.VariableMetric.variable_metric_ppa_convergence
#print axioms OptimizationDynamics.VariableMetric.variable_metric_forward_backward_rate
#print axioms OptimizationDynamics.SetValuedOperator.cohypomonotone_iff_inv_hypomonotone
#print axioms OptimizationDynamics.SetValuedOperator.cohypomonotone_resolvent_averaged
#print axioms OptimizationDynamics.SetValuedOperator.hypomonotone_resolvent_lipschitz
#print axioms OptimizationDynamics.SetValuedOperator.cohypomonotone_sharp_nonexpansive_witness

end OptimizationDynamicsTest.BregmanHypoChecked
