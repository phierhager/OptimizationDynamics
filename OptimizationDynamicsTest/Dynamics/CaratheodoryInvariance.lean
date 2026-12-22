/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Actual invariant balls, input gain attainment, and required hypotheses -/

noncomputable section

open Filter MeasureTheory Set ODE
open scoped Topology

namespace OptimizationDynamicsTest.CaratheodoryInvariance

private theorem damping :
    IsLocallyCaratheodoryLipschitz (fun _ (x : ℝ) ↦ -x) (fun _ ↦ 1) := by
  refine ⟨locallyIntegrable_const 1, .of_forall fun _ ↦ zero_le_one,
    fun _ ↦ aestronglyMeasurable_const, ?_, .of_forall fun _ x y ↦ ?_⟩
  · simpa only [neg_zero] using (locallyIntegrable_zero (ε'' := ℝ))
  · rw [show -x - -y = -(x - y) by ring, norm_neg, one_mul]

private theorem input_local : LocallyIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume :=
  locallyIntegrable_const 1

private theorem driven : IsLocallyCaratheodoryLipschitz
    (fun _ (x : ℝ) ↦ -x + (ContinuousLinearMap.id ℝ ℝ) 1) (fun _ ↦ 1) :=
  damping.add_linear_input (ContinuousLinearMap.id ℝ ℝ) input_local

private def curve (s x t : ℝ) := 1 + (x - 1) * Real.exp (-(t - s))

private lemma curve_ac (s x a b : ℝ) : AbsolutelyContinuousOnInterval (curve s x) a b := by
  have hc : ContDiff ℝ 1 (curve s x) :=
    contDiff_const.add (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg))
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private lemma curve_deriv (s x t : ℝ) :
    HasDerivAt (curve s x) (-curve s x t + (ContinuousLinearMap.id ℝ ℝ) 1) t := by
  have hd := ((((hasDerivAt_id t).sub_const s).neg.exp).const_mul (x - 1)).const_add 1
  apply hd.congr_deriv
  simp [curve]

private theorem driven_formula (s x t : ℝ) :
    driven.evolution s x t = 1 + (x - 1) * Real.exp (-(t - s)) := by
  have heq := driven.eq_evolution (x := curve s x) (s := s) (x₀ := x)
    (by simp [curve]) (curve_ac s x) (fun _ _ ↦ .of_forall (curve_deriv s x))
  exact (congrFun heq t).symm

private theorem driven_zero (t : ℝ) : driven.evolution 0 0 t = 1 - Real.exp (-t) := by
  rw [driven_formula]
  simp only [sub_zero, zero_sub, neg_one_mul]
  exact (sub_eq_add_neg _ _).symm

-- The input coupling, original drift and input data construct an actual nonconstant path.
example (t : ℝ) : driven.evolution 0 0 t = 1 - Real.exp (-t) := driven_zero t

example {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    ‖driven.evolution s x t‖ ≤ ‖x‖ * Real.exp (-(t - s) / 2) + 1 := by
  have hh := damping.evolution_norm_sub_le_of_bounded_input
    (ContinuousLinearMap.id ℝ ℝ) input_local hst (by norm_num : (0 : ℝ) < 1)
    zero_le_one 0 x (.of_forall fun _ y ↦ by simp [sq])
    (.of_forall fun _ ↦ by norm_num)
  rw [show -(t - s) / 2 = -(1 / 2 : ℝ) * (t - s) by ring]
  simpa only [sub_zero, ContinuousLinearMap.norm_id, mul_one, div_one] using hh

-- The explicit gain one is attained asymptotically by the actual trajectory from zero.
example : Tendsto (fun t : ℝ ↦ driven.evolution 0 0 t) atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simp_rw [driven_zero]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he

-- A nonzero center is part of the field criterion; no compactness of the ball is an input.
example {s t : ℝ} (hst : s ≤ t) :
    MapsTo (fun x ↦ driven.evolution s x t) (Metric.closedBall 1 1) (Metric.closedBall 1 1) := by
  apply driven.evolution_mapsTo_closedBall hst
  refine .of_forall fun _ y _ ↦ ?_
  simp only [ContinuousLinearMap.id_apply, Real.inner_apply]
  nlinarith [sq_nonneg (y - 1)]

-- Forward invariance gives no backward-invariance conclusion, even for an invertible evolution.
example : driven.evolution 0 0 (-1) ∉ Metric.closedBall 1 1 := by
  rw [driven_formula]
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  simp only [zero_sub, neg_one_mul, sub_zero, neg_neg, Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖1 + -Real.exp 1 - 1‖ = Real.exp 1 := by
    rw [add_sub_cancel_left, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hnorm]
  linarith

private theorem zero_drift :
    IsLocallyCaratheodoryLipschitz (fun _ (_ : ℝ) ↦ 0) (fun _ ↦ 0) :=
  isLocallyCaratheodoryLipschitz_forcing (locallyIntegrable_zero (ε'' := ℝ))

private theorem undamped : IsLocallyCaratheodoryLipschitz
    (fun _ (_ : ℝ) ↦ 0 + (ContinuousLinearMap.id ℝ ℝ) 1) (fun _ ↦ 0) :=
  zero_drift.add_linear_input (ContinuousLinearMap.id ℝ ℝ) input_local

private theorem undamped_formula (s x t : ℝ) : undamped.evolution s x t = x + (t - s) := by
  rw [undamped.evolution_eq_add_intervalIntegral]
  simp

-- Checking the derivative only beyond a more distant barrier can allow an actual crossing.
example :
    AbsolutelyContinuousOnInterval (undamped.evolution 0 1) 0 (1 / 2) ∧
      undamped.evolution 0 1 0 ≤ 1 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1 / 2)),
        2 < undamped.evolution 0 1 t → deriv (undamped.evolution 0 1) t ≤ 0) ∧
      1 < undamped.evolution 0 1 (1 / 2) := by
  refine ⟨undamped.absolutelyContinuousOnInterval_evolution 0 1 0 (1 / 2), by simp, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht hgt
    rw [undamped_formula] at hgt
    linarith [ht.2]
  · rw [undamped_formula]
    norm_num

-- Positive damping is essential: the same bounded input has an unbounded actual response at μ=0.
example : ∀ R : ℝ, ∃ t ≥ (0 : ℝ), R < ‖undamped.evolution 0 0 t‖ := by
  intro R
  let t := max R 0 + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨t, ht, ?_⟩
  rw [undamped.evolution_eq_add_intervalIntegral]
  simp only [ContinuousLinearMap.id_apply, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  dsimp [t]
  linarith [le_max_left R 0]

end OptimizationDynamicsTest.CaratheodoryInvariance
