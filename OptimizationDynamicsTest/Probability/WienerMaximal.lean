/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerMaximal
import OptimizationDynamics.Probability.WienerPredictableSteps
import OptimizationDynamics.Foundations.Probability.Martingale.DoobL2
import Mathlib.Tactic.NormNum

/-! # Actual continuous Wiener path-maximum regressions -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerMaximalRegression

private noncomputable def constantStep : PredictableL2 wienerMeasure wienerFiltration 2 :=
  wienerStepIntegrand 2 0 2 (by norm_num) le_rfl (fun _ ↦ 3) measurable_const (memLp_const 3)

private theorem constantStep_energy : ‖constantStep‖ ^ 2 = 18 := by
  unfold constantStep
  rw [wienerStepIntegrand_norm_sq]
  norm_num

-- A genuine continuous Brownian path maximum has L2 membership and a nonzero bound.
example :
    MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ⨆ t : Set.Iic (2 : ℝ≥0),
      |3 * (ω t - ω 0)|) 2 wienerMeasure ∧
      (∫ ω : C(ℝ≥0, ℝ), (⨆ t : Set.Iic (2 : ℝ≥0),
        |3 * (ω t - ω 0)|) ^ 2 ∂wienerMeasure) ≤ 72 := by
  have h := wienerItoIntegralProcess_doob_l2 2 constantStep
  have heq : (fun ω ↦ ⨆ t : Set.Iic (2 : ℝ≥0),
      |wienerItoIntegralProcess 2 constantStep t ω|) =ᵐ[wienerMeasure]
      (fun ω ↦ ⨆ t : Set.Iic (2 : ℝ≥0), |3 * (ω t - ω 0)|) := by
    filter_upwards [wienerStepIntegrand_process 2 0 2 (by norm_num) le_rfl
      (fun _ ↦ 3) measurable_const (memLp_const 3)] with ω hω
    apply iSup_congr
    intro t
    rw [show wienerItoIntegralProcess 2 constantStep t ω =
      3 * (ω (min 2 t) - ω (min 0 t)) from hω t t.property]
    rw [min_eq_right (show (t : ℝ≥0) ≤ 2 from t.property),
      min_eq_left (show (0 : ℝ≥0) ≤ t from zero_le)]
  refine ⟨h.1.ae_eq heq, ?_⟩
  rw [← integral_congr_ae (heq.mono (fun _ he ↦ congrArg (fun x : ℝ ↦ x ^ 2) he))]
  rw [constantStep_energy] at h
  norm_num at h
  exact h.2

private theorem coordinate_one_measurable :
    Measurable[wienerFiltration 1] (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) :=
  (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable

private theorem coordinate_one_memLp : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) 2 wienerMeasure :=
  (isBrownianReal_wienerMeasure.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two

private noncomputable def unboundedStep : PredictableL2 wienerMeasure wienerFiltration 5 :=
  wienerStepIntegrand 5 1 3 (by norm_num) (by norm_num)
    (fun ω ↦ ω 1) coordinate_one_measurable coordinate_one_memLp

-- The past coefficient W_1 is unbounded; no supplied path-maximum certificate is needed.
example : MemLp (fun ω ↦ ⨆ t : Set.Iic (5 : ℝ≥0),
    |wienerItoIntegralProcess 5 unboundedStep t ω|) 2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic (5 : ℝ≥0),
        |wienerItoIntegralProcess 5 unboundedStep t ω|) ^ 2 ∂wienerMeasure) ≤ 8 := by
  have h := wienerItoIntegralProcess_doob_l2 5 unboundedStep
  have he : ‖unboundedStep‖ ^ 2 = 2 := by
    unfold unboundedStep
    rw [wienerStepIntegrand_norm_sq]
    have hc := isBrownianReal_wienerMeasure.covariance_eval (1 : ℝ≥0) 1
    have hm := isBrownianReal_wienerMeasure.integral_eval (1 : ℝ≥0)
    have hs : (∫ ω : C(ℝ≥0, ℝ), ω 1 ^ 2 ∂wienerMeasure) = 1 := by
      simpa only [covariance, hm, sub_zero, min_self, NNReal.coe_one, pow_two] using hc
    rw [hs]
    norm_num
  rw [he] at h
  norm_num at h
  exact h

-- A zero horizon includes its only time, and the actual maximum is zero.
example (φ : PredictableL2 wienerMeasure wienerFiltration 0) :
    (∫ ω, (⨆ t : Set.Iic (0 : ℝ≥0), |wienerItoIntegralProcess 0 φ t ω|) ^ 2
      ∂wienerMeasure) = 0 := by
  have he : (fun ω ↦ ⨆ t : Set.Iic (0 : ℝ≥0),
      |wienerItoIntegralProcess 0 φ t ω|) =ᵐ[wienerMeasure] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [wienerItoIntegralProcess_zero_time 0 φ] with ω hω
    have hpoint (t : Set.Iic (0 : ℝ≥0)) : wienerItoIntegralProcess 0 φ t ω = 0 := by
      have ht : (t : ℝ≥0) = 0 := le_antisymm t.property zero_le
      simpa only [ht, Pi.zero_apply] using hω
    let : Nonempty (Set.Iic (0 : ℝ≥0)) := ⟨⟨0, show (0 : ℝ≥0) ≤ 0 from le_rfl⟩⟩
    simp [hpoint]
  calc
    _ = ∫ _ : C(ℝ≥0, ℝ), (0 : ℝ) ^ 2 ∂wienerMeasure :=
      integral_congr_ae (he.mono (fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h))
    _ = 0 := by simp

end WienerMaximalRegression
