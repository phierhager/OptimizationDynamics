/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerEuler
import OptimizationDynamics.Probability.WienerPredictableSteps
import OptimizationDynamics.Foundations.Probability.Ito.ItoIsometryAdapted
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unbounded original predictable coefficients and actual Euler grid states -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerEulerRegression

private theorem coordinate_one_measurable :
    Measurable[wienerFiltration 1] (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) :=
  (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable

private theorem coordinate_one_memLp : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) 2 wienerMeasure :=
  (isBrownianReal_wienerMeasure.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two

private theorem coordinate_one_second_moment :
    (∫ ω : C(ℝ≥0, ℝ), ω 1 ^ 2 ∂wienerMeasure) = 1 := by
  have hc := isBrownianReal_wienerMeasure.covariance_eval (1 : ℝ≥0) 1
  have hm := isBrownianReal_wienerMeasure.integral_eval (1 : ℝ≥0)
  simpa only [covariance, hm, sub_zero, min_self, NNReal.coe_one, pow_two] using hc

private noncomputable def coordinateStep : PredictableL2 wienerMeasure wienerFiltration 5 :=
  wienerStepIntegrand 5 1 3 (by norm_num) (by norm_num)
    (fun ω ↦ ω 1) coordinate_one_measurable coordinate_one_memLp

-- The unbounded original coefficient W_1 multiplies the actual future increment.
-- Every prefix, including times before 1 and after 3, has the clipped formula.
example :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ 5,
      wienerItoIntegralProcess 5 coordinateStep t ω =
        ω 1 * (ω (min 3 t) - ω (min 1 t)) :=
  wienerStepIntegrand_process 5 1 3 (by norm_num) (by norm_num)
    (fun ω ↦ ω 1) coordinate_one_measurable coordinate_one_memLp

example : variance (fun ω ↦ wienerItoIntegral 5 coordinateStep ω) wienerMeasure = 2 := by
  have hv := wienerStepIntegrand_variance 5 1 3 (by norm_num) (by norm_num)
    (fun ω ↦ ω 1) coordinate_one_measurable coordinate_one_memLp
  rw [coordinate_one_second_moment] at hv
  norm_num at hv
  exact hv

-- Four raw quarter-time Euler steps with nonzero constant drift and noise
-- telescope in the original coordinates without an innovation-law certificate.
example (ω : C(ℝ≥0, ℝ)) :
    wienerEulerState (fun _ ↦ 2) (fun _ ↦ 3) (1 / 4) 5 4 ω =
      7 + 3 * (ω 1 - ω 0) := by
  norm_num [wienerEulerState, wienerEulerTime]
  ring

-- At step size one, damping -x and noise x leave the actual second moment
-- equal to one at every step. This checks the boundary of discrete stability.
example (n : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -x) id 1 1 n ω ^ 2 ∂wienerMeasure) = 1 := by
  induction n with
  | zero => simp [wienerEulerState]
  | succ n hn =>
    have hZ := wienerEulerState_measurable (measurable_neg) measurable_id 1 1 n
    have hm := MathFin.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq
      isFilteredPreBrownian_wienerMeasure (wienerEulerTime_mono 1 (Nat.le_succ n)) hZ
    have hrec (ω : C(ℝ≥0, ℝ)) :
        wienerEulerState (fun x ↦ -x) id 1 1 (n + 1) ω =
          wienerEulerState (fun x ↦ -x) id 1 1 n ω *
            (ω (wienerEulerTime 1 (n + 1)) - ω (wienerEulerTime 1 n)) := by
      simp only [wienerEulerState, NNReal.coe_one, one_mul, id_eq, add_neg_cancel,
        zero_add]
    simp_rw [hrec, mul_pow]
    rw [hm, hn]
    simp [wienerEulerTime]

-- A strictly stable half step has the exact original second moment 4*(3/4)^n.
example (n : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -1 * x) (fun x ↦ 1 * x) (1 / 2) 2 n ω ^ 2
      ∂wienerMeasure) = 4 * (3 / 4 : ℝ) ^ n := by
  have h := wienerEulerState_linear_second_moment 1 1 (1 / 2) 2 n
  norm_num at h ⊢
  exact h

-- The same continuously stable damping/noise data grow as 3^n for step size two.
example (n : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -1 * x) (fun x ↦ 1 * x) 2 1 n ω ^ 2
      ∂wienerMeasure) = (3 : ℝ) ^ n := by
  have h := wienerEulerState_linear_second_moment 1 1 2 1 n
  norm_num at h ⊢
  exact h

example : Filter.Tendsto
    (fun n ↦ ∫ ω, wienerEulerState (fun x ↦ -1 * x) (fun x ↦ 1 * x)
      (1 / 2) 2 n ω ^ 2 ∂wienerMeasure) Filter.atTop (nhds 0) :=
  wienerEulerState_linear_second_moment_tendsto 1 1 (1 / 2) 2 (by norm_num)

-- At the boundary the strict contraction criterion fails, as the exact moment test above shows.
example : ¬ ((1 : ℝ) ^ 2 * (1 : ℝ≥0) + (1 : ℝ) ^ 2 < 2 * 1) := by norm_num

end WienerEulerRegression
