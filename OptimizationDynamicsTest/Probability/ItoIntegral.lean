/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.ItoIntegral
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import Mathlib.Tactic.NormNum

/-! # Actual Wiener integration with deterministic and past-dependent integrands -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace ItoIntegralRegression

private noncomputable def band : PredictableL2 wienerMeasure wienerFiltration 3 :=
  predictableIndicator wienerMeasure wienerFiltration 3 1 3 (by norm_num) le_rfl
    Set.univ MeasurableSet.univ

private theorem band_ae :
    (fun ω ↦ wienerItoIntegral 3 band ω) =ᵐ[wienerMeasure]
      (fun ω : C(ℝ≥0, ℝ) ↦ ω 3 - ω 1) := by
  simpa only [band, Set.indicator_univ] using
    wienerItoIntegral_predictableIndicator 3 1 3 (by norm_num) le_rfl
      Set.univ MeasurableSet.univ

-- The original event is decided by the observed coordinate at the left endpoint.
private def pastEvent : Set C(ℝ≥0, ℝ) := {ω | ω 1 ≤ 0}

private theorem measurable_pastEvent : MeasurableSet[wienerFiltration 1] pastEvent :=
  measurableSet_le (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable
    measurable_const

private noncomputable def gatedBand : PredictableL2 wienerMeasure wienerFiltration 3 :=
  predictableIndicator wienerMeasure wienerFiltration 3 1 3 (by norm_num) le_rfl
    pastEvent measurable_pastEvent

private theorem gatedBand_ae :
    (fun ω ↦ wienerItoIntegral 3 gatedBand ω) =ᵐ[wienerMeasure]
      pastEvent.indicator (fun ω : C(ℝ≥0, ℝ) ↦ ω 3 - ω 1) :=
  wienerItoIntegral_predictableIndicator 3 1 3 (by norm_num) le_rfl
    pastEvent measurable_pastEvent

-- The actual integrand is the original predictable time-event indicator.
example :
    (gatedBand : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ)
      =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) 3
        wienerFiltration]
      (Set.Ioc (1 : ℝ≥0) 3 ×ˢ pastEvent).indicator (fun _ ↦ (1 : ℝ)) :=
  predictableIndicator_ae 3 1 3 (by norm_num) le_rfl pastEvent measurable_pastEvent

-- The deterministic interval integral has the actual Brownian second moment 3 - 1 = 2.
private theorem band_norm_sq : ‖wienerItoIntegral 3 band‖ ^ 2 = 2 := by
  rw [MathFin.lp_two_norm_sq]
  calc
    _ = ∫ ω : C(ℝ≥0, ℝ), (ω 3 - ω 1) ^ 2 ∂wienerMeasure := by
      apply integral_congr_ae
      filter_upwards [band_ae] with ω hω
      rw [hω]
    _ = 2 := by
      convert MathFin.ItoIsometryAdapted.integral_increment_sq
        isBrownianReal_wienerMeasure.toIsPreBrownianReal (by norm_num : (1 : ℝ≥0) ≤ 3)
        using 1
      norm_num

-- The original predictable input has the same computed norm, without a supplied isometry.
example : ‖band‖ ^ 2 = 2 := by
  rw [← wienerItoIntegral_norm 3 band]
  exact band_norm_sq

-- A nonconstant event measurable in the past gates the original future increment.
example :
    (fun ω ↦ wienerItoIntegral 3 gatedBand ω) =ᵐ[wienerMeasure]
      (fun ω : C(ℝ≥0, ℝ) ↦ if ω 1 ≤ 0 then ω 3 - ω 1 else 0) := by
  filter_upwards [gatedBand_ae] with ω hω
  by_cases h : ω 1 ≤ 0 <;> simpa [pastEvent, Set.indicator, h] using hω

-- Independence of the original future increment makes the past-gated integral centered.
example : ∫ ω, wienerItoIntegral 3 gatedBand ω ∂wienerMeasure = 0 := by
  rw [integral_congr_ae gatedBand_ae]
  have h := MathFin.ItoIsometryAdapted.integral_adapted_mul_increment
    isFilteredPreBrownian_wienerMeasure (by norm_num : (1 : ℝ≥0) ≤ 3)
    (measurable_const.indicator measurable_pastEvent :
      Measurable[wienerFiltration 1] (pastEvent.indicator (fun _ ↦ (1 : ℝ))))
  convert h using 1
  congr 1
  funext ω
  by_cases hω : ω ∈ pastEvent <;> simp [Set.indicator, hω]

-- The construction includes zero horizon on the actual original probability.
example :
    ∃! I : PredictableL2 wienerMeasure wienerFiltration 0 →L[ℝ] Lp ℝ 2 wienerMeasure,
      IsBrownianItoIntegral (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) 0 I :=
  existsUnique_wiener_ito_integral 0

end ItoIntegralRegression
