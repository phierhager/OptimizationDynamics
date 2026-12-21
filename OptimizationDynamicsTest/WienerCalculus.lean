/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.LipschitzSDE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Nonlinear chain rules and actual scalar Wiener SDE regressions -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerCalculusRegression

private def pastEvent : Set C(ℝ≥0, ℝ) := {ω | ω 1 ≤ 0}

private theorem measurable_pastEvent : MeasurableSet[wienerFiltration 1] pastEvent :=
  measurableSet_le (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable
    measurable_const

private noncomputable def gated : PredictableL2 wienerMeasure wienerFiltration 3 :=
  predictableIndicator wienerMeasure wienerFiltration 3 1 3 (by norm_num) le_rfl
    pastEvent measurable_pastEvent

-- An original past decision gates the original coordinate increment up to the intermediate time 2.
example :
    (fun ω ↦ wienerItoIntegralAt 3 2 gated ω) =ᵐ[wienerMeasure]
      (fun ω : C(ℝ≥0, ℝ) ↦ if ω 1 ≤ 0 then ω 2 - ω 1 else 0) := by
  have h := wienerItoIntegralAt_predictableIndicator 3 2 1 3 (by norm_num) le_rfl
    pastEvent measurable_pastEvent
  have hmin : min (3 : ℝ≥0) 2 = 2 := min_eq_right (by norm_num)
  simp only [hmin] at h
  filter_upwards [h] with ω hω
  by_cases hh : ω 1 ≤ 0 <;> simpa [gated, pastEvent, Set.indicator, hh] using hω

-- The actual continuous version has conditional mean zero before the gated interval starts.
example :
    wienerMeasure[wienerItoIntegralProcess 3 gated 2 | wienerFiltration 1]
      =ᵐ[wienerMeasure] 0 := by
  have h := (wienerItoIntegralProcess_martingale 3 gated).condExp_ae_eq
    (i := (⟨1, by norm_num⟩ : Set.Iic (3 : ℝ≥0)))
    (j := (⟨2, by norm_num⟩ : Set.Iic (3 : ℝ≥0))) (by norm_num)
  have hzero : wienerItoIntegralProcess 3 gated 1 =ᵐ[wienerMeasure] 0 := by
    have hrect := wienerItoIntegralAt_predictableIndicator 3 1 1 3 (by norm_num) le_rfl
      pastEvent measurable_pastEvent
    filter_upwards [wienerItoIntegralProcess_modification 3 gated (t := 1) (by norm_num), hrect]
      with ω hm hr
    rw [hm]
    simpa [gated] using hr
  exact h.trans hzero

-- The nonlinear sine rule has its negative half-variance correction for a random
-- predictable integrand. The new stochastic integrand is constructed by the theorem.
example :
    ∃ Γ : PredictableL2 wienerMeasure wienerFiltration 3,
      (⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) 3
        wienerFiltration] fun z ↦
          Real.cos (wienerItoProcess 3 0 gated gated z.1 z.2) * gated z) ∧
      (fun ω ↦ Real.sin (wienerItoProcess 3 0 gated gated 3 ω)) =ᵐ[wienerMeasure] fun ω ↦
        wienerItoIntegral 3 Γ ω + ∫ s in Set.Ioc 0 3,
          (Real.cos (wienerItoProcess 3 0 gated gated s ω) * gated (s, ω) -
            Real.sin (wienerItoProcess 3 0 gated gated s ω) * gated (s, ω) ^ 2 / 2)
          ∂brownianTimeMeasure := by
  obtain ⟨Γ, hΓ, h⟩ := wiener_ito_formula 3 0 gated gated
    Real.hasDerivAt_sin Real.hasDerivAt_cos Real.continuous_sin.neg
    Real.abs_cos_le_one (fun x ↦ by simpa using Real.abs_sin_le_one x)
  refine ⟨Γ, hΓ, ?_⟩
  filter_upwards [h] with ω hω
  simp only [Real.sin_zero, sub_zero] at hω
  rw [hω]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _hs
  ring

-- Original Ornstein-Uhlenbeck coefficients on horizon 7, with initial value 5 and volatility 3.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun x ↦ -2 * x) (fun _ ↦ 3) 5 X H ∧
        (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 7)) ∧
          ∀ (Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (K : PredictableL2 wienerMeasure wienerFiltration 7),
            IsWienerSDESolution 7 (fun x ↦ -2 * x) (fun _ ↦ 3) 5 Y K →
              ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ 7, Y t ω = X t ω := by
  have hb : LipschitzWith 2 (fun x : ℝ ↦ -2 * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show -2 * x - -2 * y = -2 * (x - y) by ring, abs_mul]
    norm_num
  exact exists_unique_wiener_lipschitz_sde 7 hb (LipschitzWith.const 3) 5

-- The constructed solution of zero drift and zero diffusion has the actual constant path,
-- simultaneously for all times. This identifies the solver's output through its original equation.
example (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun _ ↦ 0) (fun _ ↦ 0) x₀ X H ∧
        ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ 7, X t ω = x₀ := by
  obtain ⟨X, H, hX, _hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde 7
    (LipschitzWith.const 0) (LipschitzWith.const 0) x₀
  have hH : H = 0 := by
    apply Lp.ext
    exact hX.diffusion.trans (Lp.coeFn_zero ℝ 2 _).symm
  subst H
  refine ⟨X, 0, hX, ?_⟩
  filter_upwards [hX.integral_equation, wienerItoIntegralProcess_zero 7] with ω he hz t ht
  simpa [hz t ht] using he t ht

end WienerCalculusRegression
