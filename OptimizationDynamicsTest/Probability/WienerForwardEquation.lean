/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Probability.WienerStopping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Original diffusion laws, prefix moments and nonlinear generator regressions -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerForwardRegression

-- A nonzero diffusion and nonzero drift construct actual laws. At the intermediate
-- time 4 their mean is 5 + 2*4 = 13, within the same horizon-7 solution.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun _ ↦ 2) (fun _ ↦ 3) 5 X H ∧
        IsScalarDiffusionForwardLaw 7 (fun _ ↦ 2) (fun _ ↦ 3) 5 (wienerProcessLaw X) ∧
          (∫ x, x ∂wienerProcessLaw X 4) = 13 := by
  obtain ⟨X, H, hX, _hcont, hLaw⟩ := exists_wiener_lipschitz_forward_law 7
    (LipschitzWith.const 2) (LipschitzWith.const 3) 5
  refine ⟨X, H, hX, hLaw, ?_⟩
  have ht := hLaw.test_function (fun x ↦ x) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun x ↦ hasDerivAt_id x) (fun x ↦ hasDerivAt_const x 1) continuous_const
    (C₁ := 1) (C₂ := 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have he := (ht.2.2 4 (by norm_num)).2
  have hi : (∫ s in Set.Ioc 0 (4 : ℝ≥0),
      (∫ x, scalarDiffusionGenerator (fun _ ↦ 2) (fun _ ↦ 3)
        (fun _ ↦ 1) (fun _ ↦ 0) x ∂wienerProcessLaw X s) ∂brownianTimeMeasure) = 8 := by
    calc
      _ = ∫ _s in Set.Ioc 0 (4 : ℝ≥0), (2 : ℝ) ∂brownianTimeMeasure := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        let : IsProbabilityMeasure (wienerProcessLaw X s) :=
          hLaw.probability s (hs.2.trans (by norm_num))
        simp [scalarDiffusionGenerator]
      _ = 8 := by
        norm_num [integral_const, measureReal_def, Measure.restrict_apply_univ,
          brownianTimeMeasure, MathFin.ItoIntegralL2.timeMeasure_Ioc]
  rw [hi] at he
  norm_num at he
  exact he

-- Identify the actual constructed zero-coefficient laws at all times, rather than
-- supplying a Dirac-valued candidate family to the forward-law interface.
example (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun _ ↦ 0) (fun _ ↦ 0) x₀ X H ∧
        IsScalarDiffusionForwardLaw 7 (fun _ ↦ 0) (fun _ ↦ 0) x₀ (wienerProcessLaw X) ∧
          ∀ u ≤ 7, wienerProcessLaw X u = Measure.dirac x₀ := by
  obtain ⟨X, H, hX, _hcont, hLaw⟩ := exists_wiener_lipschitz_forward_law 7
    (LipschitzWith.const 0) (LipschitzWith.const 0) x₀
  have hH : H = 0 := by
    apply Lp.ext
    exact hX.diffusion.trans (Lp.coeFn_zero ℝ 2 _).symm
  subst H
  have hpath : ∀ᵐ ω ∂wienerMeasure, ∀ u ≤ 7, X u ω = x₀ := by
    filter_upwards [hX.integral_equation, wienerItoIntegralProcess_zero 7]
      with ω he hzero u hu
    simpa [hzero u hu] using he u hu
  refine ⟨X, 0, hX, hLaw, ?_⟩
  intro u hu
  change Measure.map (X u) wienerMeasure = _
  rw [Measure.map_congr (hpath.mono fun ω hω ↦ hω u hu), Measure.map_const,
    measure_univ, one_smul]

private theorem linear_drift_lipschitz : LipschitzWith 2 (fun x : ℝ ↦ -2 * x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, show -2 * x - -2 * y = -2 * (x - y) by ring, abs_mul]
  norm_num

-- The state-dependent, unbounded diffusion σ(x)=x has the quadratic correction
-- -(x^2/2)*cos(x). Its original-law absolute generator mean is integrable in time.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun x ↦ -2 * x) (fun x ↦ x) 5 X H ∧
        Integrable (fun s ↦ ∫ x, |2 * x * Real.sin x - x ^ 2 * Real.cos x / 2|
          ∂wienerProcessLaw X s) (brownianTimeMeasure.restrict (Set.Ioc 0 7)) ∧
        ∀ u ≤ 7, (∫ x, Real.cos x ∂wienerProcessLaw X u) = Real.cos 5 +
          ∫ s in Set.Ioc 0 u, (∫ x, 2 * x * Real.sin x - x ^ 2 * Real.cos x / 2
            ∂wienerProcessLaw X s) ∂brownianTimeMeasure := by
  obtain ⟨X, H, hX, _hcont, hLaw⟩ := exists_wiener_lipschitz_forward_law 7
    linear_drift_lipschitz LipschitzWith.id 5
  have ht := hLaw.test_function Real.cos (fun x ↦ -Real.sin x) (fun x ↦ -Real.cos x)
    Real.hasDerivAt_cos (fun x ↦ (Real.hasDerivAt_sin x).neg) Real.continuous_cos.neg
    (C₁ := 1) (C₂ := 1) (fun x ↦ by simpa using Real.abs_sin_le_one x)
    (fun x ↦ by simpa using Real.abs_cos_le_one x)
  have hg : scalarDiffusionGenerator (fun x ↦ -2 * x) id
      (fun x ↦ -Real.sin x) (fun x ↦ -Real.cos x) =
      fun x ↦ 2 * x * Real.sin x - x ^ 2 * Real.cos x / 2 := by
    funext x
    dsimp [scalarDiffusionGenerator]
    ring
  rw [hg] at ht
  exact ⟨X, H, hX, ht.2.1, fun u hu ↦ (ht.2.2 u hu).2⟩

private def pastEvent : Set C(ℝ≥0, ℝ) := {ω | ω 1 ≤ 0}

private theorem measurable_pastEvent : MeasurableSet[wienerFiltration 1] pastEvent :=
  measurableSet_le (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable
    measurable_const

private noncomputable def earlyStop (ω : C(ℝ≥0, ℝ)) : ℝ≥0 := by
  classical
  exact if ω ∈ pastEvent then 1 else 3

private theorem earlyStop_isStoppingTime :
    IsStoppingTime wienerFiltration (fun ω ↦ (earlyStop ω : WithTop ℝ≥0)) := by
  intro r
  have hraw : MeasurableSet[wienerFiltration r] {ω | earlyStop ω ≤ r} := by
    by_cases h1 : (1 : ℝ≥0) ≤ r
    · by_cases h3 : (3 : ℝ≥0) ≤ r
      · have he : {ω | earlyStop ω ≤ r} = Set.univ := by
          ext ω
          by_cases hω : ω ∈ pastEvent
          · simp [earlyStop, hω, h1]
          · simp [earlyStop, hω, h3]
        rw [he]
        exact MeasurableSet.univ
      · have he : {ω | earlyStop ω ≤ r} = pastEvent := by
          ext ω
          by_cases hω : ω ∈ pastEvent
          · simp [earlyStop, hω, h1]
          · simp [earlyStop, hω, h3]
        rw [he]
        exact wienerFiltration.mono h1 _ measurable_pastEvent
    · have h3 : ¬(3 : ℝ≥0) ≤ r := fun h ↦ h1 ((by norm_num : (1 : ℝ≥0) ≤ 3).trans h)
      have he : {ω | earlyStop ω ≤ r} = ∅ := by
        ext ω
        by_cases hω : ω ∈ pastEvent
        · simp [earlyStop, hω, h1]
        · simp [earlyStop, hω, h3]
      rw [he]
      exact @MeasurableSet.empty _ (wienerFiltration r)
  simpa only [WithTop.coe_le_coe] using hraw

private noncomputable def unitIntegrand : PredictableL2 wienerMeasure wienerFiltration 3 :=
  predictableIndicator wienerMeasure wienerFiltration 3 0 3 zero_le le_rfl
    Set.univ MeasurableSet.univ

-- A stopping decision from the original W_1 either stops at 1 or continues to 3.
-- Integrability and zero mean of the actual integral are derived without a UI certificate.
example :
    Integrable (fun ω ↦ wienerItoIntegralProcess 3 unitIntegrand (earlyStop ω) ω) wienerMeasure ∧
      (∫ ω, wienerItoIntegralProcess 3 unitIntegrand (earlyStop ω) ω ∂wienerMeasure) = 0 := by
  have hmin (ω : C(ℝ≥0, ℝ)) : min 3 (earlyStop ω) = earlyStop ω := by
    apply min_eq_right
    by_cases hω : ω ∈ pastEvent <;> norm_num [earlyStop, hω]
  simpa only [hmin] using wienerItoIntegralProcess_stopped_integral_eq_zero
    3 earlyStop earlyStop_isStoppingTime unitIntegrand

end WienerForwardRegression
