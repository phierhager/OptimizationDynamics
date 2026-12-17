/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.MultiplicativeStability
import OptimizationDynamics.Probability.WienerLyapunov
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lyapunov criteria on original nonzero multiplicative Wiener diffusions -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerLyapunovRegression

-- The actual unbounded diffusion σ(x)=x is constructed from raw coefficients.
-- Starting at 1/10, exiting the unit ball anywhere before time 7 has probability
-- at most 2/101. No path, generator bound or supermartingale is supplied.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun x ↦ -1 * x) (fun x ↦ 1 * x) (1 / 10) X H ∧
        wienerMeasure.real {ω | ∃ t ≤ 7, 1 ≤ |X t ω|} ≤ 2 / 101 := by
  obtain ⟨X, H, hX, hbound⟩ := exists_wiener_multiplicative_exit_bound 7
    (a := 1) (c := 1) (by norm_num) (1 / 10) (ε := 1) (by norm_num)
  refine ⟨X, H, hX, ?_⟩
  have hnum : (((1 / 10 : ℝ) ^ 2 / (1 + (1 / 10) ^ 2)) / (1 ^ 2 / (1 + 1 ^ 2))) =
      2 / 101 := by norm_num
  rw [hnum] at hbound
  exact hbound

-- The equality case c²=2a is included, with either sign of the original noise.
-- At the zero initial state the entire exit event has outer probability zero.
example (T : ℝ≥0) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T (fun x ↦ -(1 / 2) * x) (fun x ↦ -1 * x) 0 X H ∧
        wienerMeasure.real {ω | ∃ t ≤ T, (1 / 4 : ℝ) ≤ |X t ω|} = 0 := by
  obtain ⟨X, H, hX, hbound⟩ := exists_wiener_multiplicative_exit_bound T
    (a := 1 / 2) (c := -1) (by norm_num) 0 (ε := 1 / 4) (by norm_num)
  refine ⟨X, H, hX, le_antisymm ?_ (measureReal_nonneg)⟩
  norm_num at hbound
  exact hbound

-- The initial radius is chosen before the horizon, including arbitrarily long
-- finite horizons and T=0, for nonzero state-dependent diffusion.
example :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| < δ → ∀ T : ℝ≥0,
      ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
        IsWienerSDESolution T (fun x ↦ -(1 / 2) * x) (fun x ↦ 1 * x) x₀ X H ∧
          wienerMeasure.real {ω | ∃ t ≤ T, (1 / 4 : ℝ) ≤ |X t ω|} ≤ 1 / 100 :=
  exists_wiener_multiplicative_stable (a := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)

-- The sufficient damping condition matters: with zero damping and nonzero
-- multiplicative noise the same actual Lyapunov generator is positive near zero.
example : 0 < scalarDiffusionGenerator (fun _ ↦ 0) id
    boundedQuadraticLyapunov' boundedQuadraticLyapunov'' (1 / 4) := by
  norm_num [scalarDiffusionGenerator, boundedQuadraticLyapunov', boundedQuadraticLyapunov'']

private def pastEvent : Set C(ℝ≥0, ℝ) := {ω | ω 1 ≤ 0}

private noncomputable def earlyStop : C(ℝ≥0, ℝ) → ℝ≥0 := by
  classical
  exact pastEvent.piecewise (fun _ ↦ 1) (fun _ ↦ 3)

private theorem earlyStop_isStoppingTime :
    IsStoppingTime wienerFiltration (fun ω ↦ (earlyStop ω : WithTop ℝ≥0)) := by
  classical
  have hF : MeasurableSet[wienerFiltration 1] pastEvent :=
    measurableSet_le (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable
      measurable_const
  convert isStoppingTime_piecewise_const (𝒢 := wienerFiltration)
    (i := (1 : ℝ≥0)) (j := (3 : ℝ≥0)) (by norm_num) hF using 1
  funext ω
  by_cases hω : ω ∈ pastEvent <;> simp [earlyStop, Set.piecewise, hω]

-- A decision using the original W_1 stops the nonlinear Lyapunov process at
-- time 1 or time 3. Its integrability and expected bound are derived on the
-- original nonzero multiplicative-noise solution.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 7),
      IsWienerSDESolution 7 (fun x ↦ -1 * x) (fun x ↦ 1 * x) (1 / 10) X H ∧
        Integrable (fun ω ↦ boundedQuadraticLyapunov (X (min 7 (earlyStop ω)) ω))
          wienerMeasure ∧
        (∫ ω, boundedQuadraticLyapunov (X (min 7 (earlyStop ω)) ω) ∂wienerMeasure) ≤
          1 / 101 := by
  obtain ⟨X, H, hX, _hbound⟩ := exists_wiener_multiplicative_exit_bound 7
    (a := 1) (c := 1) (by norm_num) (1 / 10) (ε := 1) (by norm_num)
  have hb : LipschitzWith 1 (fun x : ℝ ↦ -1 * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show -1 * x - -1 * y = -(x - y) by ring, abs_neg]
    norm_num
  have hE := hX.lyapunov_stopped_expectation_le hb earlyStop earlyStop_isStoppingTime
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le
    (multiplicative_boundedQuadratic_generator_nonpos (a := 1) (c := 1) (by norm_num))
  refine ⟨X, H, hX, hE.1, ?_⟩
  have hnum : boundedQuadraticLyapunov (1 / 10) = 1 / 101 := by
    norm_num [boundedQuadraticLyapunov]
  simpa only [hnum] using hE.2

end WienerLyapunovRegression
