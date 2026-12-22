/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.GlobalWienerSDE
import OptimizationDynamics.Probability.GlobalWienerLyapunov
import OptimizationDynamics.Probability.GlobalWienerForwardEquation
import Mathlib.Tactic.NormNum

/-! # Single original global solutions and infinite-horizon exit probabilities -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace GlobalWienerSDERegression

-- One original state-dependent, unbounded diffusion runs on the whole time axis.
-- The exit event ranges over every nonnegative time, without a horizon parameter.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -1 * x) (fun x ↦ 1 * x) (1 / 10) X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      wienerMeasure.real {ω | ∃ t, 1 ≤ |X t ω|} ≤ 2 / 101 := by
  obtain ⟨X, hX, hcont, hbound⟩ := exists_global_wiener_multiplicative_exit_bound
    (a := 1) (c := 1) (by norm_num) (1 / 10) (ε := 1) (by norm_num)
  refine ⟨X, hX, hcont, ?_⟩
  have hnum : (((1 / 10 : ℝ) ^ 2 / (1 + (1 / 10) ^ 2)) / (1 ^ 2 / (1 + 1 ^ 2))) =
      2 / 101 := by norm_num
  rw [hnum] at hbound
  exact hbound

-- Equality damping and negative multiplicative noise are included. The single
-- zero-start process has zero outer probability of exiting at any future time.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -(1 / 2) * x) (fun x ↦ -1 * x) 0 X ∧
      wienerMeasure.real {ω | ∃ t, (1 / 4 : ℝ) ≤ |X t ω|} = 0 := by
  obtain ⟨X, hX, _hcont, hbound⟩ := exists_global_wiener_multiplicative_exit_bound
    (a := 1 / 2) (c := -1) (by norm_num) 0 (ε := 1 / 4) (by norm_num)
  refine ⟨X, hX, le_antisymm ?_ measureReal_nonneg⟩
  norm_num at hbound
  exact hbound

-- A radius constructs one globally defined process for every small initial state,
-- with a bound on the entire future exit event, rather than separate finite paths.
example :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| < δ →
      ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
        IsGlobalWienerSDESolution (fun x ↦ -(1 / 2) * x) (fun x ↦ 1 * x) x₀ X ∧
        (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
        wienerMeasure.real {ω | ∃ t, (1 / 4 : ℝ) ≤ |X t ω|} ≤ 1 / 100 :=
  exists_global_wiener_multiplicative_stable (a := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)

-- Constant nonzero drift constructs an unbounded original global trajectory.
-- The solution class requires local predictable energy on each finite horizon.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun _ ↦ 2) (fun _ ↦ 0) 3 X ∧
      ∀ᵐ ω ∂wienerMeasure, ∀ t, X t ω = 3 + 2 * (t : ℝ) := by
  obtain ⟨X, hX, _hcont, _hunique⟩ := exists_unique_global_wiener_lipschitz_sde
    (LipschitzWith.const 2) (LipschitzWith.const 0) 3
  refine ⟨X, hX, ?_⟩
  have hi (t : ℝ≥0) : (∫ _s in Set.Ioc 0 t, (2 : ℝ)
      ∂MathFin.ItoIntegralL2.timeMeasure) = 2 * (t : ℝ) := by
    simp [integral_const, measureReal_def,
      MathFin.ItoIntegralL2.timeMeasure_Ioc, mul_comm]
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ (n : ℝ≥0) + 1,
      X t ω = 3 + 2 * (t : ℝ) := by
    intro n
    obtain ⟨H, hXN⟩ := hX ((n : ℝ≥0) + 1)
    have hH : H = 0 := by
      apply Lp.ext
      exact hXN.diffusion.trans (Lp.coeFn_zero ℝ 2 _).symm
    subst H
    filter_upwards [hXN.integral_equation, wienerItoIntegralProcess_zero ((n : ℝ≥0) + 1)]
      with ω he hzero t ht
    simpa only [hi t, hzero t ht, add_zero] using he t ht
  filter_upwards [ae_all_iff.mpr hn] with ω hω t
  exact hω ⌈t⌉₊ t ((Nat.le_ceil t).trans (le_add_of_nonneg_right (by positivity)))

-- Nonzero constant drift and diffusion construct one original marginal family.
-- Its actual mean is 3+2t at every time, with integrability proved by the forward law.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun _ ↦ 2) (fun _ ↦ 3) 3 X ∧
      ∀ t : ℝ≥0, Integrable (fun x : ℝ ↦ x) (wienerProcessLaw X t) ∧
        (∫ x, x ∂wienerProcessLaw X t) = 3 + 2 * (t : ℝ) := by
  obtain ⟨X, hX, _hcont, hLaw⟩ := exists_global_wiener_lipschitz_forward_law
    (LipschitzWith.const 2) (LipschitzWith.const 3) 3
  refine ⟨X, hX, fun t ↦ ?_⟩
  have htest := (hLaw t).test_function (fun x ↦ x) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun x ↦ hasDerivAt_id x) (fun x ↦ hasDerivAt_const x 1) continuous_const
    (C₁ := 1) (C₂ := 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have he := (htest.2.2 t le_rfl).2
  have hi : (∫ s in Set.Ioc 0 t, (∫ x,
      scalarDiffusionGenerator (fun _ ↦ 2) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 0) x
        ∂wienerProcessLaw X s) ∂brownianTimeMeasure) = 2 * (t : ℝ) := by
    calc
      _ = ∫ _s in Set.Ioc 0 t, (2 : ℝ) ∂brownianTimeMeasure := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        let : IsProbabilityMeasure (wienerProcessLaw X s) := (hLaw t).probability s hs.2
        simp [scalarDiffusionGenerator]
      _ = _ := by
        simp [integral_const, measureReal_def, brownianTimeMeasure,
          MathFin.ItoIntegralL2.timeMeasure_Ioc, mul_comm]
  rw [hi] at he
  exact ⟨(htest.2.2 t le_rfl).1, he⟩

end GlobalWienerSDERegression
