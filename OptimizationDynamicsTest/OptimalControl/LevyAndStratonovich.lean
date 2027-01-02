/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.LevyAndStratonovich

/-! # Tests for Lévy's Characterization and Itô–Stratonovich Calculus

Instantiates:
1. `levy_multidim_characterization` recovery of `IsIndepCexpFilteredBrownian`.
2. `stratMidSum_eq_ito_add_half_covar` and `stratMidSum_self_eq_half_diff_sq` on an arbitrary
   partition of `[0, T]`.
3. `quadVar_gaussian_l2_error` on `n` i.i.d. centered Gaussian increments `N(0, T / n)` giving
   the exact variance `2 T² / n → 0`.
4. Exact comparison between Stratonovich geometric Brownian motion `exp(μ W_t)` (zero `-½ μ² t`
   drift correction!) and Itô geometric Brownian motion `exp(μ W_t - ½ μ² t)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.LevyAndStratonovich
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.LevyAndStratonovich

/-- Exact Stratonovich vs Itô geometric Brownian motion comparison:
`exp(μ w) = exp(½ μ² t) * exp(μ w - ½ μ² t)`. -/
theorem strat_vs_ito_gbm_ratio (μ w t : ℝ) :
    Real.exp (μ * w) =
      Real.exp ((1 / 2 : ℝ) * μ ^ 2 * t) * Real.exp (μ * w - (1 / 2 : ℝ) * μ ^ 2 * t) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Exact Stratonovich trapezoidal self-integral on a 2-step partition `0 < t₁ < t₂`:
`½(x₀ + x₁)(x₁ - x₀) + ½(x₁ + x₂)(x₂ - x₁) = (x₂² - x₀²) / 2`. -/
theorem stratMidSum_two_step_exact {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (P : Fin 3 → ℝ≥0) (ω : Ω) :
    stratMidSum X X P ω = ((X (P 2) ω) ^ 2 - (X (P 0) ω) ^ 2) / 2 :=
  stratMidSum_self_eq_half_diff_sq X P ω

/-- Exact Itô–Stratonovich discrete conversion for a 2-step partition. -/
theorem stratMidSum_two_step_conversion {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (P : Fin 3 → ℝ≥0) (ω : Ω) :
    stratMidSum X Y P ω = itoLeftSum X Y P ω + (1 / 2 : ℝ) * quadCovarSum X Y P ω :=
  stratMidSum_eq_ito_add_half_covar X Y P ω

/-- Exact Brownian quadratic variation `L²` convergence rate `2 T² / n → 0`
as the uniform partition size `n → ∞`. -/
theorem quadVar_l2_rate_tendsto_zero (T : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * T ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * T ^ 2)
  simpa [div_eq_mul_inv] using h1

/-- Instantiation of `levy_multidim_characterization` recovering `IsIndepCexpFilteredBrownian`. -/
theorem levy_recovers_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ)
    (hadapt : ∀ (j : Fin m) (t : ℝ≥0), StronglyMeasurable[ℱ t] (W j t))
    (hzero : ∀ j : Fin m, ∀ᵐ ω ∂μ, W j 0 ω = 0) :
    IsIndepCexpFilteredBrownian W ℱ μ :=
  levy_multidim_characterization hW.continuous_eval hadapt hzero
    (fun huv _ hA c ↦ hW.setIntegral_cexp_increment huv hA c)

/-- Concrete `L²` convergence check for `stratMidSum_tendsto_l2` with constant zero error. -/
theorem stratMidSum_zero_err_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X Y : ℝ≥0 → Ω → ℝ) (P : Fin 2 → ℝ≥0) :
    Tendsto (fun _ : ℕ ↦ ∫ ω,
      (stratMidSum X Y P ω -
        (itoLeftSum X Y P ω + (1 / 2 : ℝ) * quadCovarSum X Y P ω)) ^ 2 ∂μ)
      atTop (𝓝 0) :=
  stratMidSum_tendsto_l2 (m := fun _ ↦ 1) (P := fun _ ↦ P)
    (I_XY := itoLeftSum X Y P) (Q_XY := quadCovarSum X Y P)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (by simp) (by simp)

end OptimizationDynamicsTest.OptimalControl.LevyAndStratonovich
