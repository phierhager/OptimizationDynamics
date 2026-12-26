/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WongZakaiCorrection

/-! # Tests for Doss–Sussmann Flow, Wong–Zakai Limit & Stratonovich Correction

Instantiates:
1. `linear_strat_vs_ito_expectation_gap` at `x₀ = 1, α = 2, t = 1`: exact
   `E[X_1^{Strat}] = e² > 1 = E[X_1^{Itô}]`.
2. `linear_strat_vs_ito_ratio` at `α = 2`: exact ratio `e^{2 t} → +∞`.
3. `tan_doss_sussmann_flow` at `x = 0, w = 0`: exact `φ(0) = 0, φ'(0) = 1, φ''(0) = 0`.
4. `additive_noise_zero_correction` at `x = 3, c = 5`: exact zero second derivative.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.WongZakaiCorrection
open scoped NNReal

namespace OptimizationDynamicsTest.OptimalControl.WongZakaiCorrection

/-- Exact expectation gap at `x₀ = 1, α = 2, t = 1`: `E[e^{2 W}] = e² > 1 = E[e^{2 W - 2}]`. -/
theorem gbm_strat_vs_ito_gap_unit :
    (∫ w : ℝ, Real.exp (2 * w) ∂(gaussianReal 0 1) = Real.exp 2) ∧
    (∫ w : ℝ, Real.exp (2 * w - 2) ∂(gaussianReal 0 1) = 1) ∧
    (∫ w : ℝ, Real.exp (2 * w - 2) ∂(gaussianReal 0 1) <
      ∫ w : ℝ, Real.exp (2 * w) ∂(gaussianReal 0 1)) := by
  have ⟨h1, h2, h3⟩ := linear_strat_vs_ito_expectation_gap
    (x₀ := 1) (α := 2) (t := 1) one_pos (by norm_num) one_pos
  have he : (1 / 2 : ℝ) * (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [he] at h1 h2 h3
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- Exponential divergence of the Stratonovich-to-Itô ratio at `α = 2`. -/
theorem gbm_ratio_blowup :
    Tendsto (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * (2 : ℝ) ^ 2 * t)) atTop atTop :=
  (linear_strat_vs_ito_ratio (x₀ := 1) (α := 2) one_ne_zero (by norm_num)).2

/-- Nonlinear tangent flow check at `(x = 0, w = 0)` (`cos(0) = 1 ≠ 0`). -/
theorem tan_flow_at_origin :
    let φ : ℝ → ℝ := fun u ↦ Real.tan (Real.arctan 0 + u)
    φ 0 = 0 ∧ HasDerivAt φ 1 0 ∧ HasDerivAt (fun u ↦ 1 + (φ u) ^ 2) 0 0 := by
  have ⟨h0, h1, h2⟩ := tan_doss_sussmann_flow 0 0 (by simp)
  exact ⟨h0, by simpa using h1, by simpa using h2⟩

/-- Additive-noise zero Stratonovich correction check (`σ = 5`). -/
theorem additive_five_zero_corr :
    (fun w : ℝ ↦ (3 : ℝ) + 5 * w) 0 = 3 ∧
    (∀ w, HasDerivAt (fun u : ℝ ↦ (3 : ℝ) + 5 * u) 5 w) ∧
    (∀ w, HasDerivAt (fun _ : ℝ ↦ (5 : ℝ)) 0 w) :=
  additive_noise_zero_correction 3 5

end OptimizationDynamicsTest.OptimalControl.WongZakaiCorrection
