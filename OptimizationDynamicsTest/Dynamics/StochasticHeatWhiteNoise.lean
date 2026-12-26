/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticHeatWhiteNoise

/-! # Tests for the Stochastic Heat Equation Driven by Space–Time White Noise

Instantiates:
1. `walsh_1d_variance_exact` at `t = 2π`: exact unit variance `Var(u(2π, x)) = 1`.
2. `walsh_2d_divergence` and `walsh_ge3_divergence` (`d = 3`) at `t = 1`.
3. `she1d_sobolev_threshold`: convergent in `H^{1/4}`, divergent in `H^{1/2}`.
4. `she1d_l2_variance_le_pi_sq_div_12` at `t = 1`.
5. `she2d_dirichlet_spectral_not_summable`: 2D Dirichlet mode sum diverges.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.Dynamics.StochasticHeatWhiteNoise

namespace OptimizationDynamicsTest.Dynamics.StochasticHeatWhiteNoise

/-- Exact 1D Walsh variance at `t = 2π` equals `1`. -/
theorem walsh_1d_unit_variance_at_two_pi :
    ∫ s in (0 : ℝ)..(2 * Real.pi), (8 * Real.pi * s) ^ (-(1 : ℝ) / 2) = 1 := by
  rw [walsh_1d_variance_exact (by positivity)]
  rw [div_self (by positivity : 2 * Real.pi ≠ 0), Real.sqrt_one]

/-- Exact `d = 2` logarithmic and `d = 3` algebraic divergence at `t = 1`. -/
theorem walsh_dim_threshold_blowup :
    Tendsto (fun ε : ℝ ↦ ∫ s in ε..(1 : ℝ), (8 * Real.pi * s)⁻¹) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε : ℝ ↦ ∫ s in ε..(1 : ℝ), (8 * Real.pi * s) ^ (-(3 : ℝ) / 2))
      (𝓝[>] 0) atTop :=
  ⟨(walsh_2d_divergence zero_lt_one).2, walsh_ge3_divergence (d := 3) le_rfl zero_lt_one⟩

/-- Sharp Sobolev threshold: 1D stochastic heat equation lies in `H^{1/4}` but NOT `H^{1/2}`. -/
theorem she1d_sobolev_quarter_vs_half :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (2 * (1 / 4 : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) ∧
    ¬ Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (2 * (1 / 2 : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
  ⟨(she1d_sobolev_threshold (1 / 4)).mpr (by norm_num),
   fun h ↦ by linarith [(she1d_sobolev_threshold (1 / 2)).mp h]⟩

/-- Concrete `L²` trace bound at `t = 1` and time-increment bound at `h = 1 / 4`. -/
theorem she1d_variance_and_time_increment :
    (∑' k : ℕ, ouModeVar (k + 1) 1 ≤ Real.pi ^ 2 / 12) ∧
    (∑' k : ℕ, (1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 4))) ^ 2 /
        (2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1) := by
  refine ⟨she1d_l2_variance_le_pi_sq_div_12 zero_le_one, ?_⟩
  have h := she1d_time_increment_l2_bound (h := 1 / 4) (by norm_num) (by norm_num)
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Concrete 2D Dirichlet spectral divergence check. -/
theorem she2d_diverges :
    ¬ Summable fun p : ℕ × ℕ ↦
      (1 : ℝ) / (2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + ((p.2 + 1 : ℕ) : ℝ) ^ 2)) :=
  she2d_dirichlet_spectral_not_summable

end OptimizationDynamicsTest.Dynamics.StochasticHeatWhiteNoise
