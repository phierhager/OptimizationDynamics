/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.DampedWaveStabilization
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Komornik–Zuazua damped wave stabilization (`DampedWaveStabilization`) -/

open Set Filter Topology OptimizationDynamics.PDE.Hyperbolic.DampedWaveStabilization

example :
    let ω := (1 / (1 : ℝ)) * Real.log (((2 : ℝ) + 1) / 2)
    0 < ω ∧ ∀ t ≥ 0,
      Real.exp (-t) ≤ ((2 + 1) / 2) * Real.exp (-ω * t) * Real.exp 0 := by
  have h := haraux_obs_to_exp_decay (E := fun t ↦ Real.exp (-t)) (T := 1) (C_obs := 2)
    zero_lt_one (by norm_num) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun a _ b _ hab ↦ Real.exp_le_exp.mpr (by linarith))
    (fun k ↦ by
      have he : Real.exp (-1) ≤ (2 : ℝ) / 3 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have hpos : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
        rw [Real.exp_neg]
        calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
          _ ≤ 2 / 3 := by norm_num
      have h1 : Real.exp (-(((k + 1 : ℕ) : ℝ) * 1)) =
          Real.exp (-1) * Real.exp (-((k : ℝ) * 1)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [h1]
      nlinarith [Real.exp_pos (-((k : ℝ) * 1))])
  simpa only [neg_zero] using h

example : Tendsto (fun k : ℝ ↦ 1 / (2 * (1 : ℝ) + (1 / 2) * (k + k⁻¹))) atTop (𝓝 0) :=
  wave1D_overdamping_rate_tendsto_zero zero_lt_one

example : Tendsto (fun k : ℝ ↦ 1 / (2 * (1 : ℝ) + (1 / 2) * (k + k⁻¹))) (𝓝[>] 0) (𝓝 0) :=
  wave1D_underdamping_rate_tendsto_zero zero_lt_one
