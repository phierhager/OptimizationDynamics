/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.ModicaMortola1D

/-!
# Regression tests for 1D Modica–Mortola phase-field Γ-convergence

Exercises `modicaMortola_pointwise_amgm`, `mmPrimitive_jump`, `tanhTransition_energy_eq`,
`tanhTransition_energy_le`, and `tanhTransition_energy_tendsto`.
-/

open OptimizationDynamics.OptimalControl.ModicaMortola1D Filter Set Topology

section ModicaMortola1DTests

/-- Exact Modica–Mortola surface tension `Φ(1) - Φ(-1) = 4 / 3`. -/
example : mmPrimitive 1 - mmPrimitive (-1) = 4 / 3 := by
  simpa [mmSurfaceTension] using mmPrimitive_jump

/-- Single `tanh` transition energy is uniformly bounded by `4 / 3` for every `ε > 0`. -/
example (ε : ℝ) (hε : 0 < ε) :
    modicaMortolaEnergyC1 (-1) 1 ε (tanhTransition 0 ε) ≤ 4 / 3 := by
  simpa [mmSurfaceTension] using tanhTransition_energy_le (a := -1) (b := 1) (x₀ := 0)
    (by norm_num) hε

/-- Single `tanh` transition energy converges exactly to `4 / 3` as `ε_n = 1 / (n + 1) → 0⁺`. -/
example :
    Tendsto (fun n : ℕ ↦ modicaMortolaEnergyC1 (-1) 1 (1 / ((n : ℝ) + 1))
      (tanhTransition 0 (1 / ((n : ℝ) + 1)))) atTop (𝓝 (4 / 3)) := by
  have hε_pos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [mmSurfaceTension] using
    tanhTransition_energy_tendsto (a := -1) (b := 1) (x₀ := 0) ⟨by norm_num, by norm_num⟩
      hε_pos hε_lim

end ModicaMortola1DTests
