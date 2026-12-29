/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.ShallowWaterRiemann

/-!
# Tests for 1D Saint-Venant Shallow-Water & Dam-Break Riemann Solver

Concrete verification with `g = 2`, reservoir depth `h_l = 4`, downstream depth `h_r = 1`:
1. Exact Stoker dam-break solution `∃! (h_m, u_m)` with `1 < h_m < 4` and `u_m > 0`.
2. Strict hydraulic-jump energy dissipation on `h_l = 1 → h_r = 2`.
3. Strict energy violation on the reversed unphysical expansion jump `h_l = 2 → h_r = 1`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.ConservationLaws.ShallowWaterRiemann

open OptimizationDynamics.PDE.ConservationLaws.ShallowWaterRiemann

/-- Exact Stoker dam-break solution for `g = 2, h_l = 4, h_r = 1`: unique `1 < h_m < 4, u_m > 0`. -/
theorem stoker_dam_4_to_1 :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧
      p.2 = swWave 2 4 p.1 ∧
      p.2 = -swWave 2 1 p.1 ∧
      1 < p.1 ∧ p.1 < 4 ∧ 0 < p.2 :=
  stoker_dambreak_existsUnique (by norm_num) one_pos (by norm_num)

/-- Strict mechanical energy dissipation across the physical hydraulic jump `h_l = 1 → h_r = 2`. -/
theorem bore_1_to_2_dissipates :
    let u_r := 0 - (2 - 1) * Real.sqrt (2 * (2 + 1) / (2 * 2 * 1))
    let s₁ := swShockSpeed1 2 1 0 2
    swEnergyFlux 2 2 u_r - swEnergyFlux 2 1 0 - s₁ * (swEnergy 2 2 u_r - swEnergy 2 1 0) < 0 :=
  sw_lax_1_shock_dissipates (by norm_num) one_pos (by norm_num)

/-- Strict energy violation across the unphysical expansion bore `h_l = 2 → h_r = 1`. -/
theorem expansion_2_to_1_violates :
    let u_r := 0 - (1 - 2) * Real.sqrt (2 * (1 + 2) / (2 * 1 * 2))
    let s₁ := swShockSpeed1 2 2 0 1
    0 < swEnergyFlux 2 1 u_r - swEnergyFlux 2 2 0 - s₁ * (swEnergy 2 1 u_r - swEnergy 2 2 0) :=
  sw_unphysical_1_shock_violates (by norm_num) one_pos (by norm_num)

end OptimizationDynamics.Test.PDE.ConservationLaws.ShallowWaterRiemann
