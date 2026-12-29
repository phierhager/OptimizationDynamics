/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann

/-!
# Tests for 1D Ideal-Gas Euler Equations & Exact Sod (1978) Shock Tube

Concrete verification on the classic **Sod (1978) shock tube** (`γ = 7/5`, air):
* Left state: `(ρ_L, u_L, p_L) = (1, 0, 1)`.
* Right state: `(ρ_R, u_R, p_R) = (1/8, 0, 1/10)`.
* Proves exact existence & uniqueness of `(p*, u*)` with `1/10 < p* < 1` and `u* > 0`!
* Also checks `C¹` wave-curve matching `f_R'(1) = f_S'(1) = 1 / √(7/5)`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.ConservationLaws.Euler1DRiemann

open OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann

/-- Exact Sod (1978) shock-tube solution (`γ = 7/5`, `(1, 0, 1)` vs `(1/8, 0, 1/10)`):
unique star state `(p*, u*)` with `1/10 < p* < 1` and `0 < u*`! -/
theorem sod_shock_tube_existsUnique :
    ∃! s : ℝ × ℝ, 0 < s.1 ∧
      eulerWave (7 / 5) 1 1 s.1 + eulerWave (7 / 5) (1 / 8) (1 / 10) s.1 = 0 ∧
      s.2 = (eulerWave (7 / 5) (1 / 8) (1 / 10) s.1 - eulerWave (7 / 5) 1 1 s.1) / 2 ∧
      1 / 10 < s.1 ∧ s.1 < 1 ∧ 0 < s.2 :=
  euler_shock_tube_bracket (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)

/-- Exact `C¹` matching of rarefaction and shock derivatives for air (`γ = 7/5, ρ = 1, p = 1`). -/
theorem sod_left_c1_match :
    deriv (eulerRaref (7 / 5) 1 1) 1 = deriv (eulerShock (7 / 5) 1 1) 1 := by
  have ⟨h1, h2⟩ := eulerWave_deriv_match (γ := 7 / 5) (ρ_k := 1) (p_k := 1)
    (by norm_num) one_pos one_pos
  rw [h1, h2]

end OptimizationDynamics.Test.PDE.ConservationLaws.Euler1DRiemann
