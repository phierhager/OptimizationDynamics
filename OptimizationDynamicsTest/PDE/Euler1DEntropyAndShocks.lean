/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.Euler1DEntropyAndShocks

/-!
# Tests for 1D Ideal-Gas Euler Second Law & Hugoniot Shocks

Concrete verification for **diatomic air (`γ = 7/5`)** and **monatomic gas (`γ = 5/3`)**:
1. Sharp density compression bounds: `1 < ρ_shock < 6` for air (`γ = 7/5`), `< 4` for monatomic.
2. Strict Second Law `s* > s_k` on a `r = 2` compressive air shock.
3. Strict Second Law violation `s* < s_k` on a `r = 1/2` expansion shock.
4. Exact Lax supersonic-upstream / subsonic-downstream inequality `λ₁(U*) < S₁ < λ₁(U_L)`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.ConservationLaws.Euler1DEntropyAndShocks

open OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann
open OptimizationDynamics.PDE.ConservationLaws.Euler1DEntropyAndShocks

/-- Air (`γ = 7/5`): maximum Rankine–Hugoniot density compression factor is strictly `< 6`. -/
theorem air_max_compression_six {p : ℝ} (hp : 1 < p) :
    1 < hugoniotDensity (7 / 5) 1 1 p ∧ hugoniotDensity (7 / 5) 1 1 p < 6 := by
  have h := hugoniotDensity_bounds (γ := 7 / 5) (ρ_k := 1) (p_k := 1) (p := p)
    (by norm_num) one_pos one_pos hp
  norm_num at h; exact h

/-- Monatomic gas (`γ = 5/3`): maximum density compression factor is strictly `< 4`. -/
theorem monatomic_max_compression_four {p : ℝ} (hp : 1 < p) :
    1 < hugoniotDensity (5 / 3) 1 1 p ∧ hugoniotDensity (5 / 3) 1 1 p < 4 := by
  have h := hugoniotDensity_bounds (γ := 5 / 3) (ρ_k := 1) (p_k := 1) (p := p)
    (by norm_num) one_pos one_pos hp
  norm_num at h; exact h

/-- Strict Second Law of Thermodynamics on a `2:1` compressive air shock. -/
theorem air_compression_entropy_increases :
    (1 : ℝ) / (1 : ℝ) ^ (7 / 5 : ℝ) <
      2 / hugoniotDensity (7 / 5) 1 1 2 ^ (7 / 5 : ℝ) :=
  euler_second_law_compression (by norm_num) one_pos one_pos (by norm_num)

/-- Strict Second Law violation on a `1:2` unphysical expansion air shock. -/
theorem air_expansion_entropy_decreases :
    (1 / 2 : ℝ) / hugoniotDensity (7 / 5) 1 1 (1 / 2) ^ (7 / 5 : ℝ) <
      (1 : ℝ) / (1 : ℝ) ^ (7 / 5 : ℝ) :=
  euler_second_law_expansion_violates (by norm_num) one_pos one_pos (by norm_num) (by norm_num)

/-- Exact Lax entropy inequality on a `2:1` compressive air shock. -/
theorem air_lax_1_shock_2_to_1 :
    eulerEig1 (7 / 5) (hugoniotDensity (7 / 5) 1 1 2) (0 - eulerShock (7 / 5) 1 1 2) 2 <
      eulerShockSpeed1 (7 / 5) 1 0 1 2 ∧
    eulerShockSpeed1 (7 / 5) 1 0 1 2 < eulerEig1 (7 / 5) 1 0 1 :=
  euler_lax_1_shock (by norm_num) one_pos one_pos (by norm_num)

end OptimizationDynamics.Test.PDE.ConservationLaws.Euler1DEntropyAndShocks
