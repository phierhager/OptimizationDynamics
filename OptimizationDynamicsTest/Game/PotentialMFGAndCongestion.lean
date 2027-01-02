/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.PotentialMFGAndCongestion

/-!
# Tests for Potential Mean-Field Games and Anti-Monotone Non-Uniqueness

Concrete smoke tests:
1. Benamou–Brenier convexity at `(m₁, w₁) = (1, 1), (m₂, w₂) = (4, 2), θ = 1/2`.
2. Congestion potential MFG unique equilibrium at `c = 1` with exact energy gap `3/2 * (p - 1/2)²`.
3. Sharp anti-monotone pitchfork bifurcation at `c = 4`: 3 strictly distinct equilibria!
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.MeanField.PotentialMFG

open OptimizationDynamics.Game.MeanField.PotentialMFG

/-- Concrete Benamou–Brenier convexity check. -/
theorem bb_convex_example :
    bbAction (1 / 2 * 1 + (1 - 1 / 2) * 4) (1 / 2 * 1 + (1 - 1 / 2) * 2) ≤
      1 / 2 * bbAction 1 1 + (1 - 1 / 2) * bbAction 4 2 :=
  benamou_brenier_convex (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact quadratic growth `3/2 * (p - 1/2)²` at monotone congestion `c = 1`. -/
theorem congestion_c1_gap (p : ℝ) :
    congestionEnergy 1 p - congestionEnergy 1 (1 / 2) = (3 / 2 : ℝ) * (p - 1 / 2) ^ 2 := by
  have h := (potential_mfg_congestion_unique (c := 1) (by norm_num)).1 p
  linarith [show ((1 + 2 * (1 : ℝ)) / 2) = 3 / 2 by norm_num]

/-- At anti-monotone coupling `c = 4 > 2`, there exist 3 distinct equilibria
`1 - p* < 1/2 < p*`. -/
theorem pitchfork_c4_three_eq :
    IsAntiMonoMFGEq 4 (1 / 2) ∧
    ∃ pStar : ℝ, 1 - pStar < 1 / 2 ∧ 1 / 2 < pStar ∧
      IsAntiMonoMFGEq 4 pStar ∧ IsAntiMonoMFGEq 4 (1 - pStar) := by
  have h := antimonotone_mfg_three_equilibria (c := 4) (by norm_num)
  obtain ⟨pStar, hlo, hhi, h1, h2⟩ := h.2
  exact ⟨h.1, pStar, by linarith, hlo, h1, h2⟩

end OptimizationDynamics.Test.Game.MeanField.PotentialMFG
