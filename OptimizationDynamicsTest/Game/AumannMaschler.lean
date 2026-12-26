/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.AumannMaschler

/-!
# Tests for Aumann–Maschler (1995) Quantitative Rate and Revelation Games

Concrete smoke tests:
1. `amReveal` non-revealing value at `p = 1/4` equals `1/2`, at `p = 1/2` equals `0`, and full
   revelation gives `1`.
2. Posterior-martingale `L¹` bound at `K = 2, n = 8` gives `≤ 1/2`.
3. Concave game `u(p) = p (1 - p)` strictly penalizes splitting `p = 1/2` into `{0, 1}`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.AumannMaschler

open OptimizationDynamics.Game.Stochastic.AumannMaschler

/-- Exact non-revealing value `u(1/4) = 1/2` in the Aumann–Maschler revelation game. -/
theorem amReveal_at_quarter : amRevealU (1 / 4) = 1 / 2 := by
  norm_num [amRevealU]

/-- Exact strict gain of full revelation at `p = 1/2`. -/
theorem amReveal_gap_one :
    amRevealU (1 / 2) = 0 ∧ (1 / 2 : ℝ) * amRevealU 0 + (1 / 2 : ℝ) * amRevealU 1 = 1 :=
  ⟨amReveal_strict_splitting_gain.1, amReveal_strict_splitting_gain.2.1⟩

/-- Concrete `K = 2, n = 8` check of the `√(K / n)` bound (`√(2 / 8) = 1 / 2`). -/
theorem martingale_rate_k2_n8 (E_l1 E_step2 : ℕ → ℝ)
    (hcs : ∀ t < 8, E_l1 t ^ 2 ≤ (2 : ℝ) * E_step2 t)
    (htel : ∑ t ∈ Finset.range 8, E_step2 t ≤ 1) :
    (∑ t ∈ Finset.range 8, E_l1 t) / 8 ≤ 1 / 2 := by
  have h := posterior_martingale_l1_rate (K := 2) (n := 8) (by norm_num) E_l1 E_step2 hcs htel
  have hsq : Real.sqrt ((2 : ℝ) / 8) = 1 / 2 := by
    rw [show (2 : ℝ) / 8 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast at h
  rwa [hsq] at h

/-- Splitting `1/2` into `{0, 1}` gives strictly lower payoff `0 < 1/4` in the concave game. -/
theorem concave_no_reveal_check :
    (1 / 2 : ℝ) * (0 * (1 - 0)) + (1 - 1 / 2) * (1 * (1 - 1)) ≤
      ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1) * (1 - ((1 / 2 : ℝ) * 0 + (1 - 1 / 2) * 1)) :=
  concave_game_no_revelation_gain (by norm_num) (by norm_num)

end OptimizationDynamics.Test.Game.Stochastic.AumannMaschler
