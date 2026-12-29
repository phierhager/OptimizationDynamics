/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanEndToEnd

/-!
# Tests for End-to-End Mertens–Neyman Adaptive Discount Strategies

Concrete smoke tests:
1. `β(2) = 5/4` satisfies `1 < β(2)` and `β(2) - 1 - β(2)/2 = -3/8 < -1/4`.
2. Constant-value 2-state switching game: exact uniform lower-value guarantee on the game tree
   against any arbitrary history-dependent opponent strategy.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.MertensNeymanE2E

open OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-- Exact Mertens–Neyman exponent check at `K = 2`: `β(2) = 5/4`, gap `< -1/4`. -/
theorem mnBeta_two_check :
    1 < mnBeta 2 ∧ mnBeta 2 - 1 - mnBeta 2 / 2 < -(1 / 4 : ℝ) := by
  have h := mnBeta_bounds (K := 2) (by norm_num)
  exact ⟨h.1, by linarith [h.2]⟩

/-- Nontrivial 2-state, 2-action non-absorbing stochastic switching game (`0 ↔ 1`). -/
def twoStateSwitch : StochGame (Fin 2) (Fin 2) (Fin 2) where
  reward s a b := if s = 0 then (if a = b then 1 else 0) else (if a = b then 0 else 1)
  trans s _ _ s' := if s ≠ s' then 1 else 0
  trans_nonneg _ _ _ _ := by split_ifs <;> norm_num
  trans_sum s _ _ := by fin_cases s <;> simp [Fin.sum_univ_two]

/-- Constant uniform-strategy check: on `twoStateSwitch`, Player 1 playing `(1/2, 1/2)` achieves
exact expected stage reward `1/2` at every state and every opponent action `b`. -/
theorem twoStateSwitch_shapley_half (l : ℝ) (_hl0 : 0 < l) (_hl1 : l ≤ 1)
    (s : Fin 2) (b : Fin 2) :
    (1 / 2 : ℝ) ≤ ∑ a : Fin 2, (1 / 2 : ℝ) *
      (l * twoStateSwitch.reward s a b +
       (1 - l) * ∑ s' : Fin 2, twoStateSwitch.trans s a b s' * (1 / 2)) := by
  fin_cases s <;> fin_cases b <;> simp [twoStateSwitch, Fin.sum_univ_two] <;> linarith

/-- **Exact game-tree uniform value lower bound on `twoStateSwitch`**:
playing `(1/2, 1/2)` achieves expected average payoff `≥ 1/2` for **all** horizons `n ≥ 1` and
**all** arbitrary history-dependent opponent strategies `τ`! -/
theorem twoStateSwitch_uniform_lower_value
    (τ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (s₀ : Fin 2) :
    let σ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
      ⟨fun _ _ _ ↦ 1 / 2, fun _ _ ↦ ⟨fun _ ↦ by norm_num, by norm_num⟩⟩
    (1 / 2 : ℝ) ≤ gameTreeExpect twoStateSwitch σ τ n [] s₀ / n := by
  intro σ
  have h := gameTree_constant_lam_lower_bound twoStateSwitch (l := 1 / 2)
    (vMin := 1 / 2) (vMax := 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ 1 / 2)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) σ
    (fun _ s b ↦ twoStateSwitch_shapley_half (1 / 2) (by norm_num) (by norm_num) s b)
    τ hn [] s₀
  simpa using h

end OptimizationDynamics.Test.Game.Stochastic.MertensNeymanE2E
