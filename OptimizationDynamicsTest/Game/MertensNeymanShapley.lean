/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanShapley

/-!
# Tests for Shapley-Operator Lipschitz Regularity & Exact Absorbing Game Value

Concrete checks on the actual 2-state absorbing game `absorbingGame (1/2) 1`:
1. Exact Bellman equation and `discVal (absorbingGame (1/2) 1) lam s = absorbingVal (1/2) 1 lam s`.
2. Unconditional discount-Lipschitz bound via `shapley_discVal_lip_of_game` (zero `hcontr`!).
3. Exact uniform total variation bound `TV ≤ 2` along any decreasing discount grid in `(0, 1]`.
4. Exact asymptotic limit `v_lam(s) → 1` as `lam → 0⁺` for both states.
5. Exact two-sided game-tree uniform value `1` against ALL history-dependent opponent strategies!
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.MertensNeymanShapley

open Finset Filter Topology
open OptimizationDynamics.Game.Stochastic.MertensNeymanE2E
open OptimizationDynamics.Game.Stochastic.MertensNeymanShapley

/-- Exact Bellman–Shapley equation for the `(p = 1/2, rStar = 1)` absorbing game. -/
theorem absorbing_half_bellman {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    absorbingVal (1 / 2) 1 lam false =
      (1 - lam) * ((1 / 2) * absorbingVal (1 / 2) 1 lam true +
        (1 - 1 / 2) * absorbingVal (1 / 2) 1 lam false) := by
  have h := (absorbingVal_solves_bellman (p := 1 / 2) (rStar := 1) (by norm_num) hlam hlam1).2
  simpa using h

/-- Exact identification of `discVal (absorbingGame (1/2) 1)` with `absorbingVal (1/2) 1`. -/
theorem absorbing_half_discVal_eq {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (s : Bool) :
    discVal (absorbingGame (1 / 2) 1 (by norm_num) (by norm_num)) lam s =
      absorbingVal (1 / 2) 1 lam s :=
  discVal_absorbingGame_eq (by norm_num) (by norm_num) hlam hlam1 s

/-- Unconditional discount-Lipschitz bound on `absorbingGame (1/2) 1` (zero `hcontr`!). -/
theorem absorbing_half_discVal_lip {l μ : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (s : Bool) :
    |discVal (absorbingGame (1 / 2) 1 (by norm_num) (by norm_num)) l s -
     discVal (absorbingGame (1 / 2) 1 (by norm_num) (by norm_num)) μ s| ≤
      (2 / max l μ) * |l - μ| := by
  have h := shapley_discVal_lip_of_game
    (absorbingGame (1 / 2) 1 (by norm_num) (by norm_num)) (M := 1)
    (fun s' _ _ ↦ by cases s' <;> simp [absorbingGame]) hl hl1 hμ hμ1 s
  simpa using h

/-- Exact uniform total variation bound `TV ≤ 2` across any monotone discount grid in `(0, 1]`. -/
theorem absorbing_half_tv_le {n : ℕ} (lam : ℕ → ℝ)
    (hpos : ∀ k ≤ n, 0 < lam k) (hle1 : ∀ k ≤ n, lam k ≤ 1)
    (hdec : ∀ k < n, lam (k + 1) ≤ lam k) (s : Bool) :
    ∑ k ∈ range n, |absorbingVal (1 / 2) 1 (lam (k + 1)) s - absorbingVal (1 / 2) 1 (lam k) s| ≤
      2 := by
  have hbd : ∀ k ≤ n, |absorbingVal (1 / 2) 1 (lam k) s| ≤ 1 := fun k hk ↦ by
    cases s
    · simp only [absorbingVal]
      have hd : 0 < lam k + (1 - lam k) * (1 / 2) := by linarith [hpos k hk, hle1 k hk]
      have hnn : 0 ≤ (1 - lam k) * (1 / 2) * 1 / (lam k + (1 - lam k) * (1 / 2)) :=
        div_nonneg (by linarith [hle1 k hk]) hd.le
      rw [abs_of_nonneg hnn, div_le_one hd]; linarith [hpos k hk]
    · simp [absorbingVal]
  have hmono : ∀ k < n,
      absorbingVal (1 / 2) 1 (lam k) s ≤ absorbingVal (1 / 2) 1 (lam (k + 1)) s := fun k hk ↦
    absorbingVal_antitone_in_lam (by norm_num) zero_le_one
      (hpos (k + 1) hk) (hle1 (k + 1) hk) (hpos k hk.le) (hle1 k hk.le) (hdec k hk) s
  have h := monotone_grid_tv_le (M := 1) hbd (Or.inl hmono)
  norm_num at h; exact h

/-- Exact uniform value limit `v_lam(s) → 1` as `lam → 0⁺` for both states! -/
theorem absorbing_half_uniform_val (s : Bool) :
    Tendsto (fun lam : ℝ ↦ absorbingVal (1 / 2) 1 lam s) (𝓝[>] 0) (𝓝 1) :=
  absorbingVal_tendsto_uniform (by norm_num) s

/-- End-to-end two-sided uniform value `1` on the actual game tree of `absorbingGame (1/2) 1`! -/
theorem absorbing_half_gameTree_uniform_value :
    let G := absorbingGame (1 / 2) 1 (by norm_num) (by norm_num)
    (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∃ N₁ : ℕ,
      ∀ n ≥ N₁, ∀ τ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∀ s₀ : Bool,
        1 - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∃ N₂ : ℕ,
      ∀ n ≥ N₂, ∀ σ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∀ s₀ : Bool,
        gameTreeExpect G σ τ n [] s₀ / n ≤ 1 + ε) :=
  absorbingGame_uniform_value_exists (by norm_num) (by norm_num)

end OptimizationDynamics.Test.Game.Stochastic.MertensNeymanShapley
