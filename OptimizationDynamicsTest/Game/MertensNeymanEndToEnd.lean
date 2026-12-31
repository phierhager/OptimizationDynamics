/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanEndToEnd

/-!
# Tests for End-to-End Mertens–Neyman Adaptive Discount Strategies

Concrete checks with zero assumed `hshap` or `hvar`:
1. `β(2) = 5/4` satisfies `1 < β(2)` and `β(2) - 1 - β(2)/2 = -3/8 < -1/4`.
2. `twoStateSwitch`: exact Shapley discounted value `discVal twoStateSwitch l s = 1 / 2` for all
   `l ∈ (0, 1]` and both states, derived by Banach fixed-point uniqueness.
3. Exact two-sided uniform value `v_∞ ≡ 1 / 2` on `twoStateSwitch` against all arbitrary
   history-dependent opponent strategies, directly from `mertens_neyman_uniform_value_exists`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.MertensNeymanE2E

open Filter Topology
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

/-- Exact discounted Shapley value of `twoStateSwitch` is identically `1 / 2` for all `l ∈ (0, 1]`.
-/
theorem twoStateSwitch_discVal_eq_half {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (s : Fin 2) :
    discVal twoStateSwitch l s = 1 / 2 := by
  have hfix : shapleyOp twoStateSwitch l (fun _ ↦ 1 / 2) = fun _ ↦ 1 / 2 := by
    funext s'
    change -matValue (fun a b : Fin 2 ↦
      -(l * twoStateSwitch.reward s' a b +
        (1 - l) * ∑ s'' : Fin 2, twoStateSwitch.trans s' a b s'' * (1 / 2))) = 1 / 2
    set C : Fin 2 → Fin 2 → ℝ := fun a b ↦
      -(l * twoStateSwitch.reward s' a b +
        (1 - l) * ∑ s'' : Fin 2, twoStateSwitch.trans s' a b s'' * (1 / 2))
    have hmem : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ stdSimplex ℝ (Fin 2) :=
      ⟨fun _ ↦ by norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    let z : MatSaddle C := {
      row := ⟨fun _ ↦ 1 / 2, hmem⟩
      col := ⟨fun _ ↦ 1 / 2, hmem⟩
      isSaddle := fun p hp q hq ↦ by
        have hrow : ∀ q', q' ∈ stdSimplex ℝ (Fin 2) →
            matPayoff C (fun _ ↦ 1 / 2) q' = -(1 / 2) :=
          fun q' hq' ↦ by
            have hsum : q' 0 + q' 1 = 1 := by simpa [Fin.sum_univ_two] using hq'.2
            fin_cases s' <;>
              simp [matPayoff, C, twoStateSwitch, Fin.sum_univ_two] <;> linarith
        have hcol : ∀ p', p' ∈ stdSimplex ℝ (Fin 2) →
            matPayoff C p' (fun _ ↦ 1 / 2) = -(1 / 2) :=
          fun p' hp' ↦ by
            have hsum : p' 0 + p' 1 = 1 := by simpa [Fin.sum_univ_two] using hp'.2
            fin_cases s' <;>
              simp [matPayoff, C, twoStateSwitch, Fin.sum_univ_two] <;> linarith
        rw [hrow q hq, hrow (fun _ ↦ 1 / 2) hmem, hcol p hp]
        exact ⟨le_rfl, le_rfl⟩
    }
    rw [← z.payoff_eq_value]
    fin_cases s' <;>
      simp [matPayoff, z, C, twoStateSwitch, Fin.sum_univ_two] <;> linarith
  exact congrFun (discVal_unique twoStateSwitch hl0 hl1 hfix).symm s

/-- **Unconditional game-tree uniform lower bound on `twoStateSwitch`** (zero `hshap`!):
playing `optStrat1 twoStateSwitch (1/2)` achieves expected average payoff `≥ 1 / 2` for **all**
horizons `n ≥ 1` and **all** arbitrary history-dependent opponent strategies `τ`! -/
theorem twoStateSwitch_uniform_lower_value
    (τ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    {n : ℕ} (hn : 1 ≤ n) (s₀ : Fin 2) :
    let σ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
      ⟨fun _ s ↦ optStrat1 twoStateSwitch (1 / 2) s,
       fun _ s ↦ optStrat1_isMix twoStateSwitch (1 / 2) s⟩
    (1 / 2 : ℝ) ≤ gameTreeExpect twoStateSwitch σ τ n [] s₀ / n := by
  intro σ
  have h := gameTree_constant_lam_lower_bound twoStateSwitch (l := 1 / 2)
    (vMin := 1 / 2) (vMax := 1 / 2) (by norm_num) (by norm_num)
    (fun s ↦ by rw [twoStateSwitch_discVal_eq_half (by norm_num) (by norm_num) s])
    (fun s ↦ by rw [twoStateSwitch_discVal_eq_half (by norm_num) (by norm_num) s])
    τ hn [] s₀
  simpa using h

/-- **Exact two-sided uniform value `v_∞ ≡ 1 / 2` on `twoStateSwitch`** fired directly from
`mertens_neyman_uniform_value_exists`! -/
theorem twoStateSwitch_mn_uniform_value :
    (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∃ N₁ : ℕ,
      ∀ n ≥ N₁, ∀ τ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∀ s₀ : Fin 2,
        (1 / 2 : ℝ) - ε ≤ gameTreeExpect twoStateSwitch σ τ n [] s₀ / n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∃ N₂ : ℕ,
      ∀ n ≥ N₂, ∀ σ : HistStrat (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∀ s₀ : Fin 2,
        gameTreeExpect twoStateSwitch σ τ n [] s₀ / n ≤ (1 / 2 : ℝ) + ε) := by
  obtain ⟨vStar, hvTend, hlo, hhi⟩ :=
    mertens_neyman_uniform_value_exists twoStateSwitch (K := 1) (C := 0) (l₀ := 1)
      le_rfl le_rfl zero_lt_one le_rfl fun l μ hl hl1 hμ hμ1 s ↦ by
        rw [twoStateSwitch_discVal_eq_half hl hl1 s, twoStateSwitch_discVal_eq_half hμ hμ1 s]
        simp
  have hv_eq : ∀ s : Fin 2, vStar s = 1 / 2 := fun s ↦ by
    have h1 : Tendsto (fun l ↦ discVal twoStateSwitch l s) (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun l hl ↦
        (twoStateSwitch_discVal_eq_half hl.1 hl.2.le s).symm)
    exact tendsto_nhds_unique (hvTend s) h1
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨σ, N₁, hN₁⟩ := hlo ε hε
    exact ⟨σ, N₁, fun n hn τ s₀ ↦ by simpa [hv_eq s₀] using hN₁ n hn τ s₀⟩
  · obtain ⟨τ, N₂, hN₂⟩ := hhi ε hε
    exact ⟨τ, N₂, fun n hn σ s₀ ↦ by simpa [hv_eq s₀] using hN₂ n hn σ s₀⟩

end OptimizationDynamics.Test.Game.Stochastic.MertensNeymanE2E
