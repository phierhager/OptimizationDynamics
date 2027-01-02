/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.IncompleteInfoValue

/-!
# Tests for Aumann–Maschler Repeated Games with Incomplete Information

Instantiates `IncompleteInfoGame` on a concrete 2-state asymmetric-information signaling game
where the informed player strictly benefits from revealing the state:
- State `0`: payoff `1` if `a = 0`, `0` if `a = 1`.
- State `1`: payoff `1` if `a = 1`, `0` if `a = 0`.
At prior `p = (1/2, 1/2)`:
- Non-revealing value: `nrValue G p = 1/2`.
- Concavified value: `concavification (nrValue G) p = 1 > 1/2`.
- Both `avgLowerVal G n p` and `avgUpperVal G n p` converge to `1` as `n → ∞`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.IncompleteInfo

open Finset Filter Topology
open OptimizationDynamics.Game.IncompleteInfo

/-- Two-state signaling game where Player 1 matches the hidden state (`1` if `a = k`, else `0`). -/
def stateMatchGame : IncompleteInfoGame (Fin 2) (Fin 2) (Fin 2) where
  payoff k a _ := if a = k then 1 else 0

/-- Uniform prior `(1/2, 1/2)` on `Fin 2`. -/
noncomputable def halfPrior : Fin 2 → ℝ := fun _ ↦ 1 / 2

theorem halfPrior_mem_simplex : halfPrior ∈ simplex (Fin 2) := by
  refine ⟨fun _ ↦ by norm_num [halfPrior], ?_⟩
  simp [halfPrior]

/-- Point-mass prior on state `k`. -/
def diracPrior (k : Fin 2) : Fin 2 → ℝ := Pi.single k 1

theorem diracPrior_mem_simplex (k : Fin 2) : diracPrior k ∈ simplex (Fin 2) :=
  ⟨fun j ↦ by by_cases h : j = k <;> simp [diracPrior, h], by simp [diracPrior]⟩

/-- At each pure state `k`, Player 1 guarantees `1` by matching `k`. -/
theorem nrValue_dirac (k : Fin 2) : nrValue stateMatchGame (diracPrior k) = 1 := by
  have hle : nrValue stateMatchGame (diracPrior k) ≤ 1 := by
    have h1 := nrOptX_ge stateMatchGame (diracPrior k) (nrOptY_mem stateMatchGame (diracPrior k))
    have ha : ∀ a b, avgPayoff stateMatchGame (diracPrior k) a b ≤ 1 := fun a b ↦ by
      simp [avgPayoff, diracPrior, stateMatchGame, Pi.single_apply]
      by_cases h : a = k <;> simp [h]
    have h2 : nrPayoff stateMatchGame (diracPrior k)
        (nrOptX stateMatchGame (diracPrior k)) (nrOptY stateMatchGame (diracPrior k)) ≤ 1 := by
      have hinner : ∀ a, FiniteProbability.expectation (nrOptY stateMatchGame (diracPrior k))
          (avgPayoff stateMatchGame (diracPrior k) a) ≤ 1 := fun a ↦
        (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ha a b)
          ((nrOptY_mem stateMatchGame (diracPrior k)).1 b)).trans_eq
          (by rw [← sum_mul, (nrOptY_mem stateMatchGame (diracPrior k)).2, one_mul])
      exact (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hinner a)
        ((nrOptX_mem stateMatchGame (diracPrior k)).1 a)).trans_eq
        (by rw [← sum_mul, (nrOptX_mem stateMatchGame (diracPrior k)).2, one_mul])
    exact h1.trans h2
  have hge : 1 ≤ nrValue stateMatchGame (diracPrior k) := by
    have h := nrOptY_le stateMatchGame (diracPrior k) (diracPrior_mem_simplex k)
    have havg : ∀ b, avgPayoff stateMatchGame (diracPrior k) k b = 1 := fun b ↦ by
      simp [avgPayoff, diracPrior, stateMatchGame, Pi.single_apply]
    have heq : nrPayoff stateMatchGame (diracPrior k) (diracPrior k)
        (nrOptY stateMatchGame (diracPrior k)) = 1 := by
      simp only [nrPayoff, FiniteProbability.expectation, diracPrior, Pi.single_apply,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      have hs : ∑ b : Fin 2, nrOptY stateMatchGame (Pi.single k 1) b *
          avgPayoff stateMatchGame (Pi.single k 1) k b =
          ∑ b : Fin 2, nrOptY stateMatchGame (Pi.single k 1) b * 1 :=
        sum_congr rfl fun b _ ↦ by
          rw [show avgPayoff stateMatchGame (Pi.single k 1) k b = 1 from havg b]
      rw [hs]; simpa [diracPrior] using (nrOptY_mem stateMatchGame (diracPrior k)).2
    linarith
  exact le_antisymm hle hge

/-- At the uniform prior `(1/2, 1/2)`, the non-revealing one-shot value is `1/2`. -/
theorem nrValue_halfPrior : nrValue stateMatchGame halfPrior = 1 / 2 := by
  have havg : ∀ a b : Fin 2, avgPayoff stateMatchGame halfPrior a b = 1 / 2 := fun a b ↦ by
    fin_cases a <;> simp [avgPayoff, halfPrior, stateMatchGame]
  have hconst : ∀ x ∈ simplex (Fin 2),
      nrPayoff stateMatchGame halfPrior x (nrOptY stateMatchGame halfPrior) = 1 / 2 := fun x hx ↦ by
    have h1 : ∀ a, FiniteProbability.expectation (nrOptY stateMatchGame halfPrior)
        (avgPayoff stateMatchGame halfPrior a) = 1 / 2 := fun a ↦ by
      simp only [FiniteProbability.expectation]
      have hs : ∑ b : Fin 2, nrOptY stateMatchGame halfPrior b *
          avgPayoff stateMatchGame halfPrior a b =
          ∑ b : Fin 2, nrOptY stateMatchGame halfPrior b * (1 / 2) :=
        sum_congr rfl fun b _ ↦ by rw [havg a b]
      rw [hs, ← sum_mul, (nrOptY_mem stateMatchGame halfPrior).2, one_mul]
    calc nrPayoff stateMatchGame halfPrior x (nrOptY stateMatchGame halfPrior)
        = ∑ a : Fin 2, x a * FiniteProbability.expectation
            (nrOptY stateMatchGame halfPrior) (avgPayoff stateMatchGame halfPrior a) := rfl
      _ = ∑ a : Fin 2, x a * (1 / 2) := sum_congr rfl fun a _ ↦ by rw [h1 a]
      _ = 1 / 2 := by rw [← sum_mul, hx.2, one_mul]
  have hle : nrValue stateMatchGame halfPrior ≤ 1 / 2 :=
    (nrOptX_ge stateMatchGame halfPrior (nrOptY_mem stateMatchGame halfPrior)).trans_eq
      (hconst _ (nrOptX_mem stateMatchGame halfPrior))
  have hge : 1 / 2 ≤ nrValue stateMatchGame halfPrior :=
    (hconst halfPrior halfPrior_mem_simplex).symm.trans_le
      (nrOptY_le stateMatchGame halfPrior halfPrior_mem_simplex)
  exact le_antisymm hle hge

/-- Concavification strictly exceeds the non-revealing value: `cav u(1/2, 1/2) = 1 > 1/2`. -/
theorem concavification_halfPrior_eq_one :
    concavification (nrValue stateMatchGame) halfPrior = 1 := by
  have hle : concavification (nrValue stateMatchGame) halfPrior ≤ 1 := by
    refine csSup_le (concavification_slice_nonempty halfPrior_mem_simplex) ?_
    intro v hv
    refine le_bound_of_mem_graphHull (fun q hq ↦ ?_) hv
    have h1 := nrOptX_ge stateMatchGame q (nrOptY_mem stateMatchGame q)
    have ha : ∀ a b, avgPayoff stateMatchGame q a b ≤ 1 := fun a b ↦ by
      calc ∑ k : Fin 2, q k * stateMatchGame.payoff k a b
          ≤ ∑ k : Fin 2, q k * 1 := sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (by simp [stateMatchGame]; split_ifs <;> norm_num) (hq.1 k)
        _ = 1 := by rw [← sum_mul, hq.2, one_mul]
    have hinner : ∀ a, FiniteProbability.expectation (nrOptY stateMatchGame q)
        (avgPayoff stateMatchGame q a) ≤ 1 := fun a ↦
      (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ha a b)
        ((nrOptY_mem stateMatchGame q).1 b)).trans_eq
        (by rw [← sum_mul, (nrOptY_mem stateMatchGame q).2, one_mul])
    have h2 : nrPayoff stateMatchGame q (nrOptX stateMatchGame q) (nrOptY stateMatchGame q) ≤ 1 :=
      (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hinner a)
        ((nrOptX_mem stateMatchGame q).1 a)).trans_eq
        (by rw [← sum_mul, (nrOptX_mem stateMatchGame q).2, one_mul])
    exact h1.trans h2
  have hge : 1 ≤ concavification (nrValue stateMatchGame) halfPrior := by
    have hp_eq : ∑ i : Fin 2, (1 / 2 : ℝ) • diracPrior i = halfPrior := by
      ext k; fin_cases k <;> simp [diracPrior, halfPrior, Pi.single_apply]
    have hsplit := concavification_le_of_split (continuous_nrValue stateMatchGame)
      (w := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (q := diracPrior)
      (fun _ ↦ by norm_num) (by simp)
      diracPrior_mem_simplex hp_eq
    have hrhs : ∑ i : Fin 2, (1 / 2 : ℝ) * nrValue stateMatchGame (diracPrior i) = 1 := by
      simp [nrValue_dirac]
    linarith
  exact le_antisymm hle hge

/-- Strict information gain: `u(1/2, 1/2) < cav u(1/2, 1/2)`. -/
theorem strict_information_gain :
    nrValue stateMatchGame halfPrior < concavification (nrValue stateMatchGame) halfPrior := by
  rw [nrValue_halfPrior, concavification_halfPrior_eq_one]; norm_num

/-- Both the maxmin and minmax average values of `stateMatchGame` at `halfPrior` converge to `1`. -/
theorem stateMatchGame_values_tendsto_one :
    Tendsto (fun n : ℕ ↦ avgLowerVal stateMatchGame n halfPrior) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ avgUpperVal stateMatchGame n halfPrior) atTop (𝓝 1) := by
  simpa only [concavification_halfPrior_eq_one] using
    aumann_maschler_value_tendsto stateMatchGame halfPrior_mem_simplex

end OptimizationDynamics.Test.Game.IncompleteInfo
