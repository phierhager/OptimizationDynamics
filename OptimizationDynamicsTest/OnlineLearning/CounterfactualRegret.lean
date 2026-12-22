/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.CounterfactualRegret

/-!
# Regression tests for counterfactual regret minimization (`11.09`)
-/

open Finset OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.CounterfactualRegret

/-- Two-player zero-sum sequential matching pennies game tree with perfect recall. -/
noncomputable def seqMatchingPennies :
    GameTree (Fin 2) (fun _ ↦ Unit) (fun _ _ ↦ Bool) :=
  .decision 0 () fun a₀ ↦
    .decision 1 () fun a₁ ↦
      .terminal (fun i ↦ if i = 0 then (if a₀ = a₁ then -1 else 1) else (if a₀ = a₁ then 1 else -1))

private lemma seqMP_chanceValid : seqMatchingPennies.ChanceValid := by
  intro a b
  exact trivial

private lemma seqMP_leaf_hist
    {ℓ : GameTree.Leaf (Fin 2) (fun _ ↦ Unit) (fun _ _ ↦ Bool)}
    (hℓ : ℓ ∈ GameTree.leaves seqMatchingPennies) (i : Fin 2) :
    ∃ a, ℓ.hist i = [⟨(), a⟩] := by
  dsimp only [seqMatchingPennies, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_singleton] at hℓ
  obtain ⟨a₀, _, a₁, _, rfl⟩ := hℓ
  fin_cases i
  · exact ⟨a₀, by simp⟩
  · exact ⟨a₁, by simp⟩

private lemma seqMP_perfectRecall : seqMatchingPennies.IsPerfectRecall := by
  refine ⟨?_, fun _ _ ↦ [], ?_⟩
  · intro ℓ hℓ i
    obtain ⟨a, ha⟩ := seqMP_leaf_hist hℓ i
    simp [ha]
  · intro ℓ hℓ i u p₁ p₂ a heq
    obtain ⟨a₀, ha₀⟩ := seqMP_leaf_hist hℓ i
    rw [ha₀] at heq
    cases p₁ with
    | nil => rfl
    | cons _ tl => simp at heq

private lemma seqMP_zeroSum :
    ∀ ℓ ∈ seqMatchingPennies.leaves, ℓ.loss 0 + ℓ.loss 1 = 0 := by
  intro ℓ hℓ
  dsimp only [seqMatchingPennies, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_singleton] at hℓ
  obtain ⟨a₀, _, a₁, _, rfl⟩ := hℓ
  by_cases h : a₀ = a₁ <;> simp [h]

private lemma seqMP_bound :
    ∀ ℓ ∈ seqMatchingPennies.leaves, |ℓ.loss 0| ≤ 1 ∧ |ℓ.loss 1| ≤ 1 := by
  intro ℓ hℓ
  dsimp only [seqMatchingPennies, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_singleton] at hℓ
  obtain ⟨a₀, _, a₁, _, rfl⟩ := hℓ
  by_cases h : a₀ = a₁ <;> simp [h]

example (b : ℕ → ∀ _j : Fin 2, Unit → Bool → ℝ) (q : Unit → Bool → ℝ)
    (hq : ∀ u, q u ∈ simplex Bool) (T : ℕ) :
    ∑ r ∈ range T,
        (seqMatchingPennies.evalBehavioral (b r) 0 -
          seqMatchingPennies.evalBehavioral (Function.update (b r) 0 q) 0) ≤
      ∑ u : Unit,
        (Finset.univ : Finset Bool).sup' Finset.univ_nonempty (fun a ↦
          max (∑ r ∈ range T,
            ((∑ c : Bool, b r 0 u c * GameTree.cfActionLoss seqMatchingPennies 0 (b r) u c) -
              GameTree.cfActionLoss seqMatchingPennies 0 (b r) u a)) 0) :=
  GameTree.cfr_regret_decomposition 0 seqMatchingPennies seqMP_perfectRecall b q hq T

example (q : Unit → Bool → ℝ) (hq : ∀ u, q u ∈ simplex Bool) (T : ℕ) :
    ∑ r ∈ range T,
        (seqMatchingPennies.evalBehavioral (GameTree.cfrStrategy seqMatchingPennies r) 0 -
          seqMatchingPennies.evalBehavioral
            (Function.update (GameTree.cfrStrategy seqMatchingPennies r) 0 q) 0) ≤
      ∑ _u : Unit, (2 * 1 : ℝ) * Real.sqrt ((Fintype.card Bool : ℝ) * T) :=
  GameTree.cfr_regret_matching_rate 0 seqMatchingPennies seqMP_perfectRecall seqMP_chanceValid
    zero_le_one (fun ℓ hℓ ↦ (seqMP_bound ℓ hℓ).1) q hq T

example {T : ℕ} (hT : 0 < T) :
    let bAvg := GameTree.cfrAverageBehavioral seqMP_perfectRecall.2.choose
      (GameTree.cfrStrategy seqMatchingPennies) T
    (∀ i u, bAvg i u ∈ simplex Bool) ∧
      ∀ (i : Fin 2) (q : Unit → Bool → ℝ), (∀ u, q u ∈ simplex Bool) →
        seqMatchingPennies.evalBehavioral bAvg i -
          seqMatchingPennies.evalBehavioral (Function.update bAvg i q) i ≤
          (∑ _k : Fin 2, ∑ _u : Unit, (2 * 1 : ℝ) * Real.sqrt (Fintype.card Bool : ℝ)) /
            Real.sqrt T :=
  GameTree.cfr_zero_sum_nash_gap_rate seqMatchingPennies seqMP_perfectRecall seqMP_chanceValid
    seqMP_zeroSum zero_le_one
    (fun ℓ hℓ i ↦ by
      fin_cases i
      · exact (seqMP_bound ℓ hℓ).1
      · exact (seqMP_bound ℓ hℓ).2)
    hT

end OptimizationDynamicsTest.CounterfactualRegret
