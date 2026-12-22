/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.ExtensiveForm
import OptimizationDynamics.Game.PerfectBayesian

/-!
# Regression tests for extensive-form games, backward induction, Kuhn, and PBE (`10.11`–`10.15`)
-/

open OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.ExtensiveFormGames

/-- Two-player perfect-information entry-deterrence tree:
Player `false` (entrant) chooses Enter (`1`) or Stay Out (`0`); if Enter, player `true`
(incumbent) chooses Fight (`0`, losses `(3, 2)`) or Accommodate (`1`, losses `(1, 0)`). -/
noncomputable def entryTree : PIGameTree Bool :=
  .decision false 1 fun a ↦
    if a = 0 then .terminal (fun i ↦ if i then 0 else 2)
    else .decision true 1 fun b ↦
      if b = 0 then .terminal (fun i ↦ if i then 2 else 3)
      else .terminal (fun i ↦ if i then 0 else 1)

private lemma entryTree_chanceValid : entryTree.ChanceValid := by
  intro a
  fin_cases a <;> simp [PIGameTree.ChanceValid]

example : PIGameTree.IsSubgamePerfect (PIGameTree.backwardInduction entryTree) :=
  PIGameTree.backwardInduction_isSubgamePerfect entryTree entryTree_chanceValid

/-- Two-player signaling game tree: chance draws type `Fin 2` uniformly, player `false` observes
its type (`I false = Fin 2`) and sends a binary message (`Fin 2`), and player `true` observes
only the message (`I true = Fin 2`) without knowing the type, then responds (`Fin 2`). -/
noncomputable def signalingTree :
    GameTree Bool (fun _ ↦ Fin 2) (fun _ _ ↦ Fin 2) :=
  .chance 1 (fun _ ↦ 1 / 2) fun θ ↦
    .decision false θ fun m ↦
      .decision true m fun a ↦
        .terminal (fun i ↦ if i then (if a = θ then 0 else 1) else (if a = 0 then 0 else 1))

private lemma signalingTree_chancePos : signalingTree.ChancePos := by
  refine ⟨fun _ ↦ by norm_num, ?_, fun θ m a ↦ trivial⟩
  simp

private lemma signalingTree_leaf_hist
    {ℓ : GameTree.Leaf Bool (fun _ ↦ Fin 2) (fun _ _ ↦ Fin 2)}
    (hℓ : ℓ ∈ GameTree.leaves signalingTree) (i : Bool) :
    ∃ u a, ℓ.hist i = [⟨u, a⟩] := by
  dsimp only [signalingTree, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_map, List.mem_singleton] at hℓ
  obtain ⟨c, _, m, ⟨a, _, b, _, rfl⟩, rfl⟩ := hℓ
  cases i
  · exact ⟨c, a, by simp⟩
  · exact ⟨a, b, by simp⟩

private lemma signalingTree_perfectRecall : signalingTree.IsPerfectRecall := by
  refine ⟨?_, fun _ _ ↦ [], ?_⟩
  · intro ℓ hℓ i
    obtain ⟨u, a, hhist⟩ := signalingTree_leaf_hist hℓ i
    simp [hhist]
  · intro ℓ hℓ i u p₁ p₂ a heq
    obtain ⟨u₀, a₀, hhist⟩ := signalingTree_leaf_hist hℓ i
    rw [hhist] at heq
    cases p₁ with
    | nil => rfl
    | cons _ tl => simp at heq

example : ∃ b : Bool → Fin 2 → Fin 2 → ℝ,
    (∀ _i _u, b _i _u ∈ simplex (Fin 2)) ∧
      ∀ (i : Bool) (q : Fin 2 → Fin 2 → ℝ), (∀ _u, q _u ∈ simplex (Fin 2)) →
        signalingTree.evalBehavioral b i ≤
          signalingTree.evalBehavioral (Function.update b i q) i :=
  signalingTree.exists_behavioralNashEquilibrium signalingTree_perfectRecall

example : ∃ (b : Bool → Fin 2 → Fin 2 → ℝ)
      (β : ∀ (i : Bool) (u : Fin 2), Fin (GameTree.nodesAt signalingTree i u).length → ℝ),
    GameTree.IsPerfectBayesianEquilibrium signalingTree b β :=
  GameTree.exists_isPerfectBayesianEquilibrium signalingTree signalingTree_chancePos
    signalingTree_perfectRecall

end OptimizationDynamicsTest.ExtensiveFormGames
