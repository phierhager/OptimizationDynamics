/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.ExtensiveFormGeneral

/-!
# Concrete witnesses for extensive-form realization and Kuhn's theorem (`10.11`–`10.13`)

Exercises:
1. Perfect-recall 2-player matching game leaf realization equivalence (`GameTree`).
2. Imperfect-recall non-absentminded counterexample (`forgetfulGame`): satisfies `no_repeat`,
   fails `IsPerfectRecall`, and admits a mixed strategy with no equivalent behavioral strategy.
3. Countable-horizon continuous-action (`ℝ`) Aumann–Kuhn realization equivalence via
   `Kernel.trajMeasure` and `condDistrib`.
4. Multi-player countable-horizon game with continuous chance and action spaces.
-/

open MeasureTheory OptimizationDynamics OptimizationDynamics.Game Preorder ProbabilityTheory

section PerfectRecallTree

private def matchGame : GameTree (Fin 2) (fun _ ↦ Unit) (fun _ _ ↦ Bool) :=
  .decision 0 () fun a ↦
    .decision 1 () fun b ↦
      .terminal fun i ↦
        if i = 0 then (if a = b then 0 else 1) else (if a = b then 1 else 0)

private lemma matchGame_isPerfectRecall : matchGame.IsPerfectRecall := by
  refine ⟨?_, fun _ _ ↦ [], ?_⟩
  · intro ℓ hℓ i
    simp only [GameTree.leaves, GameTree.leavesAux, matchGame, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, List.mem_singleton, true_and] at hℓ
    rcases hℓ with ⟨a, b, rfl⟩
    fin_cases i <;> simp
  · intro ℓ hℓ i u p₁ p₂ a heq
    simp only [GameTree.leaves, GameTree.leavesAux, matchGame, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, List.mem_singleton, true_and] at hℓ
    rcases hℓ with ⟨a₀, b₀, rfl⟩
    fin_cases i <;> cases p₁ <;> simp at heq <;> rfl

example (μ : ∀ i : Fin 2, GameTree.PureStrat (fun _ ↦ Unit) (fun _ _ ↦ Bool) i → ℝ)
    (hμ : ∀ i, μ i ∈ simplex (GameTree.PureStrat (fun _ ↦ Unit) (fun _ _ ↦ Bool) i)) :
    ∃ b : Fin 2 → Unit → Bool → ℝ,
      (∀ i u, b i u ∈ simplex Bool) ∧
      ∀ ℓ ∈ GameTree.leaves matchGame,
        GameTree.leafProbBehavioral b ℓ = GameTree.leafProbMixed μ ℓ :=
  GameTree.kuhn_leaf_realization_equivalence matchGame matchGame_isPerfectRecall μ hμ

end PerfectRecallTree

section ImperfectRecallWitness

example : (∀ ℓ ∈ GameTree.leaves forgetfulGame, ∀ i, ((ℓ.hist i).map Sigma.fst).Nodup) ∧
    ¬ forgetfulGame.IsPerfectRecall :=
  ⟨forgetfulGame_no_repeat, forgetfulGame_not_perfect_recall⟩

example : ∃ μ : ∀ i : Unit, GameTree.PureStrat (fun _ ↦ Bool) (fun _ _ ↦ Bool) i → ℝ,
    (∀ i, μ i ∈ simplex (GameTree.PureStrat (fun _ ↦ Bool) (fun _ _ ↦ Bool) i)) ∧
    ¬ ∃ b : Unit → Bool → Bool → ℝ,
      (∀ i u, b i u ∈ simplex Bool) ∧
      ∀ ℓ ∈ GameTree.leaves forgetfulGame,
        GameTree.leafProbBehavioral b ℓ = GameTree.leafProbMixed μ ℓ :=
  imperfect_recall_no_equivalent_behavioral

end ImperfectRecallWitness

section ContinuousCountableAumannKuhn

example (μ : ProbabilityMeasure (∀ _ : ℕ, ℝ)) :
    Kernel.trajMeasure ((μ : Measure (∀ _ : ℕ, ℝ)).map (fun x ↦ x 0))
        (aumannBehavioralKernel μ) =
      (μ : Measure (∀ _ : ℕ, ℝ)) :=
  aumann_kuhn_countable_realization_equivalence μ

example (G : CountableExtensiveGame (Fin 2) (fun _ ↦ ℝ) (fun _ _ ↦ ℝ))
    (μ : ∀ _ : Fin 2, ProbabilityMeasure (∀ _ : ℕ, ℝ)) :
    ∃ (μ₀ : ∀ _ : Fin 2, ProbabilityMeasure ℝ)
      (β : ∀ _ : Fin 2, ∀ n : ℕ, Kernel (∀ _ : Finset.Iic n, ℝ) ℝ)
      (_ : ∀ i n, IsMarkovKernel (β i n)),
      let ν : Measure (∀ n : ℕ, StageOutcome (Fin 2) (fun _ ↦ ℝ) (fun _ _ ↦ ℝ) n) :=
        Kernel.trajMeasure (G.initChance.toMeasure.prod (Measure.pi fun i ↦ (μ₀ i).toMeasure))
          (G.jointStepKernel β)
      (∀ i, ν.map (fun z n ↦ (z n).2 i) = (μ i).toMeasure) ∧
      (ν.map (fun z i n ↦ (z n).2 i) = Measure.pi fun i ↦ (μ i).toMeasure) ∧
      (∀ n, condDistrib (fun z ↦ (z (n + 1)).1) (frestrictLe n) ν
        =ᵐ[ν.map (frestrictLe n)] G.chanceKernel n) :=
  countable_extensive_kuhn_realization G μ

end ContinuousCountableAumannKuhn
