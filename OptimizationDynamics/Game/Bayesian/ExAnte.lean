/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Bayesian.Subjective
import OptimizationDynamics.Meta.Provenance
import Mathlib.Probability.Kernel.Basic
public import OptimizationDynamics.Game.Equilibrium

/-!
# The ex-ante game of a Bayesian game with finitely many signals

Let `G` be a Bayesian game with subjective beliefs in which every player has finitely many
signals. Given nonnegative weights `w i t` on the types of every player (for instance the
marginal prior probabilities of the types), the *ex-ante game* (agent normal form) is the
normal-form game in which player `i` chooses a whole strategy `S i → A i` and minimizes the
`w i`-weighted sum of the interim losses of its types.

A Nash equilibrium of the ex-ante game is exactly a profile in which every type of positive
weight plays a best response at the interim stage: the interim loss of a type depends on the
own strategy only through the action of that type, so a deviation at a single type changes a
single summand. Under full support (all weights positive) the Nash equilibria of the ex-ante game
are the Bayes–Nash equilibria. Positivity cannot be weakened to nonnegativity: a type of weight
zero is ignored by the ex-ante game.

## Main definitions

* `interimSumGame w L`: the ex-ante game of abstract interim losses `L` with type weights `w`.
* `SubjectiveBayesianGame.exAnteGame G w`: the ex-ante game of a Bayesian game.

## Main results

* `isNashEquilibrium_interimSumGame_iff`: the abstract equivalence.
* `SubjectiveBayesianGame.isNashEquilibrium_exAnteGame_iff`: Nash equilibria of the ex-ante game
  are the profiles that are interim best responses at every type of positive weight.
* `SubjectiveBayesianGame.isBayesNashEquilibrium_iff_isNashEquilibrium_exAnteGame`: under full
  support, Bayes–Nash equilibria are the Nash equilibria of the ex-ante game (with finitely many
  players and signals, interim integrability is automatic).
* `SubjectiveBayesianGame.exists_isNashEquilibrium_exAnteGame_not_isBayesNashEquilibrium`: full
  support is needed.

## Implementation notes

Following the library's conventions, players minimize losses. The ex-ante game is defined for
arbitrary real weights; the results assume nonnegative or positive weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics

/-! ### Abstract interim losses -/

section Abstract

variable {ι : Type*} [DecidableEq ι] {S A : ι → Type*} [∀ i, Fintype (S i)]

/-- The *ex-ante game* of a family of interim losses `L i t σ b` (the loss of type `t` of player `i`
playing `b` against the profile `σ`) with type weights `w`: player `i` chooses a whole strategy
`S i → A i` and minimizes `∑ t, w i t * L i t σ (σ i t)`. -/
def interimSumGame (w : ∀ i, S i → ℝ) (L : ∀ i, S i → (∀ j, S j → A j) → A i → ℝ) :
    Game ι (fun i ↦ S i → A i) where
  strategies _ := univ
  loss i σ := ∑ t, w i t * L i t σ (σ i t)

variable {w : ∀ i, S i → ℝ} {L : ∀ i, S i → (∀ j, S j → A j) → A i → ℝ} {σ : ∀ i, S i → A i}

/-- **Ex-ante equilibrium is interim best response on the support.** If the interim losses of
player `i` do not depend on its own strategy (only on its action) and the weights are nonnegative,
a profile is a Nash equilibrium of the ex-ante game if and only if every type of positive weight
plays a best response. -/
@[main_result, folklore]
theorem isNashEquilibrium_interimSumGame_iff (hw : ∀ i t, 0 ≤ w i t)
    (hL : ∀ i t σ (τ : S i → A i) b, L i t (Function.update σ i τ) b = L i t σ b) :
    (interimSumGame w L).IsNashEquilibrium σ ↔
      ∀ i t, 0 < w i t → IsMinOn (L i t σ) univ (σ i t) := by
  classical
  have hdev : ∀ i (τ : S i → A i), (interimSumGame w L).loss i (Game.deviate σ i τ) =
      ∑ t, w i t * L i t σ (τ t) := fun i τ ↦ by
    simp only [interimSumGame, Game.deviate, hL, Function.update_self]
  constructor
  · intro h i t ht b _
    have h' := h.2 i (Function.update (σ i) t b) (mem_univ _)
    rw [hdev, interimSumGame, ← sub_nonneg] at h'
    simp only at h'
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single t (fun t' _ ht' ↦ by simp [ht']) (by simp)] at h'
    simp only [Function.update_self, ← mul_sub] at h'
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h' ht)
  · intro h
    refine ⟨fun i _ ↦ mem_univ _, fun i τ _ ↦ ?_⟩
    rw [hdev]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rcases (hw i t).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (h i t hpos (mem_univ _)) (hw i t)

end Abstract

/-! ### Bayesian games with finitely many signals -/

namespace SubjectiveBayesianGame

variable {ι : Type*} [DecidableEq ι] {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]

omit [∀ i, MeasurableSpace (S i)] in
/-- The action interim loss does not depend on the own strategy. -/
theorem actionInterimLoss_update [∀ i, MeasurableSpace (S i)] (G : SubjectiveBayesianGame ι S A)
    (σ : ∀ i, S i → A i) (i : ι) (τ : S i → A i) (t : S i) (b : A i) :
    G.actionInterimLoss (Function.update σ i τ) i t b = G.actionInterimLoss σ i t b := by
  simp only [actionInterimLoss, play_update, Function.update_idem]

variable [∀ i, Fintype (S i)] (G : SubjectiveBayesianGame ι S A)

/-- The *ex-ante game* (agent normal form) of `G` with type weights `w`: player `i` chooses a
whole strategy `S i → A i` and minimizes `∑ t, w i t * interimLoss σ i t`. When `w i` is the
marginal distribution of player `i`'s type, this is its ex-ante expected loss. -/
noncomputable def exAnteGame (w : ∀ i, S i → ℝ) : Game ι (fun i ↦ S i → A i) :=
  interimSumGame w fun i t σ b ↦ G.actionInterimLoss σ i t b

variable {G} {w : ∀ i, S i → ℝ} {σ : ∀ i, S i → A i}

theorem exAnteGame_loss (i : ι) :
    (G.exAnteGame w).loss i σ = ∑ t, w i t * G.interimLoss σ i t := by
  simp [exAnteGame, interimSumGame, actionInterimLoss_self]

/-- **Ex-ante equilibrium is interim best response on the support.** For nonnegative weights, a
profile is a Nash equilibrium of the ex-ante game if and only if every type of positive weight
plays a best response against the other players' strategies. -/
@[main_result, folklore]
theorem isNashEquilibrium_exAnteGame_iff (hw : ∀ i t, 0 ≤ w i t) :
    (G.exAnteGame w).IsNashEquilibrium σ ↔
      ∀ i t, 0 < w i t → IsMinOn (G.actionInterimLoss σ i t) univ (σ i t) :=
  isNashEquilibrium_interimSumGame_iff hw fun i t σ τ b ↦ G.actionInterimLoss_update σ i τ t b

omit [∀ i, Fintype (S i)] in
/-- With finitely many players and signals and measurable singletons, all interim losses are
integrable (beliefs are probability measures on a finite set). -/
theorem isInterimIntegrable_of_finite [Finite ι] [∀ i, Finite (S i)]
    [∀ i, MeasurableSingletonClass (S i)]
    (G : SubjectiveBayesianGame ι S A) (σ : ∀ i, S i → A i) : G.IsInterimIntegrable σ := by
  intro i t b
  have := G.isMarkovKernel_belief i
  exact Integrable.of_finite

/-- **Bayes–Nash equilibria are the Nash equilibria of the ex-ante game.** With finitely many
players and signals and positive type weights, a profile is a Bayes–Nash equilibrium if and only if
it is a Nash equilibrium of the ex-ante game. -/
@[main_result, folklore]
theorem isBayesNashEquilibrium_iff_isNashEquilibrium_exAnteGame [Finite ι]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)] (hw : ∀ i t, 0 < w i t) :
    G.IsBayesNashEquilibrium σ ↔ (G.exAnteGame w).IsNashEquilibrium σ := by
  rw [isBayesNashEquilibrium_iff, isNashEquilibrium_exAnteGame_iff fun i t ↦ (hw i t).le]
  exact ⟨fun h i t _ ↦ h.2.2 i t, fun h ↦ ⟨fun i ↦ measurable_of_countable _,
    isInterimIntegrable_of_finite G σ, fun i t ↦ h i t (hw i t)⟩⟩

/-- **Full support is needed.** There is a one-player game with a single signal of weight zero in
which a strictly dominated action is a Nash equilibrium of the ex-ante game but not a Bayes–Nash
equilibrium. -/
theorem exists_isNashEquilibrium_exAnteGame_not_isBayesNashEquilibrium :
    ∃ (G : SubjectiveBayesianGame Unit (fun _ ↦ Unit) (fun _ ↦ Bool)) (w : Unit → Unit → ℝ)
      (σ : Unit → Unit → Bool), (∀ i t, 0 ≤ w i t) ∧ (G.exAnteGame w).IsNashEquilibrium σ ∧
        ¬ G.IsBayesNashEquilibrium σ := by
  let G : SubjectiveBayesianGame Unit (fun _ ↦ Unit) (fun _ ↦ Bool) :=
    { loss := fun _ _ a ↦ if a () then 0 else 1
      belief := fun _ ↦ Kernel.const _ (Measure.dirac fun _ ↦ ())
      isMarkovKernel_belief := fun _ ↦ inferInstance }
  refine ⟨G, fun _ _ ↦ 0, fun _ _ ↦ false, fun _ _ ↦ le_rfl, ?_, fun h ↦ ?_⟩
  · rw [isNashEquilibrium_exAnteGame_iff fun _ _ ↦ le_rfl]
    exact fun _ _ h ↦ absurd h (lt_irrefl 0)
  · have := ((isBayesNashEquilibrium_iff_isNashEquilibrium_exAnteGame (w := fun _ _ ↦ 1)
      fun _ _ ↦ one_pos).1 h)
    rw [isNashEquilibrium_exAnteGame_iff fun _ _ ↦ zero_le_one] at this
    have h1 := this () () one_pos (mem_univ true)
    simp [actionInterimLoss, G] at h1
    linarith

end SubjectiveBayesianGame

end OptimizationDynamics
