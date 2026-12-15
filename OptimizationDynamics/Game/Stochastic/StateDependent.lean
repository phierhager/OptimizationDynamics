/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.DecisionProcess.Finite.Optimality
public import OptimizationDynamics.DecisionProcess.Finite.Basic
public import OptimizationDynamics.Game.CorrelatedEquilibrium
import OptimizationDynamics.Meta.Provenance

/-!
# State-dependent finite discounted Markov games

The action type depends on both state and player; each player has its own discount below one.
All players share the controlled transition. Freezing independently randomized opponents gives
an actual MDP on the deviator's state-dependent action sets, with that player's discount.
Unilateral values agree with that MDP, and stationary perfection is equivalent to the coupled
Bellman best-response equations. These are the finite-model hypotheses used in [fink1964].
-/

@[expose] public section

namespace OptimizationDynamics

variable (I S : Type*) (A : S → I → Type*) [Fintype S]

/-- A finite discounted Markov game with state-dependent actions and player-specific discounts. -/
structure FiniteStateMarkovGame extends FiniteControlledProcess S (fun s ↦ (i : I) → A s i) where
  /-- Individual costs at each state and joint action. -/
  cost : (i : I) → (s : S) → ((j : I) → A s j) → ℝ
  /-- Each player has its own discount factor. -/
  discount : I → NNReal
  /-- Strict discounting. -/
  discount_lt_one : ∀ i, discount i < 1

namespace FiniteStateMarkovGame

variable {I S A} [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)]
  (G : FiniteStateMarkovGame I S A)

/-- Independent stationary randomized policies, one per player. -/
abbrev PolicyProfile := (i : I) → StationaryPolicy S (fun s ↦ A s i)

/-- Mixed action profile at a state. -/
def mixedAt (π : PolicyProfile (S := S) (A := A)) (s : S) : (i : I) → A s i → ℝ :=
  fun i ↦ (π i s).1

/-- Independent policies determine a joint randomized Markov policy. -/
def jointPolicy (π : PolicyProfile (S := S) (A := A)) :
    StationaryPolicy S (fun s ↦ (i : I) → A s i) :=
  fun s ↦ ⟨Game.productDistribution (mixedAt π s),
    Game.productDistribution_mem (fun i ↦ (π i s).2)⟩

/-- One player's evaluation model on the common joint-action space. -/
def playerMDP (i : I) : FiniteMDP S (fun s ↦ (j : I) → A s j) where
  toFiniteControlledProcess := G.toFiniteControlledProcess
  cost := G.cost i
  discount := G.discount i
  discount_lt_one := G.discount_lt_one i

/-- Individual value of an independent stationary policy profile. -/
noncomputable def playerValue (π : PolicyProfile (S := S) (A := A)) (i : I) : S → ℝ :=
  (G.playerMDP i).policyValue (jointPolicy π)

/-- Stationary Markov perfection: no unilateral stationary deviation improves any state. -/
def IsMarkovPerfect (π : PolicyProfile (S := S) (A := A)) : Prop :=
  ∀ i (σ : StationaryPolicy S (fun s ↦ A s i)),
    G.playerValue π i ≤ G.playerValue (Game.deviate π i σ) i

/-- Statewise approximate stationary Markov perfection. -/
def IsApproxMarkovPerfect (ε : ℝ) (π : PolicyProfile (S := S) (A := A)) : Prop :=
  ∀ i (σ : StationaryPolicy S (fun s ↦ A s i)) s,
    G.playerValue π i s ≤ G.playerValue (Game.deviate π i σ) i s + ε

theorem isApproxMarkovPerfect_zero_iff (π : PolicyProfile (S := S) (A := A)) :
    G.IsApproxMarkovPerfect 0 π ↔ G.IsMarkovPerfect π := by
  simp only [IsApproxMarkovPerfect, IsMarkovPerfect, add_zero, Pi.le_def]

/-- The static policy-space game for a specified initial state distribution. -/
noncomputable def policyGame (μ : S → ℝ) :
    Game I (fun i ↦ StationaryPolicy S (fun s ↦ A s i)) where
  strategies _ := Set.univ
  loss i π := FiniteProbability.expectation μ (G.playerValue π i)

theorem IsMarkovPerfect.isNashEquilibrium {π : PolicyProfile (S := S) (A := A)}
    (hπ : G.IsMarkovPerfect π) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    (G.policyGame μ).IsNashEquilibrium π := by
  exact ⟨fun _ _ ↦ Set.mem_univ _, fun i σ _ ↦ FiniteProbability.expectation_mono hμ (hπ i σ)⟩

omit [Fintype S] [Fintype I] in
theorem mixedAt_deviate (π : PolicyProfile (S := S) (A := A)) (i : I)
    (σ : StationaryPolicy S (fun s ↦ A s i)) (s : S) :
    mixedAt (Game.deviate π i σ) s = Game.deviate (mixedAt π s) i (σ s).1 := by
  funext j
  by_cases h : j = i
  · subst h
    simp [mixedAt]
  · simp [mixedAt, Game.deviate_of_ne _ h]

/-- Joint action distribution with one player's action fixed and opponents randomized. -/
noncomputable def pureDeviationJoint (π : PolicyProfile (S := S) (A := A))
    (i : I) (s : S) (a : A s i) : {p : ((j : I) → A s j) → ℝ // p ∈ simplex ((j : I) → A s j)} := by
  classical
  refine ⟨Game.productDistribution (Game.deviate (mixedAt π s) i (Pi.single a 1)),
    Game.productDistribution_mem (fun j ↦ ?_)⟩
  by_cases h : j = i
  · subst h
    simpa using Game.single_mem_simplex a
  · simpa only [Game.deviate_of_ne _ h, mixedAt] using (π j s).2

/-- Freezing the opponents' policies gives a finite MDP on the deviator's action space. -/
noncomputable def bestResponseMDP (π : PolicyProfile (S := S) (A := A)) (i : I) :
    FiniteMDP S (fun s ↦ A s i) where
  transition s a := FiniteProbability.mix (pureDeviationJoint π i s a).1 (G.transition s)
  transition_mem s a :=
    FiniteProbability.mix_mem_simplex (pureDeviationJoint π i s a).2 (G.transition_mem s)
  cost s a := FiniteProbability.expectation (pureDeviationJoint π i s a).1 (G.cost i s)
  discount := G.discount i
  discount_lt_one := G.discount_lt_one i

theorem actionValue_bestResponseMDP (π : PolicyProfile (S := S) (A := A)) (i : I)
    (v : S → ℝ) (s : S) (a : A s i) :
    (G.bestResponseMDP π i).actionValue v s a =
      FiniteProbability.expectation (pureDeviationJoint π i s a).1
        ((G.playerMDP i).actionValue v s) := by
  change FiniteProbability.expectation _ (G.cost i s) + G.discount i *
    FiniteProbability.expectation (FiniteProbability.mix _ (G.transition s)) v = _
  rw [FiniteProbability.expectation_mix]
  rw [← FiniteProbability.expectation_mul, ← FiniteProbability.expectation_add]
  rfl

/-- The induced MDP evaluates exactly the unilateral deviation in the Markov game. -/
theorem policyOperator_bestResponseMDP (π : PolicyProfile (S := S) (A := A)) (i : I)
    (σ : StationaryPolicy S (fun s ↦ A s i)) (v : S → ℝ) :
    (G.bestResponseMDP π i).policyOperator σ v =
      (G.playerMDP i).policyOperator (jointPolicy (Game.deviate π i σ)) v := by
  classical
  funext s
  change FiniteProbability.expectation (σ s).1
      (fun a ↦ (G.bestResponseMDP π i).actionValue v s a) = _
  simp_rw [G.actionValue_bestResponseMDP]
  change (∑ a, (σ s).1 a * Game.expectedLoss
      (fun _ ↦ (G.playerMDP i).actionValue v s) i
      (Game.deviate (mixedAt π s) i (Pi.single a 1))) =
    Game.expectedLoss (fun _ ↦ (G.playerMDP i).actionValue v s) i
      (mixedAt (Game.deviate π i σ) s)
  rw [mixedAt_deviate]
  exact (Game.expectedLoss_deviate _ i i _ _).symm

/-- Bellman fixed-point uniqueness identifies the two policy-value constructions. -/
theorem playerValue_deviate (π : PolicyProfile (S := S) (A := A)) (i : I)
    (σ : StationaryPolicy S (fun s ↦ A s i)) :
    G.playerValue (Game.deviate π i σ) i = (G.bestResponseMDP π i).policyValue σ := by
  apply (G.bestResponseMDP π i).policyValue_unique σ
  rw [G.policyOperator_bestResponseMDP]
  exact (G.playerMDP i).policyValue_fixed _

variable [∀ s i, Nonempty (A s i)]

/-- Each player has an optimal stationary response to any fixed opponents' policies. -/
theorem exists_stationary_best_response (π : PolicyProfile (S := S) (A := A)) (i : I) :
    ∃ σ : StationaryPolicy S (fun s ↦ A s i), ∀ τ : StationaryPolicy S (fun s ↦ A s i),
      G.playerValue (Game.deviate π i σ) i ≤ G.playerValue (Game.deviate π i τ) i := by
  refine ⟨(G.bestResponseMDP π i).optimalPolicy, fun τ ↦ ?_⟩
  rw [G.playerValue_deviate, G.playerValue_deviate,
    (G.bestResponseMDP π i).policyValue_optimalPolicy]
  exact (G.bestResponseMDP π i).optimalValue_le_policyValue τ

/-- Stationary Markov perfection is equivalent to the coupled Bellman best-response
equations, with independently randomized opponents and costs minimized at every state. -/
@[main_result, folklore]
theorem isMarkovPerfect_iff_bellman_best_response (π : PolicyProfile (S := S) (A := A)) :
    G.IsMarkovPerfect π ↔ ∀ i, G.playerValue π i = (G.bestResponseMDP π i).optimalValue := by
  constructor
  · intro h i
    apply le_antisymm
    · have h' := h i (G.bestResponseMDP π i).optimalPolicy
      rw [G.playerValue_deviate, (G.bestResponseMDP π i).policyValue_optimalPolicy] at h'
      exact h'
    · have h' := (G.bestResponseMDP π i).optimalValue_le_policyValue (π i)
      rw [← G.playerValue_deviate, Game.deviate_self] at h'
      exact h'
  · intro h i σ
    rw [h i, G.playerValue_deviate]
    exact (G.bestResponseMDP π i).optimalValue_le_policyValue σ

end FiniteStateMarkovGame

end OptimizationDynamics
