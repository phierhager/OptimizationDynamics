/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.Basic
public import OptimizationDynamics.DecisionProcess.Finite.PolicyGradient
import OptimizationDynamics.DecisionProcess.Finite.PolicyGradientDomination
import OptimizationDynamics.Meta.Provenance

/-!
# Individual policy gradients in finite Markov games

Freezing opponents gives the existing best-response MDP. Its transition and discounted state
occupancy agree exactly with the corresponding unilateral deviation in the common joint
process. The finite policy-gradient theorem therefore differentiates each player's actual
expected cost, with opponents held fixed, and expresses the derivative through common joint
state occupancy and action values averaged over opponents.

Under positive discounted state coverage, statewise stationary Markov perfection is equivalent
to constrained first-order stationarity of every player's policy gradient. This is an
optimality characterization. `Game.Stochastic.Existence` proves equilibrium existence separately;
convergence of simultaneous policy-gradient learning requires further results.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMarkovGame

variable {I S : Type*} {A : I → Type*} [Fintype S] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (A i)] (G : FiniteMarkovGame I S A)

/-- The induced best-response transition is exactly the joint transition after a unilateral
stationary deviation, before discounting or introducing costs. -/
theorem policyTransition_bestResponseMDP (π : PolicyProfile (S := S) (A := A)) (i : I)
    (σ : StationaryPolicy S (fun _ ↦ A i)) (s t : S) :
    (G.bestResponseMDP π i).policyTransition σ s t =
      (G.playerMDP i).policyTransition (jointPolicy (Game.deviate π i σ)) s t := by
  classical
  change (∑ a, (σ s).1 a * Game.expectedLoss
      (fun _ ↦ fun joint ↦ G.transition s joint t) i
      (Game.deviate (mixedAt π s) i (Pi.single a 1))) =
    Game.expectedLoss (fun _ ↦ fun joint ↦ G.transition s joint t) i
      (mixedAt (Game.deviate π i σ) s)
  rw [mixedAt_deviate]
  exact (Game.expectedLoss_deviate _ i i _ _).symm

/-- The induced MDP and deviating joint policy have the same discounted state occupation. -/
theorem stateOccupancy_bestResponseMDP (π : PolicyProfile (S := S) (A := A)) (i : I)
    (σ : StationaryPolicy S (fun _ ↦ A i)) (μ : S → ℝ) :
    (G.bestResponseMDP π i).stateOccupancy σ μ =
      (G.playerMDP i).stateOccupancy (jointPolicy (Game.deviate π i σ)) μ := by
  have hK : (G.bestResponseMDP π i).policyTransition σ =
      (G.playerMDP i).policyTransition (jointPolicy (Game.deviate π i σ)) :=
    funext fun s ↦ funext fun t ↦ G.policyTransition_bestResponseMDP π i σ s t
  have hn : (G.bestResponseMDP π i).toFiniteControlledProcess.nextDistribution σ =
      (G.playerMDP i).toFiniteControlledProcess.nextDistribution
        (jointPolicy (Game.deviate π i σ)) := by
    funext μ t
    change FiniteProbability.mix μ ((G.bestResponseMDP π i).policyTransition σ) t = _
    rw [hK]
    rfl
  funext s
  simp only [FiniteMDP.stateOccupancy, FiniteMDP.stateDistribution, hn]
  rfl

/-- A player's own-policy cost gradient with opponents fixed at the supplied profile. -/
noncomputable def playerPolicyGradient (π : PolicyProfile (S := S) (A := A)) (i : I)
    (μ : S → ℝ) : (S → A i → ℝ) →L[ℝ] ℝ :=
  (G.bestResponseMDP π i).policyGradient (π i) μ

/-- The individual policy gradient uses the actual joint-policy state occupancy and joint
action values averaged over independently randomized opponents. -/
@[main_result, folklore]
theorem player_policy_gradient_formula (π : PolicyProfile (S := S) (A := A)) (i : I)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) (h : S → A i → ℝ) :
    G.playerPolicyGradient π i μ h = ∑ s,
      (G.playerMDP i).stateOccupancy (jointPolicy π) μ s *
        ∑ a, h s a * FiniteProbability.expectation (pureDeviationJoint π i s a).1
          ((G.playerMDP i).actionValue (G.playerValue π i) s) := by
  have hV : (G.bestResponseMDP π i).policyValue (π i) = G.playerValue π i := by
    simpa only [Game.deviate_self] using (G.playerValue_deviate π i (π i)).symm
  have hO : (G.bestResponseMDP π i).stateOccupancy (π i) μ =
      (G.playerMDP i).stateOccupancy (jointPolicy π) μ := by
    simpa only [Game.deviate_self] using G.stateOccupancy_bestResponseMDP π i (π i) μ
  change (G.bestResponseMDP π i).policyGradient (π i) μ h = _
  rw [(G.bestResponseMDP π i).policy_gradient_formula (π i) hμ, hV, hO]
  simp only [G.actionValue_bestResponseMDP]

/-- A smooth unilateral policy parameterization differentiates the player's actual expected
cost, with no derivative of a value function assumed. -/
@[main_result, folklore]
theorem player_policy_return_has_fderiv_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : PolicyProfile (S := S) (A := A)) (i : I) (σ : E → StationaryPolicy S (fun _ ↦ A i))
    (x : E) (Dσ : E →L[ℝ] (S → A i → ℝ))
    (hσ : HasFDerivAt (fun θ s ↦ (σ θ s).1) Dσ x) (hbase : σ x = π i) (μ : S → ℝ) :
    HasFDerivAt (fun θ ↦ FiniteProbability.expectation μ
      (G.playerValue (Game.deviate π i (σ θ)) i))
      ((G.playerPolicyGradient π i μ).comp Dσ) x := by
  simpa only [G.playerValue_deviate, hbase, playerPolicyGradient] using
    (G.bestResponseMDP π i).policy_return_has_fderiv_at σ x Dσ hσ μ

variable [∀ i, Nonempty (A i)]

/-- With positive discounted state coverage, stationary Markov perfection is equivalent to
first-order stationarity of each player on its policy simplex. -/
@[main_result, folklore]
theorem isMarkovPerfect_iff_player_gradient_stationary
    (π : PolicyProfile (S := S) (A := A)) {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {m : ℝ} (hm : 0 < m)
    (hcover : ∀ i s, m ≤ (G.playerMDP i).stateOccupancy (jointPolicy π) μ s) :
    G.IsMarkovPerfect π ↔ ∀ i (σ : StationaryPolicy S (fun _ ↦ A i)),
      0 ≤ G.playerPolicyGradient π i μ (fun s a ↦ (σ s).1 a - (π i s).1 a) := by
  have hV (i : I) : (G.bestResponseMDP π i).policyValue (π i) = G.playerValue π i := by
    simpa only [Game.deviate_self] using (G.playerValue_deviate π i (π i)).symm
  have hO (i : I) : (G.bestResponseMDP π i).stateOccupancy (π i) μ =
      (G.playerMDP i).stateOccupancy (jointPolicy π) μ := by
    simpa only [Game.deviate_self] using G.stateOccupancy_bestResponseMDP π i (π i) μ
  constructor
  · intro hMP i σ
    have hv := (G.isMarkovPerfect_iff_bellman_best_response π).1 hMP i
    have heq : (G.bestResponseMDP π i).policyValue (π i) = (G.bestResponseMDP π i).optimalValue :=
      (hV i).trans hv
    have hgap : (G.bestResponseMDP π i).policyImprovementGap (π i) μ = 0 := by
      rw [(G.bestResponseMDP π i).policyImprovementGap_eq (π i) hμ]
      simp only [heq, (G.bestResponseMDP π i).optimalValue_fixed, sub_self, mul_zero,
        sum_const_zero]
    exact ((G.bestResponseMDP π i).policy_gradient_stationary_iff_gap_eq_zero (π i) hμ).2 hgap σ
  · intro hgrad
    apply (G.isMarkovPerfect_iff_bellman_best_response π).2
    intro i
    have hc : ∀ s, m ≤ (G.bestResponseMDP π i).stateOccupancy (π i) μ s := by
      rw [hO i]
      exact hcover i
    have hopt := (G.bestResponseMDP π i).policy_gradient_stationary_is_optimal (π i) hμ hm hc
      (hgrad i)
    exact (hV i).symm.trans
      (((G.bestResponseMDP π i).isOptimalPolicy_iff_policyValue_eq (π i)).1 hopt)

/-- A positive lower bound on initial state probabilities suffices for the policy-gradient
characterization of stationary Markov perfection. -/
theorem isMarkovPerfect_iff_player_gradient_stationary_of_initial_coverage
    (π : PolicyProfile (S := S) (A := A)) {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {m : ℝ} (hm : 0 < m) (hcover : ∀ s, m ≤ μ s) :
    G.IsMarkovPerfect π ↔ ∀ i (σ : StationaryPolicy S (fun _ ↦ A i)),
      0 ≤ G.playerPolicyGradient π i μ (fun s a ↦ (σ s).1 a - (π i s).1 a) :=
  G.isMarkovPerfect_iff_player_gradient_stationary π hμ hm fun i s ↦
    (hcover s).trans ((G.playerMDP i).initial_le_stateOccupancy (jointPolicy π) hμ s)

end OptimizationDynamics.FiniteMarkovGame
