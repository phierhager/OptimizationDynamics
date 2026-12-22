/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Unification.CostRewardBridge
import OptimizationDynamics.Unification.ProbabilityInterfaces
import OptimizationDynamics.Unification.InformationStructures

/-!
# Verification and Axiom Checks for `27.05`, `27.06`, and `27.07`

Concrete instantiations and `#print axioms` checks for all 20 `@[main_result]` declarations in
`CostRewardBridge`, `ProbabilityInterfaces`, and `InformationStructures`.
-/

namespace OptimizationDynamicsTest.Section27UnificationChecked

open OptimizationDynamics OptimizationDynamics.Unification

/-! ## Concrete instantiations -/

/-- Uniform distribution on `Fin 2` embeds continuously and faithfully into `ProbabilityMeasure`. -/
example :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hp : p ∈ simplex (Fin 2) := ⟨fun _ ↦ by norm_num, by simp [p]⟩
    (∫ i, (i.1 : ℝ) ∂((simplexToProbabilityMeasure hp : MeasureTheory.ProbabilityMeasure (Fin 2)) :
      MeasureTheory.Measure (Fin 2))) = FiniteProbability.expectation p (fun i ↦ (i.1 : ℝ)) := by
  intro p hp
  exact integral_simplex_to_prob_measure hp (fun i ↦ (i.1 : ℝ))

/-- Normal-form utility ↔ loss Nash equivalence on a 2-player coordination game. -/
example :
    let u : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ -(x i) ^ 2
    let s : Fin 2 → Set ℝ := fun _ ↦ Set.univ
    (Game.ofUtility s u).IsNashEquilibrium (fun _ ↦ 0) ↔
      (fun _ ↦ (0 : ℝ)) ∈ Set.univ.pi s ∧
        ∀ i, ∀ y ∈ s i, u i (Game.deviate (fun _ ↦ 0) i y) ≤ u i (fun _ ↦ 0) :=
  game_nash_cost_iff_utility _ _ _

/-- Bolza cost ↔ reward sign negation on `ℝ`. -/
example :
    OptimalControl.bolzaCost (fun (_ : ℝ) (x : ℝ) (u : ℝ) ↦ -(x ^ 2 + u ^ 2))
      (fun x ↦ -x ^ 2) 0 1 (fun t ↦ t) (fun _ ↦ 1) =
    -OptimalControl.bolzaCost (fun (_ : ℝ) (x : ℝ) (u : ℝ) ↦ x ^ 2 + u ^ 2)
      (fun x ↦ x ^ 2) 0 1 (fun t ↦ t) (fun _ ↦ 1) :=
  optimal_control_bolza_negate _ _ 0 1 _ _

/-! ## Axiom checks for all 20 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.Unification.mdp_negate_involution
#print axioms OptimizationDynamics.Unification.mdp_discounted_return_negate
#print axioms OptimizationDynamics.Unification.mdp_bellman_min_eq_neg_max
#print axioms OptimizationDynamics.Unification.mdp_optimal_policy_cost_iff_reward
#print axioms OptimizationDynamics.Unification.game_nash_cost_iff_utility
#print axioms OptimizationDynamics.Unification.zero_sum_shapley_flip_eq_neg
#print axioms OptimizationDynamics.Unification.zero_sum_value_flip_eq_neg
#print axioms OptimizationDynamics.Unification.optimal_control_bolza_negate
#print axioms OptimizationDynamics.Unification.optimal_control_min_iff_max_reward

#print axioms OptimizationDynamics.Unification.integral_simplex_to_prob_measure
#print axioms OptimizationDynamics.Unification.simplex_to_prob_measure_injective
#print axioms OptimizationDynamics.Unification.simplex_to_prob_measure_continuous
#print axioms OptimizationDynamics.Unification.simplex_to_prob_measure_map_integral
#print axioms OptimizationDynamics.Unification.finite_policy_transition_integral_eq
#print axioms OptimizationDynamics.Unification.borel_prob_measure_to_markov_kernel

#print axioms OptimizationDynamics.Unification.info_structure_embed_eval
#print axioms OptimizationDynamics.Unification.full_history_info_specialization
#print axioms OptimizationDynamics.Unification.markov_info_specialization
#print axioms OptimizationDynamics.Unification.info_refinement_policy_lift
#print axioms OptimizationDynamics.Unification.pomdp_obs_policy_filtering_and_value_bound

end OptimizationDynamicsTest.Section27UnificationChecked
