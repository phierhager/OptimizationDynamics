/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.GeneralSystem
import OptimizationDynamics.OptimalControl.ObservationModel
import OptimizationDynamics.OptimalControl.AdmissibleTrajectories
import Mathlib.Tactic.NormNum

/-! # Tests for general controlled systems, observation models, and admissible trajectories

Concrete non-vacuous checks for `13.01` (`GeneralSystem`), `13.02` (`ObservationModel`), and
`13.03` (`AdmissibleTrajectories`), including:

1. Discrete-time `ofDiscrete` matching `FiniteHorizonControl` + reachability semigroup equality
   (`reachable_set_eq_comp`).
2. Separated `(X, U, Y)` observation model (`ObservedControlSystem`), failure of observability
   for constant sensors, exact output-feedback factorization iff, and Blackwell value monotonicity.
3. Uniform piecewise-constant step approximation of `u(t) = t` on `[0, 1]`, Dirac embedding into
   relaxed controls, and nonconvex two-point mixture convexity on `Icc (0 : ℝ) 1`.
4. `#print axioms` audit on every `@[main_result]` declaration.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace OptimizationDynamicsTest.ControlFoundationsChecked

open OptimizationDynamics OptimizationDynamics.OptimalControl

/-! ### 1. General controlled dynamical systems (`13.01`) -/

private def addSystem : ControlledDynamicalSystem ℕ ℤ ℤ :=
  ControlledDynamicalSystem.ofDiscrete (fun _ x u ↦ x + u) (fun _ ↦ {(-1 : ℤ), 1})

example : addSystem.reachableSet 0 2 {0} =
    addSystem.reachableSet 1 2 (addSystem.reachableSet 0 1 {0}) :=
  addSystem.reachable_set_eq_comp (by decide) (by decide) {0}

example : addSystem.phi 2 0 0 (pasteControl 1 (fun _ ↦ (1 : ℤ)) (fun _ ↦ (-1 : ℤ))) = 0 := by
  rw [addSystem.phi_paste_eq (by decide) (by decide) 0
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]
  decide

/-! ### 2. Separate state, action, and observation spaces (`13.02`) -/

private def parityObs : ℤ → Bool := fun x ↦ x % 2 == 0

example : ¬ ∃ γ : Bool → ℤ, ∀ x : ℤ, γ (parityObs x) = x := by
  intro hex
  have hfib := (exists_output_feedback_eq_state_feedback_iff parityObs id).mp hex
  have h := hfib 0 2 (by decide)
  norm_num at h

example : ∃ γ : Bool → ℤ, ∀ x : ℤ, γ (parityObs x) = if x % 2 = 0 then 1 else -1 :=
  (exists_output_feedback_eq_state_feedback_iff parityObs
    (fun x ↦ if x % 2 = 0 then 1 else -1)).mpr fun x₁ x₂ h ↦ by
      have : (x₁ % 2 == 0) = (x₂ % 2 == 0) := h
      by_cases h1 : x₁ % 2 = 0
      · have h2 : x₂ % 2 = 0 := by simpa [h1] using this.symm
        simp [h1, h2]
      · have h2 : x₂ % 2 ≠ 0 := by intro h2; simp [h1, h2] at this
        simp [h1, h2]

example : sInf ((fun γ : ℤ → ℤ ↦ (γ 0 : ℝ) ^ 2) '' Set.univ) ≤
    sInf ((fun γ : Bool → ℤ ↦ ((γ ∘ parityObs) 0 : ℝ) ^ 2) '' Set.univ) :=
  inf_cost_le_of_obs_refines (U := ℤ) (h₁ := id) (h₂ := parityObs)
    ⟨parityObs, fun _ ↦ rfl⟩ (fun κ : ℤ → ℤ ↦ (κ 0 : ℝ) ^ 2)
    ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨fun _ ↦ 0⟩

example : ¬ (ObservedControlSystem.mapObs
    (ObservedControlSystem.ofFullState addSystem) (fun _ : ℤ ↦ ())).IsObservableOn 0 1 := by
  intro hobs
  have h := hobs 0 1 (fun _ _ _ _ _ ↦ rfl)
  norm_num at h

/-! ### 3. Admissible control trajectories (`13.03`) -/

example : ∃ N : ℕ, 0 < N ∧
    ∀ t ∈ Icc (0 : ℝ) 1, dist (uniformStepControl 0 1 N id t) t < 1 / 10 :=
  exists_uniform_step_control_dist_lt zero_le_one continuous_id.continuousOn (by norm_num)

example :
    let p₀ : Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let p₁ : Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    let U_ad : ℝ → Set (Icc (0 : ℝ) 1) := fun _ ↦ {p₀, p₁}
    let ν₁ : ℝ → ProbabilityMeasure (Icc (0 : ℝ) 1) := fun _ ↦ ⟨Measure.dirac p₀, inferInstance⟩
    let ν₂ : ℝ → ProbabilityMeasure (Icc (0 : ℝ) 1) := fun _ ↦ ⟨Measure.dirac p₁, inferInstance⟩
    IsRelaxedAdmissible U_ad 0 1 (fun t ↦ convexCombProb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (ν₁ t) (ν₂ t)) := by
  intro p₀ p₁ U_ad ν₁ ν₂
  have hm : MeasurableSet ({p₀, p₁} : Set (Icc (0 : ℝ) 1)) :=
    (measurableSet_singleton p₀).union (measurableSet_singleton p₁)
  have h1 : IsRelaxedAdmissible U_ad 0 1 ν₁ :=
    (ordinary_embeds_in_relaxed (E := ℝ) (u := fun _ ↦ p₀)
      (Eventually.of_forall fun _ ↦ hm)
      ⟨measurable_const, Eventually.of_forall fun _ ↦ by simp⟩).1
  have h2 : IsRelaxedAdmissible U_ad 0 1 ν₂ :=
    (ordinary_embeds_in_relaxed (E := ℝ) (u := fun _ ↦ p₁)
      (Eventually.of_forall fun _ ↦ hm)
      ⟨measurable_const, Eventually.of_forall fun _ ↦ by simp⟩).1
  exact is_relaxed_admissible_convex_comb h1 h2 (by norm_num) (by norm_num)

/-! ### 4. Axiom audit for all `@[main_result]` declarations -/

#print axioms OptimizationDynamics.OptimalControl.ControlledDynamicalSystem.phi_paste_eq
#print axioms OptimizationDynamics.OptimalControl.ControlledDynamicalSystem.reachable_set_eq_comp
#print axioms
  OptimizationDynamics.OptimalControl.ControlledDynamicalSystem.reachable_set_is_compact
#print axioms OptimizationDynamics.OptimalControl.of_discrete_step_eq_finite_horizon
#print axioms OptimizationDynamics.OptimalControl.of_caratheodory_phi_eq_state
#print axioms OptimizationDynamics.OptimalControl.of_controlled_markov_phi_stationary
#print axioms
  OptimizationDynamics.OptimalControl.ObservedControlSystem.is_observable_on_iff_injective
#print axioms OptimizationDynamics.OptimalControl.exists_output_feedback_eq_state_feedback_iff
#print axioms OptimizationDynamics.OptimalControl.inf_cost_le_of_obs_refines
#print axioms OptimizationDynamics.OptimalControl.obs_policy_lift_of_garbling
#print axioms OptimizationDynamics.OptimalControl.pomdp_belief_sufficient_statistic
#print axioms OptimizationDynamics.OptimalControl.exists_uniform_step_control_dist_lt
#print axioms OptimizationDynamics.OptimalControl.exists_piecewise_const_trajectory_approx
#print axioms OptimizationDynamics.OptimalControl.ordinary_embeds_in_relaxed
#print axioms OptimizationDynamics.OptimalControl.is_relaxed_admissible_convex_comb
#print axioms OptimizationDynamics.OptimalControl.exists_unique_relaxed_state_banach
#print axioms OptimizationDynamics.OptimalControl.admissible_pair_state_eq_state
#print axioms OptimizationDynamics.OptimalControl.admissible_pair_concat

end OptimizationDynamicsTest.ControlFoundationsChecked
