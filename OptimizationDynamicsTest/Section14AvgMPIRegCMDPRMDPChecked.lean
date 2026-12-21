/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.DecisionProcess.General.AverageRewardMDP
import OptimizationDynamics.DecisionProcess.General.ModifiedPolicyIteration
import OptimizationDynamics.DecisionProcess.General.EntropyRegularizedMDP
import OptimizationDynamics.DecisionProcess.General.ConstrainedMDP
import OptimizationDynamics.DecisionProcess.General.RobustMDP

/-!
# Verification tests for Section 14 (`14.11, 14.23, 14.31, 14.32, 14.33`)

Concrete non-vacuous witnesses on finite state/action spaces and `#print axioms` verification for
all 23 `@[main_result]` theorems covering average-reward MDPs, modified policy iteration,
KL- and entropy-regularized MDPs, constrained MDPs, and distributionally robust MDPs.
-/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace OptimizationDynamicsTest.Section14AvgMPIRegCMDPRMDP

/-- Simple 1-state, 2-action `GeneralMDP` with costs `c(false) = 0`, `c(true) = 1`, `γ = 1/2`. -/
noncomputable def oneStateMDP : GeneralMDP Unit Bool :=
  GeneralMDP.ofCompactAction
    (P := { transition := Kernel.deterministic (fun _ ↦ ()) measurable_const
            isMarkov_transition := inferInstance })
    (cost := fun _ a ↦ if a then 1 else 0)
    (hm := (measurable_of_countable (fun a : Bool ↦ if a then (1 : ℝ) else 0)).comp measurable_snd)
    (hb := ⟨1, fun _ a ↦ by cases a <;> norm_num⟩)
    (discount := (1 / 2 : ℝ≥0))
    (hγ := by norm_num)

/-- Witness 1 (`14.11`): `oneStateMDP.toAverageRewardMDP` satisfies uniform Doeblin minorization
with `α = 1`, yielding an ACOE solution `(g, h)` with optimal gain `g = 0`. -/
theorem test_avg_reward_minorization_witness :
    ∃ (g : ℝ) (h : BoundedMeasurable Unit),
      oneStateMDP.toAverageRewardMDP.IsACOESolution g h := by
  have hmin : oneStateMDP.toAverageRewardMDP.HasDoeblinMinorization 1 (Measure.dirac ()) := by
    refine ⟨one_pos, le_rfl, inferInstance, fun s a ↦ ?_⟩
    simp [GeneralMDP.toAverageRewardMDP, oneStateMDP, GeneralMDP.ofCompactAction,
      Kernel.deterministic_apply]
  have hcost : ∀ s, Continuous (oneStateMDP.toAverageRewardMDP.cost s) :=
    fun _ ↦ continuous_of_discreteTopology
  have hker : oneStateMDP.toAverageRewardMDP.SetwiseContinuousInAction :=
    fun _ _ ↦ continuous_of_discreteTopology
  obtain ⟨g, h, hsol, _⟩ :=
    oneStateMDP.toAverageRewardMDP.exists_acoe_solution_of_minorization hcost hker hmin
  exact ⟨g, h, hsol⟩

/-- Witness 2 (`14.23`): `oneStateMDP` MPI with `ms k = 2` converges geometrically at rate
`(1/2)^k` from `mpiDefaultInit`. -/
theorem test_mpi_geometric_witness (k : ℕ) :
    ‖oneStateMDP.mpiSeq (fun _ ↦ continuous_of_discreteTopology)
        (fun _ _ ↦ continuous_of_discreteTopology) (fun _ ↦ 2) oneStateMDP.mpiDefaultInit k -
      oneStateMDP.optimalValueBM (fun _ ↦ continuous_of_discreteTopology)
        (fun _ _ ↦ continuous_of_discreteTopology)‖ ≤
      (1 / 2 : ℝ) ^ k * ‖oneStateMDP.mpiDefaultInit -
        oneStateMDP.optimalValueBM (fun _ ↦ continuous_of_discreteTopology)
          (fun _ _ ↦ continuous_of_discreteTopology)‖ := by
  have h := oneStateMDP.mpi_geometric_convergence
    (fun _ ↦ continuous_of_discreteTopology) (fun _ _ ↦ continuous_of_discreteTopology)
    (ms := fun _ ↦ 2) (by intro _; norm_num)
    (oneStateMDP.bellmanOperatorBM_mpiDefaultInit_le
      (fun _ ↦ continuous_of_discreteTopology) (fun _ _ ↦ continuous_of_discreteTopology))
  exact h.1 k

/-- Witness 3 (`14.32`): randomized policy `(1/2, 1/2)` strictly beats every deterministic policy
on the 1-state, 2-action constrained problem. -/
theorem test_cmdp_randomization_witness :
    let c : Bool → ℝ := fun a ↦ if a then 1 else 0
    let d : Bool → ℝ := fun a ↦ if a then 0 else 1
    (1 / 2 : ℝ) * d false + (1 / 2 : ℝ) * d true ≤ 1 / 2 ∧
      ∀ a : Bool, d a ≤ 1 / 2 → (1 / 2 : ℝ) * c false + (1 / 2 : ℝ) * c true < c a :=
  ConstrainedMDP.cmdp_randomization_strictly_better_witness

/-- Witness 4 (`14.33`): zero-ambiguity robust value equals the nominal value on `oneStateMDP`. -/
theorem test_robust_zero_ambiguity_witness :
    let hcost : ∀ s, Continuous (oneStateMDP.cost s) := fun _ ↦ continuous_of_discreteTopology
    let hker : oneStateMDP.SetwiseContinuousInAction := fun _ _ ↦ continuous_of_discreteTopology
    let hamb : GeneralMDP.IsCaratheodoryAmbiguity oneStateMDP.singletonAmbiguity :=
      ⟨fun v a ↦ by
        have heq : (fun s ↦ GeneralMDP.worstCaseExp oneStateMDP.singletonAmbiguity v s a) =
            fun s ↦ ∫ s', v s' ∂oneStateMDP.transition (s, a) := by
          ext s; simp [GeneralMDP.worstCaseExp, GeneralMDP.singletonAmbiguity]
        rw [heq]; exact measurable_of_countable _,
       fun _ _ ↦ continuous_of_discreteTopology⟩
    oneStateMDP.robustOptimalValueBM oneStateMDP.singletonAmbiguity hamb hcost =
      oneStateMDP.optimalValueBM hcost hker :=
  (oneStateMDP.robust_zero_ambiguity_eq
    (fun _ ↦ continuous_of_discreteTopology) (fun _ _ ↦ continuous_of_discreteTopology)).2

/-! ### Axiom checks for all 23 `@[main_result]` theorems -/

#print axioms OptimizationDynamics.AverageRewardMDP.average_reward_verification_le
#print axioms OptimizationDynamics.AverageRewardMDP.average_reward_stationary_optimal
#print axioms OptimizationDynamics.AverageRewardMDP.span_contraction_of_minorization
#print axioms OptimizationDynamics.AverageRewardMDP.vanishing_discount_gain_convergence
#print axioms OptimizationDynamics.AverageRewardMDP.exists_acoe_solution_of_minorization
#print axioms OptimizationDynamics.GeneralMDP.mpi_monotone_and_sandwiched
#print axioms OptimizationDynamics.GeneralMDP.mpi_geometric_convergence
#print axioms OptimizationDynamics.GeneralMDP.mpi_one_step_error_and_residual_le
#print axioms OptimizationDynamics.GeneralMDP.mpi_recovers_vi_and_pi
#print axioms OptimizationDynamics.GeneralMDP.gibbs_variational_identity
#print axioms OptimizationDynamics.GeneralMDP.kl_soft_bellman_contracting
#print axioms OptimizationDynamics.GeneralMDP.kl_soft_policy_optimality
#print axioms OptimizationDynamics.GeneralMDP.kl_soft_policy_iteration_linear_rate
#print axioms OptimizationDynamics.GeneralMDP.entropy_reg_vanishing_temperature_convergence
#print axioms OptimizationDynamics.ConstrainedMDP.cmdp_weak_duality
#print axioms OptimizationDynamics.ConstrainedMDP.cmdp_strong_duality_slater
#print axioms OptimizationDynamics.ConstrainedMDP.cmdp_complementary_slackness
#print axioms OptimizationDynamics.ConstrainedMDP.cmdp_randomization_strictly_better_witness
#print axioms OptimizationDynamics.GeneralMDP.robust_bellman_contracting
#print axioms OptimizationDynamics.GeneralMDP.robust_policy_optimality
#print axioms OptimizationDynamics.GeneralMDP.robust_zero_ambiguity_eq
#print axioms OptimizationDynamics.GeneralMDP.huber_contamination_robust_bellman_eq
#print axioms OptimizationDynamics.GeneralMDP.tv_ball_robust_expectation_dual

end OptimizationDynamicsTest.Section14AvgMPIRegCMDPRMDP
