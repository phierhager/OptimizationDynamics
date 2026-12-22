/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.ModelPredictiveControl
import OptimizationDynamics.OptimalControl.ReachabilityViability
import OptimizationDynamics.OptimalControl.RobustControl

/-! # Verification tests for MPC, reachability/viability, and robust control (13.29–13.31) -/

open Filter MeasureTheory Set OptimizationDynamics.OptimalControl
open scoped Topology

namespace OptimizationDynamicsTest.MPCReachRobustChecked

/-- Witness (`13.29`): scalar contracting linear MPC problem with terminal invariant set `{0}`. -/
private noncomputable def scalarMPC : DiscreteControlProblem ℝ ℝ where
  step x u := x / 2 + u
  stageCost x u := x ^ 2 + u ^ 2
  terminalCost x := 2 * x ^ 2
  stateSet := univ
  inputSet _ := univ
  terminalSet := {0}

example :
    HasTerminalCLF scalarMPC (fun _ ↦ 0) ∧
    (∀ N : ℕ, mpcFeasibleSet scalarMPC N ⊆ mpcFeasibleSet scalarMPC (N + 1)) := by
  have hclf : HasTerminalCLF scalarMPC (fun _ ↦ 0) := by
    refine ⟨subset_univ _, fun _ _ ↦ trivial, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [scalarMPC, mem_singleton_iff] at hx ⊢; linarith
    · simp only [scalarMPC, mem_singleton_iff] at hx; subst hx; simp [scalarMPC]
  exact ⟨hclf, fun _ ↦ (mpc_recursive_feasibility scalarMPC hclf).2.1⟩

/-- Witness (`13.30`): discrete viability kernel of `Icc (-1) 1` under zero-input identity map. -/
example :
    discreteViabKernel (fun x u : ℝ ↦ x + u) (fun _ ↦ {0}) (Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := by
  have hmax := (discrete_viability_kernel_maximal (fun x u : ℝ ↦ x + u) (fun _ ↦ {0})
    (Icc (-1 : ℝ) 1)).1
  exact Subset.antisymm hmax.1 (hmax.2.2 _ Subset.rfl fun x hx ↦ ⟨0, rfl, by simpa using hx⟩)

/-- Witness (`13.31`): scalar dissipative system `x_{k+1} = x_k / 2 + w_k`. -/
example :
    (∀ x : ℝ, BddAbove (availableSupplySet (fun x w : ℝ ↦ x / 2 + w)
      (fun x w ↦ 2 * w ^ 2 - x ^ 2 / 4) x)) := by
  have hiff := (willems_storage_function_characterization (fun x w : ℝ ↦ x / 2 + w)
    (fun x w ↦ 2 * w ^ 2 - x ^ 2 / 4)).1
  refine hiff.mp ⟨fun x ↦ x ^ 2, fun x ↦ sq_nonneg x, fun x w ↦ ?_⟩
  nlinarith [sq_nonneg (x / 2 + w), sq_nonneg (x / 2 - w)]

/-- Witness (`13.31`): contractive RPI ball `closedBall 0 2` for `A = 1/2`, `K = 0`, `w_max = 1`. -/
example :
    IsRPISet ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ +
      (ContinuousLinearMap.id ℝ ℝ).comp (0 : ℝ →L[ℝ] ℝ))
      (Metric.closedBall (0 : ℝ) 1) (Metric.closedBall (0 : ℝ) (1 / (1 - 1 / 2))) := by
  have h := (tube_robust_mpc_exponential_ball_rpi
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ →L[ℝ] ℝ)
    (Metric.closedBall (0 : ℝ) 1) (ρ := 1 / 2) (w_max := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [ContinuousLinearMap.comp_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hid : ‖(ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith)
    (fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).1
  exact h

end OptimizationDynamicsTest.MPCReachRobustChecked

#print axioms OptimizationDynamics.OptimalControl.mpc_recursive_feasibility
#print axioms OptimizationDynamics.OptimalControl.mpc_value_monotonicity_horizon
#print axioms OptimizationDynamics.OptimalControl.mpc_value_lyapunov_descent
#print axioms OptimizationDynamics.OptimalControl.mpc_asymptotic_stability_metric
#print axioms OptimizationDynamics.OptimalControl.mpc_iss_and_sampled_data_descent
#print axioms OptimizationDynamics.OptimalControl.forward_backward_reach_duality
#print axioms OptimizationDynamics.OptimalControl.discrete_viability_kernel_maximal
#print axioms OptimizationDynamics.OptimalControl.continuous_viability_kernel_maximal
#print axioms OptimizationDynamics.OptimalControl.aubin_saint_pierre_viability_kernel_closed
#print axioms OptimizationDynamics.OptimalControl.capture_basin_and_min_time_viability
#print axioms OptimizationDynamics.OptimalControl.willems_storage_function_characterization
#print axioms OptimizationDynamics.OptimalControl.l2_gain_hinf_dissipation_discrete
#print axioms OptimizationDynamics.OptimalControl.l2_gain_hinf_dissipation_continuous
#print axioms OptimizationDynamics.OptimalControl.tube_robust_mpc_invariance_and_feasibility
#print axioms OptimizationDynamics.OptimalControl.tube_robust_mpc_exponential_ball_rpi
