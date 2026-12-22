/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.NonconvexInclusionBridge
import OptimizationDynamics.DecisionProcess.General.BellmanFixedPointBridge
import OptimizationDynamics.DecisionProcess.General.OccupancyOptimalityBridge

/-!
# Verification tests for Section 26 cross-field bridges (`26.01`, `26.10`, `26.11`)

Concrete witnesses across nonconvex/convex subdifferential inclusions (`ℝ`), measurable-state
Bellman fixed-point equivalences (`ℕ` state space, `Bool` compact action space), and infinite-state
occupancy LP / Lagrangian saddle-point duality, plus `#print axioms` on all 11 `@[main_result]`
declarations.
-/

namespace OptimizationDynamicsTest.Section26BridgesChecked

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Pointwise
open OptimizationDynamics OptimizationDynamics.Prox OptimizationDynamics.GeneralMDP
open OptimizationDynamics.VariationalAnalysis

noncomputable section

/-! ### 1. Nonconvex and convex subdifferential inclusion bridges (`26.01`) -/

example :
    IsMinOn (fun x : ℝ ↦ |x|) univ (0 : ℝ) ∧
    (0 : StrongDual ℝ ℝ) ∈ limitingSubdiff (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 0 ∧
    (0 : StrongDual ℝ ℝ) ∈ clarkeSubdiff (fun x : ℝ ↦ |x|) 0 := by
  have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simp only [smul_eq_mul]
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hbr := convex_subdifferential_all_inclusions_iff (f := fun x : ℝ ↦ |x|) (x := 0) (v := 0)
    hconv continuous_abs.continuousAt
  have hmin : IsMinOn (fun x : ℝ ↦ |x|) univ (0 : ℝ) := fun x _ ↦ by simp
  exact ⟨hmin, hbr.2.2.1.mp hmin, hbr.2.2.2.mp hmin⟩

example :
    let f : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let S : Set ℝ := Icc (-1 : ℝ) 1
    (0 : StrongDual ℝ ℝ) ∈
      weakStarLimitingSubdiff (fun y : ℝ ↦ (f y : EReal)) 1 + weakStarLimitingNormalCone S 1 ∧
    (0 : StrongDual ℝ ℝ) ∈ clarkeSubdiff f 1 + dualClarkeNormalCone S 1 := by
  intro f S
  have hlip : IsLocallyLipschitzAt f 1 := by
    refine (isLocallyLipschitzAt_iff).mpr ⟨4, ?_⟩
    refine (isLocallyLipschitzWithAt_iff).mpr ⟨by norm_num, Metric.ball 1 1,
      Metric.ball_mem_nhds 1 zero_lt_one, fun x hx y hy ↦ ?_⟩
    have hx_d : |x - 1| ≤ 1 := by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hx).le
    have hy_d : |y - 1| ≤ 1 := by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hy).le
    have hx1 : |x| ≤ 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hx_d).1], by linarith [(abs_le.mp hx_d).2]⟩
    have hy1 : |y| ≤ 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hy_d).1], by linarith [(abs_le.mp hy_d).2]⟩
    change |-(x ^ 2) - -(y ^ 2)| ≤ 4 * |x - y|
    rw [show -(x ^ 2) - -(y ^ 2) = -(x + y) * (x - y) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le x y]) (abs_nonneg _)
  have hmin : IsLocalMinOn f S 1 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      change -(1 ^ 2 : ℝ) ≤ -(y ^ 2); nlinarith [hy.1, hy.2]
  exact nonconvex_constrained_inclusion_hilbert isClosed_Icc (by norm_num [S]) hlip hmin

/-! ### 2. General measurable-state MDP witness (`26.10`, `26.11`) -/

private def natBoolMDP : GeneralMDP ℕ Bool :=
  GeneralMDP.ofCompactAction
    { transition := Kernel.deterministic (fun p : ℕ × Bool ↦ if p.2 then p.1 else p.1 + 1)
        (measurable_of_countable (fun p : ℕ × Bool ↦ if p.2 then p.1 else p.1 + 1))
      isMarkov_transition := inferInstance }
    (fun _ a ↦ if a then 1 else 0)
    (measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const)
    ⟨1, fun _ a ↦ by cases a <;> norm_num⟩
    ⟨1 / 2, by norm_num⟩
    (by change (1 / 2 : ℝ) < 1; norm_num)

example :
    natBoolMDP.optimalValueBM
      (fun _ ↦ continuous_of_discreteTopology)
      (fun _ _ ↦ continuous_of_discreteTopology) =
    (natBoolMDP.bellmanOperatorBM
      (fun _ ↦ continuous_of_discreteTopology)
      (fun _ _ ↦ continuous_of_discreteTopology))
      (natBoolMDP.optimalValueBM
        (fun _ ↦ continuous_of_discreteTopology)
        (fun _ _ ↦ continuous_of_discreteTopology)) := by
  have hbr := bellman_optimality_fixed_point_bridge natBoolMDP
    (fun _ ↦ continuous_of_discreteTopology)
    (fun _ _ ↦ continuous_of_discreteTopology)
    (natBoolMDP.optimalValueBM (fun _ ↦ continuous_of_discreteTopology)
      (fun _ _ ↦ continuous_of_discreteTopology)) 0 0
  exact (hbr.1.1.mp rfl).symm

example :
    let vstar := natBoolMDP.optimalValueBM (fun _ ↦ continuous_of_discreteTopology)
      (fun _ _ ↦ continuous_of_discreteTopology)
    let opt := ∫ s, vstar s ∂(Measure.dirac (0 : ℕ))
    sInf {r | ∃ ν, natBoolMDP.IsDiscountedFlow (Measure.dirac (0 : ℕ)) ν ∧
      r = (1 - (natBoolMDP.discount : ℝ))⁻¹ * ∫ p, natBoolMDP.cost p.1 p.2 ∂ν} = opt ∧
    sSup {r | ∃ v : BoundedMeasurable ℕ, natBoolMDP.IsBellmanSubsolutionBM v ∧
      r = ∫ s, v s ∂(Measure.dirac (0 : ℕ))} = opt := by
  have hbr := mdp_value_eq_occupancy_lp_inf_eq_dual_sup natBoolMDP
    (fun _ ↦ continuous_of_discreteTopology)
    (fun _ _ ↦ continuous_of_discreteTopology) (Measure.dirac (0 : ℕ))
  exact ⟨hbr.1.1, hbr.2.1.1⟩

end

#print axioms OptimizationDynamics.Prox.nonconvex_constrained_fermat_inclusions
#print axioms OptimizationDynamics.Prox.nonconvex_constrained_inclusion_hilbert
#print axioms OptimizationDynamics.Prox.nonconvex_clarke_kkt_inclusion_bridge
#print axioms OptimizationDynamics.Prox.convex_subdifferential_all_inclusions_iff
#print axioms OptimizationDynamics.GeneralMDP.policy_eval_banach_fixed_point_bridge
#print axioms OptimizationDynamics.GeneralMDP.bellman_optimality_fixed_point_bridge
#print axioms OptimizationDynamics.GeneralMDP.bellman_feller_fixed_point_bridge
#print axioms OptimizationDynamics.GeneralMDP.bellman_weighted_fixed_point_bridge
#print axioms OptimizationDynamics.GeneralMDP.mdp_value_eq_occupancy_lp_inf_eq_dual_sup
#print axioms OptimizationDynamics.GeneralMDP.occupancy_measure_optimal_iff_policy_optimal
#print axioms OptimizationDynamics.GeneralMDP.occupancy_lagrangian_saddle_point_iff_optimal

end OptimizationDynamicsTest.Section26BridgesChecked
