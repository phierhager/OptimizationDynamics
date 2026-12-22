/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.ActionValue
public import OptimizationDynamics.DecisionProcess.General.ValueIteration
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
public import OptimizationDynamicsTest.DecisionProcess.GeneralMDPTest

/-!
# Regression tests for general MDP action values, value iteration, and policy iteration

Covers Section 14 entries `14.13`, `14.21`, and `14.22` on the uncountable state space `ℝ` with
discontinuous state-dependent admissible actions (`jumpMDP`), on the Feller/Maitra model
(`fellerMDP`), and on a finite two-state `GeneralMDP` (for finite-step Howard policy iteration
termination), together with `#print axioms` checks on all headline `@[main_result]` theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.GeneralMDPAlgosTest

open OptimizationDynamics.GeneralMDPTest

/-- Exact optimal Q-function for `jumpMDP`: `Q*(s, a) = (4/3) * a.1`. -/
noncomputable def exactQ : BoundedCaratheodory ℝ Act where
  toFun _ a := (4 / 3 : ℝ) * a.1
  measurable_left _ := measurable_const
  continuous_right _ := continuous_const.mul continuous_subtype_val
  exists_bound := ⟨4 / 3, fun _ a ↦ by
    have ha0 : 0 ≤ a.1 := a.2.1
    rw [abs_of_nonneg (by positivity)]
    linarith [a.2.2]⟩

lemma hcost_jumpMDP : ∀ s, Continuous (jumpMDP.cost s) :=
  fun _ ↦ continuous_subtype_val

theorem optimalQBM_jumpMDP_eq :
    jumpMDP.optimalQBM hcost_jumpMDP setwiseContinuous_jumpMDP = exactQ := by
  rw [jumpMDP.optimalQBM_eq_actionValue hcost_jumpMDP setwiseContinuous_jumpMDP,
    optimalValueBM_jumpMDP_eq]
  ext s a
  change a.1 + (1 / 2 : ℝ) * ∫ s', exactValue s' ∂mixKernel (s, a) = (4 / 3 : ℝ) * a.1
  rw [mixKernel_integral exactValue (s, a)]
  have hneg : exactValue (-1) = 0 := by
    change (if (-1 : ℝ) < 0 then (0 : ℝ) else 2 / 3) = 0; norm_num
  have hpos : exactValue 1 = 2 / 3 := by
    change (if (1 : ℝ) < 0 then (0 : ℝ) else 2 / 3) = 2 / 3; norm_num
  rw [hneg, hpos]
  ring

theorem qStateValueBM_optimalQBM_jumpMDP :
    jumpMDP.qStateValueBM
      (jumpMDP.optimalQBM hcost_jumpMDP setwiseContinuous_jumpMDP) =
      exactValue := by
  rw [jumpMDP.qStateValueBM_optimalQBM hcost_jumpMDP setwiseContinuous_jumpMDP,
    optimalValueBM_jumpMDP_eq]

theorem valueIterationBM_jumpMDP_converges (v₀ : BoundedMeasurable ℝ) :
    Tendsto (fun k ↦ (jumpMDP.bellmanOperatorBM hcost_jumpMDP
      setwiseContinuous_jumpMDP)^[k] v₀) atTop (𝓝 exactValue) := by
  rw [← optimalValueBM_jumpMDP_eq]
  exact jumpMDP.valueIterationBM_last_iterate_convergence _ _ v₀

theorem qIterationBM_jumpMDP_converges (Q₀ : BoundedCaratheodory ℝ Act) :
    Tendsto (fun k ↦ (jumpMDP.qOperatorBM hcost_jumpMDP
      setwiseContinuous_jumpMDP)^[k] Q₀) atTop (𝓝 exactQ) := by
  rw [← optimalQBM_jumpMDP_eq]
  exact jumpMDP.qIterationBM_last_iterate_convergence _ _ Q₀

theorem valueIterationCB_fellerMDP_converges (v₀ : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ (fellerMDP.bellmanOperatorCB
      (continuous_subtype_val.comp continuous_snd)
      weaklyContinuous_fellerMDP
      upperHemicontinuous_fellerMDP
      lowerHemicontinuous_fellerMDP)^[k] v₀) atTop (𝓝 0) := by
  rw [← optimalValueCB_fellerMDP_eq_zero]
  exact fellerMDP.valueIterationCB_last_iterate_convergence _ _ _ _ v₀

/-- Initial admissible policy for `jumpMDP`: choose the maximal admissible action (`1/2` or `1`). -/
noncomputable def initJumpPolicyFun (s : ℝ) : Act :=
  if s < 0 then ⟨1 / 2, by norm_num, by norm_num⟩ else ⟨1, by norm_num, by norm_num⟩

lemma measurable_initJumpPolicyFun : Measurable initJumpPolicyFun :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

noncomputable def initJumpPolicy : jumpMDP.AdmissiblePolicyKernel where
  kernel := Kernel.deterministic initJumpPolicyFun measurable_initJumpPolicyFun
  isMarkov := inferInstance
  admissible s := by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (jumpMDP.isCompact_admissible s).isClosed.measurableSet]
    have hmem : initJumpPolicyFun s ∈ jumpAdmissible s := by
      dsimp only [initJumpPolicyFun, jumpAdmissible]
      split_ifs <;> norm_num
    exact Set.indicator_of_mem hmem 1

theorem policyIterationBM_jumpMDP_converges :
    Tendsto (fun k ↦ jumpMDP.policyValueBM
      (jumpMDP.policyIterationBM hcost_jumpMDP
        setwiseContinuous_jumpMDP initJumpPolicy k).kernel) atTop (𝓝 exactValue) := by
  rw [← optimalValueBM_jumpMDP_eq]
  exact jumpMDP.policyIterationBM_last_iterate_convergence _ _ initJumpPolicy

/-- Finite two-state, two-action `GeneralMDP` witnessing exact finite-step Howard termination. -/
noncomputable def finiteBoolMDP : GeneralMDP Bool Bool :=
  GeneralMDP.ofCompactAction
    { transition := Kernel.deterministic (fun p : Bool × Bool ↦ p.2) measurable_snd
      isMarkov_transition := inferInstance }
    (fun s a ↦ if s == a then 0 else 1)
    (measurable_of_countable _)
    ⟨1, fun s a ↦ by split_ifs <;> norm_num⟩
    (1 / 2)
    (by norm_num)

lemma setwiseContinuous_finiteBoolMDP : finiteBoolMDP.SetwiseContinuousInAction :=
  fun _ _ ↦ continuous_of_discreteTopology

noncomputable def initBoolPolicy : finiteBoolMDP.AdmissiblePolicyKernel where
  kernel := Kernel.deterministic (fun s : Bool ↦ !s) (measurable_of_countable _)
  isMarkov := inferInstance
  admissible s := by
    have huniv : finiteBoolMDP.admissible s = Set.univ := rfl
    rw [huniv, measure_univ]

theorem policyIterationBM_finiteBoolMDP_terminates :
    ∃ N : ℕ, ∀ k ≥ N,
      finiteBoolMDP.policyValueBM
        (finiteBoolMDP.policyIterationBM (fun _ ↦ continuous_of_discreteTopology)
          setwiseContinuous_finiteBoolMDP initBoolPolicy k).kernel =
        finiteBoolMDP.optimalValueBM (fun _ ↦ continuous_of_discreteTopology)
          setwiseContinuous_finiteBoolMDP :=
  finiteBoolMDP.policyIterationBM_finite_optimality _ _ initBoolPolicy

#print axioms OptimizationDynamics.GeneralMDP.qOperatorBM_contracting
#print axioms OptimizationDynamics.GeneralMDP.exists_qGreedyBM_suboptimality_le
#print axioms OptimizationDynamics.GeneralMDP.qOperatorCB_contracting
#print axioms OptimizationDynamics.GeneralMDP.valueIterationBM_last_iterate_convergence
#print axioms OptimizationDynamics.GeneralMDP.valueIterationBM_error_le
#print axioms OptimizationDynamics.GeneralMDP.valueIterationBM_error_le_residual
#print axioms OptimizationDynamics.GeneralMDP.exists_greedy_policy_suboptimality_le_BM
#print axioms OptimizationDynamics.GeneralMDP.qIterationBM_last_iterate_convergence
#print axioms OptimizationDynamics.GeneralMDP.qIterationBM_error_le
#print axioms OptimizationDynamics.GeneralMDP.valueIterationCB_last_iterate_convergence
#print axioms OptimizationDynamics.GeneralMDP.valueIterationCB_error_le
#print axioms OptimizationDynamics.GeneralMDP.qIterationCB_last_iterate_convergence
#print axioms OptimizationDynamics.GeneralMDP.policyIterationBM_one_step_error_le
#print axioms OptimizationDynamics.GeneralMDP.policyIterationBM_error_le
#print axioms OptimizationDynamics.GeneralMDP.policyIterationBM_last_iterate_convergence
#print axioms OptimizationDynamics.GeneralMDP.policyIterationBM_finite_optimality

end OptimizationDynamics.GeneralMDPAlgosTest
