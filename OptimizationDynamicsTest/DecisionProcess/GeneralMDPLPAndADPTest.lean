/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.LinearProgramming
public import OptimizationDynamics.DecisionProcess.General.ApproxDP
public import OptimizationDynamicsTest.DecisionProcess.GeneralMDPOccupancyTest

/-!
# Regression tests for general MDP linear programming, duality, and ADP

Covers Section 14 entries `14.27`, `14.28`, `14.29`, and `14.30` on `jumpMDP` (uncountable state
space `ℝ`, discontinuous state-dependent admissible sets) and a two-state invariant Markov chain
on `Bool` (for the Tsitsiklis–Van Roy `L²(μ)` projected Bellman error bound), together with
`#print axioms` checks on all new `@[main_result]` theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDPLPAndADPTest

open OptimizationDynamics.GeneralMDPTest OptimizationDynamics.GeneralMDPOccupancyTest

lemma hcost_jump : ∀ s, Continuous (jumpMDP.cost s) := fun _ ↦ continuous_subtype_val

/-- Primal LP attainment on `jumpMDP` achieves the exact optimal value `2/3` from `dirac 1`. -/
theorem jumpMDP_lp_exact :
    ∃ ν : Measure (ℝ × Act),
      jumpMDP.IsDiscountedFlow (Measure.dirac 1) ν ∧
      (1 - (jumpMDP.discount : ℝ))⁻¹ * ∫ p, jumpMDP.cost p.1 p.2 ∂ν = 2 / 3 ∧
      ∀ ν', jumpMDP.IsDiscountedFlow (Measure.dirac 1) ν' →
        2 / 3 ≤ (1 - (jumpMDP.discount : ℝ))⁻¹ * ∫ p, jumpMDP.cost p.1 p.2 ∂ν' := by
  obtain ⟨ν, hν, hval, hopt⟩ :=
    jumpMDP.occupancy_linear_program_general hcost_jump setwiseContinuous_jumpMDP (Measure.dirac 1)
  have hv_int : ∫ s, jumpMDP.optimalValueBM hcost_jump setwiseContinuous_jumpMDP s
      ∂Measure.dirac 1 = 2 / 3 := by
    rw [optimalValueBM_jumpMDP_eq, integral_dirac' _ _ exactValue.stronglyMeasurable]
    change (if (1 : ℝ) < 0 then (0 : ℝ) else 2 / 3) = 2 / 3
    norm_num
  rw [hv_int] at hval
  exact ⟨ν, hν, hval, fun ν' hν' ↦ hval.symm.le.trans (hopt ν' hν')⟩

/-- Strong LP duality on `jumpMDP` attains zero duality gap at `2/3`. -/
theorem jumpMDP_strong_duality :
    ∃ (ν : Measure (ℝ × Act)) (v : BoundedMeasurable ℝ),
      jumpMDP.IsDiscountedFlow (Measure.dirac 1) ν ∧
      jumpMDP.IsBellmanSubsolutionBM v ∧
      ∫ s, v s ∂Measure.dirac 1 =
        (1 - (jumpMDP.discount : ℝ))⁻¹ * ∫ p, jumpMDP.cost p.1 p.2 ∂ν ∧
      (∀ ν', jumpMDP.IsDiscountedFlow (Measure.dirac 1) ν' →
        (1 - (jumpMDP.discount : ℝ))⁻¹ * ∫ p, jumpMDP.cost p.1 p.2 ∂ν ≤
          (1 - (jumpMDP.discount : ℝ))⁻¹ * ∫ p, jumpMDP.cost p.1 p.2 ∂ν') ∧
      (∀ w : BoundedMeasurable ℝ, jumpMDP.IsBellmanSubsolutionBM w →
        ∫ s, w s ∂Measure.dirac 1 ≤ ∫ s, v s ∂Measure.dirac 1) :=
  jumpMDP.occupancy_strong_duality_general hcost_jump setwiseContinuous_jumpMDP (Measure.dirac 1)

/-- Instantiate the Bellman residual state-value error bound on `jumpMDP`. -/
theorem jumpMDP_bellman_residual (v : BoundedMeasurable ℝ) :
    ‖v - exactValue‖ ≤
      2 * ‖jumpMDP.bellmanOperatorBM hcost_jump setwiseContinuous_jumpMDP v - v‖ := by
  rw [← optimalValueBM_jumpMDP_eq]
  have h := jumpMDP.bellman_residual_state_error_le hcost_jump setwiseContinuous_jumpMDP v
  have hdisc : (1 - (jumpMDP.discount : ℝ)) = 1 / 2 := by
    change (1 - 1 / 2 : ℝ) = 1 / 2; norm_num
  rw [hdisc] at h
  linarith

/-- Symmetric two-state MDP on `Bool` for testing the Tsitsiklis–Van Roy `L²(μ)` bound. -/
noncomputable def symBoolMDP : GeneralMDP Bool Bool :=
  GeneralMDP.ofCompactAction
    { transition := Kernel.deterministic (fun p : Bool × Bool ↦ p.2) measurable_snd
      isMarkov_transition := inferInstance }
    (fun s a ↦ if s == a then 0 else 1)
    (measurable_of_countable _)
    ⟨1, fun s a ↦ by split_ifs <;> norm_num⟩
    (1 / 2)
    (by norm_num)

noncomputable def flipKernel : Kernel Bool Bool :=
  Kernel.deterministic (fun s : Bool ↦ !s) (measurable_of_countable _)

instance : IsMarkovKernel flipKernel := by dsimp only [flipKernel]; infer_instance

/-- Uniform probability measure on `Bool` is invariant under `flipKernel`. -/
noncomputable def unifBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure unifBool := ⟨by
  simp [unifBool]
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

lemma flipKernel_invariant :
    symBoolMDP.policyTransition flipKernel ∘ₘ unifBool ≤ ENNReal.ofReal 1 • unifBool := by
  rw [ENNReal.ofReal_one, one_smul]
  have heq : symBoolMDP.policyTransition flipKernel ∘ₘ unifBool = unifBool := by
    ext B hB
    rw [Measure.bind_apply hB (symBoolMDP.policyTransition flipKernel).aemeasurable]
    have hpt (s : Bool) : symBoolMDP.policyTransition flipKernel s B = (Measure.dirac (!s)) B := by
      rw [symBoolMDP.policyTransition_apply flipKernel s hB]
      dsimp only [flipKernel]
      rw [Kernel.deterministic_apply,
        lintegral_dirac' (!s) (measurable_of_countable _)]
      simp [symBoolMDP, GeneralMDP.ofCompactAction, Kernel.deterministic_apply,
        Measure.dirac_apply' _ hB]
    simp_rw [hpt]
    simp [unifBool, Measure.dirac_apply' _ hB, add_comm]
  rw [heq]

/-- Instantiate the sharp Tsitsiklis–Van Roy `L²(μ)` projected Bellman error bound on
`symBoolMDP` with any closed subspace `F ⊆ Lp ℝ 2 unifBool`. -/
theorem symBoolMDP_tsitsiklis_van_roy (F : Submodule ℝ (Lp ℝ 2 unifBool))
    [F.HasOrthogonalProjection] :
    ∃ vTD ∈ F,
      F.starProjection (symBoolMDP.policyOperatorL2 flipKernel unifBool (by norm_num)
        flipKernel_invariant vTD) = vTD ∧
      ‖vTD - (symBoolMDP.policyOperatorL2_contracting flipKernel unifBool (by norm_num)
          flipKernel_invariant (by change (1 / 2 : ℝ) * Real.sqrt 1 < 1; norm_num)).fixedPoint
          (symBoolMDP.policyOperatorL2 flipKernel unifBool (by norm_num)
            flipKernel_invariant)‖ ≤
        (1 / Real.sqrt (1 - (symBoolMDP.discount : ℝ) ^ 2 * 1)) *
          ‖F.starProjection
              ((symBoolMDP.policyOperatorL2_contracting flipKernel unifBool (by norm_num)
                flipKernel_invariant
                (by change (1 / 2 : ℝ) * Real.sqrt 1 < 1; norm_num)).fixedPoint
                (symBoolMDP.policyOperatorL2 flipKernel unifBool (by norm_num)
                  flipKernel_invariant)) -
            (symBoolMDP.policyOperatorL2_contracting flipKernel unifBool (by norm_num)
              flipKernel_invariant (by change (1 / 2 : ℝ) * Real.sqrt 1 < 1; norm_num)).fixedPoint
              (symBoolMDP.policyOperatorL2 flipKernel unifBool (by norm_num)
                flipKernel_invariant)‖ :=
  symBoolMDP.tsitsiklis_van_roy_l2_error_le flipKernel unifBool F (by norm_num)
    flipKernel_invariant (by change (1 / 2 : ℝ) * Real.sqrt 1 < 1; norm_num)

#print axioms OptimizationDynamics.GeneralMDP.occupancy_linear_program_general
#print axioms OptimizationDynamics.GeneralMDP.occupancy_strong_duality_general
#print axioms OptimizationDynamics.GeneralMDP.complementary_slackness_optimal
#print axioms OptimizationDynamics.GeneralMDP.bellman_residual_state_error_le
#print axioms OptimizationDynamics.GeneralMDP.q_bellman_residual_error_le
#print axioms OptimizationDynamics.GeneralMDP.policy_value_l1_error_of_concentrability
#print axioms OptimizationDynamics.GeneralMDP.policyOperatorL2_contracting
#print axioms OptimizationDynamics.GeneralMDP.tsitsiklis_van_roy_l2_error_le
#print axioms OptimizationDynamics.GeneralMDP.approx_value_iteration_error_le
#print axioms OptimizationDynamics.GeneralMDP.approx_policy_iteration_error_le
#print axioms OptimizationDynamics.GeneralMDP.fitted_value_iteration_l1_error_le

end OptimizationDynamics.GeneralMDPLPAndADPTest
