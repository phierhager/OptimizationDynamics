/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.ShapleyPoliciesGeneral

/-!
# Regression tests for general zero-sum value iteration, minimax, and exploitability

Concrete continuous-state (`ℝ`), compact-metric continuous-action (`Icc (-1) 1 × Icc (-1) 1`)
game instantiating `17.20`, `17.22` (including undiscounted finite-horizon minimax), and `17.25`,
plus `#print axioms` checks on all nine `@[main_result]` declarations.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace OptimizationDynamicsTest.ZeroSumGeneralExtraChecked

open OptimizationDynamics

private abbrev Act := Icc (-1 : ℝ) 1

private instance : Nonempty Act := ⟨⟨0, by constructor <;> norm_num⟩⟩

private noncomputable def contProc : ControlledMarkovProcess ℝ (Act × Act) where
  transition := Kernel.deterministic (fun p : ℝ × (Act × Act) ↦ p.1 / 2)
    (measurable_fst.div_const 2)
  isMarkov_transition := inferInstance

private noncomputable def contGame : GeneralZeroSumGame ℝ Act Act :=
  GeneralZeroSumGame.ofCompact contProc
    (fun _ ab ↦ (ab.1 : ℝ) * (ab.2 : ℝ))
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).measurable
    ⟨1, fun _ ab ↦ by
      rw [abs_mul]
      have h1 : |(ab.1 : ℝ)| ≤ 1 := abs_le.mpr ab.1.2
      have h2 : |(ab.2 : ℝ)| ≤ 1 := abs_le.mpr ab.2.2
      nlinarith [abs_nonneg (ab.1 : ℝ), abs_nonneg (ab.2 : ℝ)]⟩
    (fun _ ↦ (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
    (fun v s ↦ by
      have heq : (fun ab : Act × Act ↦ ∫ s', v s' ∂contProc.transition (s, ab)) =
          fun _ ↦ v (s / 2) := by
        ext ab
        change ∫ s', v s' ∂Measure.dirac (s / 2) = v (s / 2)
        exact integral_dirac v (s / 2)
      rw [heq]; exact continuous_const)
    (1 / 2 : ℝ≥0) (by norm_num)

example (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ contGame.historyValue
      (GeneralZeroSumGame.stationaryHistoryStrategy
        (contGame.minimizingKernelAt (contGame.shapleyOperator^[n] 0)))
      (GeneralZeroSumGame.stationaryHistoryStrategy
        (contGame.maximizingKernelAt (contGame.shapleyOperator^[n] 0))) μ₀)
      atTop (𝓝 (∫ s, contGame.value s ∂μ₀)) :=
  contGame.shapley_value_iteration_payoff_convergence 0 μ₀

example (N : ℕ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    (⨅ σ, ⨆ τ, contGame.finiteHorizonValueOf N σ τ μ₀) =
      ∫ s, contGame.finiteHorizonValue N s ∂μ₀ ∧
    (⨆ τ, ⨅ σ, contGame.finiteHorizonValueOf N σ τ μ₀) =
      ∫ s, contGame.finiteHorizonValue N s ∂μ₀ :=
  contGame.finite_horizon_undiscounted_minimax_exists N μ₀

example (v : BoundedMeasurable ℝ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    contGame.dynamicExploitability
      (GeneralZeroSumGame.stationaryHistoryStrategy (contGame.minimizingKernelAt v))
      (GeneralZeroSumGame.stationaryHistoryStrategy (contGame.maximizingKernelAt v)) μ₀ ≤
        2 * contGame.shapleyResidual v / (1 - contGame.jointModel.discount) :=
  contGame.dynamic_exploitability_le_residual v μ₀

end OptimizationDynamicsTest.ZeroSumGeneralExtraChecked

open OptimizationDynamics.GeneralZeroSumGame in
#print axioms history_saddle_gap_le_residual
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms dynamic_exploitability_eq_zero_iff
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms dynamic_exploitability_le_residual
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms history_saddle_iff_value_bounds
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms stationary_minimax_equals_history_minimax
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms finite_horizon_undiscounted_minimax_exists
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms shapley_value_iteration_residual_convergence
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms shapley_value_iteration_policy_gap_le
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms shapley_value_iteration_payoff_convergence
