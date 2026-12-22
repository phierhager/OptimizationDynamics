/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.ZeroSumGeneralValue

/-!
# Regression tests for general zero-sum stochastic games (`17.17`–`17.19`)

Concrete continuous-state (`ℝ`), compact-metric continuous-action (`Icc (-1) 1 × Icc (-1) 1`)
zero-sum stochastic game with exact value `v* ≡ 0`, plus `#print axioms` checks for all seven
`@[main_result]` declarations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace OptimizationDynamicsTest.ZeroSumGeneralChecked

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

private lemma contGame_value_eq_zero : contGame.value = 0 := by
  symm
  refine contGame.value_unique ?_
  ext s
  let z0 : Act := ⟨0, by constructor <;> norm_num⟩
  let δ0 : ProbabilityMeasure Act := ⟨Measure.dirac z0, Measure.dirac.isProbabilityMeasure⟩
  have hpay : ∀ (μ ν : ProbabilityMeasure Act),
      contGame.mixedPayoff 0 s μ ν =
        (∫ a, (a : ℝ) ∂(μ : Measure Act)) * (∫ b, (b : ℝ) ∂(ν : Measure Act)) := by
    intro μ ν
    have hact : ∀ a b : Act, contGame.jointModel.actionValue (0 : BoundedMeasurable ℝ) s (a, b) =
        (a : ℝ) * (b : ℝ) := fun a b ↦ by
      simp [GeneralMDP.actionValue, contGame, GeneralZeroSumGame.ofCompact,
        GeneralMDP.ofCompactAction]
    simp only [GeneralZeroSumGame.mixedPayoff, hact, integral_const_mul, integral_mul_const]
  have hsad : IsSaddlePointOn Set.univ Set.univ (contGame.mixedPayoff 0 s) δ0 δ0 := by
    intro μ _ ν _
    rw [hpay δ0 ν, hpay μ δ0]
    have h0 : ∫ a : Act, (a : ℝ) ∂(δ0 : Measure Act) = 0 := by
      change ∫ a : Act, (a : ℝ) ∂Measure.dirac z0 = 0
      simp [z0]
    rw [h0, zero_mul, mul_zero]
  rw [GeneralZeroSumGame.shapleyOperator_apply, contGame.shapleyFun_eq_of_saddle 0 s hsad,
    hpay δ0 δ0]
  have h0 : ∫ a : Act, (a : ℝ) ∂(δ0 : Measure Act) = 0 := by
    change ∫ a : Act, (a : ℝ) ∂Measure.dirac z0 = 0
    simp [z0]
  rw [h0, zero_mul]; rfl

example (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    (⨅ σ, ⨆ τ, contGame.historyValue σ τ μ₀) = 0 ∧
    (⨆ τ, ⨅ σ, contGame.historyValue σ τ μ₀) = 0 := by
  have h := contGame.zeroSum_stochastic_game_value_exists μ₀
  rw [contGame_value_eq_zero] at h
  simpa using h

example : ContractingWith (1 / 2 : ℝ≥0) contGame.shapleyOperator :=
  contGame.shapleyOperator_contracting

end OptimizationDynamicsTest.ZeroSumGeneralChecked

open OptimizationDynamics.GeneralZeroSumGame in
#print axioms one_stage_sion_minimax
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms exists_one_stage_saddle
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms shapleyOperator_contracting
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms shapley_value_iteration_tendsto
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms exists_measurable_stationary_bellman_saddle
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms exists_measurable_stationary_saddle_against_history
open OptimizationDynamics.GeneralZeroSumGame in
#print axioms zeroSum_stochastic_game_value_exists
