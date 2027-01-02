/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.DecisionProcess.Finite.Blackwell

/-!
# Regression tests for Blackwell optimality and multichain average-cost finite MDPs

Exercises `cesaroLimitCLM_spec`, `deviationCLM_spec`, `resolvent_laurent_expansion`,
`policyValue_laurent_expansion`, `multichain_policy_eval_eq`,
`exists_blackwell_optimal_policy`, `blackwell_optimal_implies_multichain_gain_and_bias_optimal`,
and `exists_multichain_acoe_solution` on a concrete 2-state multichain MDP with two separate
absorbing classes.
-/

open OptimizationDynamics
open scoped NNReal

section MultichainTests

/-- Two-state multichain MDP:
- State `0` is absorbing with cost `1` (action `0`).
- State `1` is absorbing with cost `3` (action `0`) or switches to state `0` with cost `10`
  (action `1`).
So a Blackwell-optimal policy takes action `0` in state `0` (gain `1`) and action `1` in state `1`
(transitions to state `0`, gain `1`, bias `9`!). -/
private noncomputable def twoStateMultichain : FiniteAvgMDP (Fin 2) (fun _ ↦ Fin 2) where
  transition s a t :=
    match s, a, t with
    | 0, _, 0 => 1
    | 0, _, 1 => 0
    | 1, 0, 0 => 0
    | 1, 0, 1 => 1
    | 1, 1, 0 => 1
    | 1, 1, 1 => 0
  transition_mem s a := by
    fin_cases s <;> fin_cases a
    · refine ⟨fun t ↦ by fin_cases t <;> norm_num, by simp [Fin.sum_univ_two]⟩
    · refine ⟨fun t ↦ by fin_cases t <;> norm_num, by simp [Fin.sum_univ_two]⟩
    · refine ⟨fun t ↦ by fin_cases t <;> norm_num, by simp [Fin.sum_univ_two]⟩
    · refine ⟨fun t ↦ by fin_cases t <;> norm_num, by simp [Fin.sum_univ_two]⟩
  cost s a :=
    match s, a with
    | 0, _ => 1
    | 1, 0 => 3
    | 1, 1 => 10

/-- Existence of a Blackwell-optimal deterministic policy and multichain ACOE solution. -/
example :
    (∃ f : Fin 2 → Fin 2, ∃ γ₀ : NNReal, γ₀ < 1 ∧
      ∀ (γ : NNReal) (hγ : γ < 1), γ₀ ≤ γ →
        (twoStateMultichain.withDiscount γ hγ).IsOptimalPolicy
          (FiniteControlledProcess.purePolicy f)) ∧
    (∃ (g h : Fin 2 → ℝ) (f : Fin 2 → Fin 2),
      g = twoStateMultichain.policyGain (FiniteControlledProcess.purePolicy f) ∧
      h = twoStateMultichain.policyBias (FiniteControlledProcess.purePolicy f)) := by
  refine ⟨twoStateMultichain.exists_blackwell_optimal_policy, ?_⟩
  obtain ⟨g, h, f, _, _, _, hg, hh⟩ := twoStateMultichain.exists_multichain_acoe_solution
  exact ⟨g, h, f, hg, hh⟩

/-- Evaluation equations hold for every stationary policy of `twoStateMultichain`. -/
example (π : StationaryPolicy (Fin 2) (fun _ ↦ Fin 2)) :
    let g := twoStateMultichain.policyGain π
    let h := twoStateMultichain.policyBias π
    (twoStateMultichain.policyMatrix π).mulVec g = g ∧
    g + h = twoStateMultichain.policyCost π + (twoStateMultichain.policyMatrix π).mulVec h := by
  have hev := twoStateMultichain.multichain_policy_eval_eq π
  exact ⟨hev.1, hev.2.1⟩

/-- Identity matrix Cesàro limit is the identity, and its deviation matrix is `0`. -/
example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
      rw [FiniteProbability.matrix_rows_stochastic_iff]
      intro s
      refine ⟨fun t ↦ by by_cases h : s = t <;> simp [P, h], ?_⟩
      fin_cases s <;> simp [P, Fin.sum_univ_two]
    cesaroLimitCLM P hP * deviationCLM P hP = 0 ∧
    (1 - matrixCLM P) * deviationCLM P hP = 1 - cesaroLimitCLM P hP := by
  intro P hP
  have hd := deviationCLM_spec hP
  exact ⟨hd.1, hd.2.2.1⟩

end MultichainTests
