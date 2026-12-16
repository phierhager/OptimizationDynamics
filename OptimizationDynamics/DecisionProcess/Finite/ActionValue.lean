/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Optimal action values for finite discounted MDPs

The Q-Bellman operator minimizes the continuation action value over each state's admissible
finite action type. It is a supremum-norm contraction, so its unique optimal Q-function is
constructed by Banach's theorem. Its statewise minimum is the previously constructed Bellman
value, and its greedy policy attains that value. An approximate Q-function gives a quantitative
policy-loss bound. These are exact dynamic-programming statements, not sampled Q-learning.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)]

/-- Statewise minimum of an action-value table. -/
noncomputable def qStateValue (Q : (s : S) → A s → ℝ) : S → ℝ :=
  fun s ↦ univ.inf' univ_nonempty (Q s)

omit [Fintype S] in
/-- The statewise minimum lies below each admissible action value. -/
theorem qStateValue_le (Q : (s : S) → A s → ℝ) (s : S) (a : A s) :
    qStateValue Q s ≤ Q s a := inf'_le _ (mem_univ a)

/-- Taking statewise minima is nonexpansive in the supremum norm. -/
theorem norm_qStateValue_sub_le (Q R : (s : S) → A s → ℝ) :
    ‖qStateValue Q - qStateValue R‖ ≤ ‖Q - R‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro s
  change |qStateValue Q s - qStateValue R s| ≤ _
  have hcoord (a : A s) : |Q s a - R s a| ≤ ‖Q - R‖ :=
    (norm_le_pi_norm ((Q - R) s) a).trans (norm_le_pi_norm (Q - R) s)
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty (Q s)
  obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' univ_nonempty (R s)
  change qStateValue Q s = Q s a at ha
  change qStateValue R s = R s b at hb
  apply abs_sub_le_iff.2
  have ha' := (abs_sub_le_iff.1 (hcoord a)).2
  have hb' := (abs_sub_le_iff.1 (hcoord b)).1
  constructor
  · linarith [qStateValue_le Q s b]
  · linarith [qStateValue_le R s a]

omit [Fintype S] in
/-- Every state has an attained minimizing action. -/
theorem exists_q_minimizer (Q : (s : S) → A s → ℝ) (s : S) :
    ∃ a : A s, Q s a = qStateValue Q s := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty (Q s)
  exact ⟨a, ha.symm⟩

/-- Deterministic feedback selecting a minimum of the supplied Q-function. -/
noncomputable def qGreedyPolicy (Q : (s : S) → A s → ℝ) : (s : S) → A s :=
  fun s ↦ Classical.choose (exists_q_minimizer Q s)

omit [Fintype S] in
/-- The selected action attains the statewise minimum. -/
theorem qGreedyPolicy_spec (Q : (s : S) → A s → ℝ) (s : S) :
    Q s (qGreedyPolicy Q s) = qStateValue Q s :=
  Classical.choose_spec (exists_q_minimizer Q s)

variable (M : FiniteMDP S A)

/-- The optimal action-value Bellman operator in cost convention. -/
noncomputable def qOperator (Q : (s : S) → A s → ℝ) : (s : S) → A s → ℝ :=
  M.actionValue (qStateValue Q)

theorem qStateValue_actionValue (v : S → ℝ) :
    qStateValue (M.actionValue v) = M.bellmanOperator v := rfl

/-- Finite discounted Q-Bellman updates contract without a supplied solution.
See [puterman1994], Chapter 6, for discounted optimality equations. -/
@[main_result, cite puterman1994 "Chapter 6, discounted action-value optimality"
  (relation := specializes)]
theorem qOperator_contracting : ContractingWith M.discount M.qOperator := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun Q R ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hnonneg : 0 ≤ M.discount * ‖Q - R‖ := mul_nonneg M.discount.coe_nonneg (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hnonneg).2
  intro s
  apply (pi_norm_le_iff_of_nonneg hnonneg).2
  intro a
  change |M.actionValue (qStateValue Q) s a - M.actionValue (qStateValue R) s a| ≤ _
  exact (M.abs_actionValue_sub_le _ _ s a).trans
    (mul_le_mul_of_nonneg_left (norm_qStateValue_sub_le Q R) M.discount.coe_nonneg)

/-- Optimal Q-function, constructed by the contraction theorem. -/
noncomputable def optimalQ : (s : S) → A s → ℝ :=
  M.qOperator_contracting.fixedPoint M.qOperator

theorem optimalQ_fixed : M.qOperator M.optimalQ = M.optimalQ :=
  M.qOperator_contracting.fixedPoint_isFixedPt

theorem optimalQ_unique {Q : (s : S) → A s → ℝ} (hQ : M.qOperator Q = Q) :
    Q = M.optimalQ := M.qOperator_contracting.fixedPoint_unique hQ

/-- The statewise minimum of the constructed optimal Q-function is the Bellman value. -/
theorem qStateValue_optimalQ : qStateValue M.optimalQ = M.optimalValue := by
  apply M.optimalValue_unique
  rw [← M.qStateValue_actionValue, ← qOperator, M.optimalQ_fixed]

/-- Optimal Q-values are one-step costs followed by the optimal state continuation. -/
theorem optimalQ_eq_actionValue : M.optimalQ = M.actionValue M.optimalValue := by
  rw [← M.optimalQ_fixed, qOperator, M.qStateValue_optimalQ]

/-- The greedy policy of the constructed Q-function attains the optimal state value. -/
theorem policyValue_qGreedy_optimalQ :
    M.policyValue (FiniteControlledProcess.purePolicy (qGreedyPolicy M.optimalQ)) =
      M.optimalValue := by
  apply (M.policyValue_unique _ ?_).symm
  funext s
  rw [policyOperator, FiniteControlledProcess.expectation_purePolicy]
  rw [← M.optimalQ_eq_actionValue]
  exact (qGreedyPolicy_spec M.optimalQ s).trans (congrFun M.qStateValue_optimalQ s)

/-- A policy greedy for an approximate Q-function loses at most twice its supremum error
relative to the optimal Q-function, divided by `1-discount`. -/
@[main_result, folklore]
theorem policyValue_qGreedy_error_le (Q : (s : S) → A s → ℝ) :
    ‖M.policyValue (FiniteControlledProcess.purePolicy (qGreedyPolicy Q)) - M.optimalValue‖ ≤
      2 * ‖Q - M.optimalQ‖ / (1 - M.discount) := by
  let σ := FiniteControlledProcess.purePolicy (qGreedyPolicy Q)
  have hc (s : S) (a : A s) : |Q s a - M.optimalQ s a| ≤ ‖Q - M.optimalQ‖ :=
    (norm_le_pi_norm ((Q - M.optimalQ) s) a).trans (norm_le_pi_norm (Q - M.optimalQ) s)
  have hres : ‖M.policyOperator σ M.optimalValue - M.optimalValue‖ ≤ 2 * ‖Q - M.optimalQ‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro s
    change |M.policyOperator σ M.optimalValue s - M.optimalValue s| ≤ _
    rw [policyOperator, FiniteControlledProcess.expectation_purePolicy]
    rw [← M.optimalQ_eq_actionValue]
    have hlo : M.optimalValue s ≤ M.optimalQ s (qGreedyPolicy Q s) := by
      rw [← M.qStateValue_optimalQ]
      exact qStateValue_le _ _ _
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have h1 := (abs_sub_le_iff.1 (hc s (qGreedyPolicy Q s))).2
    have h2 := (abs_sub_le_iff.1 (hc s (M.greedyPolicy M.optimalValue s))).1
    have hmin : Q s (qGreedyPolicy Q s) ≤ Q s (M.greedyPolicy M.optimalValue s) := by
      rw [qGreedyPolicy_spec Q s]
      exact qStateValue_le _ _ _
    have hopt : M.optimalQ s (M.greedyPolicy M.optimalValue s) = M.optimalValue s := by
      rw [M.optimalQ_eq_actionValue, M.greedyPolicy_spec, M.optimalValue_fixed]
    linarith
  calc
    ‖M.policyValue σ - M.optimalValue‖ ≤
        ‖M.policyOperator σ M.optimalValue - M.optimalValue‖ / (1 - M.discount) := by
      simpa only [dist_eq_norm, policyValue, norm_sub_rev] using
        (M.policyOperator_contracting σ).dist_fixedPoint_le M.optimalValue
    _ ≤ _ := div_le_div_of_nonneg_right hres (sub_nonneg.mpr M.discount_lt_one.le)

end OptimizationDynamics.FiniteMDP
