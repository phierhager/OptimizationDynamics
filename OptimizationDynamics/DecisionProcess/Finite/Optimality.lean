/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Basic
import OptimizationDynamics.Foundations.Topology.MetricSpace.ContractingOrder
import OptimizationDynamics.Meta.Provenance

/-!
# Optimal stationary policies and policy improvement

For finite discounted MDPs in cost form, a deterministic policy greedy for the optimal
Bellman value attains the smallest value among all stationary randomized policies. Greedy
policy improvement is monotone. These statements compare actual, constructed policy values;
optimality among history-dependent policies requires a separate trajectory development.
-/

@[expose] public section

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (M : FiniteMDP S A)

/-- A stationary policy is optimal among stationary randomized policies at every state. -/
def IsOptimalPolicy (π : StationaryPolicy S A) : Prop :=
  ∀ σ : StationaryPolicy S A, M.policyValue π ≤ M.policyValue σ

theorem bellmanOperator_le_policyOperator (π : StationaryPolicy S A) (v : S → ℝ) :
    M.bellmanOperator v ≤ M.policyOperator π v := by
  intro s
  calc
    M.bellmanOperator v s =
        FiniteProbability.expectation (π s).1 (fun _ ↦ M.bellmanOperator v s) :=
      (FiniteProbability.expectation_const (π s).2 _).symm
    _ ≤ M.policyOperator π v s :=
      FiniteProbability.expectation_mono (π s).2 (M.bellmanOperator_le_actionValue v s)

theorem policyOperator_greedyPolicy (v : S → ℝ) :
    M.policyOperator (FiniteControlledProcess.purePolicy (M.greedyPolicy v)) v =
      M.bellmanOperator v := by
  funext s
  rw [policyOperator, FiniteControlledProcess.expectation_purePolicy]
  exact M.greedyPolicy_spec v s

omit [∀ s, Nonempty (A s)] in
theorem policyValue_le_of_supersolution (π : StationaryPolicy S A) {v : S → ℝ}
    (h : M.policyOperator π v ≤ v) : M.policyValue π ≤ v :=
  (M.policyOperator_contracting π).fixedPoint_le_of_le (M.policyOperator_mono π) h

omit [∀ s, Nonempty (A s)] in
theorem le_policyValue_of_subsolution (π : StationaryPolicy S A) {v : S → ℝ}
    (h : v ≤ M.policyOperator π v) : v ≤ M.policyValue π :=
  (M.policyOperator_contracting π).le_fixedPoint_of_le (M.policyOperator_mono π) h

/-- The Bellman value is a lower bound for every stationary randomized policy value. -/
theorem optimalValue_le_policyValue (π : StationaryPolicy S A) :
    M.optimalValue ≤ M.policyValue π := by
  apply M.le_policyValue_of_subsolution π
  calc
    M.optimalValue = M.bellmanOperator M.optimalValue := M.optimalValue_fixed.symm
    _ ≤ M.policyOperator π M.optimalValue := M.bellmanOperator_le_policyOperator π _

/-- A deterministic optimal stationary policy, obtained from the constructed optimal value. -/
noncomputable def optimalPolicy : StationaryPolicy S A :=
  FiniteControlledProcess.purePolicy (M.greedyPolicy M.optimalValue)

theorem policyValue_optimalPolicy : M.policyValue M.optimalPolicy = M.optimalValue := by
  apply (M.policyValue_unique M.optimalPolicy ?_).symm
  rw [optimalPolicy, M.policyOperator_greedyPolicy, M.optimalValue_fixed]

/-- Finite discounted MDPs admit an optimal deterministic stationary policy. This is the
stationary-policy specialization of [puterman1994], Chapter 6; history-dependent policies
are outside this statement's quantifier. -/
@[main_result, cite puterman1994 "Chapter 6, discounted optimality equations"
  (relation := specializes)]
theorem exists_optimal_stationary_policy :
    ∃ π : (s : S) → A s, M.IsOptimalPolicy (FiniteControlledProcess.purePolicy π) := by
  refine ⟨M.greedyPolicy M.optimalValue, ?_⟩
  change ∀ σ, M.policyValue M.optimalPolicy ≤ M.policyValue σ
  intro σ
  rw [M.policyValue_optimalPolicy]
  exact M.optimalValue_le_policyValue σ

theorem isOptimalPolicy_iff_policyValue_eq (π : StationaryPolicy S A) :
    M.IsOptimalPolicy π ↔ M.policyValue π = M.optimalValue := by
  constructor
  · intro h
    apply le_antisymm
    · simpa only [M.policyValue_optimalPolicy] using h M.optimalPolicy
    · exact M.optimalValue_le_policyValue π
  · intro h σ
    rw [h]
    exact M.optimalValue_le_policyValue σ

/-- One exact policy-improvement step. -/
noncomputable def improvePolicy (π : StationaryPolicy S A) : StationaryPolicy S A :=
  FiniteControlledProcess.purePolicy (M.greedyPolicy (M.policyValue π))

/-- Exact greedy policy improvement cannot increase the cost at any state. -/
theorem policyValue_improvePolicy_le (π : StationaryPolicy S A) :
    M.policyValue (M.improvePolicy π) ≤ M.policyValue π := by
  apply M.policyValue_le_of_supersolution
  calc
    M.policyOperator (M.improvePolicy π) (M.policyValue π) =
        M.bellmanOperator (M.policyValue π) := M.policyOperator_greedyPolicy _
    _ ≤ M.policyOperator π (M.policyValue π) := M.bellmanOperator_le_policyOperator π _
    _ = M.policyValue π := M.policyValue_fixed π

/-- Policy improvement lies below a single Bellman update of the old policy value. -/
theorem policyValue_improvePolicy_le_bellman (π : StationaryPolicy S A) :
    M.policyValue (M.improvePolicy π) ≤ M.bellmanOperator (M.policyValue π) := by
  calc
    M.policyValue (M.improvePolicy π) =
        M.policyOperator (M.improvePolicy π) (M.policyValue (M.improvePolicy π)) :=
      (M.policyValue_fixed _).symm
    _ ≤ M.policyOperator (M.improvePolicy π) (M.policyValue π) :=
      M.policyOperator_mono _ (M.policyValue_improvePolicy_le π)
    _ = M.bellmanOperator (M.policyValue π) := M.policyOperator_greedyPolicy _

/-- A policy for which the Bellman residual vanishes is optimal. -/
theorem isOptimalPolicy_of_bellman_fixed (π : StationaryPolicy S A)
    (h : M.bellmanOperator (M.policyValue π) = M.policyValue π) : M.IsOptimalPolicy π :=
  (M.isOptimalPolicy_iff_policyValue_eq π).2 (M.optimalValue_unique h)

/-- The optimal-value error is controlled by the Bellman residual. -/
theorem norm_sub_optimalValue_le_residual (v : S → ℝ) :
    ‖v - M.optimalValue‖ ≤ ‖v - M.bellmanOperator v‖ / (1 - M.discount) := by
  simpa only [dist_eq_norm, optimalValue] using M.bellmanOperator_contracting.dist_fixedPoint_le v

end OptimizationDynamics.FiniteMDP
