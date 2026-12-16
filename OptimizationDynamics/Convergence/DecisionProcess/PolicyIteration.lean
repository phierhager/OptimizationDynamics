/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.Sequences.Contraction
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Exact policy iteration for finite discounted MDPs

Every step evaluates its current policy exactly and selects a deterministic greedy policy.
The values converge geometrically from any stationary randomized initial policy. Since every
improved policy is deterministic and there are only finitely many deterministic policies, the
optimal value is reached after finitely many improvements. This does not assert uniqueness of
optimal policies or give an explicit uniform bound on the number of improvements.
-/

@[expose] public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (M : FiniteMDP S A)

/-- Policy iteration with exact evaluation and greedy improvement. -/
noncomputable def policyIteration (π : StationaryPolicy S A) (n : ℕ) : StationaryPolicy S A :=
  M.improvePolicy^[n] π

/-- One greedy policy-improvement step contracts the optimal-value error. -/
@[folklore,
  convergence (problem := discountedMDP) (algorithm := policyIteration) (mode := lastIterate)
    (rate := "one-step contraction by discount")]
theorem policyIteration_one_step_error_le (π : StationaryPolicy S A) :
    ‖M.policyValue (M.improvePolicy π) - M.optimalValue‖ ≤
      M.discount * ‖M.policyValue π - M.optimalValue‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg M.discount.coe_nonneg (norm_nonneg _))).2
  intro s
  change |M.policyValue (M.improvePolicy π) s - M.optimalValue s| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (M.optimalValue_le_policyValue _ s))]
  calc
    M.policyValue (M.improvePolicy π) s - M.optimalValue s ≤
        M.bellmanOperator (M.policyValue π) s - M.bellmanOperator M.optimalValue s := by
      rw [M.optimalValue_fixed]
      exact sub_le_sub_right (M.policyValue_improvePolicy_le_bellman π s) _
    _ ≤ |M.bellmanOperator (M.policyValue π) s - M.bellmanOperator M.optimalValue s| :=
      le_abs_self _
    _ ≤ ‖M.bellmanOperator (M.policyValue π) - M.bellmanOperator M.optimalValue‖ := by
      exact norm_le_pi_norm
        (M.bellmanOperator (M.policyValue π) - M.bellmanOperator M.optimalValue) s
    _ ≤ _ := by
      simpa only [dist_eq_norm] using
        M.bellmanOperator_contracting.dist_le_mul (M.policyValue π) M.optimalValue

/-- Exact policy-iteration values converge to the optimal value. See [puterman1994],
Chapter 6, specialized to finite states and actions with arbitrary greedy tie-breaking. -/
@[main_result, cite puterman1994 "Chapter 6, policy iteration" (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := policyIteration) (mode := lastIterate)
    (rate := "geometric with factor discount")]
theorem policyIteration_last_iterate_convergence (π : StationaryPolicy S A) :
    Tendsto (fun n ↦ M.policyValue (M.policyIteration π n)) atTop (𝓝 M.optimalValue) := by
  apply tendsto_of_dist_succ_le_mul M.discount.coe_nonneg
    (show (M.discount : ℝ) < 1 from M.discount_lt_one)
  intro n
  simpa only [dist_eq_norm, policyIteration, iterate_succ_apply'] using
    M.policyIteration_one_step_error_le (M.policyIteration π n)

/-- Exact finite discounted policy iteration reaches the optimal value after finitely many
improvements, even from a randomized initial policy. See [puterman1994], Chapter 6. -/
@[main_result, cite puterman1994 "Chapter 6, finite policy iteration" (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := policyIteration) (mode := lastIterate)
    (rate := "finite attainment of the optimal value")]
theorem policyIteration_finite_optimality (π : StationaryPolicy S A) :
    ∃ N : ℕ, ∀ n ≥ N, M.policyValue (M.policyIteration π n) = M.optimalValue := by
  classical
  let F : Set (S → ℝ) := Set.range
    (fun σ : (s : S) → A s ↦ M.policyValue (FiniteControlledProcess.purePolicy σ))
  have hF : F.Finite := Set.finite_range _
  have hclosed : IsClosed (F \ {M.optimalValue}) := hF.sdiff.isClosed
  have hopen : (F \ {M.optimalValue})ᶜ ∈ 𝓝 M.optimalValue :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((M.policyIteration_last_iterate_convergence π) hopen)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hvalue : M.policyValue (M.policyIteration π (k + 1)) ∈ F := by
    refine ⟨M.greedyPolicy (M.policyValue (M.policyIteration π k)), ?_⟩
    simp only [policyIteration, iterate_succ_apply', improvePolicy]
  by_contra hne
  exact (hN (k + 1) (by omega)) ⟨hvalue, by simpa only [Set.mem_singleton_iff] using hne⟩

end OptimizationDynamics.FiniteMDP
