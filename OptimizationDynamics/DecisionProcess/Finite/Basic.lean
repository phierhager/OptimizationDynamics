/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteControlledProcess
public import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-!
# Discounted finite Markov decision problems

The convention is cost minimization, consistent with the library's static games.
The discount lies in `[0,1)` by construction, including zero. Randomized stationary policies
share the transition API with controlled Markov processes. Values use the supremum norm on
`S → ℝ`, rather than the Euclidean norm used by finite-dimensional VI algorithms.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable (S : Type*) (A : S → Type*) [Fintype S]

/-- A discounted finite-state MDP in cost form. -/
structure FiniteMDP extends FiniteControlledProcess S A where
  /-- One-step expected cost. -/
  cost : (s : S) → A s → ℝ
  /-- Discount factor. -/
  discount : NNReal
  /-- Strict discounting. -/
  discount_lt_one : discount < 1

namespace FiniteMDP

variable {S A} (M : FiniteMDP S A)

/-- One-step cost plus discounted continuation cost. -/
def actionValue (v : S → ℝ) (s : S) (a : A s) : ℝ :=
  M.cost s a + M.discount * FiniteProbability.expectation (M.transition s a) v

/-- A constant shift of continuation values is discounted by one environment step. -/
theorem actionValue_add_const (v : S → ℝ) (c : ℝ) (s : S) (a : A s) :
    M.actionValue (fun t ↦ v t + c) s a = M.actionValue v s a + M.discount * c := by
  change M.cost s a + M.discount *
    FiniteProbability.expectation (M.transition s a) (v + fun _ ↦ c) = _
  rw [FiniteProbability.expectation_add,
    FiniteProbability.expectation_const (M.transition_mem s a)]
  simp only [actionValue]
  ring

theorem actionValue_mono {v w : S → ℝ} (h : v ≤ w) (s : S) (a : A s) :
    M.actionValue v s a ≤ M.actionValue w s a :=
  add_le_add_right (mul_le_mul_of_nonneg_left
    (FiniteProbability.expectation_mono (M.transition_mem s a) h) M.discount.coe_nonneg) _

theorem abs_actionValue_sub_le (v w : S → ℝ) (s : S) (a : A s) :
    |M.actionValue v s a - M.actionValue w s a| ≤ M.discount * ‖v - w‖ := by
  have heq : M.actionValue v s a - M.actionValue w s a =
      M.discount * (FiniteProbability.expectation (M.transition s a) v -
        FiniteProbability.expectation (M.transition s a) w) := by
    simp only [actionValue]
    ring
  rw [heq, abs_mul, abs_of_nonneg M.discount.coe_nonneg]
  exact mul_le_mul_of_nonneg_left
    (FiniteProbability.abs_expectation_sub_le_norm (M.transition_mem s a) v w)
    M.discount.coe_nonneg

variable [∀ s, Fintype (A s)]

/-- Bellman expectation operator for a stationary randomized policy. -/
def policyOperator (π : StationaryPolicy S A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ FiniteProbability.expectation (π s).1 (M.actionValue v s)

/-- Averaging actions preserves the discounted constant shift of continuation values. -/
theorem policyOperator_add_const (π : StationaryPolicy S A) (v : S → ℝ) (c : ℝ) (s : S) :
    M.policyOperator π (fun t ↦ v t + c) s = M.policyOperator π v s + M.discount * c := by
  have heq : M.actionValue (fun t ↦ v t + c) s =
      M.actionValue v s + fun _ ↦ M.discount * c := funext (M.actionValue_add_const v c s)
  rw [policyOperator, heq, FiniteProbability.expectation_add,
    FiniteProbability.expectation_const (π s).2]
  rfl

theorem policyOperator_mono (π : StationaryPolicy S A) : Monotone (M.policyOperator π) :=
  fun _ _ h s ↦ FiniteProbability.expectation_mono (π s).2
    (fun a ↦ M.actionValue_mono h s a)

/-- Bellman policy evaluation is a contraction in the supremum norm. -/
theorem policyOperator_contracting (π : StationaryPolicy S A) :
    ContractingWith M.discount (M.policyOperator π) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg M.discount.coe_nonneg (norm_nonneg _))).2
  intro s
  change |M.policyOperator π v s - M.policyOperator π w s| ≤ _
  rw [policyOperator, policyOperator, ← FiniteProbability.expectation_sub]
  exact FiniteProbability.abs_expectation_le (π s).2 (fun a ↦ M.abs_actionValue_sub_le v w s a)

/-- Policy value, constructed by the Banach fixed-point theorem. -/
noncomputable def policyValue (π : StationaryPolicy S A) : S → ℝ :=
  (M.policyOperator_contracting π).fixedPoint (M.policyOperator π)

theorem policyValue_fixed (π : StationaryPolicy S A) :
    M.policyOperator π (M.policyValue π) = M.policyValue π :=
  (M.policyOperator_contracting π).fixedPoint_isFixedPt

theorem policyValue_unique (π : StationaryPolicy S A) {v : S → ℝ}
    (hv : M.policyOperator π v = v) : v = M.policyValue π :=
  (M.policyOperator_contracting π).fixedPoint_unique hv

variable [∀ s, Nonempty (A s)]

/-- Bellman optimality operator: minimize over the admissible actions at each state. -/
noncomputable def bellmanOperator (v : S → ℝ) : S → ℝ :=
  fun s ↦ univ.inf' univ_nonempty (M.actionValue v s)

theorem bellmanOperator_le_actionValue (v : S → ℝ) (s : S) (a : A s) :
    M.bellmanOperator v s ≤ M.actionValue v s a :=
  inf'_le _ (mem_univ a)

theorem le_bellmanOperator {v : S → ℝ} {s : S} {c : ℝ}
    (h : ∀ a, c ≤ M.actionValue v s a) : c ≤ M.bellmanOperator v s :=
  le_inf' univ_nonempty _ (fun a _ ↦ h a)

theorem exists_greedy_action (v : S → ℝ) (s : S) :
    ∃ a, M.bellmanOperator v s = M.actionValue v s a := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty (M.actionValue v s)
  exact ⟨a, ha⟩

/-- A deterministic greedy policy; finite action sets ensure the minimum is attained. -/
noncomputable def greedyPolicy (v : S → ℝ) : (s : S) → A s :=
  fun s ↦ Classical.choose (M.exists_greedy_action v s)

theorem greedyPolicy_spec (v : S → ℝ) (s : S) :
    M.actionValue v s (M.greedyPolicy v s) = M.bellmanOperator v s :=
  (Classical.choose_spec (M.exists_greedy_action v s)).symm

theorem bellmanOperator_mono : Monotone M.bellmanOperator := by
  intro v w h s
  apply M.le_bellmanOperator
  intro a
  exact (M.bellmanOperator_le_actionValue v s a).trans (M.actionValue_mono h s a)

/-- The Bellman optimality contraction does not assume a supplied fixed point or policy.
See [puterman1994], Chapter 6, for finite discounted optimality equations. -/
@[main_result, cite puterman1994 "Chapter 6, Bellman contraction" (relation := specializes)]
theorem bellmanOperator_contracting : ContractingWith M.discount M.bellmanOperator := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg M.discount.coe_nonneg (norm_nonneg _))).2
  intro s
  change |M.bellmanOperator v s - M.bellmanOperator w s| ≤ _
  apply abs_sub_le_iff.2
  constructor
  · have h := (abs_sub_le_iff.1
      (M.abs_actionValue_sub_le v w s (M.greedyPolicy w s))).1
    rw [M.greedyPolicy_spec] at h
    linarith [M.bellmanOperator_le_actionValue v s (M.greedyPolicy w s)]
  · have h := (abs_sub_le_iff.1
      (M.abs_actionValue_sub_le v w s (M.greedyPolicy v s))).2
    rw [M.greedyPolicy_spec] at h
    linarith [M.bellmanOperator_le_actionValue w s (M.greedyPolicy v s)]

/-- Optimal Bellman value, constructed rather than assumed. -/
noncomputable def optimalValue : S → ℝ :=
  M.bellmanOperator_contracting.fixedPoint M.bellmanOperator

theorem optimalValue_fixed : M.bellmanOperator M.optimalValue = M.optimalValue :=
  M.bellmanOperator_contracting.fixedPoint_isFixedPt

theorem optimalValue_unique {v : S → ℝ} (hv : M.bellmanOperator v = v) :
    v = M.optimalValue :=
  M.bellmanOperator_contracting.fixedPoint_unique hv

end FiniteMDP

end OptimizationDynamics
