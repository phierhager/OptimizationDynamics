/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
import OptimizationDynamics.Meta.Provenance

/-!
# Deterministic finite-horizon control

States and admissible actions have separate types. The state space may be infinite; each
state has finitely many nonempty admissible actions. Dynamics and costs may depend on
environment time. Policies receive both time and the remaining horizon, as finite-horizon
feedback generally depends on both. Backward induction constructs an optimal feedback
policy and proves its global optimality over every admissible feedback policy.

This is discrete-time control. It does not assert ODE existence or Pontryagin/HJB results.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable (S : Type*) (A : S → Type*)

/-- A nonautonomous discrete-time control problem in cost form. -/
structure FiniteHorizonControl where
  /-- Controlled next state. -/
  nextState : ℕ → (s : S) → A s → S
  /-- Running cost. -/
  runningCost : ℕ → (s : S) → A s → ℝ
  /-- Cost at the end of the horizon. -/
  terminalCost : S → ℝ

namespace FiniteHorizonControl

variable {S A} (C : FiniteHorizonControl S A)

/-- Feedback indexed by remaining horizon, environment time, and current state. -/
abbrev Feedback := ℕ → ℕ → (s : S) → A s

/-- Closed-loop cost over the remaining horizon. -/
def feedbackCost (π : Feedback (S := S) (A := A)) : ℕ → ℕ → S → ℝ
  | 0, _, s => C.terminalCost s
  | n + 1, t, s => C.runningCost t s (π (n + 1) t s) +
      feedbackCost π n (t + 1) (C.nextState t s (π (n + 1) t s))

variable [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

/-- Finite-horizon Bellman value from backward induction. -/
noncomputable def value : ℕ → ℕ → S → ℝ
  | 0, _, s => C.terminalCost s
  | n + 1, t, s => univ.inf' univ_nonempty
      (fun a ↦ C.runningCost t s a + value n (t + 1) (C.nextState t s a))

theorem value_le_step (n t : ℕ) (s : S) (a : A s) :
    C.value (n + 1) t s ≤ C.runningCost t s a + C.value n (t + 1) (C.nextState t s a) :=
  inf'_le _ (mem_univ a)

/-- Backward induction gives a lower bound for every admissible feedback policy. -/
theorem value_le_feedbackCost (π : Feedback (S := S) (A := A)) (n t : ℕ) (s : S) :
    C.value n t s ≤ C.feedbackCost π n t s := by
  induction n generalizing t s with
  | zero => exact le_rfl
  | succ n ih =>
    exact (C.value_le_step n t s (π (n + 1) t s)).trans (add_le_add_right (ih _ _) _)

theorem exists_minimizing_action (n t : ℕ) (s : S) :
    ∃ a : A s, C.value (n + 1) t s =
      C.runningCost t s a + C.value n (t + 1) (C.nextState t s a) := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty
    (fun a ↦ C.runningCost t s a + C.value n (t + 1) (C.nextState t s a))
  exact ⟨a, ha⟩

/-- An optimal feedback, selected at each time, state, and positive remaining horizon. -/
noncomputable def optimalFeedback : Feedback (S := S) (A := A)
  | 0, _, _ => Classical.choice inferInstance
  | n + 1, t, s => Classical.choose (C.exists_minimizing_action n t s)

theorem feedbackCost_optimalFeedback (n t : ℕ) (s : S) :
    C.feedbackCost C.optimalFeedback n t s = C.value n t s := by
  induction n generalizing t s with
  | zero => exact rfl
  | succ n ih =>
    rw [feedbackCost, ih]
    exact (Classical.choose_spec (C.exists_minimizing_action n t s)).symm

/-- Finite-horizon dynamic programming constructs an attained globally optimal feedback.
This is the finite-action discrete-time principle of optimality of [bellman1957], Chapter III. -/
@[main_result, cite bellman1957 "Chapter III, principle of optimality" (relation := specializes)]
theorem exists_optimal_feedback :
    ∃ π : Feedback (S := S) (A := A), ∀ n t s,
      C.feedbackCost π n t s = C.value n t s ∧
      ∀ σ : Feedback (S := S) (A := A), C.feedbackCost π n t s ≤ C.feedbackCost σ n t s := by
  exact ⟨C.optimalFeedback, fun n t s ↦ ⟨C.feedbackCost_optimalFeedback n t s,
    fun σ ↦ (C.feedbackCost_optimalFeedback n t s).le.trans (C.value_le_feedbackCost σ n t s)⟩⟩

/-- The backward value is the attained infimum over admissible feedback costs. -/
theorem value_isLeast (n t : ℕ) (s : S) :
    IsLeast {r | ∃ π : Feedback (S := S) (A := A), C.feedbackCost π n t s = r}
      (C.value n t s) := by
  refine ⟨⟨C.optimalFeedback, C.feedbackCost_optimalFeedback n t s⟩, ?_⟩
  rintro r ⟨π, rfl⟩
  exact C.value_le_feedbackCost π n t s

end FiniteHorizonControl

end OptimizationDynamics
