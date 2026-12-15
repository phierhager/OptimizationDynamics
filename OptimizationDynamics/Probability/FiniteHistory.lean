/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteControlledProcess

/-!
# Full state-action histories of finite controlled processes

`ActionHistory A n` records the first `n` sampled state-action pairs. A history policy can
depend on this entire past and the present state. Its finite-dimensional laws are constructed
recursively from the initial distribution, the policy, and the controlled transition. Their
normalization and consistency are proved, rather than imposed on an input sequence of laws.

The joint one-time state-action marginals satisfy the usual forward balance equation. This
provides a probability-theoretic input to discounted occupancy and optimality results without
requiring the policy to be Markov. This module constructs finite history laws; infinite-path
measures are handled separately by the measurable Ionescu–Tulcea interface.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

universe u v

variable {S : Type u} (A : S → Type v)

/-- The sampled state-action pairs strictly before the present environment time. -/
def ActionHistory : ℕ → Type (max u v)
  | 0 => PUnit
  | n + 1 => ActionHistory n × Sigma A

instance : Unique (ActionHistory A 0) := inferInstanceAs (Unique PUnit)

variable [Fintype S] [∀ s, Fintype (A s)]

instance actionHistoryFintype (n : ℕ) : Fintype (ActionHistory A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (ActionHistory A n × Sigma A))

/-- A randomized policy observing all past states and actions as well as the current state. -/
abbrev FullHistoryPolicy := (n : ℕ) → ActionHistory A n → StationaryPolicy S A

namespace FiniteControlledProcess

variable {A} (P : FiniteControlledProcess S A)

/-- Probability of the complete past and the current state under a full-history policy. -/
def historyStateLaw (π : FullHistoryPolicy A) (μ : S → ℝ) :
    (n : ℕ) → ActionHistory A n → S → ℝ
  | 0, _, s => μ s
  | n + 1, h, t => historyStateLaw π μ n h.1 h.2.1 * (π n h.1 h.2.1).1 h.2.2 *
      P.transition h.2.1 h.2.2 t

theorem historyStateLaw_nonneg (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (n : ℕ) (h : ActionHistory A n) (s : S) :
    0 ≤ P.historyStateLaw π μ n h s := by
  induction n generalizing s with
  | zero => exact hμ.1 s
  | succ n ih =>
    exact mul_nonneg (mul_nonneg (ih h.1 h.2.1) ((π n h.1 h.2.1).2.1 h.2.2))
      ((P.transition_mem h.2.1 h.2.2).1 s)

/-- Summing over the new action and next state recovers the previous history-state law. -/
theorem historyStateLaw_consistent (π : FullHistoryPolicy A) (μ : S → ℝ)
    (n : ℕ) (h : ActionHistory A n) (s : S) :
    (∑ a : A s, ∑ t, P.historyStateLaw π μ (n + 1) (h, ⟨s, a⟩) t) =
      P.historyStateLaw π μ n h s := by
  simp only [historyStateLaw, ← mul_sum, (P.transition_mem _ _).2, mul_one,
    (π n h s).2.2]

theorem historyStateLaw_mass_one (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (n : ℕ) :
    (∑ h : ActionHistory A n, ∑ s, P.historyStateLaw π μ n h s) = 1 := by
  induction n with
  | zero => simpa only [Fintype.sum_unique, historyStateLaw] using hμ.2
  | succ n ih =>
    change (∑ h : ActionHistory A n × Sigma A,
      ∑ t, P.historyStateLaw π μ (n + 1) h t) = 1
    simpa only [Fintype.sum_prod_type, Fintype.sum_sigma, P.historyStateLaw_consistent] using ih

/-- The recursively constructed finite history-state law is a probability distribution. -/
theorem historyStateLaw_mem (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (n : ℕ) :
    (fun z : ActionHistory A n × S ↦ P.historyStateLaw π μ n z.1 z.2) ∈
      simplex (ActionHistory A n × S) := by
  refine ⟨fun z ↦ P.historyStateLaw_nonneg π hμ n z.1 z.2, ?_⟩
  simpa only [Fintype.sum_prod_type] using P.historyStateLaw_mass_one π hμ n

/-- The actual one-time state-action law, with all past histories summed out. -/
def historyJointLaw (π : FullHistoryPolicy A) (μ : S → ℝ) (n : ℕ) (s : S) (a : A s) : ℝ :=
  ∑ h : ActionHistory A n, P.historyStateLaw π μ n h s * (π n h s).1 a

theorem historyJointLaw_nonneg (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (n : ℕ) (s : S) (a : A s) :
    0 ≤ P.historyJointLaw π μ n s a :=
  sum_nonneg fun h _ ↦ mul_nonneg (P.historyStateLaw_nonneg π hμ n h s) ((π n h s).2.1 a)

theorem historyJointLaw_row (π : FullHistoryPolicy A) (μ : S → ℝ) (n : ℕ) (s : S) :
    (∑ a, P.historyJointLaw π μ n s a) = ∑ h, P.historyStateLaw π μ n h s := by
  simp only [historyJointLaw]
  rw [sum_comm]
  simp only [← mul_sum, (π n _ s).2.2, mul_one]

theorem historyJointLaw_initial (π : FullHistoryPolicy A) (μ : S → ℝ) (s : S) :
    (∑ a, P.historyJointLaw π μ 0 s a) = μ s := by
  rw [P.historyJointLaw_row]
  rw [Fintype.sum_unique]
  rfl

/-- The one-step forward balance law holds for policies depending on the entire sampled past. -/
theorem historyJointLaw_balance (π : FullHistoryPolicy A) (μ : S → ℝ) (n : ℕ) (t : S) :
    (∑ a, P.historyJointLaw π μ (n + 1) t a) =
      ∑ s, ∑ a, P.historyJointLaw π μ n s a * P.transition s a t := by
  rw [P.historyJointLaw_row]
  change (∑ h : ActionHistory A n × Sigma A,
    P.historyStateLaw π μ (n + 1) h t) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, historyStateLaw,
    historyJointLaw, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ ↦ sum_comm

end FiniteControlledProcess

end OptimizationDynamics
