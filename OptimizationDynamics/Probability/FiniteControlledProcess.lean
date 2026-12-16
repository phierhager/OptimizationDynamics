/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Finite controlled Markov processes

Transition rows and randomized policies use the existing probability simplex. Actions may
depend on the current state; no action outside its state's action type is admissible.
`FiniteProbability.expectation` is a finite real expectation, and `mix` composes distributions.
This module contains no reward, discount, or algorithm time: those belong to decision problems.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

namespace FiniteProbability

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Finite real expectation with weights `p`. Probability statements assume `p ∈ simplex S`. -/
def expectation (p f : S → ℝ) : ℝ := ∑ s, p s * f s

@[simp] theorem expectation_const {p : S → ℝ} (hp : p ∈ simplex S) (c : ℝ) :
    expectation p (fun _ ↦ c) = c := by
  rw [expectation, ← sum_mul, hp.2, one_mul]

theorem expectation_add (p f g : S → ℝ) :
    expectation p (f + g) = expectation p f + expectation p g := by
  simp [expectation, mul_add, sum_add_distrib]

theorem expectation_sub (p f g : S → ℝ) :
    expectation p (f - g) = expectation p f - expectation p g := by
  simp [expectation, mul_sub, sum_sub_distrib]

theorem expectation_mul (p f : S → ℝ) (c : ℝ) :
    expectation p (fun s ↦ c * f s) = c * expectation p f := by
  simp [expectation, mul_sum, mul_left_comm]

theorem expectation_mono {p f g : S → ℝ} (hp : p ∈ simplex S) (hfg : f ≤ g) :
    expectation p f ≤ expectation p g :=
  sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hfg s) (hp.1 s)

/-- Averaging does not enlarge a uniform absolute bound. -/
theorem abs_expectation_le {p f : S → ℝ} (hp : p ∈ simplex S) {c : ℝ}
    (hf : ∀ s, |f s| ≤ c) : |expectation p f| ≤ c := by
  calc
    |expectation p f| ≤ ∑ s, |p s * f s| := abs_sum_le_sum_abs _ _
    _ = ∑ s, p s * |f s| := by simp [abs_mul, abs_of_nonneg (hp.1 _)]
    _ ≤ ∑ s, p s * c :=
      sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hf s) (hp.1 s)
    _ = c := expectation_const hp c

/-- Finite expectation is nonexpansive for the supremum norm. -/
theorem abs_expectation_sub_le_norm {p : S → ℝ} (hp : p ∈ simplex S) (f g : S → ℝ) :
    |expectation p f - expectation p g| ≤ ‖f - g‖ := by
  rw [← expectation_sub]
  apply abs_expectation_le hp
  intro s
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f - g) s

/-- Mixture of the rows `K s`, with initial weights `p`. -/
def mix (p : S → ℝ) (K : S → T → ℝ) : T → ℝ := fun t ↦ ∑ s, p s * K s t

/-- Composition of stochastic rows preserves total probability. -/
theorem mix_mem_simplex {p : S → ℝ} {K : S → T → ℝ} (hp : p ∈ simplex S)
    (hK : ∀ s, K s ∈ simplex T) : mix p K ∈ simplex T := by
  constructor
  · intro t
    exact sum_nonneg fun s _ ↦ mul_nonneg (hp.1 s) ((hK s).1 t)
  · change (∑ t, ∑ s, p s * K s t) = 1
    rw [sum_comm]
    simp only [← mul_sum, (hK _).2, mul_one, hp.2]

/-- The finite tower identity for a mixture. -/
theorem expectation_mix (p : S → ℝ) (K : S → T → ℝ) (f : T → ℝ) :
    expectation (mix p K) f = expectation p (fun s ↦ expectation (K s) f) := by
  simp only [expectation, mix, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end FiniteProbability

variable (S : Type*) (A : S → Type*) [Fintype S]

/-- A finite-state controlled transition law with state-dependent admissible actions. -/
structure FiniteControlledProcess where
  /-- Conditional next-state probabilities. -/
  transition : (s : S) → A s → S → ℝ
  /-- Every conditional transition is a probability vector. -/
  transition_mem : ∀ s a, transition s a ∈ simplex S

/-- A stationary randomized Markov policy. -/
abbrev StationaryPolicy [∀ s, Fintype (A s)] :=
  (s : S) → {p : A s → ℝ // p ∈ simplex (A s)}

namespace FiniteControlledProcess

variable {S A}

/-- The deterministic controlled process associated with a next-state map. -/
noncomputable def deterministic (f : (s : S) → A s → S) : FiniteControlledProcess S A := by
  classical
  exact {
    transition := fun s a t ↦ if t = f s a then 1 else 0
    transition_mem := fun s a ↦
      ⟨fun t ↦ by dsimp; split_ifs <;> norm_num, by simp⟩ }

variable [∀ s, Fintype (A s)] (P : FiniteControlledProcess S A)

/-- Randomized Markov policies induce an ordinary state transition matrix. -/
def policyTransition (π : StationaryPolicy S A) : S → S → ℝ :=
  fun s ↦ FiniteProbability.mix (π s).1 (P.transition s)

theorem policyTransition_mem (π : StationaryPolicy S A) (s : S) :
    P.policyTransition π s ∈ simplex S :=
  FiniteProbability.mix_mem_simplex (π s).2 (P.transition_mem s)

/-- Propagate a state distribution by one environment step. -/
def nextDistribution (π : StationaryPolicy S A) (μ : S → ℝ) : S → ℝ :=
  FiniteProbability.mix μ (P.policyTransition π)

theorem nextDistribution_mem (π : StationaryPolicy S A) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    P.nextDistribution π μ ∈ simplex S :=
  FiniteProbability.mix_mem_simplex hμ (P.policyTransition_mem π)

omit [Fintype S] in
/-- Embed a deterministic stationary policy into randomized policies. -/
noncomputable def purePolicy (π : (s : S) → A s) : StationaryPolicy S A := by
  classical
  exact fun s ↦ ⟨fun a ↦ if a = π s then 1 else 0,
    ⟨fun a ↦ by dsimp; split_ifs <;> norm_num, by simp⟩⟩

omit [Fintype S] in
@[simp] theorem expectation_purePolicy (π : (s : S) → A s) (s : S) (f : A s → ℝ) :
    FiniteProbability.expectation (purePolicy π s).1 f = f (π s) := by
  classical
  simp [purePolicy, FiniteProbability.expectation]

@[simp] theorem policyTransition_purePolicy (π : (s : S) → A s) :
    P.policyTransition (purePolicy π) = fun s ↦ P.transition s (π s) := by
  classical
  funext s t
  simp [policyTransition, FiniteProbability.mix, purePolicy]

end FiniteControlledProcess

end OptimizationDynamics
