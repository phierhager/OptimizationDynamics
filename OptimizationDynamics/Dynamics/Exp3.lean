/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ImportanceWeighting
public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field

/-!
# EXP3 with importance-weighted losses

The history records played arms in reverse chronological order. The loss
vector is chosen as a function of the past, before the next arm is drawn.
EXP3 observes only the chosen arm's loss and updates the chosen arm's weight.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The unnormalized exponential weights, after the given history. -/
noncomputable def exp3Weight (η : ℝ) (ℓ : List I → I → ℝ) : List I → I → ℝ
  | [], _ => 1
  | j :: h, i =>
    let p := fun k ↦ exp3Weight η ℓ h k / ∑ b, exp3Weight η ℓ h b
    exp3Weight η ℓ h i * Real.exp (-η * importanceWeightedEstimate p (ℓ h) i j)

/-- The next arm is drawn according to the normalized exponential weights. -/
noncomputable def exp3Policy (η : ℝ) (ℓ : List I → I → ℝ) (h : List I) (i : I) : ℝ :=
  exp3Weight η ℓ h i / ∑ b, exp3Weight η ℓ h b

theorem exp3Policy_apply (η : ℝ) (ℓ : List I → I → ℝ) (h : List I) (i : I) :
    exp3Policy η ℓ h i = exp3Weight η ℓ h i / ∑ b, exp3Weight η ℓ h b := rfl

theorem exp3Weight_nil (η : ℝ) (ℓ : List I → I → ℝ) (i : I) : exp3Weight η ℓ [] i = 1 := rfl

/-- The recursive finite-tree expectation of the future cumulative regret to fixed arm `i`.
Every outgoing edge is weighted by the sampling probability at its own history. -/
noncomputable def exp3ExpectedRegretFrom (η : ℝ) (ℓ : List I → I → ℝ) (i : I) :
    ℕ → List I → ℝ
  | 0, _ => 0
  | T + 1, h => ∑ j, exp3Policy η ℓ h j * (ℓ h j - ℓ h i + exp3ExpectedRegretFrom η ℓ i T (j :: h))

theorem exp3ExpectedRegretFrom_zero (η : ℝ) (ℓ : List I → I → ℝ) (i : I) (h : List I) :
    exp3ExpectedRegretFrom η ℓ i 0 h = 0 := rfl

/-- The exponential update with the probability that was used for the most recent draw. -/
theorem exp3Weight_cons (η : ℝ) (ℓ : List I → I → ℝ) (h : List I) (i j : I) :
    exp3Weight η ℓ (j :: h) i = exp3Weight η ℓ h i *
      Real.exp (-η * importanceWeightedEstimate (exp3Policy η ℓ h) (ℓ h) i j) := rfl

/-- EXP3 assigns a positive weight to every arm throughout the recursion. -/
theorem exp3Weight_pos (η : ℝ) (ℓ : List I → I → ℝ) (h : List I) (i : I) :
    0 < exp3Weight η ℓ h i := by
  induction h with
  | nil => exact zero_lt_one
  | cons j h ih =>
    rw [exp3Weight_cons]
    exact mul_pos ih (Real.exp_pos _)

variable [Nonempty I]

/-- The partition function of EXP3 is positive if there is at least one arm. -/
theorem sum_exp3Weight_pos (η : ℝ) (ℓ : List I → I → ℝ) (h : List I) :
    0 < ∑ j, exp3Weight η ℓ h j :=
  sum_pos (fun j _ ↦ exp3Weight_pos η ℓ h j) univ_nonempty

/-- EXP3 samples from a strictly positive probability vector at every history. -/
theorem exp3Policy_mem_positiveSimplex (η : ℝ) (ℓ : List I → I → ℝ) (h : List I) :
    exp3Policy η ℓ h ∈ positiveSimplex I := by
  refine ⟨fun i ↦ div_pos (exp3Weight_pos η ℓ h i) (sum_exp3Weight_pos η ℓ h), ?_⟩
  simp only [exp3Policy, ← sum_div, div_self (sum_exp3Weight_pos η ℓ h).ne']

end OptimizationDynamics
