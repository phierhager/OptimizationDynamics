/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field

/-!
# Hedge (exponentially weighted experts)

The weight of an expert is the exponential of its negative cumulative loss.
Normalizing the weights gives a distribution over the finite expert set.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι]

/-- Exponential weights with equal initial weights. -/
noncomputable def hedgeWeight (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  Real.exp (-η * ∑ t ∈ range n, ℓ t i)

/-- Hedge plays the normalized exponential weights. -/
noncomputable def hedge (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  hedgeWeight η ℓ n i / ∑ j, hedgeWeight η ℓ n j

omit [Fintype ι] in
theorem hedgeWeight_succ (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) (i : ι) :
    hedgeWeight η ℓ (n + 1) i = hedgeWeight η ℓ n i * Real.exp (-η * ℓ n i) := by
  simp only [hedgeWeight, sum_range_succ, mul_add, Real.exp_add]

theorem sum_hedgeWeight_pos [Nonempty ι] (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) :
    0 < ∑ j, hedgeWeight η ℓ n j :=
  sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

theorem hedge_mem_simplex [Nonempty ι] (η : ℝ) (ℓ : ℕ → ι → ℝ) (n : ℕ) :
    hedge η ℓ n ∈ simplex ι := by
  refine ⟨fun i ↦ div_nonneg (Real.exp_pos _).le (sum_hedgeWeight_pos η ℓ n).le, ?_⟩
  simp only [hedge, ← sum_div, div_self (sum_hedgeWeight_pos η ℓ n).ne']

namespace OnlineLearning

/-- Reweight the supplied probabilities by the current loss and normalize. -/
noncomputable def hedgeStep (η : ℝ) (loss p : ι → ℝ) (i : ι) : ℝ :=
  let w (j : ι) := p j * Real.exp (-η * loss j)
  w i / ∑ j, w j

/-- Hedge iterates from equal initial weights. -/
noncomputable abbrev hedgeIterate (η : ℝ) (loss : ℕ → ι → ℝ) (n : ℕ) : ι → ℝ :=
  hedge η loss n

/-- Normalized exponential weights obey the Hedge step recurrence. -/
theorem hedgeIterate_succ [Nonempty ι] (η : ℝ) (loss : ℕ → ι → ℝ) (n : ℕ) :
    hedgeIterate η loss (n + 1) = hedgeStep η (loss n) (hedgeIterate η loss n) := by
  funext i
  simp only [hedgeIterate, hedgeStep, hedge, hedgeWeight_succ, div_mul_eq_mul_div, ← sum_div,
    div_div_div_cancel_right₀ (sum_hedgeWeight_pos η loss n).ne']

/-- Normalized exponentiated gradient with a supplied loss gradient and simplex weights. -/
alias exponentiatedGradientStep := hedgeStep

/-- Exponentiated-gradient iterates for linear losses and uniform initialization. -/
alias exponentiatedGradientIterate := hedgeIterate

end OnlineLearning

/-- Exponential-loss multiplicative weights with equal initial weights. -/
alias multiplicativeWeights := hedge

alias OnlineLearning.multiplicativeWeightsStep := OnlineLearning.hedgeStep

alias OnlineLearning.multiplicativeWeightsIterate := OnlineLearning.hedgeIterate

end OptimizationDynamics
