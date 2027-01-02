/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.HemivariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests for Hemivariational Inequalities on Real Hilbert Spaces

Concrete examples:
1. Unconditional existence & uniqueness for a **nonmonotone** Lipschitz perturbation
   `g(x) = -(1/2) * sin(x)` of `A = id` on `K = [0, 1]` (`L_g = 1/2 < α = 1`).
2. Exact `(α - m_j)⁻¹ = 2`-Lipschitz stability of solutions under relaxed monotonicity.
-/

@[expose] public section

namespace OptimizationDynamics.Test.VI.HemivariationalInequality

open Set OptimizationDynamics.VI.HemivariationalInequality

/-- Unconditional existence & uniqueness for the nonmonotone-perturbed VI
`u ∈ [0, 1]`, `∀ v ∈ [0, 1], 0 ≤ (u - (1/2) sin u - f) * (v - u)`! -/
theorem nonmonotone_sin_vi_existsUnique (f : ℝ) :
    ∃! u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧
      ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ inner ℝ ((ContinuousLinearMap.id ℝ ℝ) u +
        (-(1 / 2 : ℝ) * Real.sin u) - f) (v - u) :=
  hvi_lipschitz_pert_existsUnique
    (K := Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ (convex_Icc 0 1) isClosed_Icc
    (A := ContinuousLinearMap.id ℝ ℝ) (g := fun x ↦ -(1 / 2 : ℝ) * Real.sin x)
    (α := 1) (L_g := 1 / 2) one_pos (by norm_num) (by norm_num)
    (fun v ↦ by
      change 1 * ‖v‖ ^ 2 ≤ v * v
      rw [Real.norm_eq_abs, sq_abs]; linarith)
    (fun x y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
          show -(1 / 2 : ℝ) * Real.sin x - -(1 / 2 : ℝ) * Real.sin y =
            -(1 / 2 : ℝ) * (Real.sin x - Real.sin y) by ring,
          abs_mul, abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
      have hs := Real.abs_sin_sub_sin_le x y
      linarith)
    f

/-- Exact `2`-Lipschitz dependence for `α = 1, m_j = 1/2`. -/
theorem sin_vi_two_lipschitz {u₁ u₂ f₁ f₂ : ℝ}
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Icc (0 : ℝ) 1)
    (hvi₁ : ∀ v ∈ Icc (0 : ℝ) 1,
      0 ≤ inner ℝ (u₁ + (-(1 / 2 : ℝ) * Real.sin u₁) - f₁) (v - u₁))
    (hvi₂ : ∀ v ∈ Icc (0 : ℝ) 1,
      0 ≤ inner ℝ (u₂ + (-(1 / 2 : ℝ) * Real.sin u₂) - f₂) (v - u₂)) :
    ‖u₁ - u₂‖ ≤ 2 * ‖f₁ - f₂‖ := by
  have h := hvi_lipschitz_dependence (K := Icc (0 : ℝ) 1)
    (A := ContinuousLinearMap.id ℝ ℝ) (α := 1) (m_j := 1 / 2)
    (by norm_num)
    (fun v ↦ by change 1 * ‖v‖ ^ 2 ≤ v * v; rw [Real.norm_eq_abs, sq_abs]; linarith)
    hu₁ hu₂ hvi₁ hvi₂
    (by
      change -(1 / 2 * ‖u₁ - u₂‖ ^ 2) ≤
        (u₁ - u₂) * (-(1 / 2 : ℝ) * Real.sin u₁ - -(1 / 2 : ℝ) * Real.sin u₂)
      have hs := Real.abs_sin_sub_sin_le u₁ u₂
      have habs : |(u₁ - u₂) * (Real.sin u₁ - Real.sin u₂)| ≤ (u₁ - u₂) ^ 2 := by
        rw [abs_mul, ← sq_abs (u₁ - u₂), sq]
        exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      rw [Real.norm_eq_abs, sq_abs]
      linarith [(abs_le.mp habs).2])
  norm_num at h; exact h

end OptimizationDynamics.Test.VI.HemivariationalInequality
