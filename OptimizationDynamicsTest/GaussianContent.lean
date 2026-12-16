/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Content
import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Height
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Squared-distance content and the height-minimal anchored frame API. -/

open scoped BigOperators

open GaussianInt

-- Multiplying a 3-4-5 triangle by 1+i leaves a common irrational length factor.
example : normNat ([⟨3, 3⟩, ⟨-4, 4⟩].foldl EuclideanDomain.gcd 0) = 2 := by
  rw [norm_fold_gcd_eq_content]
  norm_num [pointContent, normNat, Zsqrtd.norm]

-- The content identity also applies when the normalized distances are not integral.
example : normNat (EuclideanDomain.gcd (⟨1, 1⟩ : GaussianInt) ⟨-1, 1⟩) = 2 := by
  rw [norm_gcd_eq_triangle_content]
  norm_num [triangleContent, normNat, Zsqrtd.norm]

-- The point 1 supplies a concrete primitive witness, even beside a very large point.
example (N : ℤ) (hN : 0 ≤ N) (y : Fin 2 → GaussianInt) (alpha : ℂ)
    (halpha : alpha ≠ 0)
    (hsim : ∀ i, (y i : ℂ) = alpha *
      ((if i = 0 then (⟨N, N⟩ : GaussianInt) else 1 : GaussianInt) : ℂ)) :
    N ≤ coordHeight (y 0) := by
  have hp : ∑ i : Fin 2, (if i = 0 then (0 : GaussianInt) else 1) *
      (if i = 0 then (⟨N, N⟩ : GaussianInt) else 1) = 1 := by
    simp [Fin.sum_univ_two]
  have h := primitive_coordinate_height_minimal
    (fun i : Fin 2 ↦ if i = 0 then (⟨N, N⟩ : GaussianInt) else 1) y
    (fun i ↦ if i = 0 then 0 else 1) alpha halpha hp hsim 0
  simpa [coordHeight, abs_of_nonneg hN] using h
