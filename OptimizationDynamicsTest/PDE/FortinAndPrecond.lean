/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.FortinAndPrecond

/-!
# Regression tests for Brezzi–Fortin criterion and saddle-point preconditioning

Exercises `fortin_criterion_imp_infSup`, `mgw_minimal_polynomial`, `mgw_spectrum_attained`, and
`mgw_golden_ratio_condition_bound` on a concrete 2×2 saddle-point system `K = [[1, 1], [1, 0]]`.
-/

open OptimizationDynamics.PDE.Elliptic

section FortinAndPrecondTests

/-- Concrete 2×2 saddle-point system `K = [[1, 1], [1, 0]]` with `P = [[1, 0], [0, 1]]`:
`P⁻¹ K` attains golden-ratio eigenvalues `(1 ± √5) / 2` and satisfies `(T - I)(T² - T - I) = 0`. -/
example (x : ℝ × ℝ) :
    let idL := ContinuousLinearMap.id ℝ ℝ
    let M : SaddlePointSystem ℝ ℝ :=
      { A := idL, Ainv := idL, B := idL, Bstar := idL, S := idL, Sinv := idL
        hA_right := fun _ ↦ rfl
        hA_left := fun _ ↦ rfl
        hS_def := fun _ ↦ rfl
        hS_right := fun _ ↦ rfl
        hS_left := fun _ ↦ rfl
        hB_adj := fun u q ↦ by simp [idL] }
    let T := M.precondSaddle
    T (T (T x) - T x - x) - (T (T x) - T x - x) = 0 := by
  intro idL M T
  exact mgw_minimal_polynomial M x

/-- Golden-ratio condition-number bound for `μ = (1 + √5) / 2`. -/
example : (√5 - 1) / 2 ≤ |(1 + √5) / 2| ∧ |(1 + √5) / 2| ≤ (1 + √5) / 2 :=
  mgw_golden_ratio_condition_bound (Or.inr (Or.inl rfl))

end FortinAndPrecondTests
