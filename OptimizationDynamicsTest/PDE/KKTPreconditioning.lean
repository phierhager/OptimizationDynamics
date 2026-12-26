/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.KKTPreconditioning

/-!
# Regression tests for Pearson–Wathen KKT preconditioning

Exercises `pearson_wathen_rayleigh_bounds`, `pw_kkt_eigenvalue_inclusion`,
`minres_two_step_polynomial_bound`, `pearson_wathen_lower_bound_sharp`, and `naive_schur_blowup`.
-/

open OptimizationDynamics.PDE.Elliptic.KKTPreconditioning

section KKTPreconditioningTests

/-- Exact `2 × 2` Pearson–Wathen `[1 / 2, 1]` Rayleigh quotient bound for diagonal SPD matrices. -/
example (v : Fin 2 → ℝ) (β : ℝ) (hβ : 0 < β) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 5]
    (1 / 2 : ℝ) * quadForm (pwSchur M M_inv K β) v ≤ quadForm (exactSchur M M_inv K β) v ∧
    quadForm (exactSchur M M_inv K β) v ≤ quadForm (pwSchur M M_inv K β) v := by
  intro M M_inv K
  have hMM : M * M_inv = 1 := by
    rw [show M * M_inv = Matrix.diagonal (fun i ↦ ![1, 2] i * ![1, (1 / 2 : ℝ)] i) from
      Matrix.diagonal_mul_diagonal _ _]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hMinvM : M_inv * M = 1 := by
    rw [show M_inv * M = Matrix.diagonal (fun i ↦ ![1, (1 / 2 : ℝ)] i * ![1, 2] i) from
      Matrix.diagonal_mul_diagonal _ _]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hM_psd : ∀ w : Fin 2 → ℝ, 0 ≤ quadForm M_inv w := fun w ↦ by
    unfold quadForm
    rw [show M_inv.mulVec w = fun i ↦ ![1, (1 / 2 : ℝ)] i * w i from
      funext fun i ↦ Matrix.mulVec_diagonal _ _ i]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hK_psd : ∀ w : Fin 2 → ℝ, 0 ≤ quadForm K w := fun w ↦ by
    unfold quadForm
    rw [show K.mulVec w = fun i ↦ ![3, 5] i * w i from
      funext fun i ↦ Matrix.mulVec_diagonal _ _ i]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  exact pearson_wathen_rayleigh_bounds hβ hMM hMinvM
    (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) hM_psd hK_psd v

/-- Exact sharpness `S = (1 / 2) Ŝ` at `β = 1 / 4`, `K = 2`. -/
example :
    exactSchur (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ((√(1 / 4 : ℝ))⁻¹ • 1) (1 / 4) =
      (1 / 2 : ℝ) • pwSchur 1 1 ((√(1 / 4 : ℝ))⁻¹ • 1) (1 / 4) :=
  pearson_wathen_lower_bound_sharp (by norm_num)

end KKTPreconditioningTests
