/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.TrotterKato

/-!
# Regression tests for Trotter–Kato semigroup convergence

Exercises `tendsto_uniform_on_compact_of_strong` on `R_n = (1 + 1/(n+1)) id` over `[0, 1]`.
-/

open OptimizationDynamics.Dynamics.TrotterKato

section TrotterKatoTests

/-- Uniform convergence on `[0, 1]` for `R_n = (1 + 1/(n+1)) id → id`. -/
example :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖((1 + 1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ) y -
        (ContinuousLinearMap.id ℝ ℝ) y‖ < ε := by
  let R : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
  refine tendsto_uniform_on_compact_of_strong (R := R) (Rlim := ContinuousLinearMap.id ℝ ℝ)
    (C_R := 2) (by norm_num) ?_ ?_ isCompact_Icc
  · intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    simp only [R, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul,
      Real.norm_eq_abs]
    have h1 : |1 + 1 / ((n : ℝ) + 1)| ≤ 2 := by
      have hp : 0 < (n : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hp]; linarith
      rw [abs_of_pos (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg y)
  · intro y
    simp only [R, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (h0.const_add 1).mul_const y

end TrotterKatoTests
