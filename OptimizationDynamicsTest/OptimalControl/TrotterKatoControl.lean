/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.TrotterKatoControl

/-!
# Regression tests for Trotter–Kato optimal control stability

Exercises `tikhonov_control_error_bound` on scalar operators `S_n = (1 + 1/(n+1)) id → id`.
-/

open OptimizationDynamics.OptimalControl.TrotterKatoControl

section TrotterKatoControlTests

/-- Unconstrained scalar control stability for `S = id`, `y_d = 2`, `α = 1`: `u* = 1`. -/
example {n : ℕ} :
    let Sn : ℝ →L[ℝ] ℝ := (1 + 1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let u : ℝ := 1
    let un : ℝ := (1 + 1 / ((n : ℝ) + 1)) * 2 / ((1 + 1 / ((n : ℝ) + 1)) ^ 2 + 1)
    1 * ‖un - u‖ ≤
      ‖Sn‖ * ‖Sn u - S u‖ + ‖Sn.adjoint (S u - 2) - S.adjoint (S u - 2)‖ := by
  intro Sn S u un
  have hvi : IsTikhonovVI S 2 1 Set.univ u :=
    ⟨Set.mem_univ _, fun v _ ↦ by
      change 0 ≤ inner ℝ (S.adjoint (S u - 2) + (1 : ℝ) • u) (v - u)
      have h0 : S.adjoint (S u - 2) + (1 : ℝ) • u = 0 := by
        simp only [S, u, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          one_smul]; norm_num
      rw [h0, inner_zero_left]⟩
  have hvin : IsTikhonovVI Sn 2 1 Set.univ un :=
    ⟨Set.mem_univ _, fun v _ ↦ by
      change 0 ≤ inner ℝ (Sn.adjoint (Sn un - 2) + (1 : ℝ) • un) (v - un)
      have h0 : Sn.adjoint (Sn un - 2) + (1 : ℝ) • un = 0 := by
        have hadj : Sn.adjoint = (1 + 1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ := by
          dsimp only [Sn]
          rw [map_smul, ContinuousLinearMap.adjoint_id]
        rw [hadj]
        simp only [Sn, un, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul]
        have hd : ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hd]; ring
      rw [h0, inner_zero_left]⟩
  exact tikhonov_control_error_bound Sn S 2 one_pos hvin hvi

end TrotterKatoControlTests
