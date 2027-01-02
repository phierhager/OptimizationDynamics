/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.AubinNitsche

/-!
# Regression tests for Aubin–Nitsche duality estimates

Exercises `aubin_nitsche_abstract_error_le` and `q1_aubin_nitsche_dyadic_mesh_sq`.
-/

open OptimizationDynamics.PDE.Elliptic

section AubinNitscheTests

/-- Concrete `O(h²)` Aubin–Nitsche check on `V = H = ℝ` with `ι = id`, `a(u, v) = u * v`. -/
example (e : ℝ) :
    ‖e‖ ≤ ‖(innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * 1 * ‖e‖ := by
  have h := aubin_nitsche_abstract_error_le (V := ℝ) (H := ℝ)
    (innerSL ℝ) (ContinuousLinearMap.id ℝ ℝ) ⊥ (u := e) (u_h := 0) (z := e) (C_reg := 1)
    (by norm_num)
    (fun w hw ↦ by simp only [Submodule.mem_bot] at hw; simp [hw])
    (fun v ↦ by
      rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, sub_zero]
      rfl)
    ⟨0, Submodule.zero_mem _, by simp⟩
  simpa using h

/-- Dyadic 2D `Q1` mesh refinement halves `h`, quartering `h²`. -/
example : p1MeshSize 0 1 (2 ^ 3 * (1 + 1) - 1) ^ 2 = p1MeshSize 0 1 1 ^ 2 / 64 := by
  have h := q1_aubin_nitsche_dyadic_mesh_sq 0 1 1 3
  norm_num at h ⊢
  exact h

end AubinNitscheTests
