/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.SobolevW1p1D

/-!
# Regression tests for 1D `W^{1,p}` Sobolev embeddings

Exercises `w1p1D_morrey_holder_le`, `w1p1D_poincare_le`, and `w1p1D_rellich_kondrachov_compact`
on the linear ramp `u(x) = x` on `[0, 1]` with `p = 2`.
-/

open MeasureTheory Set OptimizationDynamics.PDE.Elliptic

section SobolevW1p1DTests

/-- Concrete check of `IsW1p1D`, `w1p1D_morrey_holder_le`, and `w1p1D_poincare_le` on
`u(x) = x`, `du(x) = 1` over `[0, 1]` with `p = 2`. -/
example : lpNormIcc 0 1 2 (fun x ↦ x) ≤ 1 * lpNormIcc 0 1 2 (fun _ ↦ 1) := by
  have hu : IsW1p1D 0 1 2 (fun x ↦ x) (fun _ ↦ 1) :=
    { int_du := integrableOn_const (by simp [Real.volume_Icc])
      int_du_pow := integrableOn_const (by simp [Real.volume_Icc])
      ftc := fun x _ y _ ↦ by simp }
  simpa using w1p1D_poincare_le (by norm_num) (by norm_num) hu rfl

/-- Constant sequence in `W^{1,2}(0, 1)` has compact closure in `C([0, 1], ℝ)`. -/
example :
    let hw1p : IsW1p1D 0 1 2 (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ 0) :=
      { int_du := integrableOn_const (by simp [Real.volume_Icc])
        int_du_pow := by
          have h : (fun _ : ℝ ↦ |(0 : ℝ)| ^ (2 : ℝ)) = fun _ ↦ 0 := by ext; norm_num
          rw [h]; exact integrableOn_const (by simp [Real.volume_Icc])
        ftc := fun _ _ _ _ ↦ by simp }
    IsCompact (closure (range (fun _ : ℕ ↦
      (⟨fun _ ↦ 0, (w1p1D_continuousOn (by norm_num) hw1p).domRestrict⟩ :
        C(Icc (0 : ℝ) 1, ℝ))))) := by
  intro hw1p
  exact w1p1D_rellich_kondrachov_compact (by norm_num) (by norm_num) (R := 0) le_rfl
    (fun _ ↦ hw1p) (fun _ ↦ by norm_num) (fun _ ↦ by simp [lpNormIcc])

end SobolevW1p1DTests
