/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.Backstepping1D
import OptimizationDynamics.Meta.Provenance

/-! # Tests for 1D parabolic backstepping (`Backstepping1D`) -/

open Set OptimizationDynamics.PDE.Parabolic.Backstepping1D

example (lam x y : ℝ) :
    backsteppingKernel_dxx lam x y - backsteppingKernel_dyy lam x y =
      lam * backsteppingKernel lam x y :=
  (backsteppingKernel_solves_goursat lam x y).1

example : backsteppingKernel 10 1 1 = -5 := by
  simp [backsteppingKernel_diag]; norm_num

example : inverseBacksteppingKernel 10 1 1 = 5 := by
  rw [(inverseBacksteppingKernel_solves_goursat 10 1 1).2]; norm_num

example : ∃ e : C(Icc (0 : ℝ) 1, ℝ) ≃L[ℝ] C(Icc (0 : ℝ) 1, ℝ),
    ‖(e.symm : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ))‖ ≤ Real.exp 1 := by
  obtain ⟨e, _, hbnd⟩ := volterra_one_sub_invertible (fun x y ↦ x - y)
    (continuous_fst.sub continuous_snd) zero_le_one
    (fun x hx y hy ↦ abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
  exact ⟨e, hbnd⟩

example : ∫ x in (0 : ℝ)..1, x ^ 2 ≤ (1 / 2 : ℝ) * ∫ _x in (0 : ℝ)..1, (1 : ℝ) ^ 2 :=
  poincare_1d_zero_left (fun x _ ↦ hasDerivAt_id' x) continuousOn_const rfl
