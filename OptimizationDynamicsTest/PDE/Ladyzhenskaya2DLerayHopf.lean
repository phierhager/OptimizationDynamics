/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf
import OptimizationDynamics.Meta.Provenance

/-! # Tests for unconditional 2D Ladyzhenskaya inequality and Leray–Hopf compactness -/

open Set OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf

example :
    (1 : ℝ) ^ 2 ≤
      2 * Real.sqrt ((∫ s in (0 : ℝ)..1, s ^ 2) * (∫ _s in (0 : ℝ)..1, (1 : ℝ) ^ 2)) :=
  sup_sq_le_two_l2_deriv_1d (a := 0) (b := 1) (by norm_num)
    (fun s _ ↦ hasDerivAt_id s) continuousOn_const rfl 1 ⟨by norm_num, le_rfl⟩

example :
    ∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, (x * y) ^ 4) ≤
      2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (x * y) ^ 2) *
        ((∫ y in (0 : ℝ)..1, ∫ _x in (0 : ℝ)..1, y ^ 2) +
         (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..1, x ^ 2)) :=
  ladyzhenskaya_2d_dirichlet_box (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1)
    (by norm_num) (by norm_num)
    (fun y _ x _ ↦ ((hasDerivAt_id x).mul_const y).congr_deriv (by ring))
    (fun x _ y _ ↦ ((hasDerivAt_id y).const_mul x).congr_deriv (by ring))
    (continuous_fst.mul continuous_snd).continuousOn
    continuous_snd.continuousOn
    continuous_fst.continuousOn
    (fun _ _ ↦ by ring)
    (fun _ _ ↦ by ring)
