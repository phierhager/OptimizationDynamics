/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/FirstOrder/BlockCoordinateDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026t]).
Changes: use the existing supporting-hyperplane inequality and ordinary Fermat calculus
rather than introducing a second directional-slope or variational-inequality interface.
-/

module

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv

/-! # Derivative invariance along flat convex segments -/

@[expose] public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Flat-segment derivative invariance.** A globally convex real function with equal
values at two endpoints and their midpoint has equal derivatives at the endpoints,
provided it is differentiable at those three points.
This differs from [paperlib2026t] by reusing the existing supporting-hyperplane theorem
and deriving a global minimum after subtracting that hyperplane, then applying Fermat. -/
@[main_result, cite paperlib2026t (relation := adapted)]
theorem ConvexOn.fderiv_eq_of_eq_midpoint {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    {a b : E} (ha : DifferentiableAt ℝ F a) (hb : DifferentiableAt ℝ F b)
    (hm : DifferentiableAt ℝ F ((1 / 2 : ℝ) • (a + b)))
    (hab : F a = F b) (hmval : F ((1 / 2 : ℝ) • (a + b)) = F a) :
    fderiv ℝ F a = fderiv ℝ F b := by
  let c := (1 / 2 : ℝ) • (a + b)
  let D := fderiv ℝ F c
  have hval : F c = F a := hmval
  have hca := hF.fderiv_apply_sub_le (mem_univ c) (mem_univ a) hm.hasFDerivAt
  have hcb := hF.fderiv_apply_sub_le (mem_univ c) (mem_univ b) hm.hasFDerivAt
  change D (a - c) ≤ F a - F c at hca
  change D (b - c) ≤ F b - F c at hcb
  rw [hval, sub_self] at hca
  rw [hval, ← hab, sub_self] at hcb
  have hsum : D (a - c) + D (b - c) = 0 := by
    rw [← map_add]
    have hz : a - c + (b - c) = 0 := by dsimp only [c]; module
    rw [hz, map_zero]
  have hDa : D (a - c) = 0 := by linarith
  have hDb : D (b - c) = 0 := by linarith
  have heq : ∀ y : E, DifferentiableAt ℝ F y → F y = F c →
      D (y - c) = 0 → fderiv ℝ F y = D := by
    intro y hy hyv hDy
    let G : E → ℝ := fun z ↦ F z - (D z - D c)
    have hmin : IsLocalMin G y := Eventually.of_forall fun z ↦ by
      have hs := hF.fderiv_apply_sub_le (mem_univ c) (mem_univ z) hm.hasFDerivAt
      change D (z - c) ≤ F z - F c at hs
      change F y - (D y - D c) ≤ F z - (D z - D c)
      have hDy' : D y - D c = 0 := by simpa only [map_sub] using hDy
      have hs' : D z - D c ≤ F z - F c := by simpa only [map_sub] using hs
      rw [hDy', sub_zero, hyv]
      linarith
    have hG := hy.hasFDerivAt.sub (D.hasFDerivAt.sub_const (D c))
    exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero hG)
  exact (heq a ha hval.symm hDa).trans (heq b hb (hab.symm.trans hval.symm) hDb).symm
