/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Newton's method for a differentiable equation

The derivative is a bounded invertible linear map at each evaluation point.
The local quadratic estimate uses a Lipschitz derivative and a bound on the
inverse derivative at the evaluation point.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Newton's step for the equation `f x = 0` with derivative `D`. -/
def newtonStep (f : E → Y) (D : E → E ≃L[ℝ] Y) (x : E) : E :=
  x - (D x).symm (f x)

/-- A zero is a fixed point of the Newton map, and conversely. -/
theorem newtonStep_eq_self_iff {f : E → Y} {D : E → E ≃L[ℝ] Y} {x : E} :
    newtonStep f D x = x ↔ f x = 0 := by
  rw [newtonStep, sub_eq_self]
  exact ⟨fun h ↦ (D x).symm.injective (h.trans (map_zero (D x).symm).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Newton's quadratic error estimate on a convex set. This differs from [nocedal2006],
    Theorem 3.5, by using a uniform derivative bound along the segment for a general equation
    and hence a coefficient `B L` for inverse bound `B` and derivative Lipschitz constant `L`. -/
@[main_result, cite nocedal2006 "Theorem 3.5, local Newton error" (relation := adapted)]
theorem newtonStep_quadraticErrorBound {f : E → Y} {D : E → E ≃L[ℝ] Y} {s : Set E}
    {L : NNReal} {B : ℝ} (hs : Convex ℝ s) {x p : E} (hx : x ∈ s) (hp : p ∈ s) (hzero : f p = 0)
    (hD : ∀ z ∈ s, HasFDerivAt f (D z : E →L[ℝ] Y) z)
    (hL : LipschitzOnWith L (fun z ↦ (D z : E →L[ℝ] Y)) s)
    (hB : ‖((D x).symm : Y →L[ℝ] E)‖ ≤ B) :
    ‖newtonStep f D x - p‖ ≤ B * (L : ℝ) * ‖x - p‖ ^ 2 := by
  let r := fun z ↦ f z - f x - D x (z - x)
  have hd (z : E) (hz : z ∈ segment ℝ x p) :
      HasFDerivWithinAt r ((D z : E →L[ℝ] Y) - (D x : E →L[ℝ] Y)) (segment ℝ x p) z := by
    have hl : HasFDerivAt (fun y ↦ D x (y - x)) (D x : E →L[ℝ] Y) z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id,
        ContinuousLinearEquiv.coe_coe] using
        (D x : E →L[ℝ] Y).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (((hD z (hs.segment_subset hx hp hz)).sub_const (f x)).sub hl).hasFDerivWithinAt
  have hbound (z : E) (hz : z ∈ segment ℝ x p) :
      ‖(D z : E →L[ℝ] Y) - (D x : E →L[ℝ] Y)‖ ≤ (L : ℝ) * ‖p - x‖ := by
    have h := hL.dist_le_mul z (hs.segment_subset hx hp hz) x hx
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.coe_nonneg)
  have hr := (convex_segment x p).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbound
    (left_mem_segment ℝ x p) (right_mem_segment ℝ x p)
  have hrx : r x = 0 := by simp [r]
  rw [hrx, sub_zero, mul_assoc, ← pow_two] at hr
  have heq : newtonStep f D x - p = (D x).symm (r p) := by
    dsimp [newtonStep, r]
    rw [hzero, zero_sub, map_sub, map_neg, ContinuousLinearEquiv.symm_apply_apply]
    abel
  rw [heq, norm_sub_rev x p]
  calc
    _ ≤ ‖((D x).symm : Y →L[ℝ] E)‖ * ‖r p‖ := ((D x).symm : Y →L[ℝ] E).le_opNorm _
    _ ≤ B * ((L : ℝ) * ‖p - x‖ ^ 2) := mul_le_mul hB hr (norm_nonneg _) ((norm_nonneg _).trans hB)
    _ = _ := by ring

@[deprecated (since := "2026-12-13")]
alias norm_newtonStep_sub_le_sq := OptimizationDynamics.newtonStep_quadraticErrorBound

end OptimizationDynamics
