/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanOn
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
/-!
# Bregman calculus for differentiable potentials

Strict positivity and the dual-trajectory derivative formula on real normed
spaces. The potential-based formula agrees with `BregmanRegularizerOn.divergence`
for a differentiable convex potential on its open convex domain.
-/

@[expose] public section

namespace OptimizationDynamics

open Set Filter
open scoped Topology


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Bregman divergence with the supporting linear map taken at `y`. -/
noncomputable def bregmanDivergence (H : X → ℝ) (x y : X) : ℝ :=
  H x - H y - fderiv ℝ H y (x - y)

/-- Strict convexity gives strict positivity away from the base point. -/
theorem bregman_pos {U : Set X} {H : X → ℝ} (hH : StrictConvexOn ℝ U H)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hdy : DifferentiableAt ℝ H y)
    (hxy : x ≠ y) : 0 < bregmanDivergence H x y := by
  let g : ℝ →ᵃ[ℝ] X := AffineMap.lineMap y x
  have hg (t : ℝ) : g t = t • (x - y) + y := AffineMap.lineMap_apply y x t
  have hg0 : g 0 = y := AffineMap.lineMap_apply_zero y x
  have hdg : HasDerivAt g (x - y) 0 := by
    simp only [show (g : ℝ → X) = (fun t ↦ t • (x - y) + y) from funext hg]
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (x-y)).add_const y
  have hd : HasDerivAt (H ∘ g) (fderiv ℝ H y (x - y)) 0 :=
    (show HasFDerivAt H (fderiv ℝ H y) (g 0) by
      rw [hg0]; exact hdy.hasFDerivAt).comp_hasDerivAt 0 hdg
  have hgconv := hH.convexOn.comp_affineMap g
  have hmid : (1 / 2 : ℝ) ∈ g ⁻¹' U := hH.1.lineMap_mem hy hx (by constructor <;> norm_num)
  have hy' : (0 : ℝ) ∈ g ⁻¹' U := by simpa [hg0] using hy
  have hsec := hgconv.le_slope_of_hasDerivAt hy' hmid (show (0 : ℝ) < 1 / 2 by norm_num) hd
  rw [slope_def_field] at hsec
  simp only [sub_zero, Function.comp_apply, hg0] at hsec
  have hj : H ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) <
      (1 / 2 : ℝ) • H y + (1 / 2 : ℝ) • H x :=
    hH.2 hy hx hxy.symm (by norm_num) (by norm_num) (by norm_num)
  have hmid' : g (1 / 2) = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x := by
    rw [show g (1 / 2) = (1 - 1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x from
      AffineMap.lineMap_apply_module _ _ _]
    norm_num
  rw [hmid'] at hsec
  simp only [smul_eq_mul] at hj
  unfold bregmanDivergence
  linarith

/-- The diagonal is exactly the zero set of the Bregman divergence. -/
theorem bregman_nonneg_and_eq_zero {U : Set X} {H : X → ℝ} (hH : StrictConvexOn ℝ U H)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hdy : DifferentiableAt ℝ H y) :
    0 ≤ bregmanDivergence H x y ∧ (bregmanDivergence H x y = 0 ↔ x = y) := by
  by_cases h : x = y
  · subst x
    simp [bregmanDivergence]
  · have hp := bregman_pos hH hx hy hdy h
    simp [hp.ne', h, hp.le]

/-- The terms involving the primal velocity cancel in the derivative. -/
theorem bregman_hasDerivAt {H : X → ℝ} {β : ℝ → X} {t : ℝ}
    {v : X} {F : X →L[ℝ] ℝ} (xstar : X)
    (hH : DifferentiableAt ℝ H (β t)) (hβ : HasDerivAt β v t)
    (hdual : HasDerivAt (fun s ↦ fderiv ℝ H (β s)) F t) :
    HasDerivAt (fun s ↦ bregmanDivergence H xstar (β s)) (F (β t - xstar)) t := by
  have h₁ := hH.hasFDerivAt.comp_hasDerivAt t hβ
  have h₂ := hdual.clm_apply ((hasDerivAt_const t xstar).sub hβ)
  have heq : -(fderiv ℝ H (β t)) v -
      (F (xstar - β t) + fderiv ℝ H (β t) (-v)) = F (β t - xstar) := by
    simp only [map_neg, map_sub]
    ring
  have hd := ((hasDerivAt_const t (H xstar)).sub h₁).sub h₂
  change HasDerivAt (fun s ↦ bregmanDivergence H xstar (β s)) _ t at hd
  simpa only [Pi.sub_apply, zero_sub, heq] using hd


/-- A differentiable convex potential yields the existing set-relative regularizer. -/
noncomputable def BregmanRegularizerOn.ofDifferentiableConvex {U : Set X} {H : X → ℝ}
    (hU : IsOpen U) (hc : ConvexOn ℝ U H) (hH : DifferentiableOn ℝ H U) :
    BregmanRegularizerOn X U U where
  potential := H
  gradient := fderiv ℝ H
  divergence_nonneg' {x} hx {y} hy := by
    have hd := (hH y hy).differentiableAt (hU.mem_nhds hy)
    have h := hc.fderiv_apply_sub_le hy hx hd.hasFDerivAt
    exact sub_nonneg.mpr h

@[simp]
theorem BregmanRegularizerOn.ofDifferentiableConvex_divergence
    {U : Set X} {H : X → ℝ} (hU : IsOpen U) (hc : ConvexOn ℝ U H)
    (hH : DifferentiableOn ℝ H U) (x y : X) :
    (BregmanRegularizerOn.ofDifferentiableConvex hU hc hH).divergence x y =
      bregmanDivergence H x y := rfl

end OptimizationDynamics
