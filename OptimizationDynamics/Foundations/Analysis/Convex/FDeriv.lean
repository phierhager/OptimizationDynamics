/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-order conditions for convex functions on normed spaces

For a function `f : E → ℝ` on a real normed space with Fréchet derivative `f'` at `x`:

* `ConvexOn.fderiv_apply_sub_le`: if `f` is convex on `s ∋ x, y`, then
  `f' (y - x) ≤ f y - f x` (the graph lies above the tangent hyperplane).
* `IsMinOn.fderiv_apply_sub_nonneg`: if `x` minimizes `f` over a convex `s`, then
  `0 ≤ f' (y - x)` for all `y ∈ s` (first-order necessary condition).
* `ConvexOn.isMinOn_iff_fderiv_apply_sub_nonneg`: for convex `f` the two coincide.

Mathlib has the one-dimensional versions (`Mathlib.Analysis.Convex.Deriv`) and Fermat's theorem
on tangent cones (`IsLocalMinOn.hasFDerivWithinAt_nonneg`); this file provides the normed-space
forms used for variational inequalities. Intended for upstreaming.
-/

@[expose] public section

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ}
  {f' : StrongDual ℝ E} {x y : E}

/-- A convex function lies above its tangent hyperplanes: if `f` is convex on `s`, `x y ∈ s` and
`f` has derivative `f'` at `x`, then `f' (y - x) ≤ f y - f x`. -/
theorem ConvexOn.fderiv_apply_sub_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : HasFDerivAt f f' x) : f' (y - x) ≤ f y - f x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (f' (y - x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ x + t • (y - x)) 0 (by simpa using hfx) hline
  refine le_of_tendsto hφ.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hc := hf.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hpt, smul_eq_mul, smul_eq_mul] at hc
  rw [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ ht.1]
  linarith

/-- **First-order necessary condition.** If `x ∈ s` minimizes `f` over the convex set `s` and `f`
has derivative `f'` at `x`, then `0 ≤ f' (y - x)` for all `y ∈ s`. -/
theorem IsMinOn.fderiv_apply_sub_nonneg (h : IsMinOn f s x) (hs : Convex ℝ s) (hx : x ∈ s)
    (hy : y ∈ s) (hfx : HasFDerivAt f f' x) : 0 ≤ f' (y - x) :=
  h.isLocalMinOn.hasFDerivWithinAt_nonneg hfx.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hx hy))

/-- For a convex function on a convex set, `x` is a minimizer if and only if it satisfies the
first-order condition `0 ≤ f' (y - x)` for all `y ∈ s`. -/
theorem ConvexOn.isMinOn_iff_fderiv_apply_sub_nonneg (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hfx : HasFDerivAt f f' x) : IsMinOn f s x ↔ ∀ y ∈ s, 0 ≤ f' (y - x) := by
  refine ⟨fun h y hy ↦ h.fderiv_apply_sub_nonneg hf.1 hx hy hfx, fun h y hy ↦ ?_⟩
  have := hf.fderiv_apply_sub_le hx hy hfx
  have := h y hy
  change f x ≤ f y
  linarith
