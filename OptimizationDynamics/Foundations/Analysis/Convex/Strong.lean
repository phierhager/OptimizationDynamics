/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv

/-!
# Quadratic growth of strongly convex functions
-/

public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : E → ℝ} {μ : ℝ} {u x : E}

/-- A minimizer of a strongly convex function satisfies quadratic growth,
including at the boundary of the convex feasible set. -/
theorem StrongConvexOn.quadratic_growth_of_isMinOn (hf : StrongConvexOn s μ f)
    (hu : u ∈ s) (hx : x ∈ s) (hmin : IsMinOn f s u) :
    μ / 2 * ‖x - u‖ ^ 2 ≤ f x - f u := by
  let G (t : ℝ) := μ / 2 * (1 - t) * ‖x - u‖ ^ 2
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (μ / 2 * ‖x - u‖ ^ 2)) := by
    have hc : Continuous G := by dsimp [G]; fun_prop
    have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hc.continuousAt.continuousWithinAt.tendsto
    simpa [G] using hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hv := hf.1 hu hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hc := hf.2 hu hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hh : f u ≤ f ((1 - t) • u + t • x) := hmin hv
  change f ((1 - t) • u + t • x) ≤
    (1 - t) * f u + t * f x - (1 - t) * t * (μ / 2 * ‖u - x‖ ^ 2) at hc
  rw [norm_sub_rev u x] at hc
  apply le_of_mul_le_mul_left _ ht.1
  dsimp [G]
  nlinarith only [hc, hh]

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C : Set H} {g : H → ℝ} {a b F : H}

/-- A differentiable strongly convex function lies above its quadratic first-order model. -/
theorem StrongConvexOn.inner_sub_add_sq_le (hg : StrongConvexOn C μ g)
    (ha : a ∈ C) (hb : b ∈ C) (hD : HasFDerivAt g (innerSL ℝ F) a) :
    ⟪F, b - a⟫_ℝ + μ / 2 * ‖b - a‖ ^ 2 ≤ g b - g a := by
  have hd := hD.sub ((hasStrictFDerivAt_norm_sq a).hasFDerivAt.const_smul (μ / 2))
  have ht := (strongConvexOn_iff_convex.mp hg).fderiv_apply_sub_le ha hb hd
  simp only [sub_apply, two_smul, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    inner_sub_right, real_inner_self_eq_norm_sq] at ht
  rw [norm_sub_sq_real, real_inner_comm a b, inner_sub_right]
  nlinarith only [ht]
