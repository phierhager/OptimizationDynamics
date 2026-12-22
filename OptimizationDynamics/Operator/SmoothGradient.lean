/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Smooth convex gradients

The descent lemma bounds the quadratic error of the tangent model. For a convex
function on the whole Hilbert space, applying the bound to a linear tilt and
interchanging the two points proves the Baillon–Haddad cocoercivity inequality.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {F : H → H} {s : Set H} {L : NNReal} {x y : H}

/-- **Descent lemma.** The quadratic upper model holds along every segment in the
convex set on which the gradient is `L`-Lipschitz.
See [bauschke2017] for the Lipschitz-gradient estimate. -/
@[main_result, cite bauschke2017 "Descent lemma for Lipschitz gradients" (relation := exact)]
theorem descentLemma_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {F : E → StrongDual ℝ E}
    {s : Set E} {x y : E} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hF : ∀ x ∈ s, HasFDerivAt f (F x) x)
    (hL : LipschitzOnWith L F s) :
    f y ≤ f x + F x (y - x) + (L : ℝ) * ‖y - x‖ ^ 2 / 2 := by
  let d := y - x
  let z := fun t : ℝ ↦ x + t • d
  let Q := fun t : ℝ ↦ f (z t) - t * F x d - (L : ℝ) * ‖d‖ ^ 2 / 2 * t ^ 2
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ s := by
    rw [show z t = (1 - t) • x + t • y by dsimp [z, d]; module]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt Q ((F (z t) - F x) d - (L : ℝ) * ‖d‖ ^ 2 * t) t := by
    have hd : HasDerivAt z d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hcomp := (hF _ (hz t ht)).comp_hasDerivAt t hd
    have hlin := (hasDerivAt_id' t).mul_const (F x d)
    have hquad := (hasDerivAt_pow 2 t).const_mul ((L : ℝ) * ‖d‖ ^ 2 / 2)
    convert (hcomp.sub hlin).sub hquad using 1
    · rfl
    · simp only [sub_apply, one_mul, Nat.cast_ofNat]
      ring
  have hanti : AntitoneOn Q (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hQ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hQ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hQ t ht').deriv]
    have hlip : ‖F (z t) - F x‖ ≤ (L : ℝ) * (t * ‖d‖) := by
      have h := hL.dist_le_mul (z t) (hz t ht') x hx
      rw [dist_eq_norm, dist_eq_norm, show z t - x = t • d by dsimp [z]; abel,
        norm_smul, Real.norm_of_nonneg ht'.1] at h
      exact h
    have hf := (le_abs_self ((F (z t) - F x) d)).trans ((F (z t) - F x).le_opNorm d)
    have h := hf.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
    nlinarith only [h]
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [Q, z, zero_smul, one_smul, add_zero, zero_mul, one_mul, zero_pow two_ne_zero,
    one_pow, mul_zero, sub_zero, d] at h
  rw [show x + (y - x) = y by abel] at h
  linarith

/-- The shared derivative descent lemma along an arbitrary feasible convex combination,
with the squared length of the actual endpoint direction. -/
theorem descentLemma_fderiv_convexCombination
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {F : E → StrongDual ℝ E} {s : Set E} {x y : E}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hF : ∀ x ∈ s, HasFDerivAt f (F x) x) (hL : LipschitzOnWith L F s)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f ((1 - η) • x + η • y) ≤ f x - η * F x (x - y) +
      ((L : ℝ) * ‖x - y‖ ^ 2) / 2 * η ^ 2 := by
  let z := (1 - η) • x + η • y
  have hz : z ∈ s := hs hx hy (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 η)
  have hq := descentLemma_fderiv hs hx hz hF hL
  have hz_sub : z - x = η • (y - x) := by dsimp [z]; module
  have hnorm : ‖z - x‖ ^ 2 = η ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hz_sub, norm_smul, Real.norm_of_nonneg hη.1, mul_pow, norm_sub_rev]
  have hlin : F x (z - x) = -η * F x (x - y) := by
    rw [hz_sub, map_smul, smul_eq_mul, map_sub, map_sub]
    ring
  change f z ≤ _ at hq ⊢
  rw [hlin, hnorm] at hq
  convert hq using 1
  ring

/-- The descent lemma of [bauschke2017], in terms of gradient vectors in a
real inner product space. -/
@[main_result, cite bauschke2017 "Descent lemma for Lipschitz gradients" (relation := exact)]
theorem descentLemma (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hF : ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzOnWith L F s) :
    f y ≤ f x + ⟪F x, y - x⟫_ℝ + (L : ℝ) * ‖y - x‖ ^ 2 / 2 := by
  refine descentLemma_fderiv hs hx hy hF
    (LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_)
  rw [dist_eq_norm, ← map_sub, innerSL_apply_norm, ← dist_eq_norm]
  exact hL.dist_le_mul u hu v hv

/-- A convex tangent model and a global quadratic upper model imply the strengthened
interpolation inequality. Using the upper model directly is useful after subtracting curvature. -/
theorem sq_gradient_sub_le_linearization_of_upper (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hLpos : 0 < (L : ℝ))
    (hupper : ∀ u v, f v ≤ f u + ⟪F u, v - u⟫_ℝ + (L : ℝ) * ‖v - u‖ ^ 2 / 2)
    (x y : H) :
    (L : ℝ)⁻¹ * ‖F y - F x‖ ^ 2 / 2 ≤ f y - f x - ⟪F x, y - x⟫_ℝ := by
  let d := F y - F x
  let z := y - (L : ℝ)⁻¹ • d
  have h₁ := hf.fderiv_apply_sub_le (mem_univ x) (mem_univ z) (hF x)
  have h₂ := hupper y z
  have hz : z - y = -((L : ℝ)⁻¹ • d) := by dsimp [z]; abel
  have hzy : ⟪F y - F x, z - y⟫_ℝ = -(L : ℝ)⁻¹ * ‖d‖ ^ 2 := by
    rw [hz, inner_neg_right, real_inner_smul_right]
    change -((L : ℝ)⁻¹ * ⟪d, d⟫_ℝ) = _
    rw [real_inner_self_eq_norm_sq, neg_mul]
  have hcost : (L : ℝ) * ‖z - y‖ ^ 2 / 2 = (L : ℝ)⁻¹ * ‖d‖ ^ 2 / 2 := by
    rw [hz, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr L.coe_nonneg), mul_pow]
    field_simp [hLpos.ne']
  rw [hcost] at h₂
  rw [show z - x = (z - y) + (y - x) by abel, innerSL_apply_apply, inner_add_right] at h₁
  rw [inner_sub_left] at hzy
  linarith

/-- **Smooth convex interpolation inequality.** Function values and gradients of a globally
convex, `L`-smooth function satisfy the pairwise inequality in [taylor2017], Theorem 4, with
strong-convexity parameter zero. -/
@[cite taylor2017 "Theorem 4, μ = 0, necessity" (relation := specializes)]
theorem smoothConvex_interpolationInequality (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hLpos : 0 < (L : ℝ)) (x y : H) :
    (L : ℝ)⁻¹ * ‖F y - F x‖ ^ 2 / 2 ≤ f y - f x - ⟪F x, y - x⟫_ℝ := by
  exact sq_gradient_sub_le_linearization_of_upper hf hF hLpos
    (fun u v ↦ descentLemma convex_univ (mem_univ u) (mem_univ v)
      (fun z _ ↦ hF z) hL.lipschitzOnWith) x y

/-- **Baillon–Haddad.** The gradient of an everywhere differentiable convex
function with positive Lipschitz constant `L` is `1/L`-cocoercive.
This is the formulation of [bauschke2010], Theorem 1.1. -/
@[main_result, cite bauschke2010 "Theorem 1.1" (relation := exact)]
theorem isCocoerciveOn_of_convexOn_of_lipschitz_gradient (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hLpos : 0 < (L : ℝ)) : IsCocoerciveOn (L : ℝ)⁻¹ (fun x ↦ innerSL ℝ (F x)) univ := by
  rw [isCocoerciveOn_innerSL_iff]
  intro x _ y _
  have h₁ := smoothConvex_interpolationInequality hf hF hL hLpos x y
  have h₂ := smoothConvex_interpolationInequality hf hF hL hLpos y x
  rw [norm_sub_rev (F y), ← neg_sub x y, inner_neg_right] at h₁
  rw [inner_sub_left]
  linarith

alias baillonHaddad := isCocoerciveOn_of_convexOn_of_lipschitz_gradient


@[deprecated (since := "2026-12-13")]
alias sq_gradient_sub_le_linearization := smoothConvex_interpolationInequality

@[deprecated (since := "2026-12-13")]
alias le_fderiv_linearization_add_sq_of_lipschitzOn := OptimizationDynamics.descentLemma_fderiv

@[deprecated (since := "2026-12-13")]
alias le_linearization_add_sq_of_lipschitzOn := OptimizationDynamics.descentLemma

end OptimizationDynamics
