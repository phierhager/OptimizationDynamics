/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Mul
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Convex subdifferentials and differentiable perturbations

The convex subdifferential of a sum with a differentiable convex term is a
translation of the original subdifferential. Both functions use the same
convex effective domain, so the rule also applies at its boundary.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set H} {f g : H → ℝ} {D u x : H}

/-- The subdifferential sum rule for a smooth convex perturbation on a shared convex domain.
    This is the differentiable-summand case of the convex sum rule of [rockafellar1970b]. -/
@[main_result, cite rockafellar1970b "Section 23, subdifferential sum rule"
  (relation := specializes)]
theorem mem_subdifferentialOn_add_iff (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hD : HasFDerivAt g (innerSL ℝ D) x) :
    u ∈ subdifferentialOn (fun z ↦ f z + g z) s x ↔ u - D ∈ subdifferentialOn f s x := by
  constructor
  · rintro ⟨hx, hsub⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    let d := y - x
    let line := fun t : ℝ ↦ x + t • d
    have hl : HasDerivAt line d 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    have hline : HasDerivAt (fun t ↦ g (line t)) ⟪D, d⟫_ℝ 0 := by
      have hd : HasFDerivAt g (innerSL ℝ D) (line 0) := by simpa [line] using hD
      exact hd.comp_hasDerivAt 0 hl
    have hlim : Tendsto (fun t : ℝ ↦ (g (line t) - g x) / t) (𝓝[>] 0) (𝓝 ⟪D, d⟫_ℝ) := by
      simpa [line, div_eq_inv_mul] using hline.tendsto_slope_zero_right
    have hineq : f x + ⟪u, d⟫_ℝ - f y ≤ ⟪D, d⟫_ℝ := by
      apply ge_of_tendsto hlim
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 1 :=
        (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
      filter_upwards [ht] with t ht
      rw [le_div_iff₀ ht.1]
      have hrepr : line t = (1 - t) • x + t • y := by dsimp [line, d]; module
      have ht₁ := sub_nonneg.mpr ht.2
      have hmem : line t ∈ s := hrepr.symm ▸ hf.1 hx hy ht₁ ht.1.le (sub_add_cancel _ _)
      have hconv := hf.2 hx hy ht₁ ht.1.le (sub_add_cancel _ _)
      rw [← hrepr] at hconv
      have h := hsub (line t) hmem
      change f x + g x + ⟪u, line t - x⟫_ℝ ≤ f (line t) + g (line t) at h
      rw [show line t - x = t • d by dsimp [line]; abel, real_inner_smul_right] at h
      simp only [smul_eq_mul] at hconv
      nlinarith only [h, hconv]
    rw [inner_sub_left]
    linarith only [hineq]
  · rintro ⟨hx, hsub⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have h := hsub y hy
    have ht := hg.fderiv_apply_sub_le hx hy hD
    rw [inner_sub_left] at h
    rw [innerSL_apply_apply] at ht
    change f x + g x + ⟪u, y - x⟫_ℝ ≤ f y + g y
    linarith only [h, ht]

/-- Minimizing a smooth convex perturbation of `f` is equivalent to balancing the smooth
    gradient with a subgradient of `f`. -/
theorem isMinOn_add_iff_neg_mem_subdifferentialOn (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g)
    (hD : HasFDerivAt g (innerSL ℝ D) x) (hx : x ∈ s) :
    IsMinOn (fun z ↦ f z + g z) s x ↔ -D ∈ subdifferentialOn f s x := by
  rw [← zero_sub D, ← mem_subdifferentialOn_add_iff hf hg hD]
  simp only [subdifferentialOn, mem_ofPred_eq, hx, true_and, inner_zero_left, add_zero]
  rfl

/-- A convex function differentiable at an unconstrained point has just its gradient as a
    subgradient there. -/
theorem subdifferentialOn_univ_eq_singleton_of_hasFDerivAt (hf : ConvexOn ℝ univ f)
    (hD : HasFDerivAt f (innerSL ℝ D) x) : subdifferentialOn f univ x = {D} := by
  ext u
  have h := mem_subdifferentialOn_add_iff (convexOn_const 0 (convex_univ (𝕜 := ℝ))) hf hD (u := u)
  simp only [zero_add] at h
  rw [h, mem_singleton_iff]
  constructor
  · intro hm
    have hq := hm.2 (x + (u - D)) (mem_univ _)
    change (0 : ℝ) + ⟪u - D, x + (u - D) - x⟫_ℝ ≤ 0 at hq
    rw [zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq (sq_nonneg _))))
  · rintro rfl
    simp [subdifferentialOn]

/-- The subdifferential of an m-strongly convex objective is m-strongly monotone. -/
theorem isStronglyMonotone_subdifferentialOn_of_strongConvexOn {m : ℝ}
    (hm : 0 ≤ m) (hf : StrongConvexOn s m f) : (subdifferentialOn f s).IsStronglyMonotone m := by
  intro x y u v hu hv
  let g : H → ℝ := fun z ↦ m / 2 * ‖z‖ ^ 2
  let f₀ : H → ℝ := fun z ↦ f z - g z
  have hf₀ : ConvexOn ℝ s f₀ := strongConvexOn_iff_convex.mp hf
  have hg : ConvexOn ℝ s g :=
    ((convexOn_norm hf₀.1).pow (fun {_} _ ↦ norm_nonneg _) 2).smul (div_nonneg hm zero_le_two)
  have hd (z : H) : HasFDerivAt g (innerSL ℝ (m • z)) z := by
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (m / 2)
    convert h using 1
    ext w
    simp only [innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
    ring
  have heq : (fun z ↦ f₀ z + g z) = f := by funext z; exact sub_add_cancel _ _
  have hsub {z w : H} (hw : w ∈ subdifferentialOn f s z) :
      w - m • z ∈ subdifferentialOn f₀ s z :=
    (mem_subdifferentialOn_add_iff hf₀ hg (hd z)).mp (heq ▸ hw)
  have h := isMonotone_subdifferentialOn f₀ s (hsub hu) (hsub hv)
  rw [show (u - m • x) - (v - m • y) = (u - v) - m • (x - y) by module,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  linarith

/-- Strong convexity and stationarity supply the coercivity used by the stochastic
gradient rate. -/
theorem gradient_coercive_of_strongConvexOn {f : H → ℝ} {F : H → H} {p : H} {κ : ℝ}
    (hκ : 0 ≤ κ) (hf : StrongConvexOn univ κ f)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hp : F p = 0) :
    ∀ z, κ * ‖z - p‖ ^ 2 ≤ ⟪F z, z - p⟫_ℝ := by
  have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hκ)
  have hmem (z : H) : F z ∈ subdifferentialOn f univ z := by
    rw [subdifferentialOn_univ_eq_singleton_of_hasFDerivAt hconv (hF z), mem_singleton_iff]
  intro z
  have h := isStronglyMonotone_subdifferentialOn_of_strongConvexOn hκ hf (hmem z) (hmem p)
  rwa [hp, sub_zero] at h

end OptimizationDynamics.Prox

namespace OptimizationDynamics

export Prox (mem_subdifferentialOn_add_iff isMinOn_add_iff_neg_mem_subdifferentialOn
  subdifferentialOn_univ_eq_singleton_of_hasFDerivAt
  isStronglyMonotone_subdifferentialOn_of_strongConvexOn gradient_coercive_of_strongConvexOn)

end OptimizationDynamics
