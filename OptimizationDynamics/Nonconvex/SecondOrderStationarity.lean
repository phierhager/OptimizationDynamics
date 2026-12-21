/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Necessary and Sufficient Optimality Conditions

This module formalizes second-order stationarity for smooth unconstrained and constrained
nonlinear programs on real Hilbert spaces (`[nocedal2006]`):

1. Second-order Taylor upper and lower bounds along line segments via twice Fréchet
   differentiability (`taylor_second_order_lower`, `taylor_second_order_upper`).
2. Unconstrained second-order necessary (`secondOrder_necessary_unconstrained`) and
   strict coercive sufficient (`secondOrder_sufficient_unconstrained`) optimality conditions.
3. Constrained KKT second-order necessary condition along feasible arcs
   (`secondOrder_kkt_necessary`) and strict second-order KKT sufficiency over the critical cone in
   finite dimensions (`secondOrder_kkt_sufficient`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section SecondOrderTaylor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ D, HasDerivAt φ (φ' t) t) (hnn : ∀ t ∈ D, 0 ≤ φ' t) : MonotoneOn φ D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (interior_subset ht))

private lemma line_hasDerivAt_grad {f : H → ℝ} {g : H → H} {x d : H} {t : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ (g (x + t • d))) (x + t • d)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪g (x + t • d), d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • d) ((1 : ℝ) • d) t :=
      (hasDerivAt_id t).smul_const d
    simpa only [one_smul] using hsm.const_add x
  have hcomp := hf.comp_hasDerivAt t hline
  convert hcomp using 2 <;> simp [innerSL_apply_apply]

private lemma line_hasDerivAt_hess {g : H → H} {B : H → H →L[ℝ] H} {x d : H} {t : ℝ}
    (hg : HasFDerivAt g (B (x + t • d)) (x + t • d)) :
    HasDerivAt (fun s : ℝ ↦ ⟪g (x + s • d), d⟫_ℝ) ⟪B (x + t • d) d, d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • d) ((1 : ℝ) • d) t :=
      (hasDerivAt_id t).smul_const d
    simpa only [one_smul] using hsm.const_add x
  have hg_line : HasDerivAt (fun s : ℝ ↦ g (x + s • d)) (B (x + t • d) d) t :=
    hg.comp_hasDerivAt t hline
  have hinner : HasFDerivAt (fun v : H ↦ ⟪v, d⟫_ℝ) (innerSL ℝ d) (g (x + t • d)) := by
    have heq : (fun v : H ↦ ⟪v, d⟫_ℝ) = (innerSL ℝ d : H → ℝ) := by
      ext v
      simp [real_inner_comm]
    rw [heq]
    exact (innerSL ℝ d).hasFDerivAt
  have hcomp := hinner.comp_hasDerivAt t hg_line
  convert hcomp using 2 <;> simp [innerSL_apply_apply, real_inner_comm]

/-- Second-order Taylor lower bound along a segment `[x, x + T • d]` (`0 ≤ T`). -/
theorem taylor_second_order_lower {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x d : H} {T C₁ : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasFDerivAt f (innerSL ℝ (g (x + t • d))) (x + t • d))
    (hg : ∀ t ∈ Icc 0 T, HasFDerivAt g (B (x + t • d)) (x + t • d))
    (hcurv : ∀ t ∈ Icc 0 T, C₁ ≤ ⟪B (x + t • d) d, d⟫_ℝ) :
    f x + T * ⟪g x, d⟫_ℝ + (C₁ / 2) * T ^ 2 ≤ f (x + T • d) := by
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • d) - f x - t * ⟪g x, d⟫_ℝ - (C₁ / 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • d), d⟫_ℝ - ⟪g x, d⟫_ℝ - C₁ * t
  let ψ'' : ℝ → ℝ := fun t ↦ ⟪B (x + t • d) d, d⟫_ℝ - C₁
  have hψ'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    refine ((line_hasDerivAt_hess (hg t ht)).sub (hasDerivAt_const t _)).sub
      ((hasDerivAt_id t).const_mul C₁) |>.congr_deriv ?_
    simp [ψ'']
  have hψ'_mono : MonotoneOn ψ' (Icc 0 T) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 T) hψ'_deriv
      fun t ht ↦ sub_nonneg.mpr (hcurv t ht)
  have hψ'_nn : ∀ t ∈ Icc 0 T, 0 ≤ ψ' t := by
    intro t ht
    have h0 : ψ' 0 = 0 := by simp [ψ']
    have hle := hψ'_mono ⟨le_rfl, hT⟩ ht ht.1
    linarith
  have hψ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, d⟫_ℝ) ⟪g x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, d⟫_ℝ
    have hsq : HasDerivAt (fun s : ℝ ↦ (C₁ / 2) * s ^ 2) (C₁ * t) t := by
      have h1 := (hasDerivAt_pow 2 t).const_mul (C₁ / 2)
      refine h1.congr_deriv ?_
      ring
    refine (((line_hasDerivAt_grad (hf t ht)).sub (hasDerivAt_const t (f x))).sub hlin).sub hsq
      |>.congr_deriv ?_
    simp [ψ']
  have hψ_mono : MonotoneOn ψ (Icc 0 T) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 T) hψ_deriv hψ'_nn
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hle := hψ_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  dsimp [ψ] at h0 hle
  linarith

/-- Second-order Taylor upper bound along a segment `[x, x + T • d]` (`0 ≤ T`). -/
theorem taylor_second_order_upper {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x d : H} {T C₂ : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasFDerivAt f (innerSL ℝ (g (x + t • d))) (x + t • d))
    (hg : ∀ t ∈ Icc 0 T, HasFDerivAt g (B (x + t • d)) (x + t • d))
    (hcurv : ∀ t ∈ Icc 0 T, ⟪B (x + t • d) d, d⟫_ℝ ≤ C₂) :
    f (x + T • d) ≤ f x + T * ⟪g x, d⟫_ℝ + (C₂ / 2) * T ^ 2 := by
  have hneg : ∀ t ∈ Icc 0 T,
      HasFDerivAt (fun z ↦ -f z) (innerSL ℝ (-g (x + t • d))) (x + t • d) := by
    intro t ht
    simpa only [map_neg] using (hf t ht).fun_neg
  have hneg_g : ∀ t ∈ Icc 0 T, HasFDerivAt (fun z ↦ -g z) (-B (x + t • d)) (x + t • d) :=
    fun t ht ↦ (hg t ht).fun_neg
  have hneg_curv : ∀ t ∈ Icc 0 T, -C₂ ≤ ⟪(-B (x + t • d)) d, d⟫_ℝ := by
    intro t ht
    simp only [neg_apply, inner_neg_left]
    linarith [hcurv t ht]
  have hlo := @taylor_second_order_lower H _ _ (fun z ↦ -f z) (fun z ↦ -g z) (fun z ↦ -B z)
    x d T (-C₂) hT hneg hneg_g hneg_curv
  simp only [inner_neg_left, neg_div] at hlo
  linarith

end SecondOrderTaylor

section UnconstrainedSecondOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Second-order necessary conditions for unconstrained optimization** `[nocedal2006]`:
at a local minimizer `xStar` where `f` is `C²` with gradient `g` and continuous Hessian `B`,
both `g xStar = 0` and `0 ≤ ⟪B xStar d, d⟫_ℝ` hold for every direction `d`. -/
@[main_result,
  cite nocedal2006 "Theorem 2.2 / Theorem 2.3, unconstrained second-order necessary conditions"]
theorem secondOrder_necessary_unconstrained {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {xStar : H} {r : ℝ} (hr : 0 < r) (hmin : IsLocalMin f xStar)
    (hf : ∀ y ∈ Metric.ball xStar r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ Metric.ball xStar r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B xStar) :
    g xStar = 0 ∧ ∀ d : H, 0 ≤ ⟪B xStar d, d⟫_ℝ := by
  have hgrad_nonneg : ∀ d : H, 0 ≤ ⟪g xStar, d⟫_ℝ := by
    intro d
    by_contra hlt
    have hd_neg : ⟪g xStar, d⟫_ℝ < 0 := not_le.mp hlt
    have hline : HasDerivAt (fun t : ℝ ↦ f (xStar + t • d)) ⟪g xStar, d⟫_ℝ 0 := by
      have hf0 := hf xStar (Metric.mem_ball_self hr)
      simpa using line_hasDerivAt_grad (d := d) (t := 0) (by simpa using hf0)
    have hlim : Tendsto (fun t : ℝ ↦ (f (xStar + t • d) - f xStar) / t) (𝓝[>] 0)
        (𝓝 ⟪g xStar, d⟫_ℝ) := by
      have hs := hline.hasDerivWithinAt (s := Ioi 0)
      rw [hasDerivWithinAt_iff_tendsto_slope] at hs
      refine hs.mono_left ?_ |>.congr' ?_
      · exact nhdsWithin_mono 0 fun t ht ↦ ⟨ht, ne_of_gt ht⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp [slope, vsub_eq_sub, sub_zero, div_eq_inv_mul]
    have hmin_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f xStar ≤ f (xStar + t • d) := by
      have hmap : Tendsto (fun t : ℝ ↦ xStar + t • d) (𝓝[>] 0) (𝓝 xStar) := by
        have hcont : Continuous (fun t : ℝ ↦ xStar + t • d) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0 : xStar + (0 : ℝ) • d = xStar := by simp
        nth_rw 2 [← h0]
        exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hmap.eventually hmin
    have hratio_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (f (xStar + t • d) - f xStar) / t := by
      filter_upwards [hmin_ev, self_mem_nhdsWithin] with t ht ht0
      exact div_nonneg (sub_nonneg.mpr ht) ht0.le
    have hnonneg := ge_of_tendsto hlim hratio_nn
    linarith
  have hg0 : g xStar = 0 := by
    have h1 := hgrad_nonneg (g xStar)
    have h2 := hgrad_nonneg (-g xStar)
    rw [inner_neg_right] at h2
    have hsq : ⟪g xStar, g xStar⟫_ℝ ≤ 0 := by linarith
    exact inner_self_eq_zero.mp (le_antisymm hsq (real_inner_self_nonneg))
  refine ⟨hg0, fun d ↦ ?_⟩
  by_contra hlt
  have hcurv_neg : ⟪B xStar d, d⟫_ℝ < 0 := not_le.mp hlt
  have hd_pos : 0 < ‖d‖ := by
    by_contra h0
    have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg d))
    subst hd0
    simp at hcurv_neg
  let gap : ℝ := (-⟪B xStar d, d⟫_ℝ) / (2 * ‖d‖ ^ 2)
  have hgap_pos : 0 < gap := div_pos (neg_pos.mpr hcurv_neg) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hB_cont gap hgap_pos
  have hmin_ball : ∃ δ₂ > 0, ∀ y ∈ Metric.ball xStar δ₂, f xStar ≤ f y :=
    Metric.eventually_nhds_iff.mp hmin
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hmin_ball
  let T : ℝ := min (min r δ₁) δ₂ / (2 * ‖d‖)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hseg : ∀ t ∈ Icc 0 T, xStar + t • d ∈ Metric.ball xStar r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have ht_le : t * ‖d‖ ≤ min (min r δ₁) δ₂ / 2 := by
      have : t ≤ T := ht.2
      calc t * ‖d‖ ≤ T * ‖d‖ := mul_le_mul_of_nonneg_right this (norm_nonneg d)
        _ = min (min r δ₁) δ₂ / 2 := by dsimp [T]; field_simp [hd_pos.ne']
    have hle_r : min (min r δ₁) δ₂ / 2 < r := by
      have : min (min r δ₁) δ₂ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    exact lt_of_le_of_lt ht_le hle_r
  have hcurv_upper : ∀ t ∈ Icc 0 T, ⟪B (xStar + t • d) d, d⟫_ℝ ≤ ⟪B xStar d, d⟫_ℝ / 2 := by
    intro t ht
    have hdist : dist (xStar + t • d) xStar < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have ht_le : t * ‖d‖ ≤ min (min r δ₁) δ₂ / 2 := by
        calc t * ‖d‖ ≤ T * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
          _ = min (min r δ₁) δ₂ / 2 := by dsimp [T]; field_simp [hd_pos.ne']
      have hle_d1 : min (min r δ₁) δ₂ / 2 < δ₁ := by
        have : min (min r δ₁) δ₂ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      exact lt_of_le_of_lt ht_le hle_d1
    have hB_norm : ‖B (xStar + t • d) - B xStar‖ < gap := by
      simpa [dist_eq_norm] using hδ₁ hdist
    have hdiff : ⟪(B (xStar + t • d) - B xStar) d, d⟫_ℝ ≤ gap * ‖d‖ ^ 2 := by
      calc ⟪(B (xStar + t • d) - B xStar) d, d⟫_ℝ
          ≤ ‖(B (xStar + t • d) - B xStar) d‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (‖B (xStar + t • d) - B xStar‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ d) (norm_nonneg d)
        _ ≤ (gap * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_norm.le (norm_nonneg d))
              (norm_nonneg d)
        _ = gap * ‖d‖ ^ 2 := by ring
    have hgap_eq : gap * ‖d‖ ^ 2 = -⟪B xStar d, d⟫_ℝ / 2 := by
      dsimp [gap]; field_simp [hd_pos.ne']
    have hsub_inner : ⟪(B (xStar + t • d) - B xStar) d, d⟫_ℝ =
        ⟪B (xStar + t • d) d, d⟫_ℝ - ⟪B xStar d, d⟫_ℝ := by
      simp [sub_apply, inner_sub_left]
    linarith
  have hup := taylor_second_order_upper hT_pos.le (fun t ht ↦ hf _ (hseg t ht))
    (fun t ht ↦ hg _ (hseg t ht)) hcurv_upper
  rw [hg0, inner_zero_left, mul_zero, add_zero] at hup
  have hT_ball : xStar + T • d ∈ Metric.ball xStar δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hT_pos.le]
    have hT_eq : T * ‖d‖ = min (min r δ₁) δ₂ / 2 := by
      dsimp [T]; field_simp [hd_pos.ne']
    have hle_d2 : min (min r δ₁) δ₂ / 2 < δ₂ := by
      have : min (min r δ₁) δ₂ ≤ δ₂ := min_le_right _ _
      linarith
    linarith
  have hmin_T := hδ₂ _ hT_ball
  have hneg_quad : (⟪B xStar d, d⟫_ℝ / 2 / 2) * T ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hT_pos)
  linarith

/-- **Second-order sufficient conditions for unconstrained optimization** `[nocedal2006]`:
if `g xStar = 0`, the Hessian `B` is continuous at `xStar`, and
`∀ d, m * ‖d‖ ^ 2 ≤ ⟪B xStar d, d⟫_ℝ` for some `m > 0`, then `xStar` is a strict local minimizer
with local quadratic growth `f xStar + (m / 4) * ‖y - xStar‖ ^ 2 ≤ f y`. -/
@[main_result, cite nocedal2006 "Theorem 2.4, unconstrained second-order sufficient conditions"]
theorem secondOrder_sufficient_unconstrained {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {xStar : H} {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (hgrad : g xStar = 0)
    (hf : ∀ y ∈ Metric.ball xStar r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ Metric.ball xStar r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B xStar)
    (hpos : ∀ d : H, m * ‖d‖ ^ 2 ≤ ⟪B xStar d, d⟫_ℝ) :
    ∃ δ > 0, ∀ y ∈ Metric.ball xStar δ, f xStar + (m / 4) * ‖y - xStar‖ ^ 2 ≤ f y := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hB_cont (m / 2) (by positivity)
  refine ⟨min r δ₁, lt_min hr hδ₁_pos, fun y hy ↦ ?_⟩
  by_cases hyx : y = xStar
  · subst hyx; simp
  · set d := y - xStar
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, xStar + t • d ∈ Metric.ball xStar (min r δ₁) := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
        _ < min r δ₁ := by simpa [d, dist_eq_norm] using hy
    have hcurv : ∀ t ∈ Icc (0 : ℝ) 1, (m / 2) * ‖d‖ ^ 2 ≤ ⟪B (xStar + t • d) d, d⟫_ℝ := by
      intro t ht
      have hdist : dist (xStar + t • d) xStar < δ₁ :=
        lt_of_lt_of_le (hseg t ht) (min_le_right _ _)
      have hB_norm : ‖B (xStar + t • d) - B xStar‖ < m / 2 := by
        simpa [dist_eq_norm] using hδ₁ hdist
      have hdiff : ⟪(B xStar - B (xStar + t • d)) d, d⟫_ℝ ≤ (m / 2) * ‖d‖ ^ 2 := by
        have hsym_norm : ‖B xStar - B (xStar + t • d)‖ < m / 2 := by
          simpa [norm_sub_rev] using hB_norm
        calc ⟪(B xStar - B (xStar + t • d)) d, d⟫_ℝ
            ≤ ‖(B xStar - B (xStar + t • d)) d‖ * ‖d‖ := real_inner_le_norm _ _
          _ ≤ (‖B xStar - B (xStar + t • d)‖ * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ d) (norm_nonneg d)
          _ ≤ ((m / 2) * ‖d‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsym_norm.le (norm_nonneg d))
                (norm_nonneg d)
          _ = (m / 2) * ‖d‖ ^ 2 := by ring
      have hsub : ⟪(B xStar - B (xStar + t • d)) d, d⟫_ℝ =
          ⟪B xStar d, d⟫_ℝ - ⟪B (xStar + t • d) d, d⟫_ℝ := by
        simp [sub_apply, inner_sub_left]
      linarith [hpos d]
    have hlo := taylor_second_order_lower zero_le_one
      (fun t ht ↦ hf _ (Metric.mem_ball.mpr ((Metric.mem_ball.mp (hseg t ht)).trans_le
        (min_le_left _ _))))
      (fun t ht ↦ hg _ (Metric.mem_ball.mpr ((Metric.mem_ball.mp (hseg t ht)).trans_le
        (min_le_left _ _))))
      hcurv
    have hy_eq : xStar + (1 : ℝ) • d = y := by simp [d]
    rw [hy_eq, hgrad, inner_zero_left, mul_zero, add_zero, one_pow, mul_one] at hlo
    linarith

end UnconstrainedSecondOrder

section ConstrainedSecondOrderKKT

/-- Critical cone for equality constraints `h : Fin p → H → ℝ` and inequality constraints
`c : Fin q → H → ℝ` at a KKT point `xStar` with multipliers `lam : Fin q → ℝ`. -/
def kktCriticalCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p q : ℕ} (gh : Fin p → H → H) (gc : Fin q → H → H)
    (c : Fin q → H → ℝ) (lam : Fin q → ℝ) (xStar : H) : Set H :=
  {d : H |
    (∀ i : Fin p, ⟪gh i xStar, d⟫_ℝ = 0) ∧
    (∀ j : Fin q, c j xStar = 0 → ⟪gc j xStar, d⟫_ℝ ≤ 0) ∧
    (∀ j : Fin q, 0 < lam j → ⟪gc j xStar, d⟫_ℝ = 0)}

/-- **Constrained second-order necessary optimality along tangent arcs** `[nocedal2006]`:
at a KKT point `(xStar, μ, lam)` where the Lagrangian `L(y) = f y + ∑ μ_i h_i y + ∑ lam_j c_j y`
has zero gradient `gL xStar = 0` and continuous Hessian `HL` at `xStar`, along any `C²` arc
`γ(t) = xStar + t • d + (t^2 / 2) • w` keeping the weighted constraint values constant on `[0, δ)`
at a local minimum `xStar` of `f`, we have `0 ≤ ⟪HL xStar d, d⟫_ℝ`. -/
@[main_result, cite nocedal2006 "Theorem 12.5, constrained second-order necessary condition"]
theorem secondOrder_kkt_necessary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p q : ℕ} {f : H → ℝ} {h : Fin p → H → ℝ} {c : Fin q → H → ℝ}
    {μ : Fin p → ℝ} {lam : Fin q → ℝ} {xStar d w : H}
    {gL : H → H} {HL : H → H →L[ℝ] H} {r : ℝ} (hr : 0 < r)
    (hL_grad : ∀ y ∈ Metric.ball xStar r,
      HasFDerivAt (fun z ↦ f z + ∑ i, μ i * h i z + ∑ j, lam j * c j z)
        (innerSL ℝ (gL y)) y)
    (hgL_grad : ∀ y ∈ Metric.ball xStar r, HasFDerivAt gL (HL y) y)
    (hHL_cont : ContinuousAt HL xStar) (hgL0 : gL xStar = 0)
    (hf_min : IsLocalMin f xStar)
    (hfeas_eq : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico 0 δ,
      (∑ i, μ i * h i (xStar + t • d + (t ^ 2 / 2) • w) = ∑ i, μ i * h i xStar) ∧
      (∑ j, lam j * c j (xStar + t • d + (t ^ 2 / 2) • w) = ∑ j, lam j * c j xStar)) :
    0 ≤ ⟪HL xStar d, d⟫_ℝ := by
  let L : H → ℝ := fun z ↦ f z + ∑ i, μ i * h i z + ∑ j, lam j * c j z
  let γ : ℝ → H := fun t ↦ xStar + t • d + (t ^ 2 / 2) • w
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hfeas_eq
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hf_min
  have hL_min : ∀ᶠ t in 𝓝[≥] (0 : ℝ), L xStar ≤ L (γ t) := by
    have hcont : Continuous γ :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        (((continuous_id.pow 2).div_const 2).smul continuous_const)
    have hγ0 : γ 0 = xStar := by simp [γ]
    have hball : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ Metric.ball xStar δ₂ := by
      have hmap : Tendsto γ (𝓝[≥] (0 : ℝ)) (𝓝 xStar) :=
        hγ0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hmap.eventually (Metric.ball_mem_nhds xStar hδ₂_pos)
    have hico : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ∈ Ico (0 : ℝ) δ₁ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hδ₁_pos)] with t ht0 ht1
      exact ⟨ht0, ht1⟩
    filter_upwards [hball, hico] with t hbt ⟨ht0, ht1⟩
    have hf_t := hδ₂ (Metric.mem_ball.mp hbt)
    obtain ⟨heq1, heq2⟩ := hδ₁ t ⟨ht0, ht1⟩
    change f xStar + ∑ i, μ i * h i xStar + ∑ j, lam j * c j xStar ≤
      f (γ t) + ∑ i, μ i * h i (γ t) + ∑ j, lam j * c j (γ t)
    linarith
  by_contra hlt
  have hcurv_neg : ⟪HL xStar d, d⟫_ℝ < 0 := not_le.mp hlt
  -- Along straight-line perturbation `xStar + t • d` vs `γ(t)`: compare `L(γ t) - L(xStar + t • d)`
  -- Wait: use direct 1D second-order expansion of `t ↦ L (γ t)`!
  -- Notice `(d/dt) L(γ t) = ⟪gL (γ t), d + t • w⟫` and at `t = 0`:
  -- `(d/dt) (gL (γ t))|_{t=0} = HL xStar d`, while `gL xStar = 0` kills the `w` term!
  have hd_pos : 0 < ‖d‖ := by
    by_contra h0
    have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg d))
    subst hd0; simp at hcurv_neg
  let gap : ℝ := (-⟪HL xStar d, d⟫_ℝ) / 4
  have hgap_pos : 0 < gap := div_pos (neg_pos.mpr hcurv_neg) (by norm_num)
  have hγ_cont : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      (((continuous_id.pow 2).div_const 2).smul continuous_const)
  have hγ0 : γ 0 = xStar := by simp [γ]
  have hγ_ball : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ Metric.ball xStar r :=
    (hγ0 ▸ (hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds xStar hr)
  have hHL_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      ⟪HL (γ t) (d + t • w), d + t • w⟫_ℝ + ⟪gL (γ t), w⟫_ℝ ≤ ⟪HL xStar d, d⟫_ℝ / 2 := by
    have hcont_curv : ContinuousAt (fun t : ℝ ↦
        ⟪HL (γ t) (d + t • w), d + t • w⟫_ℝ + ⟪gL (γ t), w⟫_ℝ) 0 := by
      have hB_t : ContinuousAt (fun t : ℝ ↦ HL (γ t)) 0 :=
        hHL_cont.comp_of_eq hγ_cont.continuousAt hγ0
      have hv_t : ContinuousAt (fun t : ℝ ↦ d + t • w) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hg_t : ContinuousAt (fun t : ℝ ↦ gL (γ t)) 0 := by
        have hg_at : ContinuousAt gL xStar :=
          (hgL_grad xStar (Metric.mem_ball_self hr)).continuousAt
        exact hg_at.comp_of_eq hγ_cont.continuousAt hγ0
      have h1 : ContinuousAt (fun t : ℝ ↦ HL (γ t) (d + t • w)) 0 :=
        ContinuousAt.clm_apply hB_t hv_t
      exact (h1.inner hv_t).add (hg_t.inner continuousAt_const)
    have hval0 : ⟪HL (γ 0) (d + (0 : ℝ) • w), d + (0 : ℝ) • w⟫_ℝ + ⟪gL (γ 0), w⟫_ℝ =
        ⟪HL xStar d, d⟫_ℝ := by
      simp [hγ0, hgL0]
    have hlt_0 : (fun t : ℝ ↦ ⟪HL (γ t) (d + t • w), d + t • w⟫_ℝ + ⟪gL (γ t), w⟫_ℝ) 0 <
        ⟪HL xStar d, d⟫_ℝ / 2 := by
      dsimp only; rw [hval0]; linarith
    exact ((hcont_curv.eventually (Iio_mem_nhds hlt_0)).filter_mono nhdsWithin_le_nhds).mono
      fun _ h ↦ h.le
  -- Wait: simplify using `eventually` threshold `T > 0`
  have hcomb := (hL_min.and hγ_ball).and hHL_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ_pos, hδ⟩ := hcomb
  let T : ℝ := δ / 2
  have hT_pos : 0 < T := by positivity
  have hIcc_prop : ∀ t ∈ Icc 0 T,
      γ t ∈ Metric.ball xStar r ∧
      ⟪HL (γ t) (d + t • w), d + t • w⟫_ℝ + ⟪gL (γ t), w⟫_ℝ ≤ ⟪HL xStar d, d⟫_ℝ / 2 := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by dsimp [T]; linarith)
    have hp := hδ hdist ht.1
    exact ⟨hp.1.2, hp.2⟩
  let φ : ℝ → ℝ := fun t ↦ L (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪gL (γ t), d + t • w⟫_ℝ
  let φ'' : ℝ → ℝ := fun t ↦ ⟪HL (γ t) (d + t • w), d + t • w⟫_ℝ + ⟪gL (γ t), w⟫_ℝ
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (d + t • w) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add xStar
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • w) (t • w) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        exact this.congr_deriv (by ring)
      exact hs.smul_const w
    exact (h1.add h2).congr_deriv rfl
  have hφ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hcomp := (hL_grad (γ t) (hIcc_prop t ht).1).comp_hasDerivAt t (hγ_deriv t)
    simpa [φ, φ', L, Function.comp_def] using hcomp
  have hφ'_deriv : ∀ t ∈ Icc 0 T, HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have hg_comp : HasDerivAt (fun s ↦ gL (γ s)) (HL (γ t) (d + t • w)) t :=
      (hgL_grad (γ t) (hIcc_prop t ht).1).comp_hasDerivAt t (hγ_deriv t)
    have hv_deriv : HasDerivAt (fun s : ℝ ↦ d + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add d
    have hprod := hg_comp.inner ℝ hv_deriv
    refine hprod.congr_deriv ?_
    dsimp [φ'']
    ring
  let ψ : ℝ → ℝ := fun t ↦ φ t - φ 0 - (⟪HL xStar d, d⟫_ℝ / 4) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ φ' t - (⟪HL xStar d, d⟫_ℝ / 2) * t
  have hψ'_anti : AntitoneOn ψ' (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ ((hφ'_deriv t ht).sub
        ((hasDerivAt_id t).const_mul _)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hφ'_deriv t (interior_subset ht)).sub
        ((hasDerivAt_id t).const_mul _)).hasDerivWithinAt) fun t ht ↦ ?_
    have hle := (hIcc_prop t (interior_subset ht)).2
    dsimp [φ'', ψ'] at hle ⊢
    linarith
  have hψ'_le0 : ∀ t ∈ Icc 0 T, ψ' t ≤ 0 := by
    intro t ht
    have h0 : ψ' 0 = 0 := by simp [ψ', φ', hγ0, hgL0]
    have hle := hψ'_anti ⟨le_rfl, hT_pos.le⟩ ht ht.1
    linarith
  have hsq_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (⟪HL xStar d, d⟫_ℝ / 4) * s ^ 2) ((⟪HL xStar d, d⟫_ℝ / 2) * t) t :=
    fun t ↦ ((hasDerivAt_pow 2 t).const_mul (⟪HL xStar d, d⟫_ℝ / 4)).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ ((hφ_deriv t ht).sub (hasDerivAt_const t _)).sub
        (hsq_deriv t) |>.continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hφ_deriv t (interior_subset ht)).sub (hasDerivAt_const t _)).sub
        (hsq_deriv t) |>.hasDerivWithinAt)
      fun t ht ↦ by simpa [ψ'] using hψ'_le0 t (interior_subset ht)
  have hT_dist : dist T 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hT_pos.le]; dsimp [T]; linarith
  have hL_ge := (hδ hT_dist hT_pos.le).1.1
  have hψ_T : ψ T ≤ ψ 0 := hψ_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  dsimp [ψ, φ] at hψ_T
  rw [hγ0] at hψ_T
  have hneg_sq : (⟪HL xStar d, d⟫_ℝ / 4) * T ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hT_pos)
  linarith

/-- **Strict second-order KKT sufficient condition** `[nocedal2006]`: in a finite-dimensional real
Hilbert space, if `(xStar, μ, lam)` satisfies KKT feasibility (`h_i xStar = 0`, `c_j xStar ≤ 0`),
dual nonnegativity (`0 ≤ lam_j`), complementarity (`lam_j * c_j xStar = 0`), Lagrangian stationarity
(`gL xStar = 0`), and strict positive curvature `0 < ⟪HL xStar d, d⟫_ℝ` for every nonzero vector
`d` in `kktCriticalCone`, then `xStar` is a strict constrained local minimizer. -/
@[main_result, cite nocedal2006 "Theorem 12.6, constrained second-order sufficient conditions"]
theorem secondOrder_kkt_sufficient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    {p q : ℕ} {f : H → ℝ} {h : Fin p → H → ℝ} {c : Fin q → H → ℝ}
    {gf : H → H} {gh : Fin p → H → H} {gc : Fin q → H → H}
    {μ : Fin p → ℝ} {lam : Fin q → ℝ} {xStar : H}
    {gL : H → H} {HL : H → H →L[ℝ] H} {r : ℝ} (hr : 0 < r)
    (hh0 : ∀ i, h i xStar = 0) (_hc0 : ∀ j, c j xStar ≤ 0)
    (hlam0 : ∀ j, 0 ≤ lam j) (hcomp : ∀ j, lam j * c j xStar = 0)
    (hf_deriv : HasFDerivAt f (innerSL ℝ (gf xStar)) xStar)
    (hh_deriv : ∀ i, HasFDerivAt (h i) (innerSL ℝ (gh i xStar)) xStar)
    (hc_deriv : ∀ j, HasFDerivAt (c j) (innerSL ℝ (gc j xStar)) xStar)
    (hgL_eq : gL xStar = gf xStar + ∑ i, μ i • gh i xStar + ∑ j, lam j • gc j xStar)
    (hL_grad : ∀ y ∈ Metric.ball xStar r,
      HasFDerivAt (fun z ↦ f z + ∑ i, μ i * h i z + ∑ j, lam j * c j z)
        (innerSL ℝ (gL y)) y)
    (hgL_grad : ∀ y ∈ Metric.ball xStar r, HasFDerivAt gL (HL y) y)
    (hHL_cont : ContinuousAt HL xStar) (hgL0 : gL xStar = 0)
    (hstrict : ∀ d ∈ kktCriticalCone gh gc c lam xStar, d ≠ 0 → 0 < ⟪HL xStar d, d⟫_ℝ) :
    ∃ δ > 0, ∀ y ∈ Metric.ball xStar δ, y ≠ xStar →
      (∀ i, h i y = 0) → (∀ j, c j y ≤ 0) → f xStar < f y := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ y : H, y ∈ Metric.ball xStar (min (r / 2) (1 / ((k : ℝ) + 1))) ∧
      y ≠ xStar ∧ (∀ i, h i y = 0) ∧ (∀ j, c j y ≤ 0) ∧ f y ≤ f xStar := by
    intro k
    have hpos : 0 < min (r / 2) (1 / ((k : ℝ) + 1)) := by positivity
    exact hno _ hpos
  choose y hy_ball hy_ne hy_h hy_c hy_f using hex
  let t : ℕ → ℝ := fun k ↦ ‖y k - xStar‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne k))
  have ht_tend : Tendsto t atTop (𝓝 0) := by
    have h1n : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ ?_) h1n
    have hk := Metric.mem_ball.mp (hy_ball k)
    rw [dist_eq_norm] at hk
    exact hk.le.trans (min_le_right _ _)
  let d : ℕ → H := fun k ↦ (t k)⁻¹ • (y k - xStar)
  have hd_sphere : ∀ k, d k ∈ Metric.sphere (0 : H) 1 := by
    intro k
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    exact inv_mul_cancel₀ (ht_pos k).ne'
  obtain ⟨dBar, hdBar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : H) 1).isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall hd_sphere)
  have hdBar_ne : dBar ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hdBar_mem
    norm_num at hdBar_mem
  have hy_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ht_tend.comp hφ_mono.tendsto_atTop
  have hlimit_linear : ∀ {ψ : H → ℝ} {v : H}, HasFDerivAt ψ (innerSL ℝ v) xStar →
      Tendsto (fun k ↦ (ψ (y (φ k)) - ψ xStar) / t (φ k)) atTop (𝓝 ⟪v, dBar⟫_ℝ) := by
    intro ψ v hψ
    have hcomp : Tendsto (fun k ↦ (ψ (y (φ k)) - ψ xStar - ⟪v, y (φ k) - xStar⟫_ℝ) / t (φ k))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have ho := Asymptotics.isLittleO_iff.mp hψ.isLittleO hε2
      have hsub_tend : Tendsto (fun k ↦ y (φ k) - xStar) atTop (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr hy_tend
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ho
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hsub_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos))
      refine ⟨K, fun k hk ↦ ?_⟩
      have hball : dist (y (φ k)) xStar < δ := by simpa [dist_eq_norm] using hK k hk
      have hbound := hδ hball
      have htk : 0 < t (φ k) := ht_pos (φ k)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htk]
      have hnum : |ψ (y (φ k)) - ψ xStar - ⟪v, y (φ k) - xStar⟫_ℝ| ≤ (ε / 2) * t (φ k) := by
        simpa [Real.norm_eq_abs, t] using hbound
      exact ((div_le_iff₀ htk).mpr hnum).trans_lt (half_lt_self hε)
    have hlin_tend : Tendsto (fun k ↦ ⟪v, d (φ k)⟫_ℝ) atTop (𝓝 ⟪v, dBar⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_tend
    have hsum := (zero_add ⟪v, dBar⟫_ℝ) ▸ hcomp.add hlin_tend
    refine hsum.congr' (Eventually.of_forall fun k ↦ ?_)
    have htk : t (φ k) ≠ 0 := (ht_pos (φ k)).ne'
    have hd_eq : ⟪v, d (φ k)⟫_ℝ = ⟪v, y (φ k) - xStar⟫_ℝ / t (φ k) := by
      simp [d, inner_smul_right, div_eq_inv_mul]
    rw [hd_eq]
    ring
  have hdBar_cone : dBar ∈ kktCriticalCone gh gc c lam xStar := by
    refine ⟨fun i ↦ ?_, fun j hj_act ↦ ?_, fun j hj_lam ↦ ?_⟩
    · have hlim := hlimit_linear (hh_deriv i)
      have hzero : (fun k ↦ (h i (y (φ k)) - h i xStar) / t (φ k)) = fun _ ↦ 0 := by
        ext k; simp [hy_h (φ k) i, hh0 i]
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · have hlim := hlimit_linear (hc_deriv j)
      have hle : ∀ k, (c j (y (φ k)) - c j xStar) / t (φ k) ≤ 0 := by
        intro k
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hy_c (φ k) j, hj_act])
          (ht_pos (φ k)).le
      exact le_of_tendsto hlim (Eventually.of_forall hle)
    · have hj_act : c j xStar = 0 := by
        have hcomp_j := hcomp j
        exact (mul_eq_zero.mp hcomp_j).resolve_left hj_lam.ne'
      have hf_lim := hlimit_linear hf_deriv
      have hf_le0 : ⟪gf xStar, dBar⟫_ℝ ≤ 0 :=
        le_of_tendsto hf_lim (Eventually.of_forall fun k ↦
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy_f (φ k))) (ht_pos (φ k)).le)
      have hgL_sum : ⟪gL xStar, dBar⟫_ℝ = ⟪gf xStar, dBar⟫_ℝ +
          (∑ i, μ i * ⟪gh i xStar, dBar⟫_ℝ) + ∑ l, lam l * ⟪gc l xStar, dBar⟫_ℝ := by
        rw [hgL_eq]
        simp only [inner_add_left, sum_inner, real_inner_smul_left]
      have hsum_h : ∑ i, μ i * ⟪gh i xStar, dBar⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi_lim := hlimit_linear (hh_deriv i)
        have hi_zero : (fun k ↦ (h i (y (φ k)) - h i xStar) / t (φ k)) = fun _ ↦ 0 := by
          ext k; simp [hy_h (φ k) i, hh0 i]
        rw [hi_zero] at hi_lim
        have hi0 := tendsto_nhds_unique hi_lim tendsto_const_nhds
        rw [hi0, mul_zero]
      have hc_le : ∀ l, lam l * ⟪gc l xStar, dBar⟫_ℝ ≤ 0 := by
        intro l
        rcases eq_or_lt_of_le (hlam0 l) with hl0 | hl_pos
        · rw [← hl0, zero_mul]
        · have hl_act : c l xStar = 0 := (mul_eq_zero.mp (hcomp l)).resolve_left hl_pos.ne'
          have hlim_l := hlimit_linear (hc_deriv l)
          have hgc_le : ⟪gc l xStar, dBar⟫_ℝ ≤ 0 :=
            le_of_tendsto hlim_l (Eventually.of_forall fun k ↦
              div_nonpos_of_nonpos_of_nonneg (by linarith [hy_c (φ k) l, hl_act])
                (ht_pos (φ k)).le)
          exact mul_nonpos_of_nonneg_of_nonpos hl_pos.le hgc_le
      have hL0 : ⟪gL xStar, dBar⟫_ℝ = 0 := by rw [hgL0, inner_zero_left]
      have hsum_c : ∑ l, lam l * ⟪gc l xStar, dBar⟫_ℝ = 0 := by
        have hle_sum : ∑ l, lam l * ⟪gc l xStar, dBar⟫_ℝ ≤ 0 :=
          Finset.sum_nonpos fun l _ ↦ hc_le l
        linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonpos (fun l _ ↦ hc_le l)).mp hsum_c j
        (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm0).resolve_left hj_lam.ne'
  have hcurv_pos := hstrict dBar hdBar_cone hdBar_ne
  let L : H → ℝ := fun z ↦ f z + ∑ i, μ i * h i z + ∑ j, lam j * c j z
  let ε : ℝ := ⟪HL xStar dBar, dBar⟫_ℝ / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hcont_curv : ContinuousAt (fun p : H × H ↦ ⟪HL p.1 p.2, p.2⟫_ℝ) (xStar, dBar) := by
    have h1 : ContinuousAt (fun p : H × H ↦ HL p.1) (xStar, dBar) :=
      hHL_cont.comp continuousAt_fst
    have h2 : ContinuousAt (fun p : H × H ↦ HL p.1 p.2) (xStar, dBar) :=
      ContinuousAt.clm_apply h1 continuousAt_snd
    exact h2.inner continuousAt_snd
  obtain ⟨δ_HL, hδHL_pos, hδHL⟩ := Metric.continuousAt_iff.mp hcont_curv ε hε_pos
  have hL_ev : ∀ᶠ k in atTop,
      (⟪HL xStar dBar, dBar⟫_ℝ / 4) * (t (φ k)) ^ 2 ≤ L (y (φ k)) - L xStar := by
    have hdt : ∀ᶠ k in atTop, dist (y (φ k)) xStar < min r δ_HL ∧ dist (d (φ k)) dBar < δ_HL := by
      have h1 := hy_tend.eventually (Metric.ball_mem_nhds xStar (lt_min hr hδHL_pos))
      have h2 := hφ_tend.eventually (Metric.ball_mem_nhds dBar hδHL_pos)
      exact h1.and h2
    filter_upwards [hdt] with k ⟨hk_y, hk_d⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) (t (φ k)), xStar + s • d (φ k) ∈ Metric.ball xStar r := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      have hd1 : ‖d (φ k)‖ = 1 := by simpa [Metric.mem_sphere] using hd_sphere (φ k)
      rw [hd1, mul_one]
      have hy_dist : t (φ k) < r := by
        simpa [t, dist_eq_norm] using lt_of_lt_of_le hk_y (min_le_left _ _)
      exact lt_of_le_of_lt hs.2 hy_dist
    have hcurv_s : ∀ s ∈ Icc (0 : ℝ) (t (φ k)),
        ⟪HL xStar dBar, dBar⟫_ℝ / 2 ≤ ⟪HL (xStar + s • d (φ k)) (d (φ k)), d (φ k)⟫_ℝ := by
      intro s hs
      have hdist_x : dist (xStar + s • d (φ k)) xStar < δ_HL := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        have hd1 : ‖d (φ k)‖ = 1 := by simpa [Metric.mem_sphere] using hd_sphere (φ k)
        rw [hd1, mul_one]
        have hy_dist : t (φ k) < δ_HL := by
          simpa [t, dist_eq_norm] using lt_of_lt_of_le hk_y (min_le_right _ _)
        exact lt_of_le_of_lt hs.2 hy_dist
      have hdist_pair : dist (xStar + s • d (φ k), d (φ k)) (xStar, dBar) < δ_HL :=
        max_lt hdist_x hk_d
      have hdiff := hδHL hdist_pair
      rw [Real.dist_eq] at hdiff
      have := (abs_lt.mp hdiff).1
      dsimp [ε] at this
      linarith
    have hlo := taylor_second_order_lower (ht_pos (φ k)).le
      (fun s hs ↦ hL_grad _ (hseg s hs)) (fun s hs ↦ hgL_grad _ (hseg s hs)) hcurv_s
    have hrep : xStar + t (φ k) • d (φ k) = y (φ k) := by
      simp [d, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne']
    rw [hrep, hgL0, inner_zero_left, mul_zero, add_zero] at hlo
    change L xStar + (⟪HL xStar dBar, dBar⟫_ℝ / 2 / 2) * (t (φ k)) ^ 2 ≤ L (y (φ k)) at hlo
    linarith
  have hL_neg : ∀ k, L (y (φ k)) - L xStar ≤ 0 := by
    intro k
    have hL_y : L (y (φ k)) ≤ f (y (φ k)) := by
      dsimp [L]
      have hh_eq : ∑ i, μ i * h i (y (φ k)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hy_h (φ k) i, mul_zero]
      have hc_le : ∑ j, lam j * c j (y (φ k)) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam0 j) (hy_c (φ k) j)
      linarith
    have hL_x : L xStar = f xStar := by
      dsimp [L]
      have hh_eq : ∑ i, μ i * h i xStar = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hh0 i, mul_zero]
      have hc_eq : ∑ j, lam j * c j xStar = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hcomp j
      linarith
    linarith [hy_f (φ k)]
  obtain ⟨k, hk⟩ := hL_ev.exists
  have hpos_t : 0 < (⟪HL xStar dBar, dBar⟫_ℝ / 4) * (t (φ k)) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (ht_pos (φ k)))
  linarith [hL_neg k]

end ConstrainedSecondOrderKKT

end OptimizationDynamics
