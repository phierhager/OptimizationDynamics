/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# 1D Porous Medium Equation: Barenblatt–Pattle Self-Similar Solutions

This module formalizes the exact Barenblatt–Pattle (1950/1952) self-similar fundamental solution
of the 1D porous medium equation `∂_t B = ∂_{xx} (B^m)` (`m > 1`; Vázquez 2007, Chapter 4):

`B(t, x) = t^{-α} * (max (C - k * x² * t^{-2α}) 0) ^ (1 / (m - 1))`,

with exact exponents `α = 1 / (m + 1)` and `k = α * (m - 1) / (2 * m)`:

- **Exact free-boundary support & finite speed of propagation**:
  `barenblatt_pos_iff` (`0 < B(t, x) ↔ |x| < √(C / k) * t ^ α`), `barenblatt_free_boundary_speed`
  (`ξ'(t) = α * ξ(t) / t` for `ξ(t) = √(C / k) * t ^ α`).
- **Exact classical PDE on the positivity cone**:
  `barenblatt_pde` (`∂_t B(t, x) = ∂_{xx} (B(t, x) ^ m)` for `0 < t`, `|x| < √(C / k) * t ^ α`).
- **Exact Darcy pressure and linear velocity field**:
  `barenblatt_darcy_velocity` (`-∂_x ((m / (m - 1)) * B(t, x) ^ (m - 1)) = α * x / t`).
- **Exact mass conservation**:
  `barenblatt_mass_conservation` (`∫_ℝ B(t, x) dx = ∫_ℝ B(1, y) dy` for all `t > 0`).

Standard background references include [evans2010] and [brezis2011], together with Vázquez (2007).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace OptimizationDynamics.PDE.Parabolic.PorousMedium

/-- Self-similar decay exponent `α = 1 / (m + 1)` for the 1D porous medium equation. -/
def pmAlpha (m : ℝ) : ℝ := 1 / (m + 1)

/-- Barenblatt quadratic coefficient `k = α * (m - 1) / (2 * m)`. -/
def pmCoeff (m : ℝ) : ℝ := pmAlpha m * (m - 1) / (2 * m)

/-- Core quadratic factor `Q(t, x) = C - k * x² * t^{-2α}`. -/
def barenblattCore (m C t x : ℝ) : ℝ :=
  C - pmCoeff m * x ^ 2 * t ^ (-(2 * pmAlpha m))

/-- Exact 1D Barenblatt–Pattle self-similar profile
`B(t, x) = t^{-α} * (max (C - k * x² * t^{-2α}) 0) ^ (1 / (m - 1))`. -/
def barenblatt (m C t x : ℝ) : ℝ :=
  t ^ (-pmAlpha m) * (max (barenblattCore m C t x) 0) ^ (1 / (m - 1))

/-- Free-boundary interface location `ξ(t) = √(C / k) * t ^ α`. -/
def barenblattInterface (m C t : ℝ) : ℝ :=
  √(C / pmCoeff m) * t ^ pmAlpha m

lemma pmAlpha_pos {m : ℝ} (hm : 1 < m) : 0 < pmAlpha m := by
  unfold pmAlpha; positivity

lemma pmCoeff_pos {m : ℝ} (hm : 1 < m) : 0 < pmCoeff m := by
  unfold pmCoeff
  exact div_pos (mul_pos (pmAlpha_pos hm) (sub_pos.mpr hm)) (by linarith)

/-- Exact exponent relation `2 * k * m / (m - 1) = α`. -/
lemma pm_key_identity {m : ℝ} (hm : 1 < m) :
    2 * pmCoeff m * m / (m - 1) = pmAlpha m := by
  unfold pmCoeff
  field_simp [(sub_pos.mpr hm).ne', (by linarith : m ≠ 0)]

/-- Exact positivity-cone characterization (finite speed of propagation):
`0 < B(t, x) ↔ |x| < √(C / k) * t ^ α`. -/
@[main_result, folklore]
theorem barenblatt_pos_iff {m C t x : ℝ} (hm : 1 < m) (hC : 0 < C) (ht : 0 < t) :
    0 < barenblatt m C t x ↔ |x| < barenblattInterface m C t := by
  have hk : 0 < pmCoeff m := pmCoeff_pos hm
  have hta : 0 < t ^ (-pmAlpha m) := Real.rpow_pos_of_pos ht _
  have hq_pos_iff : 0 < barenblattCore m C t x ↔ |x| < barenblattInterface m C t := by
    unfold barenblattCore barenblattInterface
    have htp : 0 < t ^ (-(2 * pmAlpha m)) := Real.rpow_pos_of_pos ht _
    have hsq_pos : 0 < (t ^ pmAlpha m) ^ 2 := sq_pos_of_pos (Real.rpow_pos_of_pos ht _)
    have hinv : t ^ (-(2 * pmAlpha m)) = ((t ^ pmAlpha m) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast (t ^ pmAlpha m) 2, ← Real.rpow_mul ht.le,
        Real.rpow_neg ht.le]
      congr 2; push_cast; ring
    have hiface_sq : (√(C / pmCoeff m) * t ^ pmAlpha m) ^ 2 =
        C / pmCoeff m * (t ^ pmAlpha m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hC.le hk.le)]
    constructor
    · intro hcore
      have h1 : pmCoeff m * x ^ 2 * ((t ^ pmAlpha m) ^ 2)⁻¹ < C := by
        rw [← hinv]; linarith
      have h2 : x ^ 2 < C / pmCoeff m * (t ^ pmAlpha m) ^ 2 := by
        have hmul := mul_lt_mul_of_pos_right h1 hsq_pos
        have hsimp : pmCoeff m * x ^ 2 * ((t ^ pmAlpha m) ^ 2)⁻¹ * (t ^ pmAlpha m) ^ 2 =
            pmCoeff m * x ^ 2 := by field_simp [hsq_pos.ne']
        rw [hsimp] at hmul
        rw [div_mul_eq_mul_div, lt_div_iff₀ hk]; linarith
      rw [← hiface_sq] at h2
      have hnn : 0 ≤ √(C / pmCoeff m) * t ^ pmAlpha m :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _)
      nlinarith [sq_abs x, abs_nonneg x]
    · intro hlt
      have hnn : 0 ≤ √(C / pmCoeff m) * t ^ pmAlpha m :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.le _)
      have h2 : x ^ 2 < C / pmCoeff m * (t ^ pmAlpha m) ^ 2 := by
        rw [← hiface_sq]
        have := pow_lt_pow_left₀ hlt (abs_nonneg x) (by norm_num : 2 ≠ 0)
        simpa [sq_abs] using this
      rw [hinv]
      have h3 : pmCoeff m * x ^ 2 < C * (t ^ pmAlpha m) ^ 2 := by
        have := mul_lt_mul_of_pos_left h2 hk
        have hsimp : pmCoeff m * (C / pmCoeff m * (t ^ pmAlpha m) ^ 2) =
            C * (t ^ pmAlpha m) ^ 2 := by field_simp [hk.ne']
        linarith
      have h4 := mul_lt_mul_of_pos_right h3 (inv_pos.mpr hsq_pos)
      have hsimp : C * (t ^ pmAlpha m) ^ 2 * ((t ^ pmAlpha m) ^ 2)⁻¹ = C := by
        field_simp [hsq_pos.ne']
      linarith
  unfold barenblatt
  constructor
  · intro hpos
    have hpow : 0 < (max (barenblattCore m C t x) 0) ^ (1 / (m - 1)) :=
      pos_of_mul_pos_right hpos hta.le
    have hmax : 0 < max (barenblattCore m C t x) 0 := by
      by_contra hle; push Not at hle
      have h0 : max (barenblattCore m C t x) 0 = 0 := le_antisymm hle (le_max_right _ _)
      rw [h0, Real.zero_rpow (by positivity [sub_pos.mpr hm])] at hpow
      exact lt_irrefl 0 hpow
    have hcore : 0 < barenblattCore m C t x := by
      rcases lt_max_iff.mp hmax with h | h
      · exact h
      · exact (lt_irrefl 0 h).elim
    exact hq_pos_iff.mp hcore
  · intro hlt
    have hcore : 0 < barenblattCore m C t x := hq_pos_iff.mpr hlt
    rw [max_eq_left hcore.le]
    exact mul_pos hta (Real.rpow_pos_of_pos hcore _)

/-- Exact free-boundary interface speed: `ξ'(t) = α * ξ(t) / t` for `t > 0`. -/
theorem barenblatt_free_boundary_speed {m C t : ℝ} (ht : 0 < t) :
    HasDerivAt (barenblattInterface m C) (pmAlpha m * barenblattInterface m C t / t) t := by
  unfold barenblattInterface
  have hd : HasDerivAt (fun s ↦ s ^ pmAlpha m) (pmAlpha m * t ^ (pmAlpha m - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  refine (hd.const_mul (√(C / pmCoeff m))).congr_deriv ?_
  rw [Real.rpow_sub ht, Real.rpow_one]
  ring_nf

/-- **Exact Darcy velocity identity** on the open positivity cone:
for the porous-medium pressure `p(t, x) = (m / (m - 1)) * B(t, x) ^ (m - 1)`,
`-∂_x p(t, x) = α * x / t`. -/
@[main_result, folklore]
theorem barenblatt_darcy_velocity {m C t x : ℝ} (hm : 1 < m) (ht : 0 < t)
    (hcore : 0 < barenblattCore m C t x) :
    HasDerivAt (fun y ↦ (m / (m - 1)) * (barenblatt m C t y) ^ (m - 1))
      (-(pmAlpha m * x / t)) x := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hQ_eq : ∀ y, 0 < barenblattCore m C t y →
      (m / (m - 1)) * (barenblatt m C t y) ^ (m - 1) =
        (m / (m - 1)) * t ^ (-(pmAlpha m * (m - 1))) * barenblattCore m C t y := fun y hy ↦ by
    unfold barenblatt
    rw [max_eq_left hy.le,
      Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hy.le,
      one_div_mul_cancel hm1.ne', Real.rpow_one]
    ring
  have hcontQ : ContinuousAt (barenblattCore m C t) x := by
    unfold barenblattCore
    exact continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
      continuousAt_const)
  have hev : (fun y ↦ (m / (m - 1)) * (barenblatt m C t y) ^ (m - 1)) =ᶠ[nhds x]
      fun y ↦ (m / (m - 1)) * t ^ (-(pmAlpha m * (m - 1))) * barenblattCore m C t y := by
    filter_upwards [hcontQ.eventually (Ioi_mem_nhds hcore)] with y hy
    exact hQ_eq y hy
  have hdQ : HasDerivAt (barenblattCore m C t)
      (-(2 * pmCoeff m * x * t ^ (-(2 * pmAlpha m)))) x := by
    unfold barenblattCore
    have h1 := ((hasDerivAt_pow 2 x).const_mul (pmCoeff m)).mul_const (t ^ (-(2 * pmAlpha m)))
    exact ((hasDerivAt_const x C).sub h1).congr_deriv (by ring)
  refine ((hdQ.const_mul ((m / (m - 1)) * t ^ (-(pmAlpha m * (m - 1))))).congr_of_eventuallyEq
    hev).congr_deriv ?_
  have ht_exp : t ^ (-(pmAlpha m * (m - 1))) * t ^ (-(2 * pmAlpha m)) = t⁻¹ := by
    rw [← Real.rpow_add ht, show -(pmAlpha m * (m - 1)) + -(2 * pmAlpha m) = -1 by
      unfold pmAlpha; field_simp [(by linarith : m + 1 ≠ 0)]; ring, Real.rpow_neg_one]
  have hk := pm_key_identity hm
  calc (m / (m - 1)) * t ^ (-(pmAlpha m * (m - 1))) *
        -(2 * pmCoeff m * x * t ^ (-(2 * pmAlpha m)))
      = -(2 * pmCoeff m * m / (m - 1)) * x *
          (t ^ (-(pmAlpha m * (m - 1))) * t ^ (-(2 * pmAlpha m))) := by ring
    _ = -pmAlpha m * x * t⁻¹ := by rw [hk, ht_exp]
    _ = -(pmAlpha m * x / t) := by ring

/-- **Exact classical porous medium PDE** `∂_t B(t, x) = ∂_{xx} (B(t, x) ^ m)` on the open
positivity cone `0 < t`, `0 < barenblattCore m C t x`! -/
@[main_result, folklore]
theorem barenblatt_pde {m C t x : ℝ} (hm : 1 < m) (ht : 0 < t)
    (hcore : 0 < barenblattCore m C t x) :
    ∃ (bt flux_x : ℝ),
      HasDerivAt (fun s ↦ barenblatt m C s x) bt t ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ (barenblatt m C t z) ^ m) y) flux_x x ∧
      bt = flux_x := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hQ_pos_t : ContinuousAt (fun s ↦ barenblattCore m C s x) t := by
    unfold barenblattCore
    exact continuousAt_const.sub (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')))
  have hQ_pos_x : ContinuousAt (barenblattCore m C t) x := by
    unfold barenblattCore
    exact continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
      continuousAt_const)
  have hα := pmAlpha_pos hm
  have hκ := pm_key_identity hm
  -- Compute exact `∂_t B(t, x)`.
  set Q := barenblattCore m C t x
  set e := 1 / (m - 1)
  have hbt_formula :
      HasDerivAt (fun s ↦ barenblatt m C s x)
        (-pmAlpha m * t ^ (-pmAlpha m - 1) * Q ^ e +
          t ^ (-pmAlpha m) * (e * Q ^ (e - 1) *
            (2 * pmAlpha m * pmCoeff m * x ^ 2 * t ^ (-(2 * pmAlpha m) - 1)))) t := by
    have hev : (fun s ↦ barenblatt m C s x) =ᶠ[nhds t]
        fun s ↦ s ^ (-pmAlpha m) * (barenblattCore m C s x) ^ e := by
      filter_upwards [hQ_pos_t.eventually (Ioi_mem_nhds hcore)] with s hs
      unfold barenblatt; rw [max_eq_left hs.le]
    have h1 : HasDerivAt (fun s ↦ s ^ (-pmAlpha m)) (-pmAlpha m * t ^ (-pmAlpha m - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hQ_t : HasDerivAt (fun s ↦ barenblattCore m C s x)
        (2 * pmAlpha m * pmCoeff m * x ^ 2 * t ^ (-(2 * pmAlpha m) - 1)) t := by
      unfold barenblattCore
      have hr : HasDerivAt (fun s ↦ s ^ (-(2 * pmAlpha m)))
          (-(2 * pmAlpha m) * t ^ (-(2 * pmAlpha m) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.ne')
      exact ((hasDerivAt_const t C).sub (hr.const_mul (pmCoeff m * x ^ 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ (barenblattCore m C s x) ^ e)
        (e * Q ^ (e - 1) * (2 * pmAlpha m * pmCoeff m * x ^ 2 * t ^ (-(2 * pmAlpha m) - 1))) t := by
      have hp : HasDerivAt (fun r ↦ r ^ e) (e * Q ^ (e - 1)) Q :=
        Real.hasDerivAt_rpow_const (Or.inl hcore.ne')
      exact hp.comp t hQ_t
    exact (h1.mul h2).congr_of_eventuallyEq hev |>.congr_deriv (by ring)
  -- Compute exact flux `∂_x (B(t, y) ^ m) = -(α * y / t) * B(t, y)` on the open cone!
  have hflux_eq : ∀ y, 0 < barenblattCore m C t y →
      deriv (fun z ↦ (barenblatt m C t z) ^ m) y = -(pmAlpha m * y / t) * barenblatt m C t y := by
    intro y hy
    have hcy : ContinuousAt (barenblattCore m C t) y := by
      unfold barenblattCore
      exact continuousAt_const.sub ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
        continuousAt_const)
    have hev : (fun z ↦ (barenblatt m C t z) ^ m) =ᶠ[nhds y]
        fun z ↦ t ^ (-(m * pmAlpha m)) * (barenblattCore m C t z) ^ (m * e) := by
      filter_upwards [hcy.eventually (Ioi_mem_nhds hy)] with z hz
      unfold barenblatt
      rw [max_eq_left hz.le,
        Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hz.le _),
        ← Real.rpow_mul ht.le, ← Real.rpow_mul hz.le]
      dsimp only [e]; ring_nf
    have hQy : HasDerivAt (barenblattCore m C t)
        (-(2 * pmCoeff m * y * t ^ (-(2 * pmAlpha m)))) y := by
      unfold barenblattCore
      have h1 := ((hasDerivAt_pow 2 y).const_mul (pmCoeff m)).mul_const (t ^ (-(2 * pmAlpha m)))
      exact ((hasDerivAt_const y C).sub h1).congr_deriv (by ring)
    have hpow : HasDerivAt (fun z ↦ (barenblattCore m C t z) ^ (m * e))
        (m * e * (barenblattCore m C t y) ^ (m * e - 1) *
          -(2 * pmCoeff m * y * t ^ (-(2 * pmAlpha m)))) y := by
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).comp y hQy
    have hfull := (hpow.const_mul (t ^ (-(m * pmAlpha m)))).congr_of_eventuallyEq hev
    rw [hfull.deriv]
    unfold barenblatt; rw [max_eq_left hy.le]
    have hme_sub : m * e - 1 = e := by dsimp [e]; field_simp [hm1.ne']; ring
    have hte : t ^ (-(m * pmAlpha m)) * t ^ (-(2 * pmAlpha m)) =
        t ^ (-pmAlpha m) * t⁻¹ := by
      rw [← Real.rpow_add ht, ← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 1; unfold pmAlpha; field_simp [(by linarith : m + 1 ≠ 0)]; ring
    have hc : m * e * (2 * pmCoeff m) = pmAlpha m := by
      dsimp [e]; rw [show m * (1 / (m - 1)) * (2 * pmCoeff m) =
        2 * pmCoeff m * m / (m - 1) by ring, hκ]
    rw [hme_sub]
    calc t ^ (-(m * pmAlpha m)) *
          (m * e * (barenblattCore m C t y) ^ e *
            -(2 * pmCoeff m * y * t ^ (-(2 * pmAlpha m))))
        = -(m * e * (2 * pmCoeff m)) * y *
            (t ^ (-(m * pmAlpha m)) * t ^ (-(2 * pmAlpha m))) *
            (barenblattCore m C t y) ^ e := by ring
      _ = -pmAlpha m * y * (t ^ (-pmAlpha m) * t⁻¹) * (barenblattCore m C t y) ^ e := by
          rw [hc, hte]
      _ = -(pmAlpha m * y / t) * (t ^ (-pmAlpha m) * (barenblattCore m C t y) ^ e) := by ring
  -- Differentiate `-(α * y / t) * B(t, y)` wrt `y`: equals `bt` identically!
  have hev_flux : (fun y ↦ deriv (fun z ↦ (barenblatt m C t z) ^ m) y) =ᶠ[nhds x]
      fun y ↦ -(pmAlpha m * y / t) * (t ^ (-pmAlpha m) * (barenblattCore m C t y) ^ e) := by
    filter_upwards [hQ_pos_x.eventually (Ioi_mem_nhds hcore)] with y hy
    rw [hflux_eq y hy]; unfold barenblatt; rw [max_eq_left hy.le]
  have hd_lin : HasDerivAt (fun y ↦ -(pmAlpha m * y / t)) (-(pmAlpha m / t)) x :=
    (((hasDerivAt_id x).const_mul (pmAlpha m)).div_const t).neg.congr_deriv (by ring)
  have hdQx : HasDerivAt (barenblattCore m C t)
      (-(2 * pmCoeff m * x * t ^ (-(2 * pmAlpha m)))) x := by
    unfold barenblattCore
    have h1 := ((hasDerivAt_pow 2 x).const_mul (pmCoeff m)).mul_const (t ^ (-(2 * pmAlpha m)))
    exact ((hasDerivAt_const x C).sub h1).congr_deriv (by ring)
  have hd_B : HasDerivAt (fun y ↦ t ^ (-pmAlpha m) * (barenblattCore m C t y) ^ e)
      (t ^ (-pmAlpha m) * (e * Q ^ (e - 1) *
        (-(2 * pmCoeff m * x * t ^ (-(2 * pmAlpha m)))))) x := by
    have hp : HasDerivAt (fun r ↦ r ^ e) (e * Q ^ (e - 1)) Q :=
      Real.hasDerivAt_rpow_const (Or.inl hcore.ne')
    exact (hp.comp x hdQx).const_mul (t ^ (-pmAlpha m))
  have hd_flux := (hd_lin.mul hd_B).congr_of_eventuallyEq hev_flux
  refine ⟨_, _, hbt_formula, hd_flux, ?_⟩
  have hts1 : t ^ (-pmAlpha m - 1) = t ^ (-pmAlpha m) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have hts2 : t ^ (-(2 * pmAlpha m) - 1) = t ^ (-(2 * pmAlpha m)) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [hts1, hts2]
  ring

/-- **Exact mass conservation** of the 1D Barenblatt–Pattle solution:
`∫_ℝ B(t, x) dx = ∫_ℝ B(1, y) dy` for every `t > 0`! -/
@[main_result, folklore]
theorem barenblatt_mass_conservation (m C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, barenblatt m C t x = ∫ y : ℝ, barenblatt m C 1 y := by
  have hta_pos : 0 < t ^ (-pmAlpha m) := Real.rpow_pos_of_pos ht _
  have hscale : ∀ x : ℝ,
      barenblatt m C t x = t ^ (-pmAlpha m) * barenblatt m C 1 (t ^ (-pmAlpha m) * x) := by
    intro x
    unfold barenblatt barenblattCore
    simp only [Real.one_rpow, one_mul, mul_one]
    congr 3
    have hp : (t ^ (-pmAlpha m)) ^ 2 = t ^ (-(2 * pmAlpha m)) := by
      rw [← Real.rpow_natCast (t ^ (-pmAlpha m)) 2, ← Real.rpow_mul ht.le]
      congr 1; push_cast; ring
    rw [mul_pow, hp]; ring
  calc ∫ x : ℝ, barenblatt m C t x
      = ∫ x : ℝ, t ^ (-pmAlpha m) * barenblatt m C 1 (t ^ (-pmAlpha m) * x) := by
        simp_rw [hscale]
    _ = t ^ (-pmAlpha m) * ∫ x : ℝ, barenblatt m C 1 (t ^ (-pmAlpha m) * x) :=
        integral_const_mul _ _
    _ = t ^ (-pmAlpha m) * (|(t ^ (-pmAlpha m))⁻¹| * ∫ y : ℝ, barenblatt m C 1 y) := by
        rw [Measure.integral_comp_mul_left (barenblatt m C 1) (t ^ (-pmAlpha m))]
        simp [smul_eq_mul]
    _ = ∫ y : ℝ, barenblatt m C 1 y := by
        rw [abs_of_pos (inv_pos.mpr hta_pos), ← mul_assoc,
          mul_inv_cancel₀ hta_pos.ne', one_mul]

end OptimizationDynamics.PDE.Parabolic.PorousMedium
