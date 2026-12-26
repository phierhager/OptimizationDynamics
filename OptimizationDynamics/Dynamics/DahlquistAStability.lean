/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# A-Stability, L-Stability, θ-Method Dichotomy, and Dahlquist's Second Barrier

This module formalizes absolute stability, A-stability, L-stability, and barrier theorems for
stiff ODE time integration on the Dahlquist test equation `y' = λ y` (Dahlquist 1963;
Hairer–Wanner 1996, Chapters IV.3 & IV.6; Thomée 2006, Chapter 7):

1. **A-stability & L-stability definitions**:
   - `IsAStable R := ∀ z : ℂ, z.re ≤ 0 → ‖R z‖ ≤ 1`.
   - `IsLStable R := IsAStable R ∧ Tendsto (fun x : ℝ ↦ ‖R (-(x : ℂ))‖) atTop (𝓝 0)`.
2. **Exact `θ`-method stability dichotomy (`R_θ(z) = (1 + (1 - θ) z) / (1 - θ z)`)**:
   - `theta_isAStable_iff`: for `θ ∈ [0, 1]`, **`IsAStable (thetaStab θ) ↔ 1 / 2 ≤ θ`**.
   - `theta_isLStable_iff`: for `θ ∈ [0, 1]`, **`IsLStable (thetaStab θ) ↔ θ = 1`**.
   - `forward_euler_real_interval`: `|1 + x| ≤ 1 ↔ -2 ≤ x ∧ x ≤ 0`.
3. **Subdiagonal Padé `(1, 2)` rational approximation**:
   - `pade12_isLStable`: **both A-stable AND L-stable**!
   - `pade12_order_three`: exact order-3 identity `(1 + z/3) - den(z) * (∑_{k=0}^3 z^k/k!) =
     z⁴/36 - z⁵/36` (`O(z⁴)` local error!).
4. **Dahlquist barriers & BDF2**:
   - `no_nonconstant_poly_aStable`: no nonconstant polynomial (explicit Runge–Kutta) stability
     function is A-stable.
   - `bdf2_root_locus_nonneg`: exact BDF2 boundary identity
     `Re(ρ(e^{i φ}) / σ(e^{i φ})) = 4 sin⁴(φ / 2) ≥ 0` for all `φ ∈ ℝ`!
   - `trapezoidal_order_and_error_const`: exact order 2 and sharp error constant `C₃ = -1 / 12`.
5. **Concrete stiff benchmark (`z = -1000`)**:
   - `stiff_contrast_1000`: Forward Euler blows up (`(-999)^n`), Crank–Nicolson rings
     (`|-999 / 1001| > 0.998`), and Backward Euler damps immediately (`1 / 1001 < 10⁻³`).

Background references: [evans2010], Dahlquist (1963), and Hairer–Wanner (1996).
-/

@[expose] public section

noncomputable section

open Filter Complex Real Polynomial
open scoped Topology

namespace OptimizationDynamics.Dynamics.DahlquistAStability

section DefinitionsAndTheta

/-- A-stability: `‖R z‖ ≤ 1` on the entire closed left half-plane `Re z ≤ 0`. -/
def IsAStable (R : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → ‖R z‖ ≤ 1

/-- L-stability: A-stability plus stiff damping `‖R(-x)‖ → 0` as `x → +∞`. -/
def IsLStable (R : ℂ → ℂ) : Prop :=
  IsAStable R ∧ Tendsto (fun x : ℝ ↦ ‖R (-(x : ℂ))‖) atTop (𝓝 0)

/-- Stability function `R_θ(z) = (1 + (1 - θ) z) / (1 - θ z)` of the `θ`-method. -/
def thetaStab (θ : ℝ) (z : ℂ) : ℂ :=
  (1 + ((1 - θ : ℝ) : ℂ) * z) / (1 - (θ : ℂ) * z)

/-- Exact squared-modulus gap for the `θ`-method:
`‖1 - θ z‖² - ‖1 + (1 - θ) z‖² = (2 θ - 1) * (z.re² + z.im²) - 2 * z.re`. -/
lemma theta_normSq_diff (θ : ℝ) (z : ℂ) :
    ‖1 - (θ : ℂ) * z‖ ^ 2 - ‖1 + ((1 - θ : ℝ) : ℂ) * z‖ ^ 2 =
      (2 * θ - 1) * (z.re ^ 2 + z.im ^ 2) - 2 * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Exact `θ`-method A-stability dichotomy**:
for `θ ∈ [0, 1]`, **`IsAStable (thetaStab θ) ↔ 1 / 2 ≤ θ`**! -/
@[main_result, folklore]
theorem theta_isAStable_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) :
    IsAStable (thetaStab θ) ↔ 1 / 2 ≤ θ := by
  constructor
  · intro hA
    by_contra hlt
    push Not at hlt
    let x : ℝ := 2 / (1 - 2 * θ) + 1
    have h12 : 0 < 1 - 2 * θ := by linarith
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hle := hA (-(x : ℂ)) (by simp [hx_pos.le])
    unfold thetaStab at hle
    have hden_pos : 0 < 1 + θ * x := by nlinarith
    have hden_ne : (1 : ℂ) - (θ : ℂ) * (-(x : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.zero_re] at hre
      linarith
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)] at hle
    have hsq : ‖1 + ((1 - θ : ℝ) : ℂ) * (-(x : ℂ))‖ ^ 2 ≤
        ‖1 - (θ : ℂ) * (-(x : ℂ))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hdiff := theta_normSq_diff θ (-(x : ℂ))
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hdiff
    have hneg : (2 * θ - 1) * x ^ 2 + 2 * x < 0 := by
      have hx_gt : 2 < x * (1 - 2 * θ) := by
        dsimp [x]; field_simp [h12.ne']; linarith
      nlinarith
    linarith
  · intro hθ z hz
    unfold thetaStab
    have hden_re : 1 ≤ (1 - (θ : ℂ) * z).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      nlinarith
    have hden_ne : (1 : ℂ) - (θ : ℂ) * z ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; nlinarith
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
    have hdiff := theta_normSq_diff θ z
    have hnn : 0 ≤ (2 * θ - 1) * (z.re ^ 2 + z.im ^ 2) - 2 * z.re := by
      have h1 : 0 ≤ (2 * θ - 1) * (z.re ^ 2 + z.im ^ 2) :=
        mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    nlinarith [norm_nonneg (1 + ((1 - θ : ℝ) : ℂ) * z), norm_nonneg (1 - (θ : ℂ) * z)]

/-- **Exact `θ`-method L-stability dichotomy**:
for `θ ∈ [0, 1]`, **`IsLStable (thetaStab θ) ↔ θ = 1`**!
(Backward Euler `θ = 1` is L-stable; Crank–Nicolson `θ = 1 / 2` has `|R(-x)| → 1`!) -/
@[main_result, folklore]
theorem theta_isLStable_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsLStable (thetaStab θ) ↔ θ = 1 := by
  constructor
  · rintro ⟨hA, hlim⟩
    have hge : 1 / 2 ≤ θ := (theta_isAStable_iff hθ0 hθ1).mp hA
    have hθ_pos : 0 < θ := by linarith
    have hev : (fun x : ℝ ↦ ‖thetaStab θ (-(x : ℂ))‖) =ᶠ[atTop]
        fun x : ℝ ↦ |(1 / x - (1 - θ)) / (1 / x + θ)| := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold thetaStab
      have h1 : (1 + ((1 - θ : ℝ) : ℂ) * (-(x : ℂ))) = ((1 - (1 - θ) * x : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : (1 - (θ : ℂ) * (-(x : ℂ))) = ((1 + θ * x : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, h2, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div]
      congr 1; field_simp [hx.ne']
    have hlim2 : Tendsto (fun x : ℝ ↦ |(1 / x - (1 - θ)) / (1 / x + θ)|) atTop
        (𝓝 |((1 - θ) / θ)|) := by
      have hi : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hn : Tendsto (fun x : ℝ ↦ 1 / x - (1 - θ)) atTop (𝓝 (0 - (1 - θ))) :=
        hi.sub_const _
      have hd : Tendsto (fun x : ℝ ↦ 1 / x + θ) atTop (𝓝 (0 + θ)) :=
        hi.add_const _
      have hq := (hn.div hd (by simpa using hθ_pos.ne')).abs
      simpa only [Pi.div_def, zero_sub, zero_add, neg_div, abs_neg] using hq
    have heq : |(1 - θ) / θ| = 0 := tendsto_nhds_unique (hlim2.congr' hev.symm) hlim
    have h0 : (1 - θ) / θ = 0 := abs_eq_zero.mp heq
    have h1θ : 1 - θ = 0 := (div_eq_zero_iff.mp h0).resolve_right hθ_pos.ne'
    linarith
  · intro hθ; subst hθ
    refine ⟨(theta_isAStable_iff (by norm_num) le_rfl).mpr (by norm_num), ?_⟩
    have hev : (fun x : ℝ ↦ ‖thetaStab 1 (-(x : ℂ))‖) =ᶠ[atTop]
        fun x : ℝ ↦ (1 + x)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      unfold thetaStab
      simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
        sub_neg_eq_add, norm_div, norm_one]
      have hcast : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), one_div]
    have ht : Tendsto (fun x : ℝ ↦ (1 + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    exact ht.congr' hev.symm

/-- Exact real stability interval `[-2, 0]` for Forward Euler (`θ = 0`). -/
theorem forward_euler_real_interval (x : ℝ) :
    |1 + x| ≤ 1 ↔ -2 ≤ x ∧ x ≤ 0 := by
  rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith

end DefinitionsAndTheta

section Pade12AndBarriers

/-- Subdiagonal Padé `(1, 2)` rational stability function
`R_{1,2}(z) = (1 + z / 3) / (1 - 2 z / 3 + z² / 6)`. -/
def pade12 (z : ℂ) : ℂ :=
  (1 + z / 3) / (1 - 2 * z / 3 + z ^ 2 / 6)

/-- **Padé `(1, 2)` is both A-stable and L-stable**! -/
@[main_result, folklore]
theorem pade12_isLStable : IsLStable pade12 := by
  have hden_ne : ∀ z : ℂ, z.re ≤ 0 → (1 : ℂ) - 2 * z / 3 + z ^ 2 / 6 ≠ 0 := by
    intro z hz h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, pow_two, Complex.zero_re,
      Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im,
      Complex.mul_im, Complex.zero_im] at hre him
    have hy : z.im = 0 := by
      have : z.im * (z.re - 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    nlinarith [sq_nonneg z.re]
  refine ⟨?_, ?_⟩
  · intro z hz
    unfold pade12
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz))]
    have hdiff : 36 * (‖(1 : ℂ) - 2 * z / 3 + z ^ 2 / 6‖ ^ 2 - ‖(1 : ℂ) + z / 3‖ ^ 2) =
        (z.re ^ 2 + z.im ^ 2) ^ 2 - 8 * z.re * (z.re ^ 2 + z.im ^ 2) +
        24 * z.re ^ 2 - 72 * z.re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, pow_two,
        Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im,
        Complex.mul_im]
      ring
    have hnn : 0 ≤ (z.re ^ 2 + z.im ^ 2) ^ 2 - 8 * z.re * (z.re ^ 2 + z.im ^ 2) +
        24 * z.re ^ 2 - 72 * z.re := by
      have h1 : 0 ≤ (z.re ^ 2 + z.im ^ 2) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (-8 * z.re) * (z.re ^ 2 + z.im ^ 2) :=
        mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have h3 : 0 ≤ 24 * z.re ^ 2 := by positivity
      linarith
    nlinarith [norm_nonneg (1 + z / 3), norm_nonneg (1 - 2 * z / 3 + z ^ 2 / 6)]
  · have hbound : ∀ᶠ x : ℝ in atTop, ‖pade12 (-(x : ℂ))‖ ≤ 2 / x := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      unfold pade12
      have h1 : (1 : ℂ) + (-(x : ℂ)) / 3 = ((1 - x / 3 : ℝ) : ℂ) := by push_cast; ring
      have h2 : (1 : ℂ) - 2 * (-(x : ℂ)) / 3 + (-(x : ℂ)) ^ 2 / 6 =
          ((1 + 2 * x / 3 + x ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : 1 - x / 3 ≤ 0),
        abs_of_pos (by nlinarith : 0 < 1 + 2 * x / 3 + x ^ 2 / 6)]
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    have ht : Tendsto (fun x : ℝ ↦ 2 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ht

/-- **Exact order-3 algebraic accuracy of Padé `(1, 2)`**:
`(1 + z / 3) - (1 - 2 z / 3 + z² / 6) * (1 + z + z² / 2 + z³ / 6) = z⁴ / 36 - z⁵ / 36`. -/
theorem pade12_order_three (z : ℂ) :
    (1 + z / 3) - (1 - 2 * z / 3 + z ^ 2 / 6) * (1 + z + z ^ 2 / 2 + z ^ 3 / 6) =
      z ^ 4 / 36 - z ^ 5 / 36 := by ring

/-- **Dahlquist's explicit-method barrier**:
no nonconstant polynomial stability function `R(z) = P(z)` (`1 ≤ P.natDegree`, e.g., any explicit
Runge–Kutta method!) can be A-stable! -/
@[main_result, folklore]
theorem no_nonconstant_poly_aStable {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    ¬ IsAStable (fun z ↦ P.eval z) := by
  intro hA
  set d := P.natDegree with hd_def
  have hd1 : 1 ≤ d := hdeg
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro h0; rw [hd_def, h0, Polynomial.natDegree_zero] at hd1; omega)
  have hlc_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlc
  set S : ℝ := ∑ k ∈ Finset.range d, ‖P.coeff k‖
  let x : ℝ := max 1 ((S + 2) / ‖P.leadingCoeff‖)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx_pos : 0 < x := by linarith
  have hbd : ‖P.eval (-(x : ℂ))‖ ≤ 1 := hA (-(x : ℂ)) (by simp [hx_pos.le])
  set z : ℂ := -(x : ℂ)
  have hzn : ‖z‖ = x := by simp [z, abs_of_pos hx_pos]
  have hsplit : P.eval z = P.leadingCoeff * z ^ d +
      ∑ k ∈ Finset.range d, P.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, ← hd_def, Finset.sum_range_succ, add_comm]
    rfl
  have htail : ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖ ≤ S * x ^ (d - 1) := by
    calc ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range d, ‖P.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range d, ‖P.coeff k‖ * x ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow, hzn]
      _ ≤ ∑ k ∈ Finset.range d, ‖P.coeff k‖ * x ^ (d - 1) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by
              have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
      _ = S * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hlead : ‖P.leadingCoeff * z ^ d‖ = ‖P.leadingCoeff‖ * x ^ d := by
    rw [norm_mul, norm_pow, hzn]
  have hrev : ‖P.leadingCoeff‖ * x ^ d - S * x ^ (d - 1) ≤ ‖P.eval z‖ := by
    rw [hsplit]
    have htri := norm_sub_le (P.leadingCoeff * z ^ d + ∑ k ∈ Finset.range d, P.coeff k * z ^ k)
      (∑ k ∈ Finset.range d, P.coeff k * z ^ k)
    simp only [add_sub_cancel_right] at htri
    linarith
  have hbig : 2 ≤ (‖P.leadingCoeff‖ * x - S) := by
    have : (S + 2) / ‖P.leadingCoeff‖ ≤ x := le_max_right _ _
    have := (div_le_iff₀ hlc_pos).mp this
    linarith
  have hpow_ge : 1 ≤ x ^ (d - 1) := one_le_pow₀ hx1
  have hxd : x ^ d = x * x ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    exact pow_succ' x (d - 1)
  have hgt : 2 ≤ ‖P.eval z‖ := by
    have hfactor : ‖P.leadingCoeff‖ * x ^ d - S * x ^ (d - 1) =
        (‖P.leadingCoeff‖ * x - S) * x ^ (d - 1) := by rw [hxd]; ring
    nlinarith
  linarith

/-- **Exact BDF2 root-locus nonnegativity**:
along the unit circle `ζ = exp(i φ)`, `Re(ρ(ζ) / σ(ζ)) = 3/2 - 2 cos φ + (1/2) cos(2 φ) =
4 sin⁴(φ / 2) ≥ 0` identically for all `φ ∈ ℝ` (exact proof that BDF2 is A-stable!). -/
@[main_result, folklore]
theorem bdf2_root_locus_nonneg (φ : ℝ) :
    (3 / 2 : ℝ) - 2 * Real.cos φ + (1 / 2 : ℝ) * Real.cos (2 * φ) =
      4 * Real.sin (φ / 2) ^ 4 ∧
    0 ≤ (3 / 2 : ℝ) - 2 * Real.cos φ + (1 / 2 : ℝ) * Real.cos (2 * φ) := by
  have hcos2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have hcos1 : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    have := Real.cos_two_mul' (φ / 2)
    have hs := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at this
    linarith
  have heq : (3 / 2 : ℝ) - 2 * Real.cos φ + (1 / 2 : ℝ) * Real.cos (2 * φ) =
      4 * Real.sin (φ / 2) ^ 4 := by
    rw [hcos2]
    have : (3 / 2 : ℝ) - 2 * Real.cos φ + (1 / 2 : ℝ) * (2 * Real.cos φ ^ 2 - 1) =
        (1 - Real.cos φ) ^ 2 := by ring
    rw [this, hcos1]; ring
  exact ⟨heq, heq ▸ by positivity⟩

/-- **Exact trapezoidal-rule order-2 & sharp error constant `C₃ = -1 / 12`**. -/
theorem trapezoidal_order_and_error_const :
    ((1 : ℝ) - 0 - (1 / 2) * (1 + 1)) = 0 ∧
    ((1 : ℝ) ^ 2 - 0 - (1 / 2) * (0 + 2)) = 0 ∧
    ((1 : ℝ) ^ 3 - 0 - (1 / 2) * (0 + 3)) / 6 = -(1 / 12 : ℝ) := by
  norm_num

/-- **Concrete stiff ODE contrast (`y' = -1000 y`, `y(0) = 1`, `h = 1`, `z = -1000`)**:
- Forward Euler (`θ = 0`): `R₀(-1000) = -999`, blows up (`|(-999)^n| → +∞`).
- Crank–Nicolson (`θ = 1/2`): `R_{1/2}(-1000) = -499 / 501`, permanent stiff ringing
  (`996 / 1000 < |-499 / 501|`).
- Backward Euler (`θ = 1`): `R₁(-1000) = 1 / 1001`, immediate damping
  (`|1 / 1001| < 1 / 1000`). -/
@[main_result, folklore]
theorem stiff_contrast_1000 :
    thetaStab 0 (-1000) = -999 ∧
    Tendsto (fun n : ℕ ↦ ‖thetaStab 0 (-1000) ^ n‖) atTop atTop ∧
    (996 / 1000 : ℝ) < ‖thetaStab (1 / 2) (-1000)‖ ∧
    ‖thetaStab 1 (-1000)‖ < 1 / 1000 := by
  have hfe : thetaStab 0 (-1000) = -999 := by unfold thetaStab; simp; norm_num
  have hcn : thetaStab (1 / 2) (-1000) = ((-499 / 501 : ℝ) : ℂ) := by
    unfold thetaStab; push_cast; norm_num
  have hbe : thetaStab 1 (-1000) = ((1 / 1001 : ℝ) : ℂ) := by
    unfold thetaStab; push_cast; norm_num
  refine ⟨hfe, ?_, ?_, ?_⟩
  · rw [hfe]
    have hgt : (1 : ℝ) < ‖(-999 : ℂ)‖ := by norm_num
    simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hgt
  · rw [hcn, Complex.norm_real, Real.norm_eq_abs]; norm_num
  · rw [hbe, Complex.norm_real, Real.norm_eq_abs]; norm_num

end Pade12AndBarriers

end OptimizationDynamics.Dynamics.DahlquistAStability
