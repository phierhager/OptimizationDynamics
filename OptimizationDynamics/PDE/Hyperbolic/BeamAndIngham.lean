/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Ingham's nonharmonic Fourier inequality and 1D Euler–Bernoulli beam observability

Formalizes Ingham's (1936) nonharmonic Fourier inequalities with explicit constants and applies
them to the 1D Euler–Bernoulli beam `u_{tt} + u_{xxxx} = 0` (Evans §7.2, Pazy Ch. 7):

1. **Exact Ingham cosine-squared kernel transform** (`inghamWeight`,
   `inghamCosSq_fourier_eq`, `inghamCosSq_fourier_abs_le`):
   for `h(t) = cos²(π t / T)` on `[-T/2, T/2]`, proves the exact Fourier transform
   `H(ξ) = (T / 2) sin(T ξ / 2) / ((T ξ / 2) (1 - (T ξ / (2 π))²))`
   with `H(0) = T / 2` and sharp `O(1 / |ξ|³)` decay
   `|H(ξ)| ≤ (T / 2) / (π u (u² - 1))` for `u = T |ξ| / (2 π) > 1`.
2. **Ingham's nonharmonic Fourier upper and lower bounds**
   (`ingham_weighted_two_sided`, `ingham_lower_bound`, `ingham_upper_bound`):
   for ANY finite family of real frequencies `ω : Fin N → ℝ` with uniform gap
   `∀ i ≠ j, γ ≤ |ω i - ω j|` (`γ > 0`) and `R = T γ / (2 π) > 1`, sets
   `η(R) = 4 / (π R (R² - 1))` and proves:
   - `(T / 2) (1 - η(R)) ∑ |c_k|² ≤ ∫_{-T/2}^{T/2} ‖∑ c_k e^{i ω_k t}‖² dt`;
   - `∫_{-T/2}^{T/2} ‖∑ c_k e^{i ω_k t}‖² dt ≤ 2 T (1 + η(2 R)) ∑ |c_k|²`.
3. **1D Euler–Bernoulli beam energy, dissipation, and arbitrarily short-time observability**
   (`beam1D_energy_conserved_hinged`, `beam1D_boundary_damping_antitone`,
   `beam1D_quadratic_gap`, `beam1D_short_time_high_freq_observability`):
   proves exact energy conservation for hinged beams, energy dissipation under shear/moment
   boundary feedback, the growing spectral gap `(2 N₀ + 3) π²` for `ω_k = (k + 1)² π²`, and
   exact high-frequency observability on `[-T/2, T/2]` for **every arbitrarily short `T > 0`**.

## References

* [evans2010]
* [pazy1983]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham

section InghamInequality

/-- Elementary telescoping harmonic-square bound: `∑_{m=0}^{N-1} 1 / (m + 1)² ≤ 2`. -/
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ range N, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ n : ℕ, ∑ m ∈ range n, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
      if n = 0 then 0 else 2 - 1 / (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      cases n with
      | zero => simp; norm_num
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            1 / ((k + 1 : ℕ) : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
          rw [div_sub_div _ _ hk1.ne' hk2.ne']
          have hnum : (1 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) * 1 = 1 := by ring
          rw [hnum]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk2) (by nlinarith)
        push_cast at ih hstep ⊢
        linarith
  have hn := h N
  split_ifs at hn with h0
  · linarith
  · have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-- Ingham's cosine-squared window weight `h_T(t) = cos²(π t / T)` supported on `[-T/2, T/2]`. -/
def inghamWeight (T t : ℝ) : ℝ :=
  Real.cos (Real.pi * t / T) ^ 2

lemma inghamWeight_nonneg (T t : ℝ) : 0 ≤ inghamWeight T t := sq_nonneg _

lemma inghamWeight_le_one (T t : ℝ) : inghamWeight T t ≤ 1 := by
  unfold inghamWeight
  exact Real.cos_sq_le_one _

lemma inghamWeight_half_ge_half {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (-T / 2) (T / 2)) :
    (1 / 2 : ℝ) ≤ inghamWeight (2 * T) t := by
  unfold inghamWeight
  have harg : |Real.pi * t / (2 * T)| ≤ Real.pi / 4 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * T)]
    have htabs : |t| ≤ T / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    calc Real.pi * |t| / (2 * T)
        ≤ Real.pi * (T / 2) / (2 * T) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htabs Real.pi_pos.le) (by positivity)
      _ = Real.pi / 4 := by field_simp [hT.ne']; ring
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi * t / (2 * T)) := by
    have h1 : Real.cos (Real.pi / 4) ≤ Real.cos |Real.pi * t / (2 * T)| :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, harg.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        harg
    rwa [Real.cos_abs, Real.cos_pi_div_four] at h1
  have hsq := (sq_le_sq₀ (by positivity) (by linarith [Real.sqrt_nonneg 2])).mpr hcos
  have hlhs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

/-- Integral of `cos(a t)` over `[-T/2, T/2]` equals `2 sin(a T / 2) / a` for `a ≠ 0`. -/
private lemma integral_cos_symm {a T : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T / 2)..(T / 2), Real.cos (a * t) = 2 * Real.sin (a * T / 2) / a := by
  have hd : ∀ t ∈ uIcc (-T / 2) (T / 2),
      HasDerivAt (fun r ↦ Real.sin (a * r) / a) (Real.cos (a * t)) t := fun t _ ↦ by
    have h := ((Real.hasDerivAt_sin (a * t)).comp t
      ((hasDerivAt_id' t).const_mul a)).div_const a
    exact h.congr_deriv (by field_simp [ha])
  have hc : Continuous (fun t : ℝ ↦ Real.cos (a * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have h1 : a * (-T / 2) = -(a * T / 2) := by ring
  have h2 : a * (T / 2) = a * T / 2 := by ring
  rw [h1, h2, Real.sin_neg]
  field_simp [ha]; ring

/-- Value of the Ingham kernel integral at `ξ = 0`: `∫_{-T/2}^{T/2} cos²(π t / T) dt = T / 2`. -/
lemma inghamCosSq_fourier_zero {T : ℝ} (hT : 0 < T) :
    ∫ t in (-T / 2)..(T / 2), inghamWeight T t = T / 2 := by
  have hrew : (fun t : ℝ ↦ inghamWeight T t) =
      fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 * Real.pi / T) * t) := by
    ext t; unfold inghamWeight
    have h := Real.cos_two_mul (Real.pi * t / T)
    rw [show 2 * (Real.pi * t / T) = (2 * Real.pi / T) * t by ring] at h
    linarith
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((2 * Real.pi / T) * t)) volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hi2,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_symm (by positivity : 2 * Real.pi / T ≠ 0)]
  have hsin : Real.sin (2 * Real.pi / T * T / 2) = 0 := by
    rw [show 2 * Real.pi / T * T / 2 = Real.pi by field_simp [hT.ne'], Real.sin_pi]
  rw [hsin]; ring

/-- **Exact closed form of the Ingham `cos²` Fourier transform**:
for `T > 0` and `|ξ| > 2 π / T`,
`∫_{-T/2}^{T/2} cos²(π t / T) cos(ξ t) dt =
  (T / 2) sin(T ξ / 2) / ((T ξ / 2) (1 - (T ξ / (2 π))²))`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem inghamCosSq_fourier_eq {T ξ : ℝ} (hT : 0 < T) (hξ : 2 * Real.pi / T < |ξ|) :
    ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos (ξ * t) =
      (T / 2) * Real.sin (T * ξ / 2) /
        ((T * ξ / 2) * (1 - (T * ξ / (2 * Real.pi)) ^ 2)) := by
  have hω : 0 < 2 * Real.pi / T := by positivity
  have hξ_ne : ξ ≠ 0 := by
    intro h0; subst h0; simp at hξ; linarith
  have hsum_ne : ξ + 2 * Real.pi / T ≠ 0 := by
    intro h0
    have : |ξ| = 2 * Real.pi / T := by
      have : ξ = -(2 * Real.pi / T) := by linarith
      rw [this, abs_neg, abs_of_pos hω]
    linarith
  have hdiff_ne : ξ - 2 * Real.pi / T ≠ 0 := by
    intro h0
    have : |ξ| = 2 * Real.pi / T := by
      have : ξ = 2 * Real.pi / T := by linarith
      rw [this, abs_of_pos hω]
    linarith
  have hrew : (fun t : ℝ ↦ inghamWeight T t * Real.cos (ξ * t)) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.cos (ξ * t) +
        (1 / 4 : ℝ) * Real.cos ((ξ + 2 * Real.pi / T) * t) +
        (1 / 4 : ℝ) * Real.cos ((ξ - 2 * Real.pi / T) * t) := by
    ext t; unfold inghamWeight
    have h1 := Real.cos_two_mul (Real.pi * t / T)
    rw [show 2 * (Real.pi * t / T) = (2 * Real.pi / T) * t by ring] at h1
    have hcs := Real.cos_sub (ξ * t) ((2 * Real.pi / T) * t)
    have hca := Real.cos_add (ξ * t) ((2 * Real.pi / T) * t)
    rw [show (ξ + 2 * Real.pi / T) * t = ξ * t + (2 * Real.pi / T) * t by ring,
      show (ξ - 2 * Real.pi / T) * t = ξ * t - (2 * Real.pi / T) * t by ring]
    have hcos_sq : Real.cos (Real.pi * t / T) ^ 2 =
        (1 + Real.cos ((2 * Real.pi / T) * t)) / 2 := by linarith
    have hprod : 2 * Real.cos (ξ * t) * Real.cos ((2 * Real.pi / T) * t) =
        Real.cos (ξ * t - (2 * Real.pi / T) * t) +
        Real.cos (ξ * t + (2 * Real.pi / T) * t) := by linarith
    rw [hcos_sq]
    linarith
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (ξ * t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos ((ξ + 2 * Real.pi / T) * t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos ((ξ - 2 * Real.pi / T) * t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_symm hξ_ne, integral_cos_symm hsum_ne, integral_cos_symm hdiff_ne]
  have hsp : Real.sin ((ξ + 2 * Real.pi / T) * T / 2) = -Real.sin (T * ξ / 2) := by
    rw [show (ξ + 2 * Real.pi / T) * T / 2 = T * ξ / 2 + Real.pi by field_simp [hT.ne'],
      Real.sin_add_pi]
  have hsm : Real.sin ((ξ - 2 * Real.pi / T) * T / 2) = -Real.sin (T * ξ / 2) := by
    rw [show (ξ - 2 * Real.pi / T) * T / 2 = T * ξ / 2 - Real.pi by field_simp [hT.ne'],
      Real.sin_sub_pi]
  rw [hsp, hsm, show ξ * T / 2 = T * ξ / 2 by ring]
  have hden_ne : 1 - (T * ξ / (2 * Real.pi)) ^ 2 ≠ 0 := by
    intro h0
    have hsq : (T * |ξ| / (2 * Real.pi)) ^ 2 = 1 := by
      have heq : (T * |ξ| / (2 * Real.pi)) ^ 2 = (T * ξ / (2 * Real.pi)) ^ 2 := by
        calc (T * |ξ| / (2 * Real.pi)) ^ 2
            = T ^ 2 * |ξ| ^ 2 / (2 * Real.pi) ^ 2 := by ring
          _ = T ^ 2 * ξ ^ 2 / (2 * Real.pi) ^ 2 := by rw [sq_abs]
          _ = (T * ξ / (2 * Real.pi)) ^ 2 := by ring
      rw [heq]; linarith
    have hu : 1 < T * |ξ| / (2 * Real.pi) := by
      rw [one_lt_div (by positivity)]
      have := (div_lt_iff₀ hT).mp hξ
      linarith
    nlinarith
  have h1 : T * ξ - 2 * Real.pi ≠ 0 := by
    intro h0; apply hdiff_ne
    have : ξ = 2 * Real.pi / T := by field_simp [hT.ne']; linarith
    rw [this, sub_self]
  have h2 : T * ξ + 2 * Real.pi ≠ 0 := by
    intro h0; apply hsum_ne
    have : ξ = -(2 * Real.pi / T) := by field_simp [hT.ne']; linarith
    rw [this]; ring
  have hdn2 : -(T ^ 2 * ξ ^ 2) + Real.pi ^ 2 * 4 ≠ 0 := by
    intro h0; apply hden_ne
    have h4 : (2 * Real.pi) ^ 2 = Real.pi ^ 2 * 4 := by ring
    field_simp [Real.pi_ne_zero]; linarith
  field_simp [hT.ne', hξ_ne, hsum_ne, hdiff_ne, Real.pi_ne_zero, hden_ne, h1, h2, hdn2]
  rw [eq_div_iff (by intro h; apply hdn2; norm_num at h; linarith :
      (2 : ℝ) ^ 2 * Real.pi ^ 2 - T ^ 2 * ξ ^ 2 ≠ 0)]
  ring

/-- **Sharp `O(1 / u³)` decay bound** for the Ingham `cos²` Fourier transform:
for `u = T |ξ| / (2 π) > 1`,
`|∫_{-T/2}^{T/2} cos²(π t / T) cos(ξ t) dt| ≤ (T / 2) / (π u (u² - 1))`. -/
lemma inghamCosSq_fourier_abs_le {T ξ : ℝ} (hT : 0 < T) (hξ : 2 * Real.pi / T < |ξ|) :
    let u := T * |ξ| / (2 * Real.pi)
    |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos (ξ * t)| ≤
      (T / 2) * (1 / (Real.pi * u * (u ^ 2 - 1))) := by
  intro u
  rw [inghamCosSq_fourier_eq hT hξ, abs_div, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < T / 2)]
  have hu : 1 < u := by
    dsimp only [u]; rw [one_lt_div (by positivity)]
    have := (div_lt_iff₀ hT).mp hξ; linarith
  have h1 : |T * ξ / 2| = Real.pi * u := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [u]; field_simp [Real.pi_ne_zero]
  have h2 : |1 - (T * ξ / (2 * Real.pi)) ^ 2| = u ^ 2 - 1 := by
    have hsq : (T * ξ / (2 * Real.pi)) ^ 2 = u ^ 2 :=
      calc (T * ξ / (2 * Real.pi)) ^ 2
          = T ^ 2 * ξ ^ 2 / (2 * Real.pi) ^ 2 := by ring
        _ = T ^ 2 * |ξ| ^ 2 / (2 * Real.pi) ^ 2 := by rw [sq_abs]
        _ = u ^ 2 := by dsimp only [u]; rw [div_pow, mul_pow, mul_pow]
    rw [hsq, abs_of_neg (by nlinarith : 1 - u ^ 2 < 0)]; ring
  rw [h1, h2]
  have hsin : |Real.sin (T * ξ / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hden_pos : 0 < Real.pi * u * (u ^ 2 - 1) := by
    have : 0 < u ^ 2 - 1 := by nlinarith
    positivity
  calc (T / 2) * |Real.sin (T * ξ / 2)| / (Real.pi * u * (u ^ 2 - 1))
      ≤ (T / 2) * 1 / (Real.pi * u * (u ^ 2 - 1)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsin (by positivity)) hden_pos.le
    _ = (T / 2) * (1 / (Real.pi * u * (u ^ 2 - 1))) := by ring

/-- Oddness cancellation: `∫_{-T/2}^{T/2} cos²(π t / T) sin(ξ t) dt = 0`. -/
private lemma inghamCosSq_sin_zero (T ξ : ℝ) :
    ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.sin (ξ * t) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -T / 2) (b := T / 2)
    (f := fun t ↦ inghamWeight T t * Real.sin (ξ * t))
  have hlim1 : -(T / 2) = -T / 2 := by ring
  have hlim2 : -(-T / 2) = T / 2 := by ring
  rw [hlim1, hlim2] at h
  have hodd : (fun t : ℝ ↦ inghamWeight T (-t) * Real.sin (ξ * (-t))) =
      fun t : ℝ ↦ -(inghamWeight T t * Real.sin (ξ * t)) := by
    ext t; unfold inghamWeight
    rw [show Real.pi * (-t) / T = -(Real.pi * t / T) by ring, Real.cos_neg,
      show ξ * (-t) = -(ξ * t) by ring, Real.sin_neg]
    ring
  rw [hodd, intervalIntegral.integral_neg] at h
  linarith

private lemma strictMono_gap_mul_le {N : ℕ} {γ : ℝ} {ω : Fin N → ℝ}
    (hmono : StrictMono ω) (hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j|)
    (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) * γ ≤ ω ⟨b, hb⟩ - ω ⟨a, ha⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hab h)
      have hb' : b < N := Nat.lt_of_succ_lt hb
      have hih := ih hb' hab'
      have h1 : γ ≤ |ω ⟨b + 1, hb⟩ - ω ⟨b, hb'⟩| :=
        hgap _ _ (by intro he; exact Nat.succ_ne_self b (congrArg Fin.val he))
      have hpos : ω ⟨b, hb'⟩ < ω ⟨b + 1, hb⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b))
      rw [abs_of_pos (sub_pos.mpr hpos)] at h1
      have hsub : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show b + 1 - a = (b - a) + 1 by omega)
      rw [hsub]; linarith

/-- Off-diagonal kernel sum bound for a strictly increasing gap-`γ` sequence:
`∑_{k ≠ j} |H(ω_j - ω_k)| ≤ (T / 2) * (4 / (π R (R² - 1)))` where `R = T γ / (2 π) > 1`. -/
private lemma ingham_offdiag_sum_le {N : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hR : 1 < T * γ / (2 * Real.pi))
    {ω : Fin N → ℝ} (hmono : StrictMono ω)
    (hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j|)
    (j : Fin N) :
    ∑ k ∈ univ.erase j,
      |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| ≤
      (T / 2) * (4 / (Real.pi * (T * γ / (2 * Real.pi)) *
        ((T * γ / (2 * Real.pi)) ^ 2 - 1))) := by
  let R : ℝ := T * γ / (2 * Real.pi)
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  let distN : Fin N → ℕ := fun k ↦ max k.1 j.1 - min k.1 j.1
  have hsep : ∀ k : Fin N, k ≠ j → (distN k : ℝ) * γ ≤ |ω j - ω k| := fun k hkj ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
    · have h := strictMono_gap_mul_le hmono hgap k.1 j.1 k.2 j.2 hlt.le
      have hd : distN k = j.1 - k.1 := by dsimp only [distN]; omega
      rw [hd, abs_of_pos (sub_pos.mpr (hmono hlt))]
      exact h
    · have h := strictMono_gap_mul_le hmono hgap j.1 k.1 j.2 k.2 hgt.le
      have hd : distN k = k.1 - j.1 := by dsimp only [distN]; omega
      rw [hd, abs_of_neg (sub_neg.mpr (hmono hgt)), neg_sub]
      exact h
  let c₀ : ℝ := (T / 2) / (Real.pi * R * (R ^ 2 - 1))
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hterm : ∀ k ∈ univ.erase j,
      |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| ≤
        c₀ * (1 / (distN k : ℝ) ^ 2) := fun k hk ↦ by
    have hkj : k ≠ j := ne_of_mem_erase hk
    have hd_pos : 1 ≤ distN k := by
      have : k.1 ≠ j.1 := Fin.val_ne_of_ne hkj
      dsimp only [distN]; omega
    have hd_r : (1 : ℝ) ≤ (distN k : ℝ) := by exact_mod_cast hd_pos
    have hξ_ge : (distN k : ℝ) * γ ≤ |ω j - ω k| := hsep k hkj
    have hξ_gt : 2 * Real.pi / T < |ω j - ω k| := by
      have h1 : 2 * Real.pi / T < γ := by
        have := (one_lt_div (by positivity : 0 < 2 * Real.pi)).mp hR
        rw [div_lt_iff₀ hT]; linarith
      calc 2 * Real.pi / T < γ := h1
        _ = 1 * γ := (one_mul γ).symm
        _ ≤ (distN k : ℝ) * γ := mul_le_mul_of_nonneg_right hd_r hγ.le
        _ ≤ |ω j - ω k| := hξ_ge
    have hbd := inghamCosSq_fourier_abs_le hT hξ_gt
    dsimp only at hbd
    set u : ℝ := T * |ω j - ω k| / (2 * Real.pi)
    have hu_ge : (distN k : ℝ) * R ≤ u := by
      dsimp only [u, R]
      have h1 := mul_le_mul_of_nonneg_left hξ_ge hT.le
      calc (distN k : ℝ) * (T * γ / (2 * Real.pi))
          = T * ((distN k : ℝ) * γ) / (2 * Real.pi) := by ring
        _ ≤ T * |ω j - ω k| / (2 * Real.pi) := div_le_div_of_nonneg_right h1 (by positivity)
    have hden_ge : (distN k : ℝ) ^ 2 * (R * (R ^ 2 - 1)) ≤ u * (u ^ 2 - 1) := by
      set d : ℝ := (distN k : ℝ)
      have hd2 : d ≤ d ^ 2 := by nlinarith
      have hu2 : d ^ 2 * R ^ 2 ≤ u ^ 2 := by
        have := (sq_le_sq₀ (by positivity) (by positivity)).mpr hu_ge
        rwa [mul_pow] at this
      have hd2_ge1 : 1 ≤ d ^ 2 := by nlinarith
      have hu2_sub : d ^ 2 * (R ^ 2 - 1) ≤ u ^ 2 - 1 := by nlinarith
      calc d ^ 2 * (R * (R ^ 2 - 1))
          = d * R * (d * (R ^ 2 - 1)) := by ring
        _ ≤ d * R * (d ^ 2 * (R ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hd2 hR2.le) (by positivity)
        _ ≤ u * (u ^ 2 - 1) :=
            mul_le_mul hu_ge hu2_sub (by positivity) (by positivity)
    have hfrac : 1 / (Real.pi * u * (u ^ 2 - 1)) ≤
        (1 / (Real.pi * R * (R ^ 2 - 1))) * (1 / (distN k : ℝ) ^ 2) := by
      have hpos_l : 0 < Real.pi * ((distN k : ℝ) ^ 2 * (R * (R ^ 2 - 1))) := by positivity
      calc 1 / (Real.pi * u * (u ^ 2 - 1))
          = 1 / (Real.pi * (u * (u ^ 2 - 1))) := by ring
        _ ≤ 1 / (Real.pi * ((distN k : ℝ) ^ 2 * (R * (R ^ 2 - 1)))) :=
            div_le_div_of_nonneg_left zero_le_one hpos_l
              (mul_le_mul_of_nonneg_left hden_ge Real.pi_pos.le)
        _ = (1 / (Real.pi * R * (R ^ 2 - 1))) * (1 / (distN k : ℝ) ^ 2) := by
            field_simp [Real.pi_ne_zero, hR_pos.ne', hR2.ne',
              show (distN k : ℝ) ≠ 0 by positivity]
    calc |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)|
        ≤ (T / 2) * (1 / (Real.pi * u * (u ^ 2 - 1))) := hbd
      _ ≤ (T / 2) * ((1 / (Real.pi * R * (R ^ 2 - 1))) * (1 / (distN k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = c₀ * (1 / (distN k : ℝ) ^ 2) := by dsimp only [c₀]; ring
  calc ∑ k ∈ univ.erase j,
        |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)|
      ≤ ∑ k ∈ univ.erase j, c₀ * (1 / (distN k : ℝ) ^ 2) := sum_le_sum hterm
    _ = c₀ * ∑ k ∈ univ.erase j, (1 / (distN k : ℝ) ^ 2) := by rw [← mul_sum]
    _ ≤ c₀ * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
        let S_lt : Finset (Fin N) := (univ.erase j).filter (fun k ↦ k.1 < j.1)
        let S_gt : Finset (Fin N) := (univ.erase j).filter (fun k ↦ j.1 < k.1)
        have hpart : univ.erase j = S_lt ∪ S_gt := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, S_lt, S_gt]
          constructor
          · intro h
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hg
            · exact Or.inl ⟨h, hl⟩
            · exact Or.inr ⟨h, hg⟩
          · intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hdisj : Disjoint S_lt S_gt := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [S_lt, S_gt, Finset.mem_filter] at hk1 hk2; omega
        have hlt_le : ∑ k ∈ S_lt, (1 : ℝ) / (distN k : ℝ) ^ 2 ≤ 2 := by
          have hd_eq : ∀ k ∈ S_lt, distN k = j.1 - k.1 := fun k hk ↦ by
            simp only [S_lt, Finset.mem_filter] at hk; dsimp only [distN]; omega
          have hsub : ∀ k ∈ S_lt, (1 : ℝ) / (distN k : ℝ) ^ 2 =
              (1 : ℝ) / (((j.1 - k.1 - 1 : ℕ) : ℝ) + 1) ^ 2 := fun k hk ↦ by
            rw [hd_eq k hk]
            simp only [S_lt, Finset.mem_filter] at hk
            have h1 : j.1 - k.1 - 1 + 1 = j.1 - k.1 := by omega
            congr 2; exact_mod_cast h1.symm
          rw [sum_congr rfl hsub]
          have hinj : Set.InjOn (fun k : Fin N ↦ j.1 - k.1 - 1) S_lt := by
            intro a ha b hb he
            dsimp only at he
            simp only [Finset.mem_coe, S_lt, Finset.mem_filter] at ha hb
            exact Fin.ext (by omega)
          rw [← sum_image (f := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) hinj]
          exact (sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            rcases mem_image.mp hm with ⟨k, hk, rfl⟩
            simp only [S_lt, Finset.mem_filter] at hk
            rw [Finset.mem_range]; omega) (fun _ _ _ ↦ by positivity)).trans (sum_inv_sq_le_two N)
        have hgt_le : ∑ k ∈ S_gt, (1 : ℝ) / (distN k : ℝ) ^ 2 ≤ 2 := by
          have hd_eq : ∀ k ∈ S_gt, distN k = k.1 - j.1 := fun k hk ↦ by
            simp only [S_gt, Finset.mem_filter] at hk; dsimp only [distN]; omega
          have hsub : ∀ k ∈ S_gt, (1 : ℝ) / (distN k : ℝ) ^ 2 =
              (1 : ℝ) / (((k.1 - j.1 - 1 : ℕ) : ℝ) + 1) ^ 2 := fun k hk ↦ by
            rw [hd_eq k hk]
            simp only [S_gt, Finset.mem_filter] at hk
            have h1 : k.1 - j.1 - 1 + 1 = k.1 - j.1 := by omega
            congr 2; exact_mod_cast h1.symm
          rw [sum_congr rfl hsub]
          have hinj : Set.InjOn (fun k : Fin N ↦ k.1 - j.1 - 1) S_gt := by
            intro a ha b hb he
            dsimp only at he
            simp only [Finset.mem_coe, S_gt, Finset.mem_filter] at ha hb
            exact Fin.ext (by omega)
          rw [← sum_image (f := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) hinj]
          exact (sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            rcases mem_image.mp hm with ⟨k, hk, rfl⟩
            simp only [S_gt, Finset.mem_filter] at hk
            rw [Finset.mem_range]; omega) (fun _ _ _ ↦ by positivity)).trans (sum_inv_sq_le_two N)
        rw [hpart, sum_union hdisj]; linarith
    _ = (T / 2) * (4 / (Real.pi * R * (R ^ 2 - 1))) := by dsimp only [c₀]; ring

private lemma continuous_expSum {N : ℕ} (ω : Fin N → ℝ) (c : Fin N → ℂ) :
    Continuous (fun t : ℝ ↦
      ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2) := by
  have h1 : Continuous (fun t : ℝ ↦
      ∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))) :=
    continuous_finsetSum univ fun j _ ↦
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
  exact h1.norm.pow 2

/-- Exact expansion of the weighted `L²` norm of a complex exponential sum via the
real cosine transform of `inghamWeight`. -/
private lemma ingham_weighted_energy_eq {N : ℕ} (T : ℝ) (ω : Fin N → ℝ) (c : Fin N → ℂ) :
    ∫ t in (-T / 2)..(T / 2), inghamWeight T t * ‖∑ j : Fin N, c j *
        Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, (c j * starRingEnd ℂ (c k)).re *
        ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t) := by
  have hpt : (fun t : ℝ ↦ inghamWeight T t * ‖∑ j : Fin N, c j *
      Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2) =
      fun t : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N,
        ((c j * starRingEnd ℂ (c k)).re *
          (inghamWeight T t * Real.cos ((ω j - ω k) * t)) -
         (c j * starRingEnd ℂ (c k)).im *
          (inghamWeight T t * Real.sin ((ω j - ω k) * t))) := by
    ext t
    have hnsq : (‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 : ℝ) =
        ((∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))) *
         starRingEnd ℂ (∑ k : Fin N, c k *
           Complex.exp (Complex.I * ((ω k : ℂ) * (t : ℂ))))).re := by
      have h := Complex.mul_conj
        (∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ))))
      have hre := congrArg Complex.re h
      rw [Complex.normSq_eq_norm_sq] at hre
      exact hre.symm
    rw [hnsq, map_sum, sum_mul_sum, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ))) *
        starRingEnd ℂ (Complex.exp (Complex.I * ((ω k : ℂ) * (t : ℂ)))) =
        Complex.exp (Complex.I * (((ω j - ω k) * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp [Complex.conj_I]; ring
    have hmul_eq : (c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))) *
        starRingEnd ℂ (c k * Complex.exp (Complex.I * ((ω k : ℂ) * (t : ℂ)))) =
        (c j * starRingEnd ℂ (c k)) * Complex.exp (Complex.I * (((ω j - ω k) * t : ℝ) : ℂ)) := by
      rw [map_mul, ← hexp]; ring
    rw [hmul_eq, Complex.mul_re]
    have hce : Complex.exp (Complex.I * (((ω j - ω k) * t : ℝ) : ℂ)) =
        (Real.cos ((ω j - ω k) * t) : ℂ) + (Real.sin ((ω j - ω k) * t) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hce]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero]
    ring
  have hw : Continuous (inghamWeight T) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)).pow 2
  have hint_c : ∀ (j k : Fin N),
      IntervalIntegrable (fun t : ℝ ↦
        (c j * starRingEnd ℂ (c k)).re * (inghamWeight T t * Real.cos ((ω j - ω k) * t)))
        volume (-T / 2) (T / 2) := fun j k ↦
    (continuous_const.mul (hw.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_s : ∀ (j k : Fin N),
      IntervalIntegrable (fun t : ℝ ↦
        (c j * starRingEnd ℂ (c k)).im * (inghamWeight T t * Real.sin ((ω j - ω k) * t)))
        volume (-T / 2) (T / 2) := fun j k ↦
    (continuous_const.mul (hw.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_finsetSum (f := fun j t ↦ ∑ k : Fin N,
      ((c j * starRingEnd ℂ (c k)).re * (inghamWeight T t * Real.cos ((ω j - ω k) * t)) -
       (c j * starRingEnd ℂ (c k)).im * (inghamWeight T t * Real.sin ((ω j - ω k) * t))))
    fun j _ ↦ (continuous_finsetSum univ fun k _ ↦
      (continuous_const.mul (hw.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).sub
      (continuous_const.mul (hw.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))))).intervalIntegrable (-T / 2) (T / 2)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun k t ↦
      (c j * starRingEnd ℂ (c k)).re * (inghamWeight T t * Real.cos ((ω j - ω k) * t)) -
      (c j * starRingEnd ℂ (c k)).im * (inghamWeight T t * Real.sin ((ω j - ω k) * t)))
    fun k _ ↦ (hint_c j k).sub (hint_s j k)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_sub (hint_c j k) (hint_s j k),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    inghamCosSq_sin_zero, mul_zero, sub_zero]

/-- **Ingham's weighted two-sided inequality** (`R = T γ / (2 π) > 1`, `η = 4 / (π R (R² - 1))`):
`(T / 2) (1 - η) ∑ ‖c_k‖² ≤ ∫_{-T/2}^{T/2} cos²(π t / T) ‖∑ c_k e^{i ω_k t}‖² dt
  ≤ (T / 2) (1 + η) ∑ ‖c_k‖²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem ingham_weighted_two_sided {N : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hR : 1 < T * γ / (2 * Real.pi))
    {ω : Fin N → ℝ} (hmono : StrictMono ω)
    (hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j|)
    (c : Fin N → ℂ) :
    let R := T * γ / (2 * Real.pi)
    let η := 4 / (Real.pi * R * (R ^ 2 - 1))
    let I := ∫ t in (-T / 2)..(T / 2), inghamWeight T t *
      ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2
    (T / 2) * (1 - η) * ∑ j : Fin N, ‖c j‖ ^ 2 ≤ I ∧
    I ≤ (T / 2) * (1 + η) * ∑ j : Fin N, ‖c j‖ ^ 2 := by
  intro R η I
  have hI_eq := ingham_weighted_energy_eq T ω c
  have hdiag : ∀ j : Fin N, (c j * starRingEnd ℂ (c j)).re *
      ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω j) * t) =
      (T / 2) * ‖c j‖ ^ 2 := fun j ↦ by
    have hre : (c j * starRingEnd ℂ (c j)).re = ‖c j‖ ^ 2 := by
      have h := congrArg Complex.re (Complex.mul_conj (c j))
      rw [Complex.normSq_eq_norm_sq] at h
      exact h
    rw [sub_self]
    simp only [zero_mul, Real.cos_zero, mul_one, inghamCosSq_fourier_zero hT, hre]
    ring
  let off : ℝ := ∑ j : Fin N, ∑ k ∈ univ.erase j,
    (c j * starRingEnd ℂ (c k)).re *
      ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)
  have hsplit : I = (T / 2) * (∑ j : Fin N, ‖c j‖ ^ 2) + off := by
    change ∫ t in (-T / 2)..(T / 2), inghamWeight T t *
      ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 = _
    rw [hI_eq]
    have h : ∀ j : Fin N,
        ∑ k : Fin N, (c j * starRingEnd ℂ (c k)).re *
          ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t) =
        (T / 2) * ‖c j‖ ^ 2 + ∑ k ∈ univ.erase j, (c j * starRingEnd ℂ (c k)).re *
          ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t) := fun j ↦ by
      rw [← add_sum_erase univ _ (mem_univ j), hdiag j]
    simp_rw [h]
    rw [sum_add_distrib, ← mul_sum]
  have hoff_bd : |off| ≤ (T / 2) * η * ∑ j : Fin N, ‖c j‖ ^ 2 := by
    calc |off|
        ≤ ∑ j : Fin N, ∑ k ∈ univ.erase j,
            |(c j * starRingEnd ℂ (c k)).re *
              ∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j : Fin N, ∑ k ∈ univ.erase j,
            ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) *
              |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| := by
          refine sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |(c j * starRingEnd ℂ (c k)).re|
              ≤ ‖c j * starRingEnd ℂ (c k)‖ := Complex.abs_re_le_norm _
            _ = ‖c j‖ * ‖c k‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ (‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖c j‖ - ‖c k‖)]
      _ = ∑ j : Fin N, ‖c j‖ ^ 2 * ∑ k ∈ univ.erase j,
            |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| := by
          have hsym : ∀ j k : Fin N,
              |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| =
              |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω k - ω j) * t)| :=
            fun j k ↦ by
              congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
              rw [show (ω j - ω k) * t = -((ω k - ω j) * t) by ring, Real.cos_neg]
          have hrearr :
              ∑ j : Fin N, ∑ k ∈ univ.erase j, (‖c k‖ ^ 2 / 2) *
                |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| =
              ∑ j : Fin N, ∑ k ∈ univ.erase j, (‖c j‖ ^ 2 / 2) *
                |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| := by
            let f : Fin N → Fin N → ℝ := fun j k ↦
              if k = j then 0 else (‖c k‖ ^ 2 / 2) *
                |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)|
            have hl : ∑ j : Fin N, ∑ k ∈ univ.erase j, (‖c k‖ ^ 2 / 2) *
                |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| =
                ∑ j : Fin N, ∑ k : Fin N, f j k := by
              refine sum_congr rfl fun j _ ↦ ?_
              rw [← add_sum_erase univ (f j) (mem_univ j)]
              simp only [f, ↓reduceIte, zero_add]
              refine sum_congr rfl fun k hk ↦ by simp [ne_of_mem_erase hk]
            have hr : ∑ j : Fin N, ∑ k ∈ univ.erase j, (‖c j‖ ^ 2 / 2) *
                |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| =
                ∑ k : Fin N, ∑ j : Fin N, f j k := by
              refine sum_congr rfl fun k _ ↦ ?_
              rw [← add_sum_erase univ (fun j ↦ f j k) (mem_univ k)]
              simp only [f, ↓reduceIte, zero_add]
              refine sum_congr rfl fun j hj ↦ by
                simp only [Ne.symm (ne_of_mem_erase hj), ↓reduceIte, hsym j k]
            rw [hl, hr, sum_comm]
          calc ∑ j : Fin N, ∑ k ∈ univ.erase j, ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) *
                |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)|
              = (∑ j : Fin N, ∑ k ∈ univ.erase j, (‖c j‖ ^ 2 / 2) *
                  |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)|) +
                (∑ j : Fin N, ∑ k ∈ univ.erase j, (‖c k‖ ^ 2 / 2) *
                  |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)|) := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun j _ ↦ ?_
                rw [← sum_add_distrib]
                refine sum_congr rfl fun k _ ↦ by ring
            _ = ∑ j : Fin N, ∑ k ∈ univ.erase j, ‖c j‖ ^ 2 *
                  |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| := by
                rw [hrearr, ← sum_add_distrib]
                refine sum_congr rfl fun j _ ↦ ?_
                rw [← sum_add_distrib]
                refine sum_congr rfl fun k _ ↦ by ring
            _ = ∑ j : Fin N, ‖c j‖ ^ 2 * ∑ k ∈ univ.erase j,
                  |∫ t in (-T / 2)..(T / 2), inghamWeight T t * Real.cos ((ω j - ω k) * t)| := by
                refine sum_congr rfl fun j _ ↦ by rw [← mul_sum]
      _ ≤ ∑ j : Fin N, ‖c j‖ ^ 2 * ((T / 2) * η) :=
          sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (ingham_offdiag_sum_le hT hγ hR hmono hgap j) (sq_nonneg _)
      _ = (T / 2) * η * ∑ j : Fin N, ‖c j‖ ^ 2 := by rw [← sum_mul]; ring
  have hlo := (abs_le.mp hoff_bd).1
  have hhi := (abs_le.mp hoff_bd).2
  constructor <;> linarith

/-- **Ingham's (1936) unweighted lower bound** (exact observability for nonharmonic spectra):
`(T / 2) (1 - η(R)) ∑ ‖c_k‖² ≤ ∫_{-T/2}^{T/2} ‖∑ c_k e^{i ω_k t}‖² dt`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem ingham_lower_bound {N : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hR : 1 < T * γ / (2 * Real.pi))
    {ω : Fin N → ℝ} (hmono : StrictMono ω)
    (hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j|)
    (c : Fin N → ℂ) :
    let R := T * γ / (2 * Real.pi)
    let η := 4 / (Real.pi * R * (R ^ 2 - 1))
    (T / 2) * (1 - η) * ∑ j : Fin N, ‖c j‖ ^ 2 ≤
      ∫ t in (-T / 2)..(T / 2),
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 := by
  intro R η
  have hlo := (ingham_weighted_two_sided hT hγ hR hmono hgap c).1
  refine hlo.trans ?_
  have hf_c := continuous_expSum ω c
  have hw_c : Continuous (inghamWeight T) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)).pow 2
  refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    ((hw_c.mul hf_c).intervalIntegrable (-T / 2) (T / 2))
    (hf_c.intervalIntegrable (-T / 2) (T / 2)) fun t _ ↦ ?_
  exact mul_le_of_le_one_left (sq_nonneg _) (inghamWeight_le_one T t)

/-- **Ingham's (1936) unweighted upper bound** (admissibility for nonharmonic spectra):
`∫_{-T/2}^{T/2} ‖∑ c_k e^{i ω_k t}‖² dt ≤ 2 T (1 + η(2 R)) ∑ ‖c_k‖²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem ingham_upper_bound {N : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hR : 1 < T * γ / (2 * Real.pi))
    {ω : Fin N → ℝ} (hmono : StrictMono ω)
    (hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j|)
    (c : Fin N → ℂ) :
    let R2 := (2 * T) * γ / (2 * Real.pi)
    let η2 := 4 / (Real.pi * R2 * (R2 ^ 2 - 1))
    ∫ t in (-T / 2)..(T / 2),
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 ≤
      2 * T * (1 + η2) * ∑ j : Fin N, ‖c j‖ ^ 2 := by
  intro R2 η2
  have hR2 : 1 < R2 := by
    have heq : R2 = 2 * (T * γ / (2 * Real.pi)) := by dsimp only [R2]; ring
    linarith
  have hhi := (ingham_weighted_two_sided (T := 2 * T) (by positivity) hγ hR2 hmono hgap c).2
  have hf_c := continuous_expSum ω c
  have hw_c : Continuous (inghamWeight (2 * T)) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * T))).pow 2
  have hsub1 : ∫ t in (-T / 2)..(T / 2),
      ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 ≤
      2 * ∫ t in (-T / 2)..(T / 2), inghamWeight (2 * T) t *
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (hf_c.intervalIntegrable (-T / 2) (T / 2))
      (((hw_c.mul hf_c).const_mul 2).intervalIntegrable (-T / 2) (T / 2)) fun t ht ↦ ?_
    have hw := inghamWeight_half_ge_half hT ht
    nlinarith [sq_nonneg ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖]
  have hsub2 : ∫ t in (-T / 2)..(T / 2), inghamWeight (2 * T) t *
      ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 ≤
      ∫ t in (-(2 * T) / 2)..((2 * T) / 2), inghamWeight (2 * T) t *
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 := by
    have hnn : ∀ t, 0 ≤ inghamWeight (2 * T) t *
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 :=
      fun _ ↦ mul_nonneg (inghamWeight_nonneg _ _) (sq_nonneg _)
    have hlim1 : -(2 * T) / 2 = -T := by ring
    have hlim2 : (2 * T) / 2 = T := by ring
    rw [hlim1, hlim2]
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      ((hw_c.mul hf_c).intervalIntegrable (μ := volume) (-T) (-T / 2))
      ((hw_c.mul hf_c).intervalIntegrable (μ := volume) (-T / 2) (T / 2))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      ((hw_c.mul hf_c).intervalIntegrable (μ := volume) (-T) (T / 2))
      ((hw_c.mul hf_c).intervalIntegrable (μ := volume) (T / 2) T)
    have hn1 : 0 ≤ ∫ t in (-T)..(-T / 2), inghamWeight (2 * T) t *
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hnn t
    have hn2 : 0 ≤ ∫ t in (T / 2)..T, inghamWeight (2 * T) t *
        ‖∑ j : Fin N, c j * Complex.exp (Complex.I * ((ω j : ℂ) * (t : ℂ)))‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hnn t
    dsimp only [Pi.mul_apply] at h12 h123
    linarith
  linarith

end InghamInequality

section EulerBernoulliBeam

/-- **1D Euler–Bernoulli beam energy conservation** for hinged (simply supported) BCs
`u_t(t, a) = u_t(t, b) = 0`, `u_{xx}(t, a) = u_{xx}(t, b) = 0`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem beam1D_energy_conserved_hinged {a b T : ℝ}
    {u_t u_xx u_tx u_xxx : ℝ → ℝ → ℝ}
    (hE_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t s x ^ 2 + u_xx s x ^ 2))
        ((u_tx t b * u_xx t b - u_t t b * u_xxx t b) -
         (u_tx t a * u_xx t a - u_t t a * u_xxx t a)) t)
    (huta : ∀ t ∈ Icc 0 T, u_t t a = 0)
    (hutb : ∀ t ∈ Icc 0 T, u_t t b = 0)
    (huxxa : ∀ t ∈ Icc 0 T, u_xx t a = 0)
    (huxxb : ∀ t ∈ Icc 0 T, u_xx t b = 0) :
    ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_xx t x ^ 2) =
      (1 / 2 : ℝ) * ∫ x in a..b, (u_t 0 x ^ 2 + u_xx 0 x ^ 2) := by
  let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_xx t x ^ 2)
  have hzero : ∀ t ∈ Icc 0 T, HasDerivAt E 0 t := fun t ht ↦ by
    have hd := hE_d t ht
    rw [huta t ht, hutb t ht, huxxa t ht, huxxb t ht] at hd
    exact hd.congr_deriv (by ring)
  intro t ht
  have hanti : AntitoneOn E (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hzero s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hzero s ⟨(interior_subset hs).1,
        (interior_subset hs).2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hzero s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩).deriv])
  have hmono : MonotoneOn E (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hzero s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hzero s ⟨(interior_subset hs).1,
        (interior_subset hs).2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hzero s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩).deriv])
  exact le_antisymm
    (hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)

/-- **1D Euler–Bernoulli beam boundary damping**: clamped at `a` (`u_t = u_{tx} = 0`) with
dissipative shear/moment feedback at `b` (`u_t = k₁ u_{xxx}`, `u_{tx} = -k₂ u_{xx}`,
`k₁, k₂ ≥ 0`) yields monotone energy decay `E(t) ≤ E(0)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem beam1D_boundary_damping_antitone {a b T k₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    {u_t u_xx u_tx u_xxx : ℝ → ℝ → ℝ}
    (hE_d : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t s x ^ 2 + u_xx s x ^ 2))
        ((u_tx t b * u_xx t b - u_t t b * u_xxx t b) -
         (u_tx t a * u_xx t a - u_t t a * u_xxx t a)) t)
    (huta : ∀ t ∈ Icc 0 T, u_t t a = 0)
    (hutxa : ∀ t ∈ Icc 0 T, u_tx t a = 0)
    (hfb1 : ∀ t ∈ Icc 0 T, u_t t b = k₁ * u_xxx t b)
    (hfb2 : ∀ t ∈ Icc 0 T, u_tx t b = -k₂ * u_xx t b) :
    AntitoneOn (fun t ↦ (1 / 2 : ℝ) * ∫ x in a..b, (u_t t x ^ 2 + u_xx t x ^ 2)) (Icc 0 T) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hE_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hE_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have ht_mem := interior_subset ht
  rw [(hE_d t ht_mem).deriv, huta t ht_mem, hutxa t ht_mem, hfb1 t ht_mem, hfb2 t ht_mem]
  nlinarith [sq_nonneg (u_xx t b), sq_nonneg (u_xxx t b)]

/-- **Growing quadratic spectral gap** of the 1D hinged Euler–Bernoulli beam
`ω_k = (k + 1)² π²`: for all distinct `i, j ≥ N₀`,
`(2 N₀ + 3) π² ≤ |ω_i - ω_j|`. -/
lemma beam1D_quadratic_gap (N₀ : ℕ) {i j : ℕ} (hi : N₀ ≤ i) (hj : N₀ ≤ j) (hij : i ≠ j) :
    (2 * (N₀ : ℝ) + 3) * Real.pi ^ 2 ≤
      |((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2| := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsum : 2 * (N₀ : ℝ) + 3 ≤ ((j + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * N₀ + 3 ≤ (j + 1) + (i + 1) by omega)
    have hdiff : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      have h' : ((i + 1 : ℕ) : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i + 1 + 1 ≤ j + 1 by omega)
      linarith
    have hsq_lt : ((i + 1 : ℕ) : ℝ) ^ 2 < ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    have hpos : ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 < ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 :=
      mul_lt_mul_of_pos_right hsq_lt hpi2
    rw [abs_of_neg (sub_neg.mpr hpos), neg_sub]
    have hfac : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 =
        (((j + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) *
          (((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) * Real.pi ^ 2 := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hpi2.le
  · have hsum : 2 * (N₀ : ℝ) + 3 ≤ ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * N₀ + 3 ≤ (i + 1) + (j + 1) by omega)
    have hdiff : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) := by
      have h' : ((j + 1 : ℕ) : ℝ) + 1 ≤ ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j + 1 + 1 ≤ i + 1 by omega)
      linarith
    have hsq_lt : ((j + 1 : ℕ) : ℝ) ^ 2 < ((i + 1 : ℕ) : ℝ) ^ 2 := by
      have : ((j + 1 : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    have hpos : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 < ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 :=
      mul_lt_mul_of_pos_right hsq_lt hpi2
    rw [abs_of_pos (sub_pos.mpr hpos)]
    have hfac : ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 =
        (((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) *
          (((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi ^ 2 := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hpi2.le

/-- **Arbitrarily short-time high-frequency Euler–Bernoulli beam observability**:
for EVERY `T > 0`, there exists a cutoff `N₀ : ℕ` such that every finite beam mode packet
supported on frequencies `ω_k = (N₀ + k + 1)² π²` satisfies exact observability on `[-T/2, T/2]`
with uniform constant `(3 / 8) T`:
`(3 / 8) T ∑ ‖c_k‖² ≤ ∫_{-T/2}^{T/2} ‖∑ c_k e^{i (N₀ + k + 1)² π² t}‖² dt`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 7" (relation := adapted)]
theorem beam1D_short_time_high_freq_observability {T : ℝ} (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (c : Fin N → ℂ),
      (3 / 8 : ℝ) * T * ∑ k : Fin N, ‖c k‖ ^ 2 ≤
        ∫ t in (-T / 2)..(T / 2),
          ‖∑ k : Fin N, c k *
            Complex.exp (Complex.I *
              ((((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 : ℝ) * (t : ℂ)))‖ ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 / (T * Real.pi))
  refine ⟨N₀, fun N c ↦ ?_⟩
  let γ : ℝ := (2 * (N₀ : ℝ) + 3) * Real.pi ^ 2
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let R : ℝ := T * γ / (2 * Real.pi)
  have hR_ge3 : 3 ≤ R := by
    have h1 : 3 < T * Real.pi * (N₀ : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < T * Real.pi)).mp hN₀
      linarith
    have h2 : T * γ / (2 * Real.pi) = T * Real.pi * ((N₀ : ℝ) + 3 / 2) := by
      dsimp only [γ]; field_simp [Real.pi_ne_zero]
    dsimp only [R]; rw [h2]; nlinarith [Real.pi_pos, hT]
  have hR_gt1 : 1 < R := by linarith
  let ω : Fin N → ℝ := fun k ↦ ((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2
  have hmono : StrictMono ω := fun i j hij ↦ by
    dsimp only [ω]
    have hlt : ((N₀ + i.1 + 1 : ℕ) : ℝ) < ((N₀ + j.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show N₀ + i.1 + 1 < N₀ + j.1 + 1 by omega)
    have hsq : ((N₀ + i.1 + 1 : ℕ) : ℝ) ^ 2 < ((N₀ + j.1 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hsq (sq_pos_of_pos Real.pi_pos)
  have hgap : ∀ i j : Fin N, i ≠ j → γ ≤ |ω i - ω j| := fun i j hij ↦
    beam1D_quadratic_gap N₀ (Nat.le_add_right N₀ i.1) (Nat.le_add_right N₀ j.1)
      (by intro he; exact hij (Fin.ext (by omega)))
  have hlo := ingham_lower_bound hT hγ hR_gt1 hmono hgap c
  dsimp only at hlo
  have hη : 4 / (Real.pi * R * (R ^ 2 - 1)) ≤ 1 / 4 := by
    have hden_ge : 16 ≤ Real.pi * R * (R ^ 2 - 1) := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hr2 : 8 ≤ R ^ 2 - 1 := by nlinarith
      calc (16 : ℝ) ≤ 2 * 3 * 8 := by norm_num
        _ ≤ Real.pi * R * (R ^ 2 - 1) := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hcoef : (3 / 8 : ℝ) * T ≤ (T / 2) * (1 - 4 / (Real.pi * R * (R ^ 2 - 1))) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoef (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hlo

end EulerBernoulliBeam

end OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham
