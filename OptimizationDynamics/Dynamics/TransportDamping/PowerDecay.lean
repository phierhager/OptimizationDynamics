/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Explicit solution of the scalar power decay equation

The scalar envelope solves `E' = −a E^p` on nonnegative time, with the
exponential branch at exponent one and the algebraic branch for greater exponents.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

/-! ### The decay profile -/

/-- The solution of `e' = -a e^p`, `e 0 = R`, for a real exponent `p ≥ 1`. -/
noncomputable def powerDecay (p a R t : ℝ) : ℝ :=
  if p = 1 then R * Real.exp (-(a * t))
  else R * (1 + (p - 1) * a * R ^ (p - 1) * t) ^ (-1 / (p - 1))

theorem powerDecay_one (a R t : ℝ) : powerDecay 1 a R t = R * Real.exp (-(a * t)) :=
  ite_eq_left rfl

theorem powerDecay_of_one_lt {p : ℝ} (hp : 1 < p) (a R t : ℝ) :
    powerDecay p a R t = R * (1 + (p - 1) * a * R ^ (p - 1) * t) ^ (-1 / (p - 1)) :=
  ite_eq_right hp.ne'

@[simp] theorem powerDecay_zero (p a R : ℝ) : powerDecay p a R 0 = R := by
  unfold powerDecay
  split_ifs <;> simp

theorem powerDecay_base_pos {p a R t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (ht : 0 ≤ t) : 0 < 1 + (p - 1) * a * R ^ (p - 1) * t := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) ha)
    (Real.rpow_nonneg hR (p - 1))) ht
  linarith

theorem powerDecay_nonneg {p a R t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (ht : 0 ≤ t) : 0 ≤ powerDecay p a R t := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [powerDecay_one]
    exact mul_nonneg hR (Real.exp_pos _).le
  · rw [powerDecay_of_one_lt hp1]
    exact mul_nonneg hR (Real.rpow_nonneg (powerDecay_base_pos hp ha hR ht).le _)

/-- **The Bernoulli equation** `e' = -a e^p` for real `p ≥ 1`, at every `t ≥ 0`
(two-sided, also at `t = 0`), including `R = 0`. -/
theorem powerDecay_hasDerivAt {p a R t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (ht : 0 ≤ t) :
    HasDerivAt (powerDecay p a R) (-(a * powerDecay p a R t ^ p)) t := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hfun : powerDecay 1 a R = fun t ↦ R * Real.exp (-(a * t)) :=
      funext (powerDecay_one a R)
    rw [hfun, Real.rpow_one]
    have hin : HasDerivAt (fun t : ℝ ↦ -(a * t)) (-a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).fun_neg
    refine (hin.exp.const_mul R).congr_deriv ?_
    ring
  · have hB := powerDecay_base_pos hp ha hR ht
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by ring⟩
    have hq : 0 < q := by linarith
    simp only [add_sub_cancel_right] at hB
    have hfun : powerDecay (q + 1) a R =
        fun t ↦ R * (1 + q * a * R ^ q * t) ^ (-1 / q) := by
      funext s
      rw [powerDecay_of_one_lt hp1, add_sub_cancel_right]
    rw [hfun]
    have hin : HasDerivAt (fun t : ℝ ↦ 1 + q * a * R ^ q * t) (q * a * R ^ q) t := by
      simpa using ((hasDerivAt_id t).const_mul (q * a * R ^ q)).const_add 1
    have h := (hin.rpow_const (p := -1 / q) (Or.inl hB.ne')).const_mul R
    refine h.congr_deriv ?_
    dsimp only
    generalize 1 + q * a * R ^ q * t = B at hB ⊢
    have hRp : R ^ (q + 1) = R ^ q * R := Real.rpow_add_one' hR (by linarith)
    have hBp : (B ^ (-1 / q)) ^ (q + 1) = B ^ (-1 / q - 1) := by
      rw [← Real.rpow_mul hB.le]
      congr 1
      field_simp
      ring
    rw [Real.mul_rpow hR (Real.rpow_nonneg hB.le _), hRp, hBp]
    field_simp

theorem powerDecay_continuousOn {p a R : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hR : 0 ≤ R) :
    ContinuousOn (powerDecay p a R) (Ici 0) :=
  fun _ ht ↦ (powerDecay_hasDerivAt hp ha hR ht).continuousAt.continuousWithinAt

/-! ### The envelope inequality -/

theorem rpow_mul_le_rpow_mul {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ p * y ≤ y ^ p * x := by
  have hy := hx.trans hxy
  have hsplit : ∀ z : ℝ, 0 ≤ z → z ^ p = z ^ (p - 1) * z := by
    intro z hz
    have h := Real.rpow_add_one' hz (show p - 1 + 1 ≠ 0 by linarith)
    rwa [sub_add_cancel] at h
  have hmono := Real.rpow_le_rpow hx hxy (sub_nonneg.mpr hp)
  rw [hsplit x hx, hsplit y hy]
  calc
    x ^ (p - 1) * x * y = x ^ (p - 1) * (x * y) := by ring
    _ ≤ y ^ (p - 1) * (x * y) := mul_le_mul_of_nonneg_right hmono (mul_nonneg hx hy)
    _ = y ^ (p - 1) * y * x := by ring

/-- **The envelope inequality.** For real `p ≥ 1`, `a ≥ 0`, `0 ≤ e ≤ w` and `a w^p ≤ A`: `a e^p w
≤ A e`. -/
theorem power_envelope_ineq {p a A e w : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hew : e ≤ w) (hA : a * w ^ p ≤ A) :
    a * e ^ p * w ≤ A * e := by
  have h1 := mul_le_mul_of_nonneg_left (rpow_mul_le_rpow_mul hp he hew) ha
  have h2 := mul_le_mul_of_nonneg_right hA he
  calc
    a * e ^ p * w = a * (e ^ p * w) := by ring
    _ ≤ a * (w ^ p * e) := h1
    _ = a * w ^ p * e := by ring
    _ ≤ A * e := h2

/-! ### The power envelope criterion -/

/-- **The power envelope criterion.** The weighted envelope condition for `e = powerDecay p a R`.
-/
theorem power_envelope_criterion {p a R : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hR : 0 ≤ R)
    {A w : ℝ → ℝ} (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * w c ^ p ≤ A c) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1, powerDecay p a R t ≤ w c →
      a * powerDecay p a R t ^ p * w c ≤ A c * powerDecay p a R t :=
  fun _ ht c hc hle ↦
    power_envelope_ineq hp ha (powerDecay_nonneg hp ha hR ht) hle (hgrowth c hc)

/-! ### Rate obstructions for real exponents -/

/-- The power-decay profile stays strictly positive from positive initial data. -/
theorem powerDecay_pos {p a R t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hR : 0 < R) (ht : 0 ≤ t) :
    0 < powerDecay p a R t := by
  unfold powerDecay
  split_ifs
  · exact mul_pos hR (Real.exp_pos _)
  · exact mul_pos hR (Real.rpow_pos_of_pos (powerDecay_base_pos hp ha hR.le ht) _)

end OptimizationDynamics.TransportDamping
