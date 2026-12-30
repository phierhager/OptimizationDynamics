/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
public import OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
public import OptimizationDynamics.PDE.Elliptic.MoserHarnack
public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd
public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import OptimizationDynamics.Meta.Provenance

/-! # Complete De Giorgi–Nash–Moser Harnack, `C^{0,α}` regularity, and Liouville theorem

Finalizes the De Giorgi–Nash–Moser elliptic regularity theory (Gilbarg–Trudinger Theorems 8.20
and 8.22; Moser 1961) for ALL `d = n + 3 ≥ 3` and ALL measurable (possibly discontinuous and
non-symmetric!) uniformly elliptic matrices `λ I ⪯ A(x) ⪯ Λ I`, with ZERO `hbmo` and ZERO
`hshrink` assumptions:

1. **Arbitrary-ball global Moser Harnack (`moser_full_harnack_any_ball`)**:
   affine-rescales `JohnNirenbergBMO.moser_full_harnack_zero_hbmo` to prove
   `∀ x ∈ euclBall x₀ (R / 2), ∀ y ∈ euclBall x₀ (R / 2), u x ≤ C_H(d, Λ / λ) * u y`
   for EVERY `x₀ : Fin (n + 3) → ℝ` and EVERY `R > 0`, with scale-invariant constant `C_H`.
2. **Moser (1961) one-sided Liouville theorems (`moser_liouville_bddBelow`,
   `moser_liouville_bddAbove`)**:
   every entire `C¹` weak solution of `-div(A ∇u) = 0` on `ℝ^d` (`d ≥ 3`) bounded from below
   (or bounded from above) is identically constant!
3. **True local Harnack & De Giorgi–Nash–Moser `C^{0,α}` regularity
   (`moser_local_harnack_ball`, `degiorgi_nash_moser_osc_decay`,
   `degiorgi_nash_moser_pointwise_holder`)**:
   using local test functions supported in `euclBall z₀ R` (no global positivity or global
   boundedness assumed!), proves the exact scale-invariant interior oscillation decay
   `osc_{B_r(z₀)} u ≤ ρ^α * osc_{B_R(z₀)} u * (r / R)^α` and pointwise interior `C^{0,α}`
   Hölder continuity `|u x - u y| ≤ C' * osc_{B_R(z₀)} u * (‖x - y‖₂ / R)^α`
   on `euclBall z₀ (R / 2)` with explicit `α(d, Λ / λ) ∈ (0, 1)`!

## References

* [evans2010]
* [brezis2011]
-/

set_option linter.style.longFile 2900

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Matrix
open scoped Topology ENNReal NNReal BigOperators Matrix
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.MoserHarnack
open OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd
open OptimizationDynamics.PDE.Viscosity hiding euclBall isOpen_euclBall

namespace OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete

section Helpers

/-- Explicit `C_H(d, Λ / λ)` constant appearing in Moser's Harnack inequality. -/
def moserHarnackConst (d : ℕ) (lam Lam : ℝ) : ℝ :=
  let dr : ℝ := d
  let M₂ : ℝ := (18 / dr) * (4 * Real.sqrt dr) ^ d * (Lam / lam) ^ 2
  let α : ℝ := (2 : ℝ) ^ (d + 1) * Real.sqrt M₂
  let p₀ : ℝ := Real.log 2 / (2 * α)
  let M_c : ℝ := 3 * (2 * Real.sqrt dr) ^ d
  let cS : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
  let cI : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144
  let C₂ : ℝ := cS ^ (dr / 4) * (4 : ℝ) ^ (dr * (dr - 2) / 8)
  let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (dr / p₀)⁻¹
  let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(dr / p₀))
  let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (dr / p₀)
  let C_inf : ℝ := cI ^ (dr / (2 * p₀)) * (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀))
  C_sup * C_inf * ((2 : ℝ) ^ d * M_c) ^ (2 / p₀)

lemma moserHarnackConst_gt_one {n : ℕ} {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    1 < moserHarnackConst (n + 3) lam Lam := by
  unfold moserHarnackConst
  dsimp only
  set dr : ℝ := ((n + 3 : ℕ) : ℝ)
  have hd_eq : dr = (n : ℝ) + 3 := by dsimp [dr]; push_cast; rfl
  have hd_ge3 : 3 ≤ dr := by linarith
  have hd_pos : 0 < dr := by linarith
  have hdm1 : 0 < dr - 1 := by linarith
  have hdm2 : 0 < dr - 2 := by linarith
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hratio : 1 ≤ Lam / lam := (one_le_div hlam).mpr hLam
  have hM₂_pos : 0 < (18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2 := by positivity
  have hα_pos : 0 < (2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀_pos : 0 < Real.log 2 / (2 * ((2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2))) := by positivity
  have hM₂_ge : 1 ≤ (18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2 := by
    have hs1 : 1 ≤ Real.sqrt dr := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h4s : 1 ≤ 4 * Real.sqrt dr := by linarith
    have h3 : (4 * Real.sqrt dr) ^ 3 ≤ (4 * Real.sqrt dr) ^ (n + 3) :=
      pow_le_pow_right₀ h4s (by omega)
    have hcb : (4 * Real.sqrt dr) ^ 3 = 64 * dr * Real.sqrt dr := by
      rw [mul_pow, show (4 : ℝ) ^ 3 = 64 by norm_num,
        show Real.sqrt dr ^ 3 = Real.sqrt dr ^ 2 * Real.sqrt dr by ring,
        Real.sq_sqrt hd_pos.le]; ring
    rw [hcb] at h3
    have h1 : (18 / dr) * (64 * dr * Real.sqrt dr) = 1152 * Real.sqrt dr := by
      field_simp [hd_pos.ne']; ring
    have h2 : 1 ≤ (18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 18 / dr)]
    have hsq : 1 ≤ (Lam / lam) ^ 2 := by nlinarith
    nlinarith
  have hα_ge : 1 ≤ (2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2) := by
    have : 1 ≤ Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₂_ge
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 3 + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hp₀_le2 : Real.log 2 / (2 * ((2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2))) ≤ 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ (by positivity)]; linarith
  set p₀ : ℝ := Real.log 2 / (2 * ((2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2)))
  have hcS_pos : 0 < (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144 := by
    positivity
  have hcI_pos : 0 < (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144 := by
    positivity
  have hcS_ge : 1440 / dr ≤
      (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144 := by
    have hr1 : 1 ≤ (dr - 1) / (dr - 2) := (one_le_div hdm2).mpr (by linarith)
    have h1 : 1 / dr ≤ ((dr - 1) / (dr - 2)) ^ 2 / dr :=
      div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
    have h2 : 10 ≤ 2 * (1 + 4 * (Lam / lam) ^ 2) := by nlinarith
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (by norm_num) (by positivity)) (by norm_num : (0 : ℝ) ≤ 144)
    have hl : 1 / dr * 10 * 144 = 1440 / dr := by ring
    linarith
  have hcI_ge : 576 / dr ≤
      (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144 := by
    have hr1 : 1 ≤ (dr - 1) / (dr - 2) := (one_le_div hdm2).mpr (by linarith)
    have h1 : 1 / dr ≤ ((dr - 1) / (dr - 2)) ^ 2 / dr :=
      div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
    have h2 : 4 ≤ 2 * (1 + (Lam / lam) ^ 2) := by nlinarith
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (by norm_num) (by positivity)) (by norm_num : (0 : ℝ) ≤ 144)
    have hl : 1 / dr * 4 * 144 = 576 / dr := by ring
    linarith
  -- Pair `cS`, `cI` with `d^(d/(2 p₀))` inside `((2^d) * M_c)^(2/p₀) ≥ 3^(2/p₀) * d^(d/p₀)`.
  set cS : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
  set cI : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144
  set C₂ : ℝ := cS ^ (dr / 4) * (4 : ℝ) ^ (dr * (dr - 2) / 8)
  set τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (dr / p₀)⁻¹
  set C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(dr / p₀))
  have hC_g_ge1 : 1 ≤ C_g := by
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
    have hτ_lt1 : τ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
    have h1τ : 1 ≤ (1 - τ) ^ (-(dr / p₀)) := by
      rw [Real.rpow_neg (by linarith)]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr
        (Real.rpow_le_one (by linarith) (by linarith) (by positivity))
    dsimp [C_g]; nlinarith
  have h2_ge1_a : 1 ≤ (2 : ℝ) ^ ((2 - p₀) / p₀) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) hp₀_pos.le)
  have h2_ge1_b : 1 ≤ (2 : ℝ) ^ (dr / p₀) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h4_ge1 : 1 ≤ (4 : ℝ) ^ (dr * (dr - 2) / 8) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h4_ge1' : 1 ≤ (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hprod_d : 1 ≤ (cS * dr) ^ (dr / (2 * p₀)) * (cI * dr) ^ (dr / (2 * p₀)) := by
    have hs1 : 1 ≤ cS * dr := by
      have := (div_le_iff₀ hd_pos).mp hcS_ge; linarith
    have hi1 : 1 ≤ cI * dr := by
      have := (div_le_iff₀ hd_pos).mp hcI_ge; linarith
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hs1 (by positivity)) (Real.one_le_rpow hi1 (by positivity))
  have hcancel_d : cS ^ (dr / (2 * p₀)) * cI ^ (dr / (2 * p₀)) *
      (Real.sqrt dr ^ (n + 3)) ^ (2 / p₀) =
      (cS * dr) ^ (dr / (2 * p₀)) * (cI * dr) ^ (dr / (2 * p₀)) := by
    have hsqrt_pow : (Real.sqrt dr ^ (n + 3)) ^ (2 / p₀) =
        dr ^ (dr / (2 * p₀)) * dr ^ (dr / (2 * p₀)) := by
      rw [← Real.rpow_natCast (Real.sqrt dr) (n + 3), ← Real.rpow_mul (Real.sqrt_nonneg dr),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_add hd_pos]
      congr 1; dsimp [dr]; field_simp [hp₀_pos.ne']; ring
    rw [hsqrt_pow, Real.mul_rpow hcS_pos.le hd_pos.le, Real.mul_rpow hcI_pos.le hd_pos.le]
    ring
  have hM_gt : 1 < (3 : ℝ) ^ (2 / p₀) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have h2d_ge1 : 1 ≤ ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 3)) ^ (2 / p₀) :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num))) (by positivity)
  have hC2_pow : C₂ ^ (2 / p₀) =
      cS ^ (dr / (2 * p₀)) * ((4 : ℝ) ^ (dr * (dr - 2) / 8)) ^ (2 / p₀) := by
    dsimp [C₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hcS_pos.le _) (by positivity),
      ← Real.rpow_mul hcS_pos.le]
    congr 2; field_simp [hp₀_pos.ne']; ring
  have hMc_split : ((2 : ℝ) ^ (n + 3) * (3 * (2 * Real.sqrt dr) ^ (n + 3))) ^ (2 / p₀) =
      (3 : ℝ) ^ (2 / p₀) * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 3)) ^ (2 / p₀) *
        (Real.sqrt dr ^ (n + 3)) ^ (2 / p₀) := by
    rw [mul_pow, show (2 : ℝ) ^ (n + 3) * (3 * ((2 : ℝ) ^ (n + 3) * Real.sqrt dr ^ (n + 3))) =
        3 * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 3)) * Real.sqrt dr ^ (n + 3) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have h4p_ge1 : 1 ≤ ((4 : ℝ) ^ (dr * (dr - 2) / 8)) ^ (2 / p₀) :=
    Real.one_le_rpow h4_ge1 (by positivity)
  have hmain : (3 : ℝ) ^ (2 / p₀) ≤
      (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (dr / p₀)) *
        (cI ^ (dr / (2 * p₀)) * (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀))) *
        ((2 : ℝ) ^ (n + 3) * (3 * (2 * Real.sqrt dr) ^ (n + 3))) ^ (2 / p₀) := by
    rw [hC2_pow, hMc_split]
    have hrearr :
        (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) *
          (cS ^ (dr / (2 * p₀)) * ((4 : ℝ) ^ (dr * (dr - 2) / 8)) ^ (2 / p₀)) *
          (2 : ℝ) ^ (dr / p₀)) *
          (cI ^ (dr / (2 * p₀)) * (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀))) *
          ((3 : ℝ) ^ (2 / p₀) * ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 3)) ^ (2 / p₀) *
            (Real.sqrt dr ^ (n + 3)) ^ (2 / p₀)) =
        (3 : ℝ) ^ (2 / p₀) *
          (cS ^ (dr / (2 * p₀)) * cI ^ (dr / (2 * p₀)) * (Real.sqrt dr ^ (n + 3)) ^ (2 / p₀)) *
          (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * (2 : ℝ) ^ (dr / p₀) *
            ((4 : ℝ) ^ (dr * (dr - 2) / 8)) ^ (2 / p₀) *
            (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀)) *
            ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 3)) ^ (2 / p₀)) := by ring
    rw [hrearr, hcancel_d]
    have hrest : 1 ≤ C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * (2 : ℝ) ^ (dr / p₀) *
        ((4 : ℝ) ^ (dr * (dr - 2) / 8)) ^ (2 / p₀) *
        (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀)) *
        ((2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 3)) ^ (2 / p₀) := by
      refine one_le_mul_of_one_le_of_one_le ?_ h2d_ge1
      refine one_le_mul_of_one_le_of_one_le ?_ h4_ge1'
      refine one_le_mul_of_one_le_of_one_le ?_ h4p_ge1
      refine one_le_mul_of_one_le_of_one_le ?_ h2_ge1_b
      exact one_le_mul_of_one_le_of_one_le hC_g_ge1 h2_ge1_a
    have h23 : (3 : ℝ) ^ (2 / p₀) ≤
        (3 : ℝ) ^ (2 / p₀) * ((cS * dr) ^ (dr / (2 * p₀)) * (cI * dr) ^ (dr / (2 * p₀))) :=
      le_mul_of_one_le_right (by positivity) hprod_d
    exact h23.trans (le_mul_of_one_le_right (by positivity) hrest)
  exact lt_of_lt_of_le hM_gt hmain

lemma elliptic_lam_le_Lam {d : ℕ} (hd : 0 < d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hLam : 0 ≤ Lam)
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ) :
    lam ≤ Lam := by
  let i0 : Fin d := ⟨0, hd⟩
  have hsq1 : euclNormSq (Pi.single i0 (1 : ℝ)) = 1 := by
    unfold euclNormSq
    rw [Finset.sum_eq_single i0 (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun hm ↦ absurd (Finset.mem_univ i0) hm)]; simp
  have h1 := hA_ell 0 (Pi.single i0 1)
  have h2 := (le_abs_self _).trans ((matrix_dot_abs_le hLam hA_bd 0 _ _).trans_eq (by
    rw [hsq1, Real.sqrt_one, mul_one, mul_one]))
  rw [hsq1, mul_one] at h1; linarith

lemma partialDeriv_comp_affine {d : ℕ} (x₀ : Fin d → ℝ) {s : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) (y : Fin d → ℝ) :
    partialDeriv (fun z ↦ f (x₀ + s • z)) i y = s * partialDeriv f i (x₀ + s • y) := by
  have haff : HasFDerivAt (fun z : Fin d → ℝ ↦ x₀ + s • z)
      (s • ContinuousLinearMap.id ℝ (Fin d → ℝ)) y := by
    have hsm : HasFDerivAt (fun z : Fin d → ℝ ↦ s • z)
        (s • ContinuousLinearMap.id ℝ (Fin d → ℝ)) y :=
      (ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt.const_smul s
    exact (hasFDerivAt_const x₀ y).add hsm |>.congr_fderiv (by ext v; simp)
  have hd := (hf.differentiable (by decide) (x₀ + s • y)).hasFDerivAt.comp y haff
  unfold partialDeriv
  change fderiv ℝ (f ∘ fun z ↦ x₀ + s • z) y (Pi.single i 1) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

lemma tsupport_ballCutoff_subset_euclBall {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ R : ℝ}
    (hr1 : 0 ≤ r₁) (hr12 : r₁ < r₂) (hr2R : r₂ < R) :
    tsupport (ballCutoff x₀ r₁ r₂) ⊆ euclBall x₀ R := by
  have hclosed : IsClosed {x : Fin d → ℝ | euclNormSq (x - x₀) ≤ r₂ ^ 2} :=
    isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).sub continuous_const).pow 2) continuous_const
  have hsupp : Function.support (ballCutoff x₀ r₁ r₂) ⊆
      {x : Fin d → ℝ | euclNormSq (x - x₀) ≤ r₂ ^ 2} := fun x hx ↦ by
    have hmem : x ∈ euclBall x₀ r₂ := by
      by_contra hnot; exact hx (ballCutoff_eq_zero hr1 hr12 hnot)
    exact le_of_lt (show euclNormSq (x - x₀) < r₂ ^ 2 from hmem)
  exact (closure_minimal hsupp hclosed).trans fun x hx ↦
    lt_of_le_of_lt hx (pow_lt_pow_left₀ hr2R (by linarith) two_ne_zero)

lemma cubicHermite_mem_Icc (t : ℝ) : 0 ≤ cubicHermite t ∧ cubicHermite t ≤ 1 := by
  unfold cubicHermite
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    constructor
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg (1 - t)]

lemma ballCutoff_mem_Icc {d : ℕ} (x₀ : Fin d → ℝ) (r₁ r₂ : ℝ) (x : Fin d → ℝ) :
    0 ≤ ballCutoff x₀ r₁ r₂ x ∧ ballCutoff x₀ r₁ r₂ x ≤ 1 :=
  cubicHermite_mem_Icc _

lemma ballCutoff_pos_on {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr : r₁ < r₂)
    {x : Fin d → ℝ} (hx : x ∈ euclBall x₀ r₂) : 0 < ballCutoff x₀ r₁ r₂ x := by
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have ht : 0 < (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2) :=
    div_pos (sub_pos.mpr hx) hden
  unfold ballCutoff cubicHermite
  split_ifs with h0 h1
  · linarith
  · norm_num
  · push Not at h1; nlinarith [sq_nonneg ((r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2))]

lemma euclBall_subset_of_triangle {d : ℕ} {x x₀ : Fin d → ℝ} {δ r s : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hsum : δ + r ≤ s) (hx : x ∈ euclBall x₀ r) :
    euclBall x δ ⊆ euclBall x₀ s := fun y hy ↦ by
  have hsq : euclNormSq (y - x₀) ≤
      (Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - x₀))) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (y - x) (x - x₀)
    have hdot_le : ∑ i, (y i - x i) * (x i - x₀ i) ≤
        Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - x₀)) := by
      have h1 : (∑ i, (y i - x i) * (x i - x₀ i)) ^ 2 ≤
          (Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - x₀))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
        exact hcs
      exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))
    have hexp : euclNormSq (y - x₀) =
        euclNormSq (y - x) + euclNormSq (x - x₀) + 2 * ∑ i, (y i - x i) * (x i - x₀ i) := by
      unfold euclNormSq; simp_rw [Pi.sub_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [add_sq, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
    linarith
  have h1 : Real.sqrt (euclNormSq (y - x)) < δ := (Real.sqrt_lt' hδ).mpr hy
  have h2 : Real.sqrt (euclNormSq (x - x₀)) < r := (Real.sqrt_lt' hr).mpr hx
  have h3 : Real.sqrt (euclNormSq (y - x₀)) < s := by
    calc Real.sqrt (euclNormSq (y - x₀))
        ≤ Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - x₀)) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      _ < δ + r := add_lt_add h1 h2
      _ ≤ s := hsum
  change euclNormSq (y - x₀) < s ^ 2
  have := pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this

lemma center_mem_euclBall {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ euclBall x₀ r := by
  change euclNormSq (x₀ - x₀) < r ^ 2
  simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]
  exact sq_pos_of_pos hr

end Helpers

section GlobalHarnackAndLiouville

/-- **Arbitrary-center, arbitrary-radius zero-`hbmo` Moser Harnack inequality
(Gilbarg–Trudinger Theorem 8.20)** for ALL `d = n + 3 ≥ 3`, ALL `x₀ : Fin d → ℝ`, ALL `R > 0`,
and ALL measurable discontinuous non-symmetric uniformly elliptic `A`:
`∀ x ∈ euclBall x₀ (R / 2), ∀ y ∈ euclBall x₀ (R / 2), u x ≤ moserHarnackConst d lam Lam * u y`! -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_full_harnack_any_ball {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ (R / 2), ∀ y ∈ euclBall x₀ (R / 2),
      u x ≤ moserHarnackConst (n + 3) lam Lam * u y := by
  let shift : Fin (n + 3) → ℝ := fun i ↦ x₀ i - R
  let s : ℝ := 2 * R
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let T : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun y ↦ shift + s • y
  let Tinv : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun x ↦ s⁻¹ • (x - shift)
  have hTT : ∀ x, T (Tinv x) = x := fun x ↦ by
    ext i; dsimp [T, Tinv]; field_simp [hs_pos.ne']; ring
  have hTiT : ∀ y, Tinv (T y) = y := fun y ↦ by
    ext i; dsimp [T, Tinv]; field_simp [hs_pos.ne']; ring
  have hT_c1 : ContDiff ℝ 1 T := contDiff_const.add (contDiff_id.const_smul s)
  have hTi_c1 : ContDiff ℝ 1 Tinv := (contDiff_id.sub contDiff_const).const_smul s⁻¹
  let A' : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := fun y ↦ A (T y)
  let u' : (Fin (n + 3) → ℝ) → ℝ := fun y ↦ u (T y)
  have hA'_meas : ∀ i j, Measurable (fun y ↦ A' y i j) := fun i j ↦
    (hA_meas i j).comp hT_c1.continuous.measurable
  have hsol' : ∀ ψ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∀ y, 0 ≤ ψ y) →
      ∫ y, dotProduct (A' y *ᵥ gradVec u' y) (gradVec ψ y) = 0 := fun ψ hψ hψ_cs hψ_nn ↦ by
    let φ : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ ψ (Tinv x)
    have hφ_c1 : ContDiff ℝ 1 φ := hψ.comp hTi_c1
    have hφ_cs : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hψ_cs.isCompact.image hT_c1.continuous) fun x hx ↦
        ⟨Tinv x, subset_tsupport ψ (by simpa [φ] using hx), hTT x⟩
    have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ hψ_nn (Tinv x)
    have hgu : ∀ y, gradVec u' y = s • gradVec u (T y) := fun y ↦ by
      ext i; exact partialDeriv_comp_affine shift hu i y
    have hgψ : ∀ y, gradVec ψ y = s • gradVec φ (T y) := fun y ↦ by
      have heq : ψ = fun z ↦ φ (T z) := funext fun z ↦ by dsimp [φ]; rw [hTiT]
      ext i; rw [heq]; exact partialDeriv_comp_affine shift hφ_c1 i y
    have hrew : (fun y ↦ dotProduct (A' y *ᵥ gradVec u' y) (gradVec ψ y)) =
        fun y ↦ s ^ 2 * dotProduct (A (T y) *ᵥ gradVec u (T y)) (gradVec φ (T y)) :=
      funext fun y ↦ by
        rw [hgu y, hgψ y]; dsimp [A']
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hrew, integral_const_mul]
    let g : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)
    have hsc : ∫ y, g (T y) = |(s ^ (n + 3))⁻¹| • ∫ x, g x := by
      have := Measure.integral_comp_smul (μ := volume) (fun z ↦ g (shift + z)) s
      dsimp only [T]
      rw [this, Module.finrank_pi, Fintype.card_fin,
        integral_add_left_eq_self g (μ := volume) shift]
    have hg0 : ∫ x, g x = 0 := hsol φ hφ_c1 hφ_cs hφ_nn
    change s ^ 2 * ∫ y, g (T y) = 0
    rw [hsc, hg0, smul_zero, mul_zero]
  have hjn := moser_full_harnack_zero_hbmo hlam hLam hA'_meas
    (fun y ξ ↦ hA_ell (T y) ξ) (fun y ξ ↦ hA_bd (T y) ξ)
    (hu.comp hT_c1) (fun y ↦ hu_pos (T y)) hsol'
  let y₀ : Fin (n + 3) → ℝ := fun _ ↦ 1 / 2
  have hmap : ∀ z ∈ euclBall x₀ (R / 2), Tinv z ∈ euclBall y₀ (1 / 4) := fun z hz ↦ by
    have heq : euclNormSq (Tinv z - y₀) = s⁻¹ ^ 2 * euclNormSq (z - x₀) := by
      unfold euclNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : (Tinv z - y₀) i = s⁻¹ * (z i - x₀ i) := by
        dsimp [Tinv, shift, s, y₀]; field_simp [hR.ne']; ring
      simp only [Pi.sub_apply] at hc ⊢
      rw [hc, mul_pow]
    change euclNormSq (Tinv z - y₀) < (1 / 4 : ℝ) ^ 2
    rw [heq]
    have hz' : euclNormSq (z - x₀) < (R / 2) ^ 2 := hz
    have hmul := mul_lt_mul_of_pos_left hz' (by positivity : 0 < s⁻¹ ^ 2)
    refine hmul.trans_eq ?_
    dsimp [s]; field_simp [hR.ne']; ring
  intro x hx y hy
  have h := hjn (Tinv x) (hmap x hx) (Tinv y) (hmap y hy)
  change u (T (Tinv x)) ≤ moserHarnackConst (n + 3) lam Lam * u (T (Tinv y)) at h
  rw [hTT x, hTT y] at h
  exact h

/-- **Moser's (1961) Liouville theorem (bounded below)** for ALL `d = n + 3 ≥ 3` and ALL
measurable (possibly discontinuous and non-symmetric!) uniformly elliptic matrices `A`:
every entire `C¹` weak solution `u` of `-div(A ∇u) = 0` on `ℝ^d` bounded from below is constant! -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_liouville_bddBelow {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hbdd : BddBelow (Set.range u))
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x y : Fin (n + 3) → ℝ, u x = u y := by
  let m : ℝ := sInf (Set.range u)
  let C_H : ℝ := moserHarnackConst (n + 3) lam Lam
  have hC_pos : 0 < C_H := lt_trans zero_lt_one
    (moserHarnackConst_gt_one hlam (elliptic_lam_le_Lam (by omega) hLam.le hA_ell hA_bd))
  have hm_le : ∀ z, m ≤ u z := fun z ↦ csInf_le hbdd ⟨z, rfl⟩
  have heq_m : ∀ x : Fin (n + 3) → ℝ, u x = m := fun x ↦ by
    refine le_antisymm ?_ (hm_le x)
    by_contra hlt; push Not at hlt
    let ε : ℝ := (u x - m) / (4 * C_H)
    have hε : 0 < ε := by positivity
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty u) (by linarith : m < m + ε)
    let R : ℝ := 2 * (Real.sqrt (euclNormSq x) + Real.sqrt (euclNormSq z) + 1)
    have hR : 0 < R := by positivity
    have hx_in : x ∈ euclBall 0 (R / 2) := by
      change euclNormSq (x - 0) < (R / 2) ^ 2
      rw [sub_zero]
      have hs : Real.sqrt (euclNormSq x) < R / 2 := by
        dsimp [R]; linarith [Real.sqrt_nonneg (euclNormSq z)]
      have := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (euclNormSq_nonneg x)] at this
    have hz_in : z ∈ euclBall 0 (R / 2) := by
      change euclNormSq (z - 0) < (R / 2) ^ 2
      rw [sub_zero]
      have hs : Real.sqrt (euclNormSq z) < R / 2 := by
        dsimp [R]; linarith [Real.sqrt_nonneg (euclNormSq x)]
      have := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (euclNormSq_nonneg z)] at this
    let v : (Fin (n + 3) → ℝ) → ℝ := fun w ↦ u w - m + ε
    have hv_sol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∀ w, 0 ≤ φ w) →
        ∫ w, dotProduct (A w *ᵥ gradVec v w) (gradVec φ w) = 0 := fun φ h1 h2 h3 ↦ by
      have hgv : ∀ w, gradVec v w = gradVec u w := fun w ↦ by
        ext i; dsimp only [gradVec, partialDeriv, v]
        have hdu := (hu.differentiable (by decide) w).hasFDerivAt
        rw [((hdu.sub_const m).add_const ε).fderiv]
      simp_rw [hgv]; exact hsol φ h1 h2 h3
    have hhar := moser_full_harnack_any_ball 0 hlam hLam hR hA_meas hA_ell hA_bd
      (hu.sub contDiff_const |>.add contDiff_const) (fun w ↦ by linarith [hm_le w])
      hv_sol x hx_in z hz_in
    have : C_H * (u z - m + ε) < C_H * (2 * ε) := by nlinarith
    have : C_H * (2 * ε) = (u x - m) / 2 := by dsimp [ε]; field_simp [hC_pos.ne']; ring
    linarith
  intro x y; rw [heq_m x, heq_m y]

/-- **Moser's (1961) Liouville theorem (bounded above)** (apply `moser_liouville_bddBelow` to
`-u`). -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_liouville_bddAbove {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hbdd : BddAbove (Set.range u))
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x y : Fin (n + 3) → ℝ, u x = u y := by
  have hbdd' : BddBelow (Set.range (-u)) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨-M, by rintro _ ⟨x, rfl⟩; exact neg_le_neg (hM ⟨x, rfl⟩)⟩
  have hsol' : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec (-u) x) (gradVec φ x) = 0 := fun φ h1 h2 h3 ↦ by
    have hgn : ∀ w, gradVec (-u) w = -gradVec u w := fun w ↦ by
      ext i; dsimp only [gradVec, partialDeriv]
      have hdu := (hu.differentiable (by decide) w).hasFDerivAt
      rw [hdu.neg.fderiv]
      simp only [_root_.neg_apply, Pi.neg_apply]; rfl
    have hrew : (fun w ↦ dotProduct (A w *ᵥ gradVec (-u) w) (gradVec φ w)) =
        fun w ↦ -dotProduct (A w *ᵥ gradVec u w) (gradVec φ w) := funext fun w ↦ by
      rw [hgn w, Matrix.mulVec_neg, neg_dotProduct]
    rw [hrew, integral_neg, hsol φ h1 h2 h3, neg_zero]
  have h := moser_liouville_bddBelow hlam hLam hA_meas hA_ell hA_bd hu.neg hbdd' hsol'
  intro x y; linarith [h x y]

end GlobalHarnackAndLiouville

section LocalHarnackAndHolder

/-! Local Caccioppoli / Moser / Harnack helpers requiring positivity and the weak PDE ONLY on an
open ball `euclBall z₀ R_big` (no global positivity or global boundedness!). -/

lemma log_caccioppoli_local {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Ω)
    (hsuper : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    ∫⁻ x : Fin d → ℝ,
        ENNReal.ofReal (ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) ≤
      ENNReal.ofReal (4 * (Lam / lam) ^ 2) *
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x)) := by
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * (u x) ^ (-1 : ℝ)
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul (contDiff_pos_rpow (-1) hu hu_pos)
  have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
    hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_cs : HasCompactSupport φ := hζ2_cs.mul_right
  have hφ_sub : tsupport φ ⊆ Ω :=
    (closure_mono (fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by dsimp only [φ]; rw [h0]; simp))).trans hζ_sub
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)
  have htest := hsuper φ hφ_c1 hφ_cs hφ_sub hφ_nn
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x)
  have hgrad_φ : ∀ x i, partialDeriv φ i x =
      2 * ζ x * (u x)⁻¹ * partialDeriv ζ i x -
      ζ x ^ 2 * (u x)⁻¹ ^ 2 * partialDeriv u i x := fun x i ↦ by
    dsimp only [φ]
    rw [partialDeriv_mul (hζ.pow 2) (contDiff_pos_rpow (-1) hu hu_pos) i x,
      partialDeriv_pos_rpow (-1) hu hu_pos i x]
    have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
      have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
      rw [this, partialDeriv_mul hζ hζ i x]; ring
    have hu1 : (u x) ^ (-1 : ℝ) = (u x)⁻¹ := Real.rpow_neg_one (u x)
    have hu2 : (u x) ^ ((-1 : ℝ) - 1) = (u x)⁻¹ ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (hu_pos x).le, inv_pow]; norm_cast
    rw [hz2, hu1, hu2]; ring
  have hpt : ∀ x,
      dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
        (2 * Lam ^ 2 / lam) * Yf x - (lam / 2) * Xf x := fun x ↦ by
    have hlog_sq : euclNormSq (gradVec (fun y ↦ Real.log (u y)) x) =
        (u x)⁻¹ ^ 2 * euclNormSq (gradVec u x) := by
      unfold euclNormSq gradVec
      simp_rw [partialDeriv_pos_log hu hu_pos _ x, mul_pow]
      rw [← Finset.mul_sum]
    have hdot_split : dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) =
        2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) -
        ζ x ^ 2 * (u x)⁻¹ ^ 2 * dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      unfold dotProduct gradVec
      simp_rw [hgrad_φ x, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : lam * Xf x ≤
        ζ x ^ 2 * (u x)⁻¹ ^ 2 * dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      have hc : 0 ≤ ζ x ^ 2 * (u x)⁻¹ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (hA_ell x (gradVec u x)) hc
      dsimp only [Xf]; rw [hlog_sq]; linarith
    have h2 : 2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
        (lam / 2) * Xf x + (2 * Lam ^ 2 / lam) * Yf x := by
      set P : ℝ := |ζ x| * (u x)⁻¹ * Real.sqrt (euclNormSq (gradVec u x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x))
      have hbd1 : 2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
          2 * Lam * P * Q := by
        have hdot_bd := matrix_dot_abs_le hLam hA_bd x (gradVec u x) (gradVec ζ x)
        calc 2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)
            ≤ |2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := le_abs_self _
          _ = 2 * |ζ x| * (u x)⁻¹ * |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_pos (inv_pos.mpr (hu_pos x))]
          _ ≤ 2 * |ζ x| * (u x)⁻¹ *
                (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) :=
              mul_le_mul_of_nonneg_left hdot_bd
                (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
                  (inv_nonneg.mpr (hu_pos x).le))
          _ = 2 * Lam * P * Q := by dsimp only [P, Q]; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp only [P, Xf]; rw [hlog_sq, mul_pow, mul_pow, sq_abs,
          Real.sq_sqrt (euclNormSq_nonneg _)]; ring
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp only [Q, Yf]; rw [Real.sq_sqrt (euclNormSq_nonneg _)]
      have hyoung : 2 * Lam * P * Q ≤ (lam / 2) * P ^ 2 + (2 * Lam ^ 2 / lam) * Q ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (sq_nonneg ((lam / 2) * P - Lam * Q))
          (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
        have heq : (lam / 2)⁻¹ * ((lam / 2) * P - Lam * Q) ^ 2 =
            (lam / 2) * P ^ 2 - 2 * Lam * P * Q + (2 * Lam ^ 2 / lam) * Q ^ 2 := by
          field_simp [hlam.ne']; ring
        linarith
      rw [hP2, hQ2] at hyoung; linarith
    rw [hdot_split]; linarith
  have hXf_i : Integrable Xf volume :=
    ((hζ.continuous.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv (contDiff_pos_log hu hu_pos) i).pow 2))
      |>.integrable_of_hasCompactSupport hζ2_cs.mul_right
  have hYf_i : Integrable Yf volume :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2)
      |>.integrable_of_hasCompactSupport (by
        convert hasCompactSupport_grad_sq_mul (v := fun _ ↦ (1 : ℝ)) hζ_cs using 1
        ext x; simp [euclNormSq, gradVec])
  have hdot_i := integrable_matrix_dot_grad hLam hA_meas hA_bd hu hφ_c1 hφ_cs
  have hI1 : Integrable (fun x ↦ (2 * Lam ^ 2 / lam) * Yf x) volume := hYf_i.const_mul _
  have hI2 : Integrable (fun x ↦ (lam / 2) * Xf x) volume := hXf_i.const_mul _
  have hmono : ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
      ∫ x, ((2 * Lam ^ 2 / lam) * Yf x - (lam / 2) * Xf x) :=
    integral_mono hdot_i (hI1.sub hI2) hpt
  rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul] at hmono
  have hint : ∫ x, Xf x ≤ 4 * (Lam / lam) ^ 2 * ∫ x, Yf x := by
    have h1 : (lam / 2) * ∫ x, Xf x ≤ (2 * Lam ^ 2 / lam) * ∫ x, Yf x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
    have hl : (lam / 2)⁻¹ * ((lam / 2) * ∫ x, Xf x) = ∫ x, Xf x := by field_simp [hlam.ne']
    have hr : (lam / 2)⁻¹ * ((2 * Lam ^ 2 / lam) * ∫ x, Yf x) =
        4 * (Lam / lam) ^ 2 * ∫ x, Yf x := by field_simp [hlam.ne']; ring
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hXf_i (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (euclNormSq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hint

lemma caccioppoli_power_weighted_local {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hβ : 1 ≤ β)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Ω)
    (hsub : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤ 0) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ β) x)) ≤
      ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2)) *
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := by
  have h2β1_ge1 : 1 ≤ 2 * β - 1 := by linarith
  have h2β1_pos : 0 < 2 * β - 1 := by linarith
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (2 * β - 1)
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul (contDiff_nonneg_rpow h2β1_ge1 hu hu_nn)
  have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
    hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_cs : HasCompactSupport φ := hζ2_cs.mul_right
  have hφ_sub : tsupport φ ⊆ Ω :=
    (closure_mono (fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by dsimp only [φ]; rw [h0]; simp))).trans hζ_sub
  have htest := hsub φ hφ_c1 hφ_cs hφ_sub fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_nn x) _)
  have hgrad_φ : ∀ x i, partialDeriv φ i x =
      (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) * partialDeriv u i x +
      2 * ζ x * u x ^ (2 * β - 1) * partialDeriv ζ i x := fun x i ↦ by
    dsimp only [φ]
    rw [partialDeriv_mul (hζ.pow 2) (contDiff_nonneg_rpow h2β1_ge1 hu hu_nn) i x,
      partialDeriv_nonneg_rpow h2β1_ge1 hu hu_nn i x]
    have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
      have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
      rw [this, partialDeriv_mul hζ hζ i x]; ring
    rw [hz2, show 2 * β - 1 - 1 = 2 * β - 2 by ring]; ring
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (2 * β - 2) * euclNormSq (gradVec u x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x) * u x ^ (2 * β)
  have hpt : ∀ x, ((2 * β - 1) * lam / 2) * Xf x -
      (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x ≤
      dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) := fun x ↦ by
    have hdot_split : dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) =
        (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) +
        2 * ζ x * u x ^ (2 * β - 1) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) := by
      unfold dotProduct gradVec
      simp_rw [hgrad_φ x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (2 * β - 1) * lam * Xf x ≤
        (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      have hc : 0 ≤ (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) :=
        mul_nonneg (mul_nonneg h2β1_pos.le (sq_nonneg _)) (Real.rpow_nonneg (hu_nn x) _)
      have := mul_le_mul_of_nonneg_left (hA_ell x (gradVec u x)) hc
      dsimp only [Xf]; linarith
    have h2 : -2 * ζ x * u x ^ (2 * β - 1) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
        ((2 * β - 1) * lam / 2) * Xf x + (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x := by
      have hfact : u x ^ (2 * β - 1) = u x ^ (β - 1) * u x ^ β := by
        rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
        · rw [← h0, Real.zero_rpow h2β1_pos.ne', Real.zero_rpow (by linarith : β ≠ 0), mul_zero]
        · rw [← Real.rpow_add hpos]; congr 1; ring
      have hsq1 : (u x ^ (β - 1)) ^ 2 = u x ^ (2 * β - 2) := by
        rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
        · rcases eq_or_lt_of_le hβ with rfl | hβgt
          · simp [← h0]
          · rw [← h0, Real.zero_rpow (by linarith), zero_pow two_ne_zero,
              Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      have hsq2 : (u x ^ β) ^ 2 = u x ^ (2 * β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x)]; congr 1; push_cast; ring
      set P : ℝ := |ζ x| * u x ^ (β - 1) * Real.sqrt (euclNormSq (gradVec u x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x)) * u x ^ β
      have hbd1 : -2 * ζ x * u x ^ (2 * β - 1) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
          2 * Lam * P * Q := by
        have hdot_bd := matrix_dot_abs_le hLam hA_bd x (gradVec u x) (gradVec ζ x)
        calc -2 * ζ x * u x ^ (2 * β - 1) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)
            ≤ |-2 * ζ x * u x ^ (2 * β - 1) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| :=
              le_abs_self _
          _ = 2 * |ζ x| * u x ^ (2 * β - 1) * |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (Real.rpow_nonneg (hu_nn x) _)]
          _ ≤ 2 * |ζ x| * u x ^ (2 * β - 1) *
                (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) :=
              mul_le_mul_of_nonneg_left hdot_bd (mul_nonneg
                (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg (hu_nn x) _))
          _ = 2 * Lam * P * Q := by rw [hfact]; dsimp only [P, Q]; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp only [P, Xf]; rw [mul_pow, mul_pow, sq_abs, hsq1, Real.sq_sqrt (euclNormSq_nonneg _)]
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp only [Q, Yf]; rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), hsq2]
      set a : ℝ := (2 * β - 1) * lam / 2
      have ha_pos : 0 < a := by positivity
      have hyoung : 2 * Lam * P * Q ≤ a * P ^ 2 + (Lam ^ 2 / a) * Q ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (sq_nonneg (a * P - Lam * Q))
          (inv_nonneg.mpr ha_pos.le)
        have heq : a⁻¹ * (a * P - Lam * Q) ^ 2 =
            a * P ^ 2 - 2 * Lam * P * Q + (Lam ^ 2 / a) * Q ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
      have ha_eq : Lam ^ 2 / a = 2 * Lam ^ 2 / ((2 * β - 1) * lam) := by
        dsimp only [a]; field_simp [h2β1_pos.ne', hlam.ne']
      rw [hP2, hQ2, ha_eq] at hyoung; linarith
    rw [hdot_split]; linarith
  have hXf_c : Continuous Xf :=
    ((hζ.continuous.pow 2).mul (hu.continuous.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hu i).pow 2)
  have hXf_i : Integrable Xf volume :=
    hXf_c.integrable_of_hasCompactSupport hζ2_cs.mul_right.mul_right
  have hYf_i : Integrable Yf volume :=
    ((continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2).mul
      (contDiff_nonneg_rpow (by linarith : 1 ≤ 2 * β) hu hu_nn).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_grad_sq_mul hζ_cs)
  have hdot_i := integrable_matrix_dot_grad hLam hA_meas hA_bd hu hφ_c1 hφ_cs
  have hI1 : Integrable (fun x ↦ ((2 * β - 1) * lam / 2) * Xf x) volume := hXf_i.const_mul _
  have hI2 : Integrable (fun x ↦ (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x) volume :=
    hYf_i.const_mul _
  have hmono : ∫ x, (((2 * β - 1) * lam / 2) * Xf x -
        (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x) ≤
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) :=
    integral_mono (hI1.sub hI2) hdot_i hpt
  rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul] at hmono
  have hcac_int : ∫ x, Xf x ≤ (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) * ∫ x, Yf x := by
    have h1 : ((2 * β - 1) * lam / 2) * ∫ x, Xf x ≤
        (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * ∫ x, Yf x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (inv_nonneg.mpr (by positivity : 0 ≤ (2 * β - 1) * lam / 2))
    have hl : ((2 * β - 1) * lam / 2)⁻¹ * (((2 * β - 1) * lam / 2) * ∫ x, Xf x) = ∫ x, Xf x := by
      field_simp [h2β1_pos.ne', hlam.ne']
    have hr : ((2 * β - 1) * lam / 2)⁻¹ * ((2 * Lam ^ 2 / ((2 * β - 1) * lam)) * ∫ x, Yf x) =
        (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) * ∫ x, Yf x := by
      field_simp [h2β1_pos.ne', hlam.ne']; ring
    linarith
  let Wf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec (fun y ↦ ζ y * u y ^ β) x)
  have hW_le : ∀ x, Wf x ≤ 2 * Yf x + 2 * β ^ 2 * Xf x := fun x ↦ by
    have hsq1 : (u x ^ (β - 1)) ^ 2 = u x ^ (2 * β - 2) := by
      rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
      · rcases eq_or_lt_of_le hβ with rfl | hβgt
        · simp [← h0]
        · rw [← h0, Real.zero_rpow (by linarith), zero_pow two_ne_zero,
            Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
    have hsq2 : (u x ^ β) ^ 2 = u x ^ (2 * β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x)]; congr 1; push_cast; ring
    have hcoord : ∀ i : Fin d, partialDeriv (fun y ↦ ζ y * u y ^ β) i x ^ 2 ≤
        2 * (partialDeriv ζ i x ^ 2 * u x ^ (2 * β)) +
        2 * β ^ 2 * (ζ x ^ 2 * u x ^ (2 * β - 2) * partialDeriv u i x ^ 2) := fun i ↦ by
      rw [partialDeriv_mul hζ (contDiff_nonneg_rpow hβ hu hu_nn) i x,
        partialDeriv_nonneg_rpow hβ hu hu_nn i x]
      have hab : ∀ s t : ℝ, (s + t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := fun s t ↦ by
        nlinarith [sq_nonneg (s - t)]
      calc (ζ x * (β * u x ^ (β - 1) * partialDeriv u i x) +
              u x ^ β * partialDeriv ζ i x) ^ 2
          ≤ 2 * (u x ^ β * partialDeriv ζ i x) ^ 2 +
              2 * (ζ x * (β * u x ^ (β - 1) * partialDeriv u i x)) ^ 2 := by
            linarith [hab (u x ^ β * partialDeriv ζ i x)
              (ζ x * (β * u x ^ (β - 1) * partialDeriv u i x))]
        _ = _ := by rw [mul_pow, hsq2, mul_pow, mul_pow, mul_pow, hsq1]; ring
    calc Wf x = ∑ i, partialDeriv (fun y ↦ ζ y * u y ^ β) i x ^ 2 := rfl
      _ ≤ ∑ i, (2 * (partialDeriv ζ i x ^ 2 * u x ^ (2 * β)) +
            2 * β ^ 2 * (ζ x ^ 2 * u x ^ (2 * β - 2) * partialDeriv u i x ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * Yf x + 2 * β ^ 2 * Xf x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp only [Yf, Xf, euclNormSq, gradVec]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW_i : Integrable Wf volume :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv (hζ.mul (contDiff_nonneg_rpow hβ hu hu_nn)) i).pow 2)
      |>.integrable_of_hasCompactSupport (by
        have hp : HasCompactSupport (fun y ↦ ζ y * u y ^ β) := hζ_cs.mul_right
        convert hasCompactSupport_grad_sq_mul (v := fun _ ↦ (1 : ℝ)) hp using 1
        ext x; simp [euclNormSq, gradVec])
  have hW_int_le : ∫ x, Wf x ≤ 2 * (1 + 4 * (Lam / lam) ^ 2) * ∫ x, Yf x := by
    have hIy : Integrable (fun x ↦ 2 * Yf x) volume := hYf_i.const_mul 2
    have hIx : Integrable (fun x ↦ 2 * β ^ 2 * Xf x) volume := hXf_i.const_mul _
    have hmonoW : ∫ x, Wf x ≤ ∫ x, (2 * Yf x + 2 * β ^ 2 * Xf x) :=
      integral_mono hW_i (hIy.add hIx) hW_le
    rw [integral_add hIy hIx, integral_const_mul, integral_const_mul] at hmonoW
    have hβ_rat : (2 * β / (2 * β - 1)) ^ 2 ≤ 4 := by
      have h1 : 2 * β / (2 * β - 1) ≤ 2 := (div_le_iff₀ h2β1_pos).mpr (by linarith)
      have h2 : 0 ≤ 2 * β / (2 * β - 1) := by positivity
      nlinarith
    have hcoeff : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) ≤
        2 * (4 * (Lam / lam) ^ 2) := by
      have heq : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) =
          2 * (2 * β / (2 * β - 1)) ^ 2 * (Lam / lam) ^ 2 := by
        field_simp [h2β1_pos.ne']; ring
      rw [heq]; nlinarith [sq_nonneg (Lam / lam)]
    have hYf_nn : 0 ≤ ∫ x, Yf x := integral_nonneg fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_nn x) _)
    have h1 := mul_le_mul_of_nonneg_left hcac_int (by positivity : 0 ≤ 2 * β ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hcoeff hYf_nn
    have h3 : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2 * ∫ x, Yf x) =
        2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) * ∫ x, Yf x := by ring
    linarith [hmonoW, h1, h2, h3]
  rw [← ofReal_integral_eq_lintegral_ofReal hW_i (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_nn x) _)),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hW_int_le

lemma caccioppoli_inv_power_weighted_local {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hβ : 0 < β)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Ω)
    (hsuper : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ (-β)) x)) ≤
      ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(2 * β))) := by
  have h2β1_pos : 0 < 2 * β + 1 := by linarith
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (-(2 * β + 1))
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul (contDiff_pos_rpow (-(2 * β + 1)) hu hu_pos)
  have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
    hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_cs : HasCompactSupport φ := hζ2_cs.mul_right
  have hφ_sub : tsupport φ ⊆ Ω :=
    (closure_mono (fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by dsimp only [φ]; rw [h0]; simp))).trans hζ_sub
  have htest := hsuper φ hφ_c1 hφ_cs hφ_sub fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)
  have hgrad_φ : ∀ x i, partialDeriv φ i x =
      2 * ζ x * u x ^ (-(2 * β + 1)) * partialDeriv ζ i x -
      (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) * partialDeriv u i x := fun x i ↦ by
    dsimp only [φ]
    rw [partialDeriv_mul (hζ.pow 2) (contDiff_pos_rpow (-(2 * β + 1)) hu hu_pos) i x,
      partialDeriv_pos_rpow (-(2 * β + 1)) hu hu_pos i x]
    have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
      have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
      rw [this, partialDeriv_mul hζ hζ i x]; ring
    rw [hz2, show -(2 * β + 1) - 1 = -(2 * β + 2) by ring]; ring
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (-(2 * β + 2)) * euclNormSq (gradVec u x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x) * u x ^ (-(2 * β))
  have hpt : ∀ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
      (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x - ((2 * β + 1) * lam / 2) * Xf x := fun x ↦ by
    have hdot_split : dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) =
        2 * ζ x * u x ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) -
        (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      unfold dotProduct gradVec
      simp_rw [hgrad_φ x, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (2 * β + 1) * lam * Xf x ≤
        (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      have hc : 0 ≤ (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) :=
        mul_nonneg (mul_nonneg h2β1_pos.le (sq_nonneg _)) (Real.rpow_nonneg (hu_pos x).le _)
      have := mul_le_mul_of_nonneg_left (hA_ell x (gradVec u x)) hc
      dsimp only [Xf]; linarith
    have h2 : 2 * ζ x * u x ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
        ((2 * β + 1) * lam / 2) * Xf x + (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x := by
      have hfact : u x ^ (-(2 * β + 1)) = u x ^ (-(β + 1)) * u x ^ (-β) := by
        rw [← Real.rpow_add (hu_pos x)]; congr 1; ring
      have hsq1 : (u x ^ (-(β + 1))) ^ 2 = u x ^ (-(2 * β + 2)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
      have hsq2 : (u x ^ (-β)) ^ 2 = u x ^ (-(2 * β)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
      set P : ℝ := |ζ x| * u x ^ (-(β + 1)) * Real.sqrt (euclNormSq (gradVec u x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x)) * u x ^ (-β)
      have hbd1 : 2 * ζ x * u x ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
          2 * Lam * P * Q := by
        have hdot_bd := matrix_dot_abs_le hLam hA_bd x (gradVec u x) (gradVec ζ x)
        calc 2 * ζ x * u x ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)
            ≤ |2 * ζ x * u x ^ (-(2 * β + 1)) *
                dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := le_abs_self _
          _ = 2 * |ζ x| * u x ^ (-(2 * β + 1)) *
                |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (Real.rpow_nonneg (hu_pos x).le _)]
          _ ≤ 2 * |ζ x| * u x ^ (-(2 * β + 1)) *
                (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) :=
              mul_le_mul_of_nonneg_left hdot_bd (mul_nonneg
                (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg (hu_pos x).le _))
          _ = 2 * Lam * P * Q := by rw [hfact]; dsimp only [P, Q]; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp only [P, Xf]; rw [mul_pow, mul_pow, sq_abs, hsq1, Real.sq_sqrt (euclNormSq_nonneg _)]
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp only [Q, Yf]; rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), hsq2]
      set a : ℝ := (2 * β + 1) * lam / 2
      have ha_pos : 0 < a := by positivity
      have hyoung : 2 * Lam * P * Q ≤ a * P ^ 2 + (Lam ^ 2 / a) * Q ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (sq_nonneg (a * P - Lam * Q))
          (inv_nonneg.mpr ha_pos.le)
        have heq : a⁻¹ * (a * P - Lam * Q) ^ 2 =
            a * P ^ 2 - 2 * Lam * P * Q + (Lam ^ 2 / a) * Q ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
      have ha_eq : Lam ^ 2 / a = 2 * Lam ^ 2 / ((2 * β + 1) * lam) := by
        dsimp only [a]; field_simp [h2β1_pos.ne', hlam.ne']
      rw [hP2, hQ2, ha_eq] at hyoung; linarith
    rw [hdot_split]; linarith
  have hXf_i : Integrable Xf volume :=
    (((hζ.continuous.pow 2).mul (contDiff_pos_rpow (-(2 * β + 2)) hu hu_pos).continuous).mul
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hu i).pow 2))
      |>.integrable_of_hasCompactSupport hζ2_cs.mul_right.mul_right
  have hYf_i : Integrable Yf volume :=
    ((continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2).mul
      (contDiff_pos_rpow (-(2 * β)) hu hu_pos).continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_grad_sq_mul hζ_cs)
  have hdot_i := integrable_matrix_dot_grad hLam hA_meas hA_bd hu hφ_c1 hφ_cs
  have hcac_int : ∫ x, Xf x ≤ (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x, Yf x := by
    have hI1 : Integrable (fun x ↦ (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x) volume :=
      hYf_i.const_mul _
    have hI2 : Integrable (fun x ↦ ((2 * β + 1) * lam / 2) * Xf x) volume := hXf_i.const_mul _
    have hmono : ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
        ∫ x, ((2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x - ((2 * β + 1) * lam / 2) * Xf x) :=
      integral_mono hdot_i (hI1.sub hI2) hpt
    rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul] at hmono
    have h1 : ((2 * β + 1) * lam / 2) * ∫ x, Xf x ≤
        (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * ∫ x, Yf x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (inv_nonneg.mpr (by positivity : 0 ≤ (2 * β + 1) * lam / 2))
    have hl : ((2 * β + 1) * lam / 2)⁻¹ * (((2 * β + 1) * lam / 2) * ∫ x, Xf x) = ∫ x, Xf x := by
      field_simp [h2β1_pos.ne', hlam.ne']
    have hr : ((2 * β + 1) * lam / 2)⁻¹ * ((2 * Lam ^ 2 / ((2 * β + 1) * lam)) * ∫ x, Yf x) =
        (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x, Yf x := by
      field_simp [h2β1_pos.ne', hlam.ne']; ring
    linarith
  let Wf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec (fun y ↦ ζ y * u y ^ (-β)) x)
  have hW_le : ∀ x, Wf x ≤ 2 * Yf x + 2 * β ^ 2 * Xf x := fun x ↦ by
    have hsq1 : (u x ^ (-(β + 1))) ^ 2 = u x ^ (-(2 * β + 2)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
    have hsq2 : (u x ^ (-β)) ^ 2 = u x ^ (-(2 * β)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
    have hcoord : ∀ i : Fin d, partialDeriv (fun y ↦ ζ y * u y ^ (-β)) i x ^ 2 ≤
        2 * (partialDeriv ζ i x ^ 2 * u x ^ (-(2 * β))) +
        2 * β ^ 2 * (ζ x ^ 2 * u x ^ (-(2 * β + 2)) * partialDeriv u i x ^ 2) := fun i ↦ by
      rw [partialDeriv_mul hζ (contDiff_pos_rpow (-β) hu hu_pos) i x,
        partialDeriv_pos_rpow (-β) hu hu_pos i x, show -β - 1 = -(β + 1) by ring]
      have hab : ∀ s t : ℝ, (s + t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := fun s t ↦ by
        nlinarith [sq_nonneg (s - t)]
      calc (ζ x * (-β * u x ^ (-(β + 1)) * partialDeriv u i x) +
              u x ^ (-β) * partialDeriv ζ i x) ^ 2
          ≤ 2 * (u x ^ (-β) * partialDeriv ζ i x) ^ 2 +
              2 * (ζ x * (-β * u x ^ (-(β + 1)) * partialDeriv u i x)) ^ 2 := by
            linarith [hab (u x ^ (-β) * partialDeriv ζ i x)
              (ζ x * (-β * u x ^ (-(β + 1)) * partialDeriv u i x))]
        _ = _ := by rw [mul_pow, hsq2, mul_pow, mul_pow, mul_pow, hsq1]; ring
    calc Wf x = ∑ i, partialDeriv (fun y ↦ ζ y * u y ^ (-β)) i x ^ 2 := rfl
      _ ≤ ∑ i, (2 * (partialDeriv ζ i x ^ 2 * u x ^ (-(2 * β))) +
            2 * β ^ 2 * (ζ x ^ 2 * u x ^ (-(2 * β + 2)) * partialDeriv u i x ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * Yf x + 2 * β ^ 2 * Xf x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp only [Yf, Xf, euclNormSq, gradVec]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW_i : Integrable Wf volume :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv (hζ.mul (contDiff_pos_rpow (-β) hu hu_pos)) i).pow 2)
      |>.integrable_of_hasCompactSupport (by
        have hp : HasCompactSupport (fun y ↦ ζ y * u y ^ (-β)) := hζ_cs.mul_right
        convert hasCompactSupport_grad_sq_mul (v := fun _ ↦ (1 : ℝ)) hp using 1
        ext x; simp [euclNormSq, gradVec])
  have hW_int_le : ∫ x, Wf x ≤ 2 * (1 + (Lam / lam) ^ 2) * ∫ x, Yf x := by
    have hIy : Integrable (fun x ↦ 2 * Yf x) volume := hYf_i.const_mul 2
    have hIx : Integrable (fun x ↦ 2 * β ^ 2 * Xf x) volume := hXf_i.const_mul _
    have hmonoW : ∫ x, Wf x ≤ ∫ x, (2 * Yf x + 2 * β ^ 2 * Xf x) :=
      integral_mono hW_i (hIy.add hIx) hW_le
    rw [integral_add hIy hIx, integral_const_mul, integral_const_mul] at hmonoW
    have hβ_rat : (2 * β / (2 * β + 1)) ^ 2 ≤ 1 := by
      have h1 : 2 * β / (2 * β + 1) ≤ 1 := (div_le_one h2β1_pos).mpr (by linarith)
      have h2 : 0 ≤ 2 * β / (2 * β + 1) := by positivity
      nlinarith
    have hcoeff : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) ≤
        2 * (Lam / lam) ^ 2 := by
      have heq : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) =
          2 * (2 * β / (2 * β + 1)) ^ 2 * (Lam / lam) ^ 2 := by
        field_simp [h2β1_pos.ne']; ring
      rw [heq]; nlinarith [sq_nonneg (Lam / lam)]
    have hYf_nn : 0 ≤ ∫ x, Yf x := integral_nonneg fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)
    have h1 := mul_le_mul_of_nonneg_left hcac_int (by positivity : 0 ≤ 2 * β ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hcoeff hYf_nn
    have h3 : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2 * ∫ x, Yf x) =
        2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x, Yf x := by ring
    linarith [hmonoW, h1, h2, h3]
  rw [← ofReal_integral_eq_lintegral_ofReal hW_i (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hW_int_le

private lemma gns_grad_step {n : ℕ} {w : (Fin (n + 3) → ℝ) → ℝ}
    (hw_c1 : ContDiff ℝ 1 w) (hw_cs : HasCompactSupport w) :
    let d : ℝ := (n + 3 : ℕ)
    let χ : ℝ := d / (d - 2)
    let cGNS : ℝ := ((d - 1) / (d - 2)) ^ 2 / d
    (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ χ⁻¹ ≤
      ENNReal.ofReal cGNS * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
  intro d χ cGNS
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  have hχ_pos : 0 < χ := by dsimp [χ]; positivity
  have hgns := gns_lp_lintegral (n := n + 1) (p := 2) (by norm_num)
    (by push_cast; linarith) hw_c1 hw_cs
  have hpS : sobolevConj (n + 3) 2 = 2 * χ := by dsimp [sobolevConj, χ, d]; ring
  have hγ : gnsGamma (n + 3) 2 = 2 * (d - 1) / (d - 2) := by dsimp [gnsGamma, d]
  have hgns' : (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ (2 * χ)⁻¹ ≤
      ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) *
        ∑ i : Fin (n + 3), (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
    simpa only [hpS] using hgns
  have hsq_lhs := ENNReal.rpow_le_rpow hgns' (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (2 * χ)⁻¹ * 2 = χ⁻¹ by field_simp [hχ_pos.ne'],
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hsq_lhs
  have hsum_sq : (∑ i : Fin (n + 3), (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^
        (2 : ℝ) ≤
      ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
    let a : Fin (n + 3) → ℝ≥0∞ := fun i ↦ (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
    have hcs_enn : (∑ i : Fin (n + 3), a i) ^ (2 : ℝ) ≤
        ((n + 3 : ℕ) : ℝ≥0∞) * ∑ i : Fin (n + 3), a i ^ (2 : ℝ) := by
      have hfin_cs : ∀ (f : Fin (n + 3) → ℝ),
          (∑ i, f i) ^ 2 ≤ ((n + 3 : ℕ) : ℝ) * ∑ i, f i ^ 2 := fun f ↦ by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n + 3) ↦ (1 : ℝ)) f
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] using this
      by_cases htop : ∃ i, a i = ⊤
      · obtain ⟨i₀, hi₀⟩ := htop
        have ha2_top : a i₀ ^ (2 : ℝ) = ⊤ := by simp [hi₀]
        have hsum_top : ∑ i, a i ^ (2 : ℝ) = ⊤ :=
          eq_top_iff.mpr (calc (⊤ : ℝ≥0∞) = a i₀ ^ (2 : ℝ) := ha2_top.symm
            _ ≤ ∑ i, a i ^ (2 : ℝ) :=
              Finset.single_le_sum (f := fun i ↦ a i ^ (2 : ℝ))
                (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
        rw [hsum_top, ENNReal.mul_top (by norm_cast)]; exact le_top
      · push Not at htop
        have hrew_l : ∑ i, a i = ENNReal.ofReal (∑ i, (a i).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
          exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (htop i)).symm
        have hrew_r : ∑ i, a i ^ (2 : ℝ) = ENNReal.ofReal (∑ i, (a i).toReal ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← ENNReal.ofReal_toReal (htop i)]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two]
        rw [hrew_l, hrew_r, ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, ← ENNReal.ofReal_natCast (n + 3),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hfin_cs fun i ↦ (a i).toReal)
    have hsum_eq : ∑ i : Fin (n + 3), a i ^ (2 : ℝ) =
        ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
      have ha2 : ∀ i, a i ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal (partialDeriv w i x ^ 2) := fun i ↦ by
        dsimp only [a]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        rw [Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      simp_rw [ha2]
      rw [← lintegral_finsetSum (f := fun i x ↦ ENNReal.ofReal (partialDeriv w i x ^ 2)) _
        fun i _ ↦ ENNReal.continuous_ofReal.measurable.comp
          ((continuous_partialDeriv hw_c1 i).measurable.pow_const 2)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]; rfl
    rw [hsum_eq] at hcs_enn
    convert hcs_enn using 2
    dsimp [d]
    rw [show ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by push_cast; rfl,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  have hconst_eq : (ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d))) ^ (2 : ℝ) * ENNReal.ofReal d =
      ENNReal.ofReal cGNS := by
    have hgp : 0 ≤ gnsGamma (n + 3) 2 / (2 * d) := by
      have hdm1 : 0 ≤ d - 1 := by linarith
      rw [hγ]; exact div_nonneg (div_nonneg (by linarith) hdm2_pos.le) (by linarith)
    rw [ENNReal.ofReal_rpow_of_nonneg hgp (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; rw [hγ]; dsimp [cGNS]; field_simp [hd_pos.ne', hdm2_pos.ne']
  calc (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ χ⁻¹
      ≤ ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) ^ (2 : ℝ) *
          (∑ i, (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := hsq_lhs
    _ ≤ ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) ^ (2 : ℝ) *
          (ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x))) := by gcongr
    _ = ENNReal.ofReal cGNS * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
        rw [← mul_assoc, hconst_eq]

private lemma moser_sup_local_p2 {n : ℕ} {Ω : Set (Fin (n + 3) → ℝ)}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hR : 0 < R)
    (hsub_Ω : ∀ r, 0 ≤ r → r < R → {x | euclNormSq (x - x₀) ≤ r ^ 2} ⊆ Ω)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hsub : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤ 0) :
    let d : ℝ := (n + 3 : ℕ)
    let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    let C₂ : ℝ := cS ^ (d / 4) * (4 : ℝ) ^ (d * (d - 2) / 8)
    ENNReal.ofReal (u x₀) ≤
      ENNReal.ofReal (C₂ * R ^ (-d / 2)) *
        (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
  intro d cS C₂
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < d - 1 := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  let χ : ℝ := d / (d - 2)
  have hχ_gt1 : 1 < χ := (one_lt_div hdm2_pos).mpr (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hcS_pos : 0 < cS := by dsimp [cS]; positivity
  -- Shrink to `R' ∈ (0, R)` so `tsupport ζ_k ⊆ closedBall R' ⊆ Ω`, then let `R' → R`.
  have hpt_lt : ∀ R' : ℝ, 0 < R' → R' < R →
      ENNReal.ofReal (u x₀) ≤
        ENNReal.ofReal (C₂ * R' ^ (-d / 2)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
    fun R' hR'_pos hR'_lt ↦ by
      let r : ℕ → ℝ := fun k ↦ R' * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))
      let B : ℕ → Set (Fin (n + 3) → ℝ) := fun k ↦ euclBall x₀ (r k)
      have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ (isOpen_euclBall x₀ (r k)).measurableSet
      have hr0 : r 0 = R' := by dsimp [r]; ring
      have hB0_sub : B 0 ⊆ euclBall x₀ R := by
        dsimp [B]; rw [hr0]
        exact fun y hy ↦ lt_of_lt_of_le hy (pow_le_pow_left₀ hR'_pos.le hR'_lt.le 2)
      have hsub_half : euclBall x₀ (R' / 2) ⊆ ⋂ k, B k := fun x hx ↦
        mem_iInter.mpr fun k ↦ by
          change euclNormSq (x - x₀) < r k ^ 2
          have hle : R' / 2 ≤ r k := by
            dsimp [r]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
          exact lt_of_lt_of_le hx (pow_le_pow_left₀ (by linarith) hle 2)
      have hstep : ∀ k : ℕ,
          (∫⁻ x in B (k + 1), ENNReal.ofReal (u x) ^ (2 * χ ^ (k + 1))) ^ (2 * χ ^ (k + 1))⁻¹ ≤
            ENNReal.ofReal ((cS * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (2 * χ ^ k)⁻¹) *
              (∫⁻ x in B k, ENNReal.ofReal (u x) ^ (2 * χ ^ k)) ^ (2 * χ ^ k)⁻¹ := fun k ↦ by
        let β : ℝ := χ ^ k
        have hβ_ge1 : 1 ≤ β := one_le_pow₀ hχ_gt1.le
        have hr1_nn : 0 ≤ r (k + 1) := by dsimp [r]; positivity
        have hgap : r k - r (k + 1) = R' * (1 / 2 : ℝ) ^ (k + 2) := by dsimp [r]; ring
        have hgap_pos : 0 < R' * (1 / 2 : ℝ) ^ (k + 2) := by positivity
        have hr_lt : r (k + 1) < r k := by linarith
        have hrk_lt_R : r k < R := by
          have : r k ≤ R' := by
            dsimp [r]
            have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
              rw [pow_succ]
              nlinarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1)]
            nlinarith
          linarith
        let ζ := ballCutoff x₀ (r (k + 1)) (r k)
        have hζ_sub : tsupport ζ ⊆ Ω :=
          (tsupport_ballCutoff_subset_euclBall hr1_nn hr_lt
            (by linarith : r k < (r k + R) / 2)).trans
            (fun y hy ↦ hsub_Ω ((r k + R) / 2) (by linarith) (by linarith)
              (le_of_lt (show euclNormSq (y - x₀) < ((r k + R) / 2) ^ 2 from hy)))
        have hgns := gns_grad_step
          ((ballCutoff_contDiff x₀ (r (k + 1)) (r k)).mul (contDiff_nonneg_rpow hβ_ge1 hu hu_nn))
          ((ballCutoff_hasCompactSupport hr1_nn hr_lt).mul_right)
        have hcac := caccioppoli_power_weighted_local hlam hLam hβ_ge1 hA_meas hA_ell hA_bd
          hu hu_nn (ballCutoff_contDiff x₀ (r (k + 1)) (r k))
          (ballCutoff_hasCompactSupport hr1_nn hr_lt) hζ_sub hsub
        have hL_le : ∫⁻ x in B (k + 1), ENNReal.ofReal (u x) ^ (2 * χ ^ (k + 1)) ≤
            ∫⁻ x, ‖ζ x * u x ^ β‖ₑ ^ (2 * χ) := by
          calc ∫⁻ x in B (k + 1), ENNReal.ofReal (u x) ^ (2 * χ ^ (k + 1))
              = ∫⁻ x in B (k + 1), ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ) :=
                setLIntegral_congr_fun (hB_meas (k + 1)) fun x hx ↦ by
                  dsimp only [ζ]; rw [ballCutoff_eq_one hr1_nn hr_lt hx, one_mul,
                    ← ENNReal.ofReal_rpow_of_nonneg (hu_nn x) (by positivity), ← ENNReal.rpow_mul]
                  congr 1; dsimp [β]; ring
            _ ≤ ∫⁻ x, ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ) := setLIntegral_le_lintegral _ _
            _ ≤ ∫⁻ x, ‖ζ x * u x ^ β‖ₑ ^ (2 * χ) := lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
                (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
                (by linarith)
        have hR_le : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) ≤
            ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
              ∫⁻ x in B k, ENNReal.ofReal (u x) ^ (2 * χ ^ k) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          calc ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β))
              = ∫⁻ x in B k, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := by
                rw [← lintegral_indicator (hB_meas k)]
                refine lintegral_congr fun x ↦ ?_
                by_cases hx : x ∈ B k
                · simp [hx]
                · simp only [indicator_of_notMem hx]; dsimp only [ζ]
                  rw [ballCutoff_grad_eq_zero hr1_nn hr_lt hx, zero_mul, ENNReal.ofReal_zero]
            _ ≤ ∫⁻ x in B k, ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
                  ENNReal.ofReal (u x) ^ (2 * χ ^ k) :=
                lintegral_mono fun x ↦ by
                  rw [ENNReal.ofReal_rpow_of_nonneg (hu_nn x) (by positivity),
                    ← ENNReal.ofReal_mul (sq_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                    (ballCutoff_grad_sq_le hr1_nn hr_lt x) (Real.rpow_nonneg (hu_nn x) _))
        have hgrad_c : (3 / (r k - r (k + 1))) ^ 2 = 144 * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k := by
          rw [hgap]
          have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
          have hR2 : R' ^ (-2 : ℝ) = (R' ^ 2)⁻¹ := by rw [Real.rpow_neg hR'_pos.le]; norm_cast
          have h4k : (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ = (4 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
              inv_pow, inv_inv]
          rw [hpow, hR2, div_pow, mul_pow, mul_pow]
          have hne1 : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          calc (3 : ℝ) ^ 2 / (R' ^ 2 * ((1 / 4 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ k) ^ 2))
              = (3 : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ 2)⁻¹ * (R' ^ 2)⁻¹ * (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ := by
                field_simp [hR'_pos.ne', hne1]
            _ = 144 * (R' ^ 2)⁻¹ * (4 : ℝ) ^ k := by rw [h4k]; norm_num
        have hcomb : (∫⁻ x in B (k + 1), ENNReal.ofReal (u x) ^ (2 * χ ^ (k + 1))) ^ χ⁻¹ ≤
            ENNReal.ofReal (cS * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
              ∫⁻ x in B k, ENNReal.ofReal (u x) ^ (2 * χ ^ k) := by
          calc (∫⁻ x in B (k + 1), ENNReal.ofReal (u x) ^ (2 * χ ^ (k + 1))) ^ χ⁻¹
              ≤ (∫⁻ x, ‖ζ x * u x ^ β‖ₑ ^ (2 * χ)) ^ χ⁻¹ :=
                ENNReal.rpow_le_rpow hL_le (inv_nonneg.mpr hχ_pos.le)
            _ ≤ ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
                  ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ β) x)) := hgns
            _ ≤ ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
                  (ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2)) *
                    ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β))) := by gcongr
            _ ≤ ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
                  (ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2)) *
                    (ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
                      ∫⁻ x in B k, ENNReal.ofReal (u x) ^ (2 * χ ^ k))) := by gcongr
            _ = ENNReal.ofReal (cS * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
                  ∫⁻ x in B k, ENNReal.ofReal (u x) ^ (2 * χ ^ k) := by
                rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity), hgrad_c]
                congr 2; dsimp [cS]; ring
        have hraise := ENNReal.rpow_le_rpow hcomb (by positivity : 0 ≤ (2 * χ ^ k)⁻¹)
        rw [← ENNReal.rpow_mul, show χ⁻¹ * (2 * χ ^ k)⁻¹ = (2 * χ ^ (k + 1))⁻¹ by
            rw [← mul_inv]; congr 1; ring,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hraise
        exact hraise
      have hmoser := moser_iteration_essSup (Ω := B) (u := fun x ↦ ENNReal.ofReal (u x))
        (ENNReal.continuous_ofReal.comp hu.continuous).measurable.aemeasurable
        (ENNReal.continuous_ofReal.comp hu.continuous).measurable.aemeasurable
        (by norm_num : (0 : ℝ) < 2) hχ_gt1 (mul_pos hcS_pos (Real.rpow_pos_of_pos hR'_pos (-2)))
        (by norm_num : (1 : ℝ) ≤ 4) hstep
      have hchi1 : χ / (2 * (χ - 1)) = d / 4 := by
        dsimp [χ]; field_simp [hdm2_pos.ne']; ring
      have hchi2 : χ / (2 * (χ - 1) ^ 2) = d * (d - 2) / 8 := by
        dsimp [χ]; field_simp [hdm2_pos.ne']; ring
      have hcs_eq : (cS * R' ^ (-2 : ℝ)) ^ (χ / (2 * (χ - 1))) *
            (4 : ℝ) ^ (χ / (2 * (χ - 1) ^ 2)) = C₂ * R' ^ (-d / 2) := by
        rw [hchi1, hchi2, Real.mul_rpow hcS_pos.le (Real.rpow_nonneg hR'_pos.le (-2)),
          ← Real.rpow_mul hR'_pos.le, show (-2 : ℝ) * (d / 4) = -d / 2 by ring]
        dsimp [C₂]; ring
      rw [hcs_eq] at hmoser
      have hmono0 : ∫⁻ y in B 0, ENNReal.ofReal (u y) ^ (2 : ℝ) ≤
          ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ (2 : ℝ) :=
        lintegral_mono_set (μ := volume) hB0_sub
      set rhs : ℝ≥0∞ := ENNReal.ofReal (C₂ * R' ^ (-d / 2)) *
        (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
      have hae : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R' / 2))), ENNReal.ofReal (u x) ≤ rhs := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_half hmoser] with x hx
        exact hx.trans (mul_le_mul_of_nonneg_left
          (ENNReal.rpow_le_rpow hmono0 (by positivity)) zero_le)
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {z | rhs < ENNReal.ofReal (u z) ∧ z ∈ euclBall x₀ (R' / 2)} :=
        (isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hu.continuous)).inter
          (isOpen_euclBall x₀ (R' / 2))
      have hmem : x₀ ∈ {z | rhs < ENNReal.ofReal (u z) ∧ z ∈ euclBall x₀ (R' / 2)} :=
        ⟨hlt, center_mem_euclBall x₀ (by linarith)⟩
      have hpos := hopen.measure_pos volume ⟨x₀, hmem⟩
      have hnull := ae_iff.mp hae
      rw [Measure.restrict_apply' (isOpen_euclBall x₀ (R' / 2)).measurableSet] at hnull
      refine hpos.ne' (measure_mono_null
        (t := {z | ¬ ENNReal.ofReal (u z) ≤ rhs} ∩ euclBall x₀ (R' / 2))
        (fun z hz ↦ ⟨not_le.mpr hz.1, hz.2⟩) hnull)
  -- Pass `R' = R * (1 - 1 / (m + 2)) → R⁻`!
  set I : ℝ≥0∞ := (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
  rcases eq_or_ne I ⊤ with hIt | hIt
  · have hc_ne : ENNReal.ofReal (C₂ * R ^ (-d / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by dsimp [C₂]; positivity)).ne'
    rw [hIt, ENNReal.mul_top hc_ne]; exact le_top
  · have hlim : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal (C₂ * (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ (-d / 2)) * I)
        atTop (𝓝 (ENNReal.ofReal (C₂ * R ^ (-d / 2)) * I)) := by
      have hR_lim : Tendsto (fun m : ℕ ↦ R * (1 - ((m : ℝ) + 2)⁻¹)) atTop (𝓝 R) := by
        have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero, mul_one] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul R
      have hpow_lim : Tendsto (fun m : ℕ ↦ C₂ * (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ (-d / 2))
          atTop (𝓝 (C₂ * R ^ (-d / 2))) :=
        ((Real.continuousAt_rpow_const R (-d / 2) (Or.inl hR.ne')).tendsto.comp hR_lim).const_mul C₂
      have hof : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal (C₂ * (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ (-d / 2)))
          atTop (𝓝 (ENNReal.ofReal (C₂ * R ^ (-d / 2)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_lim
      exact ENNReal.Tendsto.mul_const hof (Or.inr hIt)
    refine ge_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have hinv_lt : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact hpt_lt (R * (1 - ((m : ℝ) + 2)⁻¹))
      (mul_pos hR (by linarith)) (by nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < m + 2)])

/-- Clean local `moser_inf_local_ball` lemma proved pointwise on `euclBall x₀ (R / 2)`. -/
lemma moser_inf_local_ball_pt {n : ℕ} {Ω : Set (Fin (n + 3) → ℝ)}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam p₀ R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hp₀ : 0 < p₀) (hR : 0 < R)
    (hsub_Ω : ∀ r, 0 ≤ r → r < R → {x | euclNormSq (x - x₀) ≤ r ^ 2} ⊆ Ω)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsuper : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    let d : ℝ := (n + 3 : ℕ)
    let cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
    ∀ x ∈ euclBall x₀ (R / 2),
      ENNReal.ofReal (u x)⁻¹ ≤
        ENNReal.ofReal (cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀)) *
            R ^ (-d / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y)⁻¹ ^ p₀) ^ p₀⁻¹ := by
  intro d cI x hx
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < d - 1 := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  let χ : ℝ := d / (d - 2)
  have hχ_gt1 : 1 < χ := (one_lt_div hdm2_pos).mpr (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hcI_pos : 0 < cI := by dsimp [cI]; positivity
  let C_i : ℝ := cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
  let I : ℝ≥0∞ := (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y)⁻¹ ^ p₀) ^ p₀⁻¹
  have hpt_r : ∀ R' : ℝ, 0 < R' → R' < R → x ∈ euclBall x₀ (R' / 2) →
      ENNReal.ofReal (u x)⁻¹ ≤ ENNReal.ofReal (C_i * R' ^ (-d / p₀)) * I := fun R' h1 h2 hxin ↦ by
    let r' : ℕ → ℝ := fun k ↦ R' * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))
    let B' : ℕ → Set (Fin (n + 3) → ℝ) := fun k ↦ euclBall x₀ (r' k)
    have hB'_meas : ∀ k, MeasurableSet (B' k) := fun k ↦ (isOpen_euclBall x₀ (r' k)).measurableSet
    have hr'0 : r' 0 = R' := by dsimp [r']; ring
    have hsub_h' : euclBall x₀ (R' / 2) ⊆ ⋂ k, B' k := fun z hz ↦
      mem_iInter.mpr fun k ↦ by
        change euclNormSq (z - x₀) < r' k ^ 2
        have hle : R' / 2 ≤ r' k := by
          dsimp [r']; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
        exact lt_of_lt_of_le hz (pow_le_pow_left₀ (by linarith) hle 2)
    have hstep : ∀ k : ℕ,
        (∫⁻ z in B' (k + 1), ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ (k + 1))) ^ (p₀ * χ ^ (k + 1))⁻¹ ≤
          ENNReal.ofReal ((cI * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (p₀ * χ ^ k)⁻¹) *
            (∫⁻ z in B' k, ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ k)) ^ (p₀ * χ ^ k)⁻¹ := fun k ↦ by
      let β : ℝ := (p₀ / 2) * χ ^ k
      have hβ_pos : 0 < β := by positivity
      have h2β : 2 * β = p₀ * χ ^ k := by dsimp [β]; ring
      have hr1_nn : 0 ≤ r' (k + 1) := by dsimp [r']; positivity
      have hgap : r' k - r' (k + 1) = R' * (1 / 2 : ℝ) ^ (k + 2) := by dsimp [r']; ring
      have hgap_pos : 0 < R' * (1 / 2 : ℝ) ^ (k + 2) := by positivity
      have hr_lt : r' (k + 1) < r' k := by linarith
      have hrk_lt_R : r' k < R := by
        have : r' k ≤ R' := by
          dsimp [r']
          have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
            rw [pow_succ]
            nlinarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)]
          nlinarith
        linarith
      let ζ := ballCutoff x₀ (r' (k + 1)) (r' k)
      have hζ_sub : tsupport ζ ⊆ Ω :=
        (tsupport_ballCutoff_subset_euclBall hr1_nn hr_lt
          (by linarith : r' k < (r' k + R) / 2)).trans
          (fun y hy ↦ hsub_Ω ((r' k + R) / 2) (by linarith) (by linarith)
            (le_of_lt (show euclNormSq (y - x₀) < ((r' k + R) / 2) ^ 2 from hy)))
      have hgns := gns_grad_step
        ((ballCutoff_contDiff x₀ (r' (k + 1)) (r' k)).mul (contDiff_pos_rpow (-β) hu hu_pos))
        ((ballCutoff_hasCompactSupport hr1_nn hr_lt).mul_right)
      have hcac := caccioppoli_inv_power_weighted_local hlam hLam hβ_pos hA_meas hA_ell hA_bd
        hu hu_pos (ballCutoff_contDiff x₀ (r' (k + 1)) (r' k))
        (ballCutoff_hasCompactSupport hr1_nn hr_lt) hζ_sub hsuper
      have hL_le : ∫⁻ z in B' (k + 1), ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ (k + 1)) ≤
          ∫⁻ z, ‖ζ z * u z ^ (-β)‖ₑ ^ (2 * χ) := by
        calc ∫⁻ z in B' (k + 1), ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ (k + 1))
            = ∫⁻ z in B' (k + 1), ENNReal.ofReal (ζ z * u z ^ (-β)) ^ (2 * χ) :=
              setLIntegral_congr_fun (hB'_meas (k + 1)) fun z hz ↦ by
                dsimp only [ζ]; rw [ballCutoff_eq_one hr1_nn hr_lt hz, one_mul,
                  show u z ^ (-β) = (u z)⁻¹ ^ β by rw [Real.rpow_neg (hu_pos z).le,
                    Real.inv_rpow (hu_pos z).le],
                  ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hu_pos z).le) hβ_pos.le,
                  ← ENNReal.rpow_mul]
                congr 1; dsimp [β]; ring
          _ ≤ ∫⁻ z, ENNReal.ofReal (ζ z * u z ^ (-β)) ^ (2 * χ) := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ z, ‖ζ z * u z ^ (-β)‖ₑ ^ (2 * χ) := lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
              (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
              (by linarith)
      have hR_le : ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec ζ z) * u z ^ (-(2 * β))) ≤
          ENNReal.ofReal ((3 / (r' k - r' (k + 1))) ^ 2) *
            ∫⁻ z in B' k, ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ k) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec ζ z) * u z ^ (-(2 * β)))
            = ∫⁻ z in B' k, ENNReal.ofReal (euclNormSq (gradVec ζ z) * u z ^ (-(2 * β))) := by
              rw [← lintegral_indicator (hB'_meas k)]
              refine lintegral_congr fun z ↦ ?_
              by_cases hz : z ∈ B' k
              · simp [hz]
              · simp only [indicator_of_notMem hz]; dsimp only [ζ]
                rw [ballCutoff_grad_eq_zero hr1_nn hr_lt hz, zero_mul, ENNReal.ofReal_zero]
          _ ≤ ∫⁻ z in B' k, ENNReal.ofReal ((3 / (r' k - r' (k + 1))) ^ 2) *
                ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ k) :=
              lintegral_mono fun z ↦ by
                rw [show u z ^ (-(2 * β)) = (u z)⁻¹ ^ (2 * β) by
                    rw [Real.rpow_neg (hu_pos z).le, Real.inv_rpow (hu_pos z).le],
                  ← h2β, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hu_pos z).le)
                    (by linarith), ← ENNReal.ofReal_mul (sq_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                  (ballCutoff_grad_sq_le hr1_nn hr_lt z)
                  (Real.rpow_nonneg (inv_nonneg.mpr (hu_pos z).le) _))
      have hgrad_c : (3 / (r' k - r' (k + 1))) ^ 2 = 144 * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k := by
        rw [hgap]
        have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
        have hR2 : R' ^ (-2 : ℝ) = (R' ^ 2)⁻¹ := by rw [Real.rpow_neg h1.le]; norm_cast
        have h4k : (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
            inv_pow, inv_inv]
        rw [hpow, hR2, div_pow, mul_pow, mul_pow]
        have hne1 : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        calc (3 : ℝ) ^ 2 / (R' ^ 2 * ((1 / 4 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ k) ^ 2))
            = (3 : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ 2)⁻¹ * (R' ^ 2)⁻¹ * (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ := by
              field_simp [h1.ne', hne1]
          _ = 144 * (R' ^ 2)⁻¹ * (4 : ℝ) ^ k := by rw [h4k]; norm_num
      have hcomb : (∫⁻ z in B' (k + 1), ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹ ≤
          ENNReal.ofReal (cI * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
            ∫⁻ z in B' k, ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ k) := by
        calc (∫⁻ z in B' (k + 1), ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹
            ≤ (∫⁻ z, ‖ζ z * u z ^ (-β)‖ₑ ^ (2 * χ)) ^ χ⁻¹ :=
              ENNReal.rpow_le_rpow hL_le (inv_nonneg.mpr hχ_pos.le)
          _ ≤ ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
                ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ (-β)) z)) := hgns
          _ ≤ ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
                (ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
                  ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec ζ z) * u z ^ (-(2 * β)))) := by gcongr
          _ ≤ ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
                (ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
                  (ENNReal.ofReal ((3 / (r' k - r' (k + 1))) ^ 2) *
                    ∫⁻ z in B' k, ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ k))) := by gcongr
          _ = ENNReal.ofReal (cI * R' ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
                ∫⁻ z in B' k, ENNReal.ofReal (u z)⁻¹ ^ (p₀ * χ ^ k) := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), hgrad_c]
              congr 2; dsimp [cI]; ring
      have hraise := ENNReal.rpow_le_rpow hcomb (by positivity : 0 ≤ (p₀ * χ ^ k)⁻¹)
      rw [← ENNReal.rpow_mul, show χ⁻¹ * (p₀ * χ ^ k)⁻¹ = (p₀ * χ ^ (k + 1))⁻¹ by
          rw [← mul_inv]; congr 1; ring,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hraise
      exact hraise
    have hu_inv_m : AEMeasurable (fun z ↦ ENNReal.ofReal (u z)⁻¹) :=
      (ENNReal.continuous_ofReal.comp (hu.continuous.inv₀ fun z ↦ (hu_pos z).ne')).measurable
        |>.aemeasurable
    have hmoser := moser_iteration_essSup (Ω := B') (u := fun z ↦ ENNReal.ofReal (u z)⁻¹)
      hu_inv_m.restrict hu_inv_m.restrict hp₀ hχ_gt1
      (mul_pos hcI_pos (Real.rpow_pos_of_pos h1 (-2)))
      (by norm_num : (1 : ℝ) ≤ 4) hstep
    have hchi1 : χ / (p₀ * (χ - 1)) = d / (2 * p₀) := by
      dsimp [χ]; field_simp [hp₀.ne', hdm2_pos.ne']; ring
    have hchi2 : χ / (p₀ * (χ - 1) ^ 2) = d * (d - 2) / (4 * p₀) := by
      dsimp [χ]; field_simp [hp₀.ne', hdm2_pos.ne']; ring
    have hcs_eq : (cI * R' ^ (-2 : ℝ)) ^ (χ / (p₀ * (χ - 1))) *
          (4 : ℝ) ^ (χ / (p₀ * (χ - 1) ^ 2)) = C_i * R' ^ (-d / p₀) := by
      rw [hchi1, hchi2, Real.mul_rpow hcI_pos.le (Real.rpow_nonneg h1.le (-2)),
        ← Real.rpow_mul h1.le,
        show (-2 : ℝ) * (d / (2 * p₀)) = -d / p₀ by field_simp [hp₀.ne']]
      dsimp [C_i]; ring
    rw [hcs_eq] at hmoser
    have hB'0_sub : B' 0 ⊆ euclBall x₀ R := by
      dsimp [B']; rw [hr'0]; exact fun y hy ↦ lt_of_lt_of_le hy (pow_le_pow_left₀ h1.le h2.le 2)
    have hmono0 : ∫⁻ y in B' 0, ENNReal.ofReal (u y)⁻¹ ^ p₀ ≤
        ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y)⁻¹ ^ p₀ :=
      lintegral_mono_set (μ := volume) hB'0_sub
    have hae : ∀ᵐ z ∂(volume.restrict (euclBall x₀ (R' / 2))),
        ENNReal.ofReal (u z)⁻¹ ≤ ENNReal.ofReal (C_i * R' ^ (-d / p₀)) * I := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_h' hmoser] with z hz
      exact hz.trans (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hmono0 (by positivity)) zero_le)
    set rhs := ENNReal.ofReal (C_i * R' ^ (-d / p₀)) * I
    by_contra hlt; push Not at hlt
    have hopen : IsOpen {z | rhs < ENNReal.ofReal (u z)⁻¹ ∧ z ∈ euclBall x₀ (R' / 2)} :=
      (isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp
        (hu.continuous.inv₀ fun z ↦ (hu_pos z).ne'))).inter (isOpen_euclBall x₀ (R' / 2))
    have hmem : x ∈ {z | rhs < ENNReal.ofReal (u z)⁻¹ ∧ z ∈ euclBall x₀ (R' / 2)} := ⟨hlt, hxin⟩
    have hpos := hopen.measure_pos volume ⟨x, hmem⟩
    have hnull := ae_iff.mp hae
    rw [Measure.restrict_apply' (isOpen_euclBall x₀ (R' / 2)).measurableSet] at hnull
    refine hpos.ne' (measure_mono_null
      (t := {z | ¬ ENNReal.ofReal (u z)⁻¹ ≤ rhs} ∩ euclBall x₀ (R' / 2))
      (fun z hz ↦ ⟨not_le.mpr hz.1, hz.2⟩) hnull)
  rcases eq_or_ne I ⊤ with hIt | hIt
  · have hc_ne : ENNReal.ofReal (C_i * R ^ (-d / p₀)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by dsimp [C_i]; positivity)).ne'
    change ENNReal.ofReal (u x)⁻¹ ≤ ENNReal.ofReal (C_i * R ^ (-d / p₀)) * I
    rw [hIt, ENNReal.mul_top hc_ne]; exact le_top
  have hlim : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (C_i * (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ (-d / p₀)) * I)
      atTop (𝓝 (ENNReal.ofReal (C_i * R ^ (-d / p₀)) * I)) := by
    have hR_lim : Tendsto (fun m : ℕ ↦ R * (1 - ((m : ℝ) + 2)⁻¹)) atTop (𝓝 R) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul R
    have hpow_lim := ((Real.continuousAt_rpow_const R (-d / p₀) (Or.inl hR.ne')).tendsto.comp
      hR_lim).const_mul C_i
    have hof : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal (C_i * (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ (-d / p₀)))
        atTop (𝓝 (ENNReal.ofReal (C_i * R ^ (-d / p₀)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow_lim
    exact ENNReal.Tendsto.mul_const hof (Or.inr hIt)
  have hev : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (u x)⁻¹ ≤
        ENNReal.ofReal (C_i * (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ (-d / p₀)) * I := by
    have hR_lim : Tendsto (fun m : ℕ ↦ (R * (1 - ((m : ℝ) + 2)⁻¹) / 2) ^ 2) atTop
        (𝓝 ((R / 2) ^ 2)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero, mul_one] using
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul R).div_const 2).pow 2
    filter_upwards [hR_lim.eventually (Ioi_mem_nhds hx)] with m hm
    have hinv_lt : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact hpt_r (R * (1 - ((m : ℝ) + 2)⁻¹)) (mul_pos hR (by linarith))
      (by nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < m + 2)]) hm
  exact ge_of_tendsto hlim hev

set_option maxHeartbeats 800000 in
-- Combines local BMO, John–Nirenberg, Giaquinta iteration, Moser sup/inf, and BMO crossover.
/-- **True local Moser Harnack inequality (Gilbarg–Trudinger Theorem 8.20)** for `d = n + 3 ≥ 3`,
measurable discontinuous non-symmetric uniformly elliptic `A`, requiring `u > 0` and
`-div(A ∇u) = 0` **ONLY on `euclBall x₀ (6 * √d * R)`** (NO global positivity, NO global PDE,
NO `hbmo`)! -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_local_harnack_ball {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hu_pos : ∀ x ∈ euclBall x₀ (6 * Real.sqrt ((n + 3 : ℕ) : ℝ) * R), 0 < u x)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ euclBall x₀ (6 * Real.sqrt ((n + 3 : ℕ) : ℝ) * R) →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ (R / 2), ∀ y ∈ euclBall x₀ (R / 2),
      u x ≤ moserHarnackConst (n + 3) lam Lam * u y := by
  let d : ℝ := (n + 3 : ℕ)
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  -- Smoothly clamp `u` to `1` outside `euclBall x₀ (5.5 √d R)` so `v > 0` globally while `v = u`
  -- identically on `euclBall x₀ (5.1 √d R)` (where EVERY cutoff in the Harnack proof lives!).
  let R_in : ℝ := (11 / 2 : ℝ) * Real.sqrt d * R
  let R_out : ℝ := (23 / 4 : ℝ) * Real.sqrt d * R
  let R_big : ℝ := 6 * Real.sqrt d * R
  let η := ballCutoff x₀ R_in R_out
  let v : (Fin (n + 3) → ℝ) → ℝ := fun z ↦ η z * u z + (1 - η z) * 1
  have hv_c1 : ContDiff ℝ 1 v :=
    ((ballCutoff_contDiff x₀ R_in R_out).mul hu).add
      ((contDiff_const.sub (ballCutoff_contDiff x₀ R_in R_out)).mul contDiff_const)
  have hv_pos : ∀ z, 0 < v z := fun z ↦ by
    have hη := ballCutoff_mem_Icc x₀ R_in R_out z
    have hRin_nn : 0 ≤ R_in := by dsimp [R_in]; positivity
    have hRin_lt : R_in < R_out := by dsimp [R_in, R_out]; nlinarith
    have hRout_nn : 0 ≤ R_out := by dsimp [R_out]; positivity
    have hRout_le : R_out ≤ R_big := by dsimp [R_out, R_big]; nlinarith
    by_cases hz : z ∈ euclBall x₀ R_out
    · have hηp : 0 < η z := ballCutoff_pos_on hRin_nn hRin_lt hz
      have huz : 0 < u z := hu_pos z (lt_of_lt_of_le hz (pow_le_pow_left₀ hRout_nn hRout_le 2))
      dsimp only [v]; nlinarith
    · have hη0 : η z = 0 := ballCutoff_eq_zero hRin_nn hRin_lt hz
      dsimp only [v]; rw [hη0]; norm_num
  have hv_eq_u : ∀ z ∈ euclBall x₀ R_in, v z = u z := fun z hz ↦ by
    have hRin_nn : 0 ≤ R_in := by dsimp [R_in]; positivity
    have hRin_lt : R_in < R_out := by dsimp [R_in, R_out]; nlinarith
    dsimp only [v, η]; rw [ballCutoff_eq_one hRin_nn hRin_lt hz]; ring
  have hgv_eq : ∀ z ∈ euclBall x₀ R_in, gradVec v z = gradVec u z := fun z hz ↦ by
    have hev : v =ᶠ[𝓝 z] u := by
      filter_upwards [(isOpen_euclBall x₀ R_in).mem_nhds hz] with w hw
      exact hv_eq_u w hw
    ext i; dsimp only [gradVec, partialDeriv]; rw [hev.fderiv_eq]
  have hv_sol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ euclBall x₀ R_in → (∀ z, 0 ≤ φ z) →
      ∫ z, dotProduct (A z *ᵥ gradVec v z) (gradVec φ z) = 0 := fun φ h1 h2 hsub h3 ↦ by
    have hpt : (fun z ↦ dotProduct (A z *ᵥ gradVec v z) (gradVec φ z)) =
        fun z ↦ dotProduct (A z *ᵥ gradVec u z) (gradVec φ z) := funext fun z ↦ by
      by_cases hz : z ∈ euclBall x₀ R_in
      · rw [hgv_eq z hz]
      · have hf0 : fderiv ℝ φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hz (hsub (tsupport_fderiv_subset ℝ hm))
        have hg0 : gradVec φ z = 0 := by ext i; dsimp only [gradVec, partialDeriv]; rw [hf0]; simp
        simp [hg0]
    rw [hpt]
    have hRin_nn : 0 ≤ R_in := by dsimp [R_in]; positivity
    have hRin_le : R_in ≤ R_big := by dsimp [R_in, R_big]; nlinarith
    exact hsol φ h1 h2 (hsub.trans fun z hz ↦ lt_of_lt_of_le hz
      (pow_le_pow_left₀ hRin_nn hRin_le 2)) h3
  -- Affine-rescale `v` so `B_R(x₀)` maps to `B_{1/2}(1/2)` inside `unitCube (n + 3)`!
  let shift : Fin (n + 3) → ℝ := fun i ↦ x₀ i - R
  let s : ℝ := 2 * R
  have hs_pos : 0 < s := by positivity
  let T : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun y ↦ shift + s • y
  let Tinv : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun x ↦ s⁻¹ • (x - shift)
  have hTT : ∀ x, T (Tinv x) = x := fun x ↦ by
    ext i; dsimp [T, Tinv]; field_simp [hs_pos.ne']; ring
  have hTiT : ∀ y, Tinv (T y) = y := fun y ↦ by
    ext i; dsimp [T, Tinv]; field_simp [hs_pos.ne']; ring
  have hT_c1 : ContDiff ℝ 1 T := contDiff_const.add (contDiff_id.const_smul s)
  have hTi_c1 : ContDiff ℝ 1 Tinv := (contDiff_id.sub contDiff_const).const_smul s⁻¹
  let A' : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := fun y ↦ A (T y)
  let v' : (Fin (n + 3) → ℝ) → ℝ := fun y ↦ v (T y)
  have hA'_meas : ∀ i j, Measurable (fun y ↦ A' y i j) := fun i j ↦
    (hA_meas i j).comp hT_c1.continuous.measurable
  have hv'_c1 : ContDiff ℝ 1 v' := hv_c1.comp hT_c1
  have hv'_pos : ∀ y, 0 < v' y := fun y ↦ hv_pos (T y)
  let y₀ : Fin (n + 3) → ℝ := fun _ ↦ 1 / 2
  let Ω' : Set (Fin (n + 3) → ℝ) := euclBall y₀ ((11 / 4 : ℝ) * Real.sqrt d)
  have hT_maps_Ω : ∀ y ∈ Ω', T y ∈ euclBall x₀ R_in := fun y hy ↦ by
    have heq : euclNormSq (T y - x₀) = s ^ 2 * euclNormSq (y - y₀) := by
      unfold euclNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : (T y - x₀) i = s * (y - y₀) i := by dsimp [T, shift, s, y₀]; ring
      rw [this, mul_pow]
    change euclNormSq (T y - x₀) < R_in ^ 2
    rw [heq]
    have hy' : euclNormSq (y - y₀) < ((11 / 4 : ℝ) * Real.sqrt d) ^ 2 := hy
    have hmul := mul_lt_mul_of_pos_left hy' (by positivity : 0 < s ^ 2)
    refine hmul.trans_eq ?_
    dsimp [s, R_in]; ring
  have hv'_sol : ∀ ψ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω' → (∀ y, 0 ≤ ψ y) →
      ∫ y, dotProduct (A' y *ᵥ gradVec v' y) (gradVec ψ y) = 0 := fun ψ hψ hψ_cs hψ_sub hψ_nn ↦ by
    let φ : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ ψ (Tinv x)
    have hφ_c1 : ContDiff ℝ 1 φ := hψ.comp hTi_c1
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (hψ_cs.isCompact.image hT_c1.continuous)
        fun x hx ↦ ⟨Tinv x, subset_tsupport ψ (by simpa [φ] using hx), hTT x⟩
    have hφ_sub : tsupport φ ⊆ euclBall x₀ R_in := by
      have hsupp : Function.support φ ⊆ T '' tsupport ψ := fun x hx ↦
        ⟨Tinv x, subset_tsupport ψ (by simpa [φ] using hx), hTT x⟩
      have hcl : IsClosed (T '' tsupport ψ) := (hψ_cs.isCompact.image hT_c1.continuous).isClosed
      exact (closure_minimal hsupp hcl).trans
        (by rintro _ ⟨y, hy, rfl⟩; exact hT_maps_Ω y (hψ_sub hy))
    have hgu : ∀ y, gradVec v' y = s • gradVec v (T y) := fun y ↦ by
      ext i; exact partialDeriv_comp_affine shift hv_c1 i y
    have hgψ : ∀ y, gradVec ψ y = s • gradVec φ (T y) := fun y ↦ by
      have heq : ψ = fun z ↦ φ (T z) := funext fun z ↦ by dsimp [φ]; rw [hTiT]
      ext i; rw [heq]; exact partialDeriv_comp_affine shift hφ_c1 i y
    have hrew : (fun y ↦ dotProduct (A' y *ᵥ gradVec v' y) (gradVec ψ y)) =
        fun y ↦ s ^ 2 * dotProduct (A (T y) *ᵥ gradVec v (T y)) (gradVec φ (T y)) :=
      funext fun y ↦ by
        rw [hgu y, hgψ y]; dsimp [A']
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hrew, integral_const_mul]
    let g : (Fin (n + 3) → ℝ) → ℝ := fun z ↦ dotProduct (A z *ᵥ gradVec v z) (gradVec φ z)
    have hsc : ∫ y, g (T y) = |(s ^ (n + 3))⁻¹| • ∫ z, g z := by
      have := Measure.integral_comp_smul (μ := volume) (fun z ↦ g (shift + z)) s
      dsimp only [T]
      rw [this, Module.finrank_pi, Fintype.card_fin,
        integral_add_left_eq_self g (μ := volume) shift]
    change s ^ 2 * ∫ y, g (T y) = 0
    rw [hsc, hv_sol φ hφ_c1 hφ_cs hφ_sub (fun z ↦ hψ_nn (Tinv z)), smul_zero, mul_zero]
  -- Now replicate `moser_full_harnack_zero_hbmo` on `(A', v')` inside `Ω'`!
  let M₂ : ℝ := (18 / d) * (4 * Real.sqrt d) ^ (n + 3) * (Lam / lam) ^ 2
  let α : ℝ := (2 : ℝ) ^ (n + 4) * Real.sqrt M₂
  let p₀ : ℝ := Real.log 2 / (2 * α)
  let M_c : ℝ := 3 * (2 * Real.sqrt d) ^ (n + 3)
  let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
  let cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
  let C₂ : ℝ := cS ^ (d / 4) * (4 : ℝ) ^ (d * (d - 2) / 8)
  let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (d / p₀)⁻¹
  let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(d / p₀))
  let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (d / p₀)
  let C_inf : ℝ := cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
  let C_H : ℝ := C_sup * C_inf * ((2 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀)
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
  have hM_bmo_pos : 0 < Real.sqrt M₂ := Real.sqrt_pos.mpr hM₂_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hratio : 1 ≤ Lam / lam :=
    (one_le_div hlam).mpr (elliptic_lam_le_Lam (by omega) hLam.le hA_ell hA_bd)
  have hp₀_le2 : p₀ ≤ 2 := by
    have hs1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h4s : 1 ≤ 4 * Real.sqrt d := by linarith
    have h3 : (4 * Real.sqrt d) ^ 3 ≤ (4 * Real.sqrt d) ^ (n + 3) :=
      pow_le_pow_right₀ h4s (by omega)
    have hcb : (4 * Real.sqrt d) ^ 3 = 64 * d * Real.sqrt d := by
      rw [mul_pow, show (4 : ℝ) ^ 3 = 64 by norm_num,
        show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring,
        Real.sq_sqrt hd_pos.le]; ring
    rw [hcb] at h3
    have h1 : (18 / d) * (64 * d * Real.sqrt d) = 1152 * Real.sqrt d := by
      field_simp [hd_pos.ne']; ring
    have hM₂_ge : 1 ≤ M₂ := by
      dsimp [M₂]; nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 18 / d),
        show 1 ≤ (Lam / lam) ^ 2 by nlinarith]
    have hsqM : 1 ≤ Real.sqrt M₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₂_ge
    have hα_ge : 1 ≤ α := by
      dsimp [α]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := one_le_pow₀ (by norm_num); nlinarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [p₀]; rw [div_le_iff₀ (by positivity)]; linarith
  -- 1. Dyadic `L¹` BMO bound for `log v'` on every dyadic cube inside `unitCube (n + 3)`.
  have hlog_c1 : ContDiff ℝ 1 (fun y ↦ Real.log (v' y)) := contDiff_pos_log hv'_c1 hv'_pos
  have hBMO : ∀ (k : ℕ) (idx : Fin (n + 3) → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ y in dyadicCube k idx,
          |Real.log (v' y) - cubeAvg (dyadicCube k idx) (fun z ↦ Real.log (v' z))|
        ≤ Real.sqrt M₂ := fun k idx ↦ by
    let L : ℝ := 1 / (2 : ℝ) ^ k
    have hL_pos : 0 < L := by positivity
    have hL_le1 : L ≤ 1 := by
      dsimp [L]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    let cQ : Fin (n + 3) → ℝ := fun i ↦ ((idx i).1 : ℝ) / (2 : ℝ) ^ k + L / 2
    let a : Fin (n + 3) → ℝ := fun i ↦ cQ i - L / 2
    let b : Fin (n + 3) → ℝ := fun i ↦ cQ i + L / 2
    let Q := pwBox a b
    have hab : ∀ i, a i < b i := fun i ↦ by dsimp [a, b]; linarith
    have hba : ∀ i, b i - a i = L := fun i ↦ by dsimp [a, b]; ring
    have hprod_eq : ∏ i : Fin (n + 3), (b i - a i) = L ^ (n + 3) := by
      simp_rw [hba]; simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpw := poincare_wirtinger_box_l2 (d := n + 3) (a := a) (b := b) (M := L)
      hab (fun i ↦ (hba i).le) hL_pos.le hlog_c1.continuous.continuousOn
      (fun i ↦ (continuous_partialDeriv hlog_c1 i).continuousOn)
      (fun i z _ ↦ by
        have hf := (hlog_c1.differentiable (by decide) z).hasFDerivAt
        have hupd : HasDerivAt (fun t : ℝ ↦ Function.update z i t) (Pi.single i 1) (z i) := by
          refine hasDerivAt_pi.mpr fun j ↦ ?_
          by_cases hj : j = i
          · subst hj; simpa [Function.update_self] using hasDerivAt_id' (z j)
          · have heq : (fun t : ℝ ↦ Function.update z i t j) = fun _ ↦ z j :=
              funext fun t ↦ Function.update_of_ne hj t z
            rw [heq]; simpa [Pi.single_eq_of_ne hj] using hasDerivAt_const (z i) (z j)
        have hf_upd : HasFDerivAt (fun w ↦ Real.log (v' w))
            (fderiv ℝ (fun w ↦ Real.log (v' w)) z) (Function.update z i (z i)) := by
          simpa only [Function.update_eq_self] using hf
        exact (hf_upd.comp_hasDerivAt (z i) hupd).hasDerivWithinAt)
    dsimp only at hpw; rw [hprod_eq] at hpw
    let R₁ : ℝ := Real.sqrt d * L
    have hR₁_pos : 0 < R₁ := by positivity
    let ζ := ballCutoff cQ R₁ (2 * R₁)
    have hζ_sub : tsupport ζ ⊆ Ω' := by
      refine (tsupport_ballCutoff_subset_euclBall hR₁_pos.le (by linarith)
        (by linarith : 2 * R₁ < (9 / 4 : ℝ) * Real.sqrt d * L)).trans fun z hz ↦ ?_
      have hcQ_in : ∀ i : Fin (n + 3), |cQ i - 1 / 2| ≤ 1 / 2 := fun i ↦ by
        have h0 : 0 ≤ ((idx i).1 : ℝ) := Nat.cast_nonneg _
        have h1 : ((idx i).1 : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (idx i).2
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have ha0 : 0 ≤ cQ i - L / 2 := by
          dsimp [cQ, L]; linarith [div_nonneg h0 h2p.le]
        have hb1 : cQ i + L / 2 ≤ 1 := by
          dsimp [cQ, L]; rw [show ((idx i).1 : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k / 2 +
            1 / (2 : ℝ) ^ k / 2 = (((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ k by ring]
          exact (div_le_one h2p).mpr h1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist_cQ : Real.sqrt (euclNormSq (cQ - y₀)) ≤ Real.sqrt d / 2 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [div_pow, Real.sq_sqrt hd_pos.le]
        have hsum_cQ : euclNormSq (cQ - y₀) ≤ ∑ _i : Fin (n + 3), (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hc := hcQ_in i
            have habs : (cQ i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              nlinarith [sq_abs (cQ i - 1 / 2), abs_nonneg (cQ i - 1 / 2)]
            exact habs
        have hsum_eq : (∑ _i : Fin (n + 3), (1 / 2 : ℝ) ^ 2) = d / 4 := by
          simp [d, nsmul_eq_mul]; ring
        linarith
      have hz_d : Real.sqrt (euclNormSq (z - cQ)) < (9 / 4 : ℝ) * Real.sqrt d * L :=
        (Real.sqrt_lt' (by positivity)).mpr hz
      have hsq : euclNormSq (z - y₀) ≤
          (Real.sqrt (euclNormSq (z - cQ)) + Real.sqrt (euclNormSq (cQ - y₀))) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z - cQ) (cQ - y₀)
        have hdot_le : ∑ i, (z i - cQ i) * (cQ i - y₀ i) ≤
            Real.sqrt (euclNormSq (z - cQ)) * Real.sqrt (euclNormSq (cQ - y₀)) := by
          have h1 : (∑ i, (z i - cQ i) * (cQ i - y₀ i)) ^ 2 ≤
              (Real.sqrt (euclNormSq (z - cQ)) * Real.sqrt (euclNormSq (cQ - y₀))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
            exact hcs
          exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
            (by rwa [sq_abs]))
        have hexp : euclNormSq (z - y₀) =
            euclNormSq (z - cQ) + euclNormSq (cQ - y₀) +
              2 * ∑ i, (z i - cQ i) * (cQ i - y₀ i) := by
          unfold euclNormSq; simp_rw [Pi.sub_apply]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [add_sq, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
        linarith
      have h3 : Real.sqrt (euclNormSq (z - y₀)) < (11 / 4 : ℝ) * Real.sqrt d := by
        calc Real.sqrt (euclNormSq (z - y₀))
            ≤ Real.sqrt (euclNormSq (z - cQ)) + Real.sqrt (euclNormSq (cQ - y₀)) :=
              Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
          _ < (9 / 4 : ℝ) * Real.sqrt d * L + Real.sqrt d / 2 := by linarith
          _ ≤ (11 / 4 : ℝ) * Real.sqrt d := by nlinarith
      change euclNormSq (z - y₀) < ((11 / 4 : ℝ) * Real.sqrt d) ^ 2
      have := pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
    have hlog_cac := log_caccioppoli_local hlam hLam.le hA'_meas
      (fun y ξ ↦ hA_ell (T y) ξ) (fun y ξ ↦ hA_bd (T y) ξ)
      hv'_c1 hv'_pos (ballCutoff_contDiff cQ R₁ (2 * R₁))
      (ballCutoff_hasCompactSupport hR₁_pos.le (by linarith)) hζ_sub
      (fun ψ h1 h2 hsub h3 ↦ (hv'_sol ψ h1 h2 hsub h3).ge)
    have hQ_sub : Q ⊆ euclBall cQ R₁ := fun z hz ↦ by
      have hc : ∀ i : Fin (n + 3), (z i - cQ i) ^ 2 ≤ (L / 2) ^ 2 := fun i ↦ by
        have hi : a i < z i ∧ z i ≤ b i := hz i trivial
        have : |z i - cQ i| ≤ L / 2 := abs_le.mpr
          ⟨by dsimp [a] at hi; linarith [hi.1], by dsimp [b] at hi; linarith [hi.2]⟩
        nlinarith [sq_abs (z i - cQ i), abs_nonneg (z i - cQ i)]
      change euclNormSq (z - cQ) < R₁ ^ 2
      have hsum : euclNormSq (z - cQ) ≤ d * (L / 2) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hc i).trans_eq (by simp [d, nsmul_eq_mul])
      have hR1_sq : R₁ ^ 2 = d * L ^ 2 := by dsimp [R₁]; rw [mul_pow, Real.sq_sqrt hd_pos.le]
      nlinarith
    have hgrad_Q : ∫⁻ z in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (v' y)) z)) ≤
        ENNReal.ofReal (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3)) := by
      have hL_le : ∫⁻ z in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (v' y)) z)) ≤
          ∫⁻ z, ENNReal.ofReal (ζ z ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (v' y)) z)) := by
        calc ∫⁻ z in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (v' y)) z))
            = ∫⁻ z in Q, ENNReal.ofReal (ζ z ^ 2 *
                euclNormSq (gradVec (fun y ↦ Real.log (v' y)) z)) :=
              setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun z hz ↦ by
                dsimp only [ζ]; rw [ballCutoff_eq_one hR₁_pos.le (by linarith) (hQ_sub hz)]; simp
          _ ≤ _ := setLIntegral_le_lintegral _ _
      have hvol_cb : volume (Metric.closedBall cQ (2 * R₁)) =
          ENNReal.ofReal ((4 * R₁) ^ (n + 3)) := by
        have hcb_eq : Metric.closedBall cQ (2 * R₁) =
            Set.univ.pi fun i : Fin (n + 3) ↦ Icc (cQ i - 2 * R₁) (cQ i + 2 * R₁) := by
          ext z; simp only [Metric.mem_closedBall, dist_pi_le_iff (by positivity : 0 ≤ 2 * R₁),
            Real.dist_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
          refine forall_congr' fun i ↦ ?_
          constructor
          · intro h; exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
          · intro h; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [hcb_eq, show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          Measure.pi_pi]
        simp_rw [Real.volume_Icc, show ∀ i : Fin (n + 3), cQ i + 2 * R₁ - (cQ i - 2 * R₁) =
          4 * R₁ from fun _ ↦ by ring]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]
      have hR_le : ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec ζ z)) ≤
          ENNReal.ofReal ((3 / R₁) ^ 2) * ENNReal.ofReal ((4 * R₁) ^ (n + 3)) := by
        have hsub_cb : euclBall cQ (2 * R₁) ⊆ Metric.closedBall cQ (2 * R₁) := fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]; intro i
          have hsq : (z i - cQ i) ^ 2 ≤ (2 * R₁) ^ 2 :=
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j - cQ j))
              (Finset.mem_univ i)).trans hz.le
          rw [Real.dist_eq]; nlinarith [sq_abs (z i - cQ i), abs_nonneg (z i - cQ i)]
        calc ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec ζ z))
            = ∫⁻ z in euclBall cQ (2 * R₁), ENNReal.ofReal (euclNormSq (gradVec ζ z)) := by
              rw [← lintegral_indicator (isOpen_euclBall cQ (2 * R₁)).measurableSet]
              refine lintegral_congr fun z ↦ ?_
              by_cases hz : z ∈ euclBall cQ (2 * R₁)
              · simp [hz]
              · simp only [indicator_of_notMem hz]; dsimp only [ζ]
                rw [ballCutoff_grad_eq_zero hR₁_pos.le (by linarith) hz, ENNReal.ofReal_zero]
          _ ≤ ∫⁻ _z in euclBall cQ (2 * R₁), ENNReal.ofReal ((3 / R₁) ^ 2) :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (by
                have := ballCutoff_grad_sq_le (x₀ := cQ) hR₁_pos.le (by linarith : R₁ < 2 * R₁) z
                simpa only [show 2 * R₁ - R₁ = R₁ by ring] using this)
          _ = ENNReal.ofReal ((3 / R₁) ^ 2) * volume (euclBall cQ (2 * R₁)) :=
              setLIntegral_const _ _
          _ ≤ ENNReal.ofReal ((3 / R₁) ^ 2) * volume (Metric.closedBall cQ (2 * R₁)) := by gcongr
          _ = _ := by rw [hvol_cb]
      calc ∫⁻ z in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (v' y)) z))
          ≤ ENNReal.ofReal (4 * (Lam / lam) ^ 2) *
              ∫⁻ z, ENNReal.ofReal (euclNormSq (gradVec ζ z)) := hL_le.trans hlog_cac
        _ ≤ ENNReal.ofReal (4 * (Lam / lam) ^ 2) *
              (ENNReal.ofReal ((3 / R₁) ^ 2) * ENNReal.ofReal ((4 * R₁) ^ (n + 3))) := by gcongr
        _ = ENNReal.ofReal (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    have hgrad_int_Q : IntegrableOn
        (fun z ↦ ∑ i : Fin (n + 3), partialDeriv (fun y ↦ Real.log (v' y)) i z ^ 2) Q volume :=
      ((continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv hlog_c1 i).pow 2).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hgrad_real : ∫ z in Q, ∑ i : Fin (n + 3), partialDeriv (fun y ↦ Real.log (v' y)) i z ^ 2 ≤
        4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hgrad_int_Q
          (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hgrad_Q
    have hL2 : (L ^ (n + 3))⁻¹ * ∫ z in Q, (Real.log (v' z) -
          (L ^ (n + 3))⁻¹ * ∫ w in Q, Real.log (v' w)) ^ 2 ≤ M₂ := by
      have hscale : (L ^ (n + 3))⁻¹ * ((L ^ 2 / 2) *
          (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3))) = M₂ := by
        have hR1_sq : R₁ ^ 2 = d * L ^ 2 := by dsimp [R₁]; rw [mul_pow, Real.sq_sqrt hd_pos.le]
        have h4R1 : (4 * R₁) ^ (n + 3) = (4 * Real.sqrt d) ^ (n + 3) * L ^ (n + 3) := by
          rw [← mul_pow]; congr 1; dsimp [R₁]; ring
        rw [div_pow (3 : ℝ) R₁, hR1_sq, h4R1]; dsimp [M₂]
        field_simp [hL_pos.ne', hd_pos.ne']; ring
      have hLn : 0 ≤ (L ^ (n + 3))⁻¹ := inv_nonneg.mpr (pow_nonneg hL_pos.le (n + 3))
      have hL2n : 0 ≤ L ^ 2 / 2 := div_nonneg (sq_nonneg L) (by norm_num)
      calc (L ^ (n + 3))⁻¹ * ∫ z in Q, (Real.log (v' z) -
              (L ^ (n + 3))⁻¹ * ∫ w in Q, Real.log (v' w)) ^ 2
          ≤ (L ^ (n + 3))⁻¹ * ((L ^ 2 / 2) *
              ∫ z in Q, ∑ i : Fin (n + 3), partialDeriv (fun y ↦ Real.log (v' y)) i z ^ 2) :=
            mul_le_mul_of_nonneg_left hpw hLn
        _ ≤ (L ^ (n + 3))⁻¹ * ((L ^ 2 / 2) *
              (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_real hL2n) hLn
        _ = M₂ := hscale
    -- `dyadicCube k idx =ᵐ Q`, then Cauchy–Schwarz `avg |f| ≤ √(avg f²) ≤ √M₂`!
    have hQ_ae : dyadicCube k idx =ᵐ[volume] Q := by
      have ha_eq : ∀ i, a i = ((idx i).1 : ℝ) / (2 : ℝ) ^ k := fun i ↦ by dsimp [a, cQ]; ring
      have hb_eq : ∀ i, b i = (((idx i).1 : ℝ) + 1) / (2 : ℝ) ^ k := fun i ↦ by
        dsimp [b, cQ, L]; rw [add_div]; ring
      have hlen : ∀ i : Fin (n + 3), b i - a i = 1 / (2 : ℝ) ^ k := fun i ↦ by
        rw [ha_eq, hb_eq, add_div]; ring
      have hvd : volume (dyadicCube k idx) = ENNReal.ofReal ((1 / (2 : ℝ) ^ k) ^ (n + 3)) := by
        rw [volume_dyadicCube]; congr 1; simp [one_div]
      have hvol_eq : volume (dyadicCube k idx) = volume Q := by
        rw [hvd, show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          show Q = Set.univ.pi fun i ↦ Ioc (a i) (b i) from rfl, Measure.pi_pi]
        simp_rw [Real.volume_Ioc, hlen]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity)]
      let boxCC : Set (Fin (n + 3) → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (b i)
      have h1 : dyadicCube k idx ⊆ boxCC := by
        intro z hz i _
        have hi := hz i (Set.mem_univ i)
        simp only [Set.Ico] at hi
        exact ⟨by rw [ha_eq]; exact hi.1, by rw [hb_eq]; exact hi.2.le⟩
      have h2 : Q ⊆ boxCC := Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self
      have hvol_cc : volume boxCC = volume (dyadicCube k idx) := by
        rw [hvd, show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          Measure.pi_pi]
        simp_rw [Real.volume_Icc, hlen]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity)]
      have hae1 : boxCC =ᵐ[volume] dyadicCube k idx := ae_eq_set.mpr
        ⟨by have := measure_sdiff h1 (measurableSet_dyadicCube k idx).nullMeasurableSet
              (volume_dyadicCube_lt_top k idx).ne
            rw [hvol_cc, tsub_self] at this; exact this,
         by rw [sdiff_eq_empty.mpr h1, measure_empty]⟩
      have hae2 : boxCC =ᵐ[volume] Q := ae_eq_set.mpr
        ⟨by have := measure_sdiff h2
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet
              (hvol_eq ▸ (volume_dyadicCube_lt_top k idx).ne)
            rw [hvol_cc, hvol_eq, tsub_self] at this; exact this,
         by rw [sdiff_eq_empty.mpr h2, measure_empty]⟩
      exact hae1.symm.trans hae2
    have hvol_L : (volume (dyadicCube k idx)).toReal = L ^ (n + 3) := by
      rw [volume_dyadicCube_toReal]; dsimp [L]; rw [one_div]
    have havg_eq : cubeAvg (dyadicCube k idx) (fun z ↦ Real.log (v' z)) =
        (L ^ (n + 3))⁻¹ * ∫ z in Q, Real.log (v' z) := by
      unfold cubeAvg; rw [hvol_L, setIntegral_congr_set hQ_ae]
    let f : (Fin (n + 3) → ℝ) → ℝ :=
      fun z ↦ Real.log (v' z) - (L ^ (n + 3))⁻¹ * ∫ w in Q, Real.log (v' w)
    have hf_i1 : IntegrableOn (fun z ↦ |f z|) Q volume :=
      (((hlog_c1.continuous.sub continuous_const).abs).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hf_i2 : IntegrableOn (fun z ↦ f z ^ 2) Q volume :=
      (((hlog_c1.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hcs : ((L ^ (n + 3))⁻¹ * ∫ z in Q, |f z|) ^ 2 ≤
        (L ^ (n + 3))⁻¹ * ∫ z in Q, f z ^ 2 := by
      set avg := (L ^ (n + 3))⁻¹ * ∫ z in Q, |f z|
      have hvol_pw : (volume Q).toReal = L ^ (n + 3) := by rw [← measure_congr hQ_ae, hvol_L]
      have hnn : 0 ≤ ∫ z in Q, (|f z| - avg) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ z in Q, (|f z| - avg) ^ 2 = (∫ z in Q, f z ^ 2) - L ^ (n + 3) * avg ^ 2 := by
        have hI12 : IntegrableOn (fun z ↦ f z ^ 2 - 2 * avg * |f z|) Q volume :=
          hf_i2.sub (hf_i1.const_mul _)
        have hI3 : IntegrableOn (fun _z : Fin (n + 3) → ℝ ↦ avg ^ 2) Q volume :=
          integrableOn_const (hs := by
            rw [← measure_congr hQ_ae]; exact (volume_dyadicCube_lt_top k idx).ne)
        have hrew : (fun z ↦ (|f z| - avg) ^ 2) = fun z ↦ (f z ^ 2 - 2 * avg * |f z|) + avg ^ 2 :=
          funext fun z ↦ by have := sq_abs (f z); nlinarith
        rw [hrew, integral_add hI12 hI3, integral_sub hf_i2 (hf_i1.const_mul _),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hvol_pw]
        dsimp [avg]; field_simp [pow_ne_zero (n + 3) hL_pos.ne']; ring
      have h1 : L ^ (n + 3) * avg ^ 2 ≤ ∫ z in Q, f z ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hL_pos.le (n + 3)))
      field_simp [pow_ne_zero (n + 3) hL_pos.ne'] at this ⊢; linarith
    have hsq_le : ((volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ z in dyadicCube k idx, |Real.log (v' z) -
          cubeAvg (dyadicCube k idx) (fun w ↦ Real.log (v' w))|) ^ 2 ≤ M₂ := by
      rw [havg_eq, hvol_L, setIntegral_congr_set hQ_ae]; exact hcs.trans hL2
    exact (Real.le_sqrt (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ abs_nonneg _)) hM₂_pos.le).mpr hsq_le
  -- 2. John–Nirenberg exponential BMO on `unitCube (n + 3)` restricted to `euclBall y₀ (1/2)`.
  have hg_int : IntegrableOn (fun y ↦ Real.log (v' y)) (unitCube (n + 3)) volume :=
    (hlog_c1.continuous.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  have hjn := john_nirenberg_exp_integrable hM_bmo_pos hg_int hBMO hp₀_pos (by
    dsimp [p₀, α]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hjn_3 : ∫⁻ z in unitCube (n + 3),
        ENNReal.ofReal (Real.exp (p₀ * |Real.log (v' z) -
          cubeAvg (unitCube (n + 3)) (fun w ↦ Real.log (v' w))|)) ≤ ENNReal.ofReal 3 := by
    refine hjn.trans_eq ?_; congr 1
    have hpα : p₀ * α = Real.log 2 / 2 := by dsimp [p₀]; field_simp [hα_pos.ne']
    rw [hpα]; field_simp [hlog2.ne']; ring
  let c₀ : ℝ := cubeAvg (unitCube (n + 3)) (fun w ↦ Real.log (v' w))
  have hB_sub_U : euclBall y₀ (1 / 2) ⊆ unitCube (n + 3) := fun z hz i _ ↦ by
    have hsq : (z i - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j - 1 / 2))
        (Finset.mem_univ i)) hz
    have habs : |z i - 1 / 2| < 1 / 2 := by
      nlinarith [sq_abs (z i - 1 / 2), abs_nonneg (z i - 1 / 2)]
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hvol_B_ge : ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3)) ≤
      volume (euclBall y₀ (1 / 2)) := by
    let δ : ℝ := (4 * Real.sqrt d)⁻¹
    let boxIn : Set (Fin (n + 3) → ℝ) :=
      Set.univ.pi fun _ : Fin (n + 3) ↦ Icc (1 / 2 - δ) (1 / 2 + δ)
    have hsub_in : boxIn ⊆ euclBall y₀ (1 / 2) := fun z hz ↦ by
      have hc : ∀ i : Fin (n + 3), (z i - 1 / 2) ^ 2 ≤ δ ^ 2 := fun i ↦ by
        have hi := hz i (Set.mem_univ i)
        have : |z i - 1 / 2| ≤ δ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
        nlinarith [sq_abs (z i - 1 / 2), abs_nonneg (z i - 1 / 2)]
      change euclNormSq (z - y₀) < (1 / 2 : ℝ) ^ 2
      calc euclNormSq (z - y₀) ≤ ∑ _i : Fin (n + 3), δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hc i
        _ = d * δ ^ 2 := by simp [d, nsmul_eq_mul]
        _ = (1 / 4 : ℝ) ^ 2 := by
            dsimp [δ]; rw [inv_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
        _ < (1 / 2 : ℝ) ^ 2 := by norm_num
    calc ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3))
        = volume boxIn := by
          rw [show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
            Measure.pi_pi]
          simp_rw [Real.volume_Icc, show (1 / 2 : ℝ) + δ - (1 / 2 - δ) = (2 * Real.sqrt d)⁻¹ by
            dsimp [δ]; field_simp [hsd_pos.ne']; ring]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (by positivity)]
      _ ≤ volume (euclBall y₀ (1 / 2)) := measure_mono hsub_in
  have hbmo_B : ∫⁻ z in euclBall y₀ (1 / 2),
        ENNReal.ofReal (Real.exp (p₀ * |Real.log (v' z) - c₀|)) ≤
      ENNReal.ofReal M_c * volume (euclBall y₀ (1 / 2)) := by
    have hprod_eq : ENNReal.ofReal M_c * ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3)) =
        ENNReal.ofReal 3 := by
      rw [← ENNReal.ofReal_mul (by dsimp [M_c]; positivity)]
      congr 1; dsimp [M_c]; rw [inv_pow]
      field_simp [pow_ne_zero (n + 3) (by positivity : 2 * Real.sqrt d ≠ 0)]
    calc ∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (Real.exp (p₀ * |Real.log (v' z) - c₀|))
        ≤ ∫⁻ z in unitCube (n + 3), ENNReal.ofReal (Real.exp (p₀ * |Real.log (v' z) - c₀|)) :=
          lintegral_mono_set (μ := volume) hB_sub_U
      _ ≤ ENNReal.ofReal 3 := hjn_3
      _ = ENNReal.ofReal M_c * ENNReal.ofReal ((2 * Real.sqrt d)⁻¹ ^ (n + 3)) := hprod_eq.symm
      _ ≤ ENNReal.ofReal M_c * volume (euclBall y₀ (1 / 2)) := by gcongr
  -- 3. Local `p₀`-supremum (via `giaquinta_iteration_lemma`) + local `p₀`-infimum on `B_{1/2}(y₀)`!
  have hB_in_Ω : ∀ z ∈ euclBall y₀ (1 / 2), ∀ ρ, 0 ≤ ρ → ρ < 1 / 2 →
      {w | euclNormSq (w - z) ≤ ρ ^ 2} ⊆ Ω' := fun z hz ρ hρ0 hρ w hw ↦ by
    have h1 : Real.sqrt (euclNormSq (w - z)) ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ0, hw⟩
    have h2 : Real.sqrt (euclNormSq (z - y₀)) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr hz
    have hsq : euclNormSq (w - y₀) ≤
        (Real.sqrt (euclNormSq (w - z)) + Real.sqrt (euclNormSq (z - y₀))) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w - z) (z - y₀)
      have hdot_le : ∑ i, (w i - z i) * (z i - y₀ i) ≤
          Real.sqrt (euclNormSq (w - z)) * Real.sqrt (euclNormSq (z - y₀)) := by
        have h1' : (∑ i, (w i - z i) * (z i - y₀ i)) ^ 2 ≤
            (Real.sqrt (euclNormSq (w - z)) * Real.sqrt (euclNormSq (z - y₀))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
          exact hcs
        exact (le_abs_self _).trans
          ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))
      have hexp : euclNormSq (w - y₀) =
          euclNormSq (w - z) + euclNormSq (z - y₀) + 2 * ∑ i, (w i - z i) * (z i - y₀ i) := by
        unfold euclNormSq; simp_rw [Pi.sub_apply]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [add_sq, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]; linarith
    have hs1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (euclNormSq (w - y₀)) < (11 / 4 : ℝ) * Real.sqrt d := by
      calc Real.sqrt (euclNormSq (w - y₀))
          ≤ Real.sqrt (euclNormSq (w - z)) + Real.sqrt (euclNormSq (z - y₀)) :=
            Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        _ < ρ + 1 / 2 := add_lt_add_of_le_of_lt h1 h2
        _ < 1 := by linarith
        _ ≤ (11 / 4 : ℝ) * Real.sqrt d := by linarith
    change euclNormSq (w - y₀) < ((11 / 4 : ℝ) * Real.sqrt d) ^ 2
    have := pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
  have hI0_ne_top : ∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀ ≠ ⊤ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ (1 / 2)).exists_bound_of_continuousOn
      hv'_c1.continuous.continuousOn
    have hsub_cb : euclBall y₀ (1 / 2) ⊆ Metric.closedBall y₀ (1 / 2) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]; intro i
      have hsq : (z i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j - 1 / 2)) (Finset.mem_univ i)).trans hz.le
      rw [Real.dist_eq]; nlinarith [sq_abs (z i - 1 / 2), abs_nonneg (z i - 1 / 2)]
    have hvol_lt : volume (Metric.closedBall y₀ (1 / 2)) < ⊤ :=
      (isCompact_closedBall y₀ (1 / 2)).measure_lt_top
    refine (lt_of_le_of_lt (b := ENNReal.ofReal M ^ p₀ * volume (Metric.closedBall y₀ (1 / 2))) ?_
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp₀_pos.le ENNReal.ofReal_ne_top) hvol_lt)).ne
    calc ∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀
        ≤ ∫⁻ z in Metric.closedBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀ :=
          lintegral_mono_set (μ := volume) hsub_cb
      _ ≤ ∫⁻ _z in Metric.closedBall y₀ (1 / 2), ENNReal.ofReal M ^ p₀ :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall).mono fun z hz ↦
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
              ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz))) hp₀_pos.le)
      _ = ENNReal.ofReal M ^ p₀ * volume (Metric.closedBall y₀ (1 / 2)) := setLIntegral_const _ _
  set I₀ : ℝ := (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀).toReal
  have hI0_eq : ∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀ = ENNReal.ofReal I₀ :=
    (ENNReal.ofReal_toReal hI0_ne_top).symm
  have hC₂_pos : 0 < C₂ := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    dsimp [C₂, cS]; positivity
  let φ : ℝ → ℝ := fun t ↦ sSup (v' '' euclBall y₀ t)
  obtain ⟨M_v, hM_v⟩ := (isCompact_closedBall y₀ (1 / 2)).exists_bound_of_continuousOn
    hv'_c1.continuous.continuousOn
  have hbd_v : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ z ∈ euclBall y₀ t, v' z ≤ M_v :=
    fun t ht z hz ↦ (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hM_v z (by
        rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]; intro i
        have hsq : (z i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j - 1 / 2)) (Finset.mem_univ i)).trans
            (hz.le.trans (pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2))
        rw [Real.dist_eq]; nlinarith [sq_abs (z i - 1 / 2), abs_nonneg (z i - 1 / 2)]))
  have hbdd_ab : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), BddAbove (v' '' euclBall y₀ t) := fun t ht ↦
    ⟨M_v, by rintro _ ⟨z, hz, rfl⟩; exact hbd_v t ht z hz⟩
  have hφ_bd : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), 0 ≤ φ t ∧ φ t ≤ M_v := fun t ht ↦
    ⟨(hv'_pos y₀).le.trans (le_csSup (hbdd_ab t ht)
        ⟨y₀, center_mem_euclBall y₀ (by linarith [ht.1]), rfl⟩),
     csSup_le ⟨v' y₀, y₀, center_mem_euclBall y₀ (by linarith [ht.1]), rfl⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact hbd_v t ht z hz)⟩
  let A_g : ℝ := (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I₀ ^ p₀⁻¹
  have hA_g_nn : 0 ≤ A_g := by dsimp [A_g]; positivity
  have hstep_g : ∀ r t, (1 / 4 : ℝ) ≤ r → r < t → t ≤ 1 / 2 →
      φ r ≤ (1 / 2 : ℝ) * φ t + A_g * (t - r) ^ (-(d / p₀)) + 0 := fun r t hr0 hrt htR ↦ by
    let δ : ℝ := t - r
    have hδ_pos : 0 < δ := sub_pos.mpr hrt
    have hφt_nn : 0 ≤ φ t := (hφ_bd t ⟨by linarith, htR⟩).1
    have hpt_r : ∀ z ∈ euclBall y₀ r, v' z ≤ (1 / 2 : ℝ) * φ t + A_g * δ ^ (-(d / p₀)) :=
      fun z hz ↦ by
        have hball_sub := euclBall_subset_of_triangle (s := t) hδ_pos (by linarith : 0 < r)
          (by dsimp [δ]; linarith) hz
        have hδ_sub_Ω : ∀ ρ, 0 ≤ ρ → ρ < δ → {w | euclNormSq (w - z) ≤ ρ ^ 2} ⊆ Ω' :=
          fun ρ hρ0 hρ ↦ hB_in_Ω z (lt_of_lt_of_le hz (pow_le_pow_left₀ (by linarith : 0 ≤ r)
            (by linarith : r ≤ 1 / 2) 2)) ρ hρ0 (by dsimp [δ] at hρ; linarith)
        have hp2 := moser_sup_local_p2 z hlam hLam.le hδ_pos hδ_sub_Ω hA'_meas
          (fun w ξ ↦ hA_ell (T w) ξ) (fun w ξ ↦ hA_bd (T w) ξ) hv'_c1
          (fun w ↦ (hv'_pos w).le) (fun ψ h1 h2 hsub h3 ↦ (hv'_sol ψ h1 h2 hsub h3).le)
        have hL2_le : ∫⁻ w in euclBall z δ, ENNReal.ofReal (v' w) ^ (2 : ℝ) ≤
            ENNReal.ofReal (φ t ^ (2 - p₀) * I₀) := by
          have ht_sub : euclBall y₀ t ⊆ euclBall y₀ (1 / 2) := fun w hw ↦
            lt_of_lt_of_le hw (pow_le_pow_left₀ (by linarith) htR 2)
          calc ∫⁻ w in euclBall z δ, ENNReal.ofReal (v' w) ^ (2 : ℝ)
              ≤ ∫⁻ w in euclBall y₀ t, ENNReal.ofReal (v' w) ^ (2 : ℝ) :=
                lintegral_mono_set (μ := volume) hball_sub
            _ ≤ ∫⁻ w in euclBall y₀ t,
                  ENNReal.ofReal (φ t) ^ (2 - p₀) * ENNReal.ofReal (v' w) ^ p₀ :=
                lintegral_mono_ae ((ae_restrict_mem (isOpen_euclBall y₀ t).measurableSet).mono
                  fun w hw ↦ by
                    have hvw : v' w ≤ φ t :=
                      le_csSup (hbdd_ab t ⟨by linarith, htR⟩) ⟨w, hw, rfl⟩
                    have h2mp0 : 0 ≤ 2 - p₀ := by linarith
                    have hsp : ENNReal.ofReal (v' w) ^ (2 : ℝ) =
                        ENNReal.ofReal (v' w) ^ (2 - p₀) * ENNReal.ofReal (v' w) ^ p₀ := by
                      rw [← ENNReal.rpow_add_of_nonneg _ _ h2mp0 hp₀_pos.le]; congr 1; ring
                    rw [hsp]
                    exact mul_le_mul_of_nonneg_right
                      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hvw) h2mp0) zero_le)
            _ = ENNReal.ofReal (φ t) ^ (2 - p₀) *
                  ∫⁻ w in euclBall y₀ t, ENNReal.ofReal (v' w) ^ p₀ :=
                lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
                  ENNReal.ofReal_ne_top)
            _ ≤ ENNReal.ofReal (φ t) ^ (2 - p₀) * ENNReal.ofReal I₀ := by
                rw [← hI0_eq]
                exact mul_le_mul_of_nonneg_left (lintegral_mono_set (μ := volume) ht_sub) zero_le
            _ = ENNReal.ofReal (φ t ^ (2 - p₀) * I₀) := by
                rw [ENNReal.ofReal_rpow_of_nonneg hφt_nn (by linarith),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hφt_nn _)]
        have hvz_le : v' z ≤ C₂ * δ ^ (-d / 2) * (φ t ^ (2 - p₀) * I₀) ^ (2 : ℝ)⁻¹ := by
          have h1 : ENNReal.ofReal (v' z) ≤
              ENNReal.ofReal (C₂ * δ ^ (-d / 2)) *
                ENNReal.ofReal (φ t ^ (2 - p₀) * I₀) ^ (2 : ℝ)⁻¹ :=
            hp2.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hL2_le (by positivity))
              zero_le)
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)] at h1
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
        rcases eq_or_lt_of_le hp₀_le2 with hp2eq | hp₀_lt2
        · -- `p₀ = 2` can't happen since `p₀ ≤ 1/2`, handled trivially via `nlinarith`:
          have h2 : p₀ < 2 := by
            have hs1 : 1 ≤ Real.sqrt d := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
            have h4s : 1 ≤ 4 * Real.sqrt d := by linarith
            have h3 : (4 * Real.sqrt d) ^ 3 ≤ (4 * Real.sqrt d) ^ (n + 3) :=
              pow_le_pow_right₀ h4s (by omega)
            have hcb : (4 * Real.sqrt d) ^ 3 = 64 * d * Real.sqrt d := by
              rw [mul_pow, show (4 : ℝ) ^ 3 = 64 by norm_num,
                show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring,
                Real.sq_sqrt hd_pos.le]; ring
            rw [hcb] at h3
            have : (18 / d) * (64 * d * Real.sqrt d) = 1152 * Real.sqrt d := by
              field_simp [hd_pos.ne']; ring
            have hM₂_ge : 1 ≤ M₂ := by
              dsimp [M₂]; nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 18 / d),
                show 1 ≤ (Lam / lam) ^ 2 by nlinarith]
            have hsqM : 1 ≤ Real.sqrt M₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₂_ge
            have hα_ge : 1 ≤ α := by
              dsimp [α]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := one_le_pow₀ (by norm_num); nlinarith
            have hlog2_le : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [p₀]; rw [div_lt_iff₀ (by positivity)]; linarith
          linarith
        · let η : ℝ := (2 - p₀) / 2
          have hη0 : 0 < η := by dsimp [η]; linarith
          have hη1 : 0 < 1 - η := by dsimp [η]; linarith
          have h1η_eq : 1 - η = p₀ / 2 := by dsimp [η]; ring
          let X : ℝ := (1 / 2 : ℝ) * φ t
          let Y : ℝ := A_g * δ ^ (-(d / p₀))
          have hX_nn : 0 ≤ X := mul_nonneg (by norm_num) hφt_nn
          have hY_nn : 0 ≤ Y := mul_nonneg hA_g_nn (Real.rpow_nonneg hδ_pos.le _)
          have hamgm := Real.geom_mean_le_arith_mean2_weighted hη0.le hη1.le hX_nn hY_nn
            (add_sub_cancel η 1)
          have hlhs_eq : X ^ η * Y ^ (1 - η) =
              C₂ * δ ^ (-d / 2) * (φ t ^ (2 - p₀) * I₀) ^ (2 : ℝ)⁻¹ := by
            have hI0_nn : 0 ≤ I₀ := ENNReal.toReal_nonneg
            dsimp [X, Y, A_g]
            rw [Real.mul_rpow (by norm_num) hφt_nn,
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ_pos.le _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hI0_nn _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hC₂_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg hφt_nn _) hI0_nn,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hC₂_pos.le,
              ← Real.rpow_mul hI0_nn, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hφt_nn]
            have h2_c : (1 / 2 : ℝ) ^ η * (2 : ℝ) ^ ((2 - p₀) / p₀ * (1 - η)) = 1 := by
              rw [h1η_eq, show (2 - p₀) / p₀ * (p₀ / 2) = η by
                  dsimp [η]; field_simp [hp₀_pos.ne'],
                one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne']
            rw [show 2 / p₀ * (1 - η) = 1 by rw [h1η_eq]; field_simp [hp₀_pos.ne'],
              show p₀⁻¹ * (1 - η) = (2 : ℝ)⁻¹ by rw [h1η_eq]; field_simp [hp₀_pos.ne'],
              show -(d / p₀) * (1 - η) = -d / 2 by rw [h1η_eq]; field_simp [hp₀_pos.ne'],
              show (2 - p₀) * (2 : ℝ)⁻¹ = η by dsimp [η]; ring, Real.rpow_one]
            calc (1 / 2 : ℝ) ^ η * φ t ^ η *
                  ((2 : ℝ) ^ ((2 - p₀) / p₀ * (1 - η)) * C₂ * I₀ ^ (2 : ℝ)⁻¹ * δ ^ (-d / 2))
                = ((1 / 2 : ℝ) ^ η * (2 : ℝ) ^ ((2 - p₀) / p₀ * (1 - η))) *
                    (C₂ * δ ^ (-d / 2) * (φ t ^ η * I₀ ^ (2 : ℝ)⁻¹)) := by ring
              _ = C₂ * δ ^ (-d / 2) * (φ t ^ η * I₀ ^ (2 : ℝ)⁻¹) := by rw [h2_c, one_mul]
          have hlin : η * X + (1 - η) * Y ≤ X + Y := by
            have hX_nn : 0 ≤ X := by dsimp [X]; positivity
            have hY_nn : 0 ≤ Y := by dsimp [Y]; positivity
            nlinarith
          dsimp only [X, Y] at hamgm hlin
          linarith [hvz_le, hlhs_eq, hamgm, hlin]
    have hsup : φ r ≤ (1 / 2 : ℝ) * φ t + A_g * δ ^ (-(d / p₀)) :=
      csSup_le ⟨v' y₀, y₀, center_mem_euclBall y₀ (by linarith), rfl⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact hpt_r z hz)
    linarith
  have hgi := giaquinta_iteration_lemma (θ := 1 / 2) (γ := d / p₀) (A := A_g) (B := 0)
    (r₀ := 1 / 4) (R₀ := 1 / 2) (φ := φ)
    (by norm_num) (by norm_num) (by positivity) hA_g_nn le_rfl ⟨M_v, hφ_bd⟩ hstep_g
    (1 / 4) ⟨le_rfl, by norm_num⟩
  have hφ_quarter : φ (1 / 4) ≤ C_sup * (1 / 2 : ℝ) ^ (-d / p₀) * I₀ ^ p₀⁻¹ := by
    rw [add_zero, show (1 / 2 : ℝ) - 1 / 4 = (1 / 2) / 2 by norm_num,
      show ((1 / 2 : ℝ) / 2) ^ (-(d / p₀)) = (1 / 2 : ℝ) ^ (-(d / p₀)) * (2 : ℝ) ^ (d / p₀) by
        rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]] at hgi
    exact hgi.trans_eq (by dsimp [C_sup, A_g, C_g]; rw [show -(d / p₀) = -d / p₀ by ring]; ring)
  have hinf := moser_inf_local_ball_pt y₀ hlam hLam.le hp₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (hB_in_Ω y₀ (center_mem_euclBall y₀ (by norm_num))) hA'_meas
    (fun w ξ ↦ hA_ell (T w) ξ) (fun w ξ ↦ hA_bd (T w) ξ) hv'_c1 hv'_pos
    (fun ψ h1 h2 hsub h3 ↦ (hv'_sol ψ h1 h2 hsub h3).ge)
  -- 4. Combine `hφ_quarter` + `hinf` + `exp_bmo_crossover`!
  have hvol_pos : volume (euclBall y₀ (1 / 2)) ≠ 0 :=
    ((isOpen_euclBall y₀ (1 / 2)).measure_pos volume ⟨y₀, center_mem_euclBall y₀ (by norm_num)⟩).ne'
  have hvol_le1 : volume (euclBall y₀ (1 / 2)) ≤ 1 :=
    (measure_mono hB_sub_U).trans_eq (volume_unitCube (n + 3))
  have hvol_top : volume (euclBall y₀ (1 / 2)) ≠ ⊤ :=
    (lt_of_le_of_lt hvol_le1 ENNReal.one_lt_top).ne
  have hcross := exp_bmo_crossover hp₀_pos hvol_pos hvol_top hbmo_B
  have hexp_p : ∀ z, ENNReal.ofReal (Real.exp (p₀ * Real.log (v' z))) =
      ENNReal.ofReal (v' z) ^ p₀ := fun z ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (hv'_pos z).le hp₀_pos.le,
      mul_comm p₀, ← Real.rpow_def_of_pos (hv'_pos z)]
  have hexp_m : ∀ z, ENNReal.ofReal (Real.exp (-p₀ * Real.log (v' z))) =
      ENNReal.ofReal (v' z)⁻¹ ^ p₀ := fun z ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hv'_pos z).le) hp₀_pos.le,
      Real.inv_rpow (hv'_pos z).le, ← Real.rpow_neg (hv'_pos z).le,
      mul_comm (-p₀), ← Real.rpow_def_of_pos (hv'_pos z)]
  simp_rw [hexp_p, hexp_m] at hcross
  have hprod_Lp : (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀) ^ p₀⁻¹ *
      (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z)⁻¹ ^ p₀) ^ p₀⁻¹ ≤
      ENNReal.ofReal (M_c ^ (2 / p₀)) := by
    have hmul := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ volume (euclBall y₀ (1 / 2)) ^ (2 * p₀⁻¹) from zero_le)
    let Vp : ℝ≥0∞ := volume (euclBall y₀ (1 / 2)) ^ p₀⁻¹
    let Vi : ℝ≥0∞ := (volume (euclBall y₀ (1 / 2)))⁻¹ ^ p₀⁻¹
    let Ip : ℝ≥0∞ := (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀) ^ p₀⁻¹
    let Im : ℝ≥0∞ := (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z)⁻¹ ^ p₀) ^ p₀⁻¹
    have hc1 : Vp * Vi = 1 := by
      dsimp [Vp, Vi]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        ENNReal.mul_inv_cancel hvol_pos hvol_top, ENNReal.one_rpow]
    have hcan : volume (euclBall y₀ (1 / 2)) ^ (2 * p₀⁻¹) *
        (((volume (euclBall y₀ (1 / 2)))⁻¹ *
          ∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀) ^ p₀⁻¹ *
         ((volume (euclBall y₀ (1 / 2)))⁻¹ *
          ∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z)⁻¹ ^ p₀) ^ p₀⁻¹) = Ip * Im := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        show (2 : ℝ) * p₀⁻¹ = p₀⁻¹ + p₀⁻¹ by ring, ENNReal.rpow_add _ _ hvol_pos hvol_top]
      change (Vp * Vp) * ((Vi * Ip) * (Vi * Im)) = Ip * Im
      calc (Vp * Vp) * ((Vi * Ip) * (Vi * Im)) = (Vp * Vi) * (Vp * Vi) * (Ip * Im) := by ring
        _ = Ip * Im := by rw [hc1, one_mul, one_mul]
    rw [hcan] at hmul
    calc Ip * Im ≤ volume (euclBall y₀ (1 / 2)) ^ (2 * p₀⁻¹) * ENNReal.ofReal M_c ^ (2 * p₀⁻¹) :=
          hmul
      _ ≤ (1 : ℝ≥0∞) ^ (2 * p₀⁻¹) * ENNReal.ofReal M_c ^ (2 * p₀⁻¹) := by gcongr
      _ = ENNReal.ofReal (M_c ^ (2 / p₀)) := by
          rw [ENNReal.one_rpow, one_mul,
            ENNReal.ofReal_rpow_of_nonneg (by dsimp [M_c]; positivity) (by positivity),
            show (2 : ℝ) * p₀⁻¹ = 2 / p₀ by ring]
  have hR_pow : (1 / 2 : ℝ) ^ (-d / p₀) * (1 / 2 : ℝ) ^ (-d / p₀) =
      ((2 : ℝ) ^ (n + 3)) ^ (2 / p₀) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      show -d / p₀ = -(d / p₀) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast (2 : ℝ) (n + 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; dsimp [d]; ring
  have hC_H_pos : 0 < C_H := lt_trans zero_lt_one
    (moserHarnackConst_gt_one hlam (elliptic_lam_le_Lam (by omega) hLam.le hA_ell hA_bd))
  have hC_sup_pos : 0 < C_sup := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    have hτ_lt1 : τ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
    have : 0 < C_g := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
    dsimp [C_sup, C₂, cS]; positivity
  have hC_inf_pos : 0 < C_inf := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    dsimp [C_inf, cI]; positivity
  have hmap : ∀ z ∈ euclBall x₀ (R / 2), Tinv z ∈ euclBall y₀ (1 / 4) := fun z hz ↦ by
    have heq : euclNormSq (Tinv z - y₀) = s⁻¹ ^ 2 * euclNormSq (z - x₀) := by
      unfold euclNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : (Tinv z - y₀) i = s⁻¹ * (z i - x₀ i) := by
        dsimp [Tinv, shift, s, y₀]; field_simp [hR.ne']; ring
      simp only [Pi.sub_apply] at hc ⊢
      rw [hc, mul_pow]
    change euclNormSq (Tinv z - y₀) < (1 / 4 : ℝ) ^ 2
    rw [heq]
    have hz' : euclNormSq (z - x₀) < (R / 2) ^ 2 := hz
    refine (mul_lt_mul_of_pos_left hz' (by positivity : 0 < s⁻¹ ^ 2)).trans_eq ?_
    dsimp [s]; field_simp [hR.ne']; ring
  intro x hx y hy
  have hxv : ENNReal.ofReal (v' (Tinv x)) ≤
      ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
        (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀) ^ p₀⁻¹ := by
    rw [hI0_eq, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hp₀_pos.le),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((le_csSup (hbdd_ab (1 / 4) ⟨le_rfl, by norm_num⟩) ⟨Tinv x, hmap x hx, rfl⟩).trans
        hφ_quarter)
  have hyv := hinf (Tinv y) (by rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]; exact hmap y hy)
  have hmul : ENNReal.ofReal (v' (Tinv x) * (v' (Tinv y))⁻¹) ≤ ENNReal.ofReal C_H := by
    rw [ENNReal.ofReal_mul (hv'_pos (Tinv x)).le]
    calc ENNReal.ofReal (v' (Tinv x)) * ENNReal.ofReal (v' (Tinv y))⁻¹
        ≤ (ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
            (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀) ^ p₀⁻¹) *
          (ENNReal.ofReal (C_inf * (1 / 2 : ℝ) ^ (-d / p₀)) *
            (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z)⁻¹ ^ p₀) ^ p₀⁻¹) := by gcongr
      _ = (ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
            ENNReal.ofReal (C_inf * (1 / 2 : ℝ) ^ (-d / p₀))) *
          ((∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z) ^ p₀) ^ p₀⁻¹ *
            (∫⁻ z in euclBall y₀ (1 / 2), ENNReal.ofReal (v' z)⁻¹ ^ p₀) ^ p₀⁻¹) := by ring
      _ ≤ ENNReal.ofReal ((C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
            (C_inf * (1 / 2 : ℝ) ^ (-d / p₀))) * ENNReal.ofReal (M_c ^ (2 / p₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; gcongr
      _ = ENNReal.ofReal C_H := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hpow_eq : ((2 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀) =
              ((2 : ℝ) ^ (n + 3)) ^ (2 / p₀) * M_c ^ (2 / p₀) :=
            Real.mul_rpow (by positivity) (by dsimp [M_c]; positivity)
          change (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) * (C_inf * (1 / 2 : ℝ) ^ (-d / p₀)) *
              M_c ^ (2 / p₀) = C_sup * C_inf * ((2 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀)
          rw [hpow_eq, ← hR_pow]; ring
  have hreal : v' (Tinv x) * (v' (Tinv y))⁻¹ ≤ C_H :=
    (ENNReal.ofReal_le_ofReal_iff hC_H_pos.le).mp hmul
  have hfin : v' (Tinv x) ≤ C_H * v' (Tinv y) := by
    calc v' (Tinv x) = v' (Tinv x) * (v' (Tinv y))⁻¹ * v' (Tinv y) := by
          field_simp [(hv'_pos (Tinv y)).ne']
      _ ≤ C_H * v' (Tinv y) := mul_le_mul_of_nonneg_right hreal (hv'_pos (Tinv y)).le
  have hRin_ge : R / 2 ≤ R_in := by
    have : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    dsimp [R_in]; nlinarith
  have hx_in : x ∈ euclBall x₀ R_in :=
    lt_of_lt_of_le hx (pow_le_pow_left₀ (by positivity) hRin_ge 2)
  have hy_in : y ∈ euclBall x₀ R_in :=
    lt_of_lt_of_le hy (pow_le_pow_left₀ (by positivity) hRin_ge 2)
  dsimp only [v'] at hfin
  rw [hTT x, hTT y, hv_eq_u x hx_in, hv_eq_u y hy_in] at hfin
  exact hfin

/-- Oscillation `sup_{x ∈ s} u x - inf_{x ∈ s} u x` on a subset `s ⊆ ℝ^d`. -/
def setOsc {d : ℕ} (u : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) : ℝ :=
  sSup (u '' s) - sInf (u '' s)

/-- **Unconditional De Giorgi–Nash–Moser interior oscillation decay (Gilbarg–Trudinger
Theorem 8.22)** for ALL `d = n + 3 ≥ 3`, measurable discontinuous non-symmetric uniformly elliptic
`A`, and ANY `C¹` weak solution `u` of `-div(A ∇u) = 0` on `euclBall z₀ R` — ZERO `hbmo`,
ZERO `hshrink`, ZERO global positivity, ZERO global boundedness! -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem degiorgi_nash_moser_osc_decay {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (z₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ euclBall z₀ R → (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    let C_H : ℝ := moserHarnackConst (n + 3) lam Lam
    let ρ : ℝ := 12 * Real.sqrt ((n + 3 : ℕ) : ℝ)
    let α : ℝ := min (1 / 2 : ℝ) (Real.log ((C_H + 1) / (C_H - 1)) / (2 * Real.log ρ))
    0 < α ∧ α < 1 ∧
      ∀ r ∈ Ioc 0 R, setOsc u (euclBall z₀ r) ≤ ρ ^ α * setOsc u (euclBall z₀ R) * (r / R) ^ α := by
  intro C_H ρ α
  have hC_H : 1 < C_H :=
    moserHarnackConst_gt_one hlam (elliptic_lam_le_Lam (by omega) hLam.le hA_ell hA_bd)
  have hsd_ge1 : 1 ≤ Real.sqrt ((n + 3 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n + 3))
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ_gt1
  have hq_gt1 : 1 < (C_H + 1) / (C_H - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hlogq : 0 < Real.log ((C_H + 1) / (C_H - 1)) := Real.log_pos hq_gt1
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hratio_lt : (C_H - 1) / (C_H + 1) ≤ ρ ^ (-α) := by
    have hα_le : α ≤ Real.log ((C_H + 1) / (C_H - 1)) / (2 * Real.log ρ) := min_le_right _ _
    have h1 : α * Real.log ρ ≤ Real.log ((C_H + 1) / (C_H - 1)) := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log ρ)).mp hα_le
      linarith
    have h2 : ρ ^ α ≤ (C_H + 1) / (C_H - 1) := by
      rw [← Real.exp_log (by positivity : 0 < ρ ^ α),
        ← Real.exp_log (by positivity : 0 < (C_H + 1) / (C_H - 1)), Real.log_rpow (by linarith)]
      exact Real.exp_le_exp.mpr h1
    rw [Real.rpow_neg (by linarith)]
    calc (C_H - 1) / (C_H + 1) = ((C_H + 1) / (C_H - 1))⁻¹ := by rw [inv_div]
      _ ≤ (ρ ^ α)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr h2
  -- Boundedness of `u` on every sub-ball `euclBall z₀ s` (`s ≤ R`) by continuity on compact `B̄_R`.
  obtain ⟨M_u, hM_u⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  have hbd_ball : ∀ s ∈ Ioc 0 R, BddAbove (u '' euclBall z₀ s) ∧ BddBelow (u '' euclBall z₀ s) :=
    fun s hs ↦ by
      have hsub : euclBall z₀ s ⊆ Metric.closedBall z₀ R := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]; intro i
        have hsq : (x i - z₀ i) ^ 2 ≤ R ^ 2 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - z₀ j)) (Finset.mem_univ i)).trans
            (hx.le.trans (pow_le_pow_left₀ hs.1.le hs.2 2))
        rw [Real.dist_eq]; nlinarith [sq_abs (x i - z₀ i), abs_nonneg (x i - z₀ i)]
      have hup : ∀ x ∈ euclBall z₀ s, u x ≤ M_u := fun x hx ↦
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_u x (hsub hx))
      have hlo : ∀ x ∈ euclBall z₀ s, -M_u ≤ u x := fun x hx ↦
        neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hM_u x (hsub hx))
      exact ⟨⟨M_u, by rintro _ ⟨x, hx, rfl⟩; exact hup x hx⟩,
        ⟨-M_u, by rintro _ ⟨x, hx, rfl⟩; exact hlo x hx⟩⟩
  have hosc_mono : MonotoneOn (fun s ↦ setOsc u (euclBall z₀ s)) (Ioc 0 R) :=
    fun s₁ hs₁ s₂ hs₂ hle ↦ by
      have hsub : u '' euclBall z₀ s₁ ⊆ u '' euclBall z₀ s₂ :=
        Set.image_mono fun x hx ↦ lt_of_lt_of_le hx (pow_le_pow_left₀ hs₁.1.le hle 2)
      have hne : (u '' euclBall z₀ s₁).Nonempty := ⟨u z₀, z₀, center_mem_euclBall z₀ hs₁.1, rfl⟩
      exact sub_le_sub (csSup_le_csSup (hbd_ball s₂ hs₂).1 hne hsub)
        (csInf_le_csInf (hbd_ball s₂ hs₂).2 hne hsub)
  have hosc_nn : ∀ s ∈ Ioc 0 R, 0 ≤ setOsc u (euclBall z₀ s) := fun s hs ↦
    sub_nonneg.mpr ((csInf_le (hbd_ball s hs).2 ⟨z₀, center_mem_euclBall z₀ hs.1, rfl⟩).trans
      (le_csSup (hbd_ball s hs).1 ⟨z₀, center_mem_euclBall z₀ hs.1, rfl⟩))
  -- Oscillation shrink: `osc_{B_{s/ρ}} ≤ ((C_H-1)/(C_H+1)) * osc_{B_s}` for all `s ∈ (0, R]`.
  have hshrink : ∀ s ∈ Ioc 0 R,
      setOsc u (euclBall z₀ (s / ρ)) ≤ ((C_H - 1) / (C_H + 1)) * setOsc u (euclBall z₀ s) :=
    fun s hs ↦ by
      let r : ℝ := s / (6 * Real.sqrt ((n + 3 : ℕ) : ℝ))
      have hr_pos : 0 < r := div_pos hs.1 (by positivity)
      have hr_big : 6 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r = s := by
        dsimp [r]; field_simp [(by positivity : 6 * Real.sqrt ((n + 3 : ℕ) : ℝ) ≠ 0)]
      have hr_half : r / 2 = s / ρ := by dsimp [r, ρ]; ring
      let ms : ℝ := sInf (u '' euclBall z₀ s)
      let Ms : ℝ := sSup (u '' euclBall z₀ s)
      let m' : ℝ := sInf (u '' euclBall z₀ (s / ρ))
      let M' : ℝ := sSup (u '' euclBall z₀ (s / ρ))
      have hsol_s : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ euclBall z₀ s → (∀ x, 0 ≤ φ x) →
          ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0 := fun φ h1 h2 hsub h3 ↦
        hsol φ h1 h2 (hsub.trans fun x hx ↦ lt_of_lt_of_le hx (pow_le_pow_left₀ hs.1.le hs.2 2)) h3
      have hε_step : ∀ ε : ℝ, 0 < ε →
          M' - m' ≤ ((C_H - 1) / (C_H + 1)) * (Ms - ms + 2 * ε) := fun ε hε ↦ by
        let v1 : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ u x - ms + ε
        let v2 : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ Ms - u x + ε
        have hv1_pos : ∀ x ∈ euclBall z₀ s, 0 < v1 x := fun x hx ↦ by
          dsimp [v1]; linarith [csInf_le (hbd_ball s hs).2 ⟨x, hx, rfl⟩]
        have hv2_pos : ∀ x ∈ euclBall z₀ s, 0 < v2 x := fun x hx ↦ by
          dsimp [v2]; linarith [le_csSup (hbd_ball s hs).1 ⟨x, hx, rfl⟩]
        have hv1_sol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            tsupport φ ⊆ euclBall z₀ s → (∀ x, 0 ≤ φ x) →
            ∫ x, dotProduct (A x *ᵥ gradVec v1 x) (gradVec φ x) = 0 := fun φ h1 h2 hsub h3 ↦ by
          have hg : ∀ x, gradVec v1 x = gradVec u x := fun x ↦ by
            ext i; dsimp only [gradVec, partialDeriv, v1]
            rw [(((hu.differentiable (by decide) x).hasFDerivAt.sub_const ms).add_const ε).fderiv]
          simp_rw [hg]; exact hsol_s φ h1 h2 hsub h3
        have hv2_sol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            tsupport φ ⊆ euclBall z₀ s → (∀ x, 0 ≤ φ x) →
            ∫ x, dotProduct (A x *ᵥ gradVec v2 x) (gradVec φ x) = 0 := fun φ h1 h2 hsub h3 ↦ by
          have hg : ∀ x, gradVec v2 x = -gradVec u x := fun x ↦ by
            ext i; dsimp only [gradVec, partialDeriv, v2]
            have h1' : HasFDerivAt (fun w ↦ Ms - u w) (0 - fderiv ℝ u x) x :=
              (hasFDerivAt_const Ms x).sub (hu.differentiable (by decide) x).hasFDerivAt
            have hd : HasFDerivAt (fun w ↦ Ms - u w + ε) (0 - fderiv ℝ u x) x := h1'.add_const ε
            rw [hd.fderiv]
            simp only [zero_sub, _root_.neg_apply]; rfl
          have hrew : (fun x ↦ dotProduct (A x *ᵥ gradVec v2 x) (gradVec φ x)) =
              fun x ↦ -dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) := funext fun x ↦ by
            rw [hg x, Matrix.mulVec_neg, neg_dotProduct]
          rw [hrew, integral_neg, hsol_s φ h1 h2 hsub h3, neg_zero]
        have hhar1 := moser_local_harnack_ball z₀ hlam hLam hr_pos hA_meas hA_ell hA_bd
          ((hu.sub contDiff_const).add contDiff_const) (by rwa [hr_big]) (by rwa [hr_big])
        have hhar2 := moser_local_harnack_ball z₀ hlam hLam hr_pos hA_meas hA_ell hA_bd
          ((contDiff_const.sub hu).add contDiff_const) (by rwa [hr_big]) (by rwa [hr_big])
        rw [hr_half] at hhar1 hhar2
        have hne_sρ : (u '' euclBall z₀ (s / ρ)).Nonempty :=
          ⟨u z₀, z₀, center_mem_euclBall z₀ (div_pos hs.1 (by linarith)), rfl⟩
        have hlo : M' - (ms - ε) ≤ C_H * (m' - (ms - ε)) := by
          have h1 : M' - ms + ε ≤ C_H * (m' - ms + ε) := by
            have hM' : M' ≤ C_H * (m' - ms + ε) + ms - ε :=
              csSup_le hne_sρ (by
                rintro _ ⟨x, hx, rfl⟩
                have h2 : u x - ms + ε ≤ C_H * (m' - ms + ε) := by
                  have hle_m : (u x - ms + ε) / C_H + ms - ε ≤ m' :=
                    le_csInf hne_sρ (by
                      rintro _ ⟨y, hy, rfl⟩
                      have hxy : u x - ms + ε ≤ C_H * (u y - ms + ε) := hhar1 x hx y hy
                      have hdiv := (div_le_iff₀' (by linarith : 0 < C_H)).mpr hxy
                      linarith)
                  have hm := mul_le_mul_of_nonneg_left
                    (show (u x - ms + ε) / C_H ≤ m' - ms + ε by linarith) (by linarith : 0 ≤ C_H)
                  have hc : C_H * ((u x - ms + ε) / C_H) = u x - ms + ε := by
                    field_simp [(by linarith : C_H ≠ 0)]
                  linarith
                linarith)
            linarith
          linarith
        have hhi : (Ms + ε) - m' ≤ C_H * ((Ms + ε) - M') := by
          have hM_le : ∀ x ∈ euclBall z₀ (s / ρ), ∀ y ∈ euclBall z₀ (s / ρ),
              Ms - u x + ε ≤ C_H * (Ms - u y + ε) := fun x hx y hy ↦ hhar2 x hx y hy
          have hm_bd : Ms - m' + ε ≤ C_H * (Ms - M' + ε) := by
            have h1 : ∀ y ∈ euclBall z₀ (s / ρ), Ms - m' + ε ≤ C_H * (Ms - u y + ε) := fun y hy ↦ by
              have hle : Ms - C_H * (Ms - u y + ε) + ε ≤ m' :=
                le_csInf hne_sρ (by
                  rintro _ ⟨x, hx, rfl⟩; linarith [hM_le x hx y hy])
              linarith
            have h2 : M' ≤ Ms + ε - (Ms - m' + ε) / C_H :=
              csSup_le hne_sρ (by
                rintro _ ⟨y, hy, rfl⟩
                have := (div_le_iff₀' (by linarith : 0 < C_H)).mpr (h1 y hy)
                linarith)
            have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ C_H)
            have hcanc : C_H * ((Ms - m' + ε) / C_H) = Ms - m' + ε := by
              field_simp [(by linarith : C_H ≠ 0)]
            linarith
          linarith
        have hsh := harnack_oscillation_shrink hC_H.le hlo hhi
        linarith
      have hlim : Tendsto (fun k : ℕ ↦ ((C_H - 1) / (C_H + 1)) * (Ms - ms + 2 * ((k : ℝ) + 1)⁻¹))
          atTop (𝓝 (((C_H - 1) / (C_H + 1)) * (Ms - ms))) := by
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [mul_zero, add_zero] using
          ((tendsto_const_nhds.add (h0.const_mul 2)).const_mul ((C_H - 1) / (C_H + 1)))
      exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hε_step _ (by positivity))
  -- Geometric iteration at base `ρ > 1`: `∀ r ∈ (0, R], ω r ≤ ρ^α * ω R * (r / R)^α`!
  have hiter : ∀ (k : ℕ), setOsc u (euclBall z₀ (R / ρ ^ k)) ≤
      (ρ ^ (-α)) ^ k * setOsc u (euclBall z₀ R) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs_mem : R / ρ ^ k ∈ Ioc 0 R :=
        ⟨by positivity, div_le_self hR.le (one_le_pow₀ hρ_gt1.le)⟩
      have hst := hshrink (R / ρ ^ k) hs_mem
      rw [div_div, ← pow_succ] at hst
      calc setOsc u (euclBall z₀ (R / ρ ^ (k + 1)))
          ≤ ((C_H - 1) / (C_H + 1)) * setOsc u (euclBall z₀ (R / ρ ^ k)) := hst
        _ ≤ ρ ^ (-α) * setOsc u (euclBall z₀ (R / ρ ^ k)) :=
            mul_le_mul_of_nonneg_right hratio_lt (hosc_nn _ hs_mem)
        _ ≤ ρ ^ (-α) * ((ρ ^ (-α)) ^ k * setOsc u (euclBall z₀ R)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (ρ ^ (-α)) ^ (k + 1) * setOsc u (euclBall z₀ R) := by rw [pow_succ]; ring
  refine ⟨hα_pos, hα_lt1, fun r hr ↦ ?_⟩
  let k : ℕ := Nat.floor (Real.log (R / r) / Real.log ρ)
  have hRr_ge1 : 1 ≤ R / r := (one_le_div hr.1).mpr hr.2
  have hk_le : ρ ^ k ≤ R / r := by
    have hmul := (le_div_iff₀ hlogρ).mp
      (Nat.floor_le (div_nonneg (Real.log_nonneg hRr_ge1) hlogρ.le))
    rw [← Real.exp_log (pow_pos (by linarith : 0 < ρ) k),
      ← Real.exp_log (by positivity : 0 < R / r), Real.log_pow]
    exact Real.exp_le_exp.mpr hmul
  have hlt_k1 : R / r < ρ ^ (k + 1) := by
    have hmul := (div_lt_iff₀ hlogρ).mp (Nat.lt_floor_add_one (Real.log (R / r) / Real.log ρ))
    rw [← Real.exp_log (by positivity : 0 < R / r),
      ← Real.exp_log (pow_pos (by linarith : 0 < ρ) (k + 1)), Real.log_pow]
    exact Real.exp_lt_exp.mpr (by push_cast; linarith)
  have hr_le : r ≤ R / ρ ^ k := by
    have := (le_div_iff₀ hr.1).mp hk_le
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < ρ) k)]; linarith
  have hρk_pow : (ρ ^ (-α)) ^ k ≤ ρ ^ α * (r / R) ^ α := by
    have h1 : (ρ ^ (-α)) ^ k = (ρ ^ k) ^ (-α) := by
      rw [← Real.rpow_natCast ρ k, ← Real.rpow_mul (by linarith),
        mul_comm (k : ℝ) (-α), Real.rpow_mul (by linarith), Real.rpow_natCast]
    have h2 : ρ ^ (k + 1) = ρ * ρ ^ k := by ring
    have h3 : (R / r) / ρ ≤ ρ ^ k := by rw [div_le_iff₀ (by linarith)]; linarith
    have h4 : (ρ ^ k) ^ (-α) ≤ ((R / r) / ρ) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (Real.rpow_le_rpow (by positivity) h3 hα_pos.le)
    have h5 : ((R / r) / ρ) ^ (-α) = ρ ^ α * (r / R) ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by linarith : 0 ≤ ρ), Real.rpow_neg (by linarith : 0 ≤ ρ), inv_inv,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div, mul_comm]
    rw [h1]; exact h4.trans_eq h5
  calc setOsc u (euclBall z₀ r)
      ≤ setOsc u (euclBall z₀ (R / ρ ^ k)) :=
        hosc_mono hr ⟨by positivity, div_le_self hR.le (one_le_pow₀ hρ_gt1.le)⟩ hr_le
    _ ≤ (ρ ^ (-α)) ^ k * setOsc u (euclBall z₀ R) := hiter k
    _ ≤ (ρ ^ α * (r / R) ^ α) * setOsc u (euclBall z₀ R) :=
        mul_le_mul_of_nonneg_right hρk_pow (hosc_nn R ⟨hR, le_rfl⟩)
    _ = ρ ^ α * setOsc u (euclBall z₀ R) * (r / R) ^ α := by ring

/-- **Unconditional pointwise interior `C^{0,α}` Hölder continuity (De Giorgi–Nash–Moser Theorem;
Gilbarg–Trudinger Theorem 8.22)** for ALL `d = n + 3 ≥ 3`, measurable discontinuous non-symmetric
uniformly elliptic `A`, and ANY `C¹` weak solution `u` of `-div(A ∇u) = 0` on `euclBall z₀ R`! -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem degiorgi_nash_moser_pointwise_holder {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (z₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ euclBall z₀ R → (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    let C_H : ℝ := moserHarnackConst (n + 3) lam Lam
    let ρ : ℝ := 12 * Real.sqrt ((n + 3 : ℕ) : ℝ)
    let α : ℝ := min (1 / 2 : ℝ) (Real.log ((C_H + 1) / (C_H - 1)) / (2 * Real.log ρ))
    0 < α ∧ α < 1 ∧
      ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
        |u x - u y| ≤
          ((4 * ρ) ^ α * setOsc u (euclBall z₀ R)) *
            (Real.sqrt (euclNormSq (x - y)) / R) ^ α := by
  intro C_H ρ α
  have hbase := degiorgi_nash_moser_osc_decay z₀ hlam hLam hR hA_meas hA_ell hA_bd hu hsol
  obtain ⟨hα0, hα1, _⟩ := hbase
  have hsd_ge1 : 1 ≤ Real.sqrt ((n + 3 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n + 3))
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  obtain ⟨M_u, hM_u⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  have hsub_cb : euclBall z₀ R ⊆ Metric.closedBall z₀ R := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]; intro i
    have hsq : (w i - z₀ i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j - z₀ j)) (Finset.mem_univ i)).trans hw.le
    rw [Real.dist_eq]; nlinarith [sq_abs (w i - z₀ i), abs_nonneg (w i - z₀ i)]
  have hup_R : ∀ w ∈ euclBall z₀ R, u w ≤ M_u := fun w hw ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_u w (hsub_cb hw))
  have hlo_R : ∀ w ∈ euclBall z₀ R, -M_u ≤ u w := fun w hw ↦
    neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hM_u w (hsub_cb hw))
  have hbdd_R : BddAbove (u '' euclBall z₀ R) ∧ BddBelow (u '' euclBall z₀ R) :=
    ⟨⟨M_u, by rintro _ ⟨w, hw, rfl⟩; exact hup_R w hw⟩,
     ⟨-M_u, by rintro _ ⟨w, hw, rfl⟩; exact hlo_R w hw⟩⟩
  have hosc_R_nn : 0 ≤ setOsc u (euclBall z₀ R) :=
    sub_nonneg.mpr ((csInf_le hbdd_R.2 ⟨z₀, center_mem_euclBall z₀ hR, rfl⟩).trans
      (le_csSup hbdd_R.1 ⟨z₀, center_mem_euclBall z₀ hR, rfl⟩))
  refine ⟨hα0, hα1, fun x hx y hy ↦ ?_⟩
  let dist_xy : ℝ := Real.sqrt (euclNormSq (x - y))
  by_cases hxy0 : dist_xy = 0
  · have hsum0 : euclNormSq (x - y) = 0 := by
      have := congrArg (· ^ 2) hxy0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at this; rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
    have heq : x = y := by
      ext i
      have hi : (x i - y i) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - y j)) (Finset.mem_univ i)).trans hsum0.le
      nlinarith
    subst heq; simp only [sub_self, abs_zero]; positivity
  have hdist_pos : 0 < dist_xy := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hxy0)
  have hsub_half : euclBall x (R / 2) ⊆ euclBall z₀ R :=
    euclBall_subset_of_triangle (by linarith) (by linarith) (by linarith) hx
  by_cases hsmall : 2 * dist_xy ≤ R / 2
  · have hsol_x : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ euclBall x (R / 2) → (∀ w, 0 ≤ φ w) →
        ∫ w, dotProduct (A w *ᵥ gradVec u w) (gradVec φ w) = 0 := fun φ h1 h2 hsub h3 ↦
      hsol φ h1 h2 (hsub.trans hsub_half) h3
    have hdec := (degiorgi_nash_moser_osc_decay x hlam hLam (by linarith : 0 < R / 2)
      hA_meas hA_ell hA_bd hu hsol_x).2.2 (2 * dist_xy) ⟨by positivity, hsmall⟩
    have hy_in : y ∈ euclBall x (2 * dist_xy) := by
      change euclNormSq (y - x) < (2 * dist_xy) ^ 2
      have hsym : euclNormSq (y - x) = euclNormSq (x - y) := by
        unfold euclNormSq; exact Finset.sum_congr rfl fun i _ ↦ by dsimp; ring
      rw [hsym, show (2 * dist_xy) ^ 2 = 4 * euclNormSq (x - y) by
        dsimp [dist_xy]; rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _)]; norm_num]
      linarith [show 0 < euclNormSq (x - y) by
        by_contra hle; push Not at hle
        exact hxy0 (by dsimp [dist_xy]; rw [le_antisymm hle (euclNormSq_nonneg _), Real.sqrt_zero])]
    have hbdd_2 : BddAbove (u '' euclBall x (2 * dist_xy)) ∧
        BddBelow (u '' euclBall x (2 * dist_xy)) := by
      have hs1 : euclBall x (2 * dist_xy) ⊆ euclBall x (R / 2) := fun w hw ↦
        lt_of_lt_of_le hw (pow_le_pow_left₀ (by positivity) hsmall 2)
      have hs : euclBall x (2 * dist_xy) ⊆ euclBall z₀ R := hs1.trans hsub_half
      exact ⟨hbdd_R.1.mono (Set.image_mono hs), hbdd_R.2.mono (Set.image_mono hs)⟩
    have hdiff_le : |u x - u y| ≤ setOsc u (euclBall x (2 * dist_xy)) := by
      have hxm : u x ∈ u '' euclBall x (2 * dist_xy) :=
        ⟨x, center_mem_euclBall x (by positivity), rfl⟩
      have hym : u y ∈ u '' euclBall x (2 * dist_xy) := ⟨y, hy_in, rfl⟩
      exact abs_sub_le_iff.mpr
        ⟨sub_le_sub (le_csSup hbdd_2.1 hxm) (csInf_le hbdd_2.2 hym),
         sub_le_sub (le_csSup hbdd_2.1 hym) (csInf_le hbdd_2.2 hxm)⟩
    have hosc_le : setOsc u (euclBall x (R / 2)) ≤ setOsc u (euclBall z₀ R) :=
      sub_le_sub
        (csSup_le_csSup hbdd_R.1 ⟨u x, x, center_mem_euclBall x (by linarith), rfl⟩
          (Set.image_mono hsub_half))
        (csInf_le_csInf hbdd_R.2 ⟨u x, x, center_mem_euclBall x (by linarith), rfl⟩
          (Set.image_mono hsub_half))
    have hrat : (2 * dist_xy / (R / 2)) ^ α = (4 : ℝ) ^ α * (dist_xy / R) ^ α := by
      rw [show 2 * dist_xy / (R / 2) = 4 * (dist_xy / R) by field_simp [hR.ne']; ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    calc |u x - u y| ≤ setOsc u (euclBall x (2 * dist_xy)) := hdiff_le
      _ ≤ ρ ^ α * setOsc u (euclBall x (R / 2)) * (2 * dist_xy / (R / 2)) ^ α := hdec
      _ ≤ ρ ^ α * setOsc u (euclBall z₀ R) * (2 * dist_xy / (R / 2)) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc_le (by positivity))
            (by positivity)
      _ = ((4 * ρ) ^ α * setOsc u (euclBall z₀ R)) * (dist_xy / R) ^ α := by
          rw [hrat, Real.mul_rpow (by norm_num) (by linarith : 0 ≤ ρ)]; ring
  · push Not at hsmall
    have hdiff_le : |u x - u y| ≤ setOsc u (euclBall z₀ R) := by
      have hxR : x ∈ euclBall z₀ R :=
        lt_of_lt_of_le hx (pow_le_pow_left₀ (by linarith : 0 ≤ R / 2) (by linarith) 2)
      have hyR : y ∈ euclBall z₀ R :=
        lt_of_lt_of_le hy (pow_le_pow_left₀ (by linarith : 0 ≤ R / 2) (by linarith) 2)
      exact abs_sub_le_iff.mpr
        ⟨sub_le_sub (le_csSup hbdd_R.1 ⟨x, hxR, rfl⟩) (csInf_le hbdd_R.2 ⟨y, hyR, rfl⟩),
         sub_le_sub (le_csSup hbdd_R.1 ⟨y, hyR, rfl⟩) (csInf_le hbdd_R.2 ⟨x, hxR, rfl⟩)⟩
    have h1_le : 1 ≤ (4 * (dist_xy / R)) ^ α :=
      Real.one_le_rpow (by
        rw [show 4 * (dist_xy / R) = 4 * dist_xy / R by ring, one_le_div hR]; linarith) hα0.le
    have hρ_ge1 : 1 ≤ ρ ^ α := Real.one_le_rpow hρ_gt1.le hα0.le
    calc |u x - u y| ≤ setOsc u (euclBall z₀ R) := hdiff_le
      _ ≤ (ρ ^ α * (4 * (dist_xy / R)) ^ α) * setOsc u (euclBall z₀ R) :=
          le_mul_of_one_le_left hosc_R_nn (one_le_mul_of_one_le_of_one_le hρ_ge1 h1_le)
      _ = ((4 * ρ) ^ α * setOsc u (euclBall z₀ R)) * (dist_xy / R) ^ α := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ dist_xy / R),
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ ρ)]
          ring

end LocalHarnackAndHolder

end OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete
