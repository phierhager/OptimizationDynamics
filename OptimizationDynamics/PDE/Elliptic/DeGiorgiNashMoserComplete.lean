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
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import OptimizationDynamics.Meta.Provenance

/-! # Complete De Giorgi–Nash–Moser Harnack, `C^{0,α}` regularity, and Liouville theorem

Formalizes the De Giorgi–Nash–Moser elliptic regularity theory (Gilbarg–Trudinger 2001,
Theorems 8.17, 8.20, 8.22; Moser 1961) for ALL dimensions `d ≥ 2` (including `d = 2` via
dummy-variable extension to `d = 3`), ALL local Sobolev weak solutions `u ∈ W^{1,2}_loc(Ω)`
(no `ContDiff ℝ 1 u` assumption!), and ALL merely measurable bounded uniformly elliptic matrices
`A` localized to `Ω` (possibly discontinuous and non-symmetric), with zero `hbmo` and zero
`hshrink` assumptions.

## Contents

1. **Local Sobolev spaces & matrix localization**: `IsWeakGradLoc`, `IsWeakEllipticSol`,
   `localizeMatrix`.
2. **Mollification & weak chain rule**: `ContDiffBump`-based mollification `molConv`,
   commutation with weak gradients, `L²` convergence, globally Lipschitz `C¹` chain rule in
   `W^{1,2}_loc(Ω)`, test-function extension from `C_c¹(Ω)` to `H¹`, weak GNS (`p = 2`), and
   weak Poincaré–Wirtinger.
3. **Weak Caccioppoli & Moser iteration (`d ≥ 3`)**: log-Caccioppoli, truncated positive-power
   Caccioppoli (proving local boundedness `W^{1,2}_loc ∩ {sol} ⊆ L^∞_loc` without a priori
   boundedness), negative-power Caccioppoli, Giaquinta `L^{p₀} → L^∞`, and BMO crossover.
4. **Local Moser Harnack (`d ≥ 2`, `B_R ⊆ B_{4R}`)**: unit-scale Harnack, straight-line
   chaining across `B_{4R}(x₀)`, and dummy-variable lift `d = 2 → d = 3`.
5. **Moser (1961) Liouville theorems (`d ≥ 2`)**: every entire `W^{1,2}_loc(ℝ^d)` weak solution
   essentially bounded from below (or above) is a.e. constant.
6. **De Giorgi–Nash–Moser `C^{0,α}` regularity (`d ≥ 2`)**: interior essential oscillation decay
   and existence of a pointwise `C^{0,α}` Hölder-continuous representative `ũ =ᵐ u` on
   `euclBall z₀ (R / 2)`.
7. **`_c1` compatibility corollaries**: direct corollaries recovering the earlier `C¹`
   signatures.

## References

* [gilbargtrudinger2001] Gilbarg & Trudinger (2001), *Elliptic Partial Differential Equations of
  Second Order*, Theorems 8.17, 8.20, 8.22.
* [moser1961] Moser (1961), *On Harnack's theorem for elliptic differential equations*,
  Comm. Pure Appl. Math. 14:577–591.
-/

set_option linter.style.longFile 8900

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Matrix
open scoped Topology ENNReal NNReal BigOperators Matrix Pointwise
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.MoserHarnack
open OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd
open OptimizationDynamics.PDE.Viscosity hiding euclBall isOpen_euclBall

namespace OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete

/-! ## Section 1: Constants, Geometry Helpers, and Local Sobolev Definitions -/

section Helpers

/-- Explicit `C_H(d, Λ / λ)` constant appearing in the `C¹` Moser Harnack inequality. -/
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

/-- Explicit unit-scale Harnack constant for weak `W^{1,2}_loc` solutions in dimension `d ≥ 2`.
For `d = 2`, inherits the `d = 3` constant via dummy-variable extension (`max d 3`). -/
def moserHarnackConstW12 (d : ℕ) (lam Lam : ℝ) : ℝ :=
  let d' : ℕ := max d 3
  let dr : ℝ := d'
  let χ : ℝ := dr / (dr - 2)
  let M₂ : ℝ := (18 / dr) * (4 * Real.sqrt dr) ^ d' * (Lam / lam) ^ 2
  let α : ℝ := (2 : ℝ) ^ (d' + 1) * Real.sqrt M₂
  let p₀ : ℝ := Real.log 2 / (2 * α)
  let M_c : ℝ := 3 * (2 * Real.sqrt dr) ^ d'
  let cS : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
  let cI : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144
  let C₂ : ℝ := cS ^ (dr / 4) * (4 * χ) ^ (dr * (dr - 2) / 8)
  let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (dr / p₀)⁻¹
  let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(dr / p₀))
  let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (dr / p₀)
  let C_inf : ℝ := cI ^ (dr / (2 * p₀)) * (4 : ℝ) ^ (dr * (dr - 2) / (4 * p₀))
  C_sup * C_inf * ((4 : ℝ) ^ d' * M_c) ^ (2 / p₀)

/-- Explicit local Harnack constant for `B_R(x₀) ⊆ B_{4R}(x₀)` obtained by straight-line
chaining of the unit-scale weak Harnack inequality (`d ≥ 2`). -/
def moserLocalHarnackConst (d : ℕ) (lam Lam : ℝ) : ℝ :=
  (moserHarnackConstW12 d lam Lam) ^ (2 * Nat.ceil (16 * Real.sqrt ((max d 3 : ℕ) : ℝ)) + 2)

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
    have hs1 : 1 ≤ cS * dr := by have := (div_le_iff₀ hd_pos).mp hcS_ge; linarith
    have hi1 : 1 ≤ cI * dr := by have := (div_le_iff₀ hd_pos).mp hcI_ge; linarith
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
  have hM_gt : 1 < (3 : ℝ) ^ (2 / p₀) := Real.one_lt_rpow (by norm_num) (by positivity)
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

lemma moserHarnackConst_le_W12 {n : ℕ} {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    moserHarnackConst (n + 3) lam Lam ≤ moserHarnackConstW12 (n + 3) lam Lam := by
  unfold moserHarnackConst moserHarnackConstW12
  simp only [show max (n + 3) 3 = n + 3 by omega]
  set dr : ℝ := ((n + 3 : ℕ) : ℝ)
  have hd_ge3 : 3 ≤ dr := by dsimp [dr]; exact_mod_cast (by omega : 3 ≤ n + 3)
  have hd_pos : 0 < dr := by linarith
  have hdm2 : 0 < dr - 2 := by linarith
  have hχ_ge1 : 1 ≤ dr / (dr - 2) := (one_le_div hdm2).mpr (by linarith)
  have h4_le : (4 : ℝ) ^ (dr * (dr - 2) / 8) ≤ (4 * (dr / (dr - 2))) ^ (dr * (dr - 2) / 8) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀_pos : 0 < Real.log 2 / (2 * ((2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2))) := by positivity
  set p₀ : ℝ := Real.log 2 / (2 * ((2 : ℝ) ^ (n + 3 + 1) *
      Real.sqrt ((18 / dr) * (4 * Real.sqrt dr) ^ (n + 3) * (Lam / lam) ^ 2)))
  set cS : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
  set cI : ℝ := (((dr - 1) / (dr - 2)) ^ 2 / dr) * (2 * (1 + (Lam / lam) ^ 2)) * 144
  set τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (dr / p₀)⁻¹
  have hτ_lt1 : τ < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
  have hC_g_nn : 0 ≤ ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(dr / p₀)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  have hC2_le : cS ^ (dr / 4) * (4 : ℝ) ^ (dr * (dr - 2) / 8) ≤
      cS ^ (dr / 4) * (4 * (dr / (dr - 2))) ^ (dr * (dr - 2) / 8) :=
    mul_le_mul_of_nonneg_left h4_le (Real.rpow_nonneg (by positivity) _)
  have hC2_pow := Real.rpow_le_rpow (by positivity) hC2_le (by positivity : 0 ≤ 2 / p₀)
  have h24 : (2 : ℝ) ^ (n + 3) ≤ (4 : ℝ) ^ (n + 3) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  gcongr

lemma moserHarnackConstW12_gt_one {d : ℕ} (_hd : 2 ≤ d) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    1 < moserHarnackConstW12 d lam Lam := by
  have heq : moserHarnackConstW12 d lam Lam = moserHarnackConstW12 (max d 3) lam Lam := by
    unfold moserHarnackConstW12; simp
  rw [heq]
  obtain ⟨n, hn⟩ : ∃ n, max d 3 = n + 3 := ⟨max d 3 - 3, by omega⟩
  rw [hn]
  exact lt_of_lt_of_le (moserHarnackConst_gt_one hlam hLam)
    (moserHarnackConst_le_W12 hlam hLam)

lemma moserLocalHarnackConst_gt_one {d : ℕ} (hd : 2 ≤ d) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    1 < moserLocalHarnackConst d lam Lam := by
  unfold moserLocalHarnackConst
  exact one_lt_pow₀ (moserHarnackConstW12_gt_one hd hlam hLam) (by omega)

lemma elliptic_lam_le_Lam_on {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)} (hΩ : Ω.Nonempty)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hLam : 0 ≤ Lam)
    (hA_ell : ∀ x ∈ Ω, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ) :
    lam ≤ Lam := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  let i0 : Fin d := ⟨0, hd⟩
  have hsq1 : euclNormSq (Pi.single i0 (1 : ℝ)) = 1 := by
    unfold euclNormSq
    rw [Finset.sum_eq_single i0 (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun hm ↦ absurd (Finset.mem_univ i0) hm)]; simp
  have h1 := hA_ell x₀ hx₀ (Pi.single i0 1)
  have hcs : |dotProduct (A x₀ *ᵥ Pi.single i0 1) (Pi.single i0 1)| ≤
      Real.sqrt (euclNormSq (A x₀ *ᵥ Pi.single i0 1)) *
        Real.sqrt (euclNormSq (Pi.single i0 (1 : ℝ))) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (A x₀ *ᵥ Pi.single i0 1) (Pi.single i0 1)
    have hr : (Real.sqrt (euclNormSq (A x₀ *ᵥ Pi.single i0 1)) *
        Real.sqrt (euclNormSq (Pi.single i0 (1 : ℝ)))) ^ 2 =
        euclNormSq (A x₀ *ᵥ Pi.single i0 1) * euclNormSq (Pi.single i0 (1 : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs, hr]; exact hsq)
  have hbd := hA_bd x₀ hx₀ (Pi.single i0 1)
  rw [hsq1, mul_one] at h1 hbd
  rw [hsq1, Real.sqrt_one, mul_one] at hcs
  have hsr : Real.sqrt (euclNormSq (A x₀ *ᵥ Pi.single i0 1)) ≤ Lam := by
    rw [Real.sqrt_le_left hLam]; exact hbd
  linarith [le_abs_self (dotProduct (A x₀ *ᵥ Pi.single i0 1) (Pi.single i0 1))]

lemma elliptic_lam_le_Lam {d : ℕ} (hd : 0 < d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hLam : 0 ≤ Lam)
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ) :
    lam ≤ Lam :=
  elliptic_lam_le_Lam_on hd ⟨0, Set.mem_univ 0⟩ hLam (fun x _ ξ ↦ hA_ell x ξ) (fun x _ ξ ↦
    hA_bd x ξ)

/-- Extend a matrix `A` defined on `Ω` to all of `ℝ^d` by setting `A := lam • I` outside `Ω`. -/
def localizeMatrix {d : ℕ} (Ω : Set (Fin d → ℝ))
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact fun x ↦ if x ∈ Ω then A x else lam • (1 : Matrix (Fin d) (Fin d) ℝ)

lemma localizeMatrix_eq_on {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} {x : Fin d → ℝ} (hx : x ∈ Ω) :
    localizeMatrix Ω A lam x = A x := by
  classical simp [localizeMatrix, hx]

lemma localizeMatrix_measurable {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j)) (i j : Fin d) :
    Measurable (fun x ↦ localizeMatrix Ω A lam x i j) := by
  classical
  have : (fun x ↦ localizeMatrix Ω A lam x i j) =
      fun x ↦ if x ∈ Ω then A x i j else (lam • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
    ext x; unfold localizeMatrix; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite hΩ (hA_meas i j) measurable_const

lemma localizeMatrix_ell {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hA_ell : ∀ x ∈ Ω, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ) :
    ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (localizeMatrix Ω A lam x *ᵥ ξ) ξ := by
  classical
  intro x ξ
  unfold localizeMatrix
  split_ifs with hx
  · exact hA_ell x hx ξ
  · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    have hdot : dotProduct ξ ξ = euclNormSq ξ :=
      Finset.sum_congr rfl fun i _ ↦ (sq (ξ i)).symm
    rw [hdot]

lemma localizeMatrix_bd {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ Lam)
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ) :
    ∀ x ξ, euclNormSq (localizeMatrix Ω A lam x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ := by
  classical
  intro x ξ
  unfold localizeMatrix
  split_ifs with hx
  · exact hA_bd x hx ξ
  · simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hnorm : euclNormSq (lam • ξ) = lam ^ 2 * euclNormSq ξ := by
      unfold euclNormSq; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_nn hlam_le 2) (euclNormSq_nonneg ξ)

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
  · push Not at h0 h1; exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg (1 - t)]⟩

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
  · push Not at h1
    nlinarith [sq_nonneg ((r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2))]

lemma euclNormSq_sub_le_sq_add {d : ℕ} (x y z : Fin d → ℝ) :
    Real.sqrt (euclNormSq (y - z)) ≤
      Real.sqrt (euclNormSq (y - x)) + Real.sqrt (euclNormSq (x - z)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (y - x) (x - z)
  have hdot_le : ∑ i, (y i - x i) * (x i - z i) ≤
      Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - z)) := by
    have h1 : (∑ i, (y i - x i) * (x i - z i)) ^ 2 ≤
        (Real.sqrt (euclNormSq (y - x)) * Real.sqrt (euclNormSq (x - z))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
      exact hcs
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))
  have hexp : euclNormSq (y - z) =
      euclNormSq (y - x) + euclNormSq (x - z) + 2 * ∑ i, (y i - x i) * (x i - z i) := by
    unfold euclNormSq; simp_rw [Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (euclNormSq_nonneg _), Real.sq_sqrt (euclNormSq_nonneg _)]
  linarith

lemma euclBall_subset_of_triangle {d : ℕ} {x x₀ : Fin d → ℝ} {δ r s : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hsum : δ + r ≤ s) (hx : x ∈ euclBall x₀ r) :
    euclBall x δ ⊆ euclBall x₀ s := fun y hy ↦ by
  have h1 : Real.sqrt (euclNormSq (y - x)) < δ := (Real.sqrt_lt' hδ).mpr hy
  have h2 : Real.sqrt (euclNormSq (x - x₀)) < r := (Real.sqrt_lt' hr).mpr hx
  have h3 : Real.sqrt (euclNormSq (y - x₀)) < s :=
    (euclNormSq_sub_le_sq_add x y x₀).trans_lt (by linarith)
  change euclNormSq (y - x₀) < s ^ 2
  have := pow_lt_pow_left₀ h3 (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this

lemma center_mem_euclBall {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ euclBall x₀ r := by
  change euclNormSq (x₀ - x₀) < r ^ 2
  simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]
  exact sq_pos_of_pos hr

lemma euclBall_mono {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    euclBall x₀ r₁ ⊆ euclBall x₀ r₂ := fun _ hx ↦
  lt_of_lt_of_le hx (pow_le_pow_left₀ hr1 hle 2)

lemma euclBall_subset_closedBall {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    euclBall x₀ r ⊆ Metric.closedBall x₀ r := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]; intro i
  have hsq : (x i - x₀ i) ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)).trans hx.le
  rw [Real.dist_eq]; nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]

lemma closedBall_subset_euclBall {d : ℕ} (x₀ : Fin d → ℝ) {ε R : ℝ}
    (hε : 0 ≤ ε) (hlt : Real.sqrt (d : ℝ) * ε < R) :
    Metric.closedBall x₀ ε ⊆ euclBall x₀ R := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hx
  have hsum : euclNormSq (x - x₀) ≤ (d : ℝ) * ε ^ 2 := by
    unfold euclNormSq
    calc ∑ i : Fin d, (x i - x₀ i) ^ 2
        ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have := hx i; rw [Real.dist_eq] at this
          nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
      _ = (d : ℝ) * ε ^ 2 := by simp
  have hR_sq : (d : ℝ) * ε ^ 2 < R ^ 2 := by
    have := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at this
  exact lt_of_le_of_lt hsum hR_sq

lemma volume_euclBall_pos {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume (euclBall x₀ r) :=
  (isOpen_euclBall x₀ r).measure_pos volume ⟨x₀, center_mem_euclBall x₀ hr⟩

lemma volume_euclBall_lt_top {d : ℕ} (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (euclBall x₀ r) < ⊤ :=
  lt_of_le_of_lt (measure_mono (euclBall_subset_closedBall x₀ hr))
    (isCompact_closedBall x₀ r).measure_lt_top

lemma euclNormSq_nonneg_le_sq {d : ℕ} (v : Fin d → ℝ) :
    euclNormSq v ≤ (d : ℝ) * ‖v‖ ^ 2 := by
  unfold euclNormSq
  calc ∑ i : Fin d, v i ^ 2
      ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have h : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        nlinarith [sq_abs (v i), abs_nonneg (v i)]
    _ = (d : ℝ) * ‖v‖ ^ 2 := by simp

lemma euclNormSq_le_sum_sq {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    v i ^ 2 ≤ euclNormSq v :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

lemma euclNormSq_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    euclNormSq (c • v) = c ^ 2 * euclNormSq v := by
  unfold euclNormSq; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow]

lemma euclNormSq_add_le {d : ℕ} (u v : Fin d → ℝ) :
    euclNormSq (u + v) ≤ 2 * euclNormSq u + 2 * euclNormSq v := by
  unfold euclNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (u i - v i)]

lemma euclNormSq_neg {d : ℕ} (v : Fin d → ℝ) : euclNormSq (-v) = euclNormSq v := by
  unfold euclNormSq; simp

/-- Oscillation `sup_{x ∈ s} u x - inf_{x ∈ s} u x` on a subset `s ⊆ ℝ^d`. -/
def setOsc {d : ℕ} (u : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) : ℝ :=
  sSup (u '' s) - sInf (u '' s)

/-- Essential supremum of `u` on `s` (as a real number, meaningful when `u` is ess. bounded). -/
def essSupOn {d : ℕ} (u : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) : ℝ :=
  sInf {M : ℝ | ∀ᵐ x ∂(volume.restrict s), u x ≤ M}

/-- Essential infimum of `u` on `s` (as a real number, meaningful when `u` is ess. bounded). -/
def essInfOn {d : ℕ} (u : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) : ℝ :=
  sSup {m : ℝ | ∀ᵐ x ∂(volume.restrict s), m ≤ u x}

/-- Essential oscillation `essSup_s u - essInf_s u`. -/
def essOsc {d : ℕ} (u : (Fin d → ℝ) → ℝ) (s : Set (Fin d → ℝ)) : ℝ :=
  essSupOn u s - essInfOn u s

lemma ae_le_essSupOn {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)}
    (hbd : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict s), u x ≤ M)
    (hpos : 0 < volume s) :
    ∀ᵐ x ∂(volume.restrict s), u x ≤ essSupOn u s := by
  have hne : {M : ℝ | ∀ᵐ x ∂(volume.restrict s), u x ≤ M}.Nonempty := hbd
  have hbb : BddBelow {M : ℝ | ∀ᵐ x ∂(volume.restrict s), u x ≤ M} := by
    by_contra hnot
    have : ∀ k : ℕ, ∃ M : ℝ, M < -(k : ℝ) ∧ ∀ᵐ x ∂(volume.restrict s), u x ≤ M := fun k ↦ by
      by_contra h; push Not at h
      exact hnot ⟨-(k : ℝ), fun M hM ↦ le_of_not_gt fun hlt ↦
        h M hlt (Eventually.mono hM fun _ hx ↦ not_lt_of_ge hx)⟩
    choose M hM_lt hM_ae using this
    have hall : ∀ᵐ x ∂(volume.restrict s), ∀ k : ℕ, u x ≤ -(k : ℝ) := by
      filter_upwards [ae_all_iff.mpr hM_ae] with x hx k; exact (hx k).trans (hM_lt k).le
    have hnone : ∀ x : ℝ, ¬ ∀ k : ℕ, x ≤ -(k : ℝ) := fun x hx ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (-x); linarith [hx k]
    have hzero : volume s = 0 := by
      have : ∀ᵐ x ∂(volume.restrict s), False := by
        filter_upwards [hall] with x hx; exact hnone (u x) hx
      simpa using this
    exact hpos.ne' hzero
  have hseq : ∀ k : ℕ, ∃ M ∈ {M : ℝ | ∀ᵐ x ∂(volume.restrict s), u x ≤ M},
      M < essSupOn u s + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    unfold essSupOn
    exact exists_lt_of_csInf_lt hne (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)])
  choose M hM_ae hM_lt using hseq
  filter_upwards [ae_all_iff.mpr hM_ae] with x hx
  by_contra hgt; push Not at hgt
  obtain ⟨k, hk⟩ := exists_nat_gt (u x - essSupOn u s)⁻¹
  have hinv : ((k : ℝ) + 1)⁻¹ < u x - essSupOn u s := by
    have hp : 0 < u x - essSupOn u s := by linarith
    exact (inv_lt_comm₀ (by positivity) hp).mpr (by linarith)
  linarith [hx k, hM_lt k]

lemma essInfOn_le_ae {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)}
    (hbd : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict s), m ≤ u x)
    (hpos : 0 < volume s) :
    ∀ᵐ x ∂(volume.restrict s), essInfOn u s ≤ u x := by
  have hneg_bd : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict s), (-u) x ≤ M :=
    let ⟨m, hm⟩ := hbd
    ⟨-m, hm.mono fun x hx ↦ neg_le_neg hx⟩
  have h := ae_le_essSupOn hneg_bd hpos
  have heq : essInfOn u s = -essSupOn (-u) s := by
    unfold essInfOn essSupOn
    have hset : {m : ℝ | ∀ᵐ x ∂(volume.restrict s), m ≤ u x} =
        -{M : ℝ | ∀ᵐ x ∂(volume.restrict s), (-u) x ≤ M} := by
      ext t; constructor
      · intro ht; exact Eventually.mono (show ∀ᵐ x ∂(volume.restrict s), t ≤ u x from ht)
          fun x hx ↦ by dsimp [Pi.neg_apply]; linarith
      · intro ht; exact Eventually.mono (show ∀ᵐ x ∂(volume.restrict s), -u x ≤ -t from ht)
          fun x hx ↦ by linarith
    rw [hset, Real.sSup_neg]
  rw [heq]
  exact h.mono fun x hx ↦ by dsimp at hx; linarith

lemma essSupOn_le_of_ae {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)} {M : ℝ}
    (hbb : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict s), m ≤ u x)
    (hpos : 0 < volume s)
    (hM : ∀ᵐ x ∂(volume.restrict s), u x ≤ M) :
    essSupOn u s ≤ M := by
  obtain ⟨m, hm⟩ := hbb
  have hlow : BddBelow {K : ℝ | ∀ᵐ x ∂(volume.restrict s), u x ≤ K} := ⟨m, fun K hK ↦ by
    by_contra hlt; push Not at hlt
    have hf : ∀ᵐ x ∂(volume.restrict s), False := by
      filter_upwards [hm, hK] with x h1 h2; linarith
    exact hpos.ne' (by simpa using hf)⟩
  exact csInf_le hlow hM

lemma le_essInfOn_of_ae {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)} {m : ℝ}
    (hba : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict s), u x ≤ M)
    (hpos : 0 < volume s)
    (hm : ∀ᵐ x ∂(volume.restrict s), m ≤ u x) :
    m ≤ essInfOn u s := by
  obtain ⟨M, hM⟩ := hba
  have hup : BddAbove {k : ℝ | ∀ᵐ x ∂(volume.restrict s), k ≤ u x} := ⟨M, fun k hk ↦ by
    by_contra hgt; push Not at hgt
    have hf : ∀ᵐ x ∂(volume.restrict s), False := by
      filter_upwards [hk, hM] with x h1 h2; linarith
    exact hpos.ne' (by simpa using hf)⟩
  exact le_csSup hup hm

lemma essInfOn_le_essSupOn {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)}
    (hba : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict s), u x ≤ M)
    (hbb : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict s), m ≤ u x)
    (hpos : 0 < volume s) :
    essInfOn u s ≤ essSupOn u s := by
  by_contra hgt; push Not at hgt
  have hf : ∀ᵐ x ∂(volume.restrict s), False := by
    filter_upwards [ae_le_essSupOn hba hpos, essInfOn_le_ae hbb hpos] with x h1 h2; linarith
  exact hpos.ne' (by simpa using hf)

lemma essOsc_nonneg {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s : Set (Fin d → ℝ)}
    (hba : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict s), u x ≤ M)
    (hbb : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict s), m ≤ u x)
    (hpos : 0 < volume s) :
    0 ≤ essOsc u s :=
  sub_nonneg.mpr (essInfOn_le_essSupOn hba hbb hpos)

lemma essSupOn_mono_set {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s t : Set (Fin d → ℝ)}
    (hst : s ⊆ t) (hba : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict t), u x ≤ M)
    (hbb : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict s), m ≤ u x)
    (hpos_s : 0 < volume s) :
    essSupOn u s ≤ essSupOn u t := by
  have hpos_t : 0 < volume t := lt_of_lt_of_le hpos_s (measure_mono hst)
  exact essSupOn_le_of_ae hbb hpos_s (ae_restrict_of_ae_restrict_of_subset hst
    (ae_le_essSupOn hba hpos_t))

lemma essInfOn_anti_set {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s t : Set (Fin d → ℝ)}
    (hst : s ⊆ t) (hba : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict s), u x ≤ M)
    (hbb : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict t), m ≤ u x)
    (hpos_s : 0 < volume s) :
    essInfOn u t ≤ essInfOn u s := by
  have hpos_t : 0 < volume t := lt_of_lt_of_le hpos_s (measure_mono hst)
  exact le_essInfOn_of_ae hba hpos_s (ae_restrict_of_ae_restrict_of_subset hst
    (essInfOn_le_ae hbb hpos_t))

lemma essOsc_mono_set {d : ℕ} {u : (Fin d → ℝ) → ℝ} {s t : Set (Fin d → ℝ)}
    (hst : s ⊆ t) (hba : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict t), u x ≤ M)
    (hbb : ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict t), m ≤ u x)
    (hpos_s : 0 < volume s) :
    essOsc u s ≤ essOsc u t := by
  have hbas : ∃ M, ∀ᵐ x ∂(volume.restrict s), u x ≤ M :=
    let ⟨M, hM⟩ := hba; ⟨M, ae_restrict_of_ae_restrict_of_subset hst hM⟩
  have hbbs : ∃ m, ∀ᵐ x ∂(volume.restrict s), m ≤ u x :=
    let ⟨m, hm⟩ := hbb; ⟨m, ae_restrict_of_ae_restrict_of_subset hst hm⟩
  exact sub_le_sub (essSupOn_mono_set hst hba hbbs hpos_s) (essInfOn_anti_set hst hbas hbb hpos_s)

/-! ### Local Sobolev space `W^{1,2}_loc(Ω)` and weak elliptic solutions -/

/-- Local Sobolev space `W^{1,2}_loc(Ω)` with explicit weak gradient `g`:
`u, g_i ∈ L²_loc(Ω)` and `∫ u ∂_i φ = -∫ g_i φ` for all `φ ∈ C_c¹(Ω)`. -/
structure IsWeakGradLoc {d : ℕ} (Ω : Set (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop where
  u_meas : AEStronglyMeasurable u (volume.restrict Ω)
  g_meas : ∀ i : Fin d, AEStronglyMeasurable (fun x ↦ g x i) (volume.restrict Ω)
  u_loc_l2 : ∀ K ⊆ Ω, IsCompact K → IntegrableOn (fun x ↦ (u x) ^ 2) K volume
  g_loc_l2 : ∀ i : Fin d, ∀ K ⊆ Ω, IsCompact K → IntegrableOn (fun x ↦ (g x i) ^ 2) K volume
  weak_eq : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin d, ∫ x, u x * partialDeriv φ i x = -∫ x, g x i * φ x

/-- Weak solution `u ∈ W^{1,2}_loc(Ω)` of the divergence-form elliptic equation
`-div(A ∇u) = 0` on `Ω` (Gilbarg–Trudinger 2001, §8.1 eq. (8.4)). -/
def IsWeakEllipticSol {d : ℕ} (Ω : Set (Fin d → ℝ))
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  IsWeakGradLoc Ω u g ∧
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, dotProduct (A x *ᵥ g x) (gradVec φ x) = 0

lemma integrableOn_of_sq_integrableOn {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f : (Fin d → ℝ) → ℝ} (hm : AEStronglyMeasurable f (volume.restrict K))
    (hsq : IntegrableOn (fun x ↦ (f x) ^ 2) K volume) :
    IntegrableOn f K volume := by
  have hdom : IntegrableOn (fun x ↦ 1 + (f x) ^ 2) K volume :=
    (integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne).add hsq
  refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]

private lemma memLp_two_iff_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ Integrable (fun x ↦ (f x) ^ 2) μ := by
  have heq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ‖(f x) ^ 2‖ₑ ∂μ :=
    lintegral_congr fun x ↦ by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal (sq_nonneg _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  constructor
  · intro h
    refine ⟨hf.pow 2, ?_⟩
    have hpow := h.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf] at hpow
    simp only [ENNReal.toReal_ofNat, one_div] at hpow
    rw [HasFiniteIntegral, ← heq]
    by_contra htop; push Not at htop
    have := eq_top_iff.mpr htop
    rw [this, ENNReal.top_rpow_of_pos (by norm_num)] at hpow
    exact lt_irrefl ⊤ hpow
  · intro h
    change eLpNorm f 2 μ < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by rw [heq]; exact h.hasFiniteIntegral.ne)

lemma IsWeakGradLoc.u_memLp_on {d : ℕ} {Ω K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    MemLp u 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq (hu.u_meas.mono_set hKΩ)).mpr (hu.u_loc_l2 K hKΩ hK)

lemma IsWeakGradLoc.g_memLp_on {d : ℕ} {Ω K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (hKΩ : K ⊆ Ω) (hK : IsCompact K) (i : Fin d) :
    MemLp (fun x ↦ g x i) 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq ((hu.g_meas i).mono_set hKΩ)).mpr (hu.g_loc_l2 i K hKΩ hK)

lemma IsWeakGradLoc.u_loc_l1 {d : ℕ} {Ω K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    IntegrableOn u K volume :=
  integrableOn_of_sq_integrableOn hK (hu.u_meas.mono_set hKΩ) (hu.u_loc_l2 K hKΩ hK)

lemma IsWeakGradLoc.g_loc_l1 {d : ℕ} {Ω K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (hKΩ : K ⊆ Ω) (hK : IsCompact K) (i : Fin d) :
    IntegrableOn (fun x ↦ g x i) K volume :=
  integrableOn_of_sq_integrableOn hK ((hu.g_meas i).mono_set hKΩ) (hu.g_loc_l2 i K hKΩ hK)

lemma IsWeakGradLoc.mono {d : ℕ} {Ω₁ Ω₂ : Set (Fin d → ℝ)} (hsub : Ω₁ ⊆ Ω₂)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω₂ u g) : IsWeakGradLoc Ω₁ u g where
  u_meas := hu.u_meas.mono_set hsub
  g_meas i := (hu.g_meas i).mono_set hsub
  u_loc_l2 K hKΩ hK := hu.u_loc_l2 K (hKΩ.trans hsub) hK
  g_loc_l2 i K hKΩ hK := hu.g_loc_l2 i K (hKΩ.trans hsub) hK
  weak_eq φ h1 h2 h3 i := hu.weak_eq φ h1 h2 (h3.trans hsub) i

lemma IsWeakEllipticSol.mono {d : ℕ} {Ω₁ Ω₂ : Set (Fin d → ℝ)} (hsub : Ω₁ ⊆ Ω₂)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Ω₂ A u g) : IsWeakEllipticSol Ω₁ A u g :=
  ⟨hu.1.mono hsub, fun φ h1 h2 h3 ↦ hu.2 φ h1 h2 (h3.trans hsub)⟩

lemma IsWeakGradLoc.neg {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) : IsWeakGradLoc Ω (-u) (fun x ↦ -g x) where
  u_meas := hu.u_meas.neg
  g_meas i := (hu.g_meas i).neg
  u_loc_l2 K hKΩ hK := by simpa [Pi.neg_apply] using hu.u_loc_l2 K hKΩ hK
  g_loc_l2 i K hKΩ hK := by simpa [Pi.neg_apply] using hu.g_loc_l2 i K hKΩ hK
  weak_eq φ h1 h2 h3 i := by
    have h := hu.weak_eq φ h1 h2 h3 i
    simp only [Pi.neg_apply, neg_mul, integral_neg, h, neg_neg]

lemma integral_partialDeriv_eq_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) (i : Fin d) :
    ∫ x, partialDeriv f i x = 0 := by
  have hcoord : ∀ x : Fin d → ℝ,
      partialDeriv f i x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := fun x ↦ by
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]; intro j
      by_cases hj : j = i
      · subst hj; simpa [Function.update_self] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using
          hasDerivAt_const (x i) (x j)
    have hf_upd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      simpa only [Function.update_eq_self] using (hf.differentiable (by decide) x).hasFDerivAt
    have hcomp := hf_upd.comp_hasDerivAt (x i) hupd
    unfold partialDeriv
    simpa [Function.comp_def, Function.update_eq_self] using hcomp.deriv.symm
  rcases d with _ | m
  · exact Fin.elim0 i
  · let eqv : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hmp' : MeasurePreserving eqv volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have hupd_eq : ∀ (t : ℝ) (y : Fin m → ℝ),
        Function.update (i.insertNth (α := fun _ ↦ ℝ) t y) i =
          fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y := fun t y ↦
      funext fun s ↦ by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp
    have hpd_int : Integrable (fun x ↦ partialDeriv f i x) volume :=
      (continuous_partialDeriv hf i).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx ↦ by
          by_contra hnot
          have hf0 : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot (tsupport_fderiv_subset ℝ hm)
          exact hx (by simp [partialDeriv, hf0]))
    have hpd_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        partialDeriv f i (eqv.symm p)) (volume.prod volume) :=
      hmp'.symm.integrable_comp_of_integrable hpd_int
    rw [← hmp'.symm.integral_comp' (g := fun x ↦ partialDeriv f i x),
      integral_prod_symm _ hpd_prod]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    let ψ : ℝ → ℝ := fun t ↦ f (i.insertNth t y)
    have hψ_deriv : ∀ t : ℝ, deriv ψ t = partialDeriv f i (eqv.symm (t, y)) := fun t ↦ by
      change deriv ψ t = partialDeriv f i (i.insertNth t y)
      rw [hcoord (i.insertNth t y), hupd_eq t y, Fin.insertNth_apply_same]
    have hψ_c1 : ContDiff ℝ 1 ψ := hf.comp (contDiff_pi.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [Fin.insertNth_apply_same]
        exact contDiff_id
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using contDiff_const)
    obtain ⟨M, hM⟩ := hf_cs.isCompact.exists_bound_of_continuousOn
      (continuous_apply i).continuousOn
    have hψ_z : ∀ t : ℝ, max M 0 + 1 ≤ |t| → ψ t = 0 := fun t ht ↦ by
      by_contra hne
      have hb := hM (i.insertNth t y) (subset_tsupport f hne)
      simp only [Fin.insertNth_apply_same, Real.norm_eq_abs] at hb
      linarith [le_max_left M 0]
    have hR_pos : 0 < max M 0 + 1 := by positivity
    simp_rw [← hψ_deriv]
    have heq_int : ∫ t : ℝ, deriv ψ t =
        ∫ t in (-(max M 0 + 1))..(max M 0 + 1), deriv ψ t := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        have habs : max M 0 + 1 < |t| := by
          rw [Set.mem_Icc, not_and_or] at ht
          rcases ht with h | h <;> linarith [neg_le_abs t, le_abs_self t]
        have hnh : ψ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
          (Ioo_mem_nhds (by linarith : t - (|t| - (max M 0 + 1)) < t)
            (by linarith : t < t + (|t| - (max M 0 + 1)))) fun s hs ↦
            hψ_z s (by
              have hdt : |s - t| < |t| - (max M 0 + 1) :=
                abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
              linarith [abs_sub_abs_le_abs_sub t s, abs_sub_comm t s])
        rw [hnh.deriv_eq]; simp).symm
    rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hψ_c1.differentiable one_ne_zero t).hasDerivAt)
      ((hψ_c1.continuous_deriv le_rfl).intervalIntegrable (μ := volume) _ _),
      hψ_z _ (by rw [abs_of_pos hR_pos]),
      hψ_z _ (by rw [abs_neg, abs_of_pos hR_pos]),
      sub_self]
    rfl

lemma IsWeakGradLoc.add_const {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (c : ℝ) : IsWeakGradLoc Ω (fun x ↦ u x + c) g where
  u_meas := hu.u_meas.add aestronglyMeasurable_const
  g_meas := hu.g_meas
  u_loc_l2 K hKΩ hK := by
    have hdom : IntegrableOn (fun x ↦ 2 * (u x) ^ 2 + 2 * c ^ 2) K volume :=
      ((hu.u_loc_l2 K hKΩ hK).const_mul 2).add (integrableOn_const hK.measure_lt_top.ne)
    refine hdom.mono' ((hu.u_meas.mono_set hKΩ).add aestronglyMeasurable_const |>.pow 2)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u x - c)]
  g_loc_l2 := hu.g_loc_l2
  weak_eq φ h1 h2 h3 i := by
    have hint1 : Integrable (fun x ↦ u x * partialDeriv φ i x) volume := by
      have hK := h2.isCompact
      have hcs : ∀ x ∉ tsupport φ, partialDeriv φ i x = 0 := fun x hx ↦ by
        have hf0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (tsupport_fderiv_subset ℝ hm)
        unfold partialDeriv; rw [hf0]; simp
      rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)
        (fun x hx ↦ by by_contra h; exact hx (by simp [hcs x h]))]
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (continuous_partialDeriv h1 i).continuousOn
      refine ((hu.u_loc_l1 h3 hK).abs.mul_const (max M 0)).mono'
        ((hu.u_meas.mono_set h3).mul (continuous_partialDeriv h1 i).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ tsupport φ
      · have := hM x hx; rw [Real.norm_eq_abs] at this
        have hle : |partialDeriv φ i x| ≤ max M 0 := this.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      · rw [hcs x hx, abs_zero, mul_zero]
        exact mul_nonneg (abs_nonneg _) (le_max_right _ _)
    have hint2 : Integrable (fun x ↦ c * partialDeriv φ i x) volume :=
      (continuous_const.mul (continuous_partialDeriv h1 i)).integrable_of_hasCompactSupport
        (by
          refine HasCompactSupport.of_support_subset_isCompact h2.isCompact fun x hx ↦ ?_
          by_contra hnot
          have hf0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot (tsupport_fderiv_subset ℝ hm)
          exact hx (by simp [partialDeriv, hf0]))
    have hzero : ∫ x, partialDeriv φ i x = 0 := integral_partialDeriv_eq_zero h1 h2 i
    simp_rw [add_mul]; rw [integral_add hint1 hint2, integral_const_mul, hzero, mul_zero, add_zero]
    exact hu.weak_eq φ h1 h2 h3 i

lemma IsWeakEllipticSol.neg {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g) : IsWeakEllipticSol Ω A (-u) (fun x ↦ -g x) :=
  ⟨hu.1.neg, fun φ h1 h2 h3 ↦ by
    simp only [Matrix.mulVec_neg, neg_dotProduct, integral_neg, hu.2 φ h1 h2 h3, neg_zero]⟩

lemma IsWeakEllipticSol.add_const {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g) (c : ℝ) :
    IsWeakEllipticSol Ω A (fun x ↦ u x + c) g :=
  ⟨hu.1.add_const c, hu.2⟩

/-- Any `ContDiff ℝ 1` function is automatically in `W^{1,2}_loc(Ω)` with its classical gradient. -/
lemma isWeakGradLoc_of_contDiff {d : ℕ} (Ω : Set (Fin d → ℝ))
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    IsWeakGradLoc Ω u (gradVec u) where
  u_meas := hu.continuous.aestronglyMeasurable
  g_meas i := (continuous_partialDeriv hu i).aestronglyMeasurable
  u_loc_l2 K _ hK := (hu.continuous.pow 2).continuousOn.integrableOn_compact hK
  g_loc_l2 i K _ hK := ((continuous_partialDeriv hu i).pow 2).continuousOn.integrableOn_compact hK
  weak_eq φ hφ hφ_cs _ i := by
    have hprod_c1 : ContDiff ℝ 1 (fun x ↦ u x * φ x) := hu.mul hφ
    have hprod_cs : HasCompactSupport (fun x ↦ u x * φ x) := hφ_cs.mul_left
    have hzero : ∫ x, partialDeriv (fun y ↦ u y * φ y) i x = 0 :=
      integral_partialDeriv_eq_zero hprod_c1 hprod_cs i
    have hsplit : (fun x ↦ partialDeriv (fun y ↦ u y * φ y) i x) =
        fun x ↦ u x * partialDeriv φ i x + gradVec u x i * φ x :=
      funext fun x ↦ by rw [partialDeriv_mul hu hφ i x]; dsimp [gradVec]; ring
    have hi1 : Integrable (fun x ↦ u x * partialDeriv φ i x) volume :=
      (hu.continuous.mul (continuous_partialDeriv hφ i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ by
          by_contra hnot
          have hf0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hnot (tsupport_fderiv_subset ℝ hm)
          exact hx (by simp [partialDeriv, hf0]))
    have hi2 : Integrable (fun x ↦ gradVec u x i * φ x) volume :=
      ((continuous_partialDeriv hu i).mul hφ.continuous).integrable_of_hasCompactSupport
        hφ_cs.mul_left
    rw [hsplit, integral_add hi1 hi2] at hzero
    linarith

/-- Any `ContDiff ℝ 1` solution of `-div(A ∇u) = 0` on `Ω` is a weak elliptic solution. -/
lemma isWeakEllipticSol_of_contDiff {d : ℕ} (Ω : Set (Fin d → ℝ))
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u)
    (hsol : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    IsWeakEllipticSol Ω A u (gradVec u) :=
  ⟨isWeakGradLoc_of_contDiff Ω hu, hsol⟩

lemma weak_sol_all_of_nonneg {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g)
    (hsol_nn : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ g x) (gradVec φ x) = 0) :
    IsWeakEllipticSol Ω A u g := by
  refine ⟨hu, fun φ hφ hφ_cs hφ_sub ↦ ?_⟩
  -- Build a nonnegative `C¹` bump `η` supported in `Ω` equal to `1` on `tsupport φ`.
  have hex : ∀ x ∈ tsupport φ, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ Ω := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x (hφ_sub hx)
    exact ⟨r / 2, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hex
  classical
  obtain ⟨S, hS_cov⟩ := hφ_cs.isCompact.elim_finite_subcover
    (fun x : Fin d → ℝ ↦ if hx : x ∈ tsupport φ then Metric.ball x (r x hx / 2) else ∅)
    (fun x ↦ by by_cases hx : x ∈ tsupport φ <;> simp [hx, Metric.isOpen_ball])
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, by
      simp only [hx, ↓reduceDIte]; exact Metric.mem_ball_self (half_pos (hr_pos x hx))⟩)
  let raw : (Fin d → ℝ) → ℝ := fun y ↦
    ∑ x ∈ S, if hx : x ∈ tsupport φ then
      (⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩ :
        ContDiffBump x) y
    else 0
  have hraw_c1 : ContDiff ℝ 1 raw := ContDiff.sum fun x _ ↦ by
    split_ifs with hx
    · exact (⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩ :
        ContDiffBump x).contDiff (n := 1)
    · exact contDiff_const
  have hraw_cs : HasCompactSupport raw := by
    refine HasCompactSupport.of_support_subset_isCompact
      (S.isCompact_biUnion (f := fun x ↦ if hx : x ∈ tsupport φ then
          Metric.closedBall x (r x hx) else ∅) fun x _ ↦ by
        by_cases hx : x ∈ tsupport φ
        · rw [dite_eq_left hx]; exact isCompact_closedBall x (r x hx)
        · rw [dite_eq_right hx]; exact isCompact_empty)
      fun y hy ↦ ?_
    by_contra hnot
    refine hy (Finset.sum_eq_zero fun x hxS ↦ ?_)
    split_ifs with hx
    · let b : ContDiffBump x :=
        ⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩
      have hyn : y ∉ Metric.closedBall x (r x hx) := fun hm ↦
        hnot (Set.mem_biUnion hxS (by simp [hx, hm]))
      exact image_eq_zero_of_notMem_tsupport (f := b) (by simpa [b.tsupport_eq] using hyn)
    · rfl
  have hraw_sub : tsupport raw ⊆ Ω := by
    refine (closure_minimal (fun y hy ↦ ?_)
      (S.isCompact_biUnion (f := fun x ↦ if hx : x ∈ tsupport φ then
          Metric.closedBall x (r x hx) else ∅) fun x _ ↦ by
        by_cases hx : x ∈ tsupport φ
        · rw [dite_eq_left hx]; exact isCompact_closedBall x (r x hx)
        · rw [dite_eq_right hx]; exact isCompact_empty).isClosed).trans
      fun y hy ↦ ?_
    · by_contra hnot
      refine hy (Finset.sum_eq_zero fun x hxS ↦ ?_)
      split_ifs with hx
      · let b : ContDiffBump x :=
          ⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩
        have hyn : y ∉ Metric.closedBall x (r x hx) := fun hm ↦
          hnot (Set.mem_biUnion hxS (by simp [hx, hm]))
        exact image_eq_zero_of_notMem_tsupport (f := b) (by simpa [b.tsupport_eq] using hyn)
      · rfl
    · obtain ⟨x, hxS, hxy⟩ := Set.mem_iUnion₂.mp hy
      split_ifs at hxy with hx
      · exact hr_sub x hx hxy
      · exact hxy.elim
  have hraw_nn : ∀ y, 0 ≤ raw y := fun y ↦ Finset.sum_nonneg fun x _ ↦ by
    split_ifs with hx
    · exact (⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩ :
        ContDiffBump x).nonneg
    · exact le_rfl
  have hraw_ge1 : ∀ y ∈ tsupport φ, 1 ≤ raw y := fun y hy ↦ by
    obtain ⟨x, hxS, hxy⟩ := Set.mem_iUnion₂.mp (hS_cov hy)
    split_ifs at hxy with hx
    · have h1 : (1 : ℝ) ≤
          (if hx' : x ∈ tsupport φ then
            (⟨r x hx' / 2, r x hx', by linarith [hr_pos x hx'], by linarith [hr_pos x hx']⟩ :
              ContDiffBump x) y
          else 0) := by
        rw [dite_eq_left hx]
        have := (⟨r x hx / 2, r x hx, by linarith [hr_pos x hx], by linarith [hr_pos x hx]⟩ :
          ContDiffBump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hxy)
        linarith
      exact h1.trans (Finset.single_le_sum
        (f := fun z ↦ if hz : z ∈ tsupport φ then
          (⟨r z hz / 2, r z hz, by linarith [hr_pos z hz], by linarith [hr_pos z hz]⟩ :
            ContDiffBump z) y else 0)
        (fun z _ ↦ by
          split_ifs with hz
          · exact (⟨r z hz / 2, r z hz, by linarith [hr_pos z hz], by linarith [hr_pos z hz]⟩ :
              ContDiffBump z).nonneg
          · exact le_rfl) hxS)
    · exact hxy.elim
  obtain ⟨M, hM⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  set C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hφ_bd : ∀ y, |φ y| ≤ C * raw y := fun y ↦ by
    by_cases hy : y ∈ tsupport φ
    · have hb := hM y hy; rw [Real.norm_eq_abs] at hb
      calc |φ y| ≤ C := hb.trans (le_max_left _ _)
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * raw y := mul_le_mul_of_nonneg_left (hraw_ge1 y hy) hC_nn
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
      exact mul_nonneg hC_nn (hraw_nn y)
  let ψ₁ : (Fin d → ℝ) → ℝ := fun y ↦ φ y + C * raw y
  let ψ₂ : (Fin d → ℝ) → ℝ := fun y ↦ C * raw y
  have hψ₁_nn : ∀ y, 0 ≤ ψ₁ y := fun y ↦ by
    dsimp [ψ₁]; linarith [(abs_le.mp (hφ_bd y)).1]
  have hψ₂_nn : ∀ y, 0 ≤ ψ₂ y := fun y ↦ mul_nonneg hC_nn (hraw_nn y)
  have hψ₁_c1 : ContDiff ℝ 1 ψ₁ := hφ.add (contDiff_const.mul hraw_c1)
  have hψ₂_c1 : ContDiff ℝ 1 ψ₂ := contDiff_const.mul hraw_c1
  have hψ₁_cs : HasCompactSupport ψ₁ := hφ_cs.add (hraw_cs.mul_left)
  have hψ₂_cs : HasCompactSupport ψ₂ := hraw_cs.mul_left
  have hψ₁_sub : tsupport ψ₁ ⊆ Ω := (tsupport_add φ (fun y ↦ C * raw y)).trans
    (union_subset hφ_sub ((tsupport_mul_subset_right (f := fun _ ↦ C) (g := raw)).trans hraw_sub))
  have hψ₂_sub : tsupport ψ₂ ⊆ Ω :=
    (tsupport_mul_subset_right (f := fun _ ↦ C) (g := raw)).trans hraw_sub
  have hint_fn : ∀ ψ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → Integrable (fun x ↦ dotProduct (A x *ᵥ g x) (gradVec ψ x)) volume :=
    fun ψ h1 h2 h3 ↦ by
      have hK := h2.isCompact
      have hcs : ∀ x ∉ tsupport ψ, gradVec ψ x = 0 := fun x hx ↦ by
        ext i; unfold gradVec partialDeriv
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
      rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)
        (fun x hx ↦ by by_contra h; exact hx (by simp [hcs x h]))]
      have hm : AEStronglyMeasurable (fun x ↦ dotProduct (A x *ᵥ g x) (gradVec ψ x))
          (volume.restrict (tsupport ψ)) := by
        refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_)
        have h1m : AEStronglyMeasurable (fun x ↦ (A x *ᵥ g x) i)
            (volume.restrict (tsupport ψ)) :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((hA_meas i j).aestronglyMeasurable.mono_set h3).mul ((hu.g_meas j).mono_set h3)
        exact h1m.mul (continuous_partialDeriv h1 i).aestronglyMeasurable
      have hG_int : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ψ) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦ hu.g_loc_l2 i (tsupport ψ) h3 hK
      have hP_int : IntegrableOn (fun x ↦ euclNormSq (gradVec ψ x)) (tsupport ψ) volume :=
        (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_partialDeriv h1 i).pow 2).continuousOn.integrableOn_compact hK
      refine ((hG_int.const_mul Lam).add (hP_int.const_mul Lam)).mono' hm
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
      rw [Real.norm_eq_abs]
      have hdot := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (h3 hx) _) x (g x) (gradVec ψ x)
      have hy : 2 * Real.sqrt (euclNormSq (g x)) * Real.sqrt (euclNormSq (gradVec ψ x)) ≤
          euclNormSq (g x) + euclNormSq (gradVec ψ x) := by
        nlinarith [sq_nonneg (Real.sqrt (euclNormSq (g x)) - Real.sqrt (euclNormSq (gradVec ψ x))),
          Real.sq_sqrt (euclNormSq_nonneg (g x)), Real.sq_sqrt (euclNormSq_nonneg (gradVec ψ x))]
      have hnn := add_nonneg (euclNormSq_nonneg (g x)) (euclNormSq_nonneg (gradVec ψ x))
      dsimp only [Pi.add_apply]
      nlinarith [hdot, hy, hLam, hnn]
  have h1 := hsol_nn ψ₁ hψ₁_c1 hψ₁_cs hψ₁_sub hψ₁_nn
  have h2 := hsol_nn ψ₂ hψ₂_c1 hψ₂_cs hψ₂_sub hψ₂_nn
  have hgrad_sub : ∀ x, gradVec φ x = gradVec ψ₁ x - gradVec ψ₂ x := fun x ↦ by
    ext i; dsimp only [gradVec, partialDeriv, ψ₁, ψ₂]
    have hd1 := (hφ.differentiable (by decide) x).hasFDerivAt
    have hd2 := ((hraw_c1.differentiable (by decide) x).hasFDerivAt).const_mul C
    have hd_add : HasFDerivAt ψ₁ (fderiv ℝ φ x + C • fderiv ℝ raw x) x := hd1.add hd2
    change (fderiv ℝ φ x) (Pi.single i 1) =
      (fderiv ℝ ψ₁ x) (Pi.single i 1) - (fderiv ℝ ψ₂ x) (Pi.single i 1)
    rw [hd_add.fderiv, hd2.fderiv]
    simp
  have hrew : (fun x ↦ dotProduct (A x *ᵥ g x) (gradVec φ x)) =
      fun x ↦ dotProduct (A x *ᵥ g x) (gradVec ψ₁ x) - dotProduct (A x *ᵥ g x) (gradVec ψ₂ x) :=
    funext fun x ↦ by rw [hgrad_sub x, dotProduct_sub]
  rw [hrew, integral_sub (hint_fn ψ₁ hψ₁_c1 hψ₁_cs hψ₁_sub) (hint_fn ψ₂ hψ₂_c1 hψ₂_cs hψ₂_sub),
    h1, h2, sub_self]

end Helpers

/-! ## Section 2: Mollification, Weak Gradient Commutation, and `C¹`-Lipschitz Chain Rule -/

section Mollification

/-- Normalized `C^∞` compactly supported mollifier kernel on `Fin d → ℝ`, supported in
`Metric.closedBall 0 ε` (hence in `euclBall 0 (√d * ε)`). -/
def molKernel {d : ℕ} (ε : ℝ) (hε : 0 < ε) : (Fin d → ℝ) → ℝ :=
  (⟨ε / 2, ε, by linarith, by linarith⟩ : ContDiffBump (0 : Fin d → ℝ)).normed volume

/-- Mollification `f_ε(x) = ∫ y, ρ_ε(y) * f(x - y)`. -/
def molConv {d : ℕ} (ε : ℝ) (hε : 0 < ε) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ y, molKernel ε hε y * f (x - y)

lemma molKernel_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (y : Fin d → ℝ) :
    0 ≤ molKernel (d := d) ε hε y := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  exact ContDiffBump.nonneg_normed b y

lemma molKernel_integral_eq_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ y, molKernel (d := d) ε hε y = 1 := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  exact ContDiffBump.integral_normed (μ := volume) b

lemma molKernel_contDiff {d : ℕ} {ε : ℝ} (hε : 0 < ε) (k : ℕ∞) :
    ContDiff ℝ k (molKernel (d := d) ε hε) := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  exact ContDiffBump.contDiff_normed (μ := volume) b

lemma molKernel_hasCompactSupport {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (molKernel (d := d) ε hε) := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  exact ContDiffBump.hasCompactSupport_normed (μ := volume) b

lemma molKernel_eq_zero_of_norm_ge {d : ℕ} {ε : ℝ} (hε : 0 < ε) {y : Fin d → ℝ}
    (hy : ε ≤ ‖y‖) : molKernel (d := d) ε hε y = 0 := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  change b.normed volume y = 0
  rw [b.normed_def, b.zero_of_le_dist (by simpa [dist_zero_right] using hy), zero_div]

lemma molKernel_tsupport_subset {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (molKernel (d := d) ε hε) ⊆ Metric.closedBall 0 ε := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  change tsupport (b.normed volume) ⊆ Metric.closedBall 0 ε
  rw [ContDiffBump.tsupport_normed_eq (μ := volume) b]

lemma molKernel_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (molKernel (d := d) ε hε) volume := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  exact ContDiffBump.integrable_normed (μ := volume) b

lemma molConv_eq_convolution {d : ℕ} {ε : ℝ} (hε : 0 < ε) (f : (Fin d → ℝ) → ℝ) :
    molConv ε hε f =
      convolution (molKernel ε hε) f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x; unfold molConv convolution; simp

lemma molConv_contDiff {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : (Fin d → ℝ) → ℝ}
    (hf : LocallyIntegrable f volume) : ContDiff ℝ 1 (molConv ε hε f) := by
  rw [molConv_eq_convolution]
  exact (molKernel_hasCompactSupport (d := d) hε).contDiff_convolution_left _
    (molKernel_contDiff (d := d) hε 1) hf

lemma molConv_eq_sub_integral {d : ℕ} {ε : ℝ} (hε : 0 < ε) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    molConv ε hε f x = ∫ z, molKernel ε hε (x - z) * f z := by
  unfold molConv
  have := integral_sub_left_eq_self (fun z ↦ molKernel ε hε (x - z) * f z) volume x
  simpa only [sub_sub_cancel] using this

lemma partialDeriv_molConv_left {d : ℕ} {ε : ℝ} (hε : 0 < ε) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f volume) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (molConv ε hε f) i x =
      ∫ z, partialDeriv (fun w ↦ molKernel ε hε (w - z)) i x * f z := by
  have hρ1 : ContDiff ℝ 1 (molKernel (d := d) ε hε) := molKernel_contDiff (d := d) hε 1
  have hρcs : HasCompactSupport (molKernel (d := d) ε hε) := molKernel_hasCompactSupport (d := d) hε
  obtain ⟨M, hM⟩ := hρcs.isCompact.exists_bound_of_continuousOn
    (hρ1.continuous_fderiv one_ne_zero).continuousOn
  have hfderiv_bd : ∀ w : Fin d → ℝ, ‖fderiv ℝ (molKernel ε hε) w‖ ≤ max M 0 := fun w ↦ by
    by_cases hw : w ∈ tsupport (molKernel ε hε)
    · exact (hM w hw).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hw (tsupport_fderiv_subset ℝ hm)), norm_zero]
      exact le_max_right _ _
  let F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun w z ↦ molKernel ε hε (w - z) * f z
  let F' : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun w z ↦
    (fderiv ℝ (molKernel ε hε) (w - z)).smulRight (1 : ℝ) |>.comp
      (ContinuousLinearMap.id ℝ (Fin d → ℝ))
  let F'_act : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun w z ↦
    f z • fderiv ℝ (molKernel ε hε) (w - z)
  have hF_meas : ∀ᶠ w in 𝓝 x, AEStronglyMeasurable (F w) volume :=
    Eventually.of_forall fun w ↦
      ((hρ1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    obtain ⟨B, hB⟩ := hρcs.isCompact.exists_bound_of_continuousOn hρ1.continuous.continuousOn
    refine (hf.norm.const_mul (max B 0)).mono'
      (((hρ1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul]
    have hb : ‖molKernel ε hε (x - z)‖ ≤ max B 0 := by
      by_cases hw : x - z ∈ tsupport (molKernel ε hε)
      · exact (hB _ hw).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact le_max_right _ _
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F'_act x) volume :=
    hf.aestronglyMeasurable.smul
      (((hρ1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hF'_bd : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball x 1, ‖F'_act w z‖ ≤ max M 0 * ‖f z‖ :=
    Eventually.of_forall fun z w _ ↦ by
      dsimp only [F'_act]; rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfderiv_bd (w - z)) (norm_nonneg _)
  have hdiff : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball x 1, HasFDerivAt (F · z) (F'_act w z) w :=
    Eventually.of_forall fun z w _ ↦ by
      have h1 : HasFDerivAt (fun y ↦ molKernel ε hε (y - z))
          (fderiv ℝ (molKernel ε hε) (w - z)) w := by
        have hc := (hρ1.differentiable one_ne_zero (w - z)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const z)
        simpa [Function.comp_def] using hc
      simpa [F, F'_act] using h1.mul_const (f z)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x one_pos)
    hF_meas hF_int hF'_meas hF'_bd (hf.norm.const_mul (max M 0)) hdiff
  have heq_mol : molConv ε hε f = fun w ↦ ∫ z, F w z :=
    funext fun w ↦ molConv_eq_sub_integral hε f w
  have hF'_int : Integrable (F'_act x) volume := by
    refine (hf.norm.const_mul (max M 0)).mono' hF'_meas (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F'_act]; rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfderiv_bd (x - z)) (norm_nonneg _)
  unfold partialDeriv
  rw [heq_mol, hres.fderiv, ContinuousLinearMap.integral_apply hF'_int]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have h1 : HasFDerivAt (fun y ↦ molKernel ε hε (y - z))
      (fderiv ℝ (molKernel ε hε) (x - z)) x := by
    have hc := (hρ1.differentiable one_ne_zero (x - z)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z)
    simpa [Function.comp_def] using hc
  dsimp only [F'_act]; rw [h1.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, mul_comm]

lemma partialDeriv_molConv_eq_molConv_weakGrad {d : ℕ} {Ω K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (hKΩ : K ⊆ Ω) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) {x : Fin d → ℝ} (hx : Metric.closedBall x ε ⊆ interior K) (i : Fin d) :
    partialDeriv (molConv ε hε (K.indicator u)) i x =
      molConv ε hε (K.indicator (fun z ↦ g z i)) x := by
  have hu_int : Integrable (K.indicator u) volume :=
    (hu.u_loc_l1 hKΩ hK).integrable_indicator hK.measurableSet
  rw [partialDeriv_molConv_left hε hu_int i x]
  let φ : (Fin d → ℝ) → ℝ := fun z ↦ molKernel ε hε (x - z)
  have hρ1 : ContDiff ℝ 1 (molKernel (d := d) ε hε) := molKernel_contDiff (d := d) hε 1
  have hφ_c1 : ContDiff ℝ 1 φ := hρ1.comp (contDiff_const.sub contDiff_id)
  have hφ_subK : tsupport φ ⊆ interior K := by
    have hsupp : Function.support φ ⊆ Metric.closedBall x ε := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hlt; push Not at hlt
      exact hz (molKernel_eq_zero_of_norm_ge (d := d) hε hlt.le)
    exact (closure_minimal hsupp (Metric.isClosed_closedBall)).trans hx
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hlt; push Not at hlt
      exact hz (molKernel_eq_zero_of_norm_ge (d := d) hε hlt.le)
  have hφ_subΩ : tsupport φ ⊆ Ω := hφ_subK.trans (interior_subset.trans hKΩ)
  have hpd_eq : ∀ z : Fin d → ℝ,
      partialDeriv (fun w ↦ molKernel ε hε (w - z)) i x = -partialDeriv φ i z := fun z ↦ by
    have h1 : HasFDerivAt (fun w ↦ molKernel ε hε (w - z))
        (fderiv ℝ (molKernel ε hε) (x - z)) x := by
      have hc := (hρ1.differentiable one_ne_zero (x - z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const z)
      simpa [Function.comp_def] using hc
    have h2 : HasFDerivAt (fun z ↦ molKernel ε hε (x - z))
        (-fderiv ℝ (molKernel ε hε) (x - z)) z := by
      have hc := (hρ1.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
      simpa [Function.comp_def] using hc
    unfold partialDeriv; rw [h1.fderiv, h2.fderiv]; simp
  have hsupp_eq : (fun z ↦ partialDeriv (fun w ↦ molKernel ε hε (w - z)) i x * K.indicator u z) =
      fun z ↦ -(u z * partialDeriv φ i z) := funext fun z ↦ by
    rw [hpd_eq z]
    by_cases hz : z ∈ K
    · simp [hz]; ring
    · have h0 : partialDeriv φ i z = 0 := by
        have hnt : z ∉ tsupport φ := fun hm ↦ hz (interior_subset (hφ_subK hm))
        unfold partialDeriv
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hnt (tsupport_fderiv_subset ℝ hm))]
        simp
      simp [hz, h0]
  rw [hsupp_eq, integral_neg, hu.weak_eq φ hφ_c1 hφ_cs hφ_subΩ i, neg_neg,
    molConv_eq_sub_integral hε]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · simp [φ, hz, mul_comm]
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (interior_subset (hφ_subK hm))
    simp [φ, hz, h0]

/-- Continuity of translation in `L²(ℝ^d)`. -/
lemma tendsto_l2_translate_sub {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 volume) :
    ∀ η > 0, ∃ δ > 0, ∀ y : Fin d → ℝ, ‖y‖ ≤ δ →
      ∫ x, (f (x - y) - f x) ^ 2 ≤ η := by
  intro η hη
  have hε0 : 0 < Real.sqrt η / 3 := by positivity
  obtain ⟨h, hh_cs, hh_err, hh_cont, _⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hε0).ne'
  have hvol_lt : volume (Metric.closedBall (0 : Fin d → ℝ) 1 + tsupport h) < ⊤ :=
    ((isCompact_closedBall (0 : Fin d → ℝ) 1).add hh_cs.isCompact).measure_lt_top
  set V : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1 + tsupport h)).toReal + 1
  have hV_pos : 0 < V := by positivity
  have huc : UniformContinuous h := hh_cs.uniformContinuous_of_continuous hh_cont
  have hα_pos : 0 < Real.sqrt η / (3 * Real.sqrt V) := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc _ hα_pos
  refine ⟨min (δ₀ / 2) 1, lt_min (by linarith) one_pos, fun y hy ↦ ?_⟩
  have hy_δ : ‖y‖ < δ₀ := lt_of_le_of_lt (hy.trans (min_le_left _ _)) (by linarith)
  have hy_1 : ‖y‖ ≤ 1 := hy.trans (min_le_right _ _)
  have hh_l2 : MemLp h 2 volume :=
    hh_cont.memLp_of_hasCompactSupport hh_cs
  have hsub_l2 : ∀ g : (Fin d → ℝ) → ℝ, MemLp g 2 volume →
      MemLp (fun x ↦ g (x - y)) 2 volume := fun g hg ↦
    hg.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hdiff_l2 : ∀ g : (Fin d → ℝ) → ℝ, MemLp g 2 volume →
      eLpNorm (fun x ↦ g x - h x) 2 volume = eLpNorm (g - h) 2 volume := fun _ _ ↦ rfl
  have hnorm_h : eLpNorm (fun x ↦ h (x - y) - h x) 2 volume ≤
      ENNReal.ofReal (Real.sqrt η / 3) := by
    let S : Set (Fin d → ℝ) := Metric.closedBall 0 1 + tsupport h
    have hbd : ∀ x : Fin d → ℝ, ‖h (x - y) - h x‖ ≤
        S.indicator (fun _ ↦ Real.sqrt η / (3 * Real.sqrt V)) x := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ₀ (by simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hy_δ)).le
      · rw [Set.indicator_of_notMem hx]
        have h1 : x ∉ tsupport h := fun hm ↦
          hx ⟨0, Metric.mem_closedBall_self zero_le_one, x, hm, zero_add x⟩
        have h2 : x - y ∉ tsupport h := fun hm ↦
          hx ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy_1,
            x - y, hm, by abel⟩
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
          sub_self, norm_zero]
    have hS_meas : MeasurableSet S :=
      ((isCompact_closedBall (0 : Fin d → ℝ) 1).add hh_cs.isCompact).isClosed.measurableSet
    calc eLpNorm (fun x ↦ h (x - y) - h x) 2 volume
        ≤ eLpNorm (S.indicator (fun _ ↦ Real.sqrt η / (3 * Real.sqrt V))) 2 volume :=
          eLpNorm_mono_real (h := hbd)
            ((hh_cont.comp (continuous_id.sub continuous_const)).sub hh_cont).aestronglyMeasurable
      _ = ENNReal.ofReal (Real.sqrt η / (3 * Real.sqrt V)) *
            (volume S) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet (by norm_num) (by norm_num)]
          simp [Real.enorm_eq_ofReal_abs, abs_of_pos hα_pos, one_div]
      _ ≤ ENNReal.ofReal (Real.sqrt η / (3 * Real.sqrt V)) *
            ENNReal.ofReal (Real.sqrt V) := by
          gcongr
          rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hV_pos.le (by norm_num)]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ENNReal.ofReal_toReal hvol_lt.ne]
          exact ENNReal.ofReal_le_ofReal (by dsimp [V]; linarith)
      _ = ENNReal.ofReal (Real.sqrt η / 3) := by
          rw [← ENNReal.ofReal_mul hα_pos.le]
          congr 1; field_simp [(Real.sqrt_pos.mpr hV_pos).ne']
  have h1 : eLpNorm (fun x ↦ f (x - y) - h (x - y)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt η / 3) := by
    have heq : eLpNorm (fun x ↦ f (x - y) - h (x - y)) 2 volume = eLpNorm (f - h) 2 volume :=
      eLpNorm_comp_measurePreserving (hf.sub hh_l2).aestronglyMeasurable
        (measurePreserving_sub_right volume y)
    rw [heq]; exact hh_err
  have h3 : eLpNorm (fun x ↦ h x - f x) 2 volume ≤ ENNReal.ofReal (Real.sqrt η / 3) := by
    have heq : eLpNorm (fun x ↦ h x - f x) 2 volume = eLpNorm (f - h) 2 volume := by
      have : (fun x ↦ h x - f x) = -(f - h) := by ext x; simp
      rw [this, eLpNorm_neg]
    rw [heq]; exact hh_err
  have htri : eLpNorm (fun x ↦ f (x - y) - f x) 2 volume ≤ ENNReal.ofReal (Real.sqrt η) := by
    have hsplit : (fun x ↦ f (x - y) - f x) =
        (fun x ↦ f (x - y) - h (x - y)) + (fun x ↦ h (x - y) - h x) + (fun x ↦ h x - f x) :=
      funext fun x ↦ by simp
    rw [hsplit]
    calc eLpNorm ((fun x ↦ f (x - y) - h (x - y)) + (fun x ↦ h (x - y) - h x) +
            (fun x ↦ h x - f x)) 2 volume
        ≤ eLpNorm ((fun x ↦ f (x - y) - h (x - y)) + (fun x ↦ h (x - y) - h x)) 2 volume +
            eLpNorm (fun x ↦ h x - f x) 2 volume :=
          eLpNorm_add_le (μ := volume) (p := 2) (by norm_num)
      _ ≤ eLpNorm (fun x ↦ f (x - y) - h (x - y)) 2 volume +
            eLpNorm (fun x ↦ h (x - y) - h x) 2 volume +
            eLpNorm (fun x ↦ h x - f x) 2 volume := by
          gcongr
          exact eLpNorm_add_le (μ := volume) (p := 2) (by norm_num)
      _ ≤ ENNReal.ofReal (Real.sqrt η / 3) + ENNReal.ofReal (Real.sqrt η / 3) +
            ENNReal.ofReal (Real.sqrt η / 3) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt η) := by
          rw [← ENNReal.ofReal_add hε0.le hε0.le, ← ENNReal.ofReal_add (by positivity) hε0.le]
          congr 1; ring
  have hsq_eq : ENNReal.ofReal (∫ x, (f (x - y) - f x) ^ 2) =
      eLpNorm (fun x ↦ f (x - y) - f x) 2 volume ^ (2 : ℝ) := by
    have hint : Integrable (fun x ↦ (f (x - y) - f x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq ((hsub_l2 f hf).sub hf).aestronglyMeasurable).mp
        ((hsub_l2 f hf).sub hf)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]
    · simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1; rw [Real.rpow_two, sq_abs]
    · exact ((hsub_l2 f hf).sub hf).aestronglyMeasurable
  have hle_enn : ENNReal.ofReal (∫ x, (f (x - y) - f x) ^ 2) ≤ ENNReal.ofReal η := by
    rw [hsq_eq]
    calc eLpNorm (fun x ↦ f (x - y) - f x) 2 volume ^ (2 : ℝ)
        ≤ ENNReal.ofReal (Real.sqrt η) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow htri (by norm_num)
      _ = ENNReal.ofReal η := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
          congr 1; rw [Real.rpow_two, Real.sq_sqrt hη.le]
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp hle_enn

/-- Mollification converges in `L²(ℝ^d)` as `ε → 0⁺`. -/
lemma molConv_tendsto_l2 {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 volume) :
    ∀ η > 0, ∃ δ > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ δ →
      Integrable (fun x ↦ (molConv ε hε f x - f x) ^ 2) volume ∧
      ∫ x, (molConv ε hε f x - f x) ^ 2 ≤ η := by
  intro η hη
  obtain ⟨δ, hδ, htr⟩ := tendsto_l2_translate_sub hf η hη
  refine ⟨δ, hδ, fun ε hε hεδ ↦ ?_⟩
  have hρ_int := molKernel_integrable (d := d) hε
  have hρ_nn := molKernel_nonneg (d := d) hε
  have hρ_one := molKernel_integral_eq_one (d := d) hε
  have hpt_le : ∀ x : Fin d → ℝ,
      ENNReal.ofReal ((molConv ε hε f x - f x) ^ 2) ≤
        ∫⁻ y, ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal ((f (x - y) - f x) ^ 2) := by
    intro x
    have hi : Integrable (fun y ↦ molKernel ε hε y * f (x - y)) volume := by
      have hρ_l2 : MemLp (molKernel ε hε) 2 volume :=
        (molKernel_contDiff (d := d) hε 0).continuous.memLp_of_hasCompactSupport
          (molKernel_hasCompactSupport (d := d) hε)
      have hf_sub_l2 : MemLp (fun y ↦ f (x - y)) 2 volume :=
        hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      exact hρ_l2.integrable_mul hf_sub_l2
    have hsub_i : Integrable (fun y ↦ molKernel ε hε y * (f (x - y) - f x)) volume :=
      (hi.sub (hρ_int.mul_const (f x))).congr (Eventually.of_forall fun y ↦ by
        dsimp [Pi.sub_apply]; ring)
    have hdiff_eq : molConv ε hε f x - f x = ∫ y, molKernel ε hε y * (f (x - y) - f x) := by
      unfold molConv
      calc (∫ y, molKernel ε hε y * f (x - y)) - f x
          = (∫ y, molKernel ε hε y * f (x - y)) - (∫ y, molKernel (d := d) ε hε y) * f x := by
            rw [hρ_one, one_mul]
        _ = ∫ y, (molKernel ε hε y * f (x - y) - molKernel ε hε y * f x) := by
            rw [← integral_mul_const, ← integral_sub hi (hρ_int.mul_const (f x))]
        _ = ∫ y, molKernel ε hε y * (f (x - y) - f x) :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have hcs_enn :
        (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (molKernel (d := d) ε hε y) *
            ENNReal.ofReal |f (x - y) - f x|) ^ (2 : ℝ) ≤
          (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (molKernel (d := d) ε hε y)) *
            (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (molKernel (d := d) ε hε y) *
              ENNReal.ofReal ((f (x - y) - f x) ^ 2)) := by
      have hp : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
      let a : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (molKernel ε hε y) ^ (1 / 2 : ℝ)
      let b : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦
        ENNReal.ofReal (molKernel ε hε y) ^ (1 / 2 : ℝ) * ENNReal.ofReal |f (x - y) - f x|
      have ham : AEMeasurable a volume :=
        (ENNReal.measurable_ofReal.comp
          (molKernel_contDiff (d := d) hε 0).continuous.measurable).aemeasurable.pow_const _
      have hbm : AEMeasurable b volume :=
        ham.mul (ENNReal.measurable_ofReal.comp_aemeasurable
          (continuous_abs.measurable.comp_aemeasurable
            (((hf.aestronglyMeasurable.comp_measurePreserving
              (Measure.measurePreserving_sub_left volume x)).sub
              aestronglyMeasurable_const).aemeasurable)))
      have hprod : (fun y ↦ a y * b y) =
          fun y ↦ ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal |f (x - y) - f x| :=
        funext fun y ↦ by
          dsimp [a, b]
          rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp ham hbm
      change ∫⁻ y, a y * b y ≤ _ at hhold
      rw [hprod] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
      norm_num at hpow
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      refine hpow.trans_eq ?_
      congr 1
      · refine lintegral_congr fun y ↦ ?_
        dsimp [a]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      · refine lintegral_congr fun y ↦ ?_
        dsimp [b]; rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        congr 1
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have h1 : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (molKernel (d := d) ε hε y) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
        hρ_one, ENNReal.ofReal_one]
    rw [h1, one_mul] at hcs_enn
    have hbound : ENNReal.ofReal |molConv ε hε f x - f x| ≤
        ∫⁻ y, ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal |f (x - y) - f x| := by
      rw [hdiff_eq]
      calc ENNReal.ofReal |∫ y, molKernel ε hε y * (f (x - y) - f x)|
          ≤ ENNReal.ofReal (∫ y, |molKernel ε hε y * (f (x - y) - f x)|) :=
            ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
        _ = ∫⁻ y, ENNReal.ofReal |molKernel ε hε y * (f (x - y) - f x)| :=
            ofReal_integral_eq_lintegral_ofReal hsub_i.abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ = ∫⁻ y, ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal |f (x - y) - f x| :=
            lintegral_congr fun y ↦ by
              rw [abs_mul, abs_of_nonneg (hρ_nn y), ENNReal.ofReal_mul (hρ_nn y)]
    calc ENNReal.ofReal ((molConv ε hε f x - f x) ^ 2)
        = ENNReal.ofReal |molConv ε hε f x - f x| ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
            Real.rpow_two, sq_abs]
      _ ≤ (∫⁻ y, ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal |f (x - y) - f x|) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hbound (by norm_num)
      _ ≤ _ := hcs_enn
  have hlint : ∫⁻ x, ENNReal.ofReal ((molConv ε hε f x - f x) ^ 2) ≤ ENNReal.ofReal η := by
    calc ∫⁻ x, ENNReal.ofReal ((molConv ε hε f x - f x) ^ 2)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal ((f (x - y) - f x) ^ 2) :=
          lintegral_mono hpt_le
      _ = ∫⁻ y, ENNReal.ofReal (molKernel ε hε y) *
            ∫⁻ x, ENNReal.ofReal ((f (x - y) - f x) ^ 2) := by
          rw [lintegral_lintegral_swap]
          · refine lintegral_congr fun y ↦ lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)
          · have hm_ρ : AEMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
                ENNReal.ofReal (molKernel ε hε p.2)) (volume.prod volume) :=
              (ENNReal.measurable_ofReal.comp
                ((molKernel_contDiff (d := d) hε 0).continuous.measurable.comp
                  measurable_snd)).aemeasurable
            have hqmp : Measure.QuasiMeasurePreserving
                (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 - p.2) (volume.prod volume) volume := by
              refine ⟨measurable_fst.sub measurable_snd,
                Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
              have hsub_m : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 - p.2) :=
                measurable_fst.sub measurable_snd
              rw [Measure.map_apply hsub_m hs, Measure.prod_apply_symm (hsub_m hs)]
              have heq_s : ∀ y : Fin d → ℝ,
                  volume ((fun x ↦ (x, y)) ⁻¹' ((fun p ↦ p.1 - p.2) ⁻¹' s)) = volume s :=
                fun y ↦ (measurePreserving_sub_right volume y).measure_preimage hs.nullMeasurableSet
              simp [heq_s, h0]
            exact hm_ρ.mul (ENNReal.measurable_ofReal.comp_aemeasurable
              (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).sub
                (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
                  Measure.quasiMeasurePreserving_fst)).aemeasurable.pow_const 2))
      _ ≤ ∫⁻ y, ENNReal.ofReal (molKernel ε hε y) * ENNReal.ofReal η := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : ‖y‖ ≤ ε
          · gcongr
            have hi : Integrable (fun x ↦ (f (x - y) - f x) ^ 2) volume :=
              (memLp_two_iff_integrable_sq
                ((hf.comp_measurePreserving (measurePreserving_sub_right volume y)).sub
                  hf).aestronglyMeasurable).mp
                ((hf.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hf)
            rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (htr y (hy.trans hεδ))
          · push Not at hy
            rw [molKernel_eq_zero_of_norm_ge (d := d) hε hy.le]; simp
      _ = ENNReal.ofReal η := by
          rw [lintegral_mul_const (ENNReal.ofReal η)
              (f := fun y ↦ ENNReal.ofReal (molKernel ε hε y))
              (ENNReal.measurable_ofReal.comp
                (molKernel_contDiff (d := d) hε 0).continuous.measurable),
            ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
            hρ_one, ENNReal.ofReal_one, one_mul]
  have hmol_int : Integrable (fun x ↦ (molConv ε hε f x - f x) ^ 2) volume := by
    have hloc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
    have hm : AEStronglyMeasurable (fun x ↦ (molConv ε hε f x - f x) ^ 2) volume :=
      (((molConv_contDiff hε hloc).continuous.aestronglyMeasurable).sub
        hf.aestronglyMeasurable).pow 2
    refine ⟨hm, ?_⟩
    have : ∫⁻ x, ‖(molConv ε hε f x - f x) ^ 2‖ₑ =
        ∫⁻ x, ENNReal.ofReal ((molConv ε hε f x - f x) ^ 2) :=
      lintegral_congr fun x ↦ by rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [HasFiniteIntegral, this]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hmol_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hmol_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp hlint

end Mollification

/-! ## Section 3: Weak Chain Rule, Test-Function Extension, Weak GNS & Poincaré–Wirtinger -/

section WeakCalculus

/-- Extract a sequence `ε_k → 0⁺` such that `molConv (ε_k) (K.indicator u) → u` in `L²(K)` and
a.e. on `K`, AND `molConv (ε_k) (K.indicator g_i) → g_i` in `L²(K)` for every `i : Fin d`. -/
lemma exists_mol_seq_w12 {d : ℕ} {Ω K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g) (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k),
      Tendsto ε atTop (𝓝 0) ∧
      (∀ k, ε k ≤ ((k : ℝ) + 1)⁻¹) ∧
      (∀ k, Integrable (fun x ↦ (molConv (ε k) (hε k) (K.indicator u) x - K.indicator u x) ^ 2)
        volume) ∧
      Tendsto (fun k ↦ ∫ x, (molConv (ε k) (hε k) (K.indicator u) x - K.indicator u x) ^ 2)
        atTop (𝓝 0) ∧
      (∀ᵐ x ∂(volume.restrict K),
        Tendsto (fun k ↦ molConv (ε k) (hε k) (K.indicator u) x) atTop (𝓝 (u x))) ∧
      (∀ k (i : Fin d),
        Integrable (fun x ↦ (molConv (ε k) (hε k) (K.indicator (fun z ↦ g z i)) x -
          K.indicator (fun z ↦ g z i) x) ^ 2) volume) ∧
      (∀ i : Fin d,
        Tendsto (fun k ↦ ∫ x, (molConv (ε k) (hε k) (K.indicator (fun z ↦ g z i)) x -
          K.indicator (fun z ↦ g z i) x) ^ 2) atTop (𝓝 0)) := by
  have hu_l2 : MemLp (K.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet).mpr (hu.u_memLp_on hKΩ hK)
  have hg_l2 : ∀ i : Fin d, MemLp (K.indicator (fun z ↦ g z i)) 2 volume := fun i ↦
    (memLp_indicator_iff_restrict hK.measurableSet).mpr (hu.g_memLp_on hKΩ hK i)
  have hpick : ∀ m : ℕ, ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ ((m : ℝ) + 1)⁻¹ ∧
      Integrable (fun x ↦ (molConv δ hδ (K.indicator u) x - K.indicator u x) ^ 2) volume ∧
      ∫ x, (molConv δ hδ (K.indicator u) x - K.indicator u x) ^ 2 ≤ ((m : ℝ) + 1)⁻¹ ∧
      (∀ i : Fin d,
        Integrable (fun x ↦ (molConv δ hδ (K.indicator (fun z ↦ g z i)) x -
          K.indicator (fun z ↦ g z i) x) ^ 2) volume ∧
        ∫ x, (molConv δ hδ (K.indicator (fun z ↦ g z i)) x -
          K.indicator (fun z ↦ g z i) x) ^ 2 ≤ ((m : ℝ) + 1)⁻¹) := by
    intro m
    have hη : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨δu, hδu, hbu⟩ := molConv_tendsto_l2 hu_l2 _ hη
    have hgi : ∀ i : Fin d, ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hr : 0 < r), r ≤ δ →
        Integrable (fun x ↦ (molConv r hr (K.indicator (fun z ↦ g z i)) x -
          K.indicator (fun z ↦ g z i) x) ^ 2) volume ∧
        ∫ x, (molConv r hr (K.indicator (fun z ↦ g z i)) x -
          K.indicator (fun z ↦ g z i) x) ^ 2 ≤ ((m : ℝ) + 1)⁻¹ := fun i ↦
      molConv_tendsto_l2 (hg_l2 i) _ hη
    choose δg hδg hbg using hgi
    let δ0 : ℝ := min (((m : ℝ) + 1)⁻¹) δu
    have hδ0_pos : 0 < δ0 := lt_min hη hδu
    let δ : ℝ := Finset.univ.fold min δ0 δg
    have hδ_pos : 0 < δ := by
      have : ∀ s : Finset (Fin d), 0 < s.fold min δ0 δg := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => exact hδ0_pos
        | cons a s _ ih => simpa using lt_min (hδg a) ih
      exact this Finset.univ
    have hδ_le_δ0 : δ ≤ δ0 := by
      have : ∀ s : Finset (Fin d), s.fold min δ0 δg ≤ δ0 := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => exact le_rfl
        | cons a s _ ih => simpa using min_le_of_right_le ih
      exact this Finset.univ
    have hδ_le_δg : ∀ i : Fin d, δ ≤ δg i := fun i ↦ by
      have : ∀ s : Finset (Fin d), i ∈ s → s.fold min δ0 δg ≤ δg i := fun s hi ↦ by
        induction s using Finset.cons_induction with
        | empty => simp at hi
        | cons a s _ ih =>
          rw [Finset.fold_cons]
          rcases Finset.mem_cons.mp hi with rfl | hmem
          · exact min_le_left _ _
          · exact min_le_of_right_le (ih hmem)
      exact this Finset.univ (Finset.mem_univ i)
    obtain ⟨hiu, hlu⟩ := hbu δ hδ_pos (hδ_le_δ0.trans (min_le_right _ _))
    exact ⟨δ, hδ_pos, hδ_le_δ0.trans (min_le_left _ _), hiu, hlu,
      fun i ↦ hbg i δ hδ_pos (hδ_le_δg i)⟩
  choose δ hδ_pos hδ_le hδ_ui hδ_u hδ_g using hpick
  have hmeas_conv : TendstoInMeasure volume
      (fun m x ↦ molConv (δ m) (hδ_pos m) (K.indicator u) x) atTop (K.indicator u) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    have hsq_lim : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal (((m : ℝ) + 1)⁻¹) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using
        (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
      (fun _ ↦ bot_le) (fun m ↦ ?_)
    have hdiff_eq : eLpNorm (fun x ↦ molConv (δ m) (hδ_pos m) (K.indicator u) x -
        K.indicator u x) 2 volume =
        ENNReal.ofReal (∫ x, (molConv (δ m) (hδ_pos m) (K.indicator u) x -
          K.indicator u x) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]
      · simp only [ENNReal.toReal_ofNat, one_div]
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal (hδ_ui m)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        congr 1; rw [Real.rpow_two, sq_abs]
      · exact ((molConv_contDiff (hδ_pos m)
          (hu_l2.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable).sub
          hu_l2.aestronglyMeasurable
    change eLpNorm (fun x ↦ molConv (δ m) (hδ_pos m) (K.indicator u) x - K.indicator u x) 2
      volume ≤ _
    rw [hdiff_eq]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hδ_u m)) (by norm_num)
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_conv.exists_seq_tendsto_ae
  refine ⟨fun k ↦ δ (ns k), fun k ↦ hδ_pos (ns k), ?_, ?_, fun k ↦ hδ_ui (ns k), ?_, ?_,
    fun k i ↦ (hδ_g (ns k) i).1, fun i ↦ ?_⟩
  · exact squeeze_zero (fun k ↦ (hδ_pos (ns k)).le)
      (fun k ↦ (hδ_le (ns k)).trans (inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by
        have hk : k ≤ ns k := hns_mono.id_le k
        exact_mod_cast (by omega : k + 1 ≤ ns k + 1))))
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  · intro k
    exact (hδ_le (ns k)).trans (inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) (by
      have hk : k ≤ ns k := hns_mono.id_le k
      exact_mod_cast (by omega : k + 1 ≤ ns k + 1)))
  · exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ hδ_u (ns k))
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds)).comp hns_mono.tendsto_atTop)
  · filter_upwards [ae_restrict_of_ae hns_ae, self_mem_ae_restrict hK.measurableSet] with x hx hxK
    simpa [Set.indicator_of_mem hxK] using hx
  · exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (hδ_g (ns k) i).2)
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds)).comp hns_mono.tendsto_atTop)

/-- Helper: `L²` convergence of `g_k → g` implies convergence of `∫ |g_k|² → ∫ |g|²`
(via the reverse triangle inequality in `L²`). -/
lemma tendsto_integral_sq_of_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hg : MemLp g 2 μ) (hf : ∀ k, MemLp (f k) 2 μ)
    (hsub : Tendsto (fun k ↦ ∫ x, (f k x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, (f k x) ^ 2 ∂μ) atTop (𝓝 (∫ x, (g x) ^ 2 ∂μ)) := by
  have heLp_eq : ∀ h : α → ℝ, MemLp h 2 μ →
      (eLpNorm h 2 μ).toReal = Real.sqrt (∫ x, (h x) ^ 2 ∂μ) := fun h hh ↦ by
    have hi : Integrable (fun x ↦ (h x) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
    have hpow : eLpNorm h 2 μ = ENNReal.ofReal (∫ x, (h x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        hh.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hpow, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← Real.sqrt_eq_rpow]
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (∫ x, (f k x - g x) ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsub
  have hfk_lim : Tendsto (fun k ↦ Real.sqrt (∫ x, (f k x) ^ 2 ∂μ)) atTop
      (𝓝 (Real.sqrt (∫ x, (g x) ^ 2 ∂μ))) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsqrt_lim ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, ← heLp_eq (f k) (hf k), ← heLp_eq g hg]
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _),
      ← heLp_eq (fun x ↦ f k x - g x) ((hf k).sub hg)] at hlt
    have h1 : (eLpNorm (f k) 2 μ).toReal ≤ (eLpNorm (f k - g) 2 μ).toReal +
      (eLpNorm g 2 μ).toReal := by
      have hadd := eLpNorm_add_le (f := f k - g) (g := g) (μ := μ) (p := 2)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have heq : (f k - g) + g = f k := by ext x; simp
      rw [heq] at hadd
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨((hf k).sub hg).eLpNorm_ne_top,
        hg.eLpNorm_ne_top⟩) hadd).trans_eq (ENNReal.toReal_add ((hf k).sub hg).eLpNorm_ne_top
        hg.eLpNorm_ne_top)
    have h2 : (eLpNorm g 2 μ).toReal ≤ (eLpNorm (f k - g) 2 μ).toReal +
      (eLpNorm (f k) 2 μ).toReal := by
      have hadd := eLpNorm_add_le (f := g - f k) (g := f k) (μ := μ) (p := 2)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have heq : (g - f k) + f k = g := by ext x; simp
      rw [heq] at hadd
      have hsym : eLpNorm (g - f k) 2 μ = eLpNorm (f k - g) 2 μ := by
        have : g - f k = -(f k - g) := by ext x; simp
        rw [this, eLpNorm_neg]
      rw [hsym] at hadd
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨((hf k).sub hg).eLpNorm_ne_top,
        (hf k).eLpNorm_ne_top⟩) hadd).trans_eq (ENNReal.toReal_add ((hf k).sub hg).eLpNorm_ne_top
        (hf k).eLpNorm_ne_top)
    change (eLpNorm (f k) 2 μ).toReal ≤
      (eLpNorm (fun x ↦ f k x - g x) 2 μ).toReal + (eLpNorm g 2 μ).toReal at h1
    change (eLpNorm g 2 μ).toReal ≤
      (eLpNorm (fun x ↦ f k x - g x) 2 μ).toReal + (eLpNorm (f k) 2 μ).toReal at h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have := hfk_lim.pow 2
  simpa only [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using this

-- Elaborates full mollifier-DCT weak-solution chain-rule estimate in one theorem.
set_option maxHeartbeats 800000 in
-- Higher maxHeartbeats required for large mollifier-DCT elaboration.
/-- **Weak PDE test-function extension via `C¹` globally Lipschitz chain rule**:
For any weak solution `u ∈ W^{1,2}_loc(Ω)` of `-div(A ∇u) = 0`, any cutoff `ζ ∈ C_c¹(Ω)`,
and any globally Lipschitz `C¹` function `F : ℝ → ℝ`, `φ = ζ² * F(u)` is an admissible
test function:
`∫ ⟨A g, (2 ζ F(u)) • ∇ζ + (ζ² F'(u)) • g⟩ = 0`! -/
theorem weak_sol_test_comp_zeta_sq {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g)
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Ω)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL_nn : 0 ≤ L)
    (hF' : ∀ t : ℝ, |deriv F t| ≤ L) :
    ∫ x, dotProduct (A x *ᵥ g x)
      ((2 * ζ x * F (u x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (u x)) • g x) = 0 := by
  -- Construct a compact `K ⊆ Ω` whose interior contains `tsupport ζ`.
  have hdist : ∃ δ₀ > 0, ∀ x ∈ tsupport ζ, Metric.closedBall x δ₀ ⊆ Ω := by
    by_cases hne : (tsupport ζ).Nonempty
    · have hex : ∀ x ∈ tsupport ζ, ∃ r > 0, Metric.ball x (2 * r) ⊆ Ω := fun x hx ↦ by
        obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hΩ x (hζ_sub hx)
        exact ⟨r / 2, by linarith, by simpa [show 2 * (r / 2) = r by ring] using hs⟩
      choose r hr_pos hr_sub using hex
      classical
      obtain ⟨S, hScov⟩ := hζ_cs.isCompact.elim_finite_subcover
        (fun x ↦ if hx : x ∈ tsupport ζ then Metric.ball x (r x hx) else ∅)
        (fun x ↦ by by_cases hx : x ∈ tsupport ζ <;> simp [hx, Metric.isOpen_ball])
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, by
          simp only [hx, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos x hx)⟩)
      have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨y, hyS, _⟩ := Set.mem_iUnion₂.mp (hScov hx)
        exact ⟨y, hyS⟩
      let S' : Finset (Fin d → ℝ) := S.filter (· ∈ tsupport ζ)
      have hS'ne : S'.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨y, hyS, hyx⟩ := Set.mem_iUnion₂.mp (hScov hx)
        split_ifs at hyx with hy
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hy⟩⟩
        · exact hyx.elim
      obtain ⟨y₀, hy₀, hmin⟩ := S'.exists_min_image
        (fun y ↦ if hy : y ∈ tsupport ζ then r y hy else 1) hS'ne
      let δ₀ : ℝ := if hy : y₀ ∈ tsupport ζ then r y₀ hy else 1
      have hδ₀_pos : 0 < δ₀ := by
        dsimp [δ₀]; rw [dite_eq_left (Finset.mem_filter.mp hy₀).2]; exact hr_pos _ _
      refine ⟨δ₀ / 2, by linarith, fun x hx z hz ↦ ?_⟩
      obtain ⟨y, hyS, hyx⟩ := Set.mem_iUnion₂.mp (hScov hx)
      split_ifs at hyx with hy
      · have hyS' : y ∈ S' := Finset.mem_filter.mpr ⟨hyS, hy⟩
        have hδ_le : δ₀ ≤ r y hy := by simpa [δ₀, hy] using hmin y hyS'
        have hz' : dist z y < 2 * r y hy := by
          calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
            _ ≤ δ₀ / 2 + dist x y := add_le_add_left (Metric.mem_closedBall.mp hz) _
            _ < r y hy + r y hy := by
                linarith [Metric.mem_ball.mp hyx]
            _ = 2 * r y hy := by ring
        exact hr_sub y hy hz'
      · exact hyx.elim
    · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hdist
  let K : Set (Fin d → ℝ) := Set.image2 (· + ·) (tsupport ζ) (Metric.closedBall (0 : Fin d → ℝ) δ₀)
  have hK_comp : IsCompact K := by
    change IsCompact (Set.image2 (· + ·) (tsupport ζ) (Metric.closedBall (0 : Fin d → ℝ) δ₀))
    rw [← Set.image_prod]
    exact (hζ_cs.isCompact.prod (isCompact_closedBall (0 : Fin d → ℝ) δ₀)).image continuous_add
  have hK_sub : K ⊆ Ω := by
    rintro z ⟨x, hx, w, hw, rfl⟩
    refine hδ₀_sub x hx ?_
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hball_intK : ∀ x ∈ tsupport ζ, ∀ r : ℝ, 0 < r → r ≤ δ₀ / 2 →
      Metric.closedBall x r ⊆ interior K := fun x hx r hr hrδ ↦ by
    have hsub : Metric.ball x δ₀ ⊆ K := fun z hz ↦
      ⟨x, hx, z - x, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Metric.mem_ball.mp hz).le.trans (le_refl _), by abel⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans
      ((Metric.isOpen_ball.subset_interior_iff).mpr hsub)
  -- Pick mollification sequence `ε_k → 0⁺` on `K`.
  obtain ⟨ε, hε_pos, hε_lim, hε_le, hu_diff_i, hu_diff_lim, hu_ae, hg_diff_i, hg_diff_lim⟩ :=
    exists_mol_seq_w12 hu.1 hK_sub hK_comp
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ₀)
  let uk : ℕ → (Fin d → ℝ) → ℝ := fun k ↦ molConv (ε (k + N₀)) (hε_pos (k + N₀)) (K.indicator u)
  let gk : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun k x i ↦
    molConv (ε (k + N₀)) (hε_pos (k + N₀)) (K.indicator (fun z ↦ g z i)) x
  have hε_small : ∀ k : ℕ, ε (k + N₀) ≤ δ₀ / 2 := fun k ↦ by
    refine (hε_le (k + N₀)).trans ?_
    have h1 : 2 / δ₀ < ((k + N₀ : ℕ) : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (k + N₀ : ℕ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀)
      linarith
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    simpa [div_eq_mul_inv] using h1.le
  have huk_c1 : ∀ k, ContDiff ℝ 1 (uk k) := fun k ↦
    molConv_contDiff (hε_pos (k + N₀))
      (((hu.1.u_loc_l1 hK_sub hK_comp).integrable_indicator
        hK_comp.measurableSet).locallyIntegrable)
  have huk_grad : ∀ k, ∀ x ∈ tsupport ζ, gradVec (uk k) x = gk k x := fun k x hx ↦ by
    ext i
    exact partialDeriv_molConv_eq_molConv_weakGrad hu.1 hK_sub hK_comp (hε_pos (k + N₀))
      (hball_intK x hx _ (hε_pos (k + N₀)) (hε_small k)) i
  -- Test functions `ψ_k = ζ² * F(u_k)` in `C_c¹(Ω)`.
  let ψk : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦ ζ x ^ 2 * F (uk k x)
  let hk : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun k x ↦
    (2 * ζ x * F (uk k x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (uk k x)) • gk k x
  let h : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦
    (2 * ζ x * F (u x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (u x)) • g x
  have hzero_k : ∀ k : ℕ, ∫ x, dotProduct (A x *ᵥ g x) (hk k x) = 0 := fun k ↦ by
    have hψ_c1 : ContDiff ℝ 1 (ψk k) := (hζ.pow 2).mul (hF.comp (huk_c1 k))
    have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
      hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    have hψ_cs : HasCompactSupport (ψk k) := hζ2_cs.mul_right
    have hψ_sub : tsupport (ψk k) ⊆ Ω :=
      (tsupport_mul_subset_left (f := fun x ↦ ζ x ^ 2) (g := fun x ↦ F (uk k x))).trans
        ((closure_mono fun x hx ↦ by
          rw [Function.mem_support] at hx ⊢; intro h0; exact hx (by simp [h0])).trans hζ_sub)
    have hreq : (fun x ↦ dotProduct (A x *ᵥ g x) (hk k x)) =
        fun x ↦ dotProduct (A x *ᵥ g x) (gradVec (ψk k) x) := funext fun x ↦ by
      by_cases hx : x ∈ tsupport ζ
      · congr 1; ext i; dsimp only [hk, gradVec, ψk]
        change ((2 * ζ x * F (uk k x)) • gradVec ζ x +
            (ζ x ^ 2 * deriv F (uk k x)) • gk k x) i =
          partialDeriv (fun y ↦ ζ y ^ 2 * (F ∘ uk k) y) i x
        rw [partialDeriv_mul (hζ.pow 2) (hF.comp (huk_c1 k)) i x]
        have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
          have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
          rw [this, partialDeriv_mul hζ hζ i x]; ring
        have hcomp : partialDeriv (F ∘ uk k) i x =
            deriv F (uk k x) * partialDeriv (uk k) i x := by
          unfold partialDeriv
          have hd := (hF.differentiable one_ne_zero (uk k x)).hasDerivAt.comp_hasFDerivAt x
            ((huk_c1 k).differentiable one_ne_zero x).hasFDerivAt
          change fderiv ℝ (F ∘ uk k) x (Pi.single i 1) = _
          rw [hd.fderiv]; simp [smul_eq_mul]
        rw [hz2, hcomp, ← huk_grad k x hx]; simp [gradVec]; ring
      · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hgrad0 : gradVec ζ x = 0 := by
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
        have hgradψ0 : gradVec (ψk k) x = 0 := by
          have hnt : x ∉ tsupport (ψk k) := fun hm ↦ hx
            (closure_mono (fun y hy ↦ by
              rw [Function.mem_support] at hy ⊢; intro h0; exact hy (by simp [h0]))
              (tsupport_mul_subset_left (f := fun y ↦ ζ y ^ 2) (g := fun y ↦ F (uk k y)) hm))
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnt (tsupport_fderiv_subset ℝ hm)]; simp
        simp [hk, hζ0, hgrad0, hgradψ0]
    rw [hreq]; exact hu.2 (ψk k) hψ_c1 hψ_cs hψ_sub
  -- Bound `∫_K |hk k - h|² → 0` using Lipschitz `F`, `|F'| ≤ L`, and DCT.
  have hLip_F : ∀ s t : ℝ, |F s - F t| ≤ L * |s - t| := fun s t ↦ by
    have hlip : LipschitzWith ⟨L, hL_nn⟩ F :=
      lipschitzWith_of_nnnorm_deriv_le (hF.differentiable one_ne_zero) fun r ↦ by
        change ‖deriv F r‖ ≤ L; simpa [Real.norm_eq_abs] using hF' r
    have h := hlip.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2).continuousOn
  set Cζ : ℝ := max Mζ 0
  set Cg : ℝ := max Mg 0
  have hζ_bd : ∀ x, |ζ x| ≤ Cζ := fun x ↦ by
    by_cases hx : x ∈ tsupport ζ
    · exact (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hgradζ_bd : ∀ x, euclNormSq (gradVec ζ x) ≤ Cg := fun x ↦ by
    by_cases hx : x ∈ tsupport ζ
    · have hm := hMg x hx
      simp only [Pi.pow_apply, Real.norm_eq_abs] at hm
      exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
    · have h0 : gradVec ζ x = 0 := by
        ext i; unfold gradVec partialDeriv
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
      rw [h0]; simp [euclNormSq, Cg]
  have hterm1 : Tendsto (fun k ↦ ∫ x in tsupport ζ,
      euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ euclNormSq_nonneg _) (fun k ↦ ?_)
      (by
        have h := Tendsto.const_mul (4 * Cζ ^ 2 * L ^ 2 * Cg)
          (hu_diff_lim.comp (tendsto_add_atTop_nat N₀))
        simpa using h)
    have hpt : ∀ x ∈ tsupport ζ,
        euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x) ≤
          (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - K.indicator u x) ^ 2 := fun x hx ↦ by
      have hxK : x ∈ K := ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
      rw [euclNormSq_smul, Set.indicator_of_mem hxK]
      have h1 : (2 * ζ x * (F (uk k x) - F (u x))) ^ 2 ≤
          4 * Cζ ^ 2 * L ^ 2 * (uk k x - u x) ^ 2 := by
        have hfl := hLip_F (uk k x) (u x)
        have hzl := hζ_bd x
        have hf2 : (F (uk k x) - F (u x)) ^ 2 ≤ L ^ 2 * (uk k x - u x) ^ 2 := by
          nlinarith [sq_abs (F (uk k x) - F (u x)), sq_abs (uk k x - u x),
            abs_nonneg (uk k x - u x),
            abs_nonneg (F (uk k x) - F (u x))]
        have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
        nlinarith [sq_nonneg (F (uk k x) - F (u x)), sq_nonneg (ζ x)]
      calc (2 * ζ x * (F (uk k x) - F (u x))) ^ 2 * euclNormSq (gradVec ζ x)
          ≤ (4 * Cζ ^ 2 * L ^ 2 * (uk k x - u x) ^ 2) * Cg :=
            mul_le_mul h1 (hgradζ_bd x) (euclNormSq_nonneg _) (by positivity)
        _ = (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - u x) ^ 2 := by ring
    have hint_rhs : IntegrableOn (fun x ↦
        (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - K.indicator u x) ^ 2) (tsupport ζ) volume :=
      ((hu_diff_i (k + N₀)).const_mul _).integrableOn
    have hsubK : tsupport ζ ⊆ K := fun x hx ↦
      ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
    have hint_lhs : IntegrableOn (fun x ↦
        euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x)) (tsupport ζ) volume := by
      refine hint_rhs.mono' ?_ (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet
        fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _)]; exact hpt x hx)
      have hm : AEStronglyMeasurable (fun x ↦ (2 * ζ x * (F (uk k x) - F (u x))))
          (volume.restrict (tsupport ζ)) :=
        (aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
          ((hF.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable.sub
            (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub)))
      exact (hm.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv hζ i).pow 2).aestronglyMeasurable
      |> fun hm' ↦ hm'.congr (Eventually.of_forall fun x ↦ (euclNormSq_smul _ _).symm)
    calc ∫ x in tsupport ζ, euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x)
        ≤ ∫ x in tsupport ζ, (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - K.indicator u x) ^ 2 :=
          setIntegral_mono_on hint_lhs hint_rhs hζ_cs.isCompact.isClosed.measurableSet hpt
      _ ≤ ∫ x, (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - K.indicator u x) ^ 2 :=
          setIntegral_le_integral ((hu_diff_i (k + N₀)).const_mul _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
      _ = (4 * Cζ ^ 2 * L ^ 2 * Cg) * ∫ x, (uk k x - K.indicator u x) ^ 2 :=
          integral_const_mul _ _
  have hterm2 : Tendsto (fun k ↦ ∫ x in tsupport ζ,
      euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x))) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin d,
        ∫ x, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        (hg_diff_lim i).comp (tendsto_add_atTop_nat N₀)
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ euclNormSq_nonneg _) (fun k ↦ ?_)
      (by simpa using hsum_lim.const_mul (Cζ ^ 4 * L ^ 2))
    have hpt : ∀ x ∈ tsupport ζ,
        euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x)) ≤
          (Cζ ^ 4 * L ^ 2) * ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 :=
      fun x hx ↦ by
        have hxK : x ∈ K := ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
        rw [euclNormSq_smul]
        have h1 : (ζ x ^ 2 * deriv F (uk k x)) ^ 2 ≤ Cζ ^ 4 * L ^ 2 := by
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ_bd x) 2
          have hd2 : deriv F (uk k x) ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs (deriv F (uk k x))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hF' (uk k x)) 2
          have hz4 : ζ x ^ 4 ≤ Cζ ^ 4 := by
            simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hz2 2
          rw [mul_pow, show (ζ x ^ 2) ^ 2 = ζ x ^ 4 by ring]
          exact mul_le_mul hz4 hd2 (sq_nonneg _) (by positivity)
        have h2 : euclNormSq (gk k x - g x) =
            ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [hxK]
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hint_sum : Integrable (fun x ↦
        ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hg_diff_i (k + N₀) i
    have hint_rhs : IntegrableOn (fun x ↦
        (Cζ ^ 4 * L ^ 2) * ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2)
        (tsupport ζ) volume := (hint_sum.const_mul _).integrableOn
    have hint_lhs : IntegrableOn (fun x ↦
        euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x))) (tsupport ζ) volume := by
      refine hint_rhs.mono' ?_ (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet
        fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _)]; exact hpt x hx)
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hgm : AEStronglyMeasurable (fun x ↦ gk k x i) (volume.restrict (tsupport ζ)) :=
        (molConv_contDiff (hε_pos (k + N₀))
          (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
            hK_comp.measurableSet).locallyIntegrable)).continuous.aestronglyMeasurable
      have hm1 : AEStronglyMeasurable (fun x ↦ ζ x ^ 2 * deriv F (uk k x))
          (volume.restrict (tsupport ζ)) :=
        (hζ.continuous.pow 2).aestronglyMeasurable.mul
          (((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable)
      exact (hm1.mul (hgm.sub ((hu.1.g_meas i).mono_set hζ_sub))).pow 2
    calc ∫ x in tsupport ζ, euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x))
        ≤ ∫ x in tsupport ζ, (Cζ ^ 4 * L ^ 2) *
            ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 :=
          setIntegral_mono_on hint_lhs hint_rhs hζ_cs.isCompact.isClosed.measurableSet hpt
      _ ≤ ∫ x, (Cζ ^ 4 * L ^ 2) *
            ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 :=
          setIntegral_le_integral (hint_sum.const_mul _)
            (Eventually.of_forall fun _ ↦
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = (Cζ ^ 4 * L ^ 2) * ∑ i : Fin d,
            ∫ x, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum Finset.univ
            fun i _ ↦ hg_diff_i (k + N₀) i]
  have hterm3 : Tendsto (fun k ↦ ∫ x in tsupport ζ,
      euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x)) atTop (𝓝 0) := by
    have hsubK : tsupport ζ ⊆ K := fun x hx ↦
      ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
    have hg_int : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
    have hdom_int : IntegrableOn (fun x ↦ (4 * Cζ ^ 4 * L ^ 2) * euclNormSq (g x))
        (tsupport ζ) volume := hg_int.const_mul _
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x))
      (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ (4 * Cζ ^ 4 * L ^ 2) * euclNormSq (g x))
      (fun k ↦ by
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
        have h1 : AEStronglyMeasurable (fun x ↦ deriv F (uk k x))
            (volume.restrict (tsupport ζ)) :=
          ((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun x ↦ deriv F (u x)) (volume.restrict (tsupport ζ)) :=
          (hF.continuous_deriv le_rfl).comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub)
        exact (((hζ.continuous.pow 2).aestronglyMeasurable.mul (h1.sub h2)).mul
          ((hu.1.g_meas i).mono_set hζ_sub)).pow 2)
      hdom_int
      (fun k ↦ Eventually.of_forall fun x ↦ by
        change ‖euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _), euclNormSq_smul]
        have hz4 : ζ x ^ 4 ≤ Cζ ^ 4 := by
          have hz := hζ_bd x
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          nlinarith [sq_nonneg (ζ x)]
        have hd2 : (deriv F (uk k x) - deriv F (u x)) ^ 2 ≤ 4 * L ^ 2 := by
          have h1 := hF' (uk k x); have h2 := hF' (u x)
          have := (abs_sub (deriv F (uk k x)) (deriv F (u x))).trans (add_le_add h1 h2)
          nlinarith [sq_abs (deriv F (uk k x) - deriv F (u x)),
            abs_nonneg (deriv F (uk k x) - deriv F (u x))]
        calc (ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) ^ 2 * euclNormSq (g x)
            = ζ x ^ 4 * (deriv F (uk k x) - deriv F (u x)) ^ 2 * euclNormSq (g x) := by ring
          _ ≤ (Cζ ^ 4 * (4 * L ^ 2)) * euclNormSq (g x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hz4 hd2 (sq_nonneg _) (by positivity))
                (euclNormSq_nonneg _)
          _ = (4 * Cζ ^ 4 * L ^ 2) * euclNormSq (g x) := by ring)
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubK hu_ae] with x hx
        have hx' : Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)) := hx.comp (tendsto_add_atTop_nat N₀)
        have hd' : Tendsto (fun k ↦ deriv F (uk k x)) atTop (𝓝 (deriv F (u x))) :=
          (hF.continuous_deriv le_rfl).continuousAt.tendsto.comp hx'
        have := ((hd'.sub_const (deriv F (u x))).const_mul (ζ x ^ 2)).pow 2 |>.mul_const
          (euclNormSq (g x))
        simpa [euclNormSq_smul] using this)
  -- Conclude `∫ ⟨A g, h⟩ = 0` via Cauchy–Schwarz!
  have hsub_lim : Tendsto (fun k ↦ ∫ x in tsupport ζ, euclNormSq (hk k x - h x)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ euclNormSq_nonneg _) (fun k ↦ ?_)
      (by simpa using ((hterm1.const_mul 2).add (hterm2.const_mul 4)).add (hterm3.const_mul 4))
    have hpt : ∀ x, euclNormSq (hk k x - h x) ≤
        2 * euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x) +
        4 * euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x)) +
        4 * euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x) := fun x ↦ by
      have hsplit : hk k x - h x =
          (2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x +
          ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x) +
            (ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x) := by
        ext i; dsimp only [hk, h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsplit]
      have h1 := euclNormSq_add_le
        ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x)
        ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x) +
          (ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x)
      have h2 := euclNormSq_add_le
        ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x))
        ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x)
      linarith
    have hi1 : IntegrableOn (fun x ↦
        euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x)) (tsupport ζ) volume := by
      have hdom : IntegrableOn (fun x ↦
          (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - K.indicator u x) ^ 2) (tsupport ζ) volume :=
        ((hu_diff_i (k + N₀)).const_mul _).integrableOn
      refine hdom.mono' ?_ (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet
        fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _), euclNormSq_smul]
          have hxK : x ∈ K := ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
          rw [Set.indicator_of_mem hxK]
          have hfl := hLip_F (uk k x) (u x)
          have hz := hζ_bd x
          have hf2 : (F (uk k x) - F (u x)) ^ 2 ≤ L ^ 2 * (uk k x - u x) ^ 2 := by
            nlinarith [sq_abs (F (uk k x) - F (u x)), sq_abs (uk k x - u x),
              abs_nonneg (uk k x - u x), abs_nonneg (F (uk k x) - F (u x))]
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          have : (2 * ζ x * (F (uk k x) - F (u x))) ^ 2 ≤
              4 * Cζ ^ 2 * L ^ 2 * (uk k x - u x) ^ 2 := by
            nlinarith [sq_nonneg (F (uk k x) - F (u x)), sq_nonneg (ζ x)]
          calc (2 * ζ x * (F (uk k x) - F (u x))) ^ 2 * euclNormSq (gradVec ζ x)
              ≤ (4 * Cζ ^ 2 * L ^ 2 * (uk k x - u x) ^ 2) * Cg :=
                mul_le_mul this (hgradζ_bd x) (euclNormSq_nonneg _) (by positivity)
            _ = (4 * Cζ ^ 2 * L ^ 2 * Cg) * (uk k x - u x) ^ 2 := by ring)
      have hm : AEStronglyMeasurable (fun x ↦ 2 * ζ x * (F (uk k x) - F (u x)))
          (volume.restrict (tsupport ζ)) :=
        (aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
          ((hF.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable.sub
            (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub)))
      exact ((hm.pow 2).mul (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv hζ i).pow 2).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ (euclNormSq_smul _ _).symm)
    have hi2 : IntegrableOn (fun x ↦
        euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x))) (tsupport ζ) volume := by
      have hdom : IntegrableOn (fun x ↦
          (Cζ ^ 4 * L ^ 2) * ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2)
          (tsupport ζ) volume :=
        ((integrable_finsetSum Finset.univ fun i _ ↦ hg_diff_i (k +
          N₀) i).const_mul _).integrableOn
      refine hdom.mono' ?_ (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet
        fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _), euclNormSq_smul]
          have hxK : x ∈ K := ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
          have hz4 : ζ x ^ 4 ≤ Cζ ^ 4 := by
            have := hζ_bd x; have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
              nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
            nlinarith [sq_nonneg (ζ x)]
          have hd2 : deriv F (uk k x) ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs (deriv F (uk k x))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hF' (uk k x)) 2
          have h2 : euclNormSq (gk k x - g x) =
              ∑ i : Fin d, (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [hxK]
          rw [h2, mul_pow, show (ζ x ^ 2) ^ 2 = ζ x ^ 4 by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hz4 hd2 (sq_nonneg _) (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hgm : AEStronglyMeasurable (fun x ↦ gk k x i) (volume.restrict (tsupport ζ)) :=
        (molConv_contDiff (hε_pos (k + N₀))
          (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
            hK_comp.measurableSet).locallyIntegrable)).continuous.aestronglyMeasurable
      exact (((hζ.continuous.pow 2).aestronglyMeasurable.mul
        (((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable)).mul
        (hgm.sub ((hu.1.g_meas i).mono_set hζ_sub))).pow 2
    have hi3 : IntegrableOn (fun x ↦
        euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x))
        (tsupport ζ) volume := by
      have hg_int : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦
          hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
      refine (hg_int.const_mul (4 * Cζ ^ 4 * L ^ 2)).mono' ?_ (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _), euclNormSq_smul]
        have hz4 : ζ x ^ 4 ≤ Cζ ^ 4 := by
          have := hζ_bd x; have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
          nlinarith [sq_nonneg (ζ x)]
        have hd2 : (deriv F (uk k x) - deriv F (u x)) ^ 2 ≤ 4 * L ^ 2 := by
          have h1 := hF' (uk k x); have h2 := hF' (u x)
          have := (abs_sub (deriv F (uk k x)) (deriv F (u x))).trans (add_le_add h1 h2)
          nlinarith [sq_abs (deriv F (uk k x) - deriv F (u x)),
            abs_nonneg (deriv F (uk k x) - deriv F (u x))]
        calc (ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) ^ 2 * euclNormSq (g x)
            = ζ x ^ 4 * (deriv F (uk k x) - deriv F (u x)) ^ 2 * euclNormSq (g x) := by ring
          _ ≤ (Cζ ^ 4 * (4 * L ^ 2)) * euclNormSq (g x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hz4 hd2 (sq_nonneg _) (by positivity))
                (euclNormSq_nonneg _)
          _ = (4 * Cζ ^ 4 * L ^ 2) * euclNormSq (g x) := by ring)
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have h1 : AEStronglyMeasurable (fun x ↦ deriv F (uk k x)) (volume.restrict (tsupport ζ)) :=
        ((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x ↦ deriv F (u x)) (volume.restrict (tsupport ζ)) :=
        (hF.continuous_deriv le_rfl).comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub)
      exact (((hζ.continuous.pow 2).aestronglyMeasurable.mul (h1.sub h2)).mul
        ((hu.1.g_meas i).mono_set hζ_sub)).pow 2
    have hhi : IntegrableOn (fun x ↦ euclNormSq (hk k x - h x)) (tsupport ζ) volume := by
      refine (((hi1.const_mul 2).add (hi2.const_mul 4)).add (hi3.const_mul 4)).mono' ?_
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _)]; exact hpt x)
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hgm : AEStronglyMeasurable (fun x ↦ gk k x i) (volume.restrict (tsupport ζ)) :=
        (molConv_contDiff (hε_pos (k + N₀))
          (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
            hK_comp.measurableSet).locallyIntegrable)).continuous.aestronglyMeasurable
      have hkm : AEStronglyMeasurable (fun x ↦ hk k x i) (volume.restrict (tsupport ζ)) :=
        (((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
          (hF.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable).mul
          (continuous_partialDeriv hζ i).aestronglyMeasurable).add
          (((hζ.continuous.pow 2).aestronglyMeasurable.mul
            ((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable).mul hgm)
      have hhm : AEStronglyMeasurable (fun x ↦ h x i) (volume.restrict (tsupport ζ)) :=
        (((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
          (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub))).mul
          (continuous_partialDeriv hζ i).aestronglyMeasurable).add
          (((hζ.continuous.pow 2).aestronglyMeasurable.mul
            ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable (hu.1.u_meas.mono_set
              hζ_sub))).mul
            ((hu.1.g_meas i).mono_set hζ_sub))
      exact (hkm.sub hhm).pow 2
    calc ∫ x in tsupport ζ, euclNormSq (hk k x - h x)
        ≤ ∫ x in tsupport ζ, (2 * euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x) +
            4 * euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x)) +
            4 * euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x)) :=
          integral_mono hhi (((hi1.const_mul 2).add (hi2.const_mul 4)).add (hi3.const_mul 4)) hpt
      _ = 2 * (∫ x in tsupport ζ,
            euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x)) +
          4 * (∫ x in tsupport ζ,
            euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x))) +
          4 * (∫ x in tsupport ζ,
            euclNormSq ((ζ x ^ 2 * (deriv F (uk k x) - deriv F (u x))) • g x)) := by
          rw [integral_add (f := fun x ↦
                2 * euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x) +
                4 * euclNormSq ((ζ x ^ 2 * deriv F (uk k x)) • (gk k x - g x)))
              ((hi1.const_mul 2).add (hi2.const_mul 4)) (hi3.const_mul 4),
            integral_add (f := fun x ↦
                2 * euclNormSq ((2 * ζ x * (F (uk k x) - F (u x))) • gradVec ζ x))
              (hi1.const_mul 2) (hi2.const_mul 4),
            integral_const_mul, integral_const_mul, integral_const_mul]
  -- Now finish: `|∫ ⟨A g, h⟩| = |∫ ⟨A g, h - hk k⟩| ≤ Lam * (∫ |g|² + ∫ |hk k - h|²)`.
  have hg_int : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
  have hzero_supp : ∀ x ∉ tsupport ζ, h x = 0 := fun x hx ↦ by
    have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hgrad0 : gradVec ζ x = 0 := by
      ext i; unfold gradVec partialDeriv
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
    simp [h, hζ0, hgrad0]
  have hzero_supp_k : ∀ k, ∀ x ∉ tsupport ζ, hk k x = 0 := fun k x hx ↦ by
    have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hgrad0 : gradVec ζ x = 0 := by
      ext i; unfold gradVec partialDeriv
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
    simp [hk, hζ0, hgrad0]
  have hF_bd_u : ∀ x, |F (u x)| ≤ |F 0| + L * |u x| := fun x ↦ by
    have := hLip_F (u x) 0; simp only [sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (F (u x)) (F 0)]
  have hh_l2 : IntegrableOn (fun x ↦ euclNormSq (h x)) (tsupport ζ) volume := by
    have hu2 := hu.1.u_loc_l2 (tsupport ζ) hζ_sub hζ_cs.isCompact
    have hdom : IntegrableOn (fun x ↦
        16 * Cζ ^ 2 * Cg * (F 0 ^ 2 + L ^ 2 * u x ^ 2) + 2 * Cζ ^ 4 * L ^ 2 * euclNormSq (g x))
        (tsupport ζ) volume :=
      (((integrableOn_const hζ_cs.isCompact.measure_lt_top.ne).add (hu2.const_mul _)).const_mul
        _).add
        (hg_int.const_mul _)
    refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _)]
      have h1 := euclNormSq_add_le ((2 * ζ x * F (u x)) • gradVec ζ x)
        ((ζ x ^ 2 * deriv F (u x)) • g x)
      rw [euclNormSq_smul, euclNormSq_smul] at h1
      have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
        rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ_bd x) 2
      have hz4 : ζ x ^ 4 ≤ Cζ ^ 4 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hz2 2
      have hf2 : F (u x) ^ 2 ≤ 2 * F 0 ^ 2 + 2 * L ^ 2 * u x ^ 2 := by
        have hsq : F (u x) ^ 2 ≤ (|F 0| + L * |u x|) ^ 2 := by
          rw [← sq_abs (F (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) (hF_bd_u x) 2
        nlinarith [sq_nonneg (|F 0| - L * |u x|), sq_abs (F 0), sq_abs (u x)]
      have hd2 : deriv F (u x) ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs (deriv F (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) (hF' (u x)) 2
      have ha : (2 * ζ x * F (u x)) ^ 2 * euclNormSq (gradVec ζ x) ≤
          4 * Cζ ^ 2 * Cg * (2 * F 0 ^ 2 + 2 * L ^ 2 * u x ^ 2) := by
        have h' : (2 * ζ x * F (u x)) ^ 2 ≤ 4 * Cζ ^ 2 * (2 * F 0 ^ 2 + 2 * L ^ 2 * u x ^ 2) := by
          nlinarith [sq_nonneg (F (u x)), sq_nonneg (ζ x)]
        calc (2 * ζ x * F (u x)) ^ 2 * euclNormSq (gradVec ζ x)
            ≤ (4 * Cζ ^ 2 * (2 * F 0 ^ 2 + 2 * L ^ 2 * u x ^ 2)) * Cg :=
              mul_le_mul h' (hgradζ_bd x) (euclNormSq_nonneg _) (by positivity)
          _ = _ := by ring
      have hb : (ζ x ^ 2 * deriv F (u x)) ^ 2 * euclNormSq (g x) ≤
          Cζ ^ 4 * L ^ 2 * euclNormSq (g x) := by
        rw [mul_pow, show (ζ x ^ 2) ^ 2 = ζ x ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hz4 hd2 (sq_nonneg _) (by positivity))
          (euclNormSq_nonneg _)
      have hsum_le : euclNormSq (h x) ≤
          16 * Cζ ^ 2 * Cg * (F 0 ^ 2 + L ^ 2 * u x ^ 2) +
            2 * Cζ ^ 4 * L ^ 2 * euclNormSq (g x) := by linarith [h1, ha, hb]
      exact hsum_le)
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact ((((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
      (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub))).mul
      (continuous_partialDeriv hζ i).aestronglyMeasurable).add
      (((hζ.continuous.pow 2).aestronglyMeasurable.mul
        ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub))).mul
        ((hu.1.g_meas i).mono_set hζ_sub))).pow 2
  have hdot_int : ∀ (v : (Fin d → ℝ) → (Fin d → ℝ)),
      (∀ i, AEStronglyMeasurable (fun x ↦ v x i) (volume.restrict (tsupport ζ))) →
      IntegrableOn (fun x ↦ euclNormSq (v x)) (tsupport ζ) volume →
      IntegrableOn (fun x ↦ dotProduct (A x *ᵥ g x) (v x)) (tsupport ζ) volume :=
    fun v hvm hvl ↦ by
      refine ((hg_int.const_mul Lam).add (hvl.const_mul Lam)).mono'
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((hA_meas i j).aestronglyMeasurable.mono_set hζ_sub).mul
              ((hu.1.g_meas j).mono_set hζ_sub)).mul (hvm i))
        (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have hd := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (v x)
          have hy : 2 * Real.sqrt (euclNormSq (g x)) * Real.sqrt (euclNormSq (v x)) ≤
              euclNormSq (g x) + euclNormSq (v x) := by
            nlinarith [sq_nonneg (Real.sqrt (euclNormSq (g x)) - Real.sqrt (euclNormSq (v x))),
              Real.sq_sqrt (euclNormSq_nonneg (g x)), Real.sq_sqrt (euclNormSq_nonneg (v x))]
          have hnn := add_nonneg (euclNormSq_nonneg (g x)) (euclNormSq_nonneg (v x))
          dsimp only [Pi.add_apply] at *
          nlinarith [hd, hy, hLam, hnn])
  have hle_eps : ∀ δ > 0, |∫ x, dotProduct (A x *ᵥ g x) (h x)| ≤ δ := fun δ hδ ↦ by
    have heq_set : ∫ x, dotProduct (A x *ᵥ g x) (h x) =
        ∫ x in tsupport ζ, dotProduct (A x *ᵥ g x) (h x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hzero_supp x hx]).symm
    set t : ℝ := δ / (Lam * (∫ x in tsupport ζ, euclNormSq (g x)) + 1)
    have ht_pos : 0 < t := by
      have hgnn : 0 ≤ ∫ x in tsupport ζ, euclNormSq (g x) :=
        integral_nonneg fun _ ↦ euclNormSq_nonneg _
      positivity
    have hlim_k : Tendsto (fun k ↦ Lam * ((1 / (2 * t)) *
        ∫ x in tsupport ζ, euclNormSq (hk k x - h x))) atTop (𝓝 0) := by
      simpa using (hsub_lim.const_mul (1 / (2 * t))).const_mul Lam
    obtain ⟨k, hk_lt⟩ := Metric.tendsto_atTop.mp hlim_k (δ / 2) (by linarith)
    have hhalf2 : Lam * ((1 / (2 * t)) *
        ∫ x in tsupport ζ, euclNormSq (hk k x - h x)) < δ / 2 := by
      have := hk_lt k le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hLam
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ euclNormSq_nonneg _)))] at this
    have heq_setk : ∫ x in tsupport ζ, dotProduct (A x *ᵥ g x) (hk k x) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hzero_supp_k k x hx]]
      exact hzero_k k
    have hhk_i : IntegrableOn (fun x ↦ euclNormSq (hk k x)) (tsupport ζ) volume := by
      have hF1 : IntegrableOn (fun x ↦ (F (uk k x)) ^ 2) (tsupport ζ) volume :=
        ((hF.continuous.comp (huk_c1 k).continuous).pow 2).continuousOn.integrableOn_compact
          hζ_cs.isCompact
      have hg1 : IntegrableOn (fun x ↦ euclNormSq (gk k x)) (tsupport ζ) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦
          ((molConv_contDiff (hε_pos (k + N₀))
            (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous.pow 2
            ).continuousOn.integrableOn_compact hζ_cs.isCompact
      refine ((hF1.const_mul (16 * Cζ ^ 2 * Cg)).add (hg1.const_mul (2 * Cζ ^ 4 * L ^ 2))).mono'
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
            (hF.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable).mul
            (continuous_partialDeriv hζ i).aestronglyMeasurable).add
            (((hζ.continuous.pow 2).aestronglyMeasurable.mul
              ((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable).mul
              (molConv_contDiff (hε_pos (k + N₀))
                (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
                  hK_comp.measurableSet).locallyIntegrable)).continuous.aestronglyMeasurable)
          |>.pow 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _)]
          have h1 := euclNormSq_add_le ((2 * ζ x * F (uk k x)) • gradVec ζ x)
            ((ζ x ^ 2 * deriv F (uk k x)) • gk k x)
          rw [euclNormSq_smul, euclNormSq_smul] at h1
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            have := hζ_bd x; nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
          have hz4 : ζ x ^ 4 ≤ Cζ ^ 4 := by nlinarith [sq_nonneg (ζ x)]
          have hd2 : deriv F (uk k x) ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs (deriv F (uk k x))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hF' (uk k x)) 2
          have ha : (2 * ζ x * F (uk k x)) ^ 2 * euclNormSq (gradVec ζ x) ≤
              4 * Cζ ^ 2 * Cg * F (uk k x) ^ 2 := by
            have h' : (2 * ζ x * F (uk k x)) ^ 2 ≤ 4 * Cζ ^ 2 * F (uk k x) ^ 2 := by
              nlinarith [sq_nonneg (F (uk k x))]
            calc (2 * ζ x * F (uk k x)) ^ 2 * euclNormSq (gradVec ζ x)
                ≤ (4 * Cζ ^ 2 * F (uk k x) ^ 2) * Cg :=
                  mul_le_mul h' (hgradζ_bd x) (euclNormSq_nonneg _) (by positivity)
              _ = _ := by ring
          have hb : (ζ x ^ 2 * deriv F (uk k x)) ^ 2 * euclNormSq (gk k x) ≤
              Cζ ^ 4 * L ^ 2 * euclNormSq (gk k x) := by
            rw [mul_pow, show (ζ x ^ 2) ^ 2 = ζ x ^ 4 by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul hz4 hd2 (sq_nonneg _) (by positivity))
              (euclNormSq_nonneg _)
          have hnn_F : 0 ≤ Cζ ^ 2 * Cg * F (uk k x) ^ 2 := by positivity
          dsimp only [hk, Pi.add_apply] at *; linarith [h1, ha, hb, hnn_F])
    have hdiff_i : IntegrableOn (fun x ↦ euclNormSq (hk k x - h x)) (tsupport ζ) volume := by
      refine ((hhk_i.const_mul 2).add (hh_l2.const_mul 2)).mono'
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
            (hF.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable).mul
            (continuous_partialDeriv hζ i).aestronglyMeasurable).add
            (((hζ.continuous.pow 2).aestronglyMeasurable.mul
              ((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable).mul
              (molConv_contDiff (hε_pos (k + N₀))
                (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
                  hK_comp.measurableSet).locallyIntegrable)).continuous.aestronglyMeasurable)
          |>.sub
          ((((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
            (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub))).mul
            (continuous_partialDeriv hζ i).aestronglyMeasurable).add
            (((hζ.continuous.pow 2).aestronglyMeasurable.mul
              ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable
                (hu.1.u_meas.mono_set hζ_sub))).mul
              ((hu.1.g_meas i).mono_set hζ_sub)))).pow 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (euclNormSq_nonneg _), sub_eq_add_neg]
          simpa [euclNormSq_neg] using euclNormSq_add_le (hk k x) (-h x))
    have hhi_dot := hdot_int h (fun i ↦
      (((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
        (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub))).mul
        (continuous_partialDeriv hζ i).aestronglyMeasurable).add
        (((hζ.continuous.pow 2).aestronglyMeasurable.mul
          ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable
            (hu.1.u_meas.mono_set hζ_sub))).mul
          ((hu.1.g_meas i).mono_set hζ_sub))) hh_l2
    have hhk_dot := hdot_int (hk k) (fun i ↦
      (((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
        (hF.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable).mul
        (continuous_partialDeriv hζ i).aestronglyMeasurable).add
        (((hζ.continuous.pow 2).aestronglyMeasurable.mul
          ((hF.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable).mul
          (molConv_contDiff (hε_pos (k + N₀))
            (((hu.1.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous.aestronglyMeasurable)) hhk_i
    have hsub_i : IntegrableOn (fun x ↦ dotProduct (A x *ᵥ g x) (hk k x - h x))
        (tsupport ζ) volume :=
      (hhk_dot.sub hhi_dot).congr_fun (fun x _ ↦ (dotProduct_sub _ _ _).symm)
        hζ_cs.isCompact.isClosed.measurableSet
    have hcs : |∫ x in tsupport ζ, dotProduct (A x *ᵥ g x) (hk k x - h x)| ≤
        Lam * ((t / 2) * (∫ x in tsupport ζ, euclNormSq (g x)) +
          (1 / (2 * t)) * (∫ x in tsupport ζ, euclNormSq (hk k x - h x))) := by
      calc |∫ x in tsupport ζ, dotProduct (A x *ᵥ g x) (hk k x - h x)|
          ≤ ∫ x in tsupport ζ, |dotProduct (A x *ᵥ g x) (hk k x - h x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in tsupport ζ, Lam * ((t / 2) * euclNormSq (g x) +
              (1 / (2 * t)) * euclNormSq (hk k x - h x)) := by
            refine setIntegral_mono_on hsub_i.abs
              (((hg_int.const_mul (t / 2)).add (hdiff_i.const_mul (1 / (2 * t)))).const_mul Lam)
              hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ ?_
            have hd := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x)
              (hk k x - h x)
            have hy : Real.sqrt (euclNormSq (g x)) * Real.sqrt (euclNormSq (hk k x - h x)) ≤
                (t / 2) * euclNormSq (g x) + (1 / (2 * t)) * euclNormSq (hk k x - h x) := by
              have hsq := sq_nonneg (t * Real.sqrt (euclNormSq (g x)) -
                Real.sqrt (euclNormSq (hk k x - h x)))
              have hm := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (by linarith : 0 ≤ 2 * t))
              have heq : (2 * t)⁻¹ * (t * Real.sqrt (euclNormSq (g x)) -
                    Real.sqrt (euclNormSq (hk k x - h x))) ^ 2 =
                  (t / 2) * euclNormSq (g x) + (1 / (2 * t)) * euclNormSq (hk k x - h x) -
                    Real.sqrt (euclNormSq (g x)) * Real.sqrt (euclNormSq (hk k x - h x)) := by
                rw [sub_sq, mul_pow, Real.sq_sqrt (euclNormSq_nonneg _),
                  Real.sq_sqrt (euclNormSq_nonneg _)]
                field_simp [ht_pos.ne']; ring
              linarith
            exact hd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy hLam)
        _ = Lam * ((t / 2) * (∫ x in tsupport ζ, euclNormSq (g x)) +
              (1 / (2 * t)) * (∫ x in tsupport ζ, euclNormSq (hk k x - h x))) := by
            rw [integral_const_mul, integral_add (f := fun x ↦ (t / 2) * euclNormSq (g x))
              (g := fun x ↦ (1 / (2 * t)) * euclNormSq (hk k x - h x))
              (hg_int.const_mul _) (hdiff_i.const_mul _),
              integral_const_mul, integral_const_mul]
    have hhalf1 : Lam * ((t / 2) * ∫ x in tsupport ζ, euclNormSq (g x)) ≤ δ / 2 := by
      have hgnn : 0 ≤ ∫ x in tsupport ζ, euclNormSq (g x) :=
        integral_nonneg fun _ ↦ euclNormSq_nonneg _
      have hden_pos : 0 < Lam * (∫ x in tsupport ζ, euclNormSq (g x)) + 1 := by positivity
      dsimp only [t]
      calc Lam * ((δ / (Lam * (∫ x in tsupport ζ, euclNormSq (g x)) + 1) / 2) *
              ∫ x in tsupport ζ, euclNormSq (g x))
          = (δ / 2) * ((Lam * (∫ x in tsupport ζ, euclNormSq (g x))) /
              (Lam * (∫ x in tsupport ζ, euclNormSq (g x)) + 1)) := by ring
        _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith))
            (by linarith)
        _ = δ / 2 := mul_one _
    rw [heq_set]
    have hrewrite : ∫ x in tsupport ζ, dotProduct (A x *ᵥ g x) (h x) =
        -(∫ x in tsupport ζ, dotProduct (A x *ᵥ g x) (hk k x - h x)) := by
      have : (fun x ↦ dotProduct (A x *ᵥ g x) (hk k x - h x)) =
          fun x ↦ dotProduct (A x *ᵥ g x) (hk k x) - dotProduct (A x *ᵥ g x) (h x) :=
        funext fun x ↦ dotProduct_sub _ _ _
      rw [this, integral_sub hhk_dot hhi_dot, heq_setk]; ring
    rw [hrewrite, abs_neg]
    linarith
  have habs0 : |∫ x, dotProduct (A x *ᵥ g x) (h x)| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using hle_eps δ hδ) (abs_nonneg _)
  exact abs_eq_zero.mp habs0

-- Elaborates full mollifier-Fatou weak GNS estimate in one theorem.
set_option maxHeartbeats 800000 in
-- Higher maxHeartbeats required for large mollifier-DCT elaboration.
/-- **Weak Gagliardo–Nirenberg–Sobolev inequality (`p = 2`, `d = n + 3`)** for `w = ζ * G(u)`
with `u ∈ W^{1,2}_loc(Ω)`, `ζ ∈ C_c¹(Ω)`, and globally Lipschitz `C¹` `G : ℝ → ℝ`:
proved by applying `gns_lp_lintegral` to `ζ * G(u_k)` and passing `k → ∞` via Fatou's lemma! -/
theorem gns_p2_zeta_comp_weak {n : ℕ} {Ω : Set (Fin (n + 3) → ℝ)} (hΩ : IsOpen Ω)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakGradLoc Ω u g)
    {ζ : (Fin (n + 3) → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Ω)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {L : ℝ} (hL_nn : 0 ≤ L)
    (hG' : ∀ t : ℝ, |deriv G t| ≤ L) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let pstar : ℝ := 2 * d / (d - 2)
    (∫⁻ x, ENNReal.ofReal (|ζ x * G (u x)| ^ pstar)) ^ (2 / pstar) ≤
      ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x)) :=
          by
  intro d pstar
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_ge3 : 3 ≤ d := by linarith
  have hdm2 : 0 < d - 2 := by linarith
  have hpstar_pos : 0 < pstar := by dsimp [pstar]; positivity
  -- Construct compact `K ⊆ Ω` with `tsupport ζ ⊆ interior K`.
  have hdist : ∃ δ₀ > 0, ∀ x ∈ tsupport ζ, Metric.closedBall x δ₀ ⊆ Ω := by
    by_cases hne : (tsupport ζ).Nonempty
    · have hex : ∀ x ∈ tsupport ζ, ∃ r > 0, Metric.ball x (2 * r) ⊆ Ω := fun x hx ↦ by
        obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hΩ x (hζ_sub hx)
        exact ⟨r / 2, by linarith, by simpa [show 2 * (r / 2) = r by ring] using hs⟩
      choose r hr_pos hr_sub using hex
      classical
      obtain ⟨S, hScov⟩ := hζ_cs.isCompact.elim_finite_subcover
        (fun x ↦ if hx : x ∈ tsupport ζ then Metric.ball x (r x hx) else ∅)
        (fun x ↦ by by_cases hx : x ∈ tsupport ζ <;> simp [hx, Metric.isOpen_ball])
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, by
          simp only [hx, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos x hx)⟩)
      let S' : Finset (Fin (n + 3) → ℝ) := S.filter (· ∈ tsupport ζ)
      have hS'ne : S'.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨y, hyS, hyx⟩ := Set.mem_iUnion₂.mp (hScov hx)
        split_ifs at hyx with hy
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hy⟩⟩
        · exact hyx.elim
      obtain ⟨y₀, hy₀, hmin⟩ := S'.exists_min_image
        (fun y ↦ if hy : y ∈ tsupport ζ then r y hy else 1) hS'ne
      let δ₀ : ℝ := if hy : y₀ ∈ tsupport ζ then r y₀ hy else 1
      have hδ₀_pos : 0 < δ₀ := by
        dsimp [δ₀]; rw [dite_eq_left (Finset.mem_filter.mp hy₀).2]; exact hr_pos _ _
      refine ⟨δ₀ / 2, by linarith, fun x hx z hz ↦ ?_⟩
      obtain ⟨y, hyS, hyx⟩ := Set.mem_iUnion₂.mp (hScov hx)
      split_ifs at hyx with hy
      · have hδ_le : δ₀ ≤ r y hy := by
          simpa [δ₀, hy] using hmin y (Finset.mem_filter.mpr ⟨hyS, hy⟩)
        exact hr_sub y hy (by
          calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
            _ ≤ δ₀ / 2 + dist x y := add_le_add_left (Metric.mem_closedBall.mp hz) _
            _ < r y hy + r y hy := by linarith [Metric.mem_ball.mp hyx]
            _ = 2 * r y hy := by ring)
      · exact hyx.elim
    · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hdist
  let K : Set (Fin (n + 3) → ℝ) := (tsupport ζ) + Metric.closedBall (0 : Fin (n + 3) → ℝ) δ₀
  have hK_comp : IsCompact K := by
    change IsCompact (Set.image2 (· + ·) (tsupport ζ) (Metric.closedBall (0 : Fin (n + 3) → ℝ) δ₀))
    rw [← Set.image_prod]
    exact (hζ_cs.isCompact.prod (isCompact_closedBall (0 : Fin (n + 3) → ℝ) δ₀)).image
      continuous_add
  have hK_sub : K ⊆ Ω := by
    rintro z ⟨x, hx, w, hw, rfl⟩
    exact hδ₀_sub x hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
  have hsubK : tsupport ζ ⊆ K := fun x hx ↦
    ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
  obtain ⟨ε, hε_pos, _, hε_le, hu_diff_i, hu_diff_lim, hu_ae, hg_diff_i, hg_diff_lim⟩ :=
    exists_mol_seq_w12 hu hK_sub hK_comp
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ₀)
  let uk : ℕ → (Fin (n + 3) → ℝ) → ℝ := fun k ↦
    molConv (ε (k + N₀)) (hε_pos (k + N₀)) (K.indicator u)
  let gk : ℕ → (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun k x i ↦
    molConv (ε (k + N₀)) (hε_pos (k + N₀)) (K.indicator (fun z ↦ g z i)) x
  let wk : ℕ → (Fin (n + 3) → ℝ) → ℝ := fun k x ↦ ζ x * G (uk k x)
  let hk : ℕ → (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun k x ↦
    G (uk k x) • gradVec ζ x + (ζ x * deriv G (uk k x)) • gk k x
  let h : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun x ↦
    G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x
  have hε_small : ∀ k : ℕ, ε (k + N₀) ≤ δ₀ / 2 := fun k ↦ by
    refine (hε_le (k + N₀)).trans ?_
    have h1 : 2 / δ₀ < ((k + N₀ : ℕ) : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (k + N₀ : ℕ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀)
      linarith
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    simpa [div_eq_mul_inv] using h1.le
  have huk_c1 : ∀ k, ContDiff ℝ 1 (uk k) := fun k ↦
    molConv_contDiff (hε_pos (k + N₀))
      (((hu.u_loc_l1 hK_sub hK_comp).integrable_indicator hK_comp.measurableSet).locallyIntegrable)
  have huk_grad : ∀ k, ∀ x ∈ tsupport ζ, gradVec (uk k) x = gk k x := fun k x hx ↦ by
    ext i
    have hball : Metric.closedBall x (ε (k + N₀)) ⊆ interior K := by
      have hsub : Metric.ball x δ₀ ⊆ K := fun z hz ↦
        ⟨x, hx, z - x, by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (Metric.mem_ball.mp hz).le, by abel⟩
      exact (Metric.closedBall_subset_ball (by linarith [hε_small k])).trans
        ((Metric.isOpen_ball.subset_interior_iff).mpr hsub)
    exact partialDeriv_molConv_eq_molConv_weakGrad hu hK_sub hK_comp (hε_pos (k + N₀)) hball i
  -- Apply `gns_lp_lintegral` (`p = 2`) to each smooth `wk k`!
  have hstep : ∀ k : ℕ,
      (∫⁻ x, ENNReal.ofReal (|wk k x| ^ pstar)) ^ (2 / pstar) ≤
        ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
          ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x)) := fun k ↦ by
    have hwk_c1 : ContDiff ℝ 1 (wk k) := hζ.mul (hG.comp (huk_c1 k))
    have hwk_cs : HasCompactSupport (wk k) := hζ_cs.mul_right
    have hgns := gns_lp_lintegral (n := n + 1) (p := 2) (by norm_num) (by
      show (2 : ℝ) < ((n + 1 + 2 : ℕ) : ℝ); push_cast; linarith) hwk_c1 hwk_cs
    have hpd_eq : ∀ x, gradVec (wk k) x = hk k x := fun x ↦ by
      by_cases hx : x ∈ tsupport ζ
      · ext i; dsimp only [wk, hk, gradVec]
        change partialDeriv (fun y ↦ ζ y * (G ∘ uk k) y) i x = _
        rw [partialDeriv_mul hζ (hG.comp (huk_c1 k)) i x]
        have hcomp : partialDeriv (G ∘ uk k) i x =
            deriv G (uk k x) * partialDeriv (uk k) i x := by
          unfold partialDeriv
          have hd := (hG.differentiable one_ne_zero (uk k x)).hasDerivAt.comp_hasFDerivAt x
            ((huk_c1 k).differentiable one_ne_zero x).hasFDerivAt
          change fderiv ℝ (G ∘ uk k) x (Pi.single i 1) = _
          rw [hd.fderiv]; simp [smul_eq_mul]
        rw [hcomp, ← huk_grad k x hx]; simp [gradVec]; ring
      · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hgrad0 : gradVec ζ x = 0 := by
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
        have hgradw0 : gradVec (wk k) x = 0 := by
          have hnt : x ∉ tsupport (wk k) := fun hm ↦ hx
            (tsupport_mul_subset_left (f := ζ) (g := fun y ↦ G (uk k y)) hm)
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnt (tsupport_fderiv_subset ℝ hm)]; simp
        simp [hk, hζ0, hgrad0, hgradw0]
    have hsc : sobolevConj (n + 1 + 2) 2 = pstar := by
      unfold sobolevConj; dsimp only [pstar, d]; congr 1; push_cast; ring
    have hgamma : gnsGamma (n + 1 + 2) 2 = 2 * (d - 1) / (d - 2) := by
      unfold gnsGamma; dsimp only [d]
    dsimp only at hgns
    rw [hsc, hgamma] at hgns
    -- Rewrite `‖·‖ₑ ^ r` as `ENNReal.ofReal (|·| ^ r)`.
    have hrew_l : ∀ (f : (Fin (n + 3) → ℝ) → ℝ) (r : ℝ), 0 ≤ r →
        (∫⁻ x, ‖f x‖ₑ ^ r) = ∫⁻ x, ENNReal.ofReal (|f x| ^ r) := fun f r hr ↦
      lintegral_congr fun x ↦ by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]
    rw [hrew_l (wk k) pstar hpstar_pos.le] at hgns
    have hrew_sum : ∑ i : Fin (n + 1 + 2),
        (∫⁻ x, ‖partialDeriv (wk k) i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ =
        ∑ i : Fin (n + 3),
          (∫⁻ x, ENNReal.ofReal (partialDeriv (wk k) i x ^ 2)) ^ (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrew_l (partialDeriv (wk k) i) 2 (by norm_num), one_div]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrew_sum] at hgns
    -- Square `hgns` and apply Cauchy–Schwarz `(∑_i a_i)² ≤ d * ∑_i a_i²`!
    have hsq := ENNReal.rpow_le_rpow hgns (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (pstar)⁻¹ * 2 = 2 / pstar by ring] at hsq
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hsq
    have h2eq : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
    have hcs_sum : (∑ i : Fin (n + 3),
        (∫⁻ x, ENNReal.ofReal (partialDeriv (wk k) i x ^ 2)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
        ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x)) := by
      rw [h2eq]
      let a : Fin (n + 3) → ℝ≥0∞ := fun i ↦
        (∫⁻ x, ENNReal.ofReal (partialDeriv (wk k) i x ^ 2)) ^ (1 / 2 : ℝ)
      have hsum_a : ∑ i : Fin (n + 3), a i ^ 2 = ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x)) := by
        have hsq_i : ∀ i : Fin (n + 3), a i ^ 2 =
            ∫⁻ x, ENNReal.ofReal (partialDeriv (wk k) i x ^ 2) := fun i ↦ by
          dsimp only [a]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        simp_rw [hsq_i]
        have hls := lintegral_finsetSum (μ := volume) Finset.univ
          (f := fun i x ↦ ENNReal.ofReal (partialDeriv (wk k) i x ^ 2)) fun i _ ↦
          ENNReal.measurable_ofReal.comp ((continuous_partialDeriv hwk_c1 i).pow 2).measurable
        rw [← hls]
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        congr 1; rw [← hpd_eq x]; rfl
      rw [← hsum_a]
      by_cases htop : ∃ i : Fin (n + 3), a i = ⊤
      · obtain ⟨i, hi⟩ := htop
        have htop_s : a i ^ 2 ≤ ∑ j : Fin (n + 3), a j ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
        rw [hi, ENNReal.top_pow two_ne_zero] at htop_s
        have hs_eq : ∑ j : Fin (n + 3), a j ^ 2 = ⊤ := top_unique htop_s
        have hd_ne : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        rw [hs_eq, ENNReal.mul_top hd_ne]; exact le_top
      · push Not at htop
        have hreal : (∑ i : Fin (n + 3), (a i).toReal) ^ 2 ≤
            d * ∑ i : Fin (n + 3), (a i).toReal ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin (n + 3) ↦ (1 : ℝ)) (fun i ↦ (a i).toReal)
          simpa [d, Fintype.card_fin] using this
        have h1 : (∑ i : Fin (n + 3), a i) ^ 2 =
            ENNReal.ofReal ((∑ i : Fin (n + 3), (a i).toReal) ^ 2) := by
          rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (htop i)).symm
        have h2 : ENNReal.ofReal d * ∑ i : Fin (n + 3), a i ^ 2 =
            ENNReal.ofReal (d * ∑ i : Fin (n + 3), (a i).toReal ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i)]
        rw [h1, h2]; exact ENNReal.ofReal_le_ofReal hreal
    have hconst : ENNReal.ofReal (2 * (d - 1) / (d - 2) / (2 * d)) ^ (2 : ℝ) * ENNReal.ofReal d =
        ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) := by
      have hd_pos : 0 < d := by linarith
      have hsq : ENNReal.ofReal (2 * (d - 1) / (d - 2) / (2 * d)) ^ (2 : ℝ) =
          ENNReal.ofReal ((2 * (d - 1) / (d - 2) / (2 * d)) ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith))
            (by linarith)) (by positivity)) (by norm_num), Real.rpow_two]
      rw [hsq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hd_pos.ne']
    calc (∫⁻ x, ENNReal.ofReal (|wk k x| ^ pstar)) ^ (2 / pstar)
        ≤ ENNReal.ofReal (2 * (d - 1) / (d - 2) / (2 * ((n + 1 + 2 : ℕ) : ℝ))) ^ (2 : ℝ) *
            (∑ i : Fin (n + 3),
              (∫⁻ x, ENNReal.ofReal (partialDeriv (wk k) i x ^ 2)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := hsq
      _ ≤ ENNReal.ofReal (2 * (d - 1) / (d - 2) / (2 * d)) ^ (2 : ℝ) *
            (ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x))) := by
          gcongr
      _ = ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
            ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x)) := by
          rw [← mul_assoc, hconst]
  -- Pass `k → ∞`: Fatou on LHS (before raising to `2 / pstar`), `L²` convergence on RHS!
  have hLip_G : ∀ s t : ℝ, |G s - G t| ≤ L * |s - t| := fun s t ↦ by
    have hlip : LipschitzWith ⟨L, hL_nn⟩ G :=
      lipschitzWith_of_nnnorm_deriv_le (hG.differentiable one_ne_zero) fun r ↦ by
        change ‖deriv G r‖ ≤ L; simpa [Real.norm_eq_abs] using hG' r
    have h := hlip.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  have hL2_rhs : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x))) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (euclNormSq (h x)))) := by
    obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
    obtain ⟨Mg, hMg⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2).continuousOn
    set Cζ : ℝ := max Mζ 0
    set Cg : ℝ := max Mg 0
    have hζ_bd : ∀ x, |ζ x| ≤ Cζ := fun x ↦ by
      by_cases hx : x ∈ tsupport ζ
      · exact (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
    have hgradζ_bd : ∀ x, euclNormSq (gradVec ζ x) ≤ Cg := fun x ↦ by
      by_cases hx : x ∈ tsupport ζ
      · have hm := hMg x hx
        simp only [Pi.pow_apply, Real.norm_eq_abs] at hm
        exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
      · have h0 : gradVec ζ x = 0 := by
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
        rw [h0]; simp [euclNormSq, Cg]
    have hzero_hk : ∀ k, ∀ x ∉ tsupport ζ, hk k x = 0 := fun k x hx ↦ by
      have h0 : gradVec ζ x = 0 := by
        ext i; unfold gradVec partialDeriv
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
      simp [hk, image_eq_zero_of_notMem_tsupport hx, h0]
    have hzero_h : ∀ x ∉ tsupport ζ, h x = 0 := fun x hx ↦ by
      have h0 : gradVec ζ x = 0 := by
        ext i; unfold gradVec partialDeriv
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
      simp [h, image_eq_zero_of_notMem_tsupport hx, h0]
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin (n + 3),
        ∫ x in tsupport ζ, (hk k x i) ^ 2) atTop
        (𝓝 (∑ i : Fin (n + 3), ∫ x in tsupport ζ, (h x i) ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hhi_m : MemLp (fun x ↦ h x i) 2 (volume.restrict (tsupport ζ)) := by
        have h1 : MemLp (fun x ↦ G (u x) * gradVec ζ x i) 2 (volume.restrict (tsupport ζ)) := by
          have hu2 := hu.u_loc_l2 (tsupport ζ) hζ_sub hζ_cs.isCompact
          refine (memLp_two_iff_integrable_sq
            ((hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hζ_sub)).mul
              (continuous_partialDeriv hζ i).aestronglyMeasurable)).mpr ?_
          refine (((integrableOn_const (C := 2 * G 0 ^ 2) hζ_cs.isCompact.measure_lt_top.ne).add
            (hu2.const_mul (2 * L ^ 2))).const_mul Cg).mono'
            (((hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hζ_sub)).mul
              (continuous_partialDeriv hζ i).aestronglyMeasurable).pow 2)
            (Eventually.of_forall fun x ↦ by
              simp only [Pi.mul_apply, Real.norm_eq_abs]
              rw [abs_of_nonneg (sq_nonneg _), mul_pow]
              have hfb : |G (u x)| ≤ |G 0| + L * |u x| := by
                have := hLip_G (u x) 0; simp only [sub_zero] at this
                linarith [abs_sub_abs_le_abs_sub (G (u x)) (G 0)]
              have hf2 : G (u x) ^ 2 ≤ 2 * G 0 ^ 2 + 2 * L ^ 2 * u x ^ 2 := by
                have hsq : G (u x) ^ 2 ≤ (|G 0| + L * |u x|) ^ 2 := by
                  rw [← sq_abs (G (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) hfb 2
                nlinarith [sq_abs (G 0), sq_abs (u x), sq_nonneg (|G 0| - L * |u x|)]
              have hg2 : gradVec ζ x i ^ 2 ≤ Cg :=
                (euclNormSq_le_sum_sq _ i).trans (hgradζ_bd x)
              calc G (u x) ^ 2 * gradVec ζ x i ^ 2
                  ≤ (2 * G 0 ^ 2 + 2 * L ^ 2 * u x ^ 2) * Cg :=
                    mul_le_mul hf2 hg2 (sq_nonneg _) (by positivity)
                _ = Cg * (2 * G 0 ^ 2 + 2 * L ^ 2 * u x ^ 2) := by ring)
            -- adjust const factor
        exact (h1.add (by
          refine (memLp_two_iff_integrable_sq
            ((hζ.continuous.aestronglyMeasurable.mul
              ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
                (hu.u_meas.mono_set hζ_sub))).mul ((hu.g_meas i).mono_set hζ_sub))).mpr ?_
          refine ((hu.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact).const_mul (Cζ ^ 2 *
            L ^ 2)).mono'
            (((hζ.continuous.aestronglyMeasurable.mul
              ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
                (hu.u_meas.mono_set hζ_sub))).mul ((hu.g_meas i).mono_set hζ_sub)).pow 2)
            (Eventually.of_forall fun x ↦ by
              simp only [Pi.mul_apply, Real.norm_eq_abs]
              rw [abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
              have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
                rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ_bd x) 2
              have hd2 : deriv G (u x) ^ 2 ≤ L ^ 2 := by
                rw [← sq_abs (deriv G (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) (hG' (u x)) 2
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hz2 hd2 (sq_nonneg _) (by positivity)) (sq_nonneg _))))
      have hhk_m : ∀ k, MemLp (fun x ↦ hk k x i) 2 (volume.restrict (tsupport ζ)) := fun k ↦ by
        have hg_c : Continuous (fun x ↦ gk k x i) :=
          (molConv_contDiff (hε_pos (k + N₀))
            (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous
        have hc : Continuous (fun x ↦ hk k x i) :=
          ((hG.continuous.comp (huk_c1 k).continuous).mul (continuous_partialDeriv hζ i)).add
            ((hζ.continuous.mul ((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous)).mul hg_c)
        exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
          ((hc.pow 2).continuousOn.integrableOn_compact hζ_cs.isCompact)
      refine tendsto_integral_sq_of_sub_sq hhi_m hhk_m ?_
      have h1 : Tendsto (fun k ↦ ∫ x in tsupport ζ,
          ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
          have hdom := ((hu_diff_i (k + N₀)).const_mul (L ^ 2 * Cg)).integrableOn (s := tsupport ζ)
          have hpt : ∀ x ∈ tsupport ζ,
              ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2 ≤
                (L ^ 2 * Cg) * (uk k x - K.indicator u x) ^ 2 := fun x hx ↦ by
            rw [Set.indicator_of_mem (hsubK hx), mul_pow]
            have hf2 : (G (uk k x) - G (u x)) ^ 2 ≤ L ^ 2 * (uk k x - u x) ^ 2 := by
              have := hLip_G (uk k x) (u x)
              nlinarith [sq_abs (G (uk k x) - G (u x)), sq_abs (uk k x - u x),
                abs_nonneg (uk k x - u x), abs_nonneg (G (uk k x) - G (u x))]
            exact (mul_le_mul hf2 ((euclNormSq_le_sum_sq _ i).trans (hgradζ_bd x))
              (sq_nonneg _) (by positivity)).trans_eq (by ring)
          have hi := hdom.mono'
            ((((hG.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable.sub
              (hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hζ_sub))).mul
              (continuous_partialDeriv hζ i).aestronglyMeasurable).pow 2)
            (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x hx)
          exact (setIntegral_mono_on hi hdom hζ_cs.isCompact.isClosed.measurableSet hpt).trans
            ((setIntegral_le_integral ((hu_diff_i (k + N₀)).const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))).trans_eq
              (integral_const_mul _ _)))
          (by simpa using (hu_diff_lim.comp (tendsto_add_atTop_nat N₀)).const_mul (L ^ 2 * Cg))
      have h2 : Tendsto (fun k ↦ ∫ x in tsupport ζ,
          (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
          have hdom := ((hg_diff_i (k + N₀) i).const_mul (Cζ ^ 2 * L ^ 2)).integrableOn
            (s := tsupport ζ)
          have hpt : ∀ x ∈ tsupport ζ,
              (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2 ≤
                (Cζ ^ 2 * L ^ 2) * (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 := fun x hx ↦ by
            rw [Set.indicator_of_mem (hsubK hx), mul_pow, mul_pow]
            have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
              have := hζ_bd x; nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
            have hd2 : deriv G (uk k x) ^ 2 ≤ L ^ 2 := by
              have := hG' (uk k x); nlinarith [sq_abs (deriv G (uk k x)),
                abs_nonneg (deriv G (uk k x))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz2 hd2 (sq_nonneg _) (by positivity)) (sq_nonneg _)
          have hgm : Continuous (fun x ↦ gk k x i) :=
            (molConv_contDiff (hε_pos (k + N₀))
              (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
                hK_comp.measurableSet).locallyIntegrable)).continuous
          have hi := hdom.mono'
            (((hζ.continuous.aestronglyMeasurable.mul
              ((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable).mul
              (hgm.aestronglyMeasurable.sub ((hu.g_meas i).mono_set hζ_sub))).pow 2)
            (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x hx)
          exact (setIntegral_mono_on hi hdom hζ_cs.isCompact.isClosed.measurableSet hpt).trans
            ((setIntegral_le_integral ((hg_diff_i (k + N₀) i).const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))).trans_eq
              (integral_const_mul _ _)))
          (by
            have h := Tendsto.const_mul (Cζ ^ 2 * L ^ 2)
              ((hg_diff_lim i).comp (tendsto_add_atTop_nat N₀))
            simpa using h)
      have h3 : Tendsto (fun k ↦ ∫ x in tsupport ζ,
          (ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2) atTop (𝓝 0) := by
        simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
          (F := fun k x ↦ (ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2)
          (f := fun _ ↦ (0 : ℝ))
          (fun x ↦ (4 * Cζ ^ 2 * L ^ 2) * g x i ^ 2)
          (fun k ↦ ((hζ.continuous.aestronglyMeasurable.mul
            (((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable.sub
              ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
                (hu.u_meas.mono_set hζ_sub)))).mul
            ((hu.g_meas i).mono_set hζ_sub)).pow 2)
          ((hu.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact).const_mul _)
          (fun k ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
            have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
              have := hζ_bd x; nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
            have hd2 : (deriv G (uk k x) - deriv G (u x)) ^ 2 ≤ 4 * L ^ 2 := by
              have ha := hG' (uk k x); have hb := hG' (u x)
              have := (abs_sub (deriv G (uk k x)) (deriv G (u x))).trans (add_le_add ha hb)
              nlinarith [sq_abs (deriv G (uk k x) - deriv G (u x)),
                abs_nonneg (deriv G (uk k x) - deriv G (u x))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz2 hd2 (sq_nonneg _) (by positivity) |>.trans_eq (by ring))
              (sq_nonneg _))
          (by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubK hu_ae] with x hx
            have ht := (hG.continuous_deriv le_rfl).continuousAt.tendsto.comp
              (hx.comp (tendsto_add_atTop_nat N₀))
            simpa using (((ht.sub_const (deriv G (u x))).const_mul (ζ x)).mul_const (g x i)).pow 2)
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using ((h1.const_mul 2).add (h2.const_mul 4)).add (h3.const_mul 4))
      have hi1 : IntegrableOn (fun x ↦ ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2)
          (tsupport ζ) volume := by
        refine ((hu_diff_i (k + N₀)).const_mul (L ^ 2 * Cg)).integrableOn.mono'
          ((((hG.continuous.comp (huk_c1 k).continuous).aestronglyMeasurable.sub
            (hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hζ_sub))).mul
            (continuous_partialDeriv hζ i).aestronglyMeasurable).pow 2)
          (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Set.indicator_of_mem (hsubK hx),
              mul_pow]
            have := hLip_G (uk k x) (u x)
            have hf2 : (G (uk k x) - G (u x)) ^ 2 ≤ L ^ 2 * (uk k x - u x) ^ 2 := by
              nlinarith [sq_abs (G (uk k x) - G (u x)), sq_abs (uk k x - u x),
                abs_nonneg (uk k x - u x), abs_nonneg (G (uk k x) - G (u x))]
            exact (mul_le_mul hf2 ((euclNormSq_le_sum_sq _ i).trans (hgradζ_bd x))
              (sq_nonneg _) (by positivity)).trans_eq (by ring))
      have hi2 : IntegrableOn (fun x ↦ (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2)
          (tsupport ζ) volume := by
        have hgm : Continuous (fun x ↦ gk k x i) :=
          (molConv_contDiff (hε_pos (k + N₀))
            (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous
        refine ((hg_diff_i (k + N₀) i).const_mul (Cζ ^ 2 * L ^ 2)).integrableOn.mono'
          (((hζ.continuous.aestronglyMeasurable.mul
            ((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable).mul
            (hgm.aestronglyMeasurable.sub ((hu.g_meas i).mono_set hζ_sub))).pow 2)
          (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Set.indicator_of_mem (hsubK hx),
              mul_pow, mul_pow]
            have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
              have := hζ_bd x; nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
            have hd2 : deriv G (uk k x) ^ 2 ≤ L ^ 2 := by
              have := hG' (uk k x); nlinarith [sq_abs (deriv G (uk k x)),
                abs_nonneg (deriv G (uk k x))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz2 hd2 (sq_nonneg _) (by positivity)) (sq_nonneg _))
      have hi3 : IntegrableOn (fun x ↦ (ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2)
          (tsupport ζ) volume := by
        refine ((hu.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact).const_mul
          (4 * Cζ ^ 2 * L ^ 2)).mono'
          (((hζ.continuous.aestronglyMeasurable.mul
            (((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable.sub
              ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
                (hu.u_meas.mono_set hζ_sub)))).mul
            ((hu.g_meas i).mono_set hζ_sub)).pow 2)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
            have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
              have := hζ_bd x; nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
            have hd2 : (deriv G (uk k x) - deriv G (u x)) ^ 2 ≤ 4 * L ^ 2 := by
              have ha := hG' (uk k x); have hb := hG' (u x)
              have := (abs_sub (deriv G (uk k x)) (deriv G (u x))).trans (add_le_add ha hb)
              nlinarith [sq_abs (deriv G (uk k x) - deriv G (u x)),
                abs_nonneg (deriv G (uk k x) - deriv G (u x))]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul hz2 hd2 (sq_nonneg _) (by positivity)).trans_eq (by ring)) (sq_nonneg _))
      have hpt : ∀ x, (hk k x i - h x i) ^ 2 ≤
          2 * ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2 +
          4 * (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2 +
          4 * (ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2 := fun x ↦ by
        have : hk k x i - h x i = (G (uk k x) - G (u x)) * gradVec ζ x i +
            (ζ x * deriv G (uk k x) * (gk k x i - g x i) +
              ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) := by
          dsimp only [hk, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this]
        nlinarith [sq_nonneg ((G (uk k x) - G (u x)) * gradVec ζ x i -
            (ζ x * deriv G (uk k x) * (gk k x i - g x i) +
              ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i)),
          sq_nonneg (ζ x * deriv G (uk k x) * (gk k x i - g x i) -
            ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i)]
      have hdi : IntegrableOn (fun x ↦ (hk k x i - h x i) ^ 2) (tsupport ζ) volume :=
        (memLp_two_iff_integrable_sq
          ((hhk_m k).sub hhi_m).aestronglyMeasurable).mp ((hhk_m k).sub hhi_m)
      calc ∫ x in tsupport ζ, (hk k x i - h x i) ^ 2
          ≤ ∫ x in tsupport ζ, (2 * ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2 +
              4 * (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2 +
              4 * (ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2) :=
            integral_mono hdi (((hi1.const_mul 2).add (hi2.const_mul 4)).add (hi3.const_mul 4)) hpt
        _ = 2 * (∫ x in tsupport ζ, ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2) +
            4 * (∫ x in tsupport ζ, (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2) +
            4 * (∫ x in tsupport ζ,
              (ζ x * (deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2) := by
            rw [integral_add (f := fun x ↦
                  2 * ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2 +
                  4 * (ζ x * deriv G (uk k x) * (gk k x i - g x i)) ^ 2)
                ((hi1.const_mul 2).add (hi2.const_mul 4)) (hi3.const_mul 4),
              integral_add (f := fun x ↦ 2 * ((G (uk k x) - G (u x)) * gradVec ζ x i) ^ 2)
                (hi1.const_mul 2) (hi2.const_mul 4),
              integral_const_mul, integral_const_mul, integral_const_mul]
    have hlint_eq_sum : ∀ (v : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)),
        (∀ x ∉ tsupport ζ, v x = 0) →
        (∀ i, IntegrableOn (fun x ↦ (v x i) ^ 2) (tsupport ζ) volume) →
        ∫⁻ x, ENNReal.ofReal (euclNormSq (v x)) =
          ENNReal.ofReal (∑ i : Fin (n + 3), ∫ x in tsupport ζ, (v x i) ^ 2) :=
      fun v hv0 hvi ↦ by
        have hsum_i : IntegrableOn (fun x ↦ euclNormSq (v x)) (tsupport ζ) volume :=
          integrable_finsetSum Finset.univ fun i _ ↦ hvi i
        have hfull : Integrable (fun x ↦ euclNormSq (v x)) volume := by
          rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ζ)
            (fun x hx ↦ by by_contra hm; exact hx (by simp [hv0 x hm, euclNormSq]))]
          exact hsum_i
        rw [← ofReal_integral_eq_lintegral_ofReal hfull
            (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ) fun x hx ↦ by
            simp [hv0 x hx, euclNormSq],
          show (∫ x in tsupport ζ, euclNormSq (v x)) = _ from
            integral_finsetSum Finset.univ fun i _ ↦ hvi i]
    have h_l2 : ∀ i, IntegrableOn (fun x ↦ (h x i) ^ 2) (tsupport ζ) volume := fun i ↦ by
      have hu2 := hu.u_loc_l2 (tsupport ζ) hζ_sub hζ_cs.isCompact
      have hg2 := hu.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
      refine ((((integrableOn_const (C := 2 * G 0 ^ 2) hζ_cs.isCompact.measure_lt_top.ne).add
        (hu2.const_mul (2 * L ^ 2))).const_mul (2 * Cg)).add
        (hg2.const_mul (2 * Cζ ^ 2 * L ^ 2))).mono'
        (((hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hζ_sub)).mul
          (continuous_partialDeriv hζ i).aestronglyMeasurable).add
          ((hζ.continuous.aestronglyMeasurable.mul
            ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
              (hu.u_meas.mono_set hζ_sub))).mul ((hu.g_meas i).mono_set hζ_sub)) |>.pow 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hfb : |G (u x)| ≤ |G 0| + L * |u x| := by
            have := hLip_G (u x) 0; simp only [sub_zero] at this
            linarith [abs_sub_abs_le_abs_sub (G (u x)) (G 0)]
          have hf2 : G (u x) ^ 2 ≤ 2 * G 0 ^ 2 + 2 * L ^ 2 * u x ^ 2 := by
            have hsq : G (u x) ^ 2 ≤ (|G 0| + L * |u x|) ^ 2 := by
              rw [← sq_abs (G (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) hfb 2
            nlinarith [sq_abs (G 0), sq_abs (u x), sq_nonneg (|G 0| - L * |u x|)]
          have hgζ : gradVec ζ x i ^ 2 ≤ Cg := (euclNormSq_le_sum_sq _ i).trans (hgradζ_bd x)
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ_bd x) 2
          have hd2 : deriv G (u x) ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs (deriv G (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) (hG' (u x)) 2
          dsimp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : (G (u x) * gradVec ζ x i) ^ 2 ≤ (2 * G 0 ^ 2 + 2 * L ^ 2 * u x ^ 2) * Cg := by
            rw [mul_pow]; exact mul_le_mul hf2 hgζ (sq_nonneg _) (by positivity)
          have h2 : (ζ x * deriv G (u x) * g x i) ^ 2 ≤ Cζ ^ 2 * L ^ 2 * g x i ^ 2 := by
            rw [mul_pow, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz2 hd2 (sq_nonneg _) (by positivity)) (sq_nonneg _)
          nlinarith [sq_nonneg (G (u x) * gradVec ζ x i - ζ x * deriv G (u x) * g x i)])
    have hk_l2 : ∀ k i, IntegrableOn (fun x ↦ (hk k x i) ^ 2) (tsupport ζ) volume := fun k i ↦ by
      have hg_c : Continuous (fun x ↦ gk k x i) :=
        (molConv_contDiff (hε_pos (k + N₀))
          (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
            hK_comp.measurableSet).locallyIntegrable)).continuous
      exact ((((hG.continuous.comp (huk_c1 k).continuous).mul (continuous_partialDeriv hζ i)).add
        ((hζ.continuous.mul ((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous)).mul hg_c)
        ).pow 2).continuousOn.integrableOn_compact hζ_cs.isCompact
    rw [hlint_eq_sum h hzero_h h_l2]
    have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum_lim
    exact hlim'.congr fun k ↦ (hlint_eq_sum (hk k) (hzero_hk k) (hk_l2 k)).symm
  have h1_fatou : ∫⁻ x, ENNReal.ofReal (|ζ x * G (u x)| ^ pstar) ≤
      liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (|wk k x| ^ pstar)) atTop := by
    have hae : ∀ᵐ x ∂volume,
        ENNReal.ofReal (|ζ x * G (u x)| ^ pstar) =
          liminf (fun k ↦ ENNReal.ofReal (|wk k x| ^ pstar)) atTop := by
      have hae_z : ∀ᵐ x ∂volume, x ∈ tsupport ζ →
          Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)) := by
        have := (ae_restrict_iff' hζ_cs.isCompact.isClosed.measurableSet).mp
          (ae_restrict_of_ae_restrict_of_subset hsubK hu_ae)
        filter_upwards [this] with x hx hxz
        exact (hx hxz).comp (tendsto_add_atTop_nat N₀)
      filter_upwards [hae_z] with x hx
      by_cases hxz : x ∈ tsupport ζ
      · have ht : Tendsto (fun k ↦ ENNReal.ofReal (|wk k x| ^ pstar)) atTop
            (𝓝 (ENNReal.ofReal (|ζ x * G (u x)| ^ pstar))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((Real.continuous_rpow_const hpstar_pos.le).continuousAt.tendsto).comp
              (continuous_abs.continuousAt.tendsto.comp
                (((hG.continuous.continuousAt.tendsto.comp (hx hxz)).const_mul (ζ x)))))
        exact ht.liminf_eq.symm
      · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxz
        simp [wk, hζ0, Real.zero_rpow hpstar_pos.ne']
    calc ∫⁻ x, ENNReal.ofReal (|ζ x * G (u x)| ^ pstar)
        = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (|wk k x| ^ pstar)) atTop :=
          lintegral_congr_ae hae
      _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (|wk k x| ^ pstar)) atTop :=
          lintegral_liminf_le' fun k ↦
            (ENNReal.measurable_ofReal.comp
              (((hζ.continuous.mul (hG.continuous.comp (huk_c1
                k).continuous)).abs).measurable.pow_const
                pstar)).aemeasurable
  have hstep' : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal (|wk k x| ^ pstar) ≤
        (ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
          ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x))) ^ (pstar / 2) := fun k ↦ by
    have := ENNReal.rpow_le_rpow (hstep k) (by positivity : 0 ≤ pstar / 2)
    rwa [← ENNReal.rpow_mul, show (2 / pstar) * (pstar / 2) = 1 by field_simp [hpstar_pos.ne'],
      ENNReal.rpow_one] at this
  have hlim_rhs : Tendsto (fun k ↦
      (ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (hk k x))) ^ (pstar / 2)) atTop
      (𝓝 ((ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (h x))) ^ (pstar / 2))) :=
    (ENNReal.continuous_rpow_const (y := pstar / 2)).continuousAt.tendsto.comp
      ((ENNReal.Tendsto.const_mul hL2_rhs (Or.inr ENNReal.ofReal_ne_top)))
  have hfinal_raw : ∫⁻ x, ENNReal.ofReal (|ζ x * G (u x)| ^ pstar) ≤
      (ENNReal.ofReal (((d - 1) / (d - 2)) ^ 2 / d) *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (h x))) ^ (pstar / 2) :=
    h1_fatou.trans ((liminf_le_liminf (Eventually.of_forall hstep')).trans_eq hlim_rhs.liminf_eq)
  have := ENNReal.rpow_le_rpow hfinal_raw (by positivity : 0 ≤ 2 / pstar)
  rwa [← ENNReal.rpow_mul, show (pstar / 2) * (2 / pstar) = 1 by field_simp [hpstar_pos.ne'],
    ENNReal.rpow_one] at this

-- Elaborates full mollifier-DCT weak Poincaré–Wirtinger estimate in one theorem.
-- Elaborates full mollifier-DCT weak Poincaré-Wirtinger estimate.
set_option maxHeartbeats 800000 in
-- Higher maxHeartbeats required for large mollifier-DCT elaboration.
/-- **Weak Poincaré–Wirtinger inequality on an axis-aligned box `Q = pwBox a b ⊆ Ω`**
for `G(u)` with `u ∈ W^{1,2}_loc(Ω)` and globally Lipschitz `C¹` `G : ℝ → ℝ`
(dimension-free constant `M² / 2` inherited from `poincare_wirtinger_box_l2`!). -/
theorem poincare_wirtinger_box_weak {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {a b : Fin d → ℝ} {M : ℝ}
    (hab : ∀ i, a i < b i) (hM : ∀ i, b i - a i ≤ M) (hM_nn : 0 ≤ M)
    (hcl_sub : (Set.univ.pi fun i ↦ Icc (a i) (b i)) ⊆ Ω)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakGradLoc Ω u g)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {L : ℝ} (hL_nn : 0 ≤ L)
    (hG' : ∀ t : ℝ, |deriv G t| ≤ L) :
    let Q := pwBox a b
    let avg : ℝ := (∏ i : Fin d, (b i - a i))⁻¹ * ∫ x in Q, G (u x)
    ∫ x in Q, (G (u x) - avg) ^ 2 ≤
      (M ^ 2 / 2) * ∫ x in Q, deriv G (u x) ^ 2 * euclNormSq (g x) := by
  intro Q avg
  let Qcl : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (b i)
  have hQcl_comp : IsCompact Qcl := isCompact_univ_pi fun i ↦ isCompact_Icc
  have hQ_sub_Qcl : Q ⊆ Qcl := fun x hx i _ ↦ Ioc_subset_Icc_self (hx i (Set.mem_univ i))
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hQ_lt : volume Q < ⊤ := lt_of_le_of_lt (measure_mono hQ_sub_Qcl) hQcl_comp.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_lt⟩
  -- Thicken `Qcl` slightly inside open `Ω`.
  have hdist : ∃ δ₀ > 0, ∀ x ∈ Qcl, Metric.closedBall x δ₀ ⊆ Ω := by
    by_cases hne : Qcl.Nonempty
    · have hex : ∀ x ∈ Qcl, ∃ r > 0, Metric.ball x (2 * r) ⊆ Ω := fun x hx ↦ by
        obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hΩ x (hcl_sub hx)
        exact ⟨r / 2, by linarith, by simpa [show 2 * (r / 2) = r by ring] using hs⟩
      choose r hr_pos hr_sub using hex
      classical
      obtain ⟨S, hScov⟩ := hQcl_comp.elim_finite_subcover
        (fun x ↦ if hx : x ∈ Qcl then Metric.ball x (r x hx) else ∅)
        (fun x ↦ by by_cases hx : x ∈ Qcl <;> simp [hx, Metric.isOpen_ball])
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, by
          simp only [hx, ↓reduceDIte]; exact Metric.mem_ball_self (hr_pos x hx)⟩)
      let S' : Finset (Fin d → ℝ) := S.filter (· ∈ Qcl)
      have hS'ne : S'.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨y, hyS, hyx⟩ := Set.mem_iUnion₂.mp (hScov hx)
        split_ifs at hyx with hy
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hy⟩⟩
        · exact hyx.elim
      obtain ⟨y₀, hy₀, hmin⟩ := S'.exists_min_image
        (fun y ↦ if hy : y ∈ Qcl then r y hy else 1) hS'ne
      let δ₀ : ℝ := if hy : y₀ ∈ Qcl then r y₀ hy else 1
      have hδ₀_pos : 0 < δ₀ := by
        dsimp [δ₀]; rw [dite_eq_left (Finset.mem_filter.mp hy₀).2]; exact hr_pos _ _
      refine ⟨δ₀ / 2, by linarith, fun x hx z hz ↦ ?_⟩
      obtain ⟨y, hyS, hyx⟩ := Set.mem_iUnion₂.mp (hScov hx)
      split_ifs at hyx with hy
      · have hδ_le : δ₀ ≤ r y hy := by
          simpa [δ₀, hy] using hmin y (Finset.mem_filter.mpr ⟨hyS, hy⟩)
        exact hr_sub y hy (by
          calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
            _ ≤ δ₀ / 2 + dist x y := add_le_add_left (Metric.mem_closedBall.mp hz) _
            _ < r y hy + r y hy := by linarith [Metric.mem_ball.mp hyx]
            _ = 2 * r y hy := by ring)
      · exact hyx.elim
    · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hdist
  let K : Set (Fin d → ℝ) := Set.image2 (· + ·) Qcl (Metric.closedBall (0 : Fin d → ℝ) δ₀)
  have hK_comp : IsCompact K := by
    change IsCompact (Set.image2 (· + ·) Qcl (Metric.closedBall (0 : Fin d → ℝ) δ₀))
    rw [← Set.image_prod]
    exact (hQcl_comp.prod (isCompact_closedBall (0 : Fin d → ℝ) δ₀)).image continuous_add
  have hK_sub : K ⊆ Ω := by
    rintro z ⟨x, hx, w, hw, rfl⟩
    exact hδ₀_sub x hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
  have hsubK : Qcl ⊆ K := fun x hx ↦ ⟨x, hx, 0, Metric.mem_closedBall_self hδ₀_pos.le, add_zero x⟩
  have hQ_subK : Q ⊆ K := hQ_sub_Qcl.trans hsubK
  obtain ⟨ε, hε_pos, _, hε_le, hu_diff_i, hu_diff_lim, hu_ae, hg_diff_i, hg_diff_lim⟩ :=
    exists_mol_seq_w12 hu hK_sub hK_comp
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ₀)
  let uk : ℕ → (Fin d → ℝ) → ℝ := fun k ↦ molConv (ε (k + N₀)) (hε_pos (k + N₀)) (K.indicator u)
  let gk : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun k x i ↦
    molConv (ε (k + N₀)) (hε_pos (k + N₀)) (K.indicator (fun z ↦ g z i)) x
  let wk : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦ G (uk k x)
  let avgk : ℕ → ℝ := fun k ↦ (∏ i : Fin d, (b i - a i))⁻¹ * ∫ x in Q, wk k x
  have hε_small : ∀ k : ℕ, ε (k + N₀) ≤ δ₀ / 2 := fun k ↦ by
    refine (hε_le (k + N₀)).trans ?_
    have h1 : 2 / δ₀ < ((k + N₀ : ℕ) : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (k + N₀ : ℕ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀)
      linarith
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    simpa [div_eq_mul_inv] using h1.le
  have huk_c1 : ∀ k, ContDiff ℝ 1 (uk k) := fun k ↦
    molConv_contDiff (hε_pos (k + N₀))
      (((hu.u_loc_l1 hK_sub hK_comp).integrable_indicator hK_comp.measurableSet).locallyIntegrable)
  have huk_grad : ∀ k, ∀ x ∈ Qcl, gradVec (uk k) x = gk k x := fun k x hx ↦ by
    ext i
    have hball : Metric.closedBall x (ε (k + N₀)) ⊆ interior K := by
      have hsub : Metric.ball x δ₀ ⊆ K := fun z hz ↦
        ⟨x, hx, z - x, by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (Metric.mem_ball.mp hz).le, by abel⟩
      exact (Metric.closedBall_subset_ball (by linarith [hε_small k])).trans
        ((Metric.isOpen_ball.subset_interior_iff).mpr hsub)
    exact partialDeriv_molConv_eq_molConv_weakGrad hu hK_sub hK_comp (hε_pos (k + N₀)) hball i
  -- Apply `poincare_wirtinger_box_l2` to `wk k = G ∘ uk k`.
  have hpw_k : ∀ k : ℕ,
      ∫ x in Q, (wk k x - avgk k) ^ 2 ≤
        (M ^ 2 / 2) * ∫ x in Q, deriv G (uk k x) ^ 2 * euclNormSq (gk k x) := fun k ↦ by
    let duk : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ deriv G (uk k x) * gk k x i
    have hdu_c : ∀ i : Fin d, ContinuousOn (duk i) Qcl := fun i ↦ by
      have hgc : Continuous (fun x ↦ gk k x i) :=
        (molConv_contDiff (hε_pos (k + N₀))
          (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
            hK_comp.measurableSet).locallyIntegrable)).continuous
      exact (((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).mul hgc).continuousOn
    have hderiv : ∀ (i : Fin d) (x : Fin d → ℝ),
        (∀ j : Fin d, x j ∈ Icc (a j) (b j)) →
        HasDerivWithinAt (fun s ↦ wk k (Function.update x i s)) (duk i x) (Icc (a i) (b i)) (x i) :=
      fun i x hx ↦ by
        have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
          rw [hasDerivAt_pi]; intro j
          by_cases hj : j = i
          · subst hj; simp only [Function.update_self, Pi.single_eq_same]
            exact hasDerivAt_id (x j)
          · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using
              (hasDerivAt_const (x i) (x j))
        have hfx : Function.update x i (x i) = x := Function.update_eq_self i x
        have hf0 : HasFDerivAt (G ∘ uk k) (fderiv ℝ (G ∘ uk k) x) (Function.update x i (x i)) := by
          rw [hfx]; exact ((hG.comp (huk_c1 k)).differentiable one_ne_zero x).hasFDerivAt
        have hd := hf0.comp_hasDerivAt (x i) hupd
        have hval : fderiv ℝ (G ∘ uk k) x (Pi.single i 1) = duk i x := by
          have h1 := (hG.differentiable one_ne_zero (uk k x)).hasDerivAt.comp_hasFDerivAt x
            ((huk_c1 k).differentiable one_ne_zero x).hasFDerivAt
          rw [h1.fderiv]; simp only [duk]
          change deriv G (uk k x) * partialDeriv (uk k) i x = _
          have := congrFun (huk_grad k x (fun j _ ↦ hx j)) i
          dsimp [gradVec] at this; rw [this]
        have : HasDerivAt (fun s ↦ wk k (Function.update x i s)) (duk i x) (x i) :=
          hd.congr_deriv hval
        exact this.hasDerivWithinAt
    have h := poincare_wirtinger_box_l2 hab hM hM_nn (hG.continuous.comp (huk_c1
      k).continuous).continuousOn
      hdu_c hderiv
    refine h.trans_eq ?_
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [duk, euclNormSq]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- Pass `k → ∞` on both LHS and RHS in `L²(Q)`!
  have hLip_G : ∀ s t : ℝ, |G s - G t| ≤ L * |s - t| := fun s t ↦ by
    have hlip : LipschitzWith ⟨L, hL_nn⟩ G :=
      lipschitzWith_of_nnnorm_deriv_le (hG.differentiable one_ne_zero) fun r ↦ by
        change ‖deriv G r‖ ≤ L; simpa [Real.norm_eq_abs] using hG' r
    have h := hlip.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  have hQ_subΩ : Q ⊆ Ω := hQ_sub_Qcl.trans hcl_sub
  have hw_l2 : MemLp (fun x ↦ G (u x)) 2 (volume.restrict Q) := by
    refine (memLp_two_iff_integrable_sq
      (hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hQ_subΩ))).mpr ?_
    have hu2 := (hu.u_loc_l2 Qcl hcl_sub hQcl_comp).mono_set hQ_sub_Qcl
    refine ((integrableOn_const (C := 2 * G 0 ^ 2) hQ_lt.ne).add (hu2.const_mul (2 * L ^ 2))).mono'
      ((hG.continuous.comp_aestronglyMeasurable (hu.u_meas.mono_set hQ_subΩ)).pow 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hfb : |G (u x)| ≤ |G 0| + L * |u x| := by
          have := hLip_G (u x) 0; simp only [sub_zero] at this
          linarith [abs_sub_abs_le_abs_sub (G (u x)) (G 0)]
        have hsq : G (u x) ^ 2 ≤ (|G 0| + L * |u x|) ^ 2 := by
          rw [← sq_abs (G (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) hfb 2
        calc G (u x) ^ 2 ≤ (|G 0| + L * |u x|) ^ 2 := hsq
          _ ≤ 2 * (|G 0|) ^ 2 + 2 * (L * |u x|) ^ 2 := by
              nlinarith [sq_nonneg (|G 0| - L * |u x|)]
          _ = 2 * G 0 ^ 2 + 2 * L ^ 2 * u x ^ 2 := by
              rw [sq_abs, mul_pow, sq_abs]; ring)
  have hwk_l2 : ∀ k, MemLp (wk k) 2 (volume.restrict Q) := fun k ↦ by
    have hc : Continuous (wk k) := hG.continuous.comp (huk_c1 k).continuous
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      (((hc.pow 2).continuousOn.integrableOn_compact hQcl_comp).mono_set hQ_sub_Qcl)
  have hwk_sub : Tendsto (fun k ↦ ∫ x in Q, (wk k x - G (u x)) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hdom := ((hu_diff_i (k + N₀)).const_mul (L ^ 2)).integrableOn (s := Q)
      have hpt : ∀ x ∈ Q, (wk k x - G (u x)) ^ 2 ≤ L ^ 2 * (uk k x - K.indicator u x) ^ 2 :=
        fun x hx ↦ by
          rw [Set.indicator_of_mem (hQ_subK hx)]
          have := hLip_G (uk k x) (u x)
          nlinarith [sq_abs (G (uk k x) - G (u x)), sq_abs (uk k x - u x),
            abs_nonneg (uk k x - u x), abs_nonneg (G (uk k x) - G (u x))]
      have hi : IntegrableOn (fun x ↦ (wk k x - G (u x)) ^ 2) Q volume :=
        (memLp_two_iff_integrable_sq ((hwk_l2 k).sub hw_l2).aestronglyMeasurable).mp
          ((hwk_l2 k).sub hw_l2)
      exact (setIntegral_mono_on hi hdom hQ_meas hpt).trans
        ((setIntegral_le_integral ((hu_diff_i (k + N₀)).const_mul _)
          (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
          (integral_const_mul _ _)))
      (by simpa using (hu_diff_lim.comp (tendsto_add_atTop_nat N₀)).const_mul (L ^ 2))
  have havg_lim : Tendsto avgk atTop (𝓝 avg) := by
    have h1 : Tendsto (fun k ↦ ∫ x in Q, wk k x) atTop (𝓝 (∫ x in Q, G (u x))) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      have hvol_pos : 0 < (volume Q).toReal + 1 := by positivity
      have hη : 0 < (ε / Real.sqrt ((volume Q).toReal + 1)) ^ 2 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hwk_sub _ hη
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
      have hwi := (hwk_l2 k).integrable one_le_two
      have hgi := hw_l2.integrable one_le_two
      have hsq_i := (memLp_two_iff_integrable_sq ((hwk_l2 k).sub hw_l2).aestronglyMeasurable).mp
        ((hwk_l2 k).sub hw_l2)
      rw [Real.dist_eq, ← integral_sub hwi hgi]
      have hcs : |∫ x in Q, (wk k x - G (u x))| ≤
          Real.sqrt (volume Q).toReal * Real.sqrt (∫ x in Q, (wk k x - G (u x)) ^ 2) := by
        have ht : ∀ s > 0, |∫ x in Q, (wk k x - G (u x))| ≤
            (s / 2) * (volume Q).toReal + (1 / (2 * s)) * ∫ x in Q, (wk k x - G (u x)) ^ 2 :=
          fun s hs ↦ by
            calc |∫ x in Q, (wk k x - G (u x))|
                ≤ ∫ x in Q, |wk k x - G (u x)| := abs_integral_le_integral_abs
              _ ≤ ∫ x in Q, (s / 2 + (1 / (2 * s)) * (wk k x - G (u x)) ^ 2) := by
                  refine integral_mono (hwi.sub hgi).abs
                    ((integrableOn_const (C := s / 2) (s := Q) hQ_lt.ne).add
                      (hsq_i.const_mul _)) fun x ↦ ?_
                  have h0 := sq_nonneg (s - |wk k x - G (u x)|)
                  have hm := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (by linarith : 0 ≤ 2 * s))
                  have heq : (2 * s)⁻¹ * (s - |wk k x - G (u x)|) ^ 2 =
                      s / 2 + (1 / (2 * s)) * (wk k x - G (u x)) ^ 2 - |wk k x - G (u x)| := by
                    rw [sub_sq, sq_abs]; field_simp [hs.ne']; ring
                  linarith
              _ = (s / 2) * (volume Q).toReal +
                    (1 / (2 * s)) * ∫ x in Q, (wk k x - G (u x)) ^ 2 := by
                  have hadd := integral_add (f := fun _ ↦ s / 2)
                    (g := fun x ↦ (1 / (2 * s)) * (wk k x - G (u x)) ^ 2)
                    (integrableOn_const (C := s / 2) (s := Q) hQ_lt.ne) (hsq_i.const_mul _)
                  rw [hadd, integral_const, smul_eq_mul, integral_const_mul]
                  simp only [Measure.real, Measure.restrict_apply_univ]; ring
        by_cases h0 : ∫ x in Q, (wk k x - G (u x)) ^ 2 = 0
        · rw [h0, Real.sqrt_zero, mul_zero]
          refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          have hs : 0 < δ / ((volume Q).toReal + 1) := by positivity
          have := ht _ hs; rw [h0, mul_zero, add_zero] at this
          have hle : δ / ((volume Q).toReal + 1) / 2 * (volume Q).toReal ≤ δ := by
            calc δ / ((volume Q).toReal + 1) / 2 * (volume Q).toReal
                ≤ δ * ((volume Q).toReal / ((volume Q).toReal + 1)) := by
                  have hnn : 0 ≤ δ * ((volume Q).toReal / ((volume Q).toReal + 1)) := by positivity
                  have heq : δ / ((volume Q).toReal + 1) / 2 * (volume Q).toReal =
                      δ * ((volume Q).toReal / ((volume Q).toReal + 1)) / 2 := by ring
                  linarith
              _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one hvol_pos).mpr (by linarith)) hδ.le
              _ = δ := mul_one _
          linarith
        · by_cases hv : (volume Q).toReal = 0
          · rw [hv, Real.sqrt_zero, zero_mul]
            refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
            have hs : 0 < (∫ x in Q, (wk k x - G (u x)) ^ 2) / δ :=
              div_pos (lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)) hδ
            have := ht _ hs; rw [hv, mul_zero, zero_add] at this
            have heq : 1 / (2 * ((∫ x in Q, (wk k x - G (u x)) ^ 2) / δ)) *
                ∫ x in Q, (wk k x - G (u x)) ^ 2 = δ / 2 := by field_simp [h0, hδ.ne']
            linarith
          · have hv_p : 0 < (volume Q).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
            have hi_p : 0 < ∫ x in Q, (wk k x - G (u x)) ^ 2 :=
              lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)
            have := ht (Real.sqrt (∫ x in Q, (wk k x - G (u x)) ^ 2) /
                Real.sqrt (volume Q).toReal) (by positivity)
            refine this.trans_eq ?_
            field_simp [(Real.sqrt_pos.mpr hv_p).ne', (Real.sqrt_pos.mpr hi_p).ne']
            rw [Real.sq_sqrt hv_p.le, Real.sq_sqrt hi_p.le]; ring
      have hsr : Real.sqrt (∫ x in Q, (wk k x - G (u x)) ^ 2) <
          ε / Real.sqrt ((volume Q).toReal + 1) := by
        rw [Real.sqrt_lt' (by positivity)]; exact hlt
      calc |∫ x in Q, (wk k x - G (u x))|
          ≤ Real.sqrt (volume Q).toReal * Real.sqrt (∫ x in Q, (wk k x - G (u x)) ^ 2) := hcs
        _ ≤ Real.sqrt ((volume Q).toReal + 1) * Real.sqrt (∫ x in Q, (wk k x - G (u x)) ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        _ < Real.sqrt ((volume Q).toReal + 1) * (ε / Real.sqrt ((volume Q).toReal + 1)) :=
            mul_lt_mul_of_pos_left hsr (Real.sqrt_pos.mpr hvol_pos)
        _ = ε := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hvol_pos).ne'
    exact h1.const_mul _
  have hlhs_lim : Tendsto (fun k ↦ ∫ x in Q, (wk k x - avgk k) ^ 2) atTop
      (𝓝 (∫ x in Q, (G (u x) - avg) ^ 2)) := by
    have hdiff : Tendsto (fun k ↦ ∫ x in Q, ((wk k x - avgk k) - (G (u x) - avg)) ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
        have h1 := (memLp_two_iff_integrable_sq ((hwk_l2 k).sub hw_l2).aestronglyMeasurable).mp
          ((hwk_l2 k).sub hw_l2)
        have h2 : IntegrableOn (fun _ : Fin d → ℝ ↦ (avgk k - avg) ^ 2) Q volume :=
          integrableOn_const (C := (avgk k - avg) ^ 2) hQ_lt.ne
        have hpt : ∀ x, ((wk k x - avgk k) - (G (u x) - avg)) ^ 2 ≤
            2 * (wk k x - G (u x)) ^ 2 + 2 * (avgk k - avg) ^ 2 := fun x ↦ by
          nlinarith [sq_nonneg ((wk k x - G (u x)) + (avgk k - avg))]
        have hi := (memLp_two_iff_integrable_sq
          (((hwk_l2 k).sub (memLp_const (avgk k))).sub
            (hw_l2.sub (memLp_const avg))).aestronglyMeasurable).mp
          (((hwk_l2 k).sub (memLp_const (avgk k))).sub (hw_l2.sub (memLp_const avg)))
        calc ∫ x in Q, ((wk k x - avgk k) - (G (u x) - avg)) ^ 2
            ≤ ∫ x in Q, (2 * (wk k x - G (u x)) ^ 2 + 2 * (avgk k - avg) ^ 2) :=
              integral_mono hi ((h1.const_mul 2).add (h2.const_mul 2)) hpt
          _ = 2 * (∫ x in Q, (wk k x - G (u x)) ^ 2) +
              2 * (avgk k - avg) ^ 2 * (volume Q).toReal := by
              have hadd := integral_add (f := fun x ↦ 2 * (wk k x - G (u x)) ^ 2)
                (g := fun _ ↦ 2 * (avgk k - avg) ^ 2) (h1.const_mul 2) (h2.const_mul 2)
              rw [hadd, integral_const_mul, integral_const, smul_eq_mul]
              simp only [Measure.real, Measure.restrict_apply_univ]; ring)
        (by
          have h0 : Tendsto (fun k ↦ 2 * (avgk k - avg) ^ 2 * (volume Q).toReal) atTop (𝓝 0) := by
            simpa using (((havg_lim.sub_const avg).pow 2).const_mul 2).mul_const (volume Q).toReal
          simpa using (hwk_sub.const_mul 2).add h0)
    exact tendsto_integral_sq_of_sub_sq
      (hw_l2.sub (memLp_const avg)) (fun k ↦ (hwk_l2 k).sub (memLp_const (avgk k))) hdiff
  have hrhs_lim : Tendsto (fun k ↦ ∫ x in Q, deriv G (uk k x) ^ 2 * euclNormSq (gk k x)) atTop
      (𝓝 (∫ x in Q, deriv G (u x) ^ 2 * euclNormSq (g x))) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin d, ∫ x in Q, (deriv G (uk k x) * gk k x i) ^ 2)
        atTop (𝓝 (∑ i : Fin d, ∫ x in Q, (deriv G (u x) * g x i) ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hgi_l2 : MemLp (fun x ↦ g x i) 2 (volume.restrict Q) :=
        (hu.g_memLp_on hcl_sub hQcl_comp i).mono_measure (Measure.restrict_mono hQ_sub_Qcl le_rfl)
      have hli : MemLp (fun x ↦ deriv G (u x) * g x i) 2 (volume.restrict Q) := by
        refine (memLp_two_iff_integrable_sq
          (((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
            (hu.u_meas.mono_set hQ_subΩ)).mul ((hu.g_meas i).mono_set hQ_subΩ))).mpr ?_
        refine (((hu.g_loc_l2 i Qcl hcl_sub hQcl_comp).mono_set hQ_sub_Qcl).const_mul (L ^ 2)).mono'
          ((((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
            (hu.u_meas.mono_set hQ_subΩ)).mul ((hu.g_meas i).mono_set hQ_subΩ)).pow 2)
          (Eventually.of_forall fun x ↦ by
            simp only [Pi.mul_apply, Real.norm_eq_abs]
            rw [abs_of_nonneg (sq_nonneg _), mul_pow]
            exact mul_le_mul_of_nonneg_right
              (by
                rw [← sq_abs (deriv G (u x))]
                exact pow_le_pow_left₀ (abs_nonneg _) (hG' (u x)) 2)
              (sq_nonneg _))
      have hki : ∀ k, MemLp (fun x ↦ deriv G (uk k x) * gk k x i) 2 (volume.restrict Q) := fun k ↦
        by
        have hgc : Continuous (fun x ↦ gk k x i) :=
          (molConv_contDiff (hε_pos (k + N₀))
            (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous
        have hc : Continuous (fun x ↦ deriv G (uk k x) * gk k x i) :=
          ((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).mul hgc
        exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
          (((hc.pow 2).continuousOn.integrableOn_compact hQcl_comp).mono_set hQ_sub_Qcl)
      refine tendsto_integral_sq_of_sub_sq hli hki ?_
      have ha : Tendsto (fun k ↦ ∫ x in Q, (deriv G (uk k x) * (gk k x i - g x i)) ^ 2)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
          have hdom := ((hg_diff_i (k + N₀) i).const_mul (L ^ 2)).integrableOn (s := Q)
          have hpt : ∀ x ∈ Q, (deriv G (uk k x) * (gk k x i - g x i)) ^ 2 ≤
              L ^ 2 * (gk k x i - K.indicator (fun z ↦ g z i) x) ^ 2 := fun x hx ↦ by
            rw [Set.indicator_of_mem (hQ_subK hx), mul_pow]
            have hd := hG' (uk k x)
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [sq_abs (deriv G (uk k x)), abs_nonneg (deriv G (uk k x))])
              (sq_nonneg _)
          have hgc : Continuous (fun x ↦ gk k x i) :=
            (molConv_contDiff (hε_pos (k + N₀))
              (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
                hK_comp.measurableSet).locallyIntegrable)).continuous
          have hi := hdom.mono'
            ((((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable.mul
              (hgc.aestronglyMeasurable.sub ((hu.g_meas i).mono_set hQ_subΩ))).pow 2)
            (ae_restrict_of_forall_mem hQ_meas fun x hx ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x hx)
          exact (setIntegral_mono_on hi hdom hQ_meas hpt).trans
            ((setIntegral_le_integral ((hg_diff_i (k + N₀) i).const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
              (integral_const_mul _ _)))
          (by simpa using ((hg_diff_lim i).comp (tendsto_add_atTop_nat N₀)).const_mul (L ^ 2))
      have hb : Tendsto (fun k ↦ ∫ x in Q, ((deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2)
          atTop (𝓝 0) := by
        simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
          (F := fun k x ↦ ((deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2)
          (f := fun _ ↦ (0 : ℝ))
          (fun x ↦ (4 * L ^ 2) * g x i ^ 2)
          (fun k ↦ ((((hG.continuous_deriv le_rfl).comp (huk_c1
            k).continuous).aestronglyMeasurable.sub
            ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
              (hu.u_meas.mono_set hQ_subΩ))).mul ((hu.g_meas i).mono_set hQ_subΩ)).pow 2)
          (((hu.g_loc_l2 i Qcl hcl_sub hQcl_comp).mono_set hQ_sub_Qcl).const_mul _)
          (fun k ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
            have h1 := hG' (uk k x); have h2 := hG' (u x)
            have := (abs_sub (deriv G (uk k x)) (deriv G (u x))).trans (add_le_add h1 h2)
            exact mul_le_mul_of_nonneg_right
              (by
                have hsq : (deriv G (uk k x) - deriv G (u x)) ^ 2 ≤ (2 * L) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
                linarith [hsq]) (sq_nonneg _))
          (by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ_subK hu_ae] with x hx
            have ht := (hG.continuous_deriv le_rfl).continuousAt.tendsto.comp
              (hx.comp (tendsto_add_atTop_nat N₀))
            simpa using ((ht.sub_const (deriv G (u x))).mul_const (g x i)).pow 2)
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using (ha.const_mul 2).add (hb.const_mul 2))
      have h1 : IntegrableOn (fun x ↦ (deriv G (uk k x) * (gk k x i - g x i)) ^ 2) Q volume := by
        have hgc : Continuous (fun x ↦ gk k x i) :=
          (molConv_contDiff (hε_pos (k + N₀))
            (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous
        refine ((hg_diff_i (k + N₀) i).const_mul (L ^ 2)).integrableOn.mono'
          ((((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable.mul
            (hgc.aestronglyMeasurable.sub ((hu.g_meas i).mono_set hQ_subΩ))).pow 2)
          (ae_restrict_of_forall_mem hQ_meas fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Set.indicator_of_mem (hQ_subK hx),
              mul_pow]
            have hd := hG' (uk k x)
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [sq_abs (deriv G (uk k x)), abs_nonneg (deriv G (uk k x))])
              (sq_nonneg _))
      have h2 : IntegrableOn (fun x ↦ ((deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2)
          Q volume := by
        refine (((hu.g_loc_l2 i Qcl hcl_sub hQcl_comp).mono_set hQ_sub_Qcl).const_mul
          (4 * L ^ 2)).mono'
          ((((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).aestronglyMeasurable.sub
            ((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
              (hu.u_meas.mono_set hQ_subΩ))).mul ((hu.g_meas i).mono_set hQ_subΩ) |>.pow 2)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
            have h1 := hG' (uk k x); have h2 := hG' (u x)
            have := (abs_sub (deriv G (uk k x)) (deriv G (u x))).trans (add_le_add h1 h2)
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [sq_abs (deriv G (uk k x) - deriv G (u x)),
                abs_nonneg (deriv G (uk k x) - deriv G (u x))]) (sq_nonneg _))
      have hi := (memLp_two_iff_integrable_sq ((hki k).sub hli).aestronglyMeasurable).mp
        ((hki k).sub hli)
      calc ∫ x in Q, (deriv G (uk k x) * gk k x i - deriv G (u x) * g x i) ^ 2
          ≤ ∫ x in Q, (2 * (deriv G (uk k x) * (gk k x i - g x i)) ^ 2 +
              2 * ((deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2) :=
            integral_mono hi ((h1.const_mul 2).add (h2.const_mul 2)) fun x ↦ by
              have : deriv G (uk k x) * gk k x i - deriv G (u x) * g x i =
                  deriv G (uk k x) * (gk k x i - g x i) +
                    (deriv G (uk k x) - deriv G (u x)) * g x i := by ring
              rw [this]; nlinarith [sq_nonneg (deriv G (uk k x) * (gk k x i - g x i) -
                (deriv G (uk k x) - deriv G (u x)) * g x i)]
        _ = 2 * (∫ x in Q, (deriv G (uk k x) * (gk k x i - g x i)) ^ 2) +
            2 * (∫ x in Q, ((deriv G (uk k x) - deriv G (u x)) * g x i) ^ 2) := by
            rw [integral_add (h1.const_mul 2) (h2.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hrew_k : ∀ k, (∑ i : Fin d, ∫ x in Q, (deriv G (uk k x) * gk k x i) ^ 2) =
        ∫ x in Q, deriv G (uk k x) ^ 2 * euclNormSq (gk k x) := fun k ↦ by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ by
        have hgc : Continuous (fun x ↦ gk k x i) :=
          (molConv_contDiff (hε_pos (k + N₀))
            (((hu.g_loc_l1 hK_sub hK_comp i).integrable_indicator
              hK_comp.measurableSet).locallyIntegrable)).continuous
        exact ((((hG.continuous_deriv le_rfl).comp (huk_c1 k).continuous).mul hgc).pow 2
          |>.continuousOn.integrableOn_compact hQcl_comp).mono_set hQ_sub_Qcl]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [euclNormSq]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrew : (∑ i : Fin d, ∫ x in Q, (deriv G (u x) * g x i) ^ 2) =
        ∫ x in Q, deriv G (u x) ^ 2 * euclNormSq (g x) := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ by
        refine (((hu.g_loc_l2 i Qcl hcl_sub hQcl_comp).mono_set hQ_sub_Qcl).const_mul (L ^ 2)).mono'
          ((((hG.continuous_deriv le_rfl).comp_aestronglyMeasurable
            (hu.u_meas.mono_set hQ_subΩ)).mul ((hu.g_meas i).mono_set hQ_subΩ)).pow 2)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
            have hd := hG' (u x)
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [sq_abs (deriv G (u x)), abs_nonneg (deriv G (u x))]) (sq_nonneg _))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [euclNormSq]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simpa only [hrew_k, hrew] using hsum_lim
  exact le_of_tendsto_of_tendsto hlhs_lim (hrhs_lim.const_mul (M ^ 2 / 2))
    (Eventually.of_forall hpw_k)

end WeakCalculus

/-! ## Section 4: Smooth `C¹` Clamps and Weak Caccioppoli–Sobolev Step Inequalities -/

section WeakCaccioppoli

private lemma setLIntegral_eq_of_compl_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ≥0∞} (_hs : MeasurableSet s) (hf : ∀ x ∉ s, f x = 0) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x, f x ∂μ :=
  setLIntegral_eq_of_support_subset fun x hx ↦ by_contra fun hn ↦ hx (hf x hn)

private lemma lintegral_comp_smul' {d : ℕ} (f : (Fin d → ℝ) → ℝ≥0∞) {s : ℝ} (hs : s ≠ 0) :
    ∫⁻ x, f (s • x) ∂volume = ENNReal.ofReal (abs (s ^ d)⁻¹) * ∫⁻ y, f y ∂volume := by
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := (Homeomorph.smulOfNeZero s hs).toMeasurableEquiv
  have hmap : Measure.map e volume =
      ENNReal.ofReal (abs (s ^ d)⁻¹) • (volume : Measure (Fin d → ℝ)) := by
    simpa [e, Module.finrank_fin_fun] using
      Measure.map_addHaar_smul (volume : Measure (Fin d → ℝ)) hs
  calc ∫⁻ x, f (s • x) ∂volume
      = ∫⁻ y, f y ∂(Measure.map e volume) := (lintegral_map_equiv f e).symm
    _ = ENNReal.ofReal (abs (s ^ d)⁻¹) * ∫⁻ y, f y ∂volume := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]

/-- Smooth `C¹(ℝ)` lower clamp: equals `t` for `δ ≤ t`, stays strictly in `(δ / 2, δ)` for
`t < δ`, with derivative in `(0, 1]` everywhere. -/
def posClamp (δ t : ℝ) : ℝ :=
  if δ ≤ t then t else δ - (δ / 2) * (1 - Real.exp (2 * (t - δ) / δ))

/-- Derivative of the smoothed positive-clamp truncation. -/
def posClampDeriv (δ t : ℝ) : ℝ :=
  if δ ≤ t then 1 else Real.exp (2 * (t - δ) / δ)

lemma posClamp_eq_self {δ t : ℝ} (h : δ ≤ t) : posClamp δ t = t := by
  unfold posClamp; rw [ite_eq_left h]

lemma posClamp_gt_half {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : δ / 2 < posClamp δ t := by
  unfold posClamp; split_ifs with h
  · linarith
  · have hexp : 0 < Real.exp (2 * (t - δ) / δ) := Real.exp_pos _
    nlinarith

lemma posClamp_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < posClamp δ t :=
  lt_trans (by linarith) (posClamp_gt_half hδ t)

lemma posClampDeriv_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 < posClampDeriv δ t ∧ posClampDeriv δ t ≤ 1 := by
  unfold posClampDeriv; split_ifs with h
  · exact ⟨one_pos, le_rfl⟩
  · push Not at h
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)⟩

lemma hasDerivAt_posClamp {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (posClamp δ) (posClampDeriv δ t) t := by
  unfold posClamp posClampDeriv
  rcases lt_trichotomy t δ with hlt | rfl | hgt
  · rw [ite_eq_right (not_le_of_gt hlt)]
    have hnh : (fun s ↦ if δ ≤ s then s else δ - (δ / 2) * (1 - Real.exp (2 * (s - δ) / δ))) =ᶠ[𝓝 t]
        fun s ↦ δ - (δ / 2) * (1 - Real.exp (2 * (s - δ) / δ)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_right (not_le_of_gt hs)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hnh
    have hin : HasDerivAt (fun s : ℝ ↦ 2 * (s - δ) / δ) (2 / δ) t := by
      have h := (((hasDerivAt_id t).sub_const δ).const_mul (2 / δ))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp [id]; ring)).congr_deriv (by ring)
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hin.exp).const_mul (δ / 2)
    have h2 := (hasDerivAt_const t δ).sub h1
    convert h2 using 1; field_simp [hδ.ne']; ring
  · rw [ite_eq_left le_rfl]
    have hright : HasDerivWithinAt (fun s ↦ if t ≤ s then s else
        t - (t / 2) * (1 - Real.exp (2 * (s - t) / t))) 1 (Ici t) t :=
      (hasDerivAt_id t).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hleft : HasDerivWithinAt (fun s ↦ if t ≤ s then s else
        t - (t / 2) * (1 - Real.exp (2 * (s - t) / t))) 1 (Iic t) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ 2 * (s - t) / t) (2 / t) t := by
        have h := (((hasDerivAt_id t).sub_const t).const_mul (2 / t))
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp [id]; ring)).congr_deriv (by ring)
      have hd : HasDerivAt (fun s ↦ t - (t / 2) * (1 - Real.exp (2 * (s - t) / t))) 1 t := by
        have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hin.exp).const_mul (t / 2)
        convert (hasDerivAt_const t t).sub h1 using 1
        simp only [sub_self, mul_zero, zero_div, Real.exp_zero]; field_simp [hδ.ne']; ring
      refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp
      · rw [ite_eq_right (not_le_of_gt hlt)]
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := t)]; exact hleft.union hright)
  · rw [ite_eq_left hgt.le]
    have hnh : (fun s ↦ if δ ≤ s then s else δ - (δ / 2) * (1 - Real.exp (2 * (s - δ) / δ))) =ᶠ[𝓝 t]
        id := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_left hs.le
    exact (hasDerivAt_id t).congr_of_eventuallyEq hnh

lemma contDiff_posClamp {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (posClamp δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posClamp hδ t).differentiableAt, ?_⟩
  have hdeq : deriv (posClamp δ) = posClampDeriv δ :=
    funext fun t ↦ (hasDerivAt_posClamp hδ t).deriv
  rw [hdeq]
  exact Continuous.if_le continuous_const
    (Real.continuous_exp.comp (((continuous_id.sub continuous_const).const_mul 2).div_const δ))
    continuous_const continuous_id (fun t ht ↦ by subst ht; simp)

/-- Smooth `C¹(ℝ)` upper cap: equals `t` for `t ≤ M`, lies in `(M, M + 1)` for `t > M`,
satisfies `capSmooth M t ≤ t`, `0 < deriv ≤ 1`, and `t * deriv ≤ capSmooth M t` for `t ≥ 0`. -/
def capSmooth (M t : ℝ) : ℝ :=
  if t ≤ M then t else M + 1 - Real.exp (M - t)

/-- Derivative of the smoothed upper-cap truncation. -/
def capSmoothDeriv (M t : ℝ) : ℝ :=
  if t ≤ M then 1 else Real.exp (M - t)

lemma capSmooth_eq_self {M t : ℝ} (h : t ≤ M) : capSmooth M t = t := by
  unfold capSmooth; rw [ite_eq_left h]

lemma capSmooth_le_self (M t : ℝ) : capSmooth M t ≤ t := by
  unfold capSmooth; split_ifs with h
  · exact le_rfl
  · push Not at h; linarith [Real.add_one_le_exp (M - t)]

lemma capSmooth_lt_succ {M : ℝ} (t : ℝ) : capSmooth M t < M + 1 := by
  unfold capSmooth; split_ifs with h
  · linarith
  · linarith [Real.exp_pos (M - t)]

lemma capSmooth_pos {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : 0 < capSmooth M t := by
  unfold capSmooth; split_ifs with h
  · exact ht
  · push Not at h; linarith [Real.exp_le_one_iff.mpr (by linarith : M - t ≤ 0)]

lemma capSmoothDeriv_bounds (M t : ℝ) : 0 < capSmoothDeriv M t ∧ capSmoothDeriv M t ≤ 1 := by
  unfold capSmoothDeriv; split_ifs with h
  · exact ⟨one_pos, le_rfl⟩
  · push Not at h; exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

lemma mul_capSmoothDeriv_le {M t : ℝ} (hM : 0 ≤ M) :
    t * capSmoothDeriv M t ≤ capSmooth M t := by
  unfold capSmooth capSmoothDeriv; split_ifs with h
  · linarith
  · push Not at h
    have hexp : 1 + (t - M) ≤ Real.exp (t - M) := by linarith [Real.add_one_le_exp (t - M)]
    have hmul : (t + 1) * Real.exp (M - t) ≤ M + 1 := by
      have hp : 0 < Real.exp (t - M) := Real.exp_pos _
      rw [show M - t = -(t - M) by ring, Real.exp_neg]
      rw [mul_inv_le_iff₀ hp]; nlinarith
    linarith

lemma hasDerivAt_capSmooth (M t : ℝ) : HasDerivAt (capSmooth M) (capSmoothDeriv M t) t := by
  unfold capSmooth capSmoothDeriv
  rcases lt_trichotomy t M with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hasDerivAt_id t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left hs.le)
  · rw [ite_eq_left le_rfl]
    have hleft : HasDerivWithinAt (fun s ↦ if s ≤ t then s else t + 1 - Real.exp (t - s))
        1 (Iic t) t :=
      (hasDerivAt_id t).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hright : HasDerivWithinAt (fun s ↦ if s ≤ t then s else t + 1 - Real.exp (t - s))
        1 (Ici t) t := by
      have hd : HasDerivAt (fun s ↦ t + 1 - Real.exp (t - s)) 1 t := by
        have hin : HasDerivAt (fun s : ℝ ↦ t - s) (-1) t :=
          ((hasDerivAt_const t t).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
        convert (hasDerivAt_const t (t + 1)).sub hin.exp using 1; simp
      refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp
      · rw [ite_eq_right (not_le_of_gt hlt)]
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := t)]; exact hleft.union hright)
  · rw [ite_eq_right (not_le_of_gt hgt)]
    have hnh : (fun s ↦ if s ≤ M then s else M + 1 - Real.exp (M - s)) =ᶠ[𝓝 t]
        fun s ↦ M + 1 - Real.exp (M - s) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right (not_le_of_gt hs)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hnh
    have hin : HasDerivAt (fun s : ℝ ↦ M - s) (-1) t :=
      ((hasDerivAt_const t M).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    convert (hasDerivAt_const t (M + 1)).sub hin.exp using 1; ring

lemma contDiff_capSmooth (M : ℝ) : ContDiff ℝ 1 (capSmooth M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_capSmooth M t).differentiableAt, ?_⟩
  have hdeq : deriv (capSmooth M) = capSmoothDeriv M :=
    funext fun t ↦ (hasDerivAt_capSmooth M t).deriv
  rw [hdeq]
  exact Continuous.if_le continuous_const
    (Real.continuous_exp.comp (continuous_const.sub continuous_id))
    continuous_id continuous_const (fun t ht ↦ by subst ht; simp)

/-- Smooth `C¹(ℝ)` approximation of `t ↦ max t 0`: `0` on `(-∞, 0]`, `t² / (2 ε)` on `[0, ε]`,
`t - ε / 2` on `[ε, ∞)`, with derivative in `[0, 1]`. -/
def posPartSmooth (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then t ^ 2 / (2 * ε) else t - ε / 2

/-- Derivative of the smoothed positive-part function. -/
def posPartSmoothDeriv (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then t / ε else 1

lemma posPartSmooth_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ posPartSmooth ε t := by
  unfold posPartSmooth; split_ifs with h0 h1
  · exact le_rfl
  · positivity
  · push Not at h1; linarith

lemma posPartSmooth_le_max {ε : ℝ} (hε : 0 < ε) (t : ℝ) : posPartSmooth ε t ≤ max t 0 := by
  unfold posPartSmooth; split_ifs with h0 h1
  · exact le_max_right _ _
  · push Not at h0
    have : t ^ 2 / (2 * ε) ≤ t := by rw [div_le_iff₀ (by positivity)]; nlinarith
    exact this.trans (le_max_left _ _)
  · push Not at h0 h1; exact (by linarith : t - ε / 2 ≤ t).trans (le_max_left _ _)

lemma max_sub_le_posPartSmooth {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    max t 0 - ε / 2 ≤ posPartSmooth ε t := by
  unfold posPartSmooth; split_ifs with h0 h1
  · rw [max_eq_right h0]; linarith
  · push Not at h0; rw [max_eq_left h0.le]
    have : 0 ≤ (t - ε) ^ 2 / (2 * ε) := by positivity
    have heq : t ^ 2 / (2 * ε) - (t - ε / 2) = (t - ε) ^ 2 / (2 * ε) := by
      field_simp [hε.ne']; ring
    linarith
  · push Not at h0 h1; rw [max_eq_left h0.le]

lemma posPartSmoothDeriv_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ posPartSmoothDeriv ε t ∧ posPartSmoothDeriv ε t ≤ 1 := by
  unfold posPartSmoothDeriv; split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h0; exact ⟨by positivity, (div_le_one hε).mpr h1⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma hasDerivAt_posPartSmooth {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (posPartSmooth ε) (posPartSmoothDeriv ε t) t := by
  unfold posPartSmooth posPartSmoothDeriv
  by_cases h0 : t < 0
  · rw [ite_eq_left h0.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs ↦ ite_eq_left hs.le)
  · by_cases heq0 : t = 0
    · subst heq0; rw [ite_eq_left le_rfl]
      have hl : HasDerivWithinAt (fun s ↦ if s ≤ 0 then 0 else if s ≤ ε then s ^ 2 / (2 * ε)
          else s - ε / 2) 0 (Iic 0) 0 :=
        (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
          (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
      have hr : HasDerivWithinAt (fun s ↦ if s ≤ 0 then 0 else if s ≤ ε then s ^ 2 / (2 * ε)
          else s - ε / 2) 0 (Ici 0) 0 := by
        have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * ε)) 0 0 := by
          convert (hasDerivAt_pow 2 (0 : ℝ)).div_const (2 * ε) using 1; simp
        have hev : (fun s ↦ if s ≤ 0 then 0 else if s ≤ ε then s ^ 2 / (2 * ε) else s - ε / 2) =ᶠ[
            𝓝[Ici 0] 0] fun s ↦ s ^ 2 / (2 * ε) := by
          refine Filter.eventually_of_mem (Ico_mem_nhdsGE hε) fun s hs ↦ ?_
          rcases eq_or_lt_of_le hs.1 with rfl | hp
          · simp
          · dsimp only; rw [ite_eq_right (not_le_of_gt hp), ite_eq_left hs.2.le]
        exact (hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp))
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hl.union hr)
    · have ht_pos : 0 < t := lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm heq0)
      rw [ite_eq_right (not_le_of_gt ht_pos)]
      rcases lt_trichotomy t ε with hlt | rfl | hgt
      · rw [ite_eq_left hlt.le]
        have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * ε)) (t / ε) t := by
          convert (hasDerivAt_pow 2 t).div_const (2 * ε) using 1; field_simp [hε.ne']; ring
        refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds ht_pos hlt)
          fun s hs ↦ by
            change (if s ≤ 0 then 0 else if s ≤ ε then s ^ 2 / (2 * ε) else s - ε / 2) =
              s ^ 2 / (2 * ε)
            rw [ite_eq_right (not_le_of_gt hs.1), ite_eq_left hs.2.le])
      · rw [ite_eq_left le_rfl, div_self hε.ne']
        have hl : HasDerivWithinAt (fun s ↦ if s ≤ 0 then 0 else if s ≤ t then s ^ 2 / (2 * t)
            else s - t / 2) 1 (Iic t) t := by
          have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * t)) 1 t := by
            convert (hasDerivAt_pow 2 t).div_const (2 * t) using 1; field_simp [hε.ne']; ring
          refine (hd.hasDerivWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioc_mem_nhdsLE hε) fun s hs ↦ by
              change (if s ≤ 0 then 0 else if s ≤ t then s ^ 2 / (2 * t) else s - t / 2) =
                s ^ 2 / (2 * t)
              rw [ite_eq_right (not_le_of_gt hs.1), ite_eq_left hs.2])
            (by rw [ite_eq_right (not_le_of_gt hε), ite_eq_left le_rfl]))
        have hr : HasDerivWithinAt (fun s ↦ if s ≤ 0 then 0 else if s ≤ t then s ^ 2 / (2 * t)
            else s - t / 2) 1 (Ici t) t := by
          have hd : HasDerivAt (fun s : ℝ ↦ s - t / 2) 1 t :=
            (hasDerivAt_id t).sub_const (t / 2)
          refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_)
            (by
              rw [ite_eq_right (not_le_of_gt hε), ite_eq_left le_rfl]
              field_simp [hε.ne']; ring)
          rcases eq_or_lt_of_le hs with rfl | hlt
          · rw [ite_eq_right (not_le_of_gt hε), ite_eq_left le_rfl]
            field_simp [hε.ne']; ring
          · rw [ite_eq_right (not_le_of_gt (lt_trans hε hlt)), ite_eq_right (not_le_of_gt hlt)]
        exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := t)]; exact hl.union hr)
      · rw [ite_eq_right (not_le_of_gt hgt)]
        exact ((hasDerivAt_id t).sub_const (ε / 2)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
            change (if s ≤ 0 then 0 else if s ≤ ε then s ^ 2 / (2 * ε) else s - ε / 2) =
              s - ε / 2
            rw [ite_eq_right (not_le_of_gt (lt_trans hε hs)), ite_eq_right (not_le_of_gt hs)])

lemma contDiff_posPartSmooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (posPartSmooth ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartSmooth hε t).differentiableAt, ?_⟩
  have hdeq : deriv (posPartSmooth ε) = posPartSmoothDeriv ε :=
    funext fun t ↦ (hasDerivAt_posPartSmooth hε t).deriv
  rw [hdeq]
  have hinner : Continuous (fun t : ℝ ↦ if t ≤ ε then t / ε else 1) :=
    Continuous.if_le (continuous_id.div_const ε) continuous_const
      continuous_id continuous_const (fun t ht ↦ by subst ht; exact div_self hε.ne')
  exact Continuous.if_le continuous_const hinner continuous_id continuous_const
    (fun t ht ↦ by subst ht; simp [hε.le])

/-- **Weak Log-Caccioppoli inequality** for `v = u + δ` (`u ≥ 0` a.e. on `Ω`, `δ > 0`):
`∫⁻ ζ² * |∇(log v)|² ≤ 4 (Λ / λ)² * ∫⁻ |∇ζ|²` for EVERY `ζ ∈ C_c¹(Ω)`. -/
theorem log_caccioppoli_w12 {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam δ : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hδ : 0 < δ)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ Ω, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x)
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) :
    ∫⁻ x, ENNReal.ofReal (ζ x ^ 2 * (u x + δ)⁻¹ ^ 2 * euclNormSq (g x)) ≤
      ENNReal.ofReal (4 * (Lam / lam) ^ 2) * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x)) := by
  let v : (Fin d → ℝ) → ℝ := fun x ↦ u x + δ
  have hv_sol : IsWeakEllipticSol Ω A v g := hu.add_const δ
  let F : ℝ → ℝ := fun t ↦ (posClamp δ t)⁻¹
  have hF_c1 : ContDiff ℝ 1 F :=
    (contDiff_posClamp hδ).inv fun t ↦ (posClamp_pos hδ t).ne'
  have hF_deriv : ∀ t : ℝ, deriv F t = -((posClamp δ t)⁻¹ ^ 2) * posClampDeriv δ t := fun t ↦ by
    have hd := (hasDerivAt_posClamp hδ t).inv (posClamp_pos hδ t).ne'
    change deriv (fun y ↦ (posClamp δ y)⁻¹) t = _
    exact hd.deriv.trans (by ring)
  have hF_bd : ∀ t : ℝ, |deriv F t| ≤ (δ / 2)⁻¹ ^ 2 := fun t ↦ by
    rw [hF_deriv t, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (posClampDeriv_bounds hδ t).1]
    calc (posClamp δ t)⁻¹ ^ 2 * posClampDeriv δ t
        ≤ (posClamp δ t)⁻¹ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (posClampDeriv_bounds hδ t).2 (sq_nonneg _)
      _ = (posClamp δ t)⁻¹ ^ 2 := mul_one _
      _ ≤ (δ / 2)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (posClamp_pos hδ t).le)
          ((inv_le_inv₀ (posClamp_pos hδ t) (by linarith)).mpr (posClamp_gt_half hδ t).le) 2
  have htest := weak_sol_test_comp_zeta_sq hΩ hLam hA_meas hA_bd hv_sol hζ hζ_cs hζ_sub
    hF_c1 (by positivity) hF_bd
  -- Rewrite a.e. on `tsupport ζ` using `v x ≥ δ` a.e.
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * (v x)⁻¹ ^ 2 * euclNormSq (g x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x)
  have hpt : ∀ᵐ x ∂(volume.restrict (tsupport ζ)),
      dotProduct (A x *ᵥ g x)
        ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) ≤
      (2 * Lam ^ 2 / lam) * Yf x - (lam / 2) * Xf x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn,
      self_mem_ae_restrict hζ_cs.isCompact.isClosed.measurableSet] with x hx_nn hxζ
    have hvx : δ ≤ v x := by dsimp [v]; linarith
    have hvp : 0 < v x := by linarith
    have hFx : F (v x) = (v x)⁻¹ := by dsimp [F]; rw [posClamp_eq_self hvx]
    have hFdx : deriv F (v x) = -((v x)⁻¹ ^ 2) := by
      rw [hF_deriv, posClamp_eq_self hvx]; unfold posClampDeriv; rw [ite_eq_left hvx]; ring
    rw [hFx, hFdx, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : lam * Xf x ≤ ζ x ^ 2 * (v x)⁻¹ ^ 2 * dotProduct (A x *ᵥ g x) (g x) :=
      (mul_le_mul_of_nonneg_left (hA_ell x (hζ_sub hxζ) (g x)) (by positivity)).trans_eq' (by
        dsimp [Xf]; ring)
    have h2 : 2 * ζ x * (v x)⁻¹ * dotProduct (A x *ᵥ g x) (gradVec ζ x) ≤
        (lam / 2) * Xf x + (2 * Lam ^ 2 / lam) * Yf x := by
      have hd := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hxζ) _) x (g x) (gradVec ζ x)
      set P : ℝ := |ζ x| * (v x)⁻¹ * Real.sqrt (euclNormSq (g x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x))
      have hbd1 : 2 * ζ x * (v x)⁻¹ * dotProduct (A x *ᵥ g x) (gradVec ζ x) ≤
          2 * Lam * P * Q :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos (inv_pos.mpr hvp)]
          exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by dsimp [P, Q]; ring))
      have hsq := mul_le_mul_of_nonneg_left (sq_nonneg ((lam / 2) * P - Lam * Q))
        (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
      have heq : (lam / 2)⁻¹ * ((lam / 2) * P - Lam * Q) ^ 2 =
          (lam / 2) * P ^ 2 - 2 * Lam * P * Q + (2 * Lam ^ 2 / lam) * Q ^ 2 := by
        field_simp [hlam.ne']; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp [P, Xf]; rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (euclNormSq_nonneg _)]
      have hQ2 : Q ^ 2 = Yf x := by dsimp [Q, Yf]; rw [Real.sq_sqrt (euclNormSq_nonneg _)]
      rw [hP2, hQ2] at heq; linarith
    dsimp [Xf] at h1 h2 ⊢; linarith
  have hXf_i : IntegrableOn Xf (tsupport ζ) volume := by
    have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
    obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
    set Cζ : ℝ := max Mζ 0
    refine (hg_i.const_mul (Cζ ^ 2 * δ⁻¹ ^ 2)).mono'
      (((hζ.continuous.pow 2).aestronglyMeasurable.mul
        ((measurable_inv.comp_aemeasurable
          ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const).aemeasurable
          |>.aestronglyMeasurable).pow 2)).mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((hu.1.g_meas i).mono_set hζ_sub).pow 2))
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn,
          self_mem_ae_restrict hζ_cs.isCompact.isClosed.measurableSet] with x hx_nn hxζ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (euclNormSq_nonneg _))]
        have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
          have hz := (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hxζ).trans
            (le_max_left Mζ 0)
          rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
        have hvi : (v x)⁻¹ ^ 2 ≤ δ⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (by dsimp [v]; linarith))
            ((inv_le_inv₀ (by dsimp [v]; linarith) hδ).mpr (by dsimp [v]; linarith)) 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hz2 hvi (sq_nonneg _) (by positivity)) (euclNormSq_nonneg _))
  have hYf_i : IntegrableOn Yf (tsupport ζ) volume :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv hζ i).pow 2).continuousOn.integrableOn_compact hζ_cs.isCompact
  have hzero_supp : ∀ x ∉ tsupport ζ,
      dotProduct (A x *ᵥ g x)
        ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) = 0 := fun x hx ↦ by
    have h0 : gradVec ζ x = 0 := by
      ext i; unfold gradVec partialDeriv
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
    simp [image_eq_zero_of_notMem_tsupport hx, h0]
  have htest_set : ∫ x in tsupport ζ, dotProduct (A x *ᵥ g x)
      ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_supp]; exact htest
  have hdot_i : IntegrableOn (fun x ↦ dotProduct (A x *ᵥ g x)
      ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x))
      (tsupport ζ) volume := by
    have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
    obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
    set Cζ : ℝ := max Mζ 0
    refine ((hg_i.const_mul (Lam * (Cζ * (δ / 2)⁻¹ + Cζ ^ 2 * (δ / 2)⁻¹ ^ 2))).add
      (hYf_i.const_mul (Lam * Cζ * (δ / 2)⁻¹))).mono'
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((hA_meas i j).aestronglyMeasurable.mono_set hζ_sub).mul
            ((hu.1.g_meas j).mono_set hζ_sub)).mul
          ((((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
            (hF_c1.continuous.comp_aestronglyMeasurable
              ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const))).mul
            (continuous_partialDeriv hζ i).aestronglyMeasurable).add
            (((hζ.continuous.pow 2).aestronglyMeasurable.mul
              ((hF_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable
                ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const))).mul
              ((hu.1.g_meas i).mono_set hζ_sub))))
      (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
        rw [Real.norm_eq_abs, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        have hz : |ζ x| ≤ Cζ :=
          (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hx).trans (le_max_left _ _)
        have hFbx : |F (v x)| ≤ (δ / 2)⁻¹ := by
          dsimp [F]; rw [abs_of_pos (inv_pos.mpr (posClamp_pos hδ _))]
          exact (inv_le_inv₀ (posClamp_pos hδ _) (by linarith)).mpr (posClamp_gt_half hδ _).le
        have hd1 := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (gradVec ζ x)
        have hd2 := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (g x)
        have ha : |2 * ζ x * F (v x) * dotProduct (A x *ᵥ g x) (gradVec ζ x)| ≤
            Lam * Cζ * (δ / 2)⁻¹ * (euclNormSq (g x) + Yf x) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hc : 2 * |ζ x| * |F (v x)| ≤ 2 * Cζ * (δ / 2)⁻¹ := by
            nlinarith [abs_nonneg (ζ x), abs_nonneg (F (v x))]
          have hy : 2 * Real.sqrt (euclNormSq (g x)) * Real.sqrt (euclNormSq (gradVec ζ x)) ≤
              euclNormSq (g x) + Yf x := by
            dsimp [Yf]; nlinarith [sq_nonneg (Real.sqrt (euclNormSq (g x)) -
              Real.sqrt (euclNormSq (gradVec ζ x))),
              Real.sq_sqrt (euclNormSq_nonneg (g x)),
              Real.sq_sqrt (euclNormSq_nonneg (gradVec ζ x))]
          calc 2 * |ζ x| * |F (v x)| * |dotProduct (A x *ᵥ g x) (gradVec ζ x)|
              ≤ (2 * Cζ * (δ / 2)⁻¹) * (Lam * Real.sqrt (euclNormSq (g x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) :=
                mul_le_mul hc hd1 (abs_nonneg _) (by positivity)
            _ = Lam * Cζ * (δ / 2)⁻¹ * (2 * Real.sqrt (euclNormSq (g x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
        have hb : |ζ x ^ 2 * deriv F (v x) * dotProduct (A x *ᵥ g x) (g x)| ≤
            Lam * Cζ ^ 2 * (δ / 2)⁻¹ ^ 2 * euclNormSq (g x) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
          have hd2' : |deriv F (v x)| ≤ (δ / 2)⁻¹ ^ 2 := hF_bd (v x)
          have hgg : |dotProduct (A x *ᵥ g x) (g x)| ≤ Lam * euclNormSq (g x) := by
            simpa only [mul_assoc, Real.mul_self_sqrt (euclNormSq_nonneg _)] using hd2
          calc ζ x ^ 2 * |deriv F (v x)| * |dotProduct (A x *ᵥ g x) (g x)|
              ≤ (Cζ ^ 2 * (δ / 2)⁻¹ ^ 2) * (Lam * euclNormSq (g x)) :=
                mul_le_mul (mul_le_mul hz2 hd2' (abs_nonneg _) (by positivity)) hgg
                  (abs_nonneg _) (by positivity)
            _ = _ := by ring
        calc |2 * ζ x * F (v x) * dotProduct (A x *ᵥ g x) (gradVec ζ x) +
                ζ x ^ 2 * deriv F (v x) * dotProduct (A x *ᵥ g x) (g x)|
            ≤ |2 * ζ x * F (v x) * dotProduct (A x *ᵥ g x) (gradVec ζ x)| +
              |ζ x ^ 2 * deriv F (v x) * dotProduct (A x *ᵥ g x) (g x)| := abs_add_le _ _
          _ ≤ _ := (add_le_add ha hb).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hmono : ∫ x in tsupport ζ, dotProduct (A x *ᵥ g x)
      ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) ≤
      ∫ x in tsupport ζ, ((2 * Lam ^ 2 / lam) * Yf x - (lam / 2) * Xf x) :=
    integral_mono_ae hdot_i ((hYf_i.const_mul _).sub (hXf_i.const_mul _)) hpt
  rw [htest_set, integral_sub (hYf_i.const_mul _) (hXf_i.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hint : ∫ x in tsupport ζ, Xf x ≤
      4 * (Lam / lam) ^ 2 * ∫ x in tsupport ζ, Yf x := by
    have h1 : (lam / 2) * ∫ x in tsupport ζ, Xf x ≤
        (2 * Lam ^ 2 / lam) * ∫ x in tsupport ζ, Yf x := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
    have hl : (lam / 2)⁻¹ * ((lam / 2) * ∫ x in tsupport ζ, Xf x) =
        ∫ x in tsupport ζ, Xf x := by field_simp [hlam.ne']
    have hr : (lam / 2)⁻¹ * ((2 * Lam ^ 2 / lam) * ∫ x in tsupport ζ, Yf x) =
        4 * (Lam / lam) ^ 2 * ∫ x in tsupport ζ, Yf x := by field_simp [hlam.ne']; ring
    linarith
  have hX_full : ∫⁻ x, ENNReal.ofReal (Xf x) = ENNReal.ofReal (∫ x in tsupport ζ, Xf x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hXf_i (Eventually.of_forall fun x ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (euclNormSq_nonneg _))]
    exact (setLIntegral_eq_of_compl_zero hζ_cs.isCompact.isClosed.measurableSet
      fun x hx ↦ by simp [Xf, image_eq_zero_of_notMem_tsupport hx]).symm
  have hY_full : ∫⁻ x, ENNReal.ofReal (Yf x) = ENNReal.ofReal (∫ x in tsupport ζ, Yf x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun x ↦
      euclNormSq_nonneg _)]
    exact (setLIntegral_eq_of_compl_zero hζ_cs.isCompact.isClosed.measurableSet
      fun x hx ↦ by
        have h0 : gradVec ζ x = 0 := by
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
        simp [Yf, h0, euclNormSq]).symm
  change ∫⁻ x, ENNReal.ofReal (Xf x) ≤
    ENNReal.ofReal (4 * (Lam / lam) ^ 2) * ∫⁻ x, ENNReal.ofReal (Yf x)
  rw [hX_full, hY_full, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hint

/-- **Weak negative-power Caccioppoli–Sobolev step (`d = n + 3`, `β > 0`, `δ > 0`)**:
for any weak solution `u ∈ W^{1,2}_loc(Ω)` with `u ≥ 0` a.e. on `Ω`, setting `v = u + δ`:
`(∫⁻ |ζ * v^{-β}|^{p*})^{2/p*} ≤ cI(d, Λ/λ) * ∫⁻ |∇ζ|² * v^{-2β}`! -/
theorem moser_inv_step_w12 {n : ℕ} {Ω : Set (Fin (n + 3) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ} {lam Lam δ β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hδ : 0 < δ) (hβ : 0 < β)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ Ω, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x)
    {ζ : (Fin (n + 3) → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let pstar : ℝ := 2 * d / (d - 2)
    let cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2))
    (∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (u x + δ) ^ (-β * pstar))) ^ (2 / pstar) ≤
      ENNReal.ofReal cI *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (u x + δ) ^ (-2 * β)) := by
  intro d pstar cI
  let v : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ u x + δ
  have hv_sol : IsWeakEllipticSol Ω A v g := hu.add_const δ
  let F : ℝ → ℝ := fun t ↦ (posClamp δ t) ^ (-(2 * β + 1))
  let G : ℝ → ℝ := fun t ↦ (posClamp δ t) ^ (-β)
  have hF_c1 : ContDiff ℝ 1 F :=
    (contDiff_posClamp hδ).rpow contDiff_const fun t ↦ (posClamp_pos hδ t).ne'
  have hG_c1 : ContDiff ℝ 1 G :=
    (contDiff_posClamp hδ).rpow contDiff_const fun t ↦ (posClamp_pos hδ t).ne'
  have hF_deriv : ∀ t : ℝ,
      deriv F t = -(2 * β + 1) * (posClamp δ t) ^ (-(2 * β + 2)) * posClampDeriv δ t := fun t ↦ by
    have hd := ((hasDerivAt_posClamp hδ t).rpow_const (Or.inl (posClamp_pos hδ t).ne')
      (p := -(2 * β + 1)))
    change deriv (fun y ↦ posClamp δ y ^ (-(2 * β + 1))) t = _
    rw [hd.deriv, show -(2 * β + 1) - 1 = -(2 * β + 2) by ring]; ring
  have hG_deriv : ∀ t : ℝ,
      deriv G t = -β * (posClamp δ t) ^ (-(β + 1)) * posClampDeriv δ t := fun t ↦ by
    have hd := ((hasDerivAt_posClamp hδ t).rpow_const (Or.inl (posClamp_pos hδ t).ne') (p := -β))
    change deriv (fun y ↦ posClamp δ y ^ (-β)) t = _
    rw [hd.deriv, show -β - 1 = -(β + 1) by ring]; ring
  have hF_bd : ∀ t : ℝ, |deriv F t| ≤ (2 * β + 1) * (δ / 2) ^ (-(2 * β + 2)) := fun t ↦ by
    rw [hF_deriv, abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 2 * β + 1),
      abs_of_pos (Real.rpow_pos_of_pos (posClamp_pos hδ t) _),
      abs_of_pos (posClampDeriv_bounds hδ t).1]
    have hpow : (posClamp δ t) ^ (-(2 * β + 2)) ≤ (δ / 2) ^ (-(2 * β + 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (posClamp_gt_half hδ t).le (by linarith)
    calc (2 * β + 1) * (posClamp δ t) ^ (-(2 * β + 2)) * posClampDeriv δ t
        ≤ (2 * β + 1) * (posClamp δ t) ^ (-(2 * β + 2)) * 1 :=
          mul_le_mul_of_nonneg_left (posClampDeriv_bounds hδ t).2
            (mul_nonneg (by linarith) (Real.rpow_nonneg (posClamp_pos hδ t).le _))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hG_bd : ∀ t : ℝ, |deriv G t| ≤ β * (δ / 2) ^ (-(β + 1)) := fun t ↦ by
    rw [hG_deriv, abs_mul, abs_mul, abs_neg, abs_of_pos hβ,
      abs_of_pos (Real.rpow_pos_of_pos (posClamp_pos hδ t) _),
      abs_of_pos (posClampDeriv_bounds hδ t).1]
    have hpow : (posClamp δ t) ^ (-(β + 1)) ≤ (δ / 2) ^ (-(β + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (posClamp_gt_half hδ t).le (by linarith)
    calc β * (posClamp δ t) ^ (-(β + 1)) * posClampDeriv δ t
        ≤ β * (posClamp δ t) ^ (-(β + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (posClampDeriv_bounds hδ t).2
            (mul_nonneg hβ.le (Real.rpow_nonneg (posClamp_pos hδ t).le _))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow hβ.le
  have htest := weak_sol_test_comp_zeta_sq hΩ hLam hA_meas hA_bd hv_sol hζ hζ_cs hζ_sub
    hF_c1 (by positivity) hF_bd
  have hgns := gns_p2_zeta_comp_weak hΩ hv_sol.1 hζ hζ_cs hζ_sub hG_c1 (by positivity) hG_bd
  -- Pointwise Caccioppoli bound on `tsupport ζ` (a.e., using `v x ≥ δ`).
  let Xf : (Fin (n + 3) → ℝ) → ℝ := fun x ↦
    ζ x ^ 2 * (v x) ^ (-(2 * β + 2)) * euclNormSq (g x)
  let Yf : (Fin (n + 3) → ℝ) → ℝ := fun x ↦
    euclNormSq (gradVec ζ x) * (v x) ^ (-2 * β)
  have hpt_cac : ∀ᵐ x ∂(volume.restrict (tsupport ζ)),
      dotProduct (A x *ᵥ g x)
        ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) ≤
      (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x - ((2 * β + 1) * lam / 2) * Xf x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn,
      self_mem_ae_restrict hζ_cs.isCompact.isClosed.measurableSet] with x hx_nn hxζ
    have hvx : δ ≤ v x := by dsimp [v]; linarith
    have hvp : 0 < v x := by linarith
    have hFx : F (v x) = (v x) ^ (-(2 * β + 1)) := by dsimp [F]; rw [posClamp_eq_self hvx]
    have hFdx : deriv F (v x) = -(2 * β + 1) * (v x) ^ (-(2 * β + 2)) := by
      rw [hF_deriv, posClamp_eq_self hvx]; unfold posClampDeriv; rw [ite_eq_left hvx]; ring
    rw [hFx, hFdx, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : (2 * β + 1) * lam * Xf x ≤
        (2 * β + 1) * ζ x ^ 2 * (v x) ^ (-(2 * β + 2)) * dotProduct (A x *ᵥ g x) (g x) :=
      (mul_le_mul_of_nonneg_left (hA_ell x (hζ_sub hxζ) (g x)) (by positivity)).trans_eq' (by
        dsimp [Xf]; ring)
    have h2 : 2 * ζ x * (v x) ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ g x) (gradVec ζ x) ≤
        ((2 * β + 1) * lam / 2) * Xf x + (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x := by
      have hd := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hxζ) _) x (g x) (gradVec ζ x)
      set P : ℝ := |ζ x| * (v x) ^ (-(β + 1)) * Real.sqrt (euclNormSq (g x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x)) * (v x) ^ (-β)
      have hfact : (v x) ^ (-(2 * β + 1)) = (v x) ^ (-(β + 1)) * (v x) ^ (-β) := by
        rw [← Real.rpow_add hvp]; congr 1; ring
      have hbd1 : 2 * ζ x * (v x) ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ g x) (gradVec ζ x) ≤
          2 * Lam * P * Q :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos (Real.rpow_pos_of_pos hvp _)]
          exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by
            rw [hfact]; dsimp [P, Q]; ring))
      set a : ℝ := (2 * β + 1) * lam / 2
      have ha_pos : 0 < a := by positivity
      have hsq := mul_le_mul_of_nonneg_left (sq_nonneg (a * P - Lam * Q)) (inv_nonneg.mpr ha_pos.le)
      have heq : a⁻¹ * (a * P - Lam * Q) ^ 2 = a * P ^ 2 - 2 * Lam * P * Q + (Lam ^ 2 / a) *
        Q ^ 2 :=
        by field_simp [ha_pos.ne']; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp [P, Xf]; rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (euclNormSq_nonneg _),
          ← Real.rpow_natCast ((v x) ^ (-(β + 1))) 2, ← Real.rpow_mul hvp.le]
        congr 2; push_cast; ring
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp [Q, Yf]; rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _),
          ← Real.rpow_natCast ((v x) ^ (-β)) 2, ← Real.rpow_mul hvp.le]
        congr 2; push_cast; ring
      have hcoeff : Lam ^ 2 / a = 2 * Lam ^ 2 / ((2 * β + 1) * lam) := by
        dsimp [a]; field_simp [(by positivity : 0 < (2 * β + 1) * lam).ne']
      rw [hP2, hQ2, hcoeff] at heq; linarith
    have heq_neg : ζ x ^ 2 * (-(2 * β + 1) * (v x) ^ (-(2 * β + 2))) =
        -((2 * β + 1) * ζ x ^ 2 * (v x) ^ (-(2 * β + 2))) := by ring
    rw [heq_neg]; linarith
  have hXf_i : IntegrableOn Xf (tsupport ζ) volume := by
    have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
    obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
    set Cζ : ℝ := max Mζ 0
    refine (hg_i.const_mul (Cζ ^ 2 * δ ^ (-(2 * β + 2)))).mono'
      (((hζ.continuous.pow 2).aestronglyMeasurable.mul
        (((measurable_id.pow_const (-(2 * β + 2))).comp_aemeasurable
          ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const).aemeasurable
          ).aestronglyMeasurable)).mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((hu.1.g_meas i).mono_set hζ_sub).pow 2))
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn,
          self_mem_ae_restrict hζ_cs.isCompact.isClosed.measurableSet] with x hx_nn hxζ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (by dsimp [v]; linarith) _)) (euclNormSq_nonneg _))]
        have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
          have hz := (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hxζ).trans
            (le_max_left Mζ 0)
          rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
        have hp : (v x) ^ (-(2 * β + 2)) ≤ δ ^ (-(2 * β + 2)) :=
          Real.rpow_le_rpow_of_nonpos hδ (by dsimp [v]; linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hz2 hp (Real.rpow_nonneg (by dsimp [v]; linarith) _) (by positivity))
          (euclNormSq_nonneg _))
  have hYf_i : IntegrableOn Yf (tsupport ζ) volume := by
    have hgrad_i : IntegrableOn (fun x ↦ euclNormSq (gradVec ζ x)) (tsupport ζ) volume :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv hζ i).pow 2).continuousOn.integrableOn_compact hζ_cs.isCompact
    refine (hgrad_i.const_mul (δ ^ (-2 * β))).mono'
      ((continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv hζ i).pow 2).aestronglyMeasurable.mul
        (((measurable_id.pow_const (-2 * β)).comp_aemeasurable
        ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const).aemeasurable
        ).aestronglyMeasurable))
      (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn] with x hx_nn
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclNormSq_nonneg _)
          (Real.rpow_nonneg (by dsimp [v]; linarith) _)), mul_comm (δ ^ (-2 * β))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hδ (by dsimp [v]; linarith) (by linarith))
          (euclNormSq_nonneg _))
  have hdot_i : IntegrableOn (fun x ↦ dotProduct (A x *ᵥ g x)
      ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x))
      (tsupport ζ) volume := by
    have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦
        hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
    have hgrad_i : IntegrableOn (fun x ↦ euclNormSq (gradVec ζ x)) (tsupport ζ) volume :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv hζ i).pow 2).continuousOn.integrableOn_compact hζ_cs.isCompact
    obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
    set Cζ : ℝ := max Mζ 0
    set BF : ℝ := (δ / 2) ^ (-(2 * β + 1))
    set BD : ℝ := (2 * β + 1) * (δ / 2) ^ (-(2 * β + 2))
    refine ((hg_i.const_mul (Lam * (Cζ * BF + Cζ ^ 2 * BD))).add
      (hgrad_i.const_mul (Lam * Cζ * BF))).mono'
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((hA_meas i j).aestronglyMeasurable.mono_set hζ_sub).mul
            ((hu.1.g_meas j).mono_set hζ_sub)).mul
          ((((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
            (hF_c1.continuous.comp_aestronglyMeasurable
              ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const))).mul
            (continuous_partialDeriv hζ i).aestronglyMeasurable).add
            (((hζ.continuous.pow 2).aestronglyMeasurable.mul
              ((hF_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable
                ((hu.1.u_meas.mono_set hζ_sub).add aestronglyMeasurable_const))).mul
              ((hu.1.g_meas i).mono_set hζ_sub))))
      (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
        rw [Real.norm_eq_abs, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        have hz : |ζ x| ≤ Cζ :=
          (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hx).trans (le_max_left _ _)
        have hFbx : |F (v x)| ≤ BF := by
          dsimp [F, BF]; rw [abs_of_pos (Real.rpow_pos_of_pos (posClamp_pos hδ _) _)]
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (posClamp_gt_half hδ _).le (by linarith)
        have hd1 := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (gradVec ζ x)
        have hd2 := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (g x)
        have ha : |2 * ζ x * F (v x) * dotProduct (A x *ᵥ g x) (gradVec ζ x)| ≤
            Lam * Cζ * BF * (euclNormSq (g x) + euclNormSq (gradVec ζ x)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hc : 2 * |ζ x| * |F (v x)| ≤ 2 * Cζ * BF := by
            nlinarith [abs_nonneg (ζ x), abs_nonneg (F (v x))]
          have hy : 2 * Real.sqrt (euclNormSq (g x)) * Real.sqrt (euclNormSq (gradVec ζ x)) ≤
              euclNormSq (g x) + euclNormSq (gradVec ζ x) := by
            nlinarith [sq_nonneg (Real.sqrt (euclNormSq (g x)) -
              Real.sqrt (euclNormSq (gradVec ζ x))),
              Real.sq_sqrt (euclNormSq_nonneg (g x)),
              Real.sq_sqrt (euclNormSq_nonneg (gradVec ζ x))]
          exact ((mul_le_mul hc hd1 (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans
            (mul_le_mul_of_nonneg_left hy (by positivity))
        have hb : |ζ x ^ 2 * deriv F (v x) * dotProduct (A x *ᵥ g x) (g x)| ≤
            Lam * Cζ ^ 2 * BD * euclNormSq (g x) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by nlinarith [sq_abs (ζ x), abs_nonneg (ζ x)]
          have hgg : |dotProduct (A x *ᵥ g x) (g x)| ≤ Lam * euclNormSq (g x) := by
            simpa only [mul_assoc, Real.mul_self_sqrt (euclNormSq_nonneg _)] using hd2
          exact (mul_le_mul (mul_le_mul hz2 (hF_bd (v x)) (abs_nonneg _) (by positivity)) hgg
            (abs_nonneg _) (by positivity)).trans_eq (by ring)
        exact (abs_add_le _ _).trans
          ((add_le_add ha hb).trans_eq (by dsimp only [Pi.add_apply]; ring)))
  have hzero_supp : ∀ x ∉ tsupport ζ,
      dotProduct (A x *ᵥ g x)
        ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) = 0 := fun x hx ↦ by
    have h0 : gradVec ζ x = 0 := by
      ext i; unfold gradVec partialDeriv
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
    simp [image_eq_zero_of_notMem_tsupport hx, h0]
  have hmono : ∫ x in tsupport ζ, dotProduct (A x *ᵥ g x)
      ((2 * ζ x * F (v x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (v x)) • g x) ≤
      ∫ x in tsupport ζ, ((2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x -
        ((2 * β + 1) * lam / 2) * Xf x) :=
    integral_mono_ae hdot_i ((hYf_i.const_mul _).sub (hXf_i.const_mul _)) hpt_cac
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_supp, htest,
    integral_sub (hYf_i.const_mul _) (hXf_i.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hcac : ∫ x in tsupport ζ, Xf x ≤
      (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x in tsupport ζ, Yf x := by
    have h1 : ((2 * β + 1) * lam / 2) * ∫ x in tsupport ζ, Xf x ≤
        (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * ∫ x in tsupport ζ, Yf x := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity :
      0 ≤ (2 * β + 1) * lam / 2))
    have hl : ((2 * β + 1) * lam / 2)⁻¹ * (((2 * β + 1) * lam / 2) *
        ∫ x in tsupport ζ, Xf x) = ∫ x in tsupport ζ, Xf x := by
      field_simp [(by linarith : 0 < 2 * β + 1).ne', hlam.ne']
    have hr : ((2 * β + 1) * lam / 2)⁻¹ * ((2 * Lam ^ 2 / ((2 * β + 1) * lam)) *
        ∫ x in tsupport ζ, Yf x) =
        (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x in tsupport ζ, Yf x := by
      field_simp [(by linarith : 0 < 2 * β + 1).ne', hlam.ne']; ring
    linarith
  have hgrad_le : ∫⁻ x, ENNReal.ofReal
      (euclNormSq (G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x)) ≤
      ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) * ∫⁻ x, ENNReal.ofReal (Yf x) := by
    have hae_grad : ∀ᵐ x ∂(volume.restrict (tsupport ζ)),
        euclNormSq (G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x) ≤
          2 * Yf x + 2 * β ^ 2 * Xf x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn] with x hx_nn
      have hvx : δ ≤ v x := by dsimp [v]; linarith
      have hvp : 0 < v x := by linarith
      have hGx : G (v x) = (v x) ^ (-β) := by dsimp [G]; rw [posClamp_eq_self hvx]
      have hGdx : deriv G (v x) = -β * (v x) ^ (-(β + 1)) := by
        rw [hG_deriv, posClamp_eq_self hvx]; unfold posClampDeriv; rw [ite_eq_left hvx]; ring
      rw [hGx, hGdx]
      have h1 := euclNormSq_add_le ((v x) ^ (-β) • gradVec ζ x)
        ((ζ x * (-β * (v x) ^ (-(β + 1)))) • g x)
      rw [euclNormSq_smul, euclNormSq_smul] at h1
      have hsq1 : ((v x) ^ (-β)) ^ 2 = (v x) ^ (-2 * β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hvp.le]; congr 1; push_cast; ring
      have hsq2 : ((v x) ^ (-(β + 1))) ^ 2 = (v x) ^ (-(2 * β + 2)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hvp.le]; congr 1; push_cast; ring
      have ht1 : ((v x) ^ (-β)) ^ 2 * euclNormSq (gradVec ζ x) = Yf x := by
        rw [hsq1]; dsimp [Yf]; ring
      have ht2 : (ζ x * (-β * (v x) ^ (-(β + 1)))) ^ 2 * euclNormSq (g x) = β ^ 2 * Xf x := by
        rw [mul_pow, mul_pow, neg_sq, hsq2]; dsimp [Xf]; ring
      linarith
    have hzero_h : ∀ x ∉ tsupport ζ,
        G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x = 0 := fun x hx ↦ by
      have h0 : gradVec ζ x = 0 := by
        ext i; unfold gradVec partialDeriv
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
      simp [image_eq_zero_of_notMem_tsupport hx, h0]
    have h1 : ∫⁻ x, ENNReal.ofReal
        (euclNormSq (G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x)) =
        ∫⁻ x in tsupport ζ, ENNReal.ofReal
          (euclNormSq (G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x)) :=
      (setLIntegral_eq_of_compl_zero
        hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
          rw [show G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x = 0 from
            hzero_h x hx]; simp [euclNormSq]).symm
    have hY_eq : ∫⁻ x, ENNReal.ofReal (Yf x) = ENNReal.ofReal (∫ x in tsupport ζ, Yf x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hYf_i (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn] with x hx_nn
        exact mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (by dsimp [v]; linarith) _))]
      exact (setLIntegral_eq_of_compl_zero
        hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
          have h0 : gradVec ζ x = 0 := by
            ext i; unfold gradVec partialDeriv
            rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
          simp [Yf, h0, euclNormSq]).symm
    have hX_eq : ∫⁻ x in tsupport ζ, ENNReal.ofReal (Xf x) =
        ENNReal.ofReal (∫ x in tsupport ζ, Xf x) :=
      (ofReal_integral_eq_lintegral_ofReal hXf_i (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn] with x hx_nn
        exact mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (by dsimp [v]; linarith) _)) (euclNormSq_nonneg _))).symm
    rw [h1, hY_eq]
    calc ∫⁻ x in tsupport ζ, ENNReal.ofReal
            (euclNormSq (G (v x) • gradVec ζ x + (ζ x * deriv G (v x)) • g x))
        ≤ ∫⁻ x in tsupport ζ, ENNReal.ofReal (2 * Yf x + 2 * β ^ 2 * Xf x) :=
          lintegral_mono_ae (hae_grad.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (2 * (∫ x in tsupport ζ, Yf x) +
            2 * β ^ 2 * (∫ x in tsupport ζ, Xf x)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (f := fun x ↦ 2 * Yf x + 2 * β ^ 2 * Xf x)
            ((hYf_i.const_mul 2).add (hXf_i.const_mul (2 * β ^ 2))) (by
              filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn] with x hx_nn
              have hvnn : 0 ≤ v x := by dsimp [v]; linarith
              exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (euclNormSq_nonneg _)
                (Real.rpow_nonneg hvnn _))) (mul_nonneg (by positivity)
                (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hvnn _))
                  (euclNormSq_nonneg _)))),
            integral_add (f := fun x ↦ 2 * Yf x) (hYf_i.const_mul 2)
              (hXf_i.const_mul (2 * β ^ 2)),
            integral_const_mul, integral_const_mul]
      _ ≤ ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2) * ∫ x in tsupport ζ, Yf x) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hβ_rat : 4 * β ^ 2 / (2 * β + 1) ^ 2 ≤ 1 :=
            (div_le_one (by positivity)).mpr (by nlinarith)
          have h2 := mul_le_mul_of_nonneg_left hcac (by positivity : 0 ≤ 2 * β ^ 2)
          have hYnn : 0 ≤ ∫ x in tsupport ζ, Yf x := integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn] with x hx_nn
            exact mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (by dsimp [v]; linarith) _))
          have hcoef : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) ≤
              2 * (Lam / lam) ^ 2 := by
            calc 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2)
                = (4 * β ^ 2 / (2 * β + 1) ^ 2) * (2 * (Lam / lam) ^ 2) := by ring
              _ ≤ 1 * (2 * (Lam / lam) ^ 2) :=
                  mul_le_mul_of_nonneg_right hβ_rat (by positivity)
              _ = 2 * (Lam / lam) ^ 2 := one_mul _
          nlinarith
      _ = ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
            ENNReal.ofReal (∫ x in tsupport ζ, Yf x) := ENNReal.ofReal_mul (by positivity)
  have hlhs_eq : ∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (v x) ^ (-β * pstar)) =
      ∫⁻ x, ENNReal.ofReal (|ζ x * G (v x)| ^ pstar) := by
    have hpos : 0 < pstar := div_pos (by dsimp [d]; positivity)
      (by dsimp [d]; push_cast; linarith)
    have hzero : ∀ x ∉ tsupport ζ,
        ENNReal.ofReal (|ζ x| ^ pstar * (v x) ^ (-β * pstar)) =
          ENNReal.ofReal (|ζ x * G (v x)| ^ pstar) := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hpos.ne']
    have hae : ∀ᵐ x ∂volume,
        ENNReal.ofReal (|ζ x| ^ pstar * (v x) ^ (-β * pstar)) =
          ENNReal.ofReal (|ζ x * G (v x)| ^ pstar) := by
      have := (ae_restrict_iff' hζ_cs.isCompact.isClosed.measurableSet).mp
        (ae_restrict_of_ae_restrict_of_subset hζ_sub hu_nn)
      filter_upwards [this] with x hx
      by_cases hxζ : x ∈ tsupport ζ
      · have hvx : δ ≤ v x := by dsimp [v]; linarith [hx hxζ]
        have hvp : 0 < v x := by linarith
        congr 1; dsimp only [G]; rw [posClamp_eq_self hvx, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hvp _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hvp.le _),
          ← Real.rpow_mul hvp.le]
      · exact hzero x hxζ
    exact lintegral_congr_ae hae
  rw [hlhs_eq]
  exact hgns.trans ((mul_le_mul_right hgrad_le _).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))

/-- Truncated `C¹(ℝ)` power function `t ↦ max(t,0) * (capSmooth M (max(t,0)))^γ` (`γ > 0`),
with derivative `0` on `(-∞, 0]`, bounded in `[0, (γ + 1) * (M + 1)^γ]` on `ℝ`. -/
def posPowCap (M γ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t * (capSmooth M t) ^ γ

/-- Derivative of the smoothed capped positive-power truncation. -/
def posPowCapDeriv (M γ t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else (capSmooth M t) ^ γ + γ * t * (capSmooth M t) ^ (γ - 1) * capSmoothDeriv M t

lemma posPowCap_nonneg {M γ : ℝ} (hM : 0 < M) (t : ℝ) : 0 ≤ posPowCap M γ t := by
  unfold posPowCap; split_ifs with h
  · exact le_rfl
  · push Not at h; exact mul_nonneg h.le (Real.rpow_nonneg (capSmooth_pos hM h).le _)

lemma posPowCap_le_rpow {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) (t : ℝ) :
    posPowCap M γ t ≤ (max t 0) ^ (γ + 1) := by
  unfold posPowCap; split_ifs with h
  · exact Real.rpow_nonneg (le_max_right _ _) _
  · push Not at h; rw [max_eq_left h.le]
    calc t * (capSmooth M t) ^ γ
        ≤ t * t ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (capSmooth_pos hM h).le (capSmooth_le_self M t) hγ.le) h.le
      _ = t ^ (1 : ℝ) * t ^ γ := by rw [Real.rpow_one]
      _ = t ^ (γ + 1) := by rw [← Real.rpow_add h, add_comm]

lemma posPowCap_eq_rpow_of_le {M γ t : ℝ} (ht : t ≤ M) (hγ : 0 < γ) :
    posPowCap M γ t = (max t 0) ^ (γ + 1) := by
  unfold posPowCap; split_ifs with h
  · rw [max_eq_right h, Real.zero_rpow (by linarith)]
  · push Not at h; rw [max_eq_left h.le, capSmooth_eq_self ht,
      Real.rpow_add h, Real.rpow_one, mul_comm]

lemma posPowCapDeriv_bounds {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) (t : ℝ) :
    0 ≤ posPowCapDeriv M γ t ∧ posPowCapDeriv M γ t ≤ (γ + 1) * (M + 1) ^ γ := by
  unfold posPowCapDeriv; split_ifs with h
  · exact ⟨le_rfl, by positivity⟩
  · push Not at h
    have hp_pos : 0 < capSmooth M t := capSmooth_pos hM h
    have hp_lt : capSmooth M t < M + 1 := capSmooth_lt_succ t
    have hd_b := capSmoothDeriv_bounds M t
    have hmul : t * capSmoothDeriv M t ≤ capSmooth M t := mul_capSmoothDeriv_le hM.le
    constructor
    · exact add_nonneg (Real.rpow_nonneg hp_pos.le _)
        (mul_nonneg (mul_nonneg (mul_nonneg hγ.le h.le) (Real.rpow_nonneg hp_pos.le _)) hd_b.1.le)
    · have hterm : γ * t * (capSmooth M t) ^ (γ - 1) * capSmoothDeriv M t ≤
          γ * (capSmooth M t) ^ γ := by
        calc γ * t * (capSmooth M t) ^ (γ - 1) * capSmoothDeriv M t
            = γ * (t * capSmoothDeriv M t) * (capSmooth M t) ^ (γ - 1) := by ring
          _ ≤ γ * (capSmooth M t) * (capSmooth M t) ^ (γ - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hγ.le)
                (Real.rpow_nonneg hp_pos.le _)
          _ = γ * ((capSmooth M t) ^ (1 : ℝ) * (capSmooth M t) ^ (γ - 1)) := by
              rw [Real.rpow_one]; ring
          _ = γ * (capSmooth M t) ^ γ := by rw [← Real.rpow_add hp_pos]; ring_nf
      have hpow : (capSmooth M t) ^ γ ≤ (M + 1) ^ γ :=
        Real.rpow_le_rpow hp_pos.le hp_lt.le hγ.le
      nlinarith

lemma hasDerivAt_posPowCap {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) (t : ℝ) :
    HasDerivAt (posPowCap M γ) (posPowCapDeriv M γ t) t := by
  unfold posPowCap posPowCapDeriv
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left hs.le)
  · rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun s ↦ if s ≤ 0 then 0 else s * (capSmooth M s) ^ γ)
        0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (fun s ↦ if s ≤ 0 then 0 else s * (capSmooth M s) ^ γ)
        0 (Ici 0) 0 := by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ (γ + 1)) 0 0 := by
        simpa [Real.zero_rpow hγ.ne'] using
          Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inr (by linarith : 1 ≤ γ + 1)) (x := (0 : ℝ))
      have hev : (fun s ↦ if s ≤ 0 then 0 else s * (capSmooth M s) ^ γ) =ᶠ[𝓝[Ici 0] 0]
          fun s ↦ s ^ (γ + 1) := by
        refine Filter.eventually_of_mem (Ico_mem_nhdsGE hM) fun s hs ↦ ?_
        rcases eq_or_lt_of_le hs.1 with rfl | hp
        · simp [Real.zero_rpow (by linarith : γ + 1 ≠ 0)]
        · dsimp only; rw [ite_eq_right (not_le_of_gt hp), capSmooth_eq_self hs.2.le,
            Real.rpow_add hp, Real.rpow_one, mul_comm]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        rw [ite_eq_left le_rfl, Real.zero_rpow (by linarith)])
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hl.union hr)
  · rw [ite_eq_right (not_le_of_gt hgt)]
    have hnh : (fun s ↦ if s ≤ 0 then 0 else s * (capSmooth M s) ^ γ) =ᶠ[𝓝 t]
        fun s ↦ s * (capSmooth M s) ^ γ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right (not_le_of_gt hs)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hnh
    have hcap := (hasDerivAt_capSmooth M t).rpow_const (p := γ) (Or.inl (capSmooth_pos hM hgt).ne')
    have hmul := (hasDerivAt_id t).mul hcap
    exact (hmul.congr_deriv (by dsimp [id]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

lemma contDiff_posPowCap {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) :
    ContDiff ℝ 1 (posPowCap M γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPowCap hM hγ t).differentiableAt, ?_⟩
  have hdeq : deriv (posPowCap M γ) = posPowCapDeriv M γ :=
    funext fun t ↦ (hasDerivAt_posPowCap hM hγ t).deriv
  rw [hdeq]
  have hcont_pos : ContinuousOn (posPowCapDeriv M γ) (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t ↦ (capSmooth M t) ^ γ +
        γ * t * (capSmooth M t) ^ (γ - 1) * capSmoothDeriv M t) ?_
      (fun t ht ↦ by unfold posPowCapDeriv; rw [ite_eq_right (not_le_of_gt ht)])
    have hcc : Continuous (capSmooth M) := (contDiff_capSmooth M).continuous
    have hcd : Continuous (capSmoothDeriv M) := by
      have := (contDiff_capSmooth M).continuous_deriv le_rfl
      have hde : deriv (capSmooth M) = capSmoothDeriv M :=
        funext fun s ↦ (hasDerivAt_capSmooth M s).deriv
      rwa [hde] at this
    exact (hcc.continuousOn.rpow_const fun _ _ ↦ Or.inr hγ.le).add
      ((((continuousOn_const.mul continuousOn_id).mul
        (hcc.continuousOn.rpow_const fun t ht ↦ Or.inl (capSmooth_pos hM ht).ne')).mul
        hcd.continuousOn))
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : posPowCapDeriv M γ =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        unfold posPowCapDeriv; rw [ite_eq_left hs.le]; rfl
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, show posPowCapDeriv M γ 0 = 0 by simp [posPowCapDeriv]]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hδ : 0 < min M ((ε / (2 * (γ + 1))) ^ γ⁻¹) :=
      lt_min hM (Real.rpow_pos_of_pos (by positivity) _)
    refine Filter.eventually_of_mem (Iio_mem_nhds hδ) fun s hs ↦ ?_
    rw [Real.dist_eq, sub_zero]
    by_cases hs0 : s ≤ 0
    · simp [posPowCapDeriv, hs0, hε]
    · push Not at hs0
      have hsM : s ≤ M := hs.le.trans (min_le_left _ _)
      have hsp : s < (ε / (2 * (γ + 1))) ^ γ⁻¹ := lt_of_lt_of_le hs (min_le_right _ _)
      have hval : posPowCapDeriv M γ s = (γ + 1) * s ^ γ := by
        unfold posPowCapDeriv; rw [ite_eq_right (not_le_of_gt hs0), capSmooth_eq_self hsM]
        unfold capSmoothDeriv; rw [ite_eq_left hsM, mul_one]
        calc s ^ γ + γ * s * s ^ (γ - 1)
            = s ^ γ + γ * (s ^ (1 : ℝ) * s ^ (γ - 1)) := by rw [Real.rpow_one]; ring
          _ = s ^ γ + γ * s ^ γ := by rw [← Real.rpow_add hs0]; ring_nf
          _ = (γ + 1) * s ^ γ := by ring
      rw [hval, abs_of_nonneg (by positivity)]
      have hsg : s ^ γ < ε / (2 * (γ + 1)) := by
        calc s ^ γ < ((ε / (2 * (γ + 1))) ^ γ⁻¹) ^ γ :=
              Real.rpow_lt_rpow hs0.le hsp hγ
          _ = ε / (2 * (γ + 1)) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one]
      have := mul_lt_mul_of_pos_left hsg (by linarith : 0 < γ + 1)
      have heq : (γ + 1) * (ε / (2 * (γ + 1))) = ε / 2 := by
        field_simp [(by linarith : 0 < γ + 1).ne']
      linarith
  · exact hcont_pos.continuousAt (Ioi_mem_nhds hgt)

/-- **Weak positive-power Caccioppoli–Sobolev step (`d = n + 3`, `β ≥ 1`)** for ANY weak solution
`u ∈ W^{1,2}_loc(Ω)` (NO sign assumption and NO a priori `L^∞` assumption!):
`(∫⁻ |ζ * (max u 0)^β|^{p*})^{2/p*} ≤ cS * β * ∫⁻ |∇ζ|² * (max u 0)^{2β}`! -/
theorem moser_pos_step_w12 {n : ℕ} {Ω : Set (Fin (n + 3) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ} {lam Lam β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hβ : 1 ≤ β)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ Ω, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ Ω, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g)
    {ζ : (Fin (n + 3) → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let pstar : ℝ := 2 * d / (d - 2)
    let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2))
    (∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (β * pstar))) ^ (2 / pstar) ≤
      ENNReal.ofReal (cS * β) *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * β)) := by
  intro d pstar cS
  have hpstar_pos : 0 < pstar := div_pos (by dsimp [d]; positivity)
    (by dsimp [d]; push_cast; linarith)
  -- Helper: given `C¹` globally Lipschitz `F, G` with `F ≥ 0`, `F' ≥ 0`, `F² ≤ G² * F'`,
  -- `(G')² ≤ β * F'`, and `|G t| ≤ (max t 0)^β`, deduce the GNS-Caccioppoli inequality for `G`.
  have hgen : ∀ (F G : ℝ → ℝ) (LF LG : ℝ),
      ContDiff ℝ 1 F → ContDiff ℝ 1 G → 0 ≤ LF → 0 ≤ LG →
      (∀ t, |deriv F t| ≤ LF) → (∀ t, |deriv G t| ≤ LG) →
      (∀ t, 0 ≤ deriv F t) →
      (∀ t, F t ^ 2 ≤ (max t 0) ^ (2 * β) * deriv F t) →
      (∀ t, deriv G t ^ 2 ≤ β * deriv F t) →
      (∀ t, 0 ≤ G t ∧ G t ≤ (max t 0) ^ β) →
      (∫⁻ x, ENNReal.ofReal (|ζ x * G (u x)| ^ pstar)) ^ (2 / pstar) ≤
        ENNReal.ofReal (cS * β) *
          ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * β)) := by
    intro F G LF LG hF hG hLF hLG hF'bd hG'bd hF'nn hFG hG'F' hGbd
    have htest := weak_sol_test_comp_zeta_sq hΩ hLam hA_meas hA_bd hu hζ hζ_cs hζ_sub
      hF hLF hF'bd
    have hgns := gns_p2_zeta_comp_weak hΩ hu.1 hζ hζ_cs hζ_sub hG hLG hG'bd
    let Xf : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * deriv F (u x) * euclNormSq (g x)
    let Yf : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * β)
    have hpt : ∀ x ∈ tsupport ζ,
        (lam / 2) * Xf x - (2 * Lam ^ 2 / lam) * Yf x ≤
        dotProduct (A x *ᵥ g x)
          ((2 * ζ x * F (u x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (u x)) • g x) := fun x hx ↦ by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : lam * Xf x ≤ ζ x ^ 2 * deriv F (u x) * dotProduct (A x *ᵥ g x) (g x) :=
        (mul_le_mul_of_nonneg_left (hA_ell x (hζ_sub hx) (g x))
          (mul_nonneg (sq_nonneg _) (hF'nn _))).trans_eq' (by dsimp [Xf]; ring)
      have h2 : -(2 * ζ x * F (u x) * dotProduct (A x *ᵥ g x) (gradVec ζ x)) ≤
          (lam / 2) * Xf x + (2 * Lam ^ 2 / lam) * Yf x := by
        have hd := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (gradVec ζ x)
        set P : ℝ := |ζ x| * Real.sqrt (deriv F (u x)) * Real.sqrt (euclNormSq (g x))
        set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x)) * (max (u x) 0) ^ β
        have hF_le : |F (u x)| ≤ (max (u x) 0) ^ β * Real.sqrt (deriv F (u x)) := by
          refine (sq_le_sq₀ (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.sqrt_nonneg _))).mp ?_
          rw [sq_abs, mul_pow, Real.sq_sqrt (hF'nn _),
            ← Real.rpow_natCast ((max (u x) 0) ^ β) 2, ← Real.rpow_mul (le_max_right _ _),
            show β * ((2 : ℕ) : ℝ) = 2 * β by push_cast; ring]
          exact hFG (u x)
        have hbd1 : -(2 * ζ x * F (u x) * dotProduct (A x *ᵥ g x) (gradVec ζ x)) ≤
            2 * Lam * P * Q :=
          (neg_le_abs _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hF_le (by positivity)) hd
              (abs_nonneg _) (by positivity)).trans_eq (by dsimp [P, Q]; ring))
        have hsq := mul_le_mul_of_nonneg_left (sq_nonneg ((lam / 2) * P - Lam * Q))
          (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
        have heq : (lam / 2)⁻¹ * ((lam / 2) * P - Lam * Q) ^ 2 =
            (lam / 2) * P ^ 2 - 2 * Lam * P * Q + (2 * Lam ^ 2 / lam) * Q ^ 2 := by
          field_simp [hlam.ne']; ring
        have hP2 : P ^ 2 = Xf x := by
          dsimp [P, Xf]; rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hF'nn _),
            Real.sq_sqrt (euclNormSq_nonneg _)]
        have hQ2 : Q ^ 2 = Yf x := by
          dsimp [Q, Yf]; rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _),
            ← Real.rpow_natCast ((max (u x) 0) ^ β) 2, ← Real.rpow_mul (le_max_right _ _)]
          congr 2; push_cast; ring
        rw [hP2, hQ2] at heq; linarith
      linarith
    -- If `∫⁻ Yf = ⊤`, the desired inequality is trivial (`_ ≤ ⊤`).
    by_cases hYtop : ∫⁻ x, ENNReal.ofReal (Yf x) = ⊤
    · have hcpos : 0 < cS * β := by
        dsimp [cS]; have : 0 < d := by dsimp [d]; positivity
        have : 0 < d - 2 := by dsimp [d]; push_cast; linarith
        have : 0 < d - 1 := by dsimp [d]; push_cast; linarith
        positivity
      change _ ≤ ENNReal.ofReal (cS * β) * ∫⁻ x, ENNReal.ofReal (Yf x)
      rw [hYtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne']
      exact le_top
    have hXf_i : IntegrableOn Xf (tsupport ζ) volume := by
      have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦
          hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
      obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
      set Cζ : ℝ := max Mζ 0
      refine (hg_i.const_mul (Cζ ^ 2 * LF)).mono'
        (((hζ.continuous.pow 2).aestronglyMeasurable.mul
          ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable
            (hu.1.u_meas.mono_set hζ_sub))).mul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
            ((hu.1.g_meas i).mono_set hζ_sub).pow 2))
        (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hF'nn _))
            (euclNormSq_nonneg _))]
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            have hz := (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hx).trans
              (le_max_left Mζ 0)
            rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          have hd : deriv F (u x) ≤ LF := (le_abs_self _).trans (hF'bd _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hz2 hd (hF'nn _) (by positivity)) (euclNormSq_nonneg _))
    have hLip_F : ∀ s t : ℝ, |F s - F t| ≤ LF * |s - t| := fun s t ↦ by
      have hlip : LipschitzWith ⟨LF, hLF⟩ F :=
        lipschitzWith_of_nnnorm_deriv_le (hF.differentiable one_ne_zero) fun r ↦ by
          change ‖deriv F r‖ ≤ LF; simpa [Real.norm_eq_abs] using hF'bd r
      have h := hlip.dist_le_mul s t
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h
    have hYf_i : IntegrableOn Yf (tsupport ζ) volume := by
      refine ⟨(continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_partialDeriv hζ i).pow 2).aestronglyMeasurable.mul
        ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * β)).comp_aestronglyMeasurable
          ((continuous_id.max continuous_const).comp_aestronglyMeasurable
            (hu.1.u_meas.mono_set hζ_sub))), ?_⟩
      have hle : ∫⁻ x in tsupport ζ, ‖Yf x‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (Yf x) := by
        calc ∫⁻ x in tsupport ζ, ‖Yf x‖ₑ
            = ∫⁻ x in tsupport ζ, ENNReal.ofReal (Yf x) :=
              lintegral_congr fun x ↦ Real.enorm_eq_ofReal
                (mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _))
          _ ≤ ∫⁻ x, ENNReal.ofReal (Yf x) := setLIntegral_le_lintegral _ _
      exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hYtop)
    have hdot_i : IntegrableOn (fun x ↦ dotProduct (A x *ᵥ g x)
        ((2 * ζ x * F (u x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (u x)) • g x))
        (tsupport ζ) volume := by
      have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) (tsupport ζ) volume :=
        integrable_finsetSum Finset.univ fun i _ ↦
          hu.1.g_loc_l2 i (tsupport ζ) hζ_sub hζ_cs.isCompact
      have hu2 := hu.1.u_loc_l2 (tsupport ζ) hζ_sub hζ_cs.isCompact
      obtain ⟨Mζ, hMζ⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn hζ.continuous.continuousOn
      obtain ⟨Mg, hMg⟩ := hζ_cs.isCompact.exists_bound_of_continuousOn
        (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_partialDeriv hζ i).pow 2).continuousOn
      set Cζ : ℝ := max Mζ 0; set Cg : ℝ := max Mg 0
      refine ((hg_i.const_mul (Lam * (1 + Cζ ^ 2 * LF))).add
        (((integrableOn_const (C := 2 * F 0 ^ 2) hζ_cs.isCompact.measure_lt_top.ne).add
          (hu2.const_mul (2 * LF ^ 2))).const_mul (Lam * Cζ ^ 2 * Cg))).mono'
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((hA_meas i j).aestronglyMeasurable.mono_set hζ_sub).mul
              ((hu.1.g_meas j).mono_set hζ_sub)).mul
            ((((aestronglyMeasurable_const.mul hζ.continuous.aestronglyMeasurable).mul
              (hF.continuous.comp_aestronglyMeasurable (hu.1.u_meas.mono_set hζ_sub))).mul
              (continuous_partialDeriv hζ i).aestronglyMeasurable).add
              (((hζ.continuous.pow 2).aestronglyMeasurable.mul
                ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable
                  (hu.1.u_meas.mono_set hζ_sub))).mul ((hu.1.g_meas i).mono_set hζ_sub))))
        (ae_restrict_of_forall_mem hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
          rw [Real.norm_eq_abs, dotProduct_add, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul]
          have hz : |ζ x| ≤ Cζ :=
            (show |ζ x| ≤ Mζ by simpa [Real.norm_eq_abs] using hMζ x hx).trans (le_max_left _ _)
          have hz2 : ζ x ^ 2 ≤ Cζ ^ 2 := by
            rw [← sq_abs (ζ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          have hgb : euclNormSq (gradVec ζ x) ≤ Cg := by
            have hm := hMg x hx
            simp only [Pi.pow_apply, Real.norm_eq_abs] at hm
            exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
          have hF0 : |F (u x)| ≤ |F 0| + LF * |u x| := by
            have := hLip_F (u x) 0; simp only [sub_zero] at this
            linarith [abs_sub_abs_le_abs_sub (F (u x)) (F 0)]
          have hF2 : F (u x) ^ 2 ≤ 2 * F 0 ^ 2 + 2 * LF ^ 2 * u x ^ 2 := by
            have hsq : F (u x) ^ 2 ≤ (|F 0| + LF * |u x|) ^ 2 := by
              rw [← sq_abs (F (u x))]; exact pow_le_pow_left₀ (abs_nonneg _) hF0 2
            nlinarith [hsq, sq_abs (F 0), sq_abs (u x), sq_nonneg (|F 0| - LF * |u x|)]
          have hd1 := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (gradVec ζ x)
          have hd2 := matrix_dot_abs_le hLam (fun _ _ ↦ hA_bd x (hζ_sub hx) _) x (g x) (g x)
          have ha : |2 * ζ x * F (u x) * dotProduct (A x *ᵥ g x) (gradVec ζ x)| ≤
              Lam * (euclNormSq (g x) + ζ x ^ 2 * F (u x) ^ 2 * euclNormSq (gradVec ζ x)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have hy : 2 * Real.sqrt (euclNormSq (g x)) *
                (|ζ x| * |F (u x)| * Real.sqrt (euclNormSq (gradVec ζ x))) ≤
                euclNormSq (g x) + ζ x ^ 2 * F (u x) ^ 2 * euclNormSq (gradVec ζ x) := by
              have hb2 : (|ζ x| * |F (u x)| * Real.sqrt (euclNormSq (gradVec ζ x))) ^ 2 =
                  ζ x ^ 2 * F (u x) ^ 2 * euclNormSq (gradVec ζ x) := by
                rw [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (euclNormSq_nonneg _)]
              nlinarith [hb2, sq_nonneg (Real.sqrt (euclNormSq (g x)) -
                |ζ x| * |F (u x)| * Real.sqrt (euclNormSq (gradVec ζ x))),
                Real.sq_sqrt (euclNormSq_nonneg (g x))]
            exact ((mul_le_mul_of_nonneg_left hd1 (by positivity)).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_left hy hLam)
          have hb : |ζ x ^ 2 * deriv F (u x) * dotProduct (A x *ᵥ g x) (g x)| ≤
              Lam * Cζ ^ 2 * LF * euclNormSq (g x) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hgg : |dotProduct (A x *ᵥ g x) (g x)| ≤ Lam * euclNormSq (g x) := by
              simpa only [mul_assoc, Real.mul_self_sqrt (euclNormSq_nonneg _)] using hd2
            exact (mul_le_mul (mul_le_mul hz2 (hF'bd (u x)) (abs_nonneg _) (by positivity)) hgg
              (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hzt : ζ x ^ 2 * F (u x) ^ 2 * euclNormSq (gradVec ζ x) ≤
              Cζ ^ 2 * Cg * (2 * F 0 ^ 2 + 2 * LF ^ 2 * u x ^ 2) := by
            have h1 := mul_le_mul hz2 hF2 (sq_nonneg _) (by positivity)
            exact (mul_le_mul h1 hgb (euclNormSq_nonneg _) (by positivity)).trans_eq (by ring)
          have hadd := abs_add_le
            (2 * ζ x * F (u x) * dotProduct (A x *ᵥ g x) (gradVec ζ x))
            (ζ x ^ 2 * deriv F (u x) * dotProduct (A x *ᵥ g x) (g x))
          have hzt' := mul_le_mul_of_nonneg_left hzt hLam
          dsimp only [Pi.add_apply] at *; linarith [hadd, ha, hb, hzt'])
    have hzero_supp : ∀ x ∉ tsupport ζ,
        dotProduct (A x *ᵥ g x)
          ((2 * ζ x * F (u x)) • gradVec ζ x + (ζ x ^ 2 * deriv F (u x)) • g x) = 0 :=
      fun x hx ↦ by
        have h0 : gradVec ζ x = 0 := by
          ext i; unfold gradVec partialDeriv
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
        simp [image_eq_zero_of_notMem_tsupport hx, h0]
    have hmono := setIntegral_mono_on ((hXf_i.const_mul _).sub (hYf_i.const_mul _)) hdot_i
      hζ_cs.isCompact.isClosed.measurableSet hpt
    have hsub_eq := integral_sub (hXf_i.const_mul (lam / 2))
      (hYf_i.const_mul (2 * Lam ^ 2 / lam))
    change (∫ x in tsupport ζ, (lam / 2 * Xf x - 2 * Lam ^ 2 / lam * Yf x)) ≤ _ at hmono
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_supp, htest, hsub_eq,
      integral_const_mul, integral_const_mul] at hmono
    have hcac : ∫ x in tsupport ζ, Xf x ≤ 4 * (Lam / lam) ^ 2 * ∫ x in tsupport ζ, Yf x := by
      have h1 : (lam / 2) * ∫ x in tsupport ζ, Xf x ≤
          (2 * Lam ^ 2 / lam) * ∫ x in tsupport ζ, Yf x := by linarith
      have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
      have hl : (lam / 2)⁻¹ * ((lam / 2) * ∫ x in tsupport ζ, Xf x) =
          ∫ x in tsupport ζ, Xf x := by field_simp [hlam.ne']
      have hr : (lam / 2)⁻¹ * ((2 * Lam ^ 2 / lam) * ∫ x in tsupport ζ, Yf x) =
          4 * (Lam / lam) ^ 2 * ∫ x in tsupport ζ, Yf x := by field_simp [hlam.ne']; ring
      linarith
    have hzero_h : ∀ x ∉ tsupport ζ,
        G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x = 0 := fun x hx ↦ by
      have h0 : gradVec ζ x = 0 := by
        ext i; unfold gradVec partialDeriv
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_fderiv_subset ℝ hm)]; simp
      simp [image_eq_zero_of_notMem_tsupport hx, h0]
    have hgrad_le : ∫⁻ x, ENNReal.ofReal
        (euclNormSq (G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x)) ≤
        ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2) * β) *
          ∫⁻ x, ENNReal.ofReal (Yf x) := by
      have h1 : ∫⁻ x, ENNReal.ofReal
          (euclNormSq (G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x)) =
          ∫⁻ x in tsupport ζ, ENNReal.ofReal
            (euclNormSq (G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x)) :=
        (setLIntegral_eq_of_compl_zero
          hζ_cs.isCompact.isClosed.measurableSet fun x hx ↦ by
            rw [show G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x = 0 from
              hzero_h x hx]; simp [euclNormSq]).symm
      rw [h1]
      calc ∫⁻ x in tsupport ζ, ENNReal.ofReal
              (euclNormSq (G (u x) • gradVec ζ x + (ζ x * deriv G (u x)) • g x))
          ≤ ∫⁻ x in tsupport ζ, ENNReal.ofReal (2 * Yf x + 2 * β * Xf x) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
              have ha := euclNormSq_add_le (G (u x) • gradVec ζ x)
                ((ζ x * deriv G (u x)) • g x)
              rw [euclNormSq_smul, euclNormSq_smul] at ha
              have hG2 : G (u x) ^ 2 ≤ (max (u x) 0) ^ (2 * β) := by
                calc G (u x) ^ 2 ≤ ((max (u x) 0) ^ β) ^ 2 :=
                      pow_le_pow_left₀ (hGbd _).1 (hGbd _).2 2
                  _ = (max (u x) 0) ^ (2 * β) := by
                      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_max_right _ _)]
                      congr 1; push_cast; ring
              have hgb := mul_le_mul_of_nonneg_right (hG'F' (u x)) (euclNormSq_nonneg (g x))
              have hz : (ζ x * deriv G (u x)) ^ 2 * euclNormSq (g x) ≤ β * Xf x :=
                calc (ζ x * deriv G (u x)) ^ 2 * euclNormSq (g x)
                    = ζ x ^ 2 * (deriv G (u x) ^ 2 * euclNormSq (g x)) := by
                      rw [mul_pow]; ring
                  _ ≤ ζ x ^ 2 * (β * deriv F (u x) * euclNormSq (g x)) :=
                      mul_le_mul_of_nonneg_left hgb (sq_nonneg _)
                  _ = β * Xf x := by dsimp [Xf]; ring
              have hgy : G (u x) ^ 2 * euclNormSq (gradVec ζ x) ≤ Yf x :=
                (mul_le_mul_of_nonneg_right hG2 (euclNormSq_nonneg _)).trans_eq (mul_comm _ _)
              linarith)
        _ = ENNReal.ofReal (2 * (∫ x in tsupport ζ, Yf x) +
              2 * β * (∫ x in tsupport ζ, Xf x)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              (f := fun x ↦ 2 * Yf x + 2 * β * Xf x)
              ((hYf_i.const_mul 2).add (hXf_i.const_mul (2 * β))) (Eventually.of_forall fun x ↦
                add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (euclNormSq_nonneg _)
                  (Real.rpow_nonneg (le_max_right _ _) _)))
                  (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (sq_nonneg _) (hF'nn _))
                    (euclNormSq_nonneg _)))),
              integral_add (hYf_i.const_mul 2) (hXf_i.const_mul (2 * β)),
              integral_const_mul, integral_const_mul]
        _ ≤ ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2) * β *
              (∫ x in tsupport ζ, Yf x)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hYnn : 0 ≤ ∫ x in tsupport ζ, Yf x :=
              integral_nonneg fun x ↦ mul_nonneg (euclNormSq_nonneg _)
                (Real.rpow_nonneg (le_max_right _ _) _)
            have := mul_le_mul_of_nonneg_left hcac (by linarith : 0 ≤ 2 * β)
            nlinarith
        _ = ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2) * β) *
              ∫⁻ x in tsupport ζ, ENNReal.ofReal (Yf x) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun x ↦
                mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _))]
        _ ≤ ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2) * β) *
              ∫⁻ x, ENNReal.ofReal (Yf x) :=
              mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    exact hgns.trans ((mul_le_mul_right hgrad_le _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; dsimp [cS]; ring))
  -- Split `β = 1` (via `posPartSmooth ε`) vs `β > 1` (via `posPowCap M`).
  rcases eq_or_lt_of_le hβ with rfl | hβgt
  · have hstep_k : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal (|ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹ (u x)| ^ pstar) ≤
          (ENNReal.ofReal (cS * 1) *
            ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * 1))) ^
            (pstar / 2) := fun k ↦ by
      set ε : ℝ := ((k : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      have h := hgen (posPartSmooth ε) (posPartSmooth ε) 1 1
        (contDiff_posPartSmooth hε) (contDiff_posPartSmooth hε) zero_le_one zero_le_one
        (fun t ↦ by
          rw [(hasDerivAt_posPartSmooth hε t).deriv,
            abs_of_nonneg (posPartSmoothDeriv_bounds hε t).1]
          exact (posPartSmoothDeriv_bounds hε t).2)
        (fun t ↦ by
          rw [(hasDerivAt_posPartSmooth hε t).deriv,
            abs_of_nonneg (posPartSmoothDeriv_bounds hε t).1]
          exact (posPartSmoothDeriv_bounds hε t).2)
        (fun t ↦ by
          rw [(hasDerivAt_posPartSmooth hε t).deriv]; exact (posPartSmoothDeriv_bounds hε t).1)
        (fun t ↦ by
          rw [(hasDerivAt_posPartSmooth hε t).deriv, show (2 : ℝ) * 1 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
          unfold posPartSmooth posPartSmoothDeriv; split_ifs with h0 h1
          · simp
          · push Not at h0; rw [max_eq_left h0.le]
            have heq' : (t ^ 2 / (2 * ε)) ^ 2 = (t / (4 * ε)) * (t ^ 2 * (t / ε)) := by
              field_simp [hε.ne']; ring
            rw [heq']; exact mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).mpr (by linarith))
          · push Not at h0 h1; rw [max_eq_left h0.le, mul_one]; nlinarith)
        (fun t ↦ by
          rw [(hasDerivAt_posPartSmooth hε t).deriv, one_mul]
          have hb := posPartSmoothDeriv_bounds hε t; nlinarith)
        (fun t ↦ ⟨posPartSmooth_nonneg hε t, by simpa using posPartSmooth_le_max hε t⟩)
      have hp := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ pstar / 2)
      rw [← ENNReal.rpow_mul, show (2 / pstar) * (pstar / 2) = 1 by field_simp [hpstar_pos.ne'],
        ENNReal.rpow_one] at hp
      simpa [mul_one] using hp
    have hfatou : ∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (1 * pstar)) ≤
        liminf (fun k : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (|ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹ (u x)| ^ pstar)) atTop := by
      have hae : ∀ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (1 * pstar)) =
          liminf (fun k : ℕ ↦
            ENNReal.ofReal (|ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹ (u x)| ^ pstar)) atTop :=
        fun x ↦ by
          have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have ht : Tendsto (fun k : ℕ ↦ posPartSmooth ((k : ℝ) + 1)⁻¹ (u x)) atTop
              (𝓝 (max (u x) 0)) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le
              (by simpa using (tendsto_const_nhds (x := max (u x) 0)).sub (h0.div_const 2))
              tendsto_const_nhds
              (fun k ↦ max_sub_le_posPartSmooth (by positivity) (u x))
              (fun k ↦ posPartSmooth_le_max (by positivity) (u x))
          have hlim : Tendsto (fun k : ℕ ↦
              ENNReal.ofReal (|ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹ (u x)| ^ pstar)) atTop
              (𝓝 (ENNReal.ofReal (|ζ x * max (u x) 0| ^ pstar))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              ((Real.continuous_rpow_const hpstar_pos.le).continuousAt.tendsto.comp
                (continuous_abs.continuousAt.tendsto.comp (ht.const_mul (ζ x))))
          have heq : |ζ x| ^ pstar * (max (u x) 0) ^ (1 * pstar) =
              |ζ x * max (u x) 0| ^ pstar := by
            rw [one_mul, abs_mul, abs_of_nonneg (le_max_right (u x) 0),
              Real.mul_rpow (abs_nonneg _) (le_max_right (u x) 0)]
          rw [heq]; exact hlim.liminf_eq.symm
      have hu_ind : AEMeasurable ((tsupport ζ).indicator u) volume :=
        (aemeasurable_indicator_iff hζ_cs.isCompact.isClosed.measurableSet).mpr
          (hu.1.u_meas.mono_set hζ_sub).aemeasurable
      have hrew_k : ∀ (k : ℕ) (x : Fin (n + 3) → ℝ),
          ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹ (u x) =
            ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹ ((tsupport ζ).indicator u x) := fun k x ↦ by
        by_cases hx : x ∈ tsupport ζ
        · simp [hx]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      calc ∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (1 * pstar))
          = ∫⁻ x, liminf (fun k : ℕ ↦
              ENNReal.ofReal (|ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹
                ((tsupport ζ).indicator u x)| ^ pstar)) atTop :=
            lintegral_congr fun x ↦ by simpa only [hrew_k] using hae x
        _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal
              (|ζ x * posPartSmooth ((k : ℝ) + 1)⁻¹
                ((tsupport ζ).indicator u x)| ^ pstar)) atTop :=
            lintegral_liminf_le' fun k ↦
              (ENNReal.measurable_ofReal.comp_aemeasurable
                ((continuous_abs.measurable.comp_aemeasurable
                  (hζ.continuous.measurable.aemeasurable.mul
                    ((contDiff_posPartSmooth
                      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)).continuous.measurable
                        |>.comp_aemeasurable hu_ind))).pow_const pstar))
        _ = _ := by congr 1; ext k; exact lintegral_congr fun x ↦ by rw [← hrew_k]
    have hfin := hfatou.trans ((liminf_le_liminf (Eventually.of_forall hstep_k)).trans_eq
      (liminf_const _))
    have := ENNReal.rpow_le_rpow hfin (by positivity : 0 ≤ 2 / pstar)
    rw [← ENNReal.rpow_mul, show (pstar / 2) * (2 / pstar) = 1 by field_simp [hpstar_pos.ne'],
      ENNReal.rpow_one] at this
    simpa [mul_one] using this
  · -- Case `β > 1`: `posPowCap M (2β - 2)` and `posPowCap M (β - 1)` with `M = k + 1 → ∞`!
    have hγ1 : 0 < 2 * β - 2 := by linarith
    have hγ2 : 0 < β - 1 := by linarith
    have hstep_k : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal (|ζ x * posPowCap ((k : ℝ) + 1) (β - 1) (u x)| ^ pstar) ≤
          (ENNReal.ofReal (cS * β) *
            ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * β))) ^
            (pstar / 2) := fun k ↦ by
      set M : ℝ := (k : ℝ) + 1
      have hM : 0 < M := by positivity
      have h := hgen (posPowCap M (2 * β - 2)) (posPowCap M (β - 1))
        ((2 * β - 1) * (M + 1) ^ (2 * β - 2)) (β * (M + 1) ^ (β - 1))
        (contDiff_posPowCap hM hγ1) (contDiff_posPowCap hM hγ2)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
        (fun t ↦ by
          rw [(hasDerivAt_posPowCap hM hγ1 t).deriv,
            abs_of_nonneg (posPowCapDeriv_bounds hM hγ1 t).1]
          simpa [show 2 * β - 2 + 1 = 2 * β - 1 by ring] using
            (posPowCapDeriv_bounds hM hγ1 t).2)
        (fun t ↦ by
          rw [(hasDerivAt_posPowCap hM hγ2 t).deriv,
            abs_of_nonneg (posPowCapDeriv_bounds hM hγ2 t).1]
          simpa [show β - 1 + 1 = β by ring] using (posPowCapDeriv_bounds hM hγ2 t).2)
        (fun t ↦ by
          rw [(hasDerivAt_posPowCap hM hγ1 t).deriv]; exact (posPowCapDeriv_bounds hM hγ1 t).1)
        (fun t ↦ by
          rw [(hasDerivAt_posPowCap hM hγ1 t).deriv]
          unfold posPowCap posPowCapDeriv; split_ifs with h0
          · simp
          · push Not at h0
            set p : ℝ := capSmooth M t
            have hp : 0 < p := capSmooth_pos hM h0
            have hFd_ge : p ^ (2 * β - 2) ≤ p ^ (2 * β - 2) +
                (2 * β - 2) * t * p ^ (2 * β - 2 - 1) * capSmoothDeriv M t := by
              have hnn : 0 ≤ (2 * β - 2) * t * p ^ (2 * β - 2 - 1) * capSmoothDeriv M t :=
                mul_nonneg (mul_nonneg (mul_nonneg hγ1.le h0.le) (Real.rpow_nonneg hp.le _))
                  (capSmoothDeriv_bounds M t).1.le
              linarith
            have hsq : (t * p ^ (2 * β - 2)) ^ 2 = (t * p ^ (β - 1)) ^ 2 * p ^ (2 * β - 2) := by
              rw [mul_pow, mul_pow, mul_assoc,
                ← Real.rpow_natCast (p ^ (β - 1)) 2, ← Real.rpow_mul hp.le,
                ← Real.rpow_add hp, ← Real.rpow_natCast (p ^ (2 * β - 2)) 2,
                ← Real.rpow_mul hp.le]
              congr 2; push_cast; ring
            have hG2 : (t * p ^ (β - 1)) ^ 2 ≤ (max t 0) ^ (2 * β) := by
              rw [max_eq_left h0.le]
              calc (t * p ^ (β - 1)) ^ 2 ≤ (t * t ^ (β - 1)) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hp.le (capSmooth_le_self M t) hγ2.le) h0.le) 2
                _ = (t ^ β) ^ 2 := by
                    congr 1
                    calc t * t ^ (β - 1) = t ^ (1 : ℝ) * t ^ (β - 1) := by rw [Real.rpow_one]
                      _ = t ^ (1 + (β - 1)) := (Real.rpow_add h0 _ _).symm
                      _ = t ^ β := by ring_nf
                _ = t ^ (2 * β) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
            rw [hsq]
            exact mul_le_mul hG2 hFd_ge (Real.rpow_nonneg hp.le _)
              (Real.rpow_nonneg (le_max_right _ _) _))
        (fun t ↦ by
          rw [(hasDerivAt_posPowCap hM hγ2 t).deriv, (hasDerivAt_posPowCap hM hγ1 t).deriv]
          unfold posPowCapDeriv; split_ifs with h0
          · simp
          · push Not at h0
            set p : ℝ := capSmooth M t
            have hp : 0 < p := capSmooth_pos hM h0
            set s : ℝ := t * capSmoothDeriv M t / p
            have hs0 : 0 ≤ s := div_nonneg (mul_nonneg h0.le (capSmoothDeriv_bounds M t).1.le) hp.le
            have hs1 : s ≤ 1 := (div_le_one hp).mpr (mul_capSmoothDeriv_le hM.le)
            have hG_eq : p ^ (β - 1) + (β - 1) * t * p ^ (β - 1 - 1) * capSmoothDeriv M t =
                p ^ (β - 1) * (1 + (β - 1) * s) := by
              have : t * capSmoothDeriv M t * p ^ (β - 1 - 1) = s * p ^ (β - 1) := by
                dsimp [s]; rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
                calc t * capSmoothDeriv M t * p ^ (β - 1 - 1) * p
                    = t * capSmoothDeriv M t * (p ^ (β - 1 - 1) * p ^ (1 : ℝ)) := by
                      rw [Real.rpow_one]; ring
                  _ = t * capSmoothDeriv M t * p ^ (β - 1) := by
                      rw [← Real.rpow_add hp]; ring_nf
              calc p ^ (β - 1) + (β - 1) * t * p ^ (β - 1 - 1) * capSmoothDeriv M t
                  = p ^ (β - 1) + (β - 1) * (t * capSmoothDeriv M t * p ^ (β - 1 - 1)) := by
                    ring
                _ = p ^ (β - 1) + (β - 1) * (s * p ^ (β - 1)) := by rw [this]
                _ = p ^ (β - 1) * (1 + (β - 1) * s) := by ring
            have hF_eq : p ^ (2 * β - 2) + (2 * β - 2) * t * p ^ (2 * β - 2 - 1) *
                capSmoothDeriv M t = p ^ (2 * β - 2) * (1 + (2 * β - 2) * s) := by
              have : t * capSmoothDeriv M t * p ^ (2 * β - 2 - 1) = s * p ^ (2 * β - 2) := by
                dsimp [s]; rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
                calc t * capSmoothDeriv M t * p ^ (2 * β - 2 - 1) * p
                    = t * capSmoothDeriv M t * (p ^ (2 * β - 2 - 1) * p ^ (1 : ℝ)) := by
                      rw [Real.rpow_one]; ring
                  _ = t * capSmoothDeriv M t * p ^ (2 * β - 2) := by
                      rw [← Real.rpow_add hp]; ring_nf
              calc p ^ (2 * β - 2) +
                    (2 * β - 2) * t * p ^ (2 * β - 2 - 1) * capSmoothDeriv M t
                  = p ^ (2 * β - 2) + (2 * β - 2) *
                      (t * capSmoothDeriv M t * p ^ (2 * β - 2 - 1)) := by ring
                _ = p ^ (2 * β - 2) + (2 * β - 2) * (s * p ^ (2 * β - 2)) := by rw [this]
                _ = p ^ (2 * β - 2) * (1 + (2 * β - 2) * s) := by ring
            rw [hG_eq, hF_eq, mul_pow,
              ← Real.rpow_natCast (p ^ (β - 1)) 2, ← Real.rpow_mul hp.le,
              show (β - 1) * ((2 : ℕ) : ℝ) = 2 * β - 2 by push_cast; ring]
            have hrat : (1 + (β - 1) * s) ^ 2 ≤ β * (1 + (2 * β - 2) * s) := by
              nlinarith [mul_le_mul_of_nonneg_left hs1 hs0,
                mul_nonneg (sub_nonneg.mpr hβ) hs0, sq_nonneg (β - 1)]
            calc p ^ (2 * β - 2) * (1 + (β - 1) * s) ^ 2
                ≤ p ^ (2 * β - 2) * (β * (1 + (2 * β - 2) * s)) :=
                  mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg hp.le _)
              _ = β * (p ^ (2 * β - 2) * (1 + (2 * β - 2) * s)) := by ring)
        (fun t ↦ ⟨posPowCap_nonneg hM t, by
          simpa [show β - 1 + 1 = β by ring] using posPowCap_le_rpow hM hγ2 t⟩)
      have hp := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ pstar / 2)
      rwa [← ENNReal.rpow_mul, show (2 / pstar) * (pstar / 2) = 1 by field_simp [hpstar_pos.ne'],
        ENNReal.rpow_one] at hp
    have hfatou : ∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (β * pstar)) ≤
        liminf (fun k : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (|ζ x * posPowCap ((k : ℝ) + 1) (β - 1) (u x)| ^ pstar)) atTop := by
      have hae : ∀ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (β * pstar)) =
          liminf (fun k : ℕ ↦
            ENNReal.ofReal (|ζ x * posPowCap ((k : ℝ) + 1) (β - 1) (u x)| ^ pstar)) atTop :=
        fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge (u x)
          have hev : (fun k : ℕ ↦
              ENNReal.ofReal (|ζ x * posPowCap ((k : ℝ) + 1) (β - 1) (u x)| ^ pstar)) =ᶠ[atTop]
              fun _ ↦ ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (β * pstar)) := by
            filter_upwards [eventually_ge_atTop N] with k hk
            have hle : u x ≤ (k : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N ≤ k + 1))
            rw [posPowCap_eq_rpow_of_le hle hγ2, show β - 1 + 1 = β by ring,
              abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
              Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (le_max_right _ _) _),
              ← Real.rpow_mul (le_max_right _ _)]
          exact (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' hev.symm)).symm
      have hu_ind : AEMeasurable ((tsupport ζ).indicator u) volume :=
        (aemeasurable_indicator_iff hζ_cs.isCompact.isClosed.measurableSet).mpr
          (hu.1.u_meas.mono_set hζ_sub).aemeasurable
      have hrew_k : ∀ (k : ℕ) (x : Fin (n + 3) → ℝ),
          ζ x * posPowCap ((k : ℝ) + 1) (β - 1) (u x) =
            ζ x * posPowCap ((k : ℝ) + 1) (β - 1) ((tsupport ζ).indicator u x) := fun k x ↦ by
        by_cases hx : x ∈ tsupport ζ
        · simp [hx]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      calc ∫⁻ x, ENNReal.ofReal (|ζ x| ^ pstar * (max (u x) 0) ^ (β * pstar))
          = ∫⁻ x, liminf (fun k : ℕ ↦
              ENNReal.ofReal (|ζ x * posPowCap ((k : ℝ) + 1) (β - 1)
                ((tsupport ζ).indicator u x)| ^ pstar)) atTop :=
            lintegral_congr fun x ↦ by simpa only [hrew_k] using hae x
        _ ≤ liminf (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal
              (|ζ x * posPowCap ((k : ℝ) + 1) (β - 1)
                ((tsupport ζ).indicator u x)| ^ pstar)) atTop :=
            lintegral_liminf_le' fun k ↦
              (ENNReal.measurable_ofReal.comp_aemeasurable
                ((continuous_abs.measurable.comp_aemeasurable
                  (hζ.continuous.measurable.aemeasurable.mul
                    ((contDiff_posPowCap
                      (by positivity : (0 : ℝ) < (k : ℝ) + 1) hγ2).continuous.measurable
                        |>.comp_aemeasurable hu_ind))).pow_const pstar))
        _ = _ := by congr 1; ext k; exact lintegral_congr fun x ↦ by rw [← hrew_k]
    have hfin := hfatou.trans ((liminf_le_liminf (Eventually.of_forall hstep_k)).trans_eq
      (liminf_const _))
    have := ENNReal.rpow_le_rpow hfin (by positivity : 0 ≤ 2 / pstar)
    rwa [← ENNReal.rpow_mul, show (pstar / 2) * (2 / pstar) = 1 by field_simp [hpstar_pos.ne'],
      ENNReal.rpow_one] at this

end WeakCaccioppoli

/-! ## Section 5: Weak Moser Iteration, Local Boundedness, BMO & Unit-Scale Harnack (`d ≥ 3`) -/

section WeakMoserIteration

/-- **Weak Moser `L² → L^∞` local boundedness estimate (Gilbarg–Trudinger Theorem 8.17)**
for ANY weak solution `u ∈ W^{1,2}_loc(euclBall x₀ R)` (`d = n + 3 ≥ 3`) — ZERO sign assumption,
ZERO a priori boundedness assumption, purely local `A`! -/
theorem moser_sup_l2_w12_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam r R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hr : 0 < r) (hrR : r < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ R) A u g) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let χ : ℝ := d / (d - 2)
    let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    let C₂ : ℝ := cS ^ (d / 4) * (4 * χ) ^ (d * (d - 2) / 8)
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ r)),
      ENNReal.ofReal (max (u x) 0) ≤
        ENNReal.ofReal (C₂ * (R - r) ^ (-d / 2)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal ((max (u y) 0) ^ 2)) ^ (1 / 2 : ℝ) := by
  intro d χ cS C₂
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_ge3 : 3 ≤ d := by linarith
  have hdm2 : 0 < d - 2 := by linarith
  have hχ_gt1 : 1 < χ := (one_lt_div hdm2).mpr (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hgap_pos : 0 < R - r := sub_pos.mpr hrR
  have hcS_pos : 0 < cS := by
    have hdm1 : 0 < d - 1 := by linarith
    have hd_pos : 0 < d := by linarith
    dsimp [cS]; positivity
  let rad : ℕ → ℝ := fun k ↦ r + (R - r) / (2 : ℝ) ^ k
  let B : ℕ → Set (Fin (n + 3) → ℝ) := fun k ↦ euclBall x₀ (rad k)
  let up : (Fin (n + 3) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (u x) 0)
  have hsub_B : ∀ k, B k ⊆ euclBall x₀ R := fun k ↦
    euclBall_mono (by dsimp [rad]; positivity) (by
      dsimp [rad]; have : (R - r) / (2 : ℝ) ^ k ≤ R - r :=
        div_le_self hgap_pos.le (one_le_pow₀ (by norm_num))
      linarith)
  have hr_sub : euclBall x₀ r ⊆ ⋂ k, B k := fun x hx ↦ Set.mem_iInter.mpr fun k ↦
    euclBall_mono hr.le (by dsimp [rad]; linarith [show 0 < (R - r) / (2 : ℝ) ^ k by positivity]) hx
  have hstep : ∀ k : ℕ,
      (∫⁻ x in B (k + 1), up x ^ (2 * χ ^ (k + 1))) ^ (2 * χ ^ (k + 1))⁻¹ ≤
        ENNReal.ofReal (((cS / (R - r) ^ 2) * (4 * χ) ^ k) ^ (2 * χ ^ k)⁻¹) *
          (∫⁻ x in B k, up x ^ (2 * χ ^ k)) ^ (2 * χ ^ k)⁻¹ := by
    intro k
    set β : ℝ := χ ^ k
    have hβ_ge1 : 1 ≤ β := one_le_pow₀ hχ_gt1.le
    have hβ_pos : 0 < β := by linarith
    have hpstar : 2 * d / (d - 2) = 2 * χ := by dsimp [χ]; ring
    set r₁ : ℝ := rad (k + 1)
    set r₂ : ℝ := (rad k + rad (k + 1)) / 2
    have hr1_pos : 0 < r₁ := by dsimp [r₁, rad]; positivity
    have hdiff : r₂ - r₁ = (R - r) / (2 : ℝ) ^ (k + 2) := by
      dsimp [r₁, r₂, rad]; field_simp; ring
    have hdiff_pos : 0 < r₂ - r₁ := by rw [hdiff]; positivity
    have hr12 : r₁ < r₂ := by linarith
    have hr2_lt : r₂ < rad k := by
      dsimp [r₂, rad]
      have : (R - r) / (2 : ℝ) ^ (k + 1) < (R - r) / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_left hgap_pos (by positivity)
          (pow_lt_pow_right₀ (by norm_num) (by omega))
      linarith
    let ζ := ballCutoff x₀ r₁ r₂
    have hζ_sub : tsupport ζ ⊆ euclBall x₀ R :=
      (tsupport_ballCutoff_subset_euclBall hr1_pos.le hr12 hr2_lt).trans (hsub_B k)
    have hms := moser_pos_step_w12 (isOpen_euclBall x₀ R) hlam hLam.le hβ_ge1
      hA_meas hA_ell hA_bd hu (ballCutoff_contDiff x₀ r₁ r₂)
      (ballCutoff_hasCompactSupport hr1_pos.le hr12) hζ_sub
    have hms_rew : (∫⁻ x in B (k + 1), up x ^ (2 * χ ^ (k + 1))) ^ (χ⁻¹) ≤
        ENNReal.ofReal ((cS / (R - r) ^ 2) * (4 * χ) ^ k) *
          ∫⁻ x in B k, up x ^ (2 * χ ^ k) := by
      have hLHS : ∫⁻ x in B (k + 1), up x ^ (2 * χ ^ (k + 1)) ≤
          ∫⁻ x, ENNReal.ofReal (|ζ x| ^ (2 * d / (d - 2)) *
            (max (u x) 0) ^ (β * (2 * d / (d - 2)))) := by
        calc ∫⁻ x in B (k + 1), up x ^ (2 * χ ^ (k + 1))
            = ∫⁻ x in B (k + 1), ENNReal.ofReal (|ζ x| ^ (2 * d / (d - 2)) *
                (max (u x) 0) ^ (β * (2 * d / (d - 2)))) :=
              setLIntegral_congr_fun (isOpen_euclBall x₀ _).measurableSet fun x hx ↦ by
                have hζ1 : ζ x = 1 := ballCutoff_eq_one hr1_pos.le hr12 hx
                rw [hζ1, abs_one, Real.one_rpow, one_mul, hpstar,
                  show β * (2 * χ) = 2 * χ ^ (k + 1) by dsimp [β]; rw [pow_succ]; ring]
                dsimp [up]
                exact ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by positivity)
          _ ≤ _ := setLIntegral_le_lintegral _ _
      have hRHS : ENNReal.ofReal ((((d - 1) / (d - 2)) ^ 2 / d) *
            (2 * (1 + 4 * (Lam / lam) ^ 2)) * β) *
            ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * β)) ≤
          ENNReal.ofReal ((cS / (R - r) ^ 2) * (4 * χ) ^ k) *
            ∫⁻ x in B k, up x ^ (2 * χ ^ k) := by
        have hgrad_bd : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) *
              (max (u x) 0) ^ (2 * β)) ≤
            ENNReal.ofReal ((144 * (4 : ℝ) ^ k / (R - r) ^ 2)) *
              ∫⁻ x in B k, up x ^ (2 * χ ^ k) := by
          have hsupp : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) *
                (max (u x) 0) ^ (2 * β)) =
              ∫⁻ x in B k, ENNReal.ofReal (euclNormSq (gradVec ζ x) *
                (max (u x) 0) ^ (2 * β)) :=
            (setLIntegral_eq_of_compl_zero
              (isOpen_euclBall x₀ _).measurableSet fun x hx ↦ by
                have hnot : x ∉ euclBall x₀ r₂ := fun hm ↦
                  hx (euclBall_mono (by linarith) hr2_lt.le hm)
                rw [ballCutoff_grad_eq_zero hr1_pos.le hr12 hnot]; simp).symm
          rw [hsupp]
          calc ∫⁻ x in B k, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (max (u x) 0) ^ (2 * β))
              ≤ ∫⁻ x in B k, ENNReal.ofReal (144 * (4 : ℝ) ^ k / (R - r) ^ 2) *
                  up x ^ (2 * χ ^ k) := lintegral_mono fun x ↦ by
                dsimp [up, β]
                rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
                  (Real.rpow_nonneg (le_max_right _ _) _))
                have hg := ballCutoff_grad_sq_le (x₀ := x₀) hr1_pos.le hr12 x
                rw [hdiff] at hg
                refine hg.trans_eq ?_
                have : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
                rw [this]; field_simp [hgap_pos.ne']
                rw [show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
            _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        exact (mul_le_mul_right hgrad_bd _).trans_eq (by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [cS, β]; rw [mul_pow]; ring)
      have hexp : 2 / (2 * d / (d - 2)) = χ⁻¹ := by dsimp [χ]; field_simp [hdm2.ne']
      dsimp only at hms
      rw [hexp] at hms
      exact (ENNReal.rpow_le_rpow hLHS (by positivity)).trans (hms.trans hRHS)
    have hp := ENNReal.rpow_le_rpow hms_rew (by positivity : 0 ≤ (2 * χ ^ k)⁻¹)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hp
    have hmul_exp : χ⁻¹ * (2 * χ ^ k)⁻¹ = (2 * χ ^ (k + 1))⁻¹ := by
      rw [pow_succ]; field_simp [hχ_pos.ne']
    rw [hmul_exp, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hp
    exact hp
  have hu_ae_m : AEMeasurable up (volume.restrict (⋂ k, B k)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_id.max continuous_const).measurable.comp_aemeasurable
        (hu.1.u_meas.mono_set ((Set.iInter_subset B 0).trans (hsub_B 0))).aemeasurable)
  have hu0_m : AEMeasurable up (volume.restrict (B 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_id.max continuous_const).measurable.comp_aemeasurable
        (hu.1.u_meas.mono_set (hsub_B 0)).aemeasurable)
  have hmoser := moser_iteration_essSup (μ := volume) (Ω := B) (u := up) hu_ae_m hu0_m
    (p₀ := 2) (χ := χ) (C₀ := cS / (R - r) ^ 2) (B := 4 * χ)
    (by norm_num) hχ_gt1 (by positivity) (by linarith) hstep
  have hB0 : B 0 = euclBall x₀ R := by dsimp [B, rad]; simp
  have hK_eq : (cS / (R - r) ^ 2) ^ (χ / (2 * (χ - 1))) *
      (4 * χ) ^ (χ / (2 * (χ - 1) ^ 2)) = C₂ * (R - r) ^ (-d / 2) := by
    have he1 : χ / (2 * (χ - 1)) = d / 4 := by
      dsimp [χ]; field_simp [hdm2.ne']; ring
    have he2 : χ / (2 * (χ - 1) ^ 2) = d * (d - 2) / 8 := by
      dsimp [χ]; field_simp [hdm2.ne']; ring
    rw [he1, he2, Real.div_rpow hcS_pos.le (sq_nonneg _),
      div_eq_mul_inv, ← Real.rpow_natCast (R - r) 2, ← Real.rpow_mul hgap_pos.le,
      ← Real.rpow_neg hgap_pos.le, show -(((2 : ℕ) : ℝ) * (d / 4)) = -d / 2 by push_cast; ring]
    dsimp [C₂]; ring
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hr_sub hmoser] with x hx
  rw [hB0, hK_eq] at hx
  refine hx.trans_eq ?_
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  congr 2; refine lintegral_congr fun y ↦ ?_
  dsimp [up]
  rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by norm_num), Real.rpow_two]

/-- **De Giorgi–Nash–Moser local boundedness (Gilbarg–Trudinger Theorem 8.17)** for ANY weak
solution `u ∈ W^{1,2}_loc(euclBall x₀ R)` (`d = n + 3 ≥ 3`): `u ∈ L^∞_loc(euclBall x₀ R)`! -/
theorem weak_sol_locally_bounded_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam r R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hr : 0 < r) (hrR : r < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ R) A u g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume.restrict (euclBall x₀ r)), |u x| ≤ M := by
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have h1 := moser_sup_l2_w12_d3 x₀ hlam hLam hr hrs
    hA_meas (fun x hx ξ ↦ hA_ell x (euclBall_mono hs_pos.le hsR.le hx) ξ)
    (fun x hx ξ ↦ hA_bd x (euclBall_mono hs_pos.le hsR.le hx) ξ)
    (hu.mono (euclBall_mono hs_pos.le hsR.le))
  have h2 := moser_sup_l2_w12_d3 x₀ hlam hLam hr hrs
    hA_meas (fun x hx ξ ↦ hA_ell x (euclBall_mono hs_pos.le hsR.le hx) ξ)
    (fun x hx ξ ↦ hA_bd x (euclBall_mono hs_pos.le hsR.le hx) ξ)
    (hu.neg.mono (euclBall_mono hs_pos.le hsR.le))
  have hfin_u : ∀ (v : (Fin (n + 3) → ℝ) → ℝ) (gv : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)),
      IsWeakEllipticSol (euclBall x₀ R) A v gv →
      (∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max (v y) 0) ^ 2)) ^ (1 / 2 : ℝ) < ⊤ := by
    intro v gv hv
    have hcl_sub' : closure (euclBall x₀ s) ⊆ euclBall x₀ R :=
      (closure_minimal (fun y hy ↦ le_of_lt hy)
        (isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).sub continuous_const).pow 2) continuous_const)).trans fun y hy ↦
        lt_of_le_of_lt hy (pow_lt_pow_left₀ hsR hs_pos.le two_ne_zero)
    have hcl_comp : IsCompact (closure (euclBall x₀ s)) :=
      (isCompact_closedBall x₀ s).of_isClosed_subset isClosed_closure
        (closure_minimal (euclBall_subset_closedBall x₀ hs_pos.le) Metric.isClosed_closedBall)
    have hint := (hv.1.u_loc_l2 (closure (euclBall x₀ s)) hcl_sub' hcl_comp).mono_set subset_closure
    have hlt : ∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max (v y) 0) ^ 2) < ⊤ := by
      calc ∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max (v y) 0) ^ 2)
          ≤ ∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((v y) ^ 2) :=
            lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (by
              by_cases h : 0 ≤ v y
              · rw [max_eq_left h]
              · push Not at h; simp [max_eq_right h.le, sq_nonneg])
        _ = ENNReal.ofReal (∫ y in euclBall x₀ s, (v y) ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦
              sq_nonneg _)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  set M1 : ℝ := (ENNReal.ofReal ((
      ((((n + 3 : ℕ) : ℝ) - 1) / (((n + 3 : ℕ) : ℝ) - 2)) ^ 2 / ((n + 3 : ℕ) : ℝ) *
      (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144) ^ (((n + 3 : ℕ) : ℝ) / 4) *
      (4 * (((n + 3 : ℕ) : ℝ) / (((n + 3 : ℕ) : ℝ) - 2))) ^
        (((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 2) / 8) *
      (s - r) ^ (-(((n + 3 : ℕ) : ℝ)) / 2)) *
      (∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max (u y) 0) ^ 2)) ^ (1 / 2 : ℝ)).toReal
  set M2 : ℝ := (ENNReal.ofReal ((
      ((((n + 3 : ℕ) : ℝ) - 1) / (((n + 3 : ℕ) : ℝ) - 2)) ^ 2 / ((n + 3 : ℕ) : ℝ) *
      (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144) ^ (((n + 3 : ℕ) : ℝ) / 4) *
      (4 * (((n + 3 : ℕ) : ℝ) / (((n + 3 : ℕ) : ℝ) - 2))) ^
        (((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 2) / 8) *
      (s - r) ^ (-(((n + 3 : ℕ) : ℝ)) / 2)) *
      (∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max ((-u) y) 0) ^ 2)) ^ (1 / 2 : ℝ)).toReal
  refine ⟨max M1 M2, le_max_of_le_left ENNReal.toReal_nonneg, ?_⟩
  have h1_nt : ENNReal.ofReal ((
      ((((n + 3 : ℕ) : ℝ) - 1) / (((n + 3 : ℕ) : ℝ) - 2)) ^ 2 / ((n + 3 : ℕ) : ℝ) *
      (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144) ^ (((n + 3 : ℕ) : ℝ) / 4) *
      (4 * (((n + 3 : ℕ) : ℝ) / (((n + 3 : ℕ) : ℝ) - 2))) ^
        (((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 2) / 8) *
      (s - r) ^ (-(((n + 3 : ℕ) : ℝ)) / 2)) *
      (∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max (u y) 0) ^ 2)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_u u g hu).ne
  have h2_nt : ENNReal.ofReal ((
      ((((n + 3 : ℕ) : ℝ) - 1) / (((n + 3 : ℕ) : ℝ) - 2)) ^ 2 / ((n + 3 : ℕ) : ℝ) *
      (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144) ^ (((n + 3 : ℕ) : ℝ) / 4) *
      (4 * (((n + 3 : ℕ) : ℝ) / (((n + 3 : ℕ) : ℝ) - 2))) ^
        (((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 2) / 8) *
      (s - r) ^ (-(((n + 3 : ℕ) : ℝ)) / 2)) *
      (∫⁻ y in euclBall x₀ s, ENNReal.ofReal ((max ((-u) y) 0) ^ 2)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_u (-u) _ hu.neg).ne
  filter_upwards [h1, h2] with x hx1 hx2
  have hb1 : max (u x) 0 ≤ M1 := by
    have := ENNReal.toReal_mono h1_nt hx1
    rwa [ENNReal.toReal_ofReal (le_max_right _ _)] at this
  have hb2 : max (-u x) 0 ≤ M2 := by
    have := ENNReal.toReal_mono h2_nt hx2
    rwa [ENNReal.toReal_ofReal (le_max_right _ _)] at this
  exact abs_le.mpr ⟨by linarith [le_max_left (-u x) 0, le_max_right M1 M2],
    by linarith [le_max_left (u x) 0, le_max_left M1 M2]⟩

/-- **Weak Moser `L^{p₀} → L^∞` bound (`0 < p₀ ≤ 2`, `d = n + 3 ≥ 3`)**:
combines `moser_sup_l2_w12_d3`, `weak_sol_locally_bounded_d3`, Young's inequality, and
`giaquinta_iteration_lemma`! -/
theorem moser_sup_small_p0_w12_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R p₀ : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R) (hp₀ : 0 < p₀) (hp₀2 : p₀ ≤ 2)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ R) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall x₀ R)), 0 ≤ u x) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let χ : ℝ := d / (d - 2)
    let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    let C₂ : ℝ := cS ^ (d / 4) * (4 * χ) ^ (d * (d - 2) / 8)
    let τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (d / p₀)⁻¹
    let C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(d / p₀))
    let C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (d / p₀)
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ENNReal.ofReal (u x) ≤
        ENNReal.ofReal (C_sup * R ^ (-d / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y ^ p₀)) ^ p₀⁻¹ := by
  intro d χ cS C₂ τ C_g C_sup
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm2 : 0 < d - 2 := by linarith
  have hC₂_pos : 0 < C₂ := by
    have hdm1 : 0 < d - 1 := by linarith
    dsimp [C₂, cS, χ]; positivity
  set I0 : ℝ≥0∞ := (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y ^ p₀)) ^ p₀⁻¹
  by_cases hItop : I0 = ⊤
  · have hC_pos : 0 < C_sup * R ^ (-d / p₀) := by
      have hτ_lt : τ < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
      dsimp [C_sup, C_g]; positivity
    rw [hItop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact Eventually.of_forall fun _ ↦ le_top
  -- First prove on `euclBall x₀ (R / 2) ⊆ euclBall x₀ R'` for any `R' ∈ (R / 2, R)`, then let `R' ↑
  -- R`.
  have hsub_R' : ∀ R' : ℝ, R / 2 < R' → R' < R →
      ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
        u x ≤ (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) *
          (R' - R / 2) ^ (-d / p₀) * I0.toReal := by
    intro R' hR'_lo hR'_hi
    obtain ⟨M_bd, hM_nn, hM_bd⟩ := weak_sol_locally_bounded_d3 x₀ hlam hLam (by linarith) hR'_hi
      hA_meas hA_ell hA_bd hu
    let φ : ℝ → ℝ := fun s ↦ essSupOn u (euclBall x₀ s)
    have hba : ∀ s ∈ Icc (R / 2) R', ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (euclBall x₀ s)), u x ≤ M :=
      fun s hs ↦ ⟨M_bd, ae_restrict_of_ae_restrict_of_subset
        (euclBall_mono (by linarith [hs.1]) hs.2)
        (hM_bd.mono fun x hx ↦ (le_abs_self _).trans hx)⟩
    have hbb : ∀ s ∈ Icc (R / 2) R', ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict (euclBall x₀ s)), m ≤ u x :=
      fun s hs ↦ ⟨0, ae_restrict_of_ae_restrict_of_subset
        (euclBall_mono (by linarith [hs.1]) (hs.2.trans hR'_hi.le)) hu_nn⟩
    have hφ_nn : ∀ s ∈ Icc (R / 2) R', 0 ≤ φ s := fun s hs ↦ by
      have hpos := volume_euclBall_pos x₀ (by linarith [hs.1] : 0 < s)
      have hnn_s : ∀ᵐ x ∂(volume.restrict (euclBall x₀ s)), 0 ≤ u x :=
        ae_restrict_of_ae_restrict_of_subset
          (euclBall_mono (by linarith [hs.1]) (hs.2.trans hR'_hi.le)) hu_nn
      exact (le_essInfOn_of_ae (hba s hs) hpos hnn_s).trans
        (essInfOn_le_essSupOn (hba s hs) (hbb s hs) hpos)
    have hφ_bd : ∀ s ∈ Icc (R / 2) R', φ s ≤ M_bd := fun s hs ↦
      essSupOn_le_of_ae (hbb s hs) (volume_euclBall_pos x₀ (by linarith [hs.1]))
        (ae_restrict_of_ae_restrict_of_subset (euclBall_mono (by linarith [hs.1]) hs.2)
          (hM_bd.mono fun x hx ↦ (le_abs_self _).trans hx))
    have hφ_mono : ∀ s t, s ∈ Icc (R / 2) R' → t ∈ Icc (R / 2) R' → s ≤ t → φ s ≤ φ t :=
      fun s t hs ht hst ↦ essSupOn_mono_set (euclBall_mono (by linarith [hs.1]) hst)
        (hba t ht) (hbb s hs) (volume_euclBall_pos x₀ (by linarith [hs.1]))
    set B0 : ℝ := (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal ^ (p₀ / p₀)
    have hstep_g : ∀ s t, R / 2 ≤ s → s < t → t ≤ R' →
        φ s ≤ (1 / 2 : ℝ) * φ t +
          ((2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal ^ (p₀ / p₀)) *
            (t - s) ^ (-d / p₀) := by
      intro s t hs hst ht
      have hs_mem : s ∈ Icc (R / 2) R' := ⟨hs, hst.le.trans ht⟩
      have ht_mem : t ∈ Icc (R / 2) R' := ⟨hs.trans hst.le, ht⟩
      have hs_pos : 0 < s := by linarith
      have ht_pos : 0 < t := by linarith
      have hsup := moser_sup_l2_w12_d3 x₀ hlam hLam hs_pos hst
        hA_meas (fun x hx ξ ↦ hA_ell x (euclBall_mono ht_pos.le (ht.trans hR'_hi.le) hx) ξ)
        (fun x hx ξ ↦ hA_bd x (euclBall_mono ht_pos.le (ht.trans hR'_hi.le) hx) ξ)
        (hu.mono (euclBall_mono ht_pos.le (ht.trans hR'_hi.le)))
      have hL2_le : (∫⁻ y in euclBall x₀ t, ENNReal.ofReal ((max (u y) 0) ^ 2)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (φ t ^ ((2 - p₀) / 2)) * I0 ^ (p₀ / 2) := by
        have h1 : ∫⁻ y in euclBall x₀ t, ENNReal.ofReal ((max (u y) 0) ^ 2) ≤
            ENNReal.ofReal (φ t ^ (2 - p₀)) *
              ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y ^ p₀) := by
          calc ∫⁻ y in euclBall x₀ t, ENNReal.ofReal ((max (u y) 0) ^ 2)
              ≤ ∫⁻ y in euclBall x₀ t, ENNReal.ofReal (φ t ^ (2 - p₀)) *
                  ENNReal.ofReal (u y ^ p₀) := lintegral_mono_ae (by
                filter_upwards [ae_le_essSupOn (hba t ht_mem) (volume_euclBall_pos x₀ ht_pos),
                  ae_restrict_of_ae_restrict_of_subset
                    (euclBall_mono ht_pos.le (ht.trans hR'_hi.le)) hu_nn] with y hyle hynn
                rw [max_eq_left hynn, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hφ_nn t ht_mem) _)]
                refine ENNReal.ofReal_le_ofReal ?_
                calc u y ^ 2 = u y ^ (2 - p₀) * u y ^ p₀ := by
                      rcases eq_or_lt_of_le hynn with h0 | hp
                      · rw [← h0, zero_pow two_ne_zero, Real.zero_rpow hp₀.ne', mul_zero]
                      · rw [← Real.rpow_add hp, show (2 - p₀) + p₀ = (2 : ℕ) by push_cast; ring,
                          Real.rpow_natCast]
                  _ ≤ φ t ^ (2 - p₀) * u y ^ p₀ :=
                      mul_le_mul_of_nonneg_right
                        (Real.rpow_le_rpow hynn hyle (by linarith)) (Real.rpow_nonneg hynn _))
            _ = ENNReal.ofReal (φ t ^ (2 - p₀)) *
                  ∫⁻ y in euclBall x₀ t, ENNReal.ofReal (u y ^ p₀) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (φ t ^ (2 - p₀)) *
                  ∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y ^ p₀) := by
                exact mul_le_mul_right
                  (lintegral_mono_set (euclBall_mono ht_pos.le (ht.trans hR'_hi.le))) _
        have hp := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hφ_nn t ht_mem) _) (by norm_num),
          ← Real.rpow_mul (hφ_nn t ht_mem), show (2 - p₀) * (1 / 2 : ℝ) = (2 - p₀) / 2 by
            ring] at hp
        refine hp.trans_eq ?_
        congr 1; dsimp [I0]
        rw [← ENNReal.rpow_mul, show p₀⁻¹ * (p₀ / 2) = 1 / 2 by field_simp [hp₀.ne']]
      have hcomb_enn : ∀ᵐ x ∂(volume.restrict (euclBall x₀ s)),
          ENNReal.ofReal (u x) ≤
            ENNReal.ofReal (C₂ * (t - s) ^ (-d / 2) * φ t ^ ((2 - p₀) / 2) *
              I0.toReal ^ (p₀ / 2)) := by
        filter_upwards [hsup, ae_restrict_of_ae_restrict_of_subset
          (euclBall_mono hs_pos.le (hst.le.trans (ht.trans hR'_hi.le))) hu_nn] with x hx hnn
        rw [max_eq_left hnn] at hx
        refine hx.trans ((mul_le_mul_right hL2_le _).trans_eq ?_)
        rw [← ENNReal.ofReal_toReal hItop,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hφ_nn t ht_mem) _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        dsimp [C₂, cS, χ, d]; ring
      have hφs_le : φ s ≤ C₂ * (t - s) ^ (-d / 2) * φ t ^ ((2 - p₀) / 2) * I0.toReal ^ (p₀ / 2) :=
        essSupOn_le_of_ae (hbb s hs_mem) (volume_euclBall_pos x₀ hs_pos) (hcomb_enn.mono fun x hx ↦
          (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg hC₂_pos.le
          (Real.rpow_nonneg (sub_pos.mpr hst).le _))
          (Real.rpow_nonneg (hφ_nn t ht_mem) _))
          (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp hx)
      -- Apply Young's inequality `a * b ≤ (1/2) * φ t + (2^{(2-p₀)/p₀} * C₂^{2/p₀} * I0) *
      -- (t-s)^{-d/p₀}`.
      rcases eq_or_lt_of_le hp₀2 with rfl | hp₀_lt2
      · refine hφs_le.trans ?_
        have h1 : (2 : ℝ) ^ (((2 : ℝ) - 2) / 2) = 1 := by norm_num
        have h2 : C₂ ^ ((2 : ℝ) / 2) = C₂ := by norm_num
        have h3 : φ t ^ (((2 : ℝ) - 2) / 2) = 1 := by norm_num
        have h4 : I0.toReal ^ ((2 : ℝ) / 2) = I0.toReal := by norm_num
        rw [h1, h2, h3, h4, mul_one, one_mul]
        linarith [hφ_nn t ht_mem]
      · have hp_c : (2 / (2 - p₀)).HolderConjugate (2 / p₀) := by
          rw [Real.holderConjugate_iff]
          refine ⟨(one_lt_div (by linarith)).mpr (by linarith), ?_⟩
          field_simp [hp₀.ne', (sub_pos.mpr hp₀_lt2).ne']; ring
        set A1 : ℝ := (2 : ℝ) ^ (-(2 - p₀) / 2) * φ t ^ ((2 - p₀) / 2)
        set B1 : ℝ := (2 : ℝ) ^ ((2 - p₀) / 2) * C₂ * (t - s) ^ (-d / 2) * I0.toReal ^ (p₀ / 2)
        have hA1 : 0 ≤ A1 := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (hφ_nn t ht_mem) _)
        have hB1 : 0 ≤ B1 := by positivity
        have hprod : A1 * B1 = C₂ * (t - s) ^ (-d / 2) * φ t ^ ((2 - p₀) / 2) *
          I0.toReal ^ (p₀ / 2) := by
          dsimp [A1, B1]
          have h2c : (2 : ℝ) ^ (-(2 - p₀) / 2) * (2 : ℝ) ^ ((2 - p₀) / 2) = 1 := by
            rw [← Real.rpow_add (by norm_num)]
            rw [show -(2 - p₀) / 2 + (2 - p₀) / 2 = 0 by ring, Real.rpow_zero]
          calc _ = ((2 : ℝ) ^ (-(2 - p₀) / 2) * (2 : ℝ) ^ ((2 - p₀) / 2)) *
                (C₂ * (t - s) ^ (-d / 2) * φ t ^ ((2 - p₀) / 2) * I0.toReal ^ (p₀ / 2)) := by ring
            _ = _ := by rw [h2c, one_mul]
        have hy := Real.geom_mean_le_arith_mean2_weighted
          (by positivity : 0 ≤ (2 - p₀) / 2) (by positivity : 0 ≤ p₀ / 2)
          (Real.rpow_nonneg hA1 (2 / (2 - p₀))) (Real.rpow_nonneg hB1 (2 / p₀)) (by ring)
        have hA_pow : (A1 ^ (2 / (2 - p₀))) ^ ((2 - p₀) / 2) = A1 := by
          rw [← Real.rpow_mul hA1, show 2 / (2 - p₀) * ((2 - p₀) / 2) = 1 by
            field_simp [(sub_pos.mpr hp₀_lt2).ne'], Real.rpow_one]
        have hB_pow : (B1 ^ (2 / p₀)) ^ (p₀ / 2) = B1 := by
          rw [← Real.rpow_mul hB1, show 2 / p₀ * (p₀ / 2) = 1 by
            field_simp [hp₀.ne'], Real.rpow_one]
        have hA_val : A1 ^ (2 / (2 - p₀)) = (2 : ℝ)⁻¹ * φ t := by
          dsimp [A1]; rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hφ_nn t ht_mem) _),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (hφ_nn t ht_mem)]
          have e1 : -(2 - p₀) / 2 * (2 / (2 - p₀)) = -1 := by field_simp [(sub_pos.mpr hp₀_lt2).ne']
          have e2 : (2 - p₀) / 2 * (2 / (2 - p₀)) = 1 := by field_simp [(sub_pos.mpr hp₀_lt2).ne']
          rw [e1, e2, Real.rpow_neg_one, Real.rpow_one]
        have hB_val : B1 ^ (2 / p₀) =
            ((2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal) * (t - s) ^ (-d / p₀) := by
          dsimp [B1]
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (sub_pos.mpr hst).le _),
            Real.mul_rpow (by positivity) hC₂_pos.le,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (sub_pos.mpr hst).le,
            ← Real.rpow_mul ENNReal.toReal_nonneg]
          have e1 : (2 - p₀) / 2 * (2 / p₀) = (2 - p₀) / p₀ := by ring
          have e2 : (-d / 2) * (2 / p₀) = -d / p₀ := by ring
          have e3 : (p₀ / 2) * (2 / p₀) = 1 := by field_simp [hp₀.ne']
          rw [e1, e2, e3, Real.rpow_one]; ring
        rw [hA_pow, hB_pow, hA_val, hB_val] at hy
        rw [hprod] at hy
        have h1 : (2 - p₀) / 2 * ((2 : ℝ)⁻¹ * φ t) ≤ (1 / 2 : ℝ) * φ t := by
          nlinarith [hφ_nn t ht_mem]
        have h2 : p₀ / 2 * (((2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal) *
              (t - s) ^ (-d / p₀)) ≤
            ((2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal) * (t - s) ^ (-d / p₀) := by
          have hnn : 0 ≤ ((2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal) *
              (t - s) ^ (-d / p₀) := by positivity
          nlinarith
        rw [div_self hp₀.ne', Real.rpow_one]
        linarith
    have hgia := giaquinta_iteration_lemma (θ := 1 / 2) (γ := d / p₀)
      (A := (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * I0.toReal) (B := 0)
      (r₀ := R / 2) (R₀ := R') (φ := φ)
      (by norm_num) (by norm_num) (by positivity) (by positivity) le_rfl
      ⟨M_bd, fun s hs ↦ ⟨hφ_nn s hs, hφ_bd s hs⟩⟩ (fun s t hs hst ht ↦ by
        have := hstep_g s t hs hst ht
        rw [div_self hp₀.ne', Real.rpow_one] at this
        simpa [neg_div] using this)
    have hφ_le : φ (R / 2) ≤ (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) *
        (R' - R / 2) ^ (-d / p₀) * I0.toReal := by
      have := hgia (R / 2) ⟨le_rfl, hR'_lo⟩
      simpa only [add_zero, neg_div, C_g, τ] using this.trans_eq (by ring)
    filter_upwards [ae_le_essSupOn (hba (R / 2) ⟨le_rfl, hR'_lo.le⟩)
      (volume_euclBall_pos x₀ (by linarith))] with x hx
    exact hx.trans hφ_le
  -- Let `R' = R - (R / 2) / (k + 2) ↑ R` via `ae_all_iff`!
  have hall : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))), ∀ k : ℕ,
      u x ≤ (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) *
        ((R - (R / 2) / ((k : ℝ) + 2)) - R / 2) ^ (-d / p₀) * I0.toReal := by
    rw [ae_all_iff]; intro k
    refine hsub_R' (R - (R / 2) / ((k : ℝ) + 2)) ?_ ?_
    · have : (R / 2) / ((k : ℝ) + 2) < R / 2 :=
        div_lt_self (by linarith) (by linarith)
      linarith
    · linarith [show 0 < (R / 2) / ((k : ℝ) + 2) by positivity]
  filter_upwards [hall, ae_restrict_of_ae_restrict_of_subset
    (euclBall_mono (by linarith) (by linarith : R / 2 ≤ R)) hu_nn] with x hx hnn
  have hlim_r : Tendsto (fun k : ℕ ↦ (R - (R / 2) / ((k : ℝ) + 2)) - R / 2) atTop (𝓝 (R / 2)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (R / 2) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have heq_f : (fun k : ℕ ↦ (R - (R / 2) / ((k : ℝ) + 2)) - R / 2) =
        fun k : ℕ ↦ R / 2 - (R / 2) / ((k : ℝ) + 2) := funext fun k ↦ by ring
    rw [heq_f]; simpa [sub_zero] using (tendsto_const_nhds (x := R / 2)).sub h0
  have hlim : Tendsto (fun k : ℕ ↦
      (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) *
        ((R - (R / 2) / ((k : ℝ) + 2)) - R / 2) ^ (-d / p₀) * I0.toReal) atTop
      (𝓝 ((C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) *
        (R / 2) ^ (-d / p₀) * I0.toReal)) :=
    ((hlim_r.rpow_const (Or.inl (by linarith : R / 2 ≠ 0))).const_mul _).mul_const _
  have hle : u x ≤ (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) *
      (R / 2) ^ (-d / p₀) * I0.toReal := ge_of_tendsto hlim (Eventually.of_forall hx)
  have hrew : (C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀)) * (R / 2) ^ (-d / p₀) =
      C_sup * R ^ (-d / p₀) := by
    have hhalf : (R / 2) ^ (-d / p₀) = R ^ (-d / p₀) * (2 : ℝ) ^ (d / p₀) := by
      rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-d / p₀) = d / p₀ by ring]
    rw [hhalf]; dsimp [C_sup]; ring
  rw [hrew] at hle
  rw [← ENNReal.ofReal_toReal hItop, ← ENNReal.ofReal_mul (by
    have hτ_lt : τ < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (by positivity))
    dsimp [C_sup, C_g]; positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Weak Moser negative-power `L^{-p₀} → L^{-∞}` infimum bound (`d = n + 3 ≥ 3`, `p₀ > 0`)**:
for any weak solution `u ∈ W^{1,2}_loc(euclBall x₀ R)` with `u ≥ 0` a.e. and any `δ > 0`. -/
theorem moser_inf_w12_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R p₀ δ : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R) (hp₀ : 0 < p₀) (hδ : 0 < δ)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ R) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall x₀ R)), 0 ≤ u x) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
    let C_inf : ℝ := cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ENNReal.ofReal (u x + δ)⁻¹ ≤
        ENNReal.ofReal (C_inf * (R / 2) ^ (-d / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal ((u y + δ) ^ (-p₀))) ^ p₀⁻¹ := by
  intro d cI C_inf
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_ge3 : 3 ≤ d := by linarith
  have hdm2 : 0 < d - 2 := by linarith
  let χ : ℝ := d / (d - 2)
  have hχ_gt1 : 1 < χ := (one_lt_div hdm2).mpr (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hcI_pos : 0 < cI := by
    have hdm1 : 0 < d - 1 := by linarith
    have hd_pos : 0 < d := by linarith
    dsimp [cI]; positivity
  let rad : ℕ → ℝ := fun k ↦ R / 2 + (R / 2) / (2 : ℝ) ^ k
  let B : ℕ → Set (Fin (n + 3) → ℝ) := fun k ↦ euclBall x₀ (rad k)
  let w : (Fin (n + 3) → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u x + δ)⁻¹
  have hsub_B : ∀ k, B k ⊆ euclBall x₀ R := fun k ↦
    euclBall_mono (by dsimp [rad]; positivity) (by
      dsimp [rad]
      have : (R / 2) / (2 : ℝ) ^ k ≤ R / 2 :=
        div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      linarith)
  have hr_sub : euclBall x₀ (R / 2) ⊆ ⋂ k, B k := fun x hx ↦ Set.mem_iInter.mpr fun k ↦
    euclBall_mono (by linarith) (by
      dsimp [rad]
      have : 0 < (R / 2) / (2 : ℝ) ^ k := by positivity
      linarith) hx
  have hstep : ∀ k : ℕ,
      (∫⁻ x in B (k + 1), w x ^ (p₀ * χ ^ (k + 1))) ^ (p₀ * χ ^ (k + 1))⁻¹ ≤
        ENNReal.ofReal (((cI / (R / 2) ^ 2) * (4 : ℝ) ^ k) ^ (p₀ * χ ^ k)⁻¹) *
          (∫⁻ x in B k, w x ^ (p₀ * χ ^ k)) ^ (p₀ * χ ^ k)⁻¹ := by
    intro k
    set β : ℝ := (p₀ / 2) * χ ^ k
    have hβ_pos : 0 < β := by positivity
    have hpstar : 2 * d / (d - 2) = 2 * χ := by dsimp [χ]; ring
    set r₁ : ℝ := rad (k + 1)
    set r₂ : ℝ := (rad k + rad (k + 1)) / 2
    have hr1_pos : 0 < r₁ := by dsimp [r₁, rad]; positivity
    have hdiff : r₂ - r₁ = (R / 2) / (2 : ℝ) ^ (k + 2) := by
      dsimp [r₁, r₂, rad]; field_simp; ring
    have hr12 : r₁ < r₂ := by linarith [show 0 < r₂ - r₁ by rw [hdiff]; positivity]
    have hr2_lt : r₂ < rad k := by
      dsimp [r₂, rad]
      have : (R / 2) / (2 : ℝ) ^ (k + 1) < (R / 2) / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_left (by linarith) (by positivity)
          (pow_lt_pow_right₀ (by norm_num) (by omega))
      linarith
    let ζ := ballCutoff x₀ r₁ r₂
    have hζ_sub : tsupport ζ ⊆ euclBall x₀ R :=
      (tsupport_ballCutoff_subset_euclBall hr1_pos.le hr12 hr2_lt).trans (hsub_B k)
    have hms := moser_inv_step_w12 (isOpen_euclBall x₀ R) hlam hLam.le hδ hβ_pos
      hA_meas hA_ell hA_bd hu hu_nn (ballCutoff_contDiff x₀ r₁ r₂)
      (ballCutoff_hasCompactSupport hr1_pos.le hr12) hζ_sub
    have hLHS : ∫⁻ x in B (k + 1), w x ^ (p₀ * χ ^ (k + 1)) ≤
        ∫⁻ x, ENNReal.ofReal (|ζ x| ^ (2 * d / (d - 2)) *
          (u x + δ) ^ (-β * (2 * d / (d - 2)))) := by
      calc ∫⁻ x in B (k + 1), w x ^ (p₀ * χ ^ (k + 1))
          = ∫⁻ x in B (k + 1), ENNReal.ofReal (|ζ x| ^ (2 * d / (d - 2)) *
              (u x + δ) ^ (-β * (2 * d / (d - 2)))) :=
            lintegral_congr_ae (by
              filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub_B (k + 1)) hu_nn,
                self_mem_ae_restrict (isOpen_euclBall x₀ _).measurableSet] with x hx_nn hxB
              have hζ1 : ζ x = 1 := ballCutoff_eq_one hr1_pos.le hr12 hxB
              have hvp : 0 < u x + δ := by linarith
              rw [hζ1, abs_one, Real.one_rpow, one_mul, hpstar,
                show -β * (2 * χ) = -(p₀ * χ ^ (k + 1)) by dsimp [β]; rw [pow_succ]; ring]
              dsimp [w]
              rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hvp.le) (by positivity),
                Real.inv_rpow hvp.le, ← Real.rpow_neg hvp.le])
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hRHS : ENNReal.ofReal ((((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2))) *
          ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (u x + δ) ^ (-2 * β)) ≤
        ENNReal.ofReal ((cI / (R / 2) ^ 2) * (4 : ℝ) ^ k) *
          ∫⁻ x in B k, w x ^ (p₀ * χ ^ k) := by
      have hgrad_bd : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (u x + δ) ^ (-2 * β)) ≤
          ENNReal.ofReal (144 * (4 : ℝ) ^ k / (R / 2) ^ 2) *
            ∫⁻ x in B k, w x ^ (p₀ * χ ^ k) := by
        have hsupp : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (u x + δ) ^ (-2 * β)) =
            ∫⁻ x in B k, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (u x + δ) ^ (-2 * β)) :=
          (setLIntegral_eq_of_compl_zero
            (isOpen_euclBall x₀ _).measurableSet fun x hx ↦ by
              have hnot : x ∉ euclBall x₀ r₂ := fun hm ↦
                hx (euclBall_mono (by linarith) hr2_lt.le hm)
              rw [ballCutoff_grad_eq_zero hr1_pos.le hr12 hnot]; simp).symm
        rw [hsupp]
        calc ∫⁻ x in B k, ENNReal.ofReal (euclNormSq (gradVec ζ x) * (u x + δ) ^ (-2 * β))
            ≤ ∫⁻ x in B k, ENNReal.ofReal (144 * (4 : ℝ) ^ k / (R / 2) ^ 2) *
                w x ^ (p₀ * χ ^ k) := lintegral_mono_ae (by
              filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub_B k) hu_nn] with x hx_nn
              have hvp : 0 < u x + δ := by linarith
              dsimp [w]
              rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hvp.le) (by positivity),
                Real.inv_rpow hvp.le, ← Real.rpow_neg hvp.le,
                ← ENNReal.ofReal_mul (by positivity),
                show -2 * β = -(p₀ * χ ^ k) by dsimp [β]; ring]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
                (Real.rpow_nonneg hvp.le _))
              have hg := ballCutoff_grad_sq_le (x₀ := x₀) hr1_pos.le hr12 x
              rw [hdiff] at hg
              refine hg.trans_eq ?_
              have : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
              rw [this]; field_simp [(by linarith : 0 < R / 2).ne']
              rw [show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring)
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      exact (mul_le_mul_right hgrad_bd _).trans_eq (by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [cI]; ring)
    have hexp : 2 / (2 * d / (d - 2)) = χ⁻¹ := by dsimp [χ]; field_simp [hdm2.ne']
    have hms_rew : (∫⁻ x in B (k + 1), w x ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹ ≤
        ENNReal.ofReal ((cI / (R / 2) ^ 2) * (4 : ℝ) ^ k) *
          ∫⁻ x in B k, w x ^ (p₀ * χ ^ k) :=
      by dsimp only at hms; rw [hexp] at hms
         exact (ENNReal.rpow_le_rpow hLHS (by positivity)).trans (hms.trans hRHS)
    have hp := ENNReal.rpow_le_rpow hms_rew (by positivity : 0 ≤ (p₀ * χ ^ k)⁻¹)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      show χ⁻¹ * (p₀ * χ ^ k)⁻¹ = (p₀ * χ ^ (k + 1))⁻¹ by
        rw [pow_succ]; field_simp [hχ_pos.ne', hp₀.ne'],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hp
    exact hp
  have hw_m : ∀ s ⊆ euclBall x₀ R, AEMeasurable w (volume.restrict s) := fun s hs ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hu.1.u_meas.mono_set hs).add aestronglyMeasurable_const).aemeasurable.inv)
  have hmoser := moser_iteration_essSup (μ := volume) (Ω := B) (u := w)
    (hw_m _ ((Set.iInter_subset B 0).trans (hsub_B 0))) (hw_m _ (hsub_B 0))
    (p₀ := p₀) (χ := χ) (C₀ := cI / (R / 2) ^ 2) (B := 4)
    hp₀ hχ_gt1 (by positivity) (by norm_num) hstep
  have hB0 : B 0 = euclBall x₀ R := by dsimp [B, rad]; simp
  have hK_eq : (cI / (R / 2) ^ 2) ^ (χ / (p₀ * (χ - 1))) *
      (4 : ℝ) ^ (χ / (p₀ * (χ - 1) ^ 2)) = C_inf * (R / 2) ^ (-d / p₀) := by
    have he1 : χ / (p₀ * (χ - 1)) = d / (2 * p₀) := by
      dsimp [χ]; field_simp [hdm2.ne', hp₀.ne']; ring
    have he2 : χ / (p₀ * (χ - 1) ^ 2) = d * (d - 2) / (4 * p₀) := by
      dsimp [χ]; field_simp [hdm2.ne', hp₀.ne']; ring
    rw [he1, he2, Real.div_rpow hcI_pos.le (sq_nonneg _),
      div_eq_mul_inv, ← Real.rpow_natCast (R / 2) 2, ← Real.rpow_mul (by linarith),
      ← Real.rpow_neg (by linarith),
      show -(((2 : ℕ) : ℝ) * (d / (2 * p₀))) = -d / p₀ by push_cast; field_simp [hp₀.ne']]
    dsimp [C_inf]; ring
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hr_sub hmoser] with x hx
  rw [hB0, hK_eq] at hx
  refine hx.trans_eq ?_
  congr 2; refine lintegral_congr_ae (by
    filter_upwards [hu_nn] with y hynn
    have hvp : 0 < u y + δ := by linarith
    dsimp [w]
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hvp.le) hp₀.le,
      Real.inv_rpow hvp.le, ← Real.rpow_neg hvp.le])

/-- **Weak `log`-BMO estimate on dyadic subcubes** for `v = u + δ` (`u ≥ 0` a.e. on
`euclBall c (4 * √d)` with `c = (1/2, ..., 1/2)`). -/
theorem log_bmo_dyadic_w12_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam δ : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam) (hδ : 0 < δ)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall (fun _ ↦ 1 / 2) (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)),
      ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall (fun _ ↦ 1 / 2) (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)),
      ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall (fun _ ↦ 1 / 2) (4 * Real.sqrt ((n + 3 : ℕ) : ℝ))) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall (fun _ ↦ 1 / 2) (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)))),
      0 ≤ u x) :
    let d : ℝ := ((n + 3 : ℕ) : ℝ)
    let M₂ : ℝ := (18 / d) * (4 * Real.sqrt d) ^ (n + 3) * (Lam / lam) ^ 2
    let lv : (Fin (n + 3) → ℝ) → ℝ := fun x ↦ Real.log (u x + δ)
    IntegrableOn lv (unitCube (n + 3)) volume ∧
    ∀ (k : ℕ) (idx : Fin (n + 3) → Fin (2 ^ k)),
      (volume (dyadicCube k idx)).toReal⁻¹ *
        ∫ x in dyadicCube k idx, |lv x - cubeAvg (dyadicCube k idx) lv| ≤ Real.sqrt M₂ := by
  intro d M₂ lv
  let c : Fin (n + 3) → ℝ := fun _ ↦ 1 / 2
  set Ω : Set (Fin (n + 3) → ℝ) := euclBall c (4 * Real.sqrt d)
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hcube_sub : (Set.univ.pi fun _ : Fin (n + 3) ↦ Icc (0 : ℝ) 1) ⊆ Ω := fun x hx ↦ by
    have hsum : euclNormSq (x - c) ≤ d * (1 / 2 : ℝ) ^ 2 := by
      calc euclNormSq (x - c) ≤ ∑ _i : Fin (n + 3), (1 / 2 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hi := hx i trivial
              have habs : |x i - 1 / 2| ≤ 1 / 2 :=
                abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
              change (x i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
              rw [← sq_abs (x i - 1 / 2)]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = d * (1 / 2 : ℝ) ^ 2 := by simp [d]
    change euclNormSq (x - c) < (4 * Real.sqrt d) ^ 2
    rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
  let G : ℝ → ℝ := fun t ↦ Real.log (posClamp δ t)
  have hG_c1 : ContDiff ℝ 1 G :=
    (contDiff_posClamp hδ).log fun t ↦ (posClamp_pos hδ t).ne'
  have hG_bd : ∀ t : ℝ, |deriv G t| ≤ (δ / 2)⁻¹ := fun t ↦ by
    have hd := (hasDerivAt_posClamp hδ t).log (posClamp_pos hδ t).ne'
    rw [hd.deriv, abs_div, abs_of_pos (posClampDeriv_bounds hδ t).1,
      abs_of_pos (posClamp_pos hδ t), div_le_iff₀ (posClamp_pos hδ t)]
    calc posClampDeriv δ t ≤ 1 := (posClampDeriv_bounds hδ t).2
      _ = (δ / 2)⁻¹ * (δ / 2) := (inv_mul_cancel₀ (by linarith)).symm
      _ ≤ (δ / 2)⁻¹ * posClamp δ t := mul_le_mul_of_nonneg_left (posClamp_gt_half hδ t).le
          (by positivity)
  have hv_sol : IsWeakEllipticSol Ω A (fun x ↦ u x + δ) g := hu.add_const δ
  have hlv_int_cube : ∀ (s : Set (Fin (n + 3) → ℝ)),
      s ⊆ (Set.univ.pi fun _ : Fin (n + 3) ↦ Icc (0 : ℝ) 1) → MeasurableSet s →
      IntegrableOn lv s volume := fun s hs hsm ↦ by
    have hcl_comp : IsCompact (Set.univ.pi fun _ : Fin (n + 3) ↦ Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hs_lt : volume s < ⊤ := lt_of_le_of_lt (measure_mono hs) hcl_comp.measure_lt_top
    have hu_l1 : IntegrableOn u s volume := (hu.1.u_loc_l1 hcube_sub hcl_comp).mono_set hs
    have hdom : IntegrableOn (fun x ↦ |Real.log δ| + δ⁻¹ * u x + 1) s volume :=
      ((integrableOn_const (C := |Real.log δ|) hs_lt.ne).add (hu_l1.const_mul δ⁻¹)).add
        (integrableOn_const (C := 1) hs_lt.ne)
    refine hdom.mono' ((Real.measurable_log.comp_aemeasurable
      ((hu.1.u_meas.mono_set (hs.trans hcube_sub)).add
        aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hs.trans hcube_sub) hu_nn] with x hx_nn
    rw [Real.norm_eq_abs]; dsimp [lv]
    have h1 : Real.log δ ≤ Real.log (u x + δ) := Real.log_le_log hδ (by linarith)
    have h2 : Real.log (u x + δ) ≤ u x + δ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h3 : Real.log (u x + δ) ≤ Real.log δ + δ⁻¹ * u x := by
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u x + δ) hδ)
      rw [Real.log_div (by linarith) hδ.ne'] at this
      have heq : (u x + δ) / δ - 1 = δ⁻¹ * u x := by field_simp [hδ.ne']; ring
      linarith
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log δ), mul_nonneg (inv_nonneg.mpr hδ.le) hx_nn]
    · linarith [le_abs_self (Real.log δ)]
  have hunit_sub : unitCube (n + 3) ⊆ Set.univ.pi fun _ : Fin (n + 3) ↦ Icc (0 : ℝ) 1 :=
    fun x hx i _ ↦ ⟨(hx i trivial).1, (hx i trivial).2.le⟩
  refine ⟨hlv_int_cube (unitCube (n + 3)) hunit_sub
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico), fun k idx ↦ ?_⟩
  let Q := dyadicCube k idx
  let L : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_le1 : L ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let a : Fin (n + 3) → ℝ := fun i ↦ (idx i : ℝ) * L
  let b : Fin (n + 3) → ℝ := fun i ↦ ((idx i : ℝ) + 1) * L
  let xQ : Fin (n + 3) → ℝ := fun i ↦ a i + L / 2
  have hQ_sub_cl : Q ⊆ Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1 := fun x hx i _ ↦ by
    have hi := hx i trivial
    have hlo : (0 : ℝ) ≤ a i := by dsimp [a]; positivity
    have hhi : b i ≤ 1 := by
      dsimp [b, L]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (idx i).isLt
    exact ⟨hlo.trans hi.1, hi.2.le.trans hhi⟩
  have hQcl_sub : (Set.univ.pi fun i ↦ Icc (a i) (b i)) ⊆ Ω := fun x hx ↦ by
    have hhi : ∀ i, b i ≤ 1 := fun i ↦ by
      dsimp [b, L]; rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact_mod_cast (idx i).isLt
    exact hcube_sub fun i _ ↦ ⟨(by dsimp [a]; positivity : (0 : ℝ) ≤ a i).trans (hx i trivial).1,
      (hx i trivial).2.trans (hhi i)⟩
  have hba : ∀ i, b i - a i = L := fun i ↦ by dsimp [a, b]; ring
  have hprod_eq : ∏ i : Fin (n + 3), (b i - a i) = L ^ (n + 3) := by
    simp_rw [hba]; simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ_ae_eq : Q =ᵐ[volume] pwBox a b := by
    let Qoo : Set (Fin (n + 3) → ℝ) := Set.univ.pi fun i ↦ Ioo (a i) (b i)
    have hQoo_m : MeasurableSet Qoo := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hQoo_sub_Q : Qoo ⊆ Q := fun x hx i _ ↦
      ⟨(hx i trivial).1.le, by
        have hlt := (hx i trivial).2
        dsimp [b, L] at hlt; linarith [show ((idx i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ =
          ((idx i : ℝ) + 1) / (2 : ℝ) ^ k by ring]⟩
    have hQoo_sub_P : Qoo ⊆ pwBox a b := fun x hx i _ ↦ Ioo_subset_Ioc_self (hx i trivial)
    have hQ_lt : volume Q < ⊤ :=
      lt_of_le_of_lt (measure_mono hQ_sub_cl)
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have hP_lt : volume (pwBox a b) < ⊤ :=
      lt_of_le_of_lt (measure_mono (t := Set.univ.pi fun i ↦ Icc (a i) (b i))
        (fun x hx i _ ↦ Ioc_subset_Icc_self (hx i (Set.mem_univ i))))
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have hvol_oo : volume Qoo = ENNReal.ofReal (L ^ (n + 3)) := by
      rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by dsimp [a, b]; linarith),
        hprod_eq]
    have h1 : volume Q = ENNReal.ofReal (L ^ (n + 3)) := by
      rw [← ENNReal.ofReal_toReal hQ_lt.ne, volume_dyadicCube_toReal]
    have h2 : volume (pwBox a b) = ENNReal.ofReal (L ^ (n + 3)) := by
      rw [← ENNReal.ofReal_toReal hP_lt.ne,
        volume_pwBox_toReal (fun i ↦ by dsimp [a, b]; linarith), hprod_eq]
    have hd1 : volume (Q \ Qoo) = 0 := by
      rw [measure_sdiff hQoo_sub_Q hQoo_m.nullMeasurableSet
        (by rw [hvol_oo]; exact ENNReal.ofReal_ne_top), h1, hvol_oo, tsub_self]
    have hd2 : volume (pwBox a b \ Qoo) = 0 := by
      rw [measure_sdiff hQoo_sub_P hQoo_m.nullMeasurableSet
        (by rw [hvol_oo]; exact ENNReal.ofReal_ne_top), h2, hvol_oo, tsub_self]
    have hae1 : Q =ᵐ[volume] Qoo := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      have h1' : ∀ᵐ x ∂volume, x ∉ Q \ Qoo :=
        ae_iff.mpr (by simpa only [Set.ofPred_mem_eq, not_not] using hd1)
      filter_upwards [h1'] with x hx
      exact ⟨fun hQ ↦ Classical.byContradiction fun hn ↦ hx ⟨hQ, hn⟩, fun hO ↦ hQoo_sub_Q hO⟩
    have hae2 : Qoo =ᵐ[volume] pwBox a b := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      have h2' : ∀ᵐ x ∂volume, x ∉ pwBox a b \ Qoo :=
        ae_iff.mpr (by simpa only [Set.ofPred_mem_eq, not_not] using hd2)
      filter_upwards [h2'] with x hx
      exact ⟨fun hO ↦ hQoo_sub_P hO, fun hP ↦ Classical.byContradiction fun hn ↦ hx ⟨hP, hn⟩⟩
    exact hae1.trans hae2
  have hpw := poincare_wirtinger_box_weak (isOpen_euclBall c (4 * Real.sqrt d))
    (fun i ↦ by dsimp [a, b]; linarith) (fun i ↦ (hba i).le) hL_pos.le hQcl_sub hv_sol.1
    hG_c1 (by positivity) hG_bd
  dsimp only at hpw
  rw [hprod_eq] at hpw
  -- Rewrite `G (u x + δ) = lv x` and `deriv G (u x + δ) = (u x + δ)⁻¹` a.e. on `pwBox a b`.
  have hpw_lv : ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 ≤
      (L ^ 2 / 2) * ∫ x in Q, (u x + δ)⁻¹ ^ 2 * euclNormSq (g x) := by
    have hvol_Q : (volume Q).toReal = L ^ (n + 3) := by
      rw [volume_dyadicCube_toReal]
    have havg_eq : (L ^ (n + 3))⁻¹ * ∫ x in pwBox a b, G (u x + δ) = cubeAvg Q lv := by
      unfold cubeAvg; rw [hvol_Q]
      congr 1
      calc ∫ x in pwBox a b, G (u x + δ)
          = ∫ x in pwBox a b, lv x := integral_congr_ae (by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (fun x hx ↦ hQcl_sub (fun i _ ↦
                Ioc_subset_Icc_self (hx i (Set.mem_univ i)))) hu_nn] with x hx_nn
            dsimp [G, lv]; rw [posClamp_eq_self (by linarith)])
        _ = ∫ x in Q, lv x := setIntegral_congr_set hQ_ae_eq.symm
    have hL_eq : ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 =
        ∫ x in pwBox a b, (G (u x + δ) - (L ^ (n + 3))⁻¹ * ∫ y in pwBox a b, G (u y + δ)) ^ 2 := by
      rw [havg_eq, setIntegral_congr_set hQ_ae_eq]
      exact integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (fun x hx ↦ hQcl_sub (fun i _ ↦
            Ioc_subset_Icc_self (hx i (Set.mem_univ i)))) hu_nn] with x hx_nn
        dsimp [G, lv]; rw [posClamp_eq_self (by linarith)])
    have hR_eq : ∫ x in pwBox a b, deriv G (u x + δ) ^ 2 * euclNormSq (g x) =
        ∫ x in Q, (u x + δ)⁻¹ ^ 2 * euclNormSq (g x) := by
      rw [setIntegral_congr_set hQ_ae_eq.symm]
      exact integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (hQ_sub_cl.trans hcube_sub) hu_nn] with x hx_nn
        have hvx : δ ≤ u x + δ := by linarith
        have hd := (hasDerivAt_posClamp hδ (u x + δ)).log (posClamp_pos hδ _).ne'
        rw [hd.deriv, posClamp_eq_self hvx]
        unfold posClampDeriv; rw [ite_eq_left hvx]; simp [inv_pow])
    rw [hL_eq, ← hR_eq]; exact hpw
  -- Place cutoff `ζ = ballCutoff xQ R₁ (2 R₁)` with `R₁ = √d * L`; `tsupport ζ ⊆ euclBall c (4
  -- √d)`.
  let R₁ : ℝ := Real.sqrt d * L
  have hR₁_pos : 0 < R₁ := by positivity
  let ζ := ballCutoff xQ R₁ (2 * R₁)
  have hQ_sub_R1 : Q ⊆ euclBall xQ R₁ := fun x hx ↦ by
    have hsum : euclNormSq (x - xQ) ≤ d * (L / 2) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ (L / 2) ^ 2) fun i _ ↦ by
        have hi := hx i trivial
        have : |x i - xQ i| ≤ L / 2 := abs_le.mpr
          ⟨by
            have hlo := hi.1
            dsimp [xQ, a, L] at hlo ⊢
            linarith [show (idx i : ℝ) / (2 : ℝ) ^ k = (idx i : ℝ) * ((2 : ℝ) ^ k)⁻¹ by ring],
           by
             have hhi := hi.2
             dsimp [xQ, a, L] at hhi ⊢
             linarith [show ((idx i : ℝ) + 1) / (2 : ℝ) ^ k =
               (idx i : ℝ) * ((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ k)⁻¹ by ring]⟩
        change (x i - xQ i) ^ 2 ≤ (L / 2) ^ 2
        rw [← sq_abs (x i - xQ i)]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by simp [d])
    change euclNormSq (x - xQ) < R₁ ^ 2
    rw [show R₁ ^ 2 = d * L ^ 2 by dsimp [R₁]; rw [mul_pow, Real.sq_sqrt hd_pos.le]]
    nlinarith
  have hζ_sub : tsupport ζ ⊆ Ω := by
    refine (tsupport_ballCutoff_subset_euclBall hR₁_pos.le (by linarith) (by linarith :
      2 * R₁ < 3 * R₁)).trans fun x hx ↦ ?_
    have hxQ_c : Real.sqrt (euclNormSq (xQ - c)) ≤ Real.sqrt d / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsum : euclNormSq (xQ - c) ≤ d * (1 / 2 : ℝ) ^ 2 :=
        (Finset.sum_le_sum (g := fun _ ↦ (1 / 2 : ℝ) ^ 2) fun i _ ↦ by
          have hlo : 0 ≤ xQ i := by dsimp [xQ, a]; positivity
          have hhi : xQ i ≤ 1 := by
            have hb1 : b i ≤ 1 := by
              dsimp [b, L]; rw [mul_inv_le_iff₀ (by positivity), one_mul];
                exact_mod_cast (idx i).isLt
            dsimp [xQ, a, b] at hb1 ⊢; linarith
          have : |xQ i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          change (xQ i - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
          rw [← sq_abs (xQ i - 1 / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by simp [d])
      rw [div_pow, Real.sq_sqrt hd_pos.le]; linarith
    have hx_xQ : Real.sqrt (euclNormSq (x - xQ)) < 3 * R₁ := (Real.sqrt_lt' (by positivity)).mpr hx
    have htri : Real.sqrt (euclNormSq (x - c)) < 4 * Real.sqrt d := by
      have := euclNormSq_sub_le_sq_add xQ x c
      have hR1_le : R₁ ≤ Real.sqrt d := by dsimp [R₁]; nlinarith
      linarith
    change euclNormSq (x - c) < (4 * Real.sqrt d) ^ 2
    have := pow_lt_pow_left₀ htri (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
  have hlog_cac := log_caccioppoli_w12 (isOpen_euclBall c (4 * Real.sqrt d))
    hlam hLam.le hδ hA_meas hA_ell hA_bd hu hu_nn
    (ballCutoff_contDiff xQ R₁ (2 * R₁))
    (ballCutoff_hasCompactSupport hR₁_pos.le (by linarith)) hζ_sub
  have hgrad_Q : ∫⁻ x in Q, ENNReal.ofReal ((u x + δ)⁻¹ ^ 2 * euclNormSq (g x)) ≤
      ENNReal.ofReal (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3)) := by
    have h1 : ∫⁻ x in Q, ENNReal.ofReal ((u x + δ)⁻¹ ^ 2 * euclNormSq (g x)) ≤
        ∫⁻ x, ENNReal.ofReal (ζ x ^ 2 * (u x + δ)⁻¹ ^ 2 * euclNormSq (g x)) :=
      (setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun x hx ↦ by
        dsimp [ζ]; rw [ballCutoff_eq_one hR₁_pos.le (by linarith) (hQ_sub_R1 hx)]; simp).le.trans
        (setLIntegral_le_lintegral _ _)
    have h2 : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x)) ≤
        ENNReal.ofReal ((3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3)) := by
      have hsupp : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x)) =
          ∫⁻ x in euclBall xQ (2 * R₁), ENNReal.ofReal (euclNormSq (gradVec ζ x)) :=
        (setLIntegral_eq_of_compl_zero (isOpen_euclBall xQ _).measurableSet
          fun x hx ↦ by
            rw [ballCutoff_grad_eq_zero hR₁_pos.le (by linarith) hx]; simp).symm
      rw [hsupp]
      calc ∫⁻ x in euclBall xQ (2 * R₁), ENNReal.ofReal (euclNormSq (gradVec ζ x))
          ≤ ∫⁻ _x in euclBall xQ (2 * R₁), ENNReal.ofReal ((3 / R₁) ^ 2) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
              simpa [show 2 * R₁ - R₁ = R₁ by ring] using
                ballCutoff_grad_sq_le (x₀ := xQ) hR₁_pos.le (by linarith : R₁ < 2 * R₁) x)
        _ = ENNReal.ofReal ((3 / R₁) ^ 2) * volume (euclBall xQ (2 * R₁)) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((3 / R₁) ^ 2) * ENNReal.ofReal ((4 * R₁) ^ (n + 3)) := by
            gcongr
            have h2R1 : 0 ≤ 2 * R₁ := by dsimp [R₁]; positivity
            calc volume (euclBall xQ (2 * R₁))
                ≤ volume (Metric.closedBall xQ (2 * R₁)) :=
                  measure_mono (euclBall_subset_closedBall xQ h2R1)
              _ = ENNReal.ofReal ((4 * R₁) ^ (n + 3)) := by
                  rw [Real.volume_pi_closedBall, Fintype.card_fin,
                    show 2 * (2 * R₁) = 4 * R₁ by ring,
                    ENNReal.ofReal_pow (by linarith)]
                  exact h2R1
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    exact h1.trans (hlog_cac.trans ((mul_le_mul_right h2 _).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf)))
  have hL2_bmo : (volume Q).toReal⁻¹ * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 ≤ M₂ := by
    have hgi : IntegrableOn (fun x ↦ (u x + δ)⁻¹ ^ 2 * euclNormSq (g x)) Q volume := by
      have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) Q volume :=
        IntegrableOn.mono_set (integrable_finsetSum Finset.univ fun i _ ↦
          hu.1.g_loc_l2 i (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) hcube_sub
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)) hQ_sub_cl
      refine (hg_i.const_mul (δ⁻¹ ^ 2)).mono'
        (((measurable_inv.comp_aemeasurable
          ((hu.1.u_meas.mono_set (hQ_sub_cl.trans hcube_sub)).add
            aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable.pow 2).mul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
            ((hu.1.g_meas i).mono_set (hQ_sub_cl.trans hcube_sub)).pow 2))
        (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (hQ_sub_cl.trans hcube_sub) hu_nn]
            with x hx_nn
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (euclNormSq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
            ((inv_le_inv₀ (by linarith) hδ).mpr (by linarith)) 2) (euclNormSq_nonneg _))
    have hgrad_real : ∫ x in Q, (u x + δ)⁻¹ ^ 2 * euclNormSq (g x) ≤
        4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3) := by
      have := hgrad_Q
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (euclNormSq_nonneg _))] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
    rw [volume_dyadicCube_toReal]
    calc (L ^ (n + 3))⁻¹ * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2
        ≤ (L ^ (n + 3))⁻¹ * ((L ^ 2 / 2) *
            (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ (n + 3))) :=
          mul_le_mul_of_nonneg_left
            (hpw_lv.trans (mul_le_mul_of_nonneg_left hgrad_real (by positivity))) (by positivity)
      _ = M₂ := by
          dsimp [M₂, R₁, d]
          rw [show (3 / (Real.sqrt ((n + 3 : ℕ) : ℝ) * L)) ^ 2 =
                9 / (((n + 3 : ℕ) : ℝ) * L ^ 2) by
              rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ))]
              norm_num,
            show 4 * (Real.sqrt ((n + 3 : ℕ) : ℝ) * L) =
              (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)) * L by ring,
            mul_pow (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)) L (n + 3)]
          field_simp [hL_pos.ne', hd_pos.ne']; ring
  -- Cauchy–Schwarz on `Q`: `(⨍_Q |lv - avg|)² ≤ ⨍_Q (lv - avg)² ≤ M₂`.
  have hQ_vol_pos : 0 < (volume Q).toReal := volume_dyadicCube_pos_real k idx
  have hlv_sq_i : IntegrableOn (fun x ↦ (lv x - cubeAvg Q lv) ^ 2) Q volume := by
    have hgi : IntegrableOn (fun x ↦ (u x + δ)⁻¹ ^ 2 * euclNormSq (g x)) Q volume := by
      have hg_i : IntegrableOn (fun x ↦ euclNormSq (g x)) Q volume :=
        IntegrableOn.mono_set (integrable_finsetSum Finset.univ fun i _ ↦
          hu.1.g_loc_l2 i (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) hcube_sub
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)) hQ_sub_cl
      refine (hg_i.const_mul (δ⁻¹ ^ 2)).mono'
        (((measurable_inv.comp_aemeasurable
          ((hu.1.u_meas.mono_set (hQ_sub_cl.trans hcube_sub)).add
            aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable.pow 2).mul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
            ((hu.1.g_meas i).mono_set (hQ_sub_cl.trans hcube_sub)).pow 2))
        (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (hQ_sub_cl.trans hcube_sub) hu_nn]
            with x hx_nn
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (euclNormSq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
            ((inv_le_inv₀ (by linarith) hδ).mpr (by linarith)) 2) (euclNormSq_nonneg _))
    have hlv_i := hlv_int_cube Q hQ_sub_cl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    have hQ_lt : volume Q < ⊤ :=
      lt_of_le_of_lt (measure_mono hQ_sub_cl)
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have hu2 := (hu.1.u_loc_l2 (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) hcube_sub
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hQ_sub_cl
    have hdom : IntegrableOn (fun x ↦
        4 * (Real.log δ) ^ 2 + 4 * δ⁻¹ ^ 2 * (u x) ^ 2 + 2 * (cubeAvg Q lv) ^ 2) Q volume :=
      ((integrableOn_const (C := 4 * (Real.log δ) ^ 2) hQ_lt.ne).add
        (hu2.const_mul (4 * δ⁻¹ ^ 2))).add
        (integrableOn_const (C := 2 * (cubeAvg Q lv) ^ 2) hQ_lt.ne)
    refine hdom.mono' ((hlv_i.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hQ_sub_cl.trans hcube_sub) hu_nn]
      with x hx_nn
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : Real.log δ ≤ lv x := Real.log_le_log hδ (by linarith)
    have h3 : lv x ≤ Real.log δ + δ⁻¹ * u x := by
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u x + δ) hδ)
      rw [Real.log_div (by linarith) hδ.ne'] at this
      have heq : (u x + δ) / δ - 1 = δ⁻¹ * u x := by field_simp [hδ.ne']; ring
      linarith
    have habs : |lv x| ≤ |Real.log δ| + δ⁻¹ * u x := abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log δ), mul_nonneg (inv_nonneg.mpr hδ.le) hx_nn],
       by linarith [le_abs_self (Real.log δ)]⟩
    have hlv2 : lv x ^ 2 ≤ 2 * Real.log δ ^ 2 + 2 * δ⁻¹ ^ 2 * u x ^ 2 := by
      have hs : lv x ^ 2 ≤ (|Real.log δ| + δ⁻¹ * u x) ^ 2 := by
        rw [← sq_abs (lv x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc lv x ^ 2 ≤ (|Real.log δ| + δ⁻¹ * u x) ^ 2 := hs
        _ ≤ 2 * (|Real.log δ|) ^ 2 + 2 * (δ⁻¹ * u x) ^ 2 := by
            nlinarith [sq_nonneg (|Real.log δ| - δ⁻¹ * u x)]
        _ = 2 * Real.log δ ^ 2 + 2 * δ⁻¹ ^ 2 * u x ^ 2 := by
            rw [sq_abs, mul_pow]; ring
    nlinarith [hlv2, sq_nonneg (lv x + cubeAvg Q lv)]
  have hQ_lt : volume Q < ⊤ :=
    lt_of_le_of_lt (measure_mono hQ_sub_cl) (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hlv_abs_i : IntegrableOn (fun x ↦ |lv x - cubeAvg Q lv|) Q volume :=
    ((hlv_int_cube Q hQ_sub_cl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)).sub
      (integrableOn_const (C := cubeAvg Q lv) hQ_lt.ne)).abs
  have hcs_sq : ((volume Q).toReal⁻¹ * ∫ x in Q, |lv x - cubeAvg Q lv|) ^ 2 ≤ M₂ := by
    have hcs : (∫ x in Q, |lv x - cubeAvg Q lv|) ^ 2 ≤
        (volume Q).toReal * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 := by
      have ht : ∀ s > 0, ∫ x in Q, |lv x - cubeAvg Q lv| ≤
          (s / 2) * (volume Q).toReal + (1 / (2 * s)) * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 :=
        fun s hs ↦ by
          calc ∫ x in Q, |lv x - cubeAvg Q lv|
              ≤ ∫ x in Q, (s / 2 + (1 / (2 * s)) * (lv x - cubeAvg Q lv) ^ 2) :=
                integral_mono hlv_abs_i
                  (Integrable.add (integrableOn_const (C := s / 2) (s := Q) hQ_lt.ne)
                    (hlv_sq_i.const_mul (1 / (2 * s))))
                  fun x ↦ by
                    have h0 := sq_nonneg (s - |lv x - cubeAvg Q lv|)
                    have hm := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (by linarith : 0 ≤ 2 *
                      s))
                    have heq : (2 * s)⁻¹ * (s - |lv x - cubeAvg Q lv|) ^ 2 =
                        s / 2 + (1 / (2 * s)) * (lv x - cubeAvg Q lv) ^ 2 -
                          |lv x - cubeAvg Q lv| := by
                      rw [sub_sq, sq_abs]; field_simp [hs.ne']; ring
                    linarith
            _ = (s / 2) * (volume Q).toReal +
                  (1 / (2 * s)) * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 := by
                have hadd := integral_add (f := fun _ ↦ s / 2)
                  (g := fun x ↦ (1 / (2 * s)) * (lv x - cubeAvg Q lv) ^ 2)
                  (integrableOn_const (C := s / 2) (s := Q) hQ_lt.ne)
                  (hlv_sq_i.const_mul (1 / (2 * s)))
                rw [hadd, integral_const, smul_eq_mul, integral_const_mul]
                simp only [Measure.real, Measure.restrict_apply_univ]; ring
      by_cases h0 : ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 = 0
      · have hle0 : ∫ x in Q, |lv x - cubeAvg Q lv| ≤ 0 :=
          le_of_forall_pos_le_add fun ε hε ↦ by
            have := ht (ε / (volume Q).toReal) (div_pos hε hQ_vol_pos)
            rw [h0, mul_zero, add_zero] at this
            have heq : ε / (volume Q).toReal / 2 * (volume Q).toReal = ε / 2 := by
              field_simp [hQ_vol_pos.ne']
            linarith
        have heq0 : ∫ x in Q, |lv x - cubeAvg Q lv| = 0 :=
          le_antisymm hle0 (integral_nonneg fun _ ↦ abs_nonneg _)
        rw [heq0, h0]; norm_num
      · have hpos : 0 < ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 :=
          lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm h0)
        have h := ht (Real.sqrt (∫ x in Q, (lv x - cubeAvg Q lv) ^ 2) /
          Real.sqrt (volume Q).toReal) (by positivity)
        have heq : Real.sqrt (∫ x in Q, (lv x - cubeAvg Q lv) ^ 2) /
              Real.sqrt (volume Q).toReal / 2 * (volume Q).toReal +
            1 / (2 * (Real.sqrt (∫ x in Q, (lv x - cubeAvg Q lv) ^ 2) /
              Real.sqrt (volume Q).toReal)) * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 =
            Real.sqrt ((volume Q).toReal * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2) := by
          rw [Real.sqrt_mul hQ_vol_pos.le]
          field_simp [(Real.sqrt_pos.mpr hQ_vol_pos).ne', (Real.sqrt_pos.mpr hpos).ne']
          rw [Real.sq_sqrt hQ_vol_pos.le, Real.sq_sqrt hpos.le]; ring
        rw [heq] at h
        calc (∫ x in Q, |lv x - cubeAvg Q lv|) ^ 2
            ≤ (Real.sqrt ((volume Q).toReal * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) h 2
          _ = _ := Real.sq_sqrt (mul_nonneg hQ_vol_pos.le hpos.le)
    rw [mul_pow]
    calc ((volume Q).toReal⁻¹) ^ 2 * (∫ x in Q, |lv x - cubeAvg Q lv|) ^ 2
        ≤ ((volume Q).toReal⁻¹) ^ 2 *
            ((volume Q).toReal * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (volume Q).toReal⁻¹ * ∫ x in Q, (lv x - cubeAvg Q lv) ^ 2 := by
          field_simp [hQ_vol_pos.ne']
      _ ≤ M₂ := hL2_bmo
  exact (Real.le_sqrt (mul_nonneg (inv_nonneg.mpr hQ_vol_pos.le)
    (integral_nonneg fun _ ↦ abs_nonneg _)) (by dsimp [M₂]; positivity)).mpr hcs_sq

/-- **Unit-scale weak Moser Harnack inequality (`d = n + 3 ≥ 3`)**:
for any weak solution `u ∈ W^{1,2}_loc(euclBall 0 (4 * √d))` with `u ≥ 0` a.e. on
`euclBall 0 (4 * √d)`, local measurable uniformly elliptic `A` on `euclBall 0 (4 * √d)`:
`∀ᵐ x ∈ B_{1/2}(0), ∀ᵐ y ∈ B_{1/2}(0), u x ≤ moserHarnackConstW12 (n + 3) lam Lam * u y`! -/
theorem moser_harnack_unit_w12_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall 0 (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)),
      ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall 0 (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)),
      ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall 0 (4 * Real.sqrt ((n + 3 : ℕ) : ℝ))) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall 0 (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)))), 0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict (euclBall 0 (1 / 8))),
      ∀ᵐ y ∂(volume.restrict (euclBall 0 (1 / 8))),
        u x ≤ moserHarnackConstW12 (n + 3) lam Lam * u y := by
  let d : ℝ := ((n + 3 : ℕ) : ℝ)
  let c : Fin (n + 3) → ℝ := fun _ ↦ 1 / 2
  let s : ℝ := 1 / 2
  -- Rescale `T(z) = s • (z - c)` so `z = c` maps to `0`, `B_{1/2}(c)` maps to `B_{1/4}(0)`...
  -- Even simpler: shift by `z ↦ z - c` (scale 1, maps `c ↦ 0` and `B_{1/2}(c) ↦ B_{1/2}(0)`!),
  -- then scale by `2` (maps `B_{1/4}(c) ↦ B_{1/2}(0)`)!
  let M₂ : ℝ := (18 / d) * (4 * Real.sqrt d) ^ (n + 3) * (Lam / lam) ^ 2
  let α : ℝ := (2 : ℝ) ^ (n + 4) * Real.sqrt M₂
  let p₀ : ℝ := Real.log 2 / (2 * α)
  let M_c : ℝ := 3 * (2 * Real.sqrt d) ^ (n + 3)
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hsd_ge1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hratio : 1 ≤ Lam / lam := (one_le_div hlam).mpr
    (elliptic_lam_le_Lam_on (by omega) ⟨0, center_mem_euclBall 0 (by positivity)⟩
      hLam.le hA_ell hA_bd)
  have hM₂_ge1 : 1 ≤ M₂ := by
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
    have h2 : 1 ≤ (18 / d) * (4 * Real.sqrt d) ^ (n + 3) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 18 / d)]
    have hsq : 1 ≤ (Lam / lam) ^ 2 := by nlinarith
    dsimp [M₂]; nlinarith
  have hM₂_pos : 0 < M₂ := by linarith
  have hα_ge1 : 1 ≤ α := by
    have : 1 ≤ Real.sqrt M₂ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM₂_ge1
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := one_le_pow₀ (by norm_num)
    dsimp [α]; nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_lt : p₀ < Real.log 2 / ((2 : ℝ) ^ (n + 3 + 1) * Real.sqrt M₂) := by
    dsimp [p₀, α]; rw [show n + 3 + 1 = n + 4 by omega]
    exact div_lt_div_of_pos_left hlog2 (by positivity) (by linarith)
  have hp₀_le2 : p₀ ≤ 2 := by
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [p₀]; rw [div_le_iff₀ (by positivity)]; linarith
  -- First prove on `euclBall c (1 / 4)` under hypothesis on `euclBall c (4 * √d)`, for `u + δ`.
  have hcore : ∀ (A' : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
      (u' : (Fin (n + 3) → ℝ) → ℝ) (g' : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)),
      (∀ i j, Measurable (fun x ↦ A' x i j)) →
      (∀ x ∈ euclBall c (4 * Real.sqrt d), ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A' x *ᵥ ξ) ξ) →
      (∀ x ∈ euclBall c (4 * Real.sqrt d), ∀ ξ, euclNormSq (A' x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ) →
      IsWeakEllipticSol (euclBall c (4 * Real.sqrt d)) A' u' g' →
      (∀ᵐ x ∂(volume.restrict (euclBall c (4 * Real.sqrt d))), 0 ≤ u' x) →
      ∀ δ > 0,
        ∀ᵐ x ∂(volume.restrict (euclBall c (1 / 4))),
          ∀ᵐ y ∂(volume.restrict (euclBall c (1 / 4))),
            u' x + δ ≤ moserHarnackConstW12 (n + 3) lam Lam * (u' y + δ) := by
    intro A' u' g' hA'_m hA'_ell hA'_bd hu' hu'_nn δ hδ
    have hball_sub_big : euclBall c (1 / 2) ⊆ euclBall c (4 * Real.sqrt d) :=
      euclBall_mono (by norm_num) (by linarith)
    have hball_sub_cube : euclBall c (1 / 2) ⊆ unitCube (n + 3) := fun x hx i _ ↦ by
      have hsq : (x i - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - 1 / 2))
          (Finset.mem_univ i)) hx
      have habs : |x i - 1 / 2| < 1 / 2 := by
        nlinarith [sq_abs (x i - 1 / 2), abs_nonneg (x i - 1 / 2)]
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    have hbmo := log_bmo_dyadic_w12_d3 hlam hLam hδ hA'_m hA'_ell hA'_bd hu' hu'_nn
    have hjn := john_nirenberg_exp_integrable (d := n + 3) (M_bmo := Real.sqrt M₂) (p := p₀)
      (Real.sqrt_pos.mpr hM₂_pos) hbmo.1 hbmo.2 hp₀_pos hp₀_lt
    have hjn_const : 1 + 2 * (p₀ * α) / (Real.log 2 - p₀ * α) = 3 := by
      have hpa : p₀ * α = Real.log 2 / 2 := by dsimp [p₀]; field_simp [(by linarith : 0 < α).ne']
      rw [hpa]; field_simp [hlog2.ne']; ring
    have hvol_ratio : ENNReal.ofReal 3 ≤ ENNReal.ofReal M_c * volume (euclBall c (1 / 2)) := by
      have hsub_cb : Metric.closedBall c (1 / (4 * Real.sqrt d)) ⊆ euclBall c (1 / 2) :=
        closedBall_subset_euclBall c (by dsimp [d]; positivity) (by
          rw [show Real.sqrt ((n + 3 : ℕ) : ℝ) * (1 / (4 * Real.sqrt d)) = 1 / 4 by
            dsimp only [d]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']]; norm_num)
      have hsub_cb' : Metric.closedBall c (1 / (4 * Real.sqrt d)) ⊆ euclBall c (1 / 2) :=
        closedBall_subset_euclBall c (by dsimp [d]; positivity) (by
          have : Real.sqrt ((n + 3 : ℕ) : ℝ) * (1 / (4 * Real.sqrt d)) = 1 / 4 := by
            dsimp only [d]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
          rw [this]; norm_num)
      have hv_ge : ENNReal.ofReal ((2 * Real.sqrt d) ^ (n + 3))⁻¹ ≤ volume (euclBall c (1 / 2)) :=
        by
        calc ENNReal.ofReal ((2 * Real.sqrt d) ^ (n + 3))⁻¹
            = volume (Metric.closedBall c (1 / (4 * Real.sqrt d))) := by
              rw [Real.volume_pi_closedBall, Fintype.card_fin,
                show 2 * (1 / (4 * Real.sqrt d)) = (2 * Real.sqrt d)⁻¹ by ring,
                inv_pow, ENNReal.ofReal_inv_of_pos (by positivity),
                ENNReal.ofReal_pow (by positivity)]
              dsimp [d]; positivity
          _ ≤ volume (euclBall c (1 / 2)) := measure_mono hsub_cb'
      calc ENNReal.ofReal 3
          = ENNReal.ofReal M_c * ENNReal.ofReal ((2 * Real.sqrt d) ^ (n + 3))⁻¹ := by
            rw [← ENNReal.ofReal_mul (by dsimp [M_c]; positivity)]
            congr 1; dsimp [M_c]; field_simp [(by positivity : 0 < (2 * Real.sqrt d) ^ (n + 3)).ne']
        _ ≤ ENNReal.ofReal M_c * volume (euclBall c (1 / 2)) := mul_le_mul_right hv_ge _
    have hball_exp : ∫⁻ x in euclBall c (1 / 2),
        ENNReal.ofReal (Real.exp (p₀ * |Real.log (u' x + δ) - cubeAvg (unitCube (n + 3))
          (fun y ↦ Real.log (u' y + δ))|)) ≤
        ENNReal.ofReal M_c * volume (euclBall c (1 / 2)) := by
      refine ((lintegral_mono_set hball_sub_cube).trans hjn).trans ?_
      have heq : 1 + 2 * (p₀ * ((2 : ℝ) ^ (n + 3 + 1) * Real.sqrt M₂)) /
          (Real.log 2 - p₀ * ((2 : ℝ) ^ (n + 3 + 1) * Real.sqrt M₂)) = 3 := by
        simpa [α, show n + 3 + 1 = n + 4 by omega] using hjn_const
      rw [heq]; exact hvol_ratio
    have hcross := exp_bmo_crossover (μ := volume) (s := euclBall c (1 / 2))
      (g := fun x ↦ Real.log (u' x + δ)) (p₀ := p₀)
      (c := cubeAvg (unitCube (n + 3)) (fun y ↦ Real.log (u' y + δ)))
      (M := ENNReal.ofReal M_c) hp₀_pos
      (volume_euclBall_pos c (by norm_num)).ne'
      (volume_euclBall_lt_top c (by norm_num)).ne hball_exp
    have hvol_eq : (volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ *
        (volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ =
        (volume (euclBall c (1 / 2)))⁻¹ ^ (2 * p₀⁻¹) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show p₀⁻¹ + p₀⁻¹ = 2 * p₀⁻¹ by ring]
    have hsup := moser_sup_small_p0_w12_d3 (n := n) (R := 1 / 2) (p₀ := p₀) c
      hlam hLam (by norm_num) hp₀_pos hp₀_le2 hA'_m
      (fun x hx ξ ↦ hA'_ell x (hball_sub_big hx) ξ)
      (fun x hx ξ ↦ hA'_bd x (hball_sub_big hx) ξ)
      ((hu'.add_const δ).mono hball_sub_big)
      ((ae_restrict_of_ae_restrict_of_subset hball_sub_big hu'_nn).mono fun x hx ↦ by linarith)
    have hinf := moser_inf_w12_d3 (n := n) (R := 1 / 2) (p₀ := p₀) (δ := δ) c
      hlam hLam (by norm_num) hp₀_pos hδ hA'_m
      (fun x hx ξ ↦ hA'_ell x (hball_sub_big hx) ξ)
      (fun x hx ξ ↦ hA'_bd x (hball_sub_big hx) ξ)
      (hu'.mono hball_sub_big)
      (ae_restrict_of_ae_restrict_of_subset hball_sub_big hu'_nn)
    set cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    set cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
    set χ : ℝ := d / (d - 2)
    set C₂ : ℝ := cS ^ (d / 4) * (4 * χ) ^ (d * (d - 2) / 8)
    set τ : ℝ := ((1 / 2 + 1 : ℝ) / 2) ^ (d / p₀)⁻¹
    set C_g : ℝ := ((1 / 2 + 1 : ℝ) / (1 - 1 / 2)) * (1 - τ) ^ (-(d / p₀))
    set C_sup : ℝ := C_g * (2 : ℝ) ^ ((2 - p₀) / p₀) * C₂ ^ (2 / p₀) * (2 : ℝ) ^ (d / p₀)
    set C_inf : ℝ := cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
    have hvol_le1 : volume (euclBall c (1 / 2)) ≤ 1 := by
      calc volume (euclBall c (1 / 2))
          ≤ volume (Metric.closedBall c (1 / 2)) :=
            measure_mono (euclBall_subset_closedBall c (by norm_num))
        _ = 1 := by
            rw [Real.volume_pi_closedBall, Fintype.card_fin]
            · norm_num
            · norm_num
    have hdm2 : 0 < d - 2 := by dsimp [d]; push_cast; linarith
    have hdm1 : 0 < d - 1 := by linarith
    have hd_pos : 0 < d := by linarith
    have hprod_bd : ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
        (∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal ((u' y + δ) ^ p₀)) ^ p₀⁻¹ *
        (ENNReal.ofReal (C_inf * (1 / 4 : ℝ) ^ (-d / p₀)) *
          (∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal ((u' y + δ) ^ (-p₀))) ^ p₀⁻¹) ≤
        ENNReal.ofReal (moserHarnackConstW12 (n + 3) lam Lam) := by
      have hrew_pos : ∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal ((u' y + δ) ^ p₀) =
          ∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal (Real.exp (p₀ * Real.log (u' y + δ))) :=
        lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hball_sub_big hu'_nn).mono
          fun y hy ↦ by
            change ENNReal.ofReal ((u' y + δ) ^ p₀) =
              ENNReal.ofReal (Real.exp (p₀ * Real.log (u' y + δ)))
            congr 1; rw [Real.rpow_def_of_pos (by linarith), mul_comm])
      have hrew_neg : ∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal ((u' y + δ) ^ (-p₀)) =
          ∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal (Real.exp (-p₀ * Real.log (u' y + δ))) :=
        lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hball_sub_big hu'_nn).mono
          fun y hy ↦ by
            change ENNReal.ofReal ((u' y + δ) ^ (-p₀)) =
              ENNReal.ofReal (Real.exp (-p₀ * Real.log (u' y + δ)))
            congr 1; rw [Real.rpow_def_of_pos (by linarith), mul_comm])
      rw [hrew_pos, hrew_neg]
      have hcross_eq :
          (∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal (Real.exp (p₀ * Real.log (u' y +
            δ)))) ^ p₀⁻¹ *
          (∫⁻ y in euclBall c (1 / 2), ENNReal.ofReal (Real.exp (-p₀ * Real.log (u' y +
            δ)))) ^ p₀⁻¹ ≤
          ENNReal.ofReal M_c ^ (2 * p₀⁻¹) * (volume (euclBall c (1 / 2))) ^ (2 * p₀⁻¹) := by
        have hpos_v : volume (euclBall c (1 / 2)) ≠ 0 := (volume_euclBall_pos c (by norm_num)).ne'
        have hfin_v : volume (euclBall c (1 / 2)) ≠ ⊤ := (volume_euclBall_lt_top c (by norm_num)).ne
        have hm := mul_le_mul_left hcross ((volume (euclBall c (1 / 2))) ^ (2 * p₀⁻¹))
        refine le_trans ?_ hm
        rw [show (volume (euclBall c (1 / 2))) ^ (2 * p₀⁻¹) =
            (volume (euclBall c (1 / 2))) ^ p₀⁻¹ * (volume (euclBall c (1 / 2))) ^ p₀⁻¹ by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            show p₀⁻¹ + p₀⁻¹ = 2 * p₀⁻¹ by ring]]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        refine le_of_eq ?_
        have hv1 : (volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ *
            (volume (euclBall c (1 / 2))) ^ p₀⁻¹ = 1 := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.inv_mul_cancel hpos_v hfin_v, ENNReal.one_rpow]
        symm
        calc ((volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ *
                (∫⁻ y in euclBall c (1 / 2),
                  ENNReal.ofReal (Real.exp (p₀ * Real.log (u' y + δ)))) ^ p₀⁻¹) *
              ((volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ *
                (∫⁻ y in euclBall c (1 / 2),
                  ENNReal.ofReal (Real.exp (-p₀ * Real.log (u' y + δ)))) ^ p₀⁻¹) *
              ((volume (euclBall c (1 / 2))) ^ p₀⁻¹ *
                (volume (euclBall c (1 / 2))) ^ p₀⁻¹)
            = ((volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ *
                (volume (euclBall c (1 / 2))) ^ p₀⁻¹) *
              ((volume (euclBall c (1 / 2)))⁻¹ ^ p₀⁻¹ *
                (volume (euclBall c (1 / 2))) ^ p₀⁻¹) *
              ((∫⁻ y in euclBall c (1 / 2),
                  ENNReal.ofReal (Real.exp (p₀ * Real.log (u' y + δ)))) ^ p₀⁻¹ *
                (∫⁻ y in euclBall c (1 / 2),
                  ENNReal.ofReal (Real.exp (-p₀ * Real.log (u' y + δ)))) ^ p₀⁻¹) := by ring
          _ = _ := by rw [hv1, one_mul, one_mul]
      calc _ = ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
              ENNReal.ofReal (C_inf * (1 / 4 : ℝ) ^ (-d / p₀)) *
              ((∫⁻ y in euclBall c (1 / 2),
                ENNReal.ofReal (Real.exp (p₀ * Real.log (u' y + δ)))) ^ p₀⁻¹ *
              (∫⁻ y in euclBall c (1 / 2),
                ENNReal.ofReal (Real.exp (-p₀ * Real.log (u' y + δ)))) ^ p₀⁻¹) := by ring
        _ ≤ ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
              ENNReal.ofReal (C_inf * (1 / 4 : ℝ) ^ (-d / p₀)) *
              (ENNReal.ofReal M_c ^ (2 * p₀⁻¹) * (volume (euclBall c (1 / 2))) ^ (2 * p₀⁻¹)) :=
            mul_le_mul_right hcross_eq _
        _ ≤ ENNReal.ofReal (C_sup * (1 / 2 : ℝ) ^ (-d / p₀)) *
              ENNReal.ofReal (C_inf * (1 / 4 : ℝ) ^ (-d / p₀)) *
              (ENNReal.ofReal M_c ^ (2 * p₀⁻¹) * 1) := by
            gcongr; exact ENNReal.rpow_le_one hvol_le1 (by positivity)
        _ ≤ ENNReal.ofReal (moserHarnackConstW12 (n + 3) lam Lam) := by
            have hτ_lt : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
              (inv_pos.mpr (by positivity))
            have hCsup_nn : 0 ≤ C_sup := by
              have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
              dsimp [C_sup, C_g, C₂, cS, χ]; positivity
            have hCinf_nn : 0 ≤ C_inf := by dsimp [C_inf, cI]; positivity
            rw [mul_one, ENNReal.ofReal_rpow_of_nonneg (by dsimp [M_c]; positivity) (by
              positivity), mul_assoc,
              ← ENNReal.ofReal_mul (mul_nonneg hCinf_nn (Real.rpow_nonneg (by norm_num) _)),
              ← ENNReal.ofReal_mul (mul_nonneg hCsup_nn (Real.rpow_nonneg (by norm_num) _))]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold moserHarnackConstW12
            rw [show max (n + 3) 3 = n + 3 from max_eq_left (by omega)]
            have hhalf : (1 / 2 : ℝ) ^ (-d / p₀) = (2 : ℝ) ^ (d / p₀) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
            have hqtr : (1 / 4 : ℝ) ^ (-d / p₀) = (4 : ℝ) ^ (d / p₀) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
            have hprod_le : (2 : ℝ) ^ (d / p₀) * (4 : ℝ) ^ (d / p₀) ≤
                ((4 : ℝ) ^ d) ^ (2 / p₀) := by
              rw [show (2 : ℝ) ^ (d / p₀) * (4 : ℝ) ^ (d / p₀) = (8 : ℝ) ^ (d / p₀) by
                rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
              rw [← Real.rpow_mul (by norm_num), show d * (2 / p₀) = 2 * (d / p₀) by ring,
                Real.rpow_mul (by norm_num), show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]
              exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
            rw [hhalf, hqtr, show 2 * p₀⁻¹ = 2 / p₀ by ring]
            calc C_sup * (2 : ℝ) ^ (d / p₀) * (C_inf * (4 : ℝ) ^ (d / p₀) * M_c ^ (2 / p₀))
                = C_sup * C_inf * ((2 : ℝ) ^ (d / p₀) * (4 : ℝ) ^ (d / p₀)) *
                    M_c ^ (2 / p₀) := by
                  ring
              _ ≤ C_sup * C_inf * ((4 : ℝ) ^ d) ^ (2 / p₀) * M_c ^ (2 / p₀) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hprod_le (by
                      have hτ_lt : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
                        (inv_pos.mpr (by positivity))
                      have hdm2 : 0 < d - 2 := by dsimp [d]; push_cast; linarith
                      have hdm1 : 0 < d - 1 := by linarith
                      have hd_pos : 0 < d := by linarith
                      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ_lt
                      dsimp [C_sup, C_g, C₂, cS, cI, χ]; positivity))
                    (Real.rpow_nonneg (by dsimp [M_c]; positivity) _)
              _ = C_sup * C_inf * ((4 : ℝ) ^ (n + 3) * M_c) ^ (2 / p₀) := by
                  rw [mul_assoc, ← Real.mul_rpow (by positivity)
                    (by dsimp [M_c]; positivity), show (4 : ℝ) ^ d = (4 : ℝ) ^ (n + 3) by
                    dsimp [d]; rw [Real.rpow_natCast]]
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hsup
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hinf
    filter_upwards [hsup, ae_restrict_of_ae_restrict_of_subset
      (euclBall_mono (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ 4 * Real.sqrt d)) hu'_nn]
      with x hx hxnn
    filter_upwards [hinf, ae_restrict_of_ae_restrict_of_subset
      (euclBall_mono (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ 4 * Real.sqrt d)) hu'_nn]
      with y hy hynn
    have hmul := mul_le_mul' hx hy
    have hle := hmul.trans hprod_bd
    have hlam_le : lam ≤ Lam := elliptic_lam_le_Lam_on (d := n + 3) (by omega)
      ⟨0, center_mem_euclBall 0 (by positivity)⟩ hLam.le hA_ell hA_bd
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ u' x + δ)] at hle
    have hdiv := (ENNReal.ofReal_le_ofReal_iff (lt_trans zero_lt_one
      (moserHarnackConstW12_gt_one (d := n + 3) (by omega) hlam hlam_le)).le).mp hle
    exact (mul_inv_le_iff₀ (by linarith : 0 < u' y + δ)).mp hdiv
  -- Translate `c` to `0` and rescale by `1 / 2` so `euclBall c (1 / 4)` maps to `euclBall 0 (1 /
  -- 2)`.
  have hT_map : ∀ z ∈ euclBall c (4 * Real.sqrt d),
      ((1 / 2 : ℝ) • (z - c)) ∈ euclBall 0 (4 * Real.sqrt d) := fun z hz ↦ by
    have : euclNormSq ((1 / 2 : ℝ) • (z - c) - 0) = (1 / 2 : ℝ) ^ 2 * euclNormSq (z - c) := by
      simpa [sub_zero] using euclNormSq_smul (1 / 2 : ℝ) (z - c)
    change euclNormSq ((1 / 2 : ℝ) • (z - c) - 0) < (4 * Real.sqrt d) ^ 2
    rw [this]; nlinarith [show euclNormSq (z - c) < (4 * Real.sqrt d) ^ 2 from hz]
  let T : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun z ↦ (-((1 / 2 : ℝ) • c)) + (1 / 2 : ℝ) • z
  let Tinv : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun w ↦ c + (2 : ℝ) • w
  have hT_eq : ∀ z, T z = (1 / 2 : ℝ) • (z - c) := fun z ↦ by dsimp [T]; ext i; simp; ring
  have hTT : ∀ w, T (Tinv w) = w := fun w ↦ by rw [hT_eq]; dsimp [Tinv]; ext i; simp
  have hTi_map : ∀ x ∈ euclBall 0 (1 / 8), Tinv x ∈ euclBall c (1 / 4) := fun x hx ↦ by
    have : euclNormSq (Tinv x - c) = (2 : ℝ) ^ 2 * euclNormSq x := by
      simpa [Tinv] using euclNormSq_smul (2 : ℝ) x
    change euclNormSq (Tinv x - c) < (1 / 4 : ℝ) ^ 2
    have hxn : euclNormSq x < (1 / 8 : ℝ) ^ 2 := by simpa [euclBall, sub_zero] using hx
    rw [this]; nlinarith [hxn]
  have hT_map' : ∀ z ∈ euclBall c (4 * Real.sqrt d), T z ∈ euclBall 0 (4 * Real.sqrt d) :=
    fun z hz ↦ by rw [hT_eq]; exact hT_map z hz
  have hqmp_smul : ∀ (a : ℝ), a ≠ 0 → ∀ (x₀ : Fin (n + 3) → ℝ),
      Measure.QuasiMeasurePreserving (fun z : Fin (n + 3) → ℝ ↦ x₀ + a • z) volume volume :=
    fun a ha x₀ ↦ by
      have hsm : Measure.QuasiMeasurePreserving (fun z : Fin (n + 3) → ℝ ↦ a • z) volume volume :=
        ⟨(continuous_const_smul _).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
          rw [Measure.map_apply (continuous_const_smul _).measurable hs,
            Measure.addHaar_preimage_smul volume ha s, h0, mul_zero]⟩
      exact (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp hsm
  have hT_qmp := hqmp_smul (1 / 2 : ℝ) (by norm_num) (-((1 / 2 : ℝ) • c))
  have hTi_qmp := hqmp_smul 2 (by norm_num) c
  have hT_cont : Continuous T := continuous_const.add (continuous_id.const_smul (1 / 2 : ℝ))
  have hTi_cont : Continuous Tinv := continuous_const.add (continuous_id.const_smul (2 : ℝ))
  have hT_c1 : ContDiff ℝ 1 T := contDiff_const.add (contDiff_id.const_smul (1 / 2))
  have hTi_c1 : ContDiff ℝ 1 Tinv := contDiff_const.add (contDiff_id.const_smul 2)
  have hint_scale : ∀ f : (Fin (n + 3) → ℝ) → ℝ,
      ∫ z, f (T z) = (2 : ℝ) ^ (n + 3) * ∫ w, f w := fun f ↦ by
    have : (fun z ↦ f (T z)) = fun z ↦ f ((1 / 2 : ℝ) • (z - c)) :=
      funext fun z ↦ by rw [hT_eq]
    rw [this, integral_sub_right_eq_self (fun y ↦ f ((1 / 2 : ℝ) • y)) c,
      Measure.integral_comp_smul volume f (1 / 2 : ℝ), Module.finrank_fin_fun, smul_eq_mul]
    simp [inv_pow]
  have hmem_l2_comp : ∀ (f : (Fin (n + 3) → ℝ) → ℝ) (K : Set (Fin (n + 3) → ℝ)),
      K ⊆ euclBall c (4 * Real.sqrt d) → IsCompact K →
      AEStronglyMeasurable f (volume.restrict (euclBall 0 (4 * Real.sqrt d))) →
      IntegrableOn (fun w ↦ (f w) ^ 2) (T '' K) volume →
      AEStronglyMeasurable (fun z ↦ f (T z)) (volume.restrict K) ∧
      IntegrableOn (fun z ↦ (f (T z)) ^ 2) K volume := by
    intro f K hKΩ hK hfm hfi
    have hKT_sub : T '' K ⊆ euclBall 0 (4 * Real.sqrt d) := by
      rintro _ ⟨z, hz, rfl⟩; exact hT_map' z (hKΩ hz)
    have hKT_m : MeasurableSet (T '' K) := (hK.image hT_cont).isClosed.measurableSet
    have hqmp_K : Measure.QuasiMeasurePreserving T (volume.restrict K)
        (volume.restrict (T '' K)) := by
      refine ⟨hT_cont.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
      rw [Measure.map_apply hT_cont.measurable hs, Measure.restrict_apply (hT_cont.measurable hs)]
      have hsub : T ⁻¹' s ∩ K ⊆ T ⁻¹' (s ∩ T '' K) := fun z hz ↦ ⟨hz.1, z, hz.2, rfl⟩
      have h0' : volume (s ∩ T '' K) = 0 := by rwa [Measure.restrict_apply hs] at h0
      exact measure_mono_null hsub (hT_qmp.preimage_null h0')
    have hm : AEStronglyMeasurable (fun z ↦ f (T z)) (volume.restrict K) :=
      (hfm.mono_set hKT_sub).comp_quasiMeasurePreserving hqmp_K
    have hlint : ∫⁻ z in K, ‖(f (T z)) ^ 2‖ₑ =
        ENNReal.ofReal ((2 : ℝ) ^ (n + 3)) * ∫⁻ w in T '' K, ‖(f w) ^ 2‖ₑ := by
      have hpre : T ⁻¹' (T '' K) = K := Set.preimage_image_eq K fun x y hxy ↦ by
        have := congrArg Tinv hxy
        dsimp [T, Tinv] at this
        ext i; have := congrFun this i; simp at this; linarith
      rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator hKT_m]
      have hind : (fun z ↦ K.indicator (fun z ↦ ‖(f (T z)) ^ 2‖ₑ) z) =
          fun z ↦ (T '' K).indicator (fun w ↦ ‖(f w) ^ 2‖ₑ) (T z) := funext fun z ↦ by
        by_cases hz : z ∈ K
        · simp [hz, show T z ∈ T '' K from ⟨z, hz, rfl⟩]
        · have hn : T z ∉ T '' K := fun hm ↦ hz (by rw [← hpre]; exact hm)
          simp [hz, hn]
      rw [hind]
      let gind : (Fin (n + 3) → ℝ) → ℝ≥0∞ := (T '' K).indicator fun w ↦ ‖(f w) ^ 2‖ₑ
      have heq1 : (fun z ↦ gind (T z)) = fun z ↦ gind ((1 / 2 : ℝ) • (z - c)) :=
        funext fun z ↦ by rw [hT_eq]
      rw [heq1, lintegral_sub_right_eq_self (fun y ↦ gind ((1 / 2 : ℝ) • y)) c,
        lintegral_comp_smul' gind (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      simp [gind, inv_pow, enorm_pow]
    exact ⟨hm, hm.pow 2, by
      rw [HasFiniteIntegral, hlint]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi.hasFiniteIntegral⟩
  have hqmp_Ω : Measure.QuasiMeasurePreserving T (volume.restrict (euclBall c (4 * Real.sqrt d)))
      (volume.restrict (euclBall 0 (4 * Real.sqrt d))) :=
    ⟨hT_cont.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.map_apply hT_cont.measurable hs, Measure.restrict_apply (hT_cont.measurable hs)]
      rw [Measure.restrict_apply hs] at h0
      refine measure_mono_null ?_ (hT_qmp.preimage_null h0)
      intro z hz; exact ⟨hz.1, hT_map' z hz.2⟩⟩
  let A' : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ := fun z ↦ A (T z)
  let u' : (Fin (n + 3) → ℝ) → ℝ := fun z ↦ u (T z)
  let g' : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun z ↦ (1 / 2 : ℝ) • g (T z)
  have hu'_w12 : IsWeakGradLoc (euclBall c (4 * Real.sqrt d)) u' g' :=
    { u_meas := hu.1.u_meas.comp_quasiMeasurePreserving hqmp_Ω
      g_meas := fun i ↦ ((hu.1.g_meas i).comp_quasiMeasurePreserving hqmp_Ω).const_mul (1 / 2)
      u_loc_l2 := fun K hKΩ hK ↦
        (hmem_l2_comp u K hKΩ hK hu.1.u_meas
          (hu.1.u_loc_l2 (T '' K) (by rintro _ ⟨z, hz, rfl⟩; exact hT_map' z (hKΩ hz))
            (hK.image hT_cont))).2
      g_loc_l2 := fun i K hKΩ hK ↦ by
        have hi := (hmem_l2_comp (fun w ↦ g w i) K hKΩ hK (hu.1.g_meas i)
          (hu.1.g_loc_l2 i (T '' K) (by rintro _ ⟨z, hz, rfl⟩; exact hT_map' z (hKΩ hz))
            (hK.image hT_cont))).2
        exact IntegrableOn.congr_fun (hi.const_mul ((1 / 2 : ℝ) ^ 2))
          (fun x _ ↦ by dsimp [g']; ring) hK.measurableSet
      weak_eq := fun φ hφ hφ_cs hφ_sub i ↦ by
        let ψ : (Fin (n + 3) → ℝ) → ℝ := fun w ↦ φ (Tinv w)
        have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hTi_c1
        have hψ_cs : HasCompactSupport ψ :=
          HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image hT_cont)
            fun w hw ↦ ⟨Tinv w, subset_tsupport φ hw, hTT w⟩
        have hψ_sub : tsupport ψ ⊆ euclBall 0 (4 * Real.sqrt d) :=
          (closure_minimal (by intro w hw; exact ⟨Tinv w, subset_tsupport φ hw, hTT w⟩)
            (hφ_cs.isCompact.image hT_cont).isClosed).trans (by
              rintro _ ⟨z, hz, rfl⟩; exact hT_map' z (hφ_sub hz))
        have hpd : ∀ z, partialDeriv φ i z = (1 / 2 : ℝ) * partialDeriv ψ i (T z) := fun z ↦ by
          have heq : φ = fun x ↦ ψ (T x) := funext fun x ↦ by
            dsimp [ψ, T, Tinv]; congr 1; ext j; simp
          rw [heq, partialDeriv_comp_affine _ hψ_c1 i z]
        have hl : ∫ z, u' z * partialDeriv φ i z =
            (2 : ℝ) ^ (n + 3) * ((1 / 2 : ℝ) * ∫ w, u w * partialDeriv ψ i w) := by
          simp_rw [hpd, show ∀ z, u' z * ((1 / 2 : ℝ) * partialDeriv ψ i (T z)) =
            (1 / 2 : ℝ) * (u (T z) * partialDeriv ψ i (T z)) from fun z ↦ by dsimp [u']; ring]
          rw [integral_const_mul, hint_scale (fun w ↦ u w * partialDeriv ψ i w)]; ring
        have hr : ∫ z, g' z i * φ z =
            (2 : ℝ) ^ (n + 3) * ((1 / 2 : ℝ) * ∫ w, g w i * ψ w) := by
          have : ∀ z, g' z i * φ z = (1 / 2 : ℝ) * (g (T z) i * ψ (T z)) := fun z ↦ by
            dsimp [g', ψ, T, Tinv]; rw [show c + (2 : ℝ) • (-((1 / 2 : ℝ) • c) + (1 / 2 : ℝ) • z) =
              z by
              ext j; simp]; ring
          simp_rw [this]
          rw [integral_const_mul, hint_scale (fun w ↦ g w i * ψ w)]; ring
        rw [hl, hr, hu.1.weak_eq ψ hψ_c1 hψ_cs hψ_sub i]; ring }
  have hu'_sol : IsWeakEllipticSol (euclBall c (4 * Real.sqrt d)) A' u' g' :=
    ⟨hu'_w12, fun φ hφ hφ_cs hφ_sub ↦ by
      let ψ : (Fin (n + 3) → ℝ) → ℝ := fun w ↦ φ (Tinv w)
      have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hTi_c1
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image hT_cont)
          fun w hw ↦ ⟨Tinv w, subset_tsupport φ hw, hTT w⟩
      have hψ_sub : tsupport ψ ⊆ euclBall 0 (4 * Real.sqrt d) :=
        (closure_minimal (by intro w hw; exact ⟨Tinv w, subset_tsupport φ hw, hTT w⟩)
          (hφ_cs.isCompact.image hT_cont).isClosed).trans (by
            rintro _ ⟨z, hz, rfl⟩; exact hT_map' z (hφ_sub hz))
      have hgφ : ∀ z, gradVec φ z = (1 / 2 : ℝ) • gradVec ψ (T z) := fun z ↦ by
        ext i; dsimp [gradVec]
        have heq : φ = fun x ↦ ψ (T x) := funext fun x ↦ by
          dsimp [ψ, T, Tinv]; congr 1; ext j; simp
        rw [heq, partialDeriv_comp_affine _ hψ_c1 i z]
      have hrew : (fun z ↦ dotProduct (A' z *ᵥ g' z) (gradVec φ z)) =
          fun z ↦ (1 / 4 : ℝ) * dotProduct (A (T z) *ᵥ g (T z)) (gradVec ψ (T z)) :=
        funext fun z ↦ by
          dsimp [A', g']; rw [hgφ z, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul]; ring
      rw [hrew, integral_const_mul, hint_scale (fun w ↦ dotProduct (A w *ᵥ g w) (gradVec ψ w)),
        hu.2 ψ hψ_c1 hψ_cs hψ_sub, mul_zero, mul_zero]⟩
  have hres_k : ∀ k : ℕ,
      ∀ᵐ z ∂(volume.restrict (euclBall c (1 / 4))),
        ∀ᵐ w ∂(volume.restrict (euclBall c (1 / 4))),
          u' z + ((k : ℝ) + 1)⁻¹ ≤
            moserHarnackConstW12 (n + 3) lam Lam * (u' w + ((k : ℝ) + 1)⁻¹) := fun k ↦
    hcore A' u' g' (fun i j ↦ (hA_meas i j).comp hT_cont.measurable)
      (fun z hz ξ ↦ hA_ell (T z) (hT_map' z hz) ξ)
      (fun z hz ξ ↦ hA_bd (T z) (hT_map' z hz) ξ)
      hu'_sol
      (hqmp_Ω.ae hu_nn)
      ((k : ℝ) + 1)⁻¹ (by positivity)
  have hlim_c : ∀ᵐ z ∂(volume.restrict (euclBall c (1 / 4))),
      ∀ᵐ w ∂(volume.restrict (euclBall c (1 / 4))),
        u' z ≤ moserHarnackConstW12 (n + 3) lam Lam * u' w := by
    filter_upwards [ae_all_iff.mpr hres_k] with z hz
    filter_upwards [ae_all_iff.mpr hz] with w hw
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hl : Tendsto (fun k : ℕ ↦ u' z + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (u' z)) := by
      simpa using (tendsto_const_nhds (x := u' z)).add h0
    have hr : Tendsto (fun k : ℕ ↦
        moserHarnackConstW12 (n + 3) lam Lam * (u' w + ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (moserHarnackConstW12 (n + 3) lam Lam * u' w)) := by
      simpa using ((tendsto_const_nhds (x := u' w)).add h0).const_mul _
    exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hw)
  have hpull1 := hTi_qmp.ae (by
    filter_upwards [(ae_restrict_iff' (isOpen_euclBall c (1 / 4)).measurableSet).mp hlim_c]
      with z hz; exact hz)
  filter_upwards [ae_restrict_of_ae hpull1,
    self_mem_ae_restrict (isOpen_euclBall 0 (1 / 8)).measurableSet] with x hx hxB
  have hpull2 := hTi_qmp.ae (by
    filter_upwards [(ae_restrict_iff' (isOpen_euclBall c (1 / 4)).measurableSet).mp
      (hx (hTi_map x hxB))] with w hw; exact hw)
  filter_upwards [ae_restrict_of_ae hpull2,
    self_mem_ae_restrict (isOpen_euclBall 0 (1 / 8)).measurableSet] with y hy hyB
  have := hy (hTi_map y hyB)
  simpa only [u', Tinv, hTT] using this

end WeakMoserIteration

/-! ## Section 6: Affine Pullback, `d=2→3` Lift, Harnack, Liouville & `C^{0,α}` -/

section MainTheorems

/-- Pullback of a local weak elliptic solution along an affine dilation `T(y) = x₀ + s • y`
(`s > 0`). Preserves the ellipticity constants `(lam, Lam)` identically! -/
lemma isWeakEllipticSol_comp_affine {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g) (x₀ : Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    let T : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ x₀ + s • y
    IsWeakEllipticSol (T ⁻¹' Ω) (fun y ↦ A (T y)) (fun y ↦ u (T y)) (fun y ↦ s • g (T y)) := by
  intro T
  let Tinv : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ s⁻¹ • (x - x₀)
  have hTT : ∀ x, T (Tinv x) = x := fun x ↦ by dsimp [T, Tinv]; ext i; simp [hs.ne']
  have hTiT : ∀ y, Tinv (T y) = y := fun y ↦ by dsimp [T, Tinv]; ext i; simp [hs.ne']
  have hT_cont : Continuous T := continuous_const.add (continuous_id.const_smul s)
  have hTi_c1 : ContDiff ℝ 1 Tinv := (contDiff_id.sub contDiff_const).const_smul s⁻¹
  have hT_qmp : Measure.QuasiMeasurePreserving T volume volume := by
    have hsm : Measure.QuasiMeasurePreserving (fun y : Fin d → ℝ ↦ s • y) volume volume :=
      ⟨(continuous_const_smul _).measurable, Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ by
        rw [Measure.map_apply (continuous_const_smul _).measurable ht,
          Measure.addHaar_preimage_smul volume hs.ne' t, h0, mul_zero]⟩
    exact (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp hsm
  have hqmp_Ω : Measure.QuasiMeasurePreserving T (volume.restrict (T ⁻¹' Ω))
      (volume.restrict Ω) :=
    ⟨hT_cont.measurable, Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ by
      rw [Measure.map_apply hT_cont.measurable ht, Measure.restrict_apply (hT_cont.measurable ht)]
      rw [Measure.restrict_apply ht] at h0
      exact measure_mono_null (fun _ hy ↦ hy) (hT_qmp.preimage_null h0)⟩
  have hint_sc : ∀ f : (Fin d → ℝ) → ℝ, ∫ y, f (T y) = (s ^ d)⁻¹ * ∫ x, f x := fun f ↦ by
    change ∫ y, f (x₀ + s • y) = _
    rw [Measure.integral_comp_smul volume (fun z ↦ f (x₀ + z)) s,
      Module.finrank_fin_fun, smul_eq_mul, integral_add_left_eq_self f x₀]
    simp [abs_of_pos hs]
  have hmem_l2 : ∀ (f : (Fin d → ℝ) → ℝ) (K : Set (Fin d → ℝ)),
      K ⊆ T ⁻¹' Ω → IsCompact K → AEStronglyMeasurable f (volume.restrict Ω) →
      IntegrableOn (fun x ↦ (f x) ^ 2) (T '' K) volume →
      IntegrableOn (fun y ↦ (f (T y)) ^ 2) K volume := by
    intro f K hKΩ hK hfm hfi
    have hKT_sub : T '' K ⊆ Ω := by rintro _ ⟨y, hy, rfl⟩; exact hKΩ hy
    have hKT_m : MeasurableSet (T '' K) := (hK.image hT_cont).isClosed.measurableSet
    have hqmp_K : Measure.QuasiMeasurePreserving T (volume.restrict K)
        (volume.restrict (T '' K)) :=
      ⟨hT_cont.measurable, Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ by
        rw [Measure.map_apply hT_cont.measurable ht, Measure.restrict_apply (hT_cont.measurable ht)]
        rw [Measure.restrict_apply ht] at h0
        refine measure_mono_null ?_ (hT_qmp.preimage_null h0)
        intro y hy; exact ⟨hy.1, ⟨y, hy.2, rfl⟩⟩⟩
    have hm : AEStronglyMeasurable (fun y ↦ f (T y)) (volume.restrict K) :=
      (hfm.mono_set hKT_sub).comp_quasiMeasurePreserving hqmp_K
    have hpre : T ⁻¹' (T '' K) = K := Set.preimage_image_eq K fun a b hab ↦ by
      have := congrArg Tinv hab; rwa [hTiT, hTiT] at this
    have hlint : ∫⁻ y in K, ‖(f (T y)) ^ 2‖ₑ =
        ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ x in T '' K, ‖(f x) ^ 2‖ₑ := by
      rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator hKT_m]
      let gind : (Fin d → ℝ) → ℝ≥0∞ := (T '' K).indicator fun x ↦ ‖(f x) ^ 2‖ₑ
      have hind : (fun y ↦ K.indicator (fun y ↦ ‖(f (T y)) ^ 2‖ₑ) y) =
          fun y ↦ gind (T y) := funext fun y ↦ by
        by_cases hy : y ∈ K
        · simp [gind, hy, show T y ∈ T '' K from ⟨y, hy, rfl⟩]
        · have hn : T y ∉ T '' K := fun hm ↦ hy (by rw [← hpre]; exact hm)
          simp [gind, hy, hn]
      rw [hind]
      change ∫⁻ y, (fun z ↦ gind (x₀ + z)) (s • y) = _
      rw [lintegral_comp_smul' (fun z ↦ gind (x₀ + z)) hs.ne',
        lintegral_add_left_eq_self gind x₀]
      simp [gind, abs_of_pos hs, enorm_pow]
    exact ⟨hm.pow 2, by
      rw [HasFiniteIntegral, hlint]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi.hasFiniteIntegral⟩
  refine ⟨⟨hu.1.u_meas.comp_quasiMeasurePreserving hqmp_Ω,
    fun i ↦ ((hu.1.g_meas i).comp_quasiMeasurePreserving hqmp_Ω).const_mul s,
    fun K hKΩ hK ↦ hmem_l2 u K hKΩ hK hu.1.u_meas
      (hu.1.u_loc_l2 (T '' K) (by rintro _ ⟨y, hy, rfl⟩; exact hKΩ hy) (hK.image hT_cont)),
    fun i K hKΩ hK ↦ by
      have hi := hmem_l2 (fun x ↦ g x i) K hKΩ hK (hu.1.g_meas i)
        (hu.1.g_loc_l2 i (T '' K) (by rintro _ ⟨y, hy, rfl⟩; exact hKΩ hy) (hK.image hT_cont))
      have hc : IntegrableOn (fun x ↦ s ^ 2 * (g (T x) i) ^ 2) K volume := hi.const_mul (s ^ 2)
      simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using hc,
    fun φ hφ hφ_cs hφ_sub i ↦ ?_⟩,
    fun φ hφ hφ_cs hφ_sub ↦ ?_⟩
  · let ψ : (Fin d → ℝ) → ℝ := fun x ↦ φ (Tinv x)
    have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hTi_c1
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image hT_cont)
        fun x hx ↦ ⟨Tinv x, subset_tsupport φ hx, hTT x⟩
    have hψ_sub : tsupport ψ ⊆ Ω :=
      (closure_minimal (by intro x hx; exact ⟨Tinv x, subset_tsupport φ hx, hTT x⟩)
        (hφ_cs.isCompact.image hT_cont).isClosed).trans (by
          rintro _ ⟨y, hy, rfl⟩; exact hφ_sub hy)
    have hpd : ∀ y, partialDeriv φ i y = s * partialDeriv ψ i (T y) := fun y ↦ by
      have heq : φ = fun z ↦ ψ (x₀ + s • z) := funext fun z ↦ by
        dsimp [ψ]; rw [hTiT]
      rw [heq, partialDeriv_comp_affine x₀ hψ_c1 i y]
    have hl : ∫ y, u (T y) * partialDeriv φ i y =
        (s ^ d)⁻¹ * (s * ∫ x, u x * partialDeriv ψ i x) := by
      simp_rw [hpd, show ∀ y, u (T y) * (s * partialDeriv ψ i (T y)) =
        s * (u (T y) * partialDeriv ψ i (T y)) from fun _ ↦ by ring]
      rw [integral_const_mul, hint_sc (fun x ↦ u x * partialDeriv ψ i x)]; ring
    have hr : ∫ y, (s • g (T y)) i * φ y =
        (s ^ d)⁻¹ * (s * ∫ x, g x i * ψ x) := by
      have : ∀ y, (s • g (T y)) i * φ y = s * (g (T y) i * ψ (T y)) := fun y ↦ by
        dsimp only [ψ]; rw [hTiT]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [this]; rw [integral_const_mul, hint_sc (fun x ↦ g x i * ψ x)]; ring
    rw [hl, hr, hu.1.weak_eq ψ hψ_c1 hψ_cs hψ_sub i]; ring
  · let ψ : (Fin d → ℝ) → ℝ := fun x ↦ φ (Tinv x)
    have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hTi_c1
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image hT_cont)
        fun x hx ↦ ⟨Tinv x, subset_tsupport φ hx, hTT x⟩
    have hψ_sub : tsupport ψ ⊆ Ω :=
      (closure_minimal (by intro x hx; exact ⟨Tinv x, subset_tsupport φ hx, hTT x⟩)
        (hφ_cs.isCompact.image hT_cont).isClosed).trans (by
          rintro _ ⟨y, hy, rfl⟩; exact hφ_sub hy)
    have hgφ : ∀ y, gradVec φ y = s • gradVec ψ (T y) := fun y ↦ by
      ext i; dsimp [gradVec]
      have heq : φ = fun z ↦ ψ (x₀ + s • z) := funext fun z ↦ by dsimp [ψ]; rw [hTiT]
      rw [heq, partialDeriv_comp_affine x₀ hψ_c1 i y]
    have hrew : (fun y ↦ dotProduct (A (T y) *ᵥ (s • g (T y))) (gradVec φ y)) =
        fun y ↦ s ^ 2 * dotProduct (A (T y) *ᵥ g (T y)) (gradVec ψ (T y)) := funext fun y ↦ by
      rw [hgφ y, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]; ring
    rw [hrew, integral_const_mul]
    rw [hint_sc (fun x ↦ dotProduct (A x *ᵥ g x) (gradVec ψ x)),
        hu.2 ψ hψ_c1 hψ_cs hψ_sub, mul_zero, mul_zero]

/-- Scaled weak Moser Harnack inequality (`d = n + 3 ≥ 3`): from `euclBall x₀ (8 * √d * r)`
to `euclBall x₀ r`. -/
lemma moser_local_harnack_scaled_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam r : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hr : 0 < r)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r),
      ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r),
      ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r)) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r))),
      0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ r)),
      ∀ᵐ y ∂(volume.restrict (euclBall x₀ r)),
        u x ≤ moserHarnackConstW12 (n + 3) lam Lam * u y := by
  let s : ℝ := 8 * r
  have hs : 0 < s := by positivity
  let T : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun y ↦ x₀ + s • y
  let Tinv : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ) := fun x ↦ s⁻¹ • (x - x₀)
  have hTT : ∀ x, T (Tinv x) = x := fun x ↦ by dsimp [T, Tinv]; ext i; simp [hs.ne']
  have hT_map : ∀ y ∈ euclBall 0 (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)),
      T y ∈ euclBall x₀ (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r) := fun y hy ↦ by
    have : euclNormSq (T y - x₀) = s ^ 2 * euclNormSq y := by
      simpa [T] using euclNormSq_smul s y
    change euclNormSq (T y - x₀) < (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r) ^ 2
    rw [this]; dsimp [s]
    have hyn : euclNormSq y < (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)) ^ 2 := by
      simpa [euclBall, sub_zero] using hy
    calc (8 * r) ^ 2 * euclNormSq y
        < (8 * r) ^ 2 * (4 * Real.sqrt ((n + 3 : ℕ) : ℝ)) ^ 2 :=
          mul_lt_mul_of_pos_left hyn (by positivity)
      _ = (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r) ^ 2 := by ring
  have hTi_map : ∀ x ∈ euclBall x₀ r, Tinv x ∈ euclBall 0 (1 / 8) := fun x hx ↦ by
    have : euclNormSq (Tinv x - 0) = s⁻¹ ^ 2 * euclNormSq (x - x₀) := by
      simpa [Tinv, sub_zero] using euclNormSq_smul s⁻¹ (x - x₀)
    change euclNormSq (Tinv x - 0) < (1 / 8 : ℝ) ^ 2
    rw [this]; have := show euclNormSq (x - x₀) < r ^ 2 from hx
    have : s⁻¹ ^ 2 * r ^ 2 = (1 / 8 : ℝ) ^ 2 := by dsimp [s]; field_simp [hr.ne']
    nlinarith
  have hT_qmp : Measure.QuasiMeasurePreserving T
      (volume.restrict (euclBall 0 (4 * Real.sqrt ((n + 3 : ℕ) : ℝ))))
      (volume.restrict (euclBall x₀ (32 * Real.sqrt ((n + 3 : ℕ) : ℝ) * r))) :=
    ⟨(continuous_const.add (continuous_id.const_smul s)).measurable,
      Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ by
        have hsm : Measure.QuasiMeasurePreserving T volume volume :=
          (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
            ⟨(continuous_const_smul s).measurable, Measure.AbsolutelyContinuous.mk fun q hq hq0 ↦ by
              rw [Measure.map_apply (continuous_const_smul s).measurable hq,
                Measure.addHaar_preimage_smul volume hs.ne' q, hq0, mul_zero]⟩
        rw [Measure.map_apply hsm.measurable ht, Measure.restrict_apply (hsm.measurable ht)]
        rw [Measure.restrict_apply ht] at h0
        exact measure_mono_null (by intro y hy; exact ⟨hy.1, hT_map y hy.2⟩) (hsm.preimage_null h0)⟩
  have hTi_qmp : Measure.QuasiMeasurePreserving Tinv
      (volume.restrict (euclBall x₀ r)) (volume.restrict (euclBall 0 (1 / 8))) :=
    ⟨((continuous_id.sub continuous_const).const_smul s⁻¹).measurable,
      Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ by
        have hsm : Measure.QuasiMeasurePreserving Tinv volume volume :=
          ⟨((continuous_id.sub continuous_const).const_smul s⁻¹).measurable,
            Measure.AbsolutelyContinuous.mk fun q hq hq0 ↦ by
              have hm_t : Measurable (fun x : Fin (n + 3) → ℝ ↦ s⁻¹ • (x - x₀)) :=
                ((continuous_id.sub continuous_const).const_smul s⁻¹).measurable
              change (Measure.map (fun x ↦ s⁻¹ • (x - x₀)) volume) q = 0
              rw [Measure.map_apply hm_t hq,
                show (fun x ↦ s⁻¹ • (x - x₀)) ⁻¹' q =
                  (fun x ↦ x - x₀) ⁻¹' ((fun y ↦ s⁻¹ • y) ⁻¹' q) from rfl,
                (measurePreserving_sub_right volume x₀).measure_preimage
                  ((continuous_const_smul s⁻¹).measurable hq).nullMeasurableSet,
                Measure.addHaar_preimage_smul volume (inv_ne_zero hs.ne') q, hq0, mul_zero]⟩
        rw [Measure.map_apply hsm.measurable ht, Measure.restrict_apply (hsm.measurable ht)]
        rw [Measure.restrict_apply ht] at h0
        exact measure_mono_null (by intro x hx; exact ⟨hx.1, hTi_map x hx.2⟩)
          (hsm.preimage_null h0)⟩
  have hsol' := (isWeakEllipticSol_comp_affine hu x₀ hs).mono hT_map
  have hunit := moser_harnack_unit_w12_d3 hlam hLam
    (fun i j ↦ (hA_meas i j).comp (continuous_const.add (continuous_id.const_smul s)).measurable)
    (fun y hy ξ ↦ hA_ell (T y) (hT_map y hy) ξ)
    (fun y hy ξ ↦ hA_bd (T y) (hT_map y hy) ξ)
    hsol' (hT_qmp.ae hu_nn)
  filter_upwards [hTi_qmp.ae hunit] with x hx
  filter_upwards [hTi_qmp.ae hx] with y hy
  simpa only [T, hTT] using hy

/-- **Local Moser Harnack inequality (`d = n + 3 ≥ 3`, Gilbarg–Trudinger Theorem 8.20)**:
for any weak solution `u ∈ W^{1,2}_loc(B_{4R}(x₀))` with `u ≥ 0` a.e. on `B_{4R}(x₀)` and
local measurable uniformly elliptic `A` on `B_{4R}(x₀)`:
`∀ᵐ x ∈ B_R(x₀), ∀ᵐ y ∈ B_R(x₀), u x ≤ moserLocalHarnackConst (n + 3) lam Lam * u y`!
Proved by straight-line chaining of `moser_local_harnack_scaled_d3` + countable `ℚ^d` cover. -/
theorem moser_local_harnack_ball_d3 {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ (4 * R), ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ (4 * R), ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ} {g : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ (4 * R)) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (4 * R))), 0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ R)),
      ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
        u x ≤ moserLocalHarnackConst (n + 3) lam Lam * u y := by
  let d : ℝ := ((n + 3 : ℕ) : ℝ)
  let r : ℝ := R / (16 * Real.sqrt d)
  let K : ℕ := Nat.ceil (16 * Real.sqrt d)
  let C_H : ℝ := moserHarnackConstW12 (n + 3) lam Lam
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hCH_gt1 : 1 < C_H := moserHarnackConstW12_gt_one (by omega) hlam
    (elliptic_lam_le_Lam_on (by omega) ⟨x₀, center_mem_euclBall x₀ (by positivity)⟩
      hLam.le hA_ell hA_bd)
  have hCH_pos : 0 < C_H := by linarith
  have h8r_eq : 32 * Real.sqrt d * r = 2 * R := by dsimp [r]; field_simp [hsd_pos.ne']; ring
  -- Local Harnack on ANY ball `B_r(z)` with `z ∈ B_R(x₀)` (since `B_{2R}(z) ⊆ B_{3R}(x₀) ⊆
  -- B_{4R}(x₀)`).
  have hball_z : ∀ z ∈ euclBall x₀ R,
      ∀ᵐ x ∂(volume.restrict (euclBall z r)),
        ∀ᵐ y ∂(volume.restrict (euclBall z r)),
          u x ≤ C_H * u y := fun z hz ↦ by
    have hsub : euclBall z (32 * Real.sqrt d * r) ⊆ euclBall x₀ (4 * R) := by
      rw [h8r_eq]; exact euclBall_subset_of_triangle (by linarith) hR (by linarith) hz
    exact moser_local_harnack_scaled_d3 z hlam hLam hr_pos hA_meas
      (fun x hx ξ ↦ hA_ell x (hsub hx) ξ) (fun x hx ξ ↦ hA_bd x (hsub hx) ξ)
      (hu.mono hsub) (ae_restrict_of_ae_restrict_of_subset hsub hu_nn)
  -- Chain `K` steps along the straight line from any `z ∈ B_R(x₀)` to `x₀`.
  have hchain : ∀ z ∈ euclBall x₀ R,
      essSupOn u (euclBall z r) ≤ C_H ^ (K + 1) * essInfOn u (euclBall x₀ r) ∧
      essSupOn u (euclBall x₀ r) ≤ C_H ^ (K + 1) * essInfOn u (euclBall z r) := by
    intro z hz
    have hK_ge : 16 * Real.sqrt d ≤ (K : ℝ) := Nat.le_ceil _
    have hK_pos : 0 < K := by
      by_contra h0; push Not at h0
      have : K = 0 := by omega
      rw [this] at hK_ge; simp at hK_ge; linarith
    let w : ℕ → Fin (n + 3) → ℝ := fun k ↦ x₀ + ((k : ℝ) / (K : ℝ)) • (z - x₀)
    have hw_in : ∀ k ≤ K, w k ∈ euclBall x₀ R := fun k hk ↦ by
      have ht0 : 0 ≤ (k : ℝ) / (K : ℝ) := by positivity
      have ht1 : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      have : euclNormSq (w k - x₀) = ((k : ℝ) / (K : ℝ)) ^ 2 * euclNormSq (z - x₀) := by
        simpa [w] using euclNormSq_smul ((k : ℝ) / (K : ℝ)) (z - x₀)
      change euclNormSq (w k - x₀) < R ^ 2
      rw [this]
      calc ((k : ℝ) / (K : ℝ)) ^ 2 * euclNormSq (z - x₀)
          ≤ 1 * euclNormSq (z - x₀) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (euclNormSq_nonneg _)
        _ < R ^ 2 := by simpa using (show euclNormSq (z - x₀) < R ^ 2 from hz)
    have hw_step : ∀ k < K, Real.sqrt (euclNormSq (w (k + 1) - w k)) < r := fun k _ ↦ by
      have heq : w (k + 1) - w k = ((K : ℝ)⁻¹) • (z - x₀) := by
        dsimp [w]; ext i; simp [Nat.cast_add]; field_simp [(by positivity : (0 : ℝ) < K).ne']; ring
      rw [heq, euclNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hzd : Real.sqrt (euclNormSq (z - x₀)) < R := (Real.sqrt_lt' hR).mpr hz
      calc (K : ℝ)⁻¹ * Real.sqrt (euclNormSq (z - x₀))
          < (K : ℝ)⁻¹ * R := mul_lt_mul_of_pos_left hzd (by positivity)
        _ = R / (K : ℝ) := by rw [div_eq_inv_mul]
        _ ≤ R / (16 * Real.sqrt d) := div_le_div_of_nonneg_left hR.le (by positivity) hK_ge
    have hM_fin : ∀ k ≤ K, ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (euclBall (w k) r)), u x ≤ M :=
      fun k hk ↦ by
        have hsub : euclBall (w k) (2 * r) ⊆ euclBall x₀ (4 * R) :=
          euclBall_subset_of_triangle (by positivity) hR (by
            have : 2 * r ≤ R := by
              have h1 : 1 ≤ Real.sqrt d := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp [d]; push_cast; linarith)
              have heq : 2 * r = R / (8 * Real.sqrt d) := by dsimp [r]; ring
              rw [heq]; exact div_le_self hR.le (by linarith)
            linarith) (hw_in k hk)
        obtain ⟨M, _, hM⟩ := weak_sol_locally_bounded_d3 (w k) hlam hLam hr_pos (by linarith)
          hA_meas (fun x hx ξ ↦ hA_ell x (hsub hx) ξ) (fun x hx ξ ↦ hA_bd x (hsub hx) ξ)
          (hu.mono hsub)
        exact ⟨M, hM.mono fun x hx ↦ (le_abs_self _).trans hx⟩
    have hm_fin : ∀ k ≤ K, ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict (euclBall (w k) r)), m ≤ u x :=
      fun k hk ↦ ⟨0, ae_restrict_of_ae_restrict_of_subset
        (euclBall_subset_of_triangle hr_pos hR (by
          have : r ≤ R := by
            dsimp [r]; exact div_le_self hR.le (by
              have : 1 ≤ Real.sqrt d := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp [d]; push_cast; linarith)
              linarith)
          linarith) (hw_in k hk)) hu_nn⟩
    have hMm : ∀ k ≤ K, essSupOn u (euclBall (w k) r) ≤ C_H * essInfOn u (euclBall (w k) r) :=
      fun k hk ↦ by
        have hb := hball_z (w k) (hw_in k hk)
        have hpos := volume_euclBall_pos (w k) hr_pos
        have h1 : ∀ᵐ x ∂(volume.restrict (euclBall (w k) r)),
            u x ≤ C_H * essInfOn u (euclBall (w k) r) := by
          filter_upwards [hb] with x hx
          have hlow : u x / C_H ≤ essInfOn u (euclBall (w k) r) :=
            le_essInfOn_of_ae (hM_fin k hk) hpos
              (hx.mono fun y hy ↦ (div_le_iff₀ hCH_pos).mpr (by linarith [hy]))
          have h' := (div_le_iff₀ hCH_pos).mp hlow; linarith
        exact essSupOn_le_of_ae (hm_fin k hk) hpos h1
    have hoverlap : ∀ k < K,
        essInfOn u (euclBall (w (k + 1)) r) ≤ essSupOn u (euclBall (w k) r) ∧
        essInfOn u (euclBall (w k) r) ≤ essSupOn u (euclBall (w (k + 1)) r) := fun k hk ↦ by
      let mid : Fin (n + 3) → ℝ := (1 / 2 : ℝ) • (w k + w (k + 1))
      have hd_step := hw_step k hk
      have hsq : euclNormSq (w (k + 1) - w k) < r ^ 2 := by
        have := pow_lt_pow_left₀ hd_step (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
      have hm1 : mid ∈ euclBall (w k) r := by
        have : euclNormSq (mid - w k) = (1 / 2 : ℝ) ^ 2 * euclNormSq (w (k + 1) - w k) := by
          rw [show mid - w k = (1 / 2 : ℝ) • (w (k + 1) - w k) by dsimp [mid]; ext i; simp; ring,
            euclNormSq_smul]
        change euclNormSq (mid - w k) < r ^ 2; rw [this]; nlinarith
      have hm2 : mid ∈ euclBall (w (k + 1)) r := by
        have : euclNormSq (mid - w (k + 1)) = (1 / 2 : ℝ) ^ 2 * euclNormSq (w (k + 1) - w k) := by
          rw [show mid - w (k + 1) = (-(1 / 2 : ℝ)) • (w (k + 1) - w k) by
            dsimp [mid]; ext i; simp; ring, euclNormSq_smul]; ring
        change euclNormSq (mid - w (k + 1)) < r ^ 2; rw [this]; nlinarith
      let U := euclBall (w k) r ∩ euclBall (w (k + 1)) r
      have hU_pos : 0 < volume U :=
        ((isOpen_euclBall _ _).inter (isOpen_euclBall _ _)).measure_pos volume ⟨mid, hm1, hm2⟩
      constructor
      · by_contra hgt; push Not at hgt
        have hf : ∀ᵐ y ∂(volume.restrict U), False := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
              (ae_le_essSupOn (hM_fin k hk.le) (volume_euclBall_pos _ hr_pos)),
            ae_restrict_of_ae_restrict_of_subset inter_subset_right
              (essInfOn_le_ae (hm_fin (k + 1) hk) (volume_euclBall_pos _ hr_pos))] with y h1 h2
          linarith
        exact hU_pos.ne' (by simpa using hf)
      · by_contra hgt; push Not at hgt
        have hf : ∀ᵐ y ∂(volume.restrict U), False := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
              (ae_le_essSupOn (hM_fin (k + 1) hk) (volume_euclBall_pos _ hr_pos)),
            ae_restrict_of_ae_restrict_of_subset inter_subset_left
              (essInfOn_le_ae (hm_fin k hk.le) (volume_euclBall_pos _ hr_pos))] with y h1 h2
          linarith
        exact hU_pos.ne' (by simpa using hf)
    have hind_up : ∀ k ≤ K, essSupOn u (euclBall (w k) r) ≤
        C_H ^ (k + 1) * essInfOn u (euclBall (w 0) r) := by
      intro k; induction k with
      | zero => intro hk; simpa using hMm 0 hk
      | succ k ih =>
        intro hk
        calc essSupOn u (euclBall (w (k + 1)) r)
            ≤ C_H * essInfOn u (euclBall (w (k + 1)) r) := hMm (k + 1) hk
          _ ≤ C_H * essSupOn u (euclBall (w k) r) :=
              mul_le_mul_of_nonneg_left (hoverlap k hk).1 hCH_pos.le
          _ ≤ C_H * (C_H ^ (k + 1) * essInfOn u (euclBall (w 0) r)) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) hCH_pos.le
          _ = C_H ^ (k + 2) * essInfOn u (euclBall (w 0) r) := by rw [pow_succ']; ring
    have hind_dn : ∀ k ≤ K, essSupOn u (euclBall (w 0) r) ≤
        C_H ^ (k + 1) * essInfOn u (euclBall (w k) r) := by
      intro k; induction k with
      | zero => intro hk; simpa using hMm 0 hk
      | succ k ih =>
        intro hk
        calc essSupOn u (euclBall (w 0) r)
            ≤ C_H ^ (k + 1) * essInfOn u (euclBall (w k) r) := ih (by omega)
          _ ≤ C_H ^ (k + 1) * essSupOn u (euclBall (w (k + 1)) r) :=
              mul_le_mul_of_nonneg_left (hoverlap k hk).2 (by positivity)
          _ ≤ C_H ^ (k + 1) * (C_H * essInfOn u (euclBall (w (k + 1)) r)) :=
              mul_le_mul_of_nonneg_left (hMm (k + 1) hk) (by positivity)
          _ = C_H ^ (k + 2) * essInfOn u (euclBall (w (k + 1)) r) := by rw [pow_succ]; ring
    have hw0 : w 0 = x₀ := by dsimp [w]; simp
    have hwK : w K = z := by dsimp [w]; simp [hK_pos.ne']
    have h1 := hind_up K le_rfl; have h2 := hind_dn K le_rfl
    rw [hw0, hwK] at h1 h2; exact ⟨h1, h2⟩
  -- Cover `euclBall x₀ R` by the countable family of rational balls `B_r(q)` with `q ∈ B_R(x₀) ∩
  -- ℚ^d`.
  let Q : Set (Fin (n + 3) → ℚ) := {q | (fun i ↦ (q i : ℝ)) ∈ euclBall x₀ R}
  have hQ_cov : euclBall x₀ R ⊆ ⋃ q ∈ Q, euclBall (fun i ↦ (q i : ℝ)) r := fun x hx ↦ by
    have hδ : 0 < min (r / Real.sqrt d) ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d) :=
      lt_min (by positivity) (div_pos (sub_pos.mpr ((Real.sqrt_lt' hR).mpr hx)) hsd_pos)
    have hrat : ∀ i : Fin (n + 3), ∃ qi : ℚ,
        |(qi : ℝ) - x i| < min (r / Real.sqrt d)
          ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d) := fun i ↦ by
      obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show x i - min (r / Real.sqrt d)
        ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d) <
        x i + min (r / Real.sqrt d) ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d)
        by linarith)
      exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hrat
    have hd_qx : Real.sqrt (euclNormSq ((fun i ↦ (q i : ℝ)) - x)) <
        min r (R - Real.sqrt (euclNormSq (x - x₀))) := by
      have hsq : euclNormSq ((fun i ↦ (q i : ℝ)) - x) <
          d * (min (r / Real.sqrt d) ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d)) ^ 2 :=
        (Finset.sum_lt_sum_of_nonempty
          (g := fun _ : Fin (n + 3) ↦
            (min (r / Real.sqrt d) ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d)) ^ 2)
          Finset.univ_nonempty fun i _ ↦ by
            have := hq i
            dsimp only [Pi.sub_apply]
            rw [← sq_abs ((q i : ℝ) - x i)]
            exact pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero).trans_eq (by simp [d])
      have hrt := Real.sqrt_lt_sqrt (euclNormSq_nonneg _) hsq
      rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hδ.le] at hrt
      refine hrt.trans_le ?_
      refine le_min ?_ ?_
      · calc Real.sqrt d * min (r / Real.sqrt d) _ ≤ Real.sqrt d * (r / Real.sqrt d) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hsd_pos.le
          _ = r := mul_div_cancel₀ r hsd_pos.ne'
      · calc Real.sqrt d * min _ ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d)
            ≤ Real.sqrt d * ((R - Real.sqrt (euclNormSq (x - x₀))) / Real.sqrt d) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hsd_pos.le
          _ = R - Real.sqrt (euclNormSq (x - x₀)) := mul_div_cancel₀ _ hsd_pos.ne'
    refine Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩
    · change euclNormSq ((fun i ↦ (q i : ℝ)) - x₀) < R ^ 2
      have htri : Real.sqrt (euclNormSq ((fun i ↦ (q i : ℝ)) - x₀)) < R :=
        (euclNormSq_sub_le_sq_add x (fun i ↦ (q i : ℝ)) x₀).trans_lt
          (by linarith [min_le_right r (R - Real.sqrt (euclNormSq (x - x₀)))])
      have := pow_lt_pow_left₀ htri (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
    · change euclNormSq (x - fun i ↦ (q i : ℝ)) < r ^ 2
      have hsym : euclNormSq (x - fun i ↦ (q i : ℝ)) = euclNormSq ((fun i ↦ (q i : ℝ)) - x) := by
        have : x - (fun i ↦ (q i : ℝ)) = -((fun i ↦ (q i : ℝ)) - x) := by abel
        rw [this, euclNormSq_neg]
      rw [hsym]
      have := pow_lt_pow_left₀ (lt_of_lt_of_le hd_qx (min_le_left _ _)) (Real.sqrt_nonneg _)
        two_ne_zero
      rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
  have hM_z_fin : ∀ z ∈ euclBall x₀ R, ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (euclBall z r)), u x ≤ M :=
    fun z hz ↦ by
      have hsub := euclBall_subset_of_triangle (by positivity : 0 < 2 * r) hR (by
        have : 2 * r ≤ R := by
          have h1 : 1 ≤ Real.sqrt d := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp [d]; push_cast; linarith)
          have heq : 2 * r = R / (8 * Real.sqrt d) := by dsimp [r]; ring
          rw [heq]; exact div_le_self hR.le (by linarith)
        linarith : 2 * r + R ≤ 4 * R) hz
      obtain ⟨M, _, hM⟩ := weak_sol_locally_bounded_d3 z hlam hLam hr_pos (by linarith)
        hA_meas (fun x hx ξ ↦ hA_ell x (hsub hx) ξ) (fun x hx ξ ↦
          hA_bd x (hsub hx) ξ) (hu.mono hsub)
      exact ⟨M, hM.mono fun x hx ↦ (le_abs_self _).trans hx⟩
  have hm_z_fin : ∀ z ∈ euclBall x₀ R, ∃ m : ℝ, ∀ᵐ x ∂(volume.restrict (euclBall z r)), m ≤ u x :=
    fun z hz ↦ ⟨0, ae_restrict_of_ae_restrict_of_subset
      (euclBall_subset_of_triangle hr_pos hR (by
        have : r ≤ R := by
          dsimp [r]; exact div_le_self hR.le (by
            have : 1 ≤ Real.sqrt d := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp [d]; push_cast; linarith)
            linarith)
        linarith) hz) hu_nn⟩
  have hM0_fin := hM_z_fin x₀ (center_mem_euclBall x₀ hR)
  have hm0_fin := hm_z_fin x₀ (center_mem_euclBall x₀ hR)
  have hup_all : ∀ᵐ x ∂(volume.restrict (euclBall x₀ R)),
      u x ≤ C_H ^ (K + 1) * essInfOn u (euclBall x₀ r) := by
    have hq : ∀ q ∈ Q, ∀ᵐ x ∂(volume.restrict (euclBall (fun i ↦ (q i : ℝ)) r)),
        u x ≤ C_H ^ (K + 1) * essInfOn u (euclBall x₀ r) := fun q hq ↦
      (ae_le_essSupOn (hM_z_fin _ hq) (volume_euclBall_pos _ hr_pos)).mono fun x hx ↦
        hx.trans (hchain _ hq).1
    have hnull : volume (euclBall x₀ R ∩
        {x | ¬ u x ≤ C_H ^ (K + 1) * essInfOn u (euclBall x₀ r)}) = 0 := by
      refine measure_mono_null (t := ⋃ q ∈ Q,
          euclBall (fun i ↦ (q i : ℝ)) r ∩
            {x | ¬ u x ≤ C_H ^ (K + 1) * essInfOn u (euclBall x₀ r)})
        (fun x hx ↦ ?_) ((measure_biUnion_null_iff (Set.to_countable Q)).mpr fun q hqQ ↦ ?_)
      · obtain ⟨q, hqQ, hxq⟩ := Set.mem_iUnion₂.mp (hQ_cov hx.1)
        exact Set.mem_iUnion₂.mpr ⟨q, hqQ, hxq, hx.2⟩
      · have h := hq q hqQ
        rw [ae_restrict_iff' (isOpen_euclBall _ _).measurableSet, ae_iff] at h
        convert h using 1; congr 1; ext a; simp [Set.inter_def, not_imp]
    exact (ae_restrict_iff' (isOpen_euclBall x₀ R).measurableSet).mpr
      (ae_iff.mpr (by simpa [Set.inter_def, not_imp, and_comm] using hnull))
  have hdn_all : ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
      essSupOn u (euclBall x₀ r) ≤ C_H ^ (K + 1) * u y := by
    have hq : ∀ q ∈ Q, ∀ᵐ y ∂(volume.restrict (euclBall (fun i ↦ (q i : ℝ)) r)),
        essSupOn u (euclBall x₀ r) ≤ C_H ^ (K + 1) * u y := fun q hq ↦
      (essInfOn_le_ae (hm_z_fin _ hq) (volume_euclBall_pos _ hr_pos)).mono fun y hy ↦
        (hchain _ hq).2.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    have hnull : volume (euclBall x₀ R ∩
        {y | ¬ essSupOn u (euclBall x₀ r) ≤ C_H ^ (K + 1) * u y}) = 0 := by
      refine measure_mono_null (t := ⋃ q ∈ Q,
          euclBall (fun i ↦ (q i : ℝ)) r ∩
            {y | ¬ essSupOn u (euclBall x₀ r) ≤ C_H ^ (K + 1) * u y})
        (fun y hy ↦ ?_) ((measure_biUnion_null_iff (Set.to_countable Q)).mpr fun q hqQ ↦ ?_)
      · obtain ⟨q, hqQ, hyq⟩ := Set.mem_iUnion₂.mp (hQ_cov hy.1)
        exact Set.mem_iUnion₂.mpr ⟨q, hqQ, show _ ∧ _ from ⟨hyq, hy.2⟩⟩
      · have h := hq q hqQ
        rw [ae_restrict_iff' (isOpen_euclBall _ _).measurableSet, ae_iff] at h
        convert h using 1; congr 1; ext a; simp [Set.inter_def, not_imp]
    exact (ae_restrict_iff' (isOpen_euclBall x₀ R).measurableSet).mpr
      (ae_iff.mpr (by simpa [Set.inter_def, not_imp, and_comm] using hnull))
  have hle0 : essInfOn u (euclBall x₀ r) ≤ essSupOn u (euclBall x₀ r) :=
    essInfOn_le_essSupOn hM0_fin hm0_fin (volume_euclBall_pos x₀ hr_pos)
  filter_upwards [hup_all] with x hx
  filter_upwards [hdn_all] with y hy
  unfold moserLocalHarnackConst
  rw [show max (n + 3) 3 = n + 3 from max_eq_left (by omega)]
  change u x ≤ C_H ^ (2 * K + 2) * u y
  calc u x ≤ C_H ^ (K + 1) * essInfOn u (euclBall x₀ r) := hx
    _ ≤ C_H ^ (K + 1) * essSupOn u (euclBall x₀ r) :=
        mul_le_mul_of_nonneg_left hle0 (by positivity)
    _ ≤ C_H ^ (K + 1) * (C_H ^ (K + 1) * u y) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ = C_H ^ (2 * K + 2) * u y := by rw [← mul_assoc, ← pow_add]; ring_nf

/-! ### Dummy-variable lift from `d = 2` to `d = 3` -/

/-- Projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` from `ℝ³` to `ℝ²`. -/
def proj2 (x : Fin 3 → ℝ) : Fin 2 → ℝ := fun i ↦ x i.castSucc

/-- Block-diagonal lift of a `2 × 2` elliptic matrix `A` to `3 × 3`: `A ⊕ lam • I₁`. -/
def liftMat23 (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  fun x i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then A (proj2 x) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val = 2 then lam else 0

/-- Lift of a function `u : ℝ² → ℝ` to `ℝ³` independent of the third coordinate. -/
def liftFun23 (u : (Fin 2 → ℝ) → ℝ) : (Fin 3 → ℝ) → ℝ := fun x ↦ u (proj2 x)

/-- Lift of a gradient field `g : ℝ² → ℝ²` to `ℝ³` with zero third component. -/
def liftGrad23 (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun x i ↦ if hi : i.val < 2 then g (proj2 x) ⟨i.val, hi⟩ else 0

lemma liftMat23_measurable {A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hA : ∀ i j, Measurable (fun y ↦ A y i j)) (i j : Fin 3) :
    Measurable (fun x ↦ liftMat23 A lam x i j) := by
  have hp : Measurable (proj2 : (Fin 3 → ℝ) → (Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
  unfold liftMat23
  split_ifs with hi hj h2
  · exact (hA ⟨i.val, hi⟩ ⟨j.val, hj⟩).comp hp
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

lemma liftMat23_ell {Ω : Set (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hA_ell : ∀ y ∈ Ω, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A y *ᵥ ξ) ξ) :
    ∀ x ∈ proj2 ⁻¹' Ω, ∀ ξ : Fin 3 → ℝ,
      lam * euclNormSq ξ ≤ dotProduct (liftMat23 A lam x *ᵥ ξ) ξ := by
  intro x hx ξ
  let ξ' : Fin 2 → ℝ := proj2 ξ
  have hdot : dotProduct (liftMat23 A lam x *ᵥ ξ) ξ =
      dotProduct (A (proj2 x) *ᵥ ξ') ξ' + lam * ξ 2 ^ 2 := by
    unfold dotProduct Matrix.mulVec liftMat23
    simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Fin.val_two, show 0 < 2 by omega, show 1 < 2 by omega, show ¬(2 < 2) by omega,
      ↓reduceDIte, ↓reduceIte]
    dsimp [ξ', proj2]; ring
  have hnorm : euclNormSq ξ = euclNormSq ξ' + ξ 2 ^ 2 := by
    unfold euclNormSq; rw [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [ξ', proj2]
  rw [hdot, hnorm]; linarith [hA_ell (proj2 x) hx ξ']

lemma liftMat23_bd {Ω : Set (Fin 2 → ℝ)}
    {A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ Lam)
    (hA_bd : ∀ y ∈ Ω, ∀ ξ, euclNormSq (A y *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ) :
    ∀ x ∈ proj2 ⁻¹' Ω, ∀ ξ : Fin 3 → ℝ,
      euclNormSq (liftMat23 A lam x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ := by
  intro x hx ξ
  let ξ' : Fin 2 → ℝ := proj2 ξ
  have heq : euclNormSq (liftMat23 A lam x *ᵥ ξ) =
      euclNormSq (A (proj2 x) *ᵥ ξ') + lam ^ 2 * ξ 2 ^ 2 := by
    unfold euclNormSq Matrix.mulVec dotProduct liftMat23
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Fin.val_two, show 0 < 2 by omega, show 1 < 2 by omega, show ¬(2 < 2) by omega,
      ↓reduceDIte, ↓reduceIte, Fin.isValue]
    dsimp [ξ', proj2]; ring
  have hnorm : euclNormSq ξ = euclNormSq ξ' + ξ 2 ^ 2 := by
    unfold euclNormSq; rw [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [ξ', proj2]
  rw [heq, hnorm]
  have h1 := hA_bd (proj2 x) hx ξ'
  have h2 : lam ^ 2 * ξ 2 ^ 2 ≤ Lam ^ 2 * ξ 2 ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_nn hlam_le 2) (sq_nonneg _)
  linarith

/-- Measure-preserving equivalence `ℝ³ ≃ᵐ ℝ² × ℝ` splitting off the third coordinate. -/
def equiv32 : (Fin 3 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).trans
    (MeasurableEquiv.prodComm)

lemma volume_preserving_equiv32 : MeasurePreserving equiv32 volume (volume.prod volume) :=
  (Measure.measurePreserving_swap).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3))

lemma equiv32_symm_proj2 (y : Fin 2 → ℝ) (t : ℝ) : proj2 (equiv32.symm (y, t)) = y := by
  ext i; fin_cases i <;>
    simp [proj2, equiv32, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
      Fin.insertNth, Fin.succAboveCases, Fin.succAbove] <;> rfl

lemma equiv32_symm_last (y : Fin 2 → ℝ) (t : ℝ) : (equiv32.symm (y, t)) 2 = t := by
  simp [equiv32, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
    Fin.insertNth, Fin.succAboveCases]; rfl

lemma isWeakEllipticSol_lift23 {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    {u : (Fin 2 → ℝ) → ℝ} {g : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : IsWeakEllipticSol Ω A u g) :
    IsWeakEllipticSol (proj2 ⁻¹' Ω) (liftMat23 A lam) (liftFun23 u) (liftGrad23 g) := by
  have hp_cont : Continuous proj2 := continuous_pi fun i ↦ continuous_apply _
  have hs_cont : Continuous (equiv32.symm : (Fin 2 → ℝ) × ℝ → Fin 3 → ℝ) :=
    continuous_pi fun k ↦ by
      fin_cases k
      · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
      · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
      · exact continuous_snd
  have hqmp : Measure.QuasiMeasurePreserving proj2 (volume.restrict (proj2 ⁻¹' Ω))
      (volume.restrict Ω) :=
    ⟨hp_cont.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.map_apply hp_cont.measurable hs, Measure.restrict_apply (hp_cont.measurable hs)]
      rw [Measure.restrict_apply hs] at h0
      have hpre : volume (proj2 ⁻¹' (s ∩ Ω)) = 0 := by
        rw [← volume_preserving_equiv32.symm.measure_preimage
          (hp_cont.measurable (hs.inter hΩ.measurableSet)).nullMeasurableSet]
        have : equiv32.symm ⁻¹' (proj2 ⁻¹' (s ∩ Ω)) = (s ∩ Ω) ×ˢ Set.univ := by
          ext ⟨y, t⟩; simp [equiv32_symm_proj2]
        rw [this, Measure.prod_prod, h0, zero_mul]
      exact measure_mono_null (by intro x hx; exact ⟨hx.1, hx.2⟩) hpre⟩
  have hqmp_ind : ∀ (f : (Fin 2 → ℝ) → ℝ) (K2 : Set (Fin 2 → ℝ)),
      K2 ⊆ Ω → MeasurableSet K2 → AEStronglyMeasurable f (volume.restrict Ω) →
      AEStronglyMeasurable (fun p : (Fin 2 → ℝ) × ℝ ↦ K2.indicator f p.1) (volume.prod volume) :=
    fun f K2 hK2Ω hK2m hfm ↦ by
      have hf_vol : AEStronglyMeasurable (K2.indicator f) volume :=
        (aestronglyMeasurable_indicator_iff hK2m).mpr (hfm.mono_set hK2Ω)
      exact hf_vol.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hint_prod_mul : ∀ (f : (Fin 2 → ℝ) → ℝ) (h : (Fin 3 → ℝ) → ℝ),
      AEStronglyMeasurable f (volume.restrict Ω) →
      (∀ K2 ⊆ Ω, IsCompact K2 → IntegrableOn f K2 volume) →
      Continuous h → HasCompactSupport h → tsupport h ⊆ proj2 ⁻¹' Ω →
      Integrable (fun p : (Fin 2 → ℝ) × ℝ ↦ f p.1 * h (equiv32.symm p)) (volume.prod volume) := by
    intro f h hfm hf_l1 hh hhc hhs
    have hK := hhc.isCompact
    have hK2 : IsCompact (proj2 '' tsupport h) := hK.image hp_cont
    have hK2Ω : proj2 '' tsupport h ⊆ Ω := by rintro _ ⟨x, hx, rfl⟩; exact hhs hx
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_apply (2 : Fin 3)).continuousOn
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
    have hI0_lt : volume (Icc (-max M 0) (max M 0)) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have hprod_d :=
      ((hf_l1 _ hK2Ω hK2).integrable_indicator hK2.isClosed.measurableSet).abs.mul_prod
      (((integrableOn_const (s := Icc (-max M 0) (max M 0)) (C := (1 : ℝ)) hI0_lt
        ).integrable_indicator measurableSet_Icc).const_mul (max B 0))
    refine hprod_d.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hm_eq : (fun p : (Fin 2 → ℝ) × ℝ ↦ f p.1 * h (equiv32.symm p)) =
          fun p ↦ (proj2 '' tsupport h).indicator f p.1 * h (equiv32.symm p) := funext fun p ↦ by
        by_cases hp : equiv32.symm p ∈ tsupport h
        · rw [Set.indicator_of_mem (s := proj2 '' tsupport h)
            ⟨equiv32.symm p, hp, equiv32_symm_proj2 p.1 p.2⟩]
        · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, mul_zero]
      rw [hm_eq]
      exact (hqmp_ind f _ hK2Ω hK2.isClosed.measurableSet hfm).mul
        (hh.comp hs_cont).aestronglyMeasurable
    · by_cases hp : equiv32.symm p ∈ tsupport h
      · have h1 : p.1 ∈ proj2 '' tsupport h := ⟨equiv32.symm p, hp, equiv32_symm_proj2 p.1 p.2⟩
        have h2 : p.2 ∈ Icc (-max M 0) (max M 0) := abs_le.mp (by
          have := hM _ hp; rw [Real.norm_eq_abs, equiv32_symm_last] at this
          exact this.trans (le_max_left _ _))
        rw [Real.norm_eq_abs, abs_mul, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        have hbd := (show |h (equiv32.symm p)| ≤ B by
          simpa [Real.norm_eq_abs] using hB _ hp).trans (le_max_left B 0)
        calc |f p.1| * |h (equiv32.symm p)| ≤ |f p.1| * max B 0 :=
              mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
          _ = |f p.1| * (max B 0 * 1) := by ring
      · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _)
          (mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hloc_l2 : ∀ (f : (Fin 2 → ℝ) → ℝ) (K : Set (Fin 3 → ℝ)),
      K ⊆ proj2 ⁻¹' Ω → IsCompact K → AEStronglyMeasurable f (volume.restrict Ω) →
      IntegrableOn (fun y ↦ (f y) ^ 2) (proj2 '' K) volume →
      IntegrableOn (fun x ↦ (f (proj2 x)) ^ 2) K volume := by
    intro f K hKΩ hK hfm hfi
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_apply (2 : Fin 3)).continuousOn
    let K2 : Set (Fin 2 → ℝ) := proj2 '' K
    have hK2m : MeasurableSet K2 := (hK.image hp_cont).isClosed.measurableSet
    have hprod_i : Integrable (fun p : (Fin 2 → ℝ) × ℝ ↦
        (K2.indicator (fun y ↦ (f y) ^ 2) p.1) *
          (Icc (-max M 0) (max M 0)).indicator (1 : ℝ → ℝ) p.2) (volume.prod volume) :=
      (hfi.integrable_indicator hK2m).mul_prod
        ((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
          measurableSet_Icc)
    have hcomp := (volume_preserving_equiv32.integrable_comp_of_integrable hprod_i).integrableOn
      (s := K)
    have hm : AEStronglyMeasurable (fun x ↦ (f (proj2 x)) ^ 2) (volume.restrict K) :=
      ((hfm.comp_quasiMeasurePreserving hqmp).mono_set hKΩ).pow 2
    refine hcomp.mono' hm (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun x hx ↦ ?_)
    have heq1 : (equiv32 x).1 = proj2 x := by
      ext i; fin_cases i <;>
        simp [proj2, equiv32, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
          Fin.succAbove] <;> rfl
    have h1 : proj2 x ∈ K2 := ⟨x, hx, rfl⟩
    have h2 : (equiv32 x).2 ∈ Icc (-max M 0) (max M 0) :=
      abs_le.mp (by
        have := hM x hx; rw [Real.norm_eq_abs] at this
        have heq2 : (equiv32 x).2 = x 2 := rfl
        rw [heq2]; exact this.trans (le_max_left _ _))
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), heq1,
      Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
  have hslice_c1 : ∀ (φ : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 1 φ → ∀ t : ℝ,
      ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ φ (equiv32.symm (y, t))) := fun φ hφ t ↦
    hφ.comp (contDiff_pi.mpr fun j ↦ by
      fin_cases j
      · have h0 : (fun y : Fin 2 → ℝ ↦ equiv32.symm (y, t) 0) = fun y ↦ y 0 :=
          funext fun y ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 0
        change ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ equiv32.symm (y, t) 0)
        rw [h0]; exact contDiff_apply ℝ ℝ (0 : Fin 2)
      · have h1 : (fun y : Fin 2 → ℝ ↦ equiv32.symm (y, t) 1) = fun y ↦ y 1 :=
          funext fun y ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 1
        change ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ equiv32.symm (y, t) 1)
        rw [h1]; exact contDiff_apply ℝ ℝ (1 : Fin 2)
      · have h2 : (fun y : Fin 2 → ℝ ↦ equiv32.symm (y, t) 2) = fun _ ↦ t :=
          funext fun y ↦ equiv32_symm_last y t
        change ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ equiv32.symm (y, t) 2)
        rw [h2]; exact contDiff_const)
  have hslice_cs : ∀ (φ : (Fin 3 → ℝ) → ℝ), HasCompactSupport φ → ∀ t : ℝ,
      HasCompactSupport (fun y : Fin 2 → ℝ ↦ φ (equiv32.symm (y, t))) := fun φ hφ_cs t ↦
    HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image hp_cont)
      fun y hy ↦ ⟨equiv32.symm (y, t), subset_tsupport φ hy, equiv32_symm_proj2 y t⟩
  have hslice_sub : ∀ (φ : (Fin 3 → ℝ) → ℝ), HasCompactSupport φ → tsupport φ ⊆ proj2 ⁻¹' Ω →
      ∀ t : ℝ, tsupport (fun y : Fin 2 → ℝ ↦ φ (equiv32.symm (y, t))) ⊆ Ω :=
    fun φ hφ_cs hφ_sub t ↦
      (closure_minimal (by intro y hy; exact ⟨equiv32.symm (y, t), subset_tsupport φ hy,
        equiv32_symm_proj2 y t⟩) (hφ_cs.isCompact.image hp_cont).isClosed).trans
        (by rintro _ ⟨x, hx, rfl⟩; exact hφ_sub hx)
  have hpd_slice : ∀ (φ : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 1 φ → ∀ (j : Fin 2) (y : Fin 2 → ℝ) (t : ℝ),
      partialDeriv φ j.castSucc (equiv32.symm (y, t)) =
        partialDeriv (fun w ↦ φ (equiv32.symm (w, t))) j y := fun φ hφ j y t ↦ by
    unfold partialDeriv
    have hlin : HasFDerivAt (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t))
        (ContinuousLinearMap.pi fun k : Fin 3 ↦
          if hk : k.val < 2 then ContinuousLinearMap.proj (R := ℝ) (⟨k.val, hk⟩ : Fin 2)
          else 0) y := by
      rw [hasFDerivAt_pi]; intro k; fin_cases k
      · have h0 : (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t) 0) =
            (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) :=
          funext fun w ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 w t) 0
        change HasFDerivAt (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t) 0) _ y
        rw [h0]; exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)
      · have h1 : (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t) 1) =
            (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) :=
          funext fun w ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 w t) 1
        change HasFDerivAt (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t) 1) _ y
        rw [h1]; exact (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)
      · have h2 : (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t) 2) = fun _ ↦ t :=
          funext fun w ↦ equiv32_symm_last w t
        change HasFDerivAt (fun w : Fin 2 → ℝ ↦ equiv32.symm (w, t) 2) _ y
        rw [h2]; exact hasFDerivAt_const t y
    have hd := (hφ.differentiable one_ne_zero _).hasFDerivAt.comp y hlin
    change fderiv ℝ φ _ (Pi.single j.castSucc 1) =
      fderiv ℝ (φ ∘ fun w ↦ equiv32.symm (w, t)) y (Pi.single j 1)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]; congr 1; ext k
    fin_cases j <;> fin_cases k <;> simp
  refine ⟨⟨hu.1.u_meas.comp_quasiMeasurePreserving hqmp,
    fun i ↦ by
      unfold liftGrad23; split_ifs with hi
      · exact (hu.1.g_meas ⟨i.val, hi⟩).comp_quasiMeasurePreserving hqmp
      · exact aestronglyMeasurable_const,
    fun K hKΩ hK ↦ hloc_l2 u K hKΩ hK hu.1.u_meas
      (hu.1.u_loc_l2 (proj2 '' K) (by rintro _ ⟨x, hx, rfl⟩; exact hKΩ hx) (hK.image hp_cont)),
    fun i K hKΩ hK ↦ by
      unfold liftGrad23; split_ifs with hi
      · exact hloc_l2 (fun y ↦ g y ⟨i.val, hi⟩) K hKΩ hK (hu.1.g_meas ⟨i.val, hi⟩)
          (hu.1.g_loc_l2 ⟨i.val, hi⟩ (proj2 '' K) (by rintro _ ⟨x, hx, rfl⟩; exact hKΩ hx)
            (hK.image hp_cont))
      · exact (integrableOn_const (C := (0 : ℝ)) hK.measure_lt_top.ne).congr_fun
          (fun _ _ ↦ by simp) hK.measurableSet,
    fun φ hφ hφ_cs hφ_sub i ↦ ?_⟩,
    fun φ hφ hφ_cs hφ_sub ↦ ?_⟩
  · have hpd_cs : HasCompactSupport (partialDeriv φ i) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦
        tsupport_fderiv_subset ℝ (subset_closure fun hf0 ↦ hx (by simp [partialDeriv, hf0]))
    have hpd_sub : tsupport (partialDeriv φ i) ⊆ proj2 ⁻¹' Ω :=
      (closure_minimal (fun x (hx : x ∈ Function.support (partialDeriv φ i)) ↦
        tsupport_fderiv_subset ℝ (subset_closure fun hf0 ↦ hx (by simp [partialDeriv, hf0])))
        hφ_cs.isCompact.isClosed).trans hφ_sub
    have hint1 := hint_prod_mul u (partialDeriv φ i) hu.1.u_meas
      (fun K2 hK2Ω hK2 ↦ hu.1.u_loc_l1 hK2Ω hK2)
      (continuous_partialDeriv hφ i) hpd_cs hpd_sub
    rw [← volume_preserving_equiv32.symm.integral_comp'
        (g := fun x ↦ liftFun23 u x * partialDeriv φ i x),
      ← volume_preserving_equiv32.symm.integral_comp'
        (g := fun x ↦ liftGrad23 g x i * φ x)]
    rw [show (fun p ↦ liftFun23 u (equiv32.symm p) * partialDeriv φ i (equiv32.symm p)) =
        fun p ↦ u p.1 * partialDeriv φ i (equiv32.symm p) from
      funext fun p ↦ by dsimp only [liftFun23]; rw [equiv32_symm_proj2]]
    fin_cases i
    · simp only [liftGrad23, show 0 < 2 by omega, ↓reduceDIte]
      have hint2 := hint_prod_mul (fun y ↦ g y 0) φ (hu.1.g_meas 0)
        (fun K2 hK2Ω hK2 ↦ hu.1.g_loc_l1 hK2Ω hK2 0) hφ.continuous hφ_cs hφ_sub
      rw [show (fun x ↦ g (proj2 (equiv32.symm x)) ⟨0, by omega⟩ * φ (equiv32.symm x)) =
          fun p ↦ g p.1 0 * φ (equiv32.symm p) from
        funext fun p ↦ by rw [equiv32_symm_proj2]; rfl]
      rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have h0_s : ∀ y, partialDeriv φ ((fun i ↦ i) ⟨0, by omega⟩) (equiv32.symm (y, t)) =
          partialDeriv (fun w ↦ φ (equiv32.symm (w, t))) 0 y := fun y ↦ hpd_slice φ hφ 0 y t
      simp_rw [h0_s]
      exact hu.1.weak_eq _ (hslice_c1 φ hφ t) (hslice_cs φ hφ_cs t)
        (hslice_sub φ hφ_cs hφ_sub t) 0
    · simp only [liftGrad23, show 1 < 2 by omega, ↓reduceDIte]
      have hint2 := hint_prod_mul (fun y ↦ g y 1) φ (hu.1.g_meas 1)
        (fun K2 hK2Ω hK2 ↦ hu.1.g_loc_l1 hK2Ω hK2 1) hφ.continuous hφ_cs hφ_sub
      rw [show (fun x ↦ g (proj2 (equiv32.symm x)) ⟨1, by omega⟩ * φ (equiv32.symm x)) =
          fun p ↦ g p.1 1 * φ (equiv32.symm p) from
        funext fun p ↦ by rw [equiv32_symm_proj2]; rfl]
      rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have h1_s : ∀ y, partialDeriv φ ((fun i ↦ i) ⟨1, by omega⟩) (equiv32.symm (y, t)) =
          partialDeriv (fun w ↦ φ (equiv32.symm (w, t))) 1 y := fun y ↦ hpd_slice φ hφ 1 y t
      simp_rw [h1_s]
      exact hu.1.weak_eq _ (hslice_c1 φ hφ t) (hslice_cs φ hφ_cs t)
        (hslice_sub φ hφ_cs hφ_sub t) 1
    · simp only [liftGrad23, show ¬(2 < 2) by omega, ↓reduceDIte, zero_mul,
        integral_zero, neg_zero]
      rw [integral_prod _ hint1]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.zero_apply]; rw [integral_const_mul]
      let ψ : ℝ → ℝ := fun t ↦ φ (equiv32.symm (y, t))
      have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp (contDiff_pi.mpr fun k ↦ by
        fin_cases k
        · have h0 : (fun t : ℝ ↦ equiv32.symm (y, t) 0) = fun _ ↦ y 0 :=
            funext fun t ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 0
          change ContDiff ℝ 1 (fun t : ℝ ↦ equiv32.symm (y, t) 0)
          rw [h0]; exact contDiff_const
        · have h1 : (fun t : ℝ ↦ equiv32.symm (y, t) 1) = fun _ ↦ y 1 :=
            funext fun t ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 1
          change ContDiff ℝ 1 (fun t : ℝ ↦ equiv32.symm (y, t) 1)
          rw [h1]; exact contDiff_const
        · have h2 : (fun t : ℝ ↦ equiv32.symm (y, t) 2) = fun t ↦ t :=
            funext fun t ↦ equiv32_symm_last y t
          change ContDiff ℝ 1 (fun t : ℝ ↦ equiv32.symm (y, t) 2)
          rw [h2]; exact contDiff_id)
      have hψ_cs : HasCompactSupport ψ := by
        obtain ⟨M, hM⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn
          (continuous_apply (2 : Fin 3)).continuousOn
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
          fun t ht ↦ abs_le.mp (by
            have := hM _ (subset_tsupport φ ht); rwa [Real.norm_eq_abs, equiv32_symm_last] at this)
      have hderiv : ∀ t : ℝ, deriv ψ t = partialDeriv φ 2 (equiv32.symm (y, t)) := fun t ↦ by
        have hl : HasFDerivAt (fun s : ℝ ↦ equiv32.symm (y, s))
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single (2 : Fin 3) (1 : ℝ))) t := by
          have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (Pi.single (2 : Fin 3) (1 : ℝ)) =
              ContinuousLinearMap.pi fun k : Fin 3 ↦
                if k = 2 then ContinuousLinearMap.id ℝ ℝ else 0 := by
            apply ContinuousLinearMap.ext; intro x; funext k; fin_cases k <;> simp
          rw [hclm, hasFDerivAt_pi]; intro k; fin_cases k
          · have h0 : (fun s : ℝ ↦ equiv32.symm (y, s) 0) = fun _ ↦ y 0 :=
              funext fun s ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 y s) 0
            change HasFDerivAt (fun s : ℝ ↦ equiv32.symm (y, s) 0) _ t
            rw [h0]; exact (hasFDerivAt_const (y 0) t).congr_fderiv (by ext; simp)
          · have h1 : (fun s : ℝ ↦ equiv32.symm (y, s) 1) = fun _ ↦ y 1 :=
              funext fun s ↦ by simpa [proj2] using congrFun (equiv32_symm_proj2 y s) 1
            change HasFDerivAt (fun s : ℝ ↦ equiv32.symm (y, s) 1) _ t
            rw [h1]; exact (hasFDerivAt_const (y 1) t).congr_fderiv (by ext; simp)
          · have h2 : (fun s : ℝ ↦ equiv32.symm (y, s) 2) = fun s ↦ s :=
              funext fun s ↦ equiv32_symm_last y s
            change HasFDerivAt (fun s : ℝ ↦ equiv32.symm (y, s) 2) _ t
            rw [h2]; exact (hasFDerivAt_id t).congr_fderiv (by ext; simp)
        have hd := (hφ.differentiable one_ne_zero _).hasFDerivAt.comp t hl
        unfold partialDeriv
        rw [show ψ = φ ∘ fun s : ℝ ↦ equiv32.symm (y, s) from rfl, hd.hasDerivAt.deriv]
        simp
      have hderiv' : ∀ t : ℝ, deriv ψ t = partialDeriv φ ((fun i ↦ i) ⟨2, by omega⟩)
          (equiv32.symm (y, t)) := hderiv
      simp_rw [← hderiv']
      obtain ⟨M, hM⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
      have hψ_z : ∀ t : ℝ, max M 0 + 1 ≤ |t| → ψ t = 0 := fun t ht ↦ by
        by_contra hne; have hb := hM t (subset_tsupport ψ hne)
        simp only [id_eq, Real.norm_eq_abs] at hb; linarith [le_max_left M 0]
      have hR_pos : 0 < max M 0 + 1 := by positivity
      have heq_i : ∫ t : ℝ, deriv ψ t = ∫ t in (-(max M 0 + 1))..(max M 0 + 1), deriv ψ t := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have habs : max M 0 + 1 < |t| := by
            rw [Set.mem_Icc, not_and_or] at ht
            rcases ht with h | h <;> linarith [neg_le_abs t, le_abs_self t]
          have hnh : ψ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
            (Ioo_mem_nhds (by linarith : t - (|t| - (max M 0 + 1)) < t)
              (by linarith : t < t + (|t| - (max M 0 + 1)))) fun s hs ↦
              hψ_z s (by
                have hdt : |s - t| < |t| - (max M 0 + 1) :=
                  abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
                linarith [abs_sub_abs_le_abs_sub t s, abs_sub_comm t s])
          rw [hnh.deriv_eq]; simp).symm
      rw [heq_i, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hψ_c1.differentiable one_ne_zero t).hasDerivAt)
        ((hψ_c1.continuous_deriv le_rfl).intervalIntegrable _ _),
        hψ_z _ (by rw [abs_of_pos hR_pos]),
      hψ_z _ (by rw [abs_neg, abs_of_pos hR_pos]),
        sub_self, mul_zero]
  · -- Weak PDE via Fubini on `equiv32`: the third coordinate term vanishes identically!
    rw [← volume_preserving_equiv32.symm.integral_comp'
      (g := fun x ↦ dotProduct (liftMat23 A lam x *ᵥ liftGrad23 g x) (gradVec φ x))]
    have hrew : ∀ p : (Fin 2 → ℝ) × ℝ,
        dotProduct (liftMat23 A lam (equiv32.symm p) *ᵥ liftGrad23 g (equiv32.symm p))
          (gradVec φ (equiv32.symm p)) =
        dotProduct (A p.1 *ᵥ g p.1) (gradVec (fun w ↦ φ (equiv32.symm (w, p.2))) p.1) :=
      fun ⟨y, t⟩ ↦ by
        unfold dotProduct Matrix.mulVec liftMat23 liftGrad23 gradVec
        simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          Fin.val_two, show 0 < 2 by omega, show 1 < 2 by omega, show ¬(2 < 2) by omega,
          ↓reduceDIte, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          show (1 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 2 by omega, equiv32_symm_proj2]
        rw [show partialDeriv φ (0 : Fin 3) (equiv32.symm (y, t)) =
              partialDeriv (fun w ↦ φ (equiv32.symm (w, t))) 0 y from hpd_slice φ hφ 0 y t,
            show partialDeriv φ (1 : Fin 3) (equiv32.symm (y, t)) =
              partialDeriv (fun w ↦ φ (equiv32.symm (w, t))) 1 y from hpd_slice φ hφ 1 y t]
        ring
    simp_rw [hrew]
    by_cases hint : Integrable (fun p : (Fin 2 → ℝ) × ℝ ↦
        dotProduct (A p.1 *ᵥ g p.1) (gradVec (fun w ↦ φ (equiv32.symm (w, p.2))) p.1))
        (volume.prod volume)
    · rw [integral_prod_symm _ hint]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun t ↦
        hu.2 _ (hslice_c1 φ hφ t) (hslice_cs φ hφ_cs t) (hslice_sub φ hφ_cs hφ_sub t))
    · exact integral_undef hint

/-! ### Headline Theorem 1: Local Moser Harnack Inequality (`d ≥ 2`, `W^{1,2}_loc(B_{4R})`) -/

/-- **Local Moser Harnack inequality (Gilbarg–Trudinger Theorem 8.20, [gilbargtrudinger2001])**
for ALL `d ≥ 2`, nonnegative weak solutions `u ∈ W^{1,2}_loc(euclBall x₀ (4 * R))`, and local
measurable uniformly elliptic coefficient matrices `A` on `euclBall x₀ (4 * R)`. This differs from
the textbook statement by giving an a.e. inequality with an explicit constant
`moserLocalHarnackConst` for the homogeneous divergence-form equation. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.20" (relation := adapted)]
theorem moser_local_harnack_ball {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ (4 * R), ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ (4 * R), ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ (4 * R)) A u g)
    (hu_nn : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (4 * R))), 0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ R)),
      ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
        u x ≤ moserLocalHarnackConst d lam Lam * u y := by
  by_cases hd2 : d = 2
  · subst hd2
    have hlam_le : lam ≤ Lam := elliptic_lam_le_Lam_on (by omega)
      ⟨x₀, center_mem_euclBall x₀ (by positivity)⟩ hLam.le hA_ell hA_bd
    let x₀3 : Fin 3 → ℝ := equiv32.symm (x₀, 0)
    have hsub3 : euclBall x₀3 (4 * R) ⊆ proj2 ⁻¹' euclBall x₀ (4 * R) := fun x hx ↦ by
      have : euclNormSq (proj2 x - x₀) ≤ euclNormSq (x - x₀3) := by
        unfold euclNormSq; rw [Fin.sum_univ_three, Fin.sum_univ_two]
        have h0 : x₀3 0 = x₀ 0 := by
          have := congrFun (equiv32_symm_proj2 x₀ 0) 0; simpa [x₀3, proj2] using this
        have h1 : x₀3 1 = x₀ 1 := by
          have := congrFun (equiv32_symm_proj2 x₀ 0) 1; simpa [x₀3, proj2] using this
        simp only [Pi.sub_apply, proj2, Fin.castSucc_zero, Fin.castSucc_one, h0, h1]
        linarith [sq_nonneg (x 2 - x₀3 2)]
      exact lt_of_le_of_lt this hx
    have hp_m : Measurable (proj2 : (Fin 3 → ℝ) → (Fin 2 → ℝ)) :=
      (continuous_pi fun i ↦ continuous_apply _).measurable
    have hqmp3 : Measure.QuasiMeasurePreserving proj2
        (volume.restrict (euclBall x₀3 (4 * R))) (volume.restrict (euclBall x₀ (4 * R))) :=
      ⟨hp_m,
        Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
          rw [Measure.map_apply hp_m hs, Measure.restrict_apply (hp_m hs)]
          rw [Measure.restrict_apply hs] at h0
          have hpre : volume (proj2 ⁻¹' (s ∩ euclBall x₀ (4 * R))) = 0 := by
            rw [← volume_preserving_equiv32.symm.measure_preimage
              (hp_m (hs.inter (isOpen_euclBall x₀ _).measurableSet)).nullMeasurableSet]
            have : equiv32.symm ⁻¹' (proj2 ⁻¹' (s ∩ euclBall x₀ (4 * R))) =
                (s ∩ euclBall x₀ (4 * R)) ×ˢ Set.univ := by
              ext ⟨y, t⟩; simp [equiv32_symm_proj2]
            rw [this, Measure.prod_prod, h0, zero_mul]
          exact measure_mono_null (by intro x hx; exact ⟨hx.1, hsub3 hx.2⟩) hpre⟩
    have h3 := moser_local_harnack_ball_d3 (n := 0) x₀3 hlam hLam hR
      (liftMat23_measurable hA_meas)
      (fun x hx ξ ↦ liftMat23_ell hA_ell x (hsub3 hx) ξ)
      (fun x hx ξ ↦ liftMat23_bd hlam.le hlam_le hA_bd x (hsub3 hx) ξ)
      ((isWeakEllipticSol_lift23 (isOpen_euclBall x₀ _) hu).mono hsub3)
      (hqmp3.ae hu_nn)
    -- Slice `B_r(x₀) × (-δ, δ) ⊆ B_R(x₀3)` for `r < R`, then exhaust `B_R(x₀)` countably!
    have hsub_r : ∀ k : ℕ,
        let r := R * (1 - ((k : ℝ) + 2)⁻¹)
        ∀ᵐ x ∂(volume.restrict (euclBall x₀ r)),
          ∀ᵐ y ∂(volume.restrict (euclBall x₀ r)),
            u x ≤ moserLocalHarnackConst 2 lam Lam * u y := by
      intro k r
      have hr_lt : r < R := by dsimp [r]; nlinarith [show 0 < ((k : ℝ) + 2)⁻¹ by positivity]
      have hr_pos : 0 < r := by
        dsimp [r]
        have : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        nlinarith
      let δ : ℝ := Real.sqrt (R ^ 2 - r ^ 2)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
      have hprod_sub : euclBall x₀ r ×ˢ Ioo (-δ) δ ⊆
          equiv32.symm ⁻¹' euclBall x₀3 R := by
        rintro ⟨y, t⟩ ⟨hy, ht⟩
        have ht2 : t ^ 2 < R ^ 2 - r ^ 2 := by
          have : |t| < δ := abs_lt.mpr ht
          have := pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero
          rwa [sq_abs, Real.sq_sqrt (by nlinarith : 0 ≤ R ^ 2 - r ^ 2)] at this
        change euclNormSq (equiv32.symm (y, t) - x₀3) < R ^ 2
        unfold euclNormSq; rw [Fin.sum_univ_three]
        have h0 : equiv32.symm (y, t) 0 - x₀3 0 = y 0 - x₀ 0 := by
          have ha : equiv32.symm (y, t) 0 = y 0 := by
            simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 0
          have hb : x₀3 0 = x₀ 0 := by
            simpa [x₀3, proj2] using congrFun (equiv32_symm_proj2 x₀ 0) 0
          rw [ha, hb]
        have h1 : equiv32.symm (y, t) 1 - x₀3 1 = y 1 - x₀ 1 := by
          have ha : equiv32.symm (y, t) 1 = y 1 := by
            simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 1
          have hb : x₀3 1 = x₀ 1 := by
            simpa [x₀3, proj2] using congrFun (equiv32_symm_proj2 x₀ 0) 1
          rw [ha, hb]
        have h2 : equiv32.symm (y, t) 2 - x₀3 2 = t := by
          simp [x₀3, equiv32_symm_last]
        simp only [Pi.sub_apply]; rw [h0, h1, h2]
        have hy' : (y 0 - x₀ 0) ^ 2 + (y 1 - x₀ 1) ^ 2 < r ^ 2 := by
          simpa [euclBall, euclNormSq, Fin.sum_univ_two] using hy
        linarith
      have h3' : ∀ᵐ p ∂((volume.restrict (euclBall x₀ r)).prod (volume.restrict (Ioo (-δ) δ))),
          ∀ᵐ q ∂((volume.restrict (euclBall x₀ r)).prod (volume.restrict (Ioo (-δ) δ))),
            u p.1 ≤ moserLocalHarnackConst 2 lam Lam * u q.1 := by
        have hmp_p : Measure.QuasiMeasurePreserving equiv32.symm
            ((volume.restrict (euclBall x₀ r)).prod (volume.restrict (Ioo (-δ) δ)))
            (volume.restrict (euclBall x₀3 R)) := by
          rw [Measure.prod_restrict]
          exact ⟨equiv32.symm.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
            rw [Measure.map_apply equiv32.symm.measurable hs,
              Measure.restrict_apply (equiv32.symm.measurable hs)]
            rw [Measure.restrict_apply hs] at h0
            have := volume_preserving_equiv32.symm.measure_preimage
              (hs.inter (isOpen_euclBall x₀3 R).measurableSet).nullMeasurableSet
            rw [h0] at this
            exact measure_mono_null (by intro p hp; exact ⟨hp.1, hprod_sub hp.2⟩) this⟩
        filter_upwards [hmp_p.ae h3] with p hp
        filter_upwards [hmp_p.ae hp] with q hq
        have hC23 : moserHarnackConstW12 2 lam Lam = moserHarnackConstW12 3 lam Lam := by
          unfold moserHarnackConstW12; norm_num
        rw [show moserLocalHarnackConst 2 lam Lam = moserLocalHarnackConst 3 lam Lam by
          unfold moserLocalHarnackConst; rw [hC23]; norm_num]
        dsimp only [liftFun23] at hq
        rw [equiv32_symm_proj2, equiv32_symm_proj2] at hq; exact hq
      have hI_pos : volume (Ioo (-δ) δ) ≠ 0 := (isOpen_Ioo.measure_pos volume ⟨0, by linarith,
        hδ_pos⟩).ne'
      have h1 : ∀ᵐ x ∂(volume.restrict (euclBall x₀ r)),
          ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
            ∀ᵐ y ∂(volume.restrict (euclBall x₀ r)),
              ∀ᵐ s ∂(volume.restrict (Ioo (-δ) δ)),
                u x ≤ moserLocalHarnackConst 2 lam Lam * u y := by
        filter_upwards [Measure.ae_ae_of_ae_prod h3'] with x hx
        filter_upwards [hx] with t ht
        exact Measure.ae_ae_of_ae_prod ht
      filter_upwards [h1] with x hx
      by_contra hn
      have hfalse : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), False :=
        hx.mono fun t ht ↦ hn (ht.mono fun y hy ↦ by
          by_contra hny
          have hfs : ∀ᵐ s ∂(volume.restrict (Ioo (-δ) δ)), False :=
            hy.mono fun _ h ↦ hny h
          exact hI_pos (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfs))
      exact hI_pos (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse)
    have hall : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R * (1 - ((k : ℝ) + 2)⁻¹)))),
        ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
          u x ≤ moserLocalHarnackConst 2 lam Lam * u y := by
      intro k
      -- Use countable union of `r_m = R * (1 - (m + 2)⁻¹)` inside `∀ᵐ y`.
      have hcov : euclBall x₀ R ⊆ ⋃ m : ℕ, euclBall x₀ (R * (1 - ((m : ℝ) + 2)⁻¹)) :=
        fun y hy ↦ by
          have hd := (Real.sqrt_lt' hR).mpr hy
          obtain ⟨m, hm⟩ := exists_nat_gt (R / (R - Real.sqrt (euclNormSq (y - x₀))))
          refine Set.mem_iUnion.mpr ⟨m, ?_⟩
          have hr_lt : Real.sqrt (euclNormSq (y - x₀)) < R * (1 - ((m : ℝ) + 2)⁻¹) := by
            have h1 : ((m : ℝ) + 2)⁻¹ < (R - Real.sqrt (euclNormSq (y - x₀))) / R := by
              rw [inv_lt_comm₀ (by positivity) (div_pos (sub_pos.mpr hd) hR)]
              have := inv_div (R - Real.sqrt (euclNormSq (y - x₀))) R
              linarith
            have := mul_lt_mul_of_pos_left h1 hR
            rw [mul_div_cancel₀ _ hR.ne'] at this; linarith
          change euclNormSq (y - x₀) < (R * (1 - ((m : ℝ) + 2)⁻¹)) ^ 2
          have := pow_lt_pow_left₀ hr_lt (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
      have hstep : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R * (1 - ((max k m : ℝ) + 2)⁻¹)))),
          ∀ᵐ y ∂(volume.restrict (euclBall x₀ (R * (1 - ((m : ℝ) + 2)⁻¹)))),
            u x ≤ moserLocalHarnackConst 2 lam Lam * u y := fun m ↦ by
        have hm : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R * (1 - ((max k m : ℝ) + 2)⁻¹)))),
            ∀ᵐ y ∂(volume.restrict (euclBall x₀ (R * (1 - ((max k m : ℝ) + 2)⁻¹)))),
              u x ≤ moserLocalHarnackConst 2 lam Lam * u y :=
          by simpa only [Nat.cast_max] using hsub_r (max k m)
        filter_upwards [hm] with x hx
        exact ae_restrict_of_ae_restrict_of_subset
          (euclBall_mono (by
            have : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            nlinarith) (by
            have : ((max k m : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
              inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ max k m + 2))
            nlinarith)) hx
      have hstep' : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R * (1 - ((k : ℝ) + 2)⁻¹)))),
          ∀ᵐ y ∂(volume.restrict (euclBall x₀ (R * (1 - ((m : ℝ) + 2)⁻¹)))),
            u x ≤ moserLocalHarnackConst 2 lam Lam * u y := fun m ↦
        ae_restrict_of_ae_restrict_of_subset
          (euclBall_mono (by
            have : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            nlinarith) (by
            have : ((max k m : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ :=
              inv_anti₀ (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ max k m + 2))
            nlinarith)) (hstep m)
      filter_upwards [ae_all_iff.mpr hstep'] with x hx
      have hnull : volume (euclBall x₀ R ∩
          {y | ¬ u x ≤ moserLocalHarnackConst 2 lam Lam * u y}) = 0 := by
        refine measure_mono_null (t := ⋃ m : ℕ,
            euclBall x₀ (R * (1 - ((m : ℝ) + 2)⁻¹)) ∩
              {y | ¬ u x ≤ moserLocalHarnackConst 2 lam Lam * u y})
          (fun y hy ↦ ?_) (measure_iUnion_null fun (m : ℕ) ↦ ?_)
        · obtain ⟨m, hmy⟩ := Set.mem_iUnion.mp (hcov hy.1)
          exact Set.mem_iUnion.mpr ⟨m, show _ ∧ _ from ⟨hmy, hy.2⟩⟩
        · have h := hx m
          rw [ae_restrict_iff' (isOpen_euclBall x₀ _).measurableSet, ae_iff] at h
          convert h using 1; congr 1; ext a; simp [Set.inter_def, not_imp]
      exact (ae_restrict_iff' (isOpen_euclBall x₀ R).measurableSet).mpr
        (ae_iff.mpr (by simpa [Set.inter_def, not_imp, and_comm] using hnull))
    have hcov : euclBall x₀ R ⊆ ⋃ k : ℕ, euclBall x₀ (R * (1 - ((k : ℝ) + 2)⁻¹)) :=
      fun x hx ↦ by
        have hd := (Real.sqrt_lt' hR).mpr hx
        obtain ⟨k, hk⟩ := exists_nat_gt (R / (R - Real.sqrt (euclNormSq (x - x₀))))
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hr_lt : Real.sqrt (euclNormSq (x - x₀)) < R * (1 - ((k : ℝ) + 2)⁻¹) := by
          have h1 : ((k : ℝ) + 2)⁻¹ < (R - Real.sqrt (euclNormSq (x - x₀))) / R := by
            rw [inv_lt_comm₀ (by positivity) (div_pos (sub_pos.mpr hd) hR)]
            have := inv_div (R - Real.sqrt (euclNormSq (x - x₀))) R
            linarith
          have := mul_lt_mul_of_pos_left h1 hR
          rw [mul_div_cancel₀ _ hR.ne'] at this; linarith
        change euclNormSq (x - x₀) < (R * (1 - ((k : ℝ) + 2)⁻¹)) ^ 2
        have := pow_lt_pow_left₀ hr_lt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
    have hnull : volume (euclBall x₀ R ∩
        {x | ¬ ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
          u x ≤ moserLocalHarnackConst 2 lam Lam * u y}) = 0 := by
      refine measure_mono_null (t := ⋃ k : ℕ,
          euclBall x₀ (R * (1 - ((k : ℝ) + 2)⁻¹)) ∩
            {x | ¬ ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
              u x ≤ moserLocalHarnackConst 2 lam Lam * u y})
        (fun x hx ↦ ?_) (measure_iUnion_null fun (k : ℕ) ↦ ?_)
      · obtain ⟨k, hkx⟩ := Set.mem_iUnion.mp (hcov hx.1)
        exact Set.mem_iUnion.mpr ⟨k, show _ ∧ _ from ⟨hkx, hx.2⟩⟩
      · have h := hall k
        rw [ae_restrict_iff' (isOpen_euclBall x₀ _).measurableSet, ae_iff] at h
        convert h using 1; congr 1; ext a; simp [Set.inter_def, not_imp]
    exact (ae_restrict_iff' (isOpen_euclBall x₀ R).measurableSet).mpr
      (ae_iff.mpr (by simpa [Set.inter_def, not_imp, and_comm] using hnull))
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    exact moser_local_harnack_ball_d3 x₀ hlam hLam hR hA_meas hA_ell hA_bd hu hu_nn

/-! ### Headline Theorem 2: Global Moser Harnack & Liouville (`d ≥ 2`, `W^{1,2}_loc`) -/

/-- **Full-space Moser Harnack inequality** ([gilbargtrudinger2001], Theorem 8.20) on any ball
`B_R(x₀)` for an entire nonnegative `W^{1,2}_loc(ℝ^d)` weak solution (`d ≥ 2`). This differs from
the local textbook statement by assuming an entire weak solution on `ℝ^d` and stating an a.e.
bound with the explicit constant `moserLocalHarnackConst`. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.20" (relation := adapted)]
theorem moser_full_harnack_any_ball {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Set.univ A u g)
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x) :
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ R)),
      ∀ᵐ y ∂(volume.restrict (euclBall x₀ R)),
        u x ≤ moserLocalHarnackConst d lam Lam * u y :=
  moser_local_harnack_ball hd x₀ hlam hLam hR hA_meas
    (fun x _ ξ ↦ hA_ell x ξ) (fun x _ ξ ↦ hA_bd x ξ)
    (hu.mono (Set.subset_univ _)) (ae_restrict_of_ae hu_nn)

/-! ### Headline Theorem 3: Local Boundedness & De Giorgi–Nash–Moser `C^{0,α}` (`d ≥ 2`) -/

/-- **De Giorgi–Nash–Moser local boundedness (Gilbarg–Trudinger Theorem 8.17,
[gilbargtrudinger2001])** for ALL `d ≥ 2`: every weak solution `u ∈ W^{1,2}_loc(euclBall x₀ R)`
is essentially bounded on every strictly smaller ball `euclBall x₀ r` (`0 < r < R`), with NO a
priori boundedness assumption. This differs from the textbook statement by asserting qualitative
essential boundedness without exposing the explicit `L²`-norm bound. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.17" (relation := adapted)]
theorem weak_sol_locally_bounded {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam r R : ℝ} (x₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hr : 0 < r) (hrR : r < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol (euclBall x₀ R) A u g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume.restrict (euclBall x₀ r)), |u x| ≤ M := by
  by_cases hd2 : d = 2
  · subst hd2
    have hlam_le : lam ≤ Lam := elliptic_lam_le_Lam_on (by omega)
      ⟨x₀, center_mem_euclBall x₀ (by linarith)⟩ hLam.le hA_ell hA_bd
    let x₀3 : Fin 3 → ℝ := equiv32.symm (x₀, 0)
    have hsub3 : euclBall x₀3 R ⊆ proj2 ⁻¹' euclBall x₀ R := fun x hx ↦ by
      have : euclNormSq (proj2 x - x₀) ≤ euclNormSq (x - x₀3) := by
        unfold euclNormSq; rw [Fin.sum_univ_three, Fin.sum_univ_two]
        have h0 : x₀3 0 = x₀ 0 := by
          have := congrFun (equiv32_symm_proj2 x₀ 0) 0; simpa [x₀3, proj2] using this
        have h1 : x₀3 1 = x₀ 1 := by
          have := congrFun (equiv32_symm_proj2 x₀ 0) 1; simpa [x₀3, proj2] using this
        simp only [Pi.sub_apply, proj2, Fin.castSucc_zero, Fin.castSucc_one, h0, h1]
        linarith [sq_nonneg (x 2 - x₀3 2)]
      exact lt_of_le_of_lt this hx
    let s : ℝ := (r + R) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hsR : s < R := by dsimp [s]; linarith
    obtain ⟨M, hM_nn, hM⟩ := weak_sol_locally_bounded_d3 (n := 0) x₀3 hlam hLam
      (by linarith : 0 < s) hsR (liftMat23_measurable hA_meas)
      (fun x hx ξ ↦ liftMat23_ell hA_ell x (hsub3 hx) ξ)
      (fun x hx ξ ↦ liftMat23_bd hlam.le hlam_le hA_bd x (hsub3 hx) ξ)
      ((isWeakEllipticSol_lift23 (isOpen_euclBall x₀ R) hu).mono hsub3)
    let δ : ℝ := Real.sqrt (s ^ 2 - r ^ 2)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
    have hprod_sub : euclBall x₀ r ×ˢ Ioo (-δ) δ ⊆ equiv32.symm ⁻¹' euclBall x₀3 s := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      have ht2 : t ^ 2 < s ^ 2 - r ^ 2 := by
        have := pow_lt_pow_left₀ (abs_lt.mpr ht) (abs_nonneg _) two_ne_zero
        rwa [sq_abs, Real.sq_sqrt (by nlinarith : 0 ≤ s ^ 2 - r ^ 2)] at this
      change euclNormSq (equiv32.symm (y, t) - x₀3) < s ^ 2
      unfold euclNormSq; rw [Fin.sum_univ_three]
      have hy0 : equiv32.symm (y, t) 0 = y 0 := by
        simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 0
      have hy1 : equiv32.symm (y, t) 1 = y 1 := by
        simpa [proj2] using congrFun (equiv32_symm_proj2 y t) 1
      have hx0 : x₀3 0 = x₀ 0 := by
        simpa [x₀3, proj2] using congrFun (equiv32_symm_proj2 x₀ 0) 0
      have hx1 : x₀3 1 = x₀ 1 := by
        simpa [x₀3, proj2] using congrFun (equiv32_symm_proj2 x₀ 0) 1
      have h2 : equiv32.symm (y, t) 2 - x₀3 2 = t := by simp [x₀3, equiv32_symm_last]
      simp only [Pi.sub_apply, hy0, hy1, hx0, hx1, h2]
      have hy' : (y 0 - x₀ 0) ^ 2 + (y 1 - x₀ 1) ^ 2 < r ^ 2 := by
        simpa [euclBall, euclNormSq, Fin.sum_univ_two] using hy
      linarith
    have hmp_p : Measure.QuasiMeasurePreserving equiv32.symm
        ((volume.restrict (euclBall x₀ r)).prod (volume.restrict (Ioo (-δ) δ)))
        (volume.restrict (euclBall x₀3 s)) := by
      rw [Measure.prod_restrict]
      exact ⟨equiv32.symm.measurable, Measure.AbsolutelyContinuous.mk fun q hq h0 ↦ by
        rw [Measure.map_apply equiv32.symm.measurable hq,
          Measure.restrict_apply (equiv32.symm.measurable hq)]
        rw [Measure.restrict_apply hq] at h0
        have := volume_preserving_equiv32.symm.measure_preimage
          (hq.inter (isOpen_euclBall x₀3 s).measurableSet).nullMeasurableSet
        rw [h0] at this
        exact measure_mono_null (by intro p hp; exact ⟨hp.1, hprod_sub hp.2⟩) this⟩
    have hI_pos : volume (Ioo (-δ) δ) ≠ 0 :=
      (isOpen_Ioo.measure_pos volume ⟨0, by linarith, hδ_pos⟩).ne'
    have hprod_ae : ∀ᵐ p ∂((volume.restrict (euclBall x₀ r)).prod (volume.restrict (Ioo (-δ) δ))),
        |u p.1| ≤ M := by
      filter_upwards [hmp_p.ae hM] with p hp
      dsimp only [liftFun23] at hp; rwa [equiv32_symm_proj2] at hp
    refine ⟨M, hM_nn, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with x hx
    by_contra hnx
    exact hI_pos (by
      simpa [Measure.restrict_apply_univ] using ae_iff.mp (hx.mono fun _ h ↦ hnx h))
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    exact weak_sol_locally_bounded_d3 x₀ hlam hLam hr hrR hA_meas hA_ell hA_bd hu


/-- **Moser–Liouville theorem (bounded below, `d ≥ 2`, `W^{1,2}_loc(ℝ^d)`)** ([moser1961]):
every entire weak solution of `-div(A ∇u) = 0` that is essentially bounded below is constant a.e.
This differs from the classical statement by working directly with `W^{1,2}_loc(ℝ^d)` weak
solutions and stating constancy almost everywhere. -/
@[main_result, cite moser1961 "Theorem 1 (Liouville corollary)" (relation := adapted)]
theorem moser_liouville_bddBelow {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam m : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Set.univ A u g)
    (hlow : ∀ᵐ x ∂volume, m ≤ u x) :
    ∃ c : ℝ, u =ᵐ[volume] fun _ ↦ c := by
  let C : ℝ := moserLocalHarnackConst d lam Lam
  have hC_gt1 : 1 < C := moserLocalHarnackConst_gt_one hd hlam
    (elliptic_lam_le_Lam (by omega) hLam.le hA_ell hA_bd)
  have hC_pos : 0 < C := by linarith
  -- Global essential infimum `m₀ := essInfOn u Set.univ`.
  let m₀ : ℝ := essInfOn u Set.univ
  have hm₀_bd : ∃ a : ℝ, ∀ᵐ x ∂(volume.restrict (Set.univ : Set (Fin d → ℝ))), a ≤ u x :=
    ⟨m, by simpa using hlow⟩
  have hm₀_le : ∀ᵐ x ∂volume, m₀ ≤ u x := by
    have := essInfOn_le_ae hm₀_bd (isOpen_univ.measure_pos volume Set.univ_nonempty)
    simpa using this
  refine ⟨m₀, ?_⟩
  have hzero_R : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (euclBall 0 ((k : ℝ) + 1))), u x = m₀ := by
    intro k
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hsol_v : IsWeakEllipticSol Set.univ A (fun x ↦ u x - m₀) g := by
      simpa [sub_eq_add_neg] using hu.add_const (-m₀)
    have hε_bound : ∀ ε > 0, ∀ᵐ x ∂(volume.restrict (euclBall 0 R)), u x - m₀ ≤ C * ε := by
      intro ε hε
      have hpos_set : volume {y | u y < m₀ + ε} ≠ 0 := by
        intro h0
        have hge : ∀ᵐ y ∂volume, m₀ + ε ≤ u y := ae_iff.mpr (by simpa [not_le] using h0)
        obtain ⟨M₁, _, hM₁⟩ := weak_sol_locally_bounded hd (0 : Fin d → ℝ) hlam hLam
          zero_lt_one (by norm_num : (1 : ℝ) < 2) hA_meas
          (fun x _ ξ ↦ hA_ell x ξ) (fun x _ ξ ↦ hA_bd x ξ) (hu.mono (Set.subset_univ _))
        have hup_glob :
            BddAbove {k : ℝ | ∀ᵐ x ∂(volume.restrict (Set.univ : Set (Fin d → ℝ))), k ≤ u x} :=
          ⟨M₁, fun k hk ↦ by
            by_contra hgt; push Not at hgt
            have hf : ∀ᵐ x ∂(volume.restrict (euclBall (0 : Fin d → ℝ) 1)), False := by
              have hk' : ∀ᵐ x ∂volume, k ≤ u x := by simpa using hk
              filter_upwards [ae_restrict_of_ae hk', hM₁] with x h1 h2
              linarith [le_abs_self (u x)]
            exact (volume_euclBall_pos (0 : Fin d → ℝ) zero_lt_one).ne'
              (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hf)⟩
        have hle : m₀ + ε ≤ m₀ := le_csSup hup_glob (by simpa using hge)
        linarith
      have hcov_y : {y | u y < m₀ + ε} ⊆ ⋃ j : ℕ, euclBall 0 (R + (j : ℝ)) := fun y _ ↦ by
        obtain ⟨j, hj⟩ := exists_nat_gt (Real.sqrt (euclNormSq y))
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        change euclNormSq (y - 0) < (R + (j : ℝ)) ^ 2; rw [sub_zero]
        have := pow_lt_pow_left₀ (lt_of_lt_of_le hj (by linarith [hR] : (j : ℝ) ≤ R + (j : ℝ)))
          (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
      have hex_j : ∃ j : ℕ, volume (euclBall 0 (R + (j : ℝ)) ∩ {y | u y < m₀ + ε}) ≠ 0 := by
        by_contra hall; push Not at hall; apply hpos_set
        exact measure_mono_null (fun y hy ↦ by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov_y hy)
          exact Set.mem_iUnion.mpr ⟨j, show _ ∧ _ from ⟨hj, hy⟩⟩) (measure_iUnion_null hall)
      obtain ⟨j, hj⟩ := hex_j
      have hhj := moser_full_harnack_any_ball hd 0 hlam hLam (by positivity : 0 < R + (j : ℝ))
        hA_meas hA_ell hA_bd hsol_v (hm₀_le.mono fun x hx ↦ by linarith)
      have hsub_R : euclBall (0 : Fin d → ℝ) R ⊆ euclBall (0 : Fin d → ℝ) (R + (j : ℝ)) :=
        euclBall_mono hR.le (by linarith)
      refine ae_restrict_of_ae_restrict_of_subset hsub_R (hhj.mono fun x hx ↦ ?_)
      by_contra hgt; push Not at hgt
      apply hj
      refine measure_mono_null (by
        intro y hy himp; have := himp hy.1
        dsimp only [C] at hgt
        have hy_lt : u y < m₀ + ε := hy.2
        have := mul_lt_mul_of_pos_left (by linarith [hy_lt] : u y - m₀ < ε) hC_pos
        linarith)
        (ae_iff.mp ((ae_restrict_iff' (isOpen_euclBall 0 _).measurableSet).mp hx))
    filter_upwards [ae_all_iff.mpr fun j : ℕ ↦ hε_bound ((j : ℝ) + 1)⁻¹ (by positivity),
      ae_restrict_of_ae hm₀_le] with x hx hlo
    have h0 : Tendsto (fun j : ℕ ↦ C * ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul C
    exact le_antisymm (by linarith [ge_of_tendsto h0 (Eventually.of_forall hx)]) hlo
  have hcov : (Set.univ : Set (Fin d → ℝ)) ⊆ ⋃ k : ℕ, euclBall 0 ((k : ℝ) + 1) := fun x _ ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (euclNormSq x))
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change euclNormSq (x - 0) < ((k : ℝ) + 1) ^ 2; rw [sub_zero]
    have := pow_lt_pow_left₀ (lt_of_lt_of_le hk (by linarith : (k : ℝ) ≤ (k : ℝ) + 1))
      (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this
  exact ae_iff.mpr (measure_mono_null (fun x hx ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨k, show _ ∧ _ from ⟨hk, hx⟩⟩) (measure_iUnion_null fun k ↦ by
      have h := hzero_R k
      rw [ae_restrict_iff' (isOpen_euclBall 0 _).measurableSet, ae_iff] at h
      convert h using 1; congr 1; ext a; simp [not_imp]; rfl))

/-- **Moser–Liouville theorem (bounded above, `d ≥ 2`, `W^{1,2}_loc(ℝ^d)`)** ([moser1961]).
This differs from the classical statement by working with `W^{1,2}_loc(ℝ^d)` weak solutions bounded
above a.e. and concluding a.e. constancy via negation of `moser_liouville_bddBelow`. -/
@[main_result, cite moser1961 "Theorem 1 (Liouville corollary)" (relation := adapted)]
theorem moser_liouville_bddAbove {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam M : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol Set.univ A u g)
    (hhigh : ∀ᵐ x ∂volume, u x ≤ M) :
    ∃ c : ℝ, u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨c, hc⟩ := moser_liouville_bddBelow hd (m := -M) hlam hLam hA_meas hA_ell hA_bd
    hu.neg (hhigh.mono fun x hx ↦ by dsimp only [Pi.neg_apply]; linarith)
  exact ⟨-c, hc.mono fun x hx ↦ by dsimp at hx; linarith⟩

/-- **De Giorgi–Nash–Moser oscillation decay (Gilbarg–Trudinger Theorem 8.22,
[gilbargtrudinger2001])** for ANY weak solution `u ∈ W^{1,2}_loc(euclBall z₀ R)` (`d ≥ 2`, local
measurable uniformly elliptic `A`, NO a priori boundedness assumption). This differs from the
textbook statement by formulating the oscillation estimate via `essOsc` with explicit exponent
`α = -log ((C - 1) / (C + 1)) / log 4` on concentric balls. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.22" (relation := adapted)]
theorem degiorgi_nash_moser_osc_decay {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam R : ℝ} (z₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall z₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall z₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol (euclBall z₀ R) A u g) :
    let C := moserLocalHarnackConst d lam Lam
    let θ := (C - 1) / (C + 1)
    let α := -Real.log θ / Real.log 4
    0 < α ∧
    ∀ x ∈ euclBall z₀ (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 2 →
      essOsc u (euclBall x r) ≤
        ((8 : ℝ) ^ α * essOsc u (euclBall z₀ (3 * R / 4))) * (r / R) ^ α := by
  intro C θ α
  have hC_gt1 : 1 < C := moserLocalHarnackConst_gt_one hd hlam
    (elliptic_lam_le_Lam_on (by omega) ⟨z₀, center_mem_euclBall z₀ hR⟩ hLam.le hA_ell hA_bd)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := div_pos (neg_pos.mpr (Real.log_neg hθ_pos hθ_lt1)) hlog4
  have h4α : (4 : ℝ) ^ (-α) = θ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have : Real.log 4 * (-α) = Real.log θ := by dsimp [α]; field_simp [hlog4.ne']
    rw [this, Real.exp_log hθ_pos]
  obtain ⟨M0, _, hM0⟩ := weak_sol_locally_bounded hd z₀ hlam hLam
    (by linarith : 0 < 3 * R / 4) (by linarith) hA_meas hA_ell hA_bd hu
  have hbdd_big : (∃ B, ∀ᵐ y ∂(volume.restrict (euclBall z₀ (3 * R / 4))), u y ≤ B) ∧
      (∃ b, ∀ᵐ y ∂(volume.restrict (euclBall z₀ (3 * R / 4))), b ≤ u y) :=
    ⟨⟨M0, hM0.mono fun y hy ↦ (le_abs_self _).trans hy⟩,
     ⟨-M0, hM0.mono fun y hy ↦ by linarith [neg_abs_le (u y)]⟩⟩
  refine ⟨hα_pos, fun x hx r hr hrR ↦ ?_⟩
  have hbig_sub : euclBall x (R / 2) ⊆ euclBall z₀ (3 * R / 4) :=
    euclBall_subset_of_triangle (by linarith) (by linarith) (by linarith) hx
  have hbdd_sub : ∀ s : ℝ, 0 < s → s ≤ R / 2 →
      (∃ B, ∀ᵐ y ∂(volume.restrict (euclBall x s)), u y ≤ B) ∧
      (∃ b, ∀ᵐ y ∂(volume.restrict (euclBall x s)), b ≤ u y) := fun s hs hsR ↦
    have hsub := (euclBall_mono hs.le hsR).trans hbig_sub
    ⟨⟨M0, ae_restrict_of_ae_restrict_of_subset hsub
        (hM0.mono fun y hy ↦ (le_abs_self _).trans hy)⟩,
     ⟨-M0, ae_restrict_of_ae_restrict_of_subset hsub
        (hM0.mono fun y hy ↦ by linarith [neg_abs_le (u y)])⟩⟩
  have hstep : ∀ s : ℝ, 0 < s → 4 * s ≤ R / 2 →
      essOsc u (euclBall x s) ≤ θ * essOsc u (euclBall x (4 * s)) := by
    intro s hs hsR
    have hsub : euclBall x (4 * s) ⊆ euclBall z₀ R :=
      ((euclBall_mono (by linarith) hsR).trans hbig_sub).trans
        (euclBall_mono (by linarith) (by linarith))
    set M := essSupOn u (euclBall x (4 * s))
    set m := essInfOn u (euclBall x (4 * s))
    have hM_fin := (hbdd_sub (4 * s) (by linarith) hsR).1
    have hm_fin := (hbdd_sub (4 * s) (by linarith) hsR).2
    have hM_ae := ae_le_essSupOn hM_fin (volume_euclBall_pos x (by linarith))
    have hm_ae := essInfOn_le_ae hm_fin (volume_euclBall_pos x (by linarith))
    have hhi := moser_local_harnack_ball hd x hlam hLam hs hA_meas
      (fun y hy ξ ↦ hA_ell y (hsub hy) ξ) (fun y hy ξ ↦ hA_bd y (hsub hy) ξ)
      (((hu.mono hsub).neg).add_const M) (hM_ae.mono fun y hy ↦ by simp; linarith)
    have hlo := moser_local_harnack_ball hd x hlam hLam hs hA_meas
      (fun y hy ξ ↦ hA_ell y (hsub hy) ξ) (fun y hy ξ ↦ hA_bd y (hsub hy) ξ)
      ((hu.mono hsub).add_const (-m)) (hm_ae.mono fun y hy ↦ by simp; linarith)
    have hpos := volume_euclBall_pos x hs
    have hMs_fin := (hbdd_sub s hs (by linarith)).1
    have hms_fin := (hbdd_sub s hs (by linarith)).2
    have h1 : M - essInfOn u (euclBall x s) ≤ C * (M - essSupOn u (euclBall x s)) := by
      have hae : ∀ᵐ y ∂(volume.restrict (euclBall x s)),
          M - u y ≤ C * (M - essSupOn u (euclBall x s)) := by
        filter_upwards [hhi] with y hy
        have hb : essSupOn u (euclBall x s) ≤ M - (M - u y) / C :=
          essSupOn_le_of_ae hms_fin hpos (hy.mono fun w hw ↦ by
            have hCpos : 0 < C := by linarith
            have hdw := (div_le_iff₀ hCpos).mpr (by
              dsimp only [Pi.add_apply, Pi.neg_apply] at hw; linarith :
                M - u y ≤ (M - u w) * C)
            linarith)
        have h' := (div_le_iff₀ (by linarith : 0 < C)).mp
          (by linarith : (M - u y) / C ≤ M - essSupOn u (euclBall x s))
        linarith
      have hb : M - C * (M - essSupOn u (euclBall x s)) ≤ essInfOn u (euclBall x s) :=
        le_essInfOn_of_ae hMs_fin hpos (hae.mono fun y hy ↦ by linarith)
      linarith
    have h2 : essSupOn u (euclBall x s) - m ≤ C * (essInfOn u (euclBall x s) - m) := by
      have hae : ∀ᵐ y ∂(volume.restrict (euclBall x s)),
          u y - m ≤ C * (essInfOn u (euclBall x s) - m) := by
        filter_upwards [hlo] with y hy
        have hb : m + (u y - m) / C ≤ essInfOn u (euclBall x s) :=
          le_essInfOn_of_ae hMs_fin hpos (hy.mono fun w hw ↦ by
            have hCpos : 0 < C := by linarith
            have hdw := (div_le_iff₀ hCpos).mpr (by
              linarith :
                u y - m ≤ (u w - m) * C)
            linarith)
        have h' := (div_le_iff₀ (by linarith : 0 < C)).mp
          (by linarith : (u y - m) / C ≤ essInfOn u (euclBall x s) - m)
        linarith
      have hb : essSupOn u (euclBall x s) ≤ m + C * (essInfOn u (euclBall x s) - m) :=
        essSupOn_le_of_ae hms_fin hpos (hae.mono fun y hy ↦ by linarith)
      linarith
    have hsum : (C + 1) * essOsc u (euclBall x s) ≤ (C - 1) * essOsc u (euclBall x (4 * s)) := by
      unfold essOsc; linarith
    calc essOsc u (euclBall x s)
        ≤ ((C - 1) / (C + 1)) * essOsc u (euclBall x (4 * s)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      _ = θ * essOsc u (euclBall x (4 * s)) := rfl
  have hiter : ∀ k : ℕ,
      essOsc u (euclBall x ((R / 2) / (4 : ℝ) ^ k)) ≤
        θ ^ k * essOsc u (euclBall x (R / 2)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep ((R / 2) / (4 : ℝ) ^ (k + 1)) (by positivity) (by
        rw [show 4 * ((R / 2) / (4 : ℝ) ^ (k + 1)) = (R / 2) / (4 : ℝ) ^ k by
          rw [pow_succ]; field_simp]
        exact div_le_self (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))
      have heq : 4 * ((R / 2) / (4 : ℝ) ^ (k + 1)) = (R / 2) / (4 : ℝ) ^ k := by
        rw [pow_succ]; field_simp
      rw [heq] at hs
      exact hs.trans ((mul_le_mul_of_nonneg_left ih hθ_pos.le).trans_eq (by rw [pow_succ']; ring))
  have hlog_ge : 0 ≤ Real.log ((R / 2) / r) / Real.log 4 :=
    div_nonneg (Real.log_nonneg ((one_le_div hr).mpr hrR)) hlog4.le
  let k : ℕ := Nat.floor (Real.log ((R / 2) / r) / Real.log 4)
  have hk_le : (k : ℝ) ≤ Real.log ((R / 2) / r) / Real.log 4 := Nat.floor_le hlog_ge
  have hk_gt : Real.log ((R / 2) / r) / Real.log 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_k : r ≤ (R / 2) / (4 : ℝ) ^ k := by
    have h1 : (k : ℝ) * Real.log 4 ≤ Real.log ((R / 2) / r) := (le_div_iff₀ hlog4).mp hk_le
    have h2 : (4 : ℝ) ^ k ≤ (R / 2) / r := by
      have := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos (by linarith) hr),
        show (k : ℝ) * Real.log 4 = Real.log ((4 : ℝ) ^ k) by rw [Real.log_pow],
        Real.exp_log (by positivity)] at this
      exact this
    exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left h2 hr.le).trans_eq
      (mul_div_cancel₀ _ hr.ne'))
  have hθk_le : θ ^ k ≤ (8 : ℝ) ^ α * (r / R) ^ α := by
    have h1 : Real.log ((R / 2) / r) < ((k : ℝ) + 1) * Real.log 4 := (div_lt_iff₀ hlog4).mp hk_gt
    have h2 : (R / 2) / r < (4 : ℝ) ^ (k + 1) := by
      have := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (div_pos (by linarith) hr),
        show ((k : ℝ) + 1) * Real.log 4 = Real.log ((4 : ℝ) ^ (k + 1)) by
          rw [Real.log_pow]; push_cast; rfl,
        Real.exp_log (by positivity)] at this
      exact this
    have h3 : ((4 : ℝ) ^ (k + 1))⁻¹ ≤ r / (R / 2) := by
      have := inv_anti₀ (div_pos (by linarith) hr) h2.le; rwa [inv_div] at this
    have h4 : (((4 : ℝ) ^ (k + 1))⁻¹) ^ α ≤ (r / (R / 2)) ^ α :=
      Real.rpow_le_rpow (by positivity) h3 hα_pos.le
    have hLHS : (((4 : ℝ) ^ (k + 1))⁻¹) ^ α = θ ^ (k + 1) := by
      rw [← Real.rpow_natCast (4 : ℝ) (k + 1), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num),
        show -(((k + 1 : ℕ) : ℝ)) * α = (-α) * ((k + 1 : ℕ) : ℝ) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast, h4α]
    rw [hLHS, pow_succ] at h4
    have h5 : θ ^ k ≤ θ⁻¹ * (r / (R / 2)) ^ α := by
      have := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hθ_pos.le)
      rwa [← mul_assoc, mul_comm θ⁻¹ (θ ^ k), mul_assoc, inv_mul_cancel₀ hθ_pos.ne',
        mul_one] at this
    refine h5.trans_eq ?_
    have hθinv : θ⁻¹ = (4 : ℝ) ^ α := by rw [← h4α, Real.rpow_neg (by norm_num), inv_inv]
    rw [hθinv, show r / (R / 2) = 2 * (r / R) by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hmono_x : essOsc u (euclBall x r) ≤ essOsc u (euclBall x ((R / 2) / (4 : ℝ) ^ k)) :=
    essOsc_mono_set (euclBall_mono hr.le hr_le_k)
      (hbdd_sub _ (by positivity)
        (div_le_self (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))).1
      (hbdd_sub _ (by positivity)
        (div_le_self (by linarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))).2
      (volume_euclBall_pos x hr)
  have hmono_z : essOsc u (euclBall x (R / 2)) ≤ essOsc u (euclBall z₀ (3 * R / 4)) :=
    essOsc_mono_set hbig_sub hbdd_big.1 hbdd_big.2
      (volume_euclBall_pos x (by linarith))
  calc essOsc u (euclBall x r)
      ≤ essOsc u (euclBall x ((R / 2) / (4 : ℝ) ^ k)) := hmono_x
    _ ≤ θ ^ k * essOsc u (euclBall x (R / 2)) := hiter k
    _ ≤ θ ^ k * essOsc u (euclBall z₀ (3 * R / 4)) :=
        mul_le_mul_of_nonneg_left hmono_z (by positivity)
    _ ≤ ((8 : ℝ) ^ α * (r / R) ^ α) * essOsc u (euclBall z₀ (3 * R / 4)) :=
        mul_le_mul_of_nonneg_right hθk_le
          (essOsc_nonneg hbdd_big.1 hbdd_big.2 (volume_euclBall_pos z₀ (by linarith)))
    _ = ((8 : ℝ) ^ α * essOsc u (euclBall z₀ (3 * R / 4))) * (r / R) ^ α := by ring

/-- **Pointwise De Giorgi–Nash–Moser `C^{0,α}` Hölder continuity** ([gilbargtrudinger2001],
Theorem 8.22) for any continuous weak solution `u ∈ W^{1,2}_loc(euclBall z₀ R)` (`d ≥ 2`, local
measurable uniformly elliptic `A`). This differs from the textbook statement by assuming continuity
on `euclBall z₀ (3 * R / 4)` to state the pointwise Hölder bound directly for `u`. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.22" (relation := adapted)]
theorem degiorgi_nash_moser_pointwise_holder {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam R : ℝ} (z₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall z₀ R, ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall z₀ R, ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hu : IsWeakEllipticSol (euclBall z₀ R) A u g)
    (hcont : ContinuousOn u (euclBall z₀ (3 * R / 4))) :
    let C := moserLocalHarnackConst d lam Lam
    let θ := (C - 1) / (C + 1)
    let α := -Real.log θ / Real.log 4
    0 < α ∧
    ∀ x ∈ euclBall z₀ (R / 4), ∀ y ∈ euclBall z₀ (R / 4),
      |u x - u y| ≤
        ((8 : ℝ) ^ α * (2 : ℝ) ^ α * essOsc u (euclBall z₀ (3 * R / 4))) *
          (Real.sqrt (euclNormSq (x - y)) / R) ^ α := by
  intro C θ α
  obtain ⟨hα_pos, hosc⟩ := degiorgi_nash_moser_osc_decay hd z₀ hlam hLam hR
    hA_meas hA_ell hA_bd hu
  obtain ⟨M0, _, hM0⟩ := weak_sol_locally_bounded hd z₀ hlam hLam
    (by linarith : 0 < 3 * R / 4) (by linarith) hA_meas hA_ell hA_bd hu
  have hosc_nn : 0 ≤ essOsc u (euclBall z₀ (3 * R / 4)) :=
    essOsc_nonneg ⟨M0, hM0.mono fun w hw ↦ (le_abs_self _).trans hw⟩
      ⟨-M0, hM0.mono fun w hw ↦ by linarith [neg_abs_le (u w)]⟩
      (volume_euclBall_pos z₀ (by linarith))
  refine ⟨hα_pos, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [euclNormSq, sub_self, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
    rw [abs_zero, zero_div, Real.zero_rpow hα_pos.ne', mul_zero]
  set ρ : ℝ := Real.sqrt (euclNormSq (x - y))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by
    by_contra h0; push Not at h0
    have hz : euclNormSq (x - y) = 0 := le_antisymm h0 (euclNormSq_nonneg _)
    apply hxy; ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j - y j))).mp hz i
      (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi])
  have hρ_lt : ρ < R / 2 := by
    have hx' : Real.sqrt (euclNormSq (x - z₀)) < R / 4 := (Real.sqrt_lt' (by linarith)).mpr hx
    have hy' : Real.sqrt (euclNormSq (y - z₀)) < R / 4 := (Real.sqrt_lt' (by linarith)).mpr hy
    have htri := euclNormSq_sub_le_sq_add z₀ x y
    have hsym : euclNormSq (z₀ - y) = euclNormSq (y - z₀) := by
      have : z₀ - y = -(y - z₀) := by abel
      rw [this, euclNormSq_neg]
    rw [hsym] at htri; linarith
  have hle_r : ∀ r : ℝ, ρ < r → r ≤ R / 2 → |u x - u y| ≤ essOsc u (euclBall x r) := by
    intro r hρr hrR
    have hsub_r : euclBall x r ⊆ euclBall z₀ (3 * R / 4) :=
      euclBall_subset_of_triangle (by linarith) (by linarith) (by linarith) hx
    have hM_fin : ∃ B, ∀ᵐ w ∂(volume.restrict (euclBall x r)), u w ≤ B :=
      ⟨M0, ae_restrict_of_ae_restrict_of_subset hsub_r
        (hM0.mono fun w hw ↦ (le_abs_self _).trans hw)⟩
    have hm_fin : ∃ b, ∀ᵐ w ∂(volume.restrict (euclBall x r)), b ≤ u w :=
      ⟨-M0, ae_restrict_of_ae_restrict_of_subset hsub_r
        (hM0.mono fun w hw ↦ by linarith [neg_abs_le (u w)])⟩
    have hpt_bd : ∀ z ∈ euclBall x r,
        essInfOn u (euclBall x r) ≤ u z ∧ u z ≤ essSupOn u (euclBall x r) := fun z hz ↦ by
      have hzr : z ∈ euclBall z₀ (3 * R / 4) := hsub_r hz
      have hM_ae := ae_le_essSupOn hM_fin (volume_euclBall_pos x (by linarith))
      have hm_ae := essInfOn_le_ae hm_fin (volume_euclBall_pos x (by linarith))
      constructor
      · by_contra hlt; push Not at hlt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont z hzr
          (essInfOn u (euclBall x r) - u z) (by linarith)
        have hopen := (isOpen_euclBall x r).inter (Metric.isOpen_ball (x := z) (ε := δ))
        have hpos : 0 < volume (euclBall x r ∩ Metric.ball z δ) :=
          hopen.measure_pos volume ⟨z, hz, Metric.mem_ball_self hδ⟩
        exact hpos.ne' (by
          have hf : ∀ᵐ w ∂(volume.restrict (euclBall x r ∩ Metric.ball z δ)), False := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hm_ae,
              self_mem_ae_restrict hopen.measurableSet] with w hmw hw
            have := hball w (hsub_r hw.1) hw.2
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
          simpa using hf)
      · by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont z hzr
          (u z - essSupOn u (euclBall x r)) (by linarith)
        have hopen := (isOpen_euclBall x r).inter (Metric.isOpen_ball (x := z) (ε := δ))
        have hpos : 0 < volume (euclBall x r ∩ Metric.ball z δ) :=
          hopen.measure_pos volume ⟨z, hz, Metric.mem_ball_self hδ⟩
        exact hpos.ne' (by
          have hf : ∀ᵐ w ∂(volume.restrict (euclBall x r ∩ Metric.ball z δ)), False := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hM_ae,
              self_mem_ae_restrict hopen.measurableSet] with w hMw hw
            have := hball w (hsub_r hw.1) hw.2
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          simpa using hf)
    have hxb := hpt_bd x (center_mem_euclBall x (by linarith))
    have hyb := hpt_bd y (by
      change euclNormSq (y - x) < r ^ 2
      have hsym : euclNormSq (y - x) = euclNormSq (x - y) := by
        have : y - x = -(x - y) := by abel
        rw [this, euclNormSq_neg]
      rw [hsym]
      have := pow_lt_pow_left₀ hρr (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (euclNormSq_nonneg _)] at this)
    unfold essOsc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Apply `hosc` with `r = min (2 * ρ) (R / 2)`!
  set r : ℝ := min (2 * ρ) (R / 2)
  have hρr : ρ < r := lt_min (by linarith) hρ_lt
  have hrR : r ≤ R / 2 := min_le_right _ _
  calc |u x - u y|
      ≤ essOsc u (euclBall x r) := hle_r r hρr hrR
    _ ≤ ((8 : ℝ) ^ α * essOsc u (euclBall z₀ (3 * R / 4))) * (r / R) ^ α :=
        hosc x hx r (by linarith) hrR
    _ ≤ ((8 : ℝ) ^ α * essOsc u (euclBall z₀ (3 * R / 4))) * (2 * ρ / R) ^ α := by
        gcongr; exact min_le_left _ _
    _ = ((8 : ℝ) ^ α * (2 : ℝ) ^ α * essOsc u (euclBall z₀ (3 * R / 4))) * (ρ / R) ^ α := by
        rw [show 2 * ρ / R = 2 * (ρ / R) by ring, Real.mul_rpow (by norm_num) (by positivity)]; ring

/-! ## Section 7: `C¹` Compatibility Corollaries -/

section C1Compat

/-- `C¹` compatibility corollary ([gilbargtrudinger2001], Theorem 8.20): every `ContDiff ℝ 1`
solution of `-div(A ∇u) = 0` on `euclBall x₀ (4 * R)` satisfies the local Moser Harnack inequality
(`d ≥ 2`). This differs from the general weak-solution theorem by specializing to `C¹` solutions
with pointwise bounds. -/
@[main_result, cite gilbargtrudinger2001 "Theorem 8.20" (relation := adapted)]
theorem moser_local_harnack_ball_c1 {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam R : ℝ} (x₀ : Fin d → ℝ)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ∈ euclBall x₀ (4 * R), ∀ ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ∈ euclBall x₀ (4 * R), ∀ ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_nn : ∀ x ∈ euclBall x₀ (4 * R), 0 ≤ u x)
    (hsol : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ euclBall x₀ (4 * R) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x ∈ euclBall x₀ R, ∀ y ∈ euclBall x₀ R,
      u x ≤ moserLocalHarnackConst d lam Lam * u y := by
  have hae := moser_local_harnack_ball hd x₀ hlam hLam hR hA_meas hA_ell hA_bd
    (isWeakEllipticSol_of_contDiff (euclBall x₀ (4 * R)) hu hsol)
    (ae_restrict_of_forall_mem (isOpen_euclBall x₀ _).measurableSet hu_nn)
  intro x hx y hy
  by_contra hgt; push Not at hgt
  let ε : ℝ := (u x - moserLocalHarnackConst d lam Lam * u y) /
    (2 * (1 + moserLocalHarnackConst d lam Lam))
  have hC_pos : 0 < moserLocalHarnackConst d lam Lam :=
    lt_trans zero_lt_one (moserLocalHarnackConst_gt_one hd hlam
      (elliptic_lam_le_Lam_on (by omega) ⟨x₀, center_mem_euclBall x₀ (by positivity)⟩
        hLam.le hA_ell hA_bd))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δx, hδx, hbx⟩ := Metric.continuous_iff.mp hu.continuous x ε hε
  obtain ⟨δy, hδy, hby⟩ := Metric.continuous_iff.mp hu.continuous y ε hε
  have hUx : 0 < volume (euclBall x₀ R ∩ Metric.ball x δx) :=
    ((isOpen_euclBall x₀ R).inter Metric.isOpen_ball).measure_pos volume
      ⟨x, hx, Metric.mem_ball_self hδx⟩
  have hUy : 0 < volume (euclBall x₀ R ∩ Metric.ball y δy) :=
    ((isOpen_euclBall x₀ R).inter Metric.isOpen_ball).measure_pos volume
      ⟨y, hy, Metric.mem_ball_self hδy⟩
  have hfx : ∀ᵐ x' ∂(volume.restrict (euclBall x₀ R ∩ Metric.ball x δx)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
      self_mem_ae_restrict ((isOpen_euclBall x₀ R).inter Metric.isOpen_ball).measurableSet]
      with x' hx' hmemx
    have hfy : ∀ᵐ y' ∂(volume.restrict (euclBall x₀ R ∩ Metric.ball y δy)), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hx',
        self_mem_ae_restrict ((isOpen_euclBall x₀ R).inter Metric.isOpen_ball).measurableSet]
        with y' hy' hmemy
      have h1 := hbx x' hmemx.2; rw [Real.dist_eq] at h1
      have h2 := hby y' hmemy.2; rw [Real.dist_eq] at h2
      have : (1 + moserLocalHarnackConst d lam Lam) * ε =
          (u x - moserLocalHarnackConst d lam Lam * u y) / 2 := by
        dsimp [ε]; field_simp [(by linarith : 0 < 1 + moserLocalHarnackConst d lam Lam).ne']
      nlinarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    exact hUy.ne' (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfy)
  exact hUx.ne' (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfx)

/-- `C¹` compatibility corollary ([moser1961]): Moser–Liouville (bounded below) for
`ContDiff ℝ 1` entire solutions (`d ≥ 2`). This differs from the general weak-solution theorem by
specializing to `C¹` solutions and concluding pointwise constancy. -/
@[main_result, cite moser1961 "Theorem 1 (Liouville corollary)" (relation := adapted)]
theorem moser_liouville_bddBelow_c1 {d : ℕ} (hd : 2 ≤ d)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam m : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hlow : ∀ x, m ≤ u x)
    (hsol : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0) :
    ∀ x y, u x = u y := by
  obtain ⟨c, hc⟩ := moser_liouville_bddBelow hd hlam hLam hA_meas hA_ell hA_bd
    (isWeakEllipticSol_of_contDiff Set.univ hu (fun φ h1 h2 _ ↦ hsol φ h1 h2))
    (Eventually.of_forall hlow)
  have hconst : ∀ x, u x = c := fun x ↦ by
    by_contra hne
    obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp hu.continuous x (|u x - c| / 2)
      (by positivity [abs_pos.mpr (sub_ne_zero.mpr hne)])
    have hpos : 0 < volume (Metric.ball x δ) :=
      Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hδ⟩
    exact hpos.ne' (by
      have hf : ∀ᵐ y ∂(volume.restrict (Metric.ball x δ)), False := by
        filter_upwards [ae_restrict_of_ae hc,
          self_mem_ae_restrict Metric.isOpen_ball.measurableSet] with y hy hmy
        have := hb y hmy; rw [Real.dist_eq, hy] at this
        have : |u x - c| < |u x - c| / 2 := by simpa [abs_sub_comm] using this
        linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
      simpa [Measure.restrict_apply_univ] using ae_iff.mp hf)
  intro x y; rw [hconst x, hconst y]

end C1Compat

end MainTheorems

end OptimizationDynamics.PDE.Elliptic.DeGiorgiNashMoserComplete
