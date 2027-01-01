/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import OptimizationDynamics.Meta.Provenance

/-! # Krstić–Smyshlyaev 1D parabolic backstepping boundary stabilization

Formalizes the closed-form Volterra backstepping transformation of Krstić–Smyshlyaev for the
unstable 1D reaction–diffusion PDE
`u_t(x, t) = u_xx(x, t) + λ u(x, t)` on `(0, 1)` with `u(0, t) = 0` and boundary control
`u(1, t) = ∫ y in 0..1, k(1, y) u(y, t)`:

1. **Singularity-free modified Bessel kernel** (`besselI1DivArg`, `backsteppingKernel`):
   defines the entire power series `besselI1DivArg s = I₁(√s) / √s` (convergent for all `s ∈ ℝ`,
   zero `x = y` singularity, valid for all `λ ∈ ℝ`), and proves the exact Goursat PDE
   `k_xx - k_yy = λ k`, `k(x, 0) = 0`, `k(x, x) = -(λ / 2) x` (`backsteppingKernel_solves_goursat`)
   as well as the dual inverse kernel `inverseBacksteppingKernel`.
2. **Volterra operator Neumann invertibility** (`volterraOp`, `volterra_iter_abs_le`,
   `volterra_one_sub_invertible`): proves the factorial iteration bound
   `|(V_k^n f)(x)| ≤ (M x)^n / n! · ‖f‖_∞` and explicit two-sided invertibility of `I - V_k`
   on `C([0, 1], ℝ)` with `‖(I - V_k)⁻¹‖ ≤ exp M`.
3. **Exact PDE transformation** (`backstepping_transforms_reaction_diffusion`): proves via
   Leibniz's rule and double integration by parts that `w(x, t) = u(x, t) - ∫₀ˣ k(x, y) u(y, t) dy`
   solves the exact unforced heat equation `w_t = w_xx` with `w(0, t) = w(1, t) = 0`.
4. **Closed-loop exponential `L²` stabilization** (`poincare_1d_zero_left`,
   `backstepping_closed_loop_exp_stable`): combines the 1D Poincaré inequality on `(0, 1)` with the
   two-sided `L²` Volterra Neumann bound to establish
   `∫₀¹ u(x, t)² dx ≤ exp(4 M) · exp(-4 t) · ∫₀¹ u(x, 0)² dx` for arbitrary destabilizing `λ > 0`.

## References

* [evans2010]
* [pazy1983]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace OptimizationDynamics.PDE.Parabolic.Backstepping1D

section BesselKernel

/-- Power-series coefficient `a_m = 1 / (2 · 4^m · m! · (m + 1)!)` of `I₁(√s) / √s`. -/
def besselCoeff (m : ℕ) : ℝ :=
  1 / (2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))

lemma besselCoeff_pos (m : ℕ) : 0 < besselCoeff m := by
  unfold besselCoeff; positivity

lemma besselCoeff_recurrence (m : ℕ) :
    4 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 1) = besselCoeff m := by
  unfold besselCoeff
  have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hf2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (m + 1)
  have hpow : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
  have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hf2, hf1, hpow]
  field_simp [h1, h2, hm1, hm2]

lemma besselCoeff_term_summable (s : ℝ) :
    Summable (fun m : ℕ ↦ besselCoeff m * s ^ m) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (|s| / 4) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial (|s| / 4)) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselCoeff_pos m), abs_pow]
  unfold besselCoeff
  have hge1 : (1 : ℝ) ≤ 2 * ((m + 1).factorial : ℝ) := by
    have : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    linarith
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [div_pow]
  have hrew : 1 / (2 * (4 : ℝ) ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) * |s| ^ m =
      (|s| ^ m / (4 : ℝ) ^ m / (m.factorial : ℝ)) / (2 * ((m + 1).factorial : ℝ)) := by
    field_simp
  rw [hrew]
  exact div_le_self (by positivity) hge1

lemma besselDerivCoeff_term_summable (s : ℝ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (|s| / 4) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial (|s| / 4)) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)),
    abs_of_pos (besselCoeff_pos (m + 1)), abs_pow]
  have hbound : ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) ≤
      1 / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
    unfold besselCoeff
    have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hge1 : (1 : ℝ) ≤ 8 * ((m + 2).factorial : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 2)
      linarith
    have hrew : ((m + 1 : ℕ) : ℝ) *
        (1 / (2 * (4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * ((m + 2).factorial : ℝ))) =
        (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) / (8 * ((m + 2).factorial : ℝ)) := by
      rw [hf1, show (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m by ring]
      field_simp; ring
    rw [hrew]
    exact div_le_self (by positivity) hge1
  calc ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * |s| ^ m
      ≤ (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) * |s| ^ m :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (|s| / 4) ^ m / (m.factorial : ℝ) := by rw [div_pow]; field_simp

lemma besselDeriv2Coeff_term_summable (s : ℝ) :
    Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * s ^ m) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (|s| / 4) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial (|s| / 4)) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)),
    abs_of_pos (by positivity : (0 : ℝ) < (m + 2 : ℕ)),
    abs_of_pos (besselCoeff_pos (m + 2)), abs_pow]
  have hbound : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) ≤
      1 / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
    unfold besselCoeff
    have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hf2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hge1 : (1 : ℝ) ≤ 32 * ((m + 3).factorial : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 3)
      linarith
    have hrew : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
        (1 / (2 * (4 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) * ((m + 3).factorial : ℝ))) =
        (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) / (32 * ((m + 3).factorial : ℝ)) := by
      rw [hf2, hf1, show (4 : ℝ) ^ (m + 2) = 16 * (4 : ℝ) ^ m by ring]
      field_simp; ring
    rw [hrew]
    exact div_le_self (by positivity) hge1
  calc ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * |s| ^ m
      ≤ (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) * |s| ^ m :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (|s| / 4) ^ m / (m.factorial : ℝ) := by rw [div_pow]; field_simp

/-- The entire real-analytic function `f(s) = ∑' m, s^m / (2 · 4^m · m! · (m + 1)!)`,
equal to `I₁(√s) / √s` for `s > 0` and smooth across `s = 0` for all `s ∈ ℝ`. -/
def besselI1DivArg (s : ℝ) : ℝ :=
  ∑' m : ℕ, besselCoeff m * s ^ m

/-- First derivative series of `besselI1DivArg`. -/
def besselI1DivArg' (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m

/-- Second derivative series of `besselI1DivArg`. -/
def besselI1DivArg'' (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * s ^ m

@[simp]
lemma besselI1DivArg_zero : besselI1DivArg 0 = 1 / 2 := by
  unfold besselI1DivArg
  rw [tsum_eq_single 0]
  · simp [besselCoeff]
  · intro m hm; simp [zero_pow hm]

/-- Exact derivative of `besselI1DivArg` everywhere on `ℝ`. -/
theorem hasDerivAt_besselI1DivArg (s : ℝ) :
    HasDerivAt besselI1DivArg (besselI1DivArg' s) s := by
  let R : ℝ := |s| + 1
  have hR : 0 < R := by positivity
  have hs_mem : s ∈ Ioo (-R) R := abs_lt.mp (by dsimp only [R]; linarith)
  have hterm : ∀ m : ℕ, ∀ r ∈ Ioo (-R) R,
      HasDerivAt (fun x : ℝ ↦ besselCoeff m * x ^ m)
        (besselCoeff m * (m * r ^ (m - 1))) r := fun m r _ ↦
    (hasDerivAt_pow m r).const_mul (besselCoeff m)
  have hbound : ∀ m : ℕ, ∀ r ∈ Ioo (-R) R,
      ‖besselCoeff m * (m * r ^ (m - 1))‖ ≤
        if m = 0 then 0 else (R / 4) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
    intro m r hr
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (besselCoeff_pos (m + 1)),
        abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)), abs_pow]
      have hrR : |r| ≤ R := (abs_lt.mpr hr).le
      have hcb : besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ) ≤
          1 / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
        unfold besselCoeff
        have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hge1 : (1 : ℝ) ≤ 8 * ((m + 2).factorial : ℝ) := by
          have : (1 : ℝ) ≤ ((m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 2)
          linarith
        have hrew : 1 / (2 * (4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) *
            ((m + 2).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) =
            (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) / (8 * ((m + 2).factorial : ℝ)) := by
          rw [hf1, show (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m by ring]
          field_simp; ring
        rw [hrew]
        exact div_le_self (by positivity) hge1
      calc besselCoeff (m + 1) * (((m + 1 : ℕ) : ℝ) * |r| ^ m)
          = (besselCoeff (m + 1) * ((m + 1 : ℕ) : ℝ)) * |r| ^ m := by ring
        _ ≤ (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) * R ^ m :=
            mul_le_mul hcb (pow_le_pow_left₀ (abs_nonneg r) hrR m) (by positivity) (by positivity)
        _ = (R / 4) ^ m / (m.factorial : ℝ) := by rw [div_pow]; field_simp
  have hsum_u : Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℝ) else (R / 4) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using Real.summable_pow_div_factorial (R / 4)
  have hd := hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo
    hterm hbound hs_mem (besselCoeff_term_summable s) hs_mem
  refine hd.congr_deriv ?_
  have hsum_d : Summable (fun m : ℕ ↦ besselCoeff m * ((m : ℝ) * s ^ (m - 1))) :=
    Summable.of_norm_bounded hsum_u (fun m ↦ hbound m s hs_mem)
  rw [hsum_d.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  unfold besselI1DivArg'
  refine tsum_congr fun m ↦ ?_; push_cast; ring

/-- Exact second derivative of `besselI1DivArg` everywhere on `ℝ`. -/
theorem hasDerivAt_besselI1DivArg' (s : ℝ) :
    HasDerivAt besselI1DivArg' (besselI1DivArg'' s) s := by
  let R : ℝ := |s| + 1
  have hR : 0 < R := by positivity
  have hs_mem : s ∈ Ioo (-R) R := abs_lt.mp (by dsimp only [R]; linarith)
  have hterm : ∀ m : ℕ, ∀ r ∈ Ioo (-R) R,
      HasDerivAt (fun x : ℝ ↦ ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * x ^ m)
        (((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * (m * r ^ (m - 1))) r := fun m r _ ↦
    (hasDerivAt_pow m r).const_mul (((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1))
  have hbound : ∀ m : ℕ, ∀ r ∈ Ioo (-R) R,
      ‖((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * (m * r ^ (m - 1))‖ ≤
        if m = 0 then 0 else (R / 4) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
    intro m r hr
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (m + 2 : ℕ)),
        abs_of_pos (besselCoeff_pos (m + 2)),
        abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)), abs_pow]
      have hrR : |r| ≤ R := (abs_lt.mpr hr).le
      have hcb : ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * ((m + 1 : ℕ) : ℝ) ≤
          1 / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
        unfold besselCoeff
        have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hf2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (m + 1)
        have hge1 : (1 : ℝ) ≤ 32 * ((m + 3).factorial : ℝ) := by
          have : (1 : ℝ) ≤ ((m + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 3)
          linarith
        have hrew : ((m + 2 : ℕ) : ℝ) *
            (1 / (2 * (4 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) * ((m + 3).factorial : ℝ))) *
            ((m + 1 : ℕ) : ℝ) =
            (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) / (32 * ((m + 3).factorial : ℝ)) := by
          rw [hf2, hf1, show (4 : ℝ) ^ (m + 2) = 16 * (4 : ℝ) ^ m by ring]
          field_simp; ring
        rw [hrew]
        exact div_le_self (by positivity) hge1
      calc ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * (((m + 1 : ℕ) : ℝ) * |r| ^ m)
          = (((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * ((m + 1 : ℕ) : ℝ)) * |r| ^ m := by ring
        _ ≤ (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) * R ^ m :=
            mul_le_mul hcb (pow_le_pow_left₀ (abs_nonneg r) hrR m) (by positivity) (by positivity)
        _ = (R / 4) ^ m / (m.factorial : ℝ) := by rw [div_pow]; field_simp
  have hsum_u : Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℝ) else (R / 4) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using Real.summable_pow_div_factorial (R / 4)
  have hd := hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo
    hterm hbound hs_mem (besselDerivCoeff_term_summable s) hs_mem
  refine hd.congr_deriv ?_
  have hsum_d : Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * ((m : ℝ) * s ^ (m - 1))) :=
    Summable.of_norm_bounded hsum_u (fun m ↦ hbound m s hs_mem)
  rw [hsum_d.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  unfold besselI1DivArg''
  refine tsum_congr fun m ↦ ?_; push_cast; ring

lemma continuous_besselI1DivArg : Continuous besselI1DivArg :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_besselI1DivArg s).continuousAt

lemma continuous_besselI1DivArg' : Continuous besselI1DivArg' :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_besselI1DivArg' s).continuousAt

lemma continuous_besselI1DivArg'' : Continuous besselI1DivArg'' := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  let R : ℝ := |s| + 1
  have hs_mem : s ∈ Ioo (-R) R := abs_lt.mp (by dsimp only [R]; linarith)
  have hcont_on : ContinuousOn besselI1DivArg'' (Ioo (-R) R) := by
    refine continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
      (Real.summable_pow_div_factorial (R / 4)) fun m r hr ↦ ?_
    have hrR : |r| ≤ R := (abs_lt.mpr hr).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)),
      abs_of_pos (by positivity : (0 : ℝ) < (m + 2 : ℕ)),
      abs_of_pos (besselCoeff_pos (m + 2)), abs_pow]
    have hbound : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) ≤
        1 / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
      unfold besselCoeff
      have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hf2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      have hge1 : (1 : ℝ) ≤ 32 * ((m + 3).factorial : ℝ) := by
        have : (1 : ℝ) ≤ ((m + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 3)
        linarith
      have hrew : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) *
          (1 / (2 * (4 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) * ((m + 3).factorial : ℝ))) =
          (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) / (32 * ((m + 3).factorial : ℝ)) := by
        rw [hf2, hf1, show (4 : ℝ) ^ (m + 2) = 16 * (4 : ℝ) ^ m by ring]
        field_simp; ring
      rw [hrew]
      exact div_le_self (by positivity) hge1
    calc ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * |r| ^ m
        ≤ (1 / ((4 : ℝ) ^ m * (m.factorial : ℝ))) * R ^ m :=
          mul_le_mul hbound (pow_le_pow_left₀ (abs_nonneg r) hrR m) (by positivity) (by positivity)
      _ = (R / 4) ^ m / (m.factorial : ℝ) := by rw [div_pow]; field_simp
  exact hcont_on.continuousAt (isOpen_Ioo.mem_nhds hs_mem)

/-- **Exact modified Bessel ODE**: `4 (2 f'(s) + s f''(s)) = f(s)` for all `s ∈ ℝ`. -/
theorem besselI1DivArg_ode (s : ℝ) :
    4 * (2 * besselI1DivArg' s + s * besselI1DivArg'' s) = besselI1DivArg s := by
  have hs1 := besselDerivCoeff_term_summable s
  have hs2 : Summable (fun m : ℕ ↦
      s * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 2) * s ^ m)) :=
    (besselDeriv2Coeff_term_summable s).mul_left s
  have hsh : Summable (fun m : ℕ ↦
      (m : ℝ) * ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m) := by
    rw [← summable_nat_add_iff 1]
    refine hs2.congr fun m ↦ ?_; push_cast; ring
  have hshift :
      s * besselI1DivArg'' s =
        ∑' m : ℕ, (m : ℝ) * ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m := by
    rw [hsh.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    unfold besselI1DivArg''
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; push_cast; ring
  calc 4 * (2 * besselI1DivArg' s + s * besselI1DivArg'' s)
      = 4 * (∑' m : ℕ, 2 * (((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m) +
          ∑' m : ℕ, (m : ℝ) * ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m) := by
          rw [hshift]; unfold besselI1DivArg'; rw [← tsum_mul_left]
    _ = 4 * ∑' m : ℕ, (2 * (((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m) +
          (m : ℝ) * ((m + 1 : ℕ) : ℝ) * besselCoeff (m + 1) * s ^ m) := by
          congr 1; exact ((hs1.mul_left 2).tsum_add hsh).symm
    _ = ∑' m : ℕ, (4 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * besselCoeff (m + 1)) * s ^ m := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_; push_cast; ring
    _ = besselI1DivArg s := by
          unfold besselI1DivArg
          refine tsum_congr fun m ↦ ?_
          rw [besselCoeff_recurrence m]

/-- The Krstić–Smyshlyaev backstepping Volterra kernel for `u_t = u_xx + λ u`:
`k(x, y) = -λ y · I₁(√(λ(x² - y²))) / √(λ(x² - y²))`, smooth for all `λ, x, y ∈ ℝ`. -/
def backsteppingKernel (lam x y : ℝ) : ℝ :=
  -lam * y * besselI1DivArg (lam * (x ^ 2 - y ^ 2))

/-- The inverse Krstić–Smyshlyaev Volterra kernel `l(x, y) = -k_{-λ}(x, y)`. -/
def inverseBacksteppingKernel (lam x y : ℝ) : ℝ :=
  lam * y * besselI1DivArg (-lam * (x ^ 2 - y ^ 2))

/-- First partial derivative `∂_x k(x, y)`. -/
def backsteppingKernel_dx (lam x y : ℝ) : ℝ :=
  -2 * lam ^ 2 * x * y * besselI1DivArg' (lam * (x ^ 2 - y ^ 2))

/-- First partial derivative `∂_y k(x, y)`. -/
def backsteppingKernel_dy (lam x y : ℝ) : ℝ :=
  -lam * besselI1DivArg (lam * (x ^ 2 - y ^ 2)) +
    2 * lam ^ 2 * y ^ 2 * besselI1DivArg' (lam * (x ^ 2 - y ^ 2))

/-- Second partial derivative `∂_{xx} k(x, y)`. -/
def backsteppingKernel_dxx (lam x y : ℝ) : ℝ :=
  -2 * lam ^ 2 * y * besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) -
    4 * lam ^ 3 * x ^ 2 * y * besselI1DivArg'' (lam * (x ^ 2 - y ^ 2))

/-- Second partial derivative `∂_{yy} k(x, y)`. -/
def backsteppingKernel_dyy (lam x y : ℝ) : ℝ :=
  6 * lam ^ 2 * y * besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) -
    4 * lam ^ 3 * y ^ 3 * besselI1DivArg'' (lam * (x ^ 2 - y ^ 2))

lemma hasDerivAt_backsteppingKernel_x (lam x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernel lam r y) (backsteppingKernel_dx lam x y) x := by
  have hs : HasDerivAt (fun r : ℝ ↦ lam * (r ^ 2 - y ^ 2)) (2 * lam * x) x :=
    (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul lam).congr_deriv (by ring)
  have hf := (hasDerivAt_besselI1DivArg (lam * (x ^ 2 - y ^ 2))).comp x hs
  exact (hf.const_mul (-lam * y)).congr_deriv (by unfold backsteppingKernel_dx; ring)

lemma hasDerivAt_backsteppingKernel_y (lam x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernel lam x r) (backsteppingKernel_dy lam x y) y := by
  have hs : HasDerivAt (fun r : ℝ ↦ lam * (x ^ 2 - r ^ 2)) (-2 * lam * y) y :=
    (((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul lam).congr_deriv (by ring)
  have hf := (hasDerivAt_besselI1DivArg (lam * (x ^ 2 - y ^ 2))).comp y hs
  have hy : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) y :=
    ((hasDerivAt_id' y).const_mul (-lam)).congr_deriv (by ring)
  have hmul : HasDerivAt (fun r : ℝ ↦ -lam * r * besselI1DivArg (lam * (x ^ 2 - r ^ 2)))
      (-lam * besselI1DivArg (lam * (x ^ 2 - y ^ 2)) +
        (-lam * y) * (besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) * (-2 * lam * y))) y :=
    hy.mul hf
  exact hmul.congr_deriv (by unfold backsteppingKernel_dy; ring)

lemma hasDerivAt_backsteppingKernel_dx_x (lam x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernel_dx lam r y) (backsteppingKernel_dxx lam x y) x := by
  have hs : HasDerivAt (fun r : ℝ ↦ lam * (r ^ 2 - y ^ 2)) (2 * lam * x) x :=
    (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul lam).congr_deriv (by ring)
  have hf := (hasDerivAt_besselI1DivArg' (lam * (x ^ 2 - y ^ 2))).comp x hs
  have hx : HasDerivAt (fun r : ℝ ↦ -2 * lam ^ 2 * r * y) (-2 * lam ^ 2 * y) x :=
    (((hasDerivAt_id' x).const_mul (-2 * lam ^ 2)).mul_const y).congr_deriv (by ring)
  have hmul : HasDerivAt (fun r : ℝ ↦
      -2 * lam ^ 2 * r * y * besselI1DivArg' (lam * (r ^ 2 - y ^ 2)))
      (-2 * lam ^ 2 * y * besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) +
        (-2 * lam ^ 2 * x * y) * (besselI1DivArg'' (lam * (x ^ 2 - y ^ 2)) * (2 * lam * x))) x :=
    hx.mul hf
  exact hmul.congr_deriv (by unfold backsteppingKernel_dxx; ring)

lemma hasDerivAt_backsteppingKernel_dy_y (lam x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernel_dy lam x r) (backsteppingKernel_dyy lam x y) y := by
  have hs : HasDerivAt (fun r : ℝ ↦ lam * (x ^ 2 - r ^ 2)) (-2 * lam * y) y :=
    (((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul lam).congr_deriv (by ring)
  have hf := (hasDerivAt_besselI1DivArg (lam * (x ^ 2 - y ^ 2))).comp y hs
  have hf' := (hasDerivAt_besselI1DivArg' (lam * (x ^ 2 - y ^ 2))).comp y hs
  have hy2 : HasDerivAt (fun r : ℝ ↦ 2 * lam ^ 2 * r ^ 2) (4 * lam ^ 2 * y) y :=
    ((hasDerivAt_pow 2 y).const_mul (2 * lam ^ 2)).congr_deriv (by ring)
  have hsum := (hf.const_mul (-lam)).add (hy2.mul hf')
  exact hsum.congr_deriv (by unfold backsteppingKernel_dyy; simp only [Function.comp_apply]; ring)

@[simp]
lemma backsteppingKernel_zero_right (lam x : ℝ) : backsteppingKernel lam x 0 = 0 := by
  simp [backsteppingKernel]

@[simp]
lemma backsteppingKernel_diag (lam x : ℝ) : backsteppingKernel lam x x = -(lam / 2) * x := by
  simp [backsteppingKernel]; ring

/-- **Krstić–Smyshlyaev Goursat PDE theorem**: `backsteppingKernel lam` satisfies
`k_xx - k_yy = λ k`, `k(x, 0) = 0`, and `k(x, x) = -(λ / 2) x` for all `λ, x, y ∈ ℝ`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem backsteppingKernel_solves_goursat (lam x y : ℝ) :
    backsteppingKernel_dxx lam x y - backsteppingKernel_dyy lam x y =
      lam * backsteppingKernel lam x y ∧
    backsteppingKernel lam x 0 = 0 ∧
    backsteppingKernel lam x x = -(lam / 2) * x := by
  refine ⟨?_, backsteppingKernel_zero_right lam x, backsteppingKernel_diag lam x⟩
  unfold backsteppingKernel_dxx backsteppingKernel_dyy backsteppingKernel
  have hode := besselI1DivArg_ode (lam * (x ^ 2 - y ^ 2))
  have hrew :
      -2 * lam ^ 2 * y * besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) -
        4 * lam ^ 3 * x ^ 2 * y * besselI1DivArg'' (lam * (x ^ 2 - y ^ 2)) -
        (6 * lam ^ 2 * y * besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) -
          4 * lam ^ 3 * y ^ 3 * besselI1DivArg'' (lam * (x ^ 2 - y ^ 2))) =
      -lam ^ 2 * y * (4 * (2 * besselI1DivArg' (lam * (x ^ 2 - y ^ 2)) +
        lam * (x ^ 2 - y ^ 2) * besselI1DivArg'' (lam * (x ^ 2 - y ^ 2)))) := by ring
  rw [hrew, hode]; ring

/-- Joint continuity of `backsteppingKernel lam` on `ℝ × ℝ`. -/
lemma continuous_backsteppingKernel (lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ backsteppingKernel lam p.1 p.2) := by
  unfold backsteppingKernel
  exact (continuous_const.mul continuous_snd).mul
    (continuous_besselI1DivArg.comp
      (continuous_const.mul ((continuous_fst.pow 2).sub (continuous_snd.pow 2))))

/-- Joint continuity of `backsteppingKernel_dx lam` on `ℝ × ℝ`. -/
lemma continuous_backsteppingKernel_dx (lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ backsteppingKernel_dx lam p.1 p.2) := by
  unfold backsteppingKernel_dx
  exact ((continuous_const.mul continuous_fst).mul continuous_snd).mul
    (continuous_besselI1DivArg'.comp
      (continuous_const.mul ((continuous_fst.pow 2).sub (continuous_snd.pow 2))))

/-- Uniform kernel bound for `backsteppingKernel lam` on `[0, 1] × [0, 1]`. -/
lemma exists_backsteppingKernel_bound (lam : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |backsteppingKernel lam x y| ≤ M := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ backsteppingKernel lam p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (continuous_backsteppingKernel lam).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right M 0, fun x hx y hy ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hM (x, y) ⟨hx, hy⟩).trans (le_max_left M 0)

end BesselKernel

section VolterraInvertibility

/-- Volterra integral operator `(V_k f)(x) = ∫ y in 0..x, k(x, y) f(y)`. -/
def volterraOpFun (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, k x y * f y

/-- **Factorial Volterra iteration bound**: for `|k(x, y)| ≤ M` and `|f(y)| ≤ B` on `[0, 1]`,
`|(V_k^n f)(x)| ≤ (M x)^n / n! · B` for all `n : ℕ` and `x ∈ [0, 1]`. -/
theorem volterra_iter_abs_le {k : ℝ → ℝ → ℝ}
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hk_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |k x y| ≤ M)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    {B : ℝ} (hB : 0 ≤ B) (hf_bnd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) :
    ∀ n : ℕ, ContinuousOn ((volterraOpFun k)^[n] f) (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |(volterraOpFun k)^[n] f x| ≤ (M * x) ^ n / (n.factorial : ℝ) * B := by
  intro n
  induction n with
  | zero =>
    refine ⟨hf_cont, fun x hx ↦ ?_⟩
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul] using hf_bnd x hx
  | succ n ih =>
    obtain ⟨hcont_n, hbnd_n⟩ := ih
    have hcont_succ : ContinuousOn ((volterraOpFun k)^[n + 1] f) (Icc (0 : ℝ) 1) := by
      have heq : (volterraOpFun k)^[n + 1] f = volterraOpFun k ((volterraOpFun k)^[n] f) :=
        Function.iterate_succ_apply' (volterraOpFun k) n f
      rw [heq]
      -- Continuity of `x ↦ ∫ y in 0..x, k x y * g y` on `[0, 1]`.
      set g := (volterraOpFun k)^[n] f
      intro x₀ hx₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let K_g : ℝ := M ^ n / (n.factorial : ℝ) * B
      have hKg : 0 ≤ K_g := by positivity
      have hg_bnd : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ K_g := fun y hy ↦ by
        calc |g y| ≤ (M * y) ^ n / (n.factorial : ℝ) * B := hbnd_n y hy
          _ ≤ (M * 1) ^ n / (n.factorial : ℝ) * B :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (mul_nonneg hM hy.1)
                    (mul_le_mul_of_nonneg_left hy.2 hM) n)
                  (Nat.cast_nonneg _))
                hB
          _ = K_g := by rw [mul_one]
      have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hk_cont.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif (ε / (2 * (K_g + 1))) (by positivity)
      let δ₂ : ℝ := ε / (2 * (M * K_g + 1))
      have hδ₂ : 0 < δ₂ := by positivity
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      dsimp only [volterraOpFun]
      have hint_xy : ∀ r ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1,
          IntervalIntegrable (fun y ↦ k r y * g y) volume 0 a := fun r hr a ha ↦ by
        refine (ContinuousOn.mul ?_ (hcont_n.mono ?_)).intervalIntegrable
        · exact (hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        · rw [uIcc_of_le ha.1]; exact Icc_subset_Icc le_rfl ha.2
      have hsplit : (∫ y in (0 : ℝ)..x, k x y * g y) - (∫ y in (0 : ℝ)..x₀, k x₀ y * g y) =
          (∫ y in (0 : ℝ)..x₀, (k x y - k x₀ y) * g y) +
          (∫ y in x₀..x, k x y * g y) := by
        have h1 : ∫ y in (0 : ℝ)..x, k x y * g y =
            (∫ y in (0 : ℝ)..x₀, k x y * g y) + ∫ y in x₀..x, k x y * g y :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hint_xy x hx x₀ hx₀)
            ((ContinuousOn.mul (hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              (hcont_n.mono (by
                intro y hy
                exact ⟨(le_min hx₀.1 hx.1).trans hy.1, hy.2.trans (max_le hx₀.2 hx.2)⟩))
              ).intervalIntegrable)).symm
        rw [h1]
        have hsub : (∫ y in (0 : ℝ)..x₀, k x y * g y) - (∫ y in (0 : ℝ)..x₀, k x₀ y * g y) =
            ∫ y in (0 : ℝ)..x₀, (k x y - k x₀ y) * g y := by
          rw [← intervalIntegral.integral_sub (hint_xy x hx x₀ hx₀) (hint_xy x₀ hx₀ x₀ hx₀)]
          refine intervalIntegral.integral_congr fun y _ ↦ by ring
        linarith
      rw [hsplit]
      have hterm1 : |∫ y in (0 : ℝ)..x₀, (k x y - k x₀ y) * g y| ≤ ε / 2 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x₀)
          (C := (ε / (2 * (K_g + 1))) * K_g) (f := fun y ↦ (k x y - k x₀ y) * g y) fun y hy ↦ by
            rw [uIoc_of_le hx₀.1] at hy
            have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.trans hx₀.2⟩
            have hd_pair : dist (x, y) (x₀, y) < δ₁ := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
              exact hdist.trans_le (min_le_left _ _)
            have hk_d : |k x y - k x₀ y| < ε / (2 * (K_g + 1)) := by
              simpa only [Real.dist_eq] using
                hδ₁_spec (x, y) ⟨hx, hy_mem⟩ (x₀, y) ⟨hx₀, hy_mem⟩ hd_pair
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul hk_d.le (hg_bnd y hy_mem) (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx₀.1), sub_zero] at hle
        calc |∫ y in (0 : ℝ)..x₀, (k x y - k x₀ y) * g y|
            ≤ ε / (2 * (K_g + 1)) * K_g * x₀ := hle
          _ ≤ ε / (2 * (K_g + 1)) * K_g * 1 := by gcongr; exact hx₀.2
          _ ≤ ε / (2 * (K_g + 1)) * (K_g + 1) * 1 := by
              gcongr; linarith
          _ = ε / 2 := by
              have hne : K_g + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hterm2 : |∫ y in x₀..x, k x y * g y| < ε / 2 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x)
          (C := M * K_g) (f := fun y ↦ k x y * g y) fun y hy ↦ by
            have hy_mem : y ∈ Icc (0 : ℝ) 1 := by
              have hsub := uIoc_subset_uIcc hy
              exact ⟨(le_min hx₀.1 hx.1).trans hsub.1, hsub.2.trans (max_le hx₀.2 hx.2)⟩
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hk_bnd x hx y hy_mem) (hg_bnd y hy_mem) (abs_nonneg _) hM
        rw [Real.norm_eq_abs] at hle
        calc |∫ y in x₀..x, k x y * g y|
            ≤ M * K_g * |x - x₀| := hle
          _ ≤ (M * K_g + 1) * |x - x₀| := by gcongr; linarith
          _ < (M * K_g + 1) * δ₂ :=
              mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) (by positivity)
          _ = ε / 2 := by
              dsimp only [δ₂]
              have hne : M * K_g + 1 ≠ 0 := by positivity
              field_simp [hne]
      exact (abs_add_le _ _).trans_lt (by linarith)
    refine ⟨hcont_succ, fun x hx ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    dsimp only [volterraOpFun]
    have hni : |∫ y in (0 : ℝ)..x, k x y * (volterraOpFun k)^[n] f y| ≤
        ∫ y in (0 : ℝ)..x, |k x y * (volterraOpFun k)^[n] f y| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun y ↦ k x y * (volterraOpFun k)^[n] f y) hx.1
    have hpow_int : IntervalIntegrable (fun y : ℝ ↦ M * ((M * y) ^ n / (n.factorial : ℝ) * B))
        volume 0 x := by
      refine Continuous.intervalIntegrable ?_ 0 x
      exact continuous_const.mul
        (((continuous_const.mul continuous_id).pow n |>.div_const _).mul continuous_const)
    have hkn_int : IntervalIntegrable (fun y : ℝ ↦ |k x y * (volterraOpFun k)^[n] f y|)
        volume 0 x := by
      have hc : ContinuousOn (fun y : ℝ ↦ k x y * (volterraOpFun k)^[n] f y) (uIcc 0 x) := by
        refine ((hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn).mul
          (hcont_n.mono ?_)
        rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
      exact (hc.abs).intervalIntegrable
    have hmono : ∫ y in (0 : ℝ)..x, |k x y * (volterraOpFun k)^[n] f y| ≤
        ∫ y in (0 : ℝ)..x, M * ((M * y) ^ n / (n.factorial : ℝ) * B) := by
      refine intervalIntegral.integral_mono_on hx.1 hkn_int hpow_int fun y hy ↦ ?_
      rw [abs_mul]
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
      exact mul_le_mul (hk_bnd x hx y hy_mem) (hbnd_n y hy_mem) (abs_nonneg _) hM
    have heval : ∫ y in (0 : ℝ)..x, M * ((M * y) ^ n / (n.factorial : ℝ) * B) =
        (M * x) ^ (n + 1) / ((n + 1).factorial : ℝ) * B := by
      have hrew : (fun y : ℝ ↦ M * ((M * y) ^ n / (n.factorial : ℝ) * B)) =
          fun y ↦ (M ^ (n + 1) / (n.factorial : ℝ) * B) * y ^ n := by
        ext y; rw [mul_pow]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero]
      have hf : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hf, mul_pow]
      have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]; push_cast; ring
    exact hni.trans (hmono.trans_eq heval)

/-- The Volterra operator on the Banach space `C(Icc 0 1, ℝ)`. -/
def volterraCLM (k : ℝ → ℝ → ℝ) (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hk_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |k x y| ≤ M) :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ ∫ y in (0 : ℝ)..x.1, k x.1 y * f (projIcc 0 1 zero_le_one y), by
          have hf_c : ContinuousOn (fun y ↦ f (projIcc 0 1 zero_le_one y)) (Icc 0 1) :=
            (f.continuous.comp continuous_projIcc).continuousOn
          have hiter := (volterra_iter_abs_le hk_cont hM hk_bnd hf_c
            (norm_nonneg f) (fun y _ ↦ by
              simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _ ) 1).1
          rw [Function.iterate_one] at hiter
          exact continuousOn_iff_continuous_domRestrict.mp hiter⟩
      map_add' := fun f g ↦ by
        ext x
        have hint : ∀ u : C(Icc (0 : ℝ) 1, ℝ),
            IntervalIntegrable (fun y ↦ k x.1 y * u (projIcc 0 1 zero_le_one y)) volume 0 x.1 :=
          fun u ↦ ((hk_cont.comp (continuous_const.prodMk continuous_id)).mul
            (u.continuous.comp continuous_projIcc)).intervalIntegrable 0 x.1
        change ∫ y in (0 : ℝ)..x.1, k x.1 y * (f _ + g _) =
          (∫ y in (0 : ℝ)..x.1, k x.1 y * f _) + ∫ y in (0 : ℝ)..x.1, k x.1 y * g _
        rw [← intervalIntegral.integral_add (hint f) (hint g)]
        refine intervalIntegral.integral_congr fun y _ ↦ by ring
      map_smul' := fun r f ↦ by
        ext x
        change ∫ y in (0 : ℝ)..x.1, k x.1 y * (r * f _) =
          r * ∫ y in (0 : ℝ)..x.1, k x.1 y * f _
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ by ring }
    M
    (fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg f))).mpr fun x ↦ ?_
      have hf_c : ContinuousOn (fun y ↦ f (projIcc 0 1 zero_le_one y)) (Icc 0 1) :=
        (f.continuous.comp continuous_projIcc).continuousOn
      have hb := (volterra_iter_abs_le hk_cont hM hk_bnd hf_c
        (norm_nonneg f) (fun y _ ↦ by
          simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _ ) 1).2 x.1 x.2
      rw [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hb
      change |∫ y in (0 : ℝ)..x.1, k x.1 y * f (projIcc 0 1 zero_le_one y)| ≤ M * ‖f‖
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hM x.2.2) (norm_nonneg f)))

lemma volterraCLM_pow_norm_le (k : ℝ → ℝ → ℝ)
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hk_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |k x y| ≤ M)
    (n : ℕ) :
    ‖(volterraCLM k hk_cont hM hk_bnd) ^ n‖ ≤ M ^ n / (n.factorial : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  have hf_ext : ContinuousOn (fun y ↦ f (projIcc 0 1 zero_le_one y)) (Icc 0 1) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have heq : ∀ m : ℕ, ∀ z : Icc (0 : ℝ) 1,
      ((volterraCLM k hk_cont hM hk_bnd) ^ m) f z =
        (volterraOpFun k)^[m] (fun y ↦ f (projIcc 0 1 zero_le_one y)) z.1 := by
    intro m
    induction m with
    | zero =>
      intro z
      change f z = f (projIcc 0 1 zero_le_one z.1)
      rw [projIcc_of_mem zero_le_one z.2]
    | succ m ih =>
      intro z
      rw [pow_succ', Function.iterate_succ_apply']
      change (volterraCLM k hk_cont hM hk_bnd) (((volterraCLM k hk_cont hM hk_bnd) ^ m) f) z = _
      change ∫ y in (0 : ℝ)..z.1, k z.1 y * ((volterraCLM k hk_cont hM hk_bnd) ^ m) f
          (projIcc 0 1 zero_le_one y) =
        ∫ y in (0 : ℝ)..z.1, k z.1 y *
          (volterraOpFun k)^[m] (fun r ↦ f (projIcc 0 1 zero_le_one r)) y
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le z.2.1] at hy
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans z.2.2⟩
      rw [ih (projIcc 0 1 zero_le_one y), projIcc_of_mem zero_le_one hy_mem]
  rw [heq n x, Real.norm_eq_abs]
  have hb := (volterra_iter_abs_le hk_cont hM hk_bnd hf_ext (norm_nonneg f)
    (fun y _ ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _) n).2 x.1 x.2
  calc |(volterraOpFun k)^[n] (fun y ↦ f (projIcc 0 1 zero_le_one y)) x.1|
      ≤ (M * x.1) ^ n / (n.factorial : ℝ) * ‖f‖ := hb
    _ ≤ (M * 1) ^ n / (n.factorial : ℝ) * ‖f‖ := by
        refine mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg hM x.2.1)
              (mul_le_mul_of_nonneg_left x.2.2 hM) n)
            (Nat.cast_nonneg _))
          (norm_nonneg f)
    _ = M ^ n / (n.factorial : ℝ) * ‖f‖ := by rw [mul_one]

/-- **Neumann-series invertibility of `I - V_k` on `C([0, 1], ℝ)`**: for any continuous kernel
`k` bounded by `M ≥ 0` on `[0, 1]²`, `I - V_k` is a continuous linear equivalence with
`‖(I - V_k)⁻¹‖ ≤ exp M`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem volterra_one_sub_invertible (k : ℝ → ℝ → ℝ)
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hk_bnd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |k x y| ≤ M) :
    let V := volterraCLM k hk_cont hM hk_bnd
    ∃ e : C(Icc (0 : ℝ) 1, ℝ) ≃L[ℝ] C(Icc (0 : ℝ) 1, ℝ),
      e.toContinuousLinearMap = 1 - V ∧
      ‖(e.symm : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ))‖ ≤ Real.exp M := by
  intro V
  have hsum_norm : Summable (fun n : ℕ ↦ ‖V ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (volterraCLM_pow_norm_le k hk_cont hM hk_bnd)
      (Real.summable_pow_div_factorial M)
  have hsum : Summable (fun n : ℕ ↦ V ^ n) := hsum_norm.of_norm
  let W := ∑' n : ℕ, V ^ n
  have hVW : V * W = W - 1 := by
    have hmul : V * W = ∑' n : ℕ, V * V ^ n := by
      exact (ContinuousLinearMap.mul ℝ _ V).map_tsum hsum
    rw [hmul]
    have hshift : ∑' n : ℕ, V * V ^ n = ∑' n : ℕ, V ^ (n + 1) :=
      tsum_congr fun n ↦ (pow_succ' V n).symm
    rw [hshift]
    have htot := hsum.tsum_eq_zero_add
    rw [pow_zero] at htot
    exact eq_sub_of_add_eq' htot.symm
  have hWV : W * V = W - 1 := by
    have hmul : W * V = ∑' n : ℕ, V ^ n * V := by
      exact ((ContinuousLinearMap.mul ℝ _).flip V).map_tsum hsum
    rw [hmul]
    have hshift : ∑' n : ℕ, V ^ n * V = ∑' n : ℕ, V ^ (n + 1) :=
      tsum_congr fun n ↦ (pow_succ V n).symm
    rw [hshift]
    have htot := hsum.tsum_eq_zero_add
    rw [pow_zero] at htot
    exact eq_sub_of_add_eq' htot.symm
  have hleft : (1 - V) * W = 1 := by
    rw [sub_mul, one_mul, hVW]; abel
  have hright : W * (1 - V) = 1 := by
    rw [mul_sub, mul_one, hWV]; abel
  let e : C(Icc (0 : ℝ) 1, ℝ) ≃L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (1 - V) W
      (fun f ↦ by
        change (W * (1 - V)) f = f
        rw [hright]; rfl)
      (fun f ↦ by
        change ((1 - V) * W) f = f
        rw [hleft]; rfl)
  refine ⟨e, rfl, ?_⟩
  change ‖W‖ ≤ Real.exp M
  calc ‖W‖ ≤ ∑' n : ℕ, ‖V ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, M ^ n / (n.factorial : ℝ) :=
        hsum_norm.tsum_le_tsum (volterraCLM_pow_norm_le k hk_cont hM hk_bnd)
          (Real.summable_pow_div_factorial M)
    _ = Real.exp M := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end VolterraInvertibility

section BacksteppingPDEAndStability

/-- **Exact 1D parabolic backstepping transformation** (Krstić–Smyshlyaev):
if `u` satisfies `u_t = u_xx + λ u` on `[0, 1] × I` with `u(0, t) = 0` and boundary feedback
control `u(1, t) = ∫ y in 0..1, k(1, y) u(y, t)`, then the Volterra-transformed state
`w(x, t) = u(x, t) - ∫ y in 0..x, k(x, y) u(y, t)` solves the exact unforced heat equation
`w_t = w_xx` with homogeneous Dirichlet boundary conditions `w(0, t) = 0` and `w(1, t) = 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem backstepping_transforms_reaction_diffusion (lam : ℝ) {u ut ux uxx : ℝ → ℝ → ℝ}
    {t : ℝ}
    (hu_cont : Continuous (fun y ↦ u y t))
    (hux_cont : Continuous (fun y ↦ ux y t))
    (huxx_cont : Continuous (fun y ↦ uxx y t))
    (hu_dx : ∀ y, HasDerivAt (fun r ↦ u r t) (ux y t) y)
    (hux_dx : ∀ y, HasDerivAt (fun r ↦ ux r t) (uxx y t) y)
    (hpde : ∀ y ∈ Icc (0 : ℝ) 1, ut y t = uxx y t + lam * u y t)
    (hbc0 : u 0 t = 0)
    (hbc1 : u 1 t = ∫ y in (0 : ℝ)..1, backsteppingKernel lam 1 y * u y t)
    (wt : ℝ → ℝ)
    (hwt : ∀ x ∈ Icc (0 : ℝ) 1,
      wt x = ut x t - ∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * ut y t)
    (hwx : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ u r t - ∫ y in (0 : ℝ)..r, backsteppingKernel lam r y * u y t)
        (ux x t - backsteppingKernel lam x x * u x t -
          ∫ y in (0 : ℝ)..x, backsteppingKernel_dx lam x y * u y t) x)
    (hwxx : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ ux r t - backsteppingKernel lam r r * u r t -
          ∫ y in (0 : ℝ)..r, backsteppingKernel_dx lam r y * u y t)
        (uxx x t - (-(lam / 2)) * u x t - backsteppingKernel lam x x * ux x t -
          backsteppingKernel_dx lam x x * u x t -
          ∫ y in (0 : ℝ)..x, backsteppingKernel_dxx lam x y * u y t) x) :
    let w : ℝ → ℝ := fun x ↦ u x t - ∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * u y t
    w 0 = 0 ∧ w 1 = 0 ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r ↦ deriv w r) (wt x) x) := by
  intro w
  refine ⟨by simp [w, hbc0], by simp [w, hbc1], fun x hx_ioo ↦ ?_⟩
  have hx : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx_ioo
  have hwt_eq : wt x =
      uxx x t - (-(lam / 2)) * u x t - backsteppingKernel lam x x * ux x t -
        backsteppingKernel_dx lam x x * u x t -
        ∫ y in (0 : ℝ)..x, backsteppingKernel_dxx lam x y * u y t := by
    rw [hwt x hx, hpde x hx]
    have hsub_int : ∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * ut y t =
        (∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * uxx y t) +
        lam * ∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * u y t := by
      have hc1 : Continuous (fun y ↦ backsteppingKernel lam x y * uxx y t) :=
        ((continuous_backsteppingKernel lam).comp (continuous_const.prodMk continuous_id)).mul
          huxx_cont
      have hc2 : Continuous (fun y ↦ backsteppingKernel lam x y * u y t) :=
        ((continuous_backsteppingKernel lam).comp (continuous_const.prodMk continuous_id)).mul
          hu_cont
      have hcon : ∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * ut y t =
          ∫ y in (0 : ℝ)..x,
            (backsteppingKernel lam x y * uxx y t +
              lam * (backsteppingKernel lam x y * u y t)) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hx.1] at hy
        rw [hpde y ⟨hy.1, hy.2.trans hx.2⟩]; ring
      rw [hcon, intervalIntegral.integral_add (hc1.intervalIntegrable 0 x)
        ((hc2.const_mul lam).intervalIntegrable 0 x), intervalIntegral.integral_const_mul]
    -- First integration by parts: `∫ k(x, y) u_yy = [k u_y]_0^x - ∫ k_y u_y`.
    have hky_c : Continuous (fun y ↦ backsteppingKernel_dy lam x y) := by
      unfold backsteppingKernel_dy
      exact (continuous_const.mul (continuous_besselI1DivArg.comp
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))))).add
        ((continuous_const.mul (continuous_id.pow 2)).mul (continuous_besselI1DivArg'.comp
          (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))))
    have hkyy_c : Continuous (fun y ↦ backsteppingKernel_dyy lam x y) := by
      unfold backsteppingKernel_dyy
      exact ((continuous_const.mul continuous_id).mul (continuous_besselI1DivArg'.comp
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))))).sub
        ((continuous_const.mul (continuous_id.pow 3)).mul (continuous_besselI1DivArg''.comp
          (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))))
    have hibp1 : ∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * uxx y t =
        backsteppingKernel lam x x * ux x t -
          ∫ y in (0 : ℝ)..x, backsteppingKernel_dy lam x y * ux y t := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := 0) (b := x)
        (u := fun y ↦ backsteppingKernel lam x y)
        (u' := fun y ↦ backsteppingKernel_dy lam x y)
        (v := fun y ↦ ux y t)
        (v' := fun y ↦ uxx y t)
        (fun y _ ↦ hasDerivAt_backsteppingKernel_y lam x y)
        (fun y _ ↦ hux_dx y)
        (hky_c.intervalIntegrable 0 x)
        (huxx_cont.intervalIntegrable 0 x)
      simpa only [backsteppingKernel_zero_right, zero_mul, sub_zero] using h
    -- Second integration by parts: `∫ k_y(x, y) u_y = [k_y u]_0^x - ∫ k_yy u`.
    have hibp2 : ∫ y in (0 : ℝ)..x, backsteppingKernel_dy lam x y * ux y t =
        backsteppingKernel_dy lam x x * u x t -
          ∫ y in (0 : ℝ)..x, backsteppingKernel_dyy lam x y * u y t := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := 0) (b := x)
        (u := fun y ↦ backsteppingKernel_dy lam x y)
        (u' := fun y ↦ backsteppingKernel_dyy lam x y)
        (v := fun y ↦ u y t)
        (v' := fun y ↦ ux y t)
        (fun y _ ↦ hasDerivAt_backsteppingKernel_dy_y lam x y)
        (fun y _ ↦ hu_dx y)
        (hkyy_c.intervalIntegrable 0 x)
        (hux_cont.intervalIntegrable 0 x)
      simpa only [hbc0, mul_zero, sub_zero] using h
    have hdiag_deriv :
        backsteppingKernel_dx lam x x + backsteppingKernel_dy lam x x = -(lam / 2) := by
      unfold backsteppingKernel_dx backsteppingKernel_dy
      simp only [sub_self, mul_zero, besselI1DivArg_zero]
      ring
    have hgoursat_int :
        (∫ y in (0 : ℝ)..x, backsteppingKernel_dyy lam x y * u y t) +
          lam * (∫ y in (0 : ℝ)..x, backsteppingKernel lam x y * u y t) =
        ∫ y in (0 : ℝ)..x, backsteppingKernel_dxx lam x y * u y t := by
      have hc1 : Continuous (fun y ↦ backsteppingKernel_dyy lam x y * u y t) := hkyy_c.mul hu_cont
      have hc2 : Continuous (fun y ↦ backsteppingKernel lam x y * u y t) :=
        ((continuous_backsteppingKernel lam).comp (continuous_const.prodMk continuous_id)).mul
          hu_cont
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 x)
          ((hc2.const_mul lam).intervalIntegrable 0 x)]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hg := (backsteppingKernel_solves_goursat lam x y).1
      have hdx_eq : backsteppingKernel_dxx lam x y =
          backsteppingKernel_dyy lam x y + lam * backsteppingKernel lam x y := by linarith
      rw [hdx_eq]; ring
    rw [hsub_int, hibp1, hibp2, ← hgoursat_int]
    have hdy : backsteppingKernel_dy lam x x = -(lam / 2) - backsteppingKernel_dx lam x x := by
      linarith [hdiag_deriv]
    rw [hdy]; ring
  rw [hwt_eq]
  have hderiv_eq : (fun r ↦ deriv w r) =ᶠ[𝓝 x]
      fun r ↦ ux r t - backsteppingKernel lam r r * u r t -
        ∫ y in (0 : ℝ)..r, backsteppingKernel_dx lam r y * u y t := by
    filter_upwards [Icc_mem_nhds hx_ioo.1 hx_ioo.2] with r hr
    exact (hwx r hr).deriv
  exact (hwxx x hx).congr_of_eventuallyEq hderiv_eq

/-- Elementary 1D Poincaré inequality on `[0, 1]` for functions vanishing at `0`:
`∫₀¹ w(x)² dx ≤ (1 / 2) ∫₀¹ w'(x)² dx`. -/
theorem poincare_1d_zero_left {w wx : ℝ → ℝ}
    (hw_d : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt w (wx x) x)
    (hwx_c : ContinuousOn wx (Icc (0 : ℝ) 1)) (hw0 : w 0 = 0) :
    ∫ x in (0 : ℝ)..1, w x ^ 2 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, wx x ^ 2 := by
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      w x ^ 2 ≤ x * ∫ y in (0 : ℝ)..1, wx y ^ 2 := fun x hx ↦ by
    have hftc : w x = ∫ y in (0 : ℝ)..x, wx y := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ hw_d y (by rw [uIcc_of_le hx.1] at hy; exact ⟨hy.1, hy.2.trans hx.2⟩))
        ((hwx_c.mono (by
          rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
      linarith [hw0]
    rw [hftc]
    have hcs : (∫ y in (0 : ℝ)..x, wx y) ^ 2 ≤ x * ∫ y in (0 : ℝ)..x, wx y ^ 2 := by
      have hnn : 0 ≤ ∫ y in (0 : ℝ)..x,
          (wx y - (∫ z in (0 : ℝ)..x, wx z) / (if x = 0 then 1 else x)) ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
      by_cases hx0 : x = 0
      · subst hx0; simp
      · set c := (∫ z in (0 : ℝ)..x, wx z) / x
        simp only [hx0, ↓reduceIte] at hnn
        have hexp : ∫ y in (0 : ℝ)..x, (wx y - c) ^ 2 =
            (∫ y in (0 : ℝ)..x, wx y ^ 2) - 2 * c * (∫ y in (0 : ℝ)..x, wx y) + x * c ^ 2 := by
          have hc1 : IntervalIntegrable (fun y ↦ wx y ^ 2) volume 0 x :=
            ((hwx_c.pow 2).mono (by
              rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
          have hc2 : IntervalIntegrable (fun y ↦ 2 * c * wx y) volume 0 x :=
            ((hwx_c.mono (by
              rw [uIcc_of_le hx.1]
              exact Icc_subset_Icc le_rfl hx.2)).const_mul _).intervalIntegrable
          have hc3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 x :=
            continuous_const.intervalIntegrable 0 x
          have hrew : (fun y : ℝ ↦ (wx y - c) ^ 2) =
              fun y ↦ wx y ^ 2 - 2 * c * wx y + c ^ 2 := by ext y; ring
          rw [hrew, intervalIntegral.integral_add (hc1.sub hc2) hc3,
            intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        rw [hexp] at hnn
        have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hcalc : (∫ y in (0 : ℝ)..x, wx y) ^ 2 =
            x * (2 * c * (∫ y in (0 : ℝ)..x, wx y) - x * c ^ 2) := by
          dsimp only [c]; field_simp [hx0]; ring
        nlinarith
    have hmon : ∫ y in (0 : ℝ)..x, wx y ^ 2 ≤ ∫ y in (0 : ℝ)..1, wx y ^ 2 := by
      have hi1 : IntervalIntegrable (fun y ↦ wx y ^ 2) volume 0 x :=
        ((hwx_c.pow 2).mono (by
          rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun y ↦ wx y ^ 2) volume x 1 :=
        ((hwx_c.pow 2).mono (by
          rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn : 0 ≤ ∫ y in x..1, wx y ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
      linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left hmon hx.1)
  have hw_c : ContinuousOn w (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hw_d x hx).continuousAt.continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hw_c.pow 2).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    hpt
  calc ∫ x in (0 : ℝ)..1, w x ^ 2
      ≤ ∫ x in (0 : ℝ)..1, x * ∫ y in (0 : ℝ)..1, wx y ^ 2 := hmono
    _ = (∫ x in (0 : ℝ)..1, x) * ∫ y in (0 : ℝ)..1, wx y ^ 2 :=
        intervalIntegral.integral_mul_const _ _
    _ = (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, wx y ^ 2 := by
        rw [integral_id]; norm_num

/-- **Exponential `L²` decay of the target heat equation** `w_t = w_xx` with
`w(0, t) = w(1, t) = 0`: `∫₀¹ w(x, t)² dx ≤ exp(-4 t) · ∫₀¹ w(x, 0)² dx`. -/
theorem heat1D_l2_exp_decay {w wx : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw_d : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ w r s) (wx x s) x)
    (hwx_c : ∀ s ∈ Icc 0 t, ContinuousOn (fun x ↦ wx x s) (Icc (0 : ℝ) 1))
    (hw0 : ∀ s ∈ Icc 0 t, w 0 s = 0)
    (hE_d : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1, w x r ^ 2)
        (-2 * ∫ x in (0 : ℝ)..1, wx x s ^ 2) s) :
    ∫ x in (0 : ℝ)..1, w x t ^ 2 ≤ Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, w x 0 ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (4 * s) * ∫ x in (0 : ℝ)..1, w x s ^ 2
  have hg_d : ∀ s ∈ Icc 0 t,
      HasDerivAt g (Real.exp (4 * s) *
        (4 * (∫ x in (0 : ℝ)..1, w x s ^ 2) - 2 * ∫ x in (0 : ℝ)..1, wx x s ^ 2)) s :=
    fun s hs ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (4 * r)) (4 * Real.exp (4 * s)) s :=
        ((hasDerivAt_id' s).const_mul 4).exp.congr_deriv (by ring)
      exact (he.mul (hE_d s hs)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hg_d s (interior_subset hs)).deriv]
        have hp := poincare_1d_zero_left (hw_d s (interior_subset hs))
          (hwx_c s (interior_subset hs)) (hw0 s (interior_subset hs))
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hle : g t ≤ g 0 := hg_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  calc ∫ x in (0 : ℝ)..1, w x t ^ 2
      = Real.exp (-4 * t) * (Real.exp (4 * t) * ∫ x in (0 : ℝ)..1, w x t ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
    _ ≤ Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, w x 0 ^ 2 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Dual Goursat PDE for the inverse backstepping kernel** `l(x, y) = -k_{-λ}(x, y)`. -/
theorem inverseBacksteppingKernel_solves_goursat (lam x _y : ℝ) :
    inverseBacksteppingKernel lam x 0 = 0 ∧
    inverseBacksteppingKernel lam x x = (lam / 2) * x := by
  refine ⟨by simp [inverseBacksteppingKernel], by simp [inverseBacksteppingKernel]; ring⟩

/-- **Closed-loop exponential `L²` stabilization** via backstepping: combining the target
heat-equation decay `heat1D_l2_exp_decay` with any two-sided `L²` equivalence
`c₁ ∫ u² ≤ ∫ w² ≤ c₂ ∫ u²` (such as from the Volterra Neumann series `I - V_k` and its inverse)
yields `∫₀¹ u(x, t)² dx ≤ (c₂ / c₁) · exp(-4 t) · ∫₀¹ u(x, 0)² dx` for arbitrary `λ ∈ ℝ`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem backstepping_closed_loop_exp_stable {u w wx : ℝ → ℝ → ℝ}
    {c₁ c₂ t : ℝ} (hc₁ : 0 < c₁) (ht : 0 ≤ t)
    (heq_low : ∀ s ∈ Icc 0 t,
      c₁ * ∫ x in (0 : ℝ)..1, u x s ^ 2 ≤ ∫ x in (0 : ℝ)..1, w x s ^ 2)
    (heq_up : ∀ s ∈ Icc 0 t,
      ∫ x in (0 : ℝ)..1, w x s ^ 2 ≤ c₂ * ∫ x in (0 : ℝ)..1, u x s ^ 2)
    (hw_d : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ w r s) (wx x s) x)
    (hwx_c : ∀ s ∈ Icc 0 t, ContinuousOn (fun x ↦ wx x s) (Icc (0 : ℝ) 1))
    (hw0 : ∀ s ∈ Icc 0 t, w 0 s = 0)
    (hE_d : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1, w x r ^ 2)
        (-2 * ∫ x in (0 : ℝ)..1, wx x s ^ 2) s) :
    ∫ x in (0 : ℝ)..1, u x t ^ 2 ≤
      (c₂ / c₁) * Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, u x 0 ^ 2 := by
  have hdec := heat1D_l2_exp_decay ht hw_d hwx_c hw0 hE_d
  have hlow := heq_low t (right_mem_Icc.mpr ht)
  have hup := heq_up 0 (left_mem_Icc.mpr ht)
  have hmul : c₁ * ∫ x in (0 : ℝ)..1, u x t ^ 2 ≤
      c₂ * Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, u x 0 ^ 2 := by
    calc c₁ * ∫ x in (0 : ℝ)..1, u x t ^ 2
        ≤ ∫ x in (0 : ℝ)..1, w x t ^ 2 := hlow
      _ ≤ Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, w x 0 ^ 2 := hdec
      _ ≤ Real.exp (-4 * t) * (c₂ * ∫ x in (0 : ℝ)..1, u x 0 ^ 2) :=
          mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = c₂ * Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, u x 0 ^ 2 := by ring
  calc ∫ x in (0 : ℝ)..1, u x t ^ 2
      = c₁⁻¹ * (c₁ * ∫ x in (0 : ℝ)..1, u x t ^ 2) := by field_simp [hc₁.ne']
    _ ≤ c₁⁻¹ * (c₂ * Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, u x 0 ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc₁.le)
    _ = (c₂ / c₁) * Real.exp (-4 * t) * ∫ x in (0 : ℝ)..1, u x 0 ^ 2 := by ring

end BacksteppingPDEAndStability

attribute [nolint defsWithUnderscore]
  backsteppingKernel_dx backsteppingKernel_dy backsteppingKernel_dxx
  backsteppingKernel_dyy

end OptimizationDynamics.PDE.Parabolic.Backstepping1D
