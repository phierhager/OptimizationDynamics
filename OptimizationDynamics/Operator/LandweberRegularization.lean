/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OptimizationDynamics.Meta.Provenance

/-!
# Landweber Iterative Regularization and Morozov Discrepancy Principle

This module formalizes Landweber iteration for ill-posed linear operator equations `K x = y`
between arbitrary real Hilbert spaces `X, Y` (Engl–Hanke–Neubauer 1996, Chapter 6):

`x_{k+1}^δ = x_k^δ - ω K^* (K x_k^δ - y^δ)`,   `0 < ω`,   `ω ‖K‖² ≤ 1`,   `‖y^δ - K x†‖ ≤ δ`:

- **Exact error-decrease inequality**: `landweber_error_step_le`
  (`‖x_{k+1}^δ - x†‖² - ‖x_k^δ - x†‖² ≤ -ω ‖r_k^δ‖ (‖r_k^δ‖ - 2 δ)`).
- **Discrepancy monotonicity**: `landweber_monotone_of_discrepancy`
  (`‖r_k^δ‖ ≥ τ δ` with `τ ≥ 2` ⇒ `‖x_{k+1}^δ - x†‖ ≤ ‖x_k^δ - x†‖`).
- **Exact-data residual monotonicity, summability, and `O(k^{-1/2})` rate**:
  `landweber_exact_residual_noninc`, `landweber_exact_residual_sum_le`,
  `landweber_exact_residual_summable`, and `landweber_exact_residual_rate`
  (`‖K x_k - y‖ ≤ ‖x_0 - x†‖ / √(ω (k + 1))`).
- **Morozov discrepancy stopping index bound & finite termination**:
  `landweber_morozov_count_le` and `landweber_morozov_terminates`
  (`k_* ≤ ‖x_0 - x†‖² / (ω τ (τ - 2) δ²)` for `τ > 2`, `δ > 0`).

Standard background references include [brezis2011] and Engl–Hanke–Neubauer (1996).
-/

@[expose] public section

noncomputable section

open BigOperators Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.Operator.Landweber

section LandweberTheory

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One Landweber regularization step: `x ↦ x - ω K^* (K x - y)`. -/
def landweberStep (K : X →L[ℝ] Y) (y : Y) (ω : ℝ) (x : X) : X :=
  x - ω • K.adjoint (K x - y)

/-- Landweber iterate sequence starting from `x₀`. -/
def landweberSeq (K : X →L[ℝ] Y) (y : Y) (ω : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => landweberStep K y ω (landweberSeq K y ω x₀ k)

/-- **Fundamental Landweber error-decrease inequality**:
for `0 < ω`, `ω ‖K‖² ≤ 1`, exact solution `x†`, and noisy data `‖yδ - K x†‖ ≤ δ`,
`‖x_{k+1}^δ - x†‖² - ‖x_k^δ - x†‖² ≤ -ω ‖r_k^δ‖ (‖r_k^δ‖ - 2 δ)`. -/
@[main_result, folklore]
theorem landweber_error_step_le (K : X →L[ℝ] Y) {yδ : Y} {xstar : X} {ω δ : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1)
    (hnoise : ‖yδ - K xstar‖ ≤ δ) (x : X) :
    let r := K x - yδ
    ‖landweberStep K yδ ω x - xstar‖ ^ 2 - ‖x - xstar‖ ^ 2 ≤
      -ω * ‖r‖ * (‖r‖ - 2 * δ) := by
  intro r
  set e := x - xstar
  set η := yδ - K xstar
  have hKe : K e = r + η := by
    dsimp only [e, r, η]; rw [map_sub]; abel
  have hdiff : landweberStep K yδ ω x - xstar = e - ω • K.adjoint r := by
    dsimp only [landweberStep, e, r]; abel
  have hexp : ‖e - ω • K.adjoint r‖ ^ 2 - ‖e‖ ^ 2 =
      -2 * ω * ⟪K.adjoint r, e⟫_ℝ + ω ^ 2 * ‖K.adjoint r‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hω,
      real_inner_comm e (K.adjoint r)]
    ring
  have hadj : ⟪K.adjoint r, e⟫_ℝ = ‖r‖ ^ 2 + ⟪r, η⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hKe, inner_add_right, real_inner_self_eq_norm_sq]
  have hKadj_norm : ‖K.adjoint r‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖r‖ ^ 2 := by
    have h1 : ‖K.adjoint r‖ ≤ ‖K.adjoint‖ * ‖r‖ := K.adjoint.le_opNorm r
    rw [ContinuousLinearMap.adjoint.norm_map K] at h1
    calc ‖K.adjoint r‖ ^ 2 ≤ (‖K‖ * ‖r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖K‖ ^ 2 * ‖r‖ ^ 2 := by ring
  have hcs : -⟪r, η⟫_ℝ ≤ ‖r‖ * δ := by
    calc -⟪r, η⟫_ℝ ≤ |⟪r, η⟫_ℝ| := neg_le_abs _
      _ ≤ ‖r‖ * ‖η‖ := abs_real_inner_le_norm r η
      _ ≤ ‖r‖ * δ := mul_le_mul_of_nonneg_left hnoise (norm_nonneg r)
  rw [hdiff, hexp, hadj]
  have hterm2 : ω ^ 2 * ‖K.adjoint r‖ ^ 2 ≤ ω * ‖r‖ ^ 2 := by
    calc ω ^ 2 * ‖K.adjoint r‖ ^ 2
        ≤ ω ^ 2 * (‖K‖ ^ 2 * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_left hKadj_norm (sq_nonneg ω)
      _ = (ω * ‖K‖ ^ 2) * (ω * ‖r‖ ^ 2) := by ring
      _ ≤ 1 * (ω * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = ω * ‖r‖ ^ 2 := one_mul _
  nlinarith

/-- **Discrepancy monotonicity**: while `‖K x - yδ‖ ≥ τ δ` (`τ ≥ 2`), the Landweber step
strictly decreases the error squared by at least `ω * (1 - 2 / τ) * ‖K x - yδ‖ ^ 2`. -/
theorem landweber_monotone_of_discrepancy (K : X →L[ℝ] Y) {yδ : Y} {xstar : X} {ω δ τ : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1) (hτ : 2 ≤ τ)
    (hnoise : ‖yδ - K xstar‖ ≤ δ) (x : X) (hres : τ * δ ≤ ‖K x - yδ‖) :
    ω * (1 - 2 / τ) * ‖K x - yδ‖ ^ 2 ≤
      ‖x - xstar‖ ^ 2 - ‖landweberStep K yδ ω x - xstar‖ ^ 2 := by
  have h := landweber_error_step_le K hω hstep hnoise x
  have hτ_pos : 0 < τ := by linarith
  have h2δ : 2 * δ ≤ (2 / τ) * ‖K x - yδ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ_pos]; linarith
  have hlow : (1 - 2 / τ) * ‖K x - yδ‖ ≤ ‖K x - yδ‖ - 2 * δ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlow (mul_nonneg hω.le (norm_nonneg (K x - yδ)))
  nlinarith

/-- **Exact-data residual monotonicity**: for `0 < ω` and `ω ‖K‖² ≤ 1`,
`‖K (landweberStep K y ω x) - y‖ ≤ ‖K x - y‖`. -/
theorem landweber_exact_residual_noninc (K : X →L[ℝ] Y) (y : Y) {ω : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1) (x : X) :
    ‖K (landweberStep K y ω x) - y‖ ≤ ‖K x - y‖ := by
  set r := K x - y
  have hres : K (landweberStep K y ω x) - y = r - ω • K (K.adjoint r) := by
    dsimp only [landweberStep, r]; rw [map_sub, map_smul]; abel
  have hsq : ‖r - ω • K (K.adjoint r)‖ ^ 2 =
      ‖r‖ ^ 2 - 2 * ω * ‖K.adjoint r‖ ^ 2 + ω ^ 2 * ‖K (K.adjoint r)‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hω]
    have hi : ⟪r, K (K.adjoint r)⟫_ℝ = ‖K.adjoint r‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [hi]; ring
  have hKbd : ‖K (K.adjoint r)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖K.adjoint r‖ ^ 2 := by
    have h1 := K.le_opNorm (K.adjoint r)
    calc ‖K (K.adjoint r)‖ ^ 2 ≤ (‖K‖ * ‖K.adjoint r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖K‖ ^ 2 * ‖K.adjoint r‖ ^ 2 := by ring
  have hle : ‖r - ω • K (K.adjoint r)‖ ^ 2 ≤ ‖r‖ ^ 2 := by
    rw [hsq]
    have ht : ω ^ 2 * ‖K (K.adjoint r)‖ ^ 2 ≤ ω * ‖K.adjoint r‖ ^ 2 := by
      calc ω ^ 2 * ‖K (K.adjoint r)‖ ^ 2
          ≤ ω ^ 2 * (‖K‖ ^ 2 * ‖K.adjoint r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hKbd (sq_nonneg ω)
        _ = (ω * ‖K‖ ^ 2) * (ω * ‖K.adjoint r‖ ^ 2) := by ring
        _ ≤ 1 * (ω * ‖K.adjoint r‖ ^ 2) := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = ω * ‖K.adjoint r‖ ^ 2 := one_mul _
    nlinarith [sq_nonneg ‖K.adjoint r‖]
  rw [hres]
  nlinarith [norm_nonneg (r - ω • K (K.adjoint r)), norm_nonneg r]

/-- **Exact-data residual sum bound**:
`ω * ∑ k ∈ range n, ‖K x_k - K x†‖² ≤ ‖x_0 - x†‖²` for every `n : ℕ`. -/
@[main_result, folklore]
theorem landweber_exact_residual_sum_le (K : X →L[ℝ] Y) (xstar x₀ : X) {ω : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1) (n : ℕ) :
    let x := landweberSeq K (K xstar) ω x₀
    ω * ∑ k ∈ Finset.range n, ‖K (x k) - K xstar‖ ^ 2 ≤ ‖x₀ - xstar‖ ^ 2 := by
  intro x
  have htel : ∀ k, ω * ‖K (x k) - K xstar‖ ^ 2 ≤
      ‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2 := fun k ↦ by
    have h := landweber_error_step_le K (yδ := K xstar) (xstar := xstar) (δ := 0)
      hω hstep (by simp) (x k)
    change ‖x (k + 1) - xstar‖ ^ 2 - ‖x k - xstar‖ ^ 2 ≤
      -ω * ‖K (x k) - K xstar‖ * (‖K (x k) - K xstar‖ - 2 * 0) at h
    nlinarith
  calc ω * ∑ k ∈ Finset.range n, ‖K (x k) - K xstar‖ ^ 2
      = ∑ k ∈ Finset.range n, ω * ‖K (x k) - K xstar‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range n, (‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ htel k
    _ = ‖x 0 - xstar‖ ^ 2 - ‖x n - xstar‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - xstar‖ ^ 2) n
    _ ≤ ‖x₀ - xstar‖ ^ 2 := by
        change ‖x₀ - xstar‖ ^ 2 - ‖x n - xstar‖ ^ 2 ≤ _
        linarith [sq_nonneg ‖x n - xstar‖]

/-- **Exact-data `O(k^{-1/2})` residual convergence rate**:
`‖K x_k - K x†‖ ≤ ‖x_0 - x†‖ / √(ω * (k + 1))` for every `k : ℕ`. -/
@[main_result, folklore]
theorem landweber_exact_residual_rate (K : X →L[ℝ] Y) (xstar x₀ : X) {ω : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1) (k : ℕ) :
    let x := landweberSeq K (K xstar) ω x₀
    ‖K (x k) - K xstar‖ ≤ ‖x₀ - xstar‖ / √(ω * ((k : ℝ) + 1)) := by
  intro x
  have hanti : ∀ i j : ℕ, i ≤ j → ‖K (x j) - K xstar‖ ≤ ‖K (x i) - K xstar‖ := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact (landweber_exact_residual_noninc K (K xstar) hω hstep (x m)).trans ih
  have hsum := landweber_exact_residual_sum_le K xstar x₀ hω hstep (k + 1)
  have hlb : ((k : ℝ) + 1) * ‖K (x k) - K xstar‖ ^ 2 ≤
      ∑ j ∈ Finset.range (k + 1), ‖K (x j) - K xstar‖ ^ 2 := by
    calc ((k : ℝ) + 1) * ‖K (x k) - K xstar‖ ^ 2
        = ∑ _j ∈ Finset.range (k + 1), ‖K (x k) - K xstar‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (k + 1), ‖K (x j) - K xstar‖ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (hanti j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) 2
  have hsq : (ω * ((k : ℝ) + 1)) * ‖K (x k) - K xstar‖ ^ 2 ≤ ‖x₀ - xstar‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlb hω.le]
  have hden_pos : 0 < √(ω * ((k : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hden_pos]
  have hsq2 : (‖K (x k) - K xstar‖ * √(ω * ((k : ℝ) + 1))) ^ 2 ≤ ‖x₀ - xstar‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [mul_nonneg (norm_nonneg (K (x k) - K xstar)) hden_pos.le,
    norm_nonneg (x₀ - xstar)]

/-- **Finite Morozov discrepancy stopping index bound**:
for `δ > 0` and `τ > 2`, if `‖K x_k^δ - y^δ‖ > τ δ` for all `k < N`, then
`N ≤ ‖x_0 - x†‖² / (ω * τ * (τ - 2) * δ²)`. -/
@[main_result, folklore]
theorem landweber_morozov_count_le (K : X →L[ℝ] Y) {yδ : Y} {xstar x₀ : X} {ω δ τ : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1) (hδ : 0 < δ) (hτ : 2 < τ)
    (hnoise : ‖yδ - K xstar‖ ≤ δ) (N : ℕ)
    (hlarge : ∀ k < N, τ * δ < ‖K (landweberSeq K yδ ω x₀ k) - yδ‖) :
    (N : ℝ) ≤ ‖x₀ - xstar‖ ^ 2 / (ω * τ * (τ - 2) * δ ^ 2) := by
  let x := landweberSeq K yδ ω x₀
  have hdec : ∀ k < N, ω * τ * (τ - 2) * δ ^ 2 ≤
      ‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2 := fun k hk ↦ by
    have hm : ω * (1 - 2 / τ) * ‖K (x k) - yδ‖ ^ 2 ≤
        ‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2 :=
      landweber_monotone_of_discrepancy K hω hstep hτ.le hnoise (x k) (hlarge k hk).le
    have hτ_pos : 0 < τ := by linarith
    have hcoef_nn : 0 ≤ ω * (1 - 2 / τ) :=
      mul_nonneg hω.le (by rw [sub_nonneg, div_le_one hτ_pos]; exact hτ.le)
    have hsq_le : (τ * δ) ^ 2 ≤ ‖K (x k) - yδ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hlarge k hk).le 2
    have h1 := mul_le_mul_of_nonneg_left hsq_le hcoef_nn
    have heq : ω * (1 - 2 / τ) * (τ * δ) ^ 2 = ω * τ * (τ - 2) * δ ^ 2 := by
      field_simp [hτ_pos.ne']
    linarith
  have hsum : (N : ℝ) * (ω * τ * (τ - 2) * δ ^ 2) ≤ ‖x₀ - xstar‖ ^ 2 := by
    calc (N : ℝ) * (ω * τ * (τ - 2) * δ ^ 2)
        = ∑ _k ∈ Finset.range N, (ω * τ * (τ - 2) * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, (‖x k - xstar‖ ^ 2 - ‖x (k + 1) - xstar‖ ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hdec k (Finset.mem_range.mp hk)
      _ = ‖x 0 - xstar‖ ^ 2 - ‖x N - xstar‖ ^ 2 :=
          Finset.sum_range_sub' (fun k ↦ ‖x k - xstar‖ ^ 2) N
      _ ≤ ‖x₀ - xstar‖ ^ 2 := by
          change ‖x₀ - xstar‖ ^ 2 - ‖x N - xstar‖ ^ 2 ≤ _
          linarith [sq_nonneg ‖x N - xstar‖]
  rw [le_div_iff₀ (by positivity)]
  exact hsum

/-- **Finite termination of Morozov's discrepancy principle**:
for any `δ > 0` and `τ > 2`, there exists a finite stopping index `k : ℕ` with
`‖K x_k^δ - y^δ‖ ≤ τ * δ`. -/
@[main_result, folklore]
theorem landweber_morozov_terminates (K : X →L[ℝ] Y) {yδ : Y} {xstar x₀ : X} {ω δ τ : ℝ}
    (hω : 0 < ω) (hstep : ω * ‖K‖ ^ 2 ≤ 1) (hδ : 0 < δ) (hτ : 2 < τ)
    (hnoise : ‖yδ - K xstar‖ ≤ δ) :
    ∃ k : ℕ, ‖K (landweberSeq K yδ ω x₀ k) - yδ‖ ≤ τ * δ := by
  by_contra hno
  push Not at hno
  let N : ℕ := Nat.floor (‖x₀ - xstar‖ ^ 2 / (ω * τ * (τ - 2) * δ ^ 2)) + 1
  have hle := landweber_morozov_count_le K hω hstep hδ hτ hnoise N (fun k _ ↦ hno k)
  have hgt : ‖x₀ - xstar‖ ^ 2 / (ω * τ * (τ - 2) * δ ^ 2) < (N : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one _
  linarith

end LandweberTheory

end OptimizationDynamics.Operator.Landweber
