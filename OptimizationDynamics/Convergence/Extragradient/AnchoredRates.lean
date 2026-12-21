/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FixedPoint.Halpern
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Inv

/-! # Anchored Halpern and extragradient `O(1/k)` / `O(1/k²)` rates (`7.21`)

This module proves optimal non-asymptotic last-iterate convergence rates for anchored fixed-point
and variational-inequality algorithms on **arbitrary real inner product spaces `H`** (no
completeness, compactness, or finite-dimensionality assumption):

* **Halpern iteration with `α_k = 1 / (k + 2)` (`halpern_residual_le_two_div_succ`,
  `halpern_residual_sq_le_four_div_succ_sq`):** exact sharp constant `2 ‖x₀ - x*‖ / (k + 1)` on
  the fixed-point residual `‖x_k - T x_k‖` for any nonexpansive `T : H → H` (`[lieder2021]`).
* **Extra-Anchored Gradient with constant step size (`eagCIter`, `eag_c_operator_norm_sq_le`):**
  exact `O(1 / (k + 1)²)` last-iterate rate on the squared operator
  norm `‖F(x_k)‖²` for any monotone `L`-Lipschitz `F : H → H` and any step `0 < α ≤ 1 / (√2 L)`
  (`[yoon2021]`), proved via the elementary quasi-monotone energy
  `E_k = (α / 2) (k + 1)² ‖F(x_k)‖² + (k + 1) ⟪F(x_k), x_k - x₀⟫`.
-/

@[expose] public section

open Filter Finset Real Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### 1. Lieder's sharp `O(1 / (k + 1))` Halpern iteration rate -/

private noncomputable def liederPotential (T : H → H) (x₀ : H) (k : ℕ) : ℝ :=
  let xk := halpern T (fun j ↦ 1 / ((j : ℝ) + 2)) x₀ k
  let pk := xk - T xk
  ((k : ℝ) * ((k : ℝ) + 1) / 2) * ‖pk‖ ^ 2 + ((k : ℝ) + 1) * ⟪pk, xk - x₀⟫_ℝ

private lemma liederPotential_antitone {T : H → H} (hT : LipschitzWith 1 T) (x₀ : H) (k : ℕ) :
    liederPotential T x₀ (k + 1) ≤ liederPotential T x₀ k := by
  let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
  set xk := halpern T α x₀ k
  set xk1 := halpern T α x₀ (k + 1)
  set pk := xk - T xk
  set pk1 := xk1 - T xk1
  set sk := xk - x₀
  set sk1 := xk1 - x₀
  have hrec : xk1 = (1 / ((k : ℝ) + 2)) • x₀ + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • T xk := by
    have h1 : 1 - (1 / ((k : ℝ) + 2)) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      have hpos : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    simp only [xk1, xk, α, halpern_succ, h1]
  have hne_k2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hne_k1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsk1_eq : sk1 = (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (sk - pk) := by
    have : xk1 - x₀ = (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (T xk - x₀) := by
      rw [hrec]
      have hcoeff : (1 / ((k : ℝ) + 2) : ℝ) - 1 = -(((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
        field_simp; ring
      have hsplit : (1 / ((k : ℝ) + 2) : ℝ) • x₀ + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • T xk - x₀ =
          ((1 / ((k : ℝ) + 2) : ℝ) - 1) • x₀ + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • T xk := by
        module
      rw [hsplit, hcoeff]; module
    have hTp : T xk - x₀ = sk - pk := by dsimp only [sk, pk]; abel
    simpa only [sk1, hTp] using this
  have hdiff_x : xk1 - xk = -(((1 : ℝ) / ((k : ℝ) + 1)) • sk1) - pk := by
    have h1 : ((k : ℝ) + 1) • (xk1 - xk) = -sk1 - ((k : ℝ) + 1) • pk := by
      have hsk1_mul : ((k : ℝ) + 2) • sk1 = ((k : ℝ) + 1) • (sk - pk) := by
        rw [hsk1_eq, smul_smul, mul_div_cancel₀ _ hne_k2]
      have hx : xk1 - xk = sk1 - sk := by dsimp only [sk1, sk]; abel
      rw [hx]
      have : ((k : ℝ) + 1) • (sk1 - sk) = ((k : ℝ) + 1) • sk1 - ((k : ℝ) + 1) • sk :=
        smul_sub _ _ _
      rw [this]
      have : ((k : ℝ) + 1) • sk = ((k : ℝ) + 2) • sk1 + ((k : ℝ) + 1) • pk :=
        eq_add_of_sub_eq (by rw [← smul_sub, ← hsk1_mul])
      rw [this]; module
    have := congrArg (fun v : H ↦ (1 / ((k : ℝ) + 1)) • v) h1
    simpa only [smul_smul, one_div_mul_cancel hne_k1, one_smul, smul_sub, smul_neg,
      neg_smul] using this
  have hdiff_T : T xk1 - T xk = -(((1 : ℝ) / ((k : ℝ) + 1)) • sk1) - pk1 := by
    have hrel : T xk1 - T xk = (xk1 - xk) - pk1 + pk := by dsimp only [pk1, pk]; abel
    rw [hrel, hdiff_x]; abel
  have hnonexp : ‖T xk1 - T xk‖ ^ 2 ≤ ‖xk1 - xk‖ ^ 2 := by
    have h := hT.dist_le_mul xk1 xk
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hdiff_T, hdiff_x] at hnonexp
  have hexp (p : H) : ‖-(((1 : ℝ) / ((k : ℝ) + 1)) • sk1) - p‖ ^ 2 =
      ‖(1 / ((k : ℝ) + 1)) • sk1‖ ^ 2 + (2 / ((k : ℝ) + 1)) * ⟪p, sk1⟫_ℝ + ‖p‖ ^ 2 := by
    have heq : -(((1 : ℝ) / ((k : ℝ) + 1)) • sk1) - p =
        -(((1 : ℝ) / ((k : ℝ) + 1)) • sk1 + p) := by abel
    rw [heq, norm_neg, norm_add_sq_real, inner_smul_left, real_inner_comm p sk1]
    simp only [conj_trivial]; ring
  rw [hexp pk1, hexp pk] at hnonexp
  have hcore : ‖pk1‖ ^ 2 + (2 / ((k : ℝ) + 1)) * ⟪pk1, sk1⟫_ℝ ≤
      ‖pk‖ ^ 2 + (2 / ((k : ℝ) + 1)) * ⟪pk, sk1⟫_ℝ := by linarith
  have hinner_sub : (2 / ((k : ℝ) + 1)) * ⟪pk, sk1⟫_ℝ =
      (2 / ((k : ℝ) + 2)) * ⟪pk, sk⟫_ℝ - (2 / ((k : ℝ) + 2)) * ‖pk‖ ^ 2 := by
    rw [hsk1_eq, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hinner_sub] at hcore
  have hmul := mul_le_mul_of_nonneg_left hcore
    (show 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 by positivity)
  have hgoal : ((((k : ℝ) + 1) * (((k : ℝ) + 1) + 1)) / 2) * ‖pk1‖ ^ 2 +
      (((k : ℝ) + 1) + 1) * ⟪pk1, sk1⟫_ℝ ≤
    ((k : ℝ) * ((k : ℝ) + 1) / 2) * ‖pk‖ ^ 2 + ((k : ℝ) + 1) * ⟪pk, sk⟫_ℝ := by
    have hL : ((((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) *
        (‖pk1‖ ^ 2 + (2 / ((k : ℝ) + 1)) * ⟪pk1, sk1⟫_ℝ) =
        ((((k : ℝ) + 1) * (((k : ℝ) + 1) + 1)) / 2) * ‖pk1‖ ^ 2 +
          (((k : ℝ) + 1) + 1) * ⟪pk1, sk1⟫_ℝ := by
      field_simp; ring
    have hR : ((((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) *
        (‖pk‖ ^ 2 + ((2 / ((k : ℝ) + 2)) * ⟪pk, sk⟫_ℝ - (2 / ((k : ℝ) + 2)) * ‖pk‖ ^ 2)) =
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * ‖pk‖ ^ 2 + ((k : ℝ) + 1) * ⟪pk, sk⟫_ℝ := by
      field_simp; ring
    linarith
  simpa only [liederPotential, Nat.cast_add, Nat.cast_one] using hgoal

/-- **Lieder's sharp `O(1 / (k + 1))` Halpern iteration rate (`7.21`).**
For any nonexpansive operator `T : H → H` on an arbitrary real inner product space `H` possessing
a fixed point `x*`, Halpern iteration with `α_k = 1 / (k + 2)` satisfies
`‖x_k - T x_k‖ ≤ 2 ‖x₀ - x*‖ / (k + 1)` for every `k : ℕ`. This differs from [lieder2021],
Theorem 2.1, by requiring no completeness or finite-dimensionality assumption on `H`. -/
@[main_result, cite lieder2021 "Theorem 2.1" (relation := adapted),
  convergence (problem := general) (algorithm := halpern) (mode := lastIterate)
    (rate := "O(1/k)")]
theorem halpern_residual_le_two_div_succ {T : H → H} (hT : LipschitzWith 1 T)
    {xstar : H} (hfix : T xstar = xstar) (x₀ : H) (k : ℕ) :
    let xk := halpern T (fun j ↦ 1 / ((j : ℝ) + 2)) x₀ k
    ‖xk - T xk‖ ≤ 2 * ‖x₀ - xstar‖ / ((k : ℝ) + 1) := by
  dsimp only
  have hpot_le : liederPotential T x₀ k ≤ 0 := by
    have hmono : ∀ n : ℕ, liederPotential T x₀ n ≤ liederPotential T x₀ 0 := fun n ↦ by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (liederPotential_antitone hT x₀ n).trans ih
    have h0 : liederPotential T x₀ 0 = 0 := by
      simp [liederPotential]
    linarith [hmono k]
  set xk := halpern T (fun j ↦ 1 / ((j : ℝ) + 2)) x₀ k
  set pk := xk - T xk
  have hfirm : (1 / 2 : ℝ) * ‖pk‖ ^ 2 ≤ ⟪pk, xk - xstar⟫_ℝ := by
    have hne : ‖T xk - xstar‖ ^ 2 ≤ ‖xk - xstar‖ ^ 2 := by
      have h := hT.dist_le_mul xk xstar
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, hfix] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hexp : ‖T xk - xstar‖ ^ 2 =
        ‖xk - xstar‖ ^ 2 - 2 * ⟪pk, xk - xstar⟫_ℝ + ‖pk‖ ^ 2 := by
      have heq : T xk - xstar = (xk - xstar) - pk := by dsimp only [pk]; abel
      rw [heq, norm_sub_sq_real, real_inner_comm (xk - xstar) pk]
    linarith
  have hcs : -‖pk‖ * ‖x₀ - xstar‖ ≤ ⟪pk, xstar - x₀⟫_ℝ := by
    have h := abs_real_inner_le_norm pk (xstar - x₀)
    have h1 := (abs_le.mp h).1
    rw [norm_sub_rev xstar x₀] at h1
    rw [show -‖pk‖ * ‖x₀ - xstar‖ = -(‖pk‖ * ‖x₀ - xstar‖) by ring]
    exact h1
  have hinner_lb : (1 / 2 : ℝ) * ‖pk‖ ^ 2 - ‖pk‖ * ‖x₀ - xstar‖ ≤ ⟪pk, xk - x₀⟫_ℝ := by
    have hsplit : xk - x₀ = (xk - xstar) + (xstar - x₀) := by abel
    rw [hsplit, inner_add_right]
    linarith
  have hcomb : (((k : ℝ) + 1) ^ 2 / 2) * ‖pk‖ ^ 2 ≤ ((k : ℝ) + 1) * ‖pk‖ * ‖x₀ - xstar‖ := by
    have hp_def : liederPotential T x₀ k =
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * ‖pk‖ ^ 2 + ((k : ℝ) + 1) * ⟪pk, xk - x₀⟫_ℝ := rfl
    have hk_pos : 0 ≤ (k : ℝ) + 1 := by positivity
    nlinarith [hpot_le, hp_def, mul_le_mul_of_nonneg_left hinner_lb hk_pos]
  by_cases hpk0 : ‖pk‖ = 0
  · rw [hpk0]; positivity
  · have hpk_pos : 0 < ‖pk‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpk0)
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hprod : 0 < ((k : ℝ) + 1) * ‖pk‖ := mul_pos hk_pos hpk_pos
    have hlin : ((k : ℝ) + 1) * ‖pk‖ ≤ 2 * ‖x₀ - xstar‖ := by
      have : (((k : ℝ) + 1) * ‖pk‖) * (((k : ℝ) + 1) * ‖pk‖) ≤
          (((k : ℝ) + 1) * ‖pk‖) * (2 * ‖x₀ - xstar‖) := by linarith [hcomb]
      exact le_of_mul_le_mul_left this hprod
    exact (le_div_iff₀ hk_pos).mpr (by linarith)

/-- Squared-residual corollary of Lieder's Halpern rate (`7.21`). -/
@[folklore, convergence (problem := general) (algorithm := halpern) (mode := lastIterate)
  (rate := "O(1/k^2)")]
theorem halpern_residual_sq_le_four_div_succ_sq {T : H → H} (hT : LipschitzWith 1 T)
    {xstar : H} (hfix : T xstar = xstar) (x₀ : H) (k : ℕ) :
    let xk := halpern T (fun j ↦ 1 / ((j : ℝ) + 2)) x₀ k
    ‖xk - T xk‖ ^ 2 ≤ 4 * ‖x₀ - xstar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  dsimp only
  have h := halpern_residual_le_two_div_succ hT hfix x₀ k
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have heq : (2 * ‖x₀ - xstar‖ / ((k : ℝ) + 1)) ^ 2 =
      4 * ‖x₀ - xstar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by rw [div_pow, mul_pow]; ring
  linarith [hsq, heq]

/-! ### 2. Extra-Anchored Gradient (`EAG-C`) `O(1 / (k + 1)²)` last-iterate rate -/

/-- Extra-Anchored Gradient with constant step size `α` and anchor weights `β_k = 1 / (k + 2)`
(`EAG-C`, Yoon–Ryu 2021). -/
noncomputable def eagCIter (F : H → H) (α : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let xk := eagCIter F α x₀ k
    let βk : ℝ := 1 / ((k : ℝ) + 2)
    let yk := xk + βk • (x₀ - xk) - α • F xk
    xk + βk • (x₀ - xk) - α • F yk

attribute [nolint provenance taxonomy] eagCIter.eq_def

private lemma sum_two_div_succ_sq_le_four (k : ℕ) :
    ∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 4 := by
  have htel : ∀ n : ℕ, ∑ j ∈ range (n + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [sum_range_succ]
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        have hn2 : 0 < (n : ℝ) + 2 := by positivity
        have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
          rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
          have hsub : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp; ring
          rw [hsub]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
  have hle : ∑ j ∈ range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
    cases k with
    | zero => simp
    | succ n =>
      have h1 := htel n
      have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
  calc ∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2
      = 2 * ∑ j ∈ range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * 2 := by linarith
    _ = 4 := by norm_num

/-- **Extra-Anchored Gradient (`EAG-C`) `O(1 / (k + 1)²)` squared operator-norm rate (`7.21`).**
For any monotone `L`-Lipschitz operator `F : H → H` on an arbitrary real inner product space `H`
with a zero `x*` (`F x* = 0`), and any constant step size `0 < α` with `2 α² L² ≤ 1` (i.e.
`α ≤ 1 / (√2 L)`), `eagCIter F α x₀` satisfies
`‖F(x_k)‖² ≤ 5 exp 4 * ‖x₀ - x*‖² / (α² (k + 1)²)` for every `k : ℕ`. This differs from
[yoon2021], Theorem 2, by using a larger step-size range `α ≤ 1 / (√2 L)` with an elementary
quasi-monotone energy bound on arbitrary real inner product spaces. -/
@[main_result, cite yoon2021 "Theorem 2, EAG-C" (relation := adapted),
  convergence (problem := monotone) (algorithm := extragradient) (mode := lastIterate)
    (rate := "O(1/k^2)")]
theorem eag_c_operator_norm_sq_le {F : H → H} {L : ℝ≥0}
    (hmono : ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hlip : LipschitzWith L F)
    {xstar : H} (hzero : F xstar = 0)
    {α : ℝ} (hα : 0 < α) (hαL : 2 * α ^ 2 * (L : ℝ) ^ 2 ≤ 1)
    (x₀ : H) (k : ℕ) :
    ‖F (eagCIter F α x₀ k)‖ ^ 2 ≤
      5 * Real.exp 4 * ‖x₀ - xstar‖ ^ 2 / (α ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  let R : ℝ := ‖x₀ - xstar‖
  let E : ℕ → ℝ := fun n ↦
    let xn := eagCIter F α x₀ n
    (α / 2) * ((n : ℝ) + 1) ^ 2 * ‖F xn‖ ^ 2 + ((n : ℝ) + 1) * ⟪F xn, xn - x₀⟫_ℝ
  let U : ℕ → ℝ := fun n ↦ E n + R ^ 2 / α
  have hlb : ∀ n : ℕ, (α / 4) * ((n : ℝ) + 1) ^ 2 * ‖F (eagCIter F α x₀ n)‖ ^ 2 ≤ U n := fun n ↦ by
    set xn := eagCIter F α x₀ n
    have hm : 0 ≤ ⟪F xn, xn - xstar⟫_ℝ := by simpa only [hzero, sub_zero] using hmono xn xstar
    have hcs : -‖F xn‖ * R ≤ ⟪F xn, xstar - x₀⟫_ℝ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm (F xn) (xstar - x₀))).1
      rw [norm_sub_rev] at h1; linarith
    have hinner : -‖F xn‖ * R ≤ ⟪F xn, xn - x₀⟫_ℝ := by
      have : xn - x₀ = (xn - xstar) + (xstar - x₀) := by abel
      rw [this, inner_add_right]; linarith
    have hyoung : ((n : ℝ) + 1) * ‖F xn‖ * R ≤
        (α / 4) * ((n : ℝ) + 1) ^ 2 * ‖F xn‖ ^ 2 + R ^ 2 / α := by
      have hsq : 0 ≤ ((α / 2) * ((n : ℝ) + 1) * ‖F xn‖ - R) ^ 2 := sq_nonneg _
      have : α * ((n : ℝ) + 1) * ‖F xn‖ * R ≤
          (α ^ 2 / 4) * ((n : ℝ) + 1) ^ 2 * ‖F xn‖ ^ 2 + R ^ 2 := by linarith
      have := div_le_div_of_nonneg_right this hα.le
      field_simp at this ⊢; linarith
    dsimp only [U, E]
    have hn_nn : 0 ≤ (n : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hinner hn_nn, hyoung]
  have hstep : ∀ n : ℕ, E (n + 1) ≤ E n + (α / 2) * ‖F (eagCIter F α x₀ n)‖ ^ 2 := fun n ↦ by
    set xn := eagCIter F α x₀ n
    set βn : ℝ := 1 / ((n : ℝ) + 2)
    set yn := xn + βn • (x₀ - xn) - α • F xn
    set xn1 := eagCIter F α x₀ (n + 1)
    set pn := F xn
    set qn := F yn
    set pn1 := F xn1
    set sn := xn - x₀
    set sn1 := xn1 - x₀
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hxn1 : xn1 = xn + βn • (x₀ - xn) - α • qn := rfl
    have hxy : xn1 - yn = α • (pn - qn) := by rw [hxn1]; dsimp only [yn]; module
    have hsn1 : sn1 = (((n : ℝ) + 1) / ((n : ℝ) + 2)) • sn - α • qn := by
      have h1 : 1 - βn = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by dsimp only [βn]; field_simp; ring
      have : xn1 - x₀ = (1 - βn) • (xn - x₀) - α • qn := by rw [hxn1]; module
      simpa only [sn1, sn, h1] using this
    have hdx : ((n : ℝ) + 1) • (xn1 - xn) = -sn1 - (α * ((n : ℝ) + 2)) • qn := by
      have h1 : xn1 - xn = -(βn • sn) - α • qn := by rw [hxn1]; dsimp only [sn]; module
      have h2 : ((n : ℝ) + 1) • (-(βn • sn)) = -((((n : ℝ) + 1) / ((n : ℝ) + 2)) • sn) := by
        dsimp only [βn]; rw [smul_neg, smul_smul]; congr 1; congr 1; field_simp
      rw [h1, smul_sub, h2, hsn1]; module
    have hmono_step : 0 ≤ ⟪pn1 - pn, -sn1 - (α * ((n : ℝ) + 2)) • qn⟫_ℝ := by
      rw [← hdx, inner_smul_right]
      exact mul_nonneg (by positivity) (hmono xn1 xn)
    have hinner_sn1 : ⟪pn, sn1⟫_ℝ =
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ⟪pn, sn⟫_ℝ - α * ⟪pn, qn⟫_ℝ := by
      rw [hsn1, inner_sub_right, inner_smul_right, inner_smul_right]
    have hbase : ((n : ℝ) + 2) * ⟪pn1, sn1⟫_ℝ - ((n : ℝ) + 1) * ⟪pn, sn⟫_ℝ ≤
        -α * ((n : ℝ) + 2) ^ 2 * ⟪pn1 - pn, qn⟫_ℝ - α * ((n : ℝ) + 2) * ⟪pn, qn⟫_ℝ := by
      rw [inner_sub_right, inner_neg_right, inner_smul_right, inner_sub_left, hinner_sn1]
        at hmono_step
      have hmul := mul_le_mul_of_nonneg_left hmono_step (show 0 ≤ (n : ℝ) + 2 by positivity)
      have hcancel : ((n : ℝ) + 2) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) = (n : ℝ) + 1 :=
        mul_div_cancel₀ _ hne
      have hmul' : 0 ≤ ((n : ℝ) + 2) * (-⟪pn1, sn1⟫_ℝ +
          ((n : ℝ) + 1) / ((n : ℝ) + 2) * ⟪pn, sn⟫_ℝ - α * ⟪pn, qn⟫_ℝ -
          α * ((n : ℝ) + 2) * (⟪pn1, qn⟫_ℝ - ⟪pn, qn⟫_ℝ)) := by
        rw [← inner_sub_left]; linarith [hmul]
      rw [inner_sub_left]
      have hlin : ((n : ℝ) + 2) * (((n : ℝ) + 1) / ((n : ℝ) + 2) * ⟪pn, sn⟫_ℝ) =
          ((n : ℝ) + 1) * ⟪pn, sn⟫_ℝ := by rw [← mul_assoc, hcancel]
      linarith [hmul', hlin]
    have hlip_sq : ‖pn1 - qn‖ ^ 2 ≤ α ^ 2 * (L : ℝ) ^ 2 * ‖pn - qn‖ ^ 2 := by
      have h := hlip.dist_le_mul xn1 yn
      simp only [dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg hα.le] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      have h1 : ‖pn1 - qn‖ ^ 2 ≤ (L : ℝ) ^ 2 * (α ^ 2 * ‖pn - qn‖ ^ 2) := by
        simpa only [mul_pow] using hsq
      linarith
    have hid : -⟪pn1 - pn, qn⟫_ℝ =
        (1 / 2 : ℝ) * (‖pn‖ ^ 2 - ‖pn1‖ ^ 2 + ‖pn1 - qn‖ ^ 2 - ‖pn - qn‖ ^ 2) := by
      have h1 := norm_sub_sq_real pn1 qn
      have h2 := norm_sub_sq_real pn qn
      rw [inner_sub_left]; linarith
    have hamgm : α * ((n : ℝ) + 2) * ⟪pn, pn - qn⟫_ℝ ≤
        α * ‖pn‖ ^ 2 + (α / 4) * ((n : ℝ) + 2) ^ 2 * ‖pn - qn‖ ^ 2 := by
      have hsq : 0 ≤ ‖pn - (((n : ℝ) + 2) / 2) • (pn - qn)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (show 0 ≤ ((n : ℝ) + 2) / 2 by positivity)] at hsq
      have : ((n : ℝ) + 2) * ⟪pn, pn - qn⟫_ℝ ≤
          ‖pn‖ ^ 2 + ((n : ℝ) + 2) ^ 2 / 4 * ‖pn - qn‖ ^ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hα.le]
    have hq_split : -α * ((n : ℝ) + 2) * ⟪pn, qn⟫_ℝ =
        -α * ((n : ℝ) + 2) * ‖pn‖ ^ 2 + α * ((n : ℝ) + 2) * ⟪pn, pn - qn⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hslack : 0 ≤ (α / 4) * ((n : ℝ) + 2) ^ 2 * (1 - 2 * α ^ 2 * (L : ℝ) ^ 2) *
        ‖pn - qn‖ ^ 2 := by
      have : 0 ≤ 1 - 2 * α ^ 2 * (L : ℝ) ^ 2 := by linarith
      positivity
    dsimp only [E]
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    have hcoef_lip : α * ((n : ℝ) + 2) ^ 2 * ((1 / 2 : ℝ) * (‖pn1 - qn‖ ^ 2 - ‖pn - qn‖ ^ 2)) ≤
        -(α / 2) * ((n : ℝ) + 2) ^ 2 * (1 - α ^ 2 * (L : ℝ) ^ 2) * ‖pn - qn‖ ^ 2 := by
      nlinarith [hlip_sq, show 0 ≤ α * ((n : ℝ) + 2) ^ 2 by positivity]
    have hquad_pn : (α / 2) * ((n : ℝ) + 2) ^ 2 * ‖pn‖ ^ 2 - α * ((n : ℝ) + 2) * ‖pn‖ ^ 2 +
        α * ‖pn‖ ^ 2 = (α / 2) * ((n : ℝ) + 1) ^ 2 * ‖pn‖ ^ 2 + (α / 2) * ‖pn‖ ^ 2 := by ring
    linarith [hbase, congrArg (fun t ↦ α * ((n : ℝ) + 2) ^ 2 * t) hid, hq_split, hamgm,
      hcoef_lip, hslack, hquad_pn]
  have hU_step : ∀ n : ℕ, U (n + 1) ≤ (1 + 2 / ((n : ℝ) + 1) ^ 2) * U n := fun n ↦ by
    have h1 := hstep n
    have h2 := hlb n
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hnorm_le : (α / 2) * ‖F (eagCIter F α x₀ n)‖ ^ 2 ≤ (2 / ((n : ℝ) + 1) ^ 2) * U n := by
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / ((n : ℝ) + 1) ^ 2 by positivity)
      have heq : (2 / ((n : ℝ) + 1) ^ 2) *
          ((α / 4) * ((n : ℝ) + 1) ^ 2 * ‖F (eagCIter F α x₀ n)‖ ^ 2) =
          (α / 2) * ‖F (eagCIter F α x₀ n)‖ ^ 2 := by field_simp; ring
      linarith
    dsimp only [U] at hnorm_le ⊢
    linarith
  have hU_bound : U k ≤ Real.exp (∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2) * U 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Real.exp_add]
      have h1 : 1 + 2 / ((k : ℝ) + 1) ^ 2 ≤ Real.exp (2 / ((k : ℝ) + 1) ^ 2) := by
        linarith [Real.add_one_le_exp (2 / ((k : ℝ) + 1) ^ 2)]
      have hUk_nn : 0 ≤ U k := (by positivity : (0 : ℝ) ≤ _).trans (hlb k)
      calc U (k + 1) ≤ (1 + 2 / ((k : ℝ) + 1) ^ 2) * U k := hU_step k
        _ ≤ Real.exp (2 / ((k : ℝ) + 1) ^ 2) * U k := mul_le_mul_of_nonneg_right h1 hUk_nn
        _ ≤ Real.exp (2 / ((k : ℝ) + 1) ^ 2) *
              (Real.exp (∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2) * U 0) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2) *
              Real.exp (2 / ((k : ℝ) + 1) ^ 2) * U 0 := by ring
  have hU0_le : U 0 ≤ (5 / 4 : ℝ) * (R ^ 2 / α) := by
    have hF0 : ‖F x₀‖ ^ 2 ≤ (L : ℝ) ^ 2 * R ^ 2 := by
      have h := hlip.dist_le_mul x₀ xstar
      simp only [dist_eq_norm, hzero, sub_zero] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      simpa only [mul_pow] using hsq
    have hE0 : E 0 = (α / 2) * ‖F x₀‖ ^ 2 := by simp [E, eagCIter]
    have hterm : (α / 2) * ‖F x₀‖ ^ 2 ≤ R ^ 2 / (4 * α) := by
      have h1 : (α / 2) * (L : ℝ) ^ 2 * R ^ 2 ≤ R ^ 2 / (4 * α) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * α)]
        nlinarith [hαL, sq_nonneg R]
      nlinarith [hF0]
    dsimp only [U]
    rw [hE0]
    have hdiv : R ^ 2 / (4 * α) = (1 / 4 : ℝ) * (R ^ 2 / α) := by ring
    linarith [hterm, hdiv]
  have hexp_le : Real.exp (∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr (sum_two_div_succ_sq_le_four k)
  have hfinal : (α / 4) * ((k : ℝ) + 1) ^ 2 * ‖F (eagCIter F α x₀ k)‖ ^ 2 ≤
      Real.exp 4 * ((5 / 4 : ℝ) * (R ^ 2 / α)) := by
    have hU0_nn : 0 ≤ U 0 := (by positivity : (0 : ℝ) ≤ _).trans (hlb 0)
    calc (α / 4) * ((k : ℝ) + 1) ^ 2 * ‖F (eagCIter F α x₀ k)‖ ^ 2
        ≤ U k := hlb k
      _ ≤ Real.exp (∑ j ∈ range k, (2 : ℝ) / ((j : ℝ) + 1) ^ 2) * U 0 := hU_bound
      _ ≤ Real.exp 4 * U 0 := mul_le_mul_of_nonneg_right hexp_le hU0_nn
      _ ≤ Real.exp 4 * ((5 / 4 : ℝ) * (R ^ 2 / α)) :=
          mul_le_mul_of_nonneg_left hU0_le (Real.exp_pos _).le
  have hden_pos : 0 < α ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have := mul_le_mul_of_nonneg_left hfinal (show 0 ≤ 4 * α by positivity)
  have hL : 4 * α * ((α / 4) * ((k : ℝ) + 1) ^ 2 * ‖F (eagCIter F α x₀ k)‖ ^ 2) =
      ‖F (eagCIter F α x₀ k)‖ ^ 2 * (α ^ 2 * ((k : ℝ) + 1) ^ 2) := by ring
  have hR : 4 * α * (Real.exp 4 * ((5 / 4 : ℝ) * (R ^ 2 / α))) =
      5 * Real.exp 4 * R ^ 2 := by field_simp
  change ‖F (eagCIter F α x₀ k)‖ ^ 2 * (α ^ 2 * ((k : ℝ) + 1) ^ 2) ≤ 5 * Real.exp 4 * R ^ 2
  linarith

end OptimizationDynamics
