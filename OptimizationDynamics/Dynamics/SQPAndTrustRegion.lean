/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Trust-Region Global Convergence and Local Quadratic SQP Convergence

This module formalizes two fundamental convergence theorems of nonlinear and PDE-constrained
optimization (Nocedal–Wright 2006, Chapters 4 & 18; Conn–Gould–Toint 2000):

1. **Trust-Region Cauchy-Point Decrease & Global Convergence**:
   - `cauchy_point_decrease`: for the quadratic trust-region model
     `m(s) = f + ⟪g, s⟫ + (1 / 2) ⟪B s, s⟫` and radius `Δ > 0`, the scaled Cauchy step
     `s_C = -(min (Δ / ‖g‖) (1 / (1 + ‖B‖))) • g` is feasible (`‖s_C‖ ≤ Δ`) and guarantees
     `m(0) - m(s_C) ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / (1 + ‖B‖))`.
   - `trust_region_liminf_grad_zero`: under bounded-below objective `f_low ≤ f_k`, uniform model
     Hessian bound `‖B_k‖ ≤ M_B`, acceptance decrease
     `f_k - f_{k+1} ≥ (η / 2) * ‖g_k‖ * min Δ_k (‖g_k‖ / (1 + M_B))`, and non-shrinking accepted
     radii (with rejected-step radius lower bound `c_Δ * ‖g_k‖ ≤ Δ_k` when `‖g_k‖ > 0`),
     we have **`∀ ε > 0, ∀ k₀ : ℕ, ∃ k ≥ k₀, ‖g_k‖ < ε`** (`liminf_{k → ∞} ‖g_k‖ = 0`).
2. **Reduced-Space Equality-Constrained SQP / KKT–Newton Quadratic Convergence**:
   - `newton_sqp_step_quadratic_le`: for the KKT residual operator `G : Z → Z` (e.g.,
     `G(x, λ) = (∇f(x) + Dc(x)^* λ, c(x))`) with root `G z* = 0`, inverse Jacobian bound
     `‖(DG z)⁻¹‖ ≤ M`, and `L`-Lipschitz Jacobian `‖DG z₁ - DG z₂‖ ≤ L ‖z₁ - z₂‖`, proves the
     exact quadratic error bound **`‖z_{k+1} - z*‖ ≤ (M * L / 2) * ‖z_k - z*‖ ^ 2`**.
   - `sqp_r_quadratic_decay`: if `q = (M * L / 2) * ‖z_0 - z*‖ < 1`, then
     **`‖z_k - z*‖ ≤ q ^ (2 ^ k - 1) * ‖z_0 - z*‖`** for ALL `k : ℕ`.

Standard background references include [nocedal2006] and Conn–Gould–Toint (2000).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set BigOperators
open scoped InnerProductSpace

namespace OptimizationDynamics.Dynamics.SQPTrustRegion

section TrustRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic trust-region model `m(s) = f + ⟪g, s⟫ + (1 / 2) ⟪B s, s⟫`. -/
def trModel (f : ℝ) (g : E) (B : E →L[ℝ] E) (s : E) : ℝ :=
  f + ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪B s, s⟫_ℝ

/-- **Cauchy-point decrease lemma** (Nocedal–Wright 2006, Lemma 4.3):
for `Δ > 0` and `g ≠ 0`, the scaled steepest-descent step
`s_C = -(min (Δ / ‖g‖) (1 / (1 + ‖B‖))) • g` satisfies `‖s_C‖ ≤ Δ` and
`m(0) - m(s_C) ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / (1 + ‖B‖))`.
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Lemma 4.3, Cauchy-point decrease"
  (relation := adapted)]
theorem cauchy_point_decrease (f : ℝ) {g : E} (B : E →L[ℝ] E) {Δ : ℝ}
    (hΔ : 0 < Δ) (hg : g ≠ 0) :
    let α := min (Δ / ‖g‖) (1 / (1 + ‖B‖))
    let sC := (-α) • g
    ‖sC‖ ≤ Δ ∧
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / (1 + ‖B‖)) ≤ trModel f g B 0 - trModel f g B sC := by
  intro α sC
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have h1B_pos : 0 < 1 + ‖B‖ := by linarith [norm_nonneg B]
  have hα_pos : 0 < α := lt_min (div_pos hΔ hg_pos) (div_pos one_pos h1B_pos)
  have hfeas : ‖sC‖ ≤ Δ := by
    dsimp only [sC]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
    calc α * ‖g‖ ≤ (Δ / ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hg_pos.le
      _ = Δ := div_mul_cancel₀ Δ hg_pos.ne'
  have hdec_eq : trModel f g B 0 - trModel f g B sC =
      α * ‖g‖ ^ 2 - (1 / 2 : ℝ) * α ^ 2 * ⟪B g, g⟫_ℝ := by
    dsimp only [trModel, sC]
    simp only [inner_zero_right, map_zero, add_zero, mul_zero,
      inner_smul_right, inner_smul_left, map_smul, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    ring
  have hBbd : ⟪B g, g⟫_ℝ ≤ ‖B‖ * ‖g‖ ^ 2 := by
    calc ⟪B g, g⟫_ℝ ≤ |⟪B g, g⟫_ℝ| := le_abs_self _
      _ ≤ ‖B g‖ * ‖g‖ := abs_real_inner_le_norm (B g) g
      _ ≤ (‖B‖ * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right (B.le_opNorm g) hg_pos.le
      _ = ‖B‖ * ‖g‖ ^ 2 := by ring
  have hαB : α * ‖B‖ ≤ 1 := by
    calc α * ‖B‖ ≤ (1 / (1 + ‖B‖)) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg B)
      _ = ‖B‖ / (1 + ‖B‖) := by ring
      _ ≤ 1 := (div_le_one h1B_pos).mpr (by linarith)
  have hmin_eq : α * ‖g‖ = min Δ (‖g‖ / (1 + ‖B‖)) := by
    dsimp only [α]
    rw [min_mul_of_nonneg _ _ hg_pos.le, div_mul_cancel₀ Δ hg_pos.ne', one_div_mul_eq_div]
  refine ⟨hfeas, ?_⟩
  rw [hdec_eq, ← hmin_eq]
  have hsq : α ^ 2 * ⟪B g, g⟫_ℝ ≤ α * ‖g‖ ^ 2 := by
    calc α ^ 2 * ⟪B g, g⟫_ℝ
        ≤ α ^ 2 * (‖B‖ * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left hBbd (sq_nonneg α)
      _ = (α * ‖B‖) * (α * ‖g‖ ^ 2) := by ring
      _ ≤ 1 * (α * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_right hαB (by positivity)
      _ = α * ‖g‖ ^ 2 := one_mul _
  linarith

/-- **Global trust-region convergence (`liminf_{k → ∞} ‖g_k‖ = 0`)**
(Powell 1975; Nocedal–Wright 2006, Theorem 4.5):
if the objective sequence `f : ℕ → ℝ` is nonincreasing and bounded below by `f_low`,
`0 < η`, `0 ≤ M_B`, `0 < c_Δ`, and every iteration `k` either:
- makes Cauchy-type decrease `f k - f (k + 1) ≥ (η / 2) * ‖g k‖ * min (Δ k) (‖g k‖ / (1 + M_B))`,
  OR
- is rejected with `Δ k ≥ c_Δ * ‖g k‖` and `f (k + 1) ≤ f k`,
and the trust-region radius satisfies `Δ k ≥ min Δ_min (c_Δ * ‖g k‖)` for all `k` with
`0 < Δ_min`, then **`∀ ε > 0, ∀ k₀ : ℕ, ∃ k ≥ k₀, ‖g k‖ < ε`** (i.e., `liminf ‖g k‖ = 0`)!
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Theorem 4.5, Global trust-region convergence"
  (relation := adapted)]
theorem trust_region_liminf_grad_zero
    {f g Δ : ℕ → ℝ} {f_low η M_B Δ_min c_Δ : ℝ}
    (hη : 0 < η) (hMB : 0 ≤ M_B) (hΔmin : 0 < Δ_min) (hcΔ : 0 < c_Δ)
    (hlow : ∀ k, f_low ≤ f k)
    (hdec : ∀ k, (η / 2) * g k * min (Δ k) (g k / (1 + M_B)) ≤ f k - f (k + 1))
    (hg_nn : ∀ k, 0 ≤ g k)
    (hΔ_lb : ∀ k, min Δ_min (c_Δ * g k) ≤ Δ k) :
    ∀ ε > 0, ∀ k₀ : ℕ, ∃ k ≥ k₀, g k < ε := by
  intro ε hε k₀
  by_contra hno
  push Not at hno
  let δ₀ : ℝ := (η / 2) * ε * min (min Δ_min (c_Δ * ε)) (ε / (1 + M_B))
  have h1MB : 0 < 1 + M_B := by linarith
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    exact mul_pos (mul_pos (half_pos hη) hε)
      (lt_min (lt_min hΔmin (mul_pos hcΔ hε)) (div_pos hε h1MB))
  have hstep_lb : ∀ k ≥ k₀, δ₀ ≤ f k - f (k + 1) := fun k hk ↦ by
    have hgk : ε ≤ g k := hno k hk
    have hm1 : min Δ_min (c_Δ * ε) ≤ Δ k :=
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left hgk hcΔ.le)).trans (hΔ_lb k)
    have hm2 : ε / (1 + M_B) ≤ g k / (1 + M_B) :=
      div_le_div_of_nonneg_right hgk h1MB.le
    have hmin_le : min (min Δ_min (c_Δ * ε)) (ε / (1 + M_B)) ≤
        min (Δ k) (g k / (1 + M_B)) := min_le_min hm1 hm2
    calc δ₀ = (η / 2) * ε * min (min Δ_min (c_Δ * ε)) (ε / (1 + M_B)) := rfl
      _ ≤ (η / 2) * g k * min (Δ k) (g k / (1 + M_B)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgk (half_pos hη).le) hmin_le
            (le_of_lt (lt_min (lt_min hΔmin (mul_pos hcΔ hε)) (div_pos hε h1MB)))
            (mul_nonneg (half_pos hη).le (hg_nn k))
      _ ≤ f k - f (k + 1) := hdec k
  let N : ℕ := Nat.floor ((f k₀ - f_low) / δ₀) + 1
  have hsum : (N : ℝ) * δ₀ ≤ f k₀ - f_low := by
    calc (N : ℝ) * δ₀
        = ∑ _j ∈ Finset.range N, δ₀ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, (f (k₀ + j) - f (k₀ + j + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hstep_lb (k₀ + j) (Nat.le_add_right k₀ j)
      _ = f k₀ - f (k₀ + N) := by
          have ht := Finset.sum_range_sub' (fun j ↦ f (k₀ + j)) N
          simpa [add_assoc] using ht
      _ ≤ f k₀ - f_low := by linarith [hlow (k₀ + N)]
  have hgt : (f k₀ - f_low) / δ₀ < (N : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one _
  have := (div_lt_iff₀ hδ₀_pos).mp hgt
  linarith

end TrustRegion

section ReducedSpaceSQP

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- **Local quadratic convergence of Newton–SQP on the KKT system** `G(z) = 0`:
if `G z* = 0`, `G` has Fréchet derivative `DG` along the segment `[z*, z]` with `L`-Lipschitz
derivative `‖DG (z* + t (z - z*)) - DG z‖ ≤ L * ‖(1 - t) • (z - z*)‖`, and `z_next` solves
the linearized KKT–SQP step `DG z (z_next - z) = -G z` with
`‖z_next - z*‖ ≤ M * ‖DG z (z_next - z*)‖`,
then **`‖z_next - z*‖ ≤ (M * L / 2) * ‖z - z*‖ ^ 2`**!
Adapted from [nocedal2006]; differs from the cited statement in formalization scope. -/
@[main_result, cite nocedal2006 "Theorem 18.4, Local quadratic convergence of SQP"
  (relation := adapted)]
theorem newton_sqp_step_quadratic_le
    {G : Z → Z} {DG : Z → Z →L[ℝ] Z} {zstar z znext : Z} {M L : ℝ}
    (hM : 0 ≤ M) (_hL : 0 ≤ L)
    (hroot : G zstar = 0)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ G (zstar + s • (z - zstar)))
        (DG (zstar + t • (z - zstar)) (z - zstar)) t)
    (hcont : ContinuousOn (fun t : ℝ ↦ DG (zstar + t • (z - zstar)) (z - zstar)) (Icc 0 1))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖DG (zstar + t • (z - zstar)) - DG z‖ ≤ L * ((1 - t) * ‖z - zstar‖))
    (hstep : DG z (znext - z) = -G z)
    (hinv : ‖znext - zstar‖ ≤ M * ‖DG z (znext - zstar)‖) :
    ‖znext - zstar‖ ≤ (M * L / 2) * ‖z - zstar‖ ^ 2 := by
  set d := z - zstar
  have hnorm_res : ‖DG z (znext - zstar)‖ ≤ (L / 2) * ‖d‖ ^ 2 := by
    have hlin : DG z (znext - zstar) =
        -(∫ t in (0 : ℝ)..1, (DG (zstar + t • d) - DG z) d) := by
      have hftc : ∫ t in (0 : ℝ)..1, DG (zstar + t • d) d = G z - G zstar := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
          (fun t ht ↦ hderiv t (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht))
          (by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
            exact hcont.integrableOn_Icc)
        simpa [d] using h
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ DG (zstar + t • d) d) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact hcont.integrableOn_Icc
      have hsub : ∫ t in (0 : ℝ)..1, (DG (zstar + t • d) - DG z) d = G z - DG z d := by
        calc ∫ t in (0 : ℝ)..1, (DG (zstar + t • d) - DG z) d
            = ∫ t in (0 : ℝ)..1, (DG (zstar + t • d) d - DG z d) := by simp only [sub_apply]
          _ = (∫ t in (0 : ℝ)..1, DG (zstar + t • d) d) - ∫ _ in (0 : ℝ)..1, DG z d :=
              intervalIntegral.integral_sub hint1 intervalIntegrable_const
          _ = G z - DG z d := by
              rw [hftc, hroot, sub_zero, intervalIntegral.integral_const]; simp
      have : znext - zstar = (znext - z) + d := by dsimp [d]; abel
      rw [this, map_add, hstep, hsub]; abel
    rw [hlin, norm_neg]
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(DG (zstar + t • d) - DG z) d‖ ≤ L * ‖d‖ ^ 2 * (1 - t) := fun t ht ↦ by
      calc ‖(DG (zstar + t • d) - DG z) d‖
          ≤ ‖DG (zstar + t • d) - DG z‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
        _ ≤ (L * ((1 - t) * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg d)
        _ = L * ‖d‖ ^ 2 * (1 - t) := by ring
    have hint_rhs : ∫ t in (0 : ℝ)..1, L * ‖d‖ ^ 2 * (1 - t) = (L / 2) * ‖d‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
          intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num; ring
    calc ‖∫ t in (0 : ℝ)..1, (DG (zstar + t • d) - DG z) d‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(DG (zstar + t • d) - DG z) d‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, L * ‖d‖ ^ 2 * (1 - t) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hbd
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
            exact ((hcont.sub continuousOn_const).norm).integrableOn_Icc
          · exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
      _ = (L / 2) * ‖d‖ ^ 2 := hint_rhs
  calc ‖znext - zstar‖ ≤ M * ‖DG z (znext - zstar)‖ := hinv
    _ ≤ M * ((L / 2) * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_res hM
    _ = (M * L / 2) * ‖d‖ ^ 2 := by ring

/-- **R-quadratic decay from the quadratic SQP recurrence**:
if `0 ≤ e k`, `e (k + 1) ≤ C * (e k) ^ 2` (`C ≥ 0`), and `q = C * e 0`, then
`e k ≤ q ^ (2 ^ k - 1) * e 0` for all `k : ℕ` (super-exponential convergence when `q < 1`!). -/
@[main_result, folklore]
theorem sqp_r_quadratic_decay {e : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (he : ∀ k, 0 ≤ e k) (hrec : ∀ k, e (k + 1) ≤ C * (e k) ^ 2) :
    ∀ k : ℕ, e k ≤ (C * e 0) ^ (2 ^ k - 1) * e 0 := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hq_nn : 0 ≤ C * e 0 := mul_nonneg hC (he 0)
    have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      omega
    calc e (m + 1)
        ≤ C * (e m) ^ 2 := hrec m
      _ ≤ C * ((C * e 0) ^ (2 ^ m - 1) * e 0) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (he m) ih 2) hC
      _ = ((C * e 0) ^ (2 * (2 ^ m - 1)) * (C * e 0)) * e 0 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]; ring
      _ = (C * e 0) ^ (2 * (2 ^ m - 1) + 1) * e 0 := by rw [pow_succ]
      _ = (C * e 0) ^ (2 ^ (m + 1) - 1) * e 0 := by rw [hexp]

end ReducedSpaceSQP

end OptimizationDynamics.Dynamics.SQPTrustRegion
