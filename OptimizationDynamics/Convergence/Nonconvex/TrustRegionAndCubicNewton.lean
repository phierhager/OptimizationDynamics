/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau

/-!
# Trust-Region Methods and Cubic Regularization of Newton's Method

This module formalizes two classical second-order globalization frameworks for nonconvex
smooth optimization (`6.15`–`6.16`, `[conn2000]`, `[nesterov2006]`):

1. **Trust-region methods** (`6.15`, `[conn2000]`): quadratic trust-region model, Cauchy
   decrease (`trustRegion_cauchy_decrease`), negative-curvature eigenvalue decrease
   (`trustRegion_eigenvalue_decrease`), and global first-order gradient convergence
   `Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0)` (`trustRegion_gradient_convergence`).
2. **Cubic regularization of Newton's method** (`6.16`, `[nesterov2006]`): cubic model
   majorization (`cubicNewton_model_majorization`), first- and second-order global subproblem
   optimality conditions (`cubicNewton_subproblem_optimality`), sufficient decrease
   `(σ / 12) * ‖s‖ ^ 3 ≤ f x - f (x + s)` (`cubicNewton_sufficient_decrease`), next-iterate
   stationarity bounds (`cubicNewton_second_order_step_bound`), and the Nesterov–Polyak
   `O(N^{-2/3})` gradient / `O(N^{-1/3})` Hessian curvature complexity rate
   (`cubicNewton_second_order_complexity`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section TrustRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic trust-region model around `x` with gradient `g` and Hessian `B` at step `s`. -/
noncomputable def trModel (f : H → ℝ) (g : H) (B : H →L[ℝ] H) (x s : H) : ℝ :=
  f x + ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪B s, s⟫_ℝ

/-- **Cauchy decrease for trust-region subproblems** `[conn2000]`: for any `Δ > 0` and
`‖B‖ ≤ M` (`M > 0`), the Cauchy step along `-g` in `{s | ‖s‖ ≤ Δ}` satisfies
`(1 / 2) * ‖g‖ * min Δ (‖g‖ / M) ≤ f x - trModel f g B x s`. -/
@[main_result, cite conn2000 "Theorem 6.3.1, Cauchy decrease condition",
  convergence (problem := smoothOptimization) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Cauchy decrease bound")]
theorem trustRegion_cauchy_decrease {f : H → ℝ} {g : H} {B : H →L[ℝ] H} {x : H} {Δ M : ℝ}
    (hΔ : 0 < Δ) (hM : 0 < M) (hB : ‖B‖ ≤ M) :
    ∃ s : H, ‖s‖ ≤ Δ ∧
      (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / M) ≤ f x - trModel f g B x s := by
  by_cases hg0 : g = 0
  · refine ⟨0, by simp [hΔ.le], ?_⟩
    subst hg0
    simp [trModel]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let t : ℝ := min (Δ / ‖g‖) (1 / M)
    have ht_pos : 0 < t := lt_min (div_pos hΔ hg_pos) (one_div_pos.mpr hM)
    have ht_le_D : t ≤ Δ / ‖g‖ := min_le_left _ _
    have ht_le_M : t ≤ 1 / M := min_le_right _ _
    let s : H := -(t • g)
    refine ⟨s, ?_, ?_⟩
    · dsimp only [s]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_right ht_le_D hg_pos.le).trans_eq
        (div_mul_cancel₀ Δ hg_pos.ne')
    · dsimp only [trModel, s]
      have hBg : ⟪B g, g⟫_ℝ ≤ M * ‖g‖ ^ 2 := by
        calc ⟪B g, g⟫_ℝ ≤ ‖B g‖ * ‖g‖ := real_inner_le_norm _ _
          _ ≤ (‖B‖ * ‖g‖) * ‖g‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (M * ‖g‖) * ‖g‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
                (norm_nonneg _)
          _ = M * ‖g‖ ^ 2 := by ring
      have hquad : f x - (f x + ⟪g, -(t • g)⟫_ℝ + (1 / 2 : ℝ) * ⟪B (-(t • g)), -(t • g)⟫_ℝ) =
          t * ‖g‖ ^ 2 - (1 / 2 : ℝ) * t ^ 2 * ⟪B g, g⟫_ℝ := by
        rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have htM : t * M ≤ 1 := by
        calc t * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right ht_le_M hM.le
          _ = 1 := one_div_mul_cancel hM.ne'
      have hbound : (1 / 2 : ℝ) * t * ‖g‖ ^ 2 ≤
          t * ‖g‖ ^ 2 - (1 / 2 : ℝ) * t ^ 2 * ⟪B g, g⟫_ℝ := by
        have h1 : (1 / 2 : ℝ) * t ^ 2 * ⟪B g, g⟫_ℝ ≤ (1 / 2 : ℝ) * t ^ 2 * (M * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hBg (by positivity)
        have h2 : (1 / 2 : ℝ) * t ^ 2 * (M * ‖g‖ ^ 2) ≤ (1 / 2 : ℝ) * t * ‖g‖ ^ 2 := by
          calc (1 / 2 : ℝ) * t ^ 2 * (M * ‖g‖ ^ 2)
              = (1 / 2 : ℝ) * t * ‖g‖ ^ 2 * (t * M) := by ring
            _ ≤ (1 / 2 : ℝ) * t * ‖g‖ ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left htM (by positivity)
            _ = (1 / 2 : ℝ) * t * ‖g‖ ^ 2 := by ring
        linarith
      have hmin_eq : ‖g‖ * min Δ (‖g‖ / M) = t * ‖g‖ ^ 2 := by
        dsimp only [t]
        rw [mul_min_of_nonneg _ _ hg_pos.le, min_mul_of_nonneg _ _ (sq_nonneg ‖g‖)]
        congr 1 <;> field_simp [hg_pos.ne']
      rw [hquad, mul_assoc (1 / 2 : ℝ) ‖g‖ _, hmin_eq]
      linarith

/-- **Negative-curvature eigenvalue decrease for trust-region subproblems** `[conn2000]`:
if `v` is a unit direction (`‖v‖ = 1`) with curvature `⟪B v, v⟫_ℝ ≤ -κ`, then choosing the
signed boundary step `s = ±Δ • v` yields `‖s‖ ≤ Δ` and model reduction at least
`(1 / 2) * κ * Δ ^ 2`. -/
@[main_result, cite conn2000 "Theorem 6.6.1, eigenstep / negative curvature decrease",
  convergence (problem := smoothOptimization) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Negative curvature eigenstep decrease")]
theorem trustRegion_eigenvalue_decrease {f : H → ℝ} {g : H} {B : H →L[ℝ] H} {x v : H}
    {Δ κ : ℝ} (hΔ : 0 < Δ) (hv : ‖v‖ = 1) (hcurv : ⟪B v, v⟫_ℝ ≤ -κ) :
    ∃ s : H, ‖s‖ ≤ Δ ∧ (1 / 2 : ℝ) * κ * Δ ^ 2 ≤ f x - trModel f g B x s := by
  let c : ℝ := if ⟪g, v⟫_ℝ ≤ 0 then Δ else -Δ
  let s : H := c • v
  refine ⟨s, ?_, ?_⟩
  · dsimp only [s]
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    by_cases h : ⟪g, v⟫_ℝ ≤ 0 <;> simp [c, h, abs_of_pos hΔ]
  · have hgv : ⟪g, s⟫_ℝ ≤ 0 := by
      dsimp only [s]
      rw [real_inner_smul_right]
      by_cases h : ⟪g, v⟫_ℝ ≤ 0
      · simp only [c, h, ↓reduceIte]
        exact mul_nonpos_of_nonneg_of_nonpos hΔ.le h
      · simp only [c, h, ↓reduceIte]
        have hpos : 0 < ⟪g, v⟫_ℝ := lt_of_not_ge h
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ.le) hpos.le
    have hc_sq : c ^ 2 = Δ ^ 2 := by
      by_cases h : ⟪g, v⟫_ℝ ≤ 0 <;> simp [c, h]
    have hBs : ⟪B s, s⟫_ℝ ≤ -κ * Δ ^ 2 := by
      dsimp only [s]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have heq : c * (c * ⟪B v, v⟫_ℝ) = Δ ^ 2 * ⟪B v, v⟫_ℝ := by
        calc c * (c * ⟪B v, v⟫_ℝ) = c ^ 2 * ⟪B v, v⟫_ℝ := by ring
          _ = Δ ^ 2 * ⟪B v, v⟫_ℝ := by rw [hc_sq]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hcurv (sq_nonneg Δ)
      linarith
    dsimp only [trModel]
    linarith

private lemma descent_lemma_lipschitz {f : H → ℝ} {g : H → H} {L : ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x s : H) :
    |f (x + s) - f x - ⟪g x, s⟫_ℝ| ≤ (L / 2) * ‖s‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • s) - f x - t * ⟪g x, s⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • s) - g x, s⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hf_line : HasDerivAt (fun τ ↦ f (x + τ • s)) ⟪g (x + t • s), s⟫_ℝ t := by
      have hc := (hf (x + t • s)).comp_hasDerivAt t hline
      convert hc using 2 <;> simp [innerSL_apply_apply]
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪g x, s⟫_ℝ) ⟪g x, s⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, s⟫_ℝ
    refine ((hf_line.sub_const (f x)).sub hlin).congr_deriv ?_
    simp [φ', inner_sub_left]
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖s‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L * ‖s‖ ^ 2 * t
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖s‖ ^ 2)).congr_deriv (by dsimp [B']; ring)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := by
    intro t ht
    rw [Real.norm_eq_abs]
    dsimp [φ', B']
    calc |⟪g (x + t • s) - g x, s⟫_ℝ|
        ≤ ‖g (x + t • s) - g x‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖(x + t • s) - x‖) * ‖s‖ :=
          mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _)
      _ = L * ‖s‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := (0 : ℝ)) (b := 1) (f := φ) (f' := φ')
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    (by simp [φ, B]) hB_deriv hbound (right_mem_Icc.mpr zero_le_one)
  simpa [φ, B, Real.norm_eq_abs] using hmv

/-- **Global first-order convergence of trust-region methods** `[conn2000]`:
for an `L`-smooth objective bounded below on iterates, with bounded quadratic Hessians
`‖B k‖ ≤ M`, fraction-of-Cauchy decrease `c_c`, and standard acceptance thresholds
`0 < η₁ < η₂ < 1` and contraction bounds `0 < γ₁ ≤ γ₂ < 1`, the gradient norms converge
to zero: `Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0)`. -/
@[main_result, cite conn2000 "Theorem 6.4.6, global gradient convergence of trust-region methods",
  convergence (problem := smoothOptimization) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Global gradient convergence to zero")]
theorem trustRegion_gradient_convergence
    {f : H → ℝ} {g : H → H} {B : ℕ → H →L[ℝ] H} {x s : ℕ → H} {Δ : ℕ → ℝ}
    {L M c_c η₁ η₂ γ₁ γ₂ lb : ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL : 0 < L) (hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hM : 0 < M) (hB : ∀ k, ‖B k‖ ≤ M)
    (hc_pos : 0 < c_c) (_hc_le : c_c ≤ 1)
    (hη₁_pos : 0 < η₁) (_hη₁₂ : η₁ < η₂) (hη₂_lt : η₂ < 1)
    (hγ₁_pos : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂_lt : γ₂ < 1)
    (hΔ_pos : ∀ k, 0 < Δ k) (hs_ball : ∀ k, ‖s k‖ ≤ Δ k)
    (hcauchy : ∀ k, c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) ≤
      f (x k) - trModel f (g (x k)) (B k) (x k) (s k))
    (haccept : ∀ k,
      (η₁ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) ≤ f (x k) - f (x k + s k) →
        x (k + 1) = x k + s k ∧ γ₁ * Δ k ≤ Δ (k + 1)) ∧
      (η₂ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) ≤ f (x k) - f (x k + s k) →
        Δ k ≤ Δ (k + 1)) ∧
      (f (x k) - f (x k + s k) < η₁ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) →
        x (k + 1) = x k ∧ γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k))
    (hlb : ∀ k, lb ≤ f (x k)) :
    Tendsto (fun k ↦ ‖g (x k)‖) atTop (𝓝 0) := by
  let pred : ℕ → ℝ := fun k ↦ f (x k) - trModel f (g (x k)) (B k) (x k) (s k)
  let ared : ℕ → ℝ := fun k ↦ f (x k) - f (x k + s k)
  have hpred_nn : ∀ k, 0 ≤ pred k := fun k ↦ by
    have h1 := hcauchy k
    have hmin_nn : 0 ≤ min (Δ k) (‖g (x k)‖ / M) :=
      le_min (hΔ_pos k).le (div_nonneg (norm_nonneg _) hM.le)
    have hrhs : 0 ≤ c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) := by positivity
    exact hrhs.trans h1
  have hanti : Antitone (fun k ↦ f (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    by_cases hsucc : η₁ * pred k ≤ ared k
    · obtain ⟨hx1, _⟩ := (haccept k).1 hsucc
      have h0 : 0 ≤ f (x k) - f (x k + s k) := (mul_nonneg hη₁_pos.le (hpred_nn k)).trans hsucc
      rw [hx1]
      linarith
    · obtain ⟨hx1, _⟩ := (haccept k).2.2 (lt_of_not_ge hsucc)
      rw [hx1]
  have hf_cauchy : CauchySeq (fun k ↦ f (x k)) :=
    (tendsto_atTop_ciInf hanti ⟨lb, fun _ ⟨k, hk⟩ ↦ hk ▸ hlb k⟩).cauchySeq
  have hrem_bound : ∀ k, |f (x k + s k) - trModel f (g (x k)) (B k) (x k) (s k)| ≤
      ((L + M) / 2) * Δ k ^ 2 := by
    intro k
    have hL_rem := descent_lemma_lipschitz hf hg_lip (x k) (s k)
    have hB_rem : |(1 / 2 : ℝ) * ⟪B k (s k), s k⟫_ℝ| ≤ (M / 2) * ‖s k‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪B k (s k), s k⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖B k (s k)‖ * ‖s k‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((‖B k‖ * ‖s k‖) * ‖s k‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((M * ‖s k‖) * ‖s k‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
                (norm_nonneg _))
              (by norm_num)
        _ = (M / 2) * ‖s k‖ ^ 2 := by ring
    have heq : f (x k + s k) - trModel f (g (x k)) (B k) (x k) (s k) =
        (f (x k + s k) - f (x k) - ⟪g (x k), s k⟫_ℝ) - (1 / 2 : ℝ) * ⟪B k (s k), s k⟫_ℝ := by
      dsimp only [trModel]; ring
    rw [heq]
    have htri := abs_sub (f (x k + s k) - f (x k) - ⟪g (x k), s k⟫_ℝ)
      ((1 / 2 : ℝ) * ⟪B k (s k), s k⟫_ℝ)
    have hs_sq : ‖s k‖ ^ 2 ≤ Δ k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hs_ball k) 2
    calc |f (x k + s k) - f (x k) - ⟪g (x k), s k⟫_ℝ - (1 / 2 : ℝ) * ⟪B k (s k), s k⟫_ℝ|
        ≤ (L / 2) * ‖s k‖ ^ 2 + (M / 2) * ‖s k‖ ^ 2 := htri.trans (add_le_add hL_rem hB_rem)
      _ = ((L + M) / 2) * ‖s k‖ ^ 2 := by ring
      _ ≤ ((L + M) / 2) * Δ k ^ 2 := mul_le_mul_of_nonneg_left hs_sq (by positivity)
  have hliminf0 : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g (x k)‖ < ε := by
    intro ε hε N
    by_contra hno
    push Not at hno
    let δ₀ : ℝ := min (ε / M) ((1 - η₂) * c_c * ε / (L + M))
    have hδ₀_pos : 0 < δ₀ := by
      have h1m : 0 < 1 - η₂ := sub_pos.mpr hη₂_lt
      have hLM : 0 < L + M := add_pos hL hM
      exact lt_min (div_pos hε hM) (by positivity)
    let Δ_min : ℝ := min (Δ N) (γ₁ * δ₀)
    have hΔ_min_pos : 0 < Δ_min := lt_min (hΔ_pos N) (mul_pos hγ₁_pos hδ₀_pos)
    have hvery_succ : ∀ k ≥ N, Δ k ≤ δ₀ → η₂ * pred k ≤ ared k := by
      intro k hk hΔ_le
      have hg_ge : ε ≤ ‖g (x k)‖ := hno k hk
      have hΔ_le_M : Δ k ≤ ‖g (x k)‖ / M :=
        hΔ_le.trans ((min_le_left _ _).trans (div_le_div_of_nonneg_right hg_ge hM.le))
      have hmin_eq : min (Δ k) (‖g (x k)‖ / M) = Δ k := min_eq_left hΔ_le_M
      have hpred_ge : c_c * (1 / 2 : ℝ) * ε * Δ k ≤ pred k := by
        have h1 := hcauchy k
        rw [hmin_eq] at h1
        have h2 : c_c * ((1 / 2 : ℝ) * ε * Δ k) ≤ c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * Δ k) := by
          gcongr
          exact (hΔ_pos k).le
        linarith
      have hrem_k := (abs_le.mp (hrem_bound k)).2
      have heq_pa : pred k - ared k = f (x k + s k) - trModel f (g (x k)) (B k) (x k) (s k) := by
        dsimp only [pred, ared]; ring
      have hdiff_le : pred k - ared k ≤ (1 - η₂) * pred k := by
        have hΔ_le2 : Δ k ≤ (1 - η₂) * c_c * ε / (L + M) := hΔ_le.trans (min_le_right _ _)
        have h1 : ((L + M) / 2) * Δ k ^ 2 ≤ (1 - η₂) * (c_c * (1 / 2 : ℝ) * ε * Δ k) := by
          have hLM : 0 < L + M := add_pos hL hM
          have hΔk : 0 ≤ Δ k := (hΔ_pos k).le
          have hmul := mul_le_mul_of_nonneg_left hΔ_le2 (by positivity : 0 ≤ ((L + M) / 2) * Δ k)
          have hl : ((L + M) / 2) * Δ k * ((1 - η₂) * c_c * ε / (L + M)) =
              (1 - η₂) * (c_c * (1 / 2 : ℝ) * ε * Δ k) := by
            field_simp [hLM.ne']
          linarith [hl]
        have h2 : (1 - η₂) * (c_c * (1 / 2 : ℝ) * ε * Δ k) ≤ (1 - η₂) * pred k :=
          mul_le_mul_of_nonneg_left hpred_ge (sub_nonneg.mpr hη₂_lt.le)
        linarith
      linarith
    have hΔ_lower : ∀ k ≥ N, Δ_min ≤ Δ k := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction m with
      | zero => simp [Δ_min]
      | succ n ih =>
          rw [← add_assoc]
          have hk_ge : N ≤ N + n := Nat.le_add_right N n
          by_cases hsmall : Δ (N + n) ≤ δ₀
          · have hvs := hvery_succ (N + n) hk_ge hsmall
            exact ih.trans ((haccept (N + n)).2.1 hvs)
          · have hbig : δ₀ < Δ (N + n) := lt_of_not_ge hsmall
            have hγ_le : γ₁ * Δ (N + n) ≤ Δ (N + n + 1) := by
              by_cases hs : η₁ * pred (N + n) ≤ ared (N + n)
              · exact ((haccept (N + n)).1 hs).2
              · exact ((haccept (N + n)).2.2 (lt_of_not_ge hs)).2.1
            have hmin_le : Δ_min ≤ γ₁ * δ₀ := min_le_right _ _
            exact hmin_le.trans ((mul_le_mul_of_nonneg_left hbig.le hγ₁_pos.le).trans hγ_le)
    have hinf_succ : ∀ K ≥ N, ∃ k ≥ K, η₁ * pred k ≤ ared k := by
      intro K hK
      by_contra hnone
      push Not at hnone
      have hshrink : ∀ m : ℕ, Δ (K + m) ≤ γ₂ ^ m * Δ K := by
        intro m
        induction m with
        | zero => simp
        | succ p ihp =>
            rw [← add_assoc]
            have huns : ared (K + p) < η₁ * pred (K + p) :=
              hnone (K + p) (Nat.le_add_right K p)
            have hle := ((haccept (K + p)).2.2 huns).2.2
            calc Δ (K + p + 1) ≤ γ₂ * Δ (K + p) := hle
              _ ≤ γ₂ * (γ₂ ^ p * Δ K) :=
                  mul_le_mul_of_nonneg_left ihp (hγ₁_pos.le.trans hγ₁₂)
              _ = γ₂ ^ (p + 1) * Δ K := by rw [pow_succ']; ring
      have hpow0 : Tendsto (fun m : ℕ ↦ γ₂ ^ m * Δ K) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hγ₁_pos.le.trans hγ₁₂) hγ₂_lt).mul_const
          (Δ K)
      obtain ⟨m, hm⟩ := eventually_atTop.mp (hpow0.eventually (eventually_lt_nhds hΔ_min_pos))
      have h1 := hΔ_lower (K + m) (hK.trans (Nat.le_add_right K m))
      have h2 := hshrink m
      have h3 := hm m le_rfl
      linarith
    have hdrop : ∀ K ≥ N, ∃ k ≥ K,
        η₁ * c_c * (1 / 2 : ℝ) * ε * min Δ_min (ε / M) ≤ f (x k) - f (x (k + 1)) := by
      intro K hK
      obtain ⟨k, hkK, hsucc⟩ := hinf_succ K hK
      refine ⟨k, hkK, ?_⟩
      have hkN : N ≤ k := hK.trans hkK
      have hg_ge : ε ≤ ‖g (x k)‖ := hno k hkN
      have hΔ_ge : Δ_min ≤ Δ k := hΔ_lower k hkN
      have hmin_le : min Δ_min (ε / M) ≤ min (Δ k) (‖g (x k)‖ / M) :=
        min_le_min hΔ_ge (div_le_div_of_nonneg_right hg_ge hM.le)
      have hpred_k : c_c * (1 / 2 : ℝ) * ε * min Δ_min (ε / M) ≤ pred k := by
        have h1 := hcauchy k
        have h2 : c_c * ((1 / 2 : ℝ) * ε * min Δ_min (ε / M)) ≤
            c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) := by
          gcongr
        linarith
      have hared_k : η₁ * c_c * (1 / 2 : ℝ) * ε * min Δ_min (ε / M) ≤ ared k := by
        have hmul := mul_le_mul_of_nonneg_left hpred_k hη₁_pos.le
        linarith
      obtain ⟨hx1, _⟩ := (haccept k).1 hsucc
      rw [hx1]
      exact hared_k
    have hstep_pos : 0 < η₁ * c_c * (1 / 2 : ℝ) * ε * min Δ_min (ε / M) := by
      have hm_pos : 0 < min Δ_min (ε / M) := lt_min hΔ_min_pos (div_pos hε hM)
      positivity
    rw [Metric.cauchySeq_iff] at hf_cauchy
    obtain ⟨K₀, hK₀⟩ := hf_cauchy _ hstep_pos
    obtain ⟨k, hk, hdrop_k⟩ := hdrop (max K₀ N) (le_max_right K₀ N)
    have hdiff := hK₀ k ((le_max_left K₀ N).trans hk) (k + 1)
      (((le_max_left K₀ N).trans hk).trans (Nat.le_succ k))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hanti (Nat.le_succ k)))] at hdiff
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hno
  push Not at hno
  have hfreq : ∀ N : ℕ, ∃ m ≥ N, ε ≤ ‖g (x m)‖ := by
    intro N
    obtain ⟨m, hm, hdist⟩ := hno N
    refine ⟨m, hm, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hdist
  let ε₂ : ℝ := ε / 2
  have hε₂_pos : 0 < ε₂ := half_pos hε
  let gap : ℝ := η₁ * c_c * (1 / 2 : ℝ) * ε₂ * min (ε₂ / L) (ε₂ / M)
  have hgap_pos : 0 < gap := by
    have hm_pos : 0 < min (ε₂ / L) (ε₂ / M) := lt_min (div_pos hε₂_pos hL) (div_pos hε₂_pos hM)
    positivity
  rw [Metric.cauchySeq_iff] at hf_cauchy
  obtain ⟨K₀, hK₀⟩ := hf_cauchy gap hgap_pos
  obtain ⟨m, hmK, hgm⟩ := hfreq K₀
  obtain ⟨l₀, hl₀_gt, hl₀_lt⟩ := hliminf0 ε₂ hε₂_pos (m + 1)
  classical
  have hex_d : ∃ d : ℕ, 0 < d ∧ ‖g (x (m + d))‖ < ε₂ :=
    ⟨l₀ - m, Nat.sub_pos_of_lt hl₀_gt, by rwa [Nat.add_sub_cancel' (Nat.le_of_lt hl₀_gt)]⟩
  let d₀ : ℕ := Nat.find hex_d
  have hd₀_spec := Nat.find_spec hex_d
  have hd₀_pos : 0 < d₀ := hd₀_spec.1
  have hd₀_lt : ‖g (x (m + d₀))‖ < ε₂ := hd₀_spec.2
  have hmid_ge : ∀ j < d₀, ε₂ ≤ ‖g (x (m + j))‖ := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      dsimp only [ε₂]
      simp only [add_zero] at *
      linarith
    · by_contra hlt
      exact Nat.find_min hex_d hj ⟨Nat.pos_of_ne_zero hj0, not_le.mp hlt⟩
  have hdist_sum_ge : ε₂ / L ≤ ∑ j ∈ Finset.range d₀, ‖x (m + (j + 1)) - x (m + j)‖ := by
    have hnorm_diff : ε₂ ≤ ‖g (x (m + d₀)) - g (x m)‖ := by
      have htri := norm_sub_norm_le (g (x m)) (g (x (m + d₀)))
      have : ‖g (x m)‖ - ‖g (x (m + d₀))‖ ≤ ‖g (x (m + d₀)) - g (x m)‖ := by
        rw [norm_sub_rev]; exact htri
      dsimp only [ε₂] at hd₀_lt ⊢
      linarith
    have hlip_diff : ‖g (x (m + d₀)) - g (x m)‖ ≤ L * ‖x (m + d₀) - x m‖ :=
      hg_lip _ _
    have hteles_norm : ∀ p : ℕ, ‖x (m + p) - x m‖ ≤
        ∑ j ∈ Finset.range p, ‖x (m + (j + 1)) - x (m + j)‖ := by
      intro p
      induction p with
      | zero => simp
      | succ q ihq =>
          rw [Finset.sum_range_succ]
          have htri : ‖x (m + (q + 1)) - x m‖ ≤
              ‖x (m + (q + 1)) - x (m + q)‖ + ‖x (m + q) - x m‖ := by
            have := norm_add_le (x (m + (q + 1)) - x (m + q)) (x (m + q) - x m)
            simpa [sub_add_sub_cancel] using this
          linarith
    have h1 := hnorm_diff.trans (hlip_diff.trans (mul_le_mul_of_nonneg_left (hteles_norm d₀) hL.le))
    rw [div_le_iff₀ hL]
    linarith
  have hdrop_path : gap ≤ f (x m) - f (x (m + d₀)) := by
    by_cases hbig_Δ : ∃ j ∈ Finset.range d₀,
        η₁ * pred (m + j) ≤ ared (m + j) ∧ ε₂ / M ≤ Δ (m + j)
    · obtain ⟨j, hj, hsucc, hΔ_big⟩ := hbig_Δ
      have hj_lt := Finset.mem_range.mp hj
      have hg_j : ε₂ ≤ ‖g (x (m + j))‖ := hmid_ge j hj_lt
      have hmin_ge : ε₂ / M ≤ min (Δ (m + j)) (‖g (x (m + j))‖ / M) :=
        le_min hΔ_big (div_le_div_of_nonneg_right hg_j hM.le)
      have hpred_j : c_c * (1 / 2 : ℝ) * ε₂ * (ε₂ / M) ≤ pred (m + j) := by
        have h1 := hcauchy (m + j)
        have h2 : c_c * ((1 / 2 : ℝ) * ε₂ * (ε₂ / M)) ≤
            c_c * ((1 / 2 : ℝ) * ‖g (x (m + j))‖ * min (Δ (m + j)) (‖g (x (m + j))‖ / M)) := by
          gcongr
        linarith
      have hdrop_j : gap ≤ f (x (m + j)) - f (x (m + (j + 1))) := by
        obtain ⟨hx1, _⟩ := (haccept (m + j)).1 hsucc
        have hgap_le : gap ≤ η₁ * (c_c * (1 / 2 : ℝ) * ε₂ * (ε₂ / M)) := by
          dsimp only [gap]
          have hml : min (ε₂ / L) (ε₂ / M) ≤ ε₂ / M := min_le_right _ _
          have := mul_le_mul_of_nonneg_left hml (by positivity : 0 ≤ η₁ * c_c * (1 / 2 : ℝ) * ε₂)
          linarith
        have hared_j : η₁ * (c_c * (1 / 2 : ℝ) * ε₂ * (ε₂ / M)) ≤ ared (m + j) := by
          have := mul_le_mul_of_nonneg_left hpred_j hη₁_pos.le
          linarith
        rw [show m + (j + 1) = m + j + 1 by omega, hx1]
        exact hgap_le.trans hared_j
      have hfm : f (x (m + j)) ≤ f (x m) := hanti (Nat.le_add_right m j)
      have hfl : f (x (m + d₀)) ≤ f (x (m + (j + 1))) :=
        hanti (Nat.add_le_add_left hj_lt m)
      linarith
    · push Not at hbig_Δ
      have hstep_j : ∀ j ∈ Finset.range d₀,
          η₁ * c_c * (1 / 2 : ℝ) * ε₂ * ‖x (m + (j + 1)) - x (m + j)‖ ≤
            f (x (m + j)) - f (x (m + (j + 1))) := by
        intro j hj
        by_cases hsucc : η₁ * pred (m + j) ≤ ared (m + j)
        · have hΔ_lt : Δ (m + j) < ε₂ / M := hbig_Δ j hj hsucc
          have hj_lt := Finset.mem_range.mp hj
          have hg_j : ε₂ ≤ ‖g (x (m + j))‖ := hmid_ge j hj_lt
          have hmin_ge : Δ (m + j) ≤ min (Δ (m + j)) (‖g (x (m + j))‖ / M) :=
            le_min le_rfl (hΔ_lt.le.trans (div_le_div_of_nonneg_right hg_j hM.le))
          have hpred_j : c_c * (1 / 2 : ℝ) * ε₂ * Δ (m + j) ≤ pred (m + j) := by
            have h1 := hcauchy (m + j)
            have h2 : c_c * ((1 / 2 : ℝ) * ε₂ * Δ (m + j)) ≤
                c_c * ((1 / 2 : ℝ) * ‖g (x (m + j))‖ * min (Δ (m + j)) (‖g (x (m + j))‖ / M)) := by
              gcongr
              exact (hΔ_pos _).le
            linarith
          obtain ⟨hx1, _⟩ := (haccept (m + j)).1 hsucc
          have hstep_norm : ‖x (m + (j + 1)) - x (m + j)‖ ≤ Δ (m + j) := by
            rw [show m + (j + 1) = m + j + 1 by omega, hx1, add_sub_cancel_left]
            exact hs_ball (m + j)
          have h1 : η₁ * c_c * (1 / 2 : ℝ) * ε₂ * ‖x (m + (j + 1)) - x (m + j)‖ ≤
              η₁ * c_c * (1 / 2 : ℝ) * ε₂ * Δ (m + j) :=
            mul_le_mul_of_nonneg_left hstep_norm (by positivity)
          have h2 : η₁ * c_c * (1 / 2 : ℝ) * ε₂ * Δ (m + j) ≤ ared (m + j) := by
            have := mul_le_mul_of_nonneg_left hpred_j hη₁_pos.le
            linarith
          dsimp only [ared] at h2
          rw [show m + (j + 1) = m + j + 1 by omega] at h1 ⊢
          rw [hx1] at h1 ⊢
          exact h1.trans h2
        · obtain ⟨hx1, _⟩ := (haccept (m + j)).2.2 (lt_of_not_ge hsucc)
          rw [show m + (j + 1) = m + j + 1 by omega, hx1, sub_self, norm_zero, mul_zero,
            sub_self]
      have hteles_f : ∀ p : ℕ, ∑ j ∈ Finset.range p, (f (x (m + j)) - f (x (m + (j + 1)))) =
          f (x m) - f (x (m + p)) := by
        intro p
        induction p with
        | zero => simp
        | succ q ihq => rw [Finset.sum_range_succ, ihq]; ring
      have hsum_f := Finset.sum_le_sum hstep_j
      rw [← Finset.mul_sum, hteles_f d₀] at hsum_f
      have hgap_le : gap ≤ η₁ * c_c * (1 / 2 : ℝ) * ε₂ * (ε₂ / L) := by
        dsimp only [gap]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have hdist_mul : η₁ * c_c * (1 / 2 : ℝ) * ε₂ * (ε₂ / L) ≤
          η₁ * c_c * (1 / 2 : ℝ) * ε₂ *
            ∑ j ∈ Finset.range d₀, ‖x (m + (j + 1)) - x (m + j)‖ :=
        mul_le_mul_of_nonneg_left hdist_sum_ge (by positivity)
      exact hgap_le.trans (hdist_mul.trans hsum_f)
  have hdiff := hK₀ m hmK (m + d₀) (hmK.trans (Nat.le_add_right m d₀))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hanti (Nat.le_add_right m d₀)))] at hdiff
  linarith

end TrustRegion

section CubicRegularization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cubic-regularized Newton model around `x` with gradient `g`, Hessian `B`, and
regularization parameter `σ`. -/
noncomputable def cubicModel (f : H → ℝ) (g : H) (B : H →L[ℝ] H) (σ : ℝ) (x s : H) : ℝ :=
  f x + ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪B s, s⟫_ℝ + (σ / 6 : ℝ) * ‖s‖ ^ 3

/-- **Cubic model majorization** `[nesterov2006]`: if `f` is `C²` with `L₂`-Lipschitz
Hessian `B`, then `|f (x + s) - (f x + ⟪g x, s⟫ + (1/2) ⟪B x s, s⟫)| ≤ (L₂ / 6) * ‖s‖ ^ 3`,
and hence `f (x + s) ≤ cubicModel f (g x) (B x) σ x s` for every `σ ≥ L₂`. -/
@[main_result, cite nesterov2006 "Lemma 1, cubic majorization with Lipschitz Hessian",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Cubic Lipschitz-Hessian majorization")]
theorem cubicNewton_model_majorization {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {L₂ σ : ℝ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hB : ∀ x y, ‖B x - B y‖ ≤ L₂ * ‖x - y‖)
    (hσ : L₂ ≤ σ) (x s : H) :
    |f (x + s) - (f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ⟪B x s, s⟫_ℝ)| ≤ (L₂ / 6 : ℝ) * ‖s‖ ^ 3 ∧
      f (x + s) ≤ cubicModel f (g x) (B x) σ x s := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • s) - f x - t * ⟪g x, s⟫_ℝ - (t ^ 2 / 2) * ⟪B x s, s⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • s) - g x - t • B x s, s⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hf_line : HasDerivAt (fun τ ↦ f (x + τ • s)) ⟪g (x + t • s), s⟫_ℝ t := by
      have hc := (hf (x + t • s)).comp_hasDerivAt t hline
      convert hc using 2 <;> simp [innerSL_apply_apply]
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪g x, s⟫_ℝ) ⟪g x, s⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, s⟫_ℝ
    have hsq : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * ⟪B x s, s⟫_ℝ) (t * ⟪B x s, s⟫_ℝ) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪B x s, s⟫_ℝ
      exact h1.congr_deriv (by ring)
    refine (((hf_line.sub_const (f x)).sub hlin).sub hsq).congr_deriv ?_
    dsimp only [φ']
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
  let U : ℝ → ℝ := fun t ↦ (L₂ / 6 : ℝ) * ‖s‖ ^ 3 * t ^ 3
  let U' : ℝ → ℝ := fun t ↦ (L₂ / 2 : ℝ) * ‖s‖ ^ 3 * t ^ 2
  have hU_deriv : ∀ t : ℝ, HasDerivAt U (U' t) t := fun t ↦
    ((hasDerivAt_pow 3 t).const_mul ((L₂ / 6 : ℝ) * ‖s‖ ^ 3)).congr_deriv (by dsimp [U']; ring)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ U' t := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hjac := jacobian_lipschitz_taylor_bound hg hB x (x + t • s)
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht.1] at hjac
    dsimp only [φ', U']
    calc |⟪g (x + t • s) - g x - t • B x s, s⟫_ℝ|
        ≤ ‖g (x + t • s) - g x - t • B x s‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ ≤ (L₂ / 2 * (t * ‖s‖) ^ 2) * ‖s‖ :=
          mul_le_mul_of_nonneg_right hjac (norm_nonneg _)
      _ = L₂ / 2 * ‖s‖ ^ 3 * t ^ 2 := by ring
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := (0 : ℝ)) (b := 1) (f := φ) (f' := φ')
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
    (by simp [φ, U]) hU_deriv hbound (right_mem_Icc.mpr zero_le_one)
  have hrem : |f (x + s) - (f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ⟪B x s, s⟫_ℝ)| ≤
      (L₂ / 6 : ℝ) * ‖s‖ ^ 3 := by
    have heq : f (x + s) - (f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ⟪B x s, s⟫_ℝ) = φ 1 := by
      dsimp only [φ]; rw [one_smul]; ring
    rw [heq]
    simpa [U, Real.norm_eq_abs] using hmv
  refine ⟨hrem, ?_⟩
  have hup := (abs_le.mp hrem).2
  have hσ_term : (L₂ / 6 : ℝ) * ‖s‖ ^ 3 ≤ (σ / 6 : ℝ) * ‖s‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hσ (by norm_num))
      (pow_nonneg (norm_nonneg _) 3)
  dsimp only [cubicModel]
  linarith

private lemma hasFDerivAt_norm_cube (s : H) :
    HasFDerivAt (fun y : H ↦ ‖y‖ ^ 3) (innerSL ℝ ((3 * ‖s‖) • s)) s := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [norm_zero, mul_zero, zero_smul, map_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [sub_zero, norm_zero, zero_pow three_ne_zero, zero_apply]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hball : ∀ᶠ z : H in 𝓝 0, ‖z‖ < min 1 c := by
      filter_upwards [Metric.ball_mem_nhds (0 : H) (lt_min one_pos hc)] with z hz
      simpa [dist_zero_right] using Metric.mem_ball.mp hz
    filter_upwards [hball] with z hz
    have hz1 : ‖z‖ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
    have hzc : ‖z‖ ≤ c := (hz.trans_le (min_le_right _ _)).le
    simp only [zero_add, Real.norm_eq_abs, abs_pow, abs_norm]
    calc ‖z‖ ^ 3 = ‖z‖ * ‖z‖ * ‖z‖ := by ring
      _ ≤ 1 * c * ‖z‖ := mul_le_mul_of_nonneg_right (mul_le_mul hz1 hzc (norm_nonneg _) zero_le_one)
          (norm_nonneg _)
      _ = c * ‖z‖ := by ring
  · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hs2_ne : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
    have heq : (fun y : H ↦ ‖y‖ ^ 3) = fun y : H ↦ (‖y‖ ^ 2) ^ ((3 : ℝ) / 2) := by
      ext y
      calc ‖y‖ ^ 3 = ‖y‖ ^ ((3 : ℝ)) := (Real.rpow_natCast ‖y‖ 3).symm
        _ = ‖y‖ ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := by norm_num
        _ = (‖y‖ ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_mul (norm_nonneg y) 2 (3 / 2)
        _ = (‖y‖ ^ 2) ^ ((3 : ℝ) / 2) := by
            congr 1; exact Real.rpow_natCast ‖y‖ 2
    rw [heq]
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ ((3 : ℝ) / 2))
        (((3 : ℝ) / 2) * (‖s‖ ^ 2) ^ (((3 : ℝ) / 2) - 1)) (‖s‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hs2_ne)
    have hns := (hasStrictFDerivAt_norm_sq s).hasFDerivAt
    have hcomp := hrpow.comp_hasFDerivAt s hns
    have hsqrt : (‖s‖ ^ 2) ^ (((3 : ℝ) / 2) - 1) = ‖s‖ := by
      have hhalf : ((3 : ℝ) / 2) - 1 = 1 / 2 := by norm_num
      rw [hhalf, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs_pos.le]
    have hclm : innerSL ℝ ((3 * ‖s‖) • s) =
        (((3 : ℝ) / 2) * (‖s‖ ^ 2) ^ (((3 : ℝ) / 2) - 1)) • (2 • innerSL ℝ s) := by
      ext w
      rw [hsqrt]
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
        real_inner_smul_left]
      ring
    rw [hclm]
    exact hcomp

/-- **Global subproblem optimality conditions for cubic regularization** `[nesterov2006]`:
for any symmetric operator `B : H →L[ℝ] H` and `0 < σ`, a global minimizer `s` of
`cubicModel f g B σ x` over `H` satisfies both first-order stationarity
`g + B s + (σ / 2 * ‖s‖) • s = 0` and the second-order curvature condition
`0 ≤ ⟪B d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2` for every direction `d : H`. -/
@[main_result, cite nesterov2006 "Proposition 1, global optimality of cubic subproblem",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Global cubic subproblem optimality")]
theorem cubicNewton_subproblem_optimality {f : H → ℝ} {g : H} {B : H →L[ℝ] H} {σ : ℝ} {x s : H}
    (hB_sym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (_hσ : 0 < σ)
    (hmin : ∀ y : H, cubicModel f g B σ x s ≤ cubicModel f g B σ x y) :
    g + B s + ((σ / 2) * ‖s‖) • s = 0 ∧
      ∀ d : H, 0 ≤ ⟪B d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2 := by
  have hm_deriv : HasFDerivAt (cubicModel f g B σ x)
      (innerSL ℝ (g + B s + ((σ / 2) * ‖s‖) • s)) s := by
    have h1 : HasFDerivAt (fun y : H ↦ f x + ⟪g, y⟫_ℝ) (innerSL ℝ g) s := by
      have hconst := hasFDerivAt_const (𝕜 := ℝ) (f x) s
      have hlin := (innerSL ℝ g).hasFDerivAt (x := s)
      have hadd := hconst.add hlin
      have hclm : innerSL ℝ g = (0 : H →L[ℝ] ℝ) + innerSL ℝ g := by rw [zero_add]
      rw [hclm]
      exact hadd
    have hquad : HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * ⟪B y, y⟫_ℝ) (innerSL ℝ (B s)) s := by
      have hbil : HasFDerivAt (fun y : H ↦ y) (ContinuousLinearMap.id ℝ H) s := hasFDerivAt_id s
      have hB_line : HasFDerivAt (fun y : H ↦ B y) B s := B.hasFDerivAt
      have hin := hB_line.inner ℝ hbil
      have hmul := hin.const_mul (1 / 2 : ℝ)
      have hclm : innerSL ℝ (B s) =
          (1 / 2 : ℝ) •
            ((fderivInnerCLM ℝ (B s, s)).comp (B.prod (ContinuousLinearMap.id ℝ H))) := by
        ext w
        simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          fderivInnerCLM_apply, innerSL_apply_apply]
        rw [hB_sym s w, real_inner_comm (B w) s]
        ring
      rw [hclm]
      exact hmul
    have hcube : HasFDerivAt (fun y : H ↦ (σ / 6 : ℝ) * ‖y‖ ^ 3)
        (innerSL ℝ (((σ / 2) * ‖s‖) • s)) s := by
      have hc := (hasFDerivAt_norm_cube s).const_mul (σ / 6 : ℝ)
      have hclm : innerSL ℝ (((σ / 2) * ‖s‖) • s) = (σ / 6 : ℝ) • innerSL ℝ ((3 * ‖s‖) • s) := by
        ext w
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
        ring
      rw [hclm]
      exact hc
    have htot := (h1.add hquad).add hcube
    have hclm_tot : innerSL ℝ (g + B s + ((σ / 2) * ‖s‖) • s) =
        innerSL ℝ g + innerSL ℝ (B s) + innerSL ℝ (((σ / 2) * ‖s‖) • s) := by
      ext w
      simp [innerSL_apply_apply]
    rw [hclm_tot]
    exact htot
  have hstat : g + B s + ((σ / 2) * ‖s‖) • s = 0 := by
    have hzero : ∀ d : H, ⟪g + B s + ((σ / 2) * ‖s‖) • s, d⟫_ℝ = 0 := by
      intro d
      have hnn : ∀ d' : H, 0 ≤ ⟪g + B s + ((σ / 2) * ‖s‖) • s, d'⟫_ℝ := by
        intro d'
        have hline : HasDerivAt (fun t : ℝ ↦ cubicModel f g B σ x (s + t • d'))
            ⟪g + B s + ((σ / 2) * ‖s‖) • s, d'⟫_ℝ (0 : ℝ) := by
          have hl : HasDerivAt (fun t : ℝ ↦ s + t • d') d' (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d').const_add s
          have hc := (by simpa using hm_deriv :
            HasFDerivAt (cubicModel f g B σ x)
              (innerSL ℝ (g + B s + ((σ / 2) * ‖s‖) • s)) (s + (0 : ℝ) • d')).comp_hasDerivAt
            (0 : ℝ) hl
          convert hc using 2 <;> simp [innerSL_apply_apply, inner_add_left, real_inner_smul_left]
        have hs_slope := hline.hasDerivWithinAt (s := Ioi (0 : ℝ))
        rw [hasDerivWithinAt_iff_tendsto_slope] at hs_slope
        have hlim : Tendsto
            (fun t : ℝ ↦ (cubicModel f g B σ x (s + t • d') - cubicModel f g B σ x s) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 ⟪g + B s + ((σ / 2) * ‖s‖) • s, d'⟫_ℝ) := by
          refine (hs_slope.mono_left (nhdsWithin_mono 0 fun t ht ↦ ⟨ht, ne_of_gt ht⟩)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope, vsub_eq_sub, sub_zero, div_eq_inv_mul]
        have hratio_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            0 ≤ (cubicModel f g B σ x (s + t • d') - cubicModel f g B σ x s) / t := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact div_nonneg (sub_nonneg.mpr (hmin (s + t • d'))) ht.le
        exact ge_of_tendsto hlim hratio_nn
      have h1 := hnn d
      have h2 := hnn (-d)
      rw [inner_neg_right] at h2
      linarith
    have hself := hzero (g + B s + ((σ / 2) * ‖s‖) • s)
    exact inner_self_eq_zero.mp hself
  have hg_eq : g = -B s - ((σ / 2) * ‖s‖) • s := by
    calc g = (g + B s + ((σ / 2) * ‖s‖) • s) - B s - ((σ / 2) * ‖s‖) • s := by abel
      _ = -B s - ((σ / 2) * ‖s‖) • s := by rw [hstat]; abel
  have hcurv_sphere : ∀ v : H, ‖s + v‖ = ‖s‖ → 0 ≤ ⟪B v, v⟫_ℝ + (σ / 2) * ‖s‖ * ‖v‖ ^ 2 := by
    intro v hv
    have hle := hmin (s + v)
    dsimp only [cubicModel] at hle
    rw [hv] at hle
    simp only [map_add, inner_add_left, inner_add_right] at hle
    have hB_sv : ⟪B s, v⟫_ℝ = ⟪B v, s⟫_ℝ := by rw [hB_sym s v, real_inner_comm]
    have hgv : ⟪g, v⟫_ℝ = -⟪B s, v⟫_ℝ - (σ / 2) * ‖s‖ * ⟪s, v⟫_ℝ := by
      rw [hg_eq, inner_sub_left, inner_neg_left, real_inner_smul_left]
    have hnorm_sv : ‖s + v‖ ^ 2 = ‖s‖ ^ 2 := by rw [hv]
    rw [norm_add_sq_real] at hnorm_sv
    have hsv : ⟪s, v⟫_ℝ = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by linarith
    rw [hsv] at hgv
    have hprod : (σ / 2) * ‖s‖ * (-(1 / 2 : ℝ) * ‖v‖ ^ 2) =
        -(1 / 2 : ℝ) * ((σ / 2) * ‖s‖ * ‖v‖ ^ 2) := by ring
    linarith
  have hcurv_nonorth : ∀ d : H, ⟪s, d⟫_ℝ ≠ 0 → 0 ≤ ⟪B d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2 := by
    intro d hsd
    have hd0 : d ≠ 0 := by
      intro h0; subst h0; simp at hsd
    have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    let t : ℝ := -2 * ⟪s, d⟫_ℝ / ‖d‖ ^ 2
    have ht_ne : t ≠ 0 := by
      dsimp only [t]
      exact div_ne_zero (mul_ne_zero (by norm_num) hsd) hd_sq.ne'
    have hnorm_eq : ‖s + t • d‖ = ‖s‖ := by
      have hsq : ‖s + t • d‖ ^ 2 = ‖s‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have heq : 2 * (t * ⟪s, d⟫_ℝ) + t ^ 2 * ‖d‖ ^ 2 = 0 := by
          dsimp only [t]
          field_simp [hd_sq.ne']
          ring
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (s + t • d)), ← Real.sqrt_sq (norm_nonneg s), hsq]
    have hsp := hcurv_sphere (t • d) hnorm_eq
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hsp
    have hfac : t ^ 2 * (⟪B d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2) =
        t * (t * ⟪B d, d⟫_ℝ) + (σ / 2) * ‖s‖ * (t ^ 2 * ‖d‖ ^ 2) := by ring
    have hpos_t2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
    exact nonneg_of_mul_nonneg_right (by linarith) hpos_t2
  refine ⟨hstat, fun d ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0
    simp only [norm_zero, mul_zero, zero_smul, add_zero] at hstat ⊢
    by_cases hBd : ⟪B d, d⟫_ℝ ≥ 0
    · simpa using hBd
    · exfalso
      have hneg : ⟪B d, d⟫_ℝ < 0 := not_le.mp hBd
      have hg0 : g = 0 := by simpa using hstat
      have hm_t : ∀ t : ℝ, 0 < t → 0 ≤ (1 / 2 : ℝ) * t ^ 2 * ⟪B d, d⟫_ℝ +
          (σ / 6 : ℝ) * t ^ 3 * ‖d‖ ^ 3 := by
        intro t ht
        have hle := hmin (t • d)
        dsimp only [cubicModel] at hle
        simp only [hg0, inner_zero_left, map_zero, norm_zero, mul_zero, add_zero,
          zero_pow three_ne_zero] at hle
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht.le, mul_pow] at hle
        linarith
      have hdiv : ∀ t : ℝ, 0 < t → 0 ≤ (1 / 2 : ℝ) * ⟪B d, d⟫_ℝ + (σ / 6 : ℝ) * t * ‖d‖ ^ 3 := by
        intro t ht
        have h1 := hm_t t ht
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
        have hfac : t ^ 2 * ((1 / 2 : ℝ) * ⟪B d, d⟫_ℝ + (σ / 6 : ℝ) * t * ‖d‖ ^ 3) =
            (1 / 2 : ℝ) * t ^ 2 * ⟪B d, d⟫_ℝ + (σ / 6 : ℝ) * t ^ 3 * ‖d‖ ^ 3 := by ring
        exact nonneg_of_mul_nonneg_right (by linarith) ht2
      have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ⟪B d, d⟫_ℝ +
          (σ / 6 : ℝ) * (1 / ((n : ℝ) + 1)) * ‖d‖ ^ 3) atTop (𝓝 ((1 / 2 : ℝ) * ⟪B d, d⟫_ℝ)) := by
        have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (σ / 6 : ℝ)).mul_const (‖d‖ ^ 3)
        simpa only [mul_zero, zero_mul, add_zero] using h0.const_add ((1 / 2 : ℝ) * ⟪B d, d⟫_ℝ)
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪B d, d⟫_ℝ :=
        ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hdiv (1 / ((n : ℝ) + 1)) (by positivity))
      linarith
  · by_cases hsd : ⟪s, d⟫_ℝ = 0
    · have hs_sq : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs0)
      let dn : ℕ → H := fun n ↦ d + (1 / ((n : ℝ) + 1)) • s
      have hdn_nn : ∀ n : ℕ, 0 ≤ ⟪B (dn n), dn n⟫_ℝ + (σ / 2) * ‖s‖ * ‖dn n‖ ^ 2 := by
        intro n
        refine hcurv_nonorth (dn n) ?_
        dsimp only [dn]
        rw [inner_add_right, hsd, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_ne_zero (by positivity) hs_sq.ne'
      have hdn_tend : Tendsto dn atTop (𝓝 d) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • s) atTop (𝓝 0) := by
          simpa only [zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const s
        simpa only [add_zero] using tendsto_const_nhds.add h0
      have hlim : Tendsto (fun n : ℕ ↦ ⟪B (dn n), dn n⟫_ℝ + (σ / 2) * ‖s‖ * ‖dn n‖ ^ 2)
          atTop (𝓝 (⟪B d, d⟫_ℝ + (σ / 2) * ‖s‖ * ‖d‖ ^ 2)) := by
        have hB_t : Tendsto (fun n ↦ B (dn n)) atTop (𝓝 (B d)) :=
          B.continuous.continuousAt.tendsto.comp hdn_tend
        have h1 : Tendsto (fun n ↦ ⟪B (dn n), dn n⟫_ℝ) atTop (𝓝 ⟪B d, d⟫_ℝ) :=
          hB_t.inner hdn_tend
        have h2 : Tendsto (fun n ↦ (σ / 2) * ‖s‖ * ‖dn n‖ ^ 2) atTop
            (𝓝 ((σ / 2) * ‖s‖ * ‖d‖ ^ 2)) :=
          ((hdn_tend.norm).pow 2).const_mul ((σ / 2) * ‖s‖)
        exact h1.add h2
      exact ge_of_tendsto hlim (Eventually.of_forall hdn_nn)
    · exact hcurv_nonorth d hsd

/-- **Sufficient decrease for cubic-regularized Newton** `[nesterov2006]`:
for `L₂ ≤ σ` (`0 < σ`), any global minimizer `s` of `cubicModel f (g x) (B x) σ x` yields
`(σ / 12) * ‖s‖ ^ 3 ≤ f x - f (x + s)`. -/
@[main_result, cite nesterov2006 "Lemma 4, sufficient decrease (σ/12)‖s‖³",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Cubic sufficient decrease (sigma/12)||s||^3")]
theorem cubicNewton_sufficient_decrease {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {L₂ σ : ℝ}
    {x s : H} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z) (hB : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hB_sym : ∀ z u v, ⟪B z u, v⟫_ℝ = ⟪u, B z v⟫_ℝ)
    (hσ_pos : 0 < σ) (hσ : L₂ ≤ σ)
    (hmin : ∀ y : H, cubicModel f (g x) (B x) σ x s ≤ cubicModel f (g x) (B x) σ x y) :
    (σ / 12 : ℝ) * ‖s‖ ^ 3 ≤ f x - f (x + s) := by
  obtain ⟨hstat, hcurv⟩ := cubicNewton_subproblem_optimality (hB_sym x) hσ_pos hmin
  have hgs : ⟪g x, s⟫_ℝ = -⟪B x s, s⟫_ℝ - (σ / 2) * ‖s‖ ^ 3 := by
    have h1 := congrArg (fun v ↦ ⟪v, s⟫_ℝ) hstat
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1
    linarith [show ‖s‖ * ‖s‖ ^ 2 = ‖s‖ ^ 3 by ring]
  have hcurv_s : 0 ≤ ⟪B x s, s⟫_ℝ + (σ / 2) * ‖s‖ ^ 3 := by
    have h1 := hcurv s
    linarith [show ‖s‖ * ‖s‖ ^ 2 = ‖s‖ ^ 3 by ring]
  have hm_drop : cubicModel f (g x) (B x) σ x s ≤ f x - (σ / 12 : ℝ) * ‖s‖ ^ 3 := by
    dsimp only [cubicModel]
    linarith
  have hmaj := (cubicNewton_model_majorization hf hg hB hσ x s).2
  linarith

/-- **Next-iterate second-order stationarity step bounds** `[nesterov2006]`:
after a cubic-regularized Newton step `s` at `x`, `x + s` satisfies
`‖g (x + s)‖ ≤ ((L₂ + σ) / 2) * ‖s‖ ^ 2` and
`-(L₂ + σ / 2) * ‖s‖ * ‖d‖ ^ 2 ≤ ⟪B (x + s) d, d⟫_ℝ` for every direction `d`. -/
@[main_result, cite nesterov2006 "Lemma 5, gradient and Hessian bounds at x + s",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Second-order step stationarity bound")]
theorem cubicNewton_second_order_step_bound {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {L₂ σ : ℝ} {x s : H}
    (hg : ∀ z, HasFDerivAt g (B z) z) (hB : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hB_sym : ∀ z u v, ⟪B z u, v⟫_ℝ = ⟪u, B z v⟫_ℝ) (hσ_pos : 0 < σ)
    (hmin : ∀ y : H, cubicModel f (g x) (B x) σ x s ≤ cubicModel f (g x) (B x) σ x y) :
    ‖g (x + s)‖ ≤ ((L₂ + σ) / 2) * ‖s‖ ^ 2 ∧
      ∀ d : H, -(L₂ + σ / 2) * ‖s‖ * ‖d‖ ^ 2 ≤ ⟪B (x + s) d, d⟫_ℝ := by
  obtain ⟨hstat, hcurv⟩ := cubicNewton_subproblem_optimality (hB_sym x) hσ_pos hmin
  have hjac := jacobian_lipschitz_taylor_bound hg hB x (x + s)
  rw [add_sub_cancel_left] at hjac
  have hg_split : g (x + s) = (g (x + s) - g x - B x s) - ((σ / 2) * ‖s‖) • s := by
    calc g (x + s) = (g (x + s) - g x - B x s) + (g x + B x s) := by abel
      _ = (g (x + s) - g x - B x s) - ((σ / 2) * ‖s‖) • s := by
          rw [eq_neg_of_add_eq_zero_left hstat]; abel
  have hg_bound : ‖g (x + s)‖ ≤ ((L₂ + σ) / 2) * ‖s‖ ^ 2 := by
    rw [hg_split]
    calc ‖(g (x + s) - g x - B x s) - ((σ / 2) * ‖s‖) • s‖
        ≤ ‖g (x + s) - g x - B x s‖ + ‖((σ / 2) * ‖s‖) • s‖ := norm_sub_le _ _
      _ ≤ (L₂ / 2) * ‖s‖ ^ 2 + ((σ / 2) * ‖s‖) * ‖s‖ := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg s))]
      _ = ((L₂ + σ) / 2) * ‖s‖ ^ 2 := by ring
  refine ⟨hg_bound, fun d ↦ ?_⟩
  have hB_diff : ‖B (x + s) - B x‖ ≤ L₂ * ‖s‖ := by
    simpa [add_sub_cancel_left] using hB (x + s) x
  have hcurv_diff : |⟪(B (x + s) - B x) d, d⟫_ℝ| ≤ L₂ * ‖s‖ * ‖d‖ ^ 2 := by
    calc |⟪(B (x + s) - B x) d, d⟫_ℝ|
        ≤ ‖(B (x + s) - B x) d‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B (x + s) - B x‖ * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((L₂ * ‖s‖) * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_diff (norm_nonneg _))
            (norm_nonneg _)
      _ = L₂ * ‖s‖ * ‖d‖ ^ 2 := by ring
  have hdiff_lo := (abs_le.mp hcurv_diff).1
  rw [sub_apply, inner_sub_left] at hdiff_lo
  linarith [hcurv d]

/-- **Nesterov–Polyak `O(N^{-2/3})` / `O(N^{-1/3})` second-order complexity** `[nesterov2006]`:
for `N > 0` steps of cubic-regularized Newton with `0 < σ`, `L₂ ≤ σ`, and `lb ≤ f (x N)`,
some iterate `k < N` gives `x (k + 1)` achieving both gradient norm
`O(N^{-2/3})` and minimum Hessian curvature `≥ -O(N^{-1/3})`. -/
@[main_result, cite nesterov2006 "Theorem 1, O(N^{-2/3}) second-order stationary complexity",
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := bestIterate)
    (rate := "O(N^{-2/3}) gradient and O(N^{-1/3}) Hessian curvature")]
theorem cubicNewton_second_order_complexity
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {L₂ σ lb : ℝ} {x : ℕ → H} {N : ℕ}
    (hN : 0 < N) (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z) (hL₂ : 0 ≤ L₂)
    (hB : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hB_sym : ∀ z u v, ⟪B z u, v⟫_ℝ = ⟪u, B z v⟫_ℝ)
    (hσ_pos : 0 < σ) (hσ : L₂ ≤ σ)
    (hstep : ∀ k y, cubicModel f (g (x k)) (B (x k)) σ (x k) (x (k + 1) - x k) ≤
      cubicModel f (g (x k)) (B (x k)) σ (x k) y)
    (hlb : lb ≤ f (x N)) :
    ∃ k < N,
      ‖g (x (k + 1))‖ ≤ ((L₂ + σ) / 2) * (12 * (f (x 0) - lb) / (σ * (N : ℝ))) ^ ((2 : ℝ) / 3) ∧
      ∀ d : H, -(L₂ + σ / 2) * (12 * (f (x 0) - lb) / (σ * (N : ℝ))) ^ ((1 : ℝ) / 3) * ‖d‖ ^ 2 ≤
        ⟪B (x (k + 1)) d, d⟫_ℝ := by
  have hdec : ∀ k : ℕ, (σ / 12 : ℝ) * ‖x (k + 1) - x k‖ ^ 3 ≤ f (x k) - f (x (k + 1)) := by
    intro k
    have h1 := cubicNewton_sufficient_decrease hf hg hB hB_sym hσ_pos hσ (hstep k)
    simpa [add_sub_cancel] using h1
  have hteles : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (f (x k) - f (x (k + 1))) = f (x 0) - f (x m) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : (σ / 12 : ℝ) * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 3 ≤ f (x 0) - lb := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range N, (σ / 12 : ℝ) * ‖x (k + 1) - x k‖ ^ 3
        ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) := Finset.sum_le_sum fun k _ ↦ hdec k
      _ = f (x 0) - f (x N) := hteles N
      _ ≤ f (x 0) - lb := by linarith
  let bound : ℝ := 12 * (f (x 0) - lb) / (σ * (N : ℝ))
  have hex_k : ∃ k < N, ‖x (k + 1) - x k‖ ^ 3 ≤ bound := by
    by_contra hno
    push Not at hno
    have hgt : ∑ k ∈ Finset.range N, bound < ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 3 :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
        hno k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
    have hmul := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < σ / 12)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsimpl : (σ / 12 : ℝ) * ((N : ℝ) * bound) = f (x 0) - lb := by
      dsimp only [bound]
      field_simp [hσ_pos.ne', hN_ne]
    linarith
  obtain ⟨k, hkN, hcube⟩ := hex_k
  have hstep_b := cubicNewton_second_order_step_bound hg hB hB_sym hσ_pos (hstep k)
  rw [add_sub_cancel] at hstep_b
  have hsn : 0 ≤ ‖x (k + 1) - x k‖ := norm_nonneg _
  have hnorm1 : ‖x (k + 1) - x k‖ ≤ bound ^ ((1 : ℝ) / 3) := by
    have hr := Real.rpow_le_rpow (pow_nonneg hsn 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hl : (‖x (k + 1) - x k‖ ^ 3) ^ ((1 : ℝ) / 3) = ‖x (k + 1) - x k‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsn]
      norm_num
    linarith
  have hnorm2 : ‖x (k + 1) - x k‖ ^ 2 ≤ bound ^ ((2 : ℝ) / 3) := by
    have hr := Real.rpow_le_rpow (pow_nonneg hsn 3) hcube (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hl : (‖x (k + 1) - x k‖ ^ 3) ^ ((2 : ℝ) / 3) = ‖x (k + 1) - x k‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsn]
      norm_num
    linarith
  refine ⟨k, hkN, ?_, fun d ↦ ?_⟩
  · have h1 := hstep_b.1
    have hmul := mul_le_mul_of_nonneg_left hnorm2 (by positivity : 0 ≤ (L₂ + σ) / 2)
    exact h1.trans hmul
  · have h2 := hstep_b.2 d
    have hmul1 : (L₂ + σ / 2) * ‖x (k + 1) - x k‖ ≤ (L₂ + σ / 2) * bound ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hnorm1 (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (sq_nonneg ‖d‖)
    linarith

end CubicRegularization

end OptimizationDynamics
