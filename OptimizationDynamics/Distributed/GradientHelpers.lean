/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Shared Gradient, Strong-Convexity, and Spectral Primal-Dual Helpers

This module provides reusable Hilbert-space optimization inequalities and spectral primal-dual
Lyapunov contraction machinery shared across the distributed optimization algorithms
(`21.08`–`21.11`):
- Average objective `fAvg`, average gradient `FAvg`, and optimality of `FAvg` at a minimizer.
- Hilbert-space strong-convexity plus `L`-smoothness sector inequality
  `μ * L * ‖x - y‖^2 + ‖F x - F y‖^2 ≤ (L + μ) * ⟪F x - F y, x - y⟫_ℝ`.
- Normalized consensus identities (`sum_norm_sub_eq_add`, `norm_avg_grad_sub_sq_le`).
- Diminishing-stepsize recurrence convergence (`tendsto_zero_of_diminishing_recurrence`).
- Eigenbasis spectral multiplier matrices `spectralMatrix` and a unified primal-dual linear
  convergence theorem `primalDual_network_contraction` used by both EXTRA (`21.10`) and
  Exact Diffusion (`21.11`).
-/

@[expose] public section

namespace OptimizationDynamics.Distributed

noncomputable section

open Filter Matrix
open scoped Topology InnerProductSpace

section AverageObjective

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Average objective `n⁻¹ * ∑ i, f i x` across all agents `i : V`. -/
def fAvg (f : V → H → ℝ) (x : H) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x

/-- Average gradient `n⁻¹ • ∑ i, F i x` evaluated at a common point `x : H`. -/
def FAvg (F : V → H → H) (x : H) : H :=
  avgVec (fun i ↦ F i x)

omit [Nonempty V] in
lemma avg_hasFDerivAt {f : V → H → ℝ} {F : V → H → H}
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x) (x : H) :
    HasFDerivAt (fAvg f) (innerSL ℝ (FAvg F x)) x := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i : V, f i z) (∑ i : V, innerSL ℝ (F i x)) x := by
    simpa only [Finset.sum_fn] using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hF i x)
  have hmul : HasFDerivAt (fAvg f)
      ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, innerSL ℝ (F i x)) x :=
    hsum.const_smul (Fintype.card V : ℝ)⁻¹
  have hclm : (Fintype.card V : ℝ)⁻¹ • ∑ i : V, innerSL ℝ (F i x) = innerSL ℝ (FAvg F x) := by
    simp only [FAvg, avgVec, map_smul, map_sum]
  rwa [hclm] at hmul

omit [Nonempty V] in
lemma avg_grad_eq_zero_of_isMinOn {f : V → H → ℝ} {F : V → H → H}
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    {xStar : H} (hmin : IsMinOn (fAvg f) Set.univ xStar) :
    FAvg F xStar = 0 := by
  have hloc : IsLocalMin (fAvg f) xStar := hmin.isLocalMin Filter.univ_mem
  have h0 : innerSL ℝ (FAvg F xStar) = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero hloc (avg_hasFDerivAt hF xStar)
  have hinner : ⟪FAvg F xStar, FAvg F xStar⟫_ℝ = 0 := by
    have h := congrArg (fun φ : H →L[ℝ] ℝ ↦ φ (FAvg F xStar)) h0
    simpa only [innerSL_apply_apply, _root_.zero_apply] using h
  exact inner_self_eq_zero.mp hinner

lemma avg_strongConvexOn {f : V → H → ℝ} {μ : ℝ}
    (hμ : ∀ i, StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ (fAvg f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have hsum : ∑ i : V, f i (a • x + b • y) ≤
      ∑ i : V, (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ (hμ i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  simp only [fAvg]
  calc
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i (a • x + b • y)
      ≤ (Fintype.card V : ℝ)⁻¹ *
          ∑ i : V, (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) := hmul
    _ = a * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x) +
          b * ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i y) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hn_ne]

lemma avg_lipschitzWith {F : V → H → H} {L : NNReal}
    (hL : ∀ i, LipschitzWith L (F i)) :
    LipschitzWith L (FAvg F) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖FAvg F x - FAvg F y‖
      = ‖(Fintype.card V : ℝ)⁻¹ • ∑ i : V, (F i x - F i y)‖ := by
          simp only [FAvg, avgVec, ← smul_sub, Finset.sum_sub_distrib]
    _ = (Fintype.card V : ℝ)⁻¹ * ‖∑ i : V, (F i x - F i y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i x - F i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _i : V, (L : ℝ) * ‖x - y‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hn_pos.le)
          simpa only [dist_eq_norm] using (hL i).dist_le_mul x y
    _ = (L : ℝ) * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_pos.ne', one_mul]

end AverageObjective

section ConvexSmoothInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Young's inequality in squared norm form: for `η > 0`,
`‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖b‖ ^ 2`. -/
lemma young_add_sq (a b : H) {η : ℝ} (hη : 0 < η) :
    ‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2 := by
    have htr : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    calc
      ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
      _ = ‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2 := by ring
  have h2 : 2 * (‖a‖ * ‖b‖) ≤ η * ‖a‖ ^ 2 + η⁻¹ * ‖b‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt η * ‖a‖ - (Real.sqrt η)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
    have hcross : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hη).ne'
    have hsq' : 0 ≤ η * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + η⁻¹ * ‖b‖ ^ 2 := by
      calc
        0 ≤ (Real.sqrt η * ‖a‖ - (Real.sqrt η)⁻¹ * ‖b‖) ^ 2 := hsq
        _ = (Real.sqrt η) ^ 2 * ‖a‖ ^ 2 - 2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (‖a‖ * ‖b‖) +
              ((Real.sqrt η) ^ 2)⁻¹ * ‖b‖ ^ 2 := by ring
        _ = η * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + η⁻¹ * ‖b‖ ^ 2 := by
              rw [Real.sq_sqrt hη.le, hcross]
              ring
    linarith
  linarith

omit [InnerProductSpace ℝ H] in
/-- Young's inequality for norm of a difference. -/
lemma young_sub_sq (a b : H) {η : ℝ} (hη : 0 < η) :
    ‖a - b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using young_add_sq a (-b) hη

/-- Sector / co-coercivity inequality for `μ`-strongly convex and `L`-smooth functions on a
real inner product space:
`μ * L * ‖x - y‖ ^ 2 + ‖F x - F y‖ ^ 2 ≤ (L + μ) * ⟪F x - F y, x - y⟫_ℝ`. -/
lemma strongSmooth_sector_bound {f : H → ℝ} {F : H → H} {μ : ℝ} {L : NNReal}
    (hf : StrongConvexOn Set.univ μ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hμ : 0 < μ) (hμL : μ ≤ L) (x y : H) :
    μ * (L : ℝ) * ‖x - y‖ ^ 2 + ‖F x - F y‖ ^ 2 ≤ ((L : ℝ) + μ) * ⟪F x - F y, x - y⟫_ℝ := by
  by_cases hEq : μ = L
  · subst hEq
    have hmono1 := hf.inner_sub_add_sq_le (Set.mem_univ x) (Set.mem_univ y) (hF x)
    have hmono2 := hf.inner_sub_add_sq_le (Set.mem_univ y) (Set.mem_univ x) (hF y)
    have hxy : (L : ℝ) * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := by
      have hsub : y - x = -(x - y) := by abel
      rw [hsub, inner_neg_right, norm_neg] at hmono1
      rw [inner_sub_left]
      linarith
    have hlip : ‖F x - F y‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
      have h1 : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x y
      calc
        ‖F x - F y‖ ^ 2 ≤ ((L : ℝ) * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by ring
    nlinarith
  · have hlt : μ < (L : ℝ) := lt_of_le_of_ne hμL hEq
    have hLm_pos : 0 < (L : ℝ) - μ := sub_pos.mpr hlt
    let g : H → ℝ := fun u ↦ f u - (μ / 2) * ‖u‖ ^ 2
    let G : H → H := fun u ↦ F u - μ • u
    have hg_lb : ∀ u v : H, ⟪G u, v - u⟫_ℝ ≤ g v - g u := fun u v ↦ by
      have hsc := hf.inner_sub_add_sq_le (Set.mem_univ u) (Set.mem_univ v) (hF u)
      have hnorm : ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ = ‖v - u‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
        ring
      dsimp only [g, G]
      rw [inner_sub_left, real_inner_smul_left]
      have hsc' : ⟪F u, v - u⟫_ℝ + μ / 2 * (‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ) ≤ f v - f u := by
        rwa [hnorm]
      linarith
    have hg_ub : ∀ u v : H, g v - g u - ⟪G u, v - u⟫_ℝ ≤ ((L : ℝ) - μ) / 2 * ‖v - u‖ ^ 2 :=
      fun u v ↦ by
      have hd := OptimizationDynamics.descentLemma convex_univ (Set.mem_univ u) (Set.mem_univ v)
        (fun w _ ↦ hF w) hL.lipschitzOnWith
      have hnorm : ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ = ‖v - u‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v u]
        ring
      dsimp only [g, G]
      rw [inner_sub_left, real_inner_smul_left]
      have hnorm' : (↑L - μ) / 2 * ‖v - u‖ ^ 2 =
          (↑L / 2 * ‖v - u‖ ^ 2 - μ / 2 * (‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ)) := by
        rw [hnorm]; ring
      linarith
    have hstep : ∀ u v : H,
        g u - g v ≤ -(2 * ((L : ℝ) - μ))⁻¹ * ‖G v - G u‖ ^ 2 - ⟪G u, v - u⟫_ℝ := by
      intro u v
      let z : H := v - ((L : ℝ) - μ)⁻¹ • (G v - G u)
      have hz_sub : z - v = -(((L : ℝ) - μ)⁻¹ • (G v - G u)) := by dsimp [z]; abel
      have h1 := hg_lb u z
      have h2 := hg_ub v z
      have hsplit : z - u = (z - v) + (v - u) := by abel
      rw [hsplit, inner_add_right] at h1
      have hiz : ⟪G v - G u, z - v⟫_ℝ = -((L : ℝ) - μ)⁻¹ * ‖G v - G u‖ ^ 2 := by
        rw [hz_sub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hnz : ‖z - v‖ ^ 2 = ((L : ℝ) - μ)⁻¹ ^ 2 * ‖G v - G u‖ ^ 2 := by
        rw [hz_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLm_pos.le), mul_pow]
      have hcomb : g u - g v ≤ ⟪G v - G u, z - v⟫_ℝ - ⟪G u, v - u⟫_ℝ +
          ((L : ℝ) - μ) / 2 * ‖z - v‖ ^ 2 := by
        rw [inner_sub_left]
        linarith
      rw [hiz, hnz] at hcomb
      have halg : -((L : ℝ) - μ)⁻¹ * ‖G v - G u‖ ^ 2 - ⟪G u, v - u⟫_ℝ +
          ((L : ℝ) - μ) / 2 * (((L : ℝ) - μ)⁻¹ ^ 2 * ‖G v - G u‖ ^ 2) =
          -(2 * ((L : ℝ) - μ))⁻¹ * ‖G v - G u‖ ^ 2 - ⟪G u, v - u⟫_ℝ := by
        field_simp [hLm_pos.ne']
        ring
      linarith
    have hxy := hstep x y
    have hyx := hstep y x
    have hneg_norm : ‖G x - G y‖ ^ 2 = ‖G y - G x‖ ^ 2 := by rw [← norm_neg (G x - G y), neg_sub]
    have hsum : 0 ≤ -((L : ℝ) - μ)⁻¹ * ‖G y - G x‖ ^ 2 + ⟪G y - G x, y - x⟫_ℝ := by
      have hsub_yx : x - y = -(y - x) := by abel
      rw [hneg_norm, hsub_yx, inner_neg_right] at hyx
      have hid : -⟪G x, y - x⟫_ℝ + ⟪G y, y - x⟫_ℝ = ⟪G y - G x, y - x⟫_ℝ := by
        rw [inner_sub_left (G y) (G x)]; ring
      have hhalf : -(2 * ((L : ℝ) - μ))⁻¹ * ‖G y - G x‖ ^ 2 -
          (2 * ((L : ℝ) - μ))⁻¹ * ‖G y - G x‖ ^ 2 =
          -((L : ℝ) - μ)⁻¹ * ‖G y - G x‖ ^ 2 := by
        field_simp [hLm_pos.ne']
        ring
      linarith
    have hmul : ‖G y - G x‖ ^ 2 ≤ ((L : ℝ) - μ) * ⟪G y - G x, y - x⟫_ℝ := by
      have hpos := mul_le_mul_of_nonneg_left hsum hLm_pos.le
      have hsimp : ((L : ℝ) - μ) * (-((L : ℝ) - μ)⁻¹ * ‖G y - G x‖ ^ 2 + ⟪G y - G x, y - x⟫_ℝ) =
          -‖G y - G x‖ ^ 2 + ((L : ℝ) - μ) * ⟪G y - G x, y - x⟫_ℝ := by
        field_simp [hLm_pos.ne']
      linarith
    have hG_norm : ‖G y - G x‖ ^ 2 =
        ‖F x - F y‖ ^ 2 - 2 * μ * ⟪F x - F y, x - y⟫_ℝ + μ ^ 2 * ‖x - y‖ ^ 2 := by
      have hG_eq : G y - G x = -(F x - F y - μ • (x - y)) := by dsimp [G]; module
      rw [hG_eq, norm_neg, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le]
      ring
    have hG_inner : ⟪G y - G x, y - x⟫_ℝ = ⟪F x - F y, x - y⟫_ℝ - μ * ‖x - y‖ ^ 2 := by
      have hG_eq : G y - G x = -(F x - F y - μ • (x - y)) := by dsimp [G]; module
      have hxy_eq : y - x = -(x - y) := by abel
      rw [hG_eq, hxy_eq, inner_neg_neg, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hG_norm, hG_inner] at hmul
    linarith

lemma strongSmooth_grad_step_contraction {f : H → ℝ} {F : H → H} {μ : ℝ} {L : NNReal}
    (hf : StrongConvexOn Set.univ μ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : F xStar = 0)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_ub : α ≤ ((L : ℝ) + μ)⁻¹ * 2) (x : H) :
    ‖(x - α • F x) - xStar‖ ^ 2 ≤ (1 - α * μ) * ‖x - xStar‖ ^ 2 := by
  have hsec := strongSmooth_sector_bound hf hF hL hμ hμL x xStar
  rw [hxStar, sub_zero] at hsec
  have hstep : ‖(x - α • F x) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪F x, x - xStar⟫_ℝ + α ^ 2 * ‖F x‖ ^ 2 := by
    have heq : (x - α • F x) - xStar = (x - xStar) - α • F x := by abel
    rw [heq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hα_nn,
      real_inner_comm (x - xStar) (F x)]
    ring
  have hLp_pos : 0 < (L : ℝ) + μ := by linarith
  have h2_le : 2 * μ * (L : ℝ) / ((L : ℝ) + μ) ≥ μ := by
    rw [ge_iff_le, le_div_iff₀ hLp_pos]
    nlinarith
  have hquad : 0 ≤ (2 / ((L : ℝ) + μ) - α) * ‖F x‖ ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    linarith [show α ≤ 2 / ((L : ℝ) + μ) by simpa only [div_eq_inv_mul] using hα_ub]
  have hsec_div : μ * (L : ℝ) / ((L : ℝ) + μ) * ‖x - xStar‖ ^ 2 +
      ((L : ℝ) + μ)⁻¹ * ‖F x‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hsec (inv_pos.mpr hLp_pos).le
    have hlhs : ((L : ℝ) + μ)⁻¹ * (μ * (L : ℝ) * ‖x - xStar‖ ^ 2 + ‖F x‖ ^ 2) =
        μ * (L : ℝ) / ((L : ℝ) + μ) * ‖x - xStar‖ ^ 2 + ((L : ℝ) + μ)⁻¹ * ‖F x‖ ^ 2 := by
      ring
    have hrhs : ((L : ℝ) + μ)⁻¹ * (((L : ℝ) + μ) * ⟪F x, x - xStar⟫_ℝ) = ⟪F x, x - xStar⟫_ℝ := by
      field_simp [hLp_pos.ne']
    linarith
  rw [hstep]
  have h1 : α ^ 2 * ‖F x‖ ^ 2 - 2 * α * (((L : ℝ) + μ)⁻¹ * ‖F x‖ ^ 2) ≤ 0 := by
    have heq : α ^ 2 * ‖F x‖ ^ 2 - 2 * α * (((L : ℝ) + μ)⁻¹ * ‖F x‖ ^ 2) =
        -(α * ((2 / ((L : ℝ) + μ) - α) * ‖F x‖ ^ 2)) := by
      field_simp [hLp_pos.ne']
      ring
    rw [heq]
    exact neg_nonpos.mpr (mul_nonneg hα_nn hquad)
  have h2 : α * μ * ‖x - xStar‖ ^ 2 ≤ 2 * α * (μ * (L : ℝ) / ((L : ℝ) + μ) * ‖x - xStar‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h2_le (mul_nonneg hα_nn (sq_nonneg ‖x - xStar‖))
    have heq1 : μ * (α * ‖x - xStar‖ ^ 2) = α * μ * ‖x - xStar‖ ^ 2 := by ring
    have heq2 : 2 * μ * (L : ℝ) / ((L : ℝ) + μ) * (α * ‖x - xStar‖ ^ 2) =
        2 * α * (μ * (L : ℝ) / ((L : ℝ) + μ) * ‖x - xStar‖ ^ 2) := by ring
    linarith
  nlinarith

end ConvexSmoothInequalities

section ConsensusAndRecurrence

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma norm_avgVec_sq_le (u : V → H) :
    ‖avgVec u‖ ^ 2 ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖u i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ i : V, ‖u i‖) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, ‖u i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1 : ℝ)) (fun i : V ↦ ‖u i‖)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h
  have hnorm : ‖avgVec u‖ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖u i‖ := by
    rw [avgVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
  calc
    ‖avgVec u‖ ^ 2
      ≤ ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ((Fintype.card V : ℝ)⁻¹) ^ 2 * (∑ i : V, ‖u i‖) ^ 2 := by ring
    _ ≤ ((Fintype.card V : ℝ)⁻¹) ^ 2 * ((Fintype.card V : ℝ) * ∑ i : V, ‖u i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖u i‖ ^ 2 := by
          field_simp [hn_pos.ne']

lemma sum_norm_sub_eq_add (x : V → H) (y : H) :
    ∑ i : V, ‖x i - y‖ ^ 2 = (Fintype.card V : ℝ) * ‖avgVec x - y‖ ^ 2 + consensusEnergy x := by
  have hsum_zero : ∑ i : V, (x i - avgVec x) = 0 := sum_sub_avgVec x
  have hcross : ∑ i : V, ⟪x i - avgVec x, avgVec x - y⟫_ℝ = 0 := by
    rw [← sum_inner]
    simp only [hsum_zero, inner_zero_left]
  calc
    ∑ i : V, ‖x i - y‖ ^ 2
      = ∑ i : V, ‖(x i - avgVec x) + (avgVec x - y)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; abel
    _ = ∑ i : V, (‖x i - avgVec x‖ ^ 2 + 2 * ⟪x i - avgVec x, avgVec x - y⟫_ℝ +
          ‖avgVec x - y‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_add_sq_real _ _
    _ = consensusEnergy x + 2 * ∑ i : V, ⟪x i - avgVec x, avgVec x - y⟫_ℝ +
          (Fintype.card V : ℝ) * ‖avgVec x - y‖ ^ 2 := by
          simp only [consensusEnergy, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card V : ℝ) * ‖avgVec x - y‖ ^ 2 + consensusEnergy x := by
          rw [hcross]; ring

lemma consensusEnergy_le_sum_norm_sq (x : V → H) :
    consensusEnergy x ≤ ∑ i : V, ‖x i‖ ^ 2 := by
  have h := sum_norm_sub_eq_add x 0
  simp only [sub_zero] at h
  have hnn : 0 ≤ (Fintype.card V : ℝ) * ‖avgVec x‖ ^ 2 := by positivity
  linarith

lemma norm_avg_grad_sub_sq_le {F : V → H → H} {L : NNReal}
    (hL : ∀ i, LipschitzWith L (F i)) (x : V → H) :
    ‖avgVec (fun i ↦ F i (x i)) - FAvg F (avgVec x)‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x) := by
  have havg_eq : avgVec (fun i ↦ F i (x i)) - FAvg F (avgVec x) =
      avgVec (fun i ↦ F i (x i) - F i (avgVec x)) := by
    simp only [FAvg, avgVec, ← smul_sub, Finset.sum_sub_distrib]
  rw [havg_eq]
  calc
    ‖avgVec (fun i ↦ F i (x i) - F i (avgVec x))‖ ^ 2
      ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i (x i) - F i (avgVec x)‖ ^ 2 :=
          norm_avgVec_sq_le _
    _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ((L : ℝ) * ‖x i - avgVec x‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          have hlip : ‖F i (x i) - F i (avgVec x)‖ ≤ (L : ℝ) * ‖x i - avgVec x‖ := by
            simpa only [dist_eq_norm] using (hL i).dist_le_mul (x i) (avgVec x)
          exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
    _ = (L : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹ * consensusEnergy x) := by
          simp only [consensusEnergy, mul_pow, ← Finset.mul_sum]
          ring

/-- Convergence to zero of a nonnegative sequence satisfying
`u (k + 1) ≤ (1 - c * α k) * u k + C * α k ^ 2` under diminishing, non-summable stepsizes
`α k → 0` and `∑ α k = ∞`. -/
lemma tendsto_zero_of_diminishing_recurrence {u α : ℕ → ℝ} {c C αMax : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hcα : c * αMax ≤ 1)
    (hu : ∀ k, 0 ≤ u k) (hα_pos : ∀ k, 0 < α k) (hα_ub : ∀ k, α k ≤ αMax)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hα_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) atTop atTop)
    (hrec : ∀ k, u (k + 1) ≤ (1 - c * α k) * u k + C * α k ^ 2) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC_lim : Tendsto (fun k ↦ (C / c) * α k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hα_lim.const_mul (C / c)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hC_lim (ε / 2) (half_pos hε)
  have hK_bd : ∀ k ≥ K, (C / c) * α k ≤ ε / 2 := fun k hk ↦ by
    have hdk := hK k hk
    have hpos : 0 ≤ (C / c) * α k := mul_nonneg (div_nonneg hC hc.le) (hα_pos k).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hdk
    exact hdk.le
  have htail : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, α (K + j)) atTop atTop := by
    have hsum_split : (fun m ↦ ∑ j ∈ Finset.range m, α (K + j)) =
        fun m ↦ (∑ j ∈ Finset.range (m + K), α j) + -(∑ j ∈ Finset.range K, α j) := by
      ext m
      have h := Finset.sum_range_add α K m
      rw [Nat.add_comm K m] at h
      linarith
    rw [hsum_split]
    exact (hα_sum.comp (tendsto_add_atTop_nat K)).atTop_add tendsto_const_nhds
  have hexp_lim : Tendsto (fun m ↦ Real.exp (-c * ∑ j ∈ Finset.range m, α (K + j)) * u K)
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun m ↦ -c * ∑ j ∈ Finset.range m, α (K + j)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) htail
    have hexp0 : Tendsto (fun m ↦ Real.exp (-c * ∑ j ∈ Finset.range m, α (K + j))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa only [zero_mul] using hexp0.mul_const (u K)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨K + M, fun n hn ↦ ?_⟩
  let m := n - K
  have hn_eq : n = K + m := (Nat.add_sub_cancel' (by omega : K ≤ n)).symm
  have hm_ge : M ≤ m := by omega
  have hprod_le : ∀ m : ℕ,
      u (K + m) ≤ (∏ j ∈ Finset.range m, (1 - c * α (K + j))) * u K + ε / 2 := by
    intro m
    induction m with
    | zero =>
        simp only [add_zero, Finset.range_zero, Finset.prod_empty, one_mul, le_add_iff_nonneg_right]
        exact (half_pos hε).le
    | succ m ih =>
        have hstep_m := hrec (K + m)
        have h1m_nn : 0 ≤ 1 - c * α (K + m) := by nlinarith [hα_ub (K + m)]
        have hm_bd := hK_bd (K + m) (by omega)
        have hC_eq : C * α (K + m) ^ 2 = c * α (K + m) * ((C / c) * α (K + m)) := by
          field_simp [hc.ne']
        have hC_bd : C * α (K + m) ^ 2 ≤ c * α (K + m) * (ε / 2) := by
          rw [hC_eq]
          exact mul_le_mul_of_nonneg_left hm_bd (mul_nonneg hc.le (hα_pos _).le)
        calc
          u (K + (m + 1)) = u ((K + m) + 1) := by ring_nf
          _ ≤ (1 - c * α (K + m)) * u (K + m) + C * α (K + m) ^ 2 := hstep_m
          _ ≤ (1 - c * α (K + m)) *
                ((∏ j ∈ Finset.range m, (1 - c * α (K + j))) * u K + ε / 2) +
                c * α (K + m) * (ε / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left ih h1m_nn) hC_bd
          _ = (∏ j ∈ Finset.range (m + 1), (1 - c * α (K + j))) * u K + ε / 2 := by
              rw [Finset.prod_range_succ]; ring
  have hprod_exp : (∏ j ∈ Finset.range m, (1 - c * α (K + j))) ≤
      Real.exp (-c * ∑ j ∈ Finset.range m, α (K + j)) := by
    have h1 : ∀ t : ℕ, ∏ j ∈ Finset.range t, (1 - c * α (K + j)) ≤
        ∏ j ∈ Finset.range t, Real.exp (-(c * α (K + j))) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          refine mul_le_mul ih ?_ ?_ ?_
          · linarith [Real.add_one_le_exp (-(c * α (K + t)))]
          · nlinarith only [hα_ub (K + t), hc, hcα]
          · exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    calc
      ∏ j ∈ Finset.range m, (1 - c * α (K + j))
        ≤ ∏ j ∈ Finset.range m, Real.exp (-(c * α (K + j))) := h1 m
      _ = Real.exp (∑ j ∈ Finset.range m, -(c * α (K + j))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-c * ∑ j ∈ Finset.range m, α (K + j)) := by
          rw [Finset.mul_sum]
          simp only [neg_mul]
  have hm_lt := hM m hm_ge
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu K))] at hm_lt
  have hfin : u (K + m) < ε := by
    have hmul_exp : (∏ j ∈ Finset.range m, (1 - c * α (K + j))) * u K ≤
        Real.exp (-c * ∑ j ∈ Finset.range m, α (K + j)) * u K :=
      mul_le_mul_of_nonneg_right hprod_exp (hu K)
    linarith [hprod_le m]
  rw [hn_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hu (K + m))]
  exact hfin

end ConsensusAndRecurrence

section SpectralPrimalDual

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonal basis coefficient of `z : V → H` along `b a : EuclideanSpace ℝ V`. -/
def basisCoeff (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (z : V → H) (a : V) : H :=
  ∑ i : V, (b a).ofLp i • z i

omit [Nonempty V] [DecidableEq V] in
lemma sum_inner_eq_basis_sum (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (u v : V → H) :
    ∑ i : V, ⟪u i, v i⟫_ℝ = ∑ a : V, ⟪basisCoeff b u a, basisCoeff b v a⟫_ℝ := by
  have hadd := sum_norm_sq_eq_basis_sum b (fun i ↦ u i + v i)
  have hsub := sum_norm_sq_eq_basis_sum b (fun i ↦ u i - v i)
  have hadd_c : ∀ a : V, ∑ i : V, (b a).ofLp i • (u i + v i) =
      basisCoeff b u a + basisCoeff b v a := fun a ↦ by
    simp only [basisCoeff, smul_add, Finset.sum_add_distrib]
  have hsub_c : ∀ a : V, ∑ i : V, (b a).ofLp i • (u i - v i) =
      basisCoeff b u a - basisCoeff b v a := fun a ↦ by
    simp only [basisCoeff, smul_sub, Finset.sum_sub_distrib]
  simp_rw [hadd_c] at hadd
  simp_rw [hsub_c] at hsub
  have hpol_l : ∀ i : V, 4 * ⟪u i, v i⟫_ℝ = ‖u i + v i‖ ^ 2 - ‖u i - v i‖ ^ 2 := fun i ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpol_r : ∀ a : V, 4 * ⟪basisCoeff b u a, basisCoeff b v a⟫_ℝ =
      ‖basisCoeff b u a + basisCoeff b v a‖ ^ 2 - ‖basisCoeff b u a - basisCoeff b v a‖ ^ 2 :=
    fun a ↦ by rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hl : 4 * ∑ i : V, ⟪u i, v i⟫_ℝ =
      (∑ i : V, ‖u i + v i‖ ^ 2) - ∑ i : V, ‖u i - v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [hpol_l, Finset.sum_sub_distrib]
  have hr : 4 * ∑ a : V, ⟪basisCoeff b u a, basisCoeff b v a⟫_ℝ =
      (∑ a : V, ‖basisCoeff b u a + basisCoeff b v a‖ ^ 2) -
        ∑ a : V, ‖basisCoeff b u a - basisCoeff b v a‖ ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [hpol_r, Finset.sum_sub_distrib]
  linarith

omit [Nonempty V] [DecidableEq V] in
lemma eq_of_basisCoeff_eq (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) {u v : V → H}
    (h : ∀ a, basisCoeff b u a = basisCoeff b v a) : u = v := by
  have hnorm := sum_norm_sq_eq_basis_sum b (fun i ↦ u i - v i)
  have h0 : ∑ a : V, ‖∑ i : V, (b a).ofLp i • (u i - v i)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hc : ∑ i : V, (b a).ofLp i • (u i - v i) = basisCoeff b u a - basisCoeff b v a := by
      simp only [basisCoeff, smul_sub, Finset.sum_sub_distrib]
    rw [hc, h a, sub_self, norm_zero, sq, mul_zero]
  rw [h0] at hnorm
  have hall := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖u i - v i‖) |>.mp hnorm.symm
  ext i
  have hi := hall i (Finset.mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

/-- Spectral multiplier matrix `φ(W)` associated with Hermitian matrix `W` via its
orthonormal eigenbasis `hW.eigenvectorBasis`. -/
def spectralMatrix (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ : ℝ → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦
    ∑ a : V, φ (hW.eigenvalues a) * (hW.eigenvectorBasis a).ofLp i *
      (hW.eigenvectorBasis a).ofLp j

omit [Nonempty V] in
lemma spectralMatrix_isHermitian (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ : ℝ → ℝ) :
    (spectralMatrix W hW φ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spectralMatrix, Matrix.of_apply, star_trivial]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

omit [Nonempty V] in
lemma spectralMatrix_add (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ ψ : ℝ → ℝ) :
    spectralMatrix W hW (fun t ↦ φ t + ψ t) = spectralMatrix W hW φ + spectralMatrix W hW ψ := by
  ext i j
  simp only [spectralMatrix, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

omit [Nonempty V] in
lemma spectralMatrix_smul (W : Matrix V V ℝ) (hW : W.IsHermitian) (c : ℝ) (φ : ℝ → ℝ) :
    spectralMatrix W hW (fun t ↦ c * φ t) = c • spectralMatrix W hW φ := by
  ext i j
  simp only [spectralMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

omit [Nonempty V] in
lemma spectralMatrix_mulVec_basis (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ : ℝ → ℝ) (c : V) :
    Matrix.mulVec (spectralMatrix W hW φ) (hW.eigenvectorBasis c).ofLp =
      φ (hW.eigenvalues c) • (hW.eigenvectorBasis c).ofLp := by
  ext i
  have horth : ∀ a : V,
      (∑ j : V, (hW.eigenvectorBasis a).ofLp j * (hW.eigenvectorBasis c).ofLp j) =
        if a = c then 1 else 0 := fun a ↦ by
    have hinner := orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal a c
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      mul_comm] using hinner
  simp only [Matrix.mulVec, dotProduct, spectralMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : V, (∑ a : V, φ (hW.eigenvalues a) * (hW.eigenvectorBasis a).ofLp i *
        (hW.eigenvectorBasis a).ofLp j) * (hW.eigenvectorBasis c).ofLp j
      = ∑ j : V, ∑ a : V, φ (hW.eigenvalues a) * (hW.eigenvectorBasis a).ofLp i *
          ((hW.eigenvectorBasis a).ofLp j * (hW.eigenvectorBasis c).ofLp j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a : V, φ (hW.eigenvalues a) * (hW.eigenvectorBasis a).ofLp i *
          ∑ j : V, (hW.eigenvectorBasis a).ofLp j * (hW.eigenvectorBasis c).ofLp j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ a : V, φ (hW.eigenvalues a) * (hW.eigenvectorBasis a).ofLp i *
          (if a = c then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [horth a]
    _ = φ (hW.eigenvalues c) * (hW.eigenvectorBasis c).ofLp i := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Nonempty V] in
lemma spectralMatrix_eq_of_mulVec_basis {W A : Matrix V V ℝ} (hW : W.IsHermitian) (φ : ℝ → ℝ)
    (hA : ∀ c : V, Matrix.mulVec A (hW.eigenvectorBasis c).ofLp =
      φ (hW.eigenvalues c) • (hW.eigenvectorBasis c).ofLp) :
    A = spectralMatrix W hW φ := by
  have hall : ∀ v : V → ℝ, Matrix.mulVec A v = Matrix.mulVec (spectralMatrix W hW φ) v := by
    intro v
    let vE : EuclideanSpace ℝ V := WithLp.toLp 2 v
    have hv_eq : v = ∑ c : V, ⟪hW.eigenvectorBasis c, vE⟫_ℝ • (hW.eigenvectorBasis c).ofLp := by
      ext i
      have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp i)
        (hW.eigenvectorBasis.sum_repr' vE)
      simpa only [vE, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hi.symm
    conv_lhs => rw [hv_eq, Matrix.mulVec_sum]
    conv_rhs => rw [hv_eq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hA c, spectralMatrix_mulVec_basis]
  ext i j
  have hcol := congrFun (hall (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hcol

omit [Nonempty V] in
lemma spectralMatrix_one (W : Matrix V V ℝ) (hW : W.IsHermitian) :
    spectralMatrix W hW (fun _ ↦ 1) = 1 :=
  (spectralMatrix_eq_of_mulVec_basis hW (fun _ ↦ 1) fun c ↦ by
    rw [Matrix.one_mulVec, one_smul]).symm

omit [Nonempty V] in
lemma spectralMatrix_id (W : Matrix V V ℝ) (hW : W.IsHermitian) :
    spectralMatrix W hW id = W :=
  (spectralMatrix_eq_of_mulVec_basis hW id fun c ↦ hW.mulVec_eigenvectorBasis c).symm

omit [Nonempty V] in
lemma spectralMatrix_mul (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ ψ : ℝ → ℝ) :
    spectralMatrix W hW φ * spectralMatrix W hW ψ = spectralMatrix W hW (fun t ↦ φ t * ψ t) :=
  spectralMatrix_eq_of_mulVec_basis hW (fun t ↦ φ t * ψ t) fun c ↦ by
    rw [← Matrix.mulVec_mulVec, spectralMatrix_mulVec_basis, Matrix.mulVec_smul,
      spectralMatrix_mulVec_basis, smul_smul, mul_comm]

omit [Nonempty V] in
lemma basisCoeff_mixVec_spectralMatrix (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ : ℝ → ℝ)
    (v : V → H) (c : V) :
    basisCoeff hW.eigenvectorBasis (mixVec (spectralMatrix W hW φ) v) c =
      φ (hW.eigenvalues c) • basisCoeff hW.eigenvectorBasis v c := by
  have horth : ∀ a : V,
      (∑ i : V, (hW.eigenvectorBasis c).ofLp i * (hW.eigenvectorBasis a).ofLp i) =
        if c = a then 1 else 0 := fun a ↦ by
    have hinner := orthonormal_iff_ite.mp hW.eigenvectorBasis.orthonormal c a
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      mul_comm] using hinner
  dsimp only [basisCoeff, mixVec, spectralMatrix]
  simp only [Matrix.of_apply]
  calc
    ∑ i : V, (hW.eigenvectorBasis c).ofLp i •
        ∑ j : V, (∑ a : V, φ (hW.eigenvalues a) * (hW.eigenvectorBasis a).ofLp i *
          (hW.eigenvectorBasis a).ofLp j) • v j
      = ∑ i : V, ∑ j : V, ∑ a : V,
          (φ (hW.eigenvalues a) * ((hW.eigenvectorBasis c).ofLp i *
            (hW.eigenvectorBasis a).ofLp i) * (hW.eigenvectorBasis a).ofLp j) • v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_smul]
          congr 1; ring
    _ = ∑ a : V, (φ (hW.eigenvalues a) * (if c = a then 1 else 0)) •
          ∑ j : V, (hW.eigenvectorBasis a).ofLp j • v j := by
          rw [Finset.sum_comm]
          have hswap : ∑ j : V, ∑ i : V, ∑ a : V,
              (φ (hW.eigenvalues a) * ((hW.eigenvectorBasis c).ofLp i *
                (hW.eigenvectorBasis a).ofLp i) * (hW.eigenvectorBasis a).ofLp j) • v j =
              ∑ a : V, ∑ j : V, ∑ i : V,
              (φ (hW.eigenvalues a) * ((hW.eigenvectorBasis c).ofLp i *
                (hW.eigenvectorBasis a).ofLp i) * (hW.eigenvectorBasis a).ofLp j) • v j := by
            refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_smul, smul_smul]
          congr 1
          calc
            ∑ i : V, φ (hW.eigenvalues a) * ((hW.eigenvectorBasis c).ofLp i *
                (hW.eigenvectorBasis a).ofLp i) * (hW.eigenvectorBasis a).ofLp j
              = φ (hW.eigenvalues a) * (∑ i : V, (hW.eigenvectorBasis c).ofLp i *
                  (hW.eigenvectorBasis a).ofLp i) * (hW.eigenvectorBasis a).ofLp j := by
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = φ (hW.eigenvalues a) * (if c = a then 1 else 0) *
                  (hW.eigenvectorBasis a).ofLp j := by rw [horth a]
    _ = φ (hW.eigenvalues c) • ∑ j : V, (hW.eigenvectorBasis c).ofLp j • v j := by
          simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]

omit [Nonempty V] in
lemma sum_inner_mixVec_spectralMatrix (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ : ℝ → ℝ)
    (u v : V → H) :
    ∑ i : V, ⟪u i, mixVec (spectralMatrix W hW φ) v i⟫_ℝ =
      ∑ a : V, φ (hW.eigenvalues a) *
        ⟪basisCoeff hW.eigenvectorBasis u a, basisCoeff hW.eigenvectorBasis v a⟫_ℝ := by
  rw [sum_inner_eq_basis_sum hW.eigenvectorBasis]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [basisCoeff_mixVec_spectralMatrix, inner_smul_right]

omit [Nonempty V] in
lemma sum_norm_sq_mixVec_spectralMatrix (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ : ℝ → ℝ)
    (v : V → H) :
    ∑ i : V, ‖mixVec (spectralMatrix W hW φ) v i‖ ^ 2 =
      ∑ a : V, φ (hW.eigenvalues a) ^ 2 * ‖basisCoeff hW.eigenvectorBasis v a‖ ^ 2 := by
  rw [← sum_norm_sq_eq_basis_sum hW.eigenvectorBasis]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change ‖basisCoeff hW.eigenvectorBasis (mixVec (spectralMatrix W hW φ) v) a‖ ^ 2 = _
  rw [basisCoeff_mixVec_spectralMatrix, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [Nonempty V] in
lemma mixVec_spectralMatrix_mul (W : Matrix V V ℝ) (hW : W.IsHermitian) (φ ψ : ℝ → ℝ)
    (v : V → H) :
    mixVec (spectralMatrix W hW φ) (mixVec (spectralMatrix W hW ψ) v) =
      mixVec (spectralMatrix W hW (fun t ↦ φ t * ψ t)) v := by
  refine eq_of_basisCoeff_eq hW.eigenvectorBasis fun a ↦ ?_
  simp only [basisCoeff_mixVec_spectralMatrix, smul_smul]

lemma hasSpectralMixingGap_eigenvalue_trichotomy {W : Matrix V V ℝ} {ρ : ℝ}
    (hGap : HasSpectralMixingGap W ρ) (a : V) :
    (∑ i : V, (hGap.1.eigenvectorBasis a).ofLp i = 0 ∧ |hGap.1.eigenvalues a| ≤ ρ) ∨
      ((∀ i j : V, (hGap.1.eigenvectorBasis a).ofLp i = (hGap.1.eigenvectorBasis a).ofLp j) ∧
        hGap.1.eigenvalues a = 1) := by
  set b := hGap.1.eigenvectorBasis
  set μ := hGap.1.eigenvalues
  have hnorm : ∑ i : V, (b a).ofLp i ^ 2 = 1 := by
    have hn := b.orthonormal.1 a
    rw [EuclideanSpace.norm_eq] at hn
    have hsq := congrArg (· ^ 2) hn
    simpa only [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Real.norm_eq_abs,
      sq_abs, one_pow] using hsq
  by_cases hsum0 : ∑ i : V, (b a).ofLp i = 0
  · left
    refine ⟨hsum0, ?_⟩
    have hy := hGap.2.2.2.2 (b a).ofLp hsum0
    have heig : Matrix.mulVec W (b a).ofLp = μ a • (b a).ofLp := hGap.1.mulVec_eigenvectorBasis a
    have hLHS : ∑ i : V, (Matrix.mulVec W (b a).ofLp) i ^ 2 = μ a ^ 2 := by
      calc
        ∑ i : V, (Matrix.mulVec W (b a).ofLp) i ^ 2 = ∑ i : V, (μ a * (b a).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun heig i
          simpa only [Pi.smul_apply, smul_eq_mul] using congrArg (· ^ 2) hi
        _ = μ a ^ 2 * ∑ i : V, (b a).ofLp i ^ 2 := by simp only [mul_pow, ← Finset.mul_sum]
        _ = μ a ^ 2 := by rw [hnorm, mul_one]
    rw [hLHS, hnorm, mul_one] at hy
    exact abs_le.mpr (abs_le_of_sq_le_sq' hy hGap.2.2.1)
  · right
    have hμ_eq : μ a = 1 := by
      have h1sum : ∑ i : V, (Matrix.mulVec W (b a).ofLp) i = ∑ i : V, (b a).ofLp i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, hGap.col_sum j, one_mul]
      have h2sum : ∑ i : V, (Matrix.mulVec W (b a).ofLp) i = μ a * ∑ i : V, (b a).ofLp i := by
        have heig := hGap.1.mulVec_eigenvectorBasis a
        calc
          ∑ i : V, (Matrix.mulVec W (b a).ofLp) i = ∑ i : V, μ a * (b a).ofLp i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact congrFun heig i
          _ = μ a * ∑ i : V, (b a).ofLp i := by rw [← Finset.mul_sum]
      exact mul_right_cancel₀ hsum0 (by linarith)
    let c := (∑ i : V, (b a).ofLp i) / Fintype.card V
    let u : V → ℝ := fun i ↦ (b a).ofLp i - c
    have hu_sum : ∑ i : V, u i = 0 := by
      have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [c]
      field_simp [hc]
      ring
    have hWu : Matrix.mulVec W u = u := by
      have hba : Matrix.mulVec W (b a).ofLp = (b a).ofLp := by
        have heig := hGap.1.mulVec_eigenvectorBasis a
        change Matrix.mulVec W (b a).ofLp = μ a • (b a).ofLp at heig
        rw [heig, hμ_eq, one_smul]
      ext i
      have h1i := congrFun hGap.2.1 i
      have hbai := congrFun hba i
      simp only [u, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib] at *
      have hsum_c : ∑ x : V, W i x * c = c := by
        rw [← Finset.sum_mul]
        have : ∑ x : V, W i x = 1 := by
          simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using h1i
        rw [this, one_mul]
      linarith
    have hu_bd := hGap.2.2.2.2 u hu_sum
    have hLHS : ∑ i : V, (Matrix.mulVec W u) i ^ 2 = ∑ i : V, u i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun hWu i]
    rw [hLHS] at hu_bd
    have hzero : ∑ i : V, u i ^ 2 = 0 := by
      have hρ2 : ρ ^ 2 < 1 := by nlinarith [hGap.2.2.1, hGap.2.2.2.1]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (u i))]
    have hu0 := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (u i)) |>.mp hzero
    refine ⟨fun i j ↦ ?_, hμ_eq⟩
    have hi : u i = 0 := sq_eq_zero_iff.mp (hu0 i (Finset.mem_univ i))
    have hj : u j = 0 := sq_eq_zero_iff.mp (hu0 j (Finset.mem_univ j))
    dsimp only [u] at hi hj
    linarith

lemma basisCoeff_zero_of_eig_one {W : Matrix V V ℝ} {ρ : ℝ}
    (hGap : HasSpectralMixingGap W ρ) {z : V → H} (hz : ∑ i : V, z i = 0)
    {a : V} (ha : hGap.1.eigenvalues a = 1) :
    basisCoeff hGap.1.eigenvectorBasis z a = 0 := by
  rcases hasSpectralMixingGap_eigenvalue_trichotomy hGap a with ⟨_, hle⟩ | ⟨hconst, _⟩
  · exfalso
    rw [ha, abs_one] at hle
    linarith [hGap.2.2.2.1]
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    simp only [basisCoeff]
    calc
      ∑ i : V, (hGap.1.eigenvectorBasis a).ofLp i • z i
        = ∑ i : V, (hGap.1.eigenvectorBasis a).ofLp i₀ • z i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hconst i i₀]
      _ = (hGap.1.eigenvectorBasis a).ofLp i₀ • ∑ i : V, z i := by rw [← Finset.smul_sum]
      _ = 0 := by rw [hz, smul_zero]

lemma spectralMatrix_solve_zero_sum {W : Matrix V V ℝ} {ρ : ℝ}
    (hGap : HasSpectralMixingGap W ρ) {φ : ℝ → ℝ}
    (hφ_nz : ∀ t, |t| ≤ ρ → φ t ≠ 0) (z : V → H) (hz : ∑ i : V, z i = 0) :
    ∃ q : V → H, (∑ i : V, q i = 0) ∧
      mixVec (spectralMatrix W hGap.1 φ) q = z := by
  let b := hGap.1.eigenvectorBasis
  let μ := hGap.1.eigenvalues
  let q : V → H := fun i ↦
    ∑ a : V, (if μ a = 1 then (0 : ℝ) else (φ (μ a))⁻¹ * (b a).ofLp i) • basisCoeff b z a
  refine ⟨q, ?_, ?_⟩
  · simp only [q]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases h1 : μ a = 1
    · simp only [h1, ↓reduceIte, zero_smul, Finset.sum_const_zero]
    · simp only [h1, ↓reduceIte]
      rcases hasSpectralMixingGap_eigenvalue_trichotomy hGap a with ⟨hsum0, _⟩ | ⟨_, ha1⟩
      · rw [← Finset.sum_smul, ← Finset.mul_sum, hsum0, mul_zero, zero_smul]
      · exact absurd ha1 h1
  · refine eq_of_basisCoeff_eq b fun c ↦ ?_
    rw [basisCoeff_mixVec_spectralMatrix]
    have hqc : basisCoeff b q c =
        if μ c = 1 then 0 else (φ (μ c))⁻¹ • basisCoeff b z c := by
      have horth : ∀ a : V,
          (∑ i : V, (b c).ofLp i * (b a).ofLp i) = if c = a then 1 else 0 := fun a ↦ by
        have hinner := orthonormal_iff_ite.mp b.orthonormal c a
        simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          mul_comm] using hinner
      have hqc_calc :
          ∑ i : V, (b c).ofLp i • q i =
            if μ c = 1 then 0 else (φ (μ c))⁻¹ • basisCoeff b z c := by
        simp only [q, Finset.smul_sum]
        calc
          ∑ i : V, ∑ a : V, (b c).ofLp i •
              ((if μ a = 1 then (0 : ℝ) else (φ (μ a))⁻¹ * (b a).ofLp i) • basisCoeff b z a)
            = ∑ a : V, (∑ i : V, (if μ a = 1 then (0 : ℝ) else
                (φ (μ a))⁻¹ * ((b c).ofLp i * (b a).ofLp i))) • basisCoeff b z a := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_smul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs
                · simp only [zero_smul, smul_zero]
                · simp only [smul_smul]; ring_nf
          _ = ∑ a : V, (if μ a = 1 then (0 : ℝ) else
                (φ (μ a))⁻¹ * (if c = a then 1 else 0)) • basisCoeff b z a := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                congr 1
                by_cases ha1 : μ a = 1
                · simp only [ha1, ↓reduceIte, Finset.sum_const_zero]
                · simp only [ha1, ↓reduceIte]
                  rw [← Finset.mul_sum, horth a]
          _ = if μ c = 1 then 0 else (φ (μ c))⁻¹ • basisCoeff b z c := by
                by_cases hc1 : μ c = 1
                · simp only [hc1, ↓reduceIte]
                  refine Finset.sum_eq_zero fun a _ ↦ ?_
                  by_cases ha1 : μ a = 1
                  · simp only [ha1, ↓reduceIte, zero_smul]
                  · by_cases hca : c = a
                    · subst hca; exact absurd hc1 ha1
                    · simp only [ha1, hca, ↓reduceIte, mul_zero, zero_smul]
                · simp only [hc1, ↓reduceIte]
                  refine (Finset.sum_eq_single c ?_ ?_).trans ?_
                  · intro a _ hac
                    by_cases ha1 : μ a = 1
                    · simp only [ha1, ↓reduceIte, zero_smul]
                    · simp only [ha1, hac.symm, ↓reduceIte, mul_zero, zero_smul]
                  · intro hc; exact absurd (Finset.mem_univ c) hc
                  · simp only [hc1, ↓reduceIte, mul_one]
      exact hqc_calc
    rw [hqc]
    by_cases hc1 : μ c = 1
    · simp only [hc1, ↓reduceIte, smul_zero]
      exact (basisCoeff_zero_of_eig_one hGap hz hc1).symm
    · simp only [hc1, ↓reduceIte, smul_smul]
      rcases hasSpectralMixingGap_eigenvalue_trichotomy hGap c with ⟨_, hle⟩ | ⟨_, hc1'⟩
      · rw [mul_inv_cancel₀ (hφ_nz (μ c) hle), one_smul]
      · exact absurd hc1' hc1

/-- Unified primal-dual saddle-point linear convergence theorem for symmetric spectral
network matrices `(M, S)` over an arbitrary real Hilbert space `H`. Both EXTRA (`21.10`) and
Exact Diffusion (`21.11`) reduce directly to this lemma. -/
theorem primalDual_network_contraction
    {W : Matrix V V ℝ} {ρ : ℝ} (hGap : HasSpectralMixingGap W ρ)
    {φM φS : ℝ → ℝ} {mMin mMax sMin : ℝ}
    (hmMin : 0 < mMin) (hsMin : 0 < sMin)
    (hφM_bd : ∀ t, |t| ≤ 1 → mMin ≤ φM t ∧ φM t ≤ mMax)
    (hφS_one : φS 1 = 0)
    (hφS_bd : ∀ t, |t| ≤ ρ → sMin ≤ φS t ^ 2)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (F i x)) x)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ mMin / (2 * ((L : ℝ) + μ)))
    (x q : ℕ → V → H)
    (hq_sum : ∀ k, ∑ i : V, q k i = 0)
    (hupd_x : ∀ k i, mixVec (spectralMatrix W hGap.1 φM) (fun j ↦ x (k + 1) j - x k j) i +
      mixVec (spectralMatrix W hGap.1 φS) (q (k + 1)) i + α • F i (x k i) = 0)
    (hupd_q : ∀ k i, q (k + 1) i - q k i = mixVec (spectralMatrix W hGap.1 φS) (x (k + 1)) i) :
    let M := spectralMatrix W hGap.1 φM
    let S := spectralMatrix W hGap.1 φS
    let cX := 2 * α * μ * (L : ℝ) / (mMax * ((L : ℝ) + μ))
    let cQ := mMin * sMin / (4 * mMax ^ 2)
    let r := min cX (cQ / (1 + cQ))
    ∃ qStar : V → H, (∑ i : V, qStar i = 0) ∧
      mixVec S qStar = (fun i ↦ -(α • F i xStar)) ∧
      ∀ k : ℕ, ∑ i : V, ‖x k i - xStar‖ ^ 2 ≤
        (1 - r) ^ k * (mMin⁻¹ * ((∑ i : V, ⟪x 0 i - xStar, mixVec M (fun j ↦ x 0 j - xStar) i⟫_ℝ) +
          (1 + cQ) * ∑ i : V, ‖q 0 i - qStar i‖ ^ 2)) := by
  intro M S cX cQ r
  have hm_le : mMin ≤ mMax := by
    have h := hφM_bd 1 (by norm_num)
    linarith
  have hmMax : 0 < mMax := lt_of_lt_of_le hmMin hm_le
  have hS_nz : ∀ t, |t| ≤ ρ → φS t ≠ 0 := fun t ht h0 ↦ by
    have hsq := hφS_bd t ht
    rw [h0] at hsq
    linarith
  have hFStar_sum : ∑ i : V, -(α • F i xStar) = 0 := by
    have hsum0 : ∑ i : V, F i xStar = 0 := by
      have havg := hxStar
      simp only [FAvg, avgVec] at havg
      exact (smul_eq_zero.mp havg).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    simp only [Finset.sum_neg_distrib, ← Finset.smul_sum, hsum0, smul_zero, neg_zero]
  obtain ⟨qStar, hqStar_sum, hqStar_eq⟩ :=
    spectralMatrix_solve_zero_sum hGap hS_nz (fun i ↦ -(α • F i xStar)) hFStar_sum
  refine ⟨qStar, hqStar_sum, hqStar_eq, ?_⟩
  let b := hGap.1.eigenvectorBasis
  let eig := hGap.1.eigenvalues
  have heig_le1 : ∀ a : V, |eig a| ≤ 1 := fun a ↦ by
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hGap a with ⟨_, hle⟩ | ⟨_, ha1⟩
    · exact le_trans hle hGap.2.2.2.1.le
    · dsimp only [eig]; rw [ha1, abs_one]
  have hM_quad : ∀ v : V → H,
      mMin * ∑ i : V, ‖v i‖ ^ 2 ≤ ∑ i : V, ⟪v i, mixVec M v i⟫_ℝ ∧
        ∑ i : V, ‖mixVec M v i‖ ^ 2 ≤ mMax ^ 2 * ∑ i : V, ‖v i‖ ^ 2 ∧
        ∑ i : V, ⟪v i, mixVec M v i⟫_ℝ ≤ mMax * ∑ i : V, ‖v i‖ ^ 2 := by
    intro v
    have h_inner := sum_inner_mixVec_spectralMatrix W hGap.1 φM v v
    have h_sq := sum_norm_sq_mixVec_spectralMatrix W hGap.1 φM v
    have h_base := (sum_norm_sq_eq_basis_sum b v).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [h_inner, h_base, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hφM_bd (eig a) (heig_le1 a)).1 (sq_nonneg _)
    · rw [h_sq, h_base, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hbd := hφM_bd (eig a) (heig_le1 a)
      have hφ_nn : 0 ≤ φM (eig a) := le_trans hmMin.le hbd.1
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hφ_nn hbd.2 2) (sq_nonneg _)
    · rw [h_inner, h_base, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hφM_bd (eig a) (heig_le1 a)).2 (sq_nonneg _)
  have hS_const_zero : ∀ y : H, mixVec S (fun _ ↦ y) = 0 := fun y ↦ by
    refine eq_of_basisCoeff_eq b fun a ↦ ?_
    rw [basisCoeff_mixVec_spectralMatrix]
    have hzero_rhs : basisCoeff b (0 : V → H) a = 0 := by simp [basisCoeff]
    rw [hzero_rhs]
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hGap a with ⟨hsum0, _⟩ | ⟨_, ha1⟩
    · have hc : basisCoeff b (fun _ : V ↦ y) a = 0 := by
        change ∑ i : V, (b a).ofLp i = 0 at hsum0
        rw [basisCoeff, ← Finset.sum_smul, hsum0, zero_smul]
      rw [hc, smul_zero]
    · rw [ha1, hφS_one, zero_smul]
  have hS_lb : ∀ z : V → H, ∑ i : V, z i = 0 →
      sMin * ∑ i : V, ‖z i‖ ^ 2 ≤ ∑ i : V, ‖mixVec S z i‖ ^ 2 := by
    intro z hz
    rw [sum_norm_sq_mixVec_spectralMatrix, ← sum_norm_sq_eq_basis_sum b z, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rcases hasSpectralMixingGap_eigenvalue_trichotomy hGap a with ⟨_, hle⟩ | ⟨_, ha1⟩
    · exact mul_le_mul_of_nonneg_right (hφS_bd (eig a) hle) (sq_nonneg _)
    · have hbz : basisCoeff b z a = 0 := basisCoeff_zero_of_eig_one hGap hz ha1
      change sMin * ‖basisCoeff b z a‖ ^ 2 ≤ φS (eig a) ^ 2 * ‖basisCoeff b z a‖ ^ 2
      rw [hbz, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hM_sym : ∀ u v : V → H, ∑ i : V, ⟪u i, mixVec M v i⟫_ℝ = ∑ i : V, ⟪v i, mixVec M u i⟫_ℝ := by
    intro u v
    rw [sum_inner_mixVec_spectralMatrix, sum_inner_mixVec_spectralMatrix]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_comm]
  have hS_sym : ∀ u v : V → H, ∑ i : V, ⟪u i, mixVec S v i⟫_ℝ = ∑ i : V, ⟪v i, mixVec S u i⟫_ℝ := by
    intro u v
    rw [sum_inner_mixVec_spectralMatrix, sum_inner_mixVec_spectralMatrix]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_comm]
  let dx : ℕ → V → H := fun k i ↦ x k i - xStar
  let dq : ℕ → V → H := fun k i ↦ q k i - qStar i
  let dF : ℕ → V → H := fun k i ↦ F i (x k i) - F i xStar
  let Vlyap : ℕ → ℝ := fun k ↦
    (∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ) + (1 + cQ) * ∑ i : V, ‖dq k i‖ ^ 2
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hμ hμL
  have hcQ_pos : 0 < cQ := by dsimp [cQ]; positivity
  have hcX_pos : 0 < cX := by dsimp [cX]; positivity
  have hcX_le : cX ≤ 1 / 4 := by
    dsimp [cX]
    have hmuL_le : μ * (L : ℝ) * 4 ≤ ((L : ℝ) + μ) ^ 2 := by nlinarith
    have hm_ratio : mMin / mMax ≤ 1 := (div_le_one hmMax).mpr hm_le
    calc
      2 * α * μ * (L : ℝ) / (mMax * ((L : ℝ) + μ))
        ≤ 2 * (mMin / (2 * ((L : ℝ) + μ))) * μ * (L : ℝ) / (mMax * ((L : ℝ) + μ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_ub zero_le_two) hμ.le)
              hL_pos.le
      _ = (mMin / mMax) * (μ * (L : ℝ) / ((L : ℝ) + μ) ^ 2) := by
            field_simp [hmMax.ne', (show (L : ℝ) + μ ≠ 0 by linarith)]
      _ ≤ 1 * (1 / 4) := by
            refine mul_le_mul hm_ratio ?_ (by positivity) zero_le_one
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
      _ = 1 / 4 := one_mul _
  have hr_pos : 0 < r := lt_min hcX_pos (div_pos hcQ_pos (by linarith))
  have hr_le : r ≤ 1 := by
    have hr1 : r ≤ cX := min_le_left _ _
    linarith
  have hrec : ∀ k : ℕ, Vlyap (k + 1) ≤ (1 - r) * Vlyap k := by
    intro k
    have heq_x : ∀ i : V,
        mixVec M (dx (k + 1) - dx k) i + mixVec S (dq (k + 1)) i + α • dF k i = 0 := by
      intro i
      have hx_diff : dx (k + 1) - dx k = x (k + 1) - x k := by
        ext j; simp only [Pi.sub_apply, dx]; abel
      have hq_diff : dq (k + 1) = q (k + 1) - qStar := rfl
      have hSq : mixVec S (dq (k + 1)) i = mixVec S (q (k + 1)) i - mixVec S qStar i := by
        rw [hq_diff, mixVec_sub, Pi.sub_apply]
      have hF_eq : α • dF k i = α • F i (x k i) - α • F i xStar := by
        dsimp only [dF]; rw [smul_sub]
      rw [hx_diff, hSq, hF_eq]
      have hSStar : mixVec S qStar i = -(α • F i xStar) := congrFun hqStar_eq i
      have hup : mixVec M (x (k + 1) - x k) i + mixVec S (q (k + 1)) i + α • F i (x k i) = 0 :=
        hupd_x k i
      rw [hSStar]
      have hid_eq : mixVec M (x (k + 1) - x k) i + (mixVec S (q (k + 1)) i - -(α • F i xStar)) +
          (α • F i (x k i) - α • F i xStar) =
          mixVec M (x (k + 1) - x k) i + mixVec S (q (k + 1)) i + α • F i (x k i) := by abel
      rw [hid_eq, hup]
    have heq_q : ∀ i : V, dq (k + 1) i - dq k i = mixVec S (dx (k + 1)) i := by
      intro i
      have hx_diff : dx (k + 1) = x (k + 1) - fun _ ↦ xStar := rfl
      have hx_s : mixVec S (dx (k + 1)) i =
          mixVec S (x (k + 1)) i - mixVec S (fun _ ↦ xStar) i := by
        rw [hx_diff, mixVec_sub, Pi.sub_apply]
      rw [hx_s, hS_const_zero xStar, Pi.zero_apply, sub_zero]
      dsimp only [dq]
      rw [← hupd_q k i]
      abel
    have hdx_id : 2 * ∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1) - dx k) i⟫_ℝ =
        (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ) -
          (∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ) +
          ∑ i : V, ⟪dx (k + 1) i - dx k i, mixVec M (dx (k + 1) - dx k) i⟫_ℝ := by
      simp_rw [mixVec_sub, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
      have hsym := hM_sym (dx (k + 1)) (dx k)
      have hdiff_id :
          (∑ i : V, ⟪dx (k + 1) i - dx k i, mixVec M (dx (k + 1)) i⟫_ℝ) -
            ∑ i : V, ⟪dx (k + 1) i - dx k i, mixVec M (dx k) i⟫_ℝ =
          (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ) -
          2 * (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx k) i⟫_ℝ) +
          ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ := by
        simp_rw [inner_sub_left, Finset.sum_sub_distrib]
        linarith only [hsym]
      linarith only [hdiff_id]
    have hdq_id : 2 * ∑ i : V, ⟪dq (k + 1) i, dq (k + 1) i - dq k i⟫_ℝ =
        (∑ i : V, ‖dq (k + 1) i‖ ^ 2) - (∑ i : V, ‖dq k i‖ ^ 2) +
          ∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2 := by
      have h1 : ∀ i : V, 2 * ⟪dq (k + 1) i, dq (k + 1) i - dq k i⟫_ℝ =
          ‖dq (k + 1) i‖ ^ 2 - ‖dq k i‖ ^ 2 + ‖dq (k + 1) i - dq k i‖ ^ 2 := fun i ↦ by
        have h := norm_sub_sq_real (dq (k + 1) i) (dq k i)
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith only [h]
      rw [Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross_cancel : ∑ i : V, ⟪dx (k + 1) i, mixVec S (dq (k + 1)) i⟫_ℝ -
        ∑ i : V, ⟪dq (k + 1) i, dq (k + 1) i - dq k i⟫_ℝ = 0 := by
      simp_rw [heq_q]
      rw [hS_sym (dx (k + 1)) (dq (k + 1)), sub_self]
    have hinner_eq0 :
        (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1) - dx k) i⟫_ℝ) +
          (∑ i : V, ⟪dq (k + 1) i, dq (k + 1) i - dq k i⟫_ℝ) +
          α * ∑ i : V, ⟪dF k i, dx (k + 1) i⟫_ℝ = 0 := by
      have hsum0 : ∑ i : V, ⟪dx (k + 1) i,
          mixVec M (dx (k + 1) - dx k) i + mixVec S (dq (k + 1)) i +
            α • dF k i⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [heq_x i, inner_zero_right]
      simp only [inner_add_right, inner_smul_right, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum0
      have hcomm : ∑ i : V, ⟪dx (k + 1) i, dF k i⟫_ℝ = ∑ i : V, ⟪dF k i, dx (k + 1) i⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
      rw [hcomm] at hsum0
      linarith only [hsum0, hcross_cancel]
    have hdescent_id :
        (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ) + (∑ i : V, ‖dq (k + 1) i‖ ^ 2) +
          (∑ i : V, ⟪dx (k + 1) i - dx k i, mixVec M (dx (k + 1) - dx k) i⟫_ℝ) +
          (∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2) +
          2 * α * ∑ i : V, ⟪dF k i, dx (k + 1) i⟫_ℝ =
        (∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ) + ∑ i : V, ‖dq k i‖ ^ 2 := by
      linarith only [hdx_id, hdq_id, hinner_eq0]
    have hsec_sum : μ * (L : ℝ) * ∑ i : V, ‖dx k i‖ ^ 2 + ∑ i : V, ‖dF k i‖ ^ 2 ≤
        ((L : ℝ) + μ) * ∑ i : V, ⟪dF k i, dx k i⟫_ℝ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ strongSmooth_sector_bound (hf i) (hF i) (hL i) hμ hμL
        (x k i) xStar
    have hLp_pos : 0 < (L : ℝ) + μ := by linarith
    have hsec_scaled :
        2 * α * μ * (L : ℝ) / ((L : ℝ) + μ) * ∑ i : V, ‖dx k i‖ ^ 2 +
          2 * α / ((L : ℝ) + μ) * ∑ i : V, ‖dF k i‖ ^ 2 ≤
        2 * α * ∑ i : V, ⟪dF k i, dx k i⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hsec_sum
        (show (0 : ℝ) ≤ 2 * α / ((L : ℝ) + μ) by positivity)
      have heq1 : (2 * α / ((L : ℝ) + μ)) *
            (μ * (L : ℝ) * ∑ i : V, ‖dx k i‖ ^ 2 + ∑ i : V, ‖dF k i‖ ^ 2) =
          2 * α * μ * (L : ℝ) / ((L : ℝ) + μ) * ∑ i : V, ‖dx k i‖ ^ 2 +
            2 * α / ((L : ℝ) + μ) * ∑ i : V, ‖dF k i‖ ^ 2 := by ring
      have heq2 : (2 * α / ((L : ℝ) + μ)) * (((L : ℝ) + μ) * ∑ i : V, ⟪dF k i, dx k i⟫_ℝ) =
          2 * α * ∑ i : V, ⟪dF k i, dx k i⟫_ℝ := by
        field_simp [hLp_pos.ne']
      linarith only [hmul, heq1, heq2]
    have hyoung_cross :
        -(2 * α * ∑ i : V, ⟪dF k i, dx (k + 1) i - dx k i⟫_ℝ) ≤
          (mMin / 2) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 +
            (2 * α ^ 2 / mMin) * ∑ i : V, ‖dF k i‖ ^ 2 := by
      have h1 : ∀ i : V, -(2 * α * ⟪dF k i, dx (k + 1) i - dx k i⟫_ℝ) ≤
          (mMin / 2) * ‖dx (k + 1) i - dx k i‖ ^ 2 + (2 * α ^ 2 / mMin) * ‖dF k i‖ ^ 2 := by
        intro i
        have hcs : -⟪dF k i, dx (k + 1) i - dx k i⟫_ℝ ≤ ‖dF k i‖ * ‖dx (k + 1) i - dx k i‖ := by
          simpa only [inner_neg_left, norm_neg] using
            real_inner_le_norm (-dF k i) (dx (k + 1) i - dx k i)
        have hcross : Real.sqrt (mMin / 2) * Real.sqrt (2 * α ^ 2 / mMin) = α := by
          have hprod : (mMin / 2) * (2 * α ^ 2 / mMin) = α ^ 2 := by
            field_simp [hmMin.ne']
          rw [← Real.sqrt_mul (by positivity), hprod, Real.sqrt_sq hα_pos.le]
        have hsq' : 2 * α * (‖dF k i‖ * ‖dx (k + 1) i - dx k i‖) ≤
            (mMin / 2) * ‖dx (k + 1) i - dx k i‖ ^ 2 + (2 * α ^ 2 / mMin) * ‖dF k i‖ ^ 2 := by
          have hmul_c :
              2 * (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖) *
                  (Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖) =
                2 * α * (‖dF k i‖ * ‖dx (k + 1) i - dx k i‖) := by
            calc
              2 * (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖) *
                  (Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖)
                = 2 * (Real.sqrt (mMin / 2) * Real.sqrt (2 * α ^ 2 / mMin)) *
                    (‖dF k i‖ * ‖dx (k + 1) i - dx k i‖) := by ring
              _ = 2 * α * (‖dF k i‖ * ‖dx (k + 1) i - dx k i‖) := by rw [hcross]
          have hsq_nonneg :
              (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖) ^ 2 +
                  (Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖) ^ 2 -
                2 * (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖) *
                  (Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖) =
              (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖ -
                Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖) ^ 2 := by ring
          have hle_ab :
              2 * (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖) *
                  (Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖) ≤
                (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖) ^ 2 +
                  (Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖) ^ 2 := by
            linarith only [hsq_nonneg, sq_nonneg (Real.sqrt (mMin / 2) * ‖dx (k + 1) i - dx k i‖ -
              Real.sqrt (2 * α ^ 2 / mMin) * ‖dF k i‖)]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            hmul_c] at hle_ab
          exact hle_ab
        linarith only [hsq', mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * α)]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [neg_mul] using h1 i
    have hsplit_inner : ∑ i : V, ⟪dF k i, dx (k + 1) i⟫_ℝ =
        (∑ i : V, ⟪dF k i, dx k i⟫_ℝ) + ∑ i : V, ⟪dF k i, dx (k + 1) i - dx k i⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_add_right]
      congr 1; abel
    have hM_diff := (hM_quad (dx (k + 1) - dx k)).1
    have hF_coeff : α / ((L : ℝ) + μ) ≤ 2 * α / ((L : ℝ) + μ) - 2 * α ^ 2 / mMin := by
      have h1 : 2 * α ^ 2 / mMin ≤ α / ((L : ℝ) + μ) := by
        rw [div_le_div_iff₀ hmMin hLp_pos]
        nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + μ))).mp hα_ub]
      have htwo : 2 * α / ((L : ℝ) + μ) = 2 * (α / ((L : ℝ) + μ)) := by ring
      linarith only [h1, htwo]
    have hstep1 :
        (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ) + (∑ i : V, ‖dq (k + 1) i‖ ^ 2) +
          (mMin / 2) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 +
          2 * α * μ * (L : ℝ) / ((L : ℝ) + μ) * ∑ i : V, ‖dx k i‖ ^ 2 +
          α / ((L : ℝ) + μ) * ∑ i : V, ‖dF k i‖ ^ 2 ≤
        (∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ) + ∑ i : V, ‖dq k i‖ ^ 2 := by
      have hdq_diff_nn : 0 ≤ ∑ i : V, ‖dq (k + 1) i - dq k i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hF_nn : 0 ≤ ∑ i : V, ‖dF k i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hF_mul := mul_le_mul_of_nonneg_right hF_coeff hF_nn
      rw [sub_mul] at hF_mul
      rw [hsplit_inner, mul_add] at hdescent_id
      have hM_diff' : mMin * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 ≤
          ∑ i : V, ⟪dx (k + 1) i - dx k i, mixVec M (dx (k + 1) - dx k) i⟫_ℝ := hM_diff
      linarith only [hdescent_id, hsec_scaled, hyoung_cross, hM_diff', hF_mul, hdq_diff_nn]
    have hq_lb : sMin * ∑ i : V, ‖dq (k + 1) i‖ ^ 2 ≤
        2 * mMax ^ 2 * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 +
          2 * α ^ 2 * ∑ i : V, ‖dF k i‖ ^ 2 := by
      have hsum_dq : ∑ i : V, dq (k + 1) i = 0 := by
        simp only [dq, Finset.sum_sub_distrib, hq_sum (k + 1), hqStar_sum, sub_zero]
      have hS_bd := hS_lb (dq (k + 1)) hsum_dq
      have hS_eq : ∑ i : V, ‖mixVec S (dq (k + 1)) i‖ ^ 2 =
          ∑ i : V, ‖mixVec M (dx (k + 1) - dx k) i + α • dF k i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : mixVec S (dq (k + 1)) i =
            -(mixVec M (dx (k + 1) - dx k) i + α • dF k i) := by
          have h := heq_x i
          rw [← sub_eq_zero] at h ⊢
          rw [← h]
          abel
        rw [heq, norm_neg]
      have hS_ub : ∑ i : V, ‖mixVec M (dx (k + 1) - dx k) i + α • dF k i‖ ^ 2 ≤
          2 * ∑ i : V, ‖mixVec M (dx (k + 1) - dx k) i‖ ^ 2 +
            2 * α ^ 2 * ∑ i : V, ‖dF k i‖ ^ 2 := by
        have h1 : ∀ i : V,
            ‖mixVec M (dx (k + 1) - dx k) i + α • dF k i‖ ^ 2 ≤
              2 * ‖mixVec M (dx (k + 1) - dx k) i‖ ^ 2 +
                2 * α ^ 2 * ‖dF k i‖ ^ 2 := fun i ↦ by
          have hy := young_add_sq (mixVec M (dx (k + 1) - dx k) i) (α • dF k i)
            one_pos
          rw [inv_one, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at hy
          linarith only [hy]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ h1 i
      have hM_sq := (hM_quad (dx (k + 1) - dx k)).2.1
      have hdx_eq : ∑ i : V, ‖(dx (k + 1) - dx k) i‖ ^ 2 = ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 :=
        rfl
      rw [hdx_eq] at hM_sq
      linarith only [hS_bd, hS_eq, hS_ub, hM_sq]
    let θ := mMin / (4 * mMax ^ 2)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_scaled : cQ * ∑ i : V, ‖dq (k + 1) i‖ ^ 2 ≤
        (mMin / 2) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 +
          (α / ((L : ℝ) + μ)) * ∑ i : V, ‖dF k i‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hq_lb hθ_pos.le
      have hcQ_eq : θ * sMin = cQ := by dsimp [θ, cQ]; ring
      have hc1 : θ * (2 * mMax ^ 2) = mMin / 2 := by
        dsimp [θ]; field_simp [hmMax.ne']; ring
      have hc2 : θ * (2 * α ^ 2) ≤ α / ((L : ℝ) + μ) := by
        have h1 : mMin / (2 * mMax ^ 2) * α ^ 2 ≤
            (mMin / (2 * mMax ^ 2)) * (mMin / (2 * ((L : ℝ) + μ))) * α := by
          have hsq : α ^ 2 ≤ (mMin / (2 * ((L : ℝ) + μ))) * α := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hα_ub hα_pos.le
          have hmul1 := mul_le_mul_of_nonneg_left hsq
            (div_nonneg hmMin.le (by positivity : 0 ≤ 2 * mMax ^ 2))
          linarith only [hmul1]
        have h2 : mMin ^ 2 ≤ 4 * mMax ^ 2 := by
          have hsq_m : mMin ^ 2 ≤ mMax ^ 2 := pow_le_pow_left₀ hmMin.le hm_le 2
          linarith only [hsq_m, sq_nonneg mMax]
        have h3 : (mMin / (2 * mMax ^ 2)) * (mMin / (2 * ((L : ℝ) + μ))) * α ≤
            α / ((L : ℝ) + μ) := by
          have heq_m : (mMin / (2 * mMax ^ 2)) * (mMin / (2 * ((L : ℝ) + μ))) * α =
              (mMin ^ 2 / (4 * mMax ^ 2)) * (α / ((L : ℝ) + μ)) := by
            field_simp [hmMax.ne', hLp_pos.ne']
            ring
          rw [heq_m]
          exact mul_le_of_le_one_left (div_nonneg hα_pos.le hLp_pos.le)
            ((div_le_one (by positivity)).mpr h2)
        have hθ_eq : θ * (2 * α ^ 2) = mMin / (2 * mMax ^ 2) * α ^ 2 := by
          dsimp [θ]; ring
        linarith only [h1, h3, hθ_eq]
      have hF_nn : 0 ≤ ∑ i : V, ‖dF k i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hmul_lhs :
          θ * (sMin * ∑ i : V, ‖dq (k + 1) i‖ ^ 2) = cQ * ∑ i : V, ‖dq (k + 1) i‖ ^ 2 := by
        rw [← mul_assoc, hcQ_eq]
      have hmul_rhs :
          θ * (2 * mMax ^ 2 * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 +
            2 * α ^ 2 * ∑ i : V, ‖dF k i‖ ^ 2) =
          (θ * (2 * mMax ^ 2)) * ∑ i : V, ‖dx (k + 1) i - dx k i‖ ^ 2 +
            (θ * (2 * α ^ 2)) * ∑ i : V, ‖dF k i‖ ^ 2 := by ring
      rw [hmul_lhs, hmul_rhs, hc1] at hmul
      linarith only [hmul, mul_le_mul_of_nonneg_right hc2 hF_nn]
    have hx_quad : cX * ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ ≤
        2 * α * μ * (L : ℝ) / ((L : ℝ) + μ) * ∑ i : V, ‖dx k i‖ ^ 2 := by
      have hbd := (hM_quad (dx k)).2.2
      have hmul := mul_le_mul_of_nonneg_left hbd hcX_pos.le
      have hcX_eq : cX * mMax = 2 * α * μ * (L : ℝ) / ((L : ℝ) + μ) := by
        dsimp [cX]; field_simp [hmMax.ne', hLp_pos.ne']
      rw [← mul_assoc, hcX_eq] at hmul
      exact hmul
    have hV_step : Vlyap (k + 1) ≤ (1 - cX) * ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ +
        ∑ i : V, ‖dq k i‖ ^ 2 := by
      dsimp only [Vlyap]
      linarith only [hstep1, hθ_scaled, hx_quad]
    have h1_r_x : 1 - cX ≤ 1 - r := by linarith only [min_le_left cX (cQ / (1 + cQ))]
    have h1_r_q : 1 ≤ (1 - r) * (1 + cQ) := by
      have hr2 : r ≤ cQ / (1 + cQ) := min_le_right _ _
      have hpos : (0 : ℝ) < 1 + cQ := by linarith only [hcQ_pos]
      have h1 : r * (1 + cQ) ≤ cQ := (le_div_iff₀ hpos).mp hr2
      linarith only [h1]
    have hM_nn : 0 ≤ ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ := by
      have hnn := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖dx k i‖
      linarith [(hM_quad (dx k)).1, mul_nonneg hmMin.le hnn]
    have hq_nn : 0 ≤ ∑ i : V, ‖dq k i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    dsimp only [Vlyap]
    calc
      (∑ i : V, ⟪dx (k + 1) i, mixVec M (dx (k + 1)) i⟫_ℝ) + (1 + cQ) * ∑ i : V, ‖dq (k + 1) i‖ ^ 2
        ≤ (1 - cX) * ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ + ∑ i : V, ‖dq k i‖ ^ 2 := hV_step
      _ ≤ (1 - r) * ∑ i : V, ⟪dx k i, mixVec M (dx k) i⟫_ℝ +
            ((1 - r) * (1 + cQ)) * ∑ i : V, ‖dq k i‖ ^ 2 := by
          exact add_le_add (mul_le_mul_of_nonneg_right h1_r_x hM_nn)
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_r_q hq_nn)
      _ = (1 - r) * Vlyap k := by dsimp only [Vlyap]; ring
  have hpow : ∀ k : ℕ, Vlyap k ≤ (1 - r) ^ k * Vlyap 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          Vlyap (k + 1) ≤ (1 - r) * Vlyap k := hrec k
          _ ≤ (1 - r) * ((1 - r) ^ k * Vlyap 0) :=
              mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr_le)
          _ = (1 - r) ^ (k + 1) * Vlyap 0 := by rw [pow_succ']; ring
  intro k
  have hM_lb := (hM_quad (dx k)).1
  have hq_nn : 0 ≤ (1 + cQ) * ∑ i : V, ‖dq k i‖ ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hle_V : mMin * ∑ i : V, ‖dx k i‖ ^ 2 ≤ Vlyap k := by dsimp only [Vlyap]; linarith
  have hfin := mul_le_mul_of_nonneg_left (hle_V.trans (hpow k)) (inv_pos.mpr hmMin).le
  rw [← mul_assoc, inv_mul_cancel₀ hmMin.ne', one_mul] at hfin
  calc
    ∑ i : V, ‖x k i - xStar‖ ^ 2 = ∑ i : V, ‖dx k i‖ ^ 2 := rfl
    _ ≤ mMin⁻¹ * ((1 - r) ^ k * Vlyap 0) := hfin
    _ = (1 - r) ^ k * (mMin⁻¹ * Vlyap 0) := by ring

end SpectralPrimalDual

end

end OptimizationDynamics.Distributed
