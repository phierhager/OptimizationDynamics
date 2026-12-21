/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosityIshii

/-! # Parabolic Viscosity Comparison without Ishii Assumption (`16.12`)

Proves `multi_viscosity_comparison_semiconvex` (`[crandallishii1992]`, Theorem 8.2) on
`MultiState d = EuclideanSpace ℝ (Fin d)` directly from `multi_parabolic_ishii_semiconvex_doubled`
(built from `jensen_lemma_pos_measure` and `alexandrov_twice_diff_ae`) with **no
`HasParabolicIshii` hypothesis**.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section ParabolicIshiiAndComparison

variable {d : ℕ}

/-- Pack `(t, x) ∈ ℝ × MultiState d` into `MultiState (1 + d)`. -/
def packTimeSpace (t : ℝ) (x : MultiState d) : MultiState (1 + d) :=
  (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm (Fin.addCases (fun _ ↦ t) (fun i ↦ x i))

/-- Extract the time coordinate from `MultiState (1 + d)`. -/
def unpackTime (z : MultiState (1 + d)) : ℝ := z 0

/-- Extract the spatial coordinate from `MultiState (1 + d)`. -/
def unpackSpace (z : MultiState (1 + d)) : MultiState d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ z (Fin.natAdd 1 i))

@[simp] lemma unpackTime_packTimeSpace (t : ℝ) (x : MultiState d) :
    unpackTime (packTimeSpace t x) = t := by
  change (packTimeSpace t x) (Fin.castAdd d 0) = t
  simp [packTimeSpace]

@[simp] lemma unpackSpace_packTimeSpace (t : ℝ) (x : MultiState d) :
    unpackSpace (packTimeSpace t x) = x := by
  ext i; simp [unpackSpace, packTimeSpace]

lemma packTimeSpace_sub (t₁ t₂ : ℝ) (x₁ x₂ : MultiState d) :
    packTimeSpace t₁ x₁ - packTimeSpace t₂ x₂ = packTimeSpace (t₁ - t₂) (x₁ - x₂) := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [packTimeSpace]

lemma norm_sq_packTimeSpace (t : ℝ) (x : MultiState d) :
    ‖packTimeSpace t x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, packTimeSpace, euclEquiv_symm_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_one, Fin.addCases_left, Fin.addCases_right]

lemma inner_packTimeSpace (t₁ t₂ : ℝ) (x₁ x₂ : MultiState d) :
    ⟪packTimeSpace t₁ x₁, packTimeSpace t₂ x₂⟫_ℝ = t₁ * t₂ + ⟪x₁, x₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, packTimeSpace,
    euclEquiv_symm_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_one, Fin.addCases_left, Fin.addCases_right]
  ring

private lemma sub_inv_time_semiconvex {d : ℕ} {C δ c₀ : ℝ}
    (hδ : 0 < δ) (hc₀_pos : 0 < c₀)
    {u : ℝ → MultiState d → ℝ} {S : Set (MultiState (1 + d))} (hSc : Convex ℝ S)
    (hrepack : ∀ z : MultiState (1 + d), packTimeSpace (unpackTime z) (unpackSpace z) = z)
    (hlo : ∀ z ∈ S, c₀ ≤ unpackTime z)
    (hu_sc : IsSemiconvexOn C univ (fun z ↦ u (unpackTime z) (unpackSpace z))) :
    IsSemiconvexOn (C + 2 * δ / c₀ ^ 3) S
      (fun z ↦ u (unpackTime z) (unpackSpace z) - δ / unpackTime z) := by
  let K_inv : ℝ := 2 * δ / c₀ ^ 3
  have hK_inv_pos : 0 < K_inv := by dsimp [K_inv]; positivity
  refine ⟨hSc, fun z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  set t₁ := unpackTime z₁; set t₂ := unpackTime z₂; set t := a₁ * t₁ + a₂ * t₂
  have ht1_lo : c₀ ≤ t₁ := hlo z₁ hz₁
  have ht2_lo : c₀ ≤ t₂ := hlo z₂ hz₂
  have ht_lo : c₀ ≤ t := by
    calc c₀ = (a₁ + a₂) * c₀ := by rw [hab, one_mul]
      _ = a₁ * c₀ + a₂ * c₀ := by ring
      _ ≤ a₁ * t₁ + a₂ * t₂ := add_le_add (mul_le_mul_of_nonneg_left ht1_lo ha₁)
          (mul_le_mul_of_nonneg_left ht2_lo ha₂)
  have ht1 : 0 < t₁ := hc₀_pos.trans_le ht1_lo
  have ht2 : 0 < t₂ := hc₀_pos.trans_le ht2_lo
  have ht_pos : 0 < t := hc₀_pos.trans_le ht_lo
  have hlin_t : unpackTime (a₁ • z₁ + a₂ • z₂) = t := by simp [unpackTime, t, t₁, t₂]
  have hinv_sc : -(δ / t) + K_inv / 2 * t ^ 2 ≤
      a₁ * (-(δ / t₁) + K_inv / 2 * t₁ ^ 2) + a₂ * (-(δ / t₂) + K_inv / 2 * t₂ ^ 2) := by
    have hid : a₁ * (-(δ / t₁) + K_inv / 2 * t₁ ^ 2) + a₂ * (-(δ / t₂) + K_inv / 2 * t₂ ^ 2) -
        (-(δ / t) + K_inv / 2 * t ^ 2) =
        δ * a₁ * a₂ * (t₁ - t₂) ^ 2 * (1 / c₀ ^ 3 - 1 / (t * t₁ * t₂)) := by
      have h1 : a₁ ^ 2 = a₁ - a₁ * a₂ := by nlinarith
      have h2 : a₂ ^ 2 = a₂ - a₁ * a₂ := by nlinarith
      have ht_sq : a₁ * t₁ ^ 2 + a₂ * t₂ ^ 2 - t ^ 2 = a₁ * a₂ * (t₁ - t₂) ^ 2 := by
        dsimp only [t]; nlinarith
      have ht_inv : δ / t - a₁ * (δ / t₁) - a₂ * (δ / t₂) =
          -(δ * a₁ * a₂ * (t₁ - t₂) ^ 2 / (t * t₁ * t₂)) := by
        field_simp [ht_pos.ne', ht1.ne', ht2.ne']
        have : t₁ * t₂ - a₁ * t * t₂ - a₂ * t * t₁ = -(a₁ * a₂ * (t₁ - t₂) ^ 2) := by
          dsimp only [t]; nlinarith
        nlinarith
      have hK_eq : K_inv / 2 = δ / c₀ ^ 3 := by dsimp [K_inv]; ring
      rw [hK_eq]
      calc a₁ * (-(δ / t₁) + δ / c₀ ^ 3 * t₁ ^ 2) + a₂ * (-(δ / t₂) + δ / c₀ ^ 3 * t₂ ^ 2) -
            (-(δ / t) + δ / c₀ ^ 3 * t ^ 2)
          = (δ / c₀ ^ 3) * (a₁ * t₁ ^ 2 + a₂ * t₂ ^ 2 - t ^ 2) +
            (δ / t - a₁ * (δ / t₁) - a₂ * (δ / t₂)) := by ring
        _ = (δ / c₀ ^ 3) * (a₁ * a₂ * (t₁ - t₂) ^ 2) -
            δ * a₁ * a₂ * (t₁ - t₂) ^ 2 / (t * t₁ * t₂) := by rw [ht_sq, ht_inv]; ring
        _ = δ * a₁ * a₂ * (t₁ - t₂) ^ 2 * (1 / c₀ ^ 3 - 1 / (t * t₁ * t₂)) := by ring
    have hc3 : c₀ ^ 3 ≤ t * t₁ * t₂ := by
      calc c₀ ^ 3 = c₀ * c₀ * c₀ := by ring
        _ ≤ t * t₁ * t₂ := mul_le_mul (mul_le_mul ht_lo ht1_lo hc₀_pos.le ht_pos.le)
            ht2_lo hc₀_pos.le (mul_nonneg ht_pos.le ht1.le)
    have hdiff_nn : 0 ≤ 1 / c₀ ^ 3 - 1 / (t * t₁ * t₂) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hc3)
    have hrhs_nn : 0 ≤ δ * a₁ * a₂ * (t₁ - t₂) ^ 2 * (1 / c₀ ^ 3 - 1 / (t * t₁ * t₂)) := by
      positivity
    linarith
  have hsp_conv : K_inv / 2 * (‖a₁ • z₁ + a₂ • z₂‖ ^ 2 - t ^ 2) ≤
      a₁ * (K_inv / 2 * (‖z₁‖ ^ 2 - t₁ ^ 2)) + a₂ * (K_inv / 2 * (‖z₂‖ ^ 2 - t₂ ^ 2)) := by
    have hlin_s : unpackSpace (a₁ • z₁ + a₂ • z₂) =
        a₁ • unpackSpace z₁ + a₂ • unpackSpace z₂ := by ext i; simp [unpackSpace]
    have hq : ‖a₁ • unpackSpace z₁ + a₂ • unpackSpace z₂‖ ^ 2 ≤
        a₁ * ‖unpackSpace z₁‖ ^ 2 + a₂ * ‖unpackSpace z₂‖ ^ 2 := by
      have h1 : a₁ ^ 2 = a₁ - a₁ * a₂ := by nlinarith
      have h2 : a₂ ^ 2 = a₂ - a₁ * a₂ := by nlinarith
      have hsp : ‖a₁ • unpackSpace z₁ + a₂ • unpackSpace z₂‖ ^ 2 =
          a₁ * ‖unpackSpace z₁‖ ^ 2 + a₂ * ‖unpackSpace z₂‖ ^ 2 -
            a₁ * a₂ * ‖unpackSpace z₁ - unpackSpace z₂‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, mul_pow, mul_pow, h1, h2]; ring
      linarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg ‖unpackSpace z₁ - unpackSpace z₂‖)]
    have h1 : ‖z₁‖ ^ 2 - t₁ ^ 2 = ‖unpackSpace z₁‖ ^ 2 := by
      have h := norm_sq_packTimeSpace t₁ (unpackSpace z₁); rw [hrepack z₁] at h; linarith
    have h2 : ‖z₂‖ ^ 2 - t₂ ^ 2 = ‖unpackSpace z₂‖ ^ 2 := by
      have h := norm_sq_packTimeSpace t₂ (unpackSpace z₂); rw [hrepack z₂] at h; linarith
    have h3 : ‖a₁ • z₁ + a₂ • z₂‖ ^ 2 - t ^ 2 = ‖unpackSpace (a₁ • z₁ + a₂ • z₂)‖ ^ 2 := by
      have h := norm_sq_packTimeSpace (unpackTime (a₁ • z₁ + a₂ • z₂))
        (unpackSpace (a₁ • z₁ + a₂ • z₂))
      rw [hrepack, hlin_t] at h; linarith
    rw [h1, h2, h3, hlin_s]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ K_inv / 2)]
  have hcv_u := hu_sc.2 (mem_univ z₁) (mem_univ z₂) ha₁ ha₂ hab
  simp only [smul_eq_mul] at hcv_u ⊢
  rw [hlin_t] at hcv_u ⊢
  linarith [hcv_u, hinv_sc, hsp_conv]

/-- **16.12 Parabolic Crandall–Ishii lemma (doubled space-time, semiconvex/semiconcave pair)**
(`[crandallishii1992]`, Theorem 8.3).
Suppose `u` is `C`-semiconvex and `v` is `C`-semiconcave (i.e. `-v` is `C`-semiconvex) in
space-time `(t, x) ∈ MultiState (1 + d)`. For any `α, β, δ > 0`, if `(tstar, xstar, sstar, ystar)`
with `tstar, sstar ∈ Ioo 0 T` and `xstar, ystar ∈ ball 0 R` maximizes
`u t x - v s y - (α / 2) * ‖x - y‖² - (β / 2) * (t - s)² - δ / t` on
`(Ioc 0 T ×ˢ closedBall 0 R) × (Ioc 0 T ×ˢ closedBall 0 R)`, then there exist `a, b ∈ ℝ` and
symmetric `d × d` matrices `X, Y` such that:
1. `(a, α • (xstar - ystar), X) ∈ 𝒫̄^{2,+}_Q u(tstar, xstar)`,
2. `(b, α • (xstar - ystar), Y) ∈ 𝒫̄^{2,-}_Q v(sstar, ystar)`,
3. `a - b = -(δ / tstar²)`,
4. `IsCrandallIshiiMatrixIneq α X Y`.

Proved directly from `jensen_alexandrov_coupled_pair` on `MultiState (1 + d)` (built from
`jensen_lemma_pos_measure` and `alexandrov_twice_diff_ae`) and
`parabolic_superjet_of_spacetime_taylor`. This differs from [crandallishii1992] (Theorem 8.3) by
stating the theorem for coupled semiconvex pairs `(u, -v)` with the explicit time barrier
`-δ / t` (handled via `C_tot = C + 2 * δ / (tstar / 2) ^ 3`) directly on `MultiState (1 + d)`. -/
@[main_result, cite crandallishii1992 "Theorem 8.3, Parabolic Crandall-Ishii lemma"
  (relation := adapted)]
theorem multi_parabolic_ishii_semiconvex_doubled {T R C α β δ : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    {u v : ℝ → MultiState d → ℝ}
    {tstar sstar : ℝ} {xstar ystar : MultiState d}
    (ht : tstar ∈ Ioo 0 T) (hs : sstar ∈ Ioo 0 T)
    (hx : xstar ∈ ball (0 : MultiState d) R)
    (hy : ystar ∈ ball (0 : MultiState d) R)
    (hu_sc : IsSemiconvexOn C (univ : Set (MultiState (1 + d)))
      (fun z ↦ u (unpackTime z) (unpackSpace z)))
    (hv_sc : IsSemiconvexOn C (univ : Set (MultiState (1 + d)))
      (fun z ↦ -v (unpackTime z) (unpackSpace z)))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hmax : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ closedBall (0 : MultiState d) R,
      ∀ s ∈ Ioc (0 : ℝ) T, ∀ y ∈ closedBall (0 : MultiState d) R,
      u t x - v s y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 - (β / 2 : ℝ) * (t - s) ^ 2 - δ / t ≤
        u tstar xstar - v sstar ystar - (α / 2 : ℝ) * ‖xstar - ystar‖ ^ 2 -
          (β / 2 : ℝ) * (tstar - sstar) ^ 2 - δ / tstar) :
    let Q := Icc (0 : ℝ) T ×ˢ closedBall (0 : MultiState d) R
    ∃ (a b : ℝ) (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsMultiParabolicSuperjetClosure Q u tstar xstar a (α • (xstar - ystar)) X ∧
      IsMultiParabolicSubjetClosure Q v sstar ystar b (α • (xstar - ystar)) Y ∧
      a - b = -(δ / tstar ^ 2) ∧
      IsCrandallIshiiMatrixIneq α X Y := by
  intro Q
  let z₁star : MultiState (1 + d) := packTimeSpace tstar xstar
  let z₂star : MultiState (1 + d) := packTimeSpace sstar ystar
  -- Coupling matrix `A = diag(β, α I)` on `MultiState (1 + d)`.
  let A : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ :=
    Matrix.of fun r c ↦ if r = c then (if r = 0 then β else α) else 0
  have hAs : A.IsSymm := by
    ext r c; by_cases h : r = c
    · subst h; simp [A]
    · have h' : c ≠ r := Ne.symm h; simp [A, h, h']
  have hA_quad : ∀ z : MultiState (1 + d),
      matQuad A z = β * (unpackTime z) ^ 2 + α * ‖unpackSpace z‖ ^ 2 := fun z ↦ by
    simp only [matQuad, A, Matrix.of_apply, unpackTime, unpackSpace,
      EuclideanSpace.real_norm_sq_eq, euclEquiv_symm_apply]
    rw [Fin.sum_univ_add]
    have h0 : ∑ i : Fin 1, ∑ c : Fin (1 + d),
        (if Fin.castAdd d i = c then if Fin.castAdd d i = 0 then β else α else 0) *
          z c * z (Fin.castAdd d i) = β * z 0 ^ 2 := by
      simp only [Fin.sum_univ_one, ↓reduceIte, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      change (if (0 : Fin (1 + d)) = 0 then β else α) * z 0 * z 0 = β * z 0 ^ 2
      simp only [↓reduceIte]; ring
    rw [h0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + d)) := fun hk ↦ by
      have := congrArg Fin.val hk; simp at this
    simp only [hne, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    ring
  have hA_psd : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hAs, fun v ↦ ?_⟩
    let ξ : MultiState (1 + d) := (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm v
    have hnn : 0 ≤ matQuad A ξ := by rw [hA_quad]; positivity
    convert hnn using 1
    simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, ξ,
      euclEquiv_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Radius `r > 0` keeping both cylinders strictly inside `Ioo 0 T ×ˢ ball 0 R`.
  let r : ℝ := min (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
    (min (R - ‖xstar‖) (R - ‖ystar‖)) / 2
  have hr : 0 < r := by
    have h1 : 0 < tstar / 2 := half_pos ht.1
    have h2 : 0 < T - tstar := sub_pos.mpr ht.2
    have h3 : 0 < sstar := hs.1
    have h4 : 0 < T - sstar := sub_pos.mpr hs.2
    have h5 : 0 < R - ‖xstar‖ := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hx)
    have h6 : 0 < R - ‖ystar‖ := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hy)
    dsimp [r]; positivity
  have hrepack : ∀ z : MultiState (1 + d), packTimeSpace (unpackTime z) (unpackSpace z) = z :=
    fun z ↦ by
      ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · change (packTimeSpace (unpackTime z) (unpackSpace z)) (Fin.castAdd d a) =
          z (Fin.castAdd d a)
        rw [Fin.eq_zero a]; rfl
      · change (packTimeSpace (unpackTime z) (unpackSpace z)) (Fin.natAdd 1 b) =
          z (Fin.natAdd 1 b)
        simp [packTimeSpace, unpackSpace]
  have hmem_Q1 : ∀ z ∈ closedBall z₁star r,
      tstar / 2 ≤ unpackTime z ∧ (unpackTime z, unpackSpace z) ∈ Q := fun z hz ↦ by
    have hd : (unpackTime z - tstar) ^ 2 + ‖unpackSpace z - xstar‖ ^ 2 ≤ r ^ 2 := by
      have h1 : ‖z - z₁star‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 := norm_sq_packTimeSpace (unpackTime z - tstar) (unpackSpace z - xstar)
      have heq : packTimeSpace (unpackTime z - tstar) (unpackSpace z - xstar) = z - z₁star := by
        rw [← packTimeSpace_sub, hrepack]
      rw [heq] at h2; nlinarith [norm_nonneg (z - z₁star)]
    have htb : |unpackTime z - tstar| ≤ r := by
      have hsq : |unpackTime z - tstar| ^ 2 ≤ r ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg ‖unpackSpace z - xstar‖]
      nlinarith [abs_nonneg (unpackTime z - tstar), hr]
    have hxb : ‖unpackSpace z - xstar‖ ≤ r := by
      nlinarith [sq_nonneg (unpackTime z - tstar), norm_nonneg (unpackSpace z - xstar)]
    have hr1 : r ≤ tstar / 4 := by
      dsimp [r]
      linarith [min_le_left (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
          (min (R - ‖xstar‖) (R - ‖ystar‖)),
        min_le_left (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)),
        min_le_left (tstar / 2) (T - tstar)]
    have hr2 : r ≤ (T - tstar) / 2 := by
      dsimp [r]
      linarith [min_le_left (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
          (min (R - ‖xstar‖) (R - ‖ystar‖)),
        min_le_left (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)),
        min_le_right (tstar / 2) (T - tstar)]
    have hr3 : r ≤ (R - ‖xstar‖) / 2 := by
      dsimp [r]
      linarith [min_le_right (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
          (min (R - ‖xstar‖) (R - ‖ystar‖)),
        min_le_left (R - ‖xstar‖) (R - ‖ystar‖)]
    rw [abs_le] at htb
    refine ⟨by linarith [ht.1], ⟨by linarith [ht.1], by linarith⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have := norm_add_le xstar (unpackSpace z - xstar); rw [add_sub_cancel] at this; linarith
  have hmem_Q2 : ∀ z ∈ closedBall z₂star r,
      0 < unpackTime z ∧ (unpackTime z, unpackSpace z) ∈ Q := fun z hz ↦ by
    have hd : (unpackTime z - sstar) ^ 2 + ‖unpackSpace z - ystar‖ ^ 2 ≤ r ^ 2 := by
      have h1 : ‖z - z₂star‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 := norm_sq_packTimeSpace (unpackTime z - sstar) (unpackSpace z - ystar)
      have heq : packTimeSpace (unpackTime z - sstar) (unpackSpace z - ystar) = z - z₂star := by
        rw [← packTimeSpace_sub, hrepack]
      rw [heq] at h2; nlinarith [norm_nonneg (z - z₂star)]
    have htb : |unpackTime z - sstar| ≤ r := by
      have hsq : |unpackTime z - sstar| ^ 2 ≤ r ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg ‖unpackSpace z - ystar‖]
      nlinarith [abs_nonneg (unpackTime z - sstar), hr]
    have hyb : ‖unpackSpace z - ystar‖ ≤ r := by
      nlinarith [sq_nonneg (unpackTime z - sstar), norm_nonneg (unpackSpace z - ystar)]
    have hr1 : r ≤ sstar / 2 := by
      dsimp [r]
      linarith [min_le_left (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
          (min (R - ‖xstar‖) (R - ‖ystar‖)),
        min_le_right (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)),
        min_le_left sstar (T - sstar)]
    have hr2 : r ≤ (T - sstar) / 2 := by
      dsimp [r]
      linarith [min_le_left (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
          (min (R - ‖xstar‖) (R - ‖ystar‖)),
        min_le_right (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)),
        min_le_right sstar (T - sstar)]
    have hr3 : r ≤ (R - ‖ystar‖) / 2 := by
      dsimp [r]
      linarith [min_le_right (min (min (tstar / 2) (T - tstar)) (min sstar (T - sstar)))
          (min (R - ‖xstar‖) (R - ‖ystar‖)),
        min_le_right (R - ‖xstar‖) (R - ‖ystar‖)]
    rw [abs_le] at htb
    refine ⟨by linarith [hs.1], ⟨by linarith [hs.1], by linarith⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have := norm_add_le ystar (unpackSpace z - ystar); rw [add_sub_cancel] at this; linarith
  -- Define `w₁(t, x) = u(t, x) - δ / t` (`(C + 2δ/(t*/2)³)`-semiconvex since `t ≥ t*/2`).
  let c₀ : ℝ := tstar / 2
  have hc₀_pos : 0 < c₀ := half_pos ht.1
  let K_inv : ℝ := 2 * δ / c₀ ^ 3
  have hK_inv_pos : 0 < K_inv := by dsimp [K_inv]; positivity
  let C_tot : ℝ := C + K_inv
  have hC_tot : 0 < C_tot := by dsimp [C_tot]; positivity
  let w₁ : MultiState (1 + d) → ℝ := fun z ↦ u (unpackTime z) (unpackSpace z) - δ / unpackTime z
  let w₂ : MultiState (1 + d) → ℝ := fun z ↦ -v (unpackTime z) (unpackSpace z)
  have hw₁_sc : IsSemiconvexOn C_tot (ball z₁star r) w₁ :=
    sub_inv_time_semiconvex hδ hc₀_pos (convex_ball z₁star r) hrepack
      (fun z hz ↦ (hmem_Q1 z (ball_subset_closedBall hz)).1) hu_sc
  have hw₂_sc : IsSemiconvexOn C_tot (ball z₂star r) w₂ := by
    refine ⟨convex_ball z₂star r, fun z₁ _ z₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
    have hcv := hv_sc.2 (mem_univ z₁) (mem_univ z₂) ha₁ ha₂ hab
    have hq : ‖a₁ • z₁ + a₂ • z₂‖ ^ 2 ≤ a₁ * ‖z₁‖ ^ 2 + a₂ * ‖z₂‖ ^ 2 := by
      have h1 : a₁ ^ 2 = a₁ - a₁ * a₂ := by nlinarith
      have h2 : a₂ ^ 2 = a₂ - a₁ * a₂ := by nlinarith
      have hsp : ‖a₁ • z₁ + a₂ • z₂‖ ^ 2 =
          a₁ * ‖z₁‖ ^ 2 + a₂ * ‖z₂‖ ^ 2 - a₁ * a₂ * ‖z₁ - z₂‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, mul_pow, mul_pow, h1, h2]; ring
      linarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg ‖z₁ - z₂‖)]
    dsimp only [w₂, C_tot]; simp only [smul_eq_mul] at hcv ⊢
    linarith [hcv, mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ K_inv / 2)]
  have ht_cont : Continuous (unpackTime (d := d)) :=
    (EuclideanSpace.proj (0 : Fin (1 + d))).continuous
  have hx_cont : Continuous (unpackSpace (d := d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (Fin.natAdd 1 i)).continuous)
  have hw₁_cont : ContinuousOn w₁ (closedBall z₁star r) := by
    have h1 := hu_cont.comp (ht_cont.prodMk hx_cont).continuousOn fun z hz ↦ (hmem_Q1 z hz).2
    have h2 : ContinuousOn (fun z : MultiState (1 + d) ↦ δ / unpackTime z)
        (closedBall z₁star r) :=
      continuousOn_const.div ht_cont.continuousOn fun z hz ↦ by
        linarith [(hmem_Q1 z hz).1, ht.1]
    exact h1.sub h2
  have hw₂_cont : ContinuousOn w₂ (closedBall z₂star r) :=
    hv_cont.neg.comp (ht_cont.prodMk hx_cont).continuousOn fun z hz ↦ (hmem_Q2 z hz).2
  have hmax_z : ∀ z₁ ∈ closedBall z₁star r, ∀ z₂ ∈ closedBall z₂star r,
      w₁ z₁ + w₂ z₂ - (1 / 2 : ℝ) * matQuad A (z₁ - z₂) ≤
        w₁ z₁star + w₂ z₂star - (1 / 2 : ℝ) * matQuad A (z₁star - z₂star) := fun z₁ hz₁ z₂ hz₂ ↦ by
    have h1 := hmem_Q1 z₁ hz₁
    have h2 := hmem_Q2 z₂ hz₂
    have hm := hmax (unpackTime z₁) ⟨by linarith [ht.1], h1.2.1.2⟩ (unpackSpace z₁) h1.2.2
      (unpackTime z₂) ⟨h2.1, h2.2.1.2⟩ (unpackSpace z₂) h2.2.2
    have hq1 : matQuad A (z₁ - z₂) =
        β * (unpackTime z₁ - unpackTime z₂) ^ 2 + α * ‖unpackSpace z₁ - unpackSpace z₂‖ ^ 2 := by
      rw [hA_quad]; congr 2
    have hq2 : matQuad A (z₁star - z₂star) = β * (tstar - sstar) ^ 2 + α * ‖xstar - ystar‖ ^ 2 := by
      rw [hA_quad, show z₁star - z₂star = packTimeSpace (tstar - sstar) (xstar - ystar) from
        packTimeSpace_sub tstar sstar xstar ystar, unpackTime_packTimeSpace,
        unpackSpace_packTimeSpace]
    rw [hq1, hq2]
    dsimp only [w₁, w₂, z₁star, z₂star]
    simp only [unpackTime_packTimeSpace, unpackSpace_packTimeSpace]
    linarith
  -- Apply `jensen_alexandrov_coupled_pair` on `MultiState (1 + d)`!
  obtain ⟨H₁, H₂, z₁s, z₂s, q₁s, q₂s, M₁s, M₂s, hH₁s, hH₂s, hz₁_b, hz₂_b, hz₁_lim, hz₂_lim,
    hq₁_lim, hq₂_lim, hM₁_t, hM₂_t, hM₁_tay, hM₂_tay, hH_le, _, _⟩ :=
    jensen_alexandrov_coupled_pair hC_tot hr hAs hA_psd hw₁_sc hw₁_cont hw₂_sc hw₂_cont hmax_z
  -- Read off the exact time slopes `a, b` and spatial gradient `p* = α (x* - y*)`.
  let a_tilde : ℝ := β * (tstar - sstar)
  let pstar : MultiState d := α • (xstar - ystar)
  have hp_tot : (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm
      (A.mulVec (WithLp.ofLp (z₁star - z₂star))) = packTimeSpace a_tilde pstar := by
    ext i
    refine Fin.addCases (fun c ↦ ?_) (fun e ↦ ?_) i
    · have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      change (A.mulVec (WithLp.ofLp (z₁star - z₂star))) (Fin.castAdd d 0) = a_tilde
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change (if (0 : Fin (1 + d)) = 0 then β else α) *
        (z₁star (Fin.castAdd d 0) - z₂star (Fin.castAdd d 0)) = β * (tstar - sstar)
      simp only [↓reduceIte, z₁star, z₂star, packTimeSpace, euclEquiv_symm_apply,
        Fin.addCases_left]
    · have hne : Fin.natAdd 1 e ≠ (0 : Fin (1 + d)) := fun hk ↦ by
        have := congrArg Fin.val hk; simp at this
      simp [A, Matrix.mulVec, dotProduct, packTimeSpace, pstar, z₁star, z₂star, hne]
  rw [hp_tot] at hq₁_lim hq₂_lim
  let a : ℝ := a_tilde - δ / tstar ^ 2
  let b : ℝ := a_tilde
  have hab_eq : a - b = -(δ / tstar ^ 2) := by dsimp [a, b]; ring
  let spBlock : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun H ↦ Matrix.of fun i j ↦ H (Fin.natAdd 1 i) (Fin.natAdd 1 j)
  let X : Matrix (Fin d) (Fin d) ℝ := spBlock H₁
  let Y : Matrix (Fin d) (Fin d) ℝ := -spBlock H₂
  have hXs : X.IsSymm := by
    ext i j; exact congrFun (congrFun hH₁s (Fin.natAdd 1 i)) (Fin.natAdd 1 j)
  have hYs : Y.IsSymm := by
    ext i j; simp only [Y, spBlock, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    exact congrArg Neg.neg (congrFun (congrFun hH₂s (Fin.natAdd 1 i)) (Fin.natAdd 1 j))
  -- Build parabolic superjets of `u` at `(t_k, x_k)` (adding back the smooth term `δ / t`!).
  have hu_jets : ∀ k, IsMultiParabolicSuperjet Q u
      (unpackTime (z₁s k)) (unpackSpace (z₁s k))
      (unpackTime (q₁s k) - δ / (unpackTime (z₁s k)) ^ 2)
      (unpackSpace (q₁s k)) (spBlock (M₁s k)) := fun k ↦ by
    let tk := unpackTime (z₁s k)
    let xk := unpackSpace (z₁s k)
    have htk_lo : tstar / 2 ≤ tk := (hmem_Q1 (z₁s k) (ball_subset_closedBall
      (ball_subset_ball (by linarith) (hz₁_b k)))).1
    have htk_pos : 0 < tk := by linarith [ht.1]
    let M₁' : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ :=
      Matrix.of fun i j ↦ M₁s k i j + if i = 0 ∧ j = 0 then 2 * δ / tk ^ 3 else 0
    have hM₁_sym : M₁'.IsSymm := by
      ext i j
      simp only [M₁', Matrix.transpose_apply, Matrix.of_apply, and_comm]
      exact congrArg (· + _) (congrFun (congrFun (hM₁_tay k).1 i) j)
    have hsp_eq : spBlock M₁' = spBlock (M₁s k) := by
      ext i j
      have hi : Fin.natAdd 1 i ≠ (0 : Fin (1 + d)) := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [M₁', spBlock, hi]
    have hq_add : ∀ Δ : MultiState (1 + d),
        matQuad M₁' Δ = matQuad (M₁s k) Δ + (2 * δ / tk ^ 3) * (Δ 0) ^ 2 := fun Δ ↦ by
      simp only [matQuad, M₁', Matrix.of_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      have hsum : ∑ i : Fin (1 + d), ∑ j : Fin (1 + d),
          (if i = 0 ∧ j = 0 then 2 * δ / tk ^ 3 else 0) * Δ j * Δ i =
          (2 * δ / tk ^ 3) * (Δ 0) ^ 2 := by
        rw [Finset.sum_eq_single (0 : Fin (1 + d))]
        · rw [Finset.sum_eq_single (0 : Fin (1 + d))]
          · simp only [and_self, ↓reduceIte, sq]; ring
          · intro j _ hj; simp [hj]
          · simp
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · simp
      exact hsum
    have htay_u : ∀ ε > 0, ∃ δ' > 0, ∀ (t' : ℝ) (y' : MultiState d),
        dist (t', y') (tk, xk) < δ' →
          let Δ : MultiState (1 + d) :=
            (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm
              (Fin.addCases (fun _ ↦ t' - tk) (fun i ↦ y' i - xk i))
          |u t' y' - (u tk xk + (unpackTime (q₁s k) - δ / tk ^ 2) * (t' - tk) +
            ⟪unpackSpace (q₁s k), y' - xk⟫_ℝ + (1 / 2 : ℝ) * matQuad M₁' Δ)| ≤
            ε * ((t' - tk) ^ 2 + ‖y' - xk‖ ^ 2) := fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, hbd⟩ := (hM₁_tay k).2 (ε / 2) (half_pos hε)
      let K_inv : ℝ := 2 * δ / tk ^ 4 + 1
      let δ₂ : ℝ := min (tk / 2) (ε / (2 * K_inv))
      have hδ₂ : 0 < δ₂ := lt_min (half_pos htk_pos) (by positivity)
      refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun t' y' hd ↦ ?_⟩
      intro Δ
      have ht_d : |t' - tk| < min (δ₁ / 2) δ₂ := (le_max_left _ _).trans_lt hd
      have hy_d : ‖y' - xk‖ < min (δ₁ / 2) δ₂ := by
        simpa [dist_eq_norm] using (le_max_right |t' - tk| (dist y' xk)).trans_lt hd
      have ht'_pos : tk / 2 ≤ t' := by
        have := (abs_lt.mp (ht_d.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
        linarith
      have hΔ_eq : Δ = packTimeSpace t' y' - z₁s k := by
        rw [← hrepack (z₁s k), packTimeSpace_sub]
        ext i; refine Fin.addCases (fun c ↦ ?_) (fun e ↦ ?_) i
        · change Δ (Fin.castAdd d c) = packTimeSpace (t' - tk) (y' - xk) (Fin.castAdd d c)
          rw [Fin.eq_zero c]; rfl
        · change Δ (Fin.natAdd 1 e) = packTimeSpace (t' - tk) (y' - xk) (Fin.natAdd 1 e)
          rfl
      have hΔ_0 : Δ 0 = t' - tk := rfl
      have hΔ_sq : ‖Δ‖ ^ 2 = (t' - tk) ^ 2 + ‖y' - xk‖ ^ 2 := by
        rw [show Δ = packTimeSpace (t' - tk) (y' - xk) by
          ext i; exact Fin.addCases (fun c ↦ by rw [Fin.eq_zero c]; rfl) (fun e ↦ rfl) i,
          norm_sq_packTimeSpace]
      have hΔ_lt : dist (packTimeSpace t' y') (z₁s k) < δ₁ := by
        rw [dist_eq_norm, ← hΔ_eq]
        have h1 : |t' - tk| < δ₁ / 2 := ht_d.trans_le (min_le_left _ _)
        have h2 : ‖y' - xk‖ < δ₁ / 2 := hy_d.trans_le (min_le_left _ _)
        have hsq : ‖Δ‖ ^ 2 < δ₁ ^ 2 := by
          rw [hΔ_sq, ← sq_abs (t' - tk)]; nlinarith [abs_nonneg (t' - tk), norm_nonneg (y' - xk)]
        nlinarith [norm_nonneg Δ]
      have hb1 := hbd (packTimeSpace t' y') hΔ_lt
      rw [← hΔ_eq, hΔ_sq] at hb1
      have hq_ip : ⟪q₁s k, Δ⟫_ℝ =
          unpackTime (q₁s k) * (t' - tk) + ⟪unpackSpace (q₁s k), y' - xk⟫_ℝ := by
        have hqt : q₁s k = packTimeSpace (unpackTime (q₁s k)) (unpackSpace (q₁s k)) :=
          (hrepack _).symm
        have hΔt : Δ = packTimeSpace (t' - tk) (y' - xk) := by
          ext i; exact Fin.addCases (fun c ↦ by rw [Fin.eq_zero c]; rfl) (fun e ↦ rfl) i
        rw [hΔt, show ⟪q₁s k, packTimeSpace (t' - tk) (y' - xk)⟫_ℝ =
          ⟪packTimeSpace (unpackTime (q₁s k)) (unpackSpace (q₁s k)),
            packTimeSpace (t' - tk) (y' - xk)⟫_ℝ from congrArg (⟪·, _⟫_ℝ) hqt,
          inner_packTimeSpace]
      rw [hq_ip] at hb1
      dsimp only [w₁] at hb1
      rw [unpackTime_packTimeSpace, unpackSpace_packTimeSpace] at hb1
      have hinv_err :
          |δ / t' - (δ / tk - (δ / tk ^ 2) * (t' - tk) + (δ / tk ^ 3) * (t' - tk) ^ 2)| ≤
          (ε / 2) * (t' - tk) ^ 2 := by
        have ht'_p : 0 < t' := by linarith
        have heq : δ / t' - (δ / tk - (δ / tk ^ 2) * (t' - tk) + (δ / tk ^ 3) * (t' - tk) ^ 2) =
            -(δ * (t' - tk) ^ 3 / (t' * tk ^ 3)) := by
          field_simp [ht'_p.ne', htk_pos.ne']; ring
        rw [heq, abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos hδ,
          abs_of_pos (by positivity : 0 < t' * tk ^ 3)]
        have hden : tk ^ 4 / 2 ≤ t' * tk ^ 3 :=
          calc tk ^ 4 / 2 = (tk / 2) * tk ^ 3 := by ring
            _ ≤ t' * tk ^ 3 := mul_le_mul_of_nonneg_right ht'_pos (by positivity)
        have h1 : δ * |t' - tk| ^ 3 / (t' * tk ^ 3) ≤
            (2 * δ / tk ^ 4) * |t' - tk| * (t' - tk) ^ 2 := by
          calc δ * |t' - tk| ^ 3 / (t' * tk ^ 3)
              ≤ δ * |t' - tk| ^ 3 / (tk ^ 4 / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = (2 * δ / tk ^ 4) * |t' - tk| * (t' - tk) ^ 2 := by
                rw [show |t' - tk| ^ 3 = |t' - tk| * |t' - tk| ^ 2 by ring, sq_abs]
                field_simp [htk_pos.ne']
        have h2 : (2 * δ / tk ^ 4) * |t' - tk| ≤ ε / 2 := by
          have ht_b : |t' - tk| ≤ ε / (2 * K_inv) :=
            ht_d.le.trans ((min_le_right _ _).trans (min_le_right _ _))
          have hm := mul_le_mul_of_nonneg_left ht_b (by positivity : 0 ≤ 2 * δ / tk ^ 4)
          have hfrac : (2 * δ / tk ^ 4) / K_inv ≤ 1 :=
            (div_le_one (by positivity)).mpr (by dsimp [K_inv]; linarith)
          calc (2 * δ / tk ^ 4) * |t' - tk|
              ≤ (2 * δ / tk ^ 4) * (ε / (2 * K_inv)) := hm
            _ = ((2 * δ / tk ^ 4) / K_inv) * (ε / 2) := by ring
            _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = ε / 2 := one_mul _
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      have hdiff : u t' y' - (u tk xk + (unpackTime (q₁s k) - δ / tk ^ 2) * (t' - tk) +
            ⟪unpackSpace (q₁s k), y' - xk⟫_ℝ + (1 / 2 : ℝ) * matQuad M₁' Δ) =
          (u t' y' - δ / t' - (u tk xk - δ / tk +
            (unpackTime (q₁s k) * (t' - tk) + ⟪unpackSpace (q₁s k), y' - xk⟫_ℝ) +
            (1 / 2 : ℝ) * matQuad (M₁s k) Δ)) +
          (δ / t' - (δ / tk - (δ / tk ^ 2) * (t' - tk) + (δ / tk ^ 3) * (t' - tk) ^ 2)) := by
        rw [hq_add, hΔ_0]; ring
      rw [hdiff]
      exact (abs_add_le _ _).trans (by
        have hle_t : (ε / 2) * (t' - tk) ^ 2 ≤ (ε / 2) * ((t' - tk) ^ 2 + ‖y' - xk‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖y' - xk‖]) (by positivity)
        linarith [hb1, hinv_err, hle_t])
    have hsup := parabolic_superjet_of_spacetime_taylor (Q := Q) (w := u) hM₁_sym htay_u
    exact hsp_eq ▸ hsup
  have hv_jets : ∀ k, IsMultiParabolicSubjet Q v
      (unpackTime (z₂s k)) (unpackSpace (z₂s k))
      (-unpackTime (q₂s k)) (-unpackSpace (q₂s k)) (-spBlock (M₂s k)) := fun k ↦ by
    let sk := unpackTime (z₂s k)
    let yk := unpackSpace (z₂s k)
    have hM₂_sym : (M₂s k).IsSymm := (hM₂_tay k).1
    have htay_nv : ∀ ε > 0, ∃ δ' > 0, ∀ (s' : ℝ) (y' : MultiState d),
        dist (s', y') (sk, yk) < δ' →
          let Δ : MultiState (1 + d) :=
            (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm
              (Fin.addCases (fun _ ↦ s' - sk) (fun i ↦ y' i - yk i))
          |-v s' y' - (-v sk yk + unpackTime (q₂s k) * (s' - sk) +
            ⟪unpackSpace (q₂s k), y' - yk⟫_ℝ + (1 / 2 : ℝ) * matQuad (M₂s k) Δ)| ≤
            ε * ((s' - sk) ^ 2 + ‖y' - yk‖ ^ 2) := fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, hbd⟩ := (hM₂_tay k).2 ε hε
      refine ⟨δ₁ / 2, half_pos hδ₁, fun s' y' hd ↦ ?_⟩
      intro Δ
      have ht_d : |s' - sk| < δ₁ / 2 := (le_max_left _ _).trans_lt hd
      have hy_d : ‖y' - yk‖ < δ₁ / 2 := by
        simpa [dist_eq_norm] using (le_max_right |s' - sk| (dist y' yk)).trans_lt hd
      have hΔ_eq : Δ = packTimeSpace s' y' - z₂s k := by
        rw [← hrepack (z₂s k), packTimeSpace_sub]
        ext i; exact Fin.addCases (fun c ↦ by rw [Fin.eq_zero c]; rfl) (fun e ↦ rfl) i
      have hΔ_sq : ‖Δ‖ ^ 2 = (s' - sk) ^ 2 + ‖y' - yk‖ ^ 2 := by
        rw [show Δ = packTimeSpace (s' - sk) (y' - yk) by
          ext i; exact Fin.addCases (fun c ↦ by rw [Fin.eq_zero c]; rfl) (fun e ↦ rfl) i,
          norm_sq_packTimeSpace]
      have hΔ_lt : dist (packTimeSpace s' y') (z₂s k) < δ₁ := by
        rw [dist_eq_norm, ← hΔ_eq]
        have hsq : ‖Δ‖ ^ 2 < δ₁ ^ 2 := by
          rw [hΔ_sq, ← sq_abs (s' - sk)]; nlinarith [abs_nonneg (s' - sk), norm_nonneg (y' - yk)]
        nlinarith [norm_nonneg Δ]
      have hb1 := hbd (packTimeSpace s' y') hΔ_lt
      rw [← hΔ_eq, hΔ_sq] at hb1
      have hq_ip : ⟪q₂s k, Δ⟫_ℝ =
          unpackTime (q₂s k) * (s' - sk) + ⟪unpackSpace (q₂s k), y' - yk⟫_ℝ := by
        have hqt : q₂s k = packTimeSpace (unpackTime (q₂s k)) (unpackSpace (q₂s k)) :=
          (hrepack _).symm
        have hΔt : Δ = packTimeSpace (s' - sk) (y' - yk) := by
          ext i; exact Fin.addCases (fun c ↦ by rw [Fin.eq_zero c]; rfl) (fun e ↦ rfl) i
        rw [hΔt, show ⟪q₂s k, packTimeSpace (s' - sk) (y' - yk)⟫_ℝ =
          ⟪packTimeSpace (unpackTime (q₂s k)) (unpackSpace (q₂s k)),
            packTimeSpace (s' - sk) (y' - yk)⟫_ℝ from congrArg (⟪·, _⟫_ℝ) hqt,
          inner_packTimeSpace]
      rw [hq_ip] at hb1
      dsimp only [w₂] at hb1
      rw [unpackTime_packTimeSpace, unpackSpace_packTimeSpace] at hb1
      have h_eq : -v s' y' - (-v sk yk + unpackTime (q₂s k) * (s' - sk) +
            ⟪unpackSpace (q₂s k), y' - yk⟫_ℝ + (1 / 2 : ℝ) * matQuad (M₂s k) Δ) =
          -v s' y' - (-v (unpackTime (z₂s k)) (unpackSpace (z₂s k)) +
            (unpackTime (q₂s k) * (s' - sk) + ⟪unpackSpace (q₂s k), y' - yk⟫_ℝ) +
            (1 / 2 : ℝ) * matQuad (M₂s k) Δ) := by dsimp [sk, yk]; ring
      rwa [h_eq]
    have hsup := parabolic_superjet_of_spacetime_taylor (Q := Q) (w := fun s y ↦ -v s y)
      hM₂_sym htay_nv
    refine ⟨hsup.1.neg, fun ε hε ↦ ?_⟩
    obtain ⟨δ', hδ', hbd⟩ := hsup.2 ε hε
    refine ⟨δ', hδ', fun s' y' hq hd ↦ ?_⟩
    have h := hbd s' y' hq hd
    have hneg_q : matQuad (-spBlock (M₂s k)) (y' - yk) = -matQuad (spBlock (M₂s k)) (y' - yk) := by
      simp [matQuad, Finset.sum_neg_distrib]
    rw [inner_neg_left, hneg_q]
    linarith
  have ht₁_lim : Tendsto (fun k ↦ unpackTime (z₁s k)) atTop (𝓝 tstar) := by
    have h := (ht_cont.tendsto z₁star).comp hz₁_lim
    rwa [show unpackTime z₁star = tstar from unpackTime_packTimeSpace tstar xstar] at h
  have hx₁_lim : Tendsto (fun k ↦ unpackSpace (z₁s k)) atTop (𝓝 xstar) := by
    have h := (hx_cont.tendsto z₁star).comp hz₁_lim
    rwa [show unpackSpace z₁star = xstar from unpackSpace_packTimeSpace tstar xstar] at h
  have ht₂_lim : Tendsto (fun k ↦ unpackTime (z₂s k)) atTop (𝓝 sstar) := by
    have h := (ht_cont.tendsto z₂star).comp hz₂_lim
    rwa [show unpackTime z₂star = sstar from unpackTime_packTimeSpace sstar ystar] at h
  have hy₂_lim : Tendsto (fun k ↦ unpackSpace (z₂s k)) atTop (𝓝 ystar) := by
    have h := (hx_cont.tendsto z₂star).comp hz₂_lim
    rwa [show unpackSpace z₂star = ystar from unpackSpace_packTimeSpace sstar ystar] at h
  have hu_val_lim : Tendsto (fun k ↦ u (unpackTime (z₁s k)) (unpackSpace (z₁s k)))
      atTop (𝓝 (u tstar xstar)) :=
    (hu_cont (tstar, xstar) ⟨⟨ht.1.le, ht.2.le⟩, ball_subset_closedBall hx⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht₁_lim.prodMk_nhds hx₁_lim)
        (Eventually.of_forall fun k ↦ (hmem_Q1 (z₁s k) (ball_subset_closedBall
          (ball_subset_ball (by linarith) (hz₁_b k)))).2))
  have hv_val_lim : Tendsto (fun k ↦ v (unpackTime (z₂s k)) (unpackSpace (z₂s k)))
      atTop (𝓝 (v sstar ystar)) :=
    (hv_cont (sstar, ystar) ⟨⟨hs.1.le, hs.2.le⟩, ball_subset_closedBall hy⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht₂_lim.prodMk_nhds hy₂_lim)
        (Eventually.of_forall fun k ↦ (hmem_Q2 (z₂s k) (ball_subset_closedBall
          (ball_subset_ball (by linarith) (hz₂_b k)))).2))
  have ha_lim : Tendsto (fun k ↦ unpackTime (q₁s k) - δ / (unpackTime (z₁s k)) ^ 2)
      atTop (𝓝 a) := by
    have hq : Tendsto (fun k ↦ unpackTime (q₁s k)) atTop (𝓝 a_tilde) := by
      have h := (ht_cont.tendsto (packTimeSpace a_tilde pstar)).comp hq₁_lim
      rwa [unpackTime_packTimeSpace] at h
    have hd : Tendsto (fun k ↦ δ / (unpackTime (z₁s k)) ^ 2) atTop (𝓝 (δ / tstar ^ 2)) :=
      tendsto_const_nhds.div (ht₁_lim.pow 2) (sq_pos_of_pos ht.1).ne'
    exact hq.sub hd
  have hb_lim : Tendsto (fun k ↦ -unpackTime (q₂s k)) atTop (𝓝 b) := by
    have hq : Tendsto (fun k ↦ unpackTime (q₂s k)) atTop (𝓝 (-a_tilde)) := by
      have h := (ht_cont.tendsto (-packTimeSpace a_tilde pstar)).comp hq₂_lim
      have heq : unpackTime (-packTimeSpace a_tilde pstar) = -a_tilde := by
        change -(packTimeSpace a_tilde pstar) (Fin.castAdd d 0) = -a_tilde
        exact congrArg (-·) (unpackTime_packTimeSpace a_tilde pstar)
      rwa [heq] at h
    simpa [b] using hq.neg
  have hp1_lim : Tendsto (fun k ↦ unpackSpace (q₁s k)) atTop (𝓝 pstar) := by
    have h := (hx_cont.tendsto (packTimeSpace a_tilde pstar)).comp hq₁_lim
    rwa [unpackSpace_packTimeSpace] at h
  have hp2_lim : Tendsto (fun k ↦ -unpackSpace (q₂s k)) atTop (𝓝 pstar) := by
    have hq : Tendsto (fun k ↦ unpackSpace (q₂s k)) atTop (𝓝 (-pstar)) := by
      have h := (hx_cont.tendsto (-packTimeSpace a_tilde pstar)).comp hq₂_lim
      have heq : unpackSpace (-packTimeSpace a_tilde pstar) = -pstar := by
        ext i; change -(packTimeSpace a_tilde pstar) (Fin.natAdd 1 i) = -pstar i
        simp [packTimeSpace]
      rwa [heq] at h
    simpa using hq.neg
  refine ⟨a, b, X, Y,
    ⟨hXs, fun k ↦ unpackTime (z₁s k), fun k ↦ unpackTime (q₁s k) - δ / (unpackTime (z₁s k)) ^ 2,
      fun k ↦ unpackSpace (z₁s k), fun k ↦ unpackSpace (q₁s k), fun k ↦ spBlock (M₁s k),
      fun k ↦ (hmem_Q1 (z₁s k) (ball_subset_closedBall
        (ball_subset_ball (by linarith) (hz₁_b k)))).2,
      hu_jets, ht₁_lim, hx₁_lim, hu_val_lim, ha_lim, hp1_lim,
      fun i j ↦ hM₁_t (Fin.natAdd 1 i) (Fin.natAdd 1 j)⟩,
    ⟨hYs, fun k ↦ unpackTime (z₂s k), fun k ↦ -unpackTime (q₂s k),
      fun k ↦ unpackSpace (z₂s k), fun k ↦ -unpackSpace (q₂s k), fun k ↦ -spBlock (M₂s k),
      fun k ↦ (hmem_Q2 (z₂s k) (ball_subset_closedBall
        (ball_subset_ball (by linarith) (hz₂_b k)))).2,
      hv_jets, ht₂_lim, hy₂_lim, hv_val_lim, hb_lim, hp2_lim,
      fun i j ↦ (hM₂_t (Fin.natAdd 1 i) (Fin.natAdd 1 j)).neg⟩,
    hab_eq, fun ξ η ↦ ?_⟩
  have h := hH_le (packTimeSpace 0 ξ) (packTimeSpace 0 η)
  rw [packTimeSpace_sub, hA_quad, unpackTime_packTimeSpace, unpackSpace_packTimeSpace] at h
  have hq_sp : ∀ (H : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ) (v : MultiState d),
      matQuad H (packTimeSpace 0 v) = matQuad (spBlock H) v := fun H v ↦ by
    simp only [matQuad, spBlock, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have h0 : ∑ i : Fin 1, ∑ c : Fin (1 + d),
        H (Fin.castAdd d i) c * packTimeSpace 0 v c * packTimeSpace 0 v (Fin.castAdd d i) =
          0 := by
      simp [packTimeSpace]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp [packTimeSpace]
  rw [hq_sp H₁ ξ, hq_sp H₂ η] at h
  have hneg_q : matQuad Y η = -matQuad (spBlock H₂) η := by
    simp [Y, matQuad, Finset.sum_neg_distrib]
  rw [hneg_q]
  nlinarith [sq_nonneg ‖ξ - η‖]

end ParabolicIshiiAndComparison

section ParabolicComparisonNoIshii

variable {d : ℕ}

private lemma parabolic_doubling_max {d : ℕ} {T R M₀ M_hi δ α t₀ t_min : ℝ}
    {x₀ : MultiState d} {u v : ℝ → MultiState d → ℝ}
    (_hδ : 0 < δ) (hα : 0 < α) (ht_min_pos : 0 < t_min) (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < T)
    (ht0_ge : t_min ≤ t₀) (hx₀ : x₀ ∈ closedBall (0 : MultiState d) R)
    (hM₀ : M₀ = u t₀ x₀ - v t₀ x₀ - δ / t₀) (hM₀_pos : 0 < M₀)
    (hM_hi : ∀ t x s y, (t, x) ∈ Icc 0 T ×ˢ closedBall (0 : MultiState d) R →
      (s, y) ∈ Icc 0 T ×ˢ closedBall (0 : MultiState d) R → u t x - v s y ≤ M_hi)
    (ht_min_eq : t_min = δ / (M_hi + 1)) (hM_hi_nn : 0 ≤ M_hi)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R)) :
    ∃ (t : ℝ) (x : MultiState d) (s : ℝ) (y : MultiState d),
      (t, x) ∈ Icc t_min T ×ˢ closedBall (0 : MultiState d) R ∧
      (s, y) ∈ Icc 0 T ×ˢ closedBall (0 : MultiState d) R ∧
      (∀ t' ∈ Ioc (0 : ℝ) T, ∀ x' ∈ closedBall (0 : MultiState d) R,
        ∀ s' ∈ Ioc (0 : ℝ) T, ∀ y' ∈ closedBall (0 : MultiState d) R,
        u t' x' - v s' y' - (α / 2 : ℝ) * ‖x' - y'‖ ^ 2 - (α / 2 : ℝ) * (t' - s') ^ 2 -
          δ / t' ≤
        u t x - v s y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 - (α / 2 : ℝ) * (t - s) ^ 2 - δ / t) ∧
      M₀ ≤ u t x - v s y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 - (α / 2 : ℝ) * (t - s) ^ 2 - δ / t := by
  let B : Set (MultiState d) := closedBall 0 R
  let Q : Set (ℝ × MultiState d) := Icc 0 T ×ˢ B
  let Q' : Set (ℝ × MultiState d) := Icc t_min T ×ˢ B
  have hQ'c : IsCompact Q' := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hQ'_sub : Q' ⊆ Q := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨⟨ht_min_pos.le.trans ht.1, ht.2⟩, hx⟩
  let Φ : (ℝ × MultiState d) × (ℝ × MultiState d) → ℝ := fun p ↦
    u p.1.1 p.1.2 - v p.2.1 p.2.2 - (α / 2 : ℝ) * ‖p.1.2 - p.2.2‖ ^ 2 -
      (α / 2 : ℝ) * (p.1.1 - p.2.1) ^ 2 - δ / p.1.1
  have hΦ_cont : ContinuousOn Φ (Q' ×ˢ Q) := by
    have hc1 : ContinuousOn (fun p : (ℝ × MultiState d) × (ℝ × MultiState d) ↦ u p.1.1 p.1.2)
        (Q' ×ˢ Q) := hu_cont.comp continuous_fst.continuousOn fun _ h ↦ hQ'_sub h.1
    have hc2 : ContinuousOn (fun p : (ℝ × MultiState d) × (ℝ × MultiState d) ↦ v p.2.1 p.2.2)
        (Q' ×ˢ Q) := hv_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2
    have hc3 : Continuous (fun p : (ℝ × MultiState d) × (ℝ × MultiState d) ↦
        (α / 2 : ℝ) * ‖p.1.2 - p.2.2‖ ^ 2) :=
      continuous_const.mul ((continuous_fst.snd.sub continuous_snd.snd).norm.pow 2)
    have hc4 : Continuous (fun p : (ℝ × MultiState d) × (ℝ × MultiState d) ↦
        (α / 2 : ℝ) * (p.1.1 - p.2.1) ^ 2) :=
      continuous_const.mul ((continuous_fst.fst.sub continuous_snd.fst).pow 2)
    have hc5 : ContinuousOn (fun p : (ℝ × MultiState d) × (ℝ × MultiState d) ↦ δ / p.1.1)
        (Q' ×ˢ Q) :=
      continuousOn_const.div continuous_fst.fst.continuousOn fun p hp ↦
        (ht_min_pos.trans_le hp.1.1.1).ne'
    exact (((hc1.sub hc2).sub hc3.continuousOn).sub hc4.continuousOn).sub hc5
  have hpt0 : ((t₀, x₀), (t₀, x₀)) ∈ Q' ×ˢ Q :=
    ⟨⟨⟨ht0_ge, ht₀_lt.le⟩, hx₀⟩, ⟨⟨ht₀_pos.le, ht₀_lt.le⟩, hx₀⟩⟩
  obtain ⟨⟨⟨t, x⟩, ⟨s, y⟩⟩, ⟨h1, h2⟩, hmx⟩ := (hQ'c.prod hQc).exists_isMaxOn ⟨_, hpt0⟩ hΦ_cont
  have hge : M₀ ≤ u t x - v s y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 -
      (α / 2 : ℝ) * (t - s) ^ 2 - δ / t := by
    have h := isMaxOn_iff.mp hmx ((t₀, x₀), (t₀, x₀)) hpt0
    dsimp only [Φ] at h
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
      sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, ← hM₀] at h
    exact h
  refine ⟨t, x, s, y, h1, h2, fun t' ht' x' hx' s' hs' y' hy' ↦ ?_, hge⟩
  by_cases htm : t_min ≤ t'
  · exact isMaxOn_iff.mp hmx ((t', x'), (s', y')) ⟨⟨⟨htm, ht'.2⟩, hx'⟩, ⟨⟨hs'.1.le, hs'.2⟩, hy'⟩⟩
  · push Not at htm
    have hdiv : M_hi + 1 < δ / t' := by
      rw [ht_min_eq] at htm
      rw [lt_div_iff₀ ht'.1]
      have := (lt_div_iff₀ (by linarith : 0 < M_hi + 1)).mp htm
      linarith
    have hbd := hM_hi t' x' s' y' ⟨⟨ht'.1.le, ht'.2⟩, hx'⟩ ⟨⟨hs'.1.le, hs'.2⟩, hy'⟩
    have hnn1 : 0 ≤ (α / 2 : ℝ) * ‖x' - y'‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hnn2 : 0 ≤ (α / 2 : ℝ) * (t' - s') ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith [hM₀_pos]

/-- **16.12 Parabolic Crandall–Ishii–Lions comparison principle (no `HasParabolicIshii` needed).**
For any proper degenerate-elliptic continuous Hamiltonian `F` satisfying the structural modulus
`F t x r (α(x - y)) X - F s y r (α(x - y)) Y ≤ ω (α ‖x - y‖² + ‖x - y‖ + |t - s|)`
whenever `IsCrandallIshiiMatrixIneq α X Y`, if `u` is a globally `C`-semiconvex continuous
viscosity subsolution and `v` is a globally `C`-semiconcave continuous viscosity supersolution on
`Q = [0, T] × closedBall 0 R` with `u ≤ v` on the parabolic boundary `∂_p Q`, then
**`u ≤ v` throughout `Q`**.
Proved directly from `multi_parabolic_ishii_semiconvex_doubled` (built from
`jensen_lemma_pos_measure` and `alexandrov_twice_diff_ae`) with zero assumed `HasParabolicIshii`.
This differs from [crandallishii1992] (Theorem 8.2) by doubling both space and time variables with
matching penalty `α_k = β_k = k + 1` and taking `k → ∞`. -/
@[main_result, cite crandallishii1992 "Theorem 8.2, Parabolic viscosity comparison"
  (relation := adapted)]
theorem multi_viscosity_comparison_semiconvex
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hProp : IsMultiProper F)
    {ω : ℝ → ℝ} (hω_lim : Tendsto ω (𝓝 0) (𝓝 0))
    (hF_struct : ∀ α : ℝ, 0 < α → ∀ t s x y r (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsCrandallIshiiMatrixIneq α X Y →
      F t x r (α • (x - y)) X - F s y r (α • (x - y)) Y ≤
        ω (α * ‖x - y‖ ^ 2 + ‖x - y‖ + |t - s|))
    (hF_cont : ∀ (ts : ℕ → ℝ) (xs : ℕ → MultiState d) (rs : ℕ → ℝ)
      (ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (t : ℝ) (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto ts atTop (𝓝 t) → Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) →
      Tendsto ps atTop (𝓝 p) → (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (ts k) (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F t x r p X)))
    {T R C : ℝ} (hT : 0 < T) (_hR : 0 < R) (hC : 0 < C)
    {u v : ℝ → MultiState d → ℝ}
    (hu_sc : IsSemiconvexOn C (univ : Set (MultiState (1 + d)))
      (fun z ↦ u (unpackTime z) (unpackSpace z)))
    (hv_sc : IsSemiconvexOn C (univ : Set (MultiState (1 + d)))
      (fun z ↦ -v (unpackTime z) (unpackSpace z)))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ closedBall (0 : MultiState d) R))
    (hu_sub : IsMultiSecondOrderSubsolution F (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) u)
    (hv_sup : IsMultiSecondOrderSupersolution F (Icc 0 T ×ˢ closedBall (0 : MultiState d) R) v)
    (hbdy_T : ∀ x ∈ closedBall (0 : MultiState d) R, u T x ≤ v T x)
    (hbdy_S : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : MultiState d) R, u t x ≤ v t x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : MultiState d) R, u t x ≤ v t x := by
  let B : Set (MultiState d) := closedBall 0 R
  let Q : Set (ℝ × MultiState d) := Icc 0 T ×ˢ B
  have hBc : IsCompact B := isCompact_closedBall 0 R
  have hQc : IsCompact Q := isCompact_Icc.prod hBc
  by_contra hcon; push Not at hcon
  obtain ⟨t₀', ht₀', x₀, hx₀, hlt₀'⟩ := hcon
  have ht₀'_lt : t₀' < T := lt_of_le_of_ne ht₀'.2 (by rintro rfl; linarith [hbdy_T x₀ hx₀])
  -- Move violation point slightly into `(0, T)`.
  obtain ⟨t₀, ht₀_pos, ht₀_lt, hlt₀⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < T ∧ v t₀ x₀ < u t₀ x₀ := by
    by_cases hp : 0 < t₀'
    · exact ⟨t₀', hp, ht₀'_lt, hlt₀'⟩
    · have h0 : t₀' = 0 := le_antisymm (not_lt.mp hp) ht₀'.1
      have hdiff_c : ContinuousOn (fun s ↦ u s x₀ - v s x₀) (Icc 0 T) :=
        (hu_cont.sub hv_cont).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, hx₀⟩
      have hev : ∀ᶠ s in 𝓝[Icc 0 T] 0, 0 < u s x₀ - v s x₀ :=
        (hdiff_c 0 ⟨le_rfl, hT.le⟩).tendsto.eventually (lt_mem_nhds (by rw [← h0]; linarith))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨r', hr', hbd⟩ := Metric.eventually_nhds_iff.mp hev
      let s := min (r' / 2) (T / 2)
      have hs_pos : 0 < s := lt_min (half_pos hr') (half_pos hT)
      have hs_lt : s < T := (min_le_right _ _).trans_lt (half_lt_self hT)
      have hpos := hbd (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr')) ⟨hs_pos.le, hs_lt.le⟩
      exact ⟨s, hs_pos, hs_lt, by linarith⟩
  -- Fix `δ > 0` so `u t₀ x₀ - v t₀ x₀ - δ / t₀ > 0`.
  let δ : ℝ := (u t₀ x₀ - v t₀ x₀) * t₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let M₀ : ℝ := u t₀ x₀ - v t₀ x₀ - δ / t₀
  have hM₀ : 0 < M₀ := by
    have : δ / t₀ = (u t₀ x₀ - v t₀ x₀) / 2 := by dsimp [δ]; field_simp [ht₀_pos.ne']
    dsimp [M₀]; linarith
  -- Global upper bound `M_uv` for `u t x - v s y` on `Q ×ˢ Q`.
  obtain ⟨M_uv, hM_uv⟩ := ((hQc.prod hQc).image_of_continuousOn
    ((hu_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1).sub
      (hv_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2))).isBounded.subset_closedBall 0
  let M_hi : ℝ := max M_uv 0
  have hM_hi : ∀ t x s y, (t, x) ∈ Q → (s, y) ∈ Q → u t x - v s y ≤ M_hi := fun t x s y h1 h2 ↦ by
    have h := hM_uv ⟨((t, x), (s, y)), ⟨h1, h2⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- Maximize `Φ_k(t, x, s, y) = u t x - v s y - (α_k/2)(‖x-y‖² + (t-s)²) - δ/t` on `Q ×ˢ Q`.
  let α_k : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hα_pos : ∀ k, 0 < α_k k := fun k ↦ by dsimp [α_k]; positivity
  let t_min : ℝ := δ / (M_hi + 1)
  have ht_min_pos : 0 < t_min := by dsimp [t_min]; positivity
  let Q' : Set (ℝ × MultiState d) := Icc t_min T ×ˢ B
  have ht0_ge : t_min ≤ t₀ := by
    have h1 : δ / t₀ < M_hi := by
      have hm := hM_hi t₀ x₀ t₀ x₀ ⟨⟨ht₀_pos.le, ht₀_lt.le⟩, hx₀⟩ ⟨⟨ht₀_pos.le, ht₀_lt.le⟩, hx₀⟩
      linarith
    dsimp [t_min]; rw [div_le_iff₀ (by positivity)]
    have h2 : δ < M_hi * t₀ := by rwa [div_lt_iff₀ ht₀_pos] at h1
    nlinarith
  have hQ'c : IsCompact Q' := isCompact_Icc.prod hBc
  have hQ'_sub : Q' ⊆ Q := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨⟨ht_min_pos.le.trans ht.1, ht.2⟩, hx⟩
  choose ts xs ss ys h1_Q' h2_Q hmax_k hge_k using fun k : ℕ ↦
    parabolic_doubling_max (α := α_k k) hδ (hα_pos k) ht_min_pos ht₀_pos ht₀_lt ht0_ge hx₀ rfl hM₀
      hM_hi rfl (le_max_right M_uv 0) hu_cont hv_cont
  -- Penalty bound gives `‖xs k - ys k‖ → 0` and `|ts k - ss k| → 0`.
  have hpen_bd : ∀ k, (α_k k / 2 : ℝ) * (‖xs k - ys k‖ ^ 2 + (ts k - ss k) ^ 2) ≤ M_hi - M₀ :=
    fun k ↦ by
      have h1 := hM_hi (ts k) (xs k) (ss k) (ys k) (hQ'_sub (h1_Q' k)) (h2_Q k)
      have h2 : 0 ≤ δ / ts k := by positivity [ht_min_pos.trans_le (h1_Q' k).1.1]
      linarith [hge_k k]
  have hsum_zero : Tendsto (fun k ↦ ‖xs k - ys k‖ ^ 2 + (ts k - ss k) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (g := fun k ↦ 2 * max (M_hi - M₀) 0 / α_k k)
      (fun k ↦ by
        rw [le_div_iff₀ (hα_pos k)]
        linarith [hpen_bd k, le_max_left (M_hi - M₀) 0])
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨⟨tbar, xbar⟩, hbar_Q', φ, hφ_mono, h1_sub⟩ := hQ'c.tendsto_subseq h1_Q'
  have ht_sub : Tendsto (fun k ↦ ts (φ k)) atTop (𝓝 tbar) :=
    continuous_fst.continuousAt.tendsto.comp h1_sub
  have hx_sub : Tendsto (fun k ↦ xs (φ k)) atTop (𝓝 xbar) :=
    continuous_snd.continuousAt.tendsto.comp h1_sub
  have hdiff_x : Tendsto (fun k ↦ ‖xs (φ k) - ys (φ k)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖xs (φ k) - ys (φ k)‖ ^ 2) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ sq_nonneg _)
      (fun k ↦ le_add_of_nonneg_right (sq_nonneg (ts (φ k) - ss (φ k))))
      (hsum_zero.comp hφ_mono.tendsto_atTop)
    have hsr := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsr
    exact hsr.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hdiff_t : Tendsto (fun k ↦ |ts (φ k) - ss (φ k)|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (ts (φ k) - ss (φ k)) ^ 2) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ sq_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (sq_nonneg ‖xs (φ k) - ys (φ k)‖))
      (hsum_zero.comp hφ_mono.tendsto_atTop)
    have hsr := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsr
    exact hsr.congr fun k ↦ Real.sqrt_sq_eq_abs _
  have hs_sub : Tendsto (fun k ↦ ss (φ k)) atTop (𝓝 tbar) := by
    have h0 : Tendsto (fun k ↦ ts (φ k) - ss (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_t)
    simpa using ht_sub.sub h0
  have hy_sub : Tendsto (fun k ↦ ys (φ k)) atTop (𝓝 xbar) := by
    have h0 : Tendsto (fun k ↦ xs (φ k) - ys (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_x
    simpa using hx_sub.sub h0
  have hu_lim : Tendsto (fun k ↦ u (ts (φ k)) (xs (φ k))) atTop (𝓝 (u tbar xbar)) :=
    (hu_cont (tbar, xbar) (hQ'_sub hbar_Q')).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_sub.prodMk_nhds hx_sub)
        (Eventually.of_forall fun k ↦ hQ'_sub (h1_Q' (φ k))))
  have hv_lim : Tendsto (fun k ↦ v (ss (φ k)) (ys (φ k))) atTop (𝓝 (v tbar xbar)) :=
    (hv_cont (tbar, xbar) (hQ'_sub hbar_Q')).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_sub.prodMk_nhds hy_sub)
        (Eventually.of_forall fun k ↦ h2_Q (φ k)))
  have htbar_pos : 0 < tbar := ht_min_pos.trans_le hbar_Q'.1.1
  have hMbar : M₀ ≤ u tbar xbar - v tbar xbar - δ / tbar :=
    ge_of_tendsto ((hu_lim.sub hv_lim).sub
      (tendsto_const_nhds.div ht_sub htbar_pos.ne')) (Eventually.of_forall fun k ↦ by
      have h1 := hge_k (φ k)
      have hnn1 : 0 ≤ (α_k (φ k) / 2 : ℝ) * ‖xs (φ k) - ys (φ k)‖ ^ 2 := by positivity
      have hnn2 : 0 ≤ (α_k (φ k) / 2 : ℝ) * (ts (φ k) - ss (φ k)) ^ 2 := by positivity
      change M₀ ≤ u (ts (φ k)) (xs (φ k)) - v (ss (φ k)) (ys (φ k)) - δ / ts (φ k)
      linarith)
  have htbar_lt : tbar < T := lt_of_le_of_ne hbar_Q'.1.2 (by
    rintro heq; subst heq; linarith [hbdy_T xbar hbar_Q'.2, div_pos hδ htbar_pos])
  have hxbar_int : xbar ∈ ball (0 : MultiState d) R := by
    have hne : ‖xbar‖ ≠ R := fun heq ↦ by
      have := hbdy_S tbar (hQ'_sub hbar_Q').1 xbar
        (by simpa [mem_sphere, dist_zero_right] using heq)
      linarith [div_pos hδ htbar_pos]
    have hle : ‖xbar‖ ≤ R := by simpa [B, mem_closedBall, dist_zero_right] using hbar_Q'.2
    simpa [mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
  -- Standard limit `α_k (φ k) * ‖xs (φ k) - ys (φ k)‖² → 0`.
  have hαd_lim : Tendsto (fun k ↦ α_k (φ k) * ‖xs (φ k) - ys (φ k)‖ ^ 2) atTop (𝓝 0) := by
    have hge_bar : ∀ k, u tbar xbar - v tbar xbar - δ / tbar ≤
        u (ts (φ k)) (xs (φ k)) - v (ss (φ k)) (ys (φ k)) -
          (α_k (φ k) / 2 : ℝ) * ‖xs (φ k) - ys (φ k)‖ ^ 2 -
          (α_k (φ k) / 2 : ℝ) * (ts (φ k) - ss (φ k)) ^ 2 - δ / ts (φ k) := fun k ↦ by
      have h := hmax_k (φ k) tbar ⟨htbar_pos, htbar_lt.le⟩ xbar hbar_Q'.2
        tbar ⟨htbar_pos, htbar_lt.le⟩ xbar hbar_Q'.2
      simpa only [sub_self, norm_zero, sq, mul_zero, sub_zero] using h
    have hbd : Tendsto (fun k ↦ 2 * ((u (ts (φ k)) (xs (φ k)) - v (ss (φ k)) (ys (φ k)) -
        δ / ts (φ k)) - (u tbar xbar - v tbar xbar - δ / tbar))) atTop (𝓝 0) := by
      have hd := (tendsto_const_nhds (x := δ)).div ht_sub htbar_pos.ne'
      have h := (((hu_lim.sub hv_lim).sub hd).sub
        (tendsto_const_nhds (x := u tbar xbar - v tbar xbar - δ / tbar))).const_mul 2
      simpa using h
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by
      have hnn : 0 ≤ (α_k (φ k) / 2 : ℝ) * (ts (φ k) - ss (φ k)) ^ 2 := by positivity
      linarith [hge_bar k]) hbd
  -- Eventually all 4 points lie in the interior; invoke `multi_parabolic_ishii_semiconvex_doubled`!
  have hev_t := ht_sub.eventually (isOpen_Ioo.mem_nhds ⟨htbar_pos, htbar_lt⟩)
  have hev_s := hs_sub.eventually (isOpen_Ioo.mem_nhds ⟨htbar_pos, htbar_lt⟩)
  have hev_x := hx_sub.eventually (isOpen_ball.mem_nhds hxbar_int)
  have hev_y := hy_sub.eventually (isOpen_ball.mem_nhds hxbar_int)
  have hineq_ev : ∀ᶠ k in atTop, δ / T ^ 2 ≤
      ω (α_k (φ k) * ‖xs (φ k) - ys (φ k)‖ ^ 2 + ‖xs (φ k) - ys (φ k)‖ +
        |ts (φ k) - ss (φ k)|) := by
    filter_upwards [hev_t, hev_s, hev_x, hev_y] with k htk hsk hxk hyk
    obtain ⟨a, b, X, Y, hXj, hYj, hab, hci⟩ := multi_parabolic_ishii_semiconvex_doubled
      hC (hα_pos (φ k)) (hα_pos (φ k)) hδ htk hsk hxk hyk hu_sc hv_sc hu_cont hv_cont
      (hmax_k (φ k))
    have h1 := multi_parabolic_subsolution_closure hu_sub hF_cont hXj
    have h2 := multi_parabolic_supersolution_closure hv_sup hF_cont hYj
    have huv_ge : v (ss (φ k)) (ys (φ k)) ≤ u (ts (φ k)) (xs (φ k)) := by
      have h := hge_k (φ k)
      have hnn1 : 0 ≤ (α_k (φ k) / 2 : ℝ) * ‖xs (φ k) - ys (φ k)‖ ^ 2 := by positivity
      have hnn2 : 0 ≤ (α_k (φ k) / 2 : ℝ) * (ts (φ k) - ss (φ k)) ^ 2 := by positivity
      have hnn3 : 0 ≤ δ / ts (φ k) := by positivity [htk.1]
      linarith
    have hprop := hProp (ts (φ k)) (xs (φ k)) (v (ss (φ k)) (ys (φ k))) (u (ts (φ k)) (xs (φ k)))
      (α_k (φ k) • (xs (φ k) - ys (φ k))) X huv_ge
    have hst := hF_struct (α_k (φ k)) (hα_pos (φ k)) (ts (φ k)) (ss (φ k))
      (xs (φ k)) (ys (φ k)) (v (ss (φ k)) (ys (φ k))) X Y hci
    have hdt : δ / T ^ 2 ≤ δ / (ts (φ k)) ^ 2 :=
      div_le_div_of_nonneg_left hδ.le (sq_pos_of_pos htk.1)
        (pow_le_pow_left₀ htk.1.le htk.2.le 2)
    linarith
  have hω_arg : Tendsto (fun k ↦ α_k (φ k) * ‖xs (φ k) - ys (φ k)‖ ^ 2 +
      ‖xs (φ k) - ys (φ k)‖ + |ts (φ k) - ss (φ k)|) atTop (𝓝 0) := by
    simpa using (hαd_lim.add hdiff_x).add hdiff_t
  have hfin : δ / T ^ 2 ≤ 0 := ge_of_tendsto (hω_lim.comp hω_arg) hineq_ev
  exact not_lt_of_ge hfin (by positivity)

end ParabolicComparisonNoIshii

end OptimizationDynamics.OptimalControl.Stochastic
