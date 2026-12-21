/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.ADMM
import OptimizationDynamics.Convergence.Distributed.DecentralizedProximal

/-!
# Tests for Distributed ADMM and Decentralized Proximal Methods (`21.12`–`21.13`)

Concrete 2-agent `K_2` quadratic/composite instantiations verifying `admm_ergodic_convergence`,
`admm_linear_convergence`, and `pg_extra_ergodic_convergence` with genuine local gradient
heterogeneity (`center 0 = 1`, `center 1 = -1`, global optimum `xStar = 0`).
-/

namespace OptimizationDynamicsTest.DistributedProximalADMM

open OptimizationDynamics OptimizationDynamics.Distributed
open OptimizationDynamics.Convergence.Distributed Matrix
open scoped InnerProductSpace

noncomputable section

private def W : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]

private lemma W_gap : HasSpectralMixingGap W (1 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, fun y hy ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  · ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct] <;> norm_num
  · have hy1 : y 1 = -y 0 := by
      have hsum : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
      linarith
    simp only [W, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy1]
    ring_nf; linarith

private def center (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def f (i : Fin 2) (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - center i) ^ 2

private def F (i : Fin 2) (x : ℝ) : ℝ := x - center i

private lemma f_strongConvex (i : Fin 2) : StrongConvexOn Set.univ 1 (f i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hident :
      (1 / 2 : ℝ) * (a * x + b * y - center i) ^ 2 =
        a * ((1 / 2 : ℝ) * (x - center i) ^ 2) + b * ((1 / 2 : ℝ) * (y - center i) ^ 2) -
          (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    rw [hb_eq]; ring
  simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  linarith

private lemma f_convex (i : Fin 2) : ConvexOn ℝ Set.univ (f i) :=
  (f_strongConvex i).convexOn (fun _ ↦ by positivity)

private lemma f_hasFDeriv (i : Fin 2) (x : ℝ) : HasFDerivAt (f i) (innerSL ℝ (F i x)) x := by
  have h1 : HasDerivAt (f i) (F i x) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ t - center i) 1 x :=
      (hasDerivAt_id x).sub_const (center i)
    have h2 : HasDerivAt (f i) ((1 / 2 : ℝ) * ((2 : ℕ) * (x - center i) ^ (2 - 1) * 1)) x :=
      (hs.pow 2).const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    simp [F]
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext; simp

private lemma F_lipschitz (i : Fin 2) : LipschitzWith 1 (F i) := fun x y ↦ by
  simp [F, edist_dist, dist_eq_norm]

private lemma FAvg_zero : FAvg F (0 : ℝ) = 0 := by
  simp [FAvg, avgVec, F, center, Fin.sum_univ_two]

private def admmPair (x0 : Fin 2 → ℝ) : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0 => (x0, fun _ ↦ 0)
  | k + 1 =>
    let prev := admmPair x0 k
    let xNext : Fin 2 → ℝ := fun i ↦
      (1 / 2 : ℝ) * (center i - prev.2 i + mixVec (wTilde W) prev.1 i)
    let qNext : Fin 2 → ℝ := fun i ↦ prev.2 i + mixVec (admmLaplacian W) xNext i
    (xNext, qNext)

private lemma admm_isADMM (x0 : Fin 2 → ℝ) :
    let x : ℕ → Fin 2 → ℝ := fun k ↦ (admmPair x0 k).1
    let q : ℕ → Fin 2 → ℝ := fun k ↦ (admmPair x0 k).2
    let g : ℕ → Fin 2 → ℝ := fun k i ↦ x k i - center i
    IsDecentralizedADMM W 1 f x q g := by
  refine ⟨fun k i y ↦ ?_, fun k i ↦ ?_, fun k i ↦ by simp only [admmPair, one_smul]⟩
  · have hnn : 0 ≤ (1 / 2 : ℝ) * (y - (admmPair x0 (k + 1)).1 i) ^ 2 := by positivity
    simp only [f] at *
    change (1 / 2 : ℝ) * ((admmPair x0 (k + 1)).1 i - center i) ^ 2 +
        ⟪(admmPair x0 (k + 1)).1 i - center i, y - (admmPair x0 (k + 1)).1 i⟫_ℝ ≤
      (1 / 2 : ℝ) * (y - center i) ^ 2
    rw [Real.inner_apply]
    linarith
  · simp only [admmPair, smul_eq_mul]
    ring

/-- Ergodic convergence of Decentralized ADMM on the 2-agent `K_2` quadratic benchmark. -/
example (x0 : Fin 2 → ℝ) :
    let x : ℕ → Fin 2 → ℝ := fun k ↦ (admmPair x0 k).1
    let q : ℕ → Fin 2 → ℝ := fun k ↦ (admmPair x0 k).2
    let _g : ℕ → Fin 2 → ℝ := fun k i ↦ x k i - center i
    let S := spectralMatrix W W_gap.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    ∃ u₀ uStar : Fin 2 → ℝ,
      (∑ i : Fin 2, u₀ i = 0) ∧ mixVec S u₀ = q 0 ∧
      (∑ i : Fin 2, uStar i = 0) ∧ mixVec S uStar = -(fun i ↦ F i 0) ∧
      ∀ K : ℕ, 0 < K →
        let xBar : Fin 2 → ℝ := fun i ↦
          (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin 2, ‖x 0 i - 0‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin 2, ‖u₀ i - uStar i‖ ^ 2
        consensusEnergy xBar ≤ 16 * V₀ / (1 * (1 - (1 / 2 : ℝ)) * (K : ℝ) ^ 2) ∧
        |∑ i : Fin 2, f i (xBar i) - ∑ i : Fin 2, f i 0| ≤
          (V₀ + 4 * Real.sqrt ((∑ i : Fin 2, ‖F i 0‖ ^ 2) *
            (V₀ / (1 * (1 - (1 / 2 : ℝ)))))) / (K : ℝ) := by
  simpa [mul_one] using admm_ergodic_convergence W_gap zero_lt_one f_convex
    (xStar := (0 : ℝ)) (gStar := fun i ↦ F i 0)
    (by simp [F, center, Fin.sum_univ_two])
    (fun i y ↦ by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (y - 0) ^ 2 := by positivity
      simp only [f, F, Real.inner_apply]; linarith)
    (by simp [admmPair]) (admm_isADMM x0)

/-- Global linear convergence of Decentralized ADMM on the 2-agent `K_2` quadratic benchmark. -/
example (x0 : Fin 2 → ℝ) :
    let x : ℕ → Fin 2 → ℝ := fun k ↦ (admmPair x0 k).1
    let q : ℕ → Fin 2 → ℝ := fun k ↦ (admmPair x0 k).2
    let mMin := (1 - (1 / 2 : ℝ)) / 2
    let sMin := (1 - (1 / 2 : ℝ)) / 2
    let β := min ((1 : ℝ) / ((1 : ℝ) + 1)) (1 / 2)
    let η := min (2 * 1 * (1 : ℝ) / (1 * ((1 : ℝ) + 1))) (β * sMin)
    let r := η / (1 + η)
    let S := spectralMatrix W W_gap.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    ∃ u₀ uStar : Fin 2 → ℝ,
      (∑ i : Fin 2, u₀ i = 0) ∧ mixVec S u₀ = q 0 ∧
      (∑ i : Fin 2, uStar i = 0) ∧ mixVec S uStar = -(fun i ↦ F i 0) ∧
      ∀ k : ℕ, ∑ i : Fin 2, ‖x k i - 0‖ ^ 2 ≤
        (1 - r) ^ k * (1 * mMin)⁻¹ * (1 * ∑ i : Fin 2, ‖x 0 i - 0‖ ^ 2 +
          (1 : ℝ)⁻¹ * ∑ i : Fin 2, ‖u₀ i - uStar i‖ ^ 2) :=
  admm_linear_convergence W_gap zero_lt_one f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by simp [admmPair]) (admm_isADMM x0)

private def pgG (_i : Fin 2) (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

private lemma pgG_convex (i : Fin 2) : ConvexOn ℝ Set.univ (pgG i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hident :
      (1 / 2 : ℝ) * (a * x + b * y) ^ 2 =
        a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * y ^ 2) -
          (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    rw [hb_eq]; ring
  simp only [pgG, smul_eq_mul]
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

private def pgX (x0 : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x0
  | 1 => fun i ↦ (4 / 5 : ℝ) * (mixVec W x0 i - (1 / 4 : ℝ) * F i (x0 i))
  | k + 2 =>
    let xk := pgX x0 k
    let xk1 := pgX x0 (k + 1)
    fun i ↦ (4 / 5 : ℝ) * (xk1 i + mixVec W xk1 i - mixVec (wTilde W) xk i -
      (1 / 4 : ℝ) * (F i (xk1 i) - F i (xk i) - xk1 i))

private lemma pg_isPGExtra (x0 : Fin 2 → ℝ) :
    IsPGExtra W (1 / 4) f pgG F (pgX x0) (pgX x0) := by
  refine ⟨f_convex, fun i y ↦ ?_, fun k i y ↦ ?_, fun i ↦ ?_, fun k i ↦ ?_⟩
  · have hnn : 0 ≤ (1 / 2 : ℝ) * (y - pgX x0 1 i) ^ 2 := by positivity
    simp only [pgG, Real.inner_apply]; linarith
  · have hnn : 0 ≤ (1 / 2 : ℝ) * (y - pgX x0 (k + 2) i) ^ 2 := by positivity
    simp only [pgG, Real.inner_apply]; linarith
  · simp only [pgX, smul_eq_mul]; ring
  · simp only [pgX, smul_eq_mul]; ring

/-- Ergodic convergence of `PG-EXTRA` on a composite 2-agent `K_2` quadratic benchmark. -/
example (x0 : Fin 2 → ℝ) :
    let S := spectralMatrix W W_gap.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
    ∃ qStar : Fin 2 → ℝ,
      (∑ i : Fin 2, qStar i = 0) ∧
      mixVec S qStar = -(fun i ↦ (1 / 4 : ℝ) • (F i 0 + 0)) ∧
      ∀ K : ℕ, 0 < K →
        let xBar : Fin 2 → ℝ := fun i ↦
          (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, pgX x0 (k + 1) i
        let vStar : Fin 2 → ℝ := fun i ↦ F i 0 + 0
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin 2, ‖pgX x0 0 i - 0‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin 2, ‖mixVec S (pgX x0 0) i - qStar i‖ ^ 2
        consensusEnergy xBar ≤ 16 * V₀ / ((1 - (1 / 2 : ℝ)) * (K : ℝ) ^ 2) ∧
        |∑ i : Fin 2, (f i (xBar i) + pgG i (xBar i)) - ∑ i : Fin 2, (f i 0 + pgG i 0)| ≤
          (V₀ / (1 / 4 : ℝ) +
            4 * Real.sqrt ((∑ i : Fin 2, ‖vStar i‖ ^ 2) * (V₀ / (1 - (1 / 2 : ℝ))))) /
            (K : ℝ) :=
  pg_extra_ergodic_convergence W_gap (by norm_num) f_convex pgG_convex f_hasFDeriv F_lipschitz
    (by norm_num) (by simp [F, center, Fin.sum_univ_two])
    (fun i y ↦ by
      simp only [pgG, inner_zero_left, add_zero]
      linarith [sq_nonneg y])
    (pg_isPGExtra x0)

end

end OptimizationDynamicsTest.DistributedProximalADMM
