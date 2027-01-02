/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinLemma24Complete

/-! # Tests for Complete Chen–Goldstein–Shao Lemma 2.4 & Wasserstein-1 CLT

Instantiates `steinSol_deriv_lipschitz_uncond` directly on the genuinely **non-smooth**
`1`-Lipschitz functions `h(x) = |x|` and `h(x) = max 0 x`, plus `stein_wasserstein1_iid_complete`
on `n = 100` unit-third-moment sums (`32 / 10 = 16 / 5`).
-/

@[expose] public section

noncomputable section

open ProbabilityTheory MeasureTheory
open OptimizationDynamics.Probability.SteinCLT
open OptimizationDynamics.Probability.SteinLemma24Complete

namespace OptimizationDynamicsTest.Probability.SteinLemma24Complete

/-- Unconditional global `16`-Lipschitz bound on `f_h'` for **non-smooth** `h(x) = |x|`. -/
theorem steinSol_abs_deriv_lip_16 (x y : ℝ) :
    |(x * steinSol (fun t ↦ |t|) x + (|x| - ∫ z : ℝ, |z| ∂(gaussianReal 0 1))) -
     (y * steinSol (fun t ↦ |t|) y + (|y| - ∫ z : ℝ, |z| ∂(gaussianReal 0 1)))| ≤
      16 * |x - y| :=
  steinSol_deriv_lipschitz_uncond (fun u v ↦ abs_abs_sub_abs_le_abs_sub u v) x y

/-- Unconditional global `16`-Lipschitz bound on `f_h'` for **non-smooth** `h(x) = max 0 x`. -/
theorem steinSol_hinge_deriv_lip_16 (x y : ℝ) :
    |(x * steinSol (fun t ↦ max 0 t) x +
        (max 0 x - ∫ z : ℝ, max 0 z ∂(gaussianReal 0 1))) -
     (y * steinSol (fun t ↦ max 0 t) y +
        (max 0 y - ∫ z : ℝ, max 0 z ∂(gaussianReal 0 1)))| ≤ 16 * |x - y| :=
  steinSol_deriv_lipschitz_uncond (fun u v ↦ by
    rw [max_comm 0 u, max_comm 0 v]; exact abs_max_sub_max_le_abs u v 0) x y

/-- Explicit `O(1/√n)` Wasserstein-1 rate at `n = 100, ρ = 1`: `|diff| ≤ 16 / 5`. -/
theorem w1_complete_rate_100 {diff : ℝ}
    (hbd : |diff| ≤ 32 * ∑ _i : Fin 100, (1 : ℝ) / (Real.sqrt ((100 : ℕ) : ℝ)) ^ 3) :
    |diff| ≤ 16 / 5 := by
  have h := stein_wasserstein1_iid_complete (n := 100) (by norm_num) 1 hbd
  have h10 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10] at h; linarith

/-- Unconditional zero-`h_loo` Wasserstein-1 CLT bound for independent centered unit-variance sums
on any bounded `1`-Lipschitz test `h`. -/
theorem w1_complete_uncond_check {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hIndep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hzero : ∀ i, MeasureTheory.integral μ (X i) = 0)
    (hvar : ∑ i : Fin n, MeasureTheory.integral μ (fun ω ↦ (X i ω) ^ 2) = 1)
    (hL3 : ∀ i, MeasureTheory.Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hlip : ∀ u v, |h u - h v| ≤ |u - v|) (hbd : ∀ x, |h x| ≤ M) :
    |(∫ ω, h (∑ i, X i ω) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)| ≤
      24 * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ :=
  stein_wasserstein1_complete_uncond hIndep hmeas hzero hvar hL3 hlip hbd

/-- Unconditional zero-`h_loo` `O(Lyap^{1/2})` Kolmogorov CLT bound for all `z : ℝ`. -/
theorem kolmogorov_complete_uncond_check {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ}
    (hIndep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hzero : ∀ i, MeasureTheory.integral μ (X i) = 0)
    (hvar : ∑ i : Fin n, MeasureTheory.integral μ (fun ω ↦ (X i ω) ^ 2) = 1)
    (hL3 : ∀ i, MeasureTheory.Integrable (fun ω ↦ |X i ω| ^ 3) μ) (z : ℝ) :
    |(μ.map (fun ω ↦ ∑ i, X i ω)).real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| ≤
      2 * Real.sqrt (24 * (∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ) / Real.sqrt (2 * Real.pi)) :=
  stein_kolmogorov_complete_uncond hIndep hmeas hzero hvar hL3 z

end OptimizationDynamicsTest.Probability.SteinLemma24Complete
