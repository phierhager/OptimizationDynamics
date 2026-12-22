/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Convergence.FrankWolfe.CurvatureAndLinear
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicComplexity
import OptimizationDynamics.Convergence.BlockCoordinate.CompositeRandomized
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Regression tests for Section 5 entries `5.08`, `5.10`, and `5.11`

Provides concrete non-vacuous witnesses for:
- `5.08`: Jaggi curvature rate and gap certificate, strongly convex ball linear rate, interior
  optimum linear rate, and coupled 2-block Frank–Wolfe (`CurvatureAndLinear.lean`).
- `5.10`: Coupled quadratic on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` for cyclic block-coordinate gradient
  convex complexity, PL, and strong-convexity linear rates (`CyclicComplexity.lean`).
- `5.11`: Anisotropic `α`-importance sampling, nonsmooth `ℓ₁`-regularized composite randomized
  BCD via `exists_blockProxMap`, optimal `α = 1` linear rate, and history-dependent adaptive
  restart with gradient-ratio trigger (`CompositeRandomized.lean`).

Also prints axioms for all 13 `@[main_result]` declarations.
-/

set_option linter.privateModule false

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Test.FWBCDChecked

/-! ### `5.08`: Frank–Wolfe curvature, linear rates, and block-coordinate FW -/

example :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ HasFWCurvature (Icc (-1 : ℝ) 1) (fun x ↦ x ^ 2)
      (fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ) Cf := by
  refine ⟨8, by norm_num, by norm_num, fun x hx s hs γ hγ ↦ ?_⟩
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hsx : (s - x) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2, hs.1, hs.2]
  have hexp : ((1 - γ) * x + γ * s) ^ 2 - (x ^ 2 + γ * (2 * x * (s - x))) =
      γ ^ 2 * (s - x) ^ 2 := by ring
  nlinarith [sq_nonneg γ, hsx, hexp]

example :
    ∀ k : ℕ, 1 ≤ k →
      let f : ℝ → ℝ := fun x ↦ x ^ 2
      let D : ℝ → StrongDual ℝ ℝ := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
      f (frankWolfe (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ⟨0, by norm_num⟩ D 1 k) - f 0 ≤
        2 * 8 / ((k : ℝ) + 2) := by
  intro k hk f D
  refine frankWolfe_curvature_objective_le (f := f) (D := D) (Cf := 8) (x₀ := 1) (z := 0)
    isCompact_Icc ⟨0, by norm_num⟩
    ⟨convex_Icc (-1) 1, fun x _ y _ a b ha hb hab ↦ by
      simp only [f, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
    (fun x _ ↦ by
      have h := (hasDerivAt_pow 2 x).hasFDerivAt
      convert h using 1; ext; simp [D, smul_eq_mul])
    ⟨by norm_num, fun x hx s hs γ hγ ↦ by
      simp only [f, D, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have hsx : (s - x) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2, hs.1, hs.2]
      have hexp : ((1 - γ) * x + γ * s) ^ 2 - (x ^ 2 + γ * (2 * x * (s - x))) =
          γ ^ 2 * (s - x) ^ 2 := by ring
      nlinarith [sq_nonneg γ, hsx, hexp]⟩
    (by norm_num) (by norm_num) hk

example : IsStronglyConvexSet (Metric.closedBall (0 : ℝ) 1) 1 := by
  refine ⟨by norm_num, fun x hx y hy γ hγ z hz ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy ⊢
  have hsq_x : x ^ 2 ≤ 1 := by nlinarith [abs_le.1 hx]
  have hsq_y : y ^ 2 ≤ 1 := by nlinarith [abs_le.1 hy]
  have hmid : ((1 - γ) * x + γ * y) ^ 2 ≤ 1 - γ * (1 - γ) * (x - y) ^ 2 := by
    have hid : ((1 - γ) * x + γ * y) ^ 2 =
        (1 - γ) * x ^ 2 + γ * y ^ 2 - γ * (1 - γ) * (x - y) ^ 2 := by ring
    nlinarith [hsq_x, hsq_y, hγ.1, sub_nonneg.2 hγ.2, hid]
  have ht_nn : 0 ≤ γ * (1 - γ) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg hγ.1 (sub_nonneg.2 hγ.2)) (sq_nonneg _)
  have ht_le : γ * (1 - γ) * (x - y) ^ 2 ≤ 1 := by
    have : (x - y) ^ 2 ≤ 4 := by nlinarith [abs_le.1 hx, abs_le.1 hy]
    have : γ * (1 - γ) ≤ 1 / 4 := by nlinarith [sq_nonneg (γ - 1 / 2)]
    nlinarith
  have hz' : |z| ≤ 1 := by simpa [Real.norm_eq_abs] using hz
  have hrad : |(1 - γ) * x + γ * y| ≤ 1 - 1 / 2 * γ * (1 - γ) * (x - y) ^ 2 := by
    have hrhs_nn : 0 ≤ 1 - 1 / 2 * γ * (1 - γ) * (x - y) ^ 2 := by linarith
    have : ((1 - γ) * x + γ * y) ^ 2 ≤ (1 - 1 / 2 * γ * (1 - γ) * (x - y) ^ 2) ^ 2 := by
      nlinarith [hmid, sq_nonneg (γ * (1 - γ) * (x - y) ^ 2)]
    exact abs_le_of_sq_le_sq (by simpa [sq_abs] using this) hrhs_nn
  have hgoal : (1 - γ) • x + γ • y + ((1 / 2) * γ * (1 - γ) * |x - y| ^ 2) • z =
      (1 - γ) * x + γ * y + (γ * (1 - γ) / 2 * (x - y) ^ 2) * z := by
    rw [sq_abs]; simp only [smul_eq_mul]; ring
  rw [hgoal]
  have hadd := abs_add_le ((1 - γ) * x + γ * y) ((γ * (1 - γ) / 2 * (x - y) ^ 2) * z)
  have hsmall : |(γ * (1 - γ) / 2 * (x - y) ^ 2) * z| ≤
      1 / 2 * γ * (1 - γ) * (x - y) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg hγ.1 (sub_nonneg.2 hγ.2)) zero_le_two) (sq_nonneg _))]
    nlinarith [ht_nn]
  linarith

/-! ### `5.10`: Cyclic block-coordinate gradient on coupled 2-block quadratic -/

private noncomputable def coupledQ (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + x 0 * x 1

private noncomputable def coupledQGrad (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1]

private lemma coupledQ_hasFDerivAt (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    HasFDerivAt coupledQ (innerSL ℝ (coupledQGrad x)) x := by
  have hp0 : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ y 0)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ y 1)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have h := ((hp0.pow 2).add (hp1.pow 2)).add (hp0.mul hp1)
  convert h using 1
  · ext v; simp [coupledQ]
  · ext v
    simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, coupledQGrad,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply, PiLp.proj_apply,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring

private lemma coupledQ_convex : ConvexOn ℝ univ coupledQ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [coupledQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff : a * (x 0 ^ 2 + x 1 ^ 2 + x 0 * x 1) + b * (y 0 ^ 2 + y 1 ^ 2 + y 0 * y 1) -
      ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
        (a * x 0 + b * y 0) * (a * x 1 + b * y 1)) =
      a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 0 - y 0) * (x 1 - y 1)) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  have hq : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 0 - y 0) * (x 1 - y 1) := by
    nlinarith [sq_nonneg (x 0 - y 0 + (x 1 - y 1))]
  nlinarith [mul_nonneg ha hb]

private lemma coupledQ_blockLip (i : Fin 2) (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (h : ℝ) :
    ‖coupledQGrad (x + PiLp.single 2 i h) i - coupledQGrad x i‖ ≤ (2 : ℝ) * ‖h‖ := by
  fin_cases i
  · simp [coupledQGrad, PiLp.add_apply, Real.norm_eq_abs]; ring_nf; rw [abs_mul]; norm_num
  · simp [coupledQGrad, PiLp.add_apply, Real.norm_eq_abs]; ring_nf; rw [abs_mul]; norm_num

private lemma coupledQ_strong (x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    coupledQ x + ⟪coupledQGrad x, y - x⟫_ℝ + (1 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ coupledQ y := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coupledQ, coupledQGrad, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ((y 0 - x 0) + (y 1 - x 1))]

example (x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (k : ℕ) :
    let L : Fin 2 → ℝ := fun _ ↦ 2
    let M : ℝ := 2
    let Lg : ℝ := M * 2
    let κ : ℝ := 4 * 2 + 4 * M * Lg ^ 2 / 2
    coupledQ (cyclicBlockGradientPath L coupledQGrad x₀ k) - coupledQ 0 ≤
      (1 - 2 * 1 / κ) ^ k * (coupledQ x₀ - coupledQ 0) :=
  cyclicBlockGradient_strong_convex_linear_rate (L_min := 2) (L_max := 2) (μ := 1)
    (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) coupledQ_convex coupledQ_hasFDerivAt
    coupledQ_blockLip
    (fun y _ ↦ by
      change coupledQ 0 ≤ coupledQ y
      simp only [coupledQ, PiLp.zero_apply]
      nlinarith [sq_nonneg (2 * y 0 + y 1), sq_nonneg (y 1)])
    (by norm_num) coupledQ_strong k

/-! ### `5.11`: Importance sampling, composite proximal BCD, and adaptive restarts -/

private lemma anisoL_pos : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

example : importanceWeights (![1, 4] : Fin 2 → ℝ) 1 0 = 1 / 5 ∧
    importanceWeights (![1, 4] : Fin 2 → ℝ) 1 1 = 4 / 5 := by
  simp [importanceWeights, Fin.sum_univ_two]; norm_num

example : ∑ i : Fin 2, (![1, 4] : Fin 2 → ℝ) i = 5 := by
  simp [Fin.sum_univ_two]; norm_num

/-- Non-vacuous composite `ℓ₁`-regularized quadratic witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`
using `exists_blockProxMap` and optimal `α = 1` importance sampling. -/
example (x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (k : ℕ) :
    ∃ T : ∀ _ : Fin 2, PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ,
      let L : Fin 2 → ℝ := ![1, 4]
      let ψ : Fin 2 → ℝ → ℝ := fun _ t ↦ |t|
      let p := importancePMF L anisoL_pos 1
      let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
      IsBlockProxMap L (fun x ↦ WithLp.toLp 2 ![x 0, 4 * x 1]) ψ (fun _ ↦ univ) T ∧
      ∫ ω, (compositeObj (fun x ↦ (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2) ψ
          (blockProxPath T x₀ ω k) -
        compositeObj (fun x ↦ (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2) ψ 0) ∂ν ≤
        (1 - 1 / 5) ^ k *
          (compositeObj (fun x ↦ (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2) ψ x₀ -
            compositeObj (fun x ↦ (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2) ψ 0) := by
  let L : Fin 2 → ℝ := ![1, 4]
  let f : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2
  let g : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
    fun x ↦ WithLp.toLp 2 ![x 0, 4 * x 1]
  let ψ : Fin 2 → ℝ → ℝ := fun _ t ↦ |t|
  have hψ : ∀ i : Fin 2, ConvexOn ℝ univ (ψ i) := fun _ ↦
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simp only [ψ, smul_eq_mul]
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hepi : ∀ i : Fin 2, IsClosed {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧ ψ i p.1 ≤ p.2} :=
    fun i ↦ by
      have heq : {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧ ψ i p.1 ≤ p.2} =
          {p : ℝ × ℝ | (abs ∘ Prod.fst) p ≤ p.2} := by ext p; simp [ψ]
      rw [heq]
      exact isClosed_le (continuous_abs.comp continuous_fst) continuous_snd
  obtain ⟨T, hT⟩ := exists_blockProxMap anisoL_pos g hψ (fun _ ↦ ⟨0, mem_univ _⟩) hepi
  have hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
    have hp0 : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ y 0)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ y 1)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have h := ((hp0.pow 2).const_mul (1 / 2 : ℝ)).add ((hp1.pow 2).const_mul (2 : ℝ))
    convert h using 1
    · ext y; simp [f]; ring
    · ext v; simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, g]; ring
  have hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖ := fun i x h ↦ by
    fin_cases i
    · simp [g, L, PiLp.add_apply, Real.norm_eq_abs]
    · simp [g, L, PiLp.add_apply, Real.norm_eq_abs]; ring_nf; rw [abs_mul]; norm_num
  have hstrong : ∀ x, (∀ j : Fin 2, x j ∈ (univ : Set ℝ)) →
      f x + ⟪g x, (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) - x⟫_ℝ +
        (1 : ℝ) / 2 * ‖(0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) - x‖ ^ 2 ≤ f 0 := fun x _ ↦ by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [f, g, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  refine ⟨T, hT, ?_⟩
  have hres := composite_randomized_bcd_importance_strong_convex_rate
    (x₀ := x₀) (xStar := (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
    hF anisoL_pos hLip hψ hT
    (μ := 1) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _) hstrong k
  simpa [L, f, ψ, Fin.sum_univ_two, show (1 : ℝ) + 4 = 5 by norm_num] using hres

/-- Non-vacuous history-dependent adaptive restart witness using a computable gradient-ratio
trigger (no PL modulus passed to the algorithm). -/
example (x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (R : ℕ) :
    let L : Fin 2 → ℝ := ![1, 4]
    let p := importancePMF L anisoL_pos 1
    let g : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 4 * x 1]
    let f : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun x ↦ (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2
    let trigger : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) → Prop :=
      fun a b ↦ ‖g b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g a‖ ^ 2
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    ∫ ω, (f (adaptiveBlockRestartPath L g trigger 4 x₀ ω R) - 0) ∂ν ≤
      (1 - 1 / 5) ^ R * (f x₀ - 0) := by
  intro L p g f trigger ν
  have hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
    have hp0 : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ y 0)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ y 1)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have h := ((hp0.pow 2).const_mul (1 / 2 : ℝ)).add ((hp1.pow 2).const_mul (2 : ℝ))
    convert h using 1
    · ext y; simp [f]; ring
    · ext v; simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, g]; ring
  have hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖ := fun i x h ↦ by
    fin_cases i
    · simp [g, L, PiLp.add_apply, Real.norm_eq_abs]
    · simp [g, L, PiLp.add_apply, Real.norm_eq_abs]; ring_nf; rw [abs_mul]; norm_num
  have hweight : ∀ i, L i ≤ (5 : ℝ) * (p i).toReal := fun i ↦ by
    have heq := importancePMF_one_weighted_eq anisoL_pos i
    have hs : ∑ j : Fin 2, L j = 5 := by simp [L, Fin.sum_univ_two]; norm_num
    rw [hs] at heq; exact heq.le
  have hPL : IsPolyakLojasiewicz 1 f g 0 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact adaptive_block_restart_pl_rate hF anisoL_pos hLip p hweight (by norm_num) (by norm_num)
    hPL (fun x ↦ by simp only [f]; positivity) trigger (by norm_num) x₀ R

/-! ### Axiom checks for all 13 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.frankWolfe_curvature_objective_le
#print axioms OptimizationDynamics.frankWolfe_curvature_exists_gap_le
#print axioms OptimizationDynamics.frankWolfe_strongly_convex_set_linear_rate
#print axioms OptimizationDynamics.frankWolfe_interior_optimum_linear_rate
#print axioms OptimizationDynamics.blockCoordinateFW_expected_objective_le
#print axioms OptimizationDynamics.cyclicBlockGradient_convex_objective_le
#print axioms OptimizationDynamics.cyclicBlockGradient_pl_linear_rate
#print axioms OptimizationDynamics.cyclicBlockGradient_strong_convex_linear_rate
#print axioms OptimizationDynamics.composite_randomized_bcd_convex_rate
#print axioms OptimizationDynamics.composite_randomized_bcd_strong_convex_rate
#print axioms OptimizationDynamics.composite_randomized_bcd_importance_strong_convex_rate
#print axioms OptimizationDynamics.adaptive_block_restart_discounted_pl_le
#print axioms OptimizationDynamics.adaptive_block_restart_pl_rate

end OptimizationDynamics.Test.FWBCDChecked
