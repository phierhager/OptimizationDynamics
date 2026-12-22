/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Sequences.Recurrence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Convergence.StochasticOptimization.Basic
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Biased stochastic gradient estimators

Finite-time convergence bounds for stochastic gradient descent with a conditionally
biased gradient estimator
`x (n + 1) = x n - η n • (F (x n) + b n + ξ n)`,
where `b n` is `ℱ n`-measurable (the conditional bias given the past) and `ξ n` is
conditionally centered noise.

## Main results

* `biasedSgd_nonconvex_expected_gradient_sq_le`: smooth nonconvex convergence under
  relative-plus-additive bias and variance ([ajalloeian2020], Theorem 2).
* `biasedSgd_polyak_lojasiewicz_const_step_expected_objective_gap_le`: linear convergence to
  an explicit bias-plus-variance floor under the Polyak–Łojasiewicz inequality
  ([ajalloeian2020], Theorem 1).
* `biasedSgd_strongly_coercive_const_step_mean_square_le`: mean-square contraction to a
  bias-plus-variance neighborhood for strongly coercive drifts.
* `biasedSgd_convex_ergodic_expected_objective_gap_le`: ergodic expected objective bound for
  smooth convex objectives under bounded conditional bias and variance.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {b ξ : ℕ → Ω → E} {x₀ : E}

/-! ### Private helpers for biased stochastic gradients -/

private theorem biased_nonconvex_one_step_expected_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hη : ∀ n, 0 ≤ η n) (hηL : ∀ n, η n * (L : ℝ) ≤ 1)
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    {m ζ B σ2 fmin : ℝ} (_hm : 0 ≤ m) (_hB : 0 ≤ B)
    (hb_bound : ∀ n, ∀ᵐ ω ∂μ,
      ‖b n ω‖ ^ 2 ≤ m * ‖F (robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω)‖ ^ 2 +
        ζ ^ 2)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      B * ‖F (robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω)‖ ^ 2 + σ2)
    (n : ℕ) :
    let x := robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∫ ω, f (x (n + 1) ω) - fmin ∂μ) ≤ (∫ ω, f (x n ω) - fmin ∂μ) -
      (η n * (1 - m - (L : ℝ) * B * η n) / 2) * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) +
      η n * ζ ^ 2 / 2 + (L : ℝ) * η n ^ 2 * σ2 / 2 := by
  let g : ℕ → Ω → E := fun k ω ↦ b k ω + ξ k ω
  let x := robbinsMonro F η g (fun _ ↦ x₀)
  have hgm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (g k) :=
    ((hb_m k).mono (ℱ.mono (Nat.le_succ k))).add (hξm k)
  have hg2 (k : ℕ) : MemLp (g k) 2 μ := (hb2 k).add (hξ2 k)
  have hfacts := mkSGDFacts hF hL η g x₀ hgm hg2
  have hcn := mkCenteredNoiseFacts hL η g ξ x₀ hfacts hξ2 hmean
  have hinner {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  have hbξ_ce : μ[fun ω ↦ ⟪b n ω, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hb_m n)
      (hinner (hb2 n) (hξ2 n)) ((hξ2 n).integrable one_le_two)
    filter_upwards [hpull, hmean n] with ω h1 h2
    change μ[fun ω ↦ ⟪b n ω, ξ n ω⟫_ℝ | ℱ n] ω = _ at h1
    change μ[ξ n | ℱ n] ω = 0 at h2
    rw [h1, h2, map_zero, Pi.zero_apply]
  have hbξ_int_zero : ∫ ω, ⟪b n ω, ξ n ω⟫_ℝ ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le n), integral_congr_ae hbξ_ce]; simp
  have hpt (ω : Ω) : f (x (n + 1) ω) - fmin ≤
      (((((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) + η n / 2 * ‖b n ω‖ ^ 2) -
        η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) +
        (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) + (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2) := by
    have hdesc := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hdiff : x (n + 1) ω - x n ω = -(η n • ((F (x n ω) + b n ω) + ξ n ω)) := by
      dsimp only [x, g]; rw [robbinsMonro_succ]; abel_nf
    have hinner_id : 2 * ⟪F (x n ω), F (x n ω) + b n ω⟫_ℝ =
        ‖F (x n ω)‖ ^ 2 + ‖F (x n ω) + b n ω‖ ^ 2 - ‖b n ω‖ ^ 2 := by
      rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq]
      ring
    have hnorm_sq : ‖(F (x n ω) + b n ω) + ξ n ω‖ ^ 2 =
        ‖F (x n ω) + b n ω‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ +
          2 * ⟪b n ω, ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := by
      rw [norm_add_sq_real (F (x n ω) + b n ω) (ξ n ω), inner_add_left]
      ring
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (hη n), mul_pow, inner_add_right] at hdesc
    have hFb_sq : 0 ≤ η n / 2 * (1 - (L : ℝ) * η n) * ‖F (x n ω) + b n ω‖ ^ 2 := by
      have : 0 ≤ 1 - (L : ℝ) * η n := by linarith [hηL n]
      exact mul_nonneg (mul_nonneg (div_nonneg (hη n) zero_le_two) this) (sq_nonneg _)
    have hη_id : η n * ⟪F (x n ω), F (x n ω) + b n ω⟫_ℝ =
        η n / 2 * ‖F (x n ω)‖ ^ 2 + η n / 2 * ‖F (x n ω) + b n ω‖ ^ 2 -
          η n / 2 * ‖b n ω‖ ^ 2 := by
      have := congrArg (fun t ↦ η n / 2 * t) hinner_id
      linarith
    have hL_sq : (L : ℝ) * η n ^ 2 / 2 * ‖(F (x n ω) + b n ω) + ξ n ω‖ ^ 2 =
        (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + b n ω‖ ^ 2 +
          (L : ℝ) * η n ^ 2 * ⟪F (x n ω), ξ n ω⟫_ℝ +
          (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ +
          (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 := by
      rw [hnorm_sq]; ring
    linarith
  have hi0 : Integrable (fun ω ↦ f (x n ω) - fmin) μ :=
    (hfacts.integrable_obj n).sub (integrable_const fmin)
  have hi1 : Integrable (fun ω ↦ f (x (n + 1) ω) - fmin) μ :=
    (hfacts.integrable_obj (n + 1)).sub (integrable_const fmin)
  have hiG : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2) μ := hfacts.integrable_grad_sq n
  have hiB : Integrable (fun ω ↦ ‖b n ω‖ ^ 2) μ := (hb2 n).norm.integrable_sq
  have hiFξ : Integrable (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ) μ := hinner (hfacts.memLp_grad n) (hξ2 n)
  have hibξ : Integrable (fun ω ↦ ⟪b n ω, ξ n ω⟫_ℝ) μ := hinner (hb2 n) (hξ2 n)
  have hiξ : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := (hξ2 n).norm.integrable_sq
  have hiG' : Integrable (fun ω ↦ η n / 2 * ‖F (x n ω)‖ ^ 2) μ := hiG.const_mul _
  have hiB' : Integrable (fun ω ↦ η n / 2 * ‖b n ω‖ ^ 2) μ := hiB.const_mul _
  have hiFξ' : Integrable (fun ω ↦ η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) μ :=
    hiFξ.const_mul _
  have hibξ' : Integrable (fun ω ↦ (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) μ :=
    hibξ.const_mul _
  have hiξ' : Integrable (fun ω ↦ (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2) μ := hiξ.const_mul _
  have h1 : Integrable (fun ω ↦ f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) μ := hi0.sub hiG'
  have h2 : Integrable (fun ω ↦ (f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
      η n / 2 * ‖b n ω‖ ^ 2) μ := h1.add hiB'
  have h3 : Integrable (fun ω ↦ ((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
      η n / 2 * ‖b n ω‖ ^ 2) - η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) μ :=
    h2.sub hiFξ'
  have h4 : Integrable (fun ω ↦ (((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
      η n / 2 * ‖b n ω‖ ^ 2) - η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) +
      (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) μ := h3.add hibξ'
  have hi_rhs : Integrable (fun ω ↦ ((((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
      η n / 2 * ‖b n ω‖ ^ 2) - η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) +
      (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) +
      (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2) μ := h4.add hiξ'
  have hmono := integral_mono hi1 hi_rhs hpt
  have hrhs_eq : (∫ ω, ((((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
        η n / 2 * ‖b n ω‖ ^ 2) - η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) +
        (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) +
        (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 ∂μ) =
      (∫ ω, f (x n ω) - fmin ∂μ) - η n / 2 * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) +
        η n / 2 * (∫ ω, ‖b n ω‖ ^ 2 ∂μ) + (L : ℝ) * η n ^ 2 / 2 * (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
    calc _ = (∫ ω, (((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
          η n / 2 * ‖b n ω‖ ^ 2) - η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) +
          (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 ∂μ := integral_add h4 hiξ'
      _ = ((∫ ω, ((f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
          η n / 2 * ‖b n ω‖ ^ 2) - η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 ∂μ := by rw [integral_add h3 hibξ']
      _ = (((∫ ω, (f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2) +
          η n / 2 * ‖b n ω‖ ^ 2 ∂μ) -
          ∫ ω, η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 ∂μ := by rw [integral_sub h2 hiFξ']
      _ = ((((∫ ω, f (x n ω) - fmin - η n / 2 * ‖F (x n ω)‖ ^ 2 ∂μ) +
          ∫ ω, η n / 2 * ‖b n ω‖ ^ 2 ∂μ) -
          ∫ ω, η n * (1 - (L : ℝ) * η n) * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 ∂μ := by rw [integral_add h1 hiB']
      _ = _ := by
          rw [integral_sub hi0 hiG', integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const_mul, hcn.integral_inner_grad_noise n,
            hbξ_int_zero, mul_zero, mul_zero, sub_zero, add_zero]
  rw [hrhs_eq] at hmono
  have hb_int : (∫ ω, ‖b n ω‖ ^ 2 ∂μ) ≤ m * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + ζ ^ 2 := by
    have hm' : Integrable (fun ω ↦ m * ‖F (x n ω)‖ ^ 2 + ζ ^ 2) μ :=
      (hiG.const_mul m).add (integrable_const (ζ ^ 2))
    have hle := integral_mono_ae hiB hm' (hb_bound n)
    rw [integral_add (hiG.const_mul m) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hle
    exact hle
  have hvar_int : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤ B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + σ2 := by
    have hsum : Integrable (fun ω ↦ B * ‖F (x n ω)‖ ^ 2 + σ2) μ :=
      (hiG.const_mul B).add (integrable_const σ2)
    have hvar' : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤ ∫ ω, B * ‖F (x n ω)‖ ^ 2 + σ2 ∂μ := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_mono_ae integrable_condExp hsum (hvar n)
    rw [integral_add (hiG.const_mul B) (integrable_const σ2), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hvar'
    exact hvar'
  have hηnn : 0 ≤ η n / 2 := div_nonneg (hη n) zero_le_two
  have hLnn : 0 ≤ (L : ℝ) * η n ^ 2 / 2 := by positivity
  have h1m := mul_le_mul_of_nonneg_left hb_int hηnn
  have h2m := mul_le_mul_of_nonneg_left hvar_int hLnn
  dsimp only [x, g] at hmono h1m h2m ⊢
  linarith

/-! ### 1. Biased smooth nonconvex SGD -/

/-- **Smooth nonconvex SGD with biased gradient estimators.** Under `L`-smoothness,
`ℱ n`-measurable bias `b n` satisfying `‖b n‖² ≤ m ‖F (x n)‖² + ζ²` (`0 ≤ m < 1`),
conditionally centered noise `ξ n` with `μ[‖ξ n‖² | ℱ n] ≤ B ‖F (x n)‖² + σ2`, and step
sizes satisfying `η n * L ≤ 1` and `2 * L * B * η n ≤ 1 - m`, the weighted expected squared
gradient norm decays as `O(1 / ∑ η n)` plus the irreducible bias floor `2 ζ² / (1 - m)`.
This differs from [ajalloeian2020], Theorem 2, by using a general real Hilbert space,
filtered conditional variance, and explicit `robbinsMonro` iterates. -/
@[main_result, cite ajalloeian2020 "Theorem 2, nonconvex biased SGD" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(1/T) + O(η) + 2 ζ²/(1 - m) weighted squared gradient norm")]
theorem biasedSgd_nonconvex_expected_gradient_sq_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    (hη : ∀ n, 0 ≤ η n) {m ζ B σ2 : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : 0 ≤ B)
    (hstep1 : ∀ n, η n * (L : ℝ) ≤ 1)
    (hstep2 : ∀ n, 2 * (L : ℝ) * B * η n ≤ 1 - m)
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hb_bound : ∀ n, ∀ᵐ ω ∂μ, ‖b n ω‖ ^ 2 ≤
      m * ‖F (robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω)‖ ^ 2 + ζ ^ 2)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      B * ‖F (robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω)‖ ^ 2 + σ2)
    {T : ℕ} (hT : 0 < ∑ n ∈ range T, η n) :
    let x := robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∑ n ∈ range T, η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) / (∑ n ∈ range T, η n) ≤
      (4 * (f x₀ - fmin) + 2 * (L : ℝ) * σ2 * ∑ n ∈ range T, η n ^ 2) /
        ((1 - m) * ∑ n ∈ range T, η n) + 2 * ζ ^ 2 / (1 - m) := by
  let g : ℕ → Ω → E := fun k ω ↦ b k ω + ξ k ω
  let x := robbinsMonro F η g (fun _ ↦ x₀)
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hrec (n : ℕ) : (1 - m) / 4 * (η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤
      (∫ ω, f (x n ω) - fmin ∂μ) - (∫ ω, f (x (n + 1) ω) - fmin ∂μ) +
        η n * ζ ^ 2 / 2 + (L : ℝ) * η n ^ 2 * σ2 / 2 := by
    have hone := biased_nonconvex_one_step_expected_le (fmin := fmin) hF hL hη hstep1
      hb_m hb2 hξm hξ2 hmean hm0 hB hb_bound hvar n
    have hcoeff : (1 - m) / 4 * η n ≤ η n * (1 - m - (L : ℝ) * B * η n) / 2 := by
      have h12 : (1 - m) / 2 ≤ 1 - m - (L : ℝ) * B * η n := by linarith [hstep2 n]
      nlinarith [mul_le_mul_of_nonneg_left h12 (hη n)]
    have hG0 : 0 ≤ ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    dsimp only [x, g] at hone ⊢
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hG0]
  have htel : (1 - m) / 4 * ∑ n ∈ range T, η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ ≤
      (f x₀ - fmin) + (∑ n ∈ range T, η n) * ζ ^ 2 / 2 +
        (L : ℝ) * σ2 * (∑ n ∈ range T, η n ^ 2) / 2 := by
    have hsum_rec : ∀ k, (1 - m) / 4 * ∑ n ∈ range k, η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ ≤
        ((∫ ω, f (x 0 ω) - fmin ∂μ) - (∫ ω, f (x k ω) - fmin ∂μ)) +
          ∑ n ∈ range k, (η n * ζ ^ 2 / 2 + (L : ℝ) * η n ^ 2 * σ2 / 2) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ, mul_add, sum_range_succ]
        have hj := hrec j
        linarith
    have h0 : (∫ ω, f (x 0 ω) - fmin ∂μ) = f x₀ - fmin := by
      dsimp only [x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
    have hT0 : 0 ≤ ∫ ω, f (x T ω) - fmin ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (x T ω))
    have hsum_b : ∑ n ∈ range T, (η n * ζ ^ 2 / 2 + (L : ℝ) * η n ^ 2 * σ2 / 2) =
        (∑ n ∈ range T, η n) * ζ ^ 2 / 2 + (L : ℝ) * σ2 * (∑ n ∈ range T, η n ^ 2) / 2 := by
      rw [sum_add_distrib, ← sum_div, ← sum_div, ← sum_mul]
      congr 1
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ by ring
    linarith [hsum_rec T]
  rw [div_add_div _ _ (mul_pos h1m hT).ne' h1m.ne',
    div_le_div_iff₀ hT (mul_pos (mul_pos h1m hT) h1m)]
  have hgoal := mul_le_mul_of_nonneg_right htel
    (by positivity : 0 ≤ 4 * (∑ n ∈ range T, η n) * (1 - m))
  nlinarith [mul_pos h1m hT]

/-! ### 2. Biased PL SGD -/

/-- **Constant-step biased SGD under the Polyak–Łojasiewicz inequality.** With bias
`‖b n‖² ≤ m ‖F (x n)‖² + ζ²` (`0 ≤ m < 1`) and variance `μ[‖ξ n‖² | ℱ n] ≤ B ‖F (x n)‖² + σ2`
(`0 ≤ σ2`), a constant step `0 < η0` satisfying `η0 * L ≤ 1`, `2 * L * B * η0 ≤ 1 - m`, and
`η0 * μpl * (1 - m) ≤ 2` yields geometric decay to the explicit bias-plus-variance floor
`(ζ² + L * η0 * σ2) / (μpl * (1 - m))`. This differs from [ajalloeian2020], Theorem 1,
by working in real Hilbert spaces with filtered `robbinsMonro` noise and bias. -/
@[main_result, cite ajalloeian2020 "Theorem 1, PL biased SGD" (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "Geometric decay plus (ζ² + L η σ²)/(μ(1 - m)) floor")]
theorem biasedSgd_polyak_lojasiewicz_const_step_expected_objective_gap_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μpl fmin : ℝ} (hμ : 0 < μpl) (hPL : IsPolyakLojasiewicz μpl f F fmin)
    {η0 m ζ B σ2 : ℝ} (hη0 : 0 < η0) (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : 0 ≤ B) (hσ2 : 0 ≤ σ2)
    (hstep1 : η0 * (L : ℝ) ≤ 1) (hstep2 : 2 * (L : ℝ) * B * η0 ≤ 1 - m)
    (hstep3 : η0 * μpl * (1 - m) ≤ 2)
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hb_bound : ∀ n, ∀ᵐ ω ∂μ, ‖b n ω‖ ^ 2 ≤
      m * ‖F (robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω)‖ ^ 2 +
        ζ ^ 2)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      B * ‖F (robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω)‖ ^ 2 + σ2)
    (n : ℕ) :
    let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∫ ω, f (x n ω) - fmin ∂μ) ≤
      (1 - η0 * μpl * (1 - m) / 2) ^ n * (f x₀ - fmin) +
        (ζ ^ 2 + (L : ℝ) * η0 * σ2) / (μpl * (1 - m)) := by
  let g : ℕ → Ω → E := fun k ω ↦ b k ω + ξ k ω
  let x := robbinsMonro F (fun _ ↦ η0) g (fun _ ↦ x₀)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, f (x k ω) - fmin ∂μ
  have hgm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (g k) :=
    ((hb_m k).mono (ℱ.mono (Nat.le_succ k))).add (hξm k)
  have hg2 (k : ℕ) : MemLp (g k) 2 μ := (hb2 k).add (hξ2 k)
  have hfacts := mkSGDFacts hF hL (fun _ ↦ η0) g x₀ hgm hg2
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hq0 : 0 ≤ 1 - η0 * μpl * (1 - m) / 2 := by linarith
  have hq1 : 1 - η0 * μpl * (1 - m) / 2 < 1 := by
    have : 0 < η0 * μpl * (1 - m) := mul_pos (mul_pos hη0 hμ) h1m
    linarith
  have hrec (k : ℕ) : u (k + 1) ≤ (1 - η0 * μpl * (1 - m) / 2) * u k +
      (η0 * ζ ^ 2 / 2 + (L : ℝ) * η0 ^ 2 * σ2 / 2) := by
    have hone := biased_nonconvex_one_step_expected_le (fmin := fmin) hF hL (fun _ ↦ hη0.le)
      (fun _ ↦ hstep1) hb_m hb2 hξm hξ2 hmean hm0 hB hb_bound hvar k
    have hcoeff : η0 * (1 - m) / 4 ≤ η0 * (1 - m - (L : ℝ) * B * η0) / 2 := by
      have h12 : (1 - m) / 2 ≤ 1 - m - (L : ℝ) * B * η0 := by linarith [hstep2]
      nlinarith [mul_le_mul_of_nonneg_left h12 hη0.le]
    have hG0 : 0 ≤ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hPL_int : 2 * μpl * u k ≤ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := by
      have hi_gap : Integrable (fun ω ↦ f (x k ω) - fmin) μ :=
        (hfacts.integrable_obj k).sub (integrable_const fmin)
      have hm_int := integral_mono (hi_gap.const_mul (2 * μpl)) (hfacts.integrable_grad_sq k)
        (fun ω ↦ hPL (x k ω))
      rwa [integral_const_mul] at hm_int
    have hηm0 : 0 ≤ η0 * (1 - m) / 4 := mul_nonneg (mul_nonneg hη0.le h1m.le) (by norm_num)
    dsimp only [u, x, g] at hone ⊢
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hG0, mul_le_mul_of_nonneg_left hPL_int hηm0]
  have hpow := le_pow_mul_add_one_sub_pow_mul_div hq0 hq1 hrec n
  have hu0 : u 0 = f x₀ - fmin := by
    dsimp only [u, x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
  have hdiv : (η0 * ζ ^ 2 / 2 + (L : ℝ) * η0 ^ 2 * σ2 / 2) /
      (1 - (1 - η0 * μpl * (1 - m) / 2)) =
      (ζ ^ 2 + (L : ℝ) * η0 * σ2) / (μpl * (1 - m)) := by
    have hηne : η0 ≠ 0 := hη0.ne'
    have hμne : μpl ≠ 0 := hμ.ne'
    have h1mne : 1 - m ≠ 0 := h1m.ne'
    have hden : 1 - (1 - η0 * μpl * (1 - m) / 2) = η0 * μpl * (1 - m) / 2 := by ring
    rw [hden]
    field_simp
  rw [hdiv, hu0] at hpow
  have hfloor : (1 - (1 - η0 * μpl * (1 - m) / 2) ^ n) *
      ((ζ ^ 2 + (L : ℝ) * η0 * σ2) / (μpl * (1 - m))) ≤
      (ζ ^ 2 + (L : ℝ) * η0 * σ2) / (μpl * (1 - m)) := by
    have hpos_fl : 0 ≤ (ζ ^ 2 + (L : ℝ) * η0 * σ2) / (μpl * (1 - m)) :=
      div_nonneg (by positivity) (mul_pos hμ h1m).le
    have hpow_le : 0 ≤ (1 - η0 * μpl * (1 - m) / 2) ^ n := pow_nonneg hq0 n
    nlinarith
  linarith

/-! ### 3. Biased strongly coercive SGD -/

/-- **Constant-step biased SGD for strongly coercive drifts.** If `F` is `κ`-coercive at
`xStar` with linear growth `‖F v‖ ≤ L * ‖v - xStar‖`, `b n` is `ℱ n`-measurable with
`‖b n‖ ≤ ζ` a.e., and `ξ n` is conditionally centered with
`μ[‖ξ n‖² | ℱ n] ≤ B ‖x n - xStar‖² + σ2`, then for `0 < η0` with
`2 * (2 * L² + B) * η0 ≤ κ` and `η0 * κ ≤ 1`, the expected squared distance contracts linearly
to the bias-plus-variance floor `(2 / κ² + 2 * η0 / κ) * ζ² + η0 * σ2 / κ`. This differs from
[bottou2018], Section 4.3, by handling additive `ℱ n`-adapted bias in real Hilbert spaces. -/
@[main_result, cite bottou2018 "Section 4.3, biased gradient estimates" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Geometric decay plus O(ζ²/κ² + η σ²/κ) floor")]
theorem biasedSgd_strongly_coercive_const_step_mean_square_le
    {xStar : E} {κ L_lip : ℝ} (hκ : 0 < κ)
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hL : LipschitzWith L F) (hlip : ∀ v, ‖F v‖ ≤ L_lip * ‖v - xStar‖)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    {η0 ζ B σ2 : ℝ} (hη0 : 0 < η0) (hζ : 0 ≤ ζ) (_hB : 0 ≤ B) (hσ2 : 0 ≤ σ2)
    (hstep1 : 2 * (2 * L_lip ^ 2 + B) * η0 ≤ κ) (hstep2 : η0 * κ ≤ 1)
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hb_bound : ∀ n, ∀ᵐ ω ∂μ, ‖b n ω‖ ≤ ζ)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      B * ‖robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω - xStar‖ ^ 2 +
        σ2)
    (n : ℕ) :
    let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) ≤
      (1 - κ * η0) ^ n * ‖x₀ - xStar‖ ^ 2 +
        (2 / κ ^ 2 + 2 * η0 / κ) * ζ ^ 2 + η0 * σ2 / κ := by
  let g : ℕ → Ω → E := fun k ω ↦ b k ω + ξ k ω
  let x := robbinsMonro F (fun _ ↦ η0) g (fun _ ↦ x₀)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  have hgm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (g k) :=
    ((hb_m k).mono (ℱ.mono (Nat.le_succ k))).add (hξm k)
  have hg2 (k : ℕ) : MemLp (g k) 2 μ := (hb2 k).add (hξ2 k)
  have hfacts := mkSGDFacts hf hL (fun _ ↦ η0) g x₀ hgm hg2
  have hcn := mkCenteredNoiseFacts hL (fun _ ↦ η0) g ξ x₀ hfacts hξ2 hmean
  have hinner {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  have hq0 : 0 ≤ 1 - κ * η0 := by linarith
  have hq1 : 1 - κ * η0 < 1 := by linarith [mul_pos hκ hη0]
  have hrec (k : ℕ) : u (k + 1) ≤ (1 - κ * η0) * u k +
      ((2 * η0 / κ + 2 * η0 ^ 2) * ζ ^ 2 + η0 ^ 2 * σ2) := by
    have hb_ce : μ[fun ω ↦ ⟪b k ω, ξ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hb_m k)
        (hinner (hb2 k) (hξ2 k)) ((hξ2 k).integrable one_le_two)
      filter_upwards [hpull, hmean k] with ω h1 h2
      change μ[fun ω ↦ ⟪b k ω, ξ k ω⟫_ℝ | ℱ k] ω = _ at h1
      change μ[ξ k | ℱ k] ω = 0 at h2
      rw [h1, h2, map_zero, Pi.zero_apply]
    have hbξ_zero : ∫ ω, ⟪b k ω, ξ k ω⟫_ℝ ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hb_ce]; simp
    have hpt (ω : Ω) : ‖x (k + 1) ω - xStar‖ ^ 2 ≤
        (((1 - 2 * κ * η0 + 2 * L_lip ^ 2 * η0 ^ 2 + κ / 2 * η0) * ‖x k ω - xStar‖ ^ 2 +
          (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) -
          2 * η0 * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
          2 * η0 ^ 2 * ⟪F (x k ω), ξ k ω⟫_ℝ +
          2 * η0 ^ 2 * ⟪b k ω, ξ k ω⟫_ℝ) +
          η0 ^ 2 * ‖ξ k ω‖ ^ 2 := by
      have hdiff : x (k + 1) ω - xStar =
          (x k ω - xStar) - η0 • ((F (x k ω) + b k ω) + ξ k ω) := by
        dsimp only [x, g]; rw [robbinsMonro_succ]; abel_nf
      have hnorm_sq : ‖(F (x k ω) + b k ω) + ξ k ω‖ ^ 2 =
          ‖F (x k ω) + b k ω‖ ^ 2 + 2 * ⟪F (x k ω), ξ k ω⟫_ℝ +
            2 * ⟪b k ω, ξ k ω⟫_ℝ + ‖ξ k ω‖ ^ 2 := by
        rw [norm_add_sq_real (F (x k ω) + b k ω) (ξ k ω), inner_add_left]
        ring
      have hFb_sq : ‖F (x k ω) + b k ω‖ ^ 2 ≤
          2 * L_lip ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖b k ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F (x k ω)) (b k ω)) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hlip (x k ω)) 2
        rw [mul_pow] at h2
        nlinarith [sq_nonneg (‖F (x k ω)‖ - ‖b k ω‖)]
      have hyoung : -2 * ⟪x k ω - xStar, b k ω⟫_ℝ ≤
          κ / 2 * ‖x k ω - xStar‖ ^ 2 + (2 / κ) * ‖b k ω‖ ^ 2 := by
        have hcs := abs_real_inner_le_norm (x k ω - xStar) (b k ω)
        have hneg : -⟪x k ω - xStar, b k ω⟫_ℝ ≤ ‖x k ω - xStar‖ * ‖b k ω‖ :=
          (neg_le_abs _).trans (by simpa only [abs_neg] using hcs)
        have hκ2 : 0 < κ / 2 := half_pos hκ
        have hsq : 0 ≤ (Real.sqrt (κ / 2) * ‖x k ω - xStar‖ -
            (Real.sqrt (κ / 2))⁻¹ * ‖b k ω‖) ^ 2 := sq_nonneg _
        have hk_sqrt : Real.sqrt (κ / 2) * (Real.sqrt (κ / 2))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hκ2).ne'
        have hsq_exp : 2 * (‖x k ω - xStar‖ * ‖b k ω‖) ≤
            κ / 2 * ‖x k ω - xStar‖ ^ 2 + (2 / κ) * ‖b k ω‖ ^ 2 := by
          have hexp : (Real.sqrt (κ / 2) * ‖x k ω - xStar‖ -
              (Real.sqrt (κ / 2))⁻¹ * ‖b k ω‖) ^ 2 =
              κ / 2 * ‖x k ω - xStar‖ ^ 2 -
                2 * (Real.sqrt (κ / 2) * (Real.sqrt (κ / 2))⁻¹) *
                  (‖x k ω - xStar‖ * ‖b k ω‖) +
                (2 / κ) * ‖b k ω‖ ^ 2 := by
            rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hκ2.le, inv_pow, Real.sq_sqrt hκ2.le]
            have hκne : κ ≠ 0 := hκ.ne'
            have hdiv_inv : (κ / 2)⁻¹ = 2 / κ := by field_simp
            rw [hdiv_inv]
            ring
          rw [hk_sqrt, mul_one] at hexp
          linarith
        linarith
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, inner_add_right, inner_add_right,
        real_inner_comm (F (x k ω)) (x k ω - xStar), real_inner_comm (b k ω) (x k ω - xStar),
        norm_smul, Real.norm_of_nonneg hη0.le, mul_pow, hnorm_sq]
      have hcomm : ⟪b k ω, x k ω - xStar⟫_ℝ = ⟪x k ω - xStar, b k ω⟫_ℝ := real_inner_comm _ _
      have hmo := mul_le_mul_of_nonneg_left (hmono (x k ω)) hη0.le
      have hyo := mul_le_mul_of_nonneg_left hyoung hη0.le
      have hFbo := mul_le_mul_of_nonneg_left hFb_sq (sq_nonneg η0)
      have hcomm2 : ⟪F (x k ω), x k ω - xStar⟫_ℝ = ⟪F (x k ω), x k ω - xStar⟫_ℝ := rfl
      have hrw1 : η0 * (κ / 2 * ‖x k ω - xStar‖ ^ 2 + 2 / κ * ‖b k ω‖ ^ 2) =
          κ / 2 * η0 * ‖x k ω - xStar‖ ^ 2 + (2 * η0 / κ) * ‖b k ω‖ ^ 2 := by ring
      have hrw2 : η0 ^ 2 * (2 * L_lip ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖b k ω‖ ^ 2) =
          2 * L_lip ^ 2 * η0 ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * η0 ^ 2 * ‖b k ω‖ ^ 2 := by ring
      have hrw3 : η0 * (κ * ‖x k ω - xStar‖ ^ 2) = κ * η0 * ‖x k ω - xStar‖ ^ 2 := by ring
      rw [hrw1] at hyo
      rw [hrw2] at hFbo
      rw [hrw3] at hmo
      rw [hcomm]
      linarith
    have hi_d := hfacts.integrable_dist_sq xStar k
    have hi_d1 := hfacts.integrable_dist_sq xStar (k + 1)
    have hi_b : Integrable (fun ω ↦ ‖b k ω‖ ^ 2) μ := (hb2 k).norm.integrable_sq
    have hi_xξ : Integrable (fun ω ↦ ⟪x k ω - xStar, ξ k ω⟫_ℝ) μ :=
      hinner ((hfacts.memLp_two k).sub (memLp_const xStar)) (hξ2 k)
    have hi_Fξ : Integrable (fun ω ↦ ⟪F (x k ω), ξ k ω⟫_ℝ) μ := hinner (hfacts.memLp_grad k) (hξ2 k)
    have hi_bξ : Integrable (fun ω ↦ ⟪b k ω, ξ k ω⟫_ℝ) μ := hinner (hb2 k) (hξ2 k)
    have hi_ξ : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ := (hξ2 k).norm.integrable_sq
    let c0 := 1 - 2 * κ * η0 + 2 * L_lip ^ 2 * η0 ^ 2 + κ / 2 * η0
    have h1 : Integrable (fun ω ↦ c0 * ‖x k ω - xStar‖ ^ 2 +
        (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) μ :=
      (hi_d.const_mul _).add (hi_b.const_mul _)
    have h2 : Integrable (fun ω ↦ (c0 * ‖x k ω - xStar‖ ^ 2 +
        (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) - 2 * η0 * ⟪x k ω - xStar, ξ k ω⟫_ℝ) μ :=
      h1.sub (hi_xξ.const_mul _)
    have h3 : Integrable (fun ω ↦ ((c0 * ‖x k ω - xStar‖ ^ 2 +
        (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) - 2 * η0 * ⟪x k ω - xStar, ξ k ω⟫_ℝ) +
        2 * η0 ^ 2 * ⟪F (x k ω), ξ k ω⟫_ℝ) μ := h2.add (hi_Fξ.const_mul _)
    have h4 : Integrable (fun ω ↦ (((c0 * ‖x k ω - xStar‖ ^ 2 +
        (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) - 2 * η0 * ⟪x k ω - xStar, ξ k ω⟫_ℝ) +
        2 * η0 ^ 2 * ⟪F (x k ω), ξ k ω⟫_ℝ) + 2 * η0 ^ 2 * ⟪b k ω, ξ k ω⟫_ℝ) μ :=
      h3.add (hi_bξ.const_mul _)
    have hi_rhs : Integrable (fun ω ↦ ((((c0 * ‖x k ω - xStar‖ ^ 2 +
        (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) - 2 * η0 * ⟪x k ω - xStar, ξ k ω⟫_ℝ) +
        2 * η0 ^ 2 * ⟪F (x k ω), ξ k ω⟫_ℝ) + 2 * η0 ^ 2 * ⟪b k ω, ξ k ω⟫_ℝ) +
        η0 ^ 2 * ‖ξ k ω‖ ^ 2) μ := h4.add (hi_ξ.const_mul _)
    have hmono_int := integral_mono hi_d1 hi_rhs fun ω ↦ by
      have := hpt ω; dsimp only [c0]; linarith
    have hrhs_eq : (∫ ω, ((((c0 * ‖x k ω - xStar‖ ^ 2 +
          (2 * η0 / κ + 2 * η0 ^ 2) * ‖b k ω‖ ^ 2) - 2 * η0 * ⟪x k ω - xStar, ξ k ω⟫_ℝ) +
          2 * η0 ^ 2 * ⟪F (x k ω), ξ k ω⟫_ℝ) + 2 * η0 ^ 2 * ⟪b k ω, ξ k ω⟫_ℝ) +
          η0 ^ 2 * ‖ξ k ω‖ ^ 2 ∂μ) =
        c0 * u k + (2 * η0 / κ + 2 * η0 ^ 2) * (∫ ω, ‖b k ω‖ ^ 2 ∂μ) +
          η0 ^ 2 * (∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) := by
      rw [integral_add h4 (hi_ξ.const_mul _), integral_add h3 (hi_bξ.const_mul _),
        integral_add h2 (hi_Fξ.const_mul _), integral_sub h1 (hi_xξ.const_mul _),
        integral_add (hi_d.const_mul _) (hi_b.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul,
        hcn.integral_inner_sub_noise xStar k, hcn.integral_inner_grad_noise k, hbξ_zero]
      ring
    rw [hrhs_eq] at hmono_int
    have hb_int : (∫ ω, ‖b k ω‖ ^ 2 ∂μ) ≤ ζ ^ 2 := by
      have hle : (fun ω ↦ ‖b k ω‖ ^ 2) ≤ᵐ[μ] fun _ ↦ ζ ^ 2 := by
        filter_upwards [hb_bound k] with ω hω
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      have hmi := integral_mono_ae hi_b (integrable_const _) hle
      simpa only [integral_const, probReal_univ, one_smul] using hmi
    have hvar_int : (∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) ≤ B * u k + σ2 := by
      have hsum : Integrable (fun ω ↦ B * ‖x k ω - xStar‖ ^ 2 + σ2) μ :=
        (hi_d.const_mul B).add (integrable_const σ2)
      have hvar' : (∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) ≤ ∫ ω, B * ‖x k ω - xStar‖ ^ 2 + σ2 ∂μ := by
        rw [← integral_condExp (ℱ.le k)]
        exact integral_mono_ae integrable_condExp hsum (hvar k)
      rw [integral_add (hi_d.const_mul B) (integrable_const σ2), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hvar'
      exact hvar'
    have hu_nn : 0 ≤ u k := integral_nonneg fun ω ↦ sq_nonneg _
    have hstep_le : c0 + B * η0 ^ 2 ≤ 1 - κ * η0 := by
      dsimp only [c0]
      nlinarith [mul_le_mul_of_nonneg_right hstep1 hη0.le]
    nlinarith [mul_le_mul_of_nonneg_left hb_int (by positivity : 0 ≤ 2 * η0 / κ + 2 * η0 ^ 2),
      mul_le_mul_of_nonneg_left hvar_int (sq_nonneg η0),
      mul_le_mul_of_nonneg_right hstep_le hu_nn]
  have hpow := le_pow_mul_add_one_sub_pow_mul_div hq0 hq1 hrec n
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u, x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
  have hdiv : ((2 * η0 / κ + 2 * η0 ^ 2) * ζ ^ 2 + η0 ^ 2 * σ2) / (1 - (1 - κ * η0)) =
      (2 / κ ^ 2 + 2 * η0 / κ) * ζ ^ 2 + η0 * σ2 / κ := by
    have hηne : η0 ≠ 0 := hη0.ne'
    have hκne : κ ≠ 0 := hκ.ne'
    have hden : 1 - (1 - κ * η0) = κ * η0 := by ring
    rw [hden]
    field_simp
  rw [hdiv, hu0] at hpow
  have hfloor : (1 - (1 - κ * η0) ^ n) *
      ((2 / κ ^ 2 + 2 * η0 / κ) * ζ ^ 2 + η0 * σ2 / κ) ≤
      (2 / κ ^ 2 + 2 * η0 / κ) * ζ ^ 2 + η0 * σ2 / κ := by
    have hpos_fl : 0 ≤ (2 / κ ^ 2 + 2 * η0 / κ) * ζ ^ 2 + η0 * σ2 / κ := by positivity
    have hpow_le : 0 ≤ (1 - κ * η0) ^ n := pow_nonneg hq0 n
    nlinarith
  have _ := hζ
  linarith

/-! ### 4. Biased smooth convex SGD -/

/-- **Ergodic objective bound for smooth convex biased SGD.** Under convexity,
`L`-smoothness, minimizer `F xStar = 0`, bounded iterates `‖x n - xStar‖ ≤ R` a.e.,
`ℱ n`-measurable bias `‖b n‖ ≤ β n` a.e. (`0 ≤ β n`), conditionally centered noise with
`μ[‖ξ n‖² | ℱ n] ≤ σ2` (`0 ≤ σ2`), and stepsizes `4 * η n * L ≤ 1`, the expected
averaged objective gap is bounded by the unbiased ergodic rate plus the explicit bias
penalty `(2 * R * ∑ η n * β n + 2 * ∑ η n² * β n²) / ∑ η n`. This differs from
[ajalloeian2020] by analyzing smooth convex ergodic averages with adapted bias in Hilbert spaces. -/
@[main_result, cite ajalloeian2020 "Section 3, biased SGD with bounded bias"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "unbiased ergodic rate plus O(R ∑ η β / ∑ η) bias error")]
theorem biasedSgd_convex_ergodic_expected_objective_gap_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    (hη : ∀ n, 0 ≤ η n) (hstep : ∀ n, 4 * η n * (L : ℝ) ≤ 1)
    {R σ2 : ℝ} (_hR : 0 ≤ R) (_hσ2 : 0 ≤ σ2) {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hx_bound : ∀ n, ∀ᵐ ω ∂μ,
      ‖robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω - xStar‖ ≤ R)
    (hb_bound : ∀ n, ∀ᵐ ω ∂μ, ‖b n ω‖ ≤ β n)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2)
    {T : ℕ} (hT : 0 < ∑ n ∈ range T, η n) :
    let x := robbinsMonro F η (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      (‖x₀ - xStar‖ ^ 2 + 2 * R * ∑ n ∈ range T, η n * β n +
        2 * ∑ n ∈ range T, η n ^ 2 * β n ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2) /
        ∑ n ∈ range T, η n := by
  let g : ℕ → Ω → E := fun k ω ↦ b k ω + ξ k ω
  let x := robbinsMonro F η g (fun _ ↦ x₀)
  have hgm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (g k) :=
    ((hb_m k).mono (ℱ.mono (Nat.le_succ k))).add (hξm k)
  have hg2 (k : ℕ) : MemLp (g k) 2 μ := (hb2 k).add (hξ2 k)
  have hfacts := mkSGDFacts hF hL η g x₀ hgm hg2
  have hcn := mkCenteredNoiseFacts hL η g ξ x₀ hfacts hξ2 hmean
  have hinner {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  have hlower (y : E) : f xStar ≤ f y := by
    have h := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ y) (hF xStar)
    rw [innerSL_apply_apply, hmin, inner_zero_left] at h
    linarith
  have hgrad_le (u : E) : ‖F u‖ ^ 2 ≤ 2 * (L : ℝ) * (f u - f xStar) := by
    by_cases hLpos : 0 < (L : ℝ)
    · exact gradientStep_gradient_norm_sq_le_objective_gap hF hL hLpos hlower u
    · have hL0 : (L : ℝ) = 0 := le_antisymm (not_lt.mp hLpos) L.coe_nonneg
      have hdist : ‖F u - F xStar‖ ≤ 0 := by
        simpa only [hL0, zero_mul] using hL.norm_sub_le u xStar
      have hFu : F u = 0 := by
        have := norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _))
        rwa [hmin, sub_zero] at this
      rw [hFu, norm_zero, zero_pow two_ne_zero, hL0, mul_zero, zero_mul]
  have hrec (n : ℕ) : η n * (∫ ω, f (x n ω) - f xStar ∂μ) ≤
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) - (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) +
        2 * R * η n * β n + 2 * η n ^ 2 * β n ^ 2 + η n ^ 2 * σ2 := by
    have hbξ_ce : μ[fun ω ↦ ⟪b n ω, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
      have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hb_m n)
        (hinner (hb2 n) (hξ2 n)) ((hξ2 n).integrable one_le_two)
      filter_upwards [hpull, hmean n] with ω h1 h2
      change μ[fun ω ↦ ⟪b n ω, ξ n ω⟫_ℝ | ℱ n] ω = _ at h1
      change μ[ξ n | ℱ n] ω = 0 at h2
      rw [h1, h2, map_zero, Pi.zero_apply]
    have hbξ_zero : ∫ ω, ⟪b n ω, ξ n ω⟫_ℝ ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le n), integral_congr_ae hbξ_ce]; simp
    have hpt (ω : Ω) : ‖x (n + 1) ω - xStar‖ ^ 2 ≤
        (((‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar) -
          2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ + 2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2 +
          2 * η n ^ 2 * ‖b n ω‖ ^ 2) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ +
          2 * η n ^ 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + 2 * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) +
          η n ^ 2 * ‖ξ n ω‖ ^ 2) := by
      have hdiff : x (n + 1) ω - xStar =
          (x n ω - xStar) - η n • ((F (x n ω) + b n ω) + ξ n ω) := by
        dsimp only [x, g]; rw [robbinsMonro_succ]; abel_nf
      have hnorm_sq : ‖(F (x n ω) + b n ω) + ξ n ω‖ ^ 2 =
          ‖F (x n ω) + b n ω‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ +
            2 * ⟪b n ω, ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := by
        rw [norm_add_sq_real (F (x n ω) + b n ω) (ξ n ω), inner_add_left]
        ring
      have hFb_sq : ‖F (x n ω) + b n ω‖ ^ 2 ≤ 2 * ‖F (x n ω)‖ ^ 2 + 2 * ‖b n ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F (x n ω)) (b n ω)) 2
        nlinarith [sq_nonneg (‖F (x n ω)‖ - ‖b n ω‖)]
      have hcvx : f (x n ω) - f xStar ≤ ⟪F (x n ω), x n ω - xStar⟫_ℝ := by
        have h := hf.fderiv_apply_sub_le (mem_univ (x n ω)) (mem_univ xStar) (hF (x n ω))
        rw [innerSL_apply_apply, ← neg_sub (x n ω) xStar, inner_neg_right] at h
        linarith
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, inner_add_right, inner_add_right,
        real_inner_comm (F (x n ω)), real_inner_comm (b n ω), norm_smul,
        Real.norm_of_nonneg (hη n), mul_pow, hnorm_sq]
      nlinarith [mul_le_mul_of_nonneg_left hcvx (mul_nonneg zero_le_two (hη n)),
        mul_le_mul_of_nonneg_left hFb_sq (sq_nonneg (η n))]
    have hi_d := hfacts.integrable_dist_sq xStar n
    have hi_d1 := hfacts.integrable_dist_sq xStar (n + 1)
    have hi_gap : Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
      (hfacts.integrable_obj n).sub (integrable_const _)
    have hi_grad := hfacts.integrable_grad_sq n
    have hi_b : Integrable (fun ω ↦ ‖b n ω‖ ^ 2) μ := (hb2 n).norm.integrable_sq
    have hi_xb : Integrable (fun ω ↦ ⟪x n ω - xStar, b n ω⟫_ℝ) μ :=
      hinner ((hfacts.memLp_two n).sub (memLp_const xStar)) (hb2 n)
    have hi_xξ : Integrable (fun ω ↦ ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
      hinner ((hfacts.memLp_two n).sub (memLp_const xStar)) (hξ2 n)
    have hi_Fξ : Integrable (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ) μ := hinner (hfacts.memLp_grad n) (hξ2 n)
    have hi_bξ : Integrable (fun ω ↦ ⟪b n ω, ξ n ω⟫_ℝ) μ := hinner (hb2 n) (hξ2 n)
    have hi_ξ : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := (hξ2 n).norm.integrable_sq
    have h1 : Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) μ :=
      hi_d.sub (hi_gap.const_mul _)
    have h2 : Integrable (fun ω ↦ (‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
        2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) μ := h1.sub (hi_xb.const_mul _)
    have h3 : Integrable (fun ω ↦ ((‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
        2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) + 2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) μ :=
      h2.add (hi_grad.const_mul _)
    have h4 : Integrable (fun ω ↦ (((‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
        2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) + 2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) +
        2 * η n ^ 2 * ‖b n ω‖ ^ 2) μ := h3.add (hi_b.const_mul _)
    have h5 : Integrable (fun ω ↦ ((((‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
        2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) + 2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) +
        2 * η n ^ 2 * ‖b n ω‖ ^ 2) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
      h4.sub (hi_xξ.const_mul _)
    have h6 : Integrable (fun ω ↦ (((((‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
        2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) + 2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) +
        2 * η n ^ 2 * ‖b n ω‖ ^ 2) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) +
        2 * η n ^ 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) μ := h5.add (hi_Fξ.const_mul _)
    have h7 : Integrable (fun ω ↦ ((((((‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
        2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) + 2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) +
        2 * η n ^ 2 * ‖b n ω‖ ^ 2) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) +
        2 * η n ^ 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) + 2 * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) μ :=
      h6.add (hi_bξ.const_mul _)
    have hi_rhs : Integrable (fun ω ↦ (((((((‖x n ω - xStar‖ ^ 2 -
        2 * η n * (f (x n ω) - f xStar)) - 2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) +
        2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) + 2 * η n ^ 2 * ‖b n ω‖ ^ 2) -
        2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) + 2 * η n ^ 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) +
        2 * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) + η n ^ 2 * ‖ξ n ω‖ ^ 2) μ := h7.add (hi_ξ.const_mul _)
    have hmono := integral_mono hi_d1 hi_rhs fun ω ↦ by have := hpt ω; linarith
    have hrhs_eq : (∫ ω, (((((((‖x n ω - xStar‖ ^ 2 -
          2 * η n * (f (x n ω) - f xStar)) - 2 * η n * ⟪x n ω - xStar, b n ω⟫_ℝ) +
          2 * η n ^ 2 * ‖F (x n ω)‖ ^ 2) + 2 * η n ^ 2 * ‖b n ω‖ ^ 2) -
          2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) + 2 * η n ^ 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) +
          2 * η n ^ 2 * ⟪b n ω, ξ n ω⟫_ℝ) + η n ^ 2 * ‖ξ n ω‖ ^ 2 ∂μ) =
        (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) - 2 * η n * (∫ ω, f (x n ω) - f xStar ∂μ) -
          2 * η n * (∫ ω, ⟪x n ω - xStar, b n ω⟫_ℝ ∂μ) +
          2 * η n ^ 2 * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + 2 * η n ^ 2 * (∫ ω, ‖b n ω‖ ^ 2 ∂μ) +
          η n ^ 2 * (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
      rw [integral_add h7 (hi_ξ.const_mul _), integral_add h6 (hi_bξ.const_mul _),
        integral_add h5 (hi_Fξ.const_mul _), integral_sub h4 (hi_xξ.const_mul _),
        integral_add h3 (hi_b.const_mul _), integral_add h2 (hi_grad.const_mul _),
        integral_sub h1 (hi_xb.const_mul _), integral_sub hi_d (hi_gap.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hcn.integral_inner_sub_noise xStar n, hcn.integral_inner_grad_noise n, hbξ_zero]
      ring
    rw [hrhs_eq] at hmono
    have hxb_int : -(∫ ω, ⟪x n ω - xStar, b n ω⟫_ℝ ∂μ) ≤ R * β n := by
      have hi_xb_neg : Integrable (fun ω ↦ -⟪x n ω - xStar, b n ω⟫_ℝ) μ := hi_xb.neg
      have hle : (fun ω ↦ -⟪x n ω - xStar, b n ω⟫_ℝ) ≤ᵐ[μ] fun _ ↦ R * β n := by
        filter_upwards [hx_bound n, hb_bound n] with ω hxω hbω
        have hcs := abs_real_inner_le_norm (x n ω - xStar) (b n ω)
        have hneg : -⟪x n ω - xStar, b n ω⟫_ℝ ≤ ‖x n ω - xStar‖ * ‖b n ω‖ :=
          (neg_le_abs _).trans (by simpa only [abs_neg] using hcs)
        exact hneg.trans (mul_le_mul hxω hbω (norm_nonneg _) (le_trans (norm_nonneg _) hxω))
      have hmi := integral_mono_ae hi_xb_neg (integrable_const _) hle
      simpa only [integral_neg, integral_const, probReal_univ, one_smul] using hmi
    have hb_int : (∫ ω, ‖b n ω‖ ^ 2 ∂μ) ≤ β n ^ 2 := by
      have hle : (fun ω ↦ ‖b n ω‖ ^ 2) ≤ᵐ[μ] fun _ ↦ β n ^ 2 := by
        filter_upwards [hb_bound n] with ω hω
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      have := integral_mono_ae hi_b (integrable_const _) hle
      simpa only [integral_const, probReal_univ, one_smul] using this
    have hvar_int : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤ σ2 := by
      have hvar' : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤ ∫ _ω, σ2 ∂μ := by
        rw [← integral_condExp (ℱ.le n)]
        exact integral_mono_ae integrable_condExp (integrable_const σ2) (hvar n)
      simpa only [integral_const, probReal_univ, one_smul] using hvar'
    have hgrad_int : (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤ 2 * (L : ℝ) * (∫ ω, f (x n ω) - f xStar ∂μ) := by
      have h := integral_mono hi_grad (hi_gap.const_mul (2 * (L : ℝ)))
        (fun ω ↦ hgrad_le (x n ω))
      rwa [integral_const_mul] at h
    have hgap0 : 0 ≤ ∫ ω, f (x n ω) - f xStar ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (x n ω))
    have hcoeff : η n ≤ 2 * η n - 4 * (L : ℝ) * η n ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hstep n) (hη n)]
    have _ := hβ n
    dsimp only [x, g] at hmono ⊢
    nlinarith [mul_le_mul_of_nonneg_left hxb_int (mul_nonneg zero_le_two (hη n)),
      mul_le_mul_of_nonneg_left hb_int (mul_nonneg zero_le_two (sq_nonneg (η n))),
      mul_le_mul_of_nonneg_left hvar_int (sq_nonneg (η n)),
      mul_le_mul_of_nonneg_left hgrad_int (mul_nonneg zero_le_two (sq_nonneg (η n))),
      mul_le_mul_of_nonneg_right hcoeff hgap0]
  have htel : ∑ n ∈ range T, η n * (∫ ω, f (x n ω) - f xStar ∂μ) ≤
      ‖x₀ - xStar‖ ^ 2 + 2 * R * ∑ n ∈ range T, η n * β n +
        2 * ∑ n ∈ range T, η n ^ 2 * β n ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2 := by
    have hsum_rec : ∀ m, ∑ n ∈ range m, η n * (∫ ω, f (x n ω) - f xStar ∂μ) ≤
        ((∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) - ∫ ω, ‖x m ω - xStar‖ ^ 2 ∂μ) +
          ∑ n ∈ range m, (2 * R * η n * β n + 2 * η n ^ 2 * β n ^ 2 + η n ^ 2 * σ2) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ]
        have hk := hrec k
        linarith
    have h0 : (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) = ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
    have hT0 : 0 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hsum_b : ∑ n ∈ range T, (2 * R * η n * β n + 2 * η n ^ 2 * β n ^ 2 + η n ^ 2 * σ2) =
        2 * R * ∑ n ∈ range T, η n * β n + 2 * ∑ n ∈ range T, η n ^ 2 * β n ^ 2 +
          σ2 * ∑ n ∈ range T, η n ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum, mul_sum]
      congr 1
      · congr 1
        · refine sum_congr rfl fun n _ ↦ by ring
        · refine sum_congr rfl fun n _ ↦ by ring
      · refine sum_congr rfl fun n _ ↦ by ring
    linarith [hsum_rec T]
  have havg_pt (ω : Ω) : (∑ n ∈ range T, η n) *
      (f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar) ≤
      ∑ n ∈ range T, η n * (f (x n ω) - f xStar) := by
    have hj := hf.map_centerMass_le (p := fun t ↦ x t ω) (fun t _ ↦ hη t) hT (fun _ _ ↦ mem_univ _)
    simp only [centerMass, smul_eq_mul, Function.comp_apply, inv_mul_eq_div] at hj ⊢
    have hmul := (le_div_iff₀ hT).mp hj
    have hsum_eq : ∑ n ∈ range T, η n * (f (x n ω) - f xStar) =
        (∑ n ∈ range T, η n * f (x n ω)) - (∑ n ∈ range T, η n) * f xStar := by
      simp only [mul_sub, sum_sub_distrib, sum_mul]
    rw [hsum_eq]
    linarith
  have hi_avg : Integrable (fun ω ↦ f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar) μ :=
    (hfacts.integrable_centerMass_obj η T).sub (integrable_const _)
  have hi_avg' : Integrable (fun ω ↦ (∑ n ∈ range T, η n) *
      (f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar)) μ := hi_avg.const_mul _
  have hi_term (n : ℕ) : Integrable (fun ω ↦ η n * (f (x n ω) - f xStar)) μ :=
    ((hfacts.integrable_obj n).sub (integrable_const (f xStar))).const_mul (η n)
  have hi_sum : Integrable (fun ω ↦ ∑ n ∈ range T, η n * (f (x n ω) - f xStar)) μ :=
    integrable_finsetSum (range T) fun n _ ↦ hi_term n
  have hmono := integral_mono hi_avg' hi_sum havg_pt
  rw [integral_const_mul, integral_finsetSum (range T) fun n _ ↦ hi_term n] at hmono
  have hmono' : (∑ n ∈ range T, η n) *
      (∫ ω, f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      ∑ n ∈ range T, η n * (∫ ω, f (x n ω) - f xStar ∂μ) := by
    refine hmono.trans_eq (sum_congr rfl fun n _ ↦ ?_)
    exact integral_const_mul (η n) (fun ω ↦ f (x n ω) - f xStar)
  exact (le_div_iff₀ hT).mpr (by rw [mul_comm]; exact hmono'.trans htel)

end OptimizationDynamics.StochasticOptimization
