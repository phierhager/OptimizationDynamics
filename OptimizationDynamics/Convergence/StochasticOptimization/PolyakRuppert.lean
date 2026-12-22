/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Convergence.StochasticOptimization.Basic

/-!
# Polyak–Ruppert averaging for stochastic gradient descent

Finite-time expected convergence bounds for uniform and weighted Polyak–Ruppert iterate averages
along stochastic gradient descent trajectories `x (n + 1) = x n - η n • (F (x n) + ξ n)`:

* `polyak_ruppert_convex_diminishing_uniform_le`: uniform averaging with positive nonincreasing
  stepsizes and bounded iterate second moments via Abel summation.
* `polyak_ruppert_convex_inv_sqrt_rate`: anytime `O(1 / √T)` uniform Polyak–Ruppert rate for
  `η n = c₀ / √(n + 1)`.
* `polyak_ruppert_strongly_convex_weighted_inv_linear_rate`: `O(1 / (μ T))` rate for linearly
  weighted Polyak–Ruppert averaging `w t = t + γ - 1` under `μ`-strong convexity and full
  `(A, B, C)` noise ([lacoste2012]).
* `polyak_ruppert_linear_uniform_inv_linear_rate`: finite-time `O(1 / T)` mean-square rate for
  uniform Polyak–Ruppert averaging on `κ`-coercive linear stochastic approximation with
  `η t = (κ √(t + γ))⁻¹` ([polyak1992]).
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E}

/-! ### Private convex, Abel summation, and martingale helpers -/

omit [CompleteSpace E] in
private lemma convex_min_le_of_grad_zero (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) {xStar : E} (hmin : F xStar = 0) (u : E) :
    f xStar ≤ f u := by
  have h := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ u) (hF xStar)
  rw [innerSL_apply_apply, hmin, inner_zero_left] at h
  linarith

omit [CompleteSpace E] in
private lemma norm_grad_sq_le_two_mul_lipschitz_gap
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0) (x : E) :
    ‖F x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f xStar) := by
  by_cases hLpos : 0 < (L : ℝ)
  · exact gradientStep_gradient_norm_sq_le_objective_gap
      hF hL hLpos (convex_min_le_of_grad_zero hf hF hmin) x
  · have hL0 : (L : ℝ) = 0 := le_antisymm (not_lt.mp hLpos) L.coe_nonneg
    have hdist : ‖F x - F xStar‖ ≤ 0 := by
      simpa only [hL0, zero_mul] using hL.norm_sub_le x xStar
    have hFx : F x = 0 := by
      have := norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _))
      rwa [hmin, sub_zero] at this
    rw [hFx, norm_zero, zero_pow two_ne_zero, hL0, mul_zero, zero_mul]

omit [CompleteSpace E] in
private lemma strongConvexOn_grad_sub_le {μs : ℝ} (hf : StrongConvexOn univ μs f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (u xStar : E) :
    f u - f xStar ≤ ⟪F u, u - xStar⟫_ℝ - μs * ‖u - xStar‖ ^ 2 / 2 := by
  have h := hf.inner_sub_add_sq_le (mem_univ u) (mem_univ xStar) (hF u)
  rw [← neg_sub u xStar, inner_neg_right, norm_neg] at h
  linarith

private lemma convex_one_step_expected_le (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hη : ∀ n, 0 ≤ η n) (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ2 : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    {xStar : E} (hmin : F xStar = 0) {A B C : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    {μs : ℝ} (_hμ : 0 ≤ μs)
    (hcurv : ∀ u, f u - f xStar ≤ ⟪F u, u - xStar⟫_ℝ - μs * ‖u - xStar‖ ^ 2 / 2)
    (n : ℕ) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) ≤
      (1 - μs * η n) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) -
        2 * η n * (1 - η n * ((L : ℝ) + A / 2 + (L : ℝ) * B)) *
          (∫ ω, f (x n ω) - f xStar ∂μ) + η n ^ 2 * C := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hcn := mkCenteredNoiseFacts hL η ξ ξ x₀ hfacts hξ2 hmean
  have hpt : ∀ ω, ‖x (n + 1) ω - xStar‖ ^ 2 =
      ‖x n ω - xStar‖ ^ 2 - 2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ -
        2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ +
        η n ^ 2 * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) := by
    intro ω
    have hsucc : x (n + 1) ω - xStar =
        (x n ω - xStar) - η n • (F (x n ω) + ξ n ω) := by
      dsimp only [x]; rw [robbinsMonro_succ]; abel
    have hsq : ‖F (x n ω) + ξ n ω‖ ^ 2 =
        ‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := norm_add_sq_real _ _
    rw [hsucc, norm_sub_sq_real, inner_smul_right, inner_add_right, real_inner_comm (F (x n ω)),
      norm_smul, Real.norm_of_nonneg (hη n), mul_pow, hsq]
    ring
  have hexp_noise : ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤
      A * (∫ ω, f (x n ω) - f xStar ∂μ) + B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
    have hi_gap : Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
      (hfacts.integrable_obj n).sub (integrable_const _)
    have hi_grad : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2) μ := hfacts.integrable_grad_sq n
    have hi_rhs : Integrable (fun ω ↦
        A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2 + C) μ :=
      ((hi_gap.const_mul A).add (hi_grad.const_mul B)).add (integrable_const C)
    have hint : ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤
        ∫ ω, A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2 + C ∂μ := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_mono_ae integrable_condExp hi_rhs (hvar n)
    have h1 := integral_add ((hi_gap.const_mul A).add (hi_grad.const_mul B)) (integrable_const C)
    have h2 := integral_add (hi_gap.const_mul A) (hi_grad.const_mul B)
    have h3 : (∫ ω, A * (f (x n ω) - f xStar) ∂μ) = A * ∫ ω, f (x n ω) - f xStar ∂μ :=
      integral_const_mul A _
    have h4 : (∫ ω, B * ‖F (x n ω)‖ ^ 2 ∂μ) = B * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ :=
      integral_const_mul B _
    have h5 : (∫ _ : Ω, C ∂μ) = C := by simp [integral_const, probReal_univ]
    have hint_rhs : ∫ ω, A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2 + C ∂μ =
        A * (∫ ω, f (x n ω) - f xStar ∂μ) + B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
      calc ∫ ω, A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2 + C ∂μ
          = (∫ ω, A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2 ∂μ) + ∫ _ : Ω, C ∂μ := h1
        _ = (∫ ω, A * (f (x n ω) - f xStar) ∂μ) + (∫ ω, B * ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
            rw [h2, h5]
        _ = _ := by rw [h3, h4]
    linarith [hint, hint_rhs]
  have hiD0 : Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ 2) μ := hfacts.integrable_dist_sq xStar n
  have hiG : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2) μ := hfacts.integrable_grad_sq n
  have hiFG : Integrable (fun ω ↦ ⟪F (x n ω), x n ω - xStar⟫_ℝ) μ := by
    have hsub2 : MemLp (fun ω ↦ x n ω - xStar) 2 μ :=
      (hfacts.memLp_two n).sub (memLp_const xStar)
    refine (hiG.add hiD0).mono'
      ((hfacts.memLp_grad n).aestronglyMeasurable.inner hsub2.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖F (x n ω)‖ * ‖x n ω - xStar‖ ≤ ‖F (x n ω)‖ ^ 2 + ‖x n ω - xStar‖ ^ 2
    nlinarith [sq_nonneg (‖F (x n ω)‖ - ‖x n ω - xStar‖)]
  have hiI1 : Integrable (fun ω ↦ ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
    hfacts.integrable_inner_sub_noise xStar n
  have hiI2 : Integrable (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ) μ :=
    hfacts.integrable_inner_grad_noise n
  have hiN : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := hfacts.integrable_noise_sq n
  have hi1 : Integrable (fun ω ↦
      ‖x n ω - xStar‖ ^ 2 - 2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ) μ :=
    hiD0.sub (hiFG.const_mul _)
  have hi2 : Integrable (fun ω ↦
      ‖x n ω - xStar‖ ^ 2 - 2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ -
        2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
    hi1.sub (hiI1.const_mul _)
  have hi3 : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) μ :=
    hiG.add (hiI2.const_mul 2)
  have hi4 : Integrable (fun ω ↦
      ‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) μ := hi3.add hiN
  have hce1 : (∫ ω, ⟪x n ω - xStar, ξ n ω⟫_ℝ ∂μ) = 0 := hcn.integral_inner_sub_noise xStar n
  have hce2 : (∫ ω, ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) = 0 := hcn.integral_inner_grad_noise n
  have hsum_int : (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) =
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) -
        2 * η n * (∫ ω, ⟪F (x n ω), x n ω - xStar⟫_ℝ ∂μ) +
        η n ^ 2 * ((∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
    have hcongr : (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) =
        ∫ ω, (‖x n ω - xStar‖ ^ 2 - 2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ -
          2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) +
          η n ^ 2 * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) ∂μ :=
      integral_congr_ae (ae_of_all _ hpt)
    rw [hcongr, integral_add hi2 (hi4.const_mul _), integral_sub hi1 (hiI1.const_mul _),
      integral_sub hiD0 (hiFG.const_mul _), integral_const_mul, integral_const_mul, hce1,
      integral_const_mul, integral_add hi3 hiN, integral_add hiG (hiI2.const_mul 2),
      integral_const_mul, hce2]
    ring
  have hcurv_int : (∫ ω, f (x n ω) - f xStar ∂μ) ≤
      (∫ ω, ⟪F (x n ω), x n ω - xStar⟫_ℝ ∂μ) -
        μs * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) / 2 := by
    have hi_gap : Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
      (hfacts.integrable_obj n).sub (integrable_const (f xStar))
    have hi_sub : Integrable (fun ω ↦ μs * ‖x n ω - xStar‖ ^ 2 / 2) μ :=
      (hiD0.const_mul μs).div_const 2
    have hi_rhs : Integrable
        (fun ω ↦ ⟪F (x n ω), x n ω - xStar⟫_ℝ - μs * ‖x n ω - xStar‖ ^ 2 / 2) μ :=
      hiFG.sub hi_sub
    have hm := integral_mono hi_gap hi_rhs (fun ω ↦ hcurv (x n ω))
    have hint_sub : ∫ ω, ⟪F (x n ω), x n ω - xStar⟫_ℝ - μs * ‖x n ω - xStar‖ ^ 2 / 2 ∂μ =
        (∫ ω, ⟪F (x n ω), x n ω - xStar⟫_ℝ ∂μ) -
          μs * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) / 2 := by
      rw [integral_sub hiFG hi_sub, integral_div, integral_const_mul]
    linarith [hm, hint_sub]
  have hgrad_le : (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤
      2 * (L : ℝ) * (∫ ω, f (x n ω) - f xStar ∂μ) := by
    have hi_gap := (hfacts.integrable_obj n).sub (integrable_const (f xStar))
    have hm := integral_mono hiG (hi_gap.const_mul (2 * (L : ℝ))) fun ω ↦
      norm_grad_sq_le_two_mul_lipschitz_gap hf hF hL hmin (x n ω)
    rwa [integral_const_mul] at hm
  have hcomb : (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
      (2 * (L : ℝ) + A + 2 * (L : ℝ) * B) * (∫ ω, f (x n ω) - f xStar ∂μ) + C := by
    nlinarith [mul_le_mul_of_nonneg_left hgrad_le (show 0 ≤ 1 + B by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hcurv_int (show 0 ≤ 2 * η n by linarith [hη n]),
    mul_le_mul_of_nonneg_left hcomb (sq_nonneg (η n)), hη n]

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma abel_nonincreasing_telescoping {d η : ℕ → ℝ} {R : ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_anti : ∀ n, η (n + 1) ≤ η n)
    (_hd_nonneg : ∀ n, 0 ≤ d n) (hd_le : ∀ n, d n ≤ R ^ 2) :
    ∀ m, ∑ n ∈ range (m + 1), (d n - d (n + 1)) / η n ≤ R ^ 2 / η m - d (m + 1) / η m := by
  intro m
  induction m with
  | zero =>
    rw [sum_range_one]
    have h0 : d 0 / η 0 ≤ R ^ 2 / η 0 := div_le_div_of_nonneg_right (hd_le 0) (hη_pos 0).le
    have heq : (d 0 - d 1) / η 0 = d 0 / η 0 - d 1 / η 0 := sub_div _ _ _
    linarith
  | succ m ih =>
    rw [sum_range_succ]
    have hinc : 0 ≤ 1 / η (m + 1) - 1 / η m := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (hη_pos (m + 1)) (hη_anti m)
    have hmul : d (m + 1) * (1 / η (m + 1) - 1 / η m) ≤
        R ^ 2 * (1 / η (m + 1) - 1 / η m) :=
      mul_le_mul_of_nonneg_right (hd_le (m + 1)) hinc
    have hid : R ^ 2 / η m - d (m + 1) / η m + (d (m + 1) - d (m + 2)) / η (m + 1) =
        R ^ 2 / η m + d (m + 1) * (1 / η (m + 1) - 1 / η m) - d (m + 2) / η (m + 1) := by
      ring
    have hid2 : R ^ 2 / η m + R ^ 2 * (1 / η (m + 1) - 1 / η m) - d (m + 2) / η (m + 1) =
        R ^ 2 / η (m + 1) - d (m + 2) / η (m + 1) := by
      ring
    linarith

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma sum_inv_sqrt_le (T : ℕ) :
    ∑ n ∈ range T, (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    have hsT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
    have hs1 : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt T ≤ Real.sqrt ((T : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiff : (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) *
        (Real.sqrt ((T : ℝ) + 1) + Real.sqrt T) = 1 := by
      have : Real.sqrt ((T : ℝ) + 1) ^ 2 - Real.sqrt T ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg T)]
        ring
      nlinarith
    have hstep : (Real.sqrt ((T : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) := by
      have hprod : 1 ≤ 2 * Real.sqrt ((T : ℝ) + 1) *
          (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) := by
        have hsum_le : Real.sqrt ((T : ℝ) + 1) + Real.sqrt T ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by
          linarith
        have hd0 : 0 ≤ Real.sqrt ((T : ℝ) + 1) - Real.sqrt T := sub_nonneg.mpr hle
        nlinarith
      rw [inv_eq_one_div, div_le_iff₀ hs1]
      linarith
    have hcast : (((T + 1 : ℕ) : ℝ)) = (T : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma sum_inv_mul_inv_sqrt_le {γ : ℝ} (hγ : 1 ≤ γ) (m : ℕ) :
    ∑ t ∈ range m, ((t : ℝ) + γ)⁻¹ * (Real.sqrt ((t : ℝ) + γ))⁻¹ ≤ 3 / Real.sqrt γ := by
  have hsqrt_pos (a : ℝ) (ha : 0 < a) : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hterm_le (t : ℕ) :
      (((t + 1 : ℕ) : ℝ) + γ)⁻¹ * (Real.sqrt (((t + 1 : ℕ) : ℝ) + γ))⁻¹ ≤
        2 / Real.sqrt ((t : ℝ) + γ) - 2 / Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) := by
    have hpos0 : 0 < (t : ℝ) + γ := by positivity
    have hpos1 : 0 < ((t + 1 : ℕ) : ℝ) + γ := by positivity
    have hx : 0 < Real.sqrt ((t : ℝ) + γ) := hsqrt_pos _ hpos0
    have hy : 0 < Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) := hsqrt_pos _ hpos1
    have hcast : (((t + 1 : ℕ) : ℝ) + γ) = (t : ℝ) + γ + 1 := by push_cast; ring
    have hsq : Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) ^ 2 - Real.sqrt ((t : ℝ) + γ) ^ 2 = 1 := by
      rw [hcast, Real.sq_sqrt (by linarith), Real.sq_sqrt hpos0.le]
      ring
    have hxy : Real.sqrt ((t : ℝ) + γ) ≤ Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff_id : (2 / Real.sqrt ((t : ℝ) + γ) - 2 / Real.sqrt (((t + 1 : ℕ) : ℝ) + γ)) *
        (Real.sqrt ((t : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) *
          (Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((t : ℝ) + γ))) = 2 := by
      have hxne := hx.ne'
      have hyne := hy.ne'
      field_simp
      nlinarith [hsq]
    have hdenom_le : Real.sqrt ((t : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) *
        (Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((t : ℝ) + γ)) ≤
        2 * (((t + 1 : ℕ) : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) := by
      have h1 : Real.sqrt ((t : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) ≤
          Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) :=
        mul_le_mul_of_nonneg_right hxy hy.le
      have h2 : Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((t : ℝ) + γ) ≤
          2 * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) := by linarith
      have hsq1 : Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) =
          (((t + 1 : ℕ) : ℝ) + γ) := Real.mul_self_sqrt hpos1.le
      nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    have hdiff_nn : 0 ≤ 2 / Real.sqrt ((t : ℝ) + γ) - 2 / Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_two hx hxy)
    have hmul := mul_le_mul_of_nonneg_left hdenom_le hdiff_nn
    rw [hdiff_id] at hmul
    have hinv_id : (((t + 1 : ℕ) : ℝ) + γ)⁻¹ * (Real.sqrt (((t + 1 : ℕ) : ℝ) + γ))⁻¹ =
        1 / ((((t + 1 : ℕ) : ℝ) + γ) * Real.sqrt (((t + 1 : ℕ) : ℝ) + γ)) := by
      rw [← mul_inv, one_div]
    rw [hinv_id, div_le_iff₀ (by positivity)]
    linarith
  have hmain : ∀ k : ℕ, ∑ t ∈ range (k + 1), ((t : ℝ) + γ)⁻¹ * (Real.sqrt ((t : ℝ) + γ))⁻¹ ≤
      3 / Real.sqrt γ - 2 / Real.sqrt ((k : ℝ) + γ) := by
    intro k
    induction k with
    | zero =>
      rw [sum_range_one]
      have hsg : 0 < Real.sqrt γ := hsqrt_pos γ (by linarith)
      have hle : 1 / (γ * Real.sqrt γ) ≤ 1 / Real.sqrt γ := by
        rw [div_le_div_iff₀ (by positivity) hsg]
        nlinarith [hγ, hsg]
      simp only [Nat.cast_zero, zero_add]
      have hle' : γ⁻¹ * (Real.sqrt γ)⁻¹ ≤ 1 / Real.sqrt γ := by
        rw [← mul_inv, ← one_div]
        exact hle
      have hdiff32 : 3 / Real.sqrt γ - 2 / Real.sqrt γ = 1 / Real.sqrt γ := by ring
      linarith [hle', hdiff32]
    | succ k ih =>
      rw [sum_range_succ]
      have htk := hterm_le k
      linarith
  cases m with
  | zero => simp only [Finset.range_zero, sum_empty]; positivity
  | succ k =>
    have hk := hmain k
    have hpos : 0 ≤ 2 / Real.sqrt ((k : ℝ) + γ) := by positivity
    linarith

omit [CompleteSpace E] [IsProbabilityMeasure μ] in
private lemma abel_difference_sum {α : ℕ → ℝ} {e : ℕ → E} :
    ∀ m : ℕ, ∑ t ∈ range (m + 1), (α t) • (e t - e (t + 1)) =
      (α 0) • e 0 + (∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1)) -
        (α m) • e (m + 1) := by
  intro m
  induction m with
  | zero =>
    simp [smul_sub]
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (n := m)]
    simp only [smul_sub, sub_smul]
    abel

private lemma integral_norm_sum_sq_eq {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E}
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0) :
    ∀ T : ℕ, ∫ ω, ‖∑ t ∈ range T, ξ t ω‖ ^ 2 ∂μ =
      ∑ t ∈ range T, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    let S : Ω → E := fun ω ↦ ∑ t ∈ range T, ξ t ω
    have hSm : StronglyMeasurable[ℱ T] S := by
      refine Finset.stronglyMeasurable_fun_sum (range T) fun t ht ↦ ?_
      exact (hξm t).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.mp ht)))
    have hS2 : MemLp S 2 μ := by
      have hsum_eq : S = ∑ t ∈ range T, ξ t := by
        ext ω; simp [S]
      rw [hsum_eq]
      exact memLp_finsetSum' (range T) fun t _ ↦ hξ2 t
    have hiS : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ := hS2.norm.integrable_sq
    have hiT : Integrable (fun ω ↦ ‖ξ T ω‖ ^ 2) μ := (hξ2 T).norm.integrable_sq
    have hiI : Integrable (fun ω ↦ ⟪S ω, ξ T ω⟫_ℝ) μ := by
      refine (hiS.add hiT).mono'
        (hS2.aestronglyMeasurable.inner (hξ2 T).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      change ‖S ω‖ * ‖ξ T ω‖ ≤ ‖S ω‖ ^ 2 + ‖ξ T ω‖ ^ 2
      nlinarith [sq_nonneg (‖S ω‖ - ‖ξ T ω‖)]
    have hce : μ[fun ω ↦ ⟪S ω, ξ T ω⟫_ℝ | ℱ T] =ᵐ[μ] 0 := by
      have hpull : μ[fun ω ↦ ⟪S ω, ξ T ω⟫_ℝ | ℱ T] =ᵐ[μ]
          fun ω ↦ ⟪S ω, (μ[ξ T | ℱ T]) ω⟫_ℝ :=
        MeasureTheory.condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hSm hiI
          ((hξ2 T).integrable one_le_two)
      filter_upwards [hpull, hmean T] with ω h1 h2
      rw [h1, h2, Pi.zero_apply, inner_zero_right, Pi.zero_apply]
    have hI0 : (∫ ω, ⟪S ω, ξ T ω⟫_ℝ ∂μ) = 0 := by
      rw [← integral_condExp (ℱ.le T), integral_congr_ae hce]
      simp
    have hpt : (fun ω ↦ ‖∑ t ∈ range (T + 1), ξ t ω‖ ^ 2) =
        fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, ξ T ω⟫_ℝ + ‖ξ T ω‖ ^ 2 := by
      ext ω
      rw [sum_range_succ]
      exact norm_add_sq_real _ _
    have hi2 : Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, ξ T ω⟫_ℝ) μ :=
      hiS.add (hiI.const_mul 2)
    rw [hpt, integral_add hi2 hiT, integral_add hiS (hiI.const_mul 2),
      integral_const_mul, hI0, mul_zero, add_zero, ih, sum_range_succ]

/-! ### 1. Convex Polyak–Ruppert averaging with diminishing nonincreasing stepsizes -/

/-- **Uniform Polyak–Ruppert averaging with diminishing nonincreasing stepsizes.** For a smooth
convex objective `f` with minimizer `F xStar = 0`, positive nonincreasing stepsizes
`η (n + 1) ≤ η n` satisfying `2 η n (L + A / 2 + L B) ≤ 1`, conditionally centered `(A, B, C)`
noise, and bounded iterate second moments `∫ ‖x n - xStar‖² ≤ R²`, the unweighted uniform average
`x̄_T = (1 / T) ∑_{t < T} x t` satisfies
`E[f (x̄_T) - f xStar] ≤ (R² / η (T - 1) + C ∑_{t < T} η t) / T`. This differs from
[nemirovski2009] by using Abel summation for uniform averaging under ABC conditional noise. -/
@[main_result, cite nemirovski2009 "Section 2.2, uniform convex averaging with Abel summation"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "(R² / η(T-1) + C ∑ η_t) / T expected uniform averaged objective gap")]
theorem polyak_ruppert_convex_diminishing_uniform_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    (hη_pos : ∀ n, 0 < η n) (hη_anti : ∀ n, η (n + 1) ≤ η n)
    {A B C R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ n, 2 * η n * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    (hbdd : ∀ n, ∫ ω, ‖robbinsMonro F η ξ (fun _ ↦ x₀) n ω - xStar‖ ^ 2 ∂μ ≤ R ^ 2)
    {T : ℕ} (hT : 0 < T) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      (R ^ 2 / η (T - 1) + C * ∑ t ∈ range T, η t) / (T : ℝ) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  let d : ℕ → ℝ := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ
  let g : ℕ → ℝ := fun n ↦ ∫ ω, f (x n ω) - f xStar ∂μ
  have hcurv (u : E) : f u - f xStar ≤ ⟪F u, u - xStar⟫_ℝ - 0 * ‖u - xStar‖ ^ 2 / 2 := by
    have h := hf.fderiv_apply_sub_le (mem_univ u) (mem_univ xStar) (hF u)
    rw [innerSL_apply_apply, ← neg_sub u xStar, inner_neg_right] at h
    linarith
  have hrec (n : ℕ) : g n ≤ (d n - d (n + 1)) / η n + η n * C := by
    have hone := convex_one_step_expected_le hf hF hL (fun k ↦ (hη_pos k).le) hξm hξ2 hmean hmin
      hA hB hvar le_rfl hcurv n
    have hg0 : 0 ≤ g n :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (convex_min_le_of_grad_zero hf hF hmin (x n ω))
    have h1 : η n * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1 / 2 := by linarith [hstep n]
    have hcoeff : η n ≤ 2 * η n * (1 - η n * ((L : ℝ) + A / 2 + (L : ℝ) * B)) := by
      nlinarith [h1, hη_pos n]
    have hmul_le : η n * g n ≤ d n - d (n + 1) + η n ^ 2 * C := by
      dsimp only [g, d, x] at hone ⊢
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hg0]
    have hdiv : g n ≤ (d n - d (n + 1) + η n ^ 2 * C) / η n :=
      (le_div_iff₀ (hη_pos n)).mpr (by linarith)
    refine hdiv.trans_eq ?_
    have hne := (hη_pos n).ne'
    field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  have htel : ∑ n ∈ range (m + 1), (d n - d (n + 1)) / η n ≤ R ^ 2 / η m := by
    have hab := abel_nonincreasing_telescoping hη_pos hη_anti
      (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _) hbdd m
    have hd_nonneg : 0 ≤ d (m + 1) / η m :=
      div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (hη_pos m).le
    linarith
  have hsum_g : ∑ n ∈ range (m + 1), g n ≤ R ^ 2 / η m + C * ∑ n ∈ range (m + 1), η n := by
    calc ∑ n ∈ range (m + 1), g n
        ≤ ∑ n ∈ range (m + 1), ((d n - d (n + 1)) / η n + η n * C) :=
          sum_le_sum fun n _ ↦ hrec n
      _ = (∑ n ∈ range (m + 1), (d n - d (n + 1)) / η n) +
            ∑ n ∈ range (m + 1), η n * C := sum_add_distrib
      _ ≤ R ^ 2 / η m + C * ∑ n ∈ range (m + 1), η n := by
          have hCeq : ∑ n ∈ range (m + 1), η n * C = C * ∑ n ∈ range (m + 1), η n := by
            rw [mul_sum]; refine sum_congr rfl fun n _ ↦ by ring
          linarith [htel]
  have hWpos : 0 < ∑ _n ∈ range (m + 1), (1 : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]; exact Nat.cast_pos.mpr hT
  have havg_pt (ω : Ω) : ((m + 1 : ℕ) : ℝ) *
      (f ((range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω)) - f xStar) ≤
      ∑ n ∈ range (m + 1), (f (x n ω) - f xStar) := by
    have hj := hf.map_centerMass_le (p := fun t ↦ x t ω) (fun _ _ ↦ zero_le_one) hWpos
      (fun _ _ ↦ mem_univ _)
    simp only [centerMass, smul_eq_mul, Function.comp_apply, one_mul, sum_const, card_range,
      nsmul_eq_mul, mul_one, inv_mul_eq_div] at hj ⊢
    have hmul := (le_div_iff₀ (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)).mp hj
    have hsum_eq : ∑ n ∈ range (m + 1), (f (x n ω) - f xStar) =
        (∑ n ∈ range (m + 1), f (x n ω)) - ((m + 1 : ℕ) : ℝ) * f xStar := by
      simp [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hsum_eq]
    linarith
  have hi_avg : Integrable
      (fun ω ↦ f ((range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω)) - f xStar) μ :=
    (hfacts.integrable_centerMass_obj (fun _ ↦ (1 : ℝ)) (m + 1)).sub (integrable_const _)
  have hi_term (n : ℕ) : Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
    (hfacts.integrable_obj n).sub (integrable_const _)
  have hi_sum : Integrable (fun ω ↦ ∑ n ∈ range (m + 1), (f (x n ω) - f xStar)) μ :=
    integrable_finsetSum (range (m + 1)) fun n _ ↦ hi_term n
  have hmono := integral_mono (hi_avg.const_mul (((m + 1 : ℕ) : ℝ))) hi_sum havg_pt
  rw [integral_const_mul, integral_finsetSum (range (m + 1)) fun n _ ↦ hi_term n] at hmono
  have hm_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_eq]
  exact (le_div_iff₀ (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)).mpr
    (by rw [mul_comm]; exact hmono.trans hsum_g)

/-- **Anytime `O(1 / √T)` uniform Polyak–Ruppert averaging for smooth convex SGD.** With
horizon-independent diminishing stepsizes `η n = c₀ / √(n + 1)` (`c₀ > 0`) and bounded iterate
second moments `∫ ‖x n - xStar‖² ≤ R²`, the unweighted uniform Polyak–Ruppert average satisfies
`E[f (x̄_T) - f xStar] ≤ (R² / c₀ + 2 C c₀) / √T` for every `T ≥ 1`. This differs from
[nemirovski2009] by establishing an anytime unweighted uniform rate via diminishing steps. -/
@[main_result, cite nemirovski2009 "Section 2.2, anytime O(1/√T) uniform averaging"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(1/√T) anytime expected uniform averaged objective gap")]
theorem polyak_ruppert_convex_inv_sqrt_rate
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    {c0 A B C R : ℝ} (hc0 : 0 < c0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : 2 * c0 * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun k ↦ c0 / Real.sqrt ((k : ℝ) + 1)) ξ (fun _ ↦ x₀) n ω) -
        f xStar) +
        B * ‖F (robbinsMonro F (fun k ↦ c0 / Real.sqrt ((k : ℝ) + 1)) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 +
        C)
    (hbdd : ∀ n,
      ∫ ω, ‖robbinsMonro F (fun k ↦ c0 / Real.sqrt ((k : ℝ) + 1)) ξ (fun _ ↦ x₀) n ω -
        xStar‖ ^ 2 ∂μ ≤ R ^ 2)
    {T : ℕ} (hT : 0 < T) :
    let η : ℕ → ℝ := fun k ↦ c0 / Real.sqrt ((k : ℝ) + 1)
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      (R ^ 2 / c0 + 2 * C * c0) / Real.sqrt T := by
  let η : ℕ → ℝ := fun k ↦ c0 / Real.sqrt ((k : ℝ) + 1)
  have hη_pos (k : ℕ) : 0 < η k := div_pos hc0 (Real.sqrt_pos.mpr (by positivity))
  have hη_anti (k : ℕ) : η (k + 1) ≤ η k := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left hc0.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by push_cast; linarith))
  have hstep_all (k : ℕ) : 2 * η k * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1 := by
    have hle : η k ≤ c0 := by
      dsimp only [η]
      exact div_le_self hc0.le (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hcoeff0 : 0 ≤ (L : ℝ) + A / 2 + (L : ℝ) * B := by positivity
    calc 2 * η k * ((L : ℝ) + A / 2 + (L : ℝ) * B)
        ≤ 2 * c0 * ((L : ℝ) + A / 2 + (L : ℝ) * B) := by gcongr
      _ ≤ 1 := hstep
  have hbase := polyak_ruppert_convex_diminishing_uniform_le hf hF hL hmin hη_pos hη_anti hA hB
    hstep_all hξm hξ2 hmean hvar hbdd hT
  have hsum_le : ∑ t ∈ range T, η t ≤ 2 * c0 * Real.sqrt T := by
    have h1 : ∑ t ∈ range T, η t = c0 * ∑ t ∈ range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
      dsimp only [η]
      rw [mul_sum]
      refine sum_congr rfl fun t _ ↦ by rw [div_eq_mul_inv]
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left (sum_inv_sqrt_le T) hc0.le]
  have hlast : η (T - 1) = c0 / Real.sqrt T := by
    dsimp only [η]
    have hcast : (((T - 1 : ℕ) : ℝ) + 1) = (T : ℝ) := by
      have : T - 1 + 1 = T := Nat.sub_add_cancel hT
      exact_mod_cast this
    rw [hcast]
  have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrhs : (R ^ 2 / η (T - 1) + C * ∑ t ∈ range T, η t) / (T : ℝ) ≤
      (R ^ 2 / c0 + 2 * C * c0) / Real.sqrt T := by
    rw [hlast]
    have hdiv_le : (R ^ 2 / (c0 / Real.sqrt T) + C * ∑ t ∈ range T, η t) / (T : ℝ) ≤
        (R ^ 2 / (c0 / Real.sqrt T) + C * (2 * c0 * Real.sqrt T)) / (T : ℝ) := by
      exact div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hC) _) hTpos.le
    refine hdiv_le.trans_eq ?_
    have hc0ne : c0 ≠ 0 := hc0.ne'
    have hsqne : Real.sqrt T ≠ 0 := hsq_pos.ne'
    have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg T)]
    ring
  exact hbase.trans hrhs

/-! ### 2. Linearly weighted Polyak–Ruppert averaging for strongly convex SGD -/

/-- **`O(1 / (μ T))` linearly weighted Polyak–Ruppert averaging for strongly convex SGD.** For a
`μs`-strongly convex `L`-smooth objective with `F xStar = 0`, inverse-linear stepsizes
`η t = 2 / (μs * (t + γ))` (`γ ≥ 2`, `2 η 0 (L + A / 2 + L B) ≤ 1`), and ABC conditional noise,
the linearly weighted Polyak–Ruppert average with weights `w t = t + γ - 1` achieves exact
`O(1 / (μs T))` expected objective convergence with an `O(1 / T²)` initial transient. This
differs from [lacoste2012] by supporting general ABC conditional noise on Hilbert spaces. -/
@[main_result, cite lacoste2012 "Section 3, O(1/T) weighted averaging for strongly convex SGD"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(1/(μ T)) expected weighted averaged objective gap under ABC noise")]
theorem polyak_ruppert_strongly_convex_weighted_inv_linear_rate
    {μs γ A B C : ℝ} (hμ : 0 < μs) (hf : StrongConvexOn univ μs f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {xStar : E} (hmin : F xStar = 0) (hγ : 2 ≤ γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : 2 * (2 / (μs * γ)) * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun k ↦ 2 / (μs * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F (fun k ↦ 2 / (μs * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 +
        C)
    {T : ℕ} (hT : 0 < T) :
    let η : ℕ → ℝ := fun k ↦ 2 / (μs * ((k : ℝ) + γ))
    let w : ℕ → ℝ := fun k ↦ (k : ℝ) + γ - 1
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass w (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      μs * (γ - 1) * (γ - 2) * ‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * ((T : ℝ) + 2 * γ - 3)) +
        4 * C / (μs * ((T : ℝ) + 2 * γ - 3)) := by
  let η : ℕ → ℝ := fun k ↦ 2 / (μs * ((k : ℝ) + γ))
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) + γ - 1
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hcvx : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity
  let d : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  let g : ℕ → ℝ := fun k ↦ ∫ ω, f (x k ω) - f xStar ∂μ
  let pot : ℕ → ℝ := fun k ↦ μs / 2 * (((k : ℝ) + γ - 1) * ((k : ℝ) + γ - 2)) * d k
  have hw_pos (k : ℕ) : 0 < w k := by
    dsimp only [w]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hη_pos (k : ℕ) : 0 < η k := by
    dsimp only [η]
    have : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have hη_le (k : ℕ) : η k ≤ 2 / (μs * γ) := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) hμ.le)
  have hrec (k : ℕ) : w k * g k ≤ pot k - pot (k + 1) + 2 * C / μs := by
    have hone := convex_one_step_expected_le hcvx hF hL (fun j ↦ (hη_pos j).le) hξm hξ2 hmean
      hmin hA hB hvar hμ.le (fun u ↦ strongConvexOn_grad_sub_le hf hF u xStar) k
    have hg0 : 0 ≤ g k :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (convex_min_le_of_grad_zero hcvx hF hmin (x k ω))
    have hstep_k : η k * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1 / 2 := by
      have h0 : 0 ≤ (L : ℝ) + A / 2 + (L : ℝ) * B := by positivity
      calc η k * ((L : ℝ) + A / 2 + (L : ℝ) * B)
          ≤ (2 / (μs * γ)) * ((L : ℝ) + A / 2 + (L : ℝ) * B) :=
            mul_le_mul_of_nonneg_right (hη_le k) h0
        _ ≤ 1 / 2 := by linarith [hstep]
    have hcoeff : η k ≤ 2 * η k * (1 - η k * ((L : ℝ) + A / 2 + (L : ℝ) * B)) := by
      nlinarith [hstep_k, hη_pos k]
    have hone' : η k * g k ≤ (1 - μs * η k) * d k - d (k + 1) + η k ^ 2 * C := by
      dsimp only [g, d, x] at hone ⊢
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hg0]
    have hkγ : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hμne : μs ≠ 0 := hμ.ne'
    have hkne : (k : ℝ) + γ ≠ 0 := hkγ.ne'
    have hηne : η k ≠ 0 := (hη_pos k).ne'
    have hscaled : w k * g k ≤
        (w k * ((1 - μs * η k) / η k)) * d k - (w k / η k) * d (k + 1) + (w k * η k) * C := by
      have hmul := mul_le_mul_of_nonneg_left hone' (div_pos (hw_pos k) (hη_pos k)).le
      have hL1 : w k / η k * (η k * g k) = w k * g k := by field_simp
      have hR1 : w k / η k * ((1 - μs * η k) * d k - d (k + 1) + η k ^ 2 * C) =
          w k * ((1 - μs * η k) / η k) * d k - w k / η k * d (k + 1) + w k * η k * C := by
        field_simp
      linarith
    have hid1 : w k * ((1 - μs * η k) / η k) =
        μs / 2 * (((k : ℝ) + γ - 1) * ((k : ℝ) + γ - 2)) := by
      dsimp only [w, η]; field_simp
    have hid2 : w k / η k =
        μs / 2 * ((((k + 1 : ℕ) : ℝ) + γ - 1) * (((k + 1 : ℕ) : ℝ) + γ - 2)) := by
      dsimp only [w, η]; push_cast; field_simp; ring
    have hnoise : w k * η k * C ≤ 2 * C / μs := by
      have hwk_le : w k * η k ≤ 2 / μs := by
        dsimp only [w, η]
        have hlt : (k : ℝ) + γ - 1 ≤ (k : ℝ) + γ := by linarith
        have heq : ((k : ℝ) + γ - 1) * (2 / (μs * ((k : ℝ) + γ))) =
            2 / μs * (((k : ℝ) + γ - 1) / ((k : ℝ) + γ)) := by
          field_simp
        rw [heq]
        have hdiv : ((k : ℝ) + γ - 1) / ((k : ℝ) + γ) ≤ 1 :=
          div_le_one_of_le₀ hlt hkγ.le
        have h2μ : (0 : ℝ) ≤ 2 / μs := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdiv h2μ]
      exact (mul_le_mul_of_nonneg_right hwk_le hC).trans_eq (by ring)
    dsimp only [pot]
    rw [← hid1, ← hid2]
    linarith [hscaled, hnoise]
  have hsum_w : ∑ k ∈ range T, w k = (T : ℝ) * ((T : ℝ) + 2 * γ - 3) / 2 := by
    have hs : ∀ N : ℕ, ∑ k ∈ range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
    have hsplit : ∑ k ∈ range T, w k =
        (∑ k ∈ range T, (k : ℝ)) + (T : ℝ) * (γ - 1) := by
      dsimp only [w]
      have hsub : ∀ k, (k : ℝ) + γ - 1 = (k : ℝ) + (γ - 1) := fun k ↦ by ring
      simp_rw [hsub, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hsplit, hs T]
    ring
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hWpos : 0 < ∑ k ∈ range T, w k := by
    rw [hsum_w]
    have h1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    nlinarith
  have htel : ∑ k ∈ range T, (pot k - pot (k + 1)) = pot 0 - pot T := by
    have htel_all : ∀ N : ℕ, ∑ k ∈ range N, (pot k - pot (k + 1)) = pot 0 - pot N := by
      intro N
      induction N with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    exact htel_all T
  have hpot0 : pot 0 = μs / 2 * ((γ - 1) * (γ - 2)) * ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [pot, d, x]
    simp [robbinsMonro_zero, integral_const, probReal_univ]
  have hpotT : 0 ≤ pot T := by
    dsimp only [pot]
    have h1 : 0 ≤ ((T : ℝ) + γ - 1) := by linarith [Nat.cast_nonneg (α := ℝ) T]
    have h2 : 0 ≤ ((T : ℝ) + γ - 2) := by linarith [Nat.cast_nonneg (α := ℝ) T]
    have hdT : 0 ≤ d T := integral_nonneg fun ω ↦ sq_nonneg _
    positivity
  have hsum_wg : ∑ k ∈ range T, w k * g k ≤
      μs / 2 * ((γ - 1) * (γ - 2)) * ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (2 * C / μs) := by
    calc ∑ k ∈ range T, w k * g k
        ≤ ∑ k ∈ range T, (pot k - pot (k + 1) + 2 * C / μs) :=
          sum_le_sum fun k _ ↦ hrec k
      _ = (∑ k ∈ range T, (pot k - pot (k + 1))) + ∑ _k ∈ range T, (2 * C / μs) :=
          sum_add_distrib
      _ = pot 0 - pot T + (T : ℝ) * (2 * C / μs) := by
          rw [htel, sum_const, card_range, nsmul_eq_mul]
      _ ≤ μs / 2 * ((γ - 1) * (γ - 2)) * ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (2 * C / μs) := by
          linarith [hpot0, hpotT]
  have havg_pt (ω : Ω) : (∑ k ∈ range T, w k) *
      (f ((range T).centerMass w (fun t ↦ x t ω)) - f xStar) ≤
      ∑ k ∈ range T, w k * (f (x k ω) - f xStar) := by
    have hj := hcvx.map_centerMass_le (p := fun t ↦ x t ω) (fun t _ ↦ (hw_pos t).le) hWpos
      (fun _ _ ↦ mem_univ _)
    simp only [centerMass, smul_eq_mul, Function.comp_apply, inv_mul_eq_div] at hj ⊢
    have hmul := (le_div_iff₀ hWpos).mp hj
    have hsum_eq : ∑ k ∈ range T, w k * (f (x k ω) - f xStar) =
        (∑ k ∈ range T, w k * f (x k ω)) - (∑ k ∈ range T, w k) * f xStar := by
      simp only [mul_sub, sum_sub_distrib, sum_mul]
    rw [hsum_eq]
    linarith
  have hi_avg : Integrable
      (fun ω ↦ f ((range T).centerMass w (fun t ↦ x t ω)) - f xStar) μ :=
    (hfacts.integrable_centerMass_obj w T).sub (integrable_const _)
  have hi_term (k : ℕ) : Integrable (fun ω ↦ w k * (f (x k ω) - f xStar)) μ :=
    ((hfacts.integrable_obj k).sub (integrable_const _)).const_mul (w k)
  have hi_sum : Integrable (fun ω ↦ ∑ k ∈ range T, w k * (f (x k ω) - f xStar)) μ :=
    integrable_finsetSum (range T) fun k _ ↦ hi_term k
  have hmono := integral_mono (hi_avg.const_mul (∑ k ∈ range T, w k)) hi_sum havg_pt
  rw [integral_const_mul, integral_finsetSum (range T) fun k _ ↦ hi_term k] at hmono
  have hmono' : (∑ k ∈ range T, w k) *
      (∫ ω, f ((range T).centerMass w (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      ∑ k ∈ range T, w k * g k := by
    refine hmono.trans_eq (sum_congr rfl fun k _ ↦ ?_)
    exact integral_const_mul (w k) (fun ω ↦ f (x k ω) - f xStar)
  have hdiv : (∫ ω, f ((range T).centerMass w (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      (μs / 2 * ((γ - 1) * (γ - 2)) * ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (2 * C / μs)) /
        ∑ k ∈ range T, w k := by
    rw [le_div_iff₀ hWpos, mul_comm]
    exact hmono'.trans hsum_wg
  refine hdiv.trans_eq ?_
  rw [hsum_w]
  have hlin : (T : ℝ) + 2 * γ - 3 ≠ 0 := by
    have h1 : 1 ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    linarith
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  have hμne : μs ≠ 0 := hμ.ne'
  field_simp
  ring

/-! ### 3. Polyak–Juditsky O(1 / T) uniform averaging for linear stochastic approximation -/

private lemma linear_sa_second_moment_le
    (A : E →L[ℝ] E) {xStar x₀ : E} {κ γ σ2 : ℝ} (hκ : 0 < κ)
    (hcoerc : ∀ v : E, κ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hγ1 : 1 ≤ γ) (hγA : 4 * ‖A‖ ^ 4 / κ ^ 4 ≤ γ) (hσ2 : 0 ≤ σ2)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2) :
    let F_lin : E → E := fun v ↦ A (v - xStar)
    let η : ℕ → ℝ := fun k ↦ (κ * Real.sqrt ((k : ℝ) + γ))⁻¹
    let x := robbinsMonro F_lin η ξ (fun _ ↦ x₀)
    let B := max (Real.sqrt γ * ‖x₀ - xStar‖ ^ 2) (4 * σ2 / κ ^ 2)
    (StronglyAdapted ℱ x ∧ ∀ n, MemLp (x n) 2 μ) ∧
      ∀ n, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤ B / Real.sqrt ((n : ℝ) + γ) := by
  let F_lin : E → E := fun v ↦ A (v - xStar)
  let η : ℕ → ℝ := fun k ↦ (κ * Real.sqrt ((k : ℝ) + γ))⁻¹
  let x := robbinsMonro F_lin η ξ (fun _ ↦ x₀)
  let B := max (Real.sqrt γ * ‖x₀ - xStar‖ ^ 2) (4 * σ2 / κ ^ 2)
  have hB0 : 0 ≤ B := le_max_of_le_right (by positivity)
  have hη_pos (k : ℕ) : 0 < η k := by
    dsimp only [η]
    have : 0 < Real.sqrt ((k : ℝ) + γ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hx_adapt : StronglyAdapted ℱ x := by
    intro n
    induction n with
    | zero =>
      change StronglyMeasurable[ℱ 0] (fun _ ↦ x₀)
      exact stronglyMeasurable_const
    | succ n ih =>
      have heq : x (n + 1) = fun ω ↦ x n ω - η n • (F_lin (x n ω) + ξ n ω) := by
        ext ω; exact robbinsMonro_succ F_lin η ξ (fun _ ↦ x₀) n ω
      rw [heq]
      have hsub : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ x n ω - xStar) :=
        (ih.mono (ℱ.mono n.le_succ)).sub stronglyMeasurable_const
      have hFsm : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ F_lin (x n ω)) :=
        A.continuous.comp_stronglyMeasurable hsub
      exact (ih.mono (ℱ.mono n.le_succ)).sub ((hFsm.add (hξm n)).const_smul (η n))
  have hlip : ∀ u, ‖F_lin u‖ ≤ ‖A‖ * ‖u - xStar‖ := fun u ↦ A.le_opNorm (u - xStar)
  have hx_memLp : ∀ n, MemLp (x n) 2 μ := by
    intro n
    induction n with
    | zero =>
      change MemLp (fun _ ↦ x₀) 2 μ
      exact memLp_const x₀
    | succ n ih =>
      exact memLp_two_of_eq_sub_smul hlip
        ((hx_adapt (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable
        (fun ω ↦ robbinsMonro_succ F_lin η ξ (fun _ ↦ x₀) n ω) ih (hξ2 n)
  have hmono : ∀ u, κ * ‖u - xStar‖ ^ 2 ≤ ⟪F_lin u, u - xStar⟫_ℝ :=
    fun u ↦ hcoerc (u - xStar)
  refine ⟨⟨hx_adapt, hx_memLp⟩, fun n ↦ ?_⟩
  induction n with
    | zero =>
      have hu0 : (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) = ‖x₀ - xStar‖ ^ 2 := by
        dsimp only [x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
      rw [hu0]
      have hsg : 0 < Real.sqrt ((0 : ℕ) + γ) := Real.sqrt_pos.mpr (by linarith)
      have hle : Real.sqrt γ * ‖x₀ - xStar‖ ^ 2 ≤ B := le_max_left _ _
      have heq0 : ((0 : ℕ) : ℝ) + γ = γ := by simp
      rw [heq0, le_div_iff₀ (by rwa [heq0] at hsg)]
      linarith
    | succ n ih =>
      have hce := condExp_norm_sub_sq_le_of_eq_sub_smul (A := σ2) (B := 0) (ℱ.le n)
        (hη_pos n).le hmono hlip (hx_adapt n) (hx_memLp n) (hξ2 n)
        ((hx_memLp (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
        (fun ω ↦ robbinsMonro_succ F_lin η ξ (fun _ ↦ x₀) n ω) (hmean n)
        (by
          filter_upwards [hvar n] with ω hω
          change μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω ≤ σ2 at hω
          simpa [zero_mul, add_zero] using hω)
      have hi1 : Integrable (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) μ :=
        ((hx_memLp (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
      have hiD : Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ 2) μ :=
        ((hx_memLp n).sub (memLp_const xStar)).norm.integrable_sq
      have hi_rhs : Integrable (fun ω ↦
          (1 + 2 * (‖A‖ ^ 2 + 0) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 + 2 * σ2 * η n ^ 2 -
            2 * κ * η n * ‖x n ω - xStar‖ ^ 2) μ :=
        ((hiD.const_mul _).add (integrable_const _)).sub (hiD.const_mul _)
      have hint : ∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ ≤
          ∫ ω, (1 + 2 * (‖A‖ ^ 2 + 0) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 +
            2 * σ2 * η n ^ 2 - 2 * κ * η n * ‖x n ω - xStar‖ ^ 2 ∂μ := by
        rw [← integral_condExp (ℱ.le n)]
        exact integral_mono_ae integrable_condExp hi_rhs hce
      have hsub_int : ∫ ω, (1 + 2 * (‖A‖ ^ 2 + 0) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 +
            2 * σ2 * η n ^ 2 - 2 * κ * η n * ‖x n ω - xStar‖ ^ 2 ∂μ =
          (1 - 2 * κ * η n + 2 * ‖A‖ ^ 2 * η n ^ 2) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) +
            2 * σ2 * η n ^ 2 := by
        have hpt_rhs : (fun ω ↦ (1 + 2 * (‖A‖ ^ 2 + 0) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 +
            2 * σ2 * η n ^ 2 - 2 * κ * η n * ‖x n ω - xStar‖ ^ 2) =
            fun ω ↦ (1 - 2 * κ * η n + 2 * ‖A‖ ^ 2 * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 +
              2 * σ2 * η n ^ 2 := by ext ω; ring
        rw [hpt_rhs, integral_add (hiD.const_mul _) (integrable_const _), integral_const_mul,
          integral_const]
        simp
      rw [hsub_int] at hint
      have hsn_pos : 0 < Real.sqrt ((n : ℝ) + γ) := Real.sqrt_pos.mpr (by positivity)
      have hstep_A : 2 * ‖A‖ ^ 2 * η n ≤ κ := by
        have hsq_A : 2 * ‖A‖ ^ 2 / κ ^ 2 ≤ Real.sqrt γ := by
          have h1 : (2 * ‖A‖ ^ 2 / κ ^ 2) ^ 2 ≤ γ := by
            have heq : (2 * ‖A‖ ^ 2 / κ ^ 2) ^ 2 = 4 * ‖A‖ ^ 4 / κ ^ 4 := by ring
            linarith
          exact Real.le_sqrt_of_sq_le h1
        have hsn : Real.sqrt γ ≤ Real.sqrt ((n : ℝ) + γ) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hprod : 2 * ‖A‖ ^ 2 ≤ κ * (κ * Real.sqrt ((n : ℝ) + γ)) := by
          have h2 : 2 * ‖A‖ ^ 2 / κ ^ 2 ≤ Real.sqrt ((n : ℝ) + γ) := hsq_A.trans hsn
          have hk2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
          have h3 := (div_le_iff₀ hk2).mp h2
          linarith
        dsimp only [η]
        rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos hκ hsn_pos)]
        exact hprod
      have hrate_step : 1 - 2 * κ * η n + 2 * ‖A‖ ^ 2 * η n ^ 2 ≤
          1 - (Real.sqrt ((n : ℝ) + γ))⁻¹ := by
        have h1 : 2 * ‖A‖ ^ 2 * η n ^ 2 ≤ κ * η n := by
          have := mul_le_mul_of_nonneg_right hstep_A (hη_pos n).le
          linarith
        have h2 : κ * η n = (Real.sqrt ((n : ℝ) + γ))⁻¹ := by
          dsimp only [η]; rw [mul_inv]; field_simp [hκ.ne']
        linarith
      have hq_nn : 0 ≤ 1 - (Real.sqrt ((n : ℝ) + γ))⁻¹ := by
        rw [sub_nonneg, inv_le_one₀ hsn_pos]
        exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hnoise_step : 2 * σ2 * η n ^ 2 ≤ B / (2 * ((n : ℝ) + γ)) := by
        have hηsq : η n ^ 2 = (κ ^ 2 * ((n : ℝ) + γ))⁻¹ := by
          dsimp only [η]
          rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hB4 : 4 * σ2 / κ ^ 2 ≤ B := le_max_right _ _
        have hpos_ng : 0 < (n : ℝ) + γ := by positivity
        rw [hηsq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have hk2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
        have hB4' : 4 * σ2 ≤ B * κ ^ 2 := (div_le_iff₀ hk2).mp hB4
        nlinarith [hpos_ng]
      have hcast : (((n + 1 : ℕ) : ℝ) + γ) = (n : ℝ) + γ + 1 := by push_cast; ring
      have hs1_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hstep_gap : B / Real.sqrt ((n : ℝ) + γ) - B / Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) ≤
          B / (2 * ((n : ℝ) + γ)) := by
        have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) ^ 2 - Real.sqrt ((n : ℝ) + γ) ^ 2 = 1 := by
          rw [hcast, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        have hle : Real.sqrt ((n : ℝ) + γ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) :=
          Real.sqrt_le_sqrt (by rw [hcast]; linarith)
        have h1_s1 : 1 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) :=
          Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
        have hprod_lb : 2 * ((n : ℝ) + γ) ≤
            Real.sqrt ((n : ℝ) + γ) * Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) *
              (Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((n : ℝ) + γ)) := by
          have hsum_lb : 2 * Real.sqrt ((n : ℝ) + γ) ≤
              Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((n : ℝ) + γ) := by linarith
          have hleft_lb : Real.sqrt ((n : ℝ) + γ) ≤
              Real.sqrt ((n : ℝ) + γ) * Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) :=
            le_mul_of_one_le_right hsn_pos.le h1_s1
          have hsq_eq : Real.sqrt ((n : ℝ) + γ) * Real.sqrt ((n : ℝ) + γ) = (n : ℝ) + γ :=
            Real.mul_self_sqrt (by positivity)
          nlinarith [mul_le_mul hleft_lb hsum_lb (by positivity) (by positivity)]
        have hdiff_id : (B / Real.sqrt ((n : ℝ) + γ) - B / Real.sqrt (((n + 1 : ℕ) : ℝ) + γ)) *
            (Real.sqrt ((n : ℝ) + γ) * Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) *
              (Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((n : ℝ) + γ))) = B := by
          have ha_ne := hsn_pos.ne'
          have hb_ne := hs1_pos.ne'
          field_simp
          nlinarith [hsq]
        have hdiff_nn : 0 ≤ B / Real.sqrt ((n : ℝ) + γ) -
            B / Real.sqrt (((n + 1 : ℕ) : ℝ) + γ) :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left hB0 hsn_pos hle)
        have hmul := mul_le_mul_of_nonneg_left hprod_lb hdiff_nn
        rw [hdiff_id] at hmul
        rw [le_div_iff₀ (by positivity)]
        linarith
      have u_nn : 0 ≤ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
      have h1 : (1 - 2 * κ * η n + 2 * ‖A‖ ^ 2 * η n ^ 2) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) ≤
          (1 - (Real.sqrt ((n : ℝ) + γ))⁻¹) * (B / Real.sqrt ((n : ℝ) + γ)) :=
        (mul_le_mul_of_nonneg_right hrate_step u_nn).trans
          (mul_le_mul_of_nonneg_left ih hq_nn)
      have h2 : (1 - (Real.sqrt ((n : ℝ) + γ))⁻¹) * (B / Real.sqrt ((n : ℝ) + γ)) =
          B / Real.sqrt ((n : ℝ) + γ) - B / ((n : ℝ) + γ) := by
        have hsne := hsn_pos.ne'
        calc (1 - (Real.sqrt ((n : ℝ) + γ))⁻¹) * (B / Real.sqrt ((n : ℝ) + γ))
            = B / Real.sqrt ((n : ℝ) + γ) -
                B / (Real.sqrt ((n : ℝ) + γ) * Real.sqrt ((n : ℝ) + γ)) := by
              field_simp
          _ = B / Real.sqrt ((n : ℝ) + γ) - B / ((n : ℝ) + γ) := by
              rw [Real.mul_self_sqrt (by positivity)]
      have hhalf : B / ((n : ℝ) + γ) = 2 * (B / (2 * ((n : ℝ) + γ))) := by
        have hpos_ng : ((n : ℝ) + γ) ≠ 0 := by positivity
        field_simp
      linarith [hint, h1, h2, hnoise_step, hstep_gap, hhalf]

/-- **Polyak–Juditsky `O(1 / T)` uniform averaging for coercive linear stochastic approximation.**
For a continuous `κ`-coercive linear operator `A : E →L[ℝ] E`, drift `F v = A (v - xStar)`,
slowly decaying stepsizes `η t = (κ √(t + γ))⁻¹` with `γ ≥ max 1 (4 ‖A‖⁴ / κ⁴)`, and bounded
conditional noise variance `μ[‖ξ t‖² | ℱ t] ≤ σ²`, the unweighted uniform Polyak–Ruppert average
satisfies a finite-time `O(1 / T)` mean-square convergence bound toward `xStar`.
This differs from [polyak1992] by giving an explicit non-asymptotic bound in Hilbert spaces. -/
@[main_result, cite polyak1992 "Theorem 1, O(1/T) averaged linear stochastic approximation"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(1/T) expected squared distance for uniform Polyak–Ruppert averaging")]
theorem polyak_ruppert_linear_uniform_inv_linear_rate
    (A : E →L[ℝ] E) {xStar : E} {κ γ σ2 : ℝ} (hκ : 0 < κ)
    (hcoerc : ∀ v : E, κ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    (hγ1 : 1 ≤ γ) (hγA : 4 * ‖A‖ ^ 4 / κ ^ 4 ≤ γ) (hσ2 : 0 ≤ σ2)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2)
    {T : ℕ} (hT : 0 < T) :
    let F_lin : E → E := fun v ↦ A (v - xStar)
    let η : ℕ → ℝ := fun k ↦ (κ * Real.sqrt ((k : ℝ) + γ))⁻¹
    let x := robbinsMonro F_lin η ξ (fun _ ↦ x₀)
    let B := max (Real.sqrt γ * ‖x₀ - xStar‖ ^ 2) (4 * σ2 / κ ^ 2)
    (∫ ω, ‖(range T).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar‖ ^ 2 ∂μ) ≤
      2 * σ2 / (κ ^ 2 * (T : ℝ)) +
        6 * γ * ‖x₀ - xStar‖ ^ 2 / (T : ℝ) ^ 2 +
        6 * B * Real.sqrt ((T : ℝ) + γ) / (T : ℝ) ^ 2 +
        9 * B / (2 * Real.sqrt γ * (T : ℝ)) := by
  let F_lin : E → E := fun v ↦ A (v - xStar)
  let η : ℕ → ℝ := fun k ↦ (κ * Real.sqrt ((k : ℝ) + γ))⁻¹
  let x := robbinsMonro F_lin η ξ (fun _ ↦ x₀)
  let B := max (Real.sqrt γ * ‖x₀ - xStar‖ ^ 2) (4 * σ2 / κ ^ 2)
  have hB0 : 0 ≤ B := le_max_of_le_right (by positivity)
  have hη_pos (k : ℕ) : 0 < η k := by
    dsimp only [η]
    have : 0 < Real.sqrt ((k : ℝ) + γ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  obtain ⟨⟨_hx_adapt, hx_memLp⟩, hu_le⟩ :=
    linear_sa_second_moment_le A hκ hcoerc hγ1 hγA hσ2 hξm hξ2 hmean hvar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  let α : ℕ → ℝ := fun k ↦ (η k)⁻¹
  have hα_eq (k : ℕ) : α k = κ * Real.sqrt ((k : ℝ) + γ) := by
    dsimp only [α, η]; exact inv_inv _
  have hα_mono (k : ℕ) : α k ≤ α (k + 1) := by
    rw [hα_eq k, hα_eq (k + 1)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) hκ.le
  have hα_diff (k : ℕ) : α (k + 1) - α k ≤ κ / (2 * Real.sqrt ((k : ℝ) + γ)) := by
    rw [hα_eq (k + 1), hα_eq k]
    have hpos0 : 0 < Real.sqrt ((k : ℝ) + γ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt ((k : ℝ) + γ) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hcast : (((k + 1 : ℕ) : ℝ) + γ) = (k : ℝ) + γ + 1 := by push_cast; ring
    have hsq : Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) ^ 2 - Real.sqrt ((k : ℝ) + γ) ^ 2 = 1 := by
      rw [hcast, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hid : (Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) - Real.sqrt ((k : ℝ) + γ)) *
        (Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((k : ℝ) + γ)) = 1 := by nlinarith
    have hsum_lb : 2 * Real.sqrt ((k : ℝ) + γ) ≤
        Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) + Real.sqrt ((k : ℝ) + γ) := by linarith
    have hd_nn : 0 ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) - Real.sqrt ((k : ℝ) + γ) :=
      sub_nonneg.mpr hle
    have hmul : (Real.sqrt (((k + 1 : ℕ) : ℝ) + γ) - Real.sqrt ((k : ℝ) + γ)) *
        (2 * Real.sqrt ((k : ℝ) + γ)) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hsum_lb hd_nn]
    rw [← mul_sub, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hmul hκ.le]
  let e : ℕ → Ω → E := fun k ω ↦ x k ω - xStar
  let S_det : Ω → E := fun ω ↦
    (α 0) • e 0 ω + (∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω) - (α m) • e (m + 1) ω
  let S_noise : Ω → E := fun ω ↦ ∑ t ∈ range (m + 1), ξ t ω
  have he_step (t : ℕ) (ω : Ω) : (α t) • (e t ω - e (t + 1) ω) = A (e t ω) + ξ t ω := by
    have hsucc := robbinsMonro_succ F_lin η ξ (fun _ ↦ x₀) t ω
    have hdiff : e t ω - e (t + 1) ω = η t • (A (e t ω) + ξ t ω) := by
      dsimp only [e, x, F_lin]
      rw [hsucc]
      abel
    rw [hdiff, smul_smul, show α t * η t = 1 from inv_mul_cancel₀ (hη_pos t).ne', one_smul]
  have hA_sum (ω : Ω) : A (∑ t ∈ range (m + 1), e t ω) = S_det ω - S_noise ω := by
    rw [map_sum]
    have hsum_eq : ∑ t ∈ range (m + 1), A (e t ω) =
        (∑ t ∈ range (m + 1), (α t) • (e t ω - e (t + 1) ω)) - S_noise ω := by
      dsimp only [S_noise]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [he_step t ω]; abel
    rw [hsum_eq, abel_difference_sum (e := fun t ↦ e t ω) m]
  have havg_eq (ω : Ω) :
      (range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar =
        (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ t ∈ range (m + 1), e t ω := by
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h1 : (range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) =
        (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ t ∈ range (m + 1), x t ω := by
      simp [centerMass]
    have h2 : xStar = (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ _t ∈ range (m + 1), xStar := by
      rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ (m + 1) xStar, smul_smul,
        inv_mul_cancel₀ hm_ne, one_smul]
    rw [h1]
    conv_lhs => rw [h2, ← smul_sub, ← Finset.sum_sub_distrib]
  have hpt_bound (ω : Ω) :
      κ ^ 2 * ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar‖ ^ 2 ≤
        (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          (2 * ‖S_noise ω‖ ^ 2 +
            6 * ‖(α 0) • e 0 ω‖ ^ 2 +
            6 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 +
            6 * ‖(α m) • e (m + 1) ω‖ ^ 2) := by
    set xbar := (range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar
    have hco : κ * ‖xbar‖ ≤ ‖A xbar‖ := by
      by_cases hx0 : ‖xbar‖ = 0
      · rw [hx0, mul_zero]; exact norm_nonneg _
      · have hxpos : 0 < ‖xbar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        have h1 := hcoerc xbar
        have h2 := real_inner_le_norm (A xbar) xbar
        by_contra hlt
        push Not at hlt
        nlinarith [mul_lt_mul_of_pos_right hlt hxpos]
    have hκsq : κ ^ 2 * ‖xbar‖ ^ 2 ≤ ‖A xbar‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hco 2
    have hAx : ‖A xbar‖ ^ 2 = (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ‖S_det ω - S_noise ω‖ ^ 2 := by
      have hxbar_eq : xbar = (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ t ∈ range (m + 1), e t ω := havg_eq ω
      rw [hxbar_eq, map_smul, hA_sum ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        inv_pow]
    have hsub : ‖S_det ω - S_noise ω‖ ^ 2 ≤ 2 * ‖S_det ω‖ ^ 2 + 2 * ‖S_noise ω‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (S_det ω) (S_noise ω)) 2,
        sq_nonneg (‖S_det ω‖ - ‖S_noise ω‖)]
    have hdet : ‖S_det ω‖ ^ 2 ≤
        3 * ‖(α 0) • e 0 ω‖ ^ 2 +
          3 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 +
          3 * ‖(α m) • e (m + 1) ω‖ ^ 2 := by
      dsimp only [S_det]
      set u := (α 0) • e 0 ω
      set v := ∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω
      set w := (α m) • e (m + 1) ω
      have hnorm : ‖u + v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
        (norm_sub_le (u + v) w).trans (add_le_add_left (norm_add_le u v) ‖w‖)
      have hsq : ‖u + v - w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]
    have hinv_nn : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    have hcomb_pt : 2 * ‖S_det ω‖ ^ 2 + 2 * ‖S_noise ω‖ ^ 2 ≤
        2 * ‖S_noise ω‖ ^ 2 + 6 * ‖(α 0) • e 0 ω‖ ^ 2 +
          6 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 +
          6 * ‖(α m) • e (m + 1) ω‖ ^ 2 := by
      linarith [hdet]
    exact hκsq.trans (hAx.symm ▸ mul_le_mul_of_nonneg_left (hsub.trans hcomb_pt) hinv_nn)
  have he_memLp (k : ℕ) : MemLp (e k) 2 μ := (hx_memLp k).sub (memLp_const xStar)
  have hi_xbar : Integrable
      (fun ω ↦ ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar‖ ^ 2) μ := by
    have hm : MemLp (fun ω ↦
        (range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar) 2 μ := by
      have heq : (fun ω ↦
          (range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar) =
          (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ t ∈ range (m + 1), e t := by
        ext ω; simp [havg_eq ω]
      rw [heq]
      exact (memLp_finsetSum' (range (m + 1)) fun t _ ↦ he_memLp t).const_smul _
    exact hm.norm.integrable_sq
  have hi_noise : Integrable (fun ω ↦ ‖S_noise ω‖ ^ 2) μ := by
    have hsum_eq : S_noise = ∑ t ∈ range (m + 1), ξ t := by
      ext ω; simp [S_noise]
    have hm : MemLp S_noise 2 μ := by
      rw [hsum_eq]
      exact memLp_finsetSum' (range (m + 1)) fun t _ ↦ hξ2 t
    exact hm.norm.integrable_sq
  have hi_a0 : Integrable (fun ω ↦ ‖(α 0) • e 0 ω‖ ^ 2) μ :=
    ((he_memLp 0).const_smul (α 0)).norm.integrable_sq
  have hi_am : Integrable (fun ω ↦ ‖(α m) • e (m + 1) ω‖ ^ 2) μ :=
    ((he_memLp (m + 1)).const_smul (α m)).norm.integrable_sq
  have hi_ab : Integrable (fun ω ↦ ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2) μ := by
    have heq : (fun ω ↦ ∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω) =
        ∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) := by
      ext ω; simp
    have hsm : MemLp (fun ω ↦ ∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω) 2 μ := by
      rw [heq]
      exact memLp_finsetSum' (range m) fun t _ ↦ (he_memLp (t + 1)).const_smul _
    exact hsm.norm.integrable_sq
  have hi_rhs : Integrable (fun ω ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (2 * ‖S_noise ω‖ ^ 2 + 6 * ‖(α 0) • e 0 ω‖ ^ 2 +
        6 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 +
        6 * ‖(α m) • e (m + 1) ω‖ ^ 2)) μ :=
    ((((hi_noise.const_mul 2).add (hi_a0.const_mul 6)).add
      (hi_ab.const_mul 6)).add (hi_am.const_mul 6)).const_mul _
  have hint_mono : κ ^ 2 * (∫ ω,
      ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar‖ ^ 2 ∂μ) ≤
      (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (2 * (∫ ω, ‖S_noise ω‖ ^ 2 ∂μ) + 6 * (∫ ω, ‖(α 0) • e 0 ω‖ ^ 2 ∂μ) +
          6 * (∫ ω, ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 ∂μ) +
          6 * (∫ ω, ‖(α m) • e (m + 1) ω‖ ^ 2 ∂μ)) := by
    have hm0 := integral_mono (hi_xbar.const_mul (κ ^ 2)) hi_rhs hpt_bound
    have hL : ∫ ω, κ ^ 2 * ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) -
        xStar‖ ^ 2 ∂μ = κ ^ 2 * ∫ ω, ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ))
          (fun t ↦ x t ω) - xStar‖ ^ 2 ∂μ := integral_const_mul _ _
    have hf1 : Integrable (fun ω ↦ 2 * ‖S_noise ω‖ ^ 2) μ := hi_noise.const_mul 2
    have hf2 : Integrable (fun ω ↦ 6 * ‖(α 0) • e 0 ω‖ ^ 2) μ := hi_a0.const_mul 6
    have hf3 : Integrable (fun ω ↦ 6 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2) μ :=
      hi_ab.const_mul 6
    have hf4 : Integrable (fun ω ↦ 6 * ‖(α m) • e (m + 1) ω‖ ^ 2) μ := hi_am.const_mul 6
    have h12 : Integrable (fun ω ↦ 2 * ‖S_noise ω‖ ^ 2 + 6 * ‖(α 0) • e 0 ω‖ ^ 2) μ :=
      hf1.add hf2
    have h123 : Integrable (fun ω ↦ 2 * ‖S_noise ω‖ ^ 2 + 6 * ‖(α 0) • e 0 ω‖ ^ 2 +
        6 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2) μ :=
      h12.add hf3
    have hcm : ∫ ω, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        (2 * ‖S_noise ω‖ ^ 2 + 6 * ‖(α 0) • e 0 ω‖ ^ 2 +
          6 * ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 +
          6 * ‖(α m) • e (m + 1) ω‖ ^ 2) ∂μ =
        (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          (2 * (∫ ω, ‖S_noise ω‖ ^ 2 ∂μ) + 6 * (∫ ω, ‖(α 0) • e 0 ω‖ ^ 2 ∂μ) +
            6 * (∫ ω, ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 ∂μ) +
            6 * (∫ ω, ‖(α m) • e (m + 1) ω‖ ^ 2 ∂μ)) := by
      have helper {g1 g2 g3 g4 : Ω → ℝ} (h1 : Integrable g1 μ) (h2 : Integrable g2 μ)
          (h3 : Integrable g3 μ) (h4 : Integrable g4 μ) :
          ∫ ω, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (g1 ω + g2 ω + g3 ω + g4 ω) ∂μ =
            (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
              ((∫ ω, g1 ω ∂μ) + (∫ ω, g2 ω ∂μ) + (∫ ω, g3 ω ∂μ) + (∫ ω, g4 ω ∂μ)) := by
        have h12' : Integrable (fun ω ↦ g1 ω + g2 ω) μ := h1.add h2
        have h123' : Integrable (fun ω ↦ g1 ω + g2 ω + g3 ω) μ := h12'.add h3
        rw [integral_const_mul, integral_add h123' h4, integral_add h12' h3, integral_add h1 h2]
      refine (helper hf1 hf2 hf3 hf4).trans ?_
      rw [integral_const_mul (μ := μ) 2, integral_const_mul (μ := μ) 6,
        integral_const_mul (μ := μ) 6, integral_const_mul (μ := μ) 6]
    linarith [hm0, hL, hcm]
  have hint_noise : ∫ ω, ‖S_noise ω‖ ^ 2 ∂μ ≤ ((m + 1 : ℕ) : ℝ) * σ2 := by
    dsimp only [S_noise]
    rw [integral_norm_sum_sq_eq hξm hξ2 hmean (m + 1)]
    calc ∑ t ∈ range (m + 1), ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ
        ≤ ∑ _t ∈ range (m + 1), σ2 := by
          refine sum_le_sum fun t _ ↦ ?_
          rw [← integral_condExp (ℱ.le t)]
          exact (integral_mono_ae integrable_condExp (integrable_const σ2) (hvar t)).trans_eq
            (by simp [integral_const, probReal_univ])
      _ = ((m + 1 : ℕ) : ℝ) * σ2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hint_a0 : ∫ ω, ‖(α 0) • e 0 ω‖ ^ 2 ∂μ = κ ^ 2 * γ * ‖x₀ - xStar‖ ^ 2 := by
    have hpt : (fun ω ↦ ‖(α 0) • e 0 ω‖ ^ 2) = fun _ ↦ κ ^ 2 * γ * ‖x₀ - xStar‖ ^ 2 := by
      ext ω
      dsimp only [e, x]
      rw [robbinsMonro_zero, norm_smul, hα_eq 0, Real.norm_of_nonneg (by positivity), mul_pow,
        mul_pow, Real.sq_sqrt (by linarith), show ((0 : ℕ) : ℝ) + γ = γ by simp]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hint_am : ∫ ω, ‖(α m) • e (m + 1) ω‖ ^ 2 ∂μ ≤
      κ ^ 2 * B * Real.sqrt (((m + 1 : ℕ) : ℝ) + γ) := by
    have hpt : (fun ω ↦ ‖(α m) • e (m + 1) ω‖ ^ 2) =
        fun ω ↦ κ ^ 2 * ((m : ℝ) + γ) * ‖e (m + 1) ω‖ ^ 2 := by
      ext ω
      rw [norm_smul, hα_eq m, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
    rw [hpt, integral_const_mul]
    have hu := hu_le (m + 1)
    have hs1_pos : 0 < Real.sqrt (((m + 1 : ℕ) : ℝ) + γ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hmul : κ ^ 2 * ((m : ℝ) + γ) * (∫ ω, ‖e (m + 1) ω‖ ^ 2 ∂μ) ≤
        κ ^ 2 * ((m : ℝ) + γ) * (B / Real.sqrt (((m + 1 : ℕ) : ℝ) + γ)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    refine hmul.trans ?_
    have hle : (m : ℝ) + γ ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
    have hsq_id : (((m + 1 : ℕ) : ℝ) + γ) / Real.sqrt (((m + 1 : ℕ) : ℝ) + γ) =
        Real.sqrt (((m + 1 : ℕ) : ℝ) + γ) := by
      have hsne := hs1_pos.ne'
      rw [div_eq_iff hsne, Real.mul_self_sqrt (by positivity)]
    calc κ ^ 2 * ((m : ℝ) + γ) * (B / Real.sqrt (((m + 1 : ℕ) : ℝ) + γ))
        ≤ κ ^ 2 * (((m + 1 : ℕ) : ℝ) + γ) * (B / Real.sqrt (((m + 1 : ℕ) : ℝ) + γ)) := by
          gcongr
      _ = κ ^ 2 * B * ((((m + 1 : ℕ) : ℝ) + γ) / Real.sqrt (((m + 1 : ℕ) : ℝ) + γ)) := by ring
      _ = κ ^ 2 * B * Real.sqrt (((m + 1 : ℕ) : ℝ) + γ) := by rw [hsq_id]
  have hint_ab : ∫ ω, ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 ∂μ ≤
      ((m + 1 : ℕ) : ℝ) * (κ ^ 2 * B / 4) * (3 / Real.sqrt γ) := by
    have hpt_ab (ω : Ω) : ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 ≤
        (m : ℝ) * ∑ t ∈ range m, (α (t + 1) - α t) ^ 2 * ‖e (t + 1) ω‖ ^ 2 := by
      have h1 : ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ≤
          ∑ t ∈ range m, (α (t + 1) - α t) * ‖e (t + 1) ω‖ := by
        refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun t _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hα_mono t))]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (∑ t ∈ range m, (α (t + 1) - α t) * ‖e (t + 1) ω‖) ^ 2 ≤
          (m : ℝ) * ∑ t ∈ range m, ((α (t + 1) - α t) * ‖e (t + 1) ω‖) ^ 2 := by
        have hgen : ∀ (f : ℕ → ℝ) (k : ℕ),
            (∑ t ∈ range k, f t) ^ 2 ≤ (k : ℝ) * ∑ t ∈ range k, f t ^ 2 := by
          intro f k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [sum_range_succ, sum_range_succ]
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simp
            · have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
              have hsq : 0 ≤ (∑ t ∈ range k, f t - (k : ℝ) * f k) ^ 2 := sq_nonneg _
              have hk_ineq : 0 ≤ (k : ℝ) *
                  (∑ t ∈ range k, f t ^ 2 + (k : ℝ) * f k ^ 2 -
                    2 * (∑ t ∈ range k, f t) * f k) := by
                nlinarith [ihk, hsq]
              have hnn : 0 ≤ ∑ t ∈ range k, f t ^ 2 + (k : ℝ) * f k ^ 2 -
                  2 * (∑ t ∈ range k, f t) * f k := nonneg_of_mul_nonneg_right hk_ineq hkR
              push_cast
              linarith [ihk, hnn]
        exact hgen _ m
      refine h2.trans (h3.trans_eq ?_)
      congr 1; refine sum_congr rfl fun t _ ↦ by ring
    have hi_sum_ab : Integrable
        (fun ω ↦ (m : ℝ) * ∑ t ∈ range m, (α (t + 1) - α t) ^ 2 * ‖e (t + 1) ω‖ ^ 2) μ := by
      refine (integrable_finsetSum (range m) fun t _ ↦ ?_).const_mul _
      exact (he_memLp (t + 1)).norm.integrable_sq.const_mul _
    have hm1 := integral_mono hi_ab hi_sum_ab hpt_ab
    rw [integral_const_mul, integral_finsetSum (range m) fun t _ ↦
      (he_memLp (t + 1)).norm.integrable_sq.const_mul _] at hm1
    have hsum_step : ∑ t ∈ range m, ∫ ω, (α (t + 1) - α t) ^ 2 * ‖e (t + 1) ω‖ ^ 2 ∂μ ≤
        (κ ^ 2 * B / 4) * ∑ t ∈ range m, ((t : ℝ) + γ)⁻¹ * (Real.sqrt ((t : ℝ) + γ))⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun t _ ↦ ?_
      rw [integral_const_mul]
      have hsq_α : (α (t + 1) - α t) ^ 2 ≤ κ ^ 2 / (4 * ((t : ℝ) + γ)) := by
        have h1 := pow_le_pow_left₀ (sub_nonneg.mpr (hα_mono t)) (hα_diff t) 2
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have he_le : ∫ ω, ‖e (t + 1) ω‖ ^ 2 ∂μ ≤ B / Real.sqrt ((t : ℝ) + γ) := by
        have h1 := hu_le (t + 1)
        have h2 : B / Real.sqrt (((t + 1 : ℕ) : ℝ) + γ) ≤ B / Real.sqrt ((t : ℝ) + γ) :=
          div_le_div_of_nonneg_left hB0 (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by push_cast; linarith))
        exact h1.trans h2
      have hmul := mul_le_mul hsq_α he_le (integral_nonneg fun ω ↦ sq_nonneg _) (by positivity)
      refine hmul.trans_eq ?_
      have hpos_tg : (t : ℝ) + γ ≠ 0 := by positivity
      have hpos_sg : Real.sqrt ((t : ℝ) + γ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : ∑ t ∈ range m, ((t : ℝ) + γ)⁻¹ * (Real.sqrt ((t : ℝ) + γ))⁻¹ ≤ 3 / Real.sqrt γ :=
      sum_inv_mul_inv_sqrt_le hγ1 m
    have hpos_sum : 0 ≤ ∑ t ∈ range m, ∫ ω, (α (t + 1) - α t) ^ 2 * ‖e (t + 1) ω‖ ^ 2 ∂μ :=
      sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc ∫ ω, ‖∑ t ∈ range m, (α (t + 1) - α t) • e (t + 1) ω‖ ^ 2 ∂μ
        ≤ (m : ℝ) * ∑ t ∈ range m, ∫ ω, (α (t + 1) - α t) ^ 2 * ‖e (t + 1) ω‖ ^ 2 ∂μ := hm1
      _ ≤ ((m + 1 : ℕ) : ℝ) * ((κ ^ 2 * B / 4) * (3 / Real.sqrt γ)) :=
          mul_le_mul hm_le (hsum_step.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            hpos_sum (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * (κ ^ 2 * B / 4) * (3 / Real.sqrt γ) := by ring
  set Tm : ℝ := ((m + 1 : ℕ) : ℝ)
  have hcombined : κ ^ 2 *
      (∫ ω, ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar‖ ^ 2 ∂μ) ≤
      (Tm ^ 2)⁻¹ *
        (2 * (Tm * σ2) +
          6 * (κ ^ 2 * γ * ‖x₀ - xStar‖ ^ 2) +
          6 * (Tm * (κ ^ 2 * B / 4) * (3 / Real.sqrt γ)) +
          6 * (κ ^ 2 * B * Real.sqrt (Tm + γ))) := by
    refine hint_mono.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hint_noise, hint_a0, hint_ab, hint_am]
  have hk2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hdiv : (∫ ω, ‖(range (m + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ x t ω) - xStar‖ ^ 2 ∂μ) ≤
      ((Tm ^ 2)⁻¹ *
        (2 * (Tm * σ2) +
          6 * (κ ^ 2 * γ * ‖x₀ - xStar‖ ^ 2) +
          6 * (Tm * (κ ^ 2 * B / 4) * (3 / Real.sqrt γ)) +
          6 * (κ ^ 2 * B * Real.sqrt (Tm + γ)))) / κ ^ 2 := by
    rw [le_div_iff₀ hk2_pos, mul_comm]
    exact hcombined
  refine hdiv.trans_eq ?_
  dsimp only [B]
  have hk_ne : κ ≠ 0 := hκ.ne'
  have hm_ne : Tm ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hsg_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp
  ring

end OptimizationDynamics.StochasticOptimization
