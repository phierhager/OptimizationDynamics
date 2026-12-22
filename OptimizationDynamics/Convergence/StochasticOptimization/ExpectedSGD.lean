/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
import OptimizationDynamics.Sequences.Recurrence
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Convergence.StochasticOptimization.Basic
import OptimizationDynamics.Operator.SmoothGradient

/-!
# General stochastic gradient descent theory

Finite-time expected convergence bounds for unconstrained stochastic gradient descent
`x (n + 1) = x n - η n • (F (x n) + ξ n)` on real Hilbert spaces under Lipschitz-continuous
gradients `F = ∇f`, conditionally centered oracle noise `ξ`, and the unified `(A, B, C)`
conditional second-moment model
`μ[‖ξ n‖² | ℱ n] ≤ A (f (x n) - fmin) + B ‖F (x n)‖² + C`.

## Main results

* `sgd_nonconvex_expected_gradient_sq_abc_le`: weighted squared-gradient bound under full
  `(A, B, C)` noise for smooth nonconvex objectives.
* `sgd_nonconvex_const_step_expected_gradient_sq_le` and
  `sgd_nonconvex_inv_sqrt_expected_gradient_sq_le`: `O(1 / √T)` best-iterate stationary rates.
* `sgd_polyak_lojasiewicz_const_step_expected_objective_gap_le` and
  `sgd_polyak_lojasiewicz_diminishing_expected_objective_gap_le`: linear-to-floor and `O(1 / T)`
  expected objective rates under the Polyak–Łojasiewicz inequality.
* `sgd_convex_ergodic_expected_objective_gap_le` and
  `sgd_convex_const_step_inv_sqrt_expected_objective_gap_le`: ergodic `O(1 / √T)` objective
  rates for smooth convex objectives.
* `sgd_strongly_convex_const_step_mean_square_le`,
  `sgd_strongly_convex_diminishing_mean_square_le`, and
  `sgd_strongly_convex_diminishing_objective_gap_le`: linear-to-floor and `O(1 / T)` distance and
  objective convergence for smooth strongly convex objectives.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E}

/-! ### Private algebraic and recursion helpers -/

private theorem sum_sub_le_exp_mul_add_of_le_one_add {Δ a b c : ℕ → ℝ}
    (hΔ : ∀ n, 0 ≤ Δ n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, Δ (n + 1) ≤ (1 + a n) * Δ n + b n - c n) (T : ℕ) :
    ∑ n ∈ range T, c n ≤ Real.exp (∑ n ∈ range T, a n) * (Δ 0 + ∑ n ∈ range T, b n) := by
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ range n, (1 + a k)
  have hP_pos (n : ℕ) : 0 < P n := Finset.prod_pos fun k _ ↦ by linarith [ha k]
  have hP_ge_one (n : ℕ) : 1 ≤ P n := Finset.one_le_prod₀ fun k _ ↦ by linarith [ha k]
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
    simp only [P, Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hP_pos n).le (by linarith [ha n])
  have hdiv_step (n : ℕ) : Δ (n + 1) / P (n + 1) + c n / P (n + 1) ≤ Δ n / P n + b n := by
    have h1 : (1 + a n) * Δ n / P (n + 1) = Δ n / P n := by
      simp only [P, Finset.prod_range_succ]
      have hPn : P n ≠ 0 := (hP_pos n).ne'
      have ha1 : 1 + a n ≠ 0 := by linarith [ha n]
      field_simp
    have h2 : b n / P (n + 1) ≤ b n := div_le_self (hb n) (hP_ge_one (n + 1))
    have h3 : (Δ (n + 1) + c n) / P (n + 1) ≤ ((1 + a n) * Δ n + b n) / P (n + 1) :=
      div_le_div_of_nonneg_right (by linarith [hstep n]) (hP_pos (n + 1)).le
    rw [add_div, add_div, h1] at h3
    linarith
  have htel : Δ T / P T + ∑ n ∈ range T, c n / P (n + 1) ≤ Δ 0 + ∑ n ∈ range T, b n := by
    induction T with
    | zero => simp [P]
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hdiv_step T]
  have hsum_c : (∑ n ∈ range T, c n) / P T ≤ ∑ n ∈ range T, c n / P (n + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    exact div_le_div_of_nonneg_left (hc n) (hP_pos (n + 1))
      (hP_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  have hPT : P T ≤ Real.exp (∑ n ∈ range T, a n) :=
    Real.prod_one_add_le_exp_sum (range T) ha
  have h0 : 0 ≤ Δ T / P T := div_nonneg (hΔ T) (hP_pos T).le
  have hcdiv : (∑ n ∈ range T, c n) / P T ≤ Δ 0 + ∑ n ∈ range T, b n := by linarith
  have hmul := (div_le_iff₀ (hP_pos T)).mp hcdiv
  exact hmul.trans ((mul_le_mul_of_nonneg_left hPT
    (add_nonneg (hΔ 0) (Finset.sum_nonneg fun n _ ↦ hb n))).trans_eq (mul_comm _ _))

private theorem inv_linear_rate_of_le_sub_div {u : ℕ → ℝ} {γ D : ℝ}
    (hγ : 2 ≤ γ) (hD : 0 ≤ D)
    (hstep : ∀ n, u (n + 1) ≤ (1 - 2 / ((n : ℝ) + γ)) * u n + D / ((n : ℝ) + γ) ^ 2) (n : ℕ) :
    u n ≤ max (γ * u 0) D / ((n : ℝ) + γ) := by
  let M := max (γ * u 0) D
  have hγpos : 0 < γ := by linarith
  have hDM : D ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := hD.trans hDM
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, le_div_iff₀ hγpos, mul_comm]
    exact le_max_left _ _
  | succ k ih =>
    let t : ℝ := (k : ℝ) + γ
    have ht2 : 2 ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have htpos : 0 < t := by linarith
    have ht1 : 0 < t + 1 := by linarith
    have hcoeff : 0 ≤ 1 - 2 / t := by
      rw [sub_nonneg, div_le_one htpos]
      exact ht2
    have h1 := mul_le_mul_of_nonneg_left ih hcoeff
    have h2 : D / t ^ 2 ≤ M / t ^ 2 := div_le_div_of_nonneg_right hDM (sq_nonneg t)
    have h3 : (1 - 2 / t) * (M / t) + M / t ^ 2 ≤ M / (t + 1) := by
      rw [le_div_iff₀ ht1]
      have hcalc : ((1 - 2 / t) * (M / t) + M / t ^ 2) * (t + 1) =
          M * ((t ^ 2 - 1) / t ^ 2) := by
        field_simp
        ring
      rw [hcalc]
      exact mul_le_of_le_one_right hM0 ((div_le_one (sq_pos_of_pos htpos)).mpr (by linarith))
    have hk := (hstep k).trans (add_le_add h1 h2) |>.trans h3
    simpa only [Nat.cast_succ, t, add_assoc, add_comm (1 : ℝ) γ] using hk

omit [CompleteSpace E] in
private theorem convex_min_le_of_grad_zero (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) {xStar : E} (hmin : F xStar = 0) (y : E) :
    f xStar ≤ f y := by
  have h := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ y) (hF xStar)
  rw [innerSL_apply_apply, hmin, inner_zero_left] at h
  linarith

omit [CompleteSpace E] in
private theorem norm_grad_sq_le_two_mul_lipschitz_gap
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0) (x : E) :
    ‖F x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f xStar) := by
  by_cases hLpos : 0 < (L : ℝ)
  · exact gradientStep_gradient_norm_sq_le_objective_gap hF hL hLpos
      (convex_min_le_of_grad_zero hf hF hmin) x
  · have hL0 : (L : ℝ) = 0 := le_antisymm (not_lt.mp hLpos) L.coe_nonneg
    have hdist : ‖F x - F xStar‖ ≤ 0 := by
      simpa only [hL0, zero_mul] using hL.norm_sub_le x xStar
    have hFx : F x = 0 := by
      have := norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _))
      rwa [hmin, sub_zero] at this
    rw [hFx, norm_zero, zero_pow two_ne_zero, hL0, mul_zero, zero_mul]

omit [CompleteSpace E] in
private theorem strongConvexOn_grad_sub_le {μs : ℝ}
    (hf : StrongConvexOn univ μs f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (x y : E) : f x - f y ≤ ⟪F x, x - y⟫_ℝ - μs * ‖x - y‖ ^ 2 / 2 := by
  have h := hf.inner_sub_add_sq_le (mem_univ x) (mem_univ y) (hF x)
  rw [← neg_sub x y, inner_neg_right, norm_neg] at h
  linarith

private theorem nonconvex_one_step_expected_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hη : ∀ n, 0 ≤ η n)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    {A B C fmin : ℝ} (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - fmin) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C) (n : ℕ) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f (x (n + 1) ω) - fmin ∂μ) ≤
      (1 + (L : ℝ) * A * η n ^ 2 / 2) * (∫ ω, f (x n ω) - fmin ∂μ) -
        (η n - (L : ℝ) * (1 + B) * η n ^ 2 / 2) * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) +
        (L : ℝ) * C * η n ^ 2 / 2 := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hcn := mkCenteredNoiseFacts hL η ξ ξ x₀ hfacts hξ2 hmean
  have hstep_pt (ω : Ω) : f (x (n + 1) ω) - fmin ≤ (f (x n ω) - fmin) -
      η n * ‖F (x n ω)‖ ^ 2 - η n * ⟪F (x n ω), ξ n ω⟫_ℝ +
      (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 := by
    have hdesc := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hdiff : x (n + 1) ω - x n ω = -(η n • (F (x n ω) + ξ n ω)) := by
      dsimp only [x]
      rw [robbinsMonro_succ]
      abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (hη n), mul_pow] at hdesc
    linarith
  have hi0 : Integrable (fun ω ↦ f (x n ω) - fmin) μ :=
    (hfacts.integrable_obj n).sub (integrable_const fmin)
  have hi1 : Integrable (fun ω ↦ f (x (n + 1) ω) - fmin) μ :=
    (hfacts.integrable_obj (n + 1)).sub (integrable_const fmin)
  have hiG : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2) μ := hfacts.integrable_grad_sq n
  have hiI : Integrable (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ) μ := hfacts.integrable_inner_grad_noise n
  have hiD : Integrable (fun ω ↦ ‖F (x n ω) + ξ n ω‖ ^ 2) μ := hfacts.integrable_dir_sq n
  have hiG' : Integrable (fun ω ↦ η n * ‖F (x n ω)‖ ^ 2) μ := hiG.const_mul (η n)
  have hiI' : Integrable (fun ω ↦ η n * ⟪F (x n ω), ξ n ω⟫_ℝ) μ := hiI.const_mul (η n)
  have hiD' : Integrable (fun ω ↦ (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2) μ :=
    hiD.const_mul ((L : ℝ) * η n ^ 2 / 2)
  have hi0G : Integrable (fun ω ↦ f (x n ω) - fmin - η n * ‖F (x n ω)‖ ^ 2) μ := hi0.sub hiG'
  have hi0GI : Integrable (fun ω ↦ (f (x n ω) - fmin - η n * ‖F (x n ω)‖ ^ 2) -
      η n * ⟪F (x n ω), ξ n ω⟫_ℝ) μ := hi0G.sub hiI'
  have hi_rhs : Integrable (fun ω ↦ ((f (x n ω) - fmin - η n * ‖F (x n ω)‖ ^ 2) -
      η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
      (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2) μ := hi0GI.add hiD'
  have hmono := integral_mono hi1 hi_rhs hstep_pt
  have hrhs_eq : (∫ ω, ((f (x n ω) - fmin - η n * ‖F (x n ω)‖ ^ 2) -
        η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
        (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ) =
      (∫ ω, f (x n ω) - fmin ∂μ) - η n * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) +
        (L : ℝ) * η n ^ 2 / 2 * ((∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
    calc _ = (∫ ω, (f (x n ω) - fmin - η n * ‖F (x n ω)‖ ^ 2) -
          η n * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ :=
          integral_add hi0GI hiD'
      _ = ((∫ ω, f (x n ω) - fmin - η n * ‖F (x n ω)‖ ^ 2 ∂μ) -
          ∫ ω, η n * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ := by
          rw [integral_sub hi0G hiI']
      _ = (((∫ ω, f (x n ω) - fmin ∂μ) - ∫ ω, η n * ‖F (x n ω)‖ ^ 2 ∂μ) -
          ∫ ω, η n * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, (L : ℝ) * η n ^ 2 / 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ := by
          rw [integral_sub hi0 hiG']
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            hcn.integral_inner_grad_noise n, mul_zero, sub_zero,
            hcn.integral_grad_add_noise_sq n]
  rw [hrhs_eq] at hmono
  have hvar_int : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
      A * (∫ ω, f (x n ω) - fmin ∂μ) + B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
    have hA' : Integrable (fun ω ↦ A * (f (x n ω) - fmin)) μ := hi0.const_mul A
    have hB' : Integrable (fun ω ↦ B * ‖F (x n ω)‖ ^ 2) μ := hiG.const_mul B
    have hAB' : Integrable (fun ω ↦ A * (f (x n ω) - fmin) + B * ‖F (x n ω)‖ ^ 2) μ :=
      hA'.add hB'
    have hsum : Integrable (fun ω ↦ (A * (f (x n ω) - fmin) +
        B * ‖F (x n ω)‖ ^ 2) + C) μ := hAB'.add (integrable_const C)
    have hvar' : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
        ∫ ω, (A * (f (x n ω) - fmin) + B * ‖F (x n ω)‖ ^ 2) + C ∂μ := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_mono_ae integrable_condExp hsum (hvar n)
    have hvar_eq : (∫ ω, (A * (f (x n ω) - fmin) + B * ‖F (x n ω)‖ ^ 2) + C ∂μ) =
        A * (∫ ω, f (x n ω) - fmin ∂μ) + B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
      rw [integral_add hAB' (integrable_const C), integral_add hA' hB',
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  have hc_nn : 0 ≤ (L : ℝ) * η n ^ 2 / 2 := by positivity
  nlinarith

private theorem convex_one_step_expected_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hη : ∀ n, 0 ≤ η n)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0) {xStar : E} (hmin : F xStar = 0)
    {A B C : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    {μs : ℝ} (_hμs : 0 ≤ μs)
    (hcurv : ∀ u, f u - f xStar ≤ ⟪F u, u - xStar⟫_ℝ - μs * ‖u - xStar‖ ^ 2 / 2) (n : ℕ) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) ≤
      (1 - μs * η n) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) -
        2 * η n * (1 - η n * ((L : ℝ) + A / 2 + (L : ℝ) * B)) *
          (∫ ω, f (x n ω) - f xStar ∂μ) + η n ^ 2 * C := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hcn := mkCenteredNoiseFacts hL η ξ ξ x₀ hfacts hξ2 hmean
  have hpt (ω : Ω) : ‖x (n + 1) ω - xStar‖ ^ 2 = ‖x n ω - xStar‖ ^ 2 -
      2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ +
      η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 := by
    have hdiff : x (n + 1) ω - xStar = (x n ω - xStar) - η n • (F (x n ω) + ξ n ω) := by
      dsimp only [x]; rw [robbinsMonro_succ]; abel
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, inner_add_right,
      real_inner_comm (F (x n ω)), norm_smul, Real.norm_of_nonneg (hη n), mul_pow]
    ring
  have hi_dist : Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ 2) μ := hfacts.integrable_dist_sq xStar n
  have hi_dist1 : Integrable (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) μ :=
    hfacts.integrable_dist_sq xStar (n + 1)
  have hi_gap : Integrable (fun ω ↦ f (x n ω) - f xStar) μ :=
    (hfacts.integrable_obj n).sub (integrable_const (f xStar))
  have hi_grad : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2) μ := hfacts.integrable_grad_sq n
  have hi_sub : Integrable (fun ω ↦ ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
    hfacts.integrable_inner_sub_noise xStar n
  have hi_dir : Integrable (fun ω ↦ ‖F (x n ω) + ξ n ω‖ ^ 2) μ := hfacts.integrable_dir_sq n
  have hi_d' : Integrable (fun ω ↦ (1 - μs * η n) * ‖x n ω - xStar‖ ^ 2) μ :=
    hi_dist.const_mul _
  have hi_g' : Integrable (fun ω ↦ 2 * η n * (f (x n ω) - f xStar)) μ := hi_gap.const_mul _
  have hi_s' : Integrable (fun ω ↦ 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ := hi_sub.const_mul _
  have hi_dir' : Integrable (fun ω ↦ η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2) μ := hi_dir.const_mul _
  have hi_dg : Integrable (fun ω ↦ (1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 -
      2 * η n * (f (x n ω) - f xStar)) μ := hi_d'.sub hi_g'
  have hi_dgs : Integrable (fun ω ↦ ((1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 -
      2 * η n * (f (x n ω) - f xStar)) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
    hi_dg.sub hi_s'
  have hpt_le (ω : Ω) : ‖x (n + 1) ω - xStar‖ ^ 2 ≤
      ((1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 - 2 * η n * (f (x n ω) - f xStar)) -
      2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ + η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 := by
    rw [hpt ω]
    have h1 := mul_le_mul_of_nonneg_left (hcurv (x n ω)) (mul_nonneg zero_le_two (hη n))
    linarith
  have hi_rhs : Integrable (fun ω ↦ ((1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 -
      2 * η n * (f (x n ω) - f xStar) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) +
      η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2) μ := hi_dgs.add hi_dir'
  have hmono := integral_mono hi_dist1 hi_rhs hpt_le
  have hrhs_eq : (∫ ω, ((1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 -
        2 * η n * (f (x n ω) - f xStar) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) +
        η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ) =
      (1 - μs * η n) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) -
        2 * η n * (∫ ω, f (x n ω) - f xStar ∂μ) +
        η n ^ 2 * ((∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
    calc _ = (∫ ω, (1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 -
          2 * η n * (f (x n ω) - f xStar) - 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ := integral_add hi_dgs hi_dir'
      _ = ((∫ ω, (1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 -
          2 * η n * (f (x n ω) - f xStar) ∂μ) -
          ∫ ω, 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ := by rw [integral_sub hi_dg hi_s']
      _ = (((∫ ω, (1 - μs * η n) * ‖x n ω - xStar‖ ^ 2 ∂μ) -
          ∫ ω, 2 * η n * (f (x n ω) - f xStar) ∂μ) -
          ∫ ω, 2 * η n * ⟪x n ω - xStar, ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, η n ^ 2 * ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ := by rw [integral_sub hi_d' hi_g']
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            hcn.integral_inner_sub_noise xStar n, mul_zero, sub_zero,
            hcn.integral_grad_add_noise_sq n]
  rw [hrhs_eq] at hmono
  have hvar_int : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
      A * (∫ ω, f (x n ω) - f xStar ∂μ) + B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
    have hA' : Integrable (fun ω ↦ A * (f (x n ω) - f xStar)) μ := hi_gap.const_mul A
    have hB' : Integrable (fun ω ↦ B * ‖F (x n ω)‖ ^ 2) μ := hi_grad.const_mul B
    have hAB' : Integrable (fun ω ↦ A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2) μ :=
      hA'.add hB'
    have hsum : Integrable (fun ω ↦ (A * (f (x n ω) - f xStar) +
        B * ‖F (x n ω)‖ ^ 2) + C) μ := hAB'.add (integrable_const C)
    have hvar' : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
        ∫ ω, (A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2) + C ∂μ := by
      rw [← integral_condExp (ℱ.le n)]
      exact integral_mono_ae integrable_condExp hsum (hvar n)
    have hvar_eq : (∫ ω, (A * (f (x n ω) - f xStar) + B * ‖F (x n ω)‖ ^ 2) + C ∂μ) =
        A * (∫ ω, f (x n ω) - f xStar ∂μ) + B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + C := by
      rw [integral_add hAB' (integrable_const C), integral_add hA' hB',
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  have hgrad_le : (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤ 2 * (L : ℝ) * (∫ ω, f (x n ω) - f xStar ∂μ) := by
    have h := integral_mono hi_grad (hi_gap.const_mul (2 * (L : ℝ)))
      (fun ω ↦ norm_grad_sq_le_two_mul_lipschitz_gap hf hF hL hmin (x n ω))
    rwa [integral_const_mul] at h
  have hdir_le : (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
      (2 * (L : ℝ) + A + 2 * (L : ℝ) * B) * (∫ ω, f (x n ω) - f xStar ∂μ) + C := by
    have hB1 : B * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤
        B * (2 * (L : ℝ) * (∫ ω, f (x n ω) - f xStar ∂μ)) :=
      mul_le_mul_of_nonneg_left hgrad_le hB
    nlinarith
  have hηsq : 0 ≤ η n ^ 2 := sq_nonneg (η n)
  nlinarith [mul_le_mul_of_nonneg_left hdir_le hηsq]

/-! ### 1. Smooth nonconvex SGD under ABC noise -/

/-- **Smooth nonconvex SGD under ABC conditional noise.** For an `L`-smooth objective bounded
below by `fmin`, conditionally centered oracle noise with
`μ[‖ξ n‖² | ℱ n] ≤ A (f (x n) - fmin) + B ‖F (x n)‖² + C`, and step sizes satisfying
`η n * L * (1 + B) ≤ 1`, the stepsize-weighted expected squared gradient norm satisfies the
explicit exponential-growth ABC bound of [khaled2020]. This differs from [khaled2020],
Theorem 2, by allowing time-varying step sizes `η n` and stating the bound in Hilbert spaces. -/
@[main_result, cite khaled2020 "Theorem 2, nonconvex SGD under expected smoothness"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "weighted squared gradient norm under ABC noise")]
theorem sgd_nonconvex_expected_gradient_sq_abc_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    (hη : ∀ n, 0 ≤ η n) {A B C : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : ∀ n, η n * (L : ℝ) * (1 + B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - fmin) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    {T : ℕ} (hT : 0 < ∑ n ∈ range T, η n) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∑ n ∈ range T, η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) / (∑ n ∈ range T, η n) ≤
      2 * Real.exp (((L : ℝ) * A / 2) * ∑ n ∈ range T, η n ^ 2) *
        ((f x₀ - fmin) + ((L : ℝ) * C / 2) * ∑ n ∈ range T, η n ^ 2) /
          (∑ n ∈ range T, η n) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let Δ : ℕ → ℝ := fun n ↦ ∫ ω, f (x n ω) - fmin ∂μ
  let a : ℕ → ℝ := fun n ↦ (L : ℝ) * A * η n ^ 2 / 2
  let b : ℕ → ℝ := fun n ↦ (L : ℝ) * C * η n ^ 2 / 2
  let c : ℕ → ℝ := fun n ↦ η n / 2 * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ
  have hΔ (n : ℕ) : 0 ≤ Δ n := integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (x n ω))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp only [a]; positivity
  have hb (n : ℕ) : 0 ≤ b n := by dsimp only [b]; positivity
  have hc (n : ℕ) : 0 ≤ c n :=
    mul_nonneg (div_nonneg (hη n) zero_le_two) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hstep_seq (n : ℕ) : Δ (n + 1) ≤ (1 + a n) * Δ n + b n - c n := by
    have hone := nonconvex_one_step_expected_le hF hL hη hξm hξ2 hmean hvar n
    have hcoeff : η n / 2 ≤ η n - (L : ℝ) * (1 + B) * η n ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hstep n) (hη n)]
    have hG0 : 0 ≤ ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    dsimp only [Δ, a, b, c]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hG0]
  have hsum := sum_sub_le_exp_mul_add_of_le_one_add hΔ ha hb hc hstep_seq T
  have hΔ0 : Δ 0 = f x₀ - fmin := by
    dsimp only [Δ, x]
    simp [robbinsMonro_zero, integral_const, probReal_univ]
  have hsum_a : ∑ n ∈ range T, a n = ((L : ℝ) * A / 2) * ∑ n ∈ range T, η n ^ 2 := by
    calc ∑ n ∈ range T, a n = ∑ n ∈ range T, ((L : ℝ) * A / 2) * η n ^ 2 :=
          sum_congr rfl fun n _ ↦ by dsimp only [a]; ring
      _ = ((L : ℝ) * A / 2) * ∑ n ∈ range T, η n ^ 2 := (mul_sum _ _ _).symm
  have hsum_b : ∑ n ∈ range T, b n = ((L : ℝ) * C / 2) * ∑ n ∈ range T, η n ^ 2 := by
    calc ∑ n ∈ range T, b n = ∑ n ∈ range T, ((L : ℝ) * C / 2) * η n ^ 2 :=
          sum_congr rfl fun n _ ↦ by dsimp only [b]; ring
      _ = ((L : ℝ) * C / 2) * ∑ n ∈ range T, η n ^ 2 := (mul_sum _ _ _).symm
  have hsum_c : ∑ n ∈ range T, c n = (∑ n ∈ range T, η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) / 2 := by
    calc ∑ n ∈ range T, c n = ∑ n ∈ range T, (η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) / 2 :=
          sum_congr rfl fun n _ ↦ by dsimp only [c]; ring
      _ = (∑ n ∈ range T, η n * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) / 2 := (sum_div _ _ _).symm
  rw [hΔ0, hsum_a, hsum_b, hsum_c] at hsum
  exact div_le_div_of_nonneg_right (by linarith) hT.le

/-- **Best-iterate expected stationarity for constant-step nonconvex SGD.** Under bounded
relative-plus-additive variance `μ[‖ξ n‖² | ℱ n] ≤ B ‖F (x n)‖² + C` and constant stepsize
`0 < η0` with `η0 * L * (1 + B) ≤ 1`, some iterate before `T` satisfies
`𝔼[‖F (x n)‖²] ≤ 2 (f x₀ - fmin) / (η0 * T) + L * C * η0`. This differs from [ghadimi2013]
by allowing relative gradient variance `B` in an arbitrary real inner-product space. -/
@[main_result, cite ghadimi2013 "Theorem 2.1, smooth nonconvex SGD" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := bestIterate)
    (rate := "2(f(x₀)-fmin)/(η T) + L C η expected squared gradient norm")]
theorem sgd_nonconvex_const_step_expected_gradient_sq_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    {η0 B C : ℝ} (hη0 : 0 < η0) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : η0 * (L : ℝ) * (1 + B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      B * ‖F (robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    {T : ℕ} (hT : 0 < T) :
    let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
    ∃ n < T, (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤
      2 * (f x₀ - fmin) / (η0 * (T : ℝ)) + (L : ℝ) * C * η0 := by
  let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
  have hTpos : 0 < ∑ _n ∈ range T, η0 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hT) hη0
  have hvar' (n : ℕ) : μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      0 * (f (x n ω) - fmin) + B * ‖F (x n ω)‖ ^ 2 + C := by
    filter_upwards [hvar n] with ω hω
    simpa only [zero_mul, zero_add] using hω
  have habc := sgd_nonconvex_expected_gradient_sq_abc_le hF hL hlower (fun _ ↦ hη0.le)
    le_rfl hB hC (fun _ ↦ hstep) hξm hξ2 hmean hvar' hTpos
  simp only [mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one, sum_const, card_range,
    nsmul_eq_mul] at habc
  have hne : (range T).Nonempty := nonempty_range_iff.mpr hT.ne'
  obtain ⟨n, hn, hmin_n⟩ := (range T).exists_min_image
    (fun k ↦ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) hne
  refine ⟨n, mem_range.mp hn, ?_⟩
  have havg_le : (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤
      (∑ k ∈ range T, η0 * ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ) / ((T : ℝ) * η0) := by
    rw [le_div_iff₀ (by simpa only [sum_const, card_range, nsmul_eq_mul] using hTpos)]
    calc (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) * ((T : ℝ) * η0)
        = ∑ _k ∈ range T, η0 * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ range T, η0 * ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ :=
          sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hmin_n k hk) hη0.le
  refine havg_le.trans (habc.trans_eq ?_)
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hηne : η0 ≠ 0 := hη0.ne'
  field_simp

/-- **`O(1 / √T)` nonconvex SGD stationarity rate.** With horizon-tuned step size
`η = c0 / √T` satisfying the smoothness stability threshold, some iterate before `T` achieves
expected squared gradient norm `O(1 / √T)`. This differs from [ghadimi2013], Corollary 2.2,
by using deterministic `robbinsMonro` steps in a general Hilbert-space filtration. -/
@[main_result, cite ghadimi2013 "Corollary 2.2, O(1/√T) nonconvex SGD rate"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := bestIterate)
    (rate := "O(1/√T) expected squared gradient norm")]
theorem sgd_nonconvex_inv_sqrt_expected_gradient_sq_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    {c0 B C : ℝ} (hc0 : 0 < c0) (hB : 0 ≤ B) (hC : 0 ≤ C) {T : ℕ} (hT : 0 < T)
    (hstep : (c0 / Real.sqrt T) * (L : ℝ) * (1 + B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      B * ‖F (robbinsMonro F (fun _ ↦ c0 / Real.sqrt T) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C) :
    let η0 := c0 / Real.sqrt T
    let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
    ∃ n < T, (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) ≤
      (2 * (f x₀ - fmin) / c0 + (L : ℝ) * C * c0) / Real.sqrt T := by
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hη0 : 0 < c0 / Real.sqrt T := div_pos hc0 hsq
  obtain ⟨n, hn, hbound⟩ := sgd_nonconvex_const_step_expected_gradient_sq_le hF hL hlower hη0 hB hC
    hstep hξm hξ2 hmean hvar hT
  refine ⟨n, hn, hbound.trans_eq ?_⟩
  have hTsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
  have hsqne : Real.sqrt T ≠ 0 := hsq.ne'
  have hc0ne : c0 ≠ 0 := hc0.ne'
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg T)]
  ring

/-! ### 2. Polyak–Łojasiewicz (PL) nonconvex SGD -/

/-- **Constant-step PL SGD under ABC noise.** Under the global Polyak–Łojasiewicz inequality
`2 μpl (f x - fmin) ≤ ‖F x‖²` and `L`-smoothness with ABC noise, a constant step size
`0 < η0` satisfying `η0 * L * (1 + B) ≤ 1`, `η0 * L * A ≤ μpl`, and `η0 * μpl ≤ 2` gives linear
decay of the expected objective gap to the `O(η0)` variance floor, generalizing [karimi2016],
Theorem 4, to ABC conditional second moments. -/
@[main_result, cite karimi2016 "Theorem 4, SGD under PL" (relation := generalizes),
  convergence (problem := polyakLojasiewicz) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "Geometric decay (1 - η μ / 2)^n plus O(η) variance floor")]
theorem sgd_polyak_lojasiewicz_const_step_expected_objective_gap_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μpl fmin : ℝ} (hμ : 0 < μpl) (hPL : IsPolyakLojasiewicz μpl f F fmin)
    (hlower : ∀ x, fmin ≤ f x)
    {η0 A B C : ℝ} (hη0 : 0 < η0) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep1 : η0 * (L : ℝ) * (1 + B) ≤ 1) (hstep2 : η0 * (L : ℝ) * A ≤ μpl)
    (hstep3 : η0 * μpl ≤ 2)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀) n ω) - fmin) +
        B * ‖F (robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    (n : ℕ) :
    let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
    (∫ ω, f (x n ω) - fmin ∂μ) ≤
      (1 - η0 * μpl / 2) ^ n * (f x₀ - fmin) + (L : ℝ) * C * η0 / μpl := by
  let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, f (x k ω) - fmin ∂μ
  have hfacts := mkSGDFacts hF hL (fun _ ↦ η0) ξ x₀ hξm hξ2
  have hq0 : 0 ≤ 1 - η0 * μpl / 2 := by linarith
  have hq1 : 1 - η0 * μpl / 2 < 1 := by linarith [mul_pos hη0 hμ]
  have hrec (k : ℕ) : u (k + 1) ≤ (1 - η0 * μpl / 2) * u k + (L : ℝ) * C * η0 ^ 2 / 2 := by
    have hone := nonconvex_one_step_expected_le hF hL (fun _ ↦ hη0.le) hξm hξ2 hmean hvar k
    have hcoeff : η0 / 2 ≤ η0 - (L : ℝ) * (1 + B) * η0 ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hstep1 hη0.le]
    have hG0 : 0 ≤ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hPL_int : 2 * μpl * u k ≤ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := by
      have hi_gap := (hfacts.integrable_obj k).sub (integrable_const fmin)
      have hi_grad := hfacts.integrable_grad_sq k
      have hm := integral_mono (hi_gap.const_mul (2 * μpl)) hi_grad (fun ω ↦ hPL (x k ω))
      rwa [integral_const_mul] at hm
    have hA_le : (L : ℝ) * A * η0 ^ 2 / 2 ≤ η0 * μpl / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hstep2 hη0.le]
    have hu0 : 0 ≤ u k := integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (x k ω))
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hG0,
      mul_le_mul_of_nonneg_left hPL_int (half_pos hη0).le,
      mul_le_mul_of_nonneg_right hA_le hu0]
  have hpow := le_pow_mul_add_one_sub_pow_mul_div hq0 hq1 hrec n
  have hu0 : u 0 = f x₀ - fmin := by
    dsimp only [u, x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
  have hfloor : (1 - (1 - η0 * μpl / 2) ^ n) * (((L : ℝ) * C * η0 ^ 2 / 2) /
      (1 - (1 - η0 * μpl / 2))) ≤ (L : ℝ) * C * η0 / μpl := by
    have h1q : 1 - (1 - η0 * μpl / 2) = η0 * μpl / 2 := by ring
    have hdiv : ((L : ℝ) * C * η0 ^ 2 / 2) / (η0 * μpl / 2) = (L : ℝ) * C * η0 / μpl := by
      have hηne : η0 ≠ 0 := hη0.ne'
      have hμne : μpl ≠ 0 := hμ.ne'
      field_simp
    rw [h1q, hdiv]
    have hpow_le : 0 ≤ (1 - η0 * μpl / 2) ^ n := pow_nonneg hq0 n
    have hpos_fl : 0 ≤ (L : ℝ) * C * η0 / μpl := by positivity
    nlinarith
  rw [hu0] at hpow
  linarith [hpow, hfloor]

/-- **Diminishing-step `O(1 / T)` PL SGD under ABC noise.** With stepsizes
`η n = 4 / (μpl * (n + γ))` where `γ ≥ 2` keeps `η 0 * L * (1 + B) ≤ 1` and
`η 0 * L * A ≤ μpl`, the expected objective gap decays at rate `O(1 / (n + γ))`.
This differs from [khaled2020], Theorem 4, via explicit inverse-linear steps in Hilbert spaces. -/
@[main_result, cite khaled2020 "Theorem 4, PL SGD with diminishing stepsizes"
  (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "O(1/T) expected objective gap under PL and ABC noise")]
theorem sgd_polyak_lojasiewicz_diminishing_expected_objective_gap_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μpl fmin γ A B C : ℝ} (hμ : 0 < μpl) (hPL : IsPolyakLojasiewicz μpl f F fmin)
    (hlower : ∀ x, fmin ≤ f x) (hγ : 2 ≤ γ)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep1 : (4 / (μpl * γ)) * (L : ℝ) * (1 + B) ≤ 1)
    (hstep2 : (4 / (μpl * γ)) * (L : ℝ) * A ≤ μpl)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun k ↦ 4 / (μpl * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω) - fmin) +
        B * ‖F (robbinsMonro F (fun k ↦ 4 / (μpl * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    (n : ℕ) :
    let η := fun k : ℕ ↦ 4 / (μpl * ((k : ℝ) + γ))
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f (x n ω) - fmin ∂μ) ≤
      max (γ * (f x₀ - fmin)) (8 * (L : ℝ) * C / μpl ^ 2) / ((n : ℝ) + γ) := by
  let η : ℕ → ℝ := fun k ↦ 4 / (μpl * ((k : ℝ) + γ))
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, f (x k ω) - fmin ∂μ
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hηpos (k : ℕ) : 0 < η k := by
    dsimp only [η]
    have : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have hη (k : ℕ) : 0 ≤ η k := (hηpos k).le
  have hη_le (k : ℕ) : η k ≤ 4 / (μpl * γ) := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) hμ.le)
  have hrec (k : ℕ) : u (k + 1) ≤ (1 - 2 / ((k : ℝ) + γ)) * u k +
      (8 * (L : ℝ) * C / μpl ^ 2) / ((k : ℝ) + γ) ^ 2 := by
    have hone := nonconvex_one_step_expected_le hF hL hη hξm hξ2 hmean hvar k
    have hs1 : η k * (L : ℝ) * (1 + B) ≤ 1 := calc
      η k * (L : ℝ) * (1 + B) ≤ (4 / (μpl * γ)) * (L : ℝ) * (1 + B) := by gcongr; exact hη_le k
      _ ≤ 1 := hstep1
    have hs2 : η k * (L : ℝ) * A ≤ μpl := calc
      η k * (L : ℝ) * A ≤ (4 / (μpl * γ)) * (L : ℝ) * A := by gcongr; exact hη_le k
      _ ≤ μpl := hstep2
    have hcoeff : η k / 2 ≤ η k - (L : ℝ) * (1 + B) * η k ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hs1 (hη k)]
    have hG0 : 0 ≤ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hPL_int : 2 * μpl * u k ≤ ∫ ω, ‖F (x k ω)‖ ^ 2 ∂μ := by
      have hi_gap := (hfacts.integrable_obj k).sub (integrable_const fmin)
      have hi_grad := hfacts.integrable_grad_sq k
      have hm := integral_mono (hi_gap.const_mul (2 * μpl)) hi_grad (fun ω ↦ hPL (x k ω))
      rwa [integral_const_mul] at hm
    have hA_le : (L : ℝ) * A * η k ^ 2 / 2 ≤ η k * μpl / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hs2 (hη k)]
    have hu0 : 0 ≤ u k := integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (x k ω))
    have hημ : η k * μpl / 2 = 2 / ((k : ℝ) + γ) := by
      dsimp only [η]
      have hμne : μpl ≠ 0 := hμ.ne'
      have hkpos : (k : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp
      ring
    have hnoise_eq : (L : ℝ) * C * η k ^ 2 / 2 =
        (8 * (L : ℝ) * C / μpl ^ 2) / ((k : ℝ) + γ) ^ 2 := by
      dsimp only [η]
      have hμne : μpl ≠ 0 := hμ.ne'
      have hkpos : (k : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp
      ring
    have hmain : u (k + 1) ≤ (1 - η k * μpl / 2) * u k + (L : ℝ) * C * η k ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hG0,
        mul_le_mul_of_nonneg_left hPL_int (half_pos (hηpos k)).le,
        mul_le_mul_of_nonneg_right hA_le hu0]
    rwa [hημ, hnoise_eq] at hmain
  have hrate := inv_linear_rate_of_le_sub_div hγ (by positivity) hrec n
  have hu0 : u 0 = f x₀ - fmin := by
    dsimp only [u, x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
  simpa only [hu0] using hrate

/-! ### 3. Smooth convex SGD under ABC noise -/

/-- **Ergodic objective convergence for smooth convex SGD under ABC noise.** Under convexity,
`L`-smoothness, minimizer `F xStar = 0`, ABC noise `μ[‖ξ n‖² | ℱ n] ≤ A (f (x n) - f xStar) +
B ‖F (x n)‖² + C`, and step sizes `2 * η n * (L + A / 2 + L * B) ≤ 1`, the expected objective
gap at the stepsize-weighted average iterate is at most
`(‖x₀ - xStar‖² + C ∑ η n²) / ∑ η n`. This differs from [nemirovski2009], Section 2.2,
by using ABC conditional noise on unconstrained Hilbert spaces rather than bounded domains. -/
@[main_result, cite nemirovski2009 "Section 2.2, convex SGD expectation bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "(‖x₀-x⋆‖² + C ∑ η²) / ∑ η expected averaged objective gap")]
theorem sgd_convex_ergodic_expected_objective_gap_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    (hη : ∀ n, 0 ≤ η n) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ n, 2 * η n * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    {T : ℕ} (hT : 0 < ∑ n ∈ range T, η n) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      (‖x₀ - xStar‖ ^ 2 + C * ∑ n ∈ range T, η n ^ 2) / ∑ n ∈ range T, η n := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hcurv (u : E) : f u - f xStar ≤ ⟪F u, u - xStar⟫_ℝ - 0 * ‖u - xStar‖ ^ 2 / 2 := by
    have h := hf.fderiv_apply_sub_le (mem_univ u) (mem_univ xStar) (hF u)
    rw [innerSL_apply_apply, ← neg_sub u xStar, inner_neg_right] at h
    linarith
  have hrec (n : ℕ) : η n * (∫ ω, f (x n ω) - f xStar ∂μ) ≤
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) - (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) + η n ^ 2 * C := by
    have hone := convex_one_step_expected_le hf hF hL hη hξm hξ2 hmean hmin hA hB hvar
      le_rfl hcurv n
    have hgap0 : 0 ≤ ∫ ω, f (x n ω) - f xStar ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (convex_min_le_of_grad_zero hf hF hmin (x n ω))
    have h1 : η n * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1 / 2 := by linarith [hstep n]
    have hcoeff : η n ≤ 2 * η n * (1 - η n * ((L : ℝ) + A / 2 + (L : ℝ) * B)) := by
      nlinarith [h1, hη n]
    dsimp only [x] at hone ⊢
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hgap0]
  have htel : ∑ n ∈ range T, η n * (∫ ω, f (x n ω) - f xStar ∂μ) ≤
      ‖x₀ - xStar‖ ^ 2 + C * ∑ n ∈ range T, η n ^ 2 := by
    have hsum_rec : ∀ m, ∑ n ∈ range m, η n * (∫ ω, f (x n ω) - f xStar ∂μ) ≤
        ((∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) - ∫ ω, ‖x m ω - xStar‖ ^ 2 ∂μ) +
          ∑ n ∈ range m, η n ^ 2 * C := by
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
    have hCsum : ∑ n ∈ range T, η n ^ 2 * C = C * ∑ n ∈ range T, η n ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun n _ ↦ by ring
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
      (f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar)) μ :=
    hi_avg.const_mul _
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

/-- **`O(1 / √T)` ergodic objective rate for smooth convex SGD.** With constant step size
`η = c0 / √T` satisfying `2 * η * (L + A / 2 + L * B) ≤ 1`, the expected objective gap at the
uniform average is `O(1 / √T)`. This differs from [nemirovski2009], Section 2.2, by using
unconstrained ABC conditional variance bounds on real Hilbert spaces. -/
@[main_result, cite nemirovski2009 "Section 2.2, O(1/√T) convex SGD rate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(1/√T) expected averaged objective gap")]
theorem sgd_convex_const_step_inv_sqrt_expected_objective_gap_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    {c0 A B C : ℝ} (hc0 : 0 < c0) (hA : 0 ≤ A) (hB : 0 ≤ B) {T : ℕ} (hT : 0 < T)
    (hstep : 2 * (c0 / Real.sqrt T) * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun _ ↦ c0 / Real.sqrt T) ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F (fun _ ↦ c0 / Real.sqrt T) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C) :
    let η0 := c0 / Real.sqrt T
    let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass (fun _ ↦ η0) (fun t ↦ x t ω)) - f xStar ∂μ) ≤
      (‖x₀ - xStar‖ ^ 2 / c0 + C * c0) / Real.sqrt T := by
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hη0 : 0 < c0 / Real.sqrt T := div_pos hc0 hsq
  have hTpos : 0 < ∑ _n ∈ range T, (c0 / Real.sqrt T) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hT) hη0
  have hbound := sgd_convex_ergodic_expected_objective_gap_le hf hF hL hmin
    (fun _ ↦ hη0.le) hA hB (fun _ ↦ hstep) hξm hξ2 hmean hvar hTpos
  refine hbound.trans_eq ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hTsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
  have hsqne : Real.sqrt T ≠ 0 := hsq.ne'
  have hc0ne : c0 ≠ 0 := hc0.ne'
  have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg T)]
  ring

/-! ### 4. Smooth strongly convex SGD under ABC noise -/

/-- **Constant-step smooth strongly convex SGD under ABC noise.** Under `μs`-strong convexity,
`L`-smoothness, `F xStar = 0`, ABC conditional noise, and constant step size `0 < η0` with
`η0 * (L + A / 2 + L * B) ≤ 1` and `η0 * μs ≤ 1`, the expected squared distance contracts
geometrically to the variance floor `η0 * C / μs`. This differs from [bottou2018], Theorem 4.6,
by incorporating the full ABC noise model and Hilbert-space inner products. -/
@[main_result, cite bottou2018 "Theorem 4.6, constant-step strongly convex SGD"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Geometric decay (1 - μ η)^n plus η C / μ under ABC noise")]
theorem sgd_strongly_convex_const_step_mean_square_le
    {μs : ℝ} (hμ : 0 < μs) (hf : StrongConvexOn univ μs f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {xStar : E} (hmin : F xStar = 0)
    {η0 A B C : ℝ} (hη0 : 0 < η0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep1 : η0 * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1) (hstep2 : η0 * μs ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    (n : ℕ) :
    let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
    (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) ≤
      (1 - μs * η0) ^ n * ‖x₀ - xStar‖ ^ 2 + η0 * C / μs := by
  let x := robbinsMonro F (fun _ ↦ η0) ξ (fun _ ↦ x₀)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  have hcvx : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity
  have hq0 : 0 ≤ 1 - μs * η0 := by linarith
  have hq1 : 1 - μs * η0 < 1 := by linarith [mul_pos hμ hη0]
  have hrec (k : ℕ) : u (k + 1) ≤ (1 - μs * η0) * u k + η0 ^ 2 * C := by
    have hone := convex_one_step_expected_le hcvx hF hL (fun _ ↦ hη0.le) hξm hξ2 hmean hmin
      hA hB hvar hμ.le (fun u ↦ strongConvexOn_grad_sub_le hf hF u xStar) k
    have hgap0 : 0 ≤ ∫ ω, f (x k ω) - f xStar ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (convex_min_le_of_grad_zero hcvx hF hmin (x k ω))
    have hcoeff0 : 0 ≤ 2 * η0 * (1 - η0 * ((L : ℝ) + A / 2 + (L : ℝ) * B)) :=
      mul_nonneg (mul_nonneg zero_le_two hη0.le) (sub_nonneg.mpr hstep1)
    nlinarith [mul_nonneg hcoeff0 hgap0]
  have hpow := le_pow_mul_add_one_sub_pow_mul_div hq0 hq1 hrec n
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u, x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
  have hfloor : (1 - (1 - μs * η0) ^ n) * (η0 ^ 2 * C / (1 - (1 - μs * η0))) ≤ η0 * C / μs := by
    have h1q : 1 - (1 - μs * η0) = μs * η0 := by ring
    have hdiv : η0 ^ 2 * C / (μs * η0) = η0 * C / μs := by
      have hηne : η0 ≠ 0 := hη0.ne'
      have hμne : μs ≠ 0 := hμ.ne'
      field_simp
    rw [h1q, hdiv]
    have hpow_le : 0 ≤ (1 - μs * η0) ^ n := pow_nonneg hq0 n
    have hpos_fl : 0 ≤ η0 * C / μs := by positivity
    nlinarith
  rw [hu0] at hpow
  linarith [hpow, hfloor]

/-- **Diminishing-step `O(1 / T)` strongly convex SGD mean-square rate.** With stepsizes
`η n = 2 / (μs * (n + γ))` where `γ ≥ 2` keeps `η 0 * (L + A / 2 + L * B) ≤ 1`, the expected
squared distance decays at rate `O(1 / (n + γ))` under ABC noise. This differs from
[bottou2018], Theorem 4.7, by allowing ABC noise growth and Hilbert-space iterates. -/
@[main_result, cite bottou2018 "Theorem 4.7, diminishing-step strongly convex SGD"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(1/T) expected squared distance under ABC noise")]
theorem sgd_strongly_convex_diminishing_mean_square_le
    {μs γ A B C : ℝ} (hμ : 0 < μs) (hf : StrongConvexOn univ μs f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {xStar : E} (hmin : F xStar = 0) (hγ : 2 ≤ γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : (2 / (μs * γ)) * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun k ↦ 2 / (μs * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F (fun k ↦ 2 / (μs * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    (n : ℕ) :
    let η := fun k : ℕ ↦ 2 / (μs * ((k : ℝ) + γ))
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) ≤
      max (γ * ‖x₀ - xStar‖ ^ 2) (4 * C / μs ^ 2) / ((n : ℝ) + γ) := by
  let η : ℕ → ℝ := fun k ↦ 2 / (μs * ((k : ℝ) + γ))
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  have hcvx : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity
  have hη (k : ℕ) : 0 ≤ η k := by
    dsimp only [η]
    have : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have hη_le (k : ℕ) : η k ≤ 2 / (μs * γ) := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) hμ.le)
  have hrec (k : ℕ) : u (k + 1) ≤ (1 - 2 / ((k : ℝ) + γ)) * u k +
      (4 * C / μs ^ 2) / ((k : ℝ) + γ) ^ 2 := by
    have hone := convex_one_step_expected_le hcvx hF hL hη hξm hξ2 hmean hmin hA hB hvar
      hμ.le (fun u ↦ strongConvexOn_grad_sub_le hf hF u xStar) k
    have hs : η k * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1 := calc
      η k * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤
          (2 / (μs * γ)) * ((L : ℝ) + A / 2 + (L : ℝ) * B) := by gcongr; exact hη_le k
      _ ≤ 1 := hstep
    have hgap0 : 0 ≤ ∫ ω, f (x k ω) - f xStar ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (convex_min_le_of_grad_zero hcvx hF hmin (x k ω))
    have hcoeff0 : 0 ≤ 2 * η k * (1 - η k * ((L : ℝ) + A / 2 + (L : ℝ) * B)) :=
      mul_nonneg (mul_nonneg zero_le_two (hη k)) (sub_nonneg.mpr hs)
    have hημ : μs * η k = 2 / ((k : ℝ) + γ) := by
      dsimp only [η]
      have hμne : μs ≠ 0 := hμ.ne'
      have hkpos : (k : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp
    have hnoise_eq : η k ^ 2 * C = (4 * C / μs ^ 2) / ((k : ℝ) + γ) ^ 2 := by
      dsimp only [η]
      have hμne : μs ≠ 0 := hμ.ne'
      have hkpos : (k : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp
      ring
    have hmain : u (k + 1) ≤ (1 - μs * η k) * u k + η k ^ 2 * C := by
      nlinarith [mul_nonneg hcoeff0 hgap0]
    rwa [hημ, hnoise_eq] at hmain
  have hrate := inv_linear_rate_of_le_sub_div hγ (by positivity) hrec n
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u, x]; simp [robbinsMonro_zero, integral_const, probReal_univ]
  simpa only [hu0] using hrate

/-- **`O(1 / T)` expected last-iterate objective gap for smooth strongly convex SGD.**
Combining `sgd_strongly_convex_diminishing_mean_square_le` with the `L`-smoothness quadratic
upper bound `f x - f xStar ≤ (L / 2) ‖x - xStar‖²` gives an `O(1 / T)` expected objective
gap at the last iterate. This differs from [bottou2018], Theorem 4.7, by deriving the
objective bound directly from ABC mean-square contraction in real Hilbert spaces. -/
@[main_result, cite bottou2018 "Theorem 4.7, diminishing-step strongly convex SGD"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "O(1/T) expected last-iterate objective gap")]
theorem sgd_strongly_convex_diminishing_objective_gap_le
    {μs γ A B C : ℝ} (hμ : 0 < μs) (hf : StrongConvexOn univ μs f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {xStar : E} (hmin : F xStar = 0) (hγ : 2 ≤ γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : (2 / (μs * γ)) * ((L : ℝ) + A / 2 + (L : ℝ) * B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F (fun k ↦ 2 / (μs * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω) - f xStar) +
        B * ‖F (robbinsMonro F (fun k ↦ 2 / (μs * ((k : ℝ) + γ))) ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C)
    (n : ℕ) :
    let η := fun k : ℕ ↦ 2 / (μs * ((k : ℝ) + γ))
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∫ ω, f (x n ω) - f xStar ∂μ) ≤
      ((L : ℝ) / 2) * (max (γ * ‖x₀ - xStar‖ ^ 2) (4 * C / μs ^ 2) / ((n : ℝ) + γ)) := by
  let η : ℕ → ℝ := fun k ↦ 2 / (μs * ((k : ℝ) + γ))
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hquad (ω : Ω) : f (x n ω) - f xStar ≤ (L : ℝ) / 2 * ‖x n ω - xStar‖ ^ 2 := by
    have hd := descentLemma convex_univ (mem_univ xStar) (mem_univ (x n ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    rw [hmin, inner_zero_left, add_zero] at hd
    linarith
  have hi_gap := (hfacts.integrable_obj n).sub (integrable_const (f xStar))
  have hi_dist := hfacts.integrable_dist_sq xStar n
  have hmono := integral_mono hi_gap (hi_dist.const_mul ((L : ℝ) / 2)) hquad
  rw [integral_const_mul] at hmono
  have hdist := sgd_strongly_convex_diminishing_mean_square_le hμ hf hF hL hmin hγ hA hB hC
    hstep hξm hξ2 hmean hvar n
  exact hmono.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg L.coe_nonneg zero_le_two))

end OptimizationDynamics.StochasticOptimization
