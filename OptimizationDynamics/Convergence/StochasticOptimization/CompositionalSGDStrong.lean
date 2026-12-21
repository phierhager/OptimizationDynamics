/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.CompositionalSGD

/-!
# Strongly convex stochastic compositional gradient descent (SCGD)

Coupled Lyapunov and two-timescale analysis for smooth strongly convex stochastic compositional
gradient descent (`scgd`) on **arbitrary real Hilbert spaces** `E₁` and `E₂`, continuing
`CompositionalSGD.lean`.

* `scgd_strongly_convex_const_step_mean_square_le`: with fixed small timescale ratio `r = α0 / β0`
  and `W n = E[‖x n - xStar‖²] + (4 Kb² r / μs) E[‖y n - g(x n)‖²]`,
  `W n` contracts geometrically to an explicit `O(β0 (Vf + Vg) + r² Vf)` neighborhood.
* `scgd_strongly_convex_diminishing_mean_square_le`: with Wang–Fang–Liu two-timescale step sizes
  `α n = cα / (n + k₀)` and `β n = cβ / (n + k₀)^{2/3}`, both `E[‖x n - xStar‖²]` and
  `E[‖y n - g(x n)‖²]` decay as `O((n + k₀)^{-2/3})`, matching [wang2017], Theorem 7, on
  arbitrary real Hilbert spaces without bounded-gradient assumptions.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

variable {E₁ E₂ Ω : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

omit [CompleteSpace E₂] in
/-- One-step mean-square primal recursion for strongly convex SCGD. -/
private lemma scgd_sc_d_one_step_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf μs : ℝ} {LΦ : NNReal}
    (_hCg : 0 ≤ Cg) (_hKb : 0 ≤ Kb) (hμs : 0 < μs)
    (_hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (hstr : ∀ x, μs * ‖x - xStar‖ ^ 2 ≤ ⟪G x (g x), x - xStar⟫_ℝ)
    (_hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α β : ℕ → ℝ} {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} (x₀ : E₁) (y₀ : E₂)
    (_hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (_hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (_hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (hfacts : SCGDFacts μ ℱ Φ g G α β ζ ξ x₀ y₀)
    (n : ℕ) (hαn : 0 < α n) :
    let p := scgd g G α β ζ ξ x₀ y₀
    (∫ ω, ‖(p (n + 1) ω).1 - xStar‖ ^ 2 ∂μ) ≤
      (1 - μs * α n + 2 * α n ^ 2 * (LΦ : ℝ) ^ 2) * (∫ ω, ‖(p n ω).1 - xStar‖ ^ 2 ∂μ) +
        (α n / μs + 2 * α n ^ 2) * Kb ^ 2 * (∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ) +
        α n ^ 2 * Vf := by
  let p := scgd g G α β ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun k ω ↦ (p k ω).1
  let y : ℕ → Ω → E₂ := fun k ω ↦ (p k ω).2
  let b : Ω → E₁ := fun ω ↦ G (x n ω) (y n ω) - G (x n ω) (g (x n ω))
  have hb_m : StronglyMeasurable[ℱ n] b :=
    (hG_cont.comp_stronglyMeasurable ((hfacts.adapted_x n).prodMk (hfacts.adapted_y n))).sub
      (hLΦ.continuous.comp_stronglyMeasurable (hfacts.adapted_x n))
  have hb2 : MemLp b 2 μ := (hfacts.memLp_G n).sub (hfacts.memLp_grad n)
  have hF_m : StronglyMeasurable[ℱ n] (fun ω ↦ G (x n ω) (g (x n ω))) :=
    hLΦ.continuous.comp_stronglyMeasurable (hfacts.adapted_x n)
  have hx_m : StronglyMeasurable[ℱ n] (fun ω ↦ x n ω - xStar) :=
    (hfacts.adapted_x n).sub stronglyMeasurable_const
  have hx2 : MemLp (fun ω ↦ x n ω - xStar) 2 μ := (hfacts.memLp_x n).sub (memLp_const xStar)
  have hpt (ω : Ω) : ‖x (n + 1) ω - xStar‖ ^ 2 ≤
      (1 - μs * α n + 2 * α n ^ 2 * (LΦ : ℝ) ^ 2) * ‖x n ω - xStar‖ ^ 2 +
        (α n / μs + 2 * α n ^ 2) * ‖b ω‖ ^ 2 -
        2 * α n * ⟪x n ω - xStar, ξ n ω⟫_ℝ +
        2 * α n ^ 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
        2 * α n ^ 2 * ⟪b ω, ξ n ω⟫_ℝ + α n ^ 2 * ‖ξ n ω‖ ^ 2 := by
    have hGeq : G (x n ω) (y n ω) = G (x n ω) (g (x n ω)) + b ω := by dsimp only [b]; abel
    have hdiff : x (n + 1) ω - xStar =
        (x n ω - xStar) - α n • ((G (x n ω) (g (x n ω)) + b ω) + ξ n ω) := by
      have hx1 : x (n + 1) ω = x n ω - α n • (G (x n ω) (y n ω) + ξ n ω) := rfl
      rw [hx1, hGeq]; abel
    have hnorm_sq : ‖(G (x n ω) (g (x n ω)) + b ω) + ξ n ω‖ ^ 2 =
        ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 + 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
          2 * ⟪b ω, ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := by
      rw [norm_add_sq_real (G (x n ω) (g (x n ω)) + b ω) (ξ n ω), inner_add_left]; ring
    have hFb_sq : ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 ≤
        2 * ‖G (x n ω) (g (x n ω))‖ ^ 2 + 2 * ‖b ω‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (G (x n ω) (g (x n ω))) (b ω)) 2
      nlinarith [sq_nonneg (‖G (x n ω) (g (x n ω))‖ - ‖b ω‖)]
    have hFn : ‖G (x n ω) (g (x n ω))‖ ^ 2 ≤ (LΦ : ℝ) ^ 2 * ‖x n ω - xStar‖ ^ 2 := by
      have hl := hLΦ.norm_sub_le (x n ω) xStar
      rw [hmin, sub_zero] at hl
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hl 2
    have hsc := hstr (x n ω)
    have hyoung : -2 * ⟪x n ω - xStar, b ω⟫_ℝ ≤
        μs * ‖x n ω - xStar‖ ^ 2 + ‖b ω‖ ^ 2 / μs := by
      have hcs : -⟪x n ω - xStar, b ω⟫_ℝ ≤ ‖x n ω - xStar‖ * ‖b ω‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hsq : 0 ≤ (Real.sqrt μs * ‖x n ω - xStar‖ - (Real.sqrt μs)⁻¹ * ‖b ω‖) ^ 2 :=
        sq_nonneg _
      have hs1 : Real.sqrt μs ^ 2 = μs := Real.sq_sqrt hμs.le
      have hs2 : (Real.sqrt μs)⁻¹ ^ 2 = μs⁻¹ := by rw [inv_pow, hs1]
      have hs3 : Real.sqrt μs * (Real.sqrt μs)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hμs).ne'
      have hexp : (Real.sqrt μs * ‖x n ω - xStar‖ - (Real.sqrt μs)⁻¹ * ‖b ω‖) ^ 2 =
          μs * ‖x n ω - xStar‖ ^ 2 - 2 * ‖x n ω - xStar‖ * ‖b ω‖ + μs⁻¹ * ‖b ω‖ ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, hs1, hs2]
        calc _ = μs * ‖x n ω - xStar‖ ^ 2 -
                2 * (Real.sqrt μs * (Real.sqrt μs)⁻¹) * (‖x n ω - xStar‖ * ‖b ω‖) +
                μs⁻¹ * ‖b ω‖ ^ 2 := by ring
          _ = _ := by rw [hs3]; ring
      rw [div_eq_inv_mul]; linarith only [hcs, hsq, hexp]
    have h1 := mul_le_mul_of_nonneg_left hsc (mul_nonneg zero_le_two hαn.le)
    have h2 : -2 * α n * ⟪x n ω - xStar, b ω⟫_ℝ ≤
        μs * α n * ‖x n ω - xStar‖ ^ 2 + (α n / μs) * ‖b ω‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hyoung hαn.le
      have hr : α n * (‖b ω‖ ^ 2 / μs) = (α n / μs) * ‖b ω‖ ^ 2 := by ring
      linarith only [hm, hr]
    have h3 := mul_le_mul_of_nonneg_left hFb_sq (sq_nonneg (α n))
    have h4 := mul_le_mul_of_nonneg_left hFn (mul_nonneg zero_le_two (sq_nonneg (α n)))
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_comm (G (x n ω) (g (x n ω))),
      norm_smul, Real.norm_of_nonneg hαn.le, mul_pow, hnorm_sq]
    linarith only [h1, h2, h3, h4]
  have hi_d1 : Integrable (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) μ :=
    ((hfacts.memLp_x (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
  have hi_d : Integrable
      (fun ω ↦ (1 - μs * α n + 2 * α n ^ 2 * (LΦ : ℝ) ^ 2) * ‖x n ω - xStar‖ ^ 2) μ :=
    hx2.norm.integrable_sq.const_mul _
  have hi_b : Integrable (fun ω ↦ (α n / μs + 2 * α n ^ 2) * ‖b ω‖ ^ 2) μ :=
    hb2.norm.integrable_sq.const_mul _
  have hi_xξ : Integrable (fun ω ↦ 2 * α n * ⟪x n ω - xStar, ξ n ω⟫_ℝ) μ :=
    (scgd_integrable_inner hx2 (hξ2 n)).const_mul _
  have hi_Fξ : Integrable (fun ω ↦ 2 * α n ^ 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ) μ :=
    (scgd_integrable_inner (hfacts.memLp_grad n) (hξ2 n)).const_mul _
  have hi_bξ : Integrable (fun ω ↦ 2 * α n ^ 2 * ⟪b ω, ξ n ω⟫_ℝ) μ :=
    (scgd_integrable_inner hb2 (hξ2 n)).const_mul _
  have hi_ξ : Integrable (fun ω ↦ α n ^ 2 * ‖ξ n ω‖ ^ 2) μ :=
    (hξ2 n).norm.integrable_sq.const_mul _
  have hm := integral_mono hi_d1
    (((((hi_d.fun_add hi_b).sub' hi_xξ).fun_add hi_Fξ).fun_add hi_bξ).fun_add hi_ξ) hpt
  rw [integral_add ((((hi_d.fun_add hi_b).sub' hi_xξ).fun_add hi_Fξ).fun_add hi_bξ) hi_ξ,
    integral_add (((hi_d.fun_add hi_b).sub' hi_xξ).fun_add hi_Fξ) hi_bξ,
    integral_add ((hi_d.fun_add hi_b).sub' hi_xξ) hi_Fξ,
    integral_sub (hi_d.fun_add hi_b) hi_xξ, integral_add hi_d hi_b,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    scgd_condExp_inner_zero n hx_m hx2 (hξ2 n) (hξ_mean n),
    scgd_condExp_inner_zero n hF_m (hfacts.memLp_grad n) (hξ2 n) (hξ_mean n),
    scgd_condExp_inner_zero n hb_m hb2 (hξ2 n) (hξ_mean n)] at hm
  have hb_int : ∫ ω, ‖b ω‖ ^ 2 ∂μ ≤ Kb ^ 2 * ∫ ω, ‖y n ω - g (x n ω)‖ ^ 2 ∂μ := by
    have hi_es := ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq.const_mul (Kb ^ 2)
    have := integral_mono hb2.norm.integrable_sq hi_es fun ω ↦ by
      dsimp only [b]; rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG_bias (x n ω) (y n ω)) 2
    rwa [integral_const_mul] at this
  have hξ_int : ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ Vf := scgd_integral_le_of_condExp_le (hξ_var n)
  have hm_b := mul_le_mul_of_nonneg_left hb_int (by positivity : 0 ≤ α n / μs + 2 * α n ^ 2)
  have hm_ξ := mul_le_mul_of_nonneg_left hξ_int (sq_nonneg (α n))
  dsimp only [p, x, y] at hm hm_b ⊢
  linarith only [hm, hm_b, hm_ξ]

/-- One-step tracking recursion bounding `‖G x y‖²` by `2 LΦ² ‖x - x*‖² + 2 Kb² e`. -/
private lemma scgd_sc_e_one_step_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg : ℝ} {LΦ : NNReal}
    (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α β : ℕ → ℝ} {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} (x₀ : E₁) (y₀ : E₂)
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (hfacts : SCGDFacts μ ℱ Φ g G α β ζ ξ x₀ y₀)
    (n : ℕ) (hβ0 : 0 < β n) (hβ1 : β n ≤ 1) :
    let p := scgd g G α β ζ ξ x₀ y₀
    (∫ ω, ‖(p (n + 1) ω).2 - g (p (n + 1) ω).1‖ ^ 2 ∂μ) ≤
      (1 - β n + 4 * Cg ^ 2 * Kb ^ 2 * α n ^ 2 / β n) *
          (∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ) +
        (4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * α n ^ 2 / β n) * (∫ ω, ‖(p n ω).1 - xStar‖ ^ 2 ∂μ) +
        (2 * Cg ^ 2 * α n ^ 2 / β n) * Vf + 2 * β n ^ 2 * Vg := by
  let p := scgd g G α β ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun k ω ↦ (p k ω).1
  let y : ℕ → Ω → E₂ := fun k ω ↦ (p k ω).2
  have htr := scgd_tracking_error_one_step_le (α := α) (β := β) (x₀ := x₀) (y₀ := y₀)
    hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias hζm hζ2 hζ_mean hζ_var hξm hξ2 hξ_mean hξ_var
    n hβ0 hβ1
  have hG_le : (∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) ≤
      2 * (LΦ : ℝ) ^ 2 * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) +
        2 * Kb ^ 2 * (∫ ω, ‖y n ω - g (x n ω)‖ ^ 2 ∂μ) := by
    have hi1 : Integrable (fun ω ↦ ‖G (x n ω) (y n ω)‖ ^ 2) μ :=
      (hfacts.memLp_G n).norm.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * (LΦ : ℝ) ^ 2 * ‖x n ω - xStar‖ ^ 2) μ :=
      ((hfacts.memLp_x n).sub (memLp_const xStar)).norm.integrable_sq.const_mul _
    have hi3 : Integrable (fun ω ↦ 2 * Kb ^ 2 * ‖y n ω - g (x n ω)‖ ^ 2) μ :=
      ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq.const_mul _
    have hm := integral_mono hi1 (hi2.fun_add hi3) fun ω ↦ by
      have htri : ‖G (x n ω) (y n ω)‖ ≤
          ‖G (x n ω) (g (x n ω))‖ + ‖G (x n ω) (y n ω) - G (x n ω) (g (x n ω))‖ := by
        have := norm_add_le (G (x n ω) (g (x n ω)))
          (G (x n ω) (y n ω) - G (x n ω) (g (x n ω))); simpa using this
      have hGn : ‖G (x n ω) (g (x n ω))‖ ≤ (LΦ : ℝ) * ‖x n ω - xStar‖ := by
        have hl := hLΦ.norm_sub_le (x n ω) xStar; rwa [hmin, sub_zero] at hl
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (htri.trans (add_le_add hGn (hG_bias (x n ω) (y n ω)))) 2
      nlinarith [sq_nonneg ((LΦ : ℝ) * ‖x n ω - xStar‖ - Kb * ‖y n ω - g (x n ω)‖),
        mul_pow (LΦ : ℝ) ‖x n ω - xStar‖ 2, mul_pow Kb ‖y n ω - g (x n ω)‖ 2]
    rw [integral_add hi2 hi3, integral_const_mul, integral_const_mul] at hm
    exact hm
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right hG_le Vf)
    (by positivity : 0 ≤ 2 * Cg ^ 2 * α n ^ 2 / β n)
  dsimp only [p, x, y] at htr hm ⊢
  have heq : (2 * Cg ^ 2 * α n ^ 2 / β n) *
      (2 * (LΦ : ℝ) ^ 2 * (∫ ω, ‖(scgd g G α β ζ ξ x₀ y₀ n ω).1 - xStar‖ ^ 2 ∂μ) +
        2 * Kb ^ 2 * (∫ ω, ‖(scgd g G α β ζ ξ x₀ y₀ n ω).2 -
          g (scgd g G α β ζ ξ x₀ y₀ n ω).1‖ ^ 2 ∂μ) + Vf) =
      (4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * α n ^ 2 / β n) *
          (∫ ω, ‖(scgd g G α β ζ ξ x₀ y₀ n ω).1 - xStar‖ ^ 2 ∂μ) +
        (4 * Cg ^ 2 * Kb ^ 2 * α n ^ 2 / β n) *
          (∫ ω, ‖(scgd g G α β ζ ξ x₀ y₀ n ω).2 - g (scgd g G α β ζ ξ x₀ y₀ n ω).1‖ ^ 2 ∂μ) +
        (2 * Cg ^ 2 * α n ^ 2 / β n) * Vf := by ring
  linarith only [htr, hm, heq]

/-- **Constant-step strongly convex SCGD mean-square convergence (arbitrary real Hilbert spaces).**
With fixed small ratio `r = α0 / β0`, the coupled Lyapunov potential
`W n = E[‖x n - xStar‖²] + (4 Kb² r / μs) E[‖y n - g(x n)‖²]` contracts geometrically to an
explicit `O(β0 (Vf + Vg) + r² Vf)` neighborhood. This differs from [wang2017], Theorem 7, by
proving the exact coupled Lyapunov contraction on arbitrary real Hilbert spaces without
bounded-gradient assumptions. -/
@[main_result, cite wang2017 "Theorem 7, strongly convex SCGD" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "geometric contraction plus O(β0 (Vf + Vg) + r² Vf) floor")]
theorem scgd_strongly_convex_const_step_mean_square_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg μs r β0 : ℝ} {LΦ : NNReal}
    (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb) (hμs : 0 < μs) (hr : 0 < r)
    (hβ0 : 0 < β0) (hβ1 : β0 ≤ 1)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (hstr : ∀ x, μs * ‖x - xStar‖ ^ 2 ≤ ⟪G x (g x), x - xStar⟫_ℝ)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    (hr_g : 16 * Cg ^ 2 * Kb ^ 2 * r ^ 2 ≤ 1 / 2)
    (hr_L : 16 * Cg ^ 2 * Kb ^ 2 * (LΦ : ℝ) ^ 2 * r ^ 2 ≤ μs ^ 2 / 4)
    (hr_μ : μs * r ≤ 1)
    (hβ_L : 2 * (LΦ : ℝ) ^ 2 * (r * β0) ≤ μs / 4)
    (hβ_μ : 2 * μs * r * β0 ≤ 1 / 2)
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (n : ℕ) :
    let p := scgd g G (fun _ ↦ r * β0) (fun _ ↦ β0) ζ ξ x₀ y₀
    let c := 4 * Kb ^ 2 * r / μs
    let W0 := ‖x₀ - xStar‖ ^ 2 + c * ‖y₀ - g x₀‖ ^ 2
    let Ffloor := (2 * r / μs * Vf + 16 * Kb ^ 2 / μs ^ 2 * Vg) * β0 +
      16 * Cg ^ 2 * Kb ^ 2 * r ^ 2 / μs ^ 2 * Vf
    (∫ ω, ‖(p n ω).1 - xStar‖ ^ 2 ∂μ) +
        c * (∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ) ≤
      (1 - μs * r / 2 * β0) ^ n * W0 + Ffloor := by
  let p := scgd g G (fun _ ↦ r * β0) (fun _ ↦ β0) ζ ξ x₀ y₀
  let c := 4 * Kb ^ 2 * r / μs
  let q := μs * r / 2 * β0
  let Rnoise := (r ^ 2 * Vf + 8 * Kb ^ 2 * r / μs * Vg) * β0 ^ 2 +
    8 * Cg ^ 2 * Kb ^ 2 * r ^ 3 / μs * Vf * β0
  let Ffloor := (2 * r / μs * Vf + 16 * Kb ^ 2 / μs ^ 2 * Vg) * β0 +
    16 * Cg ^ 2 * Kb ^ 2 * r ^ 2 / μs ^ 2 * Vf
  have hfacts := mkSCGDFacts hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias
    (fun _ ↦ r * β0) (fun _ ↦ β0) ζ ξ x₀ y₀ hζm hζ2 hξm hξ2
  have hc_nn : 0 ≤ c := by positivity
  have hq0 : 0 < q := by positivity
  have hq1 : 0 ≤ 1 - q := by dsimp only [q]; linarith only [hβ_μ, mul_pos hμs (mul_pos hr hβ0)]
  have hζnn : 0 ≤ Vg :=
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖ζ 0 ω‖).trans
      (scgd_integral_le_of_condExp_le (hζ_var 0))
  have hξnn : 0 ≤ Vf :=
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖ξ 0 ω‖).trans
      (scgd_integral_le_of_condExp_le (hξ_var 0))
  have hstep_all (k : ℕ) :
      (∫ ω, ‖(p (k + 1) ω).1 - xStar‖ ^ 2 ∂μ) +
          c * (∫ ω, ‖(p (k + 1) ω).2 - g (p (k + 1) ω).1‖ ^ 2 ∂μ) ≤
        (1 - q) * ((∫ ω, ‖(p k ω).1 - xStar‖ ^ 2 ∂μ) +
          c * (∫ ω, ‖(p k ω).2 - g (p k ω).1‖ ^ 2 ∂μ)) + Rnoise := by
    have hd := scgd_sc_d_one_step_le hCg hKb hμs hΦ hLΦ hmin hstr hg_lip hG_cont hG_bias
      x₀ y₀ hζm hζ2 hξm hξ2 hξ_mean hξ_var hfacts k (mul_pos hr hβ0)
    have he := scgd_sc_e_one_step_le hCg hKb hΦ hLΦ hmin hg_lip hG_cont hG_bias
      x₀ y₀ hζm hζ2 hζ_mean hζ_var hξm hξ2 hξ_mean hξ_var hfacts k hβ0 hβ1
    set dk := ∫ ω, ‖(p k ω).1 - xStar‖ ^ 2 ∂μ
    set ek := ∫ ω, ‖(p k ω).2 - g (p k ω).1‖ ^ 2 ∂μ
    have hdk_nn : 0 ≤ dk := integral_nonneg fun _ ↦ sq_nonneg _
    have hek_nn : 0 ≤ ek := integral_nonneg fun _ ↦ sq_nonneg _
    have he_c := mul_le_mul_of_nonneg_left he hc_nn
    have hd_coeff : 1 - μs * (r * β0) + 2 * (r * β0) ^ 2 * (LΦ : ℝ) ^ 2 +
        c * (4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * (r * β0) ^ 2 / β0) ≤ 1 - q := by
      have ht1 : 2 * (r * β0) ^ 2 * (LΦ : ℝ) ^ 2 ≤ μs * r / 4 * β0 := by
        have := mul_le_mul_of_nonneg_right hβ_L (mul_pos hr hβ0).le; linarith only [this]
      have ht2 : c * (4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * (r * β0) ^ 2 / β0) ≤ μs * r / 4 * β0 := by
        have heq : c * (4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * (r * β0) ^ 2 / β0) =
            (16 * Cg ^ 2 * Kb ^ 2 * (LΦ : ℝ) ^ 2 * r ^ 2) / μs * (r * β0) := by
          dsimp only [c]; field_simp; ring
        rw [heq]
        have hdiv : (16 * Cg ^ 2 * Kb ^ 2 * (LΦ : ℝ) ^ 2 * r ^ 2) / μs ≤ μs / 4 := by
          rw [div_le_div_iff₀ hμs (by norm_num : (0 : ℝ) < 4)]; linarith only [hr_L]
        exact (mul_le_mul_of_nonneg_right hdiv (mul_pos hr hβ0).le).trans_eq (by ring)
      dsimp only [q]; linarith only [ht1, ht2]
    have he_coeff : (r * β0 / μs + 2 * (r * β0) ^ 2) * Kb ^ 2 +
        c * (1 - β0 + 4 * Cg ^ 2 * Kb ^ 2 * (r * β0) ^ 2 / β0) ≤ (1 - q) * c := by
      have hfac : (r * β0 / μs + 2 * (r * β0) ^ 2) * Kb ^ 2 +
          c * (1 - β0 + 4 * Cg ^ 2 * Kb ^ 2 * (r * β0) ^ 2 / β0) - c =
          β0 * (r * Kb ^ 2 / μs) * (-3 + 2 * μs * r * β0 + 16 * Cg ^ 2 * Kb ^ 2 * r ^ 2) := by
        dsimp only [c]; field_simp; ring
      have hs1 : β0 * (r * Kb ^ 2 / μs) *
          (-3 + 2 * μs * r * β0 + 16 * Cg ^ 2 * Kb ^ 2 * r ^ 2) ≤ -2 * β0 * (r * Kb ^ 2 / μs) := by
        have hm := mul_le_mul_of_nonneg_left
          (by linarith only [hβ_μ, hr_g] :
            -3 + 2 * μs * r * β0 + 16 * Cg ^ 2 * Kb ^ 2 * r ^ 2 ≤ -2)
          (by positivity : 0 ≤ β0 * (r * Kb ^ 2 / μs))
        linarith only [hm]
      have hs2 : -2 * β0 * (r * Kb ^ 2 / μs) ≤ -q * c := by
        have heq : -q * c = -2 * (μs * r) * (β0 * (r * Kb ^ 2 / μs)) := by
          dsimp only [c, q]; field_simp; ring
        rw [heq]
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hr_μ] : 2 * (μs * r) ≤ 2)
          (by positivity : 0 ≤ β0 * (r * Kb ^ 2 / μs))
        linarith only [hm]
      linarith only [hfac, hs1, hs2]
    have hneq : (r * β0) ^ 2 * Vf +
        c * ((2 * Cg ^ 2 * (r * β0) ^ 2 / β0) * Vf + 2 * β0 ^ 2 * Vg) = Rnoise := by
      dsimp only [c, Rnoise]; field_simp; ring
    have h1 := mul_le_mul_of_nonneg_right hd_coeff hdk_nn
    have h2 := mul_le_mul_of_nonneg_right he_coeff hek_nn
    linarith only [hd, he_c, h1, h2, hneq]
  have hfloor : (1 - q) * Ffloor + Rnoise = Ffloor := by
    dsimp only [q, Ffloor, Rnoise]; field_simp; ring
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, scgd_zero, integral_const, probReal_univ, one_smul]
    have hfl_nn : 0 ≤ Ffloor := by dsimp only [Ffloor]; positivity
    linarith only [hfl_nn]
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_left ih hq1
    have hpw : (1 - q) * ((1 - q) ^ k * (‖x₀ - xStar‖ ^ 2 + c * ‖y₀ - g x₀‖ ^ 2)) =
        (1 - q) ^ (k + 1) * (‖x₀ - xStar‖ ^ 2 + c * ‖y₀ - g x₀‖ ^ 2) := by
      rw [← mul_assoc, ← pow_succ']
    linarith only [hstep_all k, hm, hfloor, hpw]

/-- Elementary concavity inequality `(1 - 2 / (3 t)) ≤ (t / (t + 1))^{2/3}` for `t ≥ 1`. -/
private lemma one_sub_two_thirds_le_ratio_rpow {t : ℝ} (ht : 1 ≤ t) :
    1 - 2 / (3 * t) ≤ (t / (t + 1)) ^ ((2 : ℝ) / 3) := by
  have ht0 : 0 < t := by linarith only [ht]
  have ht1 : 0 < t + 1 := by linarith only [ht]
  have hnn : 0 ≤ 1 - 2 / (3 * t) := by
    rw [sub_nonneg, div_le_one (by linarith only [ht0])]; linarith only [ht]
  have hcube : (1 - 2 / (3 * t)) ^ 3 ≤ (t / (t + 1)) ^ 2 := by
    have hdiff : (t / (t + 1)) ^ 2 - (1 - 2 / (3 * t)) ^ 3 =
        (45 * t ^ 3 - 10 * t ^ 2 - 20 * t + 8) / (27 * t ^ 3 * (t + 1) ^ 2) := by
      field_simp; ring
    have hnum : 0 ≤ 45 * t ^ 3 - 10 * t ^ 2 - 20 * t + 8 := by
      have h1 : 0 ≤ t ^ 2 * (t - 1) := mul_nonneg (sq_nonneg t) (by linarith only [ht])
      have h2 : 0 ≤ t * (t ^ 2 - 1) := mul_nonneg ht0.le (by nlinarith only [ht])
      have h3 : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
      linarith only [h1, h2, h3]
    have hden : 0 ≤ 27 * t ^ 3 * (t + 1) ^ 2 := by positivity
    linarith only [hdiff, div_nonneg hnum hden]
  have hpow := Real.rpow_le_rpow (pow_nonneg hnn 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (1 - 2 / (3 * t)) 3, ← Real.rpow_mul hnn,
    ← Real.rpow_natCast (t / (t + 1)) 2, ← Real.rpow_mul (div_nonneg ht0.le ht1.le)] at hpow
  simpa only [show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
    show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num] using hpow

/-- **`O(T^{-2/3})` diminishing-step strongly convex SCGD convergence (arbitrary real Hilbert
spaces).** With Wang–Fang–Liu two-timescale step sizes `α n = cα / (n + k₀)` and
`β n = cβ / (n + k₀)^{2/3}`, both `E[‖x n - xStar‖²]` and `E[‖y n - g(x n)‖²]` decay as
`O((n + k₀)^{-2/3})`. This differs from [wang2017], Theorem 7, by proving the explicit
simultaneous `O(T^{-2/3})` bound on arbitrary real Hilbert spaces without bounded-gradient
assumptions. -/
@[main_result, cite wang2017 "Theorem 7, O(T^{-2/3}) diminishing-step strongly convex SCGD"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "O((n + k₀)^{-2/3}) mean-square convergence")]
theorem scgd_strongly_convex_diminishing_mean_square_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg μs cα cβ : ℝ} {LΦ : NNReal} {k₀ : ℕ}
    (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb) (hμs : 0 < μs) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (hk₀ : 0 < k₀)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (hstr : ∀ x, μs * ‖x - xStar‖ ^ 2 ≤ ⟪G x (g x), x - xStar⟫_ℝ)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    (hα_big : 4 ≤ μs * cα)
    (hβ_big : 10 ≤ cβ)
    (hα_le1 : 2 * μs * cα ≤ (k₀ : ℝ))
    (hα_L : 2 * (LΦ : ℝ) ^ 2 * cα ≤ μs / 2 * (k₀ : ℝ))
    (hβ_le1 : cβ ≤ (k₀ : ℝ) ^ ((2 : ℝ) / 3))
    (hr_g : 8 * Cg ^ 2 * Kb ^ 2 * cα ^ 2 ≤ cβ ^ 2 * (k₀ : ℝ) ^ ((2 : ℝ) / 3))
    (hr_L : 12 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * cα ^ 2 * (4 * Kb ^ 2 * cα / μs + 1) ≤
      cβ ^ 2 * (k₀ : ℝ) ^ ((2 : ℝ) / 3))
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (n : ℕ) :
    let α := fun k : ℕ ↦ cα / ((k + k₀ : ℕ) : ℝ)
    let β := fun k : ℕ ↦ cβ / ((k + k₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    let p := scgd g G α β ζ ξ x₀ y₀
    let ρ := 4 * Kb ^ 2 * cα / μs + 1
    let M := max (max ((k₀ : ℝ) ^ ((2 : ℝ) / 3) * (‖x₀ - xStar‖ ^ 2 / ρ))
                      ((k₀ : ℝ) ^ ((2 : ℝ) / 3) * ‖y₀ - g x₀‖ ^ 2))
                 (max (cα ^ 2 * Vf) ((2 * Cg ^ 2 * cα ^ 2 / cβ) * Vf + 2 * cβ ^ 2 * Vg))
    (∫ ω, ‖(p n ω).1 - xStar‖ ^ 2 ∂μ) ≤ ρ * M / ((n + k₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ∧
    (∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ) ≤ M / ((n + k₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
  let α := fun k : ℕ ↦ cα / ((k + k₀ : ℕ) : ℝ)
  let β := fun k : ℕ ↦ cβ / ((k + k₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let p := scgd g G α β ζ ξ x₀ y₀
  let ρ := 4 * Kb ^ 2 * cα / μs + 1
  let M := max (max ((k₀ : ℝ) ^ ((2 : ℝ) / 3) * (‖x₀ - xStar‖ ^ 2 / ρ))
                    ((k₀ : ℝ) ^ ((2 : ℝ) / 3) * ‖y₀ - g x₀‖ ^ 2))
               (max (cα ^ 2 * Vf) ((2 * Cg ^ 2 * cα ^ 2 / cβ) * Vf + 2 * cβ ^ 2 * Vg))
  have hfacts := mkSCGDFacts hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias
    α β ζ ξ x₀ y₀ hζm hζ2 hξm hξ2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hVf_nn : 0 ≤ Vf :=
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖ξ 0 ω‖).trans
      (scgd_integral_le_of_condExp_le (hξ_var 0))
  have hVg_nn : 0 ≤ Vg :=
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖ζ 0 ω‖).trans
      (scgd_integral_le_of_condExp_le (hζ_var 0))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hM_Vf : cα ^ 2 * Vf ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_e : (2 * Cg ^ 2 * cα ^ 2 / cβ) * Vf + 2 * cβ ^ 2 * Vg ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  induction n with
  | zero =>
    have hk0_pos : 0 < (k₀ : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk₀) _
    simp only [zero_add, scgd_zero, integral_const, probReal_univ, one_smul]
    refine ⟨?_, ?_⟩
    · have h1 : (k₀ : ℝ) ^ ((2 : ℝ) / 3) * (‖x₀ - xStar‖ ^ 2 / ρ) ≤ M :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      rw [le_div_iff₀ hk0_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
      have : ρ * ((k₀ : ℝ) ^ ((2 : ℝ) / 3) * (‖x₀ - xStar‖ ^ 2 / ρ)) =
          ‖x₀ - xStar‖ ^ 2 * (k₀ : ℝ) ^ ((2 : ℝ) / 3) := by field_simp
      linarith only [h2, this]
    · have h1 : (k₀ : ℝ) ^ ((2 : ℝ) / 3) * ‖y₀ - g x₀‖ ^ 2 ≤ M :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      rw [le_div_iff₀ hk0_pos]; linarith only [h1]
  | succ k ih =>
    set t : ℝ := ((k + k₀ : ℕ) : ℝ)
    have ht1 : 1 ≤ t := by
      dsimp only [t]; exact_mod_cast Nat.succ_le_of_lt (Nat.add_pos_right k hk₀)
    have ht_pos : 0 < t := by linarith only [ht1]
    have htk0 : (k₀ : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast Nat.le_add_left k₀ k
    have ht23_pos : 0 < t ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ht_pos _
    have ht23_ge1 : 1 ≤ t ^ ((2 : ℝ) / 3) := Real.one_le_rpow ht1 (by norm_num)
    have htk0_23 : (k₀ : ℝ) ^ ((2 : ℝ) / 3) ≤ t ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg k₀) htk0 (by norm_num)
    have hsucc_eq : ((k + 1 + k₀ : ℕ) : ℝ) = t + 1 := by dsimp only [t]; push_cast; ring
    have hstep_dec : (1 - 2 / (3 * t)) * (1 / t ^ ((2 : ℝ) / 3)) ≤
        1 / (t + 1) ^ ((2 : ℝ) / 3) := by
      have hrat := one_sub_two_thirds_le_ratio_rpow ht1
      rw [Real.div_rpow ht_pos.le (by linarith only [ht_pos])] at hrat
      have hm := mul_le_mul_of_nonneg_right hrat (inv_nonneg.mpr ht23_pos.le)
      have hl : (1 - 2 / (3 * t)) * (1 / t ^ ((2 : ℝ) / 3)) =
          (1 - 2 / (3 * t)) * (t ^ ((2 : ℝ) / 3))⁻¹ := by rw [one_div]
      have hr : t ^ ((2 : ℝ) / 3) / (t + 1) ^ ((2 : ℝ) / 3) * (t ^ ((2 : ℝ) / 3))⁻¹ =
          1 / (t + 1) ^ ((2 : ℝ) / 3) := by field_simp
      linarith only [hm, hl, hr]
    have hαk : 0 < α k := div_pos hcα ht_pos
    have hβk : 0 < β k := div_pos hcβ ht23_pos
    have hβk1 : β k ≤ 1 := by
      dsimp only [β]; rw [div_le_one ht23_pos]; exact hβ_le1.trans htk0_23
    have hd_rec := scgd_sc_d_one_step_le hCg hKb hμs hΦ hLΦ hmin hstr hg_lip hG_cont hG_bias
      x₀ y₀ hζm hζ2 hξm hξ2 hξ_mean hξ_var hfacts k hαk
    have he_rec := scgd_sc_e_one_step_le hCg hKb hΦ hLΦ hmin hg_lip hG_cont hG_bias
      x₀ y₀ hζm hζ2 hζ_mean hζ_var hξm hξ2 hξ_mean hξ_var hfacts k hβk hβk1
    have hd_ih := ih.1
    have he_ih := ih.2
    have ht_pow : t ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) = t ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hα_sq_div_β : α k ^ 2 / β k = cα ^ 2 / cβ * (t ^ ((2 : ℝ) / 3) / t ^ 2) := by
      dsimp only [α, β]; change (cα / t) ^ 2 / (cβ / t ^ ((2 : ℝ) / 3)) = _
      rw [div_pow]; field_simp
    have ht_23_div_2 : t ^ ((2 : ℝ) / 3) / t ^ 2 = 1 / t ^ ((4 : ℝ) / 3) := by
      have ht2_eq : t ^ 2 = t ^ ((2 : ℝ) / 3) * t ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_add ht_pos, show ((2 : ℝ) / 3 + (4 : ℝ) / 3) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      rw [ht2_eq]; field_simp
    have h43_split : t ^ ((4 : ℝ) / 3) = t ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) := ht_pow.symm
    have h1 : (∫ ω, ‖(p (k + 1) ω).1 - xStar‖ ^ 2 ∂μ) ≤
        ρ * M / (t + 1) ^ ((2 : ℝ) / 3) := by
      have hL_bd : 2 * α k ^ 2 * (LΦ : ℝ) ^ 2 ≤ μs * α k / 2 := by
        have h1 : 2 * (LΦ : ℝ) ^ 2 * α k ≤ μs / 2 := by
          dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ ht_pos]; nlinarith only [hα_L, htk0, hμs]
        have := mul_le_mul_of_nonneg_right h1 hαk.le; linarith only [this]
      have hd_c : 1 - μs * α k + 2 * α k ^ 2 * (LΦ : ℝ) ^ 2 ≤ 1 - μs * α k / 2 := by
        linarith only [hL_bd]
      have h1q_nn : 0 ≤ 1 - μs * α k / 2 := by
        dsimp only [α]
        rw [sub_nonneg, show μs * (cα / t) / 2 = μs * cα / (2 * t) by ring,
          div_le_one (by linarith only [ht_pos])]
        linarith only [hα_le1, htk0]
      have hdk_nn : 0 ≤ ∫ ω, ‖(p k ω).1 - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hek_nn : 0 ≤ ∫ ω, ‖(p k ω).2 - g (p k ω).1‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h_b_bd : (α k / μs + 2 * α k ^ 2) * Kb ^ 2 ≤ 2 * Kb ^ 2 * α k / μs := by
        have h2a : 2 * α k ≤ 1 / μs := by
          dsimp only [α]; rw [mul_div_assoc', div_le_div_iff₀ ht_pos hμs]
          linarith only [hα_le1, htk0]
        have hm1 : 2 * α k ^ 2 ≤ α k / μs := by
          have := mul_le_mul_of_nonneg_right h2a hαk.le
          have hr : 1 / μs * α k = α k / μs := by ring
          linarith only [this, hr]
        have hm2 := mul_le_mul_of_nonneg_right (add_le_add_right hm1 (α k / μs)) (sq_nonneg Kb)
        have hr2 : (α k / μs + α k / μs) * Kb ^ 2 = 2 * Kb ^ 2 * α k / μs := by ring
        linarith only [hm2, hr2]
      have ht_ge_t23 : t ^ ((2 : ℝ) / 3) ≤ t := by
        conv_rhs => rw [← Real.rpow_one t]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have hVf_t : α k ^ 2 * Vf ≤ (M / t) / t ^ ((2 : ℝ) / 3) := by
        have : α k ^ 2 * Vf = cα ^ 2 * Vf / t ^ 2 := by dsimp only [α]; rw [div_pow]; ring
        rw [this, div_div]
        refine div_le_div₀ hM_nn hM_Vf (by positivity) ?_
        rw [pow_two]; exact mul_le_mul_of_nonneg_left ht_ge_t23 ht_pos.le
      have hcomb : (∫ ω, ‖(p (k + 1) ω).1 - xStar‖ ^ 2 ∂μ) ≤
          ((1 - μs * cα / (2 * t)) * ρ * M + (2 * Kb ^ 2 * cα / μs) * M / t + M / t) /
            t ^ ((2 : ℝ) / 3) := by
        have hmul1 := mul_le_mul_of_nonneg_left hd_ih h1q_nn
        have hmul2 := mul_le_mul_of_nonneg_left he_ih
          (by positivity : 0 ≤ 2 * Kb ^ 2 * α k / μs)
        have hd_m := mul_le_mul_of_nonneg_right hd_c hdk_nn
        have hb_m := mul_le_mul_of_nonneg_right h_b_bd hek_nn
        have hrew : (1 - μs * α k / 2) * (ρ * M / t ^ ((2 : ℝ) / 3)) +
            (2 * Kb ^ 2 * α k / μs) * (M / t ^ ((2 : ℝ) / 3)) + (M / t) / t ^ ((2 : ℝ) / 3) =
            ((1 - μs * cα / (2 * t)) * ρ * M + (2 * Kb ^ 2 * cα / μs) * M / t + M / t) /
              t ^ ((2 : ℝ) / 3) := by dsimp only [α]; field_simp; ring
        linarith only [hd_rec, hd_m, hb_m, hmul1, hmul2, hVf_t, hrew]
      refine hcomb.trans ?_
      have hcoeff : (1 - μs * cα / (2 * t)) * ρ * M + (2 * Kb ^ 2 * cα / μs) * M / t + M / t ≤
          (1 - 2 / (3 * t)) * (ρ * M) := by
        have hgap : (μs * cα / 2 - 2 / 3) * ρ ≥ 2 * Kb ^ 2 * cα / μs + 1 := by
          dsimp only [ρ]
          have h1 : 4 / 3 ≤ μs * cα / 2 - 2 / 3 := by linarith only [hα_big]
          have hKb_nn : 0 ≤ Kb ^ 2 * cα / μs :=
            div_nonneg (mul_nonneg (sq_nonneg Kb) hcα.le) hμs.le
          have hr1 : 4 * Kb ^ 2 * cα / μs = 4 * (Kb ^ 2 * cα / μs) := by ring
          have hr2 : 2 * Kb ^ 2 * cα / μs = 2 * (Kb ^ 2 * cα / μs) := by ring
          rw [hr1, hr2]; nlinarith only [h1, hKb_nn]
        have hm := mul_le_mul_of_nonneg_right hgap (div_nonneg hM_nn ht_pos.le)
        have heq1 : (μs * cα / 2 - 2 / 3) * ρ * (M / t) =
            (1 - 2 / (3 * t)) * (ρ * M) - (1 - μs * cα / (2 * t)) * ρ * M := by field_simp; ring
        have heq2 : (2 * Kb ^ 2 * cα / μs + 1) * (M / t) =
            (2 * Kb ^ 2 * cα / μs) * M / t + M / t := by ring
        linarith only [hm, heq1, heq2]
      calc _ ≤ (1 - 2 / (3 * t)) * (ρ * M) / t ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_right hcoeff ht23_pos.le
        _ = ρ * M * ((1 - 2 / (3 * t)) * (1 / t ^ ((2 : ℝ) / 3))) := by ring
        _ ≤ ρ * M * (1 / (t + 1) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hstep_dec (mul_nonneg hρ_pos.le hM_nn)
        _ = ρ * M / (t + 1) ^ ((2 : ℝ) / 3) := by ring
    have h2 : (∫ ω, ‖(p (k + 1) ω).2 - g (p (k + 1) ω).1‖ ^ 2 ∂μ) ≤
        M / (t + 1) ^ ((2 : ℝ) / 3) := by
      have hg_bd : 4 * Cg ^ 2 * Kb ^ 2 * α k ^ 2 / β k ≤ β k / 2 := by
        rw [div_le_div_iff₀ hβk two_pos]
        dsimp only [α, β]
        have h1 : 8 * Cg ^ 2 * Kb ^ 2 * (cα / t) ^ 2 ≤ cβ ^ 2 / t ^ ((4 : ℝ) / 3) := by
          rw [div_pow, mul_div_assoc',
            div_le_div_iff₀ (pow_pos ht_pos 2) (Real.rpow_pos_of_pos ht_pos _)]
          have ht_split : t ^ 2 = t ^ ((4 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add ht_pos, show ((4 : ℝ) / 3 + (2 : ℝ) / 3) = (2 : ℕ) by norm_num,
              Real.rpow_natCast]
          rw [ht_split]
          have hmul := mul_le_mul_of_nonneg_right
            (hr_g.trans (mul_le_mul_of_nonneg_left htk0_23 (sq_nonneg cβ)))
            (Real.rpow_pos_of_pos ht_pos ((4 : ℝ) / 3)).le
          linarith only [hmul]
        have : (cβ / t ^ ((2 : ℝ) / 3)) ^ 2 = cβ ^ 2 / t ^ ((4 : ℝ) / 3) := by
          rw [div_pow, ← Real.rpow_natCast (t ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul ht_pos.le]
          norm_num
        linarith only [h1, this]
      have hek_nn : 0 ≤ ∫ ω, ‖(p k ω).2 - g (p k ω).1‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have he_c : 1 - β k + 4 * Cg ^ 2 * Kb ^ 2 * α k ^ 2 / β k ≤ 1 - β k / 2 := by
        linarith only [hg_bd]
      have h1b_nn : 0 ≤ 1 - β k / 2 := by linarith only [hβk1]
      have h_d_term : 4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * α k ^ 2 / β k *
          (ρ * M / t ^ ((2 : ℝ) / 3)) ≤ (cβ / 3) * M / t ^ ((4 : ℝ) / 3) := by
        have hrew : 4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * α k ^ 2 / β k * (ρ * M / t ^ ((2 : ℝ) / 3)) =
            (4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * cα ^ 2 * ρ / (cβ * t ^ ((2 : ℝ) / 3))) *
              (M / t ^ ((4 : ℝ) / 3)) := by
          rw [show 4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * α k ^ 2 / β k =
            4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * (α k ^ 2 / β k) by ring,
            hα_sq_div_β, ht_23_div_2]
          field_simp
        rw [hrew]
        have hdiv : 4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * cα ^ 2 * ρ / (cβ * t ^ ((2 : ℝ) / 3)) ≤
            cβ / 3 := by
          rw [div_le_div_iff₀ (mul_pos hcβ ht23_pos) (by norm_num : (0 : ℝ) < 3)]
          dsimp only [ρ] at hr_L ⊢
          nlinarith only [hr_L, htk0_23, sq_nonneg cβ]
        exact (mul_le_mul_of_nonneg_right hdiv
          (div_nonneg hM_nn (Real.rpow_pos_of_pos ht_pos _).le)).trans_eq (by ring)
      have h_noise : (2 * Cg ^ 2 * α k ^ 2 / β k) * Vf + 2 * β k ^ 2 * Vg ≤
          M / t ^ ((4 : ℝ) / 3) := by
        have hrew1 : (2 * Cg ^ 2 * α k ^ 2 / β k) * Vf =
            (2 * Cg ^ 2 * cα ^ 2 / cβ * Vf) / t ^ ((4 : ℝ) / 3) := by
          rw [show 2 * Cg ^ 2 * α k ^ 2 / β k = 2 * Cg ^ 2 * (α k ^ 2 / β k) by ring,
            hα_sq_div_β, ht_23_div_2]; ring
        have hrew2 : 2 * β k ^ 2 * Vg = (2 * cβ ^ 2 * Vg) / t ^ ((4 : ℝ) / 3) := by
          dsimp only [β]
          rw [div_pow, show (t ^ ((2 : ℝ) / 3)) ^ 2 = t ^ ((4 : ℝ) / 3) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num]; ring
        rw [hrew1, hrew2, ← add_div]
        exact div_le_div_of_nonneg_right hM_e (Real.rpow_pos_of_pos ht_pos _).le
      have hcomb : (∫ ω, ‖(p (k + 1) ω).2 - g (p (k + 1) ω).1‖ ^ 2 ∂μ) ≤
          ((1 - cβ / (2 * t ^ ((2 : ℝ) / 3))) * M +
            (cβ / 3 + 1) * M / t ^ ((2 : ℝ) / 3)) / t ^ ((2 : ℝ) / 3) := by
        have hm1 := mul_le_mul_of_nonneg_left he_ih h1b_nn
        have hm2 := mul_le_mul_of_nonneg_left hd_ih
          (by positivity : 0 ≤ 4 * Cg ^ 2 * (LΦ : ℝ) ^ 2 * α k ^ 2 / β k)
        have he_m := mul_le_mul_of_nonneg_right he_c hek_nn
        have hrew : (1 - β k / 2) * (M / t ^ ((2 : ℝ) / 3)) +
            (cβ / 3) * M / t ^ ((4 : ℝ) / 3) + M / t ^ ((4 : ℝ) / 3) =
            ((1 - cβ / (2 * t ^ ((2 : ℝ) / 3))) * M +
              (cβ / 3 + 1) * M / t ^ ((2 : ℝ) / 3)) / t ^ ((2 : ℝ) / 3) := by
          dsimp only [β]; rw [h43_split]; field_simp; ring
        linarith only [he_rec, he_m, hm1, hm2, h_d_term, h_noise, hrew]
      refine hcomb.trans ?_
      have hcoeff : (1 - cβ / (2 * t ^ ((2 : ℝ) / 3))) * M +
            (cβ / 3 + 1) * M / t ^ ((2 : ℝ) / 3) ≤ (1 - 2 / (3 * t)) * M := by
        have hgap : 2 / (3 * t) ≤ (cβ / 6 - 1) / t ^ ((2 : ℝ) / 3) := by
          have ht_le : t ^ ((2 : ℝ) / 3) ≤ t := by
            conv_rhs => rw [← Real.rpow_one t]
            exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
          have h1 : 2 / (3 * t) ≤ 2 / (3 * t ^ ((2 : ℝ) / 3)) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith only [ht23_pos])
              (by linarith only [ht_le])
          have h2 : 2 / (3 * t ^ ((2 : ℝ) / 3)) = (2 / 3) / t ^ ((2 : ℝ) / 3) := by ring
          have h3 : (2 / 3 : ℝ) / t ^ ((2 : ℝ) / 3) ≤ (cβ / 6 - 1) / t ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_right (by linarith only [hβ_big]) ht23_pos.le
          linarith only [h1, h2, h3]
        have hm := mul_le_mul_of_nonneg_right hgap hM_nn
        have heq : (1 - 2 / (3 * t)) * M -
            ((1 - cβ / (2 * t ^ ((2 : ℝ) / 3))) * M +
              (cβ / 3 + 1) * M / t ^ ((2 : ℝ) / 3)) =
            ((cβ / 6 - 1) / t ^ ((2 : ℝ) / 3) - 2 / (3 * t)) * M := by field_simp; ring
        linarith only [hm, heq]
      calc _ ≤ (1 - 2 / (3 * t)) * M / t ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_right hcoeff ht23_pos.le
        _ = M * ((1 - 2 / (3 * t)) * (1 / t ^ ((2 : ℝ) / 3))) := by ring
        _ ≤ M * (1 / (t + 1) ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hstep_dec hM_nn
        _ = M / (t + 1) ^ ((2 : ℝ) / 3) := by ring
    rw [hsucc_eq]; exact ⟨h1, h2⟩

end OptimizationDynamics.StochasticOptimization
