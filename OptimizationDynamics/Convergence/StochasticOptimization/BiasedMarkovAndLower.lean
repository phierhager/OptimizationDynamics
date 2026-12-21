/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GeneralPoisson
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Convergence.StochasticOptimization.Basic

/-!
# State-dependent/Markovian biased SGD and sharp bias–variance lower bounds (`8.02`)

Extends `BiasedSGD.lean` on arbitrary complete real Hilbert spaces `E` and arbitrary measurable
state spaces `(S, 𝒮)` with three core components of Section 8.02:

1. **Unbounded state-dependent bias and noise growth**
   (`biased_sgd_state_dependent_const_step_le`, `biased_sgd_state_dependent_diminishing_floor_le`):
   Under `‖b_n(ω)‖ ≤ ζ₀ + ζ₁ ‖x_n(ω) - x*‖` (`ζ₁ < μ_s`) and unbounded quadratic conditional noise
   `μ[‖ξ_n‖² | ℱ_n] ≤ A ‖x_n - x*‖² + C`, proves constant-step geometric contraction to an explicit
   `(ζ₀, C)` floor and diminishing-step asymptotic convergence to the exact bias radius
   `(ζ₀ / (μ_s - ζ₁))²`.
2. **General-state unbounded Markovian bias via Hairer–Mattingly Poisson equations**
   (`biased_sgd_general_poisson_const_step_le`, `biased_sgd_markovian_drift_minorization_le`):
   Composes `ProbabilityTheory.Kernel.exists_unique_poisson_of_drift_minorization` from
   `GeneralPoisson.lean` on an arbitrary measurable state space `(S, 𝒮)` (no finiteness, topology,
   or uniform boundedness of `V`) with arbitrary Hilbert-space biased SGD ([srikant2019]).
3. **Sharp bias–variance lower bounds**
   (`biased_sgd_sharp_bias_variance_lower_bound`, `biased_sgd_nonconvex_bias_floor_lower_bound`):
   On any nontrivial real inner-product space `E`, proves the exact finite-time lower bound
   `E[‖x_T - x*‖²] ≥ (1 - (1 - η μ)^T)² (ζ / μ)² + (η σ² / (2 μ - η μ²)) (1 - (1 - η μ)^{2T})`
   matching the `(ζ / μ)²` bias floor and `η σ² / (2 μ)` variance floor with exact constant `1`
   ([karimi2016]).
-/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section StateDependentBiasedSGD

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

private lemma integral_inner_eq_zero_of_ce_zero {u v : Ω → E} {k : ℕ}
    (hum : StronglyMeasurable[ℱ k] u) (hu2 : MemLp u 2 μ) (hv2 : MemLp v 2 μ)
    (hvm : StronglyMeasurable[ℱ (k + 1)] v) (hv0 : μ[v | ℱ k] =ᵐ[μ] 0) :
    ∫ ω, ⟪u ω, v ω⟫_ℝ ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ :=
    (hu2.norm.integrable_mul hv2.norm).mono'
      (((hum.mono (ℱ.le k)).aestronglyMeasurable).inner
        ((hvm.mono (ℱ.le (k + 1))).aestronglyMeasurable))
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω))
  rw [← integral_condExp (ℱ.le k)]
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hint
    (hv2.integrable one_le_two)
  have hz : μ[fun ω ↦ ⟪u ω, v ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hv0] with ω h1 h2
    change μ[fun ω ↦ ⟪u ω, v ω⟫_ℝ | ℱ k] ω = _ at h1
    change μ[v | ℱ k] ω = 0 at h2
    rw [h1, h2, map_zero, Pi.zero_apply]
  rw [integral_congr_ae hz]; simp

/-- One-step expected mean-square inequality for biased SGD with unbounded state-dependent bias
`‖b k ω‖ ≤ ζ₀ + ζ₁ ‖x k ω - xStar‖` and unbounded conditional variance
`μ[‖ξ k‖² | ℱ k] ≤ A ‖x k - xStar‖² + C`. -/
private lemma biased_sgd_state_dep_one_step
    {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {b ξ : ℕ → Ω → E} {x₀ xStar : E}
    {μs ζ₀ ζ₁ A C ε : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hmin : F xStar = 0)
    (hcoerc : ∀ x : E, μs * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ)
    (hη_nn : ∀ k, 0 ≤ η k) (_hζ₀ : 0 ≤ ζ₀) (_hζ₁ : 0 ≤ ζ₁) (_hA : 0 ≤ A) (_hC : 0 ≤ C)
    (hε : 0 < ε)
    (hb_m : ∀ k, StronglyMeasurable[ℱ k] (b k))
    (hb_L2 : ∀ k, MemLp (b k) 2 μ)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hb_bd : ∀ k, ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ ζ₀ + ζ₁ * ‖robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω)
      (fun _ ↦ x₀) k ω - xStar‖)
    (hξ_bd : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A * ‖robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀) k ω - xStar‖ ^ 2 + C)
    (k : ℕ) :
    let x := robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀)
    ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - 2 * η k * (μs - ζ₁ - ε) + η k ^ 2 * (3 * (L : ℝ) ^ 2 + 6 * ζ₁ ^ 2 + A)) *
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ +
      (η k * (ζ₀ ^ 2 / (2 * ε)) + η k ^ 2 * (6 * ζ₀ ^ 2 + C)) := by
  let g : ℕ → Ω → E := fun j ω ↦ b j ω + ξ j ω
  let x := robbinsMonro F η g (fun _ ↦ x₀)
  have hg_m (j : ℕ) : StronglyMeasurable[ℱ (j + 1)] (g j) :=
    ((hb_m j).mono (ℱ.mono (Nat.le_succ j))).add (hξ_m j)
  have hg_L2 (j : ℕ) : MemLp (g j) 2 μ := (hb_L2 j).add (hξ_L2 j)
  have facts := mkSGDFacts hF hL η g x₀ hg_m hg_L2
  have hdist_L2 (j : ℕ) : MemLp (fun ω ↦ x j ω - xStar) 2 μ :=
    (facts.memLp_two j).sub (memLp_const xStar)
  have hinner_ξ_zero : ∫ ω, ⟪x k ω - xStar, ξ k ω⟫_ℝ ∂μ = 0 :=
    integral_inner_eq_zero_of_ce_zero ((facts.adapted k).sub stronglyMeasurable_const)
      (hdist_L2 k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
  have hinner_Fξ_zero : ∫ ω, ⟪F (x k ω), ξ k ω⟫_ℝ ∂μ = 0 :=
    integral_inner_eq_zero_of_ce_zero (hL.continuous.comp_stronglyMeasurable (facts.adapted k))
      (facts.memLp_grad k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
  have hinner_bξ_zero : ∫ ω, ⟪b k ω, ξ k ω⟫_ℝ ∂μ = 0 :=
    integral_inner_eq_zero_of_ce_zero (hb_m k) (hb_L2 k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
  have hpt : ∀ᵐ ω ∂μ, ‖x (k + 1) ω - xStar‖ ^ 2 ≤
      (1 - 2 * η k * (μs - ζ₁ - ε) + η k ^ 2 * (3 * (L : ℝ) ^ 2 + 6 * ζ₁ ^ 2)) *
        ‖x k ω - xStar‖ ^ 2 +
      (η k * (ζ₀ ^ 2 / (2 * ε)) + η k ^ 2 * (6 * ζ₀ ^ 2)) -
      2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
      2 * η k ^ 2 * (⟪F (x k ω), ξ k ω⟫_ℝ + ⟪b k ω, ξ k ω⟫_ℝ) +
      η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
    filter_upwards [hb_bd k] with ω hbb
    have hsucc : x (k + 1) ω - xStar =
        (x k ω - xStar) - η k • (F (x k ω) + b k ω + ξ k ω) := by
      change robbinsMonro F η g (fun _ ↦ x₀) (k + 1) ω - xStar = _
      rw [robbinsMonro_succ]; dsimp [g]; rw [add_assoc]; abel
    rw [hsucc, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hη_nn k),
      mul_pow]
    have hinner : ⟪x k ω - xStar, F (x k ω) + b k ω + ξ k ω⟫_ℝ =
        ⟪F (x k ω), x k ω - xStar⟫_ℝ + ⟪x k ω - xStar, b k ω⟫_ℝ +
          ⟪x k ω - xStar, ξ k ω⟫_ℝ := by
      rw [inner_add_right, inner_add_right, real_inner_comm (x k ω - xStar) (F (x k ω))]
    have hdir_sq : ‖F (x k ω) + b k ω + ξ k ω‖ ^ 2 =
        ‖F (x k ω) + b k ω‖ ^ 2 + 2 * (⟪F (x k ω), ξ k ω⟫_ℝ + ⟪b k ω, ξ k ω⟫_ℝ) +
          ‖ξ k ω‖ ^ 2 := by
      rw [norm_add_sq_real, inner_add_left]
    have hFb_sq : ‖F (x k ω) + b k ω‖ ^ 2 ≤
        3 * (L : ℝ) ^ 2 * ‖x k ω - xStar‖ ^ 2 + 6 * ζ₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
          6 * ζ₀ ^ 2 := by
      have hF_bd : ‖F (x k ω)‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ := by
        simpa [hmin] using hL.norm_sub_le (x k ω) xStar
      have h1 : ‖F (x k ω) + b k ω‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ + (ζ₀ + ζ₁ * ‖x k ω - xStar‖) :=
        (norm_add_le _ _).trans (add_le_add hF_bd hbb)
      have h2 : ((L : ℝ) * ‖x k ω - xStar‖ + (ζ₀ + ζ₁ * ‖x k ω - xStar‖)) ^ 2 ≤
          3 * ((L : ℝ) * ‖x k ω - xStar‖) ^ 2 + 3 * (ζ₁ * ‖x k ω - xStar‖) ^ 2 +
            3 * ζ₀ ^ 2 := by
        nlinarith [sq_nonneg ((L : ℝ) * ‖x k ω - xStar‖ - ζ₀),
          sq_nonneg ((L : ℝ) * ‖x k ω - xStar‖ - ζ₁ * ‖x k ω - xStar‖),
          sq_nonneg (ζ₀ - ζ₁ * ‖x k ω - xStar‖)]
      have h3 : ‖F (x k ω) + b k ω‖ ^ 2 ≤
          ((L : ℝ) * ‖x k ω - xStar‖ + (ζ₀ + ζ₁ * ‖x k ω - xStar‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (ζ₁ * ‖x k ω - xStar‖), sq_nonneg ζ₀]
    have hb_in : -⟪x k ω - xStar, b k ω⟫_ℝ ≤
        (ζ₁ + ε) * ‖x k ω - xStar‖ ^ 2 + ζ₀ ^ 2 / (4 * ε) := by
      have hcs : -⟪x k ω - xStar, b k ω⟫_ℝ ≤ ‖x k ω - xStar‖ * ‖b k ω‖ := by
        simpa [inner_neg_right, norm_neg] using real_inner_le_norm (x k ω - xStar) (-b k ω)
      have hmul := mul_le_mul_of_nonneg_left hbb (norm_nonneg (x k ω - xStar))
      have hyoung : ‖x k ω - xStar‖ * ζ₀ ≤ ε * ‖x k ω - xStar‖ ^ 2 + ζ₀ ^ 2 / (4 * ε) := by
        have hsq : 0 ≤ (Real.sqrt ε * ‖x k ω - xStar‖ - ζ₀ / (2 * Real.sqrt ε)) ^ 2 :=
          sq_nonneg _
        have hs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        have ha : (Real.sqrt ε * ‖x k ω - xStar‖) ^ 2 = ε * ‖x k ω - xStar‖ ^ 2 := by
          rw [mul_pow, hs]
        have hb : (ζ₀ / (2 * Real.sqrt ε)) ^ 2 = ζ₀ ^ 2 / (4 * ε) := by
          rw [div_pow, mul_pow, hs]; ring
        have hc : 2 * (Real.sqrt ε * ‖x k ω - xStar‖) * (ζ₀ / (2 * Real.sqrt ε)) =
            ‖x k ω - xStar‖ * ζ₀ := by field_simp [hne]
        linarith [hsq, ha, hb, hc, sub_sq (Real.sqrt ε * ‖x k ω - xStar‖) (ζ₀ / (2 * Real.sqrt ε))]
      linarith
    have hco := hcoerc (x k ω)
    have hnn_η : 0 ≤ η k := hη_nn k
    rw [hinner, hdir_sq]
    have hdiv : ζ₀ ^ 2 / (4 * ε) = (1 / 2) * (ζ₀ ^ 2 / (2 * ε)) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hFb_sq (sq_nonneg (η k)),
      mul_le_mul_of_nonneg_left hb_in (by positivity : 0 ≤ 2 * η k),
      mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 2 * η k)]
  have hξ_int_bd : ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ A * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + C := by
    rw [← integral_condExp (ℱ.le k)]
    have hprob_u : μ.real univ = 1 := probReal_univ
    have hstep1 := integral_mono_ae integrable_condExp
      (((hdist_L2 k).norm.integrable_sq.const_mul A).add (integrable_const C)) (hξ_bd k)
    have hstep2 : ∫ ω, (A * ‖x k ω - xStar‖ ^ 2 + C) ∂μ =
        A * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + C := by
      rw [integral_add ((hdist_L2 k).norm.integrable_sq.const_mul A) (integrable_const C),
        integral_const_mul, integral_const, smul_eq_mul, hprob_u, one_mul]
    exact hstep1.trans hstep2.le
  have hint_xξ : Integrable (fun ω ↦ ⟪x k ω - xStar, ξ k ω⟫_ℝ) μ :=
    (hdist_L2 k).norm.integrable_mul (hξ_L2 k).norm |>.mono'
      ((((facts.adapted k).mono (ℱ.le k)).sub stronglyMeasurable_const).aestronglyMeasurable.inner
        ((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (x k ω - xStar) (ξ k ω))
  have hint_Fξ : Integrable (fun ω ↦ ⟪F (x k ω), ξ k ω⟫_ℝ) μ :=
    (facts.memLp_grad k).norm.integrable_mul (hξ_L2 k).norm |>.mono'
      ((hL.continuous.comp_stronglyMeasurable ((facts.adapted k).mono (ℱ.le k)))
        |>.aestronglyMeasurable.inner ((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (F (x k ω)) (ξ k ω))
  have hint_bξ : Integrable (fun ω ↦ ⟪b k ω, ξ k ω⟫_ℝ) μ :=
    (hb_L2 k).norm.integrable_mul (hξ_L2 k).norm |>.mono'
      (((hb_m k).mono (ℱ.le k)).aestronglyMeasurable.inner
        ((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (b k ω) (ξ k ω))
  let c1 : ℝ := 1 - 2 * η k * (μs - ζ₁ - ε) + η k ^ 2 * (3 * (L : ℝ) ^ 2 + 6 * ζ₁ ^ 2)
  let c0 : ℝ := η k * (ζ₀ ^ 2 / (2 * ε)) + η k ^ 2 * (6 * ζ₀ ^ 2)
  have hi1 : Integrable (fun ω ↦ c1 * ‖x k ω - xStar‖ ^ 2) μ :=
    (hdist_L2 k).norm.integrable_sq.const_mul c1
  have hi2 : Integrable (fun _ : Ω ↦ c0) μ := integrable_const c0
  have hi3 : Integrable (fun ω ↦ 2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ) μ := hint_xξ.const_mul _
  have hi4 : Integrable (fun ω ↦ 2 * η k ^ 2 * (⟪F (x k ω), ξ k ω⟫_ℝ + ⟪b k ω, ξ k ω⟫_ℝ)) μ :=
    (hint_Fξ.add hint_bξ).const_mul _
  have hi5 : Integrable (fun ω ↦ η k ^ 2 * ‖ξ k ω‖ ^ 2) μ :=
    (hξ_L2 k).norm.integrable_sq.const_mul _
  have hiR : Integrable (fun ω ↦
      c1 * ‖x k ω - xStar‖ ^ 2 + c0 - 2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
        2 * η k ^ 2 * (⟪F (x k ω), ξ k ω⟫_ℝ + ⟪b k ω, ξ k ω⟫_ℝ) + η k ^ 2 * ‖ξ k ω‖ ^ 2) μ :=
    (((hi1.add hi2).sub hi3).add hi4).add hi5
  have hi := integral_mono_ae (hdist_L2 (k + 1)).norm.integrable_sq hiR hpt
  have hReq : ∫ ω, (c1 * ‖x k ω - xStar‖ ^ 2 + c0 - 2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
      2 * η k ^ 2 * (⟪F (x k ω), ξ k ω⟫_ℝ + ⟪b k ω, ξ k ω⟫_ℝ) + η k ^ 2 * ‖ξ k ω‖ ^ 2) ∂μ =
      c1 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + c0 + η k ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
    have hi12 : Integrable (fun ω ↦ c1 * ‖x k ω - xStar‖ ^ 2 + c0) μ := hi1.add hi2
    have hi123 : Integrable (fun ω ↦ c1 * ‖x k ω - xStar‖ ^ 2 + c0 -
        2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ) μ := hi12.sub hi3
    have hi1234 : Integrable (fun ω ↦ c1 * ‖x k ω - xStar‖ ^ 2 + c0 -
        2 * η k * ⟪x k ω - xStar, ξ k ω⟫_ℝ +
        2 * η k ^ 2 * (⟪F (x k ω), ξ k ω⟫_ℝ + ⟪b k ω, ξ k ω⟫_ℝ)) μ := hi123.add hi4
    rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_sub hi12 hi3,
      integral_add hi1 hi2, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_const_mul, integral_const_mul, integral_add hint_Fξ hint_bξ,
      integral_const_mul, hinner_ξ_zero, hinner_Fξ_zero, hinner_bξ_zero]
    ring
  rw [hReq] at hi
  have hmul_ξ := mul_le_mul_of_nonneg_left hξ_int_bd (sq_nonneg (η k))
  dsimp [c1, c0] at hi
  linarith

/-- **Biased SGD with unbounded state-dependent bias and noise — constant step
(`8.02`, `[karimi2016]`).**
On an arbitrary complete real Hilbert space `E`, under `μs`-strong coercivity, `L`-smoothness,
state-dependent unbounded bias `‖b_k‖ ≤ ζ₀ + ζ₁ ‖x_k - x*‖` (`ζ₁ < μs`), and unbounded
quadratic conditional noise `μ[‖ξ_k‖² | ℱ_k] ≤ A ‖x_k - x*‖² + C`, a constant stepsize `η > 0`
contracts geometrically to an explicit bias-plus-variance floor.

This differs from `[karimi2016]` Lemma 2 by allowing unbounded linear bias growth `ζ₁ ‖x_k - x*‖`
and unbounded quadratic conditional noise growth `A ‖x_k - x*‖²` on arbitrary complete real
Hilbert spaces. -/
@[main_result, cite karimi2016 "Biased stochastic gradient with state-dependent error"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem biased_sgd_state_dependent_const_step_le
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc : ℝ} {b ξ : ℕ → Ω → E} {x₀ xStar : E}
    {μs ζ₀ ζ₁ A C : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hmin : F xStar = 0)
    (hcoerc : ∀ x : E, μs * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ)
    (_hμs : 0 < μs) (hζ₀ : 0 ≤ ζ₀) (hζ₁ : 0 ≤ ζ₁) (hζ₁_lt : ζ₁ < μs)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hη_pos : 0 < ηc)
    (hη_bd : ηc * (3 * (L : ℝ) ^ 2 + 6 * ζ₁ ^ 2 + A) ≤ (μs - ζ₁) / 2)
    (hη_lt : ηc * (μs - ζ₁) ≤ 2)
    (hb_m : ∀ k, StronglyMeasurable[ℱ k] (b k))
    (hb_L2 : ∀ k, MemLp (b k) 2 μ)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hb_bd : ∀ k, ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ ζ₀ +
      ζ₁ * ‖robbinsMonro F (fun _ ↦ ηc) (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀) k ω - xStar‖)
    (hξ_bd : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A * ‖robbinsMonro F (fun _ ↦ ηc) (fun j ω ↦ b j ω + ξ j ω)
        (fun _ ↦ x₀) k ω - xStar‖ ^ 2 + C)
    (T : ℕ) :
    let x := robbinsMonro F (fun _ ↦ ηc) (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀)
    let gap := μs - ζ₁
    ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤
      (1 - ηc * gap / 2) ^ T * ‖x₀ - xStar‖ ^ 2 +
        (2 / gap) * (ζ₀ ^ 2 / gap + ηc * (6 * ζ₀ ^ 2 + C)) := by
  let x := robbinsMonro F (fun _ ↦ ηc) (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀)
  let gap := μs - ζ₁
  have hgap : 0 < gap := sub_pos.mpr hζ₁_lt
  let ε := gap / 2
  have hε : 0 < ε := by positivity
  let q := 1 - ηc * gap / 2
  let r := ηc * (ζ₀ ^ 2 / gap + ηc * (6 * ζ₀ ^ 2 + C))
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith [hη_lt]
  have hstep (k : ℕ) :
      ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤ q * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + r := by
    have h1 := biased_sgd_state_dep_one_step hF hL hmin hcoerc (fun _ ↦ hη_pos.le)
      hζ₀ hζ₁ hA hC hε hb_m hb_L2 hξ_m hξ_L2 hξ_zero hb_bd hξ_bd k
    have hcoeff : 1 - 2 * ηc * (μs - ζ₁ - ε) + ηc ^ 2 * (3 * (L : ℝ) ^ 2 + 6 * ζ₁ ^ 2 + A) ≤ q := by
      dsimp [q, ε, gap]
      nlinarith [hη_bd, hη_pos]
    have h2ε : 2 * ε = gap := by dsimp [ε]; ring
    have hnn : 0 ≤ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [h2ε] at h1
    exact h1.trans (by
      have := mul_le_mul_of_nonneg_right hcoeff hnn
      dsimp [r] at *; linarith)
  have htel : ∀ n : ℕ, ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤
      q ^ n * ‖x₀ - xStar‖ ^ 2 + r * ∑ j ∈ range n, q ^ j := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have hs := hstep n
      have hmul := mul_le_mul_of_nonneg_left ih hq_nn
      rw [pow_succ', sum_range_succ']
      simp only [pow_zero]
      have : q * (r * ∑ j ∈ range n, q ^ j) + r =
          r * (∑ j ∈ range n, q ^ (j + 1) + 1) := by
        calc q * (r * ∑ j ∈ range n, q ^ j) + r
            = r * (q * ∑ j ∈ range n, q ^ j + 1) := by ring
          _ = r * (∑ j ∈ range n, q ^ (j + 1) + 1) := by
              rw [mul_sum]; congr 2; exact sum_congr rfl fun j _ ↦ (pow_succ' q j).symm
      linarith
  have hgeom : ∑ j ∈ range T, q ^ j ≤ 1 / (ηc * gap / 2) := by
    have h1 := geom_sum_mul q T
    have hpos : 0 < 1 - q := by dsimp [q]; rw [sub_sub_cancel]; positivity
    have hqT : 0 ≤ q ^ T := pow_nonneg hq_nn T
    have hmul : (∑ j ∈ range T, q ^ j) * (1 - q) = 1 - q ^ T := by linarith
    rw [show ηc * gap / 2 = 1 - q by dsimp [q]; ring, le_div_iff₀ hpos]
    linarith
  have hfloor : r * ∑ j ∈ range T, q ^ j ≤
      (2 / gap) * (ζ₀ ^ 2 / gap + ηc * (6 * ζ₀ ^ 2 + C)) := by
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    calc r * ∑ j ∈ range T, q ^ j
        ≤ r * (1 / (ηc * gap / 2)) := mul_le_mul_of_nonneg_left hgeom hr_nn
      _ = (2 / gap) * (ζ₀ ^ 2 / gap + ηc * (6 * ζ₀ ^ 2 + C)) := by
          dsimp [r]; field_simp [hη_pos.ne', hgap.ne']
  exact (htel T).trans (by linarith)

/-- **Biased SGD with unbounded state-dependent bias — sharp diminishing-step asymptotic radius
(`8.02`, `[karimi2016]`).**
When `η_k > 0`, `η_k → 0`, `∑ η_k = ∞`, `‖b_k‖ ≤ ζ₀ + ζ₁ ‖x_k - x*‖` (`ζ₁ < μs`), and
`μ[‖ξ_k‖² | ℱ_k] ≤ A ‖x_k - x*‖² + C`, for every `δ > 0`, eventually
`E[‖x_T - x*‖²] ≤ (ζ₀ / (μs - ζ₁))² + δ` (exact sharp bias radius constant `1`!).

This differs from `[karimi2016]` Theorem 2 by achieving the sharp constant-`1` asymptotic radius
`(ζ₀ / (μs - ζ₁))²` under unbounded linear bias and quadratic conditional noise growth. -/
@[main_result, cite karimi2016 "Biased SGD asymptotic bias radius" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem biased_sgd_state_dependent_diminishing_floor_le
    {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {b ξ : ℕ → Ω → E} {x₀ xStar : E}
    {μs ζ₀ ζ₁ A C δ : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hmin : F xStar = 0)
    (hcoerc : ∀ x : E, μs * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ)
    (_hμs : 0 < μs) (hζ₀ : 0 ≤ ζ₀) (hζ₁ : 0 ≤ ζ₁) (hζ₁_lt : ζ₁ < μs)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη_pos : ∀ k, 0 < η k) (hη_zero : Tendsto η atTop (𝓝 0)) (hη_nsum : ¬ Summable η)
    (hb_m : ∀ k, StronglyMeasurable[ℱ k] (b k))
    (hb_L2 : ∀ k, MemLp (b k) 2 μ)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hb_bd : ∀ k, ∀ᵐ ω ∂μ, ‖b k ω‖ ≤ ζ₀ + ζ₁ * ‖robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω)
      (fun _ ↦ x₀) k ω - xStar‖)
    (hξ_bd : ∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ A * ‖robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀) k ω - xStar‖ ^ 2 + C) :
    let x := robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀)
    ∀ᶠ T in atTop, ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤ (ζ₀ / (μs - ζ₁)) ^ 2 + δ := by
  let x := robbinsMonro F η (fun j ω ↦ b j ω + ξ j ω) (fun _ ↦ x₀)
  let gap := μs - ζ₁
  have hgap : 0 < gap := sub_pos.mpr hζ₁_lt
  let Rstar := (ζ₀ / gap) ^ 2
  let B₀ := Rstar + δ / 2
  let ε := gap / 2
  have hε : 0 < ε := by positivity
  let M_quad := 3 * (L : ℝ) ^ 2 + 6 * ζ₁ ^ 2 + A
  let M_const := 6 * ζ₀ ^ 2 + C
  have hM_quad_nn : 0 ≤ M_quad := by dsimp [M_quad]; positivity
  have hM_const_nn : 0 ≤ M_const := by dsimp [M_const]; positivity
  have hev1 : ∀ᶠ k in atTop, η k * (M_quad * B₀ + M_const) ≤ gap * δ / 2 := by
    have ht : Tendsto (fun k ↦ η k * (M_quad * B₀ + M_const)) atTop (𝓝 0) := by
      simpa using hη_zero.mul_const _
    exact ht.eventually (Iic_mem_nhds (by positivity : 0 < gap * δ / 2))
  have hev2 : ∀ᶠ k in atTop, η k * M_quad ≤ gap / 2 := by
    have ht : Tendsto (fun k ↦ η k * M_quad) atTop (𝓝 0) := by simpa using hη_zero.mul_const _
    exact ht.eventually (Iic_mem_nhds (by positivity : 0 < gap / 2))
  have hev3 : ∀ᶠ k in atTop, η k * gap ≤ 1 := by
    have ht : Tendsto (fun k ↦ η k * gap) atTop (𝓝 0) := by simpa using hη_zero.mul_const _
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  let e : ℕ → ℝ := fun k ↦ max (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ - B₀) 0
  have hrec_e (k : ℕ) (hk : k₀ ≤ k) :
      e (k + 1) ≤ (1 - η k * gap / 2) * e k := by
    obtain ⟨h1, h2, h3⟩ := hk₀ k hk
    have hstep := biased_sgd_state_dep_one_step hF hL hmin hcoerc (fun j ↦ (hη_pos j).le)
      hζ₀ hζ₁ hA hC hε hb_m hb_L2 hξ_m hξ_L2 hξ_zero hb_bd hξ_bd k
    have h2ε : 2 * ε = gap := by dsimp [ε]; ring
    have hcoef_le : 1 - 2 * η k * (μs - ζ₁ - ε) + η k ^ 2 * M_quad ≤ 1 - η k * gap / 2 := by
      have : 2 * η k * (μs - ζ₁ - ε) = η k * gap := by dsimp [ε, gap]; ring
      nlinarith [hη_pos k, h2]
    have hq_nn : 0 ≤ 1 - η k * gap / 2 := by linarith [h3]
    have hR_eq : ζ₀ ^ 2 / gap = gap * Rstar := by dsimp [Rstar]; field_simp [hgap.ne']
    rw [h2ε, hR_eq] at hstep
    have hEk_nn : 0 ≤ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ - B₀ ≤
        (1 - η k * gap + η k ^ 2 * M_quad) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ - B₀) := by
      have hdrop : η k * (M_quad * B₀ + M_const) ≤ gap * δ / 2 := h1
      have hgap_eq : 2 * η k * (μs - ζ₁ - ε) = η k * gap := by dsimp [ε, gap]; ring
      have hB_eq : B₀ = Rstar + δ / 2 := rfl
      rw [hgap_eq] at hstep
      nlinarith [hη_pos k]
    have hcoef_sub : (1 - η k * gap + η k ^ 2 * M_quad) *
        (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ - B₀) ≤ (1 - η k * gap / 2) * e k := by
      have h_le_e : ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ - B₀ ≤ e k := le_max_left _ _
      have hc_nn : 0 ≤ 1 - η k * gap + η k ^ 2 * M_quad := by
        have : 0 ≤ η k ^ 2 * M_quad := by positivity
        linarith [h3]
      calc (1 - η k * gap + η k ^ 2 * M_quad) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ - B₀)
          ≤ (1 - η k * gap + η k ^ 2 * M_quad) * e k := mul_le_mul_of_nonneg_left h_le_e hc_nn
        _ ≤ (1 - η k * gap / 2) * e k := by
            have hcoef' : 1 - η k * gap + η k ^ 2 * M_quad ≤ 1 - η k * gap / 2 := by
              have := mul_le_mul_of_nonneg_left h2 (hη_pos k).le
              linarith
            exact mul_le_mul_of_nonneg_right hcoef' (le_max_right _ _)
    exact max_le (hsub.trans hcoef_sub) (mul_nonneg hq_nn (le_max_right _ _))
  have he_bd (m : ℕ) : e (k₀ + m) ≤
      (∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)) * e k₀ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hk := hk₀ (k₀ + m) (Nat.le_add_right _ _)
      have hq_nn : 0 ≤ 1 - η (k₀ + m) * gap / 2 := by linarith [hk.2.2]
      have hs := hrec_e (k₀ + m) (Nat.le_add_right _ _)
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, prod_range_succ]
      calc e ((k₀ + m) + 1)
          ≤ (1 - η (k₀ + m) * gap / 2) * e (k₀ + m) := hs
        _ ≤ (1 - η (k₀ + m) * gap / 2) *
            ((∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)) * e k₀) :=
            mul_le_mul_of_nonneg_left ih hq_nn
        _ = ((∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)) *
            (1 - η (k₀ + m) * gap / 2)) * e k₀ := by ring
  have hprod_zero : Tendsto (fun m ↦ ∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)) atTop (𝓝 0) := by
    have hnsum_t : ¬ Summable fun j ↦ η (k₀ + j) * gap / 2 := by
      intro hs
      have h1 : (fun j ↦ (2 / gap) * (η (k₀ + j) * gap / 2)) = fun j ↦ η (k₀ + j) :=
        funext fun j ↦ by field_simp [hgap.ne']
      have h2 := hs.mul_left (2 / gap)
      rw [h1] at h2
      exact hη_nsum ((summable_nat_add_iff k₀).mp
        (by simpa [add_comm] using h2))
    have hdiv_sum : Tendsto (fun m ↦ ∑ j ∈ range m, η (k₀ + j) * gap / 2) atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦
        div_nonneg (mul_nonneg (hη_pos _).le hgap.le) (by norm_num)) |>.mp hnsum_t
    have hexp_zero : Tendsto (fun m ↦ Real.exp (-(∑ j ∈ range m, η (k₀ + j) * gap / 2)))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv_sum)
    refine squeeze_zero (fun m ↦ prod_nonneg fun j _ ↦ ?_) (fun m ↦ ?_) hexp_zero
    · linarith [(hk₀ (k₀ + j) (Nat.le_add_right _ _)).2.2]
    · have hprod_exp : ∀ n : ℕ, ∏ j ∈ range n, (1 - η (k₀ + j) * gap / 2) ≤
          ∏ j ∈ range n, Real.exp (-(η (k₀ + j) * gap / 2)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [prod_range_succ, prod_range_succ]
          exact mul_le_mul ih
            (by linarith [Real.add_one_le_exp (-(η (k₀ + n) * gap / 2))])
            (by linarith [(hk₀ (k₀ + n) (Nat.le_add_right _ _)).2.2])
            (prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
      calc ∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)
          ≤ ∏ j ∈ range m, Real.exp (-(η (k₀ + j) * gap / 2)) := hprod_exp m
        _ = Real.exp (∑ j ∈ range m, -(η (k₀ + j) * gap / 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(∑ j ∈ range m, η (k₀ + j) * gap / 2)) := by rw [sum_neg_distrib]
  have hRHS_tend : Tendsto (fun m ↦ (∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)) * e k₀)
      atTop (𝓝 0) := by simpa using hprod_zero.mul_const (e k₀)
  have hev_m : ∀ᶠ m in atTop,
      (∏ j ∈ range m, (1 - η (k₀ + j) * gap / 2)) * e k₀ ≤ δ / 2 :=
    hRHS_tend.eventually (Iic_mem_nhds (by positivity : 0 < δ / 2))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_m
  refine eventually_atTop.mpr ⟨k₀ + m₀, fun T hT ↦ ?_⟩
  have h1 := (le_max_left _ _).trans (he_bd (T - k₀))
  have h2 := hm₀ (T - k₀) (by omega)
  rw [show k₀ + (T - k₀) = T by omega] at h1
  dsimp [B₀] at h1
  linarith

end StateDependentBiasedSGD

section GeneralMarkovianBiasedSGD

variable {E S Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace S] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- **General-state unbounded Markovian Poisson equation for biased SGD
(`8.02`, `[srikant2019]`).**
On ANY measurable state space `(S, 𝒮)` (no finiteness, topology, or compactness assumed) with a
Markov kernel `K` satisfying a Lyapunov drift condition `K V ≤ γ V + B` (`γ < 1`, unbounded
`V : S → ℝ≥0`) and small-set minorization `α ν ≤ K x` on `{V ≤ R}`,
`ProbabilityTheory.Kernel.exists_unique_poisson_of_drift_minorization` yields a unique
invariant probability measure `π` with `∫⁻ V dπ ≤ B / (1 - γ)` and a unique centered Poisson
solution `ψ : S → ℝ` solving `ψ s - ∫ y, ψ y ∂K s = φ s - ∫ y, φ y ∂π` with unbounded
`V`-growth `|ψ s| ≤ C_P * c * (1 + V s)` for any measurable `V`-bounded bias schedule `φ`
(feeding directly into the shifted-Lyapunov contraction
`biased_sgd_general_poisson_const_step_le`).

This differs from `[srikant2019]` Theorem 7 by handling arbitrary measurable state spaces with
unbounded Lyapunov drift `V` via `exists_unique_poisson_of_drift_minorization` rather than a
finite-state or uniformly ergodic Markov chain. -/
@[main_result, cite srikant2019 "Finite-time error bounds for linear stochastic approximation"
    (relation := adapted),
  convergence (problem := markovChain) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem biased_sgd_markovian_drift_minorization_le [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ s : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K s ≤ γ * (V s : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (B : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ s : S, V s ≤ R → (α : ℝ≥0∞) • ν ≤ K s)
    {φ : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hφm : Measurable φ)
    (hφ_bd : ∀ s : S, |φ s| ≤ c * (1 + (V s : ℝ))) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ s, (V s : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) ∧
      ∃ C_P : ℝ, 0 < C_P ∧
        let ψ := Kernel.generalPoissonBias K π φ
        Measurable ψ ∧
        (∀ s : S, |ψ s| ≤ C_P * c * (1 + (V s : ℝ))) ∧
        (∫ s, ψ s ∂π = 0) ∧
        (∀ s : S, ψ s - ∫ y, ψ y ∂K s = φ s - ∫ y, φ y ∂π) := by
  obtain ⟨π, hprob, hinv, hπV, _, C_P, hC_P, hP⟩ :=
    Kernel.exists_unique_poisson_of_drift_minorization K hV hγ hD hα0 hα1 hR hminor
  obtain ⟨hm, hbd, hzero, heq, _⟩ := hP φ c hc hφm hφ_bd
  exact ⟨π, hprob, hinv, hπV, C_P, hC_P, hm, hbd, hzero, heq⟩

/-- **Finite-time mean-square contraction for general-state unbounded Markovian biased SGD
(`8.02`, `[srikant2019]`).**
Given the centered `V`-weighted Poisson decomposition `g_k - F(x_k) = b_k - m_k + r_k` (where
`b_k = ψ(S_k) - ψ(S_{k+1})` is a telescoping coboundary, `m_k` is a martingale difference, and
`r_k` is the stationary bias residual `‖r_k‖ ≤ ζ`), and `E[(1 + V(S_k))²] ≤ M_V²` uniformly in
`k`, constant-step biased SGD on an arbitrary complete real Hilbert space `E` satisfies the
exact shifted-Lyapunov geometric contraction to an `O(ζ² / μs² + η * M_V²)` floor!

This differs from `[srikant2019]` Theorem 7 by formulating the shifted-potential contraction on
arbitrary complete real Hilbert spaces `E` with explicit unbounded Lyapunov-moment control `M_V`. -/
@[main_result, cite srikant2019 "Theorem 7 (Markovian SA finite-time mean-square bound)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)]
theorem biased_sgd_general_poisson_const_step_le
    {f : E → ℝ} {F : E → E} {L : NNReal} {ηc μs ζ C_ψ M_V C_m : ℝ}
    {xStar : E} {x : ℕ → Ω → E} {ψ : ℕ → Ω → E} {m r : ℕ → Ω → E}
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hL : LipschitzWith L F)
    (hmin : F xStar = 0)
    (hcoerc : ∀ z : E, μs * ‖z - xStar‖ ^ 2 ≤ ⟪F z, z - xStar⟫_ℝ)
    (hμs : 0 < μs) (hζ : 0 ≤ ζ) (hC_ψ : 0 ≤ C_ψ) (hM_V : 0 ≤ M_V) (hC_m : 0 ≤ C_m)
    (hη_pos : 0 < ηc) (hη_mu : ηc * μs ≤ 4)
    (hη_L : 8 * (L : ℝ) ^ 2 * ηc ≤ μs / 4)
    (hx_rec : ∀ k ω, x (k + 1) ω = x k ω -
      ηc • (F (x k ω) + (ψ k ω - ψ (k + 1) ω) + m k ω + r k ω))
    (hx_adapt : StronglyAdapted ℱ x)
    (hx_L2 : ∀ k, MemLp (x k) 2 μ)
    (hψ_m : StronglyAdapted ℱ ψ)
    (hψ_L2 : ∀ k, MemLp (ψ k) 2 μ)
    (hψ_bd : ∀ k, ∫ ω, ‖ψ k ω‖ ^ 2 ∂μ ≤ C_ψ ^ 2 * M_V ^ 2)
    (hm_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (m k))
    (hm_L2 : ∀ k, MemLp (m k) 2 μ)
    (hm_zero : ∀ k, μ[m k | ℱ k] =ᵐ[μ] 0)
    (hm_bd : ∀ k, ∫ ω, ‖m k ω‖ ^ 2 ∂μ ≤ C_m ^ 2 * M_V ^ 2)
    (hr_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (r k))
    (hr_L2 : ∀ k, MemLp (r k) 2 μ)
    (hr_bd : ∀ k, ∀ᵐ ω ∂μ, ‖r k ω‖ ≤ ζ)
    (T : ℕ) :
    let u : ℕ → Ω → E := fun k ω ↦ (x k ω - xStar) - ηc • ψ k ω
    let K_ψ : ℝ := 1 + 2 * ηc * μs + 8 * (L : ℝ) ^ 2 * ηc ^ 2
    ∫ ω, ‖u T ω‖ ^ 2 ∂μ ≤
      (1 - ηc * μs / 4) ^ T * ∫ ω, ‖u 0 ω‖ ^ 2 ∂μ +
        (4 / μs) * (2 * ζ ^ 2 / μs +
          ηc * (3 * ζ ^ 2 + 3 * (C_m * M_V) ^ 2 + K_ψ * (C_ψ * M_V) ^ 2)) := by
  let _ := hr_m; let _ := hr_L2
  let u : ℕ → Ω → E := fun k ω ↦ (x k ω - xStar) - ηc • ψ k ω
  let K_ψ : ℝ := 1 + 2 * ηc * μs + 8 * (L : ℝ) ^ 2 * ηc ^ 2
  let q : ℝ := 1 - ηc * μs / 4
  let fl : ℝ := ηc * (2 * ζ ^ 2 / μs +
    ηc * (3 * ζ ^ 2 + 3 * (C_m * M_V) ^ 2 + K_ψ * (C_ψ * M_V) ^ 2))
  have _ := hF; have _ := hC_ψ; have _ := hM_V; have _ := hC_m; have _ := hζ
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith [hη_mu]
  have hu_rec (k : ℕ) (ω : Ω) :
      u (k + 1) ω = u k ω - ηc • (F (x k ω) + m k ω + r k ω) := by
    dsimp [u]
    rw [hx_rec k ω]
    simp only [smul_add, smul_sub]
    abel
  have hu_m : StronglyAdapted ℱ u := fun k ↦
    ((hx_adapt k).sub stronglyMeasurable_const).sub ((hψ_m k).const_smul ηc)
  have hu_L2 (k : ℕ) : MemLp (u k) 2 μ :=
    ((hx_L2 k).sub (memLp_const xStar)).sub ((hψ_L2 k).const_smul ηc)
  have hF_L2 (k : ℕ) : MemLp (fun ω ↦ F (x k ω)) 2 μ := by
    have hsm : AEStronglyMeasurable (fun ω ↦ F (x k ω)) μ :=
      hL.continuous.comp_aestronglyMeasurable ((hx_adapt k).mono (ℱ.le k)).aestronglyMeasurable
    refine (((hx_L2 k).sub (memLp_const xStar)).norm.const_mul (L : ℝ)).of_le hsm
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg _))]
    simpa [hmin] using hL.norm_sub_le (x k ω) xStar
  have hstep (k : ℕ) :
      ∫ ω, ‖u (k + 1) ω‖ ^ 2 ∂μ ≤ q * ∫ ω, ‖u k ω‖ ^ 2 ∂μ + fl := by
    have hin_int : Integrable (fun ω ↦ ⟪u k ω, m k ω⟫_ℝ) μ :=
      (hu_L2 k).norm.integrable_mul (hm_L2 k).norm |>.mono'
        (((hu_m k).mono (ℱ.le k)).aestronglyMeasurable.inner
          ((hm_m k).mono (ℱ.le _)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u k ω) (m k ω))
    have hin_zero : ∫ ω, ⟪u k ω, m k ω⟫_ℝ ∂μ = 0 :=
      integral_inner_eq_zero_of_ce_zero (hu_m k) (hu_L2 k) (hm_L2 k) (hm_m k) (hm_zero k)
    have hpt : ∀ᵐ ω ∂μ, ‖u (k + 1) ω‖ ^ 2 ≤
        q * ‖u k ω‖ ^ 2 - 2 * ηc * ⟪u k ω, m k ω⟫_ℝ +
          ηc * (2 * ζ ^ 2 / μs) +
          ηc ^ 2 * (3 * ζ ^ 2 + 3 * ‖m k ω‖ ^ 2 + K_ψ * ‖ψ k ω‖ ^ 2) := by
      filter_upwards [hr_bd k] with ω hrr
      rw [hu_rec k ω, norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg hη_pos.le, mul_pow]
      have hsplit_in : ⟪u k ω, F (x k ω) + m k ω + r k ω⟫_ℝ =
          ⟪u k ω, F (x k ω)⟫_ℝ + ⟪u k ω, m k ω⟫_ℝ + ⟪u k ω, r k ω⟫_ℝ := by
        rw [inner_add_right, inner_add_right]
      have hdir_sq : ‖F (x k ω) + m k ω + r k ω‖ ^ 2 ≤
          3 * ‖F (x k ω)‖ ^ 2 + 3 * ‖m k ω‖ ^ 2 + 3 * ‖r k ω‖ ^ 2 := by
        have h1 := norm_add_le (F (x k ω) + m k ω) (r k ω)
        have h2 := norm_add_le (F (x k ω)) (m k ω)
        have hs1 : ‖F (x k ω) + m k ω + r k ω‖ ^ 2 ≤
            (‖F (x k ω)‖ + ‖m k ω‖ + ‖r k ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h1.trans (by linarith)) 2
        nlinarith [sq_nonneg (‖F (x k ω)‖ - ‖m k ω‖),
          sq_nonneg (‖F (x k ω)‖ - ‖r k ω‖),
          sq_nonneg (‖m k ω‖ - ‖r k ω‖)]
      have hF_sq : ‖F (x k ω)‖ ^ 2 ≤
          2 * (L : ℝ) ^ 2 * ‖u k ω‖ ^ 2 + 2 * (L : ℝ) ^ 2 * ηc ^ 2 * ‖ψ k ω‖ ^ 2 := by
        have h1 : ‖F (x k ω)‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ := by
          simpa [hmin] using hL.norm_sub_le (x k ω) xStar
        have h2 : ‖x k ω - xStar‖ ≤ ‖u k ω‖ + ηc * ‖ψ k ω‖ := by
          have : x k ω - xStar = u k ω + ηc • ψ k ω := by dsimp [u]; abel
          rw [this]
          exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hη_pos.le])
        have h3 : ‖F (x k ω)‖ ^ 2 ≤ ((L : ℝ) * (‖u k ω‖ + ηc * ‖ψ k ω‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)) 2
        nlinarith [sq_nonneg (‖u k ω‖ - ηc * ‖ψ k ω‖), sq_nonneg (L : ℝ)]
      have hnorm_cmp : ‖u k ω‖ ^ 2 ≤ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * ηc ^ 2 * ‖ψ k ω‖ ^ 2 := by
        have h1 : ‖u k ω‖ ≤ ‖x k ω - xStar‖ + ηc * ‖ψ k ω‖ := by
          dsimp [u]
          exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hη_pos.le])
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖x k ω - xStar‖ - ηc * ‖ψ k ω‖)]
      have hF_in : -2 * ηc * ⟪u k ω, F (x k ω)⟫_ℝ ≤
          -ηc * μs * ‖u k ω‖ ^ 2 + 2 * ηc ^ 3 * μs * ‖ψ k ω‖ ^ 2 +
            ηc ^ 2 * (‖ψ k ω‖ ^ 2 + ‖F (x k ω)‖ ^ 2) := by
        have heq : ⟪u k ω, F (x k ω)⟫_ℝ =
            ⟪F (x k ω), x k ω - xStar⟫_ℝ - ηc * ⟪ψ k ω, F (x k ω)⟫_ℝ := by
          dsimp [u]; rw [inner_sub_left, inner_smul_left, real_inner_comm (x k ω - xStar)]
          simp
        have hψF : 2 * ⟪ψ k ω, F (x k ω)⟫_ℝ ≤ ‖ψ k ω‖ ^ 2 + ‖F (x k ω)‖ ^ 2 := by
          have hcs := real_inner_le_norm (ψ k ω) (F (x k ω))
          nlinarith [sq_nonneg (‖ψ k ω‖ - ‖F (x k ω)‖)]
        rw [heq]
        have hc1 := mul_le_mul_of_nonneg_left (hcoerc (x k ω)) (by positivity : 0 ≤ 2 * ηc)
        have hc2 := mul_le_mul_of_nonneg_left hnorm_cmp (by positivity : 0 ≤ ηc * μs)
        have hc3 := mul_le_mul_of_nonneg_left hψF (sq_nonneg ηc)
        linarith
      have hr_in : -2 * ηc * ⟪u k ω, r k ω⟫_ℝ ≤
          ηc * (μs / 2) * ‖u k ω‖ ^ 2 + ηc * (2 * ζ ^ 2 / μs) := by
        have hcs : -⟪u k ω, r k ω⟫_ℝ ≤ ‖u k ω‖ * ζ := by
          calc -⟪u k ω, r k ω⟫_ℝ ≤ ‖u k ω‖ * ‖r k ω‖ := by
                simpa [inner_neg_right, norm_neg] using real_inner_le_norm (u k ω) (-r k ω)
            _ ≤ ‖u k ω‖ * ζ := mul_le_mul_of_nonneg_left hrr (norm_nonneg _)
        have hy : 2 * ‖u k ω‖ * ζ ≤ (μs / 2) * ‖u k ω‖ ^ 2 + 2 * ζ ^ 2 / μs := by
          have hsq : 0 ≤ (Real.sqrt (μs / 2) * ‖u k ω‖ - Real.sqrt (2 / μs) * ζ) ^ 2 :=
            sq_nonneg _
          have hs1 : Real.sqrt (μs / 2) ^ 2 = μs / 2 := Real.sq_sqrt (by positivity)
          have hs2 : Real.sqrt (2 / μs) ^ 2 = 2 / μs := Real.sq_sqrt (by positivity)
          have hpr : Real.sqrt (μs / 2) * Real.sqrt (2 / μs) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have : (μs / 2) * (2 / μs) = 1 := by field_simp [hμs.ne']
            rw [this, Real.sqrt_one]
          rw [sub_sq, mul_pow, mul_pow, hs1, hs2] at hsq
          have hmid : 2 * (Real.sqrt (μs / 2) * ‖u k ω‖) * (Real.sqrt (2 / μs) * ζ) =
              2 * ‖u k ω‖ * ζ := by
            calc 2 * (Real.sqrt (μs / 2) * ‖u k ω‖) * (Real.sqrt (2 / μs) * ζ)
                = 2 * (Real.sqrt (μs / 2) * Real.sqrt (2 / μs)) * (‖u k ω‖ * ζ) := by ring
              _ = 2 * ‖u k ω‖ * ζ := by rw [hpr]; ring
          have hdiv_eq : (2 / μs) * ζ ^ 2 = 2 * ζ ^ 2 / μs := by ring
          linarith
        have := mul_le_mul_of_nonneg_left (by linarith [hcs, hy] :
          -2 * ⟪u k ω, r k ω⟫_ℝ ≤ (μs / 2) * ‖u k ω‖ ^ 2 + 2 * ζ ^ 2 / μs) hη_pos.le
        linarith
      have hr_sq : ‖r k ω‖ ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrr 2
      rw [hsplit_in]
      dsimp [q, K_ψ]
      have hdir_m := mul_le_mul_of_nonneg_left hdir_sq (sq_nonneg ηc)
      have hF_m := mul_le_mul_of_nonneg_left hF_sq (by positivity : 0 ≤ 4 * ηc ^ 2)
      have hr_m := mul_le_mul_of_nonneg_left hr_sq (by positivity : 0 ≤ 3 * ηc ^ 2)
      have hL_m := mul_le_mul_of_nonneg_right hη_L
        (mul_nonneg hη_pos.le (sq_nonneg ‖u k ω‖))
      linarith [hF_in, hr_in, hdir_m, hF_m, hr_m, hL_m]
    have hiR : Integrable (fun ω ↦
        q * ‖u k ω‖ ^ 2 - 2 * ηc * ⟪u k ω, m k ω⟫_ℝ + ηc * (2 * ζ ^ 2 / μs) +
          ηc ^ 2 * (3 * ζ ^ 2 + 3 * ‖m k ω‖ ^ 2 + K_ψ * ‖ψ k ω‖ ^ 2)) μ :=
      ((((hu_L2 k).norm.integrable_sq.const_mul q).sub
        (hin_int.const_mul (2 * ηc))).add (integrable_const _)).add
        ((((integrable_const _).add ((hm_L2 k).norm.integrable_sq.const_mul 3)).add
          ((hψ_L2 k).norm.integrable_sq.const_mul K_ψ)).const_mul (ηc ^ 2))
    have hi := integral_mono_ae (hu_L2 (k + 1)).norm.integrable_sq hiR hpt
    have hR_eq : ∫ ω, (q * ‖u k ω‖ ^ 2 - 2 * ηc * ⟪u k ω, m k ω⟫_ℝ + ηc * (2 * ζ ^ 2 / μs) +
        ηc ^ 2 * (3 * ζ ^ 2 + 3 * ‖m k ω‖ ^ 2 + K_ψ * ‖ψ k ω‖ ^ 2)) ∂μ =
        q * ∫ ω, ‖u k ω‖ ^ 2 ∂μ + ηc * (2 * ζ ^ 2 / μs) +
          ηc ^ 2 * (3 * ζ ^ 2 + 3 * ∫ ω, ‖m k ω‖ ^ 2 ∂μ + K_ψ * ∫ ω, ‖ψ k ω‖ ^ 2 ∂μ) := by
      have hi1 : Integrable (fun ω ↦ q * ‖u k ω‖ ^ 2) μ := (hu_L2 k).norm.integrable_sq.const_mul q
      have hi2 : Integrable (fun ω ↦ 2 * ηc * ⟪u k ω, m k ω⟫_ℝ) μ := hin_int.const_mul _
      have hi3 : Integrable (fun ω ↦ ηc * (2 * ζ ^ 2 / μs)) μ := integrable_const _
      have hi4 : Integrable (fun ω ↦ 3 * ζ ^ 2) μ := integrable_const _
      have hi5 : Integrable (fun ω ↦ 3 * ‖m k ω‖ ^ 2) μ := (hm_L2 k).norm.integrable_sq.const_mul 3
      have hi6 : Integrable (fun ω ↦ K_ψ * ‖ψ k ω‖ ^ 2) μ :=
        (hψ_L2 k).norm.integrable_sq.const_mul K_ψ
      have hi12 : Integrable (fun ω ↦ q * ‖u k ω‖ ^ 2 - 2 * ηc * ⟪u k ω, m k ω⟫_ℝ) μ :=
        hi1.sub hi2
      have hi123 : Integrable (fun ω ↦
          q * ‖u k ω‖ ^ 2 - 2 * ηc * ⟪u k ω, m k ω⟫_ℝ + ηc * (2 * ζ ^ 2 / μs)) μ := hi12.add hi3
      have hi45 : Integrable (fun ω ↦ 3 * ζ ^ 2 + 3 * ‖m k ω‖ ^ 2) μ := hi4.add hi5
      have hi456 : Integrable (fun ω ↦
          ηc ^ 2 * (3 * ζ ^ 2 + 3 * ‖m k ω‖ ^ 2 + K_ψ * ‖ψ k ω‖ ^ 2)) μ :=
        (hi45.add hi6).const_mul _
      rw [integral_add hi123 hi456, integral_add hi12 hi3, integral_sub hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add hi45 hi6, integral_add hi4 hi5,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        hin_zero, mul_zero, sub_zero]
    rw [hR_eq] at hi
    have hK_nn : 0 ≤ K_ψ := by dsimp [K_ψ]; positivity
    have h1 := mul_le_mul_of_nonneg_left (hψ_bd k) hK_nn
    have h2 := hK_nn
    have hm1 := hψ_bd k
    have hm2 := hm_bd k
    have hcomb := mul_le_mul_of_nonneg_left
      (by linarith : 3 * ζ ^ 2 + 3 * ∫ ω, ‖m k ω‖ ^ 2 ∂μ + K_ψ * ∫ ω, ‖ψ k ω‖ ^ 2 ∂μ ≤
        3 * ζ ^ 2 + 3 * (C_m * M_V) ^ 2 + K_ψ * (C_ψ * M_V) ^ 2) (sq_nonneg ηc)
    dsimp [fl]; linarith
  have htel : ∀ n : ℕ, ∫ ω, ‖u n ω‖ ^ 2 ∂μ ≤
      q ^ n * ∫ ω, ‖u 0 ω‖ ^ 2 ∂μ + fl * ∑ j ∈ range n, q ^ j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep n
      have hmul := mul_le_mul_of_nonneg_left ih hq_nn
      rw [pow_succ', sum_range_succ']
      simp only [pow_zero]
      have : q * (fl * ∑ j ∈ range n, q ^ j) + fl =
          fl * (∑ j ∈ range n, q ^ (j + 1) + 1) := by
        calc q * (fl * ∑ j ∈ range n, q ^ j) + fl
            = fl * (q * ∑ j ∈ range n, q ^ j + 1) := by ring
          _ = fl * (∑ j ∈ range n, q ^ (j + 1) + 1) := by
              rw [mul_sum]; congr 2; exact sum_congr rfl fun j _ ↦ (pow_succ' q j).symm
      linarith
  have hgeom : ∑ j ∈ range T, q ^ j ≤ 4 / (ηc * μs) := by
    have h1 := geom_sum_mul q T
    have hpos : 0 < 1 - q := by dsimp [q]; rw [sub_sub_cancel]; positivity
    have hqT : 0 ≤ q ^ T := pow_nonneg hq_nn T
    have hmul : (∑ j ∈ range T, q ^ j) * (1 - q) = 1 - q ^ T := by linarith
    rw [show 4 / (ηc * μs) = 1 / (1 - q) by dsimp [q]; field_simp [hη_pos.ne', hμs.ne']; ring,
      le_div_iff₀ hpos]
    have h1' : (∑ j ∈ range T, q ^ j) * (q - 1) = q ^ T - 1 := geom_sum_mul q T
    linarith [h1', hqT]
  have hfl_nn : 0 ≤ fl := by dsimp [fl, K_ψ]; positivity
  have hfloor : fl * ∑ j ∈ range T, q ^ j ≤
      (4 / μs) * (2 * ζ ^ 2 / μs +
        ηc * (3 * ζ ^ 2 + 3 * (C_m * M_V) ^ 2 + K_ψ * (C_ψ * M_V) ^ 2)) := by
    calc fl * ∑ j ∈ range T, q ^ j
        ≤ fl * (4 / (ηc * μs)) := mul_le_mul_of_nonneg_left hgeom hfl_nn
      _ = (4 / μs) * (2 * ζ ^ 2 / μs +
          ηc * (3 * ζ ^ 2 + 3 * (C_m * M_V) ^ 2 + K_ψ * (C_ψ * M_V) ^ 2)) := by
          dsimp [fl]; field_simp [hη_pos.ne', hμs.ne']
  exact (htel T).trans (by linarith)

end GeneralMarkovianBiasedSGD

section SharpLowerBounds

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Sharp finite-time bias–variance lower bound for biased SGD (`8.02`, `[karimi2016]`).**
On ANY nontrivial real inner-product space `E` (any unit vector `u` with `‖u‖ = 1`), for the
`μs`-strongly convex `μs`-smooth quadratic `f(x) = (μs / 2) ‖x‖²` (`F(x) = μs • x`, `x* = 0`),
constant additive bias `b = ζ • u` (`ζ ≥ 0`), constant stepsize `0 < ηc ≤ 1 / μs`, and ANY
centered `L²` noise sequence `ξ k` with `E[‖ξ k‖²] ≥ σ²` (`μ[ξ k | ℱ k] = 0`), starting at
`x₀ = 0`:
`E[‖x_T - x*‖²] ≥ (1 - (1 - ηc * μs)^T)² * (ζ / μs)² +
  (ηc * σ² / (2 * μs - ηc * μs²)) * (1 - (1 - ηc * μs)^(2 T))`
— matching BOTH the `(ζ / μs)²` bias floor AND the `ηc σ² / (2 μs)` variance floor with exact
constant `1`!

This differs from `[karimi2016]` by establishing an exact finite-time lower bound matching both
bias and variance floors simultaneously with constant `1` on arbitrary nontrivial real
inner-product spaces. -/
@[main_result, cite karimi2016 "Sharp bias-variance floor for biased SGD" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := lowerBound)]
theorem biased_sgd_sharp_bias_variance_lower_bound
    {μs ηc ζ σ : ℝ} {u : E} {ξ : ℕ → Ω → E}
    (hμs : 0 < μs) (hη_pos : 0 < ηc) (hη_le : ηc * μs ≤ 1)
    (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ) (hu : ‖u‖ = 1)
    (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, σ ^ 2 ≤ ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ)
    (T : ℕ) :
    let F : E → E := fun x ↦ μs • x
    let x := robbinsMonro F (fun _ ↦ ηc) (fun k ω ↦ ζ • u + ξ k ω) (fun _ ↦ 0)
    (1 - (1 - ηc * μs) ^ T) ^ 2 * (ζ / μs) ^ 2 +
      (ηc * σ ^ 2 / (2 * μs - ηc * μs ^ 2)) * (1 - (1 - ηc * μs) ^ (2 * T)) ≤
      ∫ ω, ‖x T ω‖ ^ 2 ∂μ := by
  let _ := hζ; let _ := hσ
  let F : E → E := fun x ↦ μs • x
  let g : ℕ → Ω → E := fun k ω ↦ ζ • u + ξ k ω
  let x := robbinsMonro F (fun _ ↦ ηc) g (fun _ ↦ 0)
  let q : ℝ := 1 - ηc * μs
  let d : ℕ → E := fun n ↦ (-(1 - q ^ n) * (ζ / μs)) • u
  let M : ℕ → Ω → E := fun n ω ↦ x n ω - d n
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; nlinarith
  have hden_pos : 0 < 2 * μs - ηc * μs ^ 2 := by nlinarith
  have hM_rec (k : ℕ) (ω : Ω) : M (k + 1) ω = q • M k ω - ηc • ξ k ω := by
    dsimp [M, x, F, g, d]
    rw [robbinsMonro_succ]
    have hcoeff : q * (-(1 - q ^ k) * (ζ / μs)) - ηc * ζ = -(1 - q ^ (k + 1)) * (ζ / μs) := by
      have : ηc * μs = 1 - q := by dsimp [q]; ring
      rw [pow_succ']
      field_simp [hμs.ne']
      nlinarith
    have h1 : x k ω - ηc • (μs • x k ω + (ζ • u + ξ k ω)) =
        q • x k ω - (ηc * ζ) • u - ηc • ξ k ω := by
      dsimp [q]; rw [smul_add, smul_add, smul_smul, smul_smul, sub_smul, one_smul]; abel
    have h2 : q • x k ω - (ηc * ζ) • u - ηc • ξ k ω - (-(1 - q ^ (k + 1)) * (ζ / μs)) • u =
        q • (x k ω - (-(1 - q ^ k) * (ζ / μs)) • u) - ηc • ξ k ω := by
      rw [smul_sub, smul_smul, ← hcoeff, sub_smul, sub_smul]; abel
    rw [show robbinsMonro F (fun _ ↦ ηc) g (fun _ ↦ 0) k ω = x k ω from rfl, h1, h2]
  have hM_m : StronglyAdapted ℱ M := by
    intro n
    induction n with
    | zero =>
      have h0 : M 0 = fun _ ↦ 0 := funext fun ω ↦ by simp [M, x, robbinsMonro_zero, d]
      rw [h0]; exact stronglyMeasurable_const
    | succ k ih =>
      have hsm := ((ih.mono (ℱ.mono (Nat.le_succ k))).const_smul q).sub ((hξ_m k).const_smul ηc)
      exact (show (q • M k - ηc • ξ k) = M (k + 1) from
        funext fun ω ↦ (hM_rec k ω).symm) ▸ hsm
  have hM_L2 : ∀ n, MemLp (M n) 2 μ := by
    intro n
    induction n with
    | zero =>
      have h0 : M 0 = fun _ ↦ 0 := funext fun ω ↦ by simp [M, x, robbinsMonro_zero, d]
      rw [h0]; exact memLp_const (0 : E)
    | succ k ih =>
      exact ((ih.const_smul q).sub ((hξ_L2 k).const_smul ηc)).ae_eq
        (ae_of_all _ fun ω ↦ (hM_rec k ω).symm)
  have hM_zero : ∀ n, ∫ ω, M n ω ∂μ = 0 := by
    intro n
    induction n with
    | zero => simp [M, x, robbinsMonro_zero, d]
    | succ k ih =>
      have h1 : M (k + 1) = fun ω ↦ q • M k ω - ηc • ξ k ω := funext (hM_rec k)
      have hξ0 : ∫ ω, ξ k ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le k), integral_congr_ae (hξ_zero k)]; simp
      have hia : Integrable (fun ω ↦ q • M k ω) μ := ((hM_L2 k).integrable one_le_two).smul q
      have hib : Integrable (fun ω ↦ ηc • ξ k ω) μ := ((hξ_L2 k).integrable one_le_two).smul ηc
      rw [h1, integral_sub hia hib,
        integral_smul, integral_smul, ih, hξ0, smul_zero, smul_zero, sub_zero]
  have hM_var : ∀ n, (ηc * σ ^ 2 / (2 * μs - ηc * μs ^ 2)) * (1 - q ^ (2 * n)) ≤
      ∫ ω, ‖M n ω‖ ^ 2 ∂μ := by
    intro n
    induction n with
    | zero =>
      simpa only [mul_zero, pow_zero, sub_self, mul_zero] using
        (integral_nonneg fun ω ↦ sq_nonneg ‖M 0 ω‖)
    | succ k ih =>
      have h1 : (fun ω ↦ ‖M (k + 1) ω‖ ^ 2) = fun ω ↦
          q ^ 2 * ‖M k ω‖ ^ 2 - 2 * q * ηc * ⟪M k ω, ξ k ω⟫_ℝ + ηc ^ 2 * ‖ξ k ω‖ ^ 2 := by
        ext ω
        rw [hM_rec k ω, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg hq_nn, Real.norm_of_nonneg hη_pos.le,
          inner_smul_left, inner_smul_right, mul_pow, mul_pow]
        simp; ring
      have hin_int : Integrable (fun ω ↦ ⟪M k ω, ξ k ω⟫_ℝ) μ :=
        (hM_L2 k).norm.integrable_mul (hξ_L2 k).norm |>.mono'
          (((hM_m k).mono (ℱ.le k)).aestronglyMeasurable.inner
            ((hξ_m k).mono (ℱ.le _)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (M k ω) (ξ k ω))
      have hin_zero : ∫ ω, ⟪M k ω, ξ k ω⟫_ℝ ∂μ = 0 :=
        integral_inner_eq_zero_of_ce_zero (hM_m k) (hM_L2 k) (hξ_L2 k) (hξ_m k) (hξ_zero k)
      have hE_eq : ∫ ω, ‖M (k + 1) ω‖ ^ 2 ∂μ =
          q ^ 2 * ∫ ω, ‖M k ω‖ ^ 2 ∂μ + ηc ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
        have hi1 : Integrable (fun ω ↦ q ^ 2 * ‖M k ω‖ ^ 2) μ :=
          (hM_L2 k).norm.integrable_sq.const_mul _
        have hi2 : Integrable (fun ω ↦ 2 * q * ηc * ⟪M k ω, ξ k ω⟫_ℝ) μ := hin_int.const_mul _
        have hi3 : Integrable (fun ω ↦ ηc ^ 2 * ‖ξ k ω‖ ^ 2) μ :=
          (hξ_L2 k).norm.integrable_sq.const_mul _
        have hi12 : Integrable (fun ω ↦ q ^ 2 * ‖M k ω‖ ^ 2 - 2 * q * ηc * ⟪M k ω, ξ k ω⟫_ℝ) μ :=
          hi1.sub hi2
        rw [h1, integral_add hi12 hi3, integral_sub hi1 hi2,
          integral_const_mul, integral_const_mul, integral_const_mul, hin_zero, mul_zero, sub_zero]
      rw [hE_eq]
      have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
      have hstep_lb := add_le_add (mul_le_mul_of_nonneg_left ih hq2_nn)
        (mul_le_mul_of_nonneg_left (hξ_var k) (sq_nonneg ηc))
      have h1_sub : 1 - q ^ 2 = ηc * (2 * μs - ηc * μs ^ 2) := by dsimp [q]; ring
      have hident : q ^ 2 * ((ηc * σ ^ 2 / (2 * μs - ηc * μs ^ 2)) * (1 - q ^ (2 * k))) +
          ηc ^ 2 * σ ^ 2 =
          (ηc * σ ^ 2 / (2 * μs - ηc * μs ^ 2)) * (1 - q ^ (2 * (k + 1))) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        have h2sub_ne : 2 - ηc * μs ≠ 0 := by nlinarith
        field_simp [hden_pos.ne', h2sub_ne]
        ring
      linarith
  have hpyth : ∫ ω, ‖x T ω‖ ^ 2 ∂μ = ‖d T‖ ^ 2 + ∫ ω, ‖M T ω‖ ^ 2 ∂μ := by
    have hsplit : (fun ω ↦ ‖x T ω‖ ^ 2) =
        fun ω ↦ ‖d T‖ ^ 2 + 2 * ⟪d T, M T ω⟫_ℝ + ‖M T ω‖ ^ 2 := by
      ext ω
      rw [show x T ω = d T + M T ω by dsimp [M]; abel, norm_add_sq_real]
    have hcross_int : Integrable (fun ω ↦ ⟪d T, M T ω⟫_ℝ) μ :=
      (innerSL ℝ (d T)).integrable_comp ((hM_L2 T).integrable one_le_two)
    have hcross_zero : ∫ ω, ⟪d T, M T ω⟫_ℝ ∂μ = 0 := by
      have h := (innerSL ℝ (d T)).integral_comp_comm ((hM_L2 T).integrable one_le_two)
      rw [hM_zero T, map_zero] at h
      simpa [innerSL_apply_apply] using h
    have hi1 : Integrable (fun _ : Ω ↦ ‖d T‖ ^ 2) μ := integrable_const _
    have hi2 : Integrable (fun ω ↦ 2 * ⟪d T, M T ω⟫_ℝ) μ := hcross_int.const_mul 2
    have hi3 : Integrable (fun ω ↦ ‖M T ω‖ ^ 2) μ := (hM_L2 T).norm.integrable_sq
    have hi12 : Integrable (fun ω ↦ ‖d T‖ ^ 2 + 2 * ⟪d T, M T ω⟫_ℝ) μ := hi1.add hi2
    rw [hsplit, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, hcross_zero, mul_zero, add_zero]
  have hd_norm : ‖d T‖ ^ 2 = (1 - q ^ T) ^ 2 * (ζ / μs) ^ 2 := by
    dsimp [d]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  dsimp only
  change (1 - q ^ T) ^ 2 * (ζ / μs) ^ 2 +
      (ηc * σ ^ 2 / (2 * μs - ηc * μs ^ 2)) * (1 - q ^ (2 * T)) ≤ ∫ ω, ‖x T ω‖ ^ 2 ∂μ
  rw [hpyth, hd_norm]
  linarith [hM_var T]

omit [CompleteSpace E] in
/-- **Exact nonconvex/PL bias-floor lower bound (`8.02`, `[karimi2016]`).**
On ANY nontrivial real inner-product space `E` (any unit vector `u` with `‖u‖ = 1`), for
`f(x) = (μs / 2) ‖x‖²` (`F(x) = μs • x`), constant bias `b = ζ • u` (`ζ ≥ 0`), and ANY stepsize
sequence `η : ℕ → ℝ`, starting at `x₀ = -(ζ / μs) • u` stays stationary forever with
`‖F(x_n)‖ = ζ`, `f(x_n) - f(0) = ζ² / (2 μs)`, and `‖x_n‖ = ζ / μs`.

This differs from `[karimi2016]` by showing the exact constant-`1` bias floor holds uniformly
for all stepsize sequences `η` simultaneously on arbitrary nontrivial real inner-product spaces. -/
@[main_result, cite karimi2016 "Exact stationary bias floor for biased SGD" (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := robbinsMonro) (mode := lowerBound)]
theorem biased_sgd_nonconvex_bias_floor_lower_bound
    {μs ζ : ℝ} {u : E} (η : ℕ → ℝ)
    (hμs : 0 < μs) (hζ : 0 ≤ ζ) (hu : ‖u‖ = 1) (n : ℕ) :
    let f : E → ℝ := fun x ↦ (μs / 2) * ‖x‖ ^ 2
    let F : E → E := fun x ↦ μs • x
    let x₀ : E := -(ζ / μs) • u
    let x := robbinsMonro F η (fun _ _ ↦ ζ • u) (fun _ ↦ x₀)
    ∀ ω : Ω, ‖F (x n ω)‖ = ζ ∧ f (x n ω) - f 0 = ζ ^ 2 / (2 * μs) ∧ ‖x n ω‖ = ζ / μs := by
  intro f F x₀ x ω
  have hstat : ∀ k : ℕ, x k ω = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [x] at ih ⊢
      rw [robbinsMonro_succ, ih]
      have hzero : F x₀ + ζ • u = 0 := by
        dsimp [F, x₀]
        rw [smul_smul, show μs * -(ζ / μs) = -ζ by field_simp [hμs.ne'], neg_smul, neg_add_cancel]
      rw [hzero, smul_zero, sub_zero]
  rw [hstat n]
  have hx0_norm : ‖x₀‖ = ζ / μs := by
    dsimp [x₀]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  refine ⟨?_, ?_, hx0_norm⟩
  · dsimp [F]
    rw [norm_smul, Real.norm_of_nonneg hμs.le, hx0_norm]
    field_simp [hμs.ne']
  · dsimp [f]
    rw [hx0_norm, norm_zero]
    field_simp [hμs.ne']
    ring

end SharpLowerBounds

end OptimizationDynamics.StochasticOptimization
