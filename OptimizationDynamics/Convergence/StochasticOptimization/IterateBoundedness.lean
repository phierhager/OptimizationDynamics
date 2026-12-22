/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.Martingale.RobbinsSiegmund
import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Convergence.StochasticOptimization.Basic
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Iterate boundedness criteria for stochastic optimization

Almost-sure boundedness criteria for stochastic gradient descent and stochastic
approximation iterates via the Robbins–Siegmund almost-supermartingale theorem
(`MeasureTheory.robbinsSiegmund`).

## Main results

* `sgd_almost_sure_bounded_of_lyapunov_supermartingale`: general almost-sure iterate
  boundedness from a coercive adapted Lyapunov almost-supermartingale ([robbins1971]).
* `sgd_almost_sure_bounded_of_monotone_drift`: almost-sure boundedness under one-point
  monotone drift `0 ≤ ⟪F v, v - xStar⟫` and `∑ η n² < ∞` (no strong convexity needed).
* `sgd_convex_almost_sure_bounded`: almost-sure boundedness of smooth convex SGD under
  `∑ η n² < ∞` and quadratic-growth noise.
* `sgd_nonconvex_almost_sure_bounded_of_coercive`: almost-sure boundedness, objective
  convergence, and summable weighted gradient squares for coercive smooth nonconvex SGD
  under ABC noise and `∑ η n² < ∞` ([bertsekas2000]).
-/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-! ### 1. General Lyapunov supermartingale boundedness -/

omit [InnerProductSpace ℝ E] in
/-- **General Lyapunov supermartingale boundedness.** Let `V ≥ 0` be an adapted integrable
process satisfying the Robbins–Siegmund drift inequality
`μ[V (n + 1) | ℱ n] ≤ (1 + a n) V n + b n - c n` with `a, b, c ≥ 0` adapted and
`∑ a n < ∞`, `∑ b n < ∞` almost surely. If `V n ω` dominates a radially unbounded function
`φ (‖x n ω - p‖)` along the iterates `x`, then almost surely `V n` converges, `∑ c n < ∞`,
and the iterates `x n` remain bounded. This differs from [robbins1971] by deriving almost-sure
boundedness from radial domination via `MeasureTheory.robbinsSiegmund`. -/
@[main_result, cite robbins1971 "Almost-supermartingale convergence" (relation := adapted),
  convergence (problem := general) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness and summable decrease via Robbins–Siegmund")]
theorem sgd_almost_sure_bounded_of_lyapunov_supermartingale [IsFiniteMeasure μ]
    {V a b c : ℕ → Ω → ℝ} {x : ℕ → Ω → E} {p : E} {φ : ℝ → ℝ}
    (hVm : StronglyAdapted ℱ V) (ham : StronglyAdapted ℱ a) (hbm : StronglyAdapted ℱ b)
    (hcm : StronglyAdapted ℱ c) (hV : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hVi : ∀ n, Integrable (V n) μ)
    (hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n ω) * V n ω + b n ω - c n ω)
    (has : ∀ᵐ ω ∂μ, Summable fun n ↦ a n ω) (hbs : ∀ᵐ ω ∂μ, Summable fun n ↦ b n ω)
    (hcoercive : ∀ n ω, φ ‖x n ω - p‖ ≤ V n ω)
    (hsublevel : ∀ R : ℝ, ∃ M : ℝ, ∀ r : ℝ, φ r ≤ R → r ≤ M) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ V n ω) atTop (𝓝 l)) ∧
      Summable (fun n ↦ c n ω) ∧ BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  have hRS := MeasureTheory.robbinsSiegmund hVm ham hbm hcm hV ha hb hc hVi hstep
  filter_upwards [hRS, has, hbs] with ω hω hsa hsb
  obtain ⟨⟨l, hl⟩, hcs⟩ := hω hsa hsb
  obtain ⟨R, hR⟩ := hl.bddAbove_range
  obtain ⟨M, hM⟩ := hsublevel R
  refine ⟨⟨l, hl⟩, hcs, M + ‖p‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hφ : φ ‖x n ω - p‖ ≤ R := (hcoercive n ω).trans (hR ⟨n, rfl⟩)
  have hnorm : ‖x n ω‖ ≤ ‖x n ω - p‖ + ‖p‖ := by
    have hadd : x n ω = (x n ω - p) + p := by abel
    calc ‖x n ω‖ = ‖(x n ω - p) + p‖ := by rw [← hadd]
      _ ≤ ‖x n ω - p‖ + ‖p‖ := norm_add_le _ _
  linarith [hM ‖x n ω - p‖ hφ]

/-! ### 2. Monotone and smooth convex iterate boundedness -/

/-- **Almost-sure boundedness under one-point monotone drift.** Suppose `F` satisfies the
one-point Minty/monotone condition `0 ≤ ⟪F v, v - xStar⟫` with linear growth
`‖F v‖ ≤ L_lip * ‖v - xStar‖`, step sizes are nonnegative and square-summable
(`Summable (fun n ↦ η n ^ 2)`), and the conditionally centered noise satisfies
`μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - xStar‖²` (`A, B ≥ 0`). Even without strong monotonicity or
non-summable step sizes, the squared distance `‖x n - xStar‖²` converges almost surely to a
finite limit and the iterates are almost surely bounded. This differs from [robbins1971] by
requiring only one-point monotonicity and square-summable stepsizes without non-summability. -/
@[main_result, cite robbins1971 "Almost-supermartingale convergence" (relation := adapted),
  convergence (problem := minty) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness and distance convergence under ∑ η² < ∞")]
theorem sgd_almost_sure_bounded_of_monotone_drift [CompleteSpace E] [IsFiniteMeasure μ]
    {F : E → E} {xStar : E} {L_lip A B : ℝ} {η : ℕ → ℝ} {x ξ : ℕ → Ω → E}
    (hmono : ∀ v, 0 ≤ ⟪F v, v - xStar⟫_ℝ) (hlip : ∀ v, ‖F v‖ ≤ L_lip * ‖v - xStar‖)
    (hη : ∀ n, 0 ≤ η n) (hη2 : Summable fun n ↦ η n ^ 2)
    (hx : StronglyAdapted ℱ x) (hx0 : MemLp (x 0) 2 μ)
    (hupdate : ∀ n ω, x (n + 1) ω = x n ω - η n • (F (x n ω) + ξ n ω))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖x n ω - xStar‖ ^ 2) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ ‖x n ω - xStar‖ ^ 2) atTop (𝓝 l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  have hL2 : ∀ n, MemLp (x n) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      exact memLp_two_of_eq_sub_smul hlip
        ((hx (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable (hupdate n) ih (hξ n)
  have hmono' (v : E) : 0 * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ := by
    rw [zero_mul]; exact hmono v
  have hstep (n : ℕ) : μ[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + 2 * (L_lip ^ 2 + B) * η n ^ 2) * ‖x n ω - xStar‖ ^ 2 +
        2 * A * η n ^ 2 - 0 := by
    filter_upwards [condExp_norm_sub_sq_le_of_eq_sub_smul (ℱ.le n) (hη n) hmono' hlip (hx n)
      (hL2 n) (hξ n) ((hL2 (n + 1)).sub (memLp_const xStar)).norm.integrable_sq (hupdate n)
      (hmean n) (hvar n)] with ω hω
    linarith
  have hbdd := sgd_almost_sure_bounded_of_lyapunov_supermartingale (ℱ := ℱ)
    (V := fun n ω ↦ ‖x n ω - xStar‖ ^ 2)
    (a := fun n _ ↦ 2 * (L_lip ^ 2 + B) * η n ^ 2)
    (b := fun n _ ↦ 2 * A * η n ^ 2)
    (c := fun _ _ ↦ 0)
    (x := x) (p := xStar) (φ := fun r ↦ r ^ 2)
    (fun n ↦ (((hx n).sub stronglyMeasurable_const).norm).pow 2)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const)
    (fun n ω ↦ sq_nonneg _)
    (fun n _ ↦ by positivity)
    (fun n _ ↦ by positivity)
    (fun _ _ ↦ le_rfl)
    (fun n ↦ ((hL2 n).sub (memLp_const xStar)).norm.integrable_sq)
    hstep
    (ae_of_all _ fun _ ↦ hη2.mul_left _)
    (ae_of_all _ fun _ ↦ hη2.mul_left _)
    (fun _ _ ↦ le_rfl)
    (fun R ↦ ⟨max R 1, fun r hr ↦ by
      by_cases hr1 : r ≤ 1
      · exact hr1.trans (le_max_right R 1)
      · have hr_gt : 1 < r := not_le.mp hr1
        have hrr : r ≤ r ^ 2 := by nlinarith
        exact (hrr.trans hr).trans (le_max_left R 1)⟩)
  filter_upwards [hbdd] with ω ⟨hlim, _, hrange⟩
  exact ⟨hlim, hrange⟩

/-- **Almost-sure boundedness of smooth convex SGD.** For an `L`-smooth convex objective `f`
with minimizer `F xStar = 0`, square-summable stepsizes `∑ η n² < ∞`, and conditionally
centered noise with `μ[‖ξ n‖² | ℱ n] ≤ A + B ‖x n - xStar‖²`, the SGD iterates converge
in squared distance to a finite limit and remain bounded almost surely. This differs from
[robbins1971] by specializing the Lyapunov supermartingale criterion to smooth convex SGD. -/
@[main_result, cite robbins1971 "Almost-supermartingale convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness for smooth convex SGD under ∑ η² < ∞")]
theorem sgd_convex_almost_sure_bounded [CompleteSpace E] [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {xStar x₀ : E} {η : ℕ → ℝ} {ξ : ℕ → Ω → E}
    {A B : ℝ} (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hmin : F xStar = 0)
    (hη : ∀ n, 0 ≤ η n) (hη2 : Summable fun n ↦ η n ^ 2)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A + B * ‖robbinsMonro F η ξ (fun _ ↦ x₀) n ω - xStar‖ ^ 2) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ ‖x n ω - xStar‖ ^ 2) atTop (𝓝 l)) ∧
      BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hmono (v : E) : 0 ≤ ⟪F v, v - xStar⟫_ℝ := by
    have h1 := hf.fderiv_apply_sub_le (mem_univ v) (mem_univ xStar) (hF v)
    have h2 := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ v) (hF xStar)
    rw [innerSL_apply_apply, ← neg_sub v xStar, inner_neg_right] at h1
    rw [innerSL_apply_apply, hmin, inner_zero_left] at h2
    linarith
  have hlip (v : E) : ‖F v‖ ≤ (L : ℝ) * ‖v - xStar‖ := by
    simpa only [hmin, sub_zero] using hL.norm_sub_le v xStar
  exact sgd_almost_sure_bounded_of_monotone_drift hmono hlip hη hη2 hfacts.adapted
    (memLp_const x₀) (fun n ω ↦ robbinsMonro_succ F η ξ (fun _ ↦ x₀) n ω) hξ2 hmean hA hB hvar

/-! ### 3. Coercive smooth nonconvex SGD boundedness -/

/-- **Almost-sure boundedness of coercive smooth nonconvex SGD.** For an `L`-smooth objective
`f` bounded below by `fmin` with bounded sublevel sets (`∀ R, ∃ M, ∀ x, f x ≤ R → ‖x‖ ≤ M`),
conditionally centered ABC noise `μ[‖ξ n‖² | ℱ n] ≤ A (f (x n) - fmin) + B ‖F (x n)‖² + C`,
and square-summable step sizes `∑ η n² < ∞` satisfying `η n * L * (1 + B) ≤ 1`, almost surely
`f (x n)` converges to a finite limit, `∑ η n ‖F (x n)‖² < ∞`, and the iterates `x n` remain
bounded. This differs from [bertsekas2000] and [robbins1971] by allowing ABC conditional
noise growth in unconstrained real Hilbert spaces. -/
@[main_result, cite bertsekas2000 "Section 3, gradient methods with errors" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure iterate boundedness, objective convergence, and ∑ η ‖∇f(x)‖² < ∞")]
theorem sgd_nonconvex_almost_sure_bounded_of_coercive [CompleteSpace E] [IsProbabilityMeasure μ]
    {f : E → ℝ} {F : E → E} {L : NNReal} {x₀ : E} {η : ℕ → ℝ} {ξ : ℕ → Ω → E}
    {fmin A B C : ℝ} (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hlower : ∀ x, fmin ≤ f x)
    (hcoercive : ∀ R : ℝ, ∃ M : ℝ, ∀ x, f x ≤ R → ‖x‖ ≤ M)
    (hη : ∀ n, 0 ≤ η n) (hη2 : Summable fun n ↦ η n ^ 2)
    (hstep : ∀ n, η n * (L : ℝ) * (1 + B) ≤ 1)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦
      A * (f (robbinsMonro F η ξ (fun _ ↦ x₀) n ω) - fmin) +
        B * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 + C) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ f (x n ω) - fmin) atTop (𝓝 l)) ∧
      Summable (fun n ↦ η n * ‖F (x n ω)‖ ^ 2) ∧ BddAbove (Set.range fun n ↦ ‖x n ω‖) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hcn := mkCenteredNoiseFacts hL η ξ ξ x₀ hfacts hξ2 hmean
  let V : ℕ → Ω → ℝ := fun n ω ↦ f (x n ω) - fmin
  let a : ℕ → Ω → ℝ := fun n _ ↦ (L : ℝ) * A * η n ^ 2 / 2
  let b : ℕ → Ω → ℝ := fun n _ ↦ (L : ℝ) * C * η n ^ 2 / 2
  let c : ℕ → Ω → ℝ := fun n ω ↦ η n / 2 * ‖F (x n ω)‖ ^ 2
  have hfc : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hVm : StronglyAdapted ℱ V := fun n ↦
    (hfc.comp_stronglyMeasurable (hfacts.adapted n)).sub stronglyMeasurable_const
  have hcm : StronglyAdapted ℱ c := fun n ↦
    (((hL.continuous.comp_stronglyMeasurable (hfacts.adapted n)).norm).pow 2).const_mul _
  have hcond_step (n : ℕ) : μ[V (n + 1) | ℱ n] ≤ᵐ[μ]
      fun ω ↦ (1 + a n ω) * V n ω + b n ω - c n ω := by
    let α := (L : ℝ) * η n ^ 2 / 2
    have hα : 0 ≤ α := by positivity
    have hpt : (fun ω ↦ V (n + 1) ω) ≤ᵐ[μ]
        fun ω ↦ ((V n ω - η n * ‖F (x n ω)‖ ^ 2) - η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
          α * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) := by
      refine ae_of_all _ fun ω ↦ ?_
      have hdesc := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hdiff : x (n + 1) ω - x n ω = -(η n • (F (x n ω) + ξ n ω)) := by
        dsimp only [x]; rw [robbinsMonro_succ]; abel_nf
      have hsq : ‖F (x n ω) + ξ n ω‖ ^ 2 =
          ‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := norm_add_sq_real _ _
      rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (hη n),
        mul_pow, hsq] at hdesc
      dsimp only [V, α]
      linarith
    have hiV0 : Integrable (V n) μ := (hfacts.integrable_obj n).sub (integrable_const fmin)
    have hiV1 : Integrable (V (n + 1)) μ :=
      (hfacts.integrable_obj (n + 1)).sub (integrable_const fmin)
    have hiG : Integrable (fun ω ↦ ‖F (x n ω)‖ ^ 2) μ := hfacts.integrable_grad_sq n
    have hiI : Integrable (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ) μ :=
      hfacts.integrable_inner_grad_noise n
    have hiξ : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := hfacts.integrable_noise_sq n
    have hi_main : Integrable (fun ω ↦ V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2) μ :=
      hiV0.add (hiG.const_mul _)
    have hi_lin : Integrable (fun ω ↦ (2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ) μ :=
      hiI.const_mul _
    have hi_quad : Integrable (fun ω ↦ α * ‖ξ n ω‖ ^ 2) μ := hiξ.const_mul _
    have hi_tail : Integrable (fun ω ↦ (2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ +
        α * ‖ξ n ω‖ ^ 2) μ := hi_lin.add hi_quad
    have hi_rhs : Integrable (fun ω ↦ ((V n ω - η n * ‖F (x n ω)‖ ^ 2) -
        η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
        α * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2)) μ :=
      ((hiV0.sub (hiG.const_mul _)).sub (hiI.const_mul _)).add
        (((hiG.add (hiI.const_mul 2)).add hiξ).const_mul α)
    have hce_mono := condExp_mono (m := ℱ n) hiV1 hi_rhs hpt
    have hce_eq : μ[fun ω ↦ ((V n ω - η n * ‖F (x n ω)‖ ^ 2) -
          η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
          α * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) | ℱ n] =ᵐ[μ]
        μ[fun ω ↦ (V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2) +
          ((2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ + α * ‖ξ n ω‖ ^ 2) | ℱ n] :=
      condExp_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have ha1 := condExp_add (m := ℱ n) hi_main hi_tail
    have ha2 := condExp_add (m := ℱ n) hi_lin hi_quad
    have hs_lin := condExp_smul (μ := μ) (2 * α - η n)
      (fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ) (ℱ n)
    have hs_quad := condExp_smul (μ := μ) α (fun ω ↦ ‖ξ n ω‖ ^ 2) (ℱ n)
    have hsm_main : StronglyMeasurable[ℱ n]
        (fun ω ↦ V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2) :=
      (hVm n).add ((((hL.continuous.comp_stronglyMeasurable
        (hfacts.adapted n)).norm).pow 2).const_mul _)
    have hself_main := condExp_of_stronglyMeasurable (ℱ.le n) hsm_main hi_main
    filter_upwards [hce_mono, hce_eq, ha1, ha2, hs_lin, hs_quad,
      hcn.condExp_inner_grad_noise n, hvar n] with ω hm heq h1 h2 sl sq hz hv
    have sm : μ[fun ω ↦ V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2 | ℱ n] ω =
        V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2 := congrFun hself_main ω
    have h1' : μ[fun ω ↦ (V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2) +
        ((2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ + α * ‖ξ n ω‖ ^ 2) | ℱ n] ω =
        μ[fun ω ↦ V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2 | ℱ n] ω +
          μ[fun ω ↦ (2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ + α * ‖ξ n ω‖ ^ 2 | ℱ n] ω := h1
    have h2' : μ[fun ω ↦ (2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ + α * ‖ξ n ω‖ ^ 2 | ℱ n] ω =
        μ[fun ω ↦ (2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] ω +
          μ[fun ω ↦ α * ‖ξ n ω‖ ^ 2 | ℱ n] ω := h2
    have sl' : μ[fun ω ↦ (2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] ω =
        (2 * α - η n) * μ[fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] ω := sl
    have sq' : μ[fun ω ↦ α * ‖ξ n ω‖ ^ 2 | ℱ n] ω =
        α * μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω := sq
    have hz' : μ[fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] ω = 0 := hz
    have ha : μ[fun ω ↦ ((V n ω - η n * ‖F (x n ω)‖ ^ 2) - η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
        α * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) | ℱ n] ω =
        V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2 +
          α * μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω := by
      calc μ[fun ω ↦ ((V n ω - η n * ‖F (x n ω)‖ ^ 2) - η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
            α * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) | ℱ n] ω
          = μ[fun ω ↦ (V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2) +
              ((2 * α - η n) * ⟪F (x n ω), ξ n ω⟫_ℝ + α * ‖ξ n ω‖ ^ 2) | ℱ n] ω := heq
        _ = (V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2) +
              ((2 * α - η n) * 0 + α * μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω) := by
            rw [h1', sm, h2', sl', sq', hz']
        _ = _ := by ring
    have hm' : μ[V (n + 1) | ℱ n] ω ≤
        μ[fun ω ↦ ((V n ω - η n * ‖F (x n ω)‖ ^ 2) - η n * ⟪F (x n ω), ξ n ω⟫_ℝ) +
          α * (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) | ℱ n] ω := hm
    have hv' := mul_le_mul_of_nonneg_left (show μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω ≤
      A * V n ω + B * ‖F (x n ω)‖ ^ 2 + C from hv) hα
    have hcoeff : η n / 2 ≤ η n - (L : ℝ) * (1 + B) * η n ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hstep n) (hη n)]
    have hmul_G := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖F (x n ω)‖)
    calc μ[V (n + 1) | ℱ n] ω
        ≤ V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2 +
            α * μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω := hm'.trans_eq ha
      _ ≤ V n ω + (α - η n) * ‖F (x n ω)‖ ^ 2 +
            α * (A * V n ω + B * ‖F (x n ω)‖ ^ 2 + C) := by linarith [hv']
      _ = (1 + (L : ℝ) * A * η n ^ 2 / 2) * V n ω + (L : ℝ) * C * η n ^ 2 / 2 -
            (η n - (L : ℝ) * (1 + B) * η n ^ 2 / 2) * ‖F (x n ω)‖ ^ 2 := by
          dsimp only [α]; ring
      _ ≤ (1 + (L : ℝ) * A * η n ^ 2 / 2) * V n ω + (L : ℝ) * C * η n ^ 2 / 2 -
            η n / 2 * ‖F (x n ω)‖ ^ 2 := by linarith [hmul_G]
  have hRS := MeasureTheory.robbinsSiegmund hVm (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const) hcm (fun n ω ↦ sub_nonneg.mpr (hlower (x n ω)))
    (fun n _ ↦ div_nonneg (mul_nonneg (mul_nonneg L.coe_nonneg hA) (sq_nonneg _)) zero_le_two)
    (fun n _ ↦ div_nonneg (mul_nonneg (mul_nonneg L.coe_nonneg hC) (sq_nonneg _)) zero_le_two)
    (fun n ω ↦ mul_nonneg (div_nonneg (hη n) zero_le_two) (sq_nonneg _))
    (fun n ↦ (hfacts.integrable_obj n).sub (integrable_const fmin)) hcond_step
  have ha_sum : Summable (fun n ↦ (L : ℝ) * A * η n ^ 2 / 2) := (hη2.mul_left _).div_const 2
  have hb_sum : Summable (fun n ↦ (L : ℝ) * C * η n ^ 2 / 2) := (hη2.mul_left _).div_const 2
  filter_upwards [hRS] with ω hω
  obtain ⟨⟨l, hl⟩, hcs⟩ := hω ha_sum hb_sum
  obtain ⟨R, hR⟩ := hl.bddAbove_range
  obtain ⟨M, hM⟩ := hcoercive (R + fmin)
  refine ⟨⟨l, hl⟩, ?_, M, ?_⟩
  · refine hcs.mul_left 2 |>.congr fun n ↦ ?_
    dsimp only [c]; ring
  · rintro _ ⟨n, rfl⟩
    have hf_le : f (x n ω) ≤ R + fmin := by linarith [hR ⟨n, rfl⟩]
    exact hM (x n ω) hf_le

end OptimizationDynamics.StochasticOptimization
