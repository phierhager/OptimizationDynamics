/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Shared regularity and integrability helpers for stochastic optimization

This internal helper module bundles derived adaptedness, square-integrability, objective
integrability, and conditional-expectation identities for stochastic gradient iterates
`robbinsMonro F η ξ (fun _ ↦ x₀)` under `LipschitzWith L F` and square-integrable
adapted noise `ξ`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω}

/-- Regularity, square-integrability, and Bochner-integrability consequences of a globally
Lipschitz gradient `F` of `f` and square-integrable `ℱ (n + 1)`-measurable perturbations `g`. -/
structure SGDFacts (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : E → ℝ) (F : E → E)
    (η : ℕ → ℝ) (g : ℕ → Ω → E) (x₀ : E) : Prop where
  /-- The iterate process `x` is adapted to `ℱ`. -/
  adapted : StronglyAdapted ℱ (robbinsMonro F η g (fun _ ↦ x₀))
  /-- Each iterate is square-integrable. -/
  memLp_two : ∀ n, MemLp (robbinsMonro F η g (fun _ ↦ x₀) n) 2 μ
  /-- The gradient along each iterate is square-integrable. -/
  memLp_grad : ∀ n, MemLp (fun ω ↦ F (robbinsMonro F η g (fun _ ↦ x₀) n ω)) 2 μ
  /-- The objective value along each iterate is integrable. -/
  integrable_obj : ∀ n, Integrable (fun ω ↦ f (robbinsMonro F η g (fun _ ↦ x₀) n ω)) μ
  /-- The squared gradient norm along each iterate is integrable. -/
  integrable_grad_sq : ∀ n, Integrable (fun ω ↦ ‖F (robbinsMonro F η g (fun _ ↦ x₀) n ω)‖ ^ 2) μ
  /-- The squared perturbation norm is integrable. -/
  integrable_noise_sq : ∀ n, Integrable (fun ω ↦ ‖g n ω‖ ^ 2) μ
  /-- The inner product of the gradient and perturbation is integrable. -/
  integrable_inner_grad_noise :
    ∀ n, Integrable (fun ω ↦ ⟪F (robbinsMonro F η g (fun _ ↦ x₀) n ω), g n ω⟫_ℝ) μ
  /-- The inner product of `x n - p` and `g n` is integrable for any `p`. -/
  integrable_inner_sub_noise :
    ∀ p n, Integrable (fun ω ↦ ⟪robbinsMonro F η g (fun _ ↦ x₀) n ω - p, g n ω⟫_ℝ) μ
  /-- The squared stochastic step direction `‖F (x n) + g n‖²` is integrable. -/
  integrable_dir_sq :
    ∀ n, Integrable (fun ω ↦ ‖F (robbinsMonro F η g (fun _ ↦ x₀) n ω) + g n ω‖ ^ 2) μ
  /-- The squared distance `‖x n - p‖²` is integrable for any `p`. -/
  integrable_dist_sq :
    ∀ p n, Integrable (fun ω ↦ ‖robbinsMonro F η g (fun _ ↦ x₀) n ω - p‖ ^ 2) μ
  /-- Any finite weighted average of iterates has integrable objective value. -/
  integrable_centerMass_obj : ∀ (w : ℕ → ℝ) (T : ℕ),
    Integrable (fun ω ↦
      f ((range T).centerMass w (fun t ↦ robbinsMonro F η g (fun _ ↦ x₀) t ω))) μ

attribute [nolint provenance taxonomy]
  SGDFacts.adapted SGDFacts.memLp_two SGDFacts.memLp_grad SGDFacts.integrable_obj
  SGDFacts.integrable_grad_sq SGDFacts.integrable_noise_sq
  SGDFacts.integrable_inner_grad_noise SGDFacts.integrable_inner_sub_noise
  SGDFacts.integrable_dir_sq SGDFacts.integrable_dist_sq SGDFacts.integrable_centerMass_obj

/-- Construct all regularity and integrability facts from Lipschitz smoothness and `L²` noise. -/
@[nolint provenance taxonomy]
theorem mkSGDFacts {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} {F : E → E} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (η : ℕ → ℝ) (g : ℕ → Ω → E) (x₀ : E)
    (hgm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (g n)) (hg2 : ∀ n, MemLp (g n) 2 μ) :
    SGDFacts μ ℱ f F η g x₀ := by
  let x := robbinsMonro F η g (fun _ ↦ x₀)
  have hlip_bound (u : E) : ‖F u‖ ≤ (L : ℝ) * ‖u - x₀‖ + ‖F x₀‖ := by
    have hadd : F u = (F u - F x₀) + F x₀ := by abel
    calc ‖F u‖ = ‖(F u - F x₀) + F x₀‖ := by rw [← hadd]
      _ ≤ ‖F u - F x₀‖ + ‖F x₀‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * ‖u - x₀‖ + ‖F x₀‖ := by gcongr; exact hL.norm_sub_le u x₀
  have hF_memLp {u : Ω → E} (hum : AEStronglyMeasurable u μ) (hu2 : MemLp u 2 μ) :
      MemLp (fun ω ↦ F (u ω)) 2 μ := by
    have hG : MemLp (fun ω ↦ (L : ℝ) * (‖u ω‖ + ‖x₀‖) + ‖F x₀‖) 2 μ :=
      ((hu2.norm.add (memLp_const _)).const_mul (L : ℝ)).add (memLp_const _)
    refine hG.of_le (hL.continuous.comp_aestronglyMeasurable hum) (ae_of_all _ fun ω ↦ ?_)
    have hGnn : 0 ≤ (L : ℝ) * (‖u ω‖ + ‖x₀‖) + ‖F x₀‖ := by positivity
    rw [Real.norm_of_nonneg hGnn]
    calc ‖F (u ω)‖ ≤ (L : ℝ) * ‖u ω - x₀‖ + ‖F x₀‖ := hlip_bound (u ω)
      _ ≤ (L : ℝ) * (‖u ω‖ + ‖x₀‖) + ‖F x₀‖ := by gcongr; exact norm_sub_le _ _
  have hobj_int {u : Ω → E} (hum : AEStronglyMeasurable u μ) (hu2 : MemLp u 2 μ) :
      Integrable (fun ω ↦ f (u ω)) μ := by
    have hfc : Continuous f :=
      continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
    have hFu : MemLp (fun ω ↦ F (u ω)) 2 μ := hF_memLp hum hu2
    have hdom : MemLp (fun ω ↦ |f x₀| + ‖F x₀‖ * ‖u ω - x₀‖ +
        (3 * (L : ℝ) / 2) * ‖u ω - x₀‖ ^ 2) 1 μ := by
      have hud : MemLp (fun ω ↦ u ω - x₀) 2 μ := hu2.sub (memLp_const x₀)
      have h1 : Integrable (fun ω ↦ |f x₀| + ‖F x₀‖ * ‖u ω - x₀‖) μ :=
        (integrable_const _).add ((hud.norm.integrable one_le_two).const_mul _)
      have h2 : Integrable (fun ω ↦ (3 * (L : ℝ) / 2) * ‖u ω - x₀‖ ^ 2) μ :=
        hud.norm.integrable_sq.const_mul _
      exact (memLp_one_iff_integrable).mpr (h1.add h2)
    refine (memLp_one_iff_integrable).mp (hdom.of_le (hfc.comp_aestronglyMeasurable hum)
      (ae_of_all _ fun ω ↦ ?_))
    have hup := descentLemma convex_univ (mem_univ x₀) (mem_univ (u ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hlo := descentLemma convex_univ (mem_univ (u ω)) (mem_univ x₀)
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have h1 : f (u ω) - f x₀ ≤ ‖F x₀‖ * ‖u ω - x₀‖ + (L : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 := by
      linarith [real_inner_le_norm (F x₀) (u ω - x₀)]
    have h2 : f x₀ - f (u ω) ≤ (‖F x₀‖ + (L : ℝ) * ‖u ω - x₀‖) * ‖u ω - x₀‖ +
        (L : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 := by
      have hcs := real_inner_le_norm (F (u ω)) (x₀ - u ω)
      rw [norm_sub_rev x₀ (u ω)] at hcs hlo
      have hmul : ‖F (u ω)‖ * ‖u ω - x₀‖ ≤ (‖F x₀‖ + (L : ℝ) * ‖u ω - x₀‖) * ‖u ω - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hlip_bound (u ω)]) (norm_nonneg _)
      linarith
    have habs : |f (u ω)| ≤ |f x₀| + ‖F x₀‖ * ‖u ω - x₀‖ +
        (3 * (L : ℝ) / 2) * ‖u ω - x₀‖ ^ 2 := by
      have hhalf : (L : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 ≤ (3 * (L : ℝ) / 2) * ‖u ω - x₀‖ ^ 2 := by
        nlinarith [sq_nonneg ‖u ω - x₀‖, L.coe_nonneg]
      rw [abs_le]
      constructor
      · have := neg_le_abs (f x₀); linarith
      · have := le_abs_self (f x₀); linarith
    have hnn : 0 ≤ |f x₀| + ‖F x₀‖ * ‖u ω - x₀‖ + (3 * (L : ℝ) / 2) * ‖u ω - x₀‖ ^ 2 := by
      positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
    exact habs
  have hadapt : StronglyAdapted ℱ x := by
    intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      have hprev : StronglyMeasurable[ℱ (n + 1)] (x n) := ih.mono (ℱ.mono (Nat.le_succ n))
      have hFsm : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ F (x n ω)) :=
        hL.continuous.comp_stronglyMeasurable hprev
      exact hprev.sub ((hFsm.add (hgm n)).const_smul (η n))
  have hmemLp : ∀ n, MemLp (x n) 2 μ := by
    intro n
    induction n with
    | zero => exact memLp_const x₀
    | succ n ih =>
      have hsm : AEStronglyMeasurable (x (n + 1)) μ :=
        ((hadapt (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable
      have hG : MemLp (fun ω ↦ ‖x n ω‖ + |η n| * ((L : ℝ) * (‖x n ω‖ + ‖x₀‖) + ‖F x₀‖ +
          ‖g n ω‖)) 2 μ :=
        ih.norm.add (((((ih.norm.add (memLp_const _)).const_mul (L : ℝ)).add
          (memLp_const _)).add (hg2 n).norm).const_mul |η n|)
      refine hG.of_le hsm (ae_of_all _ fun ω ↦ ?_)
      have hGnn : 0 ≤ ‖x n ω‖ + |η n| * ((L : ℝ) * (‖x n ω‖ + ‖x₀‖) + ‖F x₀‖ + ‖g n ω‖) := by
        positivity
      rw [Real.norm_of_nonneg hGnn]
      dsimp only [x]
      rw [robbinsMonro_succ]
      calc ‖x n ω - η n • (F (x n ω) + g n ω)‖ ≤
          ‖x n ω‖ + |η n| * (‖F (x n ω)‖ + ‖g n ω‖) := by
            refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
        _ ≤ ‖x n ω‖ + |η n| * ((L : ℝ) * (‖x n ω‖ + ‖x₀‖) + ‖F x₀‖ + ‖g n ω‖) := by
            gcongr
            calc ‖F (x n ω)‖ ≤ (L : ℝ) * ‖x n ω - x₀‖ + ‖F x₀‖ := hlip_bound _
              _ ≤ (L : ℝ) * (‖x n ω‖ + ‖x₀‖) + ‖F x₀‖ := by gcongr; exact norm_sub_le _ _
  have hF_mem (n : ℕ) : MemLp (fun ω ↦ F (x n ω)) 2 μ :=
    hF_memLp ((hadapt n).mono (ℱ.le n)).aestronglyMeasurable (hmemLp n)
  have hinner {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  refine
    { adapted := hadapt
      memLp_two := hmemLp
      memLp_grad := hF_mem
      integrable_obj := fun n ↦ hobj_int ((hadapt n).mono (ℱ.le n)).aestronglyMeasurable
        (hmemLp n)
      integrable_grad_sq := fun n ↦ (hF_mem n).norm.integrable_sq
      integrable_noise_sq := fun n ↦ (hg2 n).norm.integrable_sq
      integrable_inner_grad_noise := fun n ↦ hinner (hF_mem n) (hg2 n)
      integrable_inner_sub_noise := fun p n ↦ hinner ((hmemLp n).sub (memLp_const p)) (hg2 n)
      integrable_dir_sq := fun n ↦ ((hF_mem n).add (hg2 n)).norm.integrable_sq
      integrable_dist_sq := fun p n ↦ ((hmemLp n).sub (memLp_const p)).norm.integrable_sq
      integrable_centerMass_obj := fun w T ↦ ?_ }
  · have hsum_sm : AEStronglyMeasurable
        (fun ω ↦ (range T).centerMass w (fun t ↦ x t ω)) μ := by
      simp only [centerMass]
      refine ((range T).stronglyMeasurable_fun_sum fun t _ ↦
        (((hadapt t).mono (ℱ.le t)).const_smul (w t))).const_smul _ |>.aestronglyMeasurable
    have hsum_mem : MemLp (fun ω ↦ (range T).centerMass w (fun t ↦ x t ω)) 2 μ := by
      convert ((memLp_finsetSum' (range T) fun t _ ↦ (hmemLp t).const_smul (w t)).const_smul
        ((∑ i ∈ range T, w i)⁻¹)) using 1
      ext ω
      simp [centerMass]
    exact hobj_int hsum_sm hsum_mem

/-- Conditional-expectation identities when `ξ` is conditionally centered given `ℱ`. -/
structure CenteredNoiseFacts (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : E → E)
    (η : ℕ → ℝ) (g ξ : ℕ → Ω → E) (x₀ : E) : Prop where
  /-- `⟪F (x n), ξ n⟫` has zero conditional expectation given `ℱ n`. -/
  condExp_inner_grad_noise :
    ∀ n, μ[fun ω ↦ ⟪F (robbinsMonro F η g (fun _ ↦ x₀) n ω), ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0
  /-- `⟪x n - p, ξ n⟫` has zero conditional expectation given `ℱ n`. -/
  condExp_inner_sub_noise :
    ∀ p n, μ[fun ω ↦ ⟪robbinsMonro F η g (fun _ ↦ x₀) n ω - p, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0
  /-- `⟪F (x n), ξ n⟫` has zero expectation. -/
  integral_inner_grad_noise :
    ∀ n, ∫ ω, ⟪F (robbinsMonro F η g (fun _ ↦ x₀) n ω), ξ n ω⟫_ℝ ∂μ = 0
  /-- `⟪x n - p, ξ n⟫` has zero expectation. -/
  integral_inner_sub_noise :
    ∀ p n, ∫ ω, ⟪robbinsMonro F η g (fun _ ↦ x₀) n ω - p, ξ n ω⟫_ℝ ∂μ = 0
  /-- Orthogonal decomposition of `∫ ‖F (x n) + ξ n‖²` under centered `ξ`. -/
  integral_grad_add_noise_sq :
    ∀ n, ∫ ω, ‖F (robbinsMonro F η g (fun _ ↦ x₀) n ω) + ξ n ω‖ ^ 2 ∂μ =
      (∫ ω, ‖F (robbinsMonro F η g (fun _ ↦ x₀) n ω)‖ ^ 2 ∂μ) +
        ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ

attribute [nolint provenance taxonomy]
  CenteredNoiseFacts.condExp_inner_grad_noise CenteredNoiseFacts.condExp_inner_sub_noise
  CenteredNoiseFacts.integral_inner_grad_noise CenteredNoiseFacts.integral_inner_sub_noise
  CenteredNoiseFacts.integral_grad_add_noise_sq

/-- Derive conditional-expectation centering identities for pairings with `ξ`. -/
@[nolint provenance taxonomy]
theorem mkCenteredNoiseFacts [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {F : E → E} {L : NNReal}
    (hL : LipschitzWith L F) (η : ℕ → ℝ) (g ξ : ℕ → Ω → E) (x₀ : E)
    (hfacts : SGDFacts μ ℱ f F η g x₀)
    (hξ2 : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0) :
    CenteredNoiseFacts μ ℱ F η g ξ x₀ := by
  let x := robbinsMonro F η g (fun _ ↦ x₀)
  have hinner {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  have hce_zero {u : Ω → E} (n : ℕ) (hum : StronglyMeasurable[ℱ n] u)
      (hint : Integrable (fun ω ↦ ⟪u ω, ξ n ω⟫_ℝ) μ) :
      μ[fun ω ↦ ⟪u ω, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hint
      ((hξ2 n).integrable one_le_two)
    filter_upwards [hpull, hmean n] with ω h1 h2
    change μ[fun ω ↦ ⟪u ω, ξ n ω⟫_ℝ | ℱ n] ω = _ at h1
    change μ[ξ n | ℱ n] ω = 0 at h2
    rw [h1, h2, map_zero, Pi.zero_apply]
  have hce_grad (n : ℕ) : μ[fun ω ↦ ⟪F (x n ω), ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 :=
    hce_zero n (hL.continuous.comp_stronglyMeasurable (hfacts.adapted n))
      (hinner (hfacts.memLp_grad n) (hξ2 n))
  have hce_sub (p : E) (n : ℕ) : μ[fun ω ↦ ⟪x n ω - p, ξ n ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 :=
    hce_zero n ((hfacts.adapted n).sub stronglyMeasurable_const)
      (hinner ((hfacts.memLp_two n).sub (memLp_const p)) (hξ2 n))
  have hce_grad_zero (n : ℕ) : ∫ ω, ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le n), integral_congr_ae (hce_grad n)]; simp
  refine
    { condExp_inner_grad_noise := hce_grad
      condExp_inner_sub_noise := hce_sub
      integral_inner_grad_noise := hce_grad_zero
      integral_inner_sub_noise := fun p n ↦ by
        rw [← integral_condExp (ℱ.le n), integral_congr_ae (hce_sub p n)]; simp
      integral_grad_add_noise_sq := fun n ↦ ?_ }
  have h1 := hfacts.integrable_grad_sq n
  have h2 := hinner (hfacts.memLp_grad n) (hξ2 n)
  have h3 := (hξ2 n).norm.integrable_sq
  have hpt : (fun ω ↦ ‖F (x n ω) + ξ n ω‖ ^ 2) = fun ω ↦
      (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) + ‖ξ n ω‖ ^ 2 :=
    funext fun ω ↦ norm_add_sq_real _ _
  calc ∫ ω, ‖F (x n ω) + ξ n ω‖ ^ 2 ∂μ
      = ∫ ω, (‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ) + ‖ξ n ω‖ ^ 2 ∂μ := by rw [hpt]
    _ = (∫ ω, ‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ :=
        integral_add (h1.add (h2.const_mul 2)) h3
    _ = (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + (∫ ω, 2 * ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by rw [integral_add h1 (h2.const_mul 2)]
    _ = (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, hce_grad_zero n, mul_zero, add_zero]

end OptimizationDynamics.StochasticOptimization
