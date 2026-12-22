/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Process.Adapted
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Stochastic compositional gradient descent (SCGD)

Two-timescale stochastic compositional gradient descent [wang2017] for nested optimization
problems
`min_{x ∈ E₁} Φ(x) := f (g x)`
on **arbitrary real Hilbert spaces** `E₁` and `E₂` (no finite-dimension hypothesis), where
`g : E₁ → E₂` represents an inner expectation `E_η[g_η(x)]` and `f : E₂ → ℝ` represents an outer
expectation `E_ξ[f_ξ(y)]`.

The coupled SCGD iteration tracks the inner value `g (x n)` via a moving average `y n` with
step size `β n`, and updates `x n` with step size `α n` along a stochastic estimate of the
compositional gradient `G (x n) (y n) := (Dg (x n)).adjoint (∇f (y n))`:

* `x (n + 1) = x n - α n • (G (x n) (y n) + ξ n)`,
* `y (n + 1) = (1 - β n) • y n + β n • (g (x n) + ζ n)`.

## Main results

* `scgd_smooth_composition_lipschitz`: exact Hilbert-space chain rule and smoothness constant
  for `Φ = f ∘ g`.
* `scgd_tracking_error_one_step_le`: Wang–Fang–Liu one-step mean-square tracking error recursion
  for `E[‖y n - g (x n)‖²]`.
* `scgd_nonconvex_expected_gradient_sq_le` and
  `scgd_nonconvex_inv_fourth_root_expected_gradient_sq_le`: coupled Lyapunov recursion
  yielding `O(T^{-1/4})` average expected squared gradient norm for smooth nonconvex
  compositions.
* `scgd_convex_ergodic_expected_objective_gap_le` and
  `scgd_convex_inv_fourth_root_expected_objective_gap_le`: `O(T^{-1/4})` ergodic objective gap
  for smooth convex compositions with bounded iterates.
* `scgd_strongly_convex_const_step_mean_square_le` and
  `scgd_strongly_convex_diminishing_mean_square_le`: coupled Lyapunov mean-square contraction
  and `O(1/T)` rate for smooth strongly convex compositions.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

variable {E₁ E₂ Ω : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-! ### 1. Iteration and chain-rule smoothness -/

/-- Two-timescale stochastic compositional gradient descent (SCGD) iterates `(x n, y n)` on
real Hilbert spaces `E₁` and `E₂`. -/
@[expose]
def scgd (g : E₁ → E₂) (G : E₁ → E₂ → E₁) (α β : ℕ → ℝ)
    (ζ : ℕ → Ω → E₂) (ξ : ℕ → Ω → E₁) (x₀ : E₁) (y₀ : E₂) : ℕ → Ω → E₁ × E₂
  | 0 => fun _ ↦ (x₀, y₀)
  | n + 1 => fun ω ↦
      let p := scgd g G α β ζ ξ x₀ y₀ n ω
      (p.1 - α n • (G p.1 p.2 + ξ n ω),
       (1 - β n) • p.2 + β n • (g p.1 + ζ n ω))

omit [CompleteSpace E₁] [CompleteSpace E₂] in
@[simp, nolint provenance taxonomy]
theorem scgd_zero (g : E₁ → E₂) (G : E₁ → E₂ → E₁) (α β : ℕ → ℝ)
    (ζ : ℕ → Ω → E₂) (ξ : ℕ → Ω → E₁) (x₀ : E₁) (y₀ : E₂) (ω : Ω) :
    scgd g G α β ζ ξ x₀ y₀ 0 ω = (x₀, y₀) := rfl

omit [CompleteSpace E₁] [CompleteSpace E₂] in
@[nolint provenance taxonomy]
theorem scgd_succ (g : E₁ → E₂) (G : E₁ → E₂ → E₁) (α β : ℕ → ℝ)
    (ζ : ℕ → Ω → E₂) (ξ : ℕ → Ω → E₁) (x₀ : E₁) (y₀ : E₂) (n : ℕ) (ω : Ω) :
    scgd g G α β ζ ξ x₀ y₀ (n + 1) ω =
      ((scgd g G α β ζ ξ x₀ y₀ n ω).1 -
        α n • (G (scgd g G α β ζ ξ x₀ y₀ n ω).1 (scgd g G α β ζ ξ x₀ y₀ n ω).2 + ξ n ω),
       (1 - β n) • (scgd g G α β ζ ξ x₀ y₀ n ω).2 +
        β n • (g (scgd g G α β ζ ξ x₀ y₀ n ω).1 + ζ n ω)) := rfl

/-- **Hilbert-space chain rule and smoothness of compositions.** If `g : E₁ → E₂` has Fréchet
derivative `Dg x` with `‖Dg x‖ ≤ Cg` and `Lg`-Lipschitz `Dg`, and `f : E₂ → ℝ` has gradient
`∇f` with `‖∇f y‖ ≤ Cf` and `Lf`-Lipschitz `∇f`, then `Φ(x) = f(g(x))` has gradient
`∇Φ(x) = (Dg x).adjoint (∇f (g x))`, which is `(Cg² * Lf + Lg * Cf)`-Lipschitz, and the
inexact compositional gradient `G x y := (Dg x).adjoint (∇f y)` has bias at most
`Cg * Lf * ‖y - g x‖`. -/
@[nolint provenance taxonomy]
theorem scgd_smooth_composition_lipschitz
    {g : E₁ → E₂} {Dg : E₁ → E₁ →L[ℝ] E₂} {f : E₂ → ℝ} {gradf : E₂ → E₂}
    {Cg Cf : ℝ} {Lg Lf : NNReal} (hCg : 0 ≤ Cg) (_hCf : 0 ≤ Cf)
    (hDg : ∀ x, HasFDerivAt g (Dg x) x)
    (hDg_bnd : ∀ x, ‖Dg x‖ ≤ Cg)
    (hDg_lip : LipschitzWith Lg Dg)
    (hf : ∀ y, HasFDerivAt f (innerSL ℝ (gradf y)) y)
    (hgradf_bnd : ∀ y, ‖gradf y‖ ≤ Cf)
    (hgradf_lip : LipschitzWith Lf gradf) :
    let G : E₁ → E₂ → E₁ := fun x y ↦ (Dg x).adjoint (gradf y)
    (∀ x, HasFDerivAt (fun x ↦ f (g x)) (innerSL ℝ (G x (g x))) x) ∧
    (∀ x y, ‖G x y - G x (g x)‖ ≤ Cg * (Lf : ℝ) * ‖y - g x‖) ∧
    (∀ x₁ x₂, ‖G x₁ (g x₁) - G x₂ (g x₂)‖ ≤
      (Cg ^ 2 * (Lf : ℝ) + (Lg : ℝ) * Cf) * ‖x₁ - x₂‖) := by
  intro G
  have hAdj_norm (x : E₁) : ‖(Dg x).adjoint‖ ≤ Cg := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hDg_bnd x
  have hAdj_sub (x₁ x₂ : E₁) : ‖(Dg x₁).adjoint - (Dg x₂).adjoint‖ ≤ (Lg : ℝ) * ‖x₁ - x₂‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    exact hDg_lip.norm_sub_le x₁ x₂
  have hg_lip (x₁ x₂ : E₁) : ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hDg x).hasFDerivWithinAt) (fun x _ ↦ hDg_bnd x)
      convex_univ (mem_univ x₂) (mem_univ x₁)
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hc := (hf (g x)).comp x (hDg x)
    refine hc.congr_fderiv ?_
    ext v
    simp [G, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  · calc ‖(Dg x).adjoint (gradf y) - (Dg x).adjoint (gradf (g x))‖
        = ‖(Dg x).adjoint (gradf y - gradf (g x))‖ := by rw [← map_sub]
      _ ≤ ‖(Dg x).adjoint‖ * ‖gradf y - gradf (g x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cg * ((Lf : ℝ) * ‖y - g x‖) :=
            mul_le_mul (hAdj_norm x) (hgradf_lip.norm_sub_le y (g x)) (norm_nonneg _) hCg
      _ = Cg * (Lf : ℝ) * ‖y - g x‖ := by ring
  · have hsplit : G x₁ (g x₁) - G x₂ (g x₂) =
        (Dg x₁).adjoint (gradf (g x₁) - gradf (g x₂)) +
          ((Dg x₁).adjoint - (Dg x₂).adjoint) (gradf (g x₂)) := by
      simp [G, map_sub, sub_apply]
    rw [hsplit]
    calc ‖(Dg x₁).adjoint (gradf (g x₁) - gradf (g x₂)) +
            ((Dg x₁).adjoint - (Dg x₂).adjoint) (gradf (g x₂))‖
        ≤ ‖(Dg x₁).adjoint (gradf (g x₁) - gradf (g x₂))‖ +
            ‖((Dg x₁).adjoint - (Dg x₂).adjoint) (gradf (g x₂))‖ := norm_add_le _ _
      _ ≤ ‖(Dg x₁).adjoint‖ * ‖gradf (g x₁) - gradf (g x₂)‖ +
            ‖(Dg x₁).adjoint - (Dg x₂).adjoint‖ * ‖gradf (g x₂)‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ Cg * ((Lf : ℝ) * ‖g x₁ - g x₂‖) + ((Lg : ℝ) * ‖x₁ - x₂‖) * Cf := by
            gcongr
            · exact hAdj_norm x₁
            · exact hgradf_lip.norm_sub_le (g x₁) (g x₂)
            · exact hAdj_sub x₁ x₂
            · exact hgradf_bnd (g x₂)
      _ ≤ Cg * ((Lf : ℝ) * (Cg * ‖x₁ - x₂‖)) + ((Lg : ℝ) * ‖x₁ - x₂‖) * Cf := by
            gcongr
            exact hg_lip x₁ x₂
      _ = (Cg ^ 2 * (Lf : ℝ) + (Lg : ℝ) * Cf) * ‖x₁ - x₂‖ := by ring

/-! ### 2. Shared regularity and integrability helpers -/

/-- Inner-product integrability of two `L²` random vectors. -/
@[nolint provenance taxonomy]
theorem scgd_integrable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

/-- Zero expectation of the inner product of an `ℱ n`-measurable `L²` vector with
conditionally centered `L²` noise. -/
@[nolint provenance taxonomy]
theorem scgd_condExp_inner_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {u ξ : Ω → E} (n : ℕ) (hum : StronglyMeasurable[ℱ n] u) (hu2 : MemLp u 2 μ)
    (hξ2 : MemLp ξ 2 μ) (hmean : μ[ξ | ℱ n] =ᵐ[μ] 0) :
    ∫ ω, ⟪u ω, ξ ω⟫_ℝ ∂μ = 0 := by
  have hint := scgd_integrable_inner hu2 hξ2
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hint
    (hξ2.integrable one_le_two)
  have hce : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hmean] with ω h1 h2
    change μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | ℱ n] ω = _ at h1
    change μ[ξ | ℱ n] ω = 0 at h2
    rw [h1, h2, map_zero, Pi.zero_apply]
  rw [← integral_condExp (ℱ.le n), integral_congr_ae hce]; simp

/-- Expectation upper bound from an almost-everywhere conditional expectation bound. -/
@[nolint provenance taxonomy]
theorem scgd_integral_le_of_condExp_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {φ : Ω → ℝ} {c : ℝ} {n : ℕ}
    (h : μ[φ | ℱ n] ≤ᵐ[μ] fun _ ↦ c) :
    ∫ ω, φ ω ∂μ ≤ c := by
  have h1 : ∫ ω, φ ω ∂μ ≤ ∫ _ω, c ∂μ := by
    rw [← integral_condExp (ℱ.le n)]
    exact integral_mono_ae integrable_condExp (integrable_const c) h
  simpa only [integral_const, probReal_univ, one_smul] using h1

/-- Adaptedness, `L²`, and objective-integrability bundle for SCGD iterates. -/
structure SCGDFacts {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (Φ : E₁ → ℝ) (g : E₁ → E₂) (G : E₁ → E₂ → E₁) (α β : ℕ → ℝ)
    (ζ : ℕ → Ω → E₂) (ξ : ℕ → Ω → E₁) (x₀ : E₁) (y₀ : E₂) : Prop where
  /-- Primal iterates are adapted. -/
  adapted_x : StronglyAdapted ℱ (fun n ω ↦ (scgd g G α β ζ ξ x₀ y₀ n ω).1)
  /-- Tracking iterates are adapted. -/
  adapted_y : StronglyAdapted ℱ (fun n ω ↦ (scgd g G α β ζ ξ x₀ y₀ n ω).2)
  /-- Primal iterates lie in `L²`. -/
  memLp_x : ∀ n, MemLp (fun ω ↦ (scgd g G α β ζ ξ x₀ y₀ n ω).1) 2 μ
  /-- Tracking iterates lie in `L²`. -/
  memLp_y : ∀ n, MemLp (fun ω ↦ (scgd g G α β ζ ξ x₀ y₀ n ω).2) 2 μ
  /-- Inner map values lie in `L²`. -/
  memLp_gx : ∀ n, MemLp (fun ω ↦ g (scgd g G α β ζ ξ x₀ y₀ n ω).1) 2 μ
  /-- Exact compositional gradients lie in `L²`. -/
  memLp_grad : ∀ n, MemLp (fun ω ↦
    G (scgd g G α β ζ ξ x₀ y₀ n ω).1 (g (scgd g G α β ζ ξ x₀ y₀ n ω).1)) 2 μ
  /-- Biased compositional gradients lie in `L²`. -/
  memLp_G : ∀ n, MemLp (fun ω ↦
    G (scgd g G α β ζ ξ x₀ y₀ n ω).1 (scgd g G α β ζ ξ x₀ y₀ n ω).2) 2 μ
  /-- Compositional objective values are integrable. -/
  integrable_obj : ∀ n, Integrable (fun ω ↦ Φ (scgd g G α β ζ ξ x₀ y₀ n ω).1) μ
  /-- Weighted averages of iterates have integrable objective values. -/
  integrable_centerMass_obj : ∀ (w : ℕ → ℝ) (T : ℕ),
    Integrable (fun ω ↦
      Φ ((range T).centerMass w (fun t ↦ (scgd g G α β ζ ξ x₀ y₀ t ω).1))) μ

attribute [nolint provenance taxonomy]
  SCGDFacts.adapted_x SCGDFacts.adapted_y SCGDFacts.memLp_x SCGDFacts.memLp_y
  SCGDFacts.memLp_gx SCGDFacts.memLp_grad SCGDFacts.memLp_G
  SCGDFacts.integrable_obj SCGDFacts.integrable_centerMass_obj

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Construct `SCGDFacts` from smoothness, Lipschitzness, and `L²` noise. -/
@[nolint provenance taxonomy]
theorem mkSCGDFacts {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    (α β : ℕ → ℝ) (ζ : ℕ → Ω → E₂) (ξ : ℕ → Ω → E₁) (x₀ : E₁) (y₀ : E₂)
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ) :
    SCGDFacts μ ℱ Φ g G α β ζ ξ x₀ y₀ := by
  let p := scgd g G α β ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun n ω ↦ (p n ω).1
  let y : ℕ → Ω → E₂ := fun n ω ↦ (p n ω).2
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Cg, hCg⟩) fun a b ↦ by
      change dist (g a) (g b) ≤ Cg * dist a b
      simpa [dist_eq_norm] using hg_lip a b).continuous
  have hadapt : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧ StronglyMeasurable[ℱ n] (y n) := by
    intro n
    induction n with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ n ih =>
      have hx' := ih.1.mono (ℱ.mono (Nat.le_succ n))
      have hy' := ih.2.mono (ℱ.mono (Nat.le_succ n))
      have hGsm : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ G (x n ω) (y n ω)) :=
        hG_cont.comp_stronglyMeasurable (hx'.prodMk hy')
      have hgsm : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ g (x n ω)) :=
        hg_cont.comp_stronglyMeasurable hx'
      exact ⟨hx'.sub ((hGsm.add (hξm n)).const_smul (α n)),
        (hy'.const_smul (1 - β n)).add ((hgsm.add (hζm n)).const_smul (β n))⟩
  have hgrad_bnd (u : E₁) : ‖G u (g u)‖ ≤ (LΦ : ℝ) * ‖u - x₀‖ + ‖G x₀ (g x₀)‖ := by
    have := hLΦ.norm_sub_le u x₀
    have htri : ‖G u (g u)‖ ≤ ‖G u (g u) - G x₀ (g x₀)‖ + ‖G x₀ (g x₀)‖ := by
      have := norm_add_le (G u (g u) - G x₀ (g x₀)) (G x₀ (g x₀)); simpa using this
    linarith
  have hg_bnd (u : E₁) : ‖g u‖ ≤ Cg * ‖u - x₀‖ + ‖g x₀‖ := by
    have := hg_lip u x₀
    have htri : ‖g u‖ ≤ ‖g u - g x₀‖ + ‖g x₀‖ := by
      have := norm_add_le (g u - g x₀) (g x₀); simpa using this
    linarith
  have hG_bnd (u : E₁) (v : E₂) :
      ‖G u v‖ ≤ (LΦ : ℝ) * ‖u - x₀‖ + ‖G x₀ (g x₀)‖ +
        Kb * (‖v‖ + Cg * ‖u - x₀‖ + ‖g x₀‖) := by
    have h1 := hG_bias u v
    have htri : ‖G u v‖ ≤ ‖G u (g u)‖ + ‖G u v - G u (g u)‖ := by
      have := norm_add_le (G u (g u)) (G u v - G u (g u)); simpa using this
    have hv : ‖v - g u‖ ≤ ‖v‖ + ‖g u‖ := norm_sub_le _ _
    have hgu := hg_bnd u
    have := mul_le_mul_of_nonneg_left (hv.trans (by linarith : ‖v‖ + ‖g u‖ ≤
      ‖v‖ + Cg * ‖u - x₀‖ + ‖g x₀‖)) hKb
    linarith [hgrad_bnd u]
  have hmemLp : ∀ n, MemLp (x n) 2 μ ∧ MemLp (y n) 2 μ := by
    intro n
    induction n with
    | zero => exact ⟨memLp_const x₀, memLp_const y₀⟩
    | succ n ih =>
      have hx_sm : AEStronglyMeasurable (x (n + 1)) μ :=
        ((hadapt (n + 1)).1.mono (ℱ.le (n + 1))).aestronglyMeasurable
      have hy_sm : AEStronglyMeasurable (y (n + 1)) μ :=
        ((hadapt (n + 1)).2.mono (ℱ.le (n + 1))).aestronglyMeasurable
      have hu_sub : MemLp (fun ω ↦ x n ω - x₀) 2 μ := ih.1.sub (memLp_const x₀)
      have hx_dom : MemLp (fun ω ↦ ‖x n ω‖ + |α n| *
          ((LΦ : ℝ) * ‖x n ω - x₀‖ + ‖G x₀ (g x₀)‖ +
            Kb * (‖y n ω‖ + Cg * ‖x n ω - x₀‖ + ‖g x₀‖) + ‖ξ n ω‖)) 2 μ :=
        ih.1.norm.add ((((((hu_sub.norm.const_mul (LΦ : ℝ)).add (memLp_const _)).add
          (((ih.2.norm.add (hu_sub.norm.const_mul Cg)).add (memLp_const _)).const_mul Kb)).add
          (hξ2 n).norm)).const_mul |α n|)
      have hy_dom : MemLp (fun ω ↦ |1 - β n| * ‖y n ω‖ + |β n| *
          (Cg * ‖x n ω - x₀‖ + ‖g x₀‖ + ‖ζ n ω‖)) 2 μ :=
        (ih.2.norm.const_mul |1 - β n|).add
          ((((hu_sub.norm.const_mul Cg).add (memLp_const _)).add (hζ2 n).norm).const_mul |β n|)
      refine ⟨hx_dom.of_le hx_sm (ae_of_all _ fun ω ↦ ?_),
        hy_dom.of_le hy_sm (ae_of_all _ fun ω ↦ ?_)⟩
      · rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [x, p]; rw [scgd_succ]
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add_left (hG_bnd _ _) _)) (abs_nonneg _)
      · rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [y, p]; rw [scgd_succ]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add_left (hg_bnd _) _)) (abs_nonneg _)
  have hobj_int {u : Ω → E₁} (hum : AEStronglyMeasurable u μ) (hu2 : MemLp u 2 μ) :
      Integrable (fun ω ↦ Φ (u ω)) μ := by
    have hfc : Continuous Φ := continuous_iff_continuousAt.mpr fun z ↦ (hΦ z).continuousAt
    have hud : MemLp (fun ω ↦ u ω - x₀) 2 μ := hu2.sub (memLp_const x₀)
    have hdom : Integrable (fun ω ↦ |Φ x₀| + ‖G x₀ (g x₀)‖ * ‖u ω - x₀‖ +
        (3 * (LΦ : ℝ) / 2) * ‖u ω - x₀‖ ^ 2) μ :=
      ((integrable_const _).add ((hud.norm.integrable one_le_two).const_mul _)).add
        (hud.norm.integrable_sq.const_mul _)
    refine hdom.mono' (hfc.comp_aestronglyMeasurable hum) (ae_of_all _ fun ω ↦ ?_)
    have hup := descentLemma convex_univ (mem_univ x₀) (mem_univ (u ω))
      (fun z _ ↦ hΦ z) hLΦ.lipschitzOnWith
    have hneg := descentLemma convex_univ (mem_univ x₀) (mem_univ (u ω))
      (f := -Φ) (F := fun z ↦ -G z (g z))
      (fun z _ ↦ by rw [map_neg]; exact (hΦ z).neg) hLΦ.neg.lipschitzOnWith
    have h1 : Φ (u ω) - Φ x₀ ≤ ‖G x₀ (g x₀)‖ * ‖u ω - x₀‖ + (LΦ : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 := by
      linarith [real_inner_le_norm (G x₀ (g x₀)) (u ω - x₀)]
    have h2 : Φ x₀ - Φ (u ω) ≤ ‖G x₀ (g x₀)‖ * ‖u ω - x₀‖ + (LΦ : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 := by
      have hneg' : -Φ (u ω) ≤ -Φ x₀ + ⟪-G x₀ (g x₀), u ω - x₀⟫_ℝ +
          (LΦ : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 := by
        simpa only [Pi.neg_apply] using hneg
      rw [inner_neg_left] at hneg'
      have hcs : -⟪G x₀ (g x₀), u ω - x₀⟫_ℝ ≤ ‖G x₀ (g x₀)‖ * ‖u ω - x₀‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have hhalf : (LΦ : ℝ) * ‖u ω - x₀‖ ^ 2 / 2 ≤ (3 * (LΦ : ℝ) / 2) * ‖u ω - x₀‖ ^ 2 := by
      nlinarith [sq_nonneg ‖u ω - x₀‖, LΦ.coe_nonneg]
    constructor <;> linarith [neg_le_abs (Φ x₀), le_abs_self (Φ x₀)]
  refine
    { adapted_x := fun n ↦ (hadapt n).1
      adapted_y := fun n ↦ (hadapt n).2
      memLp_x := fun n ↦ (hmemLp n).1
      memLp_y := fun n ↦ (hmemLp n).2
      memLp_gx := fun n ↦ ?_
      memLp_grad := fun n ↦ ?_
      memLp_G := fun n ↦ ?_
      integrable_obj := fun n ↦
        hobj_int ((hadapt n).1.mono (ℱ.le n)).aestronglyMeasurable (hmemLp n).1
      integrable_centerMass_obj := fun w T ↦ ?_ }
  · have hsm : AEStronglyMeasurable (fun ω ↦ g (x n ω)) μ :=
      (hg_cont.comp_stronglyMeasurable ((hadapt n).1.mono (ℱ.le n))).aestronglyMeasurable
    have hdom : MemLp (fun ω ↦ Cg * ‖x n ω - x₀‖ + ‖g x₀‖) 2 μ :=
      (((hmemLp n).1.sub (memLp_const x₀)).norm.const_mul Cg).add (memLp_const _)
    exact hdom.of_le hsm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hg_bnd _)
  · have hsm : AEStronglyMeasurable (fun ω ↦ G (x n ω) (g (x n ω))) μ :=
      (hLΦ.continuous.comp_stronglyMeasurable
        ((hadapt n).1.mono (ℱ.le n))).aestronglyMeasurable
    have hdom : MemLp (fun ω ↦ (LΦ : ℝ) * ‖x n ω - x₀‖ + ‖G x₀ (g x₀)‖) 2 μ :=
      (((hmemLp n).1.sub (memLp_const x₀)).norm.const_mul (LΦ : ℝ)).add (memLp_const _)
    exact hdom.of_le hsm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hgrad_bnd _)
  · have hsm : AEStronglyMeasurable (fun ω ↦ G (x n ω) (y n ω)) μ :=
      (hG_cont.comp_stronglyMeasurable
        (((hadapt n).1.mono (ℱ.le n)).prodMk ((hadapt n).2.mono (ℱ.le n)))).aestronglyMeasurable
    have hu_sub := (hmemLp n).1.sub (memLp_const x₀)
    have hdom : MemLp (fun ω ↦ (LΦ : ℝ) * ‖x n ω - x₀‖ + ‖G x₀ (g x₀)‖ +
        Kb * (‖y n ω‖ + Cg * ‖x n ω - x₀‖ + ‖g x₀‖)) 2 μ :=
      ((hu_sub.norm.const_mul (LΦ : ℝ)).add (memLp_const _)).add
        ((((hmemLp n).2.norm.add (hu_sub.norm.const_mul Cg)).add (memLp_const _)).const_mul Kb)
    exact hdom.of_le hsm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hG_bnd _ _)
  · have hsum_sm : AEStronglyMeasurable
        (fun ω ↦ (range T).centerMass w (fun t ↦ x t ω)) μ := by
      simp only [centerMass]
      exact ((range T).stronglyMeasurable_fun_sum fun t _ ↦
        (((hadapt t).1.mono (ℱ.le t)).const_smul (w t))).const_smul _ |>.aestronglyMeasurable
    have hsum_mem : MemLp (fun ω ↦ (range T).centerMass w (fun t ↦ x t ω)) 2 μ := by
      convert ((memLp_finsetSum' (range T) fun t _ ↦ (hmemLp t).1.const_smul (w t)).const_smul
        ((∑ i ∈ range T, w i)⁻¹)) using 1
      ext ω; simp [centerMass]
    exact hobj_int hsum_sm hsum_mem

/-! ### 3. One-step tracking error and descent inequalities -/

/-- **One-step tracking-error recursion for SCGD.** On arbitrary real Hilbert spaces `E₁, E₂`,
if `g` is `Cg`-Lipschitz, `0 ≤ α n`, `0 < β n ≤ 1`, and the inner/outer noises `ζ n, ξ n` are
conditionally centered given `ℱ n` with conditional second moments bounded by `Vg` and `Vf`, then
`E[‖y_{n+1} - g(x_{n+1})‖²] ≤ (1 - β_n) E[‖y_n - g(x_n)‖²] + (2 Cg² α_n² / β_n) (E[‖G(x_n, y_n)‖²]
+ Vf) + 2 β_n² Vg`. This differs from [wang2017], Lemma 2, by holding on arbitrary real Hilbert
spaces without independence between inner and outer noises. -/
@[main_result, cite wang2017 "Lemma 2, tracking error recursion" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "E[e_{n+1}] ≤ (1 - β_n) E[e_n] + (2 Cg² α_n² / β_n)(E[‖G_n‖²] + Vf) + 2 β_n² Vg")]
theorem scgd_tracking_error_one_step_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α β : ℕ → ℝ} {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (n : ℕ) (hβ0 : 0 < β n) (hβ1 : β n ≤ 1) :
    let p := scgd g G α β ζ ξ x₀ y₀
    (∫ ω, ‖(p (n + 1) ω).2 - g (p (n + 1) ω).1‖ ^ 2 ∂μ) ≤
      (1 - β n) * (∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ) +
        (2 * Cg ^ 2 * α n ^ 2 / β n) *
          ((∫ ω, ‖G (p n ω).1 (p n ω).2‖ ^ 2 ∂μ) + Vf) +
        2 * β n ^ 2 * Vg := by
  let p := scgd g G α β ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun k ω ↦ (p k ω).1
  let y : ℕ → Ω → E₂ := fun k ω ↦ (p k ω).2
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Cg, hCg⟩) fun a b ↦ by
      change dist (g a) (g b) ≤ Cg * dist a b
      simpa [dist_eq_norm] using hg_lip a b).continuous
  have hfacts := mkSCGDFacts hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias α β ζ ξ x₀ y₀
    hζm hζ2 hξm hξ2
  let e : Ω → E₂ := fun ω ↦ y n ω - g (x n ω)
  let u : Ω → E₂ := fun ω ↦ (1 - β n) • e ω + β n • ζ n ω
  let v : Ω → E₂ := fun ω ↦ g (x n ω) - g (x (n + 1) ω)
  have he_m : StronglyMeasurable[ℱ n] e :=
    (hfacts.adapted_y n).sub (hg_cont.comp_stronglyMeasurable (hfacts.adapted_x n))
  have he2 : MemLp e 2 μ := (hfacts.memLp_y n).sub (hfacts.memLp_gx n)
  have hG_m : StronglyMeasurable[ℱ n] (fun ω ↦ G (x n ω) (y n ω)) :=
    hG_cont.comp_stronglyMeasurable ((hfacts.adapted_x n).prodMk (hfacts.adapted_y n))
  have hu2 : MemLp u 2 μ := (he2.const_smul (1 - β n)).add ((hζ2 n).const_smul (β n))
  have hv2 : MemLp v 2 μ := (hfacts.memLp_gx n).sub (hfacts.memLp_gx (n + 1))
  have hsplit (ω : Ω) : y (n + 1) ω - g (x (n + 1) ω) = u ω + v ω := by
    have hy1 : y (n + 1) ω = (1 - β n) • y n ω + β n • (g (x n ω) + ζ n ω) := rfl
    rw [hy1]; dsimp only [u, v, e]; module
  have hyoung (ω : Ω) : ‖u ω + v ω‖ ^ 2 ≤
      (1 + β n) * ‖u ω‖ ^ 2 + (1 + (β n)⁻¹) * ‖v ω‖ ^ 2 := by
    have hcs := real_inner_le_norm (u ω) (v ω)
    rw [norm_add_sq_real]
    have hsq : 0 ≤ (Real.sqrt (β n) * ‖u ω‖ - (Real.sqrt (β n))⁻¹ * ‖v ω‖) ^ 2 := sq_nonneg _
    have hsr : Real.sqrt (β n) ^ 2 = β n := Real.sq_sqrt hβ0.le
    have hinv : (Real.sqrt (β n))⁻¹ ^ 2 = (β n)⁻¹ := by rw [inv_pow, hsr]
    have hcan : Real.sqrt (β n) * (Real.sqrt (β n))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hβ0).ne'
    have h2uv : 2 * ‖u ω‖ * ‖v ω‖ ≤ β n * ‖u ω‖ ^ 2 + (β n)⁻¹ * ‖v ω‖ ^ 2 := by
      have hexp : (Real.sqrt (β n) * ‖u ω‖ - (Real.sqrt (β n))⁻¹ * ‖v ω‖) ^ 2 =
          β n * ‖u ω‖ ^ 2 - 2 * ‖u ω‖ * ‖v ω‖ + (β n)⁻¹ * ‖v ω‖ ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, hsr, hinv]
        calc _ = β n * ‖u ω‖ ^ 2 -
                2 * (Real.sqrt (β n) * (Real.sqrt (β n))⁻¹) * (‖u ω‖ * ‖v ω‖) +
                (β n)⁻¹ * ‖v ω‖ ^ 2 := by ring
          _ = _ := by rw [hcan]; ring
      linarith
    linarith
  have hv_le (ω : Ω) : ‖v ω‖ ^ 2 ≤
      Cg ^ 2 * α n ^ 2 * ‖G (x n ω) (y n ω) + ξ n ω‖ ^ 2 := by
    have hl := hg_lip (x n ω) (x (n + 1) ω)
    have hdiff : x n ω - x (n + 1) ω = α n • (G (x n ω) (y n ω) + ξ n ω) := by
      have hx1 : x (n + 1) ω = x n ω - α n • (G (x n ω) (y n ω) + ξ n ω) := rfl
      rw [hx1]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hl
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
    simpa [mul_pow, sq_abs, mul_assoc] using hsq
  have hmono : (∫ ω, ‖y (n + 1) ω - g (x (n + 1) ω)‖ ^ 2 ∂μ) ≤
      (1 + β n) * (∫ ω, ‖u ω‖ ^ 2 ∂μ) +
        (1 + (β n)⁻¹) * (Cg ^ 2 * α n ^ 2) *
          (∫ ω, ‖G (x n ω) (y n ω) + ξ n ω‖ ^ 2 ∂μ) := by
    have hi_lhs : Integrable (fun ω ↦ ‖y (n + 1) ω - g (x (n + 1) ω)‖ ^ 2) μ :=
      ((hfacts.memLp_y (n + 1)).sub (hfacts.memLp_gx (n + 1))).norm.integrable_sq
    have hi_u := hu2.norm.integrable_sq
    have hi_d := ((hfacts.memLp_G n).add (hξ2 n)).norm.integrable_sq
    have hi_d' : Integrable (fun ω ↦ ‖G (x n ω) (y n ω) + ξ n ω‖ ^ 2) μ := hi_d
    have hi_rhs : Integrable (fun ω ↦ (1 + β n) * ‖u ω‖ ^ 2 +
        (1 + (β n)⁻¹) * (Cg ^ 2 * α n ^ 2) * ‖G (x n ω) (y n ω) + ξ n ω‖ ^ 2) μ :=
      (hi_u.const_mul _).fun_add (hi_d'.const_mul _)
    have hm0 := integral_mono hi_lhs hi_rhs fun ω ↦ by
      rw [hsplit ω]
      refine (hyoung ω).trans ?_
      have hvm := mul_le_mul_of_nonneg_left (hv_le ω) (by positivity : 0 ≤ 1 + (β n)⁻¹)
      linarith
    refine hm0.trans_eq ?_
    rw [integral_add (hi_u.const_mul _) (hi_d'.const_mul _),
      integral_const_mul, integral_const_mul]
  have hu_eq : (∫ ω, ‖u ω‖ ^ 2 ∂μ) =
      (1 - β n) ^ 2 * (∫ ω, ‖e ω‖ ^ 2 ∂μ) + β n ^ 2 * (∫ ω, ‖ζ n ω‖ ^ 2 ∂μ) := by
    have hpt (ω : Ω) : ‖u ω‖ ^ 2 =
        (1 - β n) ^ 2 * ‖e ω‖ ^ 2 + (2 * (1 - β n) * β n) * ⟪e ω, ζ n ω⟫_ℝ +
          β n ^ 2 * ‖ζ n ω‖ ^ 2 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hpt]
    have hi1 := he2.norm.integrable_sq.const_mul ((1 - β n) ^ 2)
    have hi2 := (scgd_integrable_inner he2 (hζ2 n)).const_mul (2 * (1 - β n) * β n)
    have hi3 := (hζ2 n).norm.integrable_sq.const_mul (β n ^ 2)
    have hsplit_int : (∫ ω, (1 - β n) ^ 2 * ‖e ω‖ ^ 2 + (2 * (1 - β n) * β n) * ⟪e ω, ζ n ω⟫_ℝ +
        β n ^ 2 * ‖ζ n ω‖ ^ 2 ∂μ) =
        (∫ ω, (1 - β n) ^ 2 * ‖e ω‖ ^ 2 ∂μ) +
          (∫ ω, (2 * (1 - β n) * β n) * ⟪e ω, ζ n ω⟫_ℝ ∂μ) +
          ∫ ω, β n ^ 2 * ‖ζ n ω‖ ^ 2 ∂μ := by
      rw [integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2]
    rw [hsplit_int, integral_const_mul, integral_const_mul, integral_const_mul,
      scgd_condExp_inner_zero n he_m he2 (hζ2 n) (hζ_mean n), mul_zero, add_zero]
  have hd_eq : (∫ ω, ‖G (x n ω) (y n ω) + ξ n ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by
    have hpt (ω : Ω) : ‖G (x n ω) (y n ω) + ξ n ω‖ ^ 2 =
        ‖G (x n ω) (y n ω)‖ ^ 2 + 2 * ⟪G (x n ω) (y n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 :=
      norm_add_sq_real _ _
    simp_rw [hpt]
    have hi1 : Integrable (fun ω ↦ ‖G (x n ω) (y n ω)‖ ^ 2) μ :=
      (hfacts.memLp_G n).norm.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * ⟪G (x n ω) (y n ω), ξ n ω⟫_ℝ) μ :=
      (scgd_integrable_inner (hfacts.memLp_G n) (hξ2 n)).const_mul 2
    have hi3 : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := (hξ2 n).norm.integrable_sq
    have hsplit_int : (∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 + 2 * ⟪G (x n ω) (y n ω), ξ n ω⟫_ℝ +
        ‖ξ n ω‖ ^ 2 ∂μ) =
        (∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) +
          (∫ ω, 2 * ⟪G (x n ω) (y n ω), ξ n ω⟫_ℝ ∂μ) +
          ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by
      rw [integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2]
    rw [hsplit_int, integral_const_mul,
      scgd_condExp_inner_zero n hG_m (hfacts.memLp_G n) (hξ2 n) (hξ_mean n),
      mul_zero, add_zero]
  have hζ_le : ∫ ω, ‖ζ n ω‖ ^ 2 ∂μ ≤ Vg := scgd_integral_le_of_condExp_le (hζ_var n)
  have hξ_le : ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ Vf := scgd_integral_le_of_condExp_le (hξ_var n)
  have h1 : (1 + β n) * (1 - β n) ^ 2 ≤ 1 - β n := by nlinarith
  have h2 : (1 + β n) * β n ^ 2 ≤ 2 * β n ^ 2 := by nlinarith [sq_nonneg (β n)]
  have h3 : 1 + (β n)⁻¹ ≤ 2 / β n := by
    rw [div_eq_mul_inv, show (2 : ℝ) * (β n)⁻¹ = (β n)⁻¹ + (β n)⁻¹ by ring]
    gcongr
    exact (one_le_inv₀ hβ0).mpr hβ1
  have he_nn : 0 ≤ ∫ ω, ‖e ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hG_nn : 0 ≤ ∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hζ_nn : 0 ≤ ∫ ω, ‖ζ n ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hξ_nn : 0 ≤ ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  rw [hu_eq, hd_eq] at hmono
  calc (∫ ω, ‖y (n + 1) ω - g (x (n + 1) ω)‖ ^ 2 ∂μ)
      ≤ (1 + β n) * (1 - β n) ^ 2 * (∫ ω, ‖e ω‖ ^ 2 ∂μ) +
          (1 + β n) * β n ^ 2 * (∫ ω, ‖ζ n ω‖ ^ 2 ∂μ) +
          (1 + (β n)⁻¹) * (Cg ^ 2 * α n ^ 2) *
            ((∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by linarith
    _ ≤ (1 - β n) * (∫ ω, ‖e ω‖ ^ 2 ∂μ) + 2 * β n ^ 2 * Vg +
          (2 / β n) * (Cg ^ 2 * α n ^ 2) *
            ((∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) + Vf) := by
          have ha := mul_le_mul_of_nonneg_right h1 he_nn
          have hb := (mul_le_mul_of_nonneg_right h2 hζ_nn).trans
            (mul_le_mul_of_nonneg_left hζ_le (by positivity : 0 ≤ 2 * β n ^ 2))
          have hc := (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Cg ^ 2 * α n ^ 2))
            (add_nonneg hG_nn hξ_nn)).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right hξ_le _)
              (by positivity : 0 ≤ (2 / β n) * (Cg ^ 2 * α n ^ 2)))
          linarith
    _ = (1 - β n) * (∫ ω, ‖e ω‖ ^ 2 ∂μ) +
          (2 * Cg ^ 2 * α n ^ 2 / β n) * ((∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) + Vf) +
          2 * β n ^ 2 * Vg := by ring

omit [CompleteSpace E₂] in
/-- One-step smooth nonconvex descent for SCGD using the tracking error `‖y_n - g(x_n)‖²`. -/
private lemma scgd_nonconvex_one_step_descent {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Φmin : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α β : ℕ → ℝ} {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (n : ℕ) (hα : 0 ≤ α n) (hαL : α n * (LΦ : ℝ) ≤ 1) :
    let p := scgd g G α β ζ ξ x₀ y₀
    (∫ ω, Φ (p (n + 1) ω).1 - Φmin ∂μ) ≤
      (∫ ω, Φ (p n ω).1 - Φmin ∂μ) -
        (α n / 2) * (∫ ω, ‖G (p n ω).1 (g (p n ω).1)‖ ^ 2 ∂μ) +
        (α n * Kb ^ 2 / 2) * (∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ) +
        ((LΦ : ℝ) * α n ^ 2 / 2) * Vf := by
  let p := scgd g G α β ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun k ω ↦ (p k ω).1
  let y : ℕ → Ω → E₂ := fun k ω ↦ (p k ω).2
  have hfacts := mkSCGDFacts hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias α β ζ ξ x₀ y₀
    hζm hζ2 hξm hξ2
  let b : Ω → E₁ := fun ω ↦ G (x n ω) (y n ω) - G (x n ω) (g (x n ω))
  have hb_m : StronglyMeasurable[ℱ n] b :=
    (hG_cont.comp_stronglyMeasurable ((hfacts.adapted_x n).prodMk (hfacts.adapted_y n))).sub
      (hLΦ.continuous.comp_stronglyMeasurable (hfacts.adapted_x n))
  have hb2 : MemLp b 2 μ := (hfacts.memLp_G n).sub (hfacts.memLp_grad n)
  have hF_m : StronglyMeasurable[ℱ n] (fun ω ↦ G (x n ω) (g (x n ω))) :=
    hLΦ.continuous.comp_stronglyMeasurable (hfacts.adapted_x n)
  have hpt (ω : Ω) : Φ (x (n + 1) ω) - Φmin ≤
      (Φ (x n ω) - Φmin) - (α n / 2) * ‖G (x n ω) (g (x n ω))‖ ^ 2 +
        (α n / 2) * ‖b ω‖ ^ 2 -
        α n * (1 - (LΦ : ℝ) * α n) * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
        (LΦ : ℝ) * α n ^ 2 * ⟪b ω, ξ n ω⟫_ℝ +
        ((LΦ : ℝ) * α n ^ 2 / 2) * ‖ξ n ω‖ ^ 2 := by
    have hdesc := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
      (fun z _ ↦ hΦ z) hLΦ.lipschitzOnWith
    have hGeq : G (x n ω) (y n ω) = G (x n ω) (g (x n ω)) + b ω := by dsimp only [b]; abel
    have hdiff : x (n + 1) ω - x n ω = -(α n • ((G (x n ω) (g (x n ω)) + b ω) + ξ n ω)) := by
      have hstep : x (n + 1) ω - x n ω = -(α n • (G (x n ω) (y n ω) + ξ n ω)) := by
        have hx1 : x (n + 1) ω = x n ω - α n • (G (x n ω) (y n ω) + ξ n ω) := rfl
        rw [hx1]; abel
      rw [hstep, hGeq]
    have hinner_id : 2 * ⟪G (x n ω) (g (x n ω)), G (x n ω) (g (x n ω)) + b ω⟫_ℝ =
        ‖G (x n ω) (g (x n ω))‖ ^ 2 + ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 - ‖b ω‖ ^ 2 := by
      rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq]; ring
    have hnorm_sq : ‖(G (x n ω) (g (x n ω)) + b ω) + ξ n ω‖ ^ 2 =
        ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 + 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
          2 * ⟪b ω, ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := by
      rw [norm_add_sq_real (G (x n ω) (g (x n ω)) + b ω) (ξ n ω), inner_add_left]; ring
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hα, mul_pow, inner_add_right] at hdesc
    have hFb_nn : 0 ≤ α n / 2 * (1 - (LΦ : ℝ) * α n) * ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg hα zero_le_two) (by linarith)) (sq_nonneg _)
    have hα_id := congrArg (fun t ↦ α n / 2 * t) hinner_id
    have hL_sq : (LΦ : ℝ) * α n ^ 2 / 2 * ‖(G (x n ω) (g (x n ω)) + b ω) + ξ n ω‖ ^ 2 =
        (LΦ : ℝ) * α n ^ 2 / 2 * ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 +
          (LΦ : ℝ) * α n ^ 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
          (LΦ : ℝ) * α n ^ 2 * ⟪b ω, ξ n ω⟫_ℝ +
          (LΦ : ℝ) * α n ^ 2 / 2 * ‖ξ n ω‖ ^ 2 := by rw [hnorm_sq]; ring
    linarith
  have hi_l : Integrable (fun ω ↦ Φ (x (n + 1) ω) - Φmin) μ :=
    (hfacts.integrable_obj (n + 1)).sub' (integrable_const _)
  have hi0 : Integrable (fun ω ↦ Φ (x n ω) - Φmin) μ :=
    (hfacts.integrable_obj n).sub' (integrable_const Φmin)
  have hiG : Integrable (fun ω ↦ (α n / 2) * ‖G (x n ω) (g (x n ω))‖ ^ 2) μ :=
    (hfacts.memLp_grad n).norm.integrable_sq.const_mul (α n / 2)
  have hiB : Integrable (fun ω ↦ (α n / 2) * ‖b ω‖ ^ 2) μ :=
    hb2.norm.integrable_sq.const_mul (α n / 2)
  have hiFξ : Integrable
      (fun ω ↦ α n * (1 - (LΦ : ℝ) * α n) * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ) μ :=
    (scgd_integrable_inner (hfacts.memLp_grad n) (hξ2 n)).const_mul
      (α n * (1 - (LΦ : ℝ) * α n))
  have hibξ : Integrable (fun ω ↦ (LΦ : ℝ) * α n ^ 2 * ⟪b ω, ξ n ω⟫_ℝ) μ :=
    (scgd_integrable_inner hb2 (hξ2 n)).const_mul ((LΦ : ℝ) * α n ^ 2)
  have hiξ : Integrable (fun ω ↦ ((LΦ : ℝ) * α n ^ 2 / 2) * ‖ξ n ω‖ ^ 2) μ :=
    (hξ2 n).norm.integrable_sq.const_mul ((LΦ : ℝ) * α n ^ 2 / 2)
  have hm : (∫ ω, Φ (x (n + 1) ω) - Φmin ∂μ) ≤
      (∫ ω, Φ (x n ω) - Φmin ∂μ) -
        (α n / 2) * (∫ ω, ‖G (x n ω) (g (x n ω))‖ ^ 2 ∂μ) +
        (α n / 2) * (∫ ω, ‖b ω‖ ^ 2 ∂μ) -
        α n * (1 - (LΦ : ℝ) * α n) * (∫ ω, ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ ∂μ) +
        ((LΦ : ℝ) * α n ^ 2) * (∫ ω, ⟪b ω, ξ n ω⟫_ℝ ∂μ) +
        ((LΦ : ℝ) * α n ^ 2 / 2) * (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
    have hm0 := integral_mono hi_l
      (((((hi0.sub' hiG).fun_add hiB).sub' hiFξ).fun_add hibξ).fun_add hiξ) hpt
    refine hm0.trans_eq ?_
    rw [integral_add ((((hi0.sub' hiG).fun_add hiB).sub' hiFξ).fun_add hibξ) hiξ,
      integral_add (((hi0.sub' hiG).fun_add hiB).sub' hiFξ) hibξ,
      integral_sub ((hi0.sub' hiG).fun_add hiB) hiFξ,
      integral_add (hi0.sub' hiG) hiB, integral_sub hi0 hiG,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [scgd_condExp_inner_zero n hF_m (hfacts.memLp_grad n) (hξ2 n) (hξ_mean n),
    scgd_condExp_inner_zero n hb_m hb2 (hξ2 n) (hξ_mean n),
    mul_zero, mul_zero, sub_zero, add_zero] at hm
  have hb_int : (∫ ω, ‖b ω‖ ^ 2 ∂μ) ≤
      Kb ^ 2 * (∫ ω, ‖y n ω - g (x n ω)‖ ^ 2 ∂μ) := by
    have he2 := ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq.const_mul (Kb ^ 2)
    have hle := integral_mono hb2.norm.integrable_sq he2 fun ω ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hG_bias (x n ω) (y n ω)) 2
      simpa [mul_pow] using h1
    rwa [integral_const_mul] at hle
  have hξ_int : ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ Vf := scgd_integral_le_of_condExp_le (hξ_var n)
  have h1 := mul_le_mul_of_nonneg_left hb_int (div_nonneg hα zero_le_two)
  have h2 := mul_le_mul_of_nonneg_left hξ_int (by positivity : 0 ≤ (LΦ : ℝ) * α n ^ 2 / 2)
  linarith

/-! ### 4. Smooth nonconvex convergence -/

/-- **Smooth nonconvex SCGD convergence (general real Hilbert spaces).**
For constant stepsizes `α0 > 0`, `0 < β0 ≤ 1` satisfying `α0 * LΦ ≤ 1` and
`4 * Cg * Kb * α0 ≤ β0`, the coupled Lyapunov function
`W n = E[Φ(x n) - Φmin] + (Kb² * α0 / β0) * E[‖y n - g(x n)‖²]` telescopes to yield
`(1/T) ∑ E[‖∇Φ(x n)‖²] ≤ 4 W₀ / (α0 T) + (2 LΦ α0 + 8 Cg² Kb² (α0 / β0)²) Vf + 8 Kb² β0 Vg`.
This differs from [wang2017], Theorem 4, by working on arbitrary real Hilbert spaces via a
coupled Lyapunov recursion without bounded-gradient assumptions. -/
@[main_result, cite wang2017 "Theorem 4, nonconvex SCGD convergence" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(1/(αT) + (α + α²/β²) Vf + β Vg) expected squared gradient norm")]
theorem scgd_nonconvex_expected_gradient_sq_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg Φmin : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    (hlower : ∀ x, Φmin ≤ Φ x)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α0 β0 : ℝ} (hα0 : 0 < α0) (hβ0 : 0 < β0) (hβ1 : β0 ≤ 1)
    (hstepL : α0 * (LΦ : ℝ) ≤ 1) (hratio : 4 * Cg * Kb * α0 ≤ β0)
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    {T : ℕ} (hT : 0 < T) :
    let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
    let W0 := (Φ x₀ - Φmin) + (Kb ^ 2 * α0 / β0) * ‖y₀ - g x₀‖ ^ 2
    (∑ n ∈ range T, ∫ ω, ‖G (p n ω).1 (g (p n ω).1)‖ ^ 2 ∂μ) / (T : ℝ) ≤
      4 * W0 / (α0 * (T : ℝ)) +
        (2 * (LΦ : ℝ) * α0 + 8 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2) * Vf +
        8 * Kb ^ 2 * β0 * Vg := by
  let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
  let c : ℝ := Kb ^ 2 * α0 / β0
  have hc_nn : 0 ≤ c := by positivity
  let Δ : ℕ → ℝ := fun n ↦ ∫ ω, Φ (p n ω).1 - Φmin ∂μ
  let e : ℕ → ℝ := fun n ↦ ∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ
  let gnorm : ℕ → ℝ := fun n ↦ ∫ ω, ‖G (p n ω).1 (g (p n ω).1)‖ ^ 2 ∂μ
  let Rnoise : ℝ := ((LΦ : ℝ) / 2 * α0 ^ 2 + 2 * Cg ^ 2 * Kb ^ 2 * α0 ^ 3 / β0 ^ 2) * Vf +
    2 * Kb ^ 2 * α0 * β0 * Vg
  have hfacts := mkSCGDFacts hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias (fun _ ↦ α0) (fun _ ↦ β0)
    ζ ξ x₀ y₀ hζm hζ2 hξm hξ2
  have hratio_sq : 4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2 ≤ 1 / 4 := by
    have h1 : 4 * Cg * Kb * (α0 / β0) ≤ 1 := by
      rw [show 4 * Cg * Kb * (α0 / β0) = (4 * Cg * Kb * α0) / β0 by ring, div_le_one hβ0]
      exact hratio
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hlyap (n : ℕ) : (α0 / 4) * gnorm n ≤
      (Δ n + c * e n) - (Δ (n + 1) + c * e (n + 1)) + Rnoise := by
    have hdesc : Δ (n + 1) ≤ Δ n - (α0 / 2) * gnorm n + (α0 * Kb ^ 2 / 2) * e n +
        ((LΦ : ℝ) * α0 ^ 2 / 2) * Vf :=
      scgd_nonconvex_one_step_descent (α := fun _ ↦ α0) (β := fun _ ↦ β0)
        (x₀ := x₀) (y₀ := y₀) (Φmin := Φmin) hCg hKb hΦ hLΦ hg_lip
        hG_cont hG_bias hζm hζ2 hξm hξ2 hξ_mean hξ_var n hα0.le hstepL
    have htr : e (n + 1) ≤ (1 - β0) * e n +
        (2 * Cg ^ 2 * α0 ^ 2 / β0) * ((∫ ω, ‖G (p n ω).1 (p n ω).2‖ ^ 2 ∂μ) + Vf) +
        2 * β0 ^ 2 * Vg :=
      scgd_tracking_error_one_step_le (α := fun _ ↦ α0) (β := fun _ ↦ β0)
        (x₀ := x₀) (y₀ := y₀) hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias
        hζm hζ2 hζ_mean hζ_var hξm hξ2 hξ_mean hξ_var n hβ0 hβ1
    have hG_le : (∫ ω, ‖G (p n ω).1 (p n ω).2‖ ^ 2 ∂μ) ≤ 2 * gnorm n + 2 * Kb ^ 2 * e n := by
      have hi1 : Integrable (fun ω ↦ ‖G (p n ω).1 (p n ω).2‖ ^ 2) μ :=
        (hfacts.memLp_G n).norm.integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * ‖G (p n ω).1 (g (p n ω).1)‖ ^ 2) μ :=
        (hfacts.memLp_grad n).norm.integrable_sq.const_mul 2
      have hi3 : Integrable (fun ω ↦ 2 * Kb ^ 2 * ‖(p n ω).2 - g (p n ω).1‖ ^ 2) μ :=
        ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq.const_mul (2 * Kb ^ 2)
      have hm := integral_mono hi1 (hi2.fun_add hi3) fun ω ↦ by
        have htri : ‖G (p n ω).1 (p n ω).2‖ ≤
            ‖G (p n ω).1 (g (p n ω).1)‖ +
              ‖G (p n ω).1 (p n ω).2 - G (p n ω).1 (g (p n ω).1)‖ := by
          have := norm_add_le (G (p n ω).1 (g (p n ω).1))
            (G (p n ω).1 (p n ω).2 - G (p n ω).1 (g (p n ω).1)); simpa using this
        have hbi := hG_bias (p n ω).1 (p n ω).2
        have htri2 : ‖G (p n ω).1 (p n ω).2‖ ≤
            ‖G (p n ω).1 (g (p n ω).1)‖ + Kb * ‖(p n ω).2 - g (p n ω).1‖ := by linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri2 2
        change ‖G (p n ω).1 (p n ω).2‖ ^ 2 ≤
          2 * ‖G (p n ω).1 (g (p n ω).1)‖ ^ 2 + 2 * Kb ^ 2 * ‖(p n ω).2 - g (p n ω).1‖ ^ 2
        nlinarith [sq_nonneg (‖G (p n ω).1 (g (p n ω).1)‖ - Kb * ‖(p n ω).2 - g (p n ω).1‖)]
      rw [integral_add hi2 hi3, integral_const_mul, integral_const_mul] at hm
      exact hm
    have htr' : e (n + 1) ≤ (1 - β0) * e n +
        (2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * gnorm n + 2 * Kb ^ 2 * e n + Vf) +
        2 * β0 ^ 2 * Vg :=
      htr.trans (by
        have := mul_le_mul_of_nonneg_left (add_le_add_right hG_le Vf)
          (by positivity : 0 ≤ 2 * Cg ^ 2 * α0 ^ 2 / β0)
        linarith)
    have htr_c := mul_le_mul_of_nonneg_left htr' hc_nn
    have hgn_nn : 0 ≤ gnorm n := integral_nonneg fun ω ↦ sq_nonneg _
    have he_nn : 0 ≤ e n := integral_nonneg fun ω ↦ sq_nonneg _
    have h_alg : (α0 * Kb ^ 2 / 2) * e n +
        c * ((1 - β0) * e n +
          (2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * gnorm n + 2 * Kb ^ 2 * e n + Vf) +
          2 * β0 ^ 2 * Vg) + ((LΦ : ℝ) * α0 ^ 2 / 2) * Vf =
        c * e n + α0 * Kb ^ 2 * (-1 / 2 + 4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2) * e n +
          α0 * (4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2) * gnorm n + Rnoise := by
      dsimp only [c, Rnoise]; field_simp; ring
    have he_le : α0 * Kb ^ 2 * (-1 / 2 + 4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2) * e n ≤ 0 := by
      have hneg : -1 / 2 + 4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2 ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg) he_nn
    have hg_le : α0 * (4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2) * gnorm n ≤ (α0 / 4) * gnorm n := by
      have h1 : α0 * (4 * Cg ^ 2 * Kb ^ 2 * (α0 / β0) ^ 2) ≤ α0 / 4 := by
        have := mul_le_mul_of_nonneg_left hratio_sq hα0.le; linarith
      exact mul_le_mul_of_nonneg_right h1 hgn_nn
    linarith
  have htel : ∀ k, (α0 / 4) * ∑ n ∈ range k, gnorm n ≤
      (Δ 0 + c * e 0) - (Δ k + c * e k) + (k : ℝ) * Rnoise := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, Nat.cast_succ, add_mul, one_mul]
      linarith [hlyap m]
  have hT_nn : 0 ≤ Δ T + c * e T :=
    add_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower _))
      (mul_nonneg hc_nn (integral_nonneg fun ω ↦ sq_nonneg _))
  have h0_eq : Δ 0 + c * e 0 = (Φ x₀ - Φmin) + c * ‖y₀ - g x₀‖ ^ 2 := by
    simp [Δ, e, p, scgd_zero, integral_const, probReal_univ]
  have htelT := htel T
  have hsum : (α0 / 4) * ∑ n ∈ range T, gnorm n ≤
      ((Φ x₀ - Φmin) + c * ‖y₀ - g x₀‖ ^ 2) + (T : ℝ) * Rnoise := by linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdiv : (∑ n ∈ range T, gnorm n) / (T : ℝ) ≤
      (((Φ x₀ - Φmin) + c * ‖y₀ - g x₀‖ ^ 2) + (T : ℝ) * Rnoise) / (α0 / 4 * (T : ℝ)) := by
    rw [div_le_div_iff₀ hTpos (by positivity)]
    nlinarith [hsum, hTpos]
  refine hdiv.trans_eq ?_
  dsimp only [c, Rnoise]; field_simp; ring

/-- **`O(T^{-1/4})` squared-gradient rate for smooth nonconvex SCGD.**
Choosing the Wang–Fang–Liu two-timescale step sizes `α0 = cα / T^{3/4}` and
`β0 = cβ / T^{1/2}` yields an explicit `O(T^{-1/4})` bound on the average expected squared
gradient norm on arbitrary real Hilbert spaces. This differs from [wang2017], Theorem 4, by
proving the rate on arbitrary real Hilbert spaces without bounded-gradient assumptions. -/
@[main_result, cite wang2017 "Theorem 4, O(T^{-1/4}) nonconvex SCGD rate" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(T^{-1/4}) expected squared gradient norm")]
theorem scgd_nonconvex_inv_fourth_root_expected_gradient_sq_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg Φmin : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb)
    (hVf : 0 ≤ Vf) (hVg : 0 ≤ Vg)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    (hlower : ∀ x, Φmin ≤ Φ x)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {cα cβ : ℝ} (hcα : 0 < cα) (hcβ : 0 < cβ)
    {T : ℕ} (hT : 0 < T)
    (hTβ : cβ ^ 2 ≤ (T : ℝ))
    (hTL : cα * (LΦ : ℝ) ≤ (T : ℝ) ^ ((3 : ℝ) / 4))
    (hratio : 4 * Cg * Kb * cα ≤ cβ * (T : ℝ) ^ ((1 : ℝ) / 4))
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf) :
    let α0 := cα / (T : ℝ) ^ ((3 : ℝ) / 4)
    let β0 := cβ / (T : ℝ) ^ ((1 : ℝ) / 2)
    let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
    let W0bar := (Φ x₀ - Φmin) + (Kb ^ 2 * cα / cβ) * ‖y₀ - g x₀‖ ^ 2
    (∑ n ∈ range T, ∫ ω, ‖G (p n ω).1 (g (p n ω).1)‖ ^ 2 ∂μ) / (T : ℝ) ≤
      (4 * W0bar / cα +
        (2 * (LΦ : ℝ) * cα + 8 * Cg ^ 2 * Kb ^ 2 * (cα / cβ) ^ 2) * Vf +
        8 * Kb ^ 2 * cβ * Vg) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hr14_pos : 0 < (T : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hTpos _
  have hr12_pos : 0 < (T : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hTpos _
  have hr34_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hTpos _
  have hα0 : 0 < cα / (T : ℝ) ^ ((3 : ℝ) / 4) := div_pos hcα hr34_pos
  have hβ0 : 0 < cβ / (T : ℝ) ^ ((1 : ℝ) / 2) := div_pos hcβ hr12_pos
  have hβ1 : cβ / (T : ℝ) ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [div_le_one hr12_pos, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hcβ.le]
    exact Real.sqrt_le_sqrt hTβ
  have hstepL : (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * (LΦ : ℝ) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hr34_pos]; exact hTL
  have h34_split : (T : ℝ) ^ ((3 : ℝ) / 4) =
      (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hTpos]; norm_num
  have hrat : 4 * Cg * Kb * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) ≤ cβ / (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [h34_split, show 4 * Cg * Kb * (cα / ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4))) =
      (4 * Cg * Kb * cα) / ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4)) by ring,
      div_le_div_iff₀ (mul_pos hr12_pos hr14_pos) hr12_pos]
    nlinarith [hr12_pos]
  have hmain := scgd_nonconvex_expected_gradient_sq_le (x₀ := x₀) (y₀ := y₀) hCg hKb hΦ hLΦ
    hlower hg_lip hG_cont hG_bias hα0 hβ0 hβ1 hstepL hrat hζm hζ2 hζ_mean hζ_var
    hξm hξ2 hξ_mean hξ_var hT
  refine hmain.trans ?_
  have hr_ratio : (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) =
      (cα / cβ) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [h34_split]; field_simp
  have h1_le_14 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hT1 (by norm_num)
  have h14_le_12 : (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (T : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h14_le_34 : (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (T : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hW_le : (Φ x₀ - Φmin) +
      (Kb ^ 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2))) *
        ‖y₀ - g x₀‖ ^ 2 ≤
      (Φ x₀ - Φmin) + (Kb ^ 2 * cα / cβ) * ‖y₀ - g x₀‖ ^ 2 := by
    have hc_le : Kb ^ 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) ≤
        Kb ^ 2 * cα / cβ := by
      rw [mul_div_assoc, hr_ratio, mul_div_assoc',
        show Kb ^ 2 * (cα / cβ) = Kb ^ 2 * cα / cβ by ring]
      exact div_le_self (by positivity) h1_le_14
    linarith [mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖y₀ - g x₀‖)]
  have hT_split : (T : ℝ) = (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hTpos]; norm_num
  have hαT : (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * (T : ℝ) = cα * (T : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * (T : ℝ)
        = (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) *
            ((T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4)) := by rw [← hT_split]
      _ = cα * (T : ℝ) ^ ((1 : ℝ) / 4) := by field_simp
  have ht1 : 4 * ((Φ x₀ - Φmin) +
      (Kb ^ 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2))) *
        ‖y₀ - g x₀‖ ^ 2) / ((cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * (T : ℝ)) ≤
      (4 * ((Φ x₀ - Φmin) + (Kb ^ 2 * cα / cβ) * ‖y₀ - g x₀‖ ^ 2) / cα) /
        (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hαT, ← div_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le (by norm_num)) hcα.le)
      hr14_pos.le
  have h14_sq : ((T : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; norm_num
  have ht2 : (2 * (LΦ : ℝ) * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) +
      8 * Cg ^ 2 * Kb ^ 2 *
        ((cα / (T : ℝ) ^ ((3 : ℝ) / 4)) / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2))) ^ 2) * Vf ≤
      ((2 * (LΦ : ℝ) * cα + 8 * Cg ^ 2 * Kb ^ 2 * (cα / cβ) ^ 2) * Vf) /
        (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hr_ratio, div_pow, h14_sq]
    have ha : 2 * (LΦ : ℝ) * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) ≤
        (2 * (LΦ : ℝ) * cα) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) hr14_pos h14_le_34
    have hb : 8 * Cg ^ 2 * Kb ^ 2 * ((cα / cβ) ^ 2 / (T : ℝ) ^ ((1 : ℝ) / 2)) ≤
        (8 * Cg ^ 2 * Kb ^ 2 * (cα / cβ) ^ 2) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) hr14_pos h14_le_12
    have hsum_ab := mul_le_mul_of_nonneg_right (add_le_add ha hb) hVf
    refine hsum_ab.trans_eq ?_
    ring
  have ht3 : 8 * Kb ^ 2 * (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) * Vg ≤
      (8 * Kb ^ 2 * cβ * Vg) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show 8 * Kb ^ 2 * (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) * Vg =
      (8 * Kb ^ 2 * cβ * Vg) / (T : ℝ) ^ ((1 : ℝ) / 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hr14_pos h14_le_12
  have hrhs : (4 * ((Φ x₀ - Φmin) + (Kb ^ 2 * cα / cβ) * ‖y₀ - g x₀‖ ^ 2) / cα +
      (2 * (LΦ : ℝ) * cα + 8 * Cg ^ 2 * Kb ^ 2 * (cα / cβ) ^ 2) * Vf +
      8 * Kb ^ 2 * cβ * Vg) / (T : ℝ) ^ ((1 : ℝ) / 4) =
      (4 * ((Φ x₀ - Φmin) + (Kb ^ 2 * cα / cβ) * ‖y₀ - g x₀‖ ^ 2) / cα) /
          (T : ℝ) ^ ((1 : ℝ) / 4) +
        ((2 * (LΦ : ℝ) * cα + 8 * Cg ^ 2 * Kb ^ 2 * (cα / cβ) ^ 2) * Vf) /
          (T : ℝ) ^ ((1 : ℝ) / 4) +
        (8 * Kb ^ 2 * cβ * Vg) / (T : ℝ) ^ ((1 : ℝ) / 4) := by ring
  linarith


/-! ### 5. Smooth convex ergodic convergence -/

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private lemma centerMass_const_gap_le {Φ : E₁ → ℝ} (hcvx : ConvexOn ℝ univ Φ)
    (xStar : E₁) (q : ℕ → E₁) {c : ℝ} (hc : 0 < c) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) * (Φ ((range T).centerMass (fun _ ↦ c) q) - Φ xStar) ≤
      ∑ n ∈ range T, (Φ (q n) - Φ xStar) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpos : 0 < ∑ _n ∈ range T, c := by rw [sum_const, card_range, nsmul_eq_mul]; positivity
  have hj := hcvx.map_centerMass_le (p := q) (fun _ _ ↦ hc.le) hpos (fun _ _ ↦ mem_univ _)
  have hsum_c : ∑ _n ∈ range T, c = (T : ℝ) * c := by rw [sum_const, card_range, nsmul_eq_mul]
  have hsum_Φ : ∑ t ∈ range T, c * Φ (q t) = c * ∑ t ∈ range T, Φ (q t) := (mul_sum _ _ _).symm
  simp only [centerMass, smul_eq_mul, Function.comp_apply, hsum_c] at hj ⊢
  have havg_Φ : (∑ t ∈ range T, c * Φ (q t)) / ((T : ℝ) * c) =
      (∑ t ∈ range T, Φ (q t)) / (T : ℝ) := by
    rw [hsum_Φ, show (T : ℝ) * c = c * (T : ℝ) by ring, mul_div_mul_left _ _ hc.ne']
  have hj' : Φ ((range T).centerMass (fun _ ↦ c) q) ≤ (∑ t ∈ range T, Φ (q t)) / (T : ℝ) := by
    rw [centerMass, hsum_c]; rwa [← havg_Φ, div_eq_inv_mul]
  have hmul : (T : ℝ) * Φ ((range T).centerMass (fun _ ↦ c) q) ≤ ∑ t ∈ range T, Φ (q t) := by
    rw [mul_comm]; exact (le_div_iff₀ hTpos).mp hj'
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [centerMass, hsum_c] at hmul; linarith

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private lemma integral_le_avg_of_sum_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {g : Ω → ℝ} {h : ℕ → Ω → ℝ} {T : ℕ} (hT : 0 < T)
    (hg : Integrable g μ) (hh : ∀ n, Integrable (h n) μ)
    (hpt : ∀ ω, (T : ℝ) * g ω ≤ ∑ n ∈ range T, h n ω) :
    ∫ ω, g ω ∂μ ≤ (∑ n ∈ range T, ∫ ω, h n ω ∂μ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hi_sum : Integrable (fun ω ↦ ∑ n ∈ range T, h n ω) μ :=
    integrable_finsetSum (range T) fun n _ ↦ hh n
  have hm := integral_mono (hg.const_mul (T : ℝ)) hi_sum hpt
  rw [integral_const_mul, integral_finsetSum (range T) fun n _ ↦ hh n] at hm
  exact (le_div_iff₀ hTpos).mpr (by linarith)

omit [CompleteSpace E₂] in
private lemma scgd_convex_one_step_dist_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf R : ℝ} {LΦ : NNReal} (_hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb) (hR : 0 ≤ R)
    (hcvx : ConvexOn ℝ univ Φ)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (_hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α0 β0 : ℝ} (hα0 : 0 < α0) (hstepL : 4 * α0 * (LΦ : ℝ) ≤ 1)
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (_hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (_hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (_hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (hfacts : SCGDFacts μ ℱ Φ g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀)
    (n : ℕ)
    (hxn_bnd : ∀ᵐ ω ∂μ,
      ‖(scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀ n ω).1 - xStar‖ ≤ R) :
    let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
    let en := ∫ ω, ‖(p n ω).2 - g (p n ω).1‖ ^ 2 ∂μ
    α0 * (∫ ω, Φ (p n ω).1 - Φ xStar ∂μ) ≤
      (∫ ω, ‖(p n ω).1 - xStar‖ ^ 2 ∂μ) - (∫ ω, ‖(p (n + 1) ω).1 - xStar‖ ^ 2 ∂μ) +
        2 * R * Kb * α0 * Real.sqrt en + 2 * α0 ^ 2 * Kb ^ 2 * en + α0 ^ 2 * Vf := by
  let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun k ω ↦ (p k ω).1
  let y : ℕ → Ω → E₂ := fun k ω ↦ (p k ω).2
  let en := ∫ ω, ‖y n ω - g (x n ω)‖ ^ 2 ∂μ
  have hlower (u : E₁) : Φ xStar ≤ Φ u := by
    have h := hcvx.fderiv_apply_sub_le (mem_univ xStar) (mem_univ u) (hΦ xStar)
    rw [innerSL_apply_apply, hmin, inner_zero_left] at h; linarith
  have hgrad_le (u : E₁) : ‖G u (g u)‖ ^ 2 ≤ 2 * (LΦ : ℝ) * (Φ u - Φ xStar) := by
    by_cases hLpos : 0 < (LΦ : ℝ)
    · exact gradientStep_gradient_norm_sq_le_objective_gap hΦ hLΦ hLpos hlower u
    · have hL0 : (LΦ : ℝ) = 0 := le_antisymm (not_lt.mp hLpos) LΦ.coe_nonneg
      have hdist : ‖G u (g u) - G xStar (g xStar)‖ ≤ 0 := by
        simpa only [hL0, zero_mul] using hLΦ.norm_sub_le u xStar
      have h0 : G u (g u) = 0 := by
        have := norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)); rwa [hmin, sub_zero] at this
      rw [h0, norm_zero, zero_pow two_ne_zero, hL0, mul_zero, zero_mul]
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
      ‖x n ω - xStar‖ ^ 2 - 2 * α0 * (Φ (x n ω) - Φ xStar) -
        2 * α0 * ⟪x n ω - xStar, b ω⟫_ℝ +
        2 * α0 ^ 2 * ‖G (x n ω) (g (x n ω))‖ ^ 2 + 2 * α0 ^ 2 * ‖b ω‖ ^ 2 -
        2 * α0 * ⟪x n ω - xStar, ξ n ω⟫_ℝ +
        2 * α0 ^ 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
        2 * α0 ^ 2 * ⟪b ω, ξ n ω⟫_ℝ + α0 ^ 2 * ‖ξ n ω‖ ^ 2 := by
    have hGeq : G (x n ω) (y n ω) = G (x n ω) (g (x n ω)) + b ω := by dsimp only [b]; abel
    have hdiff : x (n + 1) ω - xStar =
        (x n ω - xStar) - α0 • ((G (x n ω) (g (x n ω)) + b ω) + ξ n ω) := by
      have hstep : x (n + 1) ω - xStar = (x n ω - xStar) - α0 • (G (x n ω) (y n ω) + ξ n ω) := by
        have hx1 : x (n + 1) ω = x n ω - α0 • (G (x n ω) (y n ω) + ξ n ω) := rfl
        rw [hx1]; abel
      rw [hstep, hGeq]
    have hnorm_sq : ‖(G (x n ω) (g (x n ω)) + b ω) + ξ n ω‖ ^ 2 =
        ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 + 2 * ⟪G (x n ω) (g (x n ω)), ξ n ω⟫_ℝ +
          2 * ⟪b ω, ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := by
      rw [norm_add_sq_real (G (x n ω) (g (x n ω)) + b ω) (ξ n ω), inner_add_left]; ring
    have hFb_sq : ‖G (x n ω) (g (x n ω)) + b ω‖ ^ 2 ≤
        2 * ‖G (x n ω) (g (x n ω))‖ ^ 2 + 2 * ‖b ω‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (G (x n ω) (g (x n ω))) (b ω)) 2
      nlinarith [sq_nonneg (‖G (x n ω) (g (x n ω))‖ - ‖b ω‖)]
    have hcv : Φ (x n ω) - Φ xStar ≤ ⟪G (x n ω) (g (x n ω)), x n ω - xStar⟫_ℝ := by
      have h := hcvx.fderiv_apply_sub_le (mem_univ (x n ω)) (mem_univ xStar) (hΦ (x n ω))
      rw [innerSL_apply_apply, ← neg_sub (x n ω) xStar, inner_neg_right] at h; linarith
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_comm (G (x n ω) (g (x n ω))), real_inner_comm (b ω),
      norm_smul, Real.norm_of_nonneg hα0.le, mul_pow, hnorm_sq]
    nlinarith [mul_le_mul_of_nonneg_left hcv (mul_nonneg zero_le_two hα0.le),
      mul_le_mul_of_nonneg_left hFb_sq (sq_nonneg α0)]
  have hi_d := hx2.norm.integrable_sq
  have hi_d1 : Integrable (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) μ :=
    ((hfacts.memLp_x (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
  have hi_gap := ((hfacts.integrable_obj n).sub' (integrable_const (Φ xStar))).const_mul (2 * α0)
  have hi_xb := (scgd_integrable_inner hx2 hb2).const_mul (2 * α0)
  have hi_gr := (hfacts.memLp_grad n).norm.integrable_sq.const_mul (2 * α0 ^ 2)
  have hi_b := hb2.norm.integrable_sq.const_mul (2 * α0 ^ 2)
  have hi_xξ := (scgd_integrable_inner hx2 (hξ2 n)).const_mul (2 * α0)
  have hi_Fξ := (scgd_integrable_inner (hfacts.memLp_grad n) (hξ2 n)).const_mul (2 * α0 ^ 2)
  have hi_bξ := (scgd_integrable_inner hb2 (hξ2 n)).const_mul (2 * α0 ^ 2)
  have hi_ξ := (hξ2 n).norm.integrable_sq.const_mul (α0 ^ 2)
  have hm := integral_mono hi_d1
    ((((((((hi_d.sub' hi_gap).sub' hi_xb).fun_add hi_gr).fun_add hi_b).sub'
      hi_xξ).fun_add hi_Fξ).fun_add hi_bξ).fun_add hi_ξ) hpt
  rw [integral_add (((((((hi_d.sub' hi_gap).sub' hi_xb).fun_add hi_gr).fun_add hi_b).sub'
      hi_xξ).fun_add hi_Fξ).fun_add hi_bξ) hi_ξ,
    integral_add ((((((hi_d.sub' hi_gap).sub' hi_xb).fun_add hi_gr).fun_add hi_b).sub'
      hi_xξ).fun_add hi_Fξ) hi_bξ,
    integral_add (((((hi_d.sub' hi_gap).sub' hi_xb).fun_add hi_gr).fun_add hi_b).sub' hi_xξ) hi_Fξ,
    integral_sub ((((hi_d.sub' hi_gap).sub' hi_xb).fun_add hi_gr).fun_add hi_b) hi_xξ,
    integral_add (((hi_d.sub' hi_gap).sub' hi_xb).fun_add hi_gr) hi_b,
    integral_add ((hi_d.sub' hi_gap).sub' hi_xb) hi_gr,
    integral_sub (hi_d.sub' hi_gap) hi_xb, integral_sub hi_d hi_gap,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    scgd_condExp_inner_zero n hx_m hx2 (hξ2 n) (hξ_mean n),
    scgd_condExp_inner_zero n hF_m (hfacts.memLp_grad n) (hξ2 n) (hξ_mean n),
    scgd_condExp_inner_zero n hb_m hb2 (hξ2 n) (hξ_mean n)] at hm
  have hxb_le : -(∫ ω, ⟪x n ω - xStar, b ω⟫_ℝ ∂μ) ≤ R * Kb * Real.sqrt en := by
    have hi_neg := (scgd_integrable_inner hx2 hb2).neg
    have hi_en : Integrable (fun ω ↦ ‖y n ω - g (x n ω)‖) μ :=
      ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable one_le_two
    have h1 : -(∫ ω, ⟪x n ω - xStar, b ω⟫_ℝ ∂μ) ≤
        R * Kb * ∫ ω, ‖y n ω - g (x n ω)‖ ∂μ := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono_ae hi_neg (hi_en.const_mul (R * Kb)) ?_
      filter_upwards [hxn_bnd] with ω hxω
      have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (x n ω - xStar) (b ω))
      have hbω := hG_bias (x n ω) (y n ω)
      have := mul_le_mul hxω hbω (norm_nonneg _) hR
      linarith
    have hjens : (∫ ω, ‖y n ω - g (x n ω)‖ ∂μ) ≤ Real.sqrt en := by
      have hsq_le : (∫ ω, ‖y n ω - g (x n ω)‖ ∂μ) ^ 2 ≤ en := by
        have hnn : ∀ c : ℝ, 0 ≤ ∫ ω, (‖y n ω - g (x n ω)‖ - c) ^ 2 ∂μ :=
          fun c ↦ integral_nonneg fun ω ↦ sq_nonneg _
        have hi_sq : Integrable (fun ω ↦ ‖y n ω - g (x n ω)‖ ^ 2) μ :=
          ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq
        set m := ∫ ω', ‖y n ω' - g (x n ω')‖ ∂μ
        have h := hnn m
        have hpt' (ω : Ω) : (‖y n ω - g (x n ω)‖ - m) ^ 2 =
            ‖y n ω - g (x n ω)‖ ^ 2 - (2 * m) * ‖y n ω - g (x n ω)‖ + m ^ 2 := by ring
        simp_rw [hpt'] at h
        rw [integral_add (hi_sq.sub' (hi_en.const_mul (2 * m))) (integrable_const (m ^ 2)),
          integral_sub hi_sq (hi_en.const_mul (2 * m)), integral_const_mul,
          integral_const, probReal_univ, one_smul] at h
        dsimp only [en]; linarith
      exact Real.le_sqrt_of_sq_le hsq_le
    exact h1.trans (mul_le_mul_of_nonneg_left hjens (mul_nonneg hR hKb))
  have hb_int : ∫ ω, ‖b ω‖ ^ 2 ∂μ ≤ Kb ^ 2 * en := by
    have hi_es := ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq.const_mul (Kb ^ 2)
    have := integral_mono hb2.norm.integrable_sq hi_es fun ω ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hG_bias (x n ω) (y n ω)) 2
    rwa [integral_const_mul] at this
  have hgr_int : ∫ ω, ‖G (x n ω) (g (x n ω))‖ ^ 2 ∂μ ≤
      2 * (LΦ : ℝ) * ∫ ω, Φ (x n ω) - Φ xStar ∂μ := by
    have := integral_mono (hfacts.memLp_grad n).norm.integrable_sq
      (((hfacts.integrable_obj n).sub' (integrable_const _)).const_mul (2 * (LΦ : ℝ)))
      fun ω ↦ hgrad_le (x n ω)
    rwa [integral_const_mul] at this
  have hξ_int : ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ Vf := scgd_integral_le_of_condExp_le (hξ_var n)
  have hgap0 : 0 ≤ ∫ ω, Φ (x n ω) - Φ xStar ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower _)
  have hcoeff : α0 ≤ 2 * α0 - 4 * (LΦ : ℝ) * α0 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hstepL hα0.le]
  dsimp only [p, x, y, en] at hm hxb_le hb_int hgr_int hgap0 ⊢
  linarith [hm, mul_le_mul_of_nonneg_left hxb_le (mul_nonneg zero_le_two hα0.le),
    mul_le_mul_of_nonneg_left hb_int (mul_nonneg zero_le_two (sq_nonneg α0)),
    mul_le_mul_of_nonneg_left hgr_int (mul_nonneg zero_le_two (sq_nonneg α0)),
    mul_le_mul_of_nonneg_left hξ_int (sq_nonneg α0), mul_le_mul_of_nonneg_right hcoeff hgap0]

/-- **Smooth convex SCGD ergodic objective gap (general real Hilbert spaces).**
For convex `LΦ`-smooth `Φ = f ∘ g` with minimizer `∇Φ xStar = 0`, bounded iterates
`‖x n - xStar‖ ≤ R` a.e., and constant stepsizes `α0 > 0`, `0 < β0 ≤ 1` satisfying
`4 α0 LΦ ≤ 1` and `4 Cg Kb α0 ≤ β0`, the expected ergodic objective gap satisfies an explicit
bound in terms of `α0`, `β0`, `T`, and the noise variances `Vf, Vg`. This differs from
[wang2017], Theorem 2, by establishing the bound on arbitrary real Hilbert spaces without
bounded-gradient assumptions. -/
@[main_result, cite wang2017 "Theorem 2, convex SCGD convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(1/(αT) + √(α²/β² + β + 1/(βT))) expected ergodic objective gap")]
theorem scgd_convex_ergodic_expected_objective_gap_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg R : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb) (hR : 0 ≤ R)
    (hVf : 0 ≤ Vf) (hVg : 0 ≤ Vg)
    (hcvx : ConvexOn ℝ univ Φ)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {α0 β0 : ℝ} (hα0 : 0 < α0) (hβ0 : 0 < β0) (hβ1 : β0 ≤ 1)
    (hstepL : 4 * α0 * (LΦ : ℝ) ≤ 1) (hratio : 4 * Cg * Kb * α0 ≤ β0)
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (hx_bound : ∀ n, ∀ᵐ ω ∂μ,
      ‖(scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀ n ω).1 - xStar‖ ≤ R)
    {T : ℕ} (hT : 0 < T) :
    let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
    let Ebar := 2 * ‖y₀ - g x₀‖ ^ 2 / (β0 * (T : ℝ)) +
      (4 * Cg ^ 2 * α0 ^ 2 / β0 ^ 2) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) + 4 * β0 * Vg
    (∫ ω, Φ ((range T).centerMass (fun _ ↦ α0) (fun t ↦ (p t ω).1)) - Φ xStar ∂μ) ≤
      ‖x₀ - xStar‖ ^ 2 / (α0 * (T : ℝ)) + 2 * R * Kb * Real.sqrt Ebar +
        2 * α0 * Kb ^ 2 * Ebar + α0 * Vf := by
  have _ := hVf; have _ := hVg
  let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
  let x : ℕ → Ω → E₁ := fun n ω ↦ (p n ω).1
  let y : ℕ → Ω → E₂ := fun n ω ↦ (p n ω).2
  let e : ℕ → ℝ := fun n ↦ ∫ ω, ‖y n ω - g (x n ω)‖ ^ 2 ∂μ
  let Ebar := 2 * ‖y₀ - g x₀‖ ^ 2 / (β0 * (T : ℝ)) +
    (4 * Cg ^ 2 * α0 ^ 2 / β0 ^ 2) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) + 4 * β0 * Vg
  have hfacts := mkSCGDFacts hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias (fun _ ↦ α0) (fun _ ↦ β0)
    ζ ξ x₀ y₀ hζm hζ2 hξm hξ2
  have hlower (u : E₁) : Φ xStar ≤ Φ u := by
    have h := hcvx.fderiv_apply_sub_le (mem_univ xStar) (mem_univ u) (hΦ xStar)
    rw [innerSL_apply_apply, hmin, inner_zero_left] at h; linarith
  have hgrad_le (u : E₁) : ‖G u (g u)‖ ^ 2 ≤ 2 * (LΦ : ℝ) * (Φ u - Φ xStar) := by
    by_cases hLpos : 0 < (LΦ : ℝ)
    · exact gradientStep_gradient_norm_sq_le_objective_gap hΦ hLΦ hLpos hlower u
    · have hL0 : (LΦ : ℝ) = 0 := le_antisymm (not_lt.mp hLpos) LΦ.coe_nonneg
      have hdist : ‖G u (g u) - G xStar (g xStar)‖ ≤ 0 := by
        simpa only [hL0, zero_mul] using hLΦ.norm_sub_le u xStar
      have h0 : G u (g u) = 0 := by
        have := norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _)); rwa [hmin, sub_zero] at this
      rw [h0, norm_zero, zero_pow two_ne_zero, hL0, mul_zero, zero_mul]
  -- Step 1: Bound the average tracking error `(1/T) ∑ e n ≤ Ebar`.
  have hratio_sq : 4 * Cg ^ 2 * Kb ^ 2 * α0 ^ 2 / β0 ≤ β0 / 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hratio 2
    rw [div_le_div_iff₀ hβ0 two_pos]; nlinarith
  have htr_step (n : ℕ) : (β0 / 2) * e n ≤ e n - e (n + 1) +
      (2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) + 2 * β0 ^ 2 * Vg := by
    have htr := scgd_tracking_error_one_step_le (α := fun _ ↦ α0) (β := fun _ ↦ β0)
      (x₀ := x₀) (y₀ := y₀) hCg hKb hΦ hLΦ hg_lip hG_cont hG_bias
      hζm hζ2 hζ_mean hζ_var hξm hξ2 hξ_mean hξ_var n hβ0 hβ1
    have hG_le : (∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) ≤
        2 * ((LΦ : ℝ) * R) ^ 2 + 2 * Kb ^ 2 * e n := by
      have hi1 : Integrable (fun ω ↦ ‖G (x n ω) (y n ω)‖ ^ 2) μ :=
        (hfacts.memLp_G n).norm.integrable_sq
      have hi2a : Integrable (fun _ : Ω ↦ 2 * ((LΦ : ℝ) * R) ^ 2) μ := integrable_const _
      have hi2b : Integrable (fun ω ↦ 2 * Kb ^ 2 * ‖y n ω - g (x n ω)‖ ^ 2) μ :=
        ((hfacts.memLp_y n).sub (hfacts.memLp_gx n)).norm.integrable_sq.const_mul (2 * Kb ^ 2)
      have hm : (∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) ≤
          ∫ ω, (2 * ((LΦ : ℝ) * R) ^ 2 + 2 * Kb ^ 2 * ‖y n ω - g (x n ω)‖ ^ 2) ∂μ := by
        refine integral_mono_ae hi1 (hi2a.fun_add hi2b) ?_
        filter_upwards [hx_bound n] with ω hxω
        have htri : ‖G (x n ω) (y n ω)‖ ≤
            ‖G (x n ω) (g (x n ω))‖ + ‖G (x n ω) (y n ω) - G (x n ω) (g (x n ω))‖ := by
          have := norm_add_le (G (x n ω) (g (x n ω)))
            (G (x n ω) (y n ω) - G (x n ω) (g (x n ω))); simpa using this
        have hGn : ‖G (x n ω) (g (x n ω))‖ ≤ (LΦ : ℝ) * R := by
          have hl := hLΦ.norm_sub_le (x n ω) xStar
          rw [hmin, sub_zero] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left hxω LΦ.coe_nonneg)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hGn
          (hG_bias (x n ω) (y n ω)))) 2
        nlinarith [sq_nonneg ((LΦ : ℝ) * R - Kb * ‖y n ω - g (x n ω)‖),
          mul_pow Kb ‖y n ω - g (x n ω)‖ 2]
      rw [integral_add hi2a hi2b, integral_const, probReal_univ, one_smul,
        integral_const_mul] at hm
      exact hm
    have hm2 := mul_le_mul_of_nonneg_left (add_le_add_right hG_le Vf)
      (by positivity : 0 ≤ 2 * Cg ^ 2 * α0 ^ 2 / β0)
    have he_nn : 0 ≤ e n := integral_nonneg fun ω ↦ sq_nonneg _
    have hcoeff : 4 * Cg ^ 2 * Kb ^ 2 * α0 ^ 2 / β0 * e n ≤ β0 / 2 * e n :=
      mul_le_mul_of_nonneg_right hratio_sq he_nn
    have htr_e : e (n + 1) ≤ (1 - β0) * e n +
        (2 * Cg ^ 2 * α0 ^ 2 / β0) * ((∫ ω, ‖G (x n ω) (y n ω)‖ ^ 2 ∂μ) + Vf) +
        2 * β0 ^ 2 * Vg := htr
    have hcoeff2 : (2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * Kb ^ 2 * e n) =
        (4 * Cg ^ 2 * Kb ^ 2 * α0 ^ 2 / β0) * e n := by ring
    linarith [htr_e, hm2, hcoeff, hcoeff2]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have he_avg : (∑ n ∈ range T, e n) / (T : ℝ) ≤ Ebar := by
    have htel : ∀ k, (β0 / 2) * ∑ n ∈ range k, e n ≤
        e 0 - e k + (k : ℝ) * ((2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) +
          2 * β0 ^ 2 * Vg) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, mul_add, Nat.cast_succ, add_mul, one_mul]; linarith [htr_step m]
    have h0 : e 0 = ‖y₀ - g x₀‖ ^ 2 := by
      simp [e, x, y, p, scgd_zero, integral_const, probReal_univ]
    have hT0 : 0 ≤ e T := integral_nonneg fun ω ↦ sq_nonneg _
    have htelT := htel T
    have hs : (β0 / 2) * ∑ n ∈ range T, e n ≤
        e 0 + (T : ℝ) * ((2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) +
          2 * β0 ^ 2 * Vg) := by linarith
    rw [h0] at hs
    have hdiv : (∑ n ∈ range T, e n) / (T : ℝ) ≤ (‖y₀ - g x₀‖ ^ 2 + (T : ℝ) *
        ((2 * Cg ^ 2 * α0 ^ 2 / β0) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) + 2 * β0 ^ 2 * Vg)) /
        (β0 / 2 * (T : ℝ)) := by rw [div_le_div_iff₀ hTpos (by positivity)]; nlinarith
    refine hdiv.trans_eq ?_; dsimp only [Ebar]; field_simp; ring
  have hrec (n : ℕ) : α0 * (∫ ω, Φ (x n ω) - Φ xStar ∂μ) ≤
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) - (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) +
        2 * R * Kb * α0 * Real.sqrt (e n) + 2 * α0 ^ 2 * Kb ^ 2 * e n + α0 ^ 2 * Vf :=
    scgd_convex_one_step_dist_le hCg hKb hR hcvx hΦ hLΦ hmin hg_lip hG_cont hG_bias
      hα0 hstepL hζm hζ2 hξm hξ2 hξ_mean hξ_var hfacts n (hx_bound n)
  have htel : ∀ k, α0 * ∑ n ∈ range k, ∫ ω, Φ (x n ω) - Φ xStar ∂μ ≤
      (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) - (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        2 * R * Kb * α0 * (∑ n ∈ range k, Real.sqrt (e n)) +
        2 * α0 ^ 2 * Kb ^ 2 * (∑ n ∈ range k, e n) + (k : ℝ) * α0 ^ 2 * Vf := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add, Nat.cast_succ]
      linarith [hrec m]
  have h0 : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ = ‖x₀ - xStar‖ ^ 2 := by
    simp [x, p, scgd_zero, integral_const, probReal_univ]
  have hT0 : 0 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_sqrt : (∑ n ∈ range T, Real.sqrt (e n)) / (T : ℝ) ≤ Real.sqrt Ebar := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := range T) (f := fun n ↦ Real.sqrt (e n))
    rw [card_range] at hcs
    have hsq_eq : ∑ n ∈ range T, Real.sqrt (e n) ^ 2 = ∑ n ∈ range T, e n :=
      sum_congr rfl fun n _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hsq_eq] at hcs
    have hsq_div : ((∑ n ∈ range T, Real.sqrt (e n)) / (T : ℝ)) ^ 2 ≤ Ebar := by
      rw [div_pow, div_le_iff₀ (pow_pos hTpos 2)]
      have hmul_T : (T : ℝ) * ∑ n ∈ range T, e n =
          (T : ℝ) ^ 2 * ((∑ n ∈ range T, e n) / (T : ℝ)) := by
        rw [pow_two, mul_assoc, mul_div_cancel₀ _ hTpos.ne']
      calc (∑ n ∈ range T, Real.sqrt (e n)) ^ 2 ≤ (T : ℝ) * ∑ n ∈ range T, e n := hcs
        _ = (T : ℝ) ^ 2 * ((∑ n ∈ range T, e n) / (T : ℝ)) := hmul_T
        _ ≤ (T : ℝ) ^ 2 * Ebar := mul_le_mul_of_nonneg_left he_avg (sq_nonneg (T : ℝ))
        _ = Ebar * (T : ℝ) ^ 2 := mul_comm _ _
    exact Real.le_sqrt_of_sq_le hsq_div
  have havg_gap : (∫ ω, Φ ((range T).centerMass (fun _ ↦ α0) (fun t ↦ x t ω)) - Φ xStar ∂μ) ≤
      (∑ n ∈ range T, ∫ ω, Φ (x n ω) - Φ xStar ∂μ) / (T : ℝ) :=
    integral_le_avg_of_sum_le hT
      ((hfacts.integrable_centerMass_obj (fun _ ↦ α0) T).sub' (integrable_const _))
      (fun n ↦ (hfacts.integrable_obj n).sub' (integrable_const (Φ xStar)))
      (fun ω ↦ centerMass_const_gap_le hcvx xStar (fun t ↦ x t ω) hα0 hT)
  have hbound_div : (∑ n ∈ range T, ∫ ω, Φ (x n ω) - Φ xStar ∂μ) / (T : ℝ) ≤
      ‖x₀ - xStar‖ ^ 2 / (α0 * (T : ℝ)) +
        2 * R * Kb * ((∑ n ∈ range T, Real.sqrt (e n)) / (T : ℝ)) +
        2 * α0 * Kb ^ 2 * ((∑ n ∈ range T, e n) / (T : ℝ)) + α0 * Vf := by
    have htelT := htel T
    have hs : α0 * ∑ n ∈ range T, ∫ ω, Φ (x n ω) - Φ xStar ∂μ ≤
        (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
          2 * R * Kb * α0 * (∑ n ∈ range T, Real.sqrt (e n)) +
          2 * α0 ^ 2 * Kb ^ 2 * (∑ n ∈ range T, e n) + (T : ℝ) * α0 ^ 2 * Vf := by linarith
    rw [h0] at hs
    have hdiv := div_le_div_of_nonneg_right hs (mul_pos hα0 hTpos).le
    have hl : (α0 * ∑ n ∈ range T, ∫ ω, Φ (x n ω) - Φ xStar ∂μ) / (α0 * (T : ℝ)) =
        (∑ n ∈ range T, ∫ ω, Φ (x n ω) - Φ xStar ∂μ) / (T : ℝ) := by field_simp
    rw [hl] at hdiv; refine hdiv.trans_eq ?_; field_simp
  refine havg_gap.trans (hbound_div.trans ?_)
  gcongr

/-- **`O(T^{-1/4})` ergodic objective gap for smooth convex SCGD.**
Choosing `α0 = cα / T^{3/4}` and `β0 = cβ / √T` yields an explicit `O(T^{-1/4})` expected
ergodic objective gap on arbitrary real Hilbert spaces. This differs from [wang2017], Theorem 2,
by giving explicit constants for the coupled tracking-error and ergodic-gap bound without
bounded-gradient assumptions. -/
@[main_result, cite wang2017 "Theorem 2, O(T^{-1/4}) convex SCGD rate" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(T^{-1/4}) expected ergodic objective gap")]
theorem scgd_convex_inv_fourth_root_expected_objective_gap_le {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Φ : E₁ → ℝ} {g : E₁ → E₂} {G : E₁ → E₂ → E₁}
    {Cg Kb Vf Vg R : ℝ} {LΦ : NNReal} (hCg : 0 ≤ Cg) (hKb : 0 ≤ Kb) (hR : 0 ≤ R)
    (hVf : 0 ≤ Vf) (hVg : 0 ≤ Vg)
    (hcvx : ConvexOn ℝ univ Φ)
    (hΦ : ∀ x, HasFDerivAt Φ (innerSL ℝ (G x (g x))) x)
    (hLΦ : LipschitzWith LΦ (fun x ↦ G x (g x)))
    {xStar : E₁} (hmin : G xStar (g xStar) = 0)
    (hg_lip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ Cg * ‖x₁ - x₂‖)
    (hG_cont : Continuous (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hG_bias : ∀ x y, ‖G x y - G x (g x)‖ ≤ Kb * ‖y - g x‖)
    {cα cβ : ℝ} (hcα : 0 < cα) (hcβ : 0 < cβ)
    {T : ℕ} (hT : 0 < T)
    (hTβ : cβ ^ 2 ≤ (T : ℝ))
    (hTL : 4 * cα * (LΦ : ℝ) ≤ (T : ℝ) ^ ((3 : ℝ) / 4))
    (hratio : 4 * Cg * Kb * cα ≤ cβ * (T : ℝ) ^ ((1 : ℝ) / 4))
    {ζ : ℕ → Ω → E₂} {ξ : ℕ → Ω → E₁} {x₀ : E₁} {y₀ : E₂}
    (hζm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ζ n)) (hζ2 : ∀ n, MemLp (ζ n) 2 μ)
    (hζ_mean : ∀ n, μ[ζ n | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, μ[fun ω ↦ ‖ζ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vg)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_mean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ Vf)
    (hx_bound : ∀ n, ∀ᵐ ω ∂μ,
      ‖(scgd g G (fun _ ↦ cα / (T : ℝ) ^ ((3 : ℝ) / 4))
        (fun _ ↦ cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) ζ ξ x₀ y₀ n ω).1 - xStar‖ ≤ R) :
    let α0 := cα / (T : ℝ) ^ ((3 : ℝ) / 4)
    let β0 := cβ / (T : ℝ) ^ ((1 : ℝ) / 2)
    let p := scgd g G (fun _ ↦ α0) (fun _ ↦ β0) ζ ξ x₀ y₀
    let C := 2 * ‖y₀ - g x₀‖ ^ 2 / cβ +
      (4 * Cg ^ 2 * cα ^ 2 / cβ ^ 2) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) + 4 * cβ * Vg
    (∫ ω, Φ ((range T).centerMass (fun _ ↦ α0) (fun t ↦ (p t ω).1)) - Φ xStar ∂μ) ≤
      (‖x₀ - xStar‖ ^ 2 / cα + 2 * R * Kb * Real.sqrt C + 2 * cα * Kb ^ 2 * C + cα * Vf) /
        (T : ℝ) ^ ((1 : ℝ) / 4) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hr14_pos : 0 < (T : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hTpos _
  have hr12_pos : 0 < (T : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hTpos _
  have hr34_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hTpos _
  have hα0 : 0 < cα / (T : ℝ) ^ ((3 : ℝ) / 4) := div_pos hcα hr34_pos
  have hβ0 : 0 < cβ / (T : ℝ) ^ ((1 : ℝ) / 2) := div_pos hcβ hr12_pos
  have hβ1 : cβ / (T : ℝ) ^ ((1 : ℝ) / 2) ≤ 1 := by
    rw [div_le_one hr12_pos, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hcβ.le]
    exact Real.sqrt_le_sqrt hTβ
  have hstepL : 4 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * (LΦ : ℝ) ≤ 1 := by
    rw [show 4 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * (LΦ : ℝ) =
      (4 * cα * (LΦ : ℝ)) / (T : ℝ) ^ ((3 : ℝ) / 4) by ring, div_le_one hr34_pos]
    exact hTL
  have hrat : 4 * Cg * Kb * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) ≤ cβ / (T : ℝ) ^ ((1 : ℝ) / 2) := by
    have hpow : (T : ℝ) ^ ((3 : ℝ) / 4) = (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hTpos]; norm_num
    rw [hpow, show 4 * Cg * Kb * (cα / ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4))) =
      (4 * Cg * Kb * cα) / ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 4)) by ring,
      div_le_div_iff₀ (mul_pos hr12_pos hr14_pos) hr12_pos]
    nlinarith [hr12_pos]
  have hmain := scgd_convex_ergodic_expected_objective_gap_le (x₀ := x₀) (y₀ := y₀)
    hCg hKb hR hVf hVg hcvx hΦ hLΦ
    hmin hg_lip hG_cont hG_bias hα0 hβ0 hβ1 hstepL hrat hζm hζ2 hζ_mean hζ_var
    hξm hξ2 hξ_mean hξ_var hx_bound hT
  set C := 2 * ‖y₀ - g x₀‖ ^ 2 / cβ +
    (4 * Cg ^ 2 * cα ^ 2 / cβ ^ 2) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) + 4 * cβ * Vg
  have hC_nn : 0 ≤ C := by positivity
  have hEbar_eq : 2 * ‖y₀ - g x₀‖ ^ 2 / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ)) +
      (4 * Cg ^ 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 /
        (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) ^ 2) * (2 * ((LΦ : ℝ) * R) ^ 2 + Vf) +
      4 * (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) * Vg = C / (T : ℝ) ^ ((1 : ℝ) / 2) := by
    have hp1 : (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) = (T : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hp2 : ((T : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (T : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; norm_num
    have hp3 : ((T : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (T : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; norm_num
    have hp4 : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hTpos.le (by norm_num)]; norm_num
    have h1 : 2 * ‖y₀ - g x₀‖ ^ 2 / (cβ / (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ)) =
        (2 * ‖y₀ - g x₀‖ ^ 2 / cβ) / (T : ℝ) ^ ((1 : ℝ) / 2) := by
      have : cβ / (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) = cβ * (T : ℝ) ^ ((1 : ℝ) / 2) := by
        calc cβ / (T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ)
            = cβ / (T : ℝ) ^ ((1 : ℝ) / 2) *
                ((T : ℝ) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hp1]
          _ = cβ * (T : ℝ) ^ ((1 : ℝ) / 2) := by field_simp
      rw [this, div_mul_eq_div_div]
    have h2 : (4 * Cg ^ 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 /
        (cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) ^ 2) =
        (4 * Cg ^ 2 * cα ^ 2 / cβ ^ 2) / (T : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [div_pow, div_pow, hp2, hp3, hp4]; field_simp
    rw [h1, h2]; dsimp only [C]; ring
  have hsqrt_eq : Real.sqrt (C / (T : ℝ) ^ ((1 : ℝ) / 2)) =
      Real.sqrt C / (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_div hC_nn, Real.sqrt_eq_rpow ((T : ℝ) ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul hTpos.le]; norm_num
  have hterm1 : ‖x₀ - xStar‖ ^ 2 / (cα / (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ)) =
      (‖x₀ - xStar‖ ^ 2 / cα) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
    have hp : (T : ℝ) = (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hTpos]; norm_num
    have : cα / (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) = cα * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      calc cα / (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ)
          = cα / (T : ℝ) ^ ((3 : ℝ) / 4) *
              ((T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4)) := by rw [← hp]
        _ = cα * (T : ℝ) ^ ((1 : ℝ) / 4) := by field_simp
    rw [this, div_mul_eq_div_div]
  have hmain' : (∫ ω, Φ ((range T).centerMass (fun _ ↦ cα / (T : ℝ) ^ ((3 : ℝ) / 4))
        (fun t ↦ (scgd g G (fun _ ↦ cα / (T : ℝ) ^ ((3 : ℝ) / 4))
          (fun _ ↦ cβ / (T : ℝ) ^ ((1 : ℝ) / 2)) ζ ξ x₀ y₀ t ω).1)) - Φ xStar ∂μ) ≤
      ‖x₀ - xStar‖ ^ 2 / (cα / (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ)) +
        2 * R * Kb * Real.sqrt (C / (T : ℝ) ^ ((1 : ℝ) / 2)) +
        2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * Kb ^ 2 * (C / (T : ℝ) ^ ((1 : ℝ) / 2)) +
        cα / (T : ℝ) ^ ((3 : ℝ) / 4) * Vf := by
    convert hmain using 2
    rw [hEbar_eq]
  clear hmain
  refine hmain'.trans ?_
  have h14_le_12 : (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (T : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h14_le_34 : (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (T : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have h14_le_54 : (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 2) :=
    h14_le_34.trans (le_mul_of_one_le_right hr34_pos.le (Real.one_le_rpow hT1 (by norm_num)))
  rw [hterm1, hsqrt_eq]
  have ht3 : 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * Kb ^ 2 * (C / (T : ℝ) ^ ((1 : ℝ) / 2)) ≤
      (2 * cα * Kb ^ 2 * C) / (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show 2 * (cα / (T : ℝ) ^ ((3 : ℝ) / 4)) * Kb ^ 2 * (C / (T : ℝ) ^ ((1 : ℝ) / 2)) =
      (2 * cα * Kb ^ 2 * C) / ((T : ℝ) ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 2)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hr14_pos h14_le_54
  have ht4 : cα / (T : ℝ) ^ ((3 : ℝ) / 4) * Vf ≤ cα * Vf / (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hr14_pos h14_le_34
  have hsum : (‖x₀ - xStar‖ ^ 2 / cα + 2 * R * Kb * Real.sqrt C + 2 * cα * Kb ^ 2 * C +
      cα * Vf) / (T : ℝ) ^ ((1 : ℝ) / 4) =
      (‖x₀ - xStar‖ ^ 2 / cα) / (T : ℝ) ^ ((1 : ℝ) / 4) +
        2 * R * Kb * (Real.sqrt C / (T : ℝ) ^ ((1 : ℝ) / 4)) +
        (2 * cα * Kb ^ 2 * C) / (T : ℝ) ^ ((1 : ℝ) / 4) +
        cα * Vf / (T : ℝ) ^ ((1 : ℝ) / 4) := by ring
  linarith

end OptimizationDynamics.StochasticOptimization
