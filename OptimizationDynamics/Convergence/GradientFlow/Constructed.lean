/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientFlow.Constructed
public import OptimizationDynamics.Operator.Basic
public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Convergence.GradientFlow.Basic
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.VI.StrongMonotone.Hilbert
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-! # Raw-data guarantees for actual globally Lipschitz gradient flows

The actual paths come from proved global ODE existence. The estimates reuse
the existing gradient-flow calculus. Strong monotonicity constructs a stationary
point through VI existence; global PL and an objective floor construct a minimum
through the already proved finite-length discrete minimizing trajectory.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {F : H → H} {f : H → ℝ} {L : NNReal} {μ fmin : ℝ}

private theorem tendsto_exp_gradient_decay (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t)) atTop (𝓝 0) := by
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos (show 0 < 2 * μ by positivity)).2 tendsto_id)
  simpa only [Function.comp_def, id_eq, neg_mul] using hh

/-- Original convexity, gradient and Lipschitz data construct an actual entire
path with the inverse-time objective bound against every comparator. This
differs from [su2016] by supplying the path through proved global ODE existence
rather than assuming a trajectory satisfying the differential equation. -/
@[main_result, cite su2016 "Introduction, ordinary gradient flow" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientFlow) (mode := lastIterate)
    (rate := "Actual constructed flow objective gap at most initial squared distance/(2t)")]
theorem gradientFlow_objective_gap_le_inv_time (hLip : LipschitzWith L F)
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (x₀ p : H) {t : ℝ} (ht : 0 < t) :
    f (gradientFlow hLip x₀ t) - f p ≤ ‖x₀ - p‖ ^ 2 / (2 * t) := by
  simpa only [gradientFlow_zero] using
    (gradientFlow_isGradientFlow hLip x₀).objective_gap_le_inv_time hf hF ht

/-- A positive global PL inequality, an objective floor and actual Lipschitz
gradient data construct a global minimum and exponential objective convergence
of the actual continuous path. This differs from [karimi2016] by constructing
both a minimum and the continuous trajectory, and applying the proved flow
dissipation estimate. The minimum uses the existing finite-length construction
of [paperlib2026x]. Neither convexity nor a supplied minimum or trajectory is needed. -/
@[main_result, cite karimi2016 "Section 2, the PL inequality" (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientFlow) (mode := lastIterate)
    (rate := "Constructed minimum and exponential objective convergence of actual global flows")]
theorem gradientFlow_exists_minimum_tendsto_of_pl (hLip : LipschitzWith L F)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) (hμ : 0 < μ)
    (hPL : IsPolyakLojasiewicz μ f F fmin) (hlower : ∀ z, fmin ≤ f z) (x₀ : H) :
    ∃ p : H, IsMinOn f univ p ∧ f p = fmin ∧
      (∀ t : ℝ, 0 ≤ t → f (gradientFlow hLip x₀ t) - fmin ≤
        Real.exp (-2 * μ * t) * (f x₀ - fmin)) ∧
      Tendsto (fun t ↦ f (gradientFlow hLip x₀ t)) atTop (𝓝 fmin) := by
  have hLip' : LipschitzWith (L + 1) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (hLip.dist_le_mul x y).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    simp only [NNReal.coe_add, NNReal.coe_one]
    linarith
  let b : ℝ := (L : ℝ) + μ + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hη : 0 < b⁻¹ := inv_pos.mpr hb
  have hηL : b⁻¹ * ((L + 1 : NNReal) : ℝ) ≤ 1 := by
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hb).2
    simp only [one_mul, NNReal.coe_add, NNReal.coe_one]
    dsimp [b]
    linarith
  have hημ : b⁻¹ * μ ≤ 1 := by
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hb).2
    dsimp [b]
    have := L.coe_nonneg
    linarith
  obtain ⟨p, _, hp, _, _⟩ := gradientDescent_tendsto_minimum_of_pl
    (η := b⁻¹) hF hLip' (by positivity) hμ hPL hlower hη hηL hημ x₀
  have hmin : IsMinOn f univ p := by
    intro z _
    change f p ≤ f z
    rw [hp]
    exact hlower z
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      f (gradientFlow hLip x₀ t) - fmin ≤ Real.exp (-2 * μ * t) * (f x₀ - fmin) := by
    simpa only [gradientFlow_zero] using
      (gradientFlow_isGradientFlow hLip x₀).objective_gap_exponential_decay_of_pl hF hPL ht
  refine ⟨p, hmin, hp, hbound, ?_⟩
  have hr : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t) * (f x₀ - fmin)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_exp_gradient_decay hμ).mul_const (f x₀ - fmin)
  have hgap : Tendsto (fun t ↦ f (gradientFlow hLip x₀ t) - fmin) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦
      sub_nonneg.mpr (hlower (gradientFlow hLip x₀ t))) ?_ hr
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound t ht
  simpa only [sub_add_cancel, zero_add] using hgap.add_const fmin

/-- A positively strongly monotone Lipschitz field constructs a unique stationary
point and all actual negative-field trajectories converge to it with the
exponential distance estimate. This differs from [ambrosio2008] by constructing
the stationary point through reflexive VI existence and the paths through global
ODE existence, rather than supplying a stationary point or solution family. -/
@[main_result, cite ambrosio2008 "Chapter 1, contraction of convex gradient flows"
    (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := gradientFlow) (mode := lastIterate)
    (rate := "Constructed stationary point and exponential convergence of actual flows")]
theorem gradientFlow_exists_stationary_tendsto_of_strongly_monotone
    (hLip : LipschitzWith L F) (hμ : 0 < μ)
    (hstrong : IsStronglyMonotoneOn μ (fun z ↦ innerSL ℝ (F z)) univ) :
    ∃ p : H, F p = 0 ∧ (∀ q : H, F q = 0 → q = p) ∧
      ∀ x₀ : H,
        (∀ t : ℝ, 0 ≤ t → ‖gradientFlow hLip x₀ t - p‖ ^ 2 ≤
          Real.exp (-2 * μ * t) * ‖x₀ - p‖ ^ 2) ∧
        Tendsto (gradientFlow hLip x₀) atTop (𝓝 p) := by
  obtain ⟨p, hp, huniq⟩ := VI.exists_unique_zero_of_continuous_of_isStronglyMonotoneOn
    hLip.continuous hμ hstrong
  refine ⟨p, hp, huniq, fun x₀ ↦ ?_⟩
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖gradientFlow hLip x₀ t - p‖ ^ 2 ≤
      Real.exp (-2 * μ * t) * ‖x₀ - p‖ ^ 2 := by
    simpa only [gradientFlow_zero] using
      (gradientFlow_isGradientFlow hLip x₀).exponential_contraction hstrong hp ht
  refine ⟨hbound, ?_⟩
  have hr : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t) * ‖x₀ - p‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_exp_gradient_decay hμ).mul_const (‖x₀ - p‖ ^ 2)
  have hsquare : Tendsto (fun t ↦ ‖gradientFlow hLip x₀ t - p‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ sq_nonneg _) ?_ hr
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound t ht
  have hnorm : Tendsto (fun t ↦ ‖gradientFlow hLip x₀ t - p‖) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm] using hnorm)

end OptimizationDynamics
