/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Probability.Moments.SubGaussian
public import OptimizationDynamics.Dynamics.MirrorDescent.Stochastic
import OptimizationDynamics.Probability.ConditionalSubgaussian

/-!
# High-probability convex stochastic mirror descent

Along the same weighted average of query points as the expectation theorem,
the predictable comparator pairing controls the one-sided deviation.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProxOracleOn E}
  {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {ξ : ℕ → Ω → StrongDual ℝ E} {ℱ : Filtration ℕ mΩ}
  {f : E → ℝ} {x₀ u : E} {c : ℝ}

/-- The averaged objective gap has a sub-Gaussian tail around its pathwise quadratic budget.
This differs from [nemirovski2009] by using a conditional moment-generating-function hypothesis
on the signed comparator pairing, a deterministic bound on the quadratic cost, and general
nonnegative steps on a set-relative prox oracle. -/
@[main_result, cite nemirovski2009 "Section 2, mirror descent SA probability estimate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := highProbability)
    (rate := "sub-Gaussian deviation of the averaged objective error")]
theorem stochasticMirrorDescentOn_high_probability_objective_gap
    (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) (hη : ∀ t, 0 ≤ η t)
    (hf : ConvexOn ℝ P.feasible f) (hsub : ∀ p ∈ P.domain, f p - f u ≤ F p (p - u))
    {ν : ℕ → NNReal}
    (hmeas : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ -(η t * ξ t ω (stochasticMirrorDescentOn P F η ξ x₀ t ω - u))))
    (hν : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t)
      (fun ω ↦ -(η t * ξ t ω (stochasticMirrorDescentOn P F η ξ x₀ t ω - u))) (ν t) μ)
    {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t) {B r : ℝ}
    (hB : ∀ᵐ ω ∂μ, ∑ t ∈ range T, η t ^ 2 *
      ‖F (stochasticMirrorDescentOn P F η ξ x₀ t ω) + ξ t ω‖ ^ 2 / (4 * c) ≤ B) (hr : 0 ≤ r) :
    μ.real {ω | (P.regularizer.divergence u x₀ + B + r) / (∑ t ∈ range T, η t) <
      f ((range T).centerMass η (fun t ↦ stochasticMirrorDescentOn P F η ξ x₀ t ω)) - f u} ≤
      Real.exp (-r ^ 2 / (2 * ∑ t ∈ range T, (ν t : ℝ))) := by
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans
    (measureReal_sum_range_ge_le_of_conditional_succ hmeas hν T hr)
  filter_upwards [hB] with ω hcost
  intro hbad
  let x := stochasticMirrorDescentOn P F η ξ x₀
  let L := ∑ t ∈ range T, η t
  change (P.regularizer.divergence u x₀ + B + r) / L <
    f ((range T).centerMass η (fun t ↦ x t ω)) - f u at hbad
  have hmul := stochasticMirrorDescentOn_objective_average_mul_le
    (F := F) (ξ := ξ) (u := u) hx₀ hη hf hT ω
  have hlt := (div_lt_iff₀ hT).mp hbad
  have hpath := stochasticMirrorDescentOn_sum_add_noise_le (ξ := ξ) hP hx₀ hu hc hD hη hsub T ω
  change r ≤ ∑ t ∈ range T, -(η t * ξ t ω (x t ω - u))
  rw [sum_neg_distrib]
  linarith

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_measureReal_objective_average_gt_le :=
  stochasticMirrorDescentOn_high_probability_objective_gap

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_highProbabilityObjectiveGap :=
  OptimizationDynamics.stochasticMirrorDescentOn_high_probability_objective_gap

end OptimizationDynamics
