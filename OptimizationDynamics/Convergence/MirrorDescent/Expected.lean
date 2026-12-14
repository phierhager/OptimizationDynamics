/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorDescent.Stochastic
public import OptimizationDynamics.Probability.OracleNoise
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Stochastic mirror descent for convex objectives

The expected weighted regret of the actual prox iterates follows from the pathwise
mirror-descent estimate and conditional centering. Convexity turns the regret bound
into the corresponding objective bound for the weighted average.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProxOracleOn E}
  {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {ξ : ℕ → Ω → StrongDual ℝ E} {ℱ : Filtration ℕ mΩ}
  {f : E → ℝ} {x₀ u : E} {c : ℝ}

/-- The expected weighted objective error of stochastic mirror descent. This differs from
    [nemirovski2009] by using set-relative Bregman domains and the actual per-iteration
    second moments of the observations in place of a uniform bound. -/
@[main_result, cite nemirovski2009 "Section 2, mirror descent SA expectation bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := regret)
    (rate := "expected stepsize-weighted objective errors")]
theorem stochasticMirrorDescentOn_weighted_regret_in_expectation_le
    (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) (hη : ∀ t, 0 ≤ η t)
    (hsub : ∀ p ∈ P.domain, f p - f u ≤ F p (p - u))
    (hnoise : IsCenteredOracleNoise μ ℱ (stochasticMirrorDescentOn P F η ξ x₀) ξ)
    (hobj : ∀ t, Integrable (fun ω ↦ f (stochasticMirrorDescentOn P F η ξ x₀ t ω) - f u) μ)
    (hpair : ∀ t, Integrable (fun ω ↦ ξ t ω (stochasticMirrorDescentOn P F η ξ x₀ t ω - u)) μ)
    (hmom : ∀ t, Integrable
      (fun ω ↦ ‖F (stochasticMirrorDescentOn P F η ξ x₀ t ω) + ξ t ω‖ ^ 2) μ) (T : ℕ) :
    ∑ t ∈ range T, η t * (∫ ω, f (stochasticMirrorDescentOn P F η ξ x₀ t ω) - f u ∂μ) ≤
      P.regularizer.divergence u x₀ +
        ∑ t ∈ range T, η t ^ 2 *
          (∫ ω, ‖F (stochasticMirrorDescentOn P F η ξ x₀ t ω) + ξ t ω‖ ^ 2 ∂μ) / (4 * c) := by
  let x := stochasticMirrorDescentOn P F η ξ x₀
  let A := fun t ω ↦ η t * (f (x t ω) - f u)
  let B := fun t ω ↦ η t * ξ t ω (x t ω - u)
  let C := fun t ω ↦ η t ^ 2 * ‖F (x t ω) + ξ t ω‖ ^ 2 / (4 * c)
  have hA : Integrable (fun ω ↦ ∑ t ∈ range T, A t ω) μ :=
    integrable_finsetSum _ fun t _ ↦ (hobj t).const_mul _
  have hB : Integrable (fun ω ↦ ∑ t ∈ range T, B t ω) μ :=
    integrable_finsetSum _ fun t _ ↦ (hpair t).const_mul _
  have hC : Integrable (fun ω ↦ ∑ t ∈ range T, C t ω) μ :=
    integrable_finsetSum _ fun t _ ↦ ((hmom t).const_mul _).div_const _
  have hpath (ω : Ω) : (∑ t ∈ range T, A t ω) + ∑ t ∈ range T, B t ω ≤
      P.regularizer.divergence u x₀ + ∑ t ∈ range T, C t ω :=
    stochasticMirrorDescentOn_sum_add_noise_le hP hx₀ hu hc hD hη hsub T ω
  have hzero (t : ℕ) : ∫ ω, B t ω ∂μ = 0 := by
    have hz : (∫ ω, ξ t ω (x t ω - u) ∂μ) = 0 :=
      integral_apply_eq_zero (ℱ.le t) ((hnoise.query_adapted t).sub stronglyMeasurable_const)
        (hpair t) (hnoise.integrable t) (hnoise.condExp_eq_zero t)
    dsimp only [B]
    rw [integral_const_mul, hz, mul_zero]
  have hi := integral_mono (hA.add hB) ((integrable_const _).add hC) hpath
  change (∫ ω, (∑ t ∈ range T, A t ω) + ∑ t ∈ range T, B t ω ∂μ) ≤
    ∫ ω, P.regularizer.divergence u x₀ + ∑ t ∈ range T, C t ω ∂μ at hi
  rw [integral_add hA hB, integral_add (integrable_const _) hC, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ (fun t _ ↦ (hpair t).const_mul (η t)), sum_eq_zero
      (fun t _ ↦ hzero t), add_zero] at hi
  rw [integral_finsetSum _ (fun t _ ↦ (hobj t).const_mul (η t)),
    integral_finsetSum _ (fun t _ ↦ ((hmom t).const_mul (η t ^ 2)).div_const (4 * c))] at hi
  simpa only [A, C, x, integral_const_mul, integral_div] using hi

/-- The expected objective error of the weighted average of the stochastic mirror-descent
    queries is bounded by the initial Bregman divergence and the accumulated second moments,
    divided by the total stepsize. Choosing constant steps proportional to the inverse square
    root of the horizon and bounded second moments gives the usual O(1/√T) estimate.
    This differs from [nemirovski2009] by its set-relative oracle and individual moment bounds. -/
@[main_result, cite nemirovski2009 "Section 2, mirror descent SA expectation bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := inExpectation)
    (rate := "ergodic: initial divergence plus weighted oracle second moments over total stepsize")]
theorem stochasticMirrorDescentOn_ergodic_objective_gap_in_expectation_le
    (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) (hη : ∀ t, 0 ≤ η t)
    (hf : ConvexOn ℝ P.feasible f) (hsub : ∀ p ∈ P.domain, f p - f u ≤ F p (p - u))
    (hnoise : IsCenteredOracleNoise μ ℱ (stochasticMirrorDescentOn P F η ξ x₀) ξ)
    (hobj : ∀ t, Integrable (fun ω ↦ f (stochasticMirrorDescentOn P F η ξ x₀ t ω) - f u) μ)
    (hpair : ∀ t, Integrable (fun ω ↦ ξ t ω (stochasticMirrorDescentOn P F η ξ x₀ t ω - u)) μ)
    (hmom : ∀ t, Integrable
      (fun ω ↦ ‖F (stochasticMirrorDescentOn P F η ξ x₀ t ω) + ξ t ω‖ ^ 2) μ)
    {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t)
    (havg : Integrable (fun ω ↦ f ((range T).centerMass η
      (fun t ↦ stochasticMirrorDescentOn P F η ξ x₀ t ω)) - f u) μ) :
    (∫ ω, f ((range T).centerMass η (fun t ↦ stochasticMirrorDescentOn P F η ξ x₀ t ω)) - f u ∂μ) ≤
      (P.regularizer.divergence u x₀ + ∑ t ∈ range T, η t ^ 2 *
        (∫ ω, ‖F (stochasticMirrorDescentOn P F η ξ x₀ t ω) + ξ t ω‖ ^ 2 ∂μ) / (4 * c)) /
        ∑ t ∈ range T, η t := by
  let x := stochasticMirrorDescentOn P F η ξ x₀
  let L := ∑ t ∈ range T, η t
  have hpoint (ω : Ω) : L * (f ((range T).centerMass η (fun t ↦ x t ω)) - f u) ≤
      ∑ t ∈ range T, η t * (f (x t ω) - f u) :=
    stochasticMirrorDescentOn_objective_average_mul_le (F := F) (ξ := ξ) hx₀ hη hf hT ω
  have hbound := integral_mono (havg.const_mul L)
    (integrable_finsetSum _ fun t _ ↦ (hobj t).const_mul (η t)) hpoint
  rw [integral_const_mul, integral_finsetSum _ (fun t _ ↦ (hobj t).const_mul (η t))] at hbound
  simp only [integral_const_mul] at hbound
  apply (le_div_iff₀ hT).mpr
  rw [mul_comm]
  exact hbound.trans (stochasticMirrorDescentOn_weighted_regret_in_expectation_le hP hx₀ hu hc hD hη
    hsub hnoise hobj hpair hmom T)

/-- With a constant stepsize and a second moment bounded by an affine function
of the expected objective gap, the average has an explicit inverse-horizon
term and a noise term. The bound differs from [gower2019] by using a Bregman
prox step and by imposing the moment inequality in expectation along the
queried states. -/
@[main_result, cite gower2019 "Expected smoothness and the stochastic gradient second moment"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := inExpectation)
    (rate := "Ergodic O(1/T) objective gap under weak growth with zero additive noise")]
theorem stochasticMirrorDescentOn_ergodic_objective_gap_in_expectation_le_of_weak_growth
    {α σ δ : ℝ} (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2)
    (hδ : 0 < δ) (hadm : 0 < δ - δ ^ 2 * α / (4 * c))
    (hf : ConvexOn ℝ P.feasible f) (hsub : ∀ p ∈ P.domain, f p - f u ≤ F p (p - u))
    (hnoise : IsCenteredOracleNoise μ ℱ (stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀) ξ)
    (hobj : ∀ t, Integrable
      (fun ω ↦ f (stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω) - f u) μ)
    (hpair : ∀ t, Integrable
      (fun ω ↦ ξ t ω (stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω - u)) μ)
    (hmom : ∀ t, Integrable
      (fun ω ↦ ‖F (stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω) + ξ t ω‖ ^ 2) μ)
    (hgrowth : ∀ t, (∫ ω, ‖F (stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω) + ξ t ω‖ ^ 2 ∂μ) ≤
      α * (∫ ω, f (stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω) - f u ∂μ) + σ)
    {T : ℕ} (hT : 0 < T)
    (havg : Integrable (fun ω ↦ f ((range T).centerMass (fun _ ↦ δ)
      (fun t ↦ stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω)) - f u) μ) :
    (∫ ω, f ((range T).centerMass (fun _ ↦ δ)
      (fun t ↦ stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀ t ω)) - f u ∂μ) ≤
      (P.regularizer.divergence u x₀ + (T : ℝ) * (δ ^ 2 * σ / (4 * c))) /
        ((T : ℝ) * (δ - δ ^ 2 * α / (4 * c))) := by
  let x := stochasticMirrorDescentOn P F (fun _ ↦ δ) ξ x₀
  let gap (t : ℕ) := ∫ ω, f (x t ω) - f u ∂μ
  let moment (t : ℕ) := ∫ ω, ‖F (x t ω) + ξ t ω‖ ^ 2 ∂μ
  let avg (ω : Ω) := f ((range T).centerMass (fun _ ↦ δ) (fun t ↦ x t ω)) - f u
  let r := δ ^ 2 / (4 * c)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum : ∑ _t ∈ range T, δ = (T : ℝ) * δ := by simp
  have hnon : 0 < ∑ _t ∈ range T, δ := by rw [hsum]; positivity
  have hpt ω : ((T : ℝ) * δ) * avg ω ≤ ∑ t ∈ range T, δ * (f (x t ω) - f u) := by
    rw [← hsum]
    exact stochasticMirrorDescentOn_objective_average_mul_le (F := F) (ξ := ξ) hx₀
      (fun _ ↦ hδ.le) hf hnon ω
  have hmean := integral_mono (havg.const_mul ((T : ℝ) * δ))
    (integrable_finsetSum _ fun t _ ↦ (hobj t).const_mul δ) hpt
  change (∫ ω, ((T : ℝ) * δ) * avg ω ∂μ) ≤ ∫ ω, ∑ t ∈ range T, δ * (f (x t ω) - f u) ∂μ at hmean
  rw [integral_const_mul, integral_finsetSum _ (fun t _ ↦ (hobj t).const_mul δ)] at hmean
  simp only [integral_const_mul] at hmean
  have hj : (T : ℝ) * (∫ ω, avg ω ∂μ) ≤ ∑ t ∈ range T, gap t := by
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_sum]
    change δ * ((T : ℝ) * (∫ ω, avg ω ∂μ)) ≤ ∑ t ∈ range T, δ * gap t
    linarith only [hmean]
  have hreg := stochasticMirrorDescentOn_weighted_regret_in_expectation_le hP hx₀ hu hc hD
    (fun _ ↦ hδ.le) hsub hnoise hobj hpair hmom T
  have hcontrol : ∑ t ∈ range T, r * moment t ≤
      r * α * (∑ t ∈ range T, gap t) + (T : ℝ) * (r * σ) := by
    calc
      _ ≤ ∑ t ∈ range T, r * (α * gap t + σ) := sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (hgrowth t) hr
      _ = _ := by
        simp only [mul_add, ← mul_assoc, sum_add_distrib, ← mul_sum, sum_const,
          card_range, nsmul_eq_mul]
        ring
  have hreg' : δ * (∑ t ∈ range T, gap t) ≤ P.regularizer.divergence u x₀ +
      ∑ t ∈ range T, r * moment t := by
    rw [mul_sum]
    simpa only [gap, x, r, moment, div_mul_eq_mul_div] using hreg
  have hadm' : 0 < δ - r * α := by simpa only [r, div_mul_eq_mul_div] using hadm
  have hbound := mul_le_mul_of_nonneg_left hj hadm'.le
  have hfinal : (∫ ω, avg ω ∂μ) ≤
      (P.regularizer.divergence u x₀ + (T : ℝ) * (r * σ)) / ((T : ℝ) * (δ - r * α)) := by
    apply (le_div_iff₀ (mul_pos hn hadm')).mpr
    nlinarith only [hreg', hcontrol, hbound]
  simpa only [r, div_mul_eq_mul_div] using hfinal

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_expected_regret_le :=
  OptimizationDynamics.stochasticMirrorDescentOn_weighted_regret_in_expectation_le

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_expected_objective_average_le :=
  OptimizationDynamics.stochasticMirrorDescentOn_ergodic_objective_gap_in_expectation_le

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_expected_objective_average_le_of_weak_growth :=
  stochasticMirrorDescentOn_ergodic_objective_gap_in_expectation_le_of_weak_growth

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_ergodicObjectiveGap_inExpectation_le :=
  OptimizationDynamics.stochasticMirrorDescentOn_ergodic_objective_gap_in_expectation_le

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_ergodicObjectiveGap_inExpectation_le_of_weakGrowth :=
  stochasticMirrorDescentOn_ergodic_objective_gap_in_expectation_le_of_weak_growth

@[deprecated (since := "2026-12-13")]
alias stochasticMirrorDescentOn_weightedRegret_inExpectation_le :=
  OptimizationDynamics.stochasticMirrorDescentOn_weighted_regret_in_expectation_le

end OptimizationDynamics
