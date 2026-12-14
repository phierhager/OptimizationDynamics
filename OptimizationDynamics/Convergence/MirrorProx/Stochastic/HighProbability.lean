/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Stochastic.Ergodic
public import OptimizationDynamics.VI.Gap
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Probability.Moments.SubGaussian
import OptimizationDynamics.Probability.ConditionalSubgaussian

/-!
# High-probability Minty gap of stochastic mirror-prox

The ghost prox iterate reduces the supremum over test points to one scalar
conditional martingale pairing. A deterministic budget on the quadratic
penalty leaves a two-sided oracle model only through this one-sided tail.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics.IsStochasticMirrorProxOn

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : ProxOracleOn E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ}
  {ξ₁ ξ₂ : ℕ → Ω → StrongDual ℝ E} {x z y : ℕ → Ω → E}
  {ℱ : Filtration ℕ mΩ} {a b θ c Θ : ℝ}

/-- The probability that the ergodic Minty gap exceeds the deterministic quadratic budget
plus a fluctuation threshold has a sub-Gaussian tail. This differs from [juditsky2011],
Theorem 1(ii), by assuming a bound on the accumulated quadratic penalty and conditional
sub-Gaussianity of the scalar ghost pairing directly. -/
@[main_result, cite juditsky2011 "Theorem 1(ii), arXiv v2" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := highProbability)
    (rate := "sub-Gaussian deviation of the ergodic Minty gap")]
theorem high_probability_ergodic_gap
    (h : IsStochasticMirrorProxOn P F η ξ₁ ξ₂ x z)
    (hP : P.FirstOrderOptimal) (hF : P.regularizer.IsRelativelyLipschitzOn a b F P.domain)
    (hmono : IsMonotoneOn F P.feasible) (hη : ∀ t, 0 ≤ η t) (ha : ∀ t, η t * a ≤ 1)
    (hb : ∀ t, η t * b + θ ≤ 1) {π : ℕ → Ω → ℝ}
    (habs : ∀ t ω, η t * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      θ * P.regularizer.divergence (x (t + 1) ω) (z t ω) + π t ω)
    (hψ : P.regularizer.CoercivePowerOn c 2) (hc : 0 < c) (hy : IsGhostIterateOn P η ξ₂ y)
    (hΘx : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (x 0 ω) ≤ Θ)
    (hΘy : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (y 0 ω) ≤ Θ)
    {ν : ℕ → NNReal}
    (hmeas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ η t * ξ₂ t ω (y t ω - z t ω)))
    (hν : ∀ t, HasCondSubgaussianMGF (ℱ t) (ℱ.le t)
      (fun ω ↦ η t * ξ₂ t ω (y t ω - z t ω)) (ν t) μ)
    {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t) {B r : ℝ}
    (hB : ∀ᵐ ω ∂μ, (∑ t ∈ range T, π t ω) +
      (∑ t ∈ range T, η t ^ 2 * ‖ξ₂ t ω‖ ^ 2 / (4 * c)) ≤ B) (hr : 0 ≤ r) :
    μ.real {ω | ¬ MintyGapLE F P.feasible
      ((∑ t ∈ range T, η t)⁻¹ • ∑ t ∈ range T, η t • z t ω)
        ((2 * Θ + B + r) / ∑ t ∈ range T, η t)} ≤
      Real.exp (-r ^ 2 / (2 * ∑ t ∈ range T, (ν t : ℝ))) := by
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans
    (measureReal_sum_range_ge_le_of_conditional_succ hmeas hν T hr)
  filter_upwards [hB] with ω hcost
  intro hbad
  by_contra! hsmall
  apply hbad
  intro u hu
  have hpath := h.sum_mul_apply_sum_smul_sub_le hP hF hmono hη ha hb habs hψ hc hy hu ω hT
  rw [le_div_iff₀ hT]
  have hx := hΘx u hu ω
  have hy := hΘy u hu ω
  change (∑ t ∈ range T, η t * ξ₂ t ω (y t ω - z t ω)) < r at hsmall
  linarith

end OptimizationDynamics.IsStochasticMirrorProxOn

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.measureReal_not_mintyGapLE_average_le :=
  IsStochasticMirrorProxOn.high_probability_ergodic_gap

@[deprecated (since := "2026-12-13")]
alias IsStochasticMirrorProxOn.highProbabilityErgodicGap :=
  OptimizationDynamics.IsStochasticMirrorProxOn.high_probability_ergodic_gap

end OptimizationDynamics
