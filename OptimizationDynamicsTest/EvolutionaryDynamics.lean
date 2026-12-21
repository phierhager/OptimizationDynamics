/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.EvolutionaryDynamics

/-!
# Regression tests for evolutionary and stochastic replicator dynamics (`11.17`–`11.21`)
-/

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open OptimizationDynamics OptimizationDynamics.Game
open scoped NNReal

namespace OptimizationDynamicsTest.EvolutionaryDynamics

example {v F : (Bool → ℝ) → Bool → ℝ} (hF : IsPayoffMonotoneField v F)
    {p : Bool → ℝ} (hnash : IsPopulationNash v p) :
    F p = 0 :=
  payoffMonotone_nash_is_rest hF hnash

example {v F : (Bool → ℝ) → Bool → ℝ} (hF : IsPayoffMonotoneField v F)
    {p : Bool → ℝ} (hp : p ∈ positiveSimplex Bool) (hrest : F p = 0) :
    IsPopulationNash v p :=
  payoffMonotone_interior_rest_is_nash hF hp hrest

example {A : Matrix Bool Bool ℝ} {p : Bool → ℝ} (hp : IsESS A p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ simplex Bool, q ≠ p → dist q p < δ →
      symmetricExpectedPayoff A q q < symmetricExpectedPayoff A p q :=
  ess_implies_uniform_invasion_barrier hp

example {A : Matrix Bool Bool ℝ} {p : Bool → ℝ} (hp : IsESS A p) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {x : ℝ → Bool → ℝ}, (∀ t ≥ 0, x t ∈ positiveSimplex Bool) →
        (∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i)
          (x t i * replicatorGrowth (fun y j ↦ ∑ k, A j k * y k) (x t) i) (Ici 0) t) →
        relativeEntropy p (x 0) < r →
        (AntitoneOn (fun t ↦ relativeEntropy p (x t)) (Ici 0) ∧
          Tendsto x atTop (𝓝 p)) :=
  ess_replicator_local_asymptotic_stability hp

example (v : (Bool → ℝ) → Bool → ℝ) (hv : Continuous v)
    {Q : Bool → Bool → ℝ} (hQ : ∀ i, Q i ∈ simplex Bool)
    (hQpos : ∀ j i, 0 < Q j i) {μ : ℝ} (hμ : 0 < μ) :
    ∃ p ∈ positiveSimplex Bool, replicatorMutatorField v Q μ p = 0 :=
  replicatorMutator_stationary_exists_and_interior v hv hQ hQpos hμ

example {v : (Bool → ℝ) → Bool → ℝ} (hv : IsStablePopulationGame v)
    {q : Bool → ℝ} (hq : q ∈ positiveSimplex Bool) {μ : ℝ} (hμ : 0 < μ)
    {p : Bool → ℝ} (hp : p ∈ positiveSimplex Bool)
    (hstat : replicatorMutatorField v (fun _ ↦ q) μ p = 0)
    {x : ℝ → Bool → ℝ} (hmem : ∀ t ≥ 0, x t ∈ positiveSimplex Bool)
    (hderiv : ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s ↦ x s i)
      (replicatorMutatorField v (fun _ ↦ q) μ (x t) i) (Ici 0) t) :
    AntitoneOn (fun t ↦ relativeEntropy p (x t)) (Ici 0) ∧
      Tendsto x atTop (𝓝 p) :=
  replicatorMutator_stable_converges hv hq hμ hp hstat hmem hderiv

example {a c pStar p₀ : ℝ} (hc : c ^ 2 < 2 * a) (hpStar0 : 0 < pStar) (hpStar1 : pStar < 1)
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    ∃ Z : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) (logit p₀ - logit pStar) Z ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ sigmoid (logit pStar + Z t ω))) ∧
      (∀ᵐ ω ∂wienerMeasure,
        Tendsto (fun t : ℝ≥0 ↦ sigmoid (logit pStar + Z t ω)) atTop (𝓝 pStar)) :=
  stochasticReplicator_equilibrium_almost_sure_convergence hc hpStar0 hpStar1 hp0 hp1

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    {J : E →L[ℝ] E} (hJ : IsSkewHarmonicOperator J) {h R : ℝ} (hh : 0 < h) :
    ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : E) R)),
      ∀ s ∈ 𝓝 x, ∃ᶠ t : ℝ in atTop, skewLinearFlow J t x ∈ s :=
  skewHarmonic_flow_poincare_recurrence hJ hh

end OptimizationDynamicsTest.EvolutionaryDynamics
