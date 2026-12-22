/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.JKO
public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
import OptimizationDynamics.Meta.Provenance

/-!
# The original JKO objective on the actual W2 metric domain

Bundling the original finite-second-moment probabilities and replacing the
existing quadratic cost by the proved squared metric leaves the minimization
problem unchanged. Completeness, geodesic hypotheses and minimizer existence
remain separate requirements for the general minimizing-movement theory.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]

/-- The original measure-space JKO step is exactly the metric proximal objective
on the constructed W2 space. The equivalence covers the entire original
second-moment probability domain; it does not assume or construct a minimizer. -/
@[main_result, folklore]
theorem isJKOStep_iff_isMinOn_wassersteinTwoProbability {o : X} {τ : ℝ}
    (E : Measure X → ℝ) (μ ν : WassersteinTwoProbability o) :
    IsJKOStep o τ E (μ.toProbabilityMeasure : Measure X) (ν.toProbabilityMeasure : Measure X) ↔
      0 < τ ∧ IsMinOn (fun σ : WassersteinTwoProbability o ↦
        E (σ.toProbabilityMeasure : Measure X) + dist σ μ ^ 2 / (2 * τ)) univ ν := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro σ _
    simpa only [WassersteinTwoProbability.dist_sq_eq_cost, mem_ofPred_eq] using
      h.2.2.2 σ.mem_secondMomentProbabilities
  · rintro ⟨hτ, hmin⟩
    refine ⟨hτ, μ.mem_secondMomentProbabilities, ν.mem_secondMomentProbabilities, ?_⟩
    intro σ hσ
    let ρ : WassersteinTwoProbability o := ⟨⟨σ, hσ.1⟩, hσ.2⟩
    have hle := hmin (Set.mem_univ ρ)
    simpa only [WassersteinTwoProbability.dist_sq_eq_cost, mem_ofPred_eq, ρ,
      ProbabilityMeasure.coe_mk] using hle

end OptimizationDynamics
