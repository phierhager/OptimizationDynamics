/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.JKO
import OptimizationDynamics.Dynamics.OptimalTransport.Metric
public import OptimizationDynamics.Dynamics.MinimizingMovement.Basic
public import OptimizationDynamics.Geometry.Geodesic.Wasserstein
import OptimizationDynamics.Meta.Provenance

/-!
# Discrete EVI for the original Wasserstein JKO step

The existing exact JKO/metric bridge and the constructed Hilbert W2 anchored
geometry instantiate the generic discrete variational inequality. For an
original nonnegative measurable convex potential, finite-integral domain closure
and energy convexity are proved from that potential. Minimizers are still inputs;
this module supplies no W2 completeness or general JKO existence theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace OptimizationDynamics

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]

/-- The original positive-time JKO step is an exact scaled metric minimizing
movement on the entire original second-moment probability domain. -/
theorem IsJKOStep.isMinimizingMovementStep {o : X} {τ : ℝ} {E : Measure X → ℝ}
    {μ ν : WassersteinTwoProbability o}
    (h : IsJKOStep o τ E (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X)) :
    IsMinimizingMovementStep (fun σ : WassersteinTwoProbability o ↦
      E (σ.toProbabilityMeasure : Measure X)) univ τ μ ν := by
  have hm := (isJKOStep_iff_isMinOn_wassersteinTwoProbability E μ ν).mp h
  have hscale (d : ℝ) : τ * (d / (2 * τ)) = d / 2 := by
    field_simp [hm.1.ne']
  refine ⟨mem_univ _, fun σ _ ↦ ?_⟩
  have hb := mul_le_mul_of_nonneg_left (hm.2 (mem_univ σ)) hm.1.le
  simpa only [mem_ofPred_eq, mul_add, hscale] using hb

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
  {o : H} {τ κ : ℝ} {μ ν : WassersteinTwoProbability o}

/-- The original JKO minimizer obeys the discrete EVI on the constructed Hilbert
W2 geometry when its finite real energy has the stated generalized convexity.
No anchored interpolation or squared-distance certificate is supplied. -/
theorem IsJKOStep.discrete_evi_wasserstein {E : Measure H → ℝ}
    (h : IsJKOStep o τ E (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H))
    (hE : (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn univ κ
      (fun σ ↦ E (σ.toProbabilityMeasure : Measure H))) (σ : WassersteinTwoProbability o) :
    (dist ν σ ^ 2 - dist μ σ ^ 2) / (2 * τ) + κ / 2 * dist ν σ ^ 2 +
        E (ν.toProbabilityMeasure : Measure H) ≤
      E (σ.toProbabilityMeasure : Measure H) - dist ν μ ^ 2 / (2 * τ) :=
  h.isMinimizingMovementStep.discrete_evi
    (wassersteinTwoAnchoredGeodesicSpace_dsq o) (fun _ _ _ _ _ _ _ _ ↦ mem_univ _)
    hE h.1 (mem_univ σ)

/-- For an original nonnegative measurable convex potential, an actual JKO
minimizer with finite potential integral satisfies the discrete EVI against every
finite-integral competitor. Domain closure and energy convexity are derived from
pointwise potential conditions using the actual glued Wasserstein interpolation. -/
@[main_result, folklore]
theorem IsJKOStep.discrete_evi_potential {V : H → ℝ} (hV : Measurable V)
    (hconv : ConvexOn ℝ univ V) (hnonneg : ∀ x, 0 ≤ V x)
    (h : IsJKOStep o τ (fun ρ ↦ ∫ x, V x ∂ρ) (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H))
    (hν : Integrable V (ν.toProbabilityMeasure : Measure H))
    (σ : WassersteinTwoProbability o) (hσ : Integrable V (σ.toProbabilityMeasure : Measure H)) :
    (dist ν σ ^ 2 - dist μ σ ^ 2) / (2 * τ) +
        (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure H)) - dist ν μ ^ 2 / (2 * τ) := by
  obtain ⟨hS, hE⟩ := wassersteinTwoAnchoredGeodesicSpace_potential_domain o hV hconv hnonneg
  have hm := h.isMinimizingMovementStep
  have hm' : IsMinimizingMovementStep (fun ρ : WassersteinTwoProbability o ↦
      ∫ x, V x ∂(ρ.toProbabilityMeasure : Measure H))
      {ρ | Integrable V (ρ.toProbabilityMeasure : Measure H)} τ μ ν :=
    ⟨hν, fun ρ _ ↦ hm.2 (mem_univ ρ)⟩
  have he := hm'.discrete_evi (wassersteinTwoAnchoredGeodesicSpace_dsq o) hS
    ((wassersteinTwoAnchoredGeodesicSpace o).strongGeodesicConvexOn_zero.mpr hE) h.1 hσ
  simpa only [zero_div, zero_mul, add_zero] using he

end Hilbert
end OptimizationDynamics
