/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Integrals against weakly continuous families of probability measures

Let `Ω` be a compact space. Integration `(μ, f) ↦ ∫ f dμ` is jointly continuous on
`FiniteMeasure Ω × C(Ω, ℝ)`, for the topology of weak convergence of probability measures and
the topology of uniform convergence of continuous functions. Consequently, if a family of
probability measures `μ z` depends weakly continuously on a parameter `z` and the integrand
`F (z, ω)` is jointly continuous, then `z ↦ ∫ F (z, ω) dμ z` is continuous. No local compactness
or countability is required of the parameter space.

A family of probability measures with a jointly continuous normalized density with respect to a
fixed finite measure is weakly continuous.

## Main results

* `ProbabilityTheory.continuous_integral_prod_continuousMap`: joint continuity of integration.
* `ProbabilityTheory.continuous_integral_of_continuous_probabilityMeasure`: parametric integrals
  against weakly continuous families of probability measures (and
  `ProbabilityTheory.continuous_integral_of_continuous_finiteMeasure`,
  `ProbabilityTheory.continuous_integral_of_continuous` for finite and fixed measures).
* `ProbabilityTheory.continuous_of_eq_withDensity`: continuous densities give weakly continuous
  families.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- **Joint continuity of integration.** On a compact space, `(μ, f) ↦ ∫ f dμ` is continuous on
`FiniteMeasure Ω × C(Ω, ℝ)`. -/
theorem continuous_integral_prod_continuousMap :
    Continuous fun p : FiniteMeasure Ω × C(Ω, ℝ) ↦ ∫ ω, p.2 ω ∂(p.1 : Measure Ω) := by
  refine continuous_iff_continuousAt.2 fun ⟨μ₀, f₀⟩ ↦ ?_
  have hsplit : ∀ p : FiniteMeasure Ω × C(Ω, ℝ), ∫ ω, p.2 ω ∂(p.1 : Measure Ω) =
      ∫ ω, (p.2 - f₀) ω ∂(p.1 : Measure Ω) + ∫ ω, f₀ ω ∂(p.1 : Measure Ω) := fun p ↦ by
    have hi : ∀ g : C(Ω, ℝ), Integrable g (p.1 : Measure Ω) := fun g ↦
      (BoundedContinuousFunction.mkOfCompact g).integrable _
    rw [← integral_add (hi _) (hi _)]
    simp
  have h1 : Tendsto (fun p : FiniteMeasure Ω × C(Ω, ℝ) ↦
      ∫ ω, (p.2 - f₀) ω ∂(p.1 : Measure Ω)) (𝓝 (μ₀, f₀)) (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ ?_) (?_ : Tendsto (fun p : FiniteMeasure Ω × C(Ω, ℝ) ↦
      ‖p.2 - f₀‖ * (p.1.mass : ℝ)) (𝓝 (μ₀, f₀)) (𝓝 0))
    · refine (norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm _ ω)).trans_eq ?_
      rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    · have : Continuous fun p : FiniteMeasure Ω × C(Ω, ℝ) ↦ ‖p.2 - f₀‖ * (p.1.mass : ℝ) := by
        fun_prop
      simpa using this.tendsto (μ₀, f₀)
  have h2 : Tendsto (fun p : FiniteMeasure Ω × C(Ω, ℝ) ↦ ∫ ω, f₀ ω ∂(p.1 : Measure Ω))
      (𝓝 (μ₀, f₀)) (𝓝 (∫ ω, f₀ ω ∂(μ₀ : Measure Ω))) :=
    ((FiniteMeasure.continuous_integral_continuousMap f₀).comp continuous_fst).tendsto _
  simp_rw [ContinuousAt, hsplit]
  simpa using h1.add h2

/-- **Parametric integrals against weakly continuous finite measures.** If `μ z` depends weakly
continuously on `z` and `F` is jointly continuous, then `z ↦ ∫ F (z, ω) dμ z` is continuous. -/
theorem continuous_integral_of_continuous_finiteMeasure {Z : Type*} [TopologicalSpace Z]
    {μ : Z → FiniteMeasure Ω} (hμ : Continuous μ) {F : Z × Ω → ℝ} (hF : Continuous F) :
    Continuous fun z ↦ ∫ ω, F (z, ω) ∂(μ z : Measure Ω) :=
  continuous_integral_prod_continuousMap.comp
    (hμ.prodMk (ContinuousMap.curry ⟨F, hF⟩).continuous)

/-- **Parametric integrals against weakly continuous probability measures.** If `μ z` depends
weakly continuously on `z` and `F` is jointly continuous, then `z ↦ ∫ F (z, ω) dμ z` is
continuous. -/
theorem continuous_integral_of_continuous_probabilityMeasure {Z : Type*} [TopologicalSpace Z]
    {μ : Z → ProbabilityMeasure Ω} (hμ : Continuous μ) {F : Z × Ω → ℝ} (hF : Continuous F) :
    Continuous fun z ↦ ∫ ω, F (z, ω) ∂(μ z : Measure Ω) :=
  continuous_integral_of_continuous_finiteMeasure
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp hμ) hF

/-- **Parametric integrals against a fixed finite measure.** -/
theorem continuous_integral_of_continuous (ν : Measure Ω) [IsFiniteMeasure ν] {Z : Type*}
    [TopologicalSpace Z] {F : Z × Ω → ℝ} (hF : Continuous F) :
    Continuous fun z ↦ ∫ ω, F (z, ω) ∂ν :=
  continuous_integral_of_continuous_finiteMeasure (μ := fun _ ↦ ⟨ν, inferInstance⟩)
    continuous_const hF

/-- **Continuous densities give weakly continuous families.** If `μ z = d (z, ·) • ν` for a fixed
finite measure `ν` and a jointly continuous density `d`, then `z ↦ μ z` is weakly continuous. -/
theorem continuous_of_eq_withDensity {Z : Type*} [TopologicalSpace Z] (ν : Measure Ω)
    [IsFiniteMeasure ν] {d : Z × Ω → ℝ≥0} (hd : Continuous d) {μ : Z → ProbabilityMeasure Ω}
    (hμ : ∀ z, (μ z : Measure Ω) = ν.withDensity fun ω ↦ d (z, ω)) : Continuous μ := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hmeas : ∀ z, Measurable fun ω ↦ d (z, ω) := fun z ↦
    (hd.comp (continuous_const.prodMk continuous_id)).measurable
  simp_rw [hμ, integral_withDensity_eq_integral_smul (hmeas _)]
  exact continuous_integral_of_continuous ν
    ((NNReal.continuous_coe.comp hd).mul (f.continuous.comp continuous_snd))

end ProbabilityTheory
