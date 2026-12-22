/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import OptimizationDynamics.Foundations.Probability.Wasserstein.Gluing
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import OptimizationDynamics.Meta.Provenance

/-! # Gluing existing couplings by native disintegration

Two original joint probabilities with a common middle marginal construct an
actual triple probability with the two prescribed pair marginals. Conditional
kernels and their product are native. This supplements the existing finite gluing
API with an explicit conditional-product construction. The native-probability
triangle interface reuses the already proved broader unbundled triangle.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Z] [Nonempty X] [Nonempty Z]

/-- Glue the original pair laws using conditionally independent outside
coordinates given their common middle coordinate. -/
noncomputable def couplingGlue (π₁₂ : Measure (X × Y)) [IsProbabilityMeasure π₁₂]
    (π₂₃ : Measure (Y × Z)) [IsProbabilityMeasure π₂₃] : Measure (X × Y × Z) :=
  (π₁₂.snd ⊗ₘ ((π₁₂.map Prod.swap).condKernel ×ₖ π₂₃.condKernel)).map
    (fun p ↦ (p.2.1, p.1, p.2.2))

instance (π₁₂ : Measure (X × Y)) [IsProbabilityMeasure π₁₂]
    (π₂₃ : Measure (Y × Z)) [IsProbabilityMeasure π₂₃] :
    IsProbabilityMeasure (couplingGlue π₁₂ π₂₃) := by
  unfold couplingGlue
  infer_instance

/-- **Gluing lemma.** Original joint probabilities with the same middle marginal
construct a triple probability with exactly the original two pair marginals.
Only the outside state spaces must be standard Borel. -/
@[main_result, folklore]
theorem couplingGlue_marginals (π₁₂ : Measure (X × Y)) [IsProbabilityMeasure π₁₂]
    (π₂₃ : Measure (Y × Z)) [IsProbabilityMeasure π₂₃] (hY : π₁₂.snd = π₂₃.fst) :
    (couplingGlue π₁₂ π₂₃).map (fun p ↦ (p.1, p.2.1)) = π₁₂ ∧
      (couplingGlue π₁₂ π₂₃).map Prod.snd = π₂₃ := by
  let L := (π₁₂.map Prod.swap).condKernel
  let R := π₂₃.condKernel
  have hl := Measure.compProd_map (μ := π₁₂.snd) (κ := L ×ₖ R) measurable_fst
  have hr := Measure.compProd_map (μ := π₁₂.snd) (κ := L ×ₖ R) measurable_snd
  rw [← Kernel.fst_eq] at hl
  rw [← Kernel.snd_eq] at hr
  rw [Kernel.fst_prod] at hl
  rw [Kernel.snd_prod] at hr
  have hleft : π₁₂.snd ⊗ₘ L = π₁₂.map Prod.swap := by
    simpa only [Measure.fst_map_swap] using (π₁₂.map Prod.swap).disintegrate L
  have hright : π₁₂.snd ⊗ₘ R = π₂₃ := by
    rw [hY]
    exact π₂₃.disintegrate R
  constructor
  · rw [couplingGlue, Measure.map_map (by fun_prop) (by fun_prop)]
    have hswap := congrArg (fun ρ : Measure (Y × X) ↦ ρ.map Prod.swap) (hl.symm.trans hleft)
    rw [Measure.map_map measurable_swap (by fun_prop),
      Measure.map_map measurable_swap measurable_swap] at hswap
    simpa only [Function.comp_def, Prod.map, id_eq, Prod.swap_prod_mk, Prod.swap_swap,
      Measure.map_id, Measure.map_id'] using hswap
  · rw [couplingGlue, Measure.map_map measurable_snd (by fun_prop)]
    have he : Prod.map (id : Y → Y) (Prod.snd : X × Z → Z) =
        (fun p : Y × (X × Z) ↦ (p.1, p.2.2)) := rfl
    rw [he] at hr
    simpa only [Function.comp_def] using hr.symm.trans hright

/-- Projecting the constructed triple to its outside coordinates gives a
coupling of the original outside marginals. -/
theorem IsCoupling.glue {π₁₂ : Measure (X × Y)} [IsProbabilityMeasure π₁₂]
    {π₂₃ : Measure (Y × Z)} [IsProbabilityMeasure π₂₃]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    (h₁₂ : IsCoupling π₁₂ μ ν) (h₂₃ : IsCoupling π₂₃ ν ρ) :
    IsCoupling ((couplingGlue π₁₂ π₂₃).map (fun p ↦ (p.1, p.2.2))) μ ρ := by
  have hm := couplingGlue_marginals π₁₂ π₂₃ (h₁₂.map_snd.trans h₂₃.map_fst.symm)
  constructor
  · have h := congrArg (fun m : Measure (X × Y) ↦ m.map Prod.fst) hm.1
    rw [Measure.map_map measurable_fst (by fun_prop), h₁₂.map_fst] at h
    rw [Measure.map_map measurable_fst (by fun_prop)]
    simpa only [Function.comp_def] using h
  · have h := congrArg (fun m : Measure (Y × Z) ↦ m.map Prod.snd) hm.2
    rw [Measure.map_map measurable_snd measurable_snd, h₂₃.map_snd] at h
    rw [Measure.map_map measurable_snd (by fun_prop)]
    simpa only [Function.comp_def] using h

end ProbabilityTheory

namespace ProbabilityTheory

variable {S : Type*} [MeasurableSpace S] [PseudoEMetricSpace S]
  [SecondCountableTopology S] [OpensMeasurableSpace S] [StandardBorelSpace S]

/-- The actual outside coupling constructed by gluing has transport cost at
most the sum of the original two transport costs. -/
theorem couplingGlue_transport_cost [Nonempty S] (π₁₂ π₂₃ : Measure (S × S))
    [IsProbabilityMeasure π₁₂] [IsProbabilityMeasure π₂₃] (hY : π₁₂.snd = π₂₃.fst) :
    ∫⁻ p, edist p.1 p.2 ∂((couplingGlue π₁₂ π₂₃).map (fun p ↦ (p.1, p.2.2))) ≤
      (∫⁻ p, edist p.1 p.2 ∂π₁₂) + ∫⁻ p, edist p.1 p.2 ∂π₂₃ := by
  have hm := couplingGlue_marginals π₁₂ π₂₃ hY
  have he : Measurable (fun p : S × S ↦ edist p.1 p.2) := by fun_prop
  rw [lintegral_map he (by fun_prop)]
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2.1 + edist p.2.1 p.2.2 ∂couplingGlue π₁₂ π₂₃ :=
      lintegral_mono (fun p ↦ edist_triangle _ _ _)
    _ = (∫⁻ p, edist p.1 p.2.1 ∂couplingGlue π₁₂ π₂₃) +
        ∫⁻ p, edist p.2.1 p.2.2 ∂couplingGlue π₁₂ π₂₃ :=
      lintegral_add_left (by fun_prop) _
    _ = _ := by
      rw [← lintegral_map he (show Measurable (fun p : S × S × S ↦ (p.1, p.2.1)) by fun_prop),
        ← lintegral_map he measurable_snd, hm.1, hm.2]

end ProbabilityTheory

namespace MeasureTheory.ProbabilityMeasure

variable {S : Type*} [MeasurableSpace S] [PseudoEMetricSpace S]
  [SecondCountableTopology S] [OpensMeasurableSpace S] [StandardBorelSpace S]

/-- The native-probability triangle interface reuses the existing more general
unbundled measure theorem, preserving its original name and hypotheses. -/
@[folklore]
theorem wassersteinOneEDist_triangle (μ ν ρ : ProbabilityMeasure S) :
    wassersteinOneEDist (μ : Measure S) (ρ : Measure S) ≤
      wassersteinOneEDist (μ : Measure S) (ν : Measure S) +
        wassersteinOneEDist (ν : Measure S) (ρ : Measure S) :=
  ProbabilityTheory.wassersteinOneEDist_triangle

end MeasureTheory.ProbabilityMeasure
