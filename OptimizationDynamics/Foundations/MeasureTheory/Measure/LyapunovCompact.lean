/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovCompact
import OptimizationDynamics.Foundations.MeasureTheory.Measure.Lyapunov
import OptimizationDynamics.Meta.Provenance

/-!
# Compact convex ranges of finite atomless measure families

Each component is absolutely continuous with respect to the finite sum of the components.
Pinned mathlib Radon–Nikodym derivatives represent the vector of masses as an indefinite
integral under this finite atomless sum. The compact range theorem for integrable vector
maps then gives compactness of the measurable-set mass range. The index type may be empty
and needs only a `Finite` instance; no common dominating measure or densities are supplied.
-/

@[expose] public section

noncomputable section

open Set Filter

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] {μ : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (μ i)]

/-- **Lyapunov compact range theorem for finite measure families.** The measurable-set
mass vectors of a finite family of finite intrinsically atomless measures form a compact
set. A dominating measure and its integrable densities are constructed inside the proof. -/
@[main_result, folklore]
theorem isCompact_range_measureReal (hμ : ∀ i, IsAtomless (μ i)) :
    IsCompact {v : ι → ℝ | ∃ B, MeasurableSet B ∧ v = fun i ↦ (μ i).real B} := by
  classical
  let := Fintype.ofFinite ι
  let ν : Measure Ω := ∑ i, μ i
  have hν : IsAtomless ν := IsAtomless.sum μ hμ
  have hac (i) : μ i ≪ ν :=
    (Finset.single_le_sum (fun j _ ↦ (μ j).zero_le)
      (Finset.mem_univ i)).absolutelyContinuous
  let f : Ω → ι → ℝ := fun ω i ↦ ((μ i).rnDeriv ν ω).toReal
  have hfi (i) : Integrable (fun ω ↦ f ω i) ν := by
    rw [← integrableOn_univ]
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top (μ i) univ)
  have hf : Integrable f ν := Integrable.of_eval hfi
  have heq (B : Set Ω) : (∫ ω in B, f ω ∂ν) = fun i ↦ (μ i).real B := by
    ext i
    rw [eval_integral (fun j ↦ (hfi j).integrableOn)]
    exact Measure.setIntegral_toReal_rnDeriv (hac i) B
  have hrange : {v : ι → ℝ | ∃ B, MeasurableSet B ∧ v = fun i ↦ (μ i).real B} =
      {v | ∃ B : Set Ω, MeasurableSet B ∧ (∫ ω in B, f ω ∂ν) = v} := by
    ext v
    constructor
    · rintro ⟨B, hB, hv⟩
      exact ⟨B, hB, (heq B).trans hv.symm⟩
    · rintro ⟨B, hB, hv⟩
      exact ⟨B, hB, hv.symm.trans (heq B)⟩
  rw [hrange]
  exact isCompact_range_setIntegral hν hf

/-- **Lyapunov's compact convex range theorem.** Both properties hold for the actual
measurable-set mass range of any finite family of finite atomless measures. -/
theorem isCompact_convex_range_measureReal (hμ : ∀ i, IsAtomless (μ i)) :
    IsCompact {v : ι → ℝ | ∃ B, MeasurableSet B ∧ v = fun i ↦ (μ i).real B} ∧
      Convex ℝ {v : ι → ℝ | ∃ B, MeasurableSet B ∧ v = fun i ↦ (μ i).real B} :=
  ⟨isCompact_range_measureReal hμ, convex_range_measureReal hμ⟩

end MeasureTheory
