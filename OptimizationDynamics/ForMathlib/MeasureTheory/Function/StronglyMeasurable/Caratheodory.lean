/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import OptimizationDynamics.Meta.Provenance

/-! # Strong measurability of Carathéodory superposition

Simple-function approximation of the given measurable map reduces to finitely many
measurable sections. Continuity is needed only almost everywhere at the composed point.
The source is any measurable space and the state space any topological space; no global
separability hypothesis is imposed.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-- **Carathéodory superposition measurability.** Almost everywhere strong measurability
of the argument, measurability of every fixed-state section, and almost everywhere
continuity at the argument imply strong measurability of the composed map. The state
space can be any topological space; no global separability hypothesis is imposed. -/
@[main_result, folklore]
theorem MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt
    {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → E → F} {x : α → E}
    (hx : AEStronglyMeasurable x μ)
    (hf : ∀ z, AEStronglyMeasurable (fun t ↦ f t z) μ)
    (hc : ∀ᵐ t ∂μ, ContinuousAt (f t) (x t)) :
    AEStronglyMeasurable (fun t ↦ f t (x t)) μ := by
  classical
  obtain ⟨g, ⟨s, hs⟩, hxg⟩ := hx
  have hstep (n : ℕ) : AEStronglyMeasurable (fun t ↦ f t (s n t)) μ := by
    have heq : (fun t ↦ f t (s n t)) = fun t ↦
        ∑ z ∈ (s n).range, ((s n) ⁻¹' {z}).indicator (fun t ↦ f t z) t := by
      funext t
      symm
      rw [Finset.sum_eq_single (s n t)]
      · simp
      · intro z _ hz
        exact Set.indicator_of_notMem (by simpa using Ne.symm hz) _
      · intro h
        exact (h ((s n).mem_range_self t)).elim
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun z _ ↦
      (hf z).indicator ((s n).measurableSet_fiber z)
  apply aestronglyMeasurable_of_tendsto_ae atTop hstep
  filter_upwards [hc, hxg] with t hct ht
  rw [ht] at hct
  rw [ht]
  exact hct.tendsto.comp (hs t)
