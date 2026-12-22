/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Measurable distance probes and graphs of correspondences

Effros measurability makes the distance to each nonempty fiber measurable. For a separable
metric target, these probes are jointly measurable in the parameter and target point.
Closed fibers then have a measurable graph, without compactness or a source topology.
-/

@[expose] public section

open Set Metric MeasureTheory

namespace OptimizationDynamics.Correspondence

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] {M : Ω → Set X}

/-- **Measurable distance probes.** The distance of a fixed point to a nonempty measurable
correspondence is measurable, without closedness or compactness assumptions. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.measurable_infDist (hM : IsEffrosMeasurable M)
    (hne : ∀ ω, (M ω).Nonempty) (x : X) : Measurable (fun ω ↦ infDist x (M ω)) := by
  refine measurable_of_Iio fun r ↦ ?_
  have heq : (fun ω ↦ infDist x (M ω)) ⁻¹' Iio r =
      {ω | (M ω ∩ ball x r).Nonempty} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_ofPred_eq, infDist_lt_iff (hne ω)]
    constructor
    · rintro ⟨y, hy, hd⟩
      exact ⟨y, hy, mem_ball.mpr (by rwa [dist_comm])⟩
    · rintro ⟨y, hy, hd⟩
      exact ⟨y, hy, by simpa only [mem_ball, dist_comm] using hd⟩
  rw [heq]
  exact hM _ isOpen_ball

/-- **Measurable graph theorem.** A nonempty closed-valued Effros-measurable correspondence
into a separable metric Borel space has a measurable graph. Neither compactness nor a source
topology or measure completion is required. -/
@[main_result, folklore]
theorem IsEffrosMeasurable.measurableSet_graph [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (hM : IsEffrosMeasurable M)
    (hne : ∀ ω, (M ω).Nonempty) (hclosed : ∀ ω, IsClosed (M ω)) :
    MeasurableSet {p : Ω × X | p.2 ∈ M p.1} := by
  have hswap : Measurable (fun p : X × Ω ↦ infDist p.1 (M p.2)) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (x : X) (ω : Ω) ↦ infDist x (M ω))
      (fun ω ↦ continuous_infDist_pt (M ω)) (fun x ↦ hM.measurable_infDist hne x)
  have hjoint : Measurable (fun p : Ω × X ↦ infDist p.2 (M p.1)) :=
    hswap.comp (f := fun p : Ω × X ↦ (p.2, p.1)) measurable_swap
  have heq : {p : Ω × X | p.2 ∈ M p.1} =
      {p : Ω × X | infDist p.2 (M p.1) = 0} := by
    ext p
    exact (hclosed p.1).mem_iff_infDist_zero (x := p.2) (hne p.1)
  rw [heq]
  exact measurableSet_eq_fun (g := fun _ : Ω × X ↦ (0 : ℝ)) hjoint measurable_const

end OptimizationDynamics.Correspondence
