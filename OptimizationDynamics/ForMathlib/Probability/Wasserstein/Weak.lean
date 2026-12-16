/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.ForMathlib.Probability.Wasserstein.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import OptimizationDynamics.Meta.Provenance

/-! # Weak convergence and separation from Wasserstein-1 cost

The existing coupling cost and its easy Lipschitz integral bound imply native
weak convergence through the native bounded-Lipschitz Portmanteau criterion.
The zero-cost separation theorem needs no gluing or optimal-plan theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {S : Type*} [MeasurableSpace S] [PseudoEMetricSpace S] [OpensMeasurableSpace S]

/-- Vanishing existing Wasserstein-1 cost implies native weak convergence. -/
@[folklore]
theorem tendsto_of_wassersteinOneEDist {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure S} {μ : ProbabilityMeasure S}
    (hW : Tendsto (fun i ↦ wassersteinOneEDist (μs i : Measure S) (μ : Measure S)) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨B, hB⟩ ⟨L, hL⟩
  let g : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ B hB
  rw [tendsto_iff_edist_tendsto_0]
  have ht : Tendsto (fun i ↦ (L : ℝ≥0∞) *
      wassersteinOneEDist (μs i : Measure S) (μ : Measure S)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hW (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le)
    (fun i ↦ kantorovichRubinstein_lipschitzBound hL (g.integrable _) (g.integrable _))

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory

variable {S : Type*} [MeasurableSpace S] [MetricSpace S] [BorelSpace S]

/-- Zero Wasserstein-1 cost separates native Borel probabilities on a metric
space. The proof reuses native weak convergence and uniqueness of limits. -/
@[folklore]
theorem wassersteinOneEDist_eq_zero_iff (μ ν : ProbabilityMeasure S) :
    wassersteinOneEDist (μ : Measure S) (ν : Measure S) = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have ht : Tendsto (fun _n : ℕ ↦ μ) atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_of_wassersteinOneEDist (by simpa only [h] using tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds ht

end ProbabilityTheory
