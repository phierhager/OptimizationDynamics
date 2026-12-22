/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Intrinsic atomlessness, exact masses, and finite partitions

Lebesgue restrictions and finite density changes give nonzero applications of the splitting
theorems. A Dirac measure has no measurable set of mass one half.
-/

noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Atomless

private def unitVolume : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsFiniteMeasure unitVolume := isFiniteMeasure_restrict.mpr (by simp)

private theorem unitVolume_atomless : IsAtomless unitVolume :=
  IsAtomless.restrict inferInstance measurableSet_Icc

-- Every intermediate mass is constructed inside the unit interval.
example {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ B ⊆ Icc (0 : ℝ) 1, MeasurableSet B ∧ volume.real B = c := by
  obtain ⟨B, hBA, hBm, hBc⟩ := exists_subset_measureReal_eq unitVolume_atomless
    (A := Icc (0 : ℝ) 1) measurableSet_Icc hc0 (by simpa [unitVolume] using hc1)
  refine ⟨B, hBA, hBm, ?_⟩
  simpa only [unitVolume, measureReal_def, Measure.restrict_apply hBm,
    inter_eq_left.mpr hBA] using hBc

-- The partition is finite, exactly covers the set, and is disjoint, with no supplied pieces.
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (P : Fin N → Set ℝ), (∀ i, MeasurableSet (P i)) ∧
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Icc (0 : ℝ) 1 ∧
        ∀ i, volume.real (P i) ≤ δ := by
  obtain ⟨N, P, hPm, hPd, hPU, hPb⟩ := exists_partition_measureReal_le unitVolume_atomless
    hδ measurableSet_Icc
  refine ⟨N, P, hPm, hPd, hPU, fun i ↦ ?_⟩
  have hi : P i ⊆ Icc (0 : ℝ) 1 := hPU ▸ subset_iUnion P i
  simpa only [unitVolume, measureReal_def, Measure.restrict_apply (hPm i),
    inter_eq_left.mpr hi] using hPb i

-- A finite density may vanish on positive-measure regions; no strict positivity is required.
example {g : ℝ → ℝ≥0} (hgi : Integrable (fun x ↦ (g x : ℝ)) unitVolume) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hc1 : c ≤ (unitVolume.withDensity fun x ↦ (g x : ℝ≥0∞)).real univ) :
    ∃ B, MeasurableSet B ∧
      (unitVolume.withDensity fun x ↦ (g x : ℝ≥0∞)).real B = c := by
  let ν := unitVolume.withDensity fun x ↦ (g x : ℝ≥0∞)
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [lintegral_coe_eq_integral g hgi]
    exact ENNReal.ofReal_ne_top)
  have hν : IsAtomless ν := unitVolume_atomless.of_absolutelyContinuous
    (withDensity_absolutelyContinuous _ _)
  obtain ⟨B, _, hB, heq⟩ := exists_subset_measureReal_eq hν MeasurableSet.univ hc0 hc1
  exact ⟨B, hB, heq⟩

-- An atom cannot be split to an arbitrary intermediate mass.
example : ¬ ∃ B : Set ℝ, MeasurableSet B ∧ (Measure.dirac (0 : ℝ)).real B = 1 / 2 := by
  rintro ⟨B, hB, hm⟩
  by_cases h0 : (0 : ℝ) ∈ B <;> simp [measureReal_def, Measure.dirac_apply' _ hB, h0] at hm

example : ¬ IsAtomless (Measure.dirac (0 : ℝ)) := by
  intro h
  have hz := h.measure_singleton_eq_zero (measurableSet_singleton (0 : ℝ))
  simp only [Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ)), one_ne_zero] at hz

end OptimizationDynamicsTest.Atomless
