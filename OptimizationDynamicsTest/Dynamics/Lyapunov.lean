/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannLyapunov
import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import OptimizationDynamics.Foundations.MeasureTheory.Measure.LyapunovCompact
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Simultaneous atomless splitting and nonconvex Aumann fibers

Overlapping component measures require one common splitting set. A signed, unbounded
integrable map takes values in the real product space with its supremum norm. Nonconvex
two-point fibers have a full interval of actual integrals on a nonatomic probability space.
-/

noncomputable section

open Set Filter Topology MeasureTheory OptimizationDynamics.Correspondence

namespace OptimizationDynamicsTest.Lyapunov

private def component (b : Bool) : Measure ℝ :=
  volume.restrict (if b then Icc (0 : ℝ) 1 else Icc (1 / 2 : ℝ) (3 / 2))

private instance (b : Bool) : IsFiniteMeasure (component b) := by
  cases b <;> exact isFiniteMeasure_restrict.mpr (by simp)

private theorem component_atomless (b : Bool) : IsAtomless (component b) := by
  apply IsAtomless.restrict inferInstance
  cases b <;> exact measurableSet_Icc

-- The actual common-event mass range is compact as well as convex for overlapping measures.
example : IsCompact {v : Bool → ℝ | ∃ B, MeasurableSet B ∧
      v = fun b ↦ (component b).real B} ∧
    Convex ℝ {v : Bool → ℝ | ∃ B, MeasurableSet B ∧
      v = fun b ↦ (component b).real B} :=
  isCompact_convex_range_measureReal component_atomless

-- A family with no components needs no nonempty index hypothesis or supplied density.
example : IsCompact {v : Fin 0 → ℝ | ∃ B : Set ℝ, MeasurableSet B ∧
    v = fun _ ↦ (0 : Measure ℝ).real B} :=
  isCompact_range_measureReal (fun _ : Fin 0 ↦ inferInstance)

-- The same measurable B simultaneously takes one third of both overlapping measures.
example : ∃ B : Set ℝ, MeasurableSet B ∧
    volume.real (B ∩ Icc (0 : ℝ) 1) = 1 / 3 ∧
    volume.real (B ∩ Icc (1 / 2 : ℝ) (3 / 2)) = 1 / 3 := by
  obtain ⟨B, _, hB, hsplit⟩ := exists_subset_measureReal_eq_smul component_atomless
    MeasurableSet.univ (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa [component, measureReal_def, Measure.restrict_apply hB] using hsplit true
  · have h := hsplit false
    norm_num [component, measureReal_def, Measure.restrict_apply hB] at h
    exact h

-- An empty family needs no nonempty index or nonzero component hypothesis.
example {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω} (hA : MeasurableSet A) :
    ∃ B ⊆ A, MeasurableSet B ∧
      ∀ i : Empty, (Empty.elim i : Measure Ω).real B =
        (1 / 2) * (Empty.elim i : Measure Ω).real A := by
  let : ∀ i : Empty, IsFiniteMeasure (Empty.elim i : Measure Ω) := fun i ↦ nomatch i
  exact exists_subset_measureReal_eq_smul (t := (1 / 2 : ℝ)) (fun i : Empty ↦ nomatch i) hA
    (by norm_num) (by norm_num)

private def openUnitVolume : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsFiniteMeasure openUnitVolume := isFiniteMeasure_restrict.mpr (by simp)

-- The first coordinate changes sign and is unbounded near zero; the target has the product norm.
example : ∃ B : Set ℝ, MeasurableSet B ∧
    (∫ x in B, (x ^ (-(1 / 2) : ℝ) - 3, (1 : ℝ)) ∂openUnitVolume) =
      (1 / 3 : ℝ) • ∫ x, (x ^ (-(1 / 2) : ℝ) - 3, (1 : ℝ)) ∂openUnitVolume := by
  have hi : Integrable (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) openUnitVolume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hf : Integrable (fun x : ℝ ↦ (x ^ (-(1 / 2) : ℝ) - 3, (1 : ℝ))) openUnitVolume :=
    (hi.sub (integrable_const (3 : ℝ))).prodMk (integrable_const (1 : ℝ))
  have hμ : IsAtomless openUnitVolume := IsAtomless.restrict inferInstance measurableSet_Ioo
  obtain ⟨B, _, hB, heq⟩ := exists_subset_setIntegral_eq_smul
    hμ hf MeasurableSet.univ (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  exact ⟨B, hB, by simpa only [setIntegral_univ] using heq⟩

private def unitVolume : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitVolume := ⟨by simp [unitVolume]⟩

private theorem unitVolume_atomless : IsAtomless unitVolume :=
  IsAtomless.restrict inferInstance measurableSet_Icc

private theorem integral_const_unit (c : ℝ) : (∫ _ : ℝ, c ∂unitVolume) = c := by
  simp [unitVolume]

-- Nonconvex fibers {-1,1} give the whole interval, with every point an actual selection integral.
example : aumannIntegral unitVolume (fun _ : ℝ ↦ ({-1, 1} : Set ℝ)) = Icc (-1 : ℝ) 1 := by
  have hconv := convex_aumannIntegral_of_isAtomless
    (M := fun _ : ℝ ↦ ({-1, 1} : Set ℝ)) unitVolume_atomless
  have hl : (-1 : ℝ) ∈ aumannIntegral unitVolume (fun _ : ℝ ↦ ({-1, 1} : Set ℝ)) :=
    ⟨fun _ ↦ -1, ⟨integrable_const _, Eventually.of_forall fun _ ↦ by simp⟩,
      integral_const_unit _⟩
  have hr : (1 : ℝ) ∈ aumannIntegral unitVolume (fun _ : ℝ ↦ ({-1, 1} : Set ℝ)) :=
    ⟨fun _ ↦ 1, ⟨integrable_const _, Eventually.of_forall fun _ ↦ by simp⟩,
      integral_const_unit _⟩
  apply Subset.antisymm
  · have h := aumannIntegral_mono (μ := unitVolume)
      (M := fun _ : ℝ ↦ ({-1, 1} : Set ℝ)) (N := fun _ ↦ Icc (-1 : ℝ) 1)
      (Eventually.of_forall fun _ x hx ↦ by rcases hx with rfl | hx <;> simp_all)
    rw [aumannIntegral_Icc (integrable_const _) (integrable_const _)
      (Eventually.of_forall fun _ ↦ by norm_num), integral_const_unit, integral_const_unit] at h
    exact h
  · exact fun y hy ↦ hconv.segment_subset hl hr (Icc_subset_segment hy)

-- A two-dimensional mean is attained from three fixed nonconvex choices.
example : ((1 / 3, 1 / 3) : ℝ × ℝ) ∈ aumannIntegral unitVolume
    (fun _ : ℝ ↦ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))) := by
  let K : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  change ((1 / 3, 1 / 3) : ℝ × ℝ) ∈ aumannIntegral unitVolume (fun _ ↦ K)
  rw [aumannIntegral_const_finite_of_isAtomless unitVolume_atomless (by simp [K])]
  have h0 : ((0, 0) : ℝ × ℝ) ∈ convexHull ℝ K := subset_convexHull ℝ K (by simp [K])
  have h1 : ((1, 0) : ℝ × ℝ) ∈ convexHull ℝ K := subset_convexHull ℝ K (by simp [K])
  have h2 : ((0, 1) : ℝ × ℝ) ∈ convexHull ℝ K := subset_convexHull ℝ K (by simp [K])
  have hm := (convex_convexHull ℝ K) h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hm
  have ht := (convex_convexHull ℝ K) h0 hm
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  norm_num at ht
  exact ht

-- With an atom, the same fibers retain their two-point, nonconvex raw integral.
example : aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ ↦ ({-1, 1} : Set ℝ)) = {-1, 1} ∧
    (0 : ℝ) ∉ aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ ↦ ({-1, 1} : Set ℝ)) := by
  rw [aumannIntegral_dirac]
  norm_num

end OptimizationDynamicsTest.Lyapunov
