/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannMaximum
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.CompactCorrespondence
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableMaximum
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual selection integrals, null fibers, and the raw/closure distinction

The regressions include an infinite source measure, empty fibers on a null event,
nonintegrable candidates, a nonconvex atomic integral, and an unnormalized interval integral.
Linear maximization is tested on moving nonconvex two-point fibers in any separable Banach space.
-/

open Set Filter MeasureTheory TopologicalSpace OptimizationDynamics
open OptimizationDynamics.Correspondence OptimizationDynamics.ParametricOptimization

namespace OptimizationDynamicsTest.Aumann

private noncomputable def decay (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem decay_nonneg (n : ℕ) : 0 ≤ decay n := pow_nonneg (by norm_num) _

private theorem decay_integrable : Integrable decay Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [decay, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) _)] using
    summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)

-- Infinite total measure is allowed: the positive feasible intervals decay at an integrable rate.
example : ∃ f : ℕ → ℝ, Measurable f ∧ Integrable f Measure.count ∧
    ∀ n, decay n ≤ f n ∧ f n ≤ 2 * decay n := by
  have hM : IsEffrosMeasurable (fun n ↦ Icc (decay n) (2 * decay n)) :=
    fun _ _ ↦ (Set.to_countable _).measurableSet
  have hb : IsIntegrablyBounded Measure.count (fun n ↦ Icc (decay n) (2 * decay n)) := by
    apply isIntegrablyBounded_of_bound (decay_integrable.const_mul 2)
    apply Eventually.of_forall
    intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ((decay_nonneg n).trans hx.1)]
    exact hx.2
  have hne (n : ℕ) : (Icc (decay n) (2 * decay n)).Nonempty := by
    refine ⟨decay n, le_rfl, ?_⟩
    linarith [decay_nonneg n]
  exact exists_measurable_integrable_selection (fun _ ↦ isClosed_Icc) hne hM hb

private noncomputable def spike (r : ℝ) : Set ℝ := if r = 0 then {2} else ∅

private theorem spike_measurable : IsEffrosMeasurable spike := by
  convert! (isEffrosMeasurable_const ({2} : Set ℝ)).ite
    (isEffrosMeasurable_const (∅ : Set ℝ)) (measurableSet_singleton (0 : ℝ)) using 1

-- Almost-sure selection is necessary: no everywhere selector exists for these fibers.
example : ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f (Measure.dirac 0) ∧
    (∀ᵐ r ∂Measure.dirac 0, f r ∈ spike r) ∧
      (∫ r, f r ∂Measure.dirac 0) = 2 ∧ ¬ ∀ r, f r ∈ spike r := by
  have hc (r : ℝ) : IsClosed (spike r) := by
    dsimp only [spike]
    split_ifs
    · exact isClosed_singleton
    · exact isClosed_empty
  have hne : ∀ᵐ r ∂Measure.dirac (0 : ℝ), (spike r).Nonempty := by
    simp [ae_dirac_eq, spike]
  have hb : IsIntegrablyBounded (Measure.dirac 0) spike := by
    apply isIntegrablyBounded_of_ae_subset (K := ({2} : Set ℝ))
      (Bornology.isBounded_singleton)
    apply Eventually.of_forall
    intro r
    dsimp only [spike]
    split_ifs <;> simp
  obtain ⟨f, hfm, hf⟩ := exists_measurable_mem_integrableSelections hc hne spike_measurable hb
  have hint : (∫ r, f r ∂Measure.dirac 0) = 2 := by
    have h := integral_mem_aumannIntegral hf
    rw [aumannIntegral_dirac] at h
    simpa [spike] using h
  refine ⟨f, hfm, hf.1, hf.2, hint, ?_⟩
  intro hall
  have h := hall 1
  norm_num [spike] at h

-- Empty fibers impose no almost-sure restriction under the zero measure.
example : aumannIntegral (0 : Measure ℝ) (fun _ ↦ (∅ : Set ℝ)) = {0} := by
  have h : (fun _ : ℝ ↦ (∅ : Set ℝ)) =ᵐ[(0 : Measure ℝ)] (fun _ ↦ {0}) := by
    simp [Filter.EventuallyEq]
  rw [aumannIntegral_congr h]
  simpa only [integral_zero] using
    aumannIntegral_singleton (f := fun _ : ℝ ↦ (0 : ℝ))
      (integrable_zero ℝ ℝ (0 : Measure ℝ))

-- Taking a closure in the definition would incorrectly add the endpoint to this raw integral.
example : (0 : ℝ) ∉ aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ ↦ Ioo (0 : ℝ) 1) ∧
    (0 : ℝ) ∈ closure (aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ ↦ Ioo (0 : ℝ) 1)) := by
  rw [aumannIntegral_dirac]
  constructor
  · norm_num
  · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num

-- Atomic measures do not convexify nonconvex fibers.
example : ¬ Convex ℝ (aumannIntegral (Measure.dirac (0 : ℝ))
    (fun _ ↦ ({-1, 1} : Set ℝ))) := by
  rw [aumannIntegral_dirac]
  intro hc
  have hm : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have hp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have hmid := hc.segment_subset hm hp
    (Icc_subset_segment (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num))
  norm_num at hmid

-- An integrable selection can exist without an integrable bound on all feasible choices.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (hgm : Measurable g) (hni : ¬ Integrable g μ) :
    (0 : ℝ) ∈ aumannIntegral μ (fun ω ↦ {0, g ω}) ∧
      ¬ IsIntegrablyBounded μ (fun ω ↦ {0, g ω}) := by
  constructor
  · refine ⟨fun _ ↦ 0, ⟨integrable_zero Ω ℝ μ, Eventually.of_forall fun _ ↦ by simp⟩, ?_⟩
    simp
  · intro hb
    exact hni (hb.integrable hgm.stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by simp))

-- If every possible selection has the same nonintegrable norm, the raw integral is empty.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (hgm : Measurable g) (hni : ¬ Integrable g μ) :
    aumannIntegral μ (fun ω ↦ {-g ω, g ω}) = ∅ := by
  ext y
  constructor
  · rintro ⟨f, hf, _⟩
    exfalso
    apply hni
    apply hf.1.mono hgm.stronglyMeasurable.aestronglyMeasurable
    filter_upwards [hf.2] with ω hω
    have hcases : f ω = -g ω ∨ f ω = g ω := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hω
    rcases hcases with h | h <;> simp [h]
  · intro h
    exact h.elim

-- Total mass two is not silently normalized: the interval integral has endpoints 3 and 7.
example : aumannIntegral (Measure.dirac (0 : ℝ) + Measure.dirac 1)
    (fun r : ℝ ↦ Icc (r + 1) (r + 3)) = Icc (3 : ℝ) 7 := by
  have hl0 : Integrable (fun r : ℝ ↦ r + 1) (Measure.dirac 0) := integrable_dirac (by simp)
  have hl1 : Integrable (fun r : ℝ ↦ r + 1) (Measure.dirac 1) := integrable_dirac (by simp)
  have hu0 : Integrable (fun r : ℝ ↦ r + 3) (Measure.dirac 0) := integrable_dirac (by simp)
  have hu1 : Integrable (fun r : ℝ ↦ r + 3) (Measure.dirac 1) := integrable_dirac (by simp)
  rw [aumannIntegral_Icc (hl0.add_measure hl1) (hu0.add_measure hu1)
    (Eventually.of_forall fun r ↦ by linarith)]
  norm_num [integral_add_measure hl0 hl1, integral_add_measure hu0 hu1]

private def twoPoint {Ω E : Type*} [Zero E] (a : Ω → E) (ω : Ω) : Set E := {0, a ω}

private theorem twoPoint_compact {Ω E : Type*} [TopologicalSpace E] [Zero E]
    (a : Ω → E) (ω : Ω) : IsCompact (twoPoint a ω) := isCompact_singleton.insert _

private theorem twoPoint_measurable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Zero E] {a : Ω → E} (ha : Measurable a) :
    IsEffrosMeasurable (twoPoint a) := by
  convert! (isEffrosMeasurable_const ({0} : Set E)).union
    (isEffrosMeasurable_singleton ha) using 1

private theorem twoPoint_value {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Ω → E) (L : E →L[ℝ] ℝ) (ω : Ω) :
    maximumValue (twoPoint a) (fun p : Ω × E ↦ L p.2) ω = max 0 (L (a ω)) := by
  have hne : (twoPoint a ω).Nonempty := ⟨0, by simp [twoPoint]⟩
  have hbound {x : E} (hx : x ∈ twoPoint a ω) :
      L x ≤ maximumValue (twoPoint a) (fun p : Ω × E ↦ L p.2) ω :=
    le_maximumValue_const (F := fun (_ : Ω) (x : E) ↦ L x) (twoPoint_compact a ω)
      (fun _ ↦ L.continuous.continuousOn) ω hx
  apply le_antisymm
  · obtain ⟨x, hx, hv⟩ := exists_maximumValue_const (F := fun (_ : Ω) (x : E) ↦ L x)
      (twoPoint_compact a ω) hne (fun _ ↦ L.continuous.continuousOn) ω
    change L x = maximumValue (twoPoint a) (fun p : Ω × E ↦ L p.2) ω at hv
    rw [← hv]
    have hcases : x = 0 ∨ x = a ω := by
      simpa only [twoPoint, mem_insert_iff, mem_singleton_iff] using hx
    rcases hcases with rfl | rfl
    · simpa only [map_zero] using le_max_left (0 : ℝ) (L (a ω))
    · exact le_max_right _ _
  · exact max_le (by simpa only [map_zero] using hbound (x := 0) (by simp [twoPoint]))
      (hbound (x := a ω) (by simp [twoPoint]))

-- Linear interchange constructs the expected positive-part payoff in any separable Banach space.
example {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {a : Ω → E} (ham : Measurable a) (hai : Integrable a μ) (L : E →L[ℝ] ℝ) :
    ∃ f : Ω → E, Measurable f ∧ f ∈ integrableSelections μ (twoPoint a) ∧
      L (∫ ω, f ω ∂μ) = ∫ ω, max 0 (L (a ω)) ∂μ := by
  have hb : IsIntegrablyBounded μ (twoPoint a) := by
    apply isIntegrablyBounded_of_bound hai.norm
    apply Eventually.of_forall
    intro ω x hx
    have hcases : x = 0 ∨ x = a ω := by
      simpa only [twoPoint, mem_insert_iff, mem_singleton_iff] using hx
    rcases hcases with rfl | rfl <;> simp
  obtain ⟨_, f, hfm, hf, _, _, hval⟩ := exists_aumannIntegral_linear_maximizer
    (twoPoint_compact a) (fun ω ↦ ⟨0, by simp [twoPoint]⟩) (twoPoint_measurable ham) hb L
  refine ⟨f, hfm, hf, hval.trans ?_⟩
  apply integral_congr_ae
  exact Eventually.of_forall (twoPoint_value a L)

end OptimizationDynamicsTest.Aumann
