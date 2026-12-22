/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OptimizationDynamics.Foundations.MeasureTheory.Measure.Lyapunov

/-!
# Proportional splitting of signed finite-dimensional integrals

Simultaneous atomless measure splitting applies to positive and negative densities of
finitely many real integrands. Finite-dimensional continuous linear coordinates then give
proportional splitting of any Bochner integrable map into a finite-dimensional real normed
space. No sign condition, common pointwise bound, or supplied splitting set is needed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped NNReal ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Simultaneous signed integral splitting.** Finitely many real integrable functions on
a finite intrinsically atomless measure space admit a common proportional splitting set. -/
@[main_result, folklore]
theorem exists_subset_setIntegral_eq_smul_of_finite {ι : Type*} [Finite ι]
    (hμ : IsAtomless μ) {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ⊆ A, MeasurableSet B ∧ ∀ i, (∫ ω in B, f i ω ∂μ) = t • ∫ ω in A, f i ω ∂μ := by
  let g : (ι × Bool) → Ω → ℝ := fun j ω ↦ if j.2 then f j.1 ω else -f j.1 ω
  let ρ : (ι × Bool) → Ω → ℝ≥0 := fun j ω ↦ (g j ω).toNNReal
  let ν : (ι × Bool) → Measure Ω := fun j ↦ μ.withDensity fun ω ↦ (ρ j ω : ℝ≥0∞)
  have hg (j : ι × Bool) : Integrable (g j) μ := by
    dsimp only [g]
    split_ifs
    · exact hf j.1
    · exact (hf j.1).neg
  have hρ (j : ι × Bool) : Integrable (fun ω ↦ (ρ j ω : ℝ)) μ := (hg j).real_toNNReal
  let : ∀ j, IsFiniteMeasure (ν j) := fun j ↦ isFiniteMeasure_withDensity (by
    rw [lintegral_coe_eq_integral (ρ j) (hρ j)]
    exact ENNReal.ofReal_ne_top)
  have hν (j : ι × Bool) : IsAtomless (ν j) :=
    hμ.of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  have hmass (j : ι × Bool) (S : Set Ω) (hS : MeasurableSet S) :
      (ν j).real S = ∫ ω in S, (ρ j ω : ℝ) ∂μ := by
    change ((μ.withDensity fun ω ↦ (ρ j ω : ℝ≥0∞)) S).toReal =
      ∫ ω in S, (ρ j ω : ℝ) ∂μ
    rw [withDensity_apply _ hS,
      lintegral_coe_eq_integral (ρ j) (hρ j).integrableOn,
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (ρ j ω).coe_nonneg)]
  have hdiff (S : Set Ω) (hS : MeasurableSet S) (i : ι) :
      (∫ ω in S, f i ω ∂μ) = (ν (i, true)).real S - (ν (i, false)).real S := by
    rw [hmass _ S hS, hmass _ S hS,
      ← integral_sub (hρ (i, true)).integrableOn (hρ (i, false)).integrableOn]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω ↦ by simp [ρ, g]
  obtain ⟨B, hBA, hB, hsplit⟩ := exists_subset_measureReal_eq_smul hν hA ht0 ht1
  refine ⟨B, hBA, hB, fun i ↦ ?_⟩
  rw [hdiff B hB i, hdiff A hA i, hsplit (i, true), hsplit (i, false),
    smul_eq_mul, mul_sub]

/-- **Finite-dimensional Lyapunov integral splitting.** An integrable finite-dimensional
real vector map over a finite intrinsically atomless measure has a measurable subset of
any prescribed proportional vector integral, simultaneously in all coordinates. -/
@[main_result, folklore]
theorem exists_subset_setIntegral_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hμ : IsAtomless μ) {f : Ω → E} (hf : Integrable f μ)
    {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ⊆ A, MeasurableSet B ∧ (∫ ω in B, f ω ∂μ) = t • ∫ ω in A, f ω ∂μ := by
  let C := (Module.finBasis ℝ E).equivFunL
  let π (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp C.toContinuousLinearMap
  have hi (i) : Integrable (fun ω ↦ C (f ω) i) μ := (π i).integrable_comp hf
  obtain ⟨B, hBA, hB, hsplit⟩ := exists_subset_setIntegral_eq_smul_of_finite hμ hi hA ht0 ht1
  refine ⟨B, hBA, hB, C.injective ?_⟩
  ext i
  change π i (∫ ω in B, f ω ∂μ) = π i (t • ∫ ω in A, f ω ∂μ)
  rw [← (π i).integral_comp_comm hf.integrableOn, map_smul,
    ← (π i).integral_comp_comm hf.integrableOn]
  exact hsplit i

/-- **Convexity of the signed integral range.** The range over measurable subsets of a
finite-dimensional integrable real vector map is convex under a finite atomless measure. -/
@[main_result, folklore]
theorem convex_range_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hμ : IsAtomless μ) {f : Ω → E} (hf : Integrable f μ) :
    Convex ℝ {y : E | ∃ S, MeasurableSet S ∧ (∫ ω in S, f ω ∂μ) = y} := by
  rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ a b ha hb hab
  obtain ⟨B₁, hB₁S, hB₁, hB₁eq⟩ :=
    exists_subset_setIntegral_eq_smul hμ hf (hS.diff hT) ha (by linarith)
  obtain ⟨B₂, hB₂T, hB₂, hB₂eq⟩ :=
    exists_subset_setIntegral_eq_smul hμ hf (hT.diff hS) hb (by linarith)
  have hd₁ : Disjoint (S ∩ T) B₁ :=
    disjoint_left.mpr fun _ hST hB ↦ (hB₁S hB).2 hST.2
  have hd₂ : Disjoint (S ∩ T ∪ B₁) B₂ := by
    apply disjoint_union_left.mpr
    exact ⟨disjoint_left.mpr fun _ hST hB ↦ (hB₂T hB).2 hST.1,
      disjoint_left.mpr fun _ hB hB' ↦ (hB₂T hB').2 (hB₁S hB).1⟩
  refine ⟨S ∩ T ∪ B₁ ∪ B₂, ((hS.inter hT).union hB₁).union hB₂, ?_⟩
  rw [setIntegral_union hd₂ hB₂ hf.integrableOn hf.integrableOn,
    setIntegral_union hd₁ hB₁ hf.integrableOn hf.integrableOn, hB₁eq, hB₂eq]
  have hSsplit := integral_inter_add_sdiff hT (hf.integrableOn (s := S))
  have hTsplit := integral_inter_add_sdiff hS (hf.integrableOn (s := T))
  rw [Set.inter_comm T S] at hTsplit
  rw [← hSsplit, ← hTsplit, smul_add, smul_add]
  calc
    _ = (a + b) • (∫ ω in S ∩ T, f ω ∂μ) +
        a • (∫ ω in S \ T, f ω ∂μ) + b • (∫ ω in T \ S, f ω ∂μ) := by rw [hab, one_smul]
    _ = _ := by module

end MeasureTheory
