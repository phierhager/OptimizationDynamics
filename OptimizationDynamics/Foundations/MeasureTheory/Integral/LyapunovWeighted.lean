/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/MeasureTheory/Integral/AumannLyapunov.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026c]).
The upstream project is distributed under Apache 2.0.
Changes: density reduction to the local scalar-L2 extreme-point proof; shared intrinsic
atomlessness and existing Bochner density formulas; explicit zero-density handling;
simultaneous finite families on Lean/mathlib v4.34.1 without a new duality dependency.
-/

module

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovWeightedL2

/-!
# Measurable-weight Lyapunov splitting for integrable vector maps

For finite atomless source measures and finite-dimensional real normed targets, any
almost-everywhere strongly measurable weight in `[0,1]` can be replaced by the indicator of
a constructed measurable event while preserving the vector integral. An integrable norm
density reduces the general integrand to a bounded one under a finite atomless measure.
Zero-density regions are handled explicitly. No measurable structure on the target is needed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Measurable-weight Lyapunov splitting.** An integrable finite-dimensional real vector
map has the same integral against any measurable `[0,1]` weight as over a constructed
measurable set. This differs from [paperlib2026c] by using norm-density reduction and the
existing scalar-`L²` compactness proof on the pinned mathlib version. -/
@[main_result, cite paperlib2026c (relation := adapted)]
theorem exists_measurableSet_setIntegral_eq (hμ : IsAtomless μ) {f : Ω → E}
    (hf : Integrable f μ) {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ)
    (hw01 : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = ∫ ω, w ω • f ω ∂μ := by
  let f' := hf.aestronglyMeasurable.mk f
  let ρ : Ω → ℝ≥0 := fun ω ↦ ‖f' ω‖₊
  have hρ : Measurable ρ := hf.aestronglyMeasurable.stronglyMeasurable_mk.nnnorm.measurable
  have hρi : Integrable (fun ω ↦ (ρ ω : ℝ)) μ :=
    (hf.congr hf.aestronglyMeasurable.ae_eq_mk).norm
  have hrep : ∀ᵐ ω ∂μ, ‖f ω‖ = (ρ ω : ℝ) :=
    hf.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ congrArg norm hω
  let ν := μ.withDensity fun ω ↦ (ρ ω : ℝ≥0∞)
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [lintegral_coe_eq_integral ρ hρi]
    exact ENNReal.ofReal_ne_top)
  have hν : IsAtomless ν := hμ.of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  let g : Ω → E := fun ω ↦ (ρ ω : ℝ)⁻¹ • f ω
  have hscale : (fun ω ↦ (ρ ω : ℝ) • g ω) =ᵐ[μ] f := by
    filter_upwards [hrep] with ω hω
    by_cases hz : ρ ω = 0
    · have hfz : f ω = 0 := norm_eq_zero.mp (by simpa [hz] using hω)
      simp [g, hz, hfz]
    · simp [g, smul_smul, NNReal.coe_ne_zero.mpr hz]
  have hgmeas : AEStronglyMeasurable g ν :=
    hρ.coe_nnreal_real.inv.aestronglyMeasurable.smul
      (hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _))
  have hgbound : ∀ᵐ ω ∂ν, ‖g ω‖ ≤ (1 : ℝ) := by
    apply (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr
    filter_upwards [hrep] with ω hω hne
    have hρne : ρ ω ≠ 0 := by simpa only [Ne, ENNReal.coe_eq_zero] using hne
    change ‖(ρ ω : ℝ)⁻¹ • f ω‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (ρ ω).coe_nonneg, hω]
    exact (inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hρne)).le
  have hgp : MemLp g 2 ν := (memLp_top_of_bound hgmeas 1 hgbound).mono_exponent le_top
  have hwν : AEStronglyMeasurable w ν := hw.mono_ac (withDensity_absolutelyContinuous _ _)
  have hw01ν : ∀ᵐ ω ∂ν, w ω ∈ Icc (0 : ℝ) 1 :=
    (ae_withDensity_iff hρ.coe_nnreal_ennreal).mpr (hw01.mono fun _ hω _ ↦ hω)
  obtain ⟨A, hA, heq⟩ := exists_measurableSet_setIntegral_eq_of_memLp_two hν hgp hwν hw01ν
  rw [← integral_indicator hA] at heq
  simp only [ν, integral_withDensity_eq_integral_smul hρ, NNReal.smul_def] at heq
  have hleft : (fun ω ↦ (ρ ω : ℝ) • A.indicator g ω) =ᵐ[μ] A.indicator f := by
    filter_upwards [hscale] with ω hω
    by_cases hmem : ω ∈ A <;> simp [hmem, hω]
  have hright : (fun ω ↦ (ρ ω : ℝ) • (w ω • g ω)) =ᵐ[μ] fun ω ↦ w ω • f ω := by
    filter_upwards [hscale] with ω hω
    rw [smul_comm, hω]
  rw [integral_congr_ae hleft, integral_congr_ae hright, integral_indicator hA] at heq
  exact ⟨A, hA, heq⟩

/-- **Simultaneous measurable-weight Lyapunov splitting.** One measurable set replaces the
same scalar weight in every member of a finite family of finite-dimensional integrable maps. -/
@[main_result, folklore]
theorem exists_measurableSet_setIntegral_eq_of_finite {ι : Type*} [Finite ι]
    (hμ : IsAtomless μ) {f : ι → Ω → E} (hf : ∀ i, Integrable (f i) μ)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ) (hw01 : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ A : Set Ω, MeasurableSet A ∧ ∀ i, (∫ ω in A, f i ω ∂μ) = ∫ ω, w ω • f i ω ∂μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let F : Ω → ι → E := fun ω i ↦ f i ω
  have hF : Integrable F μ := by
    have heq : F = fun ω ↦ ∑ i : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i (f i ω) := by
      ext ω j
      simp [F, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).integrable_comp (hf i)
  have hwF : Integrable (fun ω ↦ w ω • F ω) μ := by
    refine hF.norm.mono' (hw.smul hF.aestronglyMeasurable) (hw01.mono fun ω hω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hω.2
  obtain ⟨A, hA, heq⟩ := exists_measurableSet_setIntegral_eq hμ hF hw hw01
  refine ⟨A, hA, fun i ↦ ?_⟩
  let π : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have hi := congrArg π heq
  rw [← π.integral_comp_comm hF.integrableOn, ← π.integral_comp_comm hwF] at hi
  simpa only [π, ContinuousLinearMap.proj_apply, Pi.smul_apply, F] using hi

end MeasureTheory
