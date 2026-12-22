/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovWeighted
import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovPartition
import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Measurable weights, simultaneous moments, and zero-density regions

A nonconstant weight gives a nonzero signed moment even when the full signed integral is
zero. An unbounded `L¹` but not `L²` integrand vanishes on a positive-measure region. Weights
above one cannot generally be replaced by indicators.
-/

noncomputable section

open Set Filter Topology MeasureTheory Function

namespace OptimizationDynamicsTest.LyapunovWeighted

private def unitVolume : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitVolume := ⟨by simp [unitVolume]⟩

private theorem unitVolume_atomless : IsAtomless unitVolume :=
  IsAtomless.restrict inferInstance measurableSet_Icc

private theorem unit_mem : ∀ᵐ x ∂unitVolume, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private theorem unit_integral_pow (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂unitVolume) = ((n : ℝ) + 1)⁻¹ := by
  change (∫ x in Icc (0 : ℝ) 1, x ^ n) = _
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), integral_pow]
  norm_num

-- One event matches mass and a signed moment of w(x)=x.
-- Constant proportions cannot give that moment because the full signed integral is zero.
example : ∃ A : Set ℝ, MeasurableSet A ∧ unitVolume.real A = 1 / 2 ∧
    (∫ x in A, x - (1 / 2 : ℝ) ∂unitVolume) = 1 / 12 := by
  have hi : Integrable (fun x : ℝ ↦ x) unitVolume := continuous_id.integrableOn_Icc
  have hs : Integrable (fun x : ℝ ↦ x ^ 2) unitVolume := (continuous_pow 2).integrableOn_Icc
  have hid : (∫ x : ℝ, x ∂unitVolume) = 1 / 2 := by
    have h := unit_integral_pow 1
    norm_num at h ⊢
    exact h
  have hsq : (∫ x : ℝ, x ^ 2 ∂unitVolume) = 1 / 3 := by
    have h := unit_integral_pow 2
    norm_num at h ⊢
    exact h
  have hmoment : (∫ x : ℝ, x * (x - 1 / 2) ∂unitVolume) = 1 / 12 := by
    have heq : (fun x : ℝ ↦ x * (x - 1 / 2)) = fun x ↦ x ^ 2 - (1 / 2) * x := by
      funext x
      ring
    rw [heq, integral_sub hs (hi.const_mul (1 / 2)), integral_const_mul, hid, hsq]
    norm_num
  let f : Bool → ℝ → ℝ := fun b x ↦ if b then 1 else x - 1 / 2
  have hf (b : Bool) : Integrable (f b) unitVolume := by
    cases b
    · exact hi.sub (integrable_const _)
    · exact integrable_const _
  obtain ⟨A, hA, heq⟩ := exists_measurableSet_setIntegral_eq_of_finite unitVolume_atomless hf
    measurable_id.aestronglyMeasurable unit_mem
  refine ⟨A, hA, ?_, ?_⟩
  · simpa [f, hid, setIntegral_const, smul_eq_mul] using heq true
  · have h := heq false
    change (∫ x in A, x - (1 / 2 : ℝ) ∂unitVolume) =
      ∫ x : ℝ, x * (x - 1 / 2) ∂unitVolume at h
    rwa [hmoment] at h

private def halfInterval : Set ℝ := Ioo (0 : ℝ) (1 / 2)

private def truncatedRadius (x : ℝ) : ℝ := halfInterval.indicator (fun y ↦ y ^ (-(1 / 2) : ℝ)) x

private theorem restrict_half :
    unitVolume.restrict halfInterval = volume.restrict halfInterval := by
  have hsub : halfInterval ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩
  rw [unitVolume, Measure.restrict_restrict
    (show MeasurableSet halfInterval from measurableSet_Ioo), inter_eq_left.mpr hsub]

private theorem truncated_integrable : Integrable truncatedRadius unitVolume := by
  have hi : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) halfInterval unitVolume := by
    rw [IntegrableOn, restrict_half]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff
      (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by norm_num)
  exact hi.integrable_indicator measurableSet_Ioo

private theorem truncated_not_L2 : ¬ MemLp truncatedRadius 2 unitVolume := by
  intro hp
  have hp' := (memLp_indicator_iff_restrict (f := fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ))
    (p := 2) (μ := unitVolume) (s := halfInterval) measurableSet_Ioo).mp hp
  rw [restrict_half] at hp'
  have hi := (memLp_two_iff_integrable_sq hp'.aestronglyMeasurable).mp hp'
  have heq : (fun x : ℝ ↦ (x ^ (-(1 / 2) : ℝ)) ^ 2) =ᵐ[volume.restrict halfInterval]
      (fun x ↦ x ^ (-1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← Real.rpow_mul_natCast hx.1.le]
    norm_num
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (by norm_num : (0 : ℝ) < 1 / 2)).mp (hi.congr heq)
  norm_num at h

-- L1 reduction is needed, and the norm density is zero on a positive-measure region.
example : (∃ A : Set ℝ, MeasurableSet A ∧
      (∫ x in A, truncatedRadius x ∂unitVolume) = ∫ x, x • truncatedRadius x ∂unitVolume) ∧
    ¬ MemLp truncatedRadius 2 unitVolume ∧
    0 < unitVolume (Ioo (1 / 2 : ℝ) 1) ∧
    ∀ x ∈ Ioo (1 / 2 : ℝ) 1, truncatedRadius x = 0 := by
  refine ⟨exists_measurableSet_setIntegral_eq unitVolume_atomless truncated_integrable
    measurable_id.aestronglyMeasurable unit_mem, truncated_not_L2, ?_, ?_⟩
  · have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
    norm_num [unitVolume, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub]
  · intro x hx
    exact indicator_of_notMem (fun h ↦ (not_lt_of_gt hx.1) h.2) _

-- The [0,1] weight bound is essential, even for a positive constant scalar integrand.
example : ¬ ∃ A : Set ℝ, MeasurableSet A ∧ (∫ _ in A, (1 : ℝ) ∂unitVolume) = 2 := by
  rintro ⟨A, _, heq⟩
  have hle : unitVolume.real A ≤ 1 := by simp
  simp only [setIntegral_const, smul_eq_mul, mul_one] at heq
  linarith

private def vectorCost (b : Bool) (x : ℝ) : ℝ × ℝ :=
  if b then (x - 1 / 2, 1) else (-x, 2)

private def mixWeight (b : Bool) (x : ℝ) : ℝ := if b then x else 1 - x

-- State-dependent weights become an exact everywhere partition preserving all cross vector costs.
-- The weights are negative outside the support of the source probability.
example : (∃ A : Bool → Set ℝ,
      (∀ b, MeasurableSet (A b)) ∧ Pairwise (Disjoint on A) ∧ (⋃ b, A b) = univ ∧
      (∀ b c, (∫ x in A b, vectorCost c x ∂unitVolume) =
        ∫ x, mixWeight b x • vectorCost c x ∂unitVolume) ∧
      (∫ x, (∑ b, (A b).indicator (vectorCost b) x) ∂unitVolume) =
        ∑ b, ∫ x, mixWeight b x • vectorCost b x ∂unitVolume) ∧
    mixWeight true (-1) < 0 := by
  have hi : Integrable (fun x : ℝ ↦ x) unitVolume := continuous_id.integrableOn_Icc
  have hf (b : Bool) : Integrable (vectorCost b) unitVolume := by
    cases b
    · exact hi.neg.prodMk (integrable_const _)
    · exact (hi.sub (integrable_const _)).prodMk (integrable_const _)
  have hw (b : Bool) : AEStronglyMeasurable (mixWeight b) unitVolume := by
    cases b
    · exact (measurable_const.sub measurable_id).aestronglyMeasurable
    · exact measurable_id.aestronglyMeasurable
  have hn (b : Bool) : ∀ᵐ x ∂unitVolume, 0 ≤ mixWeight b x := by
    cases b
    · exact unit_mem.mono fun _ hx ↦ sub_nonneg.mpr hx.2
    · exact unit_mem.mono fun _ hx ↦ hx.1
  have hs : ∀ᵐ x ∂unitVolume, ∑ b : Bool, mixWeight b x = 1 :=
    Eventually.of_forall fun _ ↦ by simp [mixWeight]
  exact ⟨exists_partition_setIntegral_eq_fintype unitVolume_atomless hf hw hn hs,
    by norm_num [mixWeight]⟩

-- A nonempty outcome index is necessary for a partition of a nonempty source.
example : ¬ ∃ A : Fin 0 → Set ℝ, (⋃ i, A i) = univ := by
  rintro ⟨A, hA⟩
  obtain ⟨i, _⟩ := mem_iUnion.mp (hA.symm ▸ mem_univ (0 : ℝ))
  exact Fin.elim0 i

end OptimizationDynamicsTest.LyapunovWeighted
