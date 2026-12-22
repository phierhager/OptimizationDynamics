/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannPurification
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannFiniteDimensional
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovCompact
import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moving-fiber purification and raw compactness regressions

Nonconstant planar two-point fibers and nonconstant weights give a prescribed pair of
moments. Null fibers may be unbounded and nonclosed. A singular `L¹` but not `L²` envelope,
empty feasible sets, and an atomic counterexample check the stated hypotheses.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric OptimizationDynamics.Correspondence

namespace OptimizationDynamicsTest.AumannPurification

private def unitVolume : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitVolume := ⟨by simp [unitVolume]⟩

private instance : NullSingletonClass unitVolume :=
  inferInstanceAs (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))

private theorem unit_atomless : IsAtomless unitVolume :=
  IsAtomless.restrict inferInstance measurableSet_Icc

private theorem unit_mem : ∀ᵐ x ∂unitVolume, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private theorem unit_integral_pow (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂unitVolume) = ((n : ℝ) + 1)⁻¹ := by
  change (∫ x in Icc (0 : ℝ) 1, x ^ n) = _
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), integral_pow]
  norm_num

private def upperChoice (x : ℝ) : ℝ × ℝ := (x, x ^ 2)

private def lowerChoice (x : ℝ) : ℝ × ℝ := (-x, 0)

private def movingPair (x : ℝ) : Set (ℝ × ℝ) := {upperChoice x, lowerChoice x}

private theorem movingPair_measurable : IsEffrosMeasurable movingPair :=
  (isEffrosMeasurable_singleton (by unfold upperChoice; fun_prop : Measurable upperChoice)).union
    (isEffrosMeasurable_singleton (by unfold lowerChoice; fun_prop : Measurable lowerChoice))

private theorem movingPair_closed (x : ℝ) : IsClosed (movingPair x) :=
  (isCompact_singleton.insert _).isClosed

private theorem movingPair_bound :
    ∀ᵐ x ∂unitVolume, ∀ y ∈ movingPair x, ‖y‖ ≤ (1 : ℝ) := by
  filter_upwards [unit_mem] with x hx y hy
  have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  rcases (by simpa only [movingPair, mem_insert_iff, mem_singleton_iff] using hy) with rfl | rfl
  · exact norm_prod_le_iff.mpr
      ⟨by simpa [upperChoice, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2,
        by simpa [upperChoice, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] using hsq⟩
  · exact norm_prod_le_iff.mpr
      ⟨by simpa [lowerChoice, norm_neg, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2,
        by simp [lowerChoice]⟩

private def mixture (x : ℝ) : ℝ × ℝ :=
  x • upperChoice x + (1 - x) • lowerChoice x

private theorem mixture_integrable : Integrable mixture unitVolume :=
  (by unfold mixture upperChoice lowerChoice; fun_prop : Continuous mixture).integrableOn_Icc

private theorem mixture_mem :
    ∀ᵐ x ∂unitVolume, mixture x ∈ convexHull ℝ (movingPair x) := by
  filter_upwards [unit_mem] with x hx
  exact convex_convexHull ℝ (movingPair x)
    (subset_convexHull ℝ _ (by simp [movingPair]))
    (subset_convexHull ℝ _ (by simp [movingPair])) hx.1 (sub_nonneg.mpr hx.2)
    (by ring)

private theorem mixture_integral : (∫ x, mixture x ∂unitVolume) = (1 / 6, 1 / 4) := by
  have hid : Integrable (fun x : ℝ ↦ x) unitVolume := continuous_id.integrableOn_Icc
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) unitVolume := (continuous_pow 2).integrableOn_Icc
  apply Prod.ext
  · rw [fst_integral mixture_integrable]
    have heq : (fun x ↦ (mixture x).1) = fun x ↦ 2 * x ^ 2 - x := by
      funext x
      dsimp [mixture, upperChoice, lowerChoice]
      ring
    rw [heq, integral_sub (hsq.const_mul 2) hid, integral_const_mul, unit_integral_pow 2]
    have h := unit_integral_pow 1
    norm_num at h ⊢
    rw [h]
    norm_num
  · rw [snd_integral mixture_integrable]
    have heq : (fun x ↦ (mixture x).2) = fun x ↦ x ^ 3 := by
      funext x
      dsimp [mixture, upperChoice, lowerChoice]
      ring
    rw [heq, unit_integral_pow 3]
    norm_num

-- The output is an actual selection from the two moving points, with two exact moments.
example : ∃ g : ℝ → ℝ × ℝ, Integrable g unitVolume ∧
    (∀ᵐ x ∂unitVolume, g x = upperChoice x ∨ g x = lowerChoice x) ∧
    (∫ x, g x ∂unitVolume) = (1 / 6, 1 / 4) := by
  obtain ⟨g, hg, heq⟩ := exists_integrableSelection_integral_eq_of_convexHull unit_atomless
    movingPair_measurable (Eventually.of_forall movingPair_closed)
    (integrable_const 1) movingPair_bound ⟨mixture_integrable, mixture_mem⟩
  exact ⟨g, hg.1, by simpa only [movingPair, mem_insert_iff, mem_singleton_iff] using hg.2,
    heq.trans mixture_integral⟩

private def badAtZero (x : ℝ) : Set (ℝ × ℝ) :=
  if x = 0 then {p | 0 < p.1} else movingPair x

example : ¬ IsClosed (badAtZero 0) ∧ ¬ Bornology.IsBounded (badAtZero 0) := by
  have heq : badAtZero 0 = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext p
    simp [badAtZero]
  constructor
  · intro hc
    have hzero : (0, 0) ∈ closure (badAtZero 0) := by
      rw [heq, closure_prod_eq, closure_Ioi, closure_univ]
      simp
    rw [hc.closure_eq] at hzero
    norm_num [badAtZero] at hzero
  · intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ × ℝ)
    have hpos : 0 < |R| + 1 := by positivity
    have hp : (|R| + 1, 0) ∈ badAtZero 0 := by simpa [badAtZero] using hpos
    have hnorm := norm_prod_le_iff.mp (mem_closedBall_zero_iff.mp (hR hp))
    have hle : |R| + 1 ≤ R := by
      simpa only [Real.norm_eq_abs, abs_of_pos hpos] using hnorm.1
    linarith [le_abs_self R]

-- The exceptional fiber is nonclosed and unbounded. Only almost-sure regularity is used.
example : IsCompact (aumannIntegral unitVolume badAtZero) ∧
    aumannIntegral unitVolume (fun x ↦ convexHull ℝ (badAtZero x)) =
      aumannIntegral unitVolume badAtZero := by
  have hM : IsEffrosMeasurable badAtZero :=
    (isEffrosMeasurable_const {p : ℝ × ℝ | 0 < p.1}).ite movingPair_measurable
      (measurableSet_singleton (0 : ℝ))
  have heq : badAtZero =ᵐ[unitVolume] movingPair :=
    (unitVolume.ae_ne 0).mono fun x hx ↦ by simp only [badAtZero, hx, ↓reduceIte]
  have hc : ∀ᵐ x ∂unitVolume, IsClosed (badAtZero x) :=
    heq.mono fun x hx ↦ hx.symm ▸ movingPair_closed x
  have hb : ∀ᵐ x ∂unitVolume, ∀ y ∈ badAtZero x, ‖y‖ ≤ (1 : ℝ) := by
    filter_upwards [heq, movingPair_bound] with x hx hb
    simpa only [hx] using hb
  exact ⟨isCompact_aumannIntegral_of_isAtomless unit_atomless hM hc (integrable_const 1) hb,
    aumannIntegral_convexHull_eq_of_isAtomless unit_atomless hM hc (integrable_const 1) hb⟩

private def openVolume : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsFiniteMeasure openVolume := isFiniteMeasure_restrict.mpr (by simp)

private theorem singular_integrable :
    Integrable (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) openVolume :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)

private def radius : ℝ → ℝ := singular_integrable.aestronglyMeasurable.mk
  (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ))

private theorem radius_measurable : Measurable radius :=
  singular_integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable

private theorem radius_integrable : Integrable radius openVolume :=
  singular_integrable.congr singular_integrable.aestronglyMeasurable.ae_eq_mk

-- A measurable representative of x^(-1/2) gives genuinely L¹, non-L² moving fibers.
example : IsCompact (aumannIntegral openVolume (fun x ↦ {-radius x, radius x})) ∧
    ¬ MemLp radius 2 openVolume := by
  have hM : IsEffrosMeasurable (fun x ↦ {-radius x, radius x}) :=
    (isEffrosMeasurable_singleton radius_measurable.neg).union
      (isEffrosMeasurable_singleton radius_measurable)
  refine ⟨isCompact_aumannIntegral_of_isAtomless
    (IsAtomless.restrict inferInstance measurableSet_Ioo) hM
    (Eventually.of_forall fun _ ↦ (isCompact_singleton.insert _).isClosed)
    radius_integrable.norm (Eventually.of_forall fun x y hy ↦ ?_), ?_⟩
  · rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hy) with rfl | rfl <;> simp
  · intro hp
    have hi := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
    have heq : (fun x ↦ radius x ^ 2) =ᵐ[openVolume] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
      filter_upwards [singular_integrable.aestronglyMeasurable.ae_eq_mk,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      change x ^ (-(1 / 2) : ℝ) = radius x at hx
      rw [← hx, ← Real.rpow_mul_natCast hxI.1.le]
      norm_num
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
      (by norm_num : (0 : ℝ) < 1)).mp (hi.congr heq)
    norm_num at h

-- Compactness is for the actual range of an unbounded signed vector integrand.
example : IsCompact {y : ℝ × ℝ | ∃ A : Set ℝ, MeasurableSet A ∧
      (∫ x in A, (radius x - 3, (1 : ℝ)) ∂openVolume) = y} ∧
    Convex ℝ {y : ℝ × ℝ | ∃ A : Set ℝ, MeasurableSet A ∧
      (∫ x in A, (radius x - 3, (1 : ℝ)) ∂openVolume) = y} :=
  isCompact_convex_range_setIntegral (IsAtomless.restrict inferInstance measurableSet_Ioo)
    ((radius_integrable.sub (integrable_const 3)).prodMk (integrable_const 1))

-- Empty fibers on a positive-measure event cannot acquire a fictitious selection.
example : aumannIntegral unitVolume (fun _ ↦ (∅ : Set ℝ)) = ∅ ∧
    IsCompact (aumannIntegral unitVolume (fun _ ↦ (∅ : Set ℝ))) := by
  have heq : aumannIntegral unitVolume (fun _ ↦ (∅ : Set ℝ)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨f, hf, _⟩
    exact IsProbabilityMeasure.ne_zero unitVolume (by simpa using hf.2)
  exact ⟨heq, isCompact_aumannIntegral_of_isAtomless unit_atomless
    (isEffrosMeasurable_const ∅) (Eventually.of_forall fun _ ↦ isClosed_empty)
    (integrable_const (0 : ℝ)) (Eventually.of_forall fun _ _ hx ↦ hx.elim)⟩

-- Dropping atomlessness would make convexification add an unattainable mean.
example : (0 : ℝ) ∈ aumannIntegral (Measure.dirac (0 : ℝ))
      (fun _ ↦ convexHull ℝ ({-1, 1} : Set ℝ)) ∧
    (0 : ℝ) ∉ aumannIntegral (Measure.dirac (0 : ℝ)) (fun _ ↦ ({-1, 1} : Set ℝ)) := by
  rw [aumannIntegral_dirac, aumannIntegral_dirac]
  constructor
  · rw [convexHull_pair]
    exact Icc_subset_segment (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
  · norm_num

-- Infinite compact generators, the empty hull, and zero-dimensional targets are covered.
example : IsCompact (convexHull ℝ (sphere (0 : ℝ × ℝ) 1)) :=
  (isCompact_sphere _ _).convexHull_real

example : IsCompact (convexHull ℝ (∅ : Set (Fin 0 → ℝ))) :=
  isCompact_empty.convexHull_real

end OptimizationDynamicsTest.AumannPurification
