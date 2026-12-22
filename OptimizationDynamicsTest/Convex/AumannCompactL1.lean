/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannCompactL1
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integrable-envelope Aumann regressions

Infinite measures, zero-density regions, empty feasible sets, and a concrete `L¹` but not
`L²` radius test the scope of the raw compactness theorem.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric OptimizationDynamics.Correspondence
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.AumannCompactL1

-- Arbitrarily varying closed subspaces and integrable radii over an arbitrary measure.
example {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {μ : Measure Ω} (C : Ω → Submodule ℝ H)
    (hc : ∀ ω, IsClosed (C ω : Set H)) {b : Ω → ℝ} (hbi : Integrable b μ)
    (hbn : ∀ᵐ ω ∂μ, 0 ≤ b ω) :
    IsCompact (toWeakSpace ℝ H ''
      aumannIntegral μ (fun ω ↦ (C ω : Set H) ∩ closedBall 0 (b ω))) ∧
    IsClosed (aumannIntegral μ (fun ω ↦ (C ω : Set H) ∩ closedBall 0 (b ω))) ∧
    (0 : H) ∈ aumannIntegral μ (fun ω ↦ (C ω : Set H) ∩ closedBall 0 (b ω)) := by
  have hclosed : ∀ᵐ ω ∂μ, IsClosed ((C ω : Set H) ∩ closedBall 0 (b ω)) :=
    Eventually.of_forall fun ω ↦ (hc ω).inter isClosed_closedBall
  have hconv : ∀ᵐ ω ∂μ, Convex ℝ ((C ω : Set H) ∩ closedBall 0 (b ω)) :=
    Eventually.of_forall fun ω ↦ (C ω).convex.inter (convex_closedBall (0 : H) (b ω))
  have hb : ∀ᵐ ω ∂μ, ∀ x ∈ (C ω : Set H) ∩ closedBall 0 (b ω), ‖x‖ ≤ b ω :=
    Eventually.of_forall fun _ _ hx ↦ mem_closedBall_zero_iff.mp hx.2
  refine ⟨isCompact_toWeakSpace_image_aumannIntegral_of_integrable_bound hbi hclosed hconv hb,
    isClosed_aumannIntegral_of_integrable_bound hbi hclosed hconv hb, ?_⟩
  refine ⟨fun _ ↦ 0, ⟨integrable_zero Ω H μ, ?_⟩, ?_⟩
  · filter_upwards [hbn] with ω hbω
    exact ⟨(C ω).zero_mem, by simpa using hbω⟩
  · simp

private def decay (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem decay_integrable : Integrable decay Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [decay, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) _)] using
    summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)

private theorem decay_integral : (∫ n, decay n ∂Measure.count) = 2 := by
  rw [integral_countable decay_integrable]
  simp only [count_real_singleton, one_smul, decay]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

-- Infinite counting measure, positive fibers that do not contain zero, and actual integral 2.
example : IsCompact (aumannIntegral Measure.count
      (fun n : ℕ ↦ Icc (decay n) (2 * decay n))) ∧
    (2 : ℝ) ∈ aumannIntegral Measure.count (fun n : ℕ ↦ Icc (decay n) (2 * decay n)) := by
  have hn (n : ℕ) : 0 ≤ decay n := pow_nonneg (by norm_num) _
  refine ⟨isCompact_aumannIntegral_of_integrable_bound (decay_integrable.const_mul 2)
    (Eventually.of_forall fun _ ↦ isClosed_Icc)
    (Eventually.of_forall fun _ ↦ convex_Icc _ _) ?_, ?_⟩
  · apply Eventually.of_forall
    intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ((hn n).trans hx.1)]
    exact hx.2
  · refine ⟨decay, ⟨decay_integrable, Eventually.of_forall fun n ↦ ?_⟩, decay_integral⟩
    exact ⟨le_rfl, by linarith [hn n]⟩

private def singularRadius (x : ℝ) : ℝ := x ^ (-(1 / 2) : ℝ)

private theorem singularRadius_integrable :
    Integrable singularRadius (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)

private theorem singularRadius_not_L2 :
    ¬ MemLp singularRadius 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  intro hp
  have hi := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have heq : (fun x ↦ singularRadius x ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun x ↦ x ^ (-1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [singularRadius, ← Real.rpow_mul_natCast hx.1.le]
    norm_num
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (by norm_num : (0 : ℝ) < 1)).mp (hi.congr heq)
  norm_num at h

-- The new theorem applies to a concrete integrable radius excluded by the L² theorem.
example : IsCompact (aumannIntegral (volume.restrict (Ioo (0 : ℝ) 1))
      (fun x : ℝ ↦ Icc (0 : ℝ) (singularRadius x))) ∧
    ¬ MemLp singularRadius 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨isCompact_aumannIntegral_of_integrable_bound singularRadius_integrable
    (Eventually.of_forall fun _ ↦ isClosed_Icc)
    (Eventually.of_forall fun _ ↦ convex_Icc _ _) ?_, singularRadius_not_L2⟩
  apply Eventually.of_forall
  intro x y hy
  rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
  exact hy.2

private def emptyAtZero (n : ℕ) : Set ℝ := if n = 0 then ∅ else {0}

-- On a zero-density region the scaled fibers may be unbounded, but their measure is zero.
example : aumannIntegral Measure.count (fun _ : ℕ ↦ ({0} : Set ℝ)) =
    aumannIntegral (Measure.count.withDensity fun _ : ℕ ↦ (0 : ℝ≥0∞))
      (fun _ : ℕ ↦ (univ : Set ℝ)) := by
  have hb : ∀ᵐ n ∂(Measure.count : Measure ℕ),
      ∀ x ∈ ({0} : Set ℝ), ‖x‖ ≤ ((0 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ x hx ↦ by simp [mem_singleton_iff.mp hx]
  have hz : ∀ᵐ n ∂(Measure.count : Measure ℕ),
      (0 : ℝ≥0) = 0 → (0 : ℝ) ∈ ({0} : Set ℝ) := by simp
  simpa using aumannIntegral_eq_withDensity_preimage (ρ := fun _ ↦ (0 : ℝ≥0))
    measurable_const hb hz

-- A zero envelope does not erase an infeasible fiber on a positive-measure event.
example : aumannIntegral Measure.count emptyAtZero = ∅ ∧
    IsCompact (toWeakSpace ℝ ℝ '' aumannIntegral Measure.count emptyAtZero) := by
  have hempty : aumannIntegral Measure.count emptyAtZero = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨f, hf, _⟩
    have hmem : ∀ n, f n ∈ emptyAtZero n := by simpa only [Measure.ae_count_iff] using hf.2
    simpa [emptyAtZero] using hmem 0
  refine ⟨hempty, isCompact_toWeakSpace_image_aumannIntegral_of_integrable_bound
    (integrable_zero ℕ ℝ Measure.count) ?_ ?_ ?_⟩
  · exact Eventually.of_forall fun n ↦ by by_cases h : n = 0 <;> simp [emptyAtZero, h]
  · exact Eventually.of_forall fun n ↦ by
      dsimp only [emptyAtZero]
      split_ifs
      · exact convex_empty
      · exact convex_singleton _
  · apply Eventually.of_forall
    intro n x hx
    by_cases h : n = 0
    · simp [emptyAtZero, h] at hx
    · have hxz : x = 0 := by simpa [emptyAtZero, h] using hx
      simp [hxz]

end OptimizationDynamicsTest.AumannCompactL1
