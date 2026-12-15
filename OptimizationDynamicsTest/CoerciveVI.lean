/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.CoerciveExistence
import OptimizationDynamics.VI.NormalConeCharacterization

/-!
# Weak compactness, hemicontinuity, and coercive VI boundary examples

A discontinuous monotone field has a constructed Minty solution but no Stampacchia solution.
Nonmonotone cubic fields exercise proper and pairwise pseudomonotone coercivity.
A translated identity in any real Hilbert space exercises the reflexive theorem on an
unbounded domain, with reflexivity supplied by the existing Riesz representation instance.
-/

open Set Metric OptimizationDynamics

namespace OptimizationDynamicsTest.CoerciveVI

private noncomputable def jumpField (x : ℝ) : StrongDual ℝ ℝ :=
  (if x ≤ 0 then -1 else 1) • ContinuousLinearMap.id ℝ ℝ

private theorem jump_monotone : IsMonotoneOn jumpField (Icc (-1 : ℝ) 1) := by
  intro x _ y _
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;>
    simp [jumpField, hx, hy, sub_apply] <;> linarith

example : ∃ x, VI.IsMintySolution jumpField (Icc (-1 : ℝ) 1) x ∧ x = 0 := by
  obtain ⟨x, hx, h⟩ := VI.exists_isMintySolution_of_isCompact_weak
    (convex_Icc (-1) 1) ⟨0, by norm_num⟩
    (isCompact_Icc.image (toWeakSpaceCLM ℝ ℝ).continuous) jump_monotone
  refine ⟨x, ⟨hx, h⟩, le_antisymm (le_of_not_gt fun hpos ↦ ?_)
    (le_of_not_gt fun hneg ↦ ?_)⟩
  · have hmid := h (show x / 2 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hsign : ¬ x / 2 ≤ 0 := by linarith
    simp [jumpField, hsign] at hmid
    linarith
  · have hmid := h (show x / 2 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hsign : x / 2 ≤ 0 := by linarith
    simp [jumpField, hsign] at hmid
    linarith

-- Hemicontinuity cannot be omitted when converting the preceding Minty solution to a VI.
example : ¬ ∃ x, VI.IsVISolution jumpField (Icc (-1 : ℝ) 1) x := by
  rintro ⟨x, _, h⟩
  by_cases hx : x ≤ 0
  · have hh := h (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    simp [jumpField, hx] at hh
    linarith
  · have hh := h (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    simp [jumpField, hx] at hh

private noncomputable def cubicField (x : ℝ) : StrongDual ℝ ℝ :=
  (x ^ 3 - x - 2) • ContinuousLinearMap.id ℝ ℝ

example : ¬ IsMonotoneOn cubicField univ := by
  intro h
  have hh := h (x := 0) (y := 1 / 2) (mem_univ _) (mem_univ _)
  norm_num [cubicField, sub_apply] at hh

example : ∃ x : ℝ, x ^ 3 - x - 2 = 0 := by
  have hout : ∀ z ∈ (univ : Set ℝ), dist z 0 = 3 → 0 < cubicField z (z - 0) := by
    intro z _ hz
    have habs : |z| = 3 := by simpa only [Real.dist_eq, sub_zero] using hz
    have hsq : z * z = 9 := by nlinarith [sq_abs z]
    have hupper : z ≤ 3 := (le_abs_self z).trans_eq habs
    change 0 < (z ^ 3 - z - 2) * (z - 0)
    rw [show (z ^ 3 - z - 2) * (z - 0) = (z * z) * (z * z) - z * z - 2 * z by ring, hsq]
    linarith
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_coercive_proper convex_univ isClosed_univ
    (mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) < 3) (F := cubicField)
    (by unfold cubicField; fun_prop) hout
  have hzero := VI.isVISolution_univ_iff.mp hx
  have hval := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hzero
  exact ⟨x, by simpa [cubicField] using hval⟩

-- An unbounded domain with a continuous field need not have a solution without coercivity.
example : ¬ ∃ x : ℝ, VI.IsVISolution (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) univ x := by
  rintro ⟨x, hx⟩
  have hzero := VI.isVISolution_univ_iff.mp hx
  have hh := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hzero
  norm_num at hh

private noncomputable def curvedField (x : ℝ) : StrongDual ℝ ℝ :=
  (((x - 2) ^ 2 + 1) * x) • ContinuousLinearMap.id ℝ ℝ

private theorem curved_pseudomonotone : VI.IsPseudomonotoneOn curvedField univ := by
  intro x _ y _ hxy
  change 0 ≤ (((x - 2) ^ 2 + 1) * x) * (y - x) at hxy
  change 0 ≤ (((y - 2) ^ 2 + 1) * y) * (y - x)
  have hxpos : 0 < (x - 2) ^ 2 + 1 := by positivity
  rw [mul_assoc] at hxy ⊢
  have hbase := nonneg_of_mul_nonneg_right hxy hxpos
  have hybase : 0 ≤ y * (y - x) := by nlinarith [sq_nonneg (y - x)]
  exact mul_nonneg (by positivity) hybase

example : ¬ IsMonotoneOn curvedField univ := by
  intro h
  have hh := h (x := 1) (y := 3 / 2) (mem_univ _) (mem_univ _)
  norm_num [curvedField, sub_apply] at hh

-- Positive scaling preserves pairwise pseudomonotonicity, while this field is not monotone.
example : ∃ x : ℝ, VI.IsVISolution curvedField univ x ∧ x = 0 := by
  have hco : VI.IsPairingCoerciveOn curvedField univ 0 := by
    intro c
    refine ⟨max 1 c, fun z _ hz ↦ ?_⟩
    have habs : max 1 c ≤ |z| := by simpa only [Real.dist_eq, sub_zero] using hz
    have hpos : 0 < |z| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans habs)
    have hlarge : c ≤ |z| := (le_max_right _ _).trans habs
    change c ≤ ((((z - 2) ^ 2 + 1) * z) * (z - 0)) / dist z 0
    rw [Real.dist_eq, sub_zero]
    apply (le_div_iff₀ hpos).mpr
    calc
      c * |z| ≤ |z| * |z| := mul_le_mul_of_nonneg_right hlarge (abs_nonneg z)
      _ = z * z := by nlinarith [sq_abs z]
      _ ≤ ((z - 2) ^ 2 + 1) * (z * z) := by
        nlinarith [mul_nonneg (sq_nonneg (z - 2)) (mul_self_nonneg z)]
      _ = (((z - 2) ^ 2 + 1) * z) * z := by ring
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_pairingCoercive_reflexive_of_pseudomonotone
    convex_univ isClosed_univ (mem_univ (0 : ℝ)) curved_pseudomonotone
    (ContinuousOn.isHemicontinuousOn convex_univ (by unfold curvedField; fun_prop)) hco
  refine ⟨x, hx, ?_⟩
  have hzero := VI.isVISolution_univ_iff.mp hx
  have hcoef : ((x - 2) ^ 2 + 1) * x = 0 := by
    simpa [curvedField] using congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) hzero
  exact (mul_eq_zero.mp hcoef).resolve_left (by positivity)

-- There is no finite-dimensionality or norm-compactness assumption on the Hilbert space.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : H) : ∃ x, VI.IsVISolution (fun z ↦ innerSL ℝ (z - b)) univ x ∧ x = b := by
  have hm : IsMonotoneOn (fun z ↦ innerSL ℝ (z - b)) univ := by
    rw [isMonotoneOn_innerSL_iff]
    intro x _ y _
    rw [show (x - b) - (y - b) = x - y by abel]
    exact real_inner_self_nonneg
  have hf : ContinuousOn (fun z ↦ innerSL ℝ (z - b)) univ := by fun_prop
  have hco : VI.IsPairingCoerciveOn (fun z ↦ innerSL ℝ (z - b)) univ (0 : H) := by
    intro c
    refine ⟨max 1 (c + ‖b‖), fun z _ hz ↦ ?_⟩
    rw [dist_zero_right] at hz
    have hpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
    have hlarge : c + ‖b‖ ≤ ‖z‖ := (le_max_right _ _).trans hz
    simp only [sub_zero, dist_zero_right, innerSL_apply_apply]
    apply (le_div_iff₀ hpos).mpr
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [real_inner_le_norm b z, mul_nonneg (sub_nonneg.mpr hlarge) hpos.le]
  obtain ⟨x, hx⟩ := VI.exists_isVISolution_of_pairingCoercive_reflexive
    convex_univ isClosed_univ (mem_univ (0 : H)) hm
    (ContinuousOn.isHemicontinuousOn convex_univ hf) hco
  refine ⟨x, hx, ?_⟩
  have hzero := VI.isVISolution_univ_iff.mp hx
  have heq : innerSL ℝ (x - b) = innerSL ℝ (0 : H) := by simpa using hzero
  exact sub_eq_zero.mp (innerSL_inj.mp heq)

end OptimizationDynamicsTest.CoerciveVI
