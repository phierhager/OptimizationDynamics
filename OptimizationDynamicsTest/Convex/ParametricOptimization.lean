/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Topology.Order.Berge
import OptimizationDynamics.Foundations.Topology.SetValued
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary examples for parametric optimization

Translated intervals have no common compact range but satisfy Berge's hypotheses. An
objective that jumps off a moving singleton needs continuity only on the feasible graph.
A linear objective on a fixed interval has a continuous value and a discontinuous optimizer
jump when uniqueness fails.
-/

open Set Filter Topology OptimizationDynamics.ParametricOptimization

namespace OptimizationDynamicsTest.ParametricOptimization

private def moving : ℝ → Set ℝ :=
  OptimizationDynamics.Correspondence.parametricImage (Icc 0 1) (fun p ↦ p.1 + p.2)
private def cost (p : ℝ × ℝ) : ℝ := p.1 + p.2

private theorem moving_compact (t : ℝ) : IsCompact (moving t) :=
  OptimizationDynamics.Correspondence.isCompact_parametricImage _ _ isCompact_Icc
    (by fun_prop) t

private theorem moving_mem (t : ℝ) : t ∈ moving t :=
  ⟨0, by norm_num, by simp⟩

private theorem moving_nonempty (t : ℝ) : (moving t).Nonempty := ⟨t, moving_mem t⟩

private theorem moving_upper : UpperHemicontinuous moving :=
  OptimizationDynamics.Correspondence.upperHemicontinuous_parametricImage _ _ isCompact_Icc
    (by fun_prop)

private theorem moving_lower : LowerHemicontinuous moving :=
  OptimizationDynamics.Correspondence.lowerHemicontinuous_parametricImage _ _ (by fun_prop)

private theorem cost_continuous : Continuous cost := by unfold cost; fun_prop

private theorem moving_value (t : ℝ) : minimumValue moving cost t = 2 * t := by
  apply le_antisymm
  · have h := minimumValue_le moving cost (moving_compact t) cost_continuous.continuousOn
      (moving_mem t)
    change minimumValue moving cost t ≤ t + t at h
    linarith
  · obtain ⟨y, hy, hv⟩ := exists_minimumValue moving cost (moving_compact t)
      (moving_nonempty t) cost_continuous.continuousOn
    rw [← hv]
    obtain ⟨z, hz, rfl⟩ := hy
    change 2 * t ≤ t + (t + z)
    linarith [hz.1]

private theorem moving_maximum (t : ℝ) : maximumValue moving cost t = 2 * t + 1 := by
  apply le_antisymm
  · obtain ⟨y, hy, hv⟩ := exists_maximumValue moving cost (moving_compact t)
      (moving_nonempty t) cost_continuous.continuousOn
    rw [← hv]
    obtain ⟨z, hz, rfl⟩ := hy
    change t + (t + z) ≤ 2 * t + 1
    linarith [hz.2]
  · have h := le_maximumValue moving cost (moving_compact t) cost_continuous.continuousOn
      (y := t + 1) ⟨1, by norm_num, rfl⟩
    change t + (t + 1) ≤ maximumValue moving cost t at h
    linarith

private theorem moving_minimizers (t : ℝ) : minimizers moving cost t = {t} := by
  ext y
  constructor
  · intro hy
    have heq := hy.2
    rw [moving_value] at heq
    change t + y = 2 * t at heq
    rw [mem_singleton_iff]
    linarith
  · intro hy
    rw [mem_singleton_iff] at hy
    subst y
    refine ⟨moving_mem t, ?_⟩
    rw [moving_value]
    change t + t = 2 * t
    ring

example : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t, g t = t := by
  have huniq : ∀ t, (minimizers moving cost t).Subsingleton := by
    intro t
    rw [moving_minimizers]
    exact subsingleton_singleton
  obtain ⟨g, hg, hopt⟩ := exists_continuous_minimizer moving cost moving_compact moving_nonempty
    moving_upper moving_lower cost_continuous.continuousOn huniq
  exact ⟨g, hg, fun t ↦ by simpa only [moving_minimizers, mem_singleton_iff] using hopt t⟩

private def diagonal (t : ℝ) : Set ℝ := {t}
private noncomputable def offGraphJump (p : ℝ × ℝ) : ℝ := if p.2 = p.1 then p.1 else 0

private theorem jump_graph_continuous :
    ContinuousOn offGraphJump {p | p.2 ∈ diagonal p.1} := by
  apply continuous_fst.continuousOn.congr
  intro p hp
  have heq : p.2 = p.1 := mem_singleton_iff.mp hp
  simp [offGraphJump, heq]

example : Continuous (minimumValue diagonal offGraphJump) :=
  berge_continuous_minimumValue diagonal offGraphJump (fun _ ↦ isCompact_singleton)
    (fun t ↦ ⟨t, mem_singleton t⟩)
    (upperHemicontinuous_singleton_iff.mpr continuous_id)
    (lowerHemicontinuous_singleton_iff.mpr continuous_id) jump_graph_continuous

private def fixed (_ : ℝ) : Set ℝ := Icc (-1) 1
private def linearCost (p : ℝ × ℝ) : ℝ := p.1 * p.2

private theorem linear_value (t : ℝ) : minimumValue fixed linearCost t = -|t| := by
  let y : ℝ := if 0 ≤ t then -1 else 1
  have hy : y ∈ fixed t := by dsimp [y, fixed]; split_ifs <;> norm_num
  have hval : linearCost (t, y) = -|t| := by
    dsimp [linearCost, y]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos (not_le.mp h).le]
  have hleast : IsLeast ((fun z ↦ linearCost (t, z)) '' fixed t) (-|t|) := by
    refine ⟨⟨y, hy, hval⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzabs : |z| ≤ 1 := abs_le.mpr hz
    have hbound : |t * z| ≤ |t| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hzabs (abs_nonneg t)
    exact (abs_le.mp hbound).1
  exact hleast.csInf_eq

private theorem positive_minimizer {t y : ℝ} (ht : 0 < t)
    (hy : y ∈ minimizers fixed linearCost t) : y = -1 := by
  have heq := hy.2
  rw [linear_value] at heq
  change t * y = -|t| at heq
  apply mul_left_cancel₀ ht.ne'
  simpa only [abs_of_pos ht, mul_neg_one] using heq

private theorem negative_minimizer {t y : ℝ} (ht : t < 0)
    (hy : y ∈ minimizers fixed linearCost t) : y = 1 := by
  have heq := hy.2
  rw [linear_value] at heq
  change t * y = -|t| at heq
  apply mul_left_cancel₀ ht.ne
  simpa only [abs_of_neg ht, neg_neg, mul_one] using heq

example : ¬ ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t, g t ∈ minimizers fixed linearCost t := by
  rintro ⟨g, hg, hopt⟩
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.comp hlim).congr' (Eventually.of_forall fun n ↦
      positive_minimizer (hδ n) (hopt _))
  have hneg : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.comp (by simpa using hlim.neg)).congr'
      (Eventually.of_forall fun n ↦ negative_minimizer (neg_lt_zero.mpr (hδ n)) (hopt _))
  have h0 := tendsto_nhds_unique hpos tendsto_const_nhds
  have h1 := tendsto_nhds_unique hneg tendsto_const_nhds
  norm_num [h0] at h1

end OptimizationDynamicsTest.ParametricOptimization
