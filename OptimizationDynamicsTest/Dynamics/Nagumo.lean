/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Nagumo
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum

/-! # Actual nonlinear Nagumo invariance and necessary hypothesis guards -/

noncomputable section

open Filter Function Metric Set ODE
open OptimizationDynamics.VariationalAnalysis
open scoped Topology

namespace OptimizationDynamicsTest.Nagumo

private def disconnected : Set ℝ := Icc 0 Real.pi ∪ {-Real.pi}

private lemma disconnected_closed : IsClosed disconnected := isClosed_Icc.union isClosed_singleton

private lemma sine_interval_tangent (x : ℝ) (hx : x ∈ Icc 0 Real.pi) :
    Real.sin x ∈ posTangentConeAt (Icc 0 Real.pi) x := by
  apply (mem_posTangentConeAt_Icc_iff hx).mpr
  constructor <;> intro h <;> simp [h]

private lemma sine_disconnected_tangent (x : ℝ) (hx : x ∈ disconnected) :
    Real.sin x ∈ posTangentConeAt disconnected x := by
  rcases hx with hx | hx
  · exact tangentConeAt_mono subset_union_left (sine_interval_tangent x hx)
  · rw [mem_singleton_iff] at hx
    subst x
    simp only [Real.sin_neg, Real.sin_pi, neg_zero]
    exact zero_mem_posTangentConeAt_of_mem (Or.inr (mem_singleton _))

private lemma disconnected_not_convex : ¬ Convex ℝ disconnected := by
  intro hconv
  have h0 : (0 : ℝ) ∈ disconnected := Or.inl ⟨le_rfl, Real.pi_pos.le⟩
  have hneg : -Real.pi ∈ disconnected := Or.inr (mem_singleton _)
  have hmid := hconv h0 hneg (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hm : -Real.pi / 2 ∈ disconnected := by
    convert hmid using 1
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rcases hm with hI | hsingle
  · linarith [hI.1, Real.pi_pos]
  · have heq := mem_singleton_iff.mp hsingle
    linarith [Real.pi_pos]

private lemma sine_forward : IsForwardInvariant (globalLipschitzFlow Real.lipschitzWith_sin)
    disconnected :=
  (globalLipschitzFlow_nagumo_iff disconnected_closed Real.lipschitzWith_sin).mpr
    sine_disconnected_tangent

-- The original nonlinear field preserves a nonconvex closed domain under the constructed flow.
example {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ disconnected) :
    globalLipschitzFlow Real.lipschitzWith_sin t x ∈ disconnected := sine_forward ht hx

example : ¬ Convex ℝ disconnected := disconnected_not_convex

-- The orbit from pi/2 is nonstationary, so this is not only a zero-vector-field example.
example : ¬ ∀ t : ℝ, globalLipschitzFlow Real.lipschitzWith_sin t (Real.pi / 2) = Real.pi / 2 := by
  intro hconstant
  have hz : HasDerivAt (fun t ↦ globalLipschitzFlow Real.lipschitzWith_sin t (Real.pi / 2)) 0 0 :=
    (hasDerivAt_const 0 (Real.pi / 2)).congr_of_eventuallyEq (.of_forall hconstant)
  have heq := (globalLipschitzFlow_isIntegralCurve Real.lipschitzWith_sin (Real.pi / 2) 0).unique hz
  norm_num [(globalLipschitzFlow Real.lipschitzWith_sin).map_zero_apply] at heq

private lemma translation_forward : IsForwardInvariant
    (globalLipschitzFlow (LipschitzWith.const (1 : ℝ))) (Ici 0) := by
  apply (globalLipschitzFlow_nagumo_iff isClosed_Ici (LipschitzWith.const (1 : ℝ))).mpr
  intro x hx
  apply mem_posTangentConeAt_iff_exists_seq_pos.mpr
  refine ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ (1 : ℝ), fun _ ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, ?_⟩
  intro n
  change 0 ≤ x at hx
  change 0 ≤ x + (1 / ((n : ℝ) + 1)) * 1
  positivity

example : IsForwardInvariant (globalLipschitzFlow (LipschitzWith.const (1 : ℝ))) (Ici 0) :=
  translation_forward

-- Tangency gives forward invariance, while an actual backward orbit escapes.
example : globalLipschitzFlow (LipschitzWith.const (1 : ℝ)) (-1) 0 ∉ Ici (0 : ℝ) := by
  norm_num [globalLipschitzFlow_const]

-- Interior tangency alone does not preserve a set that omits its boundary.
example : (∀ x ∈ Ioo (-1 : ℝ) 1, (1 : ℝ) ∈ posTangentConeAt (Ioo (-1 : ℝ) 1) x) ∧
    ¬ IsForwardInvariant (globalLipschitzFlow (LipschitzWith.const (1 : ℝ))) (Ioo (-1 : ℝ) 1) := by
  constructor
  · intro x hx
    rw [posTangentConeAt, tangentConeAt_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
    trivial
  · intro hinv
    have hh := hinv zero_le_one (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
    norm_num [globalLipschitzFlow_const] at hh

end OptimizationDynamicsTest.Nagumo
