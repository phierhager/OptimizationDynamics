/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Peano
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual bounded non-Lipschitz paths and genuine failure of uniqueness -/

noncomputable section

open Filter MeasureTheory Set ODE
open scoped Topology

namespace OptimizationDynamicsTest.CaratheodoryPeano

private def rootField : ℝ → ℝ → ℝ := fun _ x ↦ Real.sqrt (min |x| 1)

private lemma root_hyp : IsCaratheodoryBoundedOn rootField 0 1 (fun _ ↦ 1) := by
  refine ⟨by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ ↦ aestronglyMeasurable_const, .of_forall fun _ ↦ ?_, .of_forall fun _ x ↦ ?_⟩
  · exact Real.continuous_sqrt.comp (continuous_abs.min continuous_const)
  · change ‖Real.sqrt (min |x| 1)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (min_le_right |x| 1)

private def actual (x₀ : ℝ) : ℝ → ℝ :=
  root_hyp.solution (by norm_num : (0 : ℝ) ∈ Icc 0 1) x₀

private lemma actual_eq (x₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    actual x₀ t = x₀ + ∫ s in 0..t, rootField s (actual x₀ s) :=
  root_hyp.solution_eq_add_intervalIntegral (by norm_num) x₀ ht

private lemma active_ge_one {t : ℝ} (ht : t ∈ Icc 0 1) : 1 ≤ actual 1 t := by
  rw [actual_eq 1 ht]
  have hnn : 0 ≤ ∫ s in 0..t, rootField s (actual 1 s) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Real.sqrt_nonneg _
  linarith

private lemma active_field {t : ℝ} (ht : t ∈ Icc 0 1) : rootField t (actual 1 t) = 1 := by
  have ha := active_ge_one ht
  dsimp only [rootField]
  rw [abs_of_nonneg (by linarith), min_eq_right ha, Real.sqrt_one]

private lemma active_formula {t : ℝ} (ht : t ∈ Icc 0 1) : actual 1 t = 1 + t := by
  rw [actual_eq 1 ht]
  have heq : (∫ s in 0..t, rootField s (actual 1 s)) = ∫ _ in 0..t, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact active_field ((Icc_subset_Icc_right ht.2) (uIcc_of_le ht.1 ▸ hs))
  rw [heq]
  simp

-- This identifies the actual chosen solution, with no supplied trajectory or Lipschitz bound.
example : actual 1 1 = 2 := by rw [active_formula (by norm_num)]; norm_num

example (x₀ : ℝ) : AbsolutelyContinuousOnInterval (actual x₀) 0 1 ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt (actual x₀)
      (rootField t (actual x₀ t)) t :=
  ⟨root_hyp.solution_absolutelyContinuousOnInterval (by norm_num) x₀,
    root_hyp.solution_ae_hasDerivAt (by norm_num) x₀⟩

-- Any initial time in the interval is supported, including interior points.
example : root_hyp.solution (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) 5 (1 / 2) = 5 :=
  root_hyp.solution_initial (by norm_num) 5

private def ramp (t : ℝ) : ℝ := (t / 2) ^ 2

private lemma ramp_ac : AbsolutelyContinuousOnInterval ramp 0 1 := by
  have hc : ContDiff ℝ 1 ramp := by unfold ramp; fun_prop
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private lemma ramp_derivative {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt ramp (rootField t (ramp t)) t := by
  have hhalf : 0 ≤ t / 2 := by linarith [ht.1]
  have hsq : (t / 2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hf : rootField t (ramp t) = t / 2 := by
    dsimp only [rootField, ramp]
    rw [abs_of_nonneg (sq_nonneg _), min_eq_left hsq, Real.sqrt_sq hhalf]
  rw [hf]
  exact (((hasDerivAt_id t).div_const (2 : ℝ)).pow 2).congr_deriv (by norm_num; ring)

private lemma ramp_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    HasDerivAt ramp (rootField t (ramp t)) t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using ramp_derivative ht

private lemma zero_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : ℝ)) 0 1 := by
  have hc : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  exact hc.contDiffOn.absolutelyContinuousOnInterval

private lemma zero_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
    HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (rootField t 0) t := by
  exact .of_forall fun t ↦ by simpa [rootField] using hasDerivAt_const t (0 : ℝ)

-- Two different AC curves solve the same field from the same zero initial value.
example : (AbsolutelyContinuousOnInterval ramp 0 1 ∧ ramp 0 = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt ramp (rootField t (ramp t)) t) ∧
    (AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : ℝ)) 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (rootField t 0) t) ∧
    ¬ EqOn ramp (fun _ : ℝ ↦ 0) (Icc 0 1) := by
  refine ⟨⟨ramp_ac, by norm_num [ramp], ramp_ae⟩, ⟨zero_ac, zero_ae⟩, ?_⟩
  intro h
  have hh := h (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  norm_num [ramp] at hh

-- Thus these bounded-field inputs cannot secretly satisfy any of the old L¹-Lipschitz inputs.
example (k : ℝ → ℝ) : ¬ IsCaratheodoryLipschitzOn rootField 0 1 k := by
  intro hf
  have h₁ := hf.eqOn_forwardSol_of_ae_hasDerivAt ramp_ac ramp_ae
    (by norm_num [ramp] : ramp 0 = 0)
  have h₂ := hf.eqOn_forwardSol_of_ae_hasDerivAt zero_ac zero_ae rfl
  have hh := (h₁ (by norm_num : (1 : ℝ) ∈ Icc 0 1)).trans
    (h₂ (by norm_num : (1 : ℝ) ∈ Icc 0 1)).symm
  norm_num [ramp] at hh

-- A negative coefficient gives decay from a derived a.e. differential inequality.
example {e : ℝ → ℝ} (he : AbsolutelyContinuousOnInterval e 0 1) (h₀ : e 0 = 1)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), deriv e t ≤ -e t)
    {t : ℝ} (ht : t ∈ Icc 0 1) : e t ≤ Real.exp (-t) := by
  have hh := le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le
    (α := fun _ ↦ 0) (β := fun _ ↦ -1) he integrableOn_zero
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (by simpa using hd) t ht
  simpa [h₀] using hh

end OptimizationDynamicsTest.CaratheodoryPeano
