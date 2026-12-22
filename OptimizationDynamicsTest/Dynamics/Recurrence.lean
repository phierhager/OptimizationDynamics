/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.Recurrence
import OptimizationDynamics.Foundations.Analysis.ODE.Flow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Invariant finite measures, an actual recurrent point and escaping exceptional orbits -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamicsTest.Recurrence

private lemma decay_lip : LipschitzWith 1 (fun x : ℝ ↦ (-1 : ℝ) • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp

private def decay : Flow ℝ ℝ := ODE.globalLipschitzFlow decay_lip

private lemma decay_formula (t x : ℝ) : decay t x = Real.exp (-t) * x := by
  simpa only [decay, neg_mul, one_mul, smul_eq_mul] using
    ODE.globalLipschitzFlow_smul_id (-1) decay_lip t x

private abbrev pointMass : Measure ℝ := Measure.dirac 0

private lemma decay_preserves (h : ℝ) : MeasurePreserving (decay h) pointMass pointMass := by
  refine ⟨(decay.continuous_toFun h).measurable, ?_⟩
  simp only [pointMass, Measure.map_dirac, decay_formula, mul_zero]

-- Actual constructed ODE flow and original invariant-measure data instantiate recurrence.
example : ∀ᵐ x ∂pointMass, ∀ s ∈ 𝓝 x, ∃ᶠ t : ℝ in atTop, decay t x ∈ s :=
  decay.poincare_recurrence (by norm_num : (0 : ℝ) < 1) (decay_preserves 1)

-- Finiteness is sufficient without probability normalization.
example : ∀ᵐ x ∂pointMass + pointMass, ∀ s ∈ 𝓝 x,
    ∃ᶠ t : ℝ in atTop, decay t x ∈ s :=
  decay.poincare_recurrence (by norm_num : (0 : ℝ) < 1)
    ((decay_preserves 1).add_measure (decay_preserves 1))

private lemma recurrent_point_zero (p : ℝ)
    (hp : ∀ s ∈ 𝓝 p, ∃ᶠ t : ℝ in atTop, decay t p ∈ s) : p = 0 := by
  by_contra hne
  have hd : 0 < dist p 0 := dist_pos.mpr hne
  have hlim : Tendsto (fun t : ℝ ↦ decay t p) atTop (𝓝 0) := by
    simpa only [decay_formula, zero_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.mul_const p
  have hnear := Metric.tendsto_nhds.mp hlim (dist p 0 / 2) (by positivity)
  have hreturn := hp (Metric.ball p (dist p 0 / 2)) (Metric.ball_mem_nhds p (by positivity))
  obtain ⟨t, ht, ht₀⟩ := (hreturn.and_eventually hnear).exists
  have ht' : dist p (decay t p) < dist p 0 / 2 := by
    simpa only [Metric.mem_ball, dist_comm] using ht
  have htri := dist_triangle p (decay t p) 0
  linarith

-- The point is chosen from proved existence and is identified using the actual dynamics.
example : decay.poincareRecurrentPoint (by norm_num : (0 : ℝ) < 1) (decay_preserves 1) = 0 :=
  recurrent_point_zero _ (decay.poincareRecurrentPoint_spec (by norm_num) (decay_preserves 1))

-- A finite invariant measure gives almost-everywhere recurrence, with exceptional orbits.
example : ¬ (∀ s ∈ 𝓝 (1 : ℝ), ∃ᶠ t : ℝ in atTop, decay t 1 ∈ s) := by
  intro h
  have hh := recurrent_point_zero 1 h
  norm_num at hh

-- The same original data also instantiate the existing nonnegative-time semiflow type.
private def decaySemiflow : Flow NNReal ℝ := ODE.globalLipschitzSemiflow decay_lip

private lemma decaySemiflow_preserves (h : NNReal) :
    MeasurePreserving (decaySemiflow h) pointMass pointMass := decay_preserves h

example : ∀ᵐ x ∂pointMass, ∀ s ∈ 𝓝 x, ∃ᶠ t : NNReal in atTop, decaySemiflow t x ∈ s :=
  decaySemiflow.poincare_recurrence_nnreal (by norm_num : (0 : NNReal) < 1)
    (decaySemiflow_preserves 1)

-- Preservation at time zero is automatic and does not imply real-time recurrence.
example : MeasurePreserving (decay 0) (Measure.dirac (1 : ℝ)) (Measure.dirac 1) ∧
    ¬ (∀ᵐ x ∂Measure.dirac (1 : ℝ), ∀ s ∈ 𝓝 x, ∃ᶠ t : ℝ in atTop, decay t x ∈ s) := by
  refine ⟨?_, ?_⟩
  · simpa only [Flow.map_zero] using MeasurePreserving.id (Measure.dirac (1 : ℝ))
  · intro h
    have hp : ∀ s ∈ 𝓝 (1 : ℝ), ∃ᶠ t : ℝ in atTop, decay t 1 ∈ s := by
      simpa only [ae_dirac_eq, Filter.eventually_pure] using h
    have hh := recurrent_point_zero 1 hp
    norm_num at hh

private def translation : Flow ℝ ℝ := ODE.globalLipschitzFlow (LipschitzWith.const (1 : ℝ))

private lemma translation_formula (t x : ℝ) : translation t x = x + t := by
  simpa only [translation, smul_eq_mul, mul_one] using
    ODE.globalLipschitzFlow_const (1 : ℝ) (LipschitzWith.const (1 : ℝ)) t x

-- An infinite invariant measure alone does not supply recurrence.
example (h : ℝ) : MeasurePreserving (translation h) volume volume := by
  convert measurePreserving_add_right (volume : Measure ℝ) h using 1
  funext x
  exact translation_formula h x

private lemma translation_no_return (x : ℝ) :
    ¬ (∃ᶠ t : ℝ in atTop, translation t x ∈ Metric.ball x (1 / 2)) := by
  intro h
  obtain ⟨t, ht, ht₁⟩ := (h.and_eventually (eventually_ge_atTop (1 : ℝ))).exists
  have hh : |t| < 1 / 2 := by simpa [translation_formula, Metric.mem_ball, Real.dist_eq] using ht
  have hh' := (abs_lt.mp hh).2
  linarith

example : ¬ (∃ᶠ t : ℝ in atTop, translation t 0 ∈ Metric.ball 0 (1 / 2)) :=
  translation_no_return 0

-- Here recurrence fails on the whole space, so it also fails almost everywhere.
example : ¬ (∀ᵐ x ∂(volume : Measure ℝ), ∀ s ∈ 𝓝 x,
    ∃ᶠ t : ℝ in atTop, translation t x ∈ s) := by
  intro h
  obtain ⟨x, hx⟩ := h.exists
  exact translation_no_return x
    (hx (Metric.ball x (1 / 2)) (Metric.ball_mem_nhds x (by norm_num)))

end OptimizationDynamicsTest.Recurrence
