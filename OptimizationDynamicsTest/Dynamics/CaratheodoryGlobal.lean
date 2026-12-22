/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Actual whole-line evolution across switches and unbounded time coefficients -/

noncomputable section

open Filter MeasureTheory Set ODE
open scoped Topology

namespace OptimizationDynamicsTest.CaratheodoryGlobal

-- No finite-dimensionality, separability, bounded forcing or global integrability is needed.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : LocallyIntegrable g volume) (s t : ℝ) (x₀ : E) :
    (isLocallyCaratheodoryLipschitz_forcing hg).evolution s x₀ t = x₀ + ∫ r in s..t, g r :=
  (isLocallyCaratheodoryLipschitz_forcing hg).evolution_eq_add_intervalIntegral s t x₀

private def switch (t : ℝ) : ℝ := (Iic (1 : ℝ)).indicator (fun _ ↦ 1) t

private lemma switch_local : LocallyIntegrable switch volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Iic

private theorem switch_hyp :
    IsLocallyCaratheodoryLipschitz (fun t (_ : ℝ) ↦ switch t) (fun _ ↦ 0) :=
  isLocallyCaratheodoryLipschitz_forcing switch_local

-- The selected global solution crosses the discontinuity and continues in both directions.
example (x₀ : ℝ) : switch_hyp.evolution 0 x₀ 2 = x₀ + 1 := by
  rw [switch_hyp.evolution_eq_add_intervalIntegral]
  change x₀ + (∫ r in (0 : ℝ)..2, {r : ℝ | r ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) r) = _
  rw [intervalIntegral.integral_indicator (by norm_num : (1 : ℝ) ∈ Icc 0 2)]
  norm_num

example (x₀ : ℝ) : switch_hyp.evolution 1 x₀ 2 = x₀ := by
  rw [switch_hyp.evolution_eq_add_intervalIntegral]
  change x₀ + (∫ r in (1 : ℝ)..2, {r : ℝ | r ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) r) = _
  rw [intervalIntegral.integral_indicator (by norm_num : (1 : ℝ) ∈ Icc 1 2)]
  simp

example (x₀ : ℝ) : switch_hyp.evolution 1 x₀ (-1) = x₀ - 2 := by
  rw [switch_hyp.evolution_eq_add_intervalIntegral, intervalIntegral.integral_symm]
  change x₀ + -(∫ r in (-1 : ℝ)..1, {r : ℝ | r ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) r) = _
  rw [intervalIntegral.integral_indicator (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)]
  norm_num
  ring

-- An interior initial time constructs both sides of a finite interval, including its endpoints.
example (x₀ : ℝ) :
    (switch_hyp.on_Icc (by norm_num : (-1 : ℝ) ≤ 2)).solutionAt
      (s := 1) (by norm_num) x₀ (-1) = x₀ - 2 := by
  rw [← switch_hyp.evolution_eqOn_solutionAt (s := 1) (a := -1) (b := 2)
    (by norm_num) x₀ (by norm_num)]
  rw [switch_hyp.evolution_eq_add_intervalIntegral, intervalIntegral.integral_symm]
  change x₀ + -(∫ r in (-1 : ℝ)..1, {r : ℝ | r ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) r) = _
  rw [intervalIntegral.integral_indicator (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)]
  norm_num
  ring

private def coefficient (t : ℝ) : ℝ →L[ℝ] ℝ := t • ContinuousLinearMap.id ℝ ℝ

private lemma coefficient_local : LocallyIntegrable coefficient volume :=
  (by unfold coefficient; fun_prop : Continuous coefficient).locallyIntegrable

private theorem growth_hyp :
    IsLocallyCaratheodoryLipschitz (fun t x ↦ coefficient t x + 0) (fun t ↦ ‖coefficient t‖) :=
  isLocallyCaratheodoryLipschitz_affine coefficient_local (locallyIntegrable_zero (ε'' := ℝ))

private def growth (s x₀ t : ℝ) : ℝ := Real.exp ((t ^ 2 - s ^ 2) / 2) * x₀

private lemma growth_ac (s x₀ a b : ℝ) : AbsolutelyContinuousOnInterval (growth s x₀) a b := by
  have hF : ContDiff ℝ 1 (growth s x₀) :=
    (Real.contDiff_exp.comp (((contDiff_id.pow 2).sub contDiff_const).div_const 2)).mul
      contDiff_const
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  exact hid.comp_of_contDiffAt (φ := growth s x₀) (fun _ _ ↦ hF.contDiffAt)

private lemma growth_deriv (s x₀ t : ℝ) :
    HasDerivAt (growth s x₀) (coefficient t (growth s x₀ t) + 0) t := by
  have hd := ((((hasDerivAt_id t).pow 2).sub_const (s ^ 2)).div_const 2).exp.mul_const x₀
  apply hd.congr_deriv
  simp [growth, coefficient]
  ring

private theorem growth_formula (s x₀ t : ℝ) :
    growth_hyp.evolution s x₀ t = Real.exp ((t ^ 2 - s ^ 2) / 2) * x₀ := by
  have heq := growth_hyp.eq_evolution (x := growth s x₀) (s := s) (x₀ := x₀)
    (by simp [growth]) (growth_ac s x₀) (fun _ _ ↦ .of_forall (growth_deriv s x₀))
  exact (congrFun heq t).symm

-- Actual evolution for x' = t*x; the time-dependent spatial coefficient is unbounded.
example (s t x₀ : ℝ) :
    growth_hyp.evolution s x₀ t = Real.exp ((t ^ 2 - s ^ 2) / 2) * x₀ :=
  growth_formula s x₀ t

example : growth_hyp.evolution 0 1 2 = Real.exp 2 := by
  rw [growth_formula]
  norm_num

example (s t x₀ : ℝ) :
    growth_hyp.evolutionHomeomorph s t x₀ = Real.exp ((t ^ 2 - s ^ 2) / 2) * x₀ :=
  growth_formula s x₀ t

example (s t x₀ : ℝ) :
    (growth_hyp.evolutionHomeomorph s t).symm x₀ =
      Real.exp ((s ^ 2 - t ^ 2) / 2) * x₀ :=
  growth_formula t x₀ s

-- These original data fall outside the earlier theorem's uniform-in-time Lipschitz hypothesis.
example : ¬ ∃ K : NNReal, ∀ t : ℝ, LipschitzWith K (fun x : ℝ ↦ t * x) := by
  rintro ⟨K, hK⟩
  have h := (hK ((K : ℝ) + 1)).dist_le_mul 1 0
  have hp : 0 ≤ (K : ℝ) + 1 := by positivity
  simp only [mul_one, mul_zero, dist_eq_norm, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hp, norm_one] at h
  linarith

end OptimizationDynamicsTest.CaratheodoryGlobal
