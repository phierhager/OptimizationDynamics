/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.ODE.Flow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual ODE evolution, unbounded forcing and a noninvertible restricted semiflow -/

noncomputable section

open Set ODE

namespace OptimizationDynamicsTest.GlobalODE

private lemma forcing_lipschitz (t : ℝ) : LipschitzWith 0 (fun _ : ℝ ↦ t) :=
  LipschitzWith.const t

private lemma forcing_continuous (x : ℝ) : Continuous (fun t : ℝ ↦ (fun _ : ℝ ↦ t) x) :=
  continuous_id

private def forcingEvolution (s x : ℝ) : ℝ → ℝ :=
  globalLipschitzEvolution forcing_lipschitz forcing_continuous s x

private lemma forcing_formula (s x t : ℝ) :
    forcingEvolution s x t = x + (t ^ 2 - s ^ 2) / 2 := by
  have hγ : IsIntegralCurve (fun u : ℝ ↦ x + (u ^ 2 - s ^ 2) / 2) (fun u _ ↦ u) := by
    intro u
    convert (((hasDerivAt_id' u).pow 2).sub_const (s ^ 2)).div_const 2 |>.const_add x using 1
    norm_num
  have hh := globalLipschitzEvolution_eq forcing_lipschitz forcing_continuous
    (t₀ := s) (x₀ := x) (by ring) hγ
  exact (congrFun hh t).symm

-- Original continuous-in-time/Lipschitz data construct a unique entire curve.
-- The forcing is unbounded as time varies, and no field-value bound is supplied.
example (s x : ℝ) : ∃! α : ℝ → ℝ, α s = x ∧ IsIntegralCurve α (fun t _ ↦ t) :=
  exists_unique_integralCurve_of_lipschitzWith forcing_lipschitz forcing_continuous s x

example (s t x : ℝ) : forcingEvolution s x t = x + (t ^ 2 - s ^ 2) / 2 :=
  forcing_formula s x t

-- Absolute initial time matters: the state-only evolution has no autonomous group law.
example : forcingEvolution 0 0 (1 + 1) ≠
    forcingEvolution 0 (forcingEvolution 0 0 1) 1 := by
  norm_num [forcing_formula]

example : globalLipschitzSkewFlow forcing_lipschitz forcing_continuous 1 (1, 0) =
    ((2 : ℝ), (3 / 2 : ℝ)) := by
  apply Prod.ext
  · norm_num [globalLipschitzSkewFlow]
  · change forcingEvolution 1 0 (1 + 1) = _
    norm_num [forcing_formula]

-- Joint continuity includes both time parameters, not merely a fixed initial-time slice.
example : Continuous (fun p : ℝ × ℝ × ℝ ↦ forcingEvolution p.1 p.2.2 p.2.1) :=
  globalLipschitzEvolution_continuous_all forcing_lipschitz forcing_continuous

-- Time continuity alone also handles this forcing, which is not assumed time Lipschitz.
example (s x : ℝ) : ∃! α : ℝ → ℝ, α s = x ∧
    IsIntegralCurve α (fun t _ ↦ Real.sqrt |t|) := by
  apply exists_unique_integralCurve_of_lipschitzWith
    (fun t ↦ LipschitzWith.const (Real.sqrt |t|))
    (fun _ ↦ Real.continuous_sqrt.comp continuous_abs)

private lemma negative_identity_lipschitz : LipschitzWith 1 (fun x : ℝ ↦ -x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp

private def contractionFlow := globalLipschitzFlow negative_identity_lipschitz

-- This unbounded vector field has the actual exponential flow at every real time.
example (t x : ℝ) : contractionFlow t x = Real.exp (-t) * x := by
  have hh := globalLipschitzFlow_smul_id (-1)
    (show LipschitzWith 1 (fun y : ℝ ↦ (-1 : ℝ) • y) by
      simpa only [neg_one_smul] using negative_identity_lipschitz) t x
  simpa [contractionFlow] using hh

private lemma translation_lipschitz : LipschitzWith 0 (fun _ : ℝ ↦ (1 : ℝ)) :=
  LipschitzWith.const 1

private lemma nonnegative_forward_invariant :
    IsForwardInvariant (globalLipschitzFlow translation_lipschitz) (Ici (0 : ℝ)) := by
  intro t ht x hx
  change 0 ≤ globalLipschitzFlow translation_lipschitz t x
  rw [globalLipschitzFlow_const 1 translation_lipschitz]
  simpa only [smul_eq_mul, mul_one] using add_nonneg hx ht

private def halflineSemiflow : Flow NNReal (Ici (0 : ℝ)) :=
  globalLipschitzSemiflowOn translation_lipschitz nonnegative_forward_invariant

private lemma halflineSemiflow_value (t : NNReal) (x : Ici (0 : ℝ)) :
    (halflineSemiflow t x : ℝ) = (x : ℝ) + (t : ℝ) := by
  change (globalLipschitzSemiflowOn translation_lipschitz nonnegative_forward_invariant t x : ℝ)
    = _
  rw [globalLipschitzSemiflowOn_apply, globalLipschitzFlow_const 1 translation_lipschitz]
  simp

-- A forward-invariant restriction is a true semiflow, with no implicit inverse requirement.
example : ¬ Function.Surjective (halflineSemiflow (1 : NNReal)) := by
  intro hh
  obtain ⟨x, hx⟩ := hh ⟨0, by norm_num⟩
  have hv := congrArg Subtype.val hx
  rw [halflineSemiflow_value] at hv
  norm_num at hv
  have hnonneg : (0 : ℝ) ≤ (x : ℝ) := x.2
  linarith

-- The same construction retains the full semigroup law at arbitrary positive times.
example (s t : NNReal) (x : Ici (0 : ℝ)) :
    halflineSemiflow (s + t) x = halflineSemiflow s (halflineSemiflow t x) :=
  halflineSemiflow.map_add s t x

end OptimizationDynamicsTest.GlobalODE
