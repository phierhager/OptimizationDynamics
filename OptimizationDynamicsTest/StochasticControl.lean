/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl
import OptimizationDynamics.OptimalControl.Stochastic.ControlledSDE
import OptimizationDynamics.OptimalControl.Stochastic.RelaxedAndExistence
import Mathlib.Tactic.NormNum

/-! # Regression tests for stochastic optimal control (`16.01`–`16.08`) -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open scoped NNReal

namespace StochasticControlRegression

private def clampFeedback : MarkovFeedback (Set.Icc (-1 : ℝ) 1) where
  policy x := max (-1 : ℝ) (min 1 (-x))
  measurable := (continuous_const.max (continuous_const.min continuous_neg)).measurable
  mem_constraint x := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampFeedback_lip :
    IsLipschitzMarkovFeedback (fun x u ↦ -x + u) (fun _ _ ↦ (1 : ℝ)) clampFeedback 2 0 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    have hclamp : |clampFeedback.policy x - clampFeedback.policy y| ≤ |x - y| := by
      dsimp only [clampFeedback]
      simp only [max_def, min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    have hsub : (-x + clampFeedback.policy x) - (-y + clampFeedback.policy y) =
        -(x - y) + (clampFeedback.policy x - clampFeedback.policy y) := by ring
    rw [hsub]
    linarith [abs_add_le (-(x - y)) (clampFeedback.policy x - clampFeedback.policy y),
      abs_neg (x - y)]
  · exact LipschitzWith.const' 1
  · intro x
    have hm := clampFeedback.mem_constraint x
    have habs : |clampFeedback.policy x| ≤ 1 := abs_le.mpr hm
    linarith [abs_nonneg x]

-- Concrete closed-loop Lipschitz feedback generates a strong controlled Wiener SDE trajectory.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 1)
      (u : WienerAdmissibleControl 1 (Set.Icc (-1 : ℝ) 1)),
      (∀ t ω, u.process t ω = clampFeedback.policy (X t ω)) ∧
      IsControlledWienerSDESolution 1 (fun x u ↦ -x + u) (fun _ _ ↦ 1) 0 u.process X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 1)) := by
  obtain ⟨X, H, u, hu, _, hsol, hcont⟩ :=
    exists_unique_markov_feedback_wiener_sde 1 clampFeedback clampFeedback_lip 0
  exact ⟨X, H, u, hu, hsol, hcont⟩

-- Constrained LQ stochastic control over `[-1, 1]` admits a unique predictable optimizer.
example (targetState : PredictableL2 wienerMeasure wienerFiltration 1)
    (targetTerm : Lp ℝ 2 wienerMeasure) :
    ∃! uStar : PredictableL2 wienerMeasure wienerFiltration 1,
      uStar ∈ boxControlSet 1 (-1) 1 ∧
      ∀ v ∈ boxControlSet 1 (-1) 1,
        lqStochasticCost 1 (-1) 1 0 1 1 1 1 targetState targetTerm uStar ≤
          lqStochasticCost 1 (-1) 1 0 1 1 1 1 targetState targetTerm v :=
  existsUnique_optimal_box_lq_control 1 (-1) 1 0 1 zero_le_one zero_le_one zero_lt_one
    (by norm_num) targetState targetTerm

-- Measurable optimal Bellman feedback exists on compact box action sets.
example :
    ∃ π : ℝ → ℝ, Measurable π ∧
      ∀ x, π x ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ a ∈ Set.Icc (-1 : ℝ) 1, (a + x) ^ 2 ≥ (π x + x) ^ 2 := by
  obtain ⟨π, hm, hopt⟩ := exists_measurable_bellman_feedback
    (U := fun _ : ℝ ↦ Set.Icc (-1 : ℝ) 1) (fun _ ↦ isCompact_Icc) (fun _ ↦ ⟨0, by norm_num⟩)
    (Correspondence.isEffrosMeasurable_const _)
    (H := fun x a ↦ (a + x) ^ 2)
    (fun a ↦ ((continuous_const.add continuous_id).pow 2).measurable)
    (fun x ↦ (continuous_id.add continuous_const).pow 2)
  exact ⟨π, hm, fun x ↦ ⟨(hopt x).1, fun a ha ↦ (hopt x).2 a ha⟩⟩

-- Relaxed Dirac evaluation reproduces the strict control trajectory identically.
example (f : ℝ → ℝ) (u : WienerAdmissibleControl 1 (Set.Icc (-1 : ℝ) 1))
    (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    relaxedEval f u.toRelaxedControl t ω = f (u.process t ω) :=
  relaxedEval_toRelaxedControl f u t ω

#print axioms stronglyAdapted_isStronglyProgressive_of_rightContinuous
#print axioms exists_unique_controlled_wiener_sde
#print axioms weakValue_le_strongValue
#print axioms exists_unique_markov_feedback_wiener_sde
#print axioms existsUnique_optimal_constrained_lq_control
#print axioms exists_measurable_bellman_feedback
#print axioms exists_strict_control_integral_eq_of_relaxed

end StochasticControlRegression
