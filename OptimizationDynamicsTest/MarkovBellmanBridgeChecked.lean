/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.MarkovBellmanBridge

/-!
# Verification tests for Section 26.12 (`MarkovBellmanBridge`)

Concrete witness on a continuous-state (`ℝ`), compact-action (`Icc 0 1`) two-player stochastic
game plus `#print axioms` on all 5 `@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.MarkovBellmanBridgeChecked

open MeasureTheory ProbabilityTheory Set
open OptimizationDynamics OptimizationDynamics.GeneralMarkovGame

noncomputable section

private abbrev UnitAct : Fin 2 → Type := fun _ ↦ Icc (0 : ℝ) 1

private def twoPointMeasure (p : ℝ × (∀ j : Fin 2, UnitAct j)) : Measure ℝ :=
  ENNReal.ofReal (p.2 0).1 • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 - (p.2 0).1) • Measure.dirac (0 : ℝ)

private def twoPointKernel : Kernel (ℝ × (∀ j : Fin 2, UnitAct j)) ℝ where
  toFun := twoPointMeasure
  measurable' := Measure.measurable_of_measurable_coe _ fun E _ ↦ by
    have h0 : Measurable (fun p : ℝ × (∀ j : Fin 2, UnitAct j) ↦ (p.2 0).1) :=
      (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).measurable
    change Measurable fun p : ℝ × (∀ j : Fin 2, UnitAct j) ↦
        ENNReal.ofReal (p.2 0).1 * Measure.dirac (1 : ℝ) E +
          ENNReal.ofReal (1 - (p.2 0).1) * Measure.dirac (0 : ℝ) E
    exact (h0.ennreal_ofReal.mul_const _).add
      ((measurable_const.sub h0).ennreal_ofReal.mul_const _)

private def realTwoPlayerGame : GeneralMarkovGame (Fin 2) ℝ UnitAct where
  transition := twoPointKernel
  isMarkov_transition := ⟨fun p ↦ ⟨by
    change twoPointMeasure p univ = 1
    simp only [twoPointMeasure, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (p.2 0).2.1 (sub_nonneg.mpr (p.2 0).2.2)]
    norm_num⟩⟩
  admissible _ _ := univ
  nonempty_admissible _ _ := ⟨⟨0, by norm_num⟩, mem_univ _⟩
  isCompact_admissible _ _ := isCompact_univ
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const univ
  cost i _ a := if i = 0 then (a 0).1 else (a 1).1
  measurable_cost i := by
    fin_cases i
    · exact (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).measurable
    · exact (continuous_subtype_val.comp ((continuous_apply 1).comp continuous_snd)).measurable
  continuous_cost_right i _ := by
    fin_cases i
    · exact continuous_subtype_val.comp (continuous_apply 0)
    · exact continuous_subtype_val.comp (continuous_apply 1)
  bounded_cost i := ⟨1, fun _ a ↦ by
    fin_cases i
    · dsimp only; simp only [Fin.zero_eta, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith [(a 0).2.1], by linarith [(a 0).2.2]⟩
    · dsimp only; simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith [(a 1).2.1], by linarith [(a 1).2.2]⟩⟩
  discount _ := ⟨1 / 2, by norm_num⟩
  discount_lt_one _ := by change (1 / 2 : ℝ) < 1; norm_num
  setwiseContinuous_transition v s := by
    have heq : (fun a : ∀ j : Fin 2, UnitAct j ↦ ∫ s', v s' ∂twoPointKernel (s, a)) =
        fun a ↦ (a 0).1 * v 1 + (1 - (a 0).1) * v 0 := by
      funext a
      change ∫ s', v s' ∂(ENNReal.ofReal (a 0).1 • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 - (a 0).1) • Measure.dirac (0 : ℝ)) = _
      rw [integral_add_measure
          ((integrable_dirac (by norm_num : ‖v 1‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (by norm_num : ‖v 0‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ 1 v.stronglyMeasurable, integral_dirac' _ 0 v.stronglyMeasurable,
        ENNReal.toReal_ofReal (a 0).2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr (a 0).2.2),
        smul_eq_mul, smul_eq_mul]
    change Continuous fun a : ∀ j : Fin 2, UnitAct j ↦ ∫ s', v s' ∂twoPointKernel (s, a)
    rw [heq]
    have h0 : Continuous fun a : ∀ j : Fin 2, UnitAct j ↦ (a 0).1 :=
      continuous_subtype_val.comp (continuous_apply 0)
    exact (h0.mul continuous_const).add ((continuous_const.sub h0).mul continuous_const)

private def zeroProfile : StationaryProfile (Fin 2) ℝ UnitAct where
  kernel _ := Kernel.deterministic (fun _ ↦ (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) measurable_const
  isMarkov _ := inferInstance

example :
    realTwoPlayerGame.stationaryValue
        (replaceStationaryKernel zeroProfile 0 (zeroProfile.kernel 0)) 0 =
      (realTwoPlayerGame.bestResponseMDP zeroProfile 0).policyValueBM
        (zeroProfile.kernel 0) :=
  (realTwoPlayerGame.stationary_deviation_value_eq_best_response_mdp
    zeroProfile 0 (zeroProfile.kernel 0)).2.1

end

#print axioms OptimizationDynamics.GeneralMarkovGame.stationary_deviation_value_eq_best_response_mdp
#print axioms OptimizationDynamics.GeneralMarkovGame.markov_best_response_iff_bellman_optimal
#print axioms OptimizationDynamics.GeneralMarkovGame.approx_markov_best_response_of_bellman_residual
#print axioms OptimizationDynamics.GeneralMarkovGame.approx_mpe_iff_coupled_bellman_residual_bound
#print axioms OptimizationDynamics.FiniteMarkovGame.finite_markov_game_to_general_compatibility

end OptimizationDynamicsTest.MarkovBellmanBridgeChecked
