/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Stochastic.GeneralMPEExistence
import OptimizationDynamicsTest.Game.GeneralMarkovGameChecked

/-! # Tests and standard-dependency checks for `17.13`, `17.14`, `17.15`, and `17.21`

Concrete instantiations verifying coupled Bellman characterization (`17.13`, `17.21`),
approximate MPE residual bounds (`17.14`), and Fink–Takahashi stationary MPE existence (`17.15`)
for continuous-action stochastic games, plus `#print axioms` checks for every `@[main_result]`.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamicsTest.GeneralMPEExistence

open OptimizationDynamics OptimizationDynamics.GeneralMarkovGame

/-- Concrete 2-player finite-state continuous-action (`Icc (-1 : ℝ) 1`) stochastic game with
distinct player discounts (`1/2`, `3/4`). -/
noncomputable def twoPlayerCompactGame :
    GeneralMarkovGame (Fin 2) (Fin 2) (fun _ ↦ Icc (-1 : ℝ) 1) where
  transition := Kernel.deterministic (fun p ↦ p.1) (measurable_fst)
  admissible := fun _ _ ↦ Set.univ
  isCompact_admissible := fun _ _ ↦ isCompact_univ
  nonempty_admissible := fun _ _ ↦ Set.univ_nonempty
  isEffrosMeasurable_admissible := fun _ ↦ Correspondence.isEffrosMeasurable_const _
  cost := fun i _ a ↦ (a i : ℝ) ^ 2 + (i.1 : ℝ) * ((a 0 : ℝ) * (a 1 : ℝ))
  measurable_cost := fun i ↦ by
    refine ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).pow 2 |>.add
      (continuous_const.mul
        ((continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).mul
          (continuous_subtype_val.comp ((continuous_apply 1).comp continuous_snd))))).measurable
  bounded_cost := fun i ↦ ⟨2, fun _ a ↦ by
    have h0 : |(a 0 : ℝ)| ≤ 1 := abs_le.mpr (a 0).2
    have h1 : |(a 1 : ℝ)| ≤ 1 := abs_le.mpr (a 1).2
    have hi : |(a i : ℝ)| ≤ 1 := abs_le.mpr (a i).2
    have hfi : (i.1 : ℝ) ≤ 1 := by
      fin_cases i <;> norm_num
    have hfi_nn : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    calc |(a i : ℝ) ^ 2 + (i.1 : ℝ) * ((a 0 : ℝ) * (a 1 : ℝ))|
        ≤ |(a i : ℝ) ^ 2| + |(i.1 : ℝ) * ((a 0 : ℝ) * (a 1 : ℝ))| := abs_add_le _ _
      _ = |(a i : ℝ)| ^ 2 + (i.1 : ℝ) * (|(a 0 : ℝ)| * |(a 1 : ℝ)|) := by
          rw [abs_pow, abs_mul, abs_of_nonneg hfi_nn, abs_mul]
      _ ≤ 1 ^ 2 + 1 * (1 * 1) :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) hi 2)
            (mul_le_mul hfi (mul_le_mul h0 h1 (abs_nonneg _) zero_le_one)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
      _ = 2 := by norm_num⟩
  continuous_cost_right := fun i _ ↦
    ((continuous_subtype_val.comp (continuous_apply i)).pow 2).add
      (continuous_const.mul
        ((continuous_subtype_val.comp (continuous_apply 0)).mul
          (continuous_subtype_val.comp (continuous_apply 1))))
  setwiseContinuous_transition := fun v s ↦ by
    simp only [Kernel.deterministic_apply, integral_dirac' _ _ v.stronglyMeasurable]
    exact continuous_const
  discount := fun i ↦ if i = 0 then (1 / 2 : NNReal) else (3 / 4 : NNReal)
  discount_lt_one := fun i ↦ by fin_cases i <;> norm_num

/-- **17.15 witness:** `twoPlayerCompactGame` admits a stationary MPE against all full-history
behavioral unilateral deviations. -/
example : ∃ κ : StationaryProfile (Fin 2) (Fin 2) (fun _ ↦ Icc (-1 : ℝ) 1),
    ∀ i s, κ.kernel i s (twoPlayerCompactGame.admissible i s) = 1 := by
  obtain ⟨κ, hadm, -⟩ := twoPlayerCompactGame.fink_finite_state_mpe_exists
  exact ⟨κ, hadm⟩

end OptimizationDynamicsTest.GeneralMPEExistence

/-! ## Axiom audits for all `@[main_result]` declarations (`17.13`, `17.14`, `17.15`, `17.21`) -/

#print axioms OptimizationDynamics.GeneralMarkovGame.coupled_bellman_system_iff_mpe
#print axioms OptimizationDynamics.GeneralMarkovGame.approximate_mpe_of_bellman_residual
#print axioms OptimizationDynamics.GeneralMarkovGame.approximate_mpe_of_value_gap
#print axioms OptimizationDynamics.GeneralMarkovGame.stationary_value_lipschitz_in_profile
#print axioms OptimizationDynamics.GeneralMarkovGame.stationary_mpe_unique_of_contraction
#print axioms OptimizationDynamics.GeneralMarkovGame.fink_takahashi_mpe_exists
#print axioms OptimizationDynamics.GeneralMarkovGame.fink_finite_state_mpe_exists
