/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.SwitchingAndNonstationary
import OptimizationDynamics.OptimalControl.Stochastic.DROAndSMPC
import OptimizationDynamics.OptimalControl.Stochastic.PartialObservationControl

/-!
# Concrete witnesses for `16.26`–`16.28` and `12.19`–`12.20`

Exercises non-vacuous witnesses on `ℝ`, `Bool`, and `Unit` for:
1. KL-ball DRO weak duality (`16.26`).
2. Cantelli distribution-free linear chance tightening on `ℝ` (`16.27`).
3. Observation-conditioned DPP verification on `Unit` (`16.28`).
4. OGD with linear switching costs on `ℝ` (`12.19`).
5. Fixed-Share tracking regret on `Fin 2` (`12.20`).
-/

open Finset MeasureTheory
open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.OnlineLearning
open OptimizationDynamics.OptimalControl.Stochastic

namespace OptimizationDynamicsTest.DROSMPCPOAndOLChecked

example :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let Z : Bool → ℝ := fun b ↦ if b then 1 else 0
    ∑ b : Bool, p b * Z b ≤ entropicRisk (1 : ℝ)⁻¹ p Z + 1 * 0 :=
  (dro_kl_ball_strong_duality_and_bound
    (p := fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by simp)
    (fun b ↦ if b then 1 else 0) (δ := 0) (lam := 1) one_pos).1
    (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp) (by simp [klDiv_self])

example :
    let μ : Measure Unit := Measure.dirac ()
    μ.real {ω : Unit | (1 : ℝ) < @inner ℝ ℝ _ 1 (0 + (fun _ : Unit ↦ (0 : ℝ)) ω)} ≤ 1 / 2 :=
  smpc_cantelli_linear_chance_tightening (H := ℝ) (μ := Measure.dirac ())
    1 0 (fun _ : Unit ↦ (0 : ℝ)) (h := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
    (memLp_const _) (by simp) (by norm_num)

example :
    let μ : Measure Unit := Measure.dirac ()
    (∫ _ : Unit, (0 : ℝ) ∂μ) ≤
      (∑ _k ∈ range 2, ∫ _ : Unit, (0 : ℝ) ∂μ) + ∫ _ : Unit, (0 : ℝ) ∂μ :=
  partial_obs_information_state_dpp_verification (μ := Measure.dirac ())
    (fun _ ↦ inferInstance) (fun _ ↦ le_rfl) (N := 2)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ integrable_const _)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp)

example :
    ∀ t : ℕ, ‖(fun _ : ℕ ↦ (0 : ℝ)) (t + 1) - (fun _ : ℕ ↦ (0 : ℝ)) t‖ ≤ 1 * 0 :=
  (ogd_switching_cost_regret_le (H := ℝ) (K := {(0 : ℝ)}) (convex_singleton 0)
    (f := fun _ _ ↦ 0) (x := fun _ ↦ 0) (g := fun _ ↦ 0) (u := 0)
    (η := 1) (D := 0) (G := 0) (β := 1)
    one_pos le_rfl zero_le_one
    (fun _ ↦ rfl) rfl
    (fun a ha b hb ↦ by simp [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ ↦ by simp) 3).1

example :
    ∃ b : ℝ, ∑ _t ∈ range 2, (0 : ℝ) ≤ b := by
  have h := switching_experts_fixed_share_regret_le (n := 2) (fun _ _ ↦ 0)
    (η := 1) (α := 1 / 2) one_pos (by norm_num) (by norm_num)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) 2 (by omega) (fun _ ↦ 0)
  exact ⟨_, by simpa using h⟩

end OptimizationDynamicsTest.DROSMPCPOAndOLChecked
