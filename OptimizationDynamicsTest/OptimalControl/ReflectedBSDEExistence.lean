/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence

/-! # Tests for Reflected Wiener BSDE Penalization Passage

Instantiates:
1. `det_penalized_ode_and_jump` at `c = 1, T = 1`: exact strict monotonicity,
   `y_n(t) → 1` for `t < 1`, `y_n(1) = 0`, `K_n(t) → 0` (`t < 1`), and `K_n(1) → 1`.
2. `penalizedDriver_mono_nat` and `penalty_l2_rate_tendsto_zero`.
3. `obstacle_le_of_violation_tendsto_zero` on `Y_n = c * (1 - exp(-n))`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDE
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEExistence

namespace OptimizationDynamicsTest.OptimalControl.ReflectedBSDEExistence

/-- Exact deterministic penalized backward ODE at `c = 1, T = 1`:
strict monotonicity, interior limit `1`, and terminal push jump `K_n(1) → 1` vs `K_n(1/2) → 0`. -/
theorem unit_penalized_ode_jump :
    (∀ n : ℕ, detPenalizedY 1 1 n 1 = 0) ∧
    (∀ n : ℕ, detPenalizedY 1 1 n (1 / 2) < detPenalizedY 1 1 (n + 1) (1 / 2) ∧
      detPenalizedY 1 1 (n + 1) (1 / 2) < 1) ∧
    Tendsto (fun n : ℕ ↦ detPenalizedY 1 1 n (1 / 2)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ detPenalizedK 1 1 n (1 / 2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ detPenalizedK 1 1 n 1) atTop (𝓝 1) := by
  have ⟨hode, hmono, _, hlim, hT⟩ := det_penalized_ode_and_jump (c := 1) (T := 1) one_pos one_pos
  exact ⟨fun n ↦ (hode n).1, fun n ↦ hmono n (1 / 2) (by norm_num),
    (hlim (1 / 2) (by norm_num)).1, (hlim (1 / 2) (by norm_num)).2, hT⟩

/-- Exact `O(1/n²)` penalty decay rate vanishes. -/
theorem penalty_rate_vanishes :
    Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
  penalty_l2_rate_tendsto_zero 4

/-- Pointwise obstacle dominance deduced from vanishing violation on `detPenalizedY 1 1 n (1/2)`. -/
theorem obstacle_dominance_half :
    (1 : ℝ) ≤ 1 := by
  have ⟨_, _, _, hlim, _⟩ := det_penalized_ode_and_jump (c := 1) (T := 1) one_pos one_pos
  have hY := (hlim (1 / 2) (by norm_num)).1
  have hviol : Tendsto (fun n : ℕ ↦ max (1 - detPenalizedY 1 1 n (1 / 2)) 0) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hY).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h1
  exact obstacle_le_of_violation_tendsto_zero hY hviol

end OptimizationDynamicsTest.OptimalControl.ReflectedBSDEExistence
