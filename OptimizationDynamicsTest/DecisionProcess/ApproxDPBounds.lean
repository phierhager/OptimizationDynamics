/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.ApproxDPBounds

/-!
# Tests for Approximate Dynamic Programming Bounds

Concrete smoke tests:
1. Exact AVI bias tightness at `γ = 1/2, ε = 1`: `V_k = 2 (1 - (1/2)^k) → 2`.
2. Exact Singh–Yee tightness at `γ = 1/2, δ = 1`: `V* - V_sub = 4`.
3. Concrete API recursion check at `γ = 1/2, ε = 1, δ = 1`: asymptotic bound `8`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.DecisionProcess.Finite.ApproxDP

open Filter Topology OptimizationDynamics.DecisionProcess.Finite.ApproxDP

/-- Exact AVI bias limit `ε / (1 - γ) = 2` at `γ = 1/2, ε = 1`. -/
theorem avi_tight_half_one :
    Tendsto (fun k : ℕ ↦ (fun v : ℝ ↦ (1 / 2) * v + 1)^[k] 0) atTop (𝓝 2) := by
  have h := (avi_bias_exact_tightness (γ := 1 / 2) (ε := 1) (by norm_num) (by norm_num)).2
  rwa [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h

/-- Exact Singh–Yee gap `2 δ / (1 - γ) = 4` at `γ = 1/2, δ = 1`. -/
theorem singh_yee_tight_half_one :
    (0 : ℝ) - (-2 * 1) / (1 - 1 / 2) = 4 := by
  have h := (singh_yee_exact_tightness (γ := 1 / 2) (δ := 1) (by norm_num)).2
  linarith

/-- Concrete API finite-step bound at `γ = 1/2, ε = 1, δ = 1`. -/
theorem api_half_one_one (e : ℕ → ℝ) (hstep : ∀ k, e (k + 1) ≤ (1 / 2) * e k + 4) (k : ℕ) :
    e k ≤ (1 / 2 : ℝ) ^ k * e 0 + 8 * (1 - (1 / 2 : ℝ) ^ k) := by
  have h := api_finite_step_bound (γ := 1 / 2) (ε := 1) (δ := 1) (by norm_num) (by norm_num)
    e (fun n ↦ by linarith [hstep n]) k
  linarith [show ((1 - (1 / 2 : ℝ) ^ k) / (1 - 1 / 2) ^ 2) * (1 + 2 * (1 / 2) * 1) =
    8 * (1 - (1 / 2 : ℝ) ^ k) by ring]

end OptimizationDynamics.Test.DecisionProcess.Finite.ApproxDP
