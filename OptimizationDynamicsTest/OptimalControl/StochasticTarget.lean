/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.StochasticTarget

/-! # Tests for Soner–Touzi Stochastic Target Problems and Super-Replication

Instantiates:
1. Complete-market Black–Scholes call replication on `(S₀ = 1, d = 1/2, u = 2, R = 1)` giving
   exact `v_BS = 1/3`, `ν_BS = 2/3`.
2. Strict constrained face-lifting under no-short-or-cap constraint `ν ∈ [0, 1/2]`: every
   super-replicating capital satisfies `1/3 < y` (exact constrained price `y* = 1/2 > 1/3`!).
3. Naive physical expectation strictly underprices (`1/4 < 1/3`).
4. Violating `ν ≠ ν_BS` at `y = 1/3` causes strict shortfall in at least one state.
5. `sonerTouzi_smooth_verification` on a concrete affine super-hedging trajectory.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.StochasticTarget
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.StochasticTarget

/-- Exact binomial Black–Scholes price `1/3` and delta `2/3` for the call `(x - 1)⁺`
at `(S₀ = 1, d = 1/2, u = 2, R = 1)`. -/
theorem call_bs_price_and_delta :
    binomBSPrice 1 (1 / 2) 2 1 (max (2 - 1) 0) (max (1 / 2 - 1) 0) = 1 / 3 ∧
    binomBSDelta 1 (1 / 2) 2 (max (2 - 1) 0) (max (1 / 2 - 1) 0) = 2 / 3 := by
  unfold binomBSPrice binomBSDelta; norm_num

/-- Strict face-lifting for the call under delta cap `ν ∈ [0, 1/2]`:
unconstrained `ν_BS = 2/3 > 1/2`, so every constrained super-replicating capital exceeds `1/3`. -/
theorem call_face_lift_under_cap {y ν : ℝ}
    (hsup_u : (1 : ℝ) ≤ y * 1 + ν * (1 * (2 - 1)))
    (hsup_d : (0 : ℝ) ≤ y * 1 + ν * (1 * (1 / 2 - 1)))
    (hν : 0 ≤ ν ∧ ν ≤ 1 / 2) :
    (1 / 3 : ℝ) < y := by
  have h := binomial_face_lift_strict (S₀ := 1) (d := 1 / 2) (u := 2) (R := 1)
    (g_u := 1) (g_d := 0) (a := 0) (b := 1 / 2) (y := y) (ν := ν)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsup_u hsup_d hν (Or.inl (by unfold binomBSDelta; norm_num))
  rw [show binomBSPrice 1 (1 / 2) 2 1 1 0 = 1 / 3 by unfold binomBSPrice; norm_num] at h
  exact h

/-- Concrete naive physical expectation strictly underprices the call (`1/4 < 1/3`). -/
theorem call_naive_expectation_underprices :
    (1 / 4 : ℝ) * max (2 - 1) 0 + (3 / 4 : ℝ) * max (1 / 2 - 1) 0 <
      binomBSPrice 1 (1 / 2) 2 1 (max (2 - 1) 0) (max (1 / 2 - 1) 0) :=
  (naive_P_expectation_strictly_underprices).2.2

/-- Concrete shortfall when holding a zero-delta unhedged position (`ν = 0 ≠ 2/3`) at `y = 1/3`. -/
theorem unhedged_call_strict_shortfall :
    binomBSPrice 1 (1 / 2) 2 1 1 0 * 1 + 0 * (1 * (2 - 1)) < 1 ∨
    binomBSPrice 1 (1 / 2) 2 1 1 0 * 1 + 0 * (1 * (1 / 2 - 1)) < 0 :=
  violating_hedge_constraint_shortfall (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold binomBSDelta; norm_num)

/-- Concrete instantiation of `sonerTouzi_smooth_verification` with exact delta hedging. -/
theorem verification_example {dW dt : ℝ} (hdt : 0 ≤ dt) :
    (10 : ℝ) ≤ 10 + 2 * dt + 3 * dW - (2 * dt + 3 * dW) + 1 * dt := by
  have h := sonerTouzi_smooth_verification (Y_t := 10) (Y_T := 10 + 2 * dt + 3 * dW)
    (φ_t := 10) (φ_T := 10 + 1 * dt + 3 * dW) (g_T := 10 + 1 * dt + 3 * dW)
    (μ_Y := 2) (drift_φ := 1) (σ_Y := 3) (σ_φ := 3) (dW := dW) (dt := dt)
    hdt le_rfl le_rfl rfl (by ring) (by ring) (by norm_num)
  linarith

end OptimizationDynamicsTest.OptimalControl.StochasticTarget
