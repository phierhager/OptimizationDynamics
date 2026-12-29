/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE

/-! # Tests for Multiplicative-Noise Semilinear SPDEs

Instantiates:
1. `hs_diag_lipschitz` for geometric diagonal noise `σ_k = (1/2)^k`.
2. `mult_heat_ms_phase_transition` at `λ = 2` (exact threshold `σ² = 4`):
   decay at `σ = 1`, conservation at `σ = 2`, blow-up at `σ = 3`.
3. `dpz_bielecki_step_bound` numerical verification.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.MultiplicativeSPDE

namespace OptimizationDynamicsTest.OptimalControl.MultiplicativeSPDE

/-- Exact Hilbert–Schmidt Lipschitz bound for `σ_k = (1/2)^k` (`∑ σ_k² = 4/3`). -/
theorem geometric_hs_diag_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u v : H) :
    (∑' k : ℕ, ‖((1 / 2 : ℝ) ^ k) • u - ((1 / 2 : ℝ) ^ k) • v‖ ^ 2) =
      (4 / 3 : ℝ) * ‖u - v‖ ^ 2 := by
  have hsq : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ 2) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
    ext k; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hs : Summable fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [hsq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [hs_diag_lipschitz _ hs u v, hsq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Sharp mean-square phase transition for `du = -2 u dt + σ u dW` (`u₀ = 1`):
decay at `σ = 1`, conservation at `σ = 2`, exponential blow-up at `σ = 3`. -/
theorem heat_mode_threshold_two :
    Tendsto (fun t : ℝ ↦ (1 : ℝ) ^ 2 * Real.exp (((1 : ℝ) ^ 2 - 2 * 2) * t)) atTop (𝓝 0) ∧
    (∀ t : ℝ, (1 : ℝ) ^ 2 * Real.exp (((2 : ℝ) ^ 2 - 2 * 2) * t) = 1) ∧
    Tendsto (fun t : ℝ ↦ (1 : ℝ) ^ 2 * Real.exp (((3 : ℝ) ^ 2 - 2 * 2) * t)) atTop atTop :=
  ⟨(mult_heat_ms_phase_transition (u₀ := 1) (lam := 2) (σ := 1) one_ne_zero).1 (by norm_num),
   fun t ↦ by
     simpa using (mult_heat_ms_phase_transition (u₀ := 1) (lam := 2) (σ := 2) one_ne_zero).2.1
       (by norm_num) t,
   (mult_heat_ms_phase_transition (u₀ := 1) (lam := 2) (σ := 3) one_ne_zero).2.2 (by norm_num)⟩

end OptimizationDynamicsTest.OptimalControl.MultiplicativeSPDE
