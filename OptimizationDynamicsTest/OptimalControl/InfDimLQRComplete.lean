/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.InfDimLQRComplete

/-!
# Tests for Unconditional Infinite-Horizon LQR Riccati Loop

Concrete smoke test on the **unstable 1D heat equation** `λ_n = 5 - n²` (modes `n = 0, 1, 2`
strictly unstable!), `b_n = 1`, `c_n = 1`:
1. Exact positive Riccati gain `p_n > 0` solves the modewise ARE identically for ALL `n : ℕ`.
2. Closed-loop semigroup decays uniformly as `exp (-t)` across ALL modes `n : ℕ`!
-/

@[expose] public section

namespace OptimizationDynamics.Test.InfDimLQRComplete

open OptimizationDynamics.InfDimLQRComplete

/-- Unstable heat eigenvalues `λ_n = 5 - n²` (`n = 0, 1, 2` strictly positive!). -/
def unstableHeatEig (n : ℕ) : ℝ := 5 - (n : ℝ) ^ 2

/-- Exact modewise ARE zero residual and positivity for all modes `n : ℕ`. -/
theorem unstable_heat_are (n : ℕ) :
    let p := diagRiccatiEntry (unstableHeatEig n) 1 1
    0 < p ∧ 2 * unstableHeatEig n * p - 1 ^ 2 * p ^ 2 + 1 ^ 2 = 0 :=
  ⟨diagRiccatiEntry_pos one_ne_zero one_pos, diagRiccati_solves_are one_ne_zero⟩

/-- Uniform exponential stabilization `exp (μ_n * t) ≤ exp (-t)` across all modes `n : ℕ`
(including the three unstable modes `n = 0, 1, 2`!). -/
theorem unstable_heat_uniform_exp_stable (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let μ := unstableHeatEig n - 1 ^ 2 * diagRiccatiEntry (unstableHeatEig n) 1 1
    μ ≤ -1 ∧ Real.exp (μ * t) ≤ Real.exp (-t) := by
  have h := diagRiccati_closed_loop_exp_stable unstableHeatEig (fun _ ↦ 1) (fun _ ↦ 1)
    (γ := 1) one_pos (fun _ ↦ one_ne_zero) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) n t ht
  simpa using h

end OptimizationDynamics.Test.InfDimLQRComplete
