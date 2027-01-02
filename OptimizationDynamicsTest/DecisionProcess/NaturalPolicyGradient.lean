/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.NaturalPolicyGradient

/-!
# Tests for Softmax Natural Policy Gradient and Entropy-Regularized Linear Convergence

Concrete smoke tests:
1. Closed-form 2-action bandit NPG iterate at `t = 1, η = 1`: `π₁(0) = e / (e + 1)`.
2. Exact support collapse when `π₀(0) = 0` on the 2-action bandit for all `t`.
3. `logSumExp` `1`-Lipschitzness on `Fin 2` at temperature `τ = 1`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.DecisionProcess.Finite.NPG

open OptimizationDynamics.DecisionProcess.Finite.NPG

/-- Exact closed-form bandit NPG probability at `η = 1, t = 1`. -/
theorem bandit_npg_t1 :
    (fun π : Fin 2 → ℝ ↦ npgStep 1 π ![1, 0])^[1] ![1 / 2, 1 / 2] 0 =
      Real.exp 1 / (Real.exp 1 + 1) := by
  simpa using bandit_npg_closed_form 1 1

/-- Support collapse on `Fin 2` when `π₀(0) = 0`. -/
theorem bandit_support_collapse (t : ℕ) :
    (fun π : Fin 2 → ℝ ↦ npgStep 1 π ![1, 0])^[t] ![0, 1] 0 = 0 :=
  npg_support_collapse 1 ![1, 0] rfl t

/-- `logSumExp` at temperature `τ = 1` is `1`-Lipschitz on `Fin 2`. -/
theorem logSumExp_fin2_lip (f g : Fin 2 → ℝ) (ε : ℝ) (hfg : ∀ b, |f b - g b| ≤ ε) :
    |logSumExp 1 f - logSumExp 1 g| ≤ ε :=
  logSumExp_abs_sub_le one_pos hfg

end OptimizationDynamics.Test.DecisionProcess.Finite.NPG
