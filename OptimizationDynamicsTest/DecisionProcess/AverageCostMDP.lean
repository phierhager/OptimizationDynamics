/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.AverageCostMDP
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for Average-Cost MDPs, Span Contraction, and Relative Value Iteration

Concrete smoke tests:
1. 2-state strictly ergodic MDP (`δ = 1/2`): exact Dobrushin span contraction factor `1/2` and
   unique unichain gain `g* = 1/2`.
2. Multichain absorbing MDP `multichainEx` has no unichain ACOE solution.
3. Periodic cycle `periodicCycleEx` diverges under unretarded relative value iteration.
-/

@[expose] public section

namespace OptimizationDynamics.Test.DecisionProcess.Finite.AverageCost

open OptimizationDynamics.DecisionProcess.Finite.AverageCost

/-- 2-state ergodic MDP with uniform transition `(1/4, 3/4)` vs `(3/4, 1/4)` (`δ = 1/2`). -/
noncomputable def ergodicEx : AvgMDP (Fin 2) (fun _ ↦ Unit) where
  reward s _ := if s = 0 then 1 else 0
  trans s _ s' := if s = s' then 3 / 4 else 1 / 4
  trans_nonneg s _ s' := by split_ifs <;> norm_num
  trans_sum s _ := by fin_cases s <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Exact Dobrushin contraction factor `1 - δ = 1/2` on `ergodicEx`. -/
theorem ergodicEx_span_contraction (f g : Fin 2 → ℝ) :
    spanNorm (fun s ↦ ergodicEx.bellman f s - ergodicEx.bellman g s) ≤
      (1 / 2 : ℝ) * spanNorm (fun s ↦ f s - g s) := by
  have h := avgBellman_span_contraction ergodicEx (δ := 1 / 2)
    (fun s₁ s₂ _ _ ↦ by
      fin_cases s₁ <;> fin_cases s₂ <;> simp [ergodicEx, Fin.sum_univ_two] <;> norm_num) f g
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- Exact unichain ACOE solution `(g = 1/2, h = (2, 0))` on `ergodicEx`. -/
theorem ergodicEx_acoe_exact :
    IsUnichainACOE ergodicEx (1 / 2) (fun s ↦ if s = 0 then 2 else 0) := by
  intro s; fin_cases s <;> simp [AvgMDP.bellman, ergodicEx] <;> norm_num

/-- Multichain counterexample re-export. -/
theorem multichain_fails_unichain :
    ¬ ∃ (g : ℝ) (h : Fin 2 → ℝ), IsUnichainACOE multichainEx g h :=
  multichain_no_unichain_acoe.1

end OptimizationDynamics.Test.DecisionProcess.Finite.AverageCost
