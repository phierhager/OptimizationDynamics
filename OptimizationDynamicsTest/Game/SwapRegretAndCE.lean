/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.SwapRegretAndCE
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Tests for Swap Regret, Blum–Mansour Reduction, and Correlated Equilibria

Concrete smoke tests:
1. Game of Chicken exact CE has welfare `10`, strictly exceeding the mixed NE welfare `28 / 3`.
2. Explicit `2 × 2` stationary distribution at `a = 1/3, b = 2/3`: `p = (2/3, 1/3)`.
3. External regret `1 < 2 =` swap regret separation on the 2-round alternating sequence.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Learning.SwapRegret

open OptimizationDynamics.Game.Learning.SwapRegret

/-- Game of Chicken exact CE beats mixed NE (`10 > 28/3`). -/
theorem chicken_gap :
    (28 / 3 : ℝ) < 10 ∧
    IsEpsCE chickenA chickenB (fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1 / 3) 0 :=
  ⟨chicken_strict_ce_beats_ne.2.2.2, chicken_strict_ce_beats_ne.1⟩

/-- Concrete `2 × 2` stationary distribution check at `a = 1/3, b = 2/3`. -/
theorem stationary2x2_check :
    stationary2x2 (1 / 3) (2 / 3) = ![2 / 3, 1 / 3] := by
  ext i; fin_cases i <;> simp [stationary2x2] <;> norm_num

/-- Strict gap between external regret (`1`) and swap regret (`2`). -/
theorem ext_lt_swp :
    let x : ℕ → Fin 2 → ℝ := fun t ↦ if t % 2 = 0 then ![1, 0] else ![0, 1]
    let u : ℕ → Fin 2 → ℝ := fun t ↦ if t % 2 = 0 then ![0, 1] else ![1, 0]
    extRegret x u 2 0 < swpRegret x u 2 (fun i ↦ 1 - i) :=
  ext_nonpos_swp_pos.2.2

end OptimizationDynamics.Test.Game.Learning.SwapRegret
