/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.FullerChattering

/-!
Smoke tests for Fuller's (1963) chattering problem and finite-time Zeno accumulation:
1. **Exact quartic & radical formula:** `q_F⁴ - 3 q_F³ - 4 q_F² - 3 q_F + 1 = 0` and
   `C_F² = (√33 - 1) / 24`.
2. **Exact self-similar switching arc & strict adjoint sign** `p_v(t) > 0` on `(0, 1 + q_F)`.
3. **Finite-time Zeno accumulation** starting from `v₀ = 1` (`t_0 = 0`, `t_k < t_{k+1}`,
   `t_k → (1 + q_F) / (1 - q_F)`).
4. **Strict optimality separation:** `fullerTotalCost < timeOptCost √(1/2 - C_F)`.
-/

open OptimizationDynamics.OptimalControl

/-- **Exact algebraic constants** of Fuller's problem. -/
example :
    fullerQ ^ 4 - 3 * fullerQ ^ 3 - 4 * fullerQ ^ 2 - 3 * fullerQ + 1 = 0 ∧
    fullerC ^ 2 = (Real.sqrt 33 - 1) / 24 :=
  ⟨fullerQ_quartic, fullerC_sq_eq⟩

/-- **Exact self-similar reflection & adjoint sign** on the first switching arc. -/
example :
    fullerX fullerT = fullerC * fullerQ ^ 2 ∧
    fullerV fullerT = -fullerQ ∧
    fullerPv fullerT = 0 ∧
    fullerPx fullerT = -fullerQ ^ 3 * fullerPx 0 :=
  ⟨fuller_arc_and_adjoint.2.2.2.2.1,
   fuller_arc_and_adjoint.2.2.2.2.2.1,
   fuller_arc_and_adjoint.2.2.2.2.2.2.1,
   fuller_arc_and_adjoint.2.2.2.2.2.2.2⟩

/-- **Infinitely many switches accumulating in finite time** `T_∞ = (1 + q_F) / (1 - q_F)`. -/
example :
    (∀ k : ℕ, fullerSwitchTime 1 k < fullerSwitchTime 1 (k + 1)) ∧
    Filter.Tendsto (fullerSwitchTime 1) Filter.atTop (nhds (fullerAccumTime 1)) :=
  ⟨(fuller_zeno_convergence one_pos).2.1, (fuller_zeno_convergence one_pos).2.2.1⟩

/-- **Fuller chattering strictly beats the single-switch time-optimal control.** -/
example : fullerTotalCost < timeOptCost (Real.sqrt (1 / 2 - fullerC)) :=
  fuller_beats_time_optimal
