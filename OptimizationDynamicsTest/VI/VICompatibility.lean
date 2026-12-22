/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.VariationalStability

/-! The previous import still exposes the same uniqueness theorem and explicit binder order. -/

open OptimizationDynamics

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → StrongDual ℝ E}
    {s : Set E} {x z : E} {μ : ℝ} :
    0 < μ → IsStronglyMonotoneOn μ F s → VI.IsVISolution F s x → VI.IsVISolution F s z → x = z :=
  @VI.IsVISolution.eq_of_isStronglyMonotoneOn E _ _ F s x z μ
