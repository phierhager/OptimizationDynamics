/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
import OptimizationDynamics.Meta.Provenance

/-! # Tests for unconditional `d`-D Poincaré–Wirtinger and Friedrichs–Poincaré on boxes -/

open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox

example : ∫ x in (0 : ℝ)..2, (x - 0) ^ 2 = (2 - 0) ^ 3 / 3 :=
  (friedrichs_linear_ratio (a := 0) (b := 2) (by norm_num)).1

example :
    (∫ t in (0 : ℝ)..1, t ^ 2) =
      (∫ t in (0 : ℝ)..1, (t - (1 - 0)⁻¹ * ∫ s in (0 : ℝ)..1, s) ^ 2) +
        (1 - 0) * ((1 - 0)⁻¹ * (∫ s in (0 : ℝ)..1, s) - 0) ^ 2 := by
  simpa using efron_stein_variance_split (a := 0) (b := 1) (by norm_num)
    (continuous_id.intervalIntegrable 0 1)
    ((continuous_id.pow 2).intervalIntegrable 0 1) 0

example :
    ∫ x in (0 : ℝ)..1, (x - (1 - 0)⁻¹ * ∫ s in (0 : ℝ)..1, s) ^ 2 ≤
      ((1 - 0) ^ 2 / 2) * ∫ _s in (0 : ℝ)..1, (1 : ℝ) ^ 2 :=
  poincare_wirtinger_1d_l2 (a := 0) (b := 1) (by norm_num)
    (fun x _ ↦ hasDerivAt_id x)
    intervalIntegrable_const intervalIntegrable_const
    (continuous_id.intervalIntegrable 0 1)
    ((continuous_id.pow 2).intervalIntegrable 0 1)
