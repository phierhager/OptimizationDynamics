/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd
import OptimizationDynamics.Meta.Provenance

/-! # Tests for dimension-free `d`-D Poincaré–Wirtinger (`L²`) and Friedrichs–Poincaré (`L^p`) -/

open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd

example :
    |∫ s in (0 : ℝ)..2, s| ^ (3 : ℝ) ≤
      (2 - 0) ^ ((3 : ℝ) - 1) * ∫ s in (0 : ℝ)..2, |s| ^ (3 : ℝ) :=
  interval_abs_integral_rpow_le (by norm_num) (by norm_num)
    (continuous_id.intervalIntegrable 0 2)
    (((continuous_abs.comp continuous_id).rpow_const
      fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 0 2)

example :
    ∫ x in (0 : ℝ)..1, |x| ^ (3 : ℝ) ≤
      (1 - 0) ^ (3 : ℝ) * ∫ _s in (0 : ℝ)..1, |(1 : ℝ)| ^ (3 : ℝ) :=
  friedrichs_1d_lp (by norm_num) (by norm_num) (fun x _ ↦ hasDerivAt_id x)
    intervalIntegrable_const intervalIntegrable_const
    (((continuous_abs.comp continuous_id).rpow_const
      fun _ ↦ Or.inr (by norm_num)).intervalIntegrable 0 1)
    rfl
