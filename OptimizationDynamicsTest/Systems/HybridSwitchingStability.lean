/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Systems.HybridSwitchingStability
import OptimizationDynamics.Meta.Provenance

/-! # Tests for hybrid and switched-system stability (`HybridSwitchingStability`) -/

open Filter Topology OptimizationDynamics.Systems.HybridSwitchingStability

example : Tendsto (fun k : ℕ ↦ ((schurM2 * schurM1) ^ k).mulVec ![1, 0] 0) atTop atTop :=
  schur_pair_rapid_switching_blowup.2

example :
    Tendsto (fun k : ℕ ↦ (2 * 1 / 10 : ℝ) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j)
      atTop (𝓝 ((2 * 1 / 10 : ℝ) / (1 - 1 / 2))) :=
  (bouncing_ball_zeno_exact (v₀ := 1) (g := 10) (e := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2

example : Tendsto (fun t : ℝ ↦ Real.exp ((Real.log (Real.exp 1) / 1 - 1 / 2) * t)) atTop atTop :=
  adt_threshold_sharp (by rw [Real.log_exp]; norm_num)
