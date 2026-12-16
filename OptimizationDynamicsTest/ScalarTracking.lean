/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.LowerBound.OnlineLearning.ScalarTracking

/-! Causal path guarantees and sharp constants for this particular tracker. -/

open OptimizationDynamics.ScalarPerturbation

example {z η : ℝ} (hη : 0 < η) (n : ℕ) :
    (n : ℝ) / 2 - 2 ≤ pathRegret z η (Tracking.losses z η n 0 (.initial true)) :=
  Tracking.regret_lower_bound hη n true

example {z η : ℝ} (hη : 0 < η) (n : ℕ) :
    (n : ℝ) / 2 - 3 / 2 ≤
      (pathRegret z η (Tracking.losses z η n 0 (.initial true)) +
       pathRegret z η (Tracking.losses z η n 0 (.initial false))) / 2 :=
  Tracking.paired_regret_lower_bound hη n

example : pathRegret 0 1 (Tracking.losses 0 1 6 0 (.initial false)) = 1 := by
  norm_num [Tracking.losses, Tracking.delta, Tracking.predict, Tracking.update,
    Tracking.leftAt, pathRegret, pathLossFrom, leftTotal, rightTotal]

example :
    (pathRegret 0 1 (Tracking.losses 0 1 6 0 (.initial true)) +
     pathRegret 0 1 (Tracking.losses 0 1 6 0 (.initial false))) / 2 = 3 / 2 := by
  norm_num [Tracking.losses, Tracking.delta, Tracking.predict, Tracking.update,
    Tracking.leftAt, pathRegret, pathLossFrom, leftTotal, rightTotal]
