/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.OnlineLearning.GeometricPerturbation
public import OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation

/-! Executed regrets, finite-law weights, terminal choices and symbolic horizons. -/

public section

namespace OptimizationDynamicsTest.GeometricPerturbation

open OptimizationDynamics.ScalarPerturbation
open Geometric

/-- A public three-round response attaining the geometric upper base case. -/
def bestThree : Plan 3 :=
  .step true
    (.step true (.step true .done .done) (.step false .done .done))
    (.step false (.step false .done .done) (.step false .done .done))

theorem bestThree_exact : Geometric.expectedRegret bestThree = 11 / 8 := by
  rw [expectedRegret_eq_meanScore]
  norm_num [bestThree, meanScore, average, Plan.score, Periodic.observeCell, change]

example (p : Plan 3) : Geometric.expectedRegret p ≤ 11 / 8 := by
  have h := expected_regret_le_closed 0 p
  norm_num [coefficient] at h
  exact h

example : average 2 (fun r ↦ (r : ℚ)) = 3 / 4 := by norm_num [average]

example (p : Plan 32) : Geometric.expectedRegret p ≤ 31063 / 2048 := by
  have h := expected_regret_le_closed 29 p
  norm_num [coefficient] at h
  exact h

example (z η : ℝ) (hη : 0 < η) :
    91 / 6 ≤ Periodic.fourRegret (Tracking.leftAt z η) z η 32 := by
  have h := Periodic.regret_lower_bound z η hη 32
  norm_num [Periodic.parityGap] at h
  exact h

example (n : ℕ) (k s : ℤ) (q : Periodic.State) :
    (Plan.periodic n s q).run k s = Periodic.execute (Periodic.observeCell k) n s q :=
  Plan.run_periodic n k s q

/-- A large horizon specializes the theorem while leaving its power symbolic. -/
theorem billion_round_bound (p : Plan 1000000000) :
    Geometric.expectedRegret p ≤ (1000000000 : ℝ) / 2 - 5 / 6 +
      (7 / 12 : ℝ) / (2 : ℝ) ^ 333333332 := by
  have h := expected_regret_le_closed 999999997 p
  simpa only [show 999999997 + 3 = 1000000000 by decide,
    show 1000000000 % 2 = 0 by decide, ite_true,
    show 999999997 % 3 = 1 by decide, show 999999997 / 3 = 333333332 by decide,
    coefficient, show (1 : ℕ) ≠ 0 by decide, ite_false,
    Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using h

end OptimizationDynamicsTest.GeometricPerturbation
