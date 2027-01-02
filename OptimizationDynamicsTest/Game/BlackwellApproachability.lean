/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.BlackwellApproachability
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Tests for Blackwell (1956) Approachability and Regret Matching

Smoke tests verifying:
1. Exact `O(√(2 / T))` external-regret bound for regret matching on a 2-action zero-sum game
   with bounded payoffs `[-1, 1]`.
2. Non-approachability of the non-convex target `{(0, 0), (1, 1)} ⊆ ℝ²` at `T = 100`.
3. Non-approachability certificate for a separating strategy forcing distance `≥ 1`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Learning.Blackwell

open OptimizationDynamics.Game.Learning.Blackwell

/-- Matching-pennies payoff matrix `u(i, j) ∈ {-1, 1}` on `Fin 2`. -/
def matchingPennies (i j : Fin 2) : ℝ := if i = j then 1 else -1

/-- Exact `2 √2 / √T` average external-regret bound on Matching Pennies. -/
theorem matchingPennies_rm_rate (y : ℕ → Fin 2) {T : ℕ} (hT : 1 ≤ T) (j : Fin 2) :
    rmCumRegret matchingPennies y T j / T ≤ 2 * Real.sqrt 2 / Real.sqrt T := by
  simpa using rmCumRegret_rate matchingPennies zero_le_one
    (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [matchingPennies]) y hT j

/-- Concrete `T = 100` check of Blackwell's non-convex counterexample. -/
theorem nonconvex_t100 (x : ℕ → ℝ) (s : Fin 2 → ℝ)
    (hs : s ∈ ({fun _ ↦ 0, fun _ ↦ 1} : Set (Fin 2 → ℝ))) :
    (1 / 2 : ℝ) ≤ eucNormSq (runningAvg (fun _t ↦ fun i : Fin 2 ↦
      if i = 0 then (1 / 2 : ℝ) else 1 - 1 / 2) 100 - s) :=
  (blackwell_nonconvex_counterexample.2 x (by norm_num : 1 ≤ 100) s hs)

/-- Concrete separating-strategy non-approachability certificate in `ℝ²`. -/
theorem sep_cert_unit :
    (1 : ℝ) ≤ eucNorm (runningAvg (fun _ : ℕ ↦ (fun _ : Fin 2 ↦ (2 : ℝ))) 10 -
      projNonpos (runningAvg (fun _ : ℕ ↦ (fun _ : Fin 2 ↦ (2 : ℝ))) 10)) := by
  have h := non_approachable_of_separating_strategy
    (X := Unit) (Y := Unit)
    (m := fun _ _ _ ↦ (2 : ℝ))
    (S := nonposOrthant 2)
    (p := projNonpos)
    (projNonpos_isEucProj 2).1
    (yStar := ())
    (w := fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    (hw := by simp [eucNorm, eucNormSq])
    (c := 0) (gap := 2)
    (hS := fun s hs ↦ by simpa [eucDot] using hs 0)
    (hsep := fun _ ↦ by simp [eucDot])
    (x := fun _ ↦ ()) (T := 10) (by norm_num)
  have hw1 : eucNorm (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 1 := by
    simp [eucNorm, eucNormSq]
  rw [hw1, div_one] at h; linarith

end OptimizationDynamics.Test.Game.Learning.Blackwell
