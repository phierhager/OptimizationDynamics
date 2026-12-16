/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricBellman

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Operational geometric-law regret guarantees

The bounds use the actual capped finite law and every public endpoint plan.
The supporting posterior and Bellman calculus is independently importable.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Geometric

/-- Operational guarantee for the actual finite law and every public adversary. -/
@[original "Candidate: docs/research/geometric_pep.md; external priority unresolved",
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "finite geometric Bellman upper bound")]
theorem expected_regret_le_bellman (n : ℕ) (p : Plan (n + 3)) :
    expectedRegret p ≤ (upperAfter n : ℝ) := by
  rw [expectedRegret_eq_meanScore]
  have h := meanScore_le p
  rw [envelope_frontier, envelope_root_two] at h
  simp only [Nat.cast_zero, zero_add] at h
  have hr : (meanScore p : ℝ) ≤
      (((boundary (n + 2) + boundary n - 2) / 2 : ℚ) : ℝ) := by exact_mod_cast h
  unfold upperAfter
  push_cast at hr ⊢
  linarith

/-- The closed-form bound is attached to executed losses and their own comparator. -/
@[main_result,
  original "Candidate: docs/research/geometric_pep.md; external priority unresolved",
  convergence (problem := general) (algorithm := followThePerturbedLeader) (mode := regret)
    (rate := "T/2-C_(T mod 2)+d_(T mod 3)*2^-floor((T-3)/3)")]
theorem expected_regret_le_closed (n : ℕ) (p : Plan (n + 3)) :
    expectedRegret p ≤ (((n + 3 : ℕ) : ℝ) / 2 -
      (if (n + 3) % 2 = 0 then 5 / 6 else 2 / 3) +
        (coefficient (n % 3) : ℝ) / (2 : ℝ) ^ (n / 3)) := by
  have h := expected_regret_le_bellman n p
  rw [upperAfter_closed] at h
  push_cast at h
  by_cases hp : (n + 3) % 2 = 0 <;> simpa [hp] using h

end OptimizationDynamics.ScalarPerturbation.Geometric
