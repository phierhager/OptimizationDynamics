/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.SharedPerturbation
import OptimizationDynamics.LowerBound.OnlineLearning.FinitePerturbation

/-!
# A total-bit lower bound for one-time scalar FPL

Reusing one of at most `2^b` scalar sites makes `b` a total randomness budget,
rather than a per-round budget. The existing finite-law lower bound transfers
to the weighted mean of complete shared-draw trajectories. This is restricted
to a constant learning rate and a fixed scalar perturbation law.
-/

public section

open scoped BigOperators

namespace OptimizationDynamics.ScalarPerturbation

/-- A bounded oblivious loss sequence defeats the mean shared-draw trajectory.
For uniform weights, drawing one `b`-bit word implements this expectation. -/
theorem shared_bit_pathRegret_lower_bound (b : ℕ) (w z : Fin (2 ^ b) → ℝ)
    (hw : w ∈ simplex (Fin (2 ^ b))) {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ds : List ℝ, ds.length = 4 * k ∧ (∀ d ∈ ds, |d| ≤ 1) ∧
      (k : ℝ) / ((2 ^ b : ℕ) + 2 : ℝ) ≤ ∑ i, w i * pathRegret (z i) η ds := by
  obtain ⟨ds, hlen, hb, hr⟩ := finite_bit_expectedRegret_lower_bound b w z hw hη hk
  exact ⟨ds, hlen, hb, by rwa [← expectedRegret_eq_sum_pathRegret w z hw]⟩

end OptimizationDynamics.ScalarPerturbation
