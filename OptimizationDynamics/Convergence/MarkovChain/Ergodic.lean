/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FinitePoisson
import Mathlib.Analysis.SpecificLimits.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Expected ergodic averages from a finite Poisson equation

The Poisson identity bounds the bias of expected occupation averages by `2 ‖b‖ / N`, for
every initial distribution. The theorem needs an actual solution of the Poisson equation;
`exists_invariant_and_unique_poisson_solution` constructs one under a positive minorization.
These are convergence statements for expected averages, not pathwise laws of large numbers.
-/

public section

open Finset Filter Function Topology

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] {K : S → S → ℝ}

/-- A Poisson solution gives an explicit bound for the bias of finite expected averages. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := inExpectation) (rate := "2 times Poisson-bias norm / horizon")]
theorem markovChain_expected_average_error_le (hK : ∀ s, K s ∈ simplex S)
    {π p f b : S → ℝ} (hp : p ∈ simplex S)
    (hb : b - markovOperator K b = f - fun _ ↦ expectation π f) {N : ℕ} (hN : 0 < N) :
    |(∑ n ∈ range N, expectation ((fun μ ↦ mix μ K)^[n] p) f) / N - expectation π f| ≤
      2 * ‖b‖ / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : (∑ n ∈ range N, expectation ((fun μ ↦ mix μ K)^[n] p) f) / N -
      expectation π f =
        (expectation p b - expectation ((fun μ ↦ mix μ K)^[N] p) b) / N := by
    rw [← poisson_expected_sum_identity hK hp hb N]
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  apply div_le_div_of_nonneg_right _ hN'.le
  calc
    |expectation p b - expectation ((fun μ ↦ mix μ K)^[N] p) b| ≤
        |expectation p b| + |expectation ((fun μ ↦ mix μ K)^[N] p) b| := abs_sub _ _
    _ ≤ ‖b‖ + ‖b‖ := add_le_add
      (abs_expectation_le hp fun s ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b s)
      (abs_expectation_le (iterate_mem_simplex hK hp N)
        fun s ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b s)
    _ = 2 * ‖b‖ := by ring

/-- The expected empirical average converges to the invariant expectation whenever the
centered Poisson equation is solvable. -/
@[folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := inExpectation) (rate := "O(1 / horizon)")]
theorem markovChain_expected_average_convergence (hK : ∀ s, K s ∈ simplex S)
    {π p f b : S → ℝ} (hp : p ∈ simplex S)
    (hb : b - markovOperator K b = f - fun _ ↦ expectation π f) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ range (N + 1), expectation ((fun μ ↦ mix μ K)^[n] p) f) / (N + 1))
      atTop (𝓝 (expectation π f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ ↦ dist_nonneg)
  · intro N
    simpa only [Real.dist_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      markovChain_expected_average_error_le hK hp hb (Nat.zero_lt_succ N)
  · simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖b‖)

end OptimizationDynamics.FiniteProbability
