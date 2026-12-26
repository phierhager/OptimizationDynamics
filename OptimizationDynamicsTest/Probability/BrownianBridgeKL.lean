/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianBridgeKL

/-! # Tests for Karhunen–Loève Expansions of Brownian Motion and Brownian Bridge

Instantiates:
1. Exact `1/6` Brownian bridge trace and `1/2` Brownian motion trace.
2. Exact Mercer eigenfunction identities for `k = 0, 1` at `s = 1/2`.
3. Uniform `O(1/N)` pointwise truncation bound for the Brownian bridge at `N = 10`.
4. Exact variance gap `Var(B_t) ≤ 1/4 < 1 = Var(W_1)` and white-noise trace divergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.Probability.BrownianBridgeKL

namespace OptimizationDynamicsTest.Probability.BrownianBridgeKL

/-- Exact Karhunen–Loève `L²` traces: `1/6` for Brownian bridge, `1/2` for Brownian motion. -/
theorem exact_kl_traces :
    (∑' k : ℕ, bridgeEigVal k = 1 / 6) ∧
    (∫ t in (0 : ℝ)..1, bridgeCov t t = 1 / 6) ∧
    (∑' k : ℕ, bmEigVal k = 1 / 2) ∧
    (∫ t in (0 : ℝ)..1, bmCov t t = 1 / 2) :=
  ⟨bridgeCov_trace_exact.1, bridgeCov_trace_exact.2, bmCov_trace_exact.1, bmCov_trace_exact.2⟩

/-- Exact Mercer eigenfunction identity at `k = 0, s = 1/2` for both bridge and Brownian motion. -/
theorem mercer_mode0_midpoint :
    (∫ t in (0 : ℝ)..1, bridgeCov (1 / 2) t * bridgeEig 0 t =
      bridgeEigVal 0 * bridgeEig 0 (1 / 2)) ∧
    (∫ t in (0 : ℝ)..1, bmCov (1 / 2) t * bmEig 0 t = bmEigVal 0 * bmEig 0 (1 / 2)) :=
  ⟨bridgeCov_eigenfunction 0 (by norm_num) (by norm_num),
   bmCov_eigenfunction 0 (by norm_num) (by norm_num)⟩

/-- Uniform `O(1/N)` truncation error for the Brownian bridge at `N = 10`. -/
theorem bridge_tail_ten (t : ℝ) :
    ∑' k : ℕ, bridgeEigVal (k + 10) * (bridgeEig (k + 10) t) ^ 2 ≤ 1 / (5 * Real.pi ^ 2) := by
  have h := (bridgeKL_uniform_tail_bound (N := 10) (by norm_num)).2 t
  linarith [show 2 / (Real.pi ^ 2 * (10 : ℝ)) = 1 / (5 * Real.pi ^ 2) by ring]

/-- Sharp variance/trace gap and white-noise divergence. -/
theorem bridge_bm_white_noise_contrast :
    (∀ t : ℝ, bridgeCov t t ≤ 1 / 4) ∧
    (1 / 4 : ℝ) < bmCov 1 1 ∧
    ¬ Summable fun _ : ℕ ↦ (1 : ℝ) :=
  ⟨bridge_vs_bm_variance_gap.1, bridge_vs_bm_variance_gap.2.2.1, white_noise_trace_diverges⟩

end OptimizationDynamicsTest.Probability.BrownianBridgeKL
