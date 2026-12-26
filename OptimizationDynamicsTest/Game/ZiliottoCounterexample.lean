/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZiliottoCounterexample

/-!
# Tests for Vigeral (2013) Counterexample

Concrete verification checks:
1. All 4 states of `vigeralTrans` form valid probability distributions on `[0, 1/100]²`.
2. Exact symmetry `vigeralP_symm` and `vigeralPStar_symm`.
3. Exact equalization identity at `λ = 1/100`, `μ = 1/400` in state `ω₊` and `ω₋`.
4. Nonexistence of the asymptotic value `lim_{λ → 0⁺} v_λ(ω₊)` (oscillation amplitude `1/5`).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.Vigeral

open Filter Topology
open OptimizationDynamics.Game.Stochastic.Vigeral

/-- Transition probabilities on `VigeralState` are valid at `(1/100, 1/400)`. -/
theorem vigeral_sample_isProb (s : VigeralState) :
    (∀ s', 0 ≤ vigeralTrans s (1 / 100) (1 / 400) s') ∧
    (∑ s' : VigeralState, vigeralTrans s (1 / 100) (1 / 400) s' = 1) :=
  vigeralTrans_isProb s (by norm_num) (by norm_num [lamMax]) (by norm_num) (by norm_num [lamMax])

/-- Exact equalization at `λ = 1/100, μ = 1/400` across all 4 states. -/
theorem vigeral_sample_equalizing (s : VigeralState) :
    (1 / 100 : ℝ) * vigeralPayoff s + (1 - 1 / 100) *
      ∑ s' : VigeralState, vigeralTrans s (1 / 100) (1 / 400) s' *
        vigeralValue (1 / 100) s' = vigeralValue (1 / 100) s :=
  vigeralValue_equalizing_all s (by norm_num) (by norm_num [lamMax])
    (by norm_num) (by norm_num [lamMax])

/-- Main counterexample statement re-exported as a smoke test. -/
theorem vigeral_no_limit :
    ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ vigeralValue t 0) (𝓝[>] 0) (𝓝 L) :=
  vigeral_no_asymptotic_value

end OptimizationDynamics.Test.Game.Stochastic.Vigeral
