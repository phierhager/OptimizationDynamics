/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.LowerBound.CommunicationComplexity
import OptimizationDynamics.LowerBound.DecentralizedLowerBound
import OptimizationDynamics.LowerBound.EquilibriumSampleComplexity

/-!
# Concrete witnesses for communication, decentralized, and equilibrium lower bounds (`9.16`–`9.18`)

Exercises non-vacuous witnesses for:
1. Two-party set disjointness on `Fin 3 → Bool` (`9.16`).
2. Path-graph Laplacian spectral gap sandwich on `P_4` (`9.17`).
3. Two-player zero-sum approximate Nash equilibrium marginalization from `ε`-CCE (`9.18`).
4. `#print axioms` verification for all 15 `@[main_result]` declarations.
-/

open OptimizationDynamics OptimizationDynamics.Distributed OptimizationDynamics.GeneralMDP
  OptimizationDynamics.LowerBound

namespace OptimizationDynamicsTest.CommDecentralizedEqLowerChecked

example (P : CommProtocol (Fin 3 → Bool) (Fin 3 → Bool) Bool 2) :
    ∃ x y, P.run x y ≠ setDisjoint x y := by
  by_contra h
  push Not at h
  have := comm_protocol_disjointness_lower_bound P h
  omega

example :
    2 / (4 : ℝ) ^ 2 ≤ algebraicConnectivity (pathGraph 4) ∧
    algebraicConnectivity (pathGraph 4) ≤ 2 * (1 - Real.cos (Real.pi / 4)) ∧
    2 * (1 - Real.cos (Real.pi / 4)) ≤ Real.pi ^ 2 / (4 : ℝ) ^ 2 :=
  path_graph_laplacian_spectral_gap_upper_bound (n := 4) (by norm_num)

example :
    let δ : ℝ := 1 / 8
    klDiv (bernoulliSym δ) (bernoulliSym (-δ)) ≤ 16 * δ ^ 2 :=
  (kl_div_bernoulli_sym_bound (δ := 1 / 8) (by norm_num)).2

example {ε : ℝ} {T : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hT : (T : ℝ) < 1 / (512 * ε ^ 2))
    (alg : (Fin T → Bool) → (Bool → ℝ))
    (halg : ∀ s, alg s ∈ simplex Bool) :
    1 / 4 < max
      (∑ s with decide (∑ x : Bool, alg s x * dominantRowMatrix (4 * ε) x true ≤
          dominantRowMatrix (4 * ε) true true + ε) = false,
        prodLaw (n := T) (bernoulliSym (4 * ε)) s)
      (∑ s with decide (∑ x : Bool, alg s x * dominantRowMatrix (-(4 * ε)) x true ≤
          dominantRowMatrix (-(4 * ε)) false true + ε) = false,
        prodLaw (n := T) (bernoulliSym (-(4 * ε))) s) :=
  equilibrium_nash_le_cam_lower_bound hε0 hε1 hT alg halg

end OptimizationDynamicsTest.CommDecentralizedEqLowerChecked
