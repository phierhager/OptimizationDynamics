/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.FTRLZeroSumHamiltonian

/-!
# Tests for Continuous-Time FTRL Hamiltonian Conservation and Last-Iterate Separation

Concrete smoke tests:
1. Exact circular orbit `x(t) = cos t, y(t) = sin t` for `A = [[1]]` preserves radius `1`.
2. Universal `O(1/T)` ergodic gap bound with `D₁ = D₂ = log 2` gives `2 log 2 / T`.
3. Non-convergence from constant positive Hamiltonian `H(t) = 1`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Learning.FTRLHamiltonian

open Filter Topology OptimizationDynamics.Game.Learning.FTRLHamiltonian

/-- Exact harmonic orbit `(cos t, sin t)` for `1 × 1` bilinear game `A = [[1]]` conserves `r² = 1`.
-/
theorem harmonic_circle_conserved (t : ℝ) :
    l2Sq (fun _ : Fin 1 ↦ Real.cos t - 0) + l2Sq (fun _ : Fin 1 ↦ Real.sin t - 0) = 1 := by
  simp only [l2Sq, Fin.sum_univ_one, sub_zero]
  exact Real.cos_sq_add_sin_sq t

/-- Exact `2 log 2 / T` ergodic duality-gap bound for 2-action MWU. -/
theorem mwu_ergodic_gap_2 {T F₁_0 F₁_T F₂_0 F₂_T gap : ℝ}
    (hT : 0 < T) (hF1_nn : 0 ≤ F₁_T) (hF2_nn : 0 ≤ F₂_T)
    (hD₁ : F₁_0 ≤ Real.log 2) (hD₂ : F₂_0 ≤ Real.log 2)
    (htel : gap = (F₁_0 - F₁_T) + (F₂_0 - F₂_T)) :
    gap / T ≤ 2 * Real.log 2 / T := by
  simpa [two_mul] using ftrl_ergodic_duality_gap_rate hT hF1_nn hF2_nn hD₁ hD₂ htel

/-- Constant positive Hamiltonian `H(t) = 1` never converges to `0`. -/
theorem const_one_no_convergence : ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) :=
  ftrl_no_last_iterate_convergence one_pos (fun _ ↦ rfl)

end OptimizationDynamics.Test.Game.Learning.FTRLHamiltonian
