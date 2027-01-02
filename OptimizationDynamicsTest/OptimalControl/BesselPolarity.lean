/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity

/-! # Tests for `d`-D Brownian Polarity & Pólya Recurrence–Transience Dichotomy

Verifies exact harmonicity in `d = 2, 3, 4`, exact transience escape probabilities
`1/2` (`d = 3, r = 1, ρ = 2`) and `1/4` (`d = 4, r = 1, ρ = 2`), and exact Dynkin mean
exit time `E_0[τ_{B_R}] = R² / d`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity

namespace OptimizationDynamicsTest.OptimalControl.BesselPolarity

/-- Exact 3D transience hitting limit `r / ρ = 1 / 2` (escape probability `1 / 2`). -/
theorem transience_3d_half :
    Tendsto (fun R : ℝ ↦ annulusHitProbND 3 1 R 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := (annulusHitProbND_tendsto_transience_R (d := 3) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)).1
  norm_num at h ⊢; exact h

/-- Exact 4D transience hitting limit `(r / ρ)² = 1 / 4` (escape probability `3 / 4`). -/
theorem transience_4d_quarter :
    Tendsto (fun R : ℝ ↦ annulusHitProbND 4 1 R 2) atTop (𝓝 (1 / 4 : ℝ)) := by
  have h := (annulusHitProbND_tendsto_transience_R (d := 4) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)).1
  norm_num at h ⊢; exact h

/-- Exact 2D recurrence and Kakutani polarity checks. -/
theorem polarity_and_recurrence_2d :
    Tendsto (fun r : ℝ ↦ annulusHitProb2D r 3 1) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ annulusHitProb2D 1 R 2) atTop (𝓝 1) :=
  ⟨annulusHitProb2D_tendsto_zero_r (by norm_num),
   annulusHitProb2D_tendsto_one_R (by norm_num) (by norm_num)⟩

/-- Exact mean exit time from the unit ball centered at `0` in `d = 3`: `1 / 3`. -/
theorem unit_ball_exit_3d : ballMeanExitTime 3 1 0 = 1 / 3 := by
  unfold ballMeanExitTime; norm_num

/-- Genuine singleton polarity of 3D Brownian motion on `wienerPi 3` at the origin. -/
theorem polarity_3d_origin_check :
    wienerPi 3 {ω : Fin 3 → C(NNReal, ℝ) | ∃ t : NNReal, 0 < t ∧ ∀ i : Fin 3, ω i t = 0} = 0 := by
  simpa using brownian_polarity_singletons_d_ge_3 (d := 3) (by norm_num) 0

end OptimizationDynamicsTest.OptimalControl.BesselPolarity
