/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.TVDLimiters1D

/-!
# Regression tests for Harten TVD, Sweby flux limiters, and Godunov's order barrier

Exercises `harten_tvd`, `minmod_isSwebySecondOrder`, `vanLeer_isSwebySecondOrder`,
`superbee_isSwebySecondOrder`, `mc_isSwebySecondOrder`, `godunov_order_barrier`, and
`laxWendroff_step_oscillation`.
-/

open OptimizationDynamics.PDE.ConservationLaws.TVDLimiters

section TVDLimiters1DTests

/-- On the `Fin 8` unit step at `ν = 1 / 2`, any Sweby-TVD limiter keeps `TV ≤ 2`, while
Lax–Wendroff strictly increases TV to `5 / 2`. -/
example {r₁ r₂ : ℝ} :
    let u : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 1, 1, 1]
    let D := (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) * (1 - 1 / 2) *
      (swebyPsi vanLeerLimiter r₁ - vanLeerLimiter r₂))
    tvPeriodic (hartenStep (fun _ ↦ 0) (fun _ ↦ D) u) ≤ 2 ∧
    tvPeriodic (laxWendroffStep (1 / 2) u) = 5 / 2 := by
  intro u D
  have hb := sweby_coeff_bounds vanLeer_isSwebySecondOrder.1 (ν := 1 / 2)
    (by norm_num) (by norm_num) r₁ r₂
  dsimp only at hb
  refine ⟨?_, laxWendroff_step_oscillation.2.2.2⟩
  calc tvPeriodic (hartenStep (fun _ ↦ 0) (fun _ ↦ D) u)
      ≤ tvPeriodic u :=
        harten_tvd u (fun _ ↦ le_rfl) (fun _ ↦ hb.2.2.1)
          (fun _ ↦ by simpa only [zero_add] using hb.2.2.2)
    _ = 2 := laxWendroff_step_oscillation.1

/-- Godunov barrier at `ν = 1 / 2`: Lax–Wendroff right weight is `-1 / 8 < 0`. -/
example : ¬ (0 ≤ (3 / 8 : ℝ) ∧ 0 ≤ (3 / 4 : ℝ) ∧ 0 ≤ (-(1 / 8 : ℝ))) := by
  simpa only [neg_div] using
    (godunov_order_barrier (cM := 3 / 8) (c0 := 3 / 4) (cP := -1 / 8) (ν := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

end TVDLimiters1DTests
