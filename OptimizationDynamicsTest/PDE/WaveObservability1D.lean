/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Hyperbolic.WaveObservability1D

/-!
# Regression tests for 1D Dirichlet wave observability and HUM controllability

Exercises `waveEnergy1D_conserved`, `waveRealTraceFin_parseval`,
`waveRealTraceFin_exact_observability`, `waveRealTraceFin_inner_eq`, and
`wave1D_hum_exact_control_two_pi` on concrete two-mode wave data.
-/

open Complex Finset
open OptimizationDynamics.PDE.Hyperbolic

section WaveTests

/-- Exact Parseval identity and observability inequality for a concrete two-mode wave state
`u_x(t, 0) = cos(t) + 2 sin(2 t)` (`c 0 = 1`, `c 1 = -2 i`). -/
example :
    let c : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then -2 * Complex.I else 0
    ∫ t in (0 : ℝ)..(2 * Real.pi), (waveRealTraceFin {0, 1} c t) ^ 2 = 5 * Real.pi ∧
    5 * Real.pi ≤ ∫ t in (0 : ℝ)..(3 * Real.pi), (waveRealTraceFin {0, 1} c t) ^ 2 := by
  intro c
  have hsum : ∑ k ∈ ({0, 1} : Finset ℕ), ‖c k‖ ^ 2 = 5 := by
    norm_num [c]
  refine ⟨?_, ?_⟩
  · rw [waveRealTraceFin_parseval, hsum]; ring
  · have h := waveRealTraceFin_exact_observability {0, 1} c (T := 3 * Real.pi)
      (by linarith [Real.pi_pos])
    rw [hsum] at h
    linarith

/-- Exact HUM steering and minimum-energy control norm on the same two-mode target. -/
example :
    let c : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then -2 * Complex.I else 0
    ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.pi⁻¹ * waveRealTraceFin {0, 1} c t) ^ 2 =
      5 * Real.pi⁻¹ := by
  intro c
  have hhum := (wave1D_hum_exact_control_two_pi {0, 1} c).2.1
  have hsum : ∑ k ∈ ({0, 1} : Finset ℕ), ‖c k‖ ^ 2 = 5 := by
    norm_num [c]
  rw [hhum, hsum]; ring

end WaveTests
