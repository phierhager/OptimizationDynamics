/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.SchrodingerControl1D
import OptimizationDynamics.Meta.Provenance

/-! # Tests for 1D Schrödinger arbitrary-time observability (`SchrodingerControl1D`) -/

open Filter Topology OptimizationDynamics.PDE.Hyperbolic.SchrodingerControl1D

example : ∃ N₀ : ℕ, ∀ (N : ℕ) (a : Fin N → ℂ),
    let g : ℝ → ℂ := fun t ↦ (Real.sqrt (2 / Real.pi) : ℂ) *
      ∑ k : Fin N, (((-1 : ℝ) ^ (N₀ + k.1 + 1) * ((N₀ + k.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) * a k *
        Complex.exp (Complex.I * ((((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))
    let E_H1 := ∑ k : Fin N, ((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 * ‖a k‖ ^ 2
    (3 * (1 / 1000 : ℝ) / (4 * Real.pi)) * E_H1 ≤
      ∫ t in (-(1 / 1000 : ℝ) / 2)..((1 / 1000 : ℝ) / 2), ‖g t‖ ^ 2 ∧
    ∫ t in (-(1 / 1000 : ℝ) / 2)..((1 / 1000 : ℝ) / 2), ‖g t‖ ^ 2 ≤
      (5 * (1 / 1000 : ℝ) / Real.pi) * E_H1 :=
  schrodinger_short_time_high_freq_two_sided (by norm_num)

example : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖schrodingerBoundaryFlux (![(1 : ℂ), 2]) t‖ ^ 2 = 68 := by
  have h := schrodinger_parseval_two_pi (![(1 : ℂ), 2])
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.succ_eq_add_one, Nat.reduceAdd] at h
  norm_num at h
  exact h

example : Tendsto (fun N₀ : ℕ ↦ 2 * Real.pi / (2 * (N₀ : ℝ) + 3)) atTop (𝓝 0) :=
  schrodinger_vs_wave_ingham_threshold

example (x : ℝ) (u ux uxx uxt : ℂ) :
    let ut : ℂ := Complex.I * uxx
    let dt_mom : ℝ := x * ((starRingEnd ℂ ut) * ux + (starRingEnd ℂ u) * uxt).im
    let dx_flux : ℝ :=
      (starRingEnd ℂ u * ut).im + x * ((starRingEnd ℂ ux * ut).im + (starRingEnd ℂ u * uxt).im) -
      (‖ux‖ ^ 2 + x * (2 * (starRingEnd ℂ ux * uxx).re)) -
      (‖ux‖ ^ 2 + (starRingEnd ℂ u * uxx).re)
    dt_mom - dx_flux = 2 * ‖ux‖ ^ 2 :=
  machtyngier_pointwise_identity x u ux uxx uxt
