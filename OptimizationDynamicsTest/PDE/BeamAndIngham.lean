/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Ingham's inequality and Euler–Bernoulli beam observability (`BeamAndIngham`) -/

open Finset OptimizationDynamics.PDE.Hyperbolic.BeamAndIngham

example : ∑ m ∈ range 10, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 :=
  sum_inv_sq_le_two 10

example : ∫ t in (-1 : ℝ)..1, inghamWeight 2 t = 1 := by
  have h := inghamCosSq_fourier_zero (T := 2) (by norm_num)
  norm_num at h
  exact h

example : ∃ N₀ : ℕ, ∀ (N : ℕ) (c : Fin N → ℂ),
    (3 / 8 : ℝ) * (1 / 100 : ℝ) * ∑ k : Fin N, ‖c k‖ ^ 2 ≤
      ∫ t in (-(1 / 100 : ℝ) / 2)..((1 / 100 : ℝ) / 2),
        ‖∑ k : Fin N, c k *
          Complex.exp (Complex.I *
            ((((N₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 : ℝ) * (t : ℂ)))‖ ^ 2 :=
  beam1D_short_time_high_freq_observability (by norm_num)

example : (3 + 2 * (5 : ℝ)) * Real.pi ^ 2 ≤
    |((6 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - ((5 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2| := by
  have h := beam1D_quadratic_gap 5 (i := 6) (j := 5) (by omega) le_rfl (by omega)
  push_cast at h ⊢
  linarith
