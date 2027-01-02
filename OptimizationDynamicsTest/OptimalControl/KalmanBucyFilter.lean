/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.KalmanBucyFilter

/-! # Tests for the Continuous-Time Kalman–Bucy Filter

Instantiates:
1. Unstable scalar signal `a = 1, c = 1, q = 3, r = 1`: exact steady-state `p_∞ = 3`,
   exact closed-loop decay rate `ω = -2 < 0`, and global exponential convergence rate `γ = 1`.
2. `matrix_riccati_completion_of_squares` on `Fin 2 × Fin 2` identity `R = 1`.
3. `unobservable_kalman_exact_solution` & `unobservable_kalman_blowup` at `a = 1, c = 0, q = 2`.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.KalmanBucyFilter

namespace OptimizationDynamicsTest.OptimalControl.KalmanBucyFilter

/-- Exact steady-state covariance `p_∞ = 3` and stabilizing closed-loop rate `ω = -2 < 0`
for the exponentially unstable signal `a = 1, c = 1, q = 3, r = 1`. -/
theorem unstable_signal_stabilized :
    kbSteadyRoot 1 1 3 1 = 3 ∧
    kbClosedLoopRate 1 1 3 1 = -2 ∧
    (1 - (1 : ℝ) ^ 2 * kbSteadyRoot 1 1 3 1 / 1 = -2) := by
  have h1 : kbSteadyRoot 1 1 3 1 = 3 := by
    unfold kbSteadyRoot
    have : Real.sqrt ((1 : ℝ) ^ 2 * 1 ^ 2 + 3 * 1 * 1 ^ 2) = 2 := by
      rw [show (1 : ℝ) ^ 2 * 1 ^ 2 + 3 * 1 * 1 ^ 2 = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [this]; norm_num
  have h2 : kbClosedLoopRate 1 1 3 1 = -2 := by
    unfold kbClosedLoopRate
    rw [show (1 : ℝ) ^ 2 + 3 * (1 : ℝ) ^ 2 / 1 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨h1, h2, by rw [h1]; norm_num⟩

/-- Global exponential convergence at rate `γ = 1` for the unstable signal `a = 1, c = 1, q = 3`. -/
theorem unstable_signal_global_exp {p : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ p s)
    (hode : ∀ s ∈ Set.Icc 0 t, HasDerivAt p (2 * p s + 3 - (p s) ^ 2) s) :
    |p t - 3| ≤ |p 0 - 3| * Real.exp (-t) := by
  have ⟨_, hbd⟩ := kbScalar_global_exp_convergence (a := 1) (c := 1) (q := 3) (r := 1)
    one_ne_zero (by norm_num) one_pos ht hp_nn (by simpa using hode)
  have hp3 : kbSteadyRoot 1 1 3 1 = 3 := unstable_signal_stabilized.1
  have hγ : Real.sqrt ((1 : ℝ) ^ 2 + 3 * (1 : ℝ) ^ 2 / 1) - 1 = 1 := by
    rw [show (1 : ℝ) ^ 2 + 3 * (1 : ℝ) ^ 2 / 1 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  rw [hp3, hγ] at hbd; simpa using hbd

/-- Concrete `2 × 2` matrix completion-of-squares identity at `R = R_inv = 1`. -/
theorem matrix_2x2_completion (A C Q P L : Matrix (Fin 2) (Fin 2) ℝ) (hP : Pᵀ = P) :
    filterCovRHS A C Q 1 L P =
      riccatiRHS A C Q 1 P +
        (L - kalmanGain C 1 P) * 1 * (L - kalmanGain C 1 P)ᵀ :=
  matrix_riccati_completion_of_squares A C Q hP transpose_one
    (Matrix.mul_one 1) (Matrix.mul_one 1) L

/-- Exact unobservable blow-up at `a = 1, c = 0, q = 2, p₀ = 0`: `p(t) = e^{2t} - 1 → +∞`. -/
theorem unobservable_unit_blowup :
    let p : ℝ → ℝ := fun t ↦ Real.exp (2 * t) - 1
    p 0 = 0 ∧ (∀ t : ℝ, HasDerivAt p (2 * p t + 2) t) ∧ Tendsto p atTop atTop := by
  have ⟨h0, hd⟩ := unobservable_kalman_exact_solution (a := 1) (q := 2) (p₀ := 0) one_ne_zero
  have hlim := unobservable_kalman_blowup (a := 1) (q := 2) (p₀ := 0) one_pos (by norm_num)
  exact ⟨by simp, fun t ↦ by simpa using hd t, by simpa using hlim⟩

end OptimizationDynamicsTest.OptimalControl.KalmanBucyFilter
