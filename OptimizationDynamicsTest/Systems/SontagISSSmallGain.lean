/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.SontagISSSmallGain

/-!
# Tests for Sontag ISS-Lyapunov Sufficiency, Small-Gain & Willems Passivity `L²` Gain

Concrete nonlinear examples:
1. Forced cubic-damped system `x' = -x - x³ + u` with `V(x) = x² / 2`: exact ISS-Lyapunov
   bound `V'(t) ≤ -V(t) + u² / 2` and exponential ISS trapping `V(t) ≤ exp(-t) V(0) + uMax² / 2`.
2. Concrete 2-subsystem small-gain interconnection `γ₁(s) = s / 2, γ₂(s) = s` (`θ = 1 / 2`).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Systems.SontagISSSmallGain

open Set OptimizationDynamics.Systems.SontagISSSmallGain

/-- Exact exponential ISS bound for forced cubic damping `x' = -x - x³ + u` (`|u| ≤ uMax`). -/
theorem cubic_damped_iss {x u : ℝ → ℝ} {uMax t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc 0 t, HasDerivAt x (-x s - x s ^ 3 + u s) s)
    (hu : ∀ s ∈ Icc 0 t, |u s| ≤ uMax) :
    x t ^ 2 / 2 ≤ Real.exp (-t) * (x 0 ^ 2 / 2) + (1 - Real.exp (-t)) * (uMax ^ 2 / 2) := by
  let V : ℝ → ℝ := fun s ↦ x s ^ 2 / 2
  let V' : ℝ → ℝ := fun s ↦ x s * (-x s - x s ^ 3 + u s)
  have hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s := fun s hs ↦ by
    have hm := ((hx s hs).mul (hx s hs)).div_const (2 : ℝ)
    have heq : (fun r ↦ x r * x r / 2) = V := funext fun r ↦ by dsimp [V]; ring
    have hd := hm.congr_deriv (by ring :
      ((-x s - x s ^ 3 + u s) * x s + x s * (-x s - x s ^ 3 + u s)) / 2 = V' s)
    simpa only [← heq, Pi.mul_apply] using hd
  have hineq : ∀ s ∈ Icc 0 t, V' s ≤ -(1 : ℝ) * V s + uMax ^ 2 / 2 := fun s hs ↦ by
    dsimp [V, V']
    have h4 : 0 ≤ x s ^ 4 := by positivity
    have husq : u s ^ 2 ≤ uMax ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hu s hs) 2; rwa [sq_abs] at this
    nlinarith [sq_nonneg (x s - u s)]
  have h := iss_exp_of_lyapunov (c := 1) (σ := uMax ^ 2 / 2) one_pos ht hV hineq
  simpa [V] using h

/-- Concrete contractive small-gain bound for `γ₁(s) = s / 2, γ₂(s) = s` (`θ = 1 / 2`). -/
theorem half_id_small_gain {b₁ b₂ s₁ s₂ : ℝ}
    (h1 : s₁ ≤ s₂ / 2 + b₁) (h2 : s₂ ≤ s₁ + b₂) :
    s₁ ≤ 2 * b₁ + b₂ := by
  have h := contractive_small_gain_bound
    (γ₁ := fun s ↦ s / 2) (γ₂ := id) (θ := 1 / 2) (b₁ := b₁) (b₂ := b₂) (s₁ := s₁) (s₂ := s₂)
    (by norm_num) (fun _ _ hab ↦ by linarith) (fun a b ↦ by ring_nf; rfl)
    (by simp only [id]; linarith) h1 (by simpa [id] using h2)
  linarith

end OptimizationDynamics.Test.Systems.SontagISSSmallGain
