/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.SontagISSSmallGain
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for Sontag ISS-Lyapunov Sufficiency, Small-Gain & Willems Passivity `L²` Gain

Concrete nonlinear examples:
1. Forced cubic-damped system `x' = -x - x³ + u` with `V(x) = x² / 2`: exact ISS-Lyapunov
   bound `V'(t) ≤ -V(t) + u² / 2` and exponential ISS trapping `V(t) ≤ exp(-t) V(0) + uMax² / 2`.
2. Concrete 2-subsystem small-gain interconnection `γ₁(s) = s / 2, γ₂(s) = s` (`θ = 1 / 2`).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Systems.SontagISSSmallGain

open Filter Set Topology OptimizationDynamics.Systems.SontagISSSmallGain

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

/-- **Pure nonlinear (non-exponential!) `𝒦_∞` ISS-Lyapunov test** for `x' = -x³ + u`:
`V(x) = x²` satisfies `V' ≤ -x⁴` whenever `|u| ≤ |x|³ / 2` — NO linear decay rate `-c * V`! -/
theorem pure_cubic_iss_classKInf {x u : ℝ → ℝ} {uMax t : ℝ} (ht : 0 ≤ t) (huMax : 0 ≤ uMax)
    (hx : ∀ s ∈ Icc 0 t, HasDerivAt x (-(x s) ^ 3 + u s) s)
    (hu : ∀ s ∈ Icc 0 t, |u s| ≤ uMax) :
    ∃ ρ : ℝ → ℝ, IsClassK ρ ∧
      (∀ r : ℝ, 0 ≤ r → Tendsto (fun s : ℝ ↦ issKLDecay ρ r s) atTop (𝓝 0)) ∧
      ‖x t‖ ^ 2 ≤ max (issKLDecay ρ (‖x 0‖ ^ 2) t) ((2 * uMax) ^ (2 / 3 : ℝ)) := by
  let α₂ : ℝ → ℝ := fun r ↦ r ^ 2
  let α₃ : ℝ → ℝ := fun r ↦ r ^ 4
  let χ : ℝ → ℝ := fun r ↦ (2 * r) ^ (1 / 3 : ℝ)
  have hα₂ : IsClassKInf α₂ :=
    ⟨⟨(continuous_pow 2).continuousOn,
      fun a ha b hb hab ↦ by dsimp [α₂]; nlinarith [mem_Ici.mp ha, mem_Ici.mp hb], by simp [α₂]⟩,
      tendsto_pow_atTop (by norm_num)⟩
  have hα₃ : IsClassK α₃ :=
    ⟨(continuous_pow 4).continuousOn,
      fun a ha b hb hab ↦ by
        dsimp [α₃]
        have h2 : a ^ 2 < b ^ 2 := by nlinarith [mem_Ici.mp ha, mem_Ici.mp hb]
        nlinarith [sq_nonneg a, sq_nonneg b],
      by simp [α₃]⟩
  let V : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * x s * (-(x s) ^ 3 + u s)
  have hV : ∀ s ∈ Icc 0 t, HasDerivAt V (V' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r ↦ x r * x r) (V' s) s :=
      ((hx s hs).mul (hx s hs)).congr_deriv (by dsimp [V']; ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      change ‖x r‖ ^ 2 = x r * x r; rw [Real.norm_eq_abs, sq_abs, sq])
  have hdec : ∀ s ∈ Icc 0 t, χ uMax < ‖x s‖ → V' s ≤ -α₃ ‖x s‖ := fun s hs hgt ↦ by
    have hcube : 2 * uMax ≤ |x s| ^ 3 := by
      have h1 : (2 * uMax) ^ (1 / 3 : ℝ) < |x s| := by simpa [χ, Real.norm_eq_abs] using hgt
      have h2 := Real.rpow_le_rpow (by positivity) h1.le (by norm_num : (0 : ℝ) ≤ 3)
      rw [← Real.rpow_mul (by positivity), show (1 : ℝ) / 3 * 3 = 1 by norm_num,
        Real.rpow_one] at h2
      have h3 : (|x s| : ℝ) ^ (3 : ℝ) = |x s| ^ (3 : ℕ) := by
        exact_mod_cast Real.rpow_natCast |x s| 3
      exact h2.trans_eq h3
    have hxu : x s * u s ≤ |x s| ^ 4 / 2 := by
      calc x s * u s ≤ |x s * u s| := le_abs_self _
        _ = |x s| * |u s| := abs_mul _ _
        _ ≤ |x s| * uMax := mul_le_mul_of_nonneg_left (hu s hs) (abs_nonneg _)
        _ ≤ |x s| * (|x s| ^ 3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |x s| ^ 4 / 2 := by ring
    dsimp [V', α₃]
    have h4 : ‖x s‖ ^ 4 = |x s| ^ 4 := by rw [Real.norm_eq_abs]
    have hx4 : x s ^ 4 = |x s| ^ 4 := by
      rw [show x s ^ 4 = (x s ^ 2) ^ 2 by ring, ← sq_abs (x s)]; ring
    nlinarith [hx4]
  obtain ⟨ρ, hρK, _, hρ0, hbd⟩ :=
    iss_of_issLyapunov_classKInf (α₁ := α₂) (α₂ := α₂) (α₃ := α₃) (χ := χ)
      hα₂ hα₃ ht (by positivity) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hV hdec
  refine ⟨ρ, hρK, hρ0, ?_⟩
  have hχ2 : α₂ (χ uMax) = (2 * uMax) ^ (2 / 3 : ℝ) := by
    dsimp [α₂, χ]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  simpa [α₂, hχ2] using hbd

/-- **Non-subadditive nonlinear small-gain test**: `γ₁(s) = s₊² / (1 + s₊²)` and `γ₂(s) = s`
satisfy `∀ r > 0, γ₁(γ₂ r) < r` (NOT linear-contractive uniformly near `r = 1`!). -/
theorem nonlinear_sg_max_test {b₁ b₂ s₁ s₂ : ℝ} (hb₁ : 0 ≤ b₁)
    (h1 : s₁ ≤ max ((max s₂ 0) ^ 2 / (1 + (max s₂ 0) ^ 2)) b₁) (h2 : s₂ ≤ max s₁ b₂) :
    s₁ ≤ max b₁ ((max b₂ 0) ^ 2 / (1 + (max b₂ 0) ^ 2)) := by
  let γ₁ : ℝ → ℝ := fun s ↦ (max s 0) ^ 2 / (1 + (max s 0) ^ 2)
  refine nonlinear_small_gain_max (γ₁ := γ₁) (γ₂ := id) hb₁ ?_ ?_ h1 h2
  · intro a b hab
    dsimp [γ₁]
    have hm : max a 0 ≤ max b 0 := max_le_max_right 0 hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [le_max_right a (0 : ℝ), le_max_right b (0 : ℝ)]
  · intro r hr
    dsimp [γ₁, id]
    rw [max_eq_left hr.le, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg r, sq_nonneg (r - 1)]

end OptimizationDynamics.Test.Systems.SontagISSSmallGain
