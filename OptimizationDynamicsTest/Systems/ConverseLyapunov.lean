/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.ConverseLyapunov
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for Converse Lyapunov Theorem & Nonlinear LaSalle Invariance Principle

Concrete nonlinear examples:
1. **Damped nonlinear pendulum** `q' = p, p' = -sin q - c p` (`c > 0`): exact negative
   semidefinite energy dissipation `Ḣ = -c p²`, proving any constant-energy trajectory has
   `p ≡ 0` and `sin q ≡ 0` (LaSalle equilibrium set `{(q, 0) | sin q = 0}`).
2. **Lower Grönwall flow bound** for cubic damping / linear-growth semiflows (`K = 1, α = 1`).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Systems.ConverseLyapunov

open Set OptimizationDynamics.Systems.ConverseLyapunov

/-- Mechanical energy of the nonlinear pendulum `H(q, p) = (1 - cos q) + p² / 2`. -/
noncomputable def pendulumEnergy (q p : ℝ) : ℝ := (1 - Real.cos q) + p ^ 2 / 2

/-- Exact energy dissipation along any damped nonlinear pendulum trajectory (`c > 0`):
`Ḣ(t) = -c * p(t)² ≤ 0`. -/
theorem damped_pendulum_energy_deriv {c : ℝ} (hc : 0 < c) {q p : ℝ → ℝ} {t : ℝ}
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-Real.sin (q t) - c * p t) t) :
    HasDerivAt (fun s ↦ pendulumEnergy (q s) (p s)) (-c * p t ^ 2) t ∧
    -c * p t ^ 2 ≤ 0 := by
  have hd : HasDerivAt (fun s ↦ pendulumEnergy (q s) (p s)) (-c * p t ^ 2) t := by
    unfold pendulumEnergy
    have h1 : HasDerivAt (fun s ↦ 1 - Real.cos (q s)) (Real.sin (q t) * p t) t := by
      have hc' : HasDerivAt (fun s ↦ Real.cos (q s)) (-Real.sin (q t) * p t) t :=
        (Real.hasDerivAt_cos (q t)).comp t hq
      exact ((hasDerivAt_const t (1 : ℝ)).sub hc').congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ p s ^ 2 / 2) (p t * (-Real.sin (q t) - c * p t)) t := by
      have hm := (hp.mul hp).div_const (2 : ℝ)
      have heq : (fun s ↦ p s * p s / 2) = fun s ↦ p s ^ 2 / 2 := funext fun s ↦ by ring
      have := hm.congr_deriv (by ring :
        ((-Real.sin (q t) - c * p t) * p t + p t * (-Real.sin (q t) - c * p t)) / 2 =
          p t * (-Real.sin (q t) - c * p t))
      simpa only [← heq, Pi.mul_apply] using this
    exact (h1.add h2).congr_deriv (by ring)
  exact ⟨hd, by nlinarith [sq_nonneg (p t)]⟩

/-- **LaSalle characterization of the damped pendulum invariant set `{Ḣ = 0}`**:
if a damped pendulum trajectory (`c > 0`) has constant energy on an open interval `I`, then
`p(t) = 0` AND `sin(q(t)) = 0` for every `t ∈ I`! -/
theorem damped_pendulum_lasalle_equilibria {c : ℝ} (hc : 0 < c) {q p : ℝ → ℝ} {t₀ E₀ : ℝ}
    {I : Set ℝ} (hopen : IsOpen I) (ht₀ : t₀ ∈ I)
    (hq : ∀ t ∈ I, HasDerivAt q (p t) t)
    (hp : ∀ t ∈ I, HasDerivAt p (-Real.sin (q t) - c * p t) t)
    (hconst : ∀ t ∈ I, pendulumEnergy (q t) (p t) = E₀) :
    p t₀ = 0 ∧ Real.sin (q t₀) = 0 := by
  have hp_zero : ∀ t ∈ I, p t = 0 := fun t ht ↦ by
    have hd := (damped_pendulum_energy_deriv hc (hq t ht) (hp t ht)).1
    have h0 : HasDerivAt (fun s ↦ pendulumEnergy (q s) (p s)) 0 t := by
      have hcongr : (fun s ↦ pendulumEnergy (q s) (p s)) =ᶠ[nhds t] fun _ ↦ E₀ :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs ↦ hconst s hs
      exact (hasDerivAt_const t E₀).congr_of_eventuallyEq hcongr
    have heq : -c * p t ^ 2 = 0 := hd.unique h0
    have hp2 : p t ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hp2
  have hp_deriv0 : HasDerivAt p 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ht₀) fun s hs ↦ hp_zero s hs)
  have hp0 := hp_zero t₀ ht₀
  have hsin : -Real.sin (q t₀) - c * p t₀ = 0 := (hp t₀ ht₀).unique hp_deriv0
  rw [hp0] at hsin
  exact ⟨hp0, by linarith⟩

/-- **Full `C¹` Khalil Theorem 4.14 test** on `φ(t, x) = e^{-t} x` over `ℝ` (`K = α = L = 1`). -/
theorem exp_flow_khalil_4_14_test :
    let φ : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * x
    let V := yoshizawaLyap φ 1
    ContDiff ℝ 1 V ∧
    (∀ x : ℝ, ((1 - Real.exp (-2)) / 2) * ‖x‖ ^ 2 ≤ V x) ∧
    (∀ x : ℝ, V x ≤ ((1 - Real.exp (-2)) / 2) * ‖x‖ ^ 2) ∧
    (∀ x : ℝ, fderiv ℝ V x (-x) ≤ -(1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
    (∀ x : ℝ, ‖fderiv ℝ V x‖ ≤ 2 * ‖x‖) := by
  have h := converseLyap_khalil_4_14 (H := ℝ)
    (φ := fun t x ↦ Real.exp (-t) * x)
    (Φ := fun t _ ↦ Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ)
    (f := fun x ↦ -x) (K := 1) (K_Φ := 1) (α := 1) (L := 1) (δ := 1)
    zero_le_one zero_le_one one_pos one_pos zero_le_one
    (fun x ↦ by simp)
    (fun t s x ↦ by rw [← mul_assoc, ← Real.exp_add]; ring_nf)
    (fun x s ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      exact (he.mul_const x).congr_deriv (by ring))
    (fun y ↦ by simp)
    (fun t _ x ↦ by simp [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le])
    (by
      have h2 : Real.exp (-2) ≤ 1 / 2 := by
        have := Real.add_one_le_exp (2 : ℝ)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      simpa using h2)
    (fun t _ ↦ by fun_prop)
    (fun t _ ↦ continuous_const)
    (fun _ ↦ ((Real.continuous_exp.comp continuous_neg).smul continuous_const).aestronglyMeasurable)
    (fun t ht _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      calc Real.exp (-t) * ‖ContinuousLinearMap.id ℝ ℝ‖
          ≤ 1 * 1 := mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
    (fun t _ x ↦ (hasFDerivAt_id x).const_mul (Real.exp (-t)))
  simpa using h

end OptimizationDynamics.Test.Systems.ConverseLyapunov
