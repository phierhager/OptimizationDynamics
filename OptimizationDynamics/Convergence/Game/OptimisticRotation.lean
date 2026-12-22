/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import OptimizationDynamics.Dynamics.Popov
import OptimizationDynamics.Dynamics.OptimisticRotation
import OptimizationDynamics.Foundations.Analysis.Complex.Polynomial.SchurCohn

/-!
# OGDA on the bilinear rotation game

The scalar complex state encodes the two real players. Schur–Cohn gives the
exact stable steps, and the prescribed initialization excites every unstable
mode. These statements complement the simultaneous GDA divergence law in
`OptimizationDynamics.Convergence.Game.BilinearRotation`.
-/

public section

open Filter Topology

namespace OptimizationDynamics

private theorem recurrence_sub_mul {r s : ℂ} {e : ℕ → ℂ}
    (hrec : ∀ n, e (n + 2) = (r + s) * e (n + 1) - r * s * e n) (n : ℕ) :
    e (n + 1) - s * e n = r ^ n * (e 1 - s * e 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n, pow_succ]
    linear_combination r * ih

private theorem tendsto_of_stable_recurrence {r s : ℂ} {e : ℕ → ℂ}
    (hr : ‖r‖ < 1) (hs : ‖s‖ < 1)
    (hrec : ∀ n, e (n + 2) = (r + s) * e (n + 1) - r * s * e n) :
    Tendsto e atTop (𝓝 0) := by
  let v := fun n ↦ e (n + 1) - s * e n
  have hv : Tendsto v atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).mul_const (e 1 - s * e 0)
    simpa only [zero_mul, ← recurrence_sub_mul hrec, v] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_zero_of_le_mul_add (q := ‖s‖) (b := fun n ↦ ‖v n‖)
    (norm_nonneg _) hs (fun _ ↦ norm_nonneg _) (by simpa only [norm_zero] using hv.norm) ?_
  intro n
  rw [show e (n + 1) = s * e n + v n by dsimp [v]; ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul])

private theorem mul_eq_of_unstable_recurrence {r s : ℂ} {e : ℕ → ℂ}
    (hr : 1 ≤ ‖r‖)
    (hrec : ∀ n, e (n + 2) = (r + s) * e (n + 1) - r * s * e n)
    (he : Tendsto e atTop (𝓝 0)) : e 1 = s * e 0 := by
  let v := fun n ↦ e (n + 1) - s * e n
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, sub_zero, v] using
      (he.comp (tendsto_add_atTop_nat 1)).sub (he.const_mul s)
  have hbound (n : ℕ) : ‖v 0‖ ≤ ‖v n‖ := by
    change ‖e 1 - s * e 0‖ ≤ ‖e (n + 1) - s * e n‖
    rw [recurrence_sub_mul hrec n, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg (e 1 - s * e 0)) (one_le_pow₀ hr)
  have hvnorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hv.norm
  have hzero := ge_of_tendsto hvnorm (.of_forall hbound)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- **Sharp last-iterate window on a bilinear mode.** For the unit saddle field and
matching initial iterates, a nonzero orbit converges to the origin exactly when
`3 η² < 1`. This differs from [mokhtari2020], Theorem 3, by certifying the exact
scalar stability threshold, including nonconvergence at its boundary. -/
@[main_result, cite mokhtari2020 "Theorem 3, spectral analysis on bilinear problems"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := optimisticGradient) (mode := lastIterate)
    (rate := "Exact stability window 0 < η < 1/√3")]
theorem ogda_rotation_stability_iff {η : ℝ} (hη : 0 < η) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    Tendsto (fun n ↦ ((optimisticGradientStep η
      (fun w : ℂ ↦ -Complex.I * w))^[n] (w₀, w₀)).1) atTop (𝓝 0) ↔ 3 * η ^ 2 < 1 := by
  let e := fun n ↦ ((optimisticGradientStep η (fun w : ℂ ↦ -Complex.I * w))^[n] (w₀, w₀)).1
  let a : ℂ := -(1 + 2 * (η : ℂ) * Complex.I)
  let b : ℂ := (η : ℂ) * Complex.I
  obtain ⟨r, s, hsum, hprod, hroots⟩ := Complex.exists_quadratic_roots a b
  have hrec (n : ℕ) : e (n + 2) = (r + s) * e (n + 1) - r * s * e n := by
    rw [hsum, hprod]
    simpa only [a, b, neg_neg] using optimisticRotation_recurrence η w₀ n
  have he₀ : e 0 = w₀ := rfl
  have he₁ : e 1 = (1 + (η : ℂ) * Complex.I) * w₀ := by
    change w₀ - (2 * η) • (-Complex.I * w₀) + η • (-Complex.I * w₀) = _
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hnroot : optimisticRotationChar η (1 + (η : ℂ) * Complex.I) ≠ 0 := by
    have h : optimisticRotationChar η (1 + (η : ℂ) * Complex.I) = (η : ℂ) ^ 2 := by
      unfold optimisticRotationChar
      linear_combination -((η : ℂ) ^ 2) * Complex.I_sq
    rw [h]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη.ne')
  constructor
  · intro he
    apply (optimisticRotation_roots_stable_iff hη).mp
    intro q hq
    rcases (hroots q).mp hq with hqr | hqs
    · rw [hqr]
      by_contra hn
      have h := mul_eq_of_unstable_recurrence (le_of_not_gt hn) hrec he
      rw [he₀, he₁] at h
      have hs := mul_right_cancel₀ hw₀ h
      exact hnroot (hs.symm ▸ (hroots s).mpr (Or.inr rfl))
    · rw [hqs]
      by_contra hn
      have hrec' n : e (n + 2) = (s + r) * e (n + 1) - s * r * e n := by
        rw [add_comm s r, mul_comm s r, hrec n]
      have h := mul_eq_of_unstable_recurrence (le_of_not_gt hn) hrec' he
      rw [he₀, he₁] at h
      have hr := mul_right_cancel₀ hw₀ h
      exact hnroot (hr.symm ▸ (hroots r).mpr (Or.inl rfl))
  · intro h
    have hstable := (optimisticRotation_roots_stable_iff hη).mpr h
    exact tendsto_of_stable_recurrence
      (hstable r ((hroots r).mpr (Or.inl rfl)))
      (hstable s ((hroots s).mpr (Or.inr rfl))) hrec

@[deprecated (since := "2026-12-13")]
alias optimisticRotation_tendsto_iff := ogda_rotation_stability_iff

end OptimizationDynamics
