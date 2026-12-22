/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.LinearStability
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.NormNum

/-! # Spectral stability with large transients and infinite-dimensional state spaces -/

noncomputable section

open Filter Function OptimizationDynamics
open scoped Topology ENNReal

namespace OptimizationDynamicsTest.LinearStability

private def nilpotent (M : ℝ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight ((M : ℂ), 0)

private lemma nilpotent_apply (M : ℝ) (x : ℂ × ℂ) :
    nilpotent M x = ((M : ℂ) * x.2, 0) := by
  simp [nilpotent, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]

private lemma nilpotent_sq (M : ℝ) : nilpotent M ^ 2 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change nilpotent M (nilpotent M x) = 0
  simp [nilpotent_apply]

private theorem nilpotent_radius (M : ℝ) : spectralRadius ℂ (nilpotent M) = 0 := by
  have hpow := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) (nilpotent M) 2 (by norm_num)).trans
    (spectralRadius_le_nnnorm (nilpotent M ^ 2))
  rw [nilpotent_sq, nnnorm_zero, ENNReal.coe_zero] at hpow
  exact eq_zero_of_pow_eq_zero (le_antisymm hpow bot_le)

-- Spectral radius zero allows arbitrarily large operator norm and transient amplification.
example {M : ℝ} (hM : 0 ≤ M) : M ≤ ‖nilpotent M‖ := by
  have h := (nilpotent M).unit_le_opNorm (x := (0, 1)) (by simp [Prod.norm_def])
  simpa [nilpotent_apply, Prod.norm_def, Complex.norm_real, Real.norm_of_nonneg hM] using h

example (M : ℝ) : nilpotent M (0, 1) = ((M : ℂ), 0) := by simp [nilpotent_apply]

-- These are the actual iterates of the original map, after their first large step.
example (M : ℝ) (x : ℂ × ℂ) (n : ℕ) : ((nilpotent M)^[n + 2]) x = 0 := by
  rw [← FunLike.coe_pow_eq_iterate, pow_add, nilpotent_sq, mul_zero, zero_apply]

example (M : ℝ) (x : ℂ × ℂ) :
    Tendsto (fun n : ℕ ↦ ((nilpotent M)^[n]) x) atTop (𝓝 0) :=
  linear_iteration_tendsto_zero _ (by rw [nilpotent_radius]; exact zero_lt_one) x

-- Every positive rate is allowed, regardless of the size of the original operator norm.
example (M : ℝ) {q : NNReal} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (x : ℂ × ℂ),
      ‖((nilpotent M)^[n]) x‖ ≤ C * (q : ℝ) ^ n * ‖x‖ := by
  apply linear_spectral_bound _ hq
  rw [nilpotent_radius]
  exact ENNReal.coe_pos.mpr hq

-- Strictness is necessary: a unit-modulus scalar has a stationary nonzero power sequence.
example : ¬ Tendsto (fun n : ℕ ↦ (1 : ℂ) ^ n) atTop (𝓝 0) := by
  intro htend
  have h := (spectral_radius_stability (1 : ℂ)).mpr htend
  simp only [spectrum.spectralRadius_one, lt_self_iff_false] at h

private abbrev H := lp (fun _ : ℕ ↦ ℂ) 2
private def halving : H →L[ℂ] H := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ H

private lemma halving_norm : ‖halving‖ ≤ 1 / 2 := by
  unfold halving
  rw [norm_smul]
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hnorm]
  exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le

-- No finite-dimensional instance is available for this complex Hilbert state space.
example (x : H) : Tendsto (fun n : ℕ ↦ (halving^[n]) x) atTop (𝓝 0) := by
  apply linear_iteration_tendsto_zero
  apply spectral_radius_lt_one_of_power (n := 1) (by norm_num)
  simpa only [pow_one] using halving_norm.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)

example : ∃ (C : ℝ) (q : NNReal), 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ (n : ℕ) (x : H), ‖(halving^[n]) x‖ ≤ C * (q : ℝ) ^ n * ‖x‖ := by
  apply (linear_spectral_stability _).mp
  apply spectral_radius_lt_one_of_power (n := 1) (by norm_num)
  simpa only [pow_one] using halving_norm.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)

end OptimizationDynamicsTest.LinearStability
