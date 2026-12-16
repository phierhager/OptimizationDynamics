/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.Linearization
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-! # Actual nonlinear iterations with a nonnormal derivative and a local basin -/

noncomputable section

open Filter Function OptimizationDynamics
open scoped Topology

namespace OptimizationDynamicsTest.Linearization

private def nonlinear (M : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  ((M : ℂ) * x.2 + x.1 ^ 2, x.2 ^ 2)

private def linear (M : ℝ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  ((M : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0

private lemma linear_apply (M : ℝ) (x : ℂ × ℂ) : linear M x = ((M : ℂ) * x.2, 0) := by
  simp [linear]

private lemma linear_sq (M : ℝ) : linear M ^ 2 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change linear M (linear M x) = 0
  simp [linear_apply]

private lemma nonlinear_deriv (M : ℝ) : HasFDerivAt (nonlinear M) (linear M) 0 := by
  have hf : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℂ × ℂ → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  have hd := ((hs.const_mul (M : ℂ)).fun_add (hf.pow 2)).prodMk (hs.pow 2)
  exact hd.congr_fderiv (by simp [linear])

-- The derivative's norm can be arbitrarily large, though its second power vanishes.
example {M : ℝ} (hM : 0 ≤ M) : M ≤ ‖linear M‖ := by
  have h := (linear M).unit_le_opNorm (x := (0, 1)) (by simp [Prod.norm_def])
  simpa [linear_apply, Prod.norm_def, Complex.norm_real, Real.norm_of_nonneg hM] using h

-- The original polynomial and its derivative construct a local basin for every M.
example (M : ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ x : ℂ × ℂ, ‖x‖ < R →
    Tendsto (fun n : ℕ ↦ ((nonlinear M)^[n]) x) atTop (𝓝 0) := by
  have h := (nonlinear_power_asymptotic_stability (nonlinear_deriv M)
    (by simp [nonlinear]) (N := 2) (by norm_num) (by rw [linear_sq, norm_zero]; norm_num)).1
  simpa only [sub_zero] using h

-- The same original data give Lyapunov neighborhood stability, including intermediate iterates.
example (M : ℝ) : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ x : ℂ × ℂ, ‖x‖ < η → ∀ n : ℕ, ‖((nonlinear M)^[n]) x‖ < ε := by
  have h := (nonlinear_power_asymptotic_stability (nonlinear_deriv M)
    (by simp [nonlinear]) (N := 2) (by norm_num) (by rw [linear_sq, norm_zero]; norm_num)).2
  simpa only [sub_zero] using h

-- The spectral wrapper derives the positive block length from the original derivative.
example (M : ℝ) : ∃ N : ℕ, 0 < N ∧ ∃ R C q : ℝ,
    0 < R ∧ 1 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ x : ℂ × ℂ, ‖x‖ < R →
      ∀ n : ℕ, ‖((nonlinear M)^[n]) x‖ ≤ C * q ^ (n / N) * ‖x‖ := by
  have hρ : spectralRadius ℂ (linear M) < 1 :=
    spectral_radius_lt_one_of_power (n := 2) (by norm_num)
      (by rw [linear_sq, norm_zero]; norm_num)
  simpa only [sub_zero] using
    nonlinear_spectral_stability (nonlinear_deriv M) (by simp [nonlinear]) hρ

-- The actual first step contains the nonnormal transient.
example (M : ℝ) (ε : ℂ) : nonlinear M (0, ε) = ((M : ℂ) * ε, ε ^ 2) := by
  simp [nonlinear]

-- Local attraction cannot be strengthened to convergence from every initial state.
example (M : ℝ) : ¬ Tendsto (fun n : ℕ ↦ ((nonlinear M)^[n]) (1, 0)) atTop (𝓝 0) := by
  intro h
  have hfix : nonlinear M (1, 0) = (1, 0) := by simp [nonlinear]
  have heq : (fun n : ℕ ↦ ((nonlinear M)^[n]) (1, 0)) = fun _ ↦ (1, 0) :=
    funext fun n ↦ iterate_fixed hfix n
  rw [heq] at h
  have hbad : ((1, 0) : ℂ × ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  have hfst := congrArg Prod.fst hbad
  norm_num at hfst

-- The power criterion also applies directly over the reals, without complexification.
example : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, |x| < R →
    Tendsto (fun n : ℕ ↦ ((fun y : ℝ ↦ y ^ 2)^[n]) x) atTop (𝓝 0) := by
  have hd : HasFDerivAt (fun y : ℝ ↦ y ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 2
  have h := (nonlinear_power_asymptotic_stability hd (by norm_num) (N := 1)
    (by norm_num) (by simp)).1
  simpa only [sub_zero, Real.norm_eq_abs] using h

end OptimizationDynamicsTest.Linearization
