/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.BrezisEkeland
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regression tests for the Brezis–Ekeland variational principle

Exercises `isFenchelPair_half_norm_sq` and `brezisEkeland_eq_zero_iff_gradient_flow` on the
exponential decay trajectory `u(t) = e^{-t} x₀` of the quadratic potential `φ(x) = ½ ‖x‖²`.
-/

open OptimizationDynamics.Operator.BrezisEkeland

section BrezisEkelandTests

/-- Exact `ℬ(u) = 0` for `u(t) = e^{-t} x₀` on `[0, 1]` with `φ(x) = φ*(x) = ½ x²`. -/
example (x₀ : ℝ) :
    brezisEkeland (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      1 (fun t ↦ Real.exp (-t) * x₀) (fun t ↦ -(Real.exp (-t) * x₀)) = 0 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.exp (-s) * x₀) (-(Real.exp (-t) * x₀)) t := fun t _ ↦
    ((hasDerivAt_neg t).exp.mul_const x₀).congr_deriv (by ring)
  have hcont_sum : ContinuousOn
      (fun t ↦ (1 / 2 : ℝ) * ‖Real.exp (-t) * x₀‖ ^ 2 +
        (1 / 2 : ℝ) * ‖-(-(Real.exp (-t) * x₀))‖ ^ 2) (Set.Icc 0 1) := by
    fun_prop
  have hcont_in : ContinuousOn
      (fun t ↦ inner ℝ (-(Real.exp (-t) * x₀)) (Real.exp (-t) * x₀)) (Set.Icc 0 1) := by
    fun_prop
  rw [brezisEkeland_eq_zero_iff_gradient_flow isFenchelPair_half_norm_sq one_pos hd hcont_sum
    hcont_in]
  intro t _ y
  simp only [neg_neg, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (y - Real.exp (-t) * x₀)]

end BrezisEkelandTests
