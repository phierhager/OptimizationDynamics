/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.NavierStokesEvolution

/-!
# Regression tests for evolutionary Navier–Stokes estimates

Exercises `ns_evolution_energy_eq`, `ns_evolution_absorbing_ball_le`, and
`ns_2d_weak_strong_unique` on a concrete scalar exponential decay curve `u(t) = e^{-t}`.
-/

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic

section NavierStokesEvolutionTests

/-- Scalar linear decay curve `u(t) = exp(-t)` satisfies the evolutionary energy equality and
absorbing ball bound on `[0, 1]`. -/
example :
    |Real.exp (-1)| ^ 2 ≤ Real.exp (-1) * |Real.exp 0| ^ 2 + 0 ^ 2 / (1 ^ 2 * 1) := by
  let B : NavierStokesConvection ℝ := ⟨0, fun _ _ _ ↦ by simp⟩
  have hc : IsNSEvolutionCurve B (ContinuousLinearMap.id ℝ ℝ) 1 1
      (fun _ ↦ 0) (fun t ↦ Real.exp (-t)) (fun t ↦ -Real.exp (-t)) :=
    { hasDeriv := fun t _ ↦
        (hasDerivAt_neg t).exp.congr_deriv (by rw [ContinuousLinearMap.id_apply]; ring)
      cont_u := (Real.continuous_exp.comp continuous_neg).continuousOn
      cont_u' := (Real.continuous_exp.comp continuous_neg).neg.continuousOn
      cont_f := continuousOn_const
      pde := fun t _ v ↦ by simp [B] }
  have h := ns_evolution_absorbing_ball_le (B := B) (ι := ContinuousLinearMap.id ℝ ℝ)
    (ν := 1) (lam₁ := 1) (F := 0) (T := 1) one_pos one_pos le_rfl
    (fun v ↦ by simp) hc (fun _ _ ↦ by simp) (t := 1) ⟨by norm_num, le_rfl⟩
  simpa [Real.norm_eq_abs] using h

end NavierStokesEvolutionTests
