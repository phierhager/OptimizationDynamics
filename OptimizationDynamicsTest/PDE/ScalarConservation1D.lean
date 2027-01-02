/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.Scalar1D

/-!
# Regression tests for 1D scalar hyperbolic conservation laws

Exercises `burgers_shock_kruzkov_iff`, `kruzkovJump_nonneg_iff_oleinik`,
`riemannSolutionConvex_mem_Icc`, `single_front_l1_time_lipschitz`, and
`rarefaction_classical_pde` on the inviscid Burgers flux `f(u) = u² / 2`.
-/

open OptimizationDynamics.PDE.ConservationLaws Set

section ScalarConservation1DTests

/-- Compressive Burgers shock (`uL = 1, uR = -1, s = 0`) is Kružkov entropy-admissible. -/
example : ∀ k : ℝ, 0 ≤ kruzkovJumpResidual burgersFlux 1 (-1) 0 k := by
  have h := (burgers_shock_kruzkov_iff (uL := 1) (uR := -1) (by norm_num)).mpr (by norm_num)
  simpa using h

/-- Rarefaction shock (`uL = -1, uR = 1, s = 0`) violates Kružkov entropy admissibility. -/
example : ¬ (∀ k : ℝ, 0 ≤ kruzkovJumpResidual burgersFlux (-1) 1 0 k) := by
  have h := (burgers_shock_kruzkov_iff (uL := -1) (uR := 1) (by norm_num))
  intro hall
  have hlt := h.mp (by simpa using hall)
  linarith

/-- Burgers rarefaction fan `u(t, x) = x / t` solves `∂_t u + u ∂_x u = 0` classically. -/
example {t x : ℝ} (ht : 0 < t) :
    let u : ℝ → ℝ → ℝ := fun s y ↦ y / s
    (-(x / t ^ 2)) + u t x * t⁻¹ = 0 := by
  intro u
  have hid : HasDerivAt id (deriv id (x / t)) (x / t) := by
    rw [(hasDerivAt_id (x / t)).deriv]; exact hasDerivAt_id (x / t)
  have h := (rarefaction_classical_pde (f := burgersFlux) (g := id)
    (fun ξ ↦ (hasDerivAt_burgersFlux ξ).deriv) ht hid).2.2
  rw [(hasDerivAt_id (x / t)).deriv] at h
  dsimp only [id_eq] at h
  rw [(hasDerivAt_burgersFlux (x / t)).deriv] at h
  simpa only [mul_one, u] using h

/-- Exact `L¹` displacement of a unit Burgers shock moving from `0` to `1/2` in `[-1, 1]`. -/
example :
    ∫ x in (-1 : ℝ)..1, |(if x < 1 / 2 then (1 : ℝ) else -1) - (if x < 0 then 1 else -1)| = 1 := by
  rw [single_front_l1_time_lipschitz 1 (-1) 0 (1 / 2) 1
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  norm_num

end ScalarConservation1DTests
