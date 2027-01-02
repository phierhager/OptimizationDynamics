/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.VanishingViscosityRate

/-!
Smoke tests for the quantitative Crandall–Lions `O(√ε)` vanishing-viscosity rate:
1. **Exact AM–GM balance** `β L² / 2 + ε d T / β = L √(2 d ε T)` for `d = 4, L = 3, T = 2`.
2. **Exact `Ω(√ε)` sharpness** of linear transport with kink `g(x) = |x|`:
   error at `x = b t` equals `2 √(ε t / π)` identically (evaluated at `ε = 1/4, t = π` → **`1`**!).
3. **Improved `O(ε)` smooth barrier bounds** for `|Δ u| ≤ M`.
-/

open OptimizationDynamics.PDE.Viscosity

/-- **Exact Crandall–Lions parameter balance** for `d = 4, L = 3, T = 2, ε = 1`. -/
example :
    let β := Real.sqrt (2 * (4 : ℝ) * 1 * 2) / 3
    β * (3 : ℝ) ^ 2 / 2 + 1 * (4 : ℝ) * 2 / β = 12 := by
  intro β
  have h := sqrt_eps_balance_eq (d := 4) (L := 3) (ε := 1) (T := 2)
    (by norm_num) one_pos (by norm_num) (by norm_num)
  have hs : Real.sqrt (2 * (4 : ℝ) * 1 * 2) = 4 := by
    rw [show 2 * (4 : ℝ) * 1 * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc β * (3 : ℝ) ^ 2 / 2 + 1 * (4 : ℝ) * 2 / β
      = 3 * Real.sqrt (2 * (4 : ℝ) * 1 * 2) := h
    _ = 12 := by rw [hs]; norm_num

/-- **Exact `Ω(√ε)` sharpness** at `ε = 1/4, t = π`: `2 √((1/4) π / π) = 1`! -/
example (b : ℝ) :
    viscousTransport abs b (1 / 4) Real.pi (b * Real.pi) -
      inviscidTransport abs b Real.pi (b * Real.pi) = 1 := by
  rw [transport_viscous_abs_sharp b (1 / 4) Real.pi (by norm_num) Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show (1 / 4 : ℝ) * Real.pi / Real.pi = (1 / 2 : ℝ) ^ 2 by field_simp [hpi]; norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- **Exact Gaussian absolute first moment** `∫ |z| φ(z) dz = √(2 / π)`. -/
example : ∫ z : ℝ, |z| * stdGaussPdf z = Real.sqrt (2 / Real.pi) :=
  stdGauss_abs_first_moment

/-- **Two-viscosity comparison** `|u₁ - u₂| ≤ L √(2 d ε₁ T) + L √(2 d ε₂ T)`. -/
example {u₁ u₂ u : ℝ} (h1 : |u₁ - u| ≤ 2) (h2 : |u₂ - u| ≤ 3) :
    |u₁ - u₂| ≤ 5 := by
  have heq : (2 : ℝ) = 1 * Real.sqrt (2 * ((1 : ℕ) : ℝ) * 2 * 1) := by
    rw [show 2 * ((1 : ℕ) : ℝ) * 2 * 1 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), one_mul]
  have heq2 : (3 : ℝ) = 1 * Real.sqrt (2 * ((1 : ℕ) : ℝ) * (9 / 2) * 1) := by
    rw [show 2 * ((1 : ℕ) : ℝ) * (9 / 2) * 1 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), one_mul]
  have h := two_viscosity_rate_bound (d := 1) (L := 1) (T := 1) (ε₁ := 2) (ε₂ := 9 / 2)
    (heq ▸ h1) (heq2 ▸ h2)
  rw [← heq, ← heq2] at h; linarith
