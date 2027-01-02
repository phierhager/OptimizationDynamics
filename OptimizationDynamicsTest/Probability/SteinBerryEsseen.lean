/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinBerryEsseen

/-! # Tests for Stein Wasserstein-1 CLT & Berry–Esseen Bounds

Instantiates:
1. `rademacher_third_moment_sum` at `n = 100`: exact Lyapunov sum `1 / 10`.
2. `stein_wasserstein1_iid_rate` at `n = 100, ρ = 1`: exact Wasserstein-1 bound `2 / 5`.
3. `smoothInd_lipschitz` and `smoothInd_sandwich` at `z = 0, ε = 1/2`.
4. `gaussian_interval_le` on `[0, 1]`.
-/

@[expose] public section

noncomputable section

open OptimizationDynamics.Probability.SteinBerryEsseen

namespace OptimizationDynamicsTest.Probability.SteinBerryEsseen

/-- Exact Lyapunov third-moment sum for `n = 100` Rademacher summands: `1 / 10`. -/
theorem rademacher_100_lyapunov :
    ∑ _i : Fin 100, (1 / Real.sqrt ((100 : ℕ) : ℝ)) ^ 3 = 1 / 10 := by
  rw [rademacher_third_moment_sum (n := 100) (by norm_num)]
  have h10 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10]

/-- Explicit Wasserstein-1 bound `2 / 5` for `n = 100` i.i.d. unit-third-moment sums. -/
theorem w1_rate_100 {diff : ℝ}
    (hbd : |diff| ≤ 4 * ∑ _i : Fin 100, (1 : ℝ) / (Real.sqrt ((100 : ℕ) : ℝ)) ^ 3) :
    |diff| ≤ 2 / 5 := by
  have h := stein_wasserstein1_iid_rate (n := 100) (by norm_num) 1 hbd
  have h10 : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10] at h; linarith

/-- Exact `2`-Lipschitz smooth indicator ramp and sandwich at `z = 0, ε = 1/2`. -/
theorem smoothInd_half_check (x y : ℝ) :
    |smoothInd 0 (1 / 2) x - smoothInd 0 (1 / 2) y| ≤ 2 * |x - y| ∧
    Set.indicator (Set.Iic 0) (fun _ ↦ (1 : ℝ)) x ≤ smoothInd 0 (1 / 2) x ∧
    smoothInd 0 (1 / 2) x ≤ Set.indicator (Set.Iic (1 / 2)) (fun _ ↦ (1 : ℝ)) x := by
  have hl := smoothInd_lipschitz 0 (by norm_num : (0 : ℝ) < 1 / 2) x y
  have hs := smoothInd_sandwich 0 (by norm_num : (0 : ℝ) < 1 / 2) x
  exact ⟨by norm_num at hl ⊢; exact hl, hs.1, by simpa using hs.2⟩

/-- Gaussian anti-concentration bound on `(0, 1]`. -/
theorem gaussian_unit_interval_bound :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc 0 1) ≤ 1 / Real.sqrt (2 * Real.pi) := by
  simpa using gaussian_interval_le 0 zero_le_one

end OptimizationDynamicsTest.Probability.SteinBerryEsseen
