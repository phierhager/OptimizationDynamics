/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.OttoVillaniHWI

/-!
# Tests for Otto–Villani HWI, Log-Sobolev, Talagrand `T_2`, and Sharpness

Concrete smoke tests:
1. Standard 1D Gaussian `N(m, 1)` vs `N(0, 1)`: exact simultaneous equality across HWI, Gross LSI,
   and Talagrand `T_2`.
2. Non-unit variance 1D Gaussian `N(2, 9)` vs `N(0, 4)`: strict HWI, LSI, and `T_2`.
3. Laplace heavy-tail LSI failure for `λ = 1`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Transport.OttoVillani

open OptimizationDynamics.Transport.OttoVillani

/-- Simultaneous exact equality across HWI, Gross LSI, and Talagrand `T_2`
for `N(3, 1)` vs `N(0, 1)`. -/
theorem std_gaussian_sharp :
    gaussKL 1 3 1 = 9 / 2 ∧
    gaussFisher 1 3 1 = 9 ∧
    gaussW2Sq 1 3 1 = 9 ∧
    gaussKL 1 3 1 = (1 / 2) * gaussFisher 1 3 1 ∧
    gaussW2Sq 1 3 1 = 2 * gaussKL 1 3 1 := by
  obtain ⟨hK, hF, hW, hLSI, hT2, _⟩ := gauss_simultaneous_sharpness one_pos 3
  norm_num at hK hF hW hLSI hT2
  exact ⟨hK, hF, hW, hLSI, hT2⟩

/-- Non-unit variance 1D Gaussian `N(2, 9)` vs `N(0, 4)` satisfies HWI, LSI, and `T_2`. -/
theorem gaussian_2_9_vs_0_4 :
    gaussKL 2 2 3 ≤
      Real.sqrt (gaussW2Sq 2 2 3 * gaussFisher 2 2 3) - (1 / 8 : ℝ) * gaussW2Sq 2 2 3 ∧
    gaussKL 2 2 3 ≤ 2 * gaussFisher 2 2 3 ∧
    gaussW2Sq 2 2 3 ≤ 8 * gaussKL 2 2 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [show (1 / (2 * (2 : ℝ) ^ 2)) = 1 / 8 by norm_num] using
      gauss_hwi (σ := 2) (τ := 3) (by norm_num) (by norm_num) 2
  · simpa [show ((2 : ℝ) ^ 2 / 2) = 2 by norm_num] using
      gauss_lsi (σ := 2) (τ := 3) (by norm_num) (by norm_num) 2
  · simpa [show (2 * (2 : ℝ) ^ 2) = 8 by norm_num] using
      gauss_talagrand (σ := 2) (τ := 3) (by norm_num) (by norm_num) 2

/-- Laplace distribution violates `LSI(1)`. -/
theorem laplace_no_lsi_one :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, laplaceTiltFisher c / 2 < laplaceTiltKL c := by
  simpa using laplace_fails_lsi one_pos

end OptimizationDynamics.Test.Transport.OttoVillani
