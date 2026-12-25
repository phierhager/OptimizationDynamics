/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.CrandallMajda1D

/-!
# Regression tests for Crandall–Tartar lemma and Crandall–Majda schemes

Exercises `schemeStep_tvd`, `schemeStep_discrete_kruzkov_entropy`, `upwindFlux_isMonotone`,
`engquistOsherBurgers_isMonotone`, and `godunovBurgers_isMonotone`.
-/

open OptimizationDynamics.PDE.ConservationLaws.CrandallMajda

section CrandallMajdaTests

/-- Upwind scheme with `c = 1`, `lam = 1 / 2` is TVD on any periodic 8-cell grid. -/
example (u : Fin 8 → ℝ) :
    tvNorm (schemeStep (1 / 2) (upwindFlux 1) u) ≤ tvNorm u :=
  schemeStep_tvd (upwindFlux_isMonotone zero_le_one) (by norm_num) (by norm_num) u

/-- Godunov Burgers scheme satisfies the exact discrete Kružkov entropy inequality on `[-2, 2]`. -/
example {u : Fin 8 → ℝ} (hu : ∀ j, u j ∈ Set.Icc (-2 : ℝ) 2) (j : Fin 8) :
    |schemeStep (1 / 4) godunovBurgers u j - 0| - |u j - 0| +
      (1 / 4 : ℝ) * (kruzkovNumFlux godunovBurgers 0 (u j) (u (j + 1)) -
        kruzkovNumFlux godunovBurgers 0 (u (j - 1)) (u j)) ≤ 0 :=
  schemeStep_discrete_kruzkov_entropy (godunovBurgers_isMonotone (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hu j

end CrandallMajdaTests
