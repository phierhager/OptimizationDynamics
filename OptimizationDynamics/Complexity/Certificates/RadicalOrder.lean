/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted two-radical comparisons

Nonnegative weights permit an exact integer-product comparison after common
terms cancel. This is classical monotonicity of squaring on nonnegative reals;
no root approximation, factorization or new scalar-algebra result is claimed.
-/

@[expose] public section

namespace OptimizationDynamics.Certificates.RadicalOrder

/-- Nonnegative weighted roots are ordered by their squared integer-compatible
products. The sign hypotheses are essential before squaring. -/
@[main_result, folklore]
theorem weighted_sqrt_le_iff (a b q r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    a * Real.sqrt q ≤ b * Real.sqrt r ↔ a ^ 2 * q ≤ b ^ 2 * r := by
  calc
    _ ↔ (a * Real.sqrt q) ^ 2 ≤ (b * Real.sqrt r) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg ha (Real.sqrt_nonneg q))
        (mul_nonneg hb (Real.sqrt_nonneg r))).symm
    _ ↔ _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hr]

end OptimizationDynamics.Certificates.RadicalOrder
