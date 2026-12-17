/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Analysis.Real.Sqrt

/-!
# Checked proportionality of square-root terms

An integer identity q*r=k*k supplies a factorization-free proportionality
certificate for nonnegative roots. It permits exact common-term cancellation
even when different radicands occur. This is classical square-root algebra.
-/

@[expose] public section

namespace OptimizationDynamics.Certificates.RadicalClasses

/-- A square-product identity gives proportional nonnegative square roots.
When r>0 the identity also justifies the coefficient k/r relative to sqrt(r). -/
@[main_result, folklore]
theorem sqrt_proportional_of_square (q r k : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hk : 0 ≤ k) (hcertificate : q * r = k * k) :
    r * Real.sqrt q = k * Real.sqrt r := by
  have hs : Real.sqrt q * Real.sqrt r = k := by
    rw [← Real.sqrt_mul hq r, hcertificate, Real.sqrt_mul_self hk]
  calc
    _ = Real.sqrt q * (Real.sqrt r * Real.sqrt r) := by
      rw [Real.mul_self_sqrt hr]
      ring
    _ = (Real.sqrt q * Real.sqrt r) * Real.sqrt r := by ring
    _ = _ := by rw [hs]

end OptimizationDynamics.Certificates.RadicalClasses
