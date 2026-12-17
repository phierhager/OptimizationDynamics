/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Floor

/-!
# Signed interval certificates after common-term cancellation

For a positive coefficient the lower endpoint gives a lower product bound;
for a negative coefficient the upper endpoint does. This classical interval
rule certifies a signed cost difference after equal terms have cancelled.
It supplies a scalar guarantee, not a complete geometric program proof.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.Certificates.SignedBounds

/-- The sign of a coefficient chooses the safe lower product endpoint. -/
noncomputable def lowerTerm (coefficient lower upper : ℝ) : ℝ :=
  if 0 ≤ coefficient then coefficient * lower else coefficient * upper

/-- Signed interval evaluation is a lower bound for the true finite sum. -/
@[folklore]
theorem signed_sum_lower_le {ι : Type*} (s : Finset ι)
    (coefficient lower upper value : ι → ℝ)
    (hlo : ∀ i ∈ s, lower i ≤ value i) (hhi : ∀ i ∈ s, value i ≤ upper i) :
    ∑ i ∈ s, lowerTerm (coefficient i) (lower i) (upper i) ≤
      ∑ i ∈ s, coefficient i * value i := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hc : 0 ≤ coefficient i
  · simpa [lowerTerm, hc] using mul_le_mul_of_nonneg_left (hlo i hi) hc
  · simpa [lowerTerm, hc] using
      mul_le_mul_of_nonpos_left (hhi i hi) (le_of_not_ge hc)

/-- A nonnegative signed lower certificate proves nonnegativity of the
true difference. Equal terms may be cancelled before supplying coefficients. -/
@[main_result, folklore]
theorem nonneg_sum_of_signed_lower {ι : Type*} (s : Finset ι)
    (coefficient lower upper value : ι → ℝ)
    (hlo : ∀ i ∈ s, lower i ≤ value i) (hhi : ∀ i ∈ s, value i ≤ upper i)
    (hcertificate : 0 ≤ ∑ i ∈ s, lowerTerm (coefficient i) (lower i) (upper i)) :
    0 ≤ ∑ i ∈ s, coefficient i * value i :=
  hcertificate.trans (signed_sum_lower_le s coefficient lower upper value hlo hhi)

end OptimizationDynamics.Certificates.SignedBounds
