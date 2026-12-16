/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
public import OptimizationDynamics.Complexity.Precision.Certificates

/-!
# Precision certificates for an ordered spectral prox

After exact pooling, mixed-precision logit rounding can violate the order.
An isotonic projection repairs it without increasing weighted squared error.
The theorem takes the repair inequality explicitly; the rational verifier
checks it on the actual output rather than trusting a numerical solver.
-/

public section

open scoped BigOperators

namespace OptimizationDynamics.Precision

/-- A checked repair inequality and nearest-grid rounding bounds imply a
dimension-independent objective-error certificate. Weights are the spatial
lengths of the original isotonic blocks. This bounds logit quantization;
rounding the final sigmoid evaluations is a separate numerical operation. -/
theorem orderedProx_logit_error_le {ι : Type*} [Fintype ι]
    (weight truth rounded repaired : ι → ℝ) (bits : ι → ℕ)
    (hw : ∀ i, 0 ≤ weight i)
    (hround : ∀ i, |rounded i - truth i| ≤ bitScale (bits i) / 2)
    (hrepair : (∑ i, weight i * (repaired i - truth i) ^ 2) ≤
      ∑ i, weight i * (rounded i - truth i) ^ 2) :
    (∑ i, weight i * OrderedSimplex.logitGap (truth i) (repaired i)) ≤
      (∑ i, weight i * bitScale (bits i) ^ 2) / 32 := by
  have hgap : (∑ i, weight i * OrderedSimplex.logitGap (truth i) (repaired i)) ≤
      (∑ i, weight i * (repaired i - truth i) ^ 2) / 8 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left
      (OrderedSimplex.logitGap_le_sq (truth i) (repaired i)) (hw i)
    nlinarith [sq_nonneg (truth i - repaired i)]
  have hrounded : (∑ i, weight i * (rounded i - truth i) ^ 2) ≤
      (∑ i, weight i * bitScale (bits i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have habs := hround i
    have hsq := mul_self_le_mul_self (abs_nonneg (rounded i - truth i)) habs
    have hsq' : (rounded i - truth i) ^ 2 ≤ (bitScale (bits i) / 2) ^ 2 := by
      nlinarith [sq_abs (rounded i - truth i)]
    have h := mul_le_mul_of_nonneg_left hsq' (hw i)
    nlinarith
  linarith

end OptimizationDynamics.Precision
