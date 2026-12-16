/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.BernoulliQuantization
public import OptimizationDynamics.Complexity.Precision.Certificates

/-!
# Finite-output precision for the ordered spectral prox

Rational square-root-odds indices give actual finite probabilities. Weighted
isotonic pooling contracts the objective divergence toward ordered truth.
The theorem takes this contraction explicitly. The independent certificate
verifier checks pooling means and prefix conditions for the actual output;
the full PAVA/Jensen proof remains a written proof, not a Lean theorem here.
-/

public section

open scoped BigOperators
open OptimizationDynamics.BernoulliQuantization

namespace OptimizationDynamics.Precision

/-- A finite rational output satisfies the weighted objective bound once its
grid radii and divergence contraction are established. Unlike the earlier
logit theorem, no unrounded sigmoid output is required. The coding coordinate
`truth i` is the half-logit sigmoid; `rounded i` is a rational grid index. -/
theorem orderedProx_rational_error_le {ι : Type*} [Fintype ι]
    (weight truth rounded output : ι → ℝ) (bits : ι → ℕ)
    (hw : ∀ i, 0 ≤ weight i)
    (htruth : ∀ i, 0 < truth i ∧ truth i < 1)
    (hu : ∀ i, 0 ≤ rounded i ∧ rounded i ≤ 1)
    (hround : ∀ i, |rounded i - truth i| ≤ 9 / 16 * bitScale (bits i))
    (hgrid : ∀ i, rounded i = 0 ∨ rounded i = 1 ∨
      (bitScale (bits i) ≤ rounded i ∧ rounded i ≤ 1 - bitScale (bits i)))
    (hrepair : (∑ i, weight i * divergence (output i) (squareOdds (truth i))) ≤
      ∑ i, weight i * divergence (squareOdds (rounded i)) (squareOdds (truth i))) :
    (∑ i, weight i * divergence (output i) (squareOdds (truth i))) ≤
      16 * ∑ i, weight i * bitScale (bits i) ^ 2 := by
  apply hrepair.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hscale : bitScale (bits i) ≤ 1 := by
    simpa [bitScale] using bitScale_strictAnti.antitone (Nat.zero_le (bits i))
  have h := mul_le_mul_of_nonneg_left
    (divergence_squareOdds_le (hu i).1 (hu i).2 (htruth i).1 (htruth i).2
      (bitScale_pos _).le hscale (hround i) (hgrid i)) (hw i)
  nlinarith

end OptimizationDynamics.Precision
