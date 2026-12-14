/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity.Finset

/-!
# Importance-weighted estimates

A bandit learner draws the arm `i` with probability `p i` and observes only the reward `r i` of
the drawn arm. The *importance-weighted estimate* of the reward of arm `j` is `r j / p j` if `j`
was drawn and `0` otherwise. It is unbiased whenever `p j > 0`, and bounded by `|r j| / δ` when the
policy keeps probability at least `δ` on `j`.

## Main definitions

* `importanceWeightedEstimate p r j i`: the estimate of arm `j`'s reward after drawing `i`.

## Main results

* `sum_mul_importanceWeightedEstimate`: unbiasedness.
* `abs_importanceWeightedEstimate_le`: the bound `|r j| / δ`.

## References

* [auer2002] (importance weighting in EXP3).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {ι : Type*} [DecidableEq ι]

/-- The single-draw *importance-weighted estimate* of the reward `r j` of arm `j` when the arm `i`
was drawn from the policy `p`: `r j / p j` if `i = j`, else `0`. -/
noncomputable def importanceWeightedEstimate (p r : ι → ℝ) (j i : ι) : ℝ :=
  if i = j then r i / p j else 0

theorem importanceWeightedEstimate_self (p r : ι → ℝ) (i : ι) :
    importanceWeightedEstimate p r i i = r i / p i := by
  simp [importanceWeightedEstimate]

theorem importanceWeightedEstimate_of_ne (p r : ι → ℝ) {j i : ι} (h : i ≠ j) :
    importanceWeightedEstimate p r j i = 0 := by
  simp [importanceWeightedEstimate, h]

/-- **Unbiasedness.** Averaging the estimate against the policy recovers the reward exactly,
whenever the policy charges the arm. -/
@[folklore]
theorem sum_mul_importanceWeightedEstimate [Fintype ι] {p : ι → ℝ} (r : ι → ℝ) {j : ι}
    (hp : p j ≠ 0) : ∑ i, p i * importanceWeightedEstimate p r j i = r j := by
  simp only [importanceWeightedEstimate, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j (fun i ↦ p i * (r i / p j))]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp

/-- **The importance weight is bounded** by `1/δ` when the policy keeps probability at least
`δ > 0` on the arm: `|estimate| ≤ |r j| / δ`. -/
theorem abs_importanceWeightedEstimate_le {p : ι → ℝ} (r : ι → ℝ) {j : ι} {δ : ℝ} (hδ : 0 < δ)
    (hp : δ ≤ p j) (i : ι) : |importanceWeightedEstimate p r j i| ≤ |r j| / δ := by
  unfold importanceWeightedEstimate
  split_ifs with h
  · subst h
    rw [abs_div, abs_of_pos (hδ.trans_le hp)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hp
  · simp only [abs_zero]
    positivity

end OptimizationDynamics
