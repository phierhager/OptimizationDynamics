/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Subgradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Rates for the classical subgradient method

The weighted error telescopes against an arbitrary comparator. The
horizon-tuned step for bounded subgradients gives the classical best-iterate
objective bound.
-/

public section

open Finset

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}

/-- The weighted comparison bound for Euclidean subgradient descent from
[beck2003]. This differs from [beck2003] by recording the realized squared
norms of the subgradients rather than replacing them by a uniform bound. -/
@[main_result, cite beck2003 "Analysis of the subgradient step" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient) (mode := regret)]
theorem IsSubgradientDescent.weighted_objective_gap_bound
    (h : IsSubgradientDescent f η x g) (hη : ∀ n, 0 ≤ η n) (p : H) (T : ℕ) :
    (∑ n ∈ range T, 2 * η n * (f (x n) - f p)) ≤
      ‖x 0 - p‖ ^ 2 + ∑ n ∈ range T, η n ^ 2 * ‖g n‖ ^ 2 :=
  sum_range_le_add_sum_of_add_le_add (V := fun n ↦ ‖x n - p‖ ^ 2) (fun _ ↦ sq_nonneg _)
    (fun n ↦ h.sq_dist_add_objective_sub_le p n (hη n)) T

/-- The horizon-tuned classical subgradient bound of [beck2003]. If the
initial distance is at most `R` and observed subgradients have norm at most
`G`, a step of `R / (G * √T)` gives best objective error at most `R G / √T`. -/
@[main_result, cite beck2003 "Optimal constant step-size for the Euclidean subgradient method"
  (relation := specializes), convergence (problem := convexOptimization) (algorithm := subgradient)
    (mode := bestIterate) (rate := "R G/√T")]
theorem IsSubgradientDescent.best_iterate_objective_gap_le
    {p : H} {G R : ℝ} {T : ℕ} (hT : 0 < T) (hG : 0 < G) (hR : 0 < R)
    (h : IsSubgradientDescent f (fun _ ↦ R / (G * Real.sqrt T)) x g)
    (hx : ‖x 0 - p‖ ≤ R) (hg : ∀ n < T, ‖g n‖ ≤ G) :
    ∃ n < T, f (x n) - f p ≤ R * G / Real.sqrt T := by
  let r := Real.sqrt (T : ℝ)
  let a := R / (G * r)
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hr2 : r ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ha : 0 < a := div_pos hR (mul_pos hG hr)
  have hcost : (∑ n ∈ range T, a ^ 2 * ‖g n‖ ^ 2) ≤ (T : ℝ) * (a ^ 2 * G ^ 2) := by
    calc
      _ ≤ ∑ _n ∈ range T, a ^ 2 * G ^ 2 := sum_le_sum fun n hn ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg n (mem_range.mp hn)) 2)
          (sq_nonneg _)
      _ = _ := by simp
  have hsum := (h.weighted_objective_gap_bound (fun _ ↦ ha.le) p T).trans
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hcost)
  have heq : R ^ 2 + (T : ℝ) * (a ^ 2 * G ^ 2) =
      (T : ℝ) * (2 * a * (R * G / r)) := by
    rw [← hr2]
    dsimp only [a]
    field_simp [hG.ne', hr.ne']
    ring
  obtain ⟨n, hn, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hT.ne')
    (f := fun n ↦ 2 * a * (f (x n) - f p)) (g := fun _ ↦ 2 * a * (R * G / r)) (by
      simpa only [sum_const, card_range, nsmul_eq_mul, ← heq] using hsum)
  exact ⟨n, mem_range.mp hn, le_of_mul_le_mul_left hle (by positivity)⟩

@[deprecated (since := "2026-12-13")]
alias IsSubgradientDescent.exists_lt_objective_sub_le :=
  IsSubgradientDescent.best_iterate_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias IsSubgradientDescent.sum_weighted_objective_sub_le :=
  OptimizationDynamics.IsSubgradientDescent.weighted_objective_gap_bound

@[deprecated (since := "2026-12-13")]
alias IsSubgradientDescent.bestIterate_objectiveGap_le :=
  OptimizationDynamics.IsSubgradientDescent.best_iterate_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias IsSubgradientDescent.weightedObjectiveGapBound :=
  OptimizationDynamics.IsSubgradientDescent.weighted_objective_gap_bound

end OptimizationDynamics
