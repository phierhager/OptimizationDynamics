/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OptimalTransport.Sinkhorn
import Mathlib.Tactic.NormNum

/-!
# Actual nonstationary Sinkhorn normalizations

The original positive kernel has diagonal two and off-diagonal one. Starting
at column factors (1,2) gives distinct row and column normalizations. Exact
arithmetic checks their different marginal errors, the next row matrix, the
original entropic limit and a derived all-iterate geometric bound.
-/

noncomputable section
open Finset Set Filter Topology OptimizationDynamics
open OptimizationDynamics.Transport OptimizationDynamics.Transport.Scaling

namespace OptimizationDynamicsTest.Sinkhorn

private def K (i j : Bool) : ℝ := if i = j then 2 else 1
private def p (_ : Bool) : ℝ := 1 / 2
private def initial (j : Bool) : ℝ := if j then 2 else 1
private def star (_ : Bool) : ℝ := 1 / 2
private def cost (i j : Bool) : ℝ := -Real.log (K i j)

private lemma hK (i j : Bool) : 0 < K i j := by cases i <;> cases j <;> norm_num [K]
private lemma hp (i : Bool) : 0 < p i := by norm_num [p]
private lemma hi (j : Bool) : 0 < initial j := by cases j <;> norm_num [initial]
private lemma hs (j : Bool) : 0 < star j := by norm_num [star]
private lemma mass : (∑ i, p i) = ∑ j, p j := rfl

private lemma gibbs : gibbsKernel cost 1 = K := by
  funext i j
  simp only [gibbsKernel, cost, neg_neg, div_one, Real.exp_log (hK i j)]

private lemma fixed : step K p p star = star := by
  funext j
  cases j <;> norm_num [step, colScale, rowScale, K, p, star, Fintype.sum_bool]

private lemma feasible : ∃ π, IsCoupling p p π :=
  exists_isCoupling_iff.mpr ⟨fun i ↦ (hp i).le, fun j ↦ (hp j).le, mass⟩

private lemma star_coupling : IsCoupling p p (plan K p star) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · cases i <;> cases j <;> norm_num [plan, rowScale, K, p, star, Fintype.sum_bool]
  · exact plan_row K hK p (fun j ↦ (hs j).le)
      (sum_pos (fun j _ ↦ hs j) univ_nonempty) i
  · have h := mixedPlan_column K hK p hp p hs j
    rw [fixed] at h
    exact h

private lemma optimizer : entropicCoupling feasible cost (by norm_num : (0 : ℝ) < 1) =
    plan K p star := by
  have hmin := gibbs_scaling_isMinOn p hp p cost (by norm_num : (0 : ℝ) < 1) hs
    (by simpa only [gibbs] using star_coupling)
  rw [gibbs] at hmin
  have hstrict := strictConvexOn_entropicTransportCost p p cost (by norm_num : (0 : ℝ) < 1)
  exact hstrict.eq_of_isMinOn (entropicCoupling_isMinOn _ _ _) hmin
      (entropicCoupling_isCoupling _ _ _) star_coupling

/-- The first row normalization has its prescribed rows but an incorrect column. -/
example : rowPlan K p p initial 0 false false = 1 / 4 ∧
    (∑ i, rowPlan K p p initial 0 i false) = 7 / 20 ∧
    (∑ i, rowPlan K p p initial 0 i false) ≠ p false := by
  norm_num [rowPlan, iterate, plan, rowScale, K, p, initial, Fintype.sum_bool]

/-- The next column normalization has its prescribed columns but an incorrect row. -/
example : columnPlan K p p initial 0 false false = 5 / 14 ∧
    (∑ j, columnPlan K p p initial 0 false j) = 50 / 91 ∧
    (∑ j, columnPlan K p p initial 0 false j) ≠ p false := by
  norm_num [columnPlan, iterate, Function.iterate_succ_apply', mixedPlan, step, colScale,
    rowScale, K, p, initial, Fintype.sum_bool]

/-- The actual next full update differs from the original row normalization. -/
example : rowPlan K p p initial 1 false false = 13 / 40 := by
  norm_num [rowPlan, iterate, Function.iterate_succ_apply', plan, step, colScale, rowScale,
    K, p, initial, Fintype.sum_bool]

/-- Respective exact marginals hold for every actual iterate. -/
example (n : ℕ) (i j : Bool) :
    (∑ k, rowPlan K p p initial n i k) = p i ∧
    (∑ k, columnPlan K p p initial n k j) = p j :=
  ⟨rowPlan_rowSum K hK p hp p hp hi n i, columnPlan_columnSum K hK p hp p hp hi n j⟩

/-- The unique entropic limit is independently computed from the original data. -/
example : entropicCoupling feasible cost (by norm_num : (0 : ℝ) < 1) false false = 1 / 3 ∧
    entropicCoupling feasible cost (by norm_num : (0 : ℝ) < 1) false true = 1 / 6 := by
  rw [optimizer]
  norm_num [plan, rowScale, K, p, star, Fintype.sum_bool]

/-- Actual original Gibbs-kernel iterates converge from the nonstationary start. -/
example : Tendsto (fun n ↦ rowPlan K p p initial n) atTop (𝓝 (plan K p star)) ∧
    Tendsto (fun n ↦ columnPlan K p p initial n) atTop (𝓝 (plan K p star)) := by
  have h := gibbs_sinkhorn_convergence p hp p hp mass cost
    (by norm_num : (0 : ℝ) < 1) hi
  dsimp only at h
  simpa only [gibbs, optimizer, rowPlan, columnPlan] using h

private lemma floor : relativeFloor star initial = 2 := by
  norm_num [relativeFloor, initial, star, Fintype.univ_bool, Finset.inf'_insert]

private lemma spread : relativeSpread star initial = 2 := by
  norm_num [relativeSpread, floor, initial, star, Fintype.univ_bool, Finset.sup'_insert]

/-- An explicit original common weight gives a checked bound at every actual iteration. -/
example (n : ℕ) : |rowPlan K p p initial n false false - (1 / 3 : ℝ)| ≤
    (1 / 3 : ℝ) * (5 / 6 : ℝ) ^ n := by
  have hw (i : Bool) : (1 / 6 : ℝ) ≤ rowWeight K star i false := by
    cases i <;> norm_num [rowWeight, K, star, Fintype.sum_bool]
  have h := (actual_row_column_error K hK p hp p hp hs fixed false
    (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1) hw hi n false false).1
  have hplan : plan K p star false false = 1 / 3 := by
    norm_num [plan, rowScale, K, p, star, Fintype.sum_bool]
  simpa only [rowPlan, hplan, floor, spread, show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num,
    show (1 / 3 : ℝ) / 2 * 2 = 1 / 3 by norm_num] using h

/-- A zero start remains zero and cannot have the prescribed positive rows. -/
example : step K p p (0 : Bool → ℝ) = 0 ∧
    ¬IsCoupling p p (plan K p (0 : Bool → ℝ)) := by
  constructor
  · funext j
    norm_num [step, colScale, rowScale]
  · intro h
    have hr := h.2.1 false
    norm_num [plan, rowScale, p] at hr

end OptimizationDynamicsTest.Sinkhorn
