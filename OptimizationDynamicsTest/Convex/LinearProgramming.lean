/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convex.LinearProgramming

/-!
# Regression tests for finite-dimensional linear programming duality

Instantiates Farkas' lemma, weak/strong LP duality with attainment, complementary slackness,
inequality-form LP duality, saddle-point equivalence, and the conic-duality bridge on concrete
finite-dimensional LPs.
-/

open OptimizationDynamics OptimizationDynamics.ConvexDuality
open scoped Matrix InnerProductSpace

section LinearProgrammingTests

private def exA : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
private def exb : Fin 1 → ℝ := ![1]
private def exc : Fin 2 → ℝ := ![2, 3]

private def exX0 : Fin 2 → ℝ := ![1, 0]
private def exY0 : Fin 1 → ℝ := ![2]

theorem ex_primal_feasible : IsLPPrimalFeasible exA exb exX0 := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> norm_num [exX0]
  · ext i
    fin_cases i
    simp [exA, exb, exX0, Matrix.mulVec, dotProduct]

theorem ex_dual_feasible : IsLPDualFeasible exA exc exY0 := by
  intro j
  fin_cases j <;> norm_num [exA, exc, exY0, Matrix.mulVec, dotProduct]

theorem ex_lp_weak_duality : exb ⬝ᵥ exY0 ≤ exc ⬝ᵥ exX0 :=
  lp_weak_duality ex_primal_feasible ex_dual_feasible

theorem ex_complementary_slackness :
    ∀ j, exX0 j * (exc j - (exAᵀ *ᵥ exY0) j) = 0 := by
  refine (lp_complementary_slackness_iff ex_primal_feasible ex_dual_feasible).mp ?_
  norm_num [exb, exc, exX0, exY0, dotProduct]

theorem ex_strong_duality_attained :
    ∃ (x : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      IsLPPrimalOptimal exA exb exc x ∧ IsLPDualOptimal exA exb exc y ∧
      exc ⬝ᵥ x = exb ⬝ᵥ y ∧ ∀ j, x j * (exc j - (exAᵀ *ᵥ y) j) = 0 :=
  lp_strong_duality_attained ⟨exX0, ex_primal_feasible⟩ ⟨exY0, ex_dual_feasible⟩

theorem ex_farkas_infeasible :
    ¬ ∃ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) ∧ exA *ᵥ x = ![-1] := by
  intro h
  have hfarkas := (farkas_lemma_eq exA ![-1]).mp h ![1] (fun j ↦ by
    fin_cases j <;> norm_num [exA, Matrix.mulVec, dotProduct])
  norm_num [dotProduct] at hfarkas

theorem ex_farkas_le_feasible :
    ∃ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) ∧ exA *ᵥ x ≤ ![1] := by
  rw [farkas_lemma_le]
  intro y hy0 _
  have hy00 : 0 ≤ y 0 := hy0 0
  simpa [dotProduct] using hy00

theorem ex_lpIneq_strong_duality :
    ∃ (x : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      ((∀ j, 0 ≤ x j) ∧ ∀ i, exb i ≤ (exA *ᵥ x) i) ∧
      ((∀ i, 0 ≤ y i) ∧ ∀ j, (exAᵀ *ᵥ y) j ≤ exc j) ∧
      exc ⬝ᵥ x = exb ⬝ᵥ y ∧
      (∀ j, x j * (exc j - (exAᵀ *ᵥ y) j) = 0) ∧
      (∀ i, y i * ((exA *ᵥ x) i - exb i) = 0) := by
  refine lpIneq_strong_duality_attained ⟨exX0, ex_primal_feasible.1, fun i ↦ ?_⟩
    ⟨exY0, fun i ↦ ?_, ex_dual_feasible⟩
  · fin_cases i
    simp [exA, exb, exX0, Matrix.mulVec, dotProduct]
  · fin_cases i
    norm_num [exY0]

theorem ex_lp_saddle_point :
    IsSaddlePointOn {u : Fin 2 → ℝ | ∀ j, 0 ≤ u j} {v : Fin 1 → ℝ | ∀ i, 0 ≤ v i}
      (fun u v ↦ exc ⬝ᵥ u + v ⬝ᵥ (exb - exA *ᵥ u)) exX0 exY0 := by
  rw [lp_saddlePoint_iff_optimal exA exb exc exX0 exY0 ex_primal_feasible.1
    (fun i ↦ by fin_cases i; norm_num [exY0])]
  refine ⟨fun i ↦ ?_, ex_dual_feasible, ?_⟩
  · fin_cases i
    simp [exA, exb, exX0, Matrix.mulVec, dotProduct]
  · norm_num [exc, exb, exX0, exY0, dotProduct]

theorem ex_lp_conic_bridge :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)),
      IsConicPrimalOptimal (nonnegOrthantCone (Fin 2))
        (LinearMap.toContinuousLinearMap
          { toFun := fun u ↦ WithLp.toLp 2 (exA *ᵥ WithLp.ofLp u)
            map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
            map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] })
        (WithLp.toLp 2 exb) (WithLp.toLp 2 exc) x ∧
      IsConicDualOptimal (nonnegOrthantCone (Fin 2))
        (LinearMap.toContinuousLinearMap
          { toFun := fun u ↦ WithLp.toLp 2 (exA *ᵥ WithLp.ofLp u)
            map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
            map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] })
        (WithLp.toLp 2 exb) (WithLp.toLp 2 exc) y ∧
      ⟪WithLp.toLp 2 exc, x⟫_ℝ = ⟪WithLp.toLp 2 exb, y⟫_ℝ :=
  lp_to_conic_strong_duality ⟨exX0, ex_primal_feasible⟩ ⟨exY0, ex_dual_feasible⟩

end LinearProgrammingTests
