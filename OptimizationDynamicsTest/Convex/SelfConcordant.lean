/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convex.SelfConcordant

/-!
# Regression tests for self-concordant barriers and interior-point central paths

Exercises `negLog_isSelfConcordantBarrier`, `sum_negLog_isSelfConcordantBarrier`,
`centralPath_duality_gap`, `orthantLP_primalDual_centralPath`, and
`shortStep_pathFollowing_complexity` on logarithmic barriers and a 2D orthant LP central path.
-/

open OptimizationDynamics
open scoped InnerProductSpace

section SelfConcordantTests

theorem ex_negLog_barrier_at_two :
    ⟪(-(2 : ℝ)⁻¹), (1 : ℝ) - 2⟫_ℝ ≤ 1 := by
  have hb := negLog_isSelfConcordantBarrier
  exact barrier_gradient_bound hb (x := (2 : ℝ)) (y := (1 : ℝ))
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)

theorem ex_sum_negLog_barrier_three :
    IsSelfConcordantBarrier (3 : ℝ) {x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 < x i}
      (fun x ↦ -∑ i : Fin 3, Real.log (x i))
      (fun x ↦ WithLp.toLp 2 fun i ↦ -(x i)⁻¹)
      (orthantBarrierHess 3)
      (fun x u v _ ↦ ∑ i : Fin 3, (-2 * (x i)⁻¹ ^ 3) * (u i * v i ^ 2)) :=
  sum_negLog_isSelfConcordantBarrier 3

theorem ex_orthantLP_centralPath_2d :
    let b : ℝ := 2
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![2, 2] : Fin 2 → ℝ)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
    let y : ℝ := 1
    (∀ i, x i * s i = 1 / 1) ∧ ⟪c, x⟫_ℝ - ⟪b, y⟫_ℝ = (2 : ℝ) / 1 := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ))
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![2, 2] : Fin 2 → ℝ)
  have hprimal : A x = (2 : ℝ) := by
    change ⟪WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ), x⟫_ℝ = 2
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [x]
  have hdual : A.adjoint (1 : ℝ) + s = c := by
    ext i
    have h1 : (A.adjoint (1 : ℝ)) i =
        ⟪A.adjoint (1 : ℝ), PiLp.single 2 i (1 : ℝ)⟫_ℝ := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    rw [ContinuousLinearMap.adjoint_inner_left] at h1
    have h2 : A (PiLp.single 2 i (1 : ℝ)) = 1 := by
      fin_cases i <;> simp [A, PiLp.inner_apply, PiLp.single_apply]
    rw [h2] at h1
    simp only [PiLp.add_apply]
    rw [h1]
    fin_cases i <;> simp [s, c] <;> norm_num
  have hcp : (1 : ℝ) • c - A.adjoint ((1 : ℝ) • (1 : ℝ)) +
      WithLp.toLp 2 (fun i ↦ -(x i)⁻¹) = 0 := by
    have hadj : A.adjoint (1 : ℝ) = c - s := eq_sub_of_add_eq hdual
    rw [one_smul, one_smul, hadj]
    ext i
    fin_cases i <;> simp [s, x]
  exact orthantLP_primalDual_centralPath A 2 c zero_lt_one
    (fun i ↦ by fin_cases i <;> norm_num) hprimal hdual hcp

theorem ex_shortStep_complexity_bound {k : ℕ}
    (hk : (1 + Real.sqrt 4 / 1) * Real.log (4 / (1 * (1 / 4 : ℝ))) ≤ k) :
    (4 : ℝ) / ((1 + 1 / Real.sqrt 4) ^ k * 1) ≤ (1 / 4 : ℝ) :=
  shortStep_pathFollowing_complexity (ν := 4) (θ := 1) (t₀ := 1) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk

end SelfConcordantTests
