/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalPoint.Inexact
import OptimizationDynamics.Operator.Minty

/-!
# Regression tests for inexact proximal point and inexact operator splitting

Exercises `inexactProximalPoint_weak_convergence`, `inexactProximalPoint_strongly_monotone_bound`,
and `inexactAveraged_weak_convergence` on concrete scalar monotone/averaged operators.
-/

open OptimizationDynamics Filter Set Topology
open scoped InnerProductSpace

section InexactSplittingTests

private def idOp : SetValuedOperator ℝ := SetValuedOperator.ofFunction id

private lemma idOp_stronglyMonotone : idOp.IsStronglyMonotone 1 := by
  intro x y u v hu hv
  simp only [idOp, SetValuedOperator.ofFunction, Set.mem_singleton_iff, id_eq] at hu hv
  subst hu hv
  rw [one_mul, real_inner_self_eq_norm_sq]

private lemma idOp_monotone : idOp.IsMonotone := by
  intro x y u v hu hv
  have h := idOp_stronglyMonotone hu hv
  linarith [sq_nonneg ‖x - y‖]

private lemma idOp_maxMonotone : idOp.IsMaximallyMonotone := by
  refine (SetValuedOperator.isMaximallyMonotone_iff_iUnion_idAdd_eq_univ
    idOp_monotone zero_lt_one).mpr ?_
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨y / 2, y / 2, rfl, ?_⟩
  simp only [smul_eq_mul]
  ring

private lemma idOp_resolvent : idOp.IsResolvent 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := by
  intro x
  refine ⟨(1 / 2 : ℝ) * x, rfl, ?_⟩
  simp only [smul_eq_mul]
  ring

private lemma half_isAveraged : IsAveraged (1 / 2 : ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := by
  refine ⟨by norm_num, by norm_num, fun _ ↦ (0 : ℝ), LipschitzWith.const' 0, fun x ↦ ?_⟩
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem ex_inexactProximalPoint_scalar :
    ∃ z ∈ idOp.zeros,
      Tendsto (fun n ↦ toWeakSpace ℝ ℝ ((fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) n)) atTop
        (𝓝 (toWeakSpace ℝ ℝ z)) := by
  have hzero : idOp.zeros.Nonempty := ⟨0, by simp [idOp, SetValuedOperator.zeros,
    SetValuedOperator.ofFunction]⟩
  have hres := inexactProximalPoint_weak_convergence idOp_maxMonotone hzero
    (fun _ ↦ idOp_resolvent) (c := 1) zero_lt_one (fun _ ↦ le_rfl)
    (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (ε := fun _ ↦ (0 : ℝ))
    (fun _ ↦ le_rfl) summable_zero
    (fun n ↦ by simp [pow_succ]; linarith)
  exact hres.1

theorem ex_inexactProximalPoint_stronglyMonotone_scalar :
    ∀ N : ℕ, ‖(fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) N - 0‖ ≤
      ((1 + (1 : ℝ) * 1)⁻¹) ^ N * ‖(1 : ℝ) - 0‖ +
        ∑ k ∈ Finset.range N, ((1 + (1 : ℝ) * 1)⁻¹) ^ (N - 1 - k) * 0 := by
  have hz : (0 : ℝ) ∈ idOp.zeros := by
    simp [idOp, SetValuedOperator.zeros, SetValuedOperator.ofFunction]
  have hbd := inexactProximalPoint_strongly_monotone_bound idOp_stronglyMonotone zero_lt_one
    (fun _ ↦ idOp_resolvent) (c := 1) zero_lt_one (fun _ ↦ le_rfl) hz
    (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (ε := fun _ ↦ (0 : ℝ))
    (fun n ↦ by simp [pow_succ]; linarith)
  exact hbd.2

theorem ex_inexactAveraged_scalar :
    ∃ z ∈ Function.fixedPoints (fun x : ℝ ↦ (1 / 2 : ℝ) * x),
      Tendsto (fun n ↦ toWeakSpace ℝ ℝ ((fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) n)) atTop
        (𝓝 (toWeakSpace ℝ ℝ z)) := by
  have hfix : (Function.fixedPoints (fun x : ℝ ↦ (1 / 2 : ℝ) * x)).Nonempty :=
    ⟨0, by simp [Function.IsFixedPt]⟩
  have hres := inexactAveraged_weak_convergence half_isAveraged hfix
    (x := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (ε := fun _ ↦ (0 : ℝ))
    (fun _ ↦ le_rfl) summable_zero
    (fun n ↦ by simp [pow_succ]; linarith)
  exact hres.1

end InexactSplittingTests
