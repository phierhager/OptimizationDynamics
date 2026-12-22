/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.VI.VariationalNormals
import OptimizationDynamics.Prox.FrechetConvex
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regular subgradients, domain boundaries, and nonconvex limiting normals

Nonclosed feasible sets distinguish regular and limiting normals outside their domain.
An extended-real indicator has a one-sided boundary gradient and an empty exterior value.
Coordinate axes give explicit limiting normals whose midpoint is excluded. The concave
cusp separates regular and Clarke gradients, including under a smooth perturbation.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal InnerProductSpace
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.VariationalGeometry

-- Infinite base values give empty regular subdifferentials; toReal must not invent a value.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    frechetSubdiff (fun _ : E ↦ (⊤ : EReal)) x = ∅ ∧
      frechetSubdiff (fun _ : E ↦ (⊥ : EReal)) x = ∅ :=
  ⟨frechetSubdiff_of_eq_top rfl, frechetSubdiff_of_eq_bot rfl⟩

-- The limit of feasible regular normals may lie at an infeasible boundary of a nonclosed set.
example : frechetNormalCone (Ioi (0 : ℝ)) 0 = ∅ ∧
    (0 : ℝ →L[ℝ] ℝ) ∈ limitingNormalCone (Ioi (0 : ℝ)) 0 := by
  refine ⟨frechetNormalCone_of_notMem (by simp), ?_⟩
  refine ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ 0,
    fun n ↦ zero_mem_frechetNormalCone_iff.mpr ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

-- Constrained smooth optimality has the correct outward-normal sign at the boundary.
example : -(ContinuousLinearMap.id ℝ ℝ) ∈ frechetNormalCone (Ici (0 : ℝ)) 0 ∧
    ContinuousLinearMap.id ℝ ℝ ∉ frechetNormalCone (Ici (0 : ℝ)) 0 := by
  have hmin : IsLocalMinOn (fun x : ℝ ↦ x) (Ici (0 : ℝ)) 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ))] with x hx
    exact hx
  refine ⟨neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (by simp) hmin
    (hasFDerivAt_id 0), ?_⟩
  intro hpos
  have h := (mem_frechetNormalCone_iff_of_convex (convex_Ici 0) (by simp)).mp hpos 1 (by simp)
  norm_num at h

open Classical in
-- A nonsmooth indicator's boundary subgradients agree with the existing convex graph.
example (v : ℝ) : innerSL ℝ v ∈ frechetSubdiff
      (fun y : ℝ ↦ if y ∈ Ici (0 : ℝ) then (0 : EReal) else ⊤) 0 ↔ v ≤ 0 := by
  have hb := OptimizationDynamics.Prox.mem_subdifferentialOn_iff_mem_frechetSubdiff
    (v := v) (x := (0 : ℝ)) (convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ)))
  simp only [EReal.coe_zero] at hb
  have hgraph : v ∈ OptimizationDynamics.subdifferentialOn (fun _ ↦ (0 : ℝ))
      (Ici (0 : ℝ)) 0 ↔ v ≤ 0 := by
    constructor
    · intro h
      have h1 := h.2 1 (by simp)
      simpa using h1
    · intro hv
      refine ⟨by simp, fun y hy ↦ ?_⟩
      simpa [mul_comm] using mul_nonpos_of_nonpos_of_nonneg hv hy
  convert! hb.symm.trans hgraph using 1

open Classical in
-- Outside its effective domain, the same objective has no fictitious regular subgradient.
example : frechetSubdiff
    (fun y : ℝ ↦ if y ∈ Ici (0 : ℝ) then (0 : EReal) else ⊤) (-1) = ∅ :=
  frechetSubdiff_of_eq_top (by norm_num)

-- The closed coordinate axes have nonzero limiting normals but only the zero regular normal.
example : frechetNormalCone coordAxesSet 0 = {0} ∧
    ¬ IsNormallyRegularAt coordAxesSet 0 ∧
    PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 ∈ limitingNormalCone coordAxesSet 0 ∧
    ((1 / 2 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 +
      (1 / 2 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) ∉
        limitingNormalCone coordAxesSet 0 := by
  refine ⟨frechetNormalCone_coordAxesSet_zero, not_isNormallyRegularAt_coordAxesSet_zero,
    mem_limitingNormalCone_coordAxesSet_zero_iff.mpr (Or.inr (by simp)), ?_⟩
  rw [mem_limitingNormalCone_coordAxesSet_zero_iff]
  norm_num

-- Regular-to-Clarke inclusion can be strict even at a locally Lipschitz point.
example : frechetSubdiff (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) 0 = ∅ ∧
    (0 : ℝ →L[ℝ] ℝ) ∈ clarkeSubdiff (fun x : ℝ ↦ -|x|) 0 := by
  refine ⟨frechetSubdiff_neg_abs_zero, ?_⟩
  rw [clarkeSubdiff_neg_abs_zero]
  norm_num

-- Adding a smooth quadratic with zero derivative preserves the cusp's empty regular gradient.
example : frechetSubdiff (fun x : ℝ ↦ ((-|x| : ℝ) : EReal) + (x ^ 2 : ℝ)) 0 = ∅ := by
  have hd : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    convert! ((hasStrictDerivAt_id (0 : ℝ)).pow 2).hasStrictFDerivAt.hasFDerivAt using 1
    simp
  apply eq_empty_iff_forall_notMem.mpr
  intro ξ hξ
  have h := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hd).mp hξ
  rw [sub_zero, frechetSubdiff_neg_abs_zero] at h
  exact h

end OptimizationDynamicsTest.VariationalGeometry
