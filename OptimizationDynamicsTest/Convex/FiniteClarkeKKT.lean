/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeConstraints
import OptimizationDynamics.VI.KKT.Local
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Constructed finite-family multipliers and empty constraints

Two active linear constraints share a descent direction. A strictly inactive branch has
the opposite directional sign and must receive zero multiplier. The constructed active
multipliers satisfy their actual stationarity relation. The smooth bridge produces the
existing KKT system, and a genuinely empty constraint type needs no qualification witness.
-/

noncomputable section

open Filter Set Topology
open scoped Pointwise NNReal
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.FiniteClarkeKKT

private def slope (i : Fin 3) : ℝ := if i = 1 then 2 else if i = 2 then -100 else 1
private def offset (i : Fin 3) : ℝ := if i = 2 then -1 else 0
private def branch (i : Fin 3) (x : ℝ) : ℝ := slope i * x + offset i
private def grad (i : Fin 3) : ℝ →L[ℝ] ℝ := slope i • ContinuousLinearMap.id ℝ ℝ

private lemma branch_strict (i : Fin 3) : HasStrictFDerivAt (branch i) (grad i) 0 := by
  exact (grad i).hasStrictFDerivAt.add_const (offset i)

private lemma feasible : ∀ i : Fin 3, branch i 0 ≤ 0 := by
  intro i
  fin_cases i <;> norm_num [branch, slope, offset]

private lemma local_minimum : IsLocalMinOn (fun x : ℝ ↦ -x)
    (univ ∩ {y : ℝ | ∀ i : Fin 3, branch i y ≤ 0}) 0 := by
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y ≤ 0 := by simpa [branch, slope, offset] using hy.2 0
  change -(0 : ℝ) ≤ -y
  linarith

private lemma tangent_minus_one :
    (-1 : ℝ) ∈ distClarkeTangentCone (univ : Set ℝ) 0 := by
  simpa using sub_mem_distClarkeTangentCone_of_convex convex_univ
    (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))

private lemma active_descent (i : Fin 3) (hi : branch i 0 = 0) :
    clarkeDirDeriv (branch i) 0 (-1) < 0 := by
  rw [(branch_strict i).clarkeDirDeriv_eq]
  fin_cases i
  · norm_num [grad, slope]
  · norm_num [grad, slope]
  · norm_num [branch, slope, offset] at hi

-- The inactive branch increases along the common active descent direction.
example : clarkeDirDeriv (branch 2) 0 (-1) = (100 : EReal) := by
  rw [(branch_strict 2).clarkeDirDeriv_eq]
  norm_num [grad, slope]
  rfl

example : clarkeDirDeriv
    (fun y : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ branch i y)
    0 (-1) < 0 := by
  apply clarkeDirDeriv_finset_sup'_lt_of_active Finset.univ_nonempty
    (fun i _ ↦ (branch_strict i).isLocallyLipschitzAt)
  intro i _ hi
  have hmax : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ branch j 0) = 0 := by
    apply le_antisymm (Finset.sup'_le _ _ (fun j _ ↦ feasible j))
    calc
      0 = branch 0 0 := by norm_num [branch, slope, offset]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 3 ↦ branch j 0) :=
        Finset.le_sup' (fun j : Fin 3 ↦ branch j 0) (Finset.mem_univ (0 : Fin 3))
  exact active_descent i (hi.trans hmax)

-- These are multipliers obtained from the theorem, with their values constrained afterwards.
example : ∃ μ : Fin 3 → ℝ, (∀ i, 0 ≤ μ i) ∧ μ 0 + 2 * μ 1 = 1 ∧ μ 2 = 0 := by
  let L : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  obtain ⟨ξ, hξ, ν, hν, μ, z, hz, hμ, hcomp, hstat⟩ :=
    exists_clarke_kkt_finset_of_isLocalMinOn Finset.univ (mem_univ (0 : ℝ))
      (fun i _ ↦ feasible i) L.hasStrictFDerivAt.isLocallyLipschitzAt
      (fun i _ ↦ (branch_strict i).isLocallyLipschitzAt)
      (by
        change IsLocalMinOn (fun x : ℝ ↦ -x)
          (univ ∩ {y : ℝ | ∀ i ∈ (Finset.univ : Finset (Fin 3)), branch i y ≤ 0}) 0
        simpa using local_minimum) (by
        intro _
        exact ⟨-1, tangent_minus_one, fun i _ hi ↦ active_descent i hi⟩)
  have hξeq : ξ = L := by
    rwa [L.hasStrictFDerivAt.clarkeSubdiff_eq_singleton, mem_singleton_iff] at hξ
  have hzi (i : Fin 3) : z i = grad i := by
    have hi := hz i (Finset.mem_univ i)
    rwa [(branch_strict i).clarkeSubdiff_eq_singleton, mem_singleton_iff] at hi
  have hν1 : ν 1 = 0 := by
    rw [mem_dualClarkeNormalCone_iff_of_convex convex_univ (mem_univ (0 : ℝ))] at hν
    have hp := hν 1 (mem_univ _)
    have hm := hν (-1) (mem_univ _)
    simp only [sub_zero, map_neg] at hp hm
    linarith
  have hμ2 : μ 2 = 0 := by
    have h := hcomp 2 (Finset.mem_univ 2)
    norm_num [branch, slope, offset] at h
    linarith
  refine ⟨μ, fun i ↦ hμ i (Finset.mem_univ i), ?_, hμ2⟩
  have heval := DFunLike.congr_fun hstat 1
  norm_num [Fin.sum_univ_succ, add_apply, smul_apply, hξeq, hzi, L, grad, slope,
    hν1, hμ2] at heval
  linarith

-- The smooth construction targets the existing KKT predicate on the original base set.
example : ∃ μ : Fin 3 → ℝ,
    OptimizationDynamics.IsInequalityKKT univ (fun x : ℝ ↦ -x) branch 0 μ := by
  let L : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  apply OptimizationDynamics.VI.exists_isInequalityKKT_of_isLocalMinOn_of_active_descent
    convex_univ (mem_univ (0 : ℝ)) feasible (f' := L) L.hasStrictFDerivAt branch_strict
    local_minimum
  intro _
  refine ⟨-1, distClarkeTangentCone_subset_posTangentConeAt _ _ tangent_minus_one, ?_⟩
  intro i hi
  have h := active_descent i hi
  rw [(branch_strict i).clarkeDirDeriv_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
  exact h

-- An empty constraint type works for a nonsmooth objective on any real seminormed space.
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ ξ ∈ clarkeSubdiff (fun x : E ↦ ‖x‖) 0,
      ∃ ν ∈ dualClarkeNormalCone (univ : Set E) 0, ξ + ν = 0 := by
  let g : Fin 0 → E → ℝ := Fin.elim0
  have hmin : IsLocalMinOn (fun x : E ↦ ‖x‖)
      (univ ∩ {y | ∀ i ∈ (Finset.univ : Finset (Fin 0)), g i y ≤ 0}) 0 := by
    rw [IsLocalMinOn, IsMinFilter]
    exact Eventually.of_forall fun y ↦ by simp
  obtain ⟨ξ, hξ, ν, hν, μ, z, _, _, _, hstat⟩ :=
    exists_clarke_kkt_finset_of_isLocalMinOn Finset.univ (mem_univ (0 : E))
      (fun i _ ↦ Fin.elim0 i) (isLocallyLipschitzWithAt_norm (0 : E)).isLocallyLipschitzAt
      (fun i _ ↦ Fin.elim0 i) hmin (by simp)
  exact ⟨ξ, hξ, ν, hν, by simpa using hstat⟩

end OptimizationDynamicsTest.FiniteClarkeKKT
