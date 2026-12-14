/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Geometry.Convex.Cone.Dual
public import OptimizationDynamics.VI.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variational inequalities and complementarity

For a cone the test against every point reduces to primal feasibility, dual
feasibility and vanishing pairing. In the nonnegative orthant the latter
condition is coordinatewise complementarity.
-/

public section

open Set Finset

namespace OptimizationDynamics.VI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conic complementarity equivalent of a cone VI, as in [facchinei2004]. -/
@[main_result, cite facchinei2004 "Complementarity as a variational inequality on a cone"
  (relation := generalizes)]
theorem _root_.OptimizationDynamics.coneVI_iff_complementarity (K : PointedCone ℝ E)
    {F : E → StrongDual ℝ E} {x : E} :
    IsVISolution F (K : Set E) x ↔
      x ∈ K ∧ F x ∈ PointedCone.dual (topDualPairing ℝ E).flip (K : Set E) ∧ F x x = 0 := by
  constructor
  · intro hx
    have hl := hx.2 (K.zero_mem)
    have hu := hx.2 (K.add_mem hx.mem hx.mem)
    rw [zero_sub, map_neg] at hl
    rw [add_sub_cancel_right] at hu
    have hz : F x x = 0 := le_antisymm (neg_nonneg.mp hl) hu
    refine ⟨hx.mem, PointedCone.mem_dual.mpr ?_, hz⟩
    intro y hy
    change 0 ≤ F x y
    simpa only [map_sub, hz, sub_zero] using hx.2 hy
  · rintro ⟨hx, hdual, hz⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [map_sub, hz, sub_zero]
    exact PointedCone.mem_dual.mp hdual hy

variable {I : Type*} [Fintype I]

/-- The continuous dual element represented by a finite coordinate vector. -/
noncomputable def coordinateFunctional (y : I → ℝ) : StrongDual ℝ (I → ℝ) :=
  ∑ i, y i • ContinuousLinearMap.proj i

@[simp]
theorem coordinateFunctional_apply (y z : I → ℝ) :
    coordinateFunctional y z = ∑ i, y i * z i := by
  simp only [coordinateFunctional, _root_.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]

/-- A finite orthant VI is equivalent to coordinatewise nonnegative
complementarity, the nonlinear complementarity problem of [facchinei2004]. -/
@[main_result, cite facchinei2004 "Nonlinear complementarity problem on the nonnegative orthant"
  (relation := exact)]
theorem _root_.OptimizationDynamics.orthantVI_iff_complementarity
    {F : (I → ℝ) → I → ℝ} {x : I → ℝ} :
    IsVISolution (fun y ↦ coordinateFunctional (F y)) (Ici 0) x ↔
      0 ≤ x ∧ 0 ≤ F x ∧ ∀ i, x i * F x i = 0 := by
  classical
  let K := PointedCone.positive ℝ (I → ℝ)
  rw [show (Ici (0 : I → ℝ)) = (K : Set (I → ℝ)) from rfl, coneVI_iff_complementarity]
  constructor
  · rintro ⟨hx, hdual, hzero⟩
    have hpos (i : I) : 0 ≤ F x i := by
      have hei : (Pi.single i (1 : ℝ)) ∈ K := by
        change 0 ≤ (Pi.single i (1 : ℝ) : I → ℝ)
        intro j
        simp only [Pi.zero_apply, Pi.single_apply]
        split_ifs <;> norm_num
      have h := PointedCone.mem_dual.mp hdual hei
      change 0 ≤ coordinateFunctional (F x) (Pi.single i 1) at h
      simpa [Pi.single_apply, Finset.sum_ite_eq'] using h
    refine ⟨hx, hpos, fun i ↦ ?_⟩
    have hh := single_le_sum (s := (univ : Finset I)) (f := fun j ↦ F x j * x j)
      (fun j _ ↦ mul_nonneg (hpos j) (hx j)) (mem_univ i)
    simp only [coordinateFunctional_apply] at hzero
    have h := le_antisymm (hh.trans_eq hzero) (mul_nonneg (hpos i) (hx i))
    rwa [mul_comm] at h
  · rintro ⟨hx, hF, hzero⟩
    refine ⟨hx, PointedCone.mem_dual.mpr ?_, ?_⟩
    · intro y hy
      change 0 ≤ coordinateFunctional (F x) y
      rw [coordinateFunctional_apply]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hF i) (hy i)
    · rw [coordinateFunctional_apply]
      exact sum_eq_zero fun i _ ↦ by rw [mul_comm, hzero i]

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (coordinateFunctional coordinateFunctional_apply)

@[deprecated (since := "2026-12-13")]
alias VI.isVISolution_orthant_iff_complementarity :=
  orthantVI_iff_complementarity

@[deprecated (since := "2026-12-13")]
alias isVISolution_orthant_iff_complementarity := orthantVI_iff_complementarity

@[deprecated (since := "2026-12-13")]
alias VI.isVISolution_cone_iff_complementarity := coneVI_iff_complementarity

@[deprecated (since := "2026-12-13")]
alias isVISolution_cone_iff_complementarity := coneVI_iff_complementarity

end OptimizationDynamics
