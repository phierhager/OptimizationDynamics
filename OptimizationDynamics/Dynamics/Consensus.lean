/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Linear consensus on a finite set of agents

Rows of a stochastic matrix act as averaging weights. Column stochasticity
preserves the unweighted average. A uniform positive lower bound on entries
controls contraction of the coordinate range.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {I : Type*} [Fintype I]

/-- The nonnegative rows of `W` each have total mass one. -/
def IsRowStochastic (W : Matrix I I ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ ∀ i, ∑ j, W i j = 1

/-- Both rows and columns are stochastic. -/
def IsDoublyStochastic (W : Matrix I I ℝ) : Prop :=
  IsRowStochastic W ∧ ∀ j, ∑ i, W i j = 1

/-- The next consensus state is obtained by simultaneous row averaging. -/
def consensusStep (W : Matrix I I ℝ) (x : I → ℝ) : I → ℝ :=
  fun i ↦ ∑ j, W i j * x j

/-- Column sums equal to one preserve the sum of coordinates. -/
theorem IsDoublyStochastic.sum_consensusStep {W : Matrix I I ℝ} (hW : IsDoublyStochastic W)
    (x : I → ℝ) : (∑ i, consensusStep W x i) = ∑ i, x i := by
  simp only [consensusStep]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← sum_mul, hW.2 j, one_mul]

variable [Nonempty I]

/-- The width of the smallest interval containing all the coordinates. -/
noncomputable def coordinateRange (x : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty x - univ.inf' univ_nonempty x

/-- **Range contraction.** A positive lower bound on every entry bounds the Dobrushin
    contraction coefficient. This differs from [hajnal1958] by using a single uniform
    lower bound across all rows of one stochastic matrix. -/
@[main_result, cite hajnal1958 "Weak ergodicity and row overlap" (relation := adapted)]
theorem consensusStep_oscillation_bound {W : Matrix I I ℝ} (hW : IsRowStochastic W)
    {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) (x : I → ℝ) :
    coordinateRange (consensusStep W x) ≤ (1 - (Fintype.card I : ℝ) * δ) * coordinateRange x := by
  let M := univ.sup' univ_nonempty x
  let m := univ.inf' univ_nonempty x
  let c := ∑ j, δ * x j
  let q := 1 - (Fintype.card I : ℝ) * δ
  have hw (i : I) : ∑ j, (W i j - δ) = q := by
    simp [q, sum_sub_distrib, hW.2 i, nsmul_eq_mul]
  have heq (i : I) : consensusStep W x i = c + ∑ j, (W i j - δ) * x j := by
    simp [consensusStep, c, sub_mul, sum_sub_distrib]
  have hub (i : I) : consensusStep W x i ≤ c + q * M := by
    rw [heq, ← hw i, sum_mul]
    exact add_le_add_right (sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (le_sup' x (mem_univ j)) (sub_nonneg.mpr (hδ i j))) _
  have hlb (i : I) : c + q * m ≤ consensusStep W x i := by
    rw [heq, ← hw i, sum_mul]
    exact add_le_add_right (sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (inf'_le x (mem_univ j)) (sub_nonneg.mpr (hδ i j))) _
  have hu := sup'_le univ_nonempty (consensusStep W x) (fun i _ ↦ hub i)
  have hl := le_inf' univ_nonempty (consensusStep W x) (fun i _ ↦ hlb i)
  change _ - _ ≤ q * (M - m)
  exact (sub_le_sub hu hl).trans_eq (by ring)

/-- The uniform entry bound cannot exceed the reciprocal of the number of agents. -/
theorem card_mul_le_one_of_isRowStochastic {W : Matrix I I ℝ} (hW : IsRowStochastic W)
    {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) : (Fintype.card I : ℝ) * δ ≤ 1 := by
  let i : I := Classical.choice inferInstance
  simpa [nsmul_eq_mul, hW.2 i] using sum_le_sum (s := (univ : Finset I)) (fun j _ ↦ hδ i j)

alias dobrushin_oscillationContraction := consensusStep_oscillation_bound

@[deprecated (since := "2026-12-13")]
alias coordinateRange_consensusStep_le := OptimizationDynamics.consensusStep_oscillation_bound

alias dobrushin_oscillationBound := OptimizationDynamics.consensusStep_oscillation_bound

end OptimizationDynamics
