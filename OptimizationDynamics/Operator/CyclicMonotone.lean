/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from ConvexAnalysis/CyclicMonotone.lean in math-convex-analysis,
commit 2b5509fe205cf49a95efe7923a92336dd9cae091 (see [schilly2026b]).
Changes: existing operator and real-valued effective-domain subdifferential APIs,
argument order, imports, namespaces, Lean/mathlib v4.34.1, and provenance annotations.
-/

module

public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Cyclic monotonicity of operator graphs

The definitions use the existing set-valued operator graph and subdifferential interfaces.
Summing subgradient inequalities around a finite cycle gives cyclic monotonicity without
convexity, closedness, completeness, or nonemptiness assumptions on the function's domain.
The cycle and chain arguments are adapted from [schilly2026b].
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : SetValuedOperator H} {n m : ℕ}

/-- Nonpositive subgradient sum on every cycle of length `n`, closed by `finRotate n`. -/
def IsNCyclicallyMonotone (A : SetValuedOperator H) (n : ℕ) : Prop :=
  ∀ ⦃x u : Fin n → H⦄, (∀ i, u i ∈ A (x i)) →
    ∑ i, ⟪x (finRotate n i) - x i, u i⟫_ℝ ≤ 0

/-- Cyclic monotonicity means cyclic monotonicity of every finite length. -/
def IsCyclicallyMonotone (A : SetValuedOperator H) : Prop :=
  ∀ n, A.IsNCyclicallyMonotone n

/-- A cyclically monotone graph with no proper cyclically monotone extension. -/
def IsMaximallyCyclicallyMonotone (A : SetValuedOperator H) : Prop :=
  A.IsCyclicallyMonotone ∧ ∀ ⦃B : SetValuedOperator H⦄,
    A ≤ B → B.IsCyclicallyMonotone → B ≤ A

/-- The empty cyclic sum is zero. -/
@[simp]
theorem isNCyclicallyMonotone_zero (A : SetValuedOperator H) :
    A.IsNCyclicallyMonotone 0 := fun _ _ _ ↦ by simp

/-- A one-point cyclic sum is zero. -/
@[simp]
theorem isNCyclicallyMonotone_one (A : SetValuedOperator H) :
    A.IsNCyclicallyMonotone 1 := fun _ _ _ ↦ by simp

/-- A subgraph inherits cyclic monotonicity of a fixed length. -/
theorem IsNCyclicallyMonotone.mono (hB : B.IsNCyclicallyMonotone n) (hAB : A ≤ B) :
    A.IsNCyclicallyMonotone n := fun _ _ hu ↦ hB fun i ↦ hAB _ (hu i)

/-- A subgraph inherits cyclic monotonicity. -/
theorem IsCyclicallyMonotone.mono (hB : B.IsCyclicallyMonotone) (hAB : A ≤ B) :
    A.IsCyclicallyMonotone := fun n ↦ (hB n).mono hAB

/-- Cycles of length two give exactly the existing graph monotonicity predicate. -/
@[main_result, folklore]
theorem isNCyclicallyMonotone_two_iff : A.IsNCyclicallyMonotone 2 ↔ A.IsMonotone := by
  have h1 : finRotate 2 0 = 1 := rfl
  have h2 : finRotate 2 1 = 0 := rfl
  constructor
  · intro hA x y u v hu hv
    have h := @hA ![x, y] ![u, v] fun i ↦ by fin_cases i <;> simpa
    simp only [Fin.sum_univ_two, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← neg_sub x y, inner_neg_left] at h
    rw [inner_sub_left, real_inner_comm (x - y) u, real_inner_comm (x - y) v]
    linarith
  · intro hA x u hu
    have h := hA (hu 0) (hu 1)
    simp only [Fin.sum_univ_two, h1, h2]
    rw [← neg_sub (x 0) (x 1), inner_neg_left]
    rw [inner_sub_left, real_inner_comm (x 0 - x 1) (u 0),
      real_inner_comm (x 0 - x 1) (u 1)] at h
    linarith

/-- A cyclically monotone graph is monotone. -/
theorem IsCyclicallyMonotone.isMonotone (hA : A.IsCyclicallyMonotone) : A.IsMonotone :=
  isNCyclicallyMonotone_two_iff.mp (hA 2)

/-- A maximal monotone graph that is cyclically monotone is maximally cyclically monotone. -/
theorem IsMaximallyMonotone.isMaximallyCyclicallyMonotone (hA : A.IsMaximallyMonotone)
    (hc : A.IsCyclicallyMonotone) : A.IsMaximallyCyclicallyMonotone :=
  ⟨hc, fun _ hAB hB ↦ hA.2 hAB hB.isMonotone⟩

/-- Every subdifferential is cyclically monotone, even when its effective domain is empty
and its objective is neither convex nor lower semicontinuous. -/
@[main_result, folklore]
theorem isCyclicallyMonotone_subdifferentialOn (f : H → ℝ) (s : Set H) :
    (subdifferentialOn f s).IsCyclicallyMonotone := by
  intro n x u hu
  have hle : ∀ i, f (x i) + ⟪x (finRotate n i) - x i, u i⟫_ℝ ≤
      f (x (finRotate n i)) := fun i ↦ by
    rw [real_inner_comm]
    exact (hu i).2 _ (hu (finRotate n i)).1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) fun i ↦ f (x i)] at hsum
  linarith

end OptimizationDynamics.SetValuedOperator
