/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: actual compact-domain linear minimizers and a recursive trajectory, using
the existing continuous dual and ordinary minimum predicates, without an oracle object.
-/

module

public import Mathlib.Analysis.Convex.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-! # Actual Frank–Wolfe steps with constructed linear minimizers -/

@[expose] public section

open Set

namespace OptimizationDynamics

/-- The canonical Frank–Wolfe step size `2/(n+2)` of [paperlib2026z]. -/
@[cite paperlib2026z (relation := exact)]
noncomputable def frankWolfeStepSize (n : ℕ) : ℝ := 2 / ((n : ℝ) + 2)

/-- The first actual update takes the whole segment to the chosen linear minimum. -/
@[simp]
theorem frankWolfeStepSize_zero : frankWolfeStepSize 0 = 1 := by
  norm_num [frankWolfeStepSize]

/-- Every canonical step is positive. -/
theorem frankWolfeStepSize_pos (n : ℕ) : 0 < frankWolfeStepSize n := by
  unfold frankWolfeStepSize
  positivity

/-- Every canonical step is at most one. -/
theorem frankWolfeStepSize_le_one (n : ℕ) : frankWolfeStepSize n ≤ 1 := by
  unfold frankWolfeStepSize
  apply (div_le_one (by positivity)).mpr
  linarith only [Nat.cast_nonneg (α := ℝ) n]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- A constructed linear minimum over a nonempty compact domain. This differs from
[paperlib2026z] by exposing the actual chosen point with the standard `IsMinOn`
interface, without a separate linear-minimization oracle predicate. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfeAtom (hC : IsCompact C) (hne : C.Nonempty)
    (ℓ : StrongDual ℝ E) : E :=
  Classical.choose (hC.exists_isMinOn hne ℓ.continuous.continuousOn)

/-- The constructed linear minimizer belongs to the domain. -/
theorem frankWolfeAtom_mem (hC : IsCompact C) (hne : C.Nonempty) (ℓ : StrongDual ℝ E) :
    frankWolfeAtom hC hne ℓ ∈ C :=
  (Classical.choose_spec (hC.exists_isMinOn hne ℓ.continuous.continuousOn)).1

/-- The constructed point really minimizes the supplied continuous linear functional. -/
theorem frankWolfeAtom_isMinOn (hC : IsCompact C) (hne : C.Nonempty) (ℓ : StrongDual ℝ E) :
    IsMinOn ℓ C (frankWolfeAtom hC hne ℓ) :=
  (Classical.choose_spec (hC.exists_isMinOn hne ℓ.continuous.continuousOn)).2

/-- An actual conditional-gradient step toward the constructed linear minimum.
This differs from [paperlib2026z] by using the shared continuous dual and ordinary
compact-domain minimization, without a supplied oracle or trajectory. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfeStep (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (η : ℝ) (x : E) : E :=
  (1 - η) • x + η • frankWolfeAtom hC hne (D x)

/-- Every segment step toward the constructed atom stays in the convex domain. -/
theorem frankWolfeStep_mem (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (D : E → StrongDual ℝ E) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    {x : E} (hx : x ∈ C) : frankWolfeStep hC hne D η x ∈ C :=
  hconv hx (frankWolfeAtom_mem hC hne (D x))
    (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 _)

/-- The actual canonical Frank–Wolfe path, with each linear minimum constructed on
the compact domain. This differs from [paperlib2026z] by defining the trajectory
recursively rather than requiring a trajectory predicate as input. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfe (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => frankWolfeStep hC hne D (frankWolfeStepSize n) (frankWolfe hC hne D x₀ n)

/-- The path starts at its supplied initial point. -/
@[simp]
theorem frankWolfe_zero (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (x₀ : E) : frankWolfe hC hne D x₀ 0 = x₀ := rfl

/-- Each successor is the actual canonical step. -/
theorem frankWolfe_succ (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (x₀ : E) (n : ℕ) :
    frankWolfe hC hne D x₀ (n + 1) =
      frankWolfeStep hC hne D (frankWolfeStepSize n) (frankWolfe hC hne D x₀ n) := rfl

/-- Convexity makes every actual iterate feasible. No complete or finite-dimensional
ambient space, objective, derivative hypothesis, or supplied oracle is needed. -/
theorem frankWolfe_mem (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (D : E → StrongDual ℝ E) {x₀ : E} (hx₀ : x₀ ∈ C) (n : ℕ) :
    frankWolfe hC hne D x₀ n ∈ C := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    exact hconv ih (frankWolfeAtom_mem hC hne (D (frankWolfe hC hne D x₀ n)))
      (sub_nonneg.mpr (frankWolfeStepSize_le_one n)) (frankWolfeStepSize_pos n).le
      (sub_add_cancel 1 _)

end OptimizationDynamics
