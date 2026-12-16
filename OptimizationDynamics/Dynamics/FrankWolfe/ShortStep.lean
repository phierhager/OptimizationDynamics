/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FrankWolfe/LineSearch.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026a]).
Changes: constructed compact linear minima, standard continuous duals, nonnegative
smoothness parameters and actual ordinary function iteration on feasible points.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe
public import OptimizationDynamics.Dynamics.FixedPoint.Iteration
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-! # Actual short-step Frank–Wolfe updates and paths -/

@[expose] public section

open Set Function

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- The short-step parameter using the actual constructed compact linear minimum.
This differs from [paperlib2026a] by using the shared continuous dual on a real
normed space and a nonnegative smoothness parameter. At `L = 0` this formula is zero. -/
@[cite paperlib2026a (relation := adapted)]
noncomputable def frankWolfeShortStepSize (hC : IsCompact C) (hne : C.Nonempty)
    (L : NNReal) (D : E → StrongDual ℝ E) (x : C) : ℝ :=
  min 1 (D x ((x : E) - frankWolfeAtom hC hne (D x)) /
    ((L : ℝ) * ‖(x : E) - frankWolfeAtom hC hne (D x)‖ ^ 2))

/-- The actual short-step parameter always belongs to the feasible segment. -/
theorem frankWolfeShortStepSize_mem (hC : IsCompact C) (hne : C.Nonempty)
    (L : NNReal) (D : E → StrongDual ℝ E) (x : C) :
    frankWolfeShortStepSize hC hne L D x ∈ Icc (0 : ℝ) 1 := by
  have hmin : D x (frankWolfeAtom hC hne (D x)) ≤ D x x :=
    isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne (D x)) x x.2
  have hgap : 0 ≤ D x ((x : E) - frankWolfeAtom hC hne (D x)) := by
    rw [map_sub]
    exact sub_nonneg.mpr hmin
  exact ⟨le_min zero_le_one (div_nonneg hgap (by positivity)), min_le_left _ _⟩

/-- At zero smoothness the standard quotient formula gives a zero step. -/
@[simp]
theorem frankWolfeShortStepSize_zero (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (x : C) : frankWolfeShortStepSize hC hne 0 D x = 0 := by
  simp [frankWolfeShortStepSize]

/-- An actual feasible short-step update. This differs from [paperlib2026a] by
constructing the linear minimum and retaining feasibility in the state type,
without a supplied linear-minimization oracle. -/
@[cite paperlib2026a (relation := adapted)]
noncomputable def frankWolfeShortStep (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (L : NNReal) (D : E → StrongDual ℝ E) (x : C) : C :=
  ⟨frankWolfeStep hC hne D (frankWolfeShortStepSize hC hne L D x) x,
    frankWolfeStep_mem hC hne hconv D (frankWolfeShortStepSize_mem hC hne L D x) x.2⟩

/-- The actual short-step trajectory. This differs from [paperlib2026a] by using
ordinary function iteration of the constructed feasible update, without an input path
or trajectory predicate. The definition allows `L = 0`, where the path is stationary. -/
@[cite paperlib2026a (relation := adapted)]
noncomputable def frankWolfeShortStepIterate (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (L : NNReal) (D : E → StrongDual ℝ E) (x₀ : C) : ℕ → C :=
  fun n ↦ (frankWolfeShortStep hC hne hconv L D)^[n] x₀

/-- The path has its supplied feasible initial point. -/
@[simp]
theorem frankWolfeShortStepIterate_zero (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (L : NNReal) (D : E → StrongDual ℝ E) (x₀ : C) :
    frankWolfeShortStepIterate hC hne hconv L D x₀ 0 = x₀ := rfl

/-- The actual short-step path satisfies the existing iteration interface. -/
theorem frankWolfeShortStepIterate_isIteration (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (L : NNReal) (D : E → StrongDual ℝ E) (x₀ : C) :
    IsIteration (fun _ ↦ frankWolfeShortStep hC hne hconv L D) x₀
      (frankWolfeShortStepIterate hC hne hconv L D x₀) :=
  IsIteration.iterate _ _

/-- The zero-smoothness update leaves its actual point unchanged. -/
@[simp]
theorem frankWolfeShortStep_zero (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (D : E → StrongDual ℝ E) (x : C) :
    frankWolfeShortStep hC hne hconv 0 D x = x := by
  apply Subtype.ext
  change frankWolfeStep hC hne D (frankWolfeShortStepSize hC hne 0 D x) x = (x : E)
  simp [frankWolfeStep]

/-- At `L = 0` the actual path is stationary, so convergence rates must guard
against this boundary case rather than infer convergence from the definition. -/
theorem frankWolfeShortStepIterate_zero_smoothness (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (D : E → StrongDual ℝ E) (x₀ : C) (n : ℕ) :
    frankWolfeShortStepIterate hC hne hconv 0 D x₀ n = x₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(frankWolfeShortStepIterate_isIteration hC hne hconv 0 D x₀).succ, ih,
      frankWolfeShortStep_zero]

end OptimizationDynamics
