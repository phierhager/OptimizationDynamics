/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FrankWolfe/LineSearch.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026a]).
Changes: constructed linear minima and segment minima, actual subtype-valued
iterations, shared continuous duals and ordinary IsMinOn, without oracle/path predicates.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe
public import OptimizationDynamics.Dynamics.FixedPoint.Iteration
import OptimizationDynamics.Meta.Provenance

/-! # Constructed exact segment line search and actual Frank–Wolfe paths -/

@[expose] public section

open Set Function

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ}

/-- Compactness constructs an objective-minimizing parameter on every actual feasible
segment. This differs from [paperlib2026a] by using the constructed continuous-dual
linear minimum and ordinary normed-space continuity on the domain. -/
@[cite paperlib2026a (relation := adapted)]
theorem frankWolfeLineSearch_parameter_exists (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C) :
    ∃ η ∈ Icc (0 : ℝ) 1,
      IsMinOn (fun η ↦ f (frankWolfeStep hC hne D η x)) (Icc 0 1) η := by
  have hmaps : MapsTo (fun η ↦ frankWolfeStep hC hne D η x) (Icc (0 : ℝ) 1) C :=
    fun _ hη ↦ frankWolfeStep_mem hC hne hconv D hη x.2
  have hcont : Continuous (fun η : ℝ ↦ frankWolfeStep hC hne D η x) := by
    unfold frankWolfeStep
    fun_prop
  exact isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (hf.comp hcont.continuousOn hmaps)

/-- A constructed exact segment-minimizing step size. This differs from
[paperlib2026a] by choosing the parameter for the shared constructed linear minimum,
using only continuity on the compact convex domain in a real normed space. -/
@[cite paperlib2026a (relation := adapted)]
noncomputable def frankWolfeLineSearchStepSize (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C) : ℝ :=
  Classical.choose (frankWolfeLineSearch_parameter_exists hC hne hconv hf D x)

/-- The constructed line-search parameter belongs to the feasible segment. -/
theorem frankWolfeLineSearchStepSize_mem (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C) :
    frankWolfeLineSearchStepSize hC hne hconv hf D x ∈ Icc (0 : ℝ) 1 :=
  (Classical.choose_spec (frankWolfeLineSearch_parameter_exists hC hne hconv hf D x)).1

/-- The constructed parameter actually minimizes the objective along the segment. -/
theorem frankWolfeLineSearchStepSize_isMinOn (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C) :
    IsMinOn (fun η ↦ f (frankWolfeStep hC hne D η x)) (Icc 0 1)
      (frankWolfeLineSearchStepSize hC hne hconv hf D x) :=
  (Classical.choose_spec (frankWolfeLineSearch_parameter_exists hC hne hconv hf D x)).2

/-- An actual feasible exact-line-search update. This differs from [paperlib2026a]
by constructing both minimizing subproblems and returning a feasible point, without a
supplied oracle or a line-search trajectory predicate. -/
@[cite paperlib2026a (relation := adapted)]
noncomputable def frankWolfeLineSearchStep (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C) : C :=
  ⟨frankWolfeStep hC hne D (frankWolfeLineSearchStepSize hC hne hconv hf D x) x,
    frankWolfeStep_mem hC hne hconv D (frankWolfeLineSearchStepSize_mem hC hne hconv hf D x)
      x.2⟩

/-- The actual exact-line-search Frank–Wolfe path. This differs from [paperlib2026a]
by using ordinary function iteration of the constructed feasible update, without an
input path. Objective convexity, differentiability and smoothness are not needed for
this construction, and the ambient real normed space need not be complete. -/
@[cite paperlib2026a (relation := adapted)]
noncomputable def frankWolfeLineSearch (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x₀ : C) : ℕ → C :=
  fun n ↦ (frankWolfeLineSearchStep hC hne hconv hf D)^[n] x₀

/-- The constructed path has the supplied feasible initial point. -/
@[simp]
theorem frankWolfeLineSearch_zero (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x₀ : C) :
    frankWolfeLineSearch hC hne hconv hf D x₀ 0 = x₀ := rfl

/-- The actual path satisfies the existing iteration interface. -/
theorem frankWolfeLineSearch_isIteration (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x₀ : C) :
    IsIteration (fun _ ↦ frankWolfeLineSearchStep hC hne hconv hf D) x₀
      (frankWolfeLineSearch hC hne hconv hf D x₀) :=
  IsIteration.iterate _ _

/-- A constructed line-search update does at least as well as any feasible segment step. -/
theorem frankWolfeLineSearchStep_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeLineSearchStep hC hne hconv hf D x) ≤ f (frankWolfeStep hC hne D η x) :=
  isMinOn_iff.mp (frankWolfeLineSearchStepSize_isMinOn hC hne hconv hf D x) η hη

/-- The actual line-search update cannot increase the objective. -/
theorem frankWolfeLineSearchStep_objective_le_self (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hf : ContinuousOn f C) (D : E → StrongDual ℝ E) (x : C) :
    f (frankWolfeLineSearchStep hC hne hconv hf D x) ≤ f x := by
  simpa [frankWolfeStep] using frankWolfeLineSearchStep_objective_le hC hne hconv hf D x
    (left_mem_Icc.mpr zero_le_one)

end OptimizationDynamics
