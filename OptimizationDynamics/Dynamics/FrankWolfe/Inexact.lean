/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: the existing approximate-minimum predicate, constructed compact oracle
families and actual scheduled trajectories, without separate oracle or path predicates.
-/

module

public import OptimizationDynamics.Oracle.ApproxMin
public import OptimizationDynamics.Dynamics.FrankWolfe
public import OptimizationDynamics.Dynamics.FixedPoint.ScheduledIteration
import OptimizationDynamics.Meta.Provenance

/-! # Constructed approximate linear oracles and actual inexact Frank–Wolfe paths -/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- A constructed feasible approximate linear-minimizer family for every nonnegative
tolerance schedule. This differs from [paperlib2026z] by using the existing
`IsApproxMinOn` interface and compact attainment to choose the actual points. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfeInexactOracle (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) : ℕ → C → C :=
  fun n x ↦
    ⟨Classical.choose (IsCompact.exists_isApproxMinOn hC hne
      (D x).continuous.continuousOn (hε n)),
      (Classical.choose_spec (IsCompact.exists_isApproxMinOn hC hne
        (D x).continuous.continuousOn (hε n))).1⟩

/-- The constructed oracle family really meets its tolerance at every time and
feasible query. This differs from [paperlib2026z] by deriving the oracle quality
from compact attainment and retaining feasibility in the state type. -/
@[main_result, cite paperlib2026z (relation := adapted)]
theorem frankWolfeInexactOracle_isApproxMinOn (hC : IsCompact C) (hne : C.Nonempty)
    (D : E → StrongDual ℝ E) (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (n : ℕ) (x : C) :
    IsApproxMinOn (ε n) (D x) C (frankWolfeInexactOracle hC hne D ε hε n x : E) :=
  (Classical.choose_spec (IsCompact.exists_isApproxMinOn hC hne
    (D x).continuous.continuousOn (hε n))).2

/-- An actual feasible scheduled conditional-gradient update. This differs from
[paperlib2026z] by accepting the oracle as a point-valued map on the feasible
state space; approximate optimality is stated with the shared predicate in analysis. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfeInexactStep (hconv : Convex ℝ C) (a : ℕ → C → C)
    (n : ℕ) (x : C) : C :=
  ⟨(1 - frankWolfeStepSize n) • (x : E) + frankWolfeStepSize n • (a n x : E),
    hconv x.2 (a n x).2 (sub_nonneg.mpr (frankWolfeStepSize_le_one n))
      (frankWolfeStepSize_pos n).le (sub_add_cancel 1 _)⟩

/-- The actual path for a scheduled feasible oracle family. This differs from
[paperlib2026z] by constructing the full trajectory with the existing scheduled
iteration constructor. No input trajectory or custom trajectory predicate is needed. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfeInexact (hconv : Convex ℝ C) (a : ℕ → C → C)
    (x₀ : C) : ℕ → C :=
  scheduledIteration (frankWolfeInexactStep hconv a) x₀

/-- The actual inexact path has the supplied feasible initial point. -/
@[simp]
theorem frankWolfeInexact_zero (hconv : Convex ℝ C) (a : ℕ → C → C) (x₀ : C) :
    frankWolfeInexact hconv a x₀ 0 = x₀ := rfl

/-- The constructed inexact path satisfies the shared iteration interface. -/
theorem frankWolfeInexact_isIteration (hconv : Convex ℝ C) (a : ℕ → C → C) (x₀ : C) :
    IsIteration (frankWolfeInexactStep hconv a) x₀ (frankWolfeInexact hconv a x₀) :=
  IsIteration.scheduledIteration _ _

end OptimizationDynamics
