/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/Optimization/FirstOrder/AlternatingMinimization/Basic.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026r]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: one exact update on the shared product trajectory using canonical IsMinOn.
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.Real.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Exact two-block coordinate minimization

Both coordinates globally minimize their objective slice, with the second using the
new first coordinate. The minimum predicates are the existing `IsMinOn`.
-/

@[expose] public section

namespace OptimizationDynamics

/-- An actual two-block exact minimization update. No optimizer or correspondence object
is redefined. This differs from [paperlib2026r] by recording one transition in the shared
product trajectory, using the existing `IsMinOn` for both full coordinate domains. -/
@[cite paperlib2026r (relation := adapted)]
def IsBlockCoordinateUpdate {E F : Type*} (Q : E × F → ℝ) (p q : E × F) : Prop :=
  IsMinOn (fun u ↦ Q (u, p.2)) Set.univ q.1 ∧
    IsMinOn (fun v ↦ Q (q.1, v)) Set.univ q.2

end OptimizationDynamics
