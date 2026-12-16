/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Two-block proximal alternating minimization

Each block minimizes the full extended-real objective slice plus its own quadratic
penalty. The second minimization uses the newly computed first coordinate.
-/

@[expose] public section

namespace OptimizationDynamics.Splitting

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- An actual two-block proximal alternating update of the full objective. Both fibers
are the existing effective-domain `proximalPoints`; the second slice uses the new first
coordinate. This differs from [attouch2010] by keeping the extended-real objective and
its effective-domain minimizer representation explicit on normed groups. -/
@[cite attouch2010 (relation := adapted)]
def IsProximalAlternatingUpdate (φ : E × F → EReal) (α β : ℝ) (p q : E × F) : Prop :=
  q.1 ∈ Prox.proximalPoints α (fun x ↦ (φ (x, p.2)).toReal) {x | φ (x, p.2) ≠ ⊤} p.1 ∧
    q.2 ∈ Prox.proximalPoints β (fun y ↦ (φ (q.1, y)).toReal) {y | φ (q.1, y) ≠ ⊤} p.2

end OptimizationDynamics.Splitting
