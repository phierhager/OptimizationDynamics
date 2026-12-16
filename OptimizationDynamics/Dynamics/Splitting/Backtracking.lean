/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Accepted proximal-gradient backtracking updates

The proximal fiber is the existing effective-domain minimizer set. Acceptance retains the
extended-real objective values; it does not replace an infinite initial value by zero.
-/

@[expose] public section

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An accepted geometric-grid proximal-gradient update. The parameter is `ρ^j * initial`.
This differs from [paperlib2026q] by using the existing effective-domain `proximalPoints`
and recording the accepted point and its extended-real Armijo inequality together. -/
@[cite paperlib2026q (relation := adapted)]
def IsProximalGradientBacktrackingUpdate (h : H → ℝ) (F : H → H) (g : H → EReal)
    (δ ρ initial : ℝ) (x : H) (j : ℕ) (y : H) : Prop :=
  y ∈ Prox.proximalPoints (ρ ^ j * initial) (fun z ↦ (g z).toReal) {z | g z ≠ ⊤}
      (x - (ρ ^ j * initial) • F x) ∧
    (h y : EReal) + g y +
      ((δ / (2 * (ρ ^ j * initial)) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ (h x : EReal) + g x

end OptimizationDynamics.Splitting
