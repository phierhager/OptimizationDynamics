/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Bregman

/-!
# Bregman prox oracles

Given a feasible set `X`, a Bregman regularizer `ψ` with divergence `D`, a center `x ∈ X` and a
dual vector `g`, the *Bregman prox step* is a minimizer over `X` of `u ↦ g u + D(u, x)`.
Mirror descent, mirror-prox and their optimistic variants are all compositions of such steps,
with `g` a multiple of an operator value.

## Main definitions

* `ProxOracle E`: a feasible set, a regularizer, and a prox map whose values are feasible
  minimizers of `g u + D(u, x)`.
* `ProxOracle.FirstOrderOptimal P`: the variational characterization of the prox step,
  `0 ≤ (g + ψ' (prox x g) - ψ' x) (u - prox x g)` for feasible `u`.

## Main results

* `ProxOracle.prox_inequality`: the three-point prox inequality
  `g (prox x g - u) ≤ D(u, x) - D(u, prox x g) - D(prox x g, x)`, the basic estimate behind every
  mirror method ([nemirovski2004], [chen1993]).
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A *Bregman prox oracle*: a feasible set, a regularizer, and a prox map
`prox x g ∈ argmin_{u ∈ feasible} (g u + D(u, x))` for feasible centers `x`. -/
structure ProxOracle (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The feasible set. -/
  feasible : Set E
  /-- The Bregman regularizer defining the proximity term. -/
  regularizer : BregmanRegularizer E
  /-- The prox map `(x, g) ↦ argmin_{u ∈ feasible} (g u + D(u, x))`. -/
  prox : E → StrongDual ℝ E → E
  /-- Prox steps from feasible centers are feasible. -/
  prox_mem : ∀ ⦃x⦄, x ∈ feasible → ∀ g, prox x g ∈ feasible
  /-- Prox steps minimize `u ↦ g u + D(u, x)` over the feasible set. -/
  prox_le : ∀ ⦃x⦄, x ∈ feasible → ∀ g ⦃u⦄, u ∈ feasible →
    g (prox x g) + regularizer.divergence (prox x g) x ≤ g u + regularizer.divergence u x

namespace ProxOracle

variable (P : ProxOracle E)

/-- The prox oracle satisfies the *first-order optimality condition* of its prox steps:
`0 ≤ (g + ψ' (prox x g) - ψ' x) (u - prox x g)` for feasible `x` and `u`. This holds when the
feasible set is convex and the potential is differentiable with the designated gradient. -/
def FirstOrderOptimal : Prop :=
  ∀ ⦃x⦄, x ∈ P.feasible → ∀ g : StrongDual ℝ E, ∀ ⦃u⦄, u ∈ P.feasible →
    0 ≤ (g + P.regularizer.gradient (P.prox x g) - P.regularizer.gradient x) (u - P.prox x g)

/-- **Three-point prox inequality.** If the prox steps satisfy first-order optimality, then
`g (prox x g - u) ≤ D(u, x) - D(u, prox x g) - D(prox x g, x)` for feasible `x` and `u`
([chen1993], [nemirovski2004]). -/
theorem prox_inequality (hP : P.FirstOrderOptimal) {x u : E} (hx : x ∈ P.feasible)
    (hu : u ∈ P.feasible) (g : StrongDual ℝ E) :
    g (P.prox x g - u) ≤
      P.regularizer.divergence u x - P.regularizer.divergence u (P.prox x g) -
        P.regularizer.divergence (P.prox x g) x := by
  set y := P.prox x g
  have hopt := hP hx g hu
  have h3 := P.regularizer.three_point u x y
  simp only [add_sub_assoc, add_apply] at hopt
  have hyu : g (y - u) = -g (u - y) := by rw [← map_neg, neg_sub]
  linarith

end ProxOracle

end OptimizationDynamics
