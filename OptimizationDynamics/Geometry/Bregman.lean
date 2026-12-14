/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bregman divergences

A *Bregman regularizer* on a real normed space `E` is a potential `ψ : E → ℝ` together with a
designated gradient `ψ' : E → StrongDual ℝ E` satisfying the gradient inequality
`ψ y + ψ' y (x - y) ≤ ψ x`. Its *Bregman divergence* is
`D(x, y) = ψ x - ψ y - ψ' y (x - y) ≥ 0`, introduced in [bregman1967].

The gradient is part of the data, so that nondifferentiable potentials with a chosen subgradient
selection are covered and no differentiability theory is needed to state the algebra of mirror
methods.

## Main definitions

* `BregmanRegularizer E`: potential, gradient and gradient inequality.
* `BregmanRegularizer.divergence ψ x y`: the Bregman divergence `D(x, y)`.
* `BregmanRegularizer.euclidean`: `ψ x = ‖x‖² / 2` on an inner product space, whose divergence is
  `‖x - y‖² / 2`.
* `BregmanRegularizer.CoercivePowerOn ψ s a p`: `a ‖x - y‖ ^ p ≤ D(x, y)` on `s`.

## Main results

* `BregmanRegularizer.three_point`: the three-point identity
  `(ψ' y - ψ' x) (u - y) = D(u, x) - D(u, y) - D(y, x)` of [chen1993].
* `BregmanRegularizer.divergence_add_divergence_swap`:
  `D(x, y) + D(y, x) = (ψ' x - ψ' y) (x - y)`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics

/-- A *Bregman regularizer* on `E`: a potential with a designated gradient satisfying the
gradient inequality `ψ y + ψ' y (x - y) ≤ ψ x` for all `x y`. -/
structure BregmanRegularizer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The potential (distance-generating function). -/
  potential : E → ℝ
  /-- The designated gradient of the potential. -/
  gradient : E → StrongDual ℝ E
  /-- The gradient inequality: the potential lies above its linearizations. -/
  divergence_nonneg' : ∀ x y, 0 ≤ potential x - potential y - gradient y (x - y)

namespace BregmanRegularizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : BregmanRegularizer E)

/-- The *Bregman divergence* `D(x, y) = ψ x - ψ y - ψ' y (x - y)`. -/
def divergence (x y : E) : ℝ :=
  ψ.potential x - ψ.potential y - ψ.gradient y (x - y)

@[simp]
theorem divergence_self (x : E) : ψ.divergence x x = 0 := by
  simp [divergence]

theorem divergence_nonneg (x y : E) : 0 ≤ ψ.divergence x y :=
  ψ.divergence_nonneg' x y

/-- The *three-point identity* of [chen1993]:
`(ψ' y - ψ' x) (u - y) = D(u, x) - D(u, y) - D(y, x)`. -/
theorem three_point (u x y : E) :
    (ψ.gradient y - ψ.gradient x) (u - y) =
      ψ.divergence u x - ψ.divergence u y - ψ.divergence y x := by
  simp only [divergence, sub_apply, map_sub]
  abel

/-- The symmetrized divergence is the gradient increment paired with the primal increment. -/
theorem divergence_add_divergence_swap (x y : E) :
    ψ.divergence x y + ψ.divergence y x = (ψ.gradient x - ψ.gradient y) (x - y) := by
  simp only [divergence, sub_apply, map_sub]
  ring

/-- `ψ` is *`(a, p)`-coercive* on `s`: `a ‖x - y‖ ^ p ≤ D(x, y)` for all `x y ∈ s`. For `p = 2`
this is `a`-strong convexity relative to the norm; `p > 2` covers uniformly convex geometries
such as `ℓ^p`, `p > 2`. -/
def CoercivePowerOn (s : Set E) (a p : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → a * ‖x - y‖ ^ p ≤ ψ.divergence x y

/-! ### The Euclidean regularizer -/

section Euclidean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *Euclidean regularizer* `ψ x = ‖x‖² / 2` with gradient `x ↦ ⟪x, ·⟫`. -/
noncomputable def euclidean (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    BregmanRegularizer H where
  potential x := ‖x‖ ^ 2 / 2
  gradient x := innerSL ℝ x
  divergence_nonneg' x y := by
    have h : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hxy : ⟪y, x - y⟫_ℝ = ⟪y, x⟫_ℝ - ‖y‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [innerSL_apply_apply, hxy, real_inner_comm]
    nlinarith [sq_nonneg ‖x - y‖]

@[simp]
theorem euclidean_divergence (x y : H) : (euclidean H).divergence x y = ‖x - y‖ ^ 2 / 2 := by
  simp only [divergence, euclidean, innerSL_apply_apply]
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

theorem euclidean_coercivePowerOn (s : Set H) : (euclidean H).CoercivePowerOn s (1 / 2) 2 := by
  intro x _ y _
  rw [euclidean_divergence, Real.rpow_two]
  linarith

end Euclidean

end BregmanRegularizer

end OptimizationDynamics
