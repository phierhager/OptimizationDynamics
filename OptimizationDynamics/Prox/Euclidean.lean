/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Projection
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Euclidean prox oracle

On a real Hilbert space `H` with the Euclidean regularizer `ψ x = ‖x‖² / 2`, the Bregman prox step
`argmin_{u ∈ s} (g u + ‖u - x‖² / 2)` is the metric projection of `x - g♯` onto `s`, where
`g♯ = (InnerProductSpace.toDual ℝ H).symm g` is the Riesz representative of `g`. This file
constructs the corresponding `ProxOracle`, so that every result about mirror methods specializes
to its projected (Euclidean) counterpart: mirror-prox becomes projected extragradient.

## Main definitions

* `ProxOracle.ofMetricProjection hP`: the Euclidean prox oracle defined by a metric projection
  `P` onto `s`.
* `ProxOracle.euclidean s`: the Euclidean prox oracle of a nonempty closed convex set, using
  `metricProjection s`.

## Main results

* `BregmanRegularizer.hasFDerivAt_euclidean_potential`: the gradient of the Euclidean regularizer
  is the derivative of its potential.
* `ProxOracle.ofMetricProjection_prox_innerSL`: for `g = innerSL ℝ v` the prox step is
  `P (x - v)`, a projected gradient step.
* `ProxOracle.firstOrderOptimal_ofMetricProjection`, `ProxOracle.firstOrderOptimal_euclidean`:
  the Euclidean prox oracle satisfies the first-order optimality condition, so that the
  three-point prox inequality `ProxOracle.prox_inequality` applies to projected methods.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

/-- The designated gradient `⟪x, ·⟫` of the Euclidean regularizer is the Fréchet derivative of its
potential `‖x‖² / 2`. -/
theorem BregmanRegularizer.hasFDerivAt_euclidean_potential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    HasFDerivAt (euclidean H).potential ((euclidean H).gradient x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ)
  convert h using 1
  · ext y
    simp only [euclidean, Pi.smul_apply, smul_eq_mul]
    ring
  · ext w
    simp [euclidean]

namespace ProxOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {s : Set H} {P : H → H}

/-- The *Euclidean prox oracle* defined by a metric projection `P` onto `s`: the regularizer is
`BregmanRegularizer.euclidean`, and the prox step is `prox x g = P (x - g♯)` with `g♯` the Riesz
representative of `g`. -/
noncomputable def ofMetricProjection (hP : IsMetricProjection s P) : ProxOracle H where
  feasible := s
  regularizer := BregmanRegularizer.euclidean H
  prox x g := P (x - (InnerProductSpace.toDual ℝ H).symm g)
  prox_mem _ _ _ := hP.mem _
  prox_le x _ g u hu := by
    set v := (InnerProductSpace.toDual ℝ H).symm g
    have hg : ∀ w, g w = ⟪v, w⟫_ℝ := fun w ↦ (InnerProductSpace.toDual_symm_apply).symm
    have hmin := hP.norm_sub_apply_le (x - v) hu
    have hsq : ‖x - v - P (x - v)‖ ^ 2 ≤ ‖x - v - u‖ ^ 2 := by gcongr
    have key : ∀ w, ‖x - v - w‖ ^ 2 = ‖w - x‖ ^ 2 + 2 * ⟪v, w⟫_ℝ - 2 * ⟪v, x⟫_ℝ + ‖v‖ ^ 2 := by
      intro w
      have : x - v - w = -((w - x) + v) := by abel
      rw [this, norm_neg, norm_add_sq_real, inner_sub_left, real_inner_comm v w,
        real_inner_comm v x]
      ring
    rw [hg, hg, BregmanRegularizer.euclidean_divergence, BregmanRegularizer.euclidean_divergence]
    rw [key, key] at hsq
    linarith

variable (hP : IsMetricProjection s P)

@[simp]
theorem ofMetricProjection_feasible : (ofMetricProjection hP).feasible = s := rfl

@[simp]
theorem ofMetricProjection_regularizer :
    (ofMetricProjection hP).regularizer = BregmanRegularizer.euclidean H := rfl

theorem ofMetricProjection_prox (x : H) (g : StrongDual ℝ H) :
    (ofMetricProjection hP).prox x g = P (x - (InnerProductSpace.toDual ℝ H).symm g) := rfl

/-- For the dual vector `g = ⟪v, ·⟫` the Euclidean prox step is the projected step `P (x - v)`. -/
@[simp]
theorem ofMetricProjection_prox_innerSL (x v : H) :
    (ofMetricProjection hP).prox x (innerSL ℝ v) = P (x - v) := by
  rw [ofMetricProjection_prox]
  congr 2
  apply (InnerProductSpace.toDual ℝ H).injective
  ext w
  simp

/-- **The Euclidean prox oracle is first-order optimal**: the first-order condition of its prox
steps is the variational inequality of the metric projection. -/
@[main_result, folklore]
theorem firstOrderOptimal_ofMetricProjection : (ofMetricProjection hP).FirstOrderOptimal := by
  intro x _ g u hu
  set v := (InnerProductSpace.toDual ℝ H).symm g
  have h := hP.inner_sub_apply_le_zero (x - v) hu
  have hg : g (u - P (x - v)) = ⟪v, u - P (x - v)⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
  change 0 ≤ (g + innerSL ℝ (P (x - v)) - innerSL ℝ x) (u - P (x - v))
  simp only [add_apply, sub_apply, innerSL_apply_apply, hg]
  have e : ⟪x - v - P (x - v), u - P (x - v)⟫_ℝ =
      ⟪x, u - P (x - v)⟫_ℝ - ⟪v, u - P (x - v)⟫_ℝ - ⟪P (x - v), u - P (x - v)⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left]
  linarith

/-- The *Euclidean prox oracle* of a nonempty closed convex set `s` in a real Hilbert space:
`prox x g = metricProjection s (x - g♯)`. -/
noncomputable def euclidean (s : Set H) (hne : s.Nonempty) (hs : IsClosed s)
    (hconv : Convex ℝ s) : ProxOracle H :=
  ofMetricProjection (isMetricProjection_metricProjection hne hs.isComplete hconv)

variable {hne : s.Nonempty} {hs : IsClosed s} {hconv : Convex ℝ s}

@[simp]
theorem euclidean_feasible : (euclidean s hne hs hconv).feasible = s := rfl

@[simp]
theorem euclidean_regularizer :
    (euclidean s hne hs hconv).regularizer = BregmanRegularizer.euclidean H := rfl

/-- The Euclidean prox step is the metric projection of `x - g♯`. -/
theorem euclidean_prox (x : H) (g : StrongDual ℝ H) :
    (euclidean s hne hs hconv).prox x g =
      metricProjection s (x - (InnerProductSpace.toDual ℝ H).symm g) := rfl

/-- For `g = ⟪v, ·⟫` the Euclidean prox step is the projected step `metricProjection s (x - v)`. -/
@[simp]
theorem euclidean_prox_innerSL (x v : H) :
    (euclidean s hne hs hconv).prox x (innerSL ℝ v) = metricProjection s (x - v) :=
  ofMetricProjection_prox_innerSL _ x v

/-- The Euclidean prox oracle of a nonempty closed convex set is first-order optimal. -/
theorem firstOrderOptimal_euclidean : (euclidean s hne hs hconv).FirstOrderOptimal :=
  firstOrderOptimal_ofMetricProjection _

end ProxOracle

end OptimizationDynamics
