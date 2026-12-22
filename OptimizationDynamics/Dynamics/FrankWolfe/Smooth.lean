/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: local estimates for actual constructed steps, shared continuous duals,
the existing derivative descent lemma and VI gap certificate, without curvature predicates.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe
public import OptimizationDynamics.VI.Gap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-! # Shared local models for actual Frank–Wolfe steps -/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- The actual constructed linear minimum certifies the existing VI gap bound.
This differs from [paperlib2026z] by avoiding a scalar supremum gap and a supplied oracle. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeAtom_gap_le (hC : IsCompact C) (hne : C.Nonempty) (x : E) :
    GapLE D C x (D x (x - frankWolfeAtom hC hne (D x))) := by
  intro y hy
  have hh := isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne (D x)) y hy
  simp only [map_sub]
  linarith

/-- At a feasible point the actual linearization gap is nonnegative. -/
theorem frankWolfeAtom_gap_nonneg (hC : IsCompact C) (hne : C.Nonempty)
    {x : E} (hx : x ∈ C) : 0 ≤ D x (x - frankWolfeAtom hC hne (D x)) := by
  simpa using frankWolfeAtom_gap_le (D := D) hC hne x hx

/-- The actual linearization gap bounds every convex objective comparator.
This differs from [paperlib2026z] by using the constructed atom and the shared
first-order convexity theorem, without an assumed support or gap predicate. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeAtom_objective_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) {x z : E} (hx : x ∈ C) (hz : z ∈ C)
    (hF : HasFDerivAt f (D x) x) :
    f x - f z ≤ D x (x - frankWolfeAtom hC hne (D x)) := by
  have hgap := frankWolfeAtom_gap_le (D := D) hC hne x hz
  have hsupp := hf.fderiv_apply_sub_le hx hz hF
  have hneg : D x (z - x) = -D x (x - z) := by rw [← map_neg, neg_sub]
  rw [hneg] at hsupp
  linarith

/-- The shared derivative descent lemma gives the local quadratic model with the
actual direction norm. This differs from [paperlib2026z] by deriving the model for
the constructed atom without an assumed curvature predicate or input path. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeStep_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x : E} (hx : x ∈ C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeStep hC hne D η x) ≤
      f x - η * D x (x - frankWolfeAtom hC hne (D x)) +
        ((L : ℝ) * ‖x - frankWolfeAtom hC hne (D x)‖ ^ 2) / 2 * η ^ 2 := by
  exact descentLemma_fderiv_convexCombination hconv hx
    (frankWolfeAtom_mem hC hne (D x)) hF hLip hη

/-- The same quadratic segment model holds for any feasible oracle point, including
an approximate linear minimum. This differs from [paperlib2026z] by deriving the
diameter model from the shared derivative descent lemma for the actual endpoints. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeSegment_objective_le_diam (hC : IsCompact C) (hconv : Convex ℝ C)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) (hLip : LipschitzOnWith L D C)
    {x s : E} (hx : x ∈ C) (hs : s ∈ C) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f ((1 - η) • x + η • s) ≤ f x - η * D x (x - s) +
      ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 := by
  have hnorm : ‖x - s‖ ≤ Metric.diam C := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hC.isBounded hx hs
  have hsquare := pow_le_pow_left₀ (norm_nonneg (x - s)) hnorm 2
  have hterm := mul_le_mul_of_nonneg_left hsquare
    (show (0 : ℝ) ≤ (L : ℝ) / 2 * η ^ 2 by positivity)
  exact (descentLemma_fderiv_convexCombination hconv hx hs hF hLip hη).trans (by
    nlinarith only [hterm])

/-- Compact-domain diameter bounds the same actual segment model. This differs from
[paperlib2026z] by deriving the bound from the shared descent lemma and constructed
linear minimum, rather than requiring a curvature certificate. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeStep_objective_le_diam (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x : E} (hx : x ∈ C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeStep hC hne D η x) ≤
      f x - η * D x (x - frankWolfeAtom hC hne (D x)) +
        ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 := by
  exact frankWolfeSegment_objective_le_diam hC hconv hF hLip hx
    (frankWolfeAtom_mem hC hne (D x)) hη

/-- The actual one-step comparator recurrence holds for every feasible step size.
This differs from [paperlib2026z] by deriving supporting hyperplanes, the linear
minimum and the quadratic model for the actual step from the original calculus inputs. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeStep_sub_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) {x z : E} (hx : x ∈ C) (hz : z ∈ C)
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (frankWolfeStep hC hne D η x) - f z ≤
      (1 - η) * (f x - f z) + ((L : ℝ) * Metric.diam C ^ 2) / 2 * η ^ 2 := by
  have hq := frankWolfeStep_objective_le_diam hC hne hf.1 hF hLip hx hη
  have hmul := mul_le_mul_of_nonneg_left
    (frankWolfeAtom_objective_gap_le hC hne hf hx hz (hF _ hx)) hη.1
  linarith

end OptimizationDynamics
