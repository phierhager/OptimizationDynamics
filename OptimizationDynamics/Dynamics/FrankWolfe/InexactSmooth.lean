/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: shared approximate minima, actual feasible updates and a derived smooth
diameter model, with no supplied curvature or trajectory predicates.
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe.Inexact
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth

/-! # Smooth local estimates for actual inexact Frank–Wolfe updates -/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E} {L : NNReal}

/-- The decaying linear-oracle tolerance. This differs from [paperlib2026z] by
using the diameter model derived from Lipschitz derivative data, with `δ ≥ 0`
encoded by the standard nonnegative-real type. -/
@[cite paperlib2026z (relation := adapted)]
noncomputable def frankWolfeInexactTolerance (C : Set E) (L δ : NNReal) (n : ℕ) : ℝ :=
  (δ : ℝ) * ((L : ℝ) * Metric.diam C ^ 2) / 2 * frankWolfeStepSize n

omit [NormedSpace ℝ E] in
/-- Every scheduled tolerance is nonnegative, including zero smoothness or zero error. -/
theorem frankWolfeInexactTolerance_nonneg (C : Set E) (L δ : NNReal) (n : ℕ) :
    0 ≤ frankWolfeInexactTolerance C L δ n := by
  unfold frankWolfeInexactTolerance
  exact mul_nonneg (by positivity) (frankWolfeStepSize_pos n).le

/-- Oracle accuracy controls the difference between the approximate and true gaps.
No sign assumption on the approximate gap is required. -/
theorem frankWolfeInexactOracle_gap_error (hC : IsCompact C) (hne : C.Nonempty)
    {x s : E} {ε : ℝ} (ha : IsApproxMinOn ε (D x) C s) :
    D x (x - frankWolfeAtom hC hne (D x)) - ε ≤ D x (x - s) := by
  have hh := ha _ (frankWolfeAtom_mem hC hne (D x))
  simp only [map_sub]
  linarith only [hh]

/-- An actual inexact update satisfies the true-gap descent estimate with its
explicit oracle error. This differs from [paperlib2026z] by deriving the local
model for the actual update and using the existing approximate-minimum predicate. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeInexactStep_objective_le_error (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (a : ℕ → C → C) (n : ℕ) (x : C) {ε : ℝ}
    (ha : IsApproxMinOn ε (D x) C (a n x : E)) :
    f (frankWolfeInexactStep hconv a n x) ≤
      f x - frankWolfeStepSize n * D x ((x : E) - frankWolfeAtom hC hne (D x)) +
        ((L : ℝ) * Metric.diam C ^ 2) / 2 * frankWolfeStepSize n ^ 2 +
          frankWolfeStepSize n * ε := by
  have hq := frankWolfeSegment_objective_le_diam hC hconv hF hLip x.2 (a n x).2
    ⟨(frankWolfeStepSize_pos n).le, frankWolfeStepSize_le_one n⟩
  have hg := mul_le_mul_of_nonneg_left
    (frankWolfeInexactOracle_gap_error hC hne ha) (frankWolfeStepSize_pos n).le
  change f (frankWolfeInexactStep hconv a n x) ≤ _ at hq
  linarith only [hq, hg]

/-- The prescribed decaying tolerance enlarges the quadratic constant by `1+δ`.
This differs from [paperlib2026z] by proving the estimate for the actual feasible
update from calculus and raw approximate minimization, rather than a trajectory model. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeInexactStep_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (δ : NNReal) (a : ℕ → C → C) (n : ℕ) (x : C)
    (ha : IsApproxMinOn (frankWolfeInexactTolerance C L δ n) (D x) C (a n x : E)) :
    f (frankWolfeInexactStep hconv a n x) ≤
      f x - frankWolfeStepSize n * D x ((x : E) - frankWolfeAtom hC hne (D x)) +
        (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / 2 *
          frankWolfeStepSize n ^ 2 := by
  convert frankWolfeInexactStep_objective_le_error hC hne hconv hF hLip a n x ha using 1
  unfold frankWolfeInexactTolerance
  ring

/-- The actual inexact step obeys the canonical comparator recurrence. This
differs from [paperlib2026z] by deriving the supporting hyperplane and error model from
the original convexity, derivative and oracle inputs. -/
@[cite paperlib2026z (relation := adapted)]
theorem frankWolfeInexactStep_sub_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    (hLip : LipschitzOnWith L D C) (δ : NNReal) (a : ℕ → C → C) (n : ℕ) (x : C)
    (ha : IsApproxMinOn (frankWolfeInexactTolerance C L δ n) (D x) C (a n x : E))
    {z : E} (hz : z ∈ C) :
    f (frankWolfeInexactStep hf.1 a n x) - f z ≤
      (1 - frankWolfeStepSize n) * (f x - f z) +
        (((L : ℝ) * Metric.diam C ^ 2) * (1 + (δ : ℝ))) / 2 *
          frankWolfeStepSize n ^ 2 := by
  have hq := frankWolfeInexactStep_objective_le hC hne hf.1 hF hLip δ a n x ha
  have hg := mul_le_mul_of_nonneg_left
    (frankWolfeAtom_objective_gap_le hC hne hf x.2 hz (hF _ x.2))
    (frankWolfeStepSize_pos n).le
  linarith

end OptimizationDynamics
