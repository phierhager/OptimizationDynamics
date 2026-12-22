/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected proofs from MathFin/Probability/Brownian/Ito/Filtered/CommonPredictableProcess.lean in
formal-applied-math/formal-mathfin,
commit 61178a4b01dcf27f4da05705c876d2dd6f6ae6c5 (see [mathfin2026calculus]).
Source: https://github.com/formal-applied-math/formal-mathfin/blob/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5/MathFin/Probability/Brownian/Ito/Filtered/CommonPredictableProcess.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes for Lean/mathlib v4.34.1: project import paths and minimal public visibility; native
norm and measurable-set APIs; explicit version-specific coercions and proof style. The original
mathematical hypotheses and conclusions are retained.
-/

/-
Copyright (c) 2026 Raphael Coelho, Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonContinuous
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessLocalMartingale
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessMartingale

/-!
# Common Predictable Process

## Provenance

Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Common-filtration extension of ItoProcessPredictable, 2026-10-18.

## Main results

* `itoSimpleProcess_isStronglyPredictable`
* `itoContinuousMod_isStronglyPredictable`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
namespace MathFin.FilteredIto.CommonContinuous
open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonL2
      MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess MathFin.FilteredIto.CommonProcessGeneral
open scoped NNReal ENNReal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B ℱ μ)
include hB

omit [IsProbabilityMeasure μ] in
theorem itoSimpleProcess_isStronglyPredictable (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t : ℝ≥0 => B t ω) (V : SimpleProcess ℝ ℱ) :
    IsStronglyPredictable ℱ (itoSimpleProcess hm V) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · exact (itoSimpleProcess_isMartingale hB hm V).1
  · exact fun ω _ => (CommonProcess.itoSimpleProcess_pathContinuous hm hc V ω).continuousWithinAt

theorem itoContinuousMod_isStronglyPredictable (T : ℝ≥0) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    IsStronglyPredictable ℱ (itoContinuousMod T hm φ) := by
  rw [IsStronglyPredictable]
  have hrw : Function.uncurry (itoContinuousMod T hm φ) =
      fun z : ℝ≥0 × Ω => limUnder atTop (fun n =>
        Function.uncurry (itoSimpleProcess hm ((approxSeq T hm φ).choose n).val) z) := by
    funext z
    rfl
  rw [hrw]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact StronglyMeasurable.limUnder (fun n =>
    itoSimpleProcess_isStronglyPredictable hB hm hc ((approxSeq T hm φ).choose n).val)

end MathFin.FilteredIto.CommonContinuous
