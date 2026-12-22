/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected proofs from MathFin/Probability/Brownian/Ito/Filtered/CommonProcessLocalMartingale.lean
in formal-applied-math/formal-mathfin,
commit 61178a4b01dcf27f4da05705c876d2dd6f6ae6c5 (see [mathfin2026calculus]).
Source: https://github.com/formal-applied-math/formal-mathfin/blob/61178a4b01dcf27f4da05705c876d2dd6f6ae6c5/MathFin/Probability/Brownian/Ito/Filtered/CommonProcessLocalMartingale.lean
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

public import OptimizationDynamics.Foundations.Probability.BrownianMotion.StochasticIntegral.LocalMartingale
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcess
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessMartingale

/-!
# Common Process Local Martingale

## Provenance

Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
The supplied-filtration proof is used with the original filtered Brownian data.

## Main results

* `itoSimpleProcess_pathContinuous`
* `itoSimpleProcess_isLocalMartingale`

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 7

## Tags

Brownian motion, stochastic integration, MSC 60H05
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace MathFin.FilteredIto
namespace CommonProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)

include hB

omit hB in
theorem itoSimpleProcess_pathContinuous (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (V : SimpleProcess ℝ ℱ) (ω : Ω) :
    Continuous fun t : ℝ≥0 ↦ itoSimpleProcess hBmeas V t ω := by
  simp_rw [fun t ↦ itoSimpleProcess_apply hBmeas V t ω, Finsupp.sum]
  refine continuous_finsetSum _ fun p _ ↦ ?_
  refine continuous_const.mul (Continuous.sub ?_ ?_)
  · exact (hBcont ω).comp (continuous_const.min continuous_id)
  · exact (hBcont ω).comp (continuous_const.min continuous_id)

theorem itoSimpleProcess_isLocalMartingale (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (V : SimpleProcess ℝ ℱ) :
    IsLocalMartingale (fun t ω ↦ itoSimpleProcess hBmeas V t ω)
      ℱ μ :=
  Martingale.IsLocalMartingale (itoSimpleProcess_isMartingale hB hBmeas V)
    (fun ω ↦ (itoSimpleProcess_pathContinuous hBmeas hBcont V ω).isCadlag)

end CommonProcess
end MathFin.FilteredIto
