/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted

/-!
# Centered stochastic oracle noise

An adapted query is known before the oracle answer. The integrable error has zero conditional
mean given the information at the query time, as in the unbiased oracle model of [juditsky2011].
-/

public section
open MeasureTheory

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω}

/-- The errors `ξ` of a stochastic oracle queried at the points `y` are *centered oracle noise* for
the filtration `ℱ`: the query `y t` is `ℱ t`-measurable, and the error `ξ t` of the answer is
integrable, `ℱ (t + 1)`-measurable and conditionally unbiased, `μ[ξ t | ℱ t] = 0`. This is the
oracle model of [juditsky2011] (an unbiased oracle), with the information structure made
explicit. The conditions require a first moment and conditional centering. -/
structure IsCenteredOracleNoise (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (y : ℕ → Ω → E)
    (ξ : ℕ → Ω → StrongDual ℝ E) : Prop where
  /-- The query point is known at time `t`. -/
  query_adapted : StronglyAdapted ℱ y
  /-- The error is known at time `t + 1`. -/
  stronglyMeasurable : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)
  /-- The error is integrable. -/
  integrable : ∀ t, Integrable (ξ t) μ
  /-- The oracle is conditionally unbiased. -/
  condExp_eq_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0

end OptimizationDynamics
