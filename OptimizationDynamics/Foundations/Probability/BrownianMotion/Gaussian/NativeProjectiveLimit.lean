/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from BrownianMotion/Gaussian/ProjectiveLimit.lean in RemyDegenne/brownian-motion,
commit 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (see [brownian2026]).
Source: https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes: project import paths; Lean/mathlib v4.34.1 theorem names and measurability;
explicit nonnegative exponent facts where required by the pinned congruence tactic.
The projective limit reuses the native Brownian finite-dimensional Gaussian family.
-/

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import OptimizationDynamics.Foundations.Probability.BrownianMotion.Upstream.KolmogorovExtension
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily

/-! # Projective limit of the native Brownian Gaussian family

The ported extension theorem constructs a projective-limit probability from
the exact pinned native finite-dimensional Brownian Gaussian family.
-/


@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The exact pinned native finite-dimensional Brownian Gaussian family. -/
noncomputable abbrev gaussianProjectiveFamily := BrownianReal.projectiveFamily

/-- The constructed projective limit of the native Brownian Gaussian family. -/
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance IsProbabilityMeasure_gaussianLimit : IsProbabilityMeasure gaussianLimit :=
  isProbabilityMeasure_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

lemma isProjectiveLimit_gaussianLimit :
    IsProjectiveLimit gaussianLimit BrownianReal.projectiveFamily :=
  isProjectiveLimit_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

lemma hasLaw_restrict_gaussianLimit {I : Finset ℝ≥0} :
    HasLaw I.restrict (BrownianReal.projectiveFamily I) gaussianLimit where
  aemeasurable := I.measurable_restrict.aemeasurable
  map_eq := isProjectiveLimit_gaussianLimit I

end ProbabilityTheory
