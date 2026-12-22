/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from BrownianMotion/Auxiliary/HasLaw.lean in RemyDegenne/brownian-motion,
commit 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (see [brownian2026]).
Source: https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/HasLaw.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes: project import paths; Lean/mathlib v4.34.1 theorem names and measurability;
explicit nonnegative exponent facts where required by the pinned congruence tactic.
Native conditional, measure and topology APIs are reused.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The degenerate Gaussian law

A variable with a Gaussian law of zero variance equals its mean almost
everywhere. The proof uses the native Dirac-law characterization.
-/


@[expose] public section

open MeasureTheory ENNReal WithLp

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section HasLaw

variable {𝓧} {m𝓧 : MeasurableSpace 𝓧} {X : Ω → 𝓧} {μ : Measure 𝓧} {P : Measure Ω}

section dirac

-- don't upstream this: it's too specific. Delete it here eventually.
lemma HasLaw.ae_eq_const_of_gaussianReal {X : Ω → ℝ} {μ : ℝ} (hX : HasLaw X (gaussianReal μ 0) P) :
    ∀ᵐ ω ∂P, X ω = μ := by
  rw [gaussianReal_zero_var] at hX
  exact hX.ae_eq_of_dirac

end dirac

end HasLaw

end ProbabilityTheory
