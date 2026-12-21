/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.BrownianMotion
import Mathlib.Tactic.NormNum

/-! # Actual constructed Wiener increments and conditional transitions -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

-- No Brownian process or Gaussian-law certificate is supplied: this is the
-- actual constructed continuous-path Wiener probability.
example : HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω 3 - ω 1) (gaussianReal 0 2) wienerMeasure := by
  have hd : nndist (3 : ℝ) 1 = (2 : ℝ≥0) := by
    apply NNReal.coe_injective
    change |(3 : ℝ) - 1| = 2
    norm_num
  have h := isBrownianReal_wienerMeasure.hasLaw_sub (3 : ℝ≥0) 1
  change HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω 3 - ω 1)
    (gaussianReal 0 (nndist (3 : ℝ) 1)) wienerMeasure at h
  rw [hd] at h
  exact h

-- The actual native conditional expectation at a later time is the earlier
-- coordinate, in the constructed coordinate filtration.
example :
    wienerMeasure[fun ω : C(ℝ≥0, ℝ) ↦ ω 3 | wienerFiltration 1] =ᵐ[wienerMeasure]
      (fun ω ↦ ω 1) :=
  wiener_coordinates_martingale.condExp_ae_eq (by norm_num)

-- An entire future increment process is independent from the entire original
-- coordinate history, rather than just a pair of deterministic coordinates.
example : IndepFun
    (fun (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ ω (1 + t) - ω 1)
    (fun (ω : C(ℝ≥0, ℝ)) (t : Set.Iic (1 : ℝ≥0)) ↦ ω t) wienerMeasure :=
  isBrownianReal_wienerMeasure.indepFun_shift 1

-- The constructed probability has the original Brownian covariance.
example : cov[fun ω : C(ℝ≥0, ℝ) ↦ ω 1, fun ω ↦ ω 3; wienerMeasure] = 1 := by
  simpa using isBrownianReal_wienerMeasure.covariance_eval (1 : ℝ≥0) 3
