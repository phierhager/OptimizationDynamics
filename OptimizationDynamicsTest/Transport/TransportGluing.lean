/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.ConditionalGluing
import Mathlib.Tactic.NormNum

/-! # Constructed triples with correlated original pair marginals -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OptimizationDynamicsTest.TransportGluing

-- Both original pairs share the same arbitrary middle probability. The original
-- perfect correlations X = Y and Z = -Y must survive the actual gluing.
example (ν : ProbabilityMeasure ℝ) :
    let π₁₂ := (ν : Measure ℝ).map (fun y ↦ (y, y))
    let π₂₃ := (ν : Measure ℝ).map (fun y ↦ (y, -y))
    ∃ γ : Measure (ℝ × ℝ × ℝ), IsProbabilityMeasure γ ∧
      γ.map (fun p ↦ (p.1, p.2.1)) = π₁₂ ∧ γ.map Prod.snd = π₂₃ := by
  dsimp
  let π₁₂ := (ν : Measure ℝ).map (fun y ↦ (y, y))
  let π₂₃ := (ν : Measure ℝ).map (fun y ↦ (y, -y))
  have hy : π₁₂.snd = π₂₃.fst := by
    dsimp only [π₁₂, π₂₃]
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map measurable_fst (by fun_prop)]
    rfl
  exact ⟨couplingGlue π₁₂ π₂₃, inferInstance, couplingGlue_marginals π₁₂ π₂₃ hy⟩

-- The existing infimum cost now has its triangle inequality, including exact
-- equality for these three original point masses.
example : wassersteinOneEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 2) ≤
    wassersteinOneEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) +
      wassersteinOneEDist (Measure.dirac (1 : ℝ)) (Measure.dirac 2) :=
  ProbabilityMeasure.wassersteinOneEDist_triangle (Measure.dirac 0).toProbabilityMeasure
    (Measure.dirac 1).toProbabilityMeasure (Measure.dirac 2).toProbabilityMeasure

example : wassersteinOneEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 2) =
    wassersteinOneEDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) +
      wassersteinOneEDist (Measure.dirac (1 : ℝ)) (Measure.dirac 2) := by
  norm_num [wassersteinOneEDist_dirac, edist_dist, Real.dist_eq]

end OptimizationDynamicsTest.TransportGluing
