/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanCalculus
public import OptimizationDynamics.VI.LpMinty
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Weighted Minty and mirror-flow Bregman descent

The dual evolution identity yields nonincreasing Bregman error for Banach-space
trajectories. The Lp specialization covers both endpoint exponents and states
strict descent as a negative derivative away from the stationary point.
-/

@[expose] public section

namespace OptimizationDynamics

open MeasureTheory Set Filter
open scoped Topology

section Trajectory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Banach-space argument behind the weighted Minty descent lemma. The derivative
is strictly negative at each time whose pairing is strictly negative. -/
@[folklore]
theorem minty_bregman_descent_of_dual {I : Set ℝ} (hI : Convex ℝ I)
    {H : X → ℝ} {β : ℝ → X} {v : ℝ → X} {F : ℝ → X →L[ℝ] ℝ}
    (xstar : X) (hH : ∀ t ∈ I, DifferentiableAt ℝ H (β t))
    (hβ : ∀ t ∈ I, HasDerivAt β (v t) t)
    (hdual : ∀ t ∈ I, HasDerivAt (fun s ↦ fderiv ℝ H (β s)) (F t) t)
    (hm : ∀ t ∈ I, F t (β t - xstar) ≤ 0) :
    AntitoneOn (fun s ↦ bregmanDivergence H xstar (β s)) I ∧
    ∀ t ∈ I, HasDerivAt (fun s ↦ bregmanDivergence H xstar (β s))
      (F t (β t - xstar)) t := by
  have hd := fun t ht ↦ bregman_hasDerivAt xstar (hH t ht) (hβ t ht) (hdual t ht)
  refine ⟨antitoneOn_of_deriv_nonpos hI (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_, hd⟩
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact hm t (interior_subset ht)

end Trajectory

/-- Weighted Minty implies Bregman descent under the dual evolution identity.
The strict conclusion is expressed as a negative derivative at every off-equilibrium time. -/
@[main_result, folklore]
theorem weightedMinty_bregman_descent {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate q p] {D : Set (Lp ℝ p ν)} {xstar : Lp ℝ p ν}
    {force : Lp ℝ p ν → Lp ℝ q ν} (hm : WeightedMinty D xstar force)
    {I : Set ℝ} (hI : Convex ℝ I) {U : Set (Lp ℝ p ν)} (hU : IsOpen U)
    (hDU : D ⊆ U) {H : Lp ℝ p ν → ℝ} (hH : DifferentiableOn ℝ H U)
    {β v : ℝ → Lp ℝ p ν} (hβD : MapsTo β I D) (hβ : ∀ t ∈ I, HasDerivAt β (v t) t)
    (hdual : ∀ t ∈ I, HasDerivAt (fun s ↦ fderiv ℝ H (β s))
      (mintyIntegralMap (force (β t))) t) :
    AntitoneOn (fun s ↦ bregmanDivergence H xstar (β s)) I ∧
    (StrictWeightedMinty D xstar force → ∀ t ∈ I, β t ≠ xstar →
      deriv (fun s ↦ bregmanDivergence H xstar (β s)) t < 0) := by
  obtain ⟨ha, hd⟩ := minty_bregman_descent_of_dual hI xstar
    (fun t ht ↦ (hH (β t) (hDU (hβD ht))).differentiableAt (hU.mem_nhds (hDU (hβD ht))))
    hβ hdual (fun t ht ↦ hm.2 (β t) (hβD ht))
  exact ⟨ha, fun hs t ht hn ↦ (hd t ht).deriv ▸ hs.2 (β t) (hβD ht) hn⟩

end OptimizationDynamics
