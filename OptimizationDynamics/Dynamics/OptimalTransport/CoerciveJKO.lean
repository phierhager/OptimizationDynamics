/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.CompactJKO
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Actual extended JKO minimizers from energy coercivity

Weakly compact finite sublevels of the original nonnegative extended energy imply
weak compactness of the actual lifted quadratic objective sublevels: first
marginals are uniformly tight by energy coercivity, and the second marginal is
the given input. Product tightness, native Prokhorov and proved lower
semicontinuity give compactness. One finite-energy P2 competitor supplies a finite
comparison sublevel. Its attained plan minimum compares globally and derives a
finite output moment from the actual quadratic plan cost and input moment.
Actual optimal competitor plans transfer optimality to the entire original
second-moment measure domain, including every infinite-energy competitor.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory OptimizationDynamics Set Filter Topology
open scoped ENNReal
namespace OptimizationDynamics
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

private def sublevel (τ : ℝ) (E : Measure X → ℝ≥0∞) (μ : ProbabilityMeasure X)
    (M : ℝ≥0∞) : Set (ProbabilityMeasure (X × X)) :=
  {π | π.map Prod.snd = μ ∧ jkoCouplingObjective τ E π ≤ M}

/-- Actual lifted JKO sublevels with prescribed input marginal are weakly compact
when every finite sublevel of the original energy is weakly compact. Marginal
tightness and Prokhorov derive penalized compactness without a compact state space. -/
@[main_result, folklore]
theorem isCompact_jkoCouplingObjective_sublevel {E : Measure X → ℝ≥0∞}
    (hE : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ E (ν : Measure X)))
    (hcomp : ∀ M : ℝ≥0∞, M < ∞ →
      IsCompact {ν : ProbabilityMeasure X | E (ν : Measure X) ≤ M})
    (τ : ℝ) (μ : ProbabilityMeasure X) {M : ℝ≥0∞} (hM : M < ∞) :
    IsCompact {π : ProbabilityMeasure (X × X) |
      π.map Prod.snd = μ ∧ jkoCouplingObjective τ E π ≤ M} := by
  have hclosed : IsClosed (sublevel τ E μ M) :=
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const).inter
      ((lowerSemicontinuous_jkoCouplingObjective hE τ).isClosed_preimage M)
  have hecomp := hcomp M hM
  have heTight := isTightMeasureSet_of_isCompact_closure (S :=
    {ν : ProbabilityMeasure X | E (ν : Measure X) ≤ M})
    (by simpa only [hecomp.isClosed.closure_eq] using hecomp)
  have hL : IsTightMeasureSet (Measure.fst ''
      {((π : ProbabilityMeasure (X × X)) : Measure (X × X)) | π ∈ sublevel τ E μ M}) := by
    apply heTight.subset
    rintro _ ⟨ρ, ⟨π, hπ, rfl⟩, rfl⟩
    refine ⟨π.map Prod.fst, ?_, rfl⟩
    exact (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤
      ENNReal.ofReal (1 / (2 * τ)) *
        (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (X × X))) from zero_le)).trans hπ.2
  have hR : IsTightMeasureSet (Measure.snd ''
      {((π : ProbabilityMeasure (X × X)) : Measure (X × X)) | π ∈ sublevel τ E μ M}) := by
    apply (isTightMeasureSet_singleton (μ := (μ : Measure X))).subset
    rintro _ ⟨ρ, ⟨π, hπ, rfl⟩, rfl⟩
    change (π : Measure (X × X)).map Prod.snd = (μ : Measure X)
    exact congrArg ProbabilityMeasure.toMeasure hπ.1
  have hc := isCompact_closure_of_isTightMeasureSet
    (S := sublevel τ E μ M) (IsTightMeasureSet.prodMk hL hR)
  rw [hclosed.closure_eq] at hc
  simpa only [sublevel] using hc

/-- Weak lower semicontinuity and weak compactness of the original energy's finite
sublevels construct an actual finite JKO minimizer from any original P2 input and
one finite-energy P2 competitor. No input-energy, convexity, state compactness,
measure optimizer or W2 completeness assumption is supplied. -/
@[main_result, folklore]
theorem exists_finite_isExtendedJKOStep_of_compact_energy_sublevels (o : X) {E : Measure X → ℝ≥0∞}
    (hE : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ E (ν : Measure X)))
    (hcomp : ∀ M : ℝ≥0∞, M < ∞ →
      IsCompact {ν : ProbabilityMeasure X | E (ν : Measure X) ≤ M})
    {τ : ℝ} (hτ : 0 < τ) (μ σ : WassersteinTwoProbability o)
    (hσ : E (σ.toProbabilityMeasure : Measure X) < ∞) :
    ∃ ν : Measure X, IsExtendedJKOStep o τ E (μ.toProbabilityMeasure : Measure X) ν ∧
      E ν < ∞ ∧ extendedJKOObjective τ E (μ.toProbabilityMeasure : Measure X) ν < ∞ := by
  let C := fun p : X × X ↦ edist p.1 p.2 ^ 2
  have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
  let Γ := optimalProbabilityCoupling σ.toProbabilityMeasure μ.toProbabilityMeasure C hC
  have hΓ := isCoupling_optimalProbabilityCoupling σ.toProbabilityMeasure
    μ.toProbabilityMeasure C hC
  have hΓcost := optimalProbabilityCoupling_cost_eq_iInf σ.toProbabilityMeasure
    μ.toProbabilityMeasure C hC
  have hΓf : Γ.map Prod.fst = σ.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hΓ.map_fst
  have hΓs : Γ.map Prod.snd = μ.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hΓ.map_snd
  let M := jkoCouplingObjective τ E Γ
  have hM : M < ∞ := by
    change E (Γ.map Prod.fst : Measure X) + ENNReal.ofReal (1 / (2 * τ)) *
      (∫⁻ p, C p ∂(Γ : Measure (X × X))) < ∞
    rw [hΓf, hΓcost]
    exact ENNReal.add_lt_top.mpr ⟨hσ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (wassersteinTwoCost_lt_top o σ.finiteMoment μ.finiteMoment)⟩
  obtain ⟨π, hπ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show (sublevel τ E μ.toProbabilityMeasure M).Nonempty from ⟨Γ, hΓs, le_rfl⟩)
    (isCompact_jkoCouplingObjective_sublevel hE hcomp τ μ.toProbabilityMeasure hM)
    ((lowerSemicontinuous_jkoCouplingObjective hE τ).lowerSemicontinuousOn _)
  have hglobal (ρ : ProbabilityMeasure (X × X)) (hρ : ρ.map Prod.snd = μ.toProbabilityMeasure) :
      jkoCouplingObjective τ E π ≤ jkoCouplingObjective τ E ρ := by
    by_cases hr : jkoCouplingObjective τ E ρ ≤ M
    · exact hmin ⟨hρ, hr⟩
    · exact hπ.2.trans (le_of_not_ge hr)
  have hfin : jkoCouplingObjective τ E π < ∞ := hπ.2.trans_lt hM
  have hcf : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (X × X))) < ∞ := by
    have hb : ENNReal.ofReal (1 / (2 * τ)) *
        (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (X × X))) < ∞ :=
      (le_add_of_nonneg_left (show 0 ≤ E (π.map Prod.fst : Measure X) from zero_le)).trans_lt hfin
    exact ENNReal.lt_top_of_mul_ne_top_right hb.ne
      (by positivity)
  let ν := π.map Prod.fst
  have hπc : IsCoupling (π : Measure (X × X)) (ν : Measure X)
      (μ.toProbabilityMeasure : Measure X) :=
    ⟨rfl, congrArg ProbabilityMeasure.toMeasure hπ.1⟩
  have hνmoment := hπc.secondMoment_lt_top_left o hcf μ.finiteMoment
  have hobj : extendedJKOObjective τ E (μ.toProbabilityMeasure : Measure X) (ν : Measure X) ≤
      jkoCouplingObjective τ E π :=
    add_le_add le_rfl (mul_le_mul_right (wassersteinTwoCost_le_lintegral hπc)
      (ENNReal.ofReal (1 / (2 * τ))))
  refine ⟨ν, ⟨hτ, μ.mem_secondMomentProbabilities, ⟨inferInstance, hνmoment⟩, ?_⟩,
    (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ _ from zero_le)).trans_lt hfin,
    hobj.trans_lt hfin⟩
  intro ρ hρ
  let η : ProbabilityMeasure X := ⟨ρ, hρ.1⟩
  let Δ := optimalProbabilityCoupling η μ.toProbabilityMeasure C hC
  have hΔ := isCoupling_optimalProbabilityCoupling η μ.toProbabilityMeasure C hC
  have hΔcost := optimalProbabilityCoupling_cost_eq_iInf η μ.toProbabilityMeasure C hC
  have hΔf : Δ.map Prod.fst = η := ProbabilityMeasure.toMeasure_injective hΔ.map_fst
  have hΔs : Δ.map Prod.snd = μ.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hΔ.map_snd
  change extendedJKOObjective τ E (μ.toProbabilityMeasure : Measure X) (ν : Measure X) ≤
    extendedJKOObjective τ E (μ.toProbabilityMeasure : Measure X) ρ
  calc
    _ ≤ jkoCouplingObjective τ E π := hobj
    _ ≤ jkoCouplingObjective τ E Δ := hglobal Δ hΔs
    _ = _ := by
      dsimp only [jkoCouplingObjective]
      rw [hΔf, hΔcost]
      rfl

end OptimizationDynamics
