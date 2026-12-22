/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Two
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Weak compactness of couplings and actual general optimal plans

The original coupling marginals define a nonempty weakly closed set of native
probability measures. Tightness of the fixed marginals and native Prokhorov give
its compactness on complete second-countable metric spaces. The proved weak lower
semicontinuity of actual extended cost integrals constructs minimizing plans for
any lower-semicontinuous ENNReal cost. In particular the original W1 and quadratic
W2 infima are attained without moment or finite-cost hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal


namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Native probability measures with the original prescribed coupling marginals. -/
def probabilityCouplings (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    Set (ProbabilityMeasure (α × β)) :=
  {π | IsCoupling (π : Measure (α × β)) (μ : Measure α) (ν : Measure β)}

/-- The actual independent product measure belongs to the prescribed coupling set. -/
theorem probabilityCouplings_nonempty (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    (probabilityCouplings μ ν).Nonempty :=
  ⟨((μ : Measure α).prod (ν : Measure β)).toProbabilityMeasure, isCoupling_prod _ _⟩

variable [MetricSpace α] [MetricSpace β] [BorelSpace α] [BorelSpace β]
  [SecondCountableTopology α] [SecondCountableTopology β]

omit [SecondCountableTopology α] in
/-- Prescribed coupling marginals form a weakly closed set by native continuity of push-forward. -/
theorem isClosed_probabilityCouplings (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    IsClosed (probabilityCouplings μ ν) := by
  have heq : probabilityCouplings μ ν =
      {π : ProbabilityMeasure (α × β) | π.map Prod.fst = μ} ∩
        {π : ProbabilityMeasure (α × β) | π.map Prod.snd = ν} := by
    ext π
    constructor
    · intro h
      exact ⟨ProbabilityMeasure.toMeasure_injective h.map_fst,
        ProbabilityMeasure.toMeasure_injective h.map_snd⟩
    · rintro ⟨hL, hR⟩
      exact ⟨congrArg ProbabilityMeasure.toMeasure hL, congrArg ProbabilityMeasure.toMeasure hR⟩
  rw [heq]
  exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)

variable [CompleteSpace α] [CompleteSpace β]

/-- Fixed-marginal probabilities on complete second-countable Borel metric spaces
form a weakly compact set. Native marginal tightness, product tightness and
Prokhorov give compactness; no compact state domain is assumed. -/
@[main_result, folklore]
theorem isCompact_probabilityCouplings (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    IsCompact (probabilityCouplings μ ν) := by
  have hL : IsTightMeasureSet (Measure.fst ''
      {((π : ProbabilityMeasure (α × β)) : Measure (α × β)) | π ∈ probabilityCouplings μ ν}) := by
    apply (isTightMeasureSet_singleton (μ := (μ : Measure α))).subset
    rintro _ ⟨ρ, ⟨π, hπ, rfl⟩, rfl⟩
    change (π : Measure (α × β)).map Prod.fst = (μ : Measure α)
    exact hπ.map_fst
  have hR : IsTightMeasureSet (Measure.snd ''
      {((π : ProbabilityMeasure (α × β)) : Measure (α × β)) | π ∈ probabilityCouplings μ ν}) := by
    apply (isTightMeasureSet_singleton (μ := (ν : Measure β))).subset
    rintro _ ⟨ρ, ⟨π, hπ, rfl⟩, rfl⟩
    change (π : Measure (α × β)).map Prod.snd = (ν : Measure β)
    exact hπ.map_snd
  have hc := isCompact_closure_of_isTightMeasureSet (S := probabilityCouplings μ ν)
    (IsTightMeasureSet.prodMk hL hR)
  simpa only [(isClosed_probabilityCouplings μ ν).closure_eq] using hc

/-- Every extended nonnegative lower-semicontinuous cost on two complete
second-countable Borel metric spaces has an actual minimizing probability coupling.
The hypotheses supply only the two marginals and the pointwise cost; they do not
assume an optimizer, cost-integral semicontinuity or finite moments or costs. -/
@[main_result, folklore]
theorem exists_isCoupling_minimal_cost (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β)
    {C : α × β → ℝ≥0∞} (hC : LowerSemicontinuous C) :
    ∃ π : Measure (α × β), IsCoupling π (μ : Measure α) (ν : Measure β) ∧
      ∀ ρ : Measure (α × β), IsCoupling ρ (μ : Measure α) (ν : Measure β) →
        (∫⁻ z, C z ∂π) ≤ ∫⁻ z, C z ∂ρ := by
  obtain ⟨π, hπ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (probabilityCouplings_nonempty μ ν) (isCompact_probabilityCouplings μ ν)
    ((lowerSemicontinuous_lintegral_probability hC).lowerSemicontinuousOn _)
  refine ⟨π, hπ, ?_⟩
  intro ρ hρ
  have := hρ.isProbabilityMeasure
  have hle := hmin (show ρ.toProbabilityMeasure ∈ probabilityCouplings μ ν from hρ)
  change (∫⁻ z, C z ∂(π : Measure (α × β))) ≤
    ∫⁻ z, C z ∂(ρ.toProbabilityMeasure : Measure (α × β)) at hle
  simpa only [Measure.coe_toProbabilityMeasure] using hle

/-- An actual cost-minimizing native probability coupling, chosen from proved existence. -/
def optimalProbabilityCoupling (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β)
    (C : α × β → ℝ≥0∞) (hC : LowerSemicontinuous C) : ProbabilityMeasure (α × β) :=
  ⟨Classical.choose (exists_isCoupling_minimal_cost μ ν hC),
    (Classical.choose_spec (exists_isCoupling_minimal_cost μ ν hC)).1.isProbabilityMeasure⟩

/-- The constructed minimizer retains exactly the two original marginals. -/
theorem isCoupling_optimalProbabilityCoupling
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β)
    (C : α × β → ℝ≥0∞) (hC : LowerSemicontinuous C) :
    IsCoupling (optimalProbabilityCoupling μ ν C hC : Measure (α × β))
      (μ : Measure α) (ν : Measure β) :=
  (Classical.choose_spec (exists_isCoupling_minimal_cost μ ν hC)).1

/-- The constructed plan has cost at most every actual competing coupling. -/
theorem optimalProbabilityCoupling_minimal
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β)
    (C : α × β → ℝ≥0∞) (hC : LowerSemicontinuous C)
    (ρ : Measure (α × β)) (hρ : IsCoupling ρ (μ : Measure α) (ν : Measure β)) :
    (∫⁻ z, C z ∂(optimalProbabilityCoupling μ ν C hC : Measure (α × β))) ≤ ∫⁻ z, C z ∂ρ :=
  (Classical.choose_spec (exists_isCoupling_minimal_cost μ ν hC)).2 ρ hρ

/-- The constructed plan attains the infimum over the original measure coupling API. -/
theorem optimalProbabilityCoupling_cost_eq_iInf
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β)
    (C : α × β → ℝ≥0∞) (hC : LowerSemicontinuous C) :
    (∫⁻ z, C z ∂(optimalProbabilityCoupling μ ν C hC : Measure (α × β))) =
      ⨅ (ρ : Measure (α × β)) (_ : IsCoupling ρ (μ : Measure α) (ν : Measure β)),
        ∫⁻ z, C z ∂ρ :=
  le_antisymm (le_iInf₂ fun ρ hρ ↦ optimalProbabilityCoupling_minimal μ ν C hC ρ hρ)
    (iInf₂_le (optimalProbabilityCoupling μ ν C hC : Measure (α × β))
      (isCoupling_optimalProbabilityCoupling μ ν C hC))

end ProbabilityTheory

namespace ProbabilityTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- The existing extended W1 coupling infimum is attained on complete
second-countable Borel metric spaces, including infinite first moments and values. -/
@[main_result, folklore]
theorem exists_optimal_wassersteinOneCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), IsCoupling π μ ν ∧
      (∫⁻ z, edist z.1 z.2 ∂π) = wassersteinOneEDist μ ν := by
  have hC : Continuous (fun z : X × X ↦ edist z.1 z.2) := by fun_prop
  obtain ⟨π, hπ, hmin⟩ :=
    exists_isCoupling_minimal_cost μ.toProbabilityMeasure ν.toProbabilityMeasure
      hC.lowerSemicontinuous
  change IsCoupling π μ ν at hπ
  change ∀ ρ : Measure (X × X), IsCoupling ρ μ ν →
    (∫⁻ z, edist z.1 z.2 ∂π) ≤ ∫⁻ z, edist z.1 z.2 ∂ρ at hmin
  exact ⟨π, hπ, le_antisymm (le_wassersteinOneEDist hmin) (wassersteinOneEDist_le_lintegral hπ)⟩

/-- The existing quadratic coupling infimum is attained on complete
second-countable Borel metric spaces, including infinite second moments and values. -/
@[main_result, folklore]
theorem exists_optimal_wassersteinTwoCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), IsCoupling π μ ν ∧
      (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) = wassersteinTwoCost μ ν := by
  have hC : Continuous (fun z : X × X ↦ edist z.1 z.2 ^ 2) := by fun_prop
  obtain ⟨π, hπ, hmin⟩ :=
    exists_isCoupling_minimal_cost μ.toProbabilityMeasure ν.toProbabilityMeasure
      hC.lowerSemicontinuous
  change IsCoupling π μ ν at hπ
  change ∀ ρ : Measure (X × X), IsCoupling ρ μ ν →
    (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂ρ at hmin
  exact ⟨π, hπ, le_antisymm (le_iInf₂ hmin) (wassersteinTwoCost_le_lintegral hπ)⟩

end ProbabilityTheory

namespace ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [CompactSpace X]

/-- Every probability on a compact metric state space has a finite second moment.
This uses a bound on the actual point distance, without any measurability hypothesis. -/
theorem secondMoment_lt_top_of_compact (o : X) (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫⁻ x, edist x o ^ 2 ∂μ) < ∞ := by
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨o, mem_univ o⟩
    (by fun_prop : ContinuousOn (fun x : X ↦ dist x o ^ 2) univ)
  have hp (x : X) : edist x o ^ 2 ≤ edist z o ^ 2 := by
    have hr := ENNReal.ofReal_le_ofReal (hz (mem_univ x))
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hr
  apply (lintegral_mono hp).trans_lt
  simpa only [lintegral_const, measure_univ, mul_one] using
    ENNReal.pow_lt_top (n := 2) (edist_lt_top z o)

end ProbabilityTheory

namespace ProbabilityTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Finite quadratic coupling cost and a finite second marginal moment derive a
finite first marginal moment from the actual original coupling maps. No probability
or moment hypothesis on the first marginal is assumed. -/
theorem IsCoupling.secondMoment_lt_top_left {π : Measure (X × X)} {ν μ : Measure X}
    (hπ : IsCoupling π ν μ) (o : X)
    (hcost : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) < ∞)
    (hμ : (∫⁻ y, edist y o ^ 2 ∂μ) < ∞) :
    (∫⁻ x, edist x o ^ 2 ∂ν) < ∞ := by
  have hc : Measurable (fun p : X × X ↦ edist p.1 p.2 ^ 2) := by fun_prop
  have hs : Measurable (fun y : X ↦ edist y o ^ 2) := by fun_prop
  have hsm : Measurable (fun p : X × X ↦ edist p.2 o ^ 2) := hs.comp measurable_snd
  have hm : (∫⁻ p, edist p.2 o ^ 2 ∂π) = ∫⁻ y, edist y o ^ 2 ∂μ := by
    rw [← hπ.map_snd, lintegral_map hs measurable_snd]
  have hl : (∫⁻ x, edist x o ^ 2 ∂ν) = ∫⁻ p, edist p.1 o ^ 2 ∂π := by
    rw [← hπ.map_fst, lintegral_map hs measurable_fst]
  rw [hl]
  calc
    _ ≤ ∫⁻ p, (2 * edist p.1 p.2 ^ 2 + 2 * edist p.2 o ^ 2) ∂π :=
      lintegral_mono fun p ↦ by
        simpa only [edist_comm o p.2] using (edist_sq_le_two_mul p.1 p.2 o)
    _ = 2 * (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) + 2 * (∫⁻ y, edist y o ^ 2 ∂μ) := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hc,
        lintegral_const_mul _ hsm, hm]
    _ < ∞ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hcost, ENNReal.mul_lt_top (by norm_num) hμ⟩

end ProbabilityTheory
