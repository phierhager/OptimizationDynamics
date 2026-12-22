/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoMetric
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Actual compact-state Wasserstein barycenters

Native weak compactness of compatible coupling families constructs a minimizer
of the original weighted quadratic transport costs. All original second-moment
measure competitors are retained. The W2 metric formulation uses the existing
exact squared-distance identity; no measure minimizer, weak cost semicontinuity,
or W2 completeness is supplied.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ProbabilityTheory
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype I]

/-- The weighted sum of original extended quadratic transport costs. Weights may
be zero and need not be normalized; the target family may be empty. -/
def wassersteinBarycenterObjective (w : I → ℝ≥0) (μ : I → Measure X) (ν : Measure X) : ℝ≥0∞ :=
  ∑ i, (w i : ℝ≥0∞) * wassersteinTwoCost ν (μ i)

/-- A barycenter has valid original second-moment input and output measures and
minimizes the actual objective against the entire original second-moment domain. -/
def IsWassersteinBarycenter (o : X) (w : I → ℝ≥0) (μ : I → Measure X) (ν : Measure X) : Prop :=
  (∀ i, μ i ∈ secondMomentProbabilities o) ∧ ν ∈ secondMomentProbabilities o ∧
    ∀ ρ ∈ secondMomentProbabilities o,
      wassersteinBarycenterObjective w μ ν ≤ wassersteinBarycenterObjective w μ ρ

private abbrev probabilityObjective (w : I → ℝ≥0) (μ : I → ProbabilityMeasure X)
    (ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) (ν : Measure X)

section Metric
variable [CompleteSpace X] [SecondCountableTopology X]

/-- The original weighted cost is exactly the weighted squared W2 metric
objective on its constructed finite-second-moment metric domain. -/
theorem wassersteinBarycenterObjective_toReal (o : X) (w : I → ℝ≥0)
    (μ : I → WassersteinTwoProbability o)
    (ν : WassersteinTwoProbability o) :
    (wassersteinBarycenterObjective w
      (fun i ↦ (μ i).toProbabilityMeasure : I → Measure X)
      (ν.toProbabilityMeasure : Measure X)).toReal =
      ∑ i, (w i : ℝ) * dist ν (μ i) ^ 2 := by
  unfold wassersteinBarycenterObjective
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top
    (wassersteinTwoCost_lt_top o ν.finiteMoment (μ i).finiteMoment).ne)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← WassersteinTwoProbability.dist_sq_eq_cost]

end Metric

section Compact
variable [CompactSpace X] [SecondCountableTopology X]

private abbrev Z := ProbabilityMeasure X × (I → ProbabilityMeasure (X × X))
private def feasible (μ : I → ProbabilityMeasure X) : Set (Z (X := X) (I := I)) :=
  {z | ∀ i, (z.2 i).map Prod.fst = z.1 ∧ (z.2 i).map Prod.snd = μ i}

omit [Fintype I] in
private lemma feasible_compact (μ : I → ProbabilityMeasure X) : IsCompact (feasible μ) := by
  have hclosed : IsClosed (feasible μ) := by
    simp only [feasible, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_fst
      exact (ProbabilityMeasure.continuous_map continuous_fst).comp
        ((continuous_apply i).comp continuous_snd)
    · apply isClosed_eq _ continuous_const
      exact (ProbabilityMeasure.continuous_map continuous_snd).comp
        ((continuous_apply i).comp continuous_snd)
  exact hclosed.isCompact

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [Fintype I] in
private lemma feasible_nonempty (o : X) (μ : I → ProbabilityMeasure X) : (feasible μ).Nonempty := by
  let ν : ProbabilityMeasure X := (Measure.dirac o).toProbabilityMeasure
  have hex (i : I) := probabilityCouplings_nonempty ν (μ i)
  let π := fun i ↦ Classical.choose (hex i)
  have hπ (i : I) : IsCoupling (π i : Measure (X × X)) (ν : Measure X) (μ i : Measure X) :=
    Classical.choose_spec (hex i)
  refine ⟨(ν, π), fun i ↦ ?_⟩
  exact ⟨ProbabilityMeasure.toMeasure_injective (hπ i).map_fst,
    ProbabilityMeasure.toMeasure_injective (hπ i).map_snd⟩

private def jointObjective (w : I → ℝ≥0) (z : Z (X := X) (I := I)) : ℝ≥0∞ :=
  ∑ i, (w i : ℝ≥0∞) * ∫⁻ p, edist p.1 p.2 ^ 2 ∂(z.2 i : Measure (X × X))

omit [CompactSpace X] in
private lemma lowerSemicontinuous_jointObjective (w : I → ℝ≥0) :
    LowerSemicontinuous (jointObjective (X := X) w) := by
  apply lowerSemicontinuous_sum
  intro i _
  have hC := lowerSemicontinuous_lintegral_probability
    ((by fun_prop : Continuous (fun p : X × X ↦ edist p.1 p.2 ^ 2)).lowerSemicontinuous)
  have hi : Continuous (fun z : Z (X := X) (I := I) ↦ z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hL := hC.comp hi
  have hm := ENNReal.continuous_const_mul (a := (w i : ℝ≥0∞)) ENNReal.coe_ne_top
  exact hm.comp_lowerSemicontinuous hL (fun _ _ h ↦ mul_le_mul_right h (w i : ℝ≥0∞))

/-- Native weak compactness constructs an original-cost minimizing probability. -/
private theorem exists_minimum (o : X) (w : I → ℝ≥0) (μ : I → ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X,
      ∀ ρ : ProbabilityMeasure X, probabilityObjective w μ ν ≤ probabilityObjective w μ ρ := by
  obtain ⟨z, hz, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (feasible_nonempty o μ) (feasible_compact μ)
    ((lowerSemicontinuous_jointObjective w).lowerSemicontinuousOn _)
  refine ⟨z.1, fun ρ ↦ ?_⟩
  let C := fun p : X × X ↦ edist p.1 p.2 ^ 2
  have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
  let Γ := fun i ↦ optimalProbabilityCoupling ρ (μ i) C hC
  have hΓ (i : I) := isCoupling_optimalProbabilityCoupling ρ (μ i) C hC
  have hΓmem : (ρ, Γ) ∈ feasible μ := fun i ↦
    ⟨ProbabilityMeasure.toMeasure_injective (hΓ i).map_fst,
      ProbabilityMeasure.toMeasure_injective (hΓ i).map_snd⟩
  have hΓcost (i : I) : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(Γ i : Measure (X × X))) =
      wassersteinTwoCost (ρ : Measure X) (μ i : Measure X) :=
    optimalProbabilityCoupling_cost_eq_iInf ρ (μ i) C hC
  calc
    probabilityObjective w μ z.1 ≤ jointObjective w z := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_right _ (w i : ℝ≥0∞)
      apply wassersteinTwoCost_le_lintegral
      exact ⟨congrArg ProbabilityMeasure.toMeasure (hz i).1,
        congrArg ProbabilityMeasure.toMeasure (hz i).2⟩
    _ ≤ jointObjective w (ρ, Γ) := hmin hΓmem
    _ = probabilityObjective w μ ρ := by
      simp only [jointObjective, probabilityObjective, wassersteinBarycenterObjective, hΓcost]

omit [SecondCountableTopology X] in
/-- Compact-state moments derive finiteness of every original weighted objective. -/
theorem wassersteinBarycenterObjective_lt_top_of_compact (o : X) (w : I → ℝ≥0)
    (μ : I → ProbabilityMeasure X)
    (ν : ProbabilityMeasure X) :
    wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) (ν : Measure X) < ∞ := by
  apply ENNReal.sum_lt_top.mpr
  intro i _
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (wassersteinTwoCost_lt_top o
    (secondMoment_lt_top_of_compact o (ν : Measure X))
    (secondMoment_lt_top_of_compact o (μ i : Measure X)))

/-- The selected original-cost minimizer is a genuine barycenter in the actual W2 metric. -/
@[main_result, folklore]
theorem exists_wasserstein_metric_barycenter_of_compact (o : X) (w : I → ℝ≥0)
    (μ : I → WassersteinTwoProbability o) :
    ∃ ν : WassersteinTwoProbability o, ∀ ρ : WassersteinTwoProbability o,
      (∑ i, (w i : ℝ) * dist ν (μ i) ^ 2) ≤ ∑ i, (w i : ℝ) * dist ρ (μ i) ^ 2 := by
  obtain ⟨p, hmin⟩ := exists_minimum o w (fun i ↦ (μ i).toProbabilityMeasure)
  let ν : WassersteinTwoProbability o := ⟨p, secondMoment_lt_top_of_compact o (p : Measure X)⟩
  refine ⟨ν, fun ρ ↦ ?_⟩
  have hb := ENNReal.toReal_mono
    (wassersteinBarycenterObjective_lt_top_of_compact o w
      (fun i ↦ (μ i).toProbabilityMeasure) ρ.toProbabilityMeasure).ne
    (hmin ρ.toProbabilityMeasure)
  change (wassersteinBarycenterObjective w (fun i ↦ ((μ i).toProbabilityMeasure : Measure X))
    (ν.toProbabilityMeasure : Measure X)).toReal ≤
    (wassersteinBarycenterObjective w (fun i ↦ ((μ i).toProbabilityMeasure : Measure X))
      (ρ.toProbabilityMeasure : Measure X)).toReal at hb
  simpa only [wassersteinBarycenterObjective_toReal] using hb

/-- Actual barycenter existence on compact metric states, with finite original
objective and optimality over every original second-moment measure. Original
input moments, the output probability, and its moment are all derived. -/
@[main_result, folklore]
theorem exists_wasserstein_barycenter_of_compact (o : X) (w : I → ℝ≥0)
    (μ : I → ProbabilityMeasure X) :
    ∃ ν : Measure X, IsWassersteinBarycenter o w (fun i ↦ (μ i : Measure X)) ν ∧
      wassersteinBarycenterObjective w (fun i ↦ (μ i : Measure X)) ν < ∞ := by
  obtain ⟨p, hmin⟩ := exists_minimum o w μ
  refine ⟨p, ⟨fun i ↦ ⟨inferInstance, secondMoment_lt_top_of_compact o (μ i : Measure X)⟩,
    ⟨inferInstance, secondMoment_lt_top_of_compact o (p : Measure X)⟩, ?_⟩,
    wassersteinBarycenterObjective_lt_top_of_compact o w μ p⟩
  intro ρ hρ
  let σ : ProbabilityMeasure X := ⟨ρ, hρ.1⟩
  exact hmin σ

end Compact
end ProbabilityTheory
