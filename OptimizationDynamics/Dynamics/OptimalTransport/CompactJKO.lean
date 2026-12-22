/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.ExtendedJKO
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Extended JKO existence from compact state spaces

For any weakly lower-semicontinuous nonnegative extended measure energy, native
weak compactness of joint probabilities with a fixed second marginal constructs
an actual JKO minimizer. The first marginal varies in the optimization. Its
quadratic transport cost is compared with actual optimal competitor plans, so
optimality holds on exactly the original second-moment measure domain.
A single finite-energy competitor derives finite output energy and objective;
no input-energy, convexity, minimizer or W2 completeness assumption is supplied.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace OptimizationDynamics
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X]

private def plans (μ : ProbabilityMeasure X) : Set (ProbabilityMeasure (X × X)) :=
  {π | π.map Prod.snd = μ}

private theorem plans_compact (μ : ProbabilityMeasure X) : IsCompact (plans μ) :=
  (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const).isCompact

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
private theorem plans_nonempty (μ : ProbabilityMeasure X) : (plans μ).Nonempty := by
  obtain ⟨π, hπ⟩ := probabilityCouplings_nonempty μ μ
  exact ⟨π, ProbabilityMeasure.toMeasure_injective hπ.map_snd⟩

/-- The actual extended energy of the first marginal plus the quadratic plan
cost. Minimizing this over fixed-second-marginal plans varies the output law. -/
def jkoCouplingObjective (τ : ℝ) (E : Measure X → ℝ≥0∞) (π : ProbabilityMeasure (X × X)) : ℝ≥0∞ :=
  E (π.map Prod.fst : Measure X) + ENNReal.ofReal (1 / (2 * τ)) *
    (∫⁻ p, edist p.1 p.2 ^ 2 ∂(π : Measure (X × X)))

omit [CompactSpace X] in
/-- Native weak lower semicontinuity of the actual lifted JKO objective follows
from weak lower semicontinuity of the original energy and the proved integral theorem. -/
theorem lowerSemicontinuous_jkoCouplingObjective {E : Measure X → ℝ≥0∞}
    (hE : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ E (ν : Measure X))) (τ : ℝ) :
    LowerSemicontinuous (jkoCouplingObjective τ E) := by
  have hF : Continuous (fun π : ProbabilityMeasure (X × X) ↦ π.map Prod.fst) :=
    ProbabilityMeasure.continuous_map continuous_fst
  have hL := hE.comp hF
  have hC := lowerSemicontinuous_lintegral_probability
    ((by fun_prop : Continuous (fun p : X × X ↦ edist p.1 p.2 ^ 2)).lowerSemicontinuous)
  have hM := (ENNReal.continuous_const_mul (a := ENNReal.ofReal (1 / (2 * τ)))
    ENNReal.ofReal_ne_top).comp_lowerSemicontinuous hC
    (fun _ _ h ↦ mul_le_mul_right h (ENNReal.ofReal (1 / (2 * τ))))
  exact hL.add hM

private theorem lift_minimizer {E : Measure X → ℝ≥0∞}
    (hE : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ E (ν : Measure X)))
    (τ : ℝ) (μ : ProbabilityMeasure X) :
    ∃ π ∈ plans μ, IsMinOn (jkoCouplingObjective τ E) (plans μ) π :=
  LowerSemicontinuousOn.exists_isMinOn (plans_nonempty μ) (plans_compact μ)
    ((lowerSemicontinuous_jkoCouplingObjective hE τ).lowerSemicontinuousOn _)

/-- Every weakly lower-semicontinuous nonnegative extended energy on a compact
metric state space has an actual positive-time JKO minimizer on the entire
original second-moment measure domain, including infinite-energy competitors. -/
@[main_result, folklore]
theorem exists_isExtendedJKOStep_of_compact (o : X) {E : Measure X → ℝ≥0∞}
    (hE : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ E (ν : Measure X)))
    {τ : ℝ} (hτ : 0 < τ) (μ : ProbabilityMeasure X) :
    ∃ ν : Measure X, IsExtendedJKOStep o τ E (μ : Measure X) ν := by
  obtain ⟨π, hπ, hmin⟩ := lift_minimizer hE τ μ
  let ν := π.map Prod.fst
  have hπc : IsCoupling (π : Measure (X × X)) (ν : Measure X) (μ : Measure X) :=
    ⟨rfl, congrArg ProbabilityMeasure.toMeasure hπ⟩
  refine ⟨ν, hτ, ⟨inferInstance, secondMoment_lt_top_of_compact o (μ : Measure X)⟩,
    ⟨inferInstance, secondMoment_lt_top_of_compact o (ν : Measure X)⟩, ?_⟩
  intro ρ hρ
  let σ : ProbabilityMeasure X := ⟨ρ, hρ.1⟩
  let C := fun p : X × X ↦ edist p.1 p.2 ^ 2
  have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
  let Γ := optimalProbabilityCoupling σ μ C hC
  have hΓ := isCoupling_optimalProbabilityCoupling σ μ C hC
  have hΓs : Γ ∈ plans μ := ProbabilityMeasure.toMeasure_injective hΓ.map_snd
  have hΓf : Γ.map Prod.fst = σ := ProbabilityMeasure.toMeasure_injective hΓ.map_fst
  have hΓcost : (∫⁻ p, edist p.1 p.2 ^ 2 ∂(Γ : Measure (X × X))) =
      wassersteinTwoCost ρ (μ : Measure X) := optimalProbabilityCoupling_cost_eq_iInf σ μ C hC
  change extendedJKOObjective τ E (μ : Measure X) (ν : Measure X) ≤
    extendedJKOObjective τ E (μ : Measure X) ρ
  calc
    _ ≤ jkoCouplingObjective τ E π := add_le_add le_rfl
      (mul_le_mul_right (wassersteinTwoCost_le_lintegral hπc) (ENNReal.ofReal (1 / (2 * τ))))
    _ ≤ jkoCouplingObjective τ E Γ := hmin hΓs
    _ = _ := by
      dsimp only [jkoCouplingObjective]
      rw [hΓf, hΓcost]
      rfl

/-- One finite-energy competitor gives an actual finite-energy JKO minimizer
and finite attained objective on compact states. The input may have infinite
energy and the original functional need not be convex. -/
@[main_result, folklore]
theorem exists_finite_isExtendedJKOStep_of_compact (o : X) {E : Measure X → ℝ≥0∞}
    (hE : LowerSemicontinuous (fun ν : ProbabilityMeasure X ↦ E (ν : Measure X)))
    {τ : ℝ} (hτ : 0 < τ) (μ σ : ProbabilityMeasure X) (hσ : E (σ : Measure X) < ∞) :
    ∃ ν : Measure X, IsExtendedJKOStep o τ E (μ : Measure X) ν ∧
      E ν < ∞ ∧ extendedJKOObjective τ E (μ : Measure X) ν < ∞ := by
  obtain ⟨ν, hν⟩ := exists_isExtendedJKOStep_of_compact o hE hτ μ
  have hb := hν.2.2.2 (show (σ : Measure X) ∈ secondMomentProbabilities o from
    ⟨inferInstance, secondMoment_lt_top_of_compact o (σ : Measure X)⟩)
  have hf : extendedJKOObjective τ E (μ : Measure X) (σ : Measure X) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hσ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (wassersteinTwoCost_lt_top o (secondMoment_lt_top_of_compact o (σ : Measure X))
        (secondMoment_lt_top_of_compact o (μ : Measure X)))⟩
  refine ⟨ν, hν, ?_, hb.trans_lt hf⟩
  exact (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤
    ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν (μ : Measure X) from zero_le)).trans_lt
      (hb.trans_lt hf)

end OptimizationDynamics
