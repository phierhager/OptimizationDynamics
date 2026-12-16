/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.Potential
import OptimizationDynamics.Meta.Provenance

/-!
# Actual extended-energy potential JKO minimizers

The objective is an actual ENNReal energy integral plus the original quadratic
transport penalty on the original second-moment measure domain. The existing
proximal probability push-forward attains it uniquely for every continuous
nonnegative convex real potential, without a quadratic growth bound or finite
energy of the input. Finite potential energy of the output is proved from
point-prox comparison to the moment basepoint. Infinite-energy competitors remain
in the original domain and are handled with their actual extended objective.
No W2 completeness, measure minimizer or energy convexity witness is supplied.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OptimizationDynamics

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The actual extended JKO objective, using the original quadratic coupling cost
and a nonnegative extended energy on measures. -/
def extendedJKOObjective (τ : ℝ) (E : Measure X → ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  E ν + ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν μ

/-- A positive-time extended JKO minimizer on exactly the original second-moment
probability measure domain. Infinite objective values remain in the comparison set. -/
def IsExtendedJKOStep (o : X) (τ : ℝ) (E : Measure X → ℝ≥0∞) (μ ν : Measure X) : Prop :=
  0 < τ ∧ μ ∈ secondMomentProbabilities o ∧ ν ∈ secondMomentProbabilities o ∧
    IsMinOn (extendedJKOObjective τ E μ) (secondMomentProbabilities o) ν

/-- The actual extended nonnegative potential integral, including infinite values. -/
def extendedPotentialEnergy (V : X → ℝ) (μ : Measure X) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (V x) ∂μ

/-- Comparing with the original input gives extended energy dissipation, including
infinite energies, with the original transport penalty. -/
theorem IsExtendedJKOStep.energy_dissipation {o : X} {τ : ℝ} {E : Measure X → ℝ≥0∞}
    {μ ν : Measure X} (h : IsExtendedJKOStep o τ E μ ν) :
    E ν + ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν μ ≤ E μ := by
  have hb := h.2.2.2 h.2.1
  simpa only [extendedJKOObjective, wassersteinTwoCost_self, mul_zero, add_zero,
    mem_ofPred_eq] using hb

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {o : H}
  {V : H → ℝ} {τ : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
/-- At a finite-potential probability, the actual extended objective is exactly
the original nonnegative real objective embedded in ENNReal; transport finiteness is derived. -/
theorem extendedJKOObjective_potential_eq_ofReal (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ)
    (μ ν : WassersteinTwoProbability o) (hi : Integrable V (ν.toProbabilityMeasure : Measure H)) :
    extendedJKOObjective τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H) = ENNReal.ofReal
        ((∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) +
          (wassersteinTwoCost (ν.toProbabilityMeasure : Measure H)
            (μ.toProbabilityMeasure : Measure H)).toReal / (2 * τ)) := by
  have hf := wassersteinTwoCost_lt_top o ν.finiteMoment μ.finiteMoment
  change (∫⁻ x, ENNReal.ofReal (V x) ∂(ν.toProbabilityMeasure : Measure H)) +
    ENNReal.ofReal (1 / (2 * τ)) * _ = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),
    ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (integral_nonneg hn) (by positivity)]
  congr 1
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

/-- The actual proved proximal push-forward minimizes the extended potential JKO
objective against every original feasible measure, including infinite-energy competitors.
Only original continuous nonnegative convex point-potential data are assumed. -/
@[main_result, folklore]
theorem isExtendedJKOStep_potentialJKOStep (hV : Continuous V) (hc : ConvexOn ℝ univ V)
    (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    IsExtendedJKOStep o τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
      ((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H) := by
  refine ⟨hτ, μ.mem_secondMomentProbabilities,
    (potentialJKOStep hV hc hτ μ).mem_secondMomentProbabilities, ?_⟩
  intro ρ hρ
  let σ : WassersteinTwoProbability o := ⟨⟨ρ, hρ.1⟩, hρ.2⟩
  by_cases htop : extendedPotentialEnergy V ρ = ∞
  · change extendedJKOObjective τ (extendedPotentialEnergy V) _ _ ≤ extendedPotentialEnergy V ρ + _
    rw [htop, top_add]
    exact le_top
  · have hi : Integrable V (σ.toProbabilityMeasure : Measure H) :=
      ⟨hV.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr (lt_top_iff_ne_top.mpr htop)⟩
    change extendedJKOObjective τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
      ((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H) ≤
        extendedJKOObjective τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
          (σ.toProbabilityMeasure : Measure H)
    rw [extendedJKOObjective_potential_eq_ofReal hn hτ μ _
        (integrable_potentialJKOStep hV hc hn hτ μ),
      extendedJKOObjective_potential_eq_ofReal hn hτ μ σ hi]
    exact ENNReal.ofReal_le_ofReal (potentialJKOStep_objective_le_of_integrable hV hc hn hτ μ σ hi)

omit [SecondCountableTopology H] in
/-- The actual proximal output has finite extended potential energy without any
input-energy or potential-growth condition. -/
theorem extendedPotentialEnergy_potentialJKOStep_lt_top (hV : Continuous V)
    (hc : ConvexOn ℝ univ V) (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ)
    (μ : WassersteinTwoProbability o) :
    extendedPotentialEnergy V
      ((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H) < ∞ := by
  rw [extendedPotentialEnergy, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_potentialJKOStep hV hc hn hτ μ) (.of_forall hn)]
  exact ENNReal.ofReal_lt_top

omit [SecondCountableTopology H] in
/-- The constructed output has a finite actual extended objective, even when the
input potential integral is infinite. No potential growth bound is assumed. -/
theorem extendedJKOObjective_potentialJKOStep_lt_top (hV : Continuous V) (hc : ConvexOn ℝ univ V)
    (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    extendedJKOObjective τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
      ((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H) < ∞ := by
  rw [extendedJKOObjective_potential_eq_ofReal hn hτ μ _
    (integrable_potentialJKOStep hV hc hn hτ μ)]
  exact ENNReal.ofReal_lt_top

/-- Every original measure-space extended potential JKO minimizer equals the
constructed proximal push-forward. A finite comparison derives integrability of any
competing minimizer before applying the existing anchored W2 discrete EVI. -/
theorem eq_potentialJKOStep_of_isExtendedJKOStep (hV : Continuous V) (hc : ConvexOn ℝ univ V)
    (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ : WassersteinTwoProbability o)
    (ν : Measure H)
    (hν : IsExtendedJKOStep o τ (extendedPotentialEnergy V)
      (μ.toProbabilityMeasure : Measure H) ν) :
    ν = ((potentialJKOStep hV hc hτ μ).toProbabilityMeasure : Measure H) := by
  let a := potentialJKOStep hV hc hτ μ
  let σ : WassersteinTwoProbability o := ⟨⟨ν, hν.2.2.1.1⟩, hν.2.2.1.2⟩
  have hb := hν.2.2.2 a.mem_secondMomentProbabilities
  have hf := hb.trans_lt (extendedJKOObjective_potentialJKOStep_lt_top hV hc hn hτ μ)
  have henergy : extendedPotentialEnergy V ν < ∞ :=
    (show extendedPotentialEnergy V ν ≤ extendedJKOObjective τ (extendedPotentialEnergy V)
      (μ.toProbabilityMeasure : Measure H) ν from le_add_of_nonneg_right zero_le).trans_lt hf
  have hi : Integrable V (σ.toProbabilityMeasure : Measure H) :=
    ⟨hV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr henergy⟩
  change extendedJKOObjective τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
    (σ.toProbabilityMeasure : Measure H) ≤ extendedJKOObjective τ (extendedPotentialEnergy V)
      (μ.toProbabilityMeasure : Measure H) (a.toProbabilityMeasure : Measure H) at hb
  rw [extendedJKOObjective_potential_eq_ofReal hn hτ μ σ hi,
    extendedJKOObjective_potential_eq_ofReal hn hτ μ a
      (integrable_potentialJKOStep hV hc hn hτ μ)] at hb
  have hp : 0 ≤ (∫ x, V x ∂(a.toProbabilityMeasure : Measure H)) +
      (wassersteinTwoCost (a.toProbabilityMeasure : Measure H)
        (μ.toProbabilityMeasure : Measure H)).toReal / (2 * τ) :=
    add_nonneg (integral_nonneg hn) (by positivity)
  have hbr := (ENNReal.ofReal_le_ofReal_iff hp).mp hb
  rw [← WassersteinTwoProbability.dist_sq_eq_cost, ← WassersteinTwoProbability.dist_sq_eq_cost]
    at hbr
  have he := potentialJKOStep_discrete_evi_of_integrable hV hc hn hτ μ σ hi
  change (dist a σ ^ 2 - dist μ σ ^ 2) / (2 * τ) +
    (∫ x, V x ∂(a.toProbabilityMeasure : Measure H)) ≤
      (∫ x, V x ∂(σ.toProbabilityMeasure : Measure H)) - dist a μ ^ 2 / (2 * τ) at he
  rw [sub_div, dist_comm μ σ] at he
  have hz : dist a σ ^ 2 / (2 * τ) ≤ 0 := by linarith only [he, hbr]
  have hs : dist a σ ^ 2 ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ (by positivity : 0 < 2 * τ)).mp hz
  have heq : σ = a :=
    (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))).symm
  exact congrArg (fun ρ : WassersteinTwoProbability o ↦ (ρ.toProbabilityMeasure : Measure H)) heq

/-- Every original P2 input has an actual unique measure-space extended potential
JKO minimizer for any continuous nonnegative convex real potential. Growth bounds,
input-energy finiteness and W2 completeness are not hypotheses. -/
@[main_result, folklore]
theorem existsUnique_extended_jko_potential (hV : Continuous V) (hc : ConvexOn ℝ univ V)
    (hn : ∀ x, 0 ≤ V x) (hτ : 0 < τ) (μ : WassersteinTwoProbability o) :
    ∃! ν : Measure H,
      IsExtendedJKOStep o τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H) ν :=
  ⟨(potentialJKOStep hV hc hτ μ).toProbabilityMeasure,
    isExtendedJKOStep_potentialJKOStep hV hc hn hτ μ,
    fun ν hν ↦ eq_potentialJKOStep_of_isExtendedJKOStep hV hc hn hτ μ ν hν⟩

/-- When a quadratic bound makes every original potential integral finite, the
new extended predicate agrees exactly with the existing all-real JKO predicate. -/
theorem isExtendedJKOStep_iff_isJKOStep_potential (hV : Continuous V)
    (hc : ConvexOn ℝ univ V) (hn : ∀ x, 0 ≤ V x) (C : ℝ)
    (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2)) (hτ : 0 < τ)
    (μ ν : WassersteinTwoProbability o) :
    IsExtendedJKOStep o τ (extendedPotentialEnergy V) (μ.toProbabilityMeasure : Measure H)
      (ν.toProbabilityMeasure : Measure H) ↔
        IsJKOStep o τ (fun ρ ↦ ∫ x, V x ∂ρ) (μ.toProbabilityMeasure : Measure H)
          (ν.toProbabilityMeasure : Measure H) := by
  constructor
  · intro h
    rw [eq_potentialJKOStep_of_isExtendedJKOStep hV hc hn hτ μ _ h]
    exact isJKOStep_potentialJKOStep hV hc hn C hbound hτ μ
  · intro h
    rw [eq_potentialJKOStep_of_isJKOStep hV hc hn C hbound hτ μ ν h]
    exact isExtendedJKOStep_potentialJKOStep hV hc hn hτ μ

end OptimizationDynamics
