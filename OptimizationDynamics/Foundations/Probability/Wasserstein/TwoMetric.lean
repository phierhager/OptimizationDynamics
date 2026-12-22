/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoTriangle
public import OptimizationDynamics.Foundations.Probability.Wasserstein.One
import OptimizationDynamics.Meta.Provenance

/-!
# The finite-second-moment Wasserstein-2 metric

The record stores a native probability and its finite second moment. Constructed
transport triangles, separation and moment bounds give a genuine metric whose
squared distance is the original quadratic transport cost. First-moment finiteness
is derived, and the native probability projection is weakly continuous through
the proved 1-Lipschitz map into W1. No metric, first-moment or completeness witness
is an input. An explicit equivalence identifies the original second-moment set.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProbabilityTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A native probability with finite second moment about `o`.
Its W2 metric is constructed from the existing transport cost below. -/
structure WassersteinTwoProbability (o : X) where
  /-- The underlying native probability measure. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- Its second moment about the chosen basepoint is finite. -/
  finiteMoment : (∫⁻ x, edist x o ^ 2 ∂(toProbabilityMeasure : Measure X)) < ∞

namespace WassersteinTwoProbability
variable {o z : X} {μ ν : WassersteinTwoProbability o}

omit [BorelSpace X] in
/-- The underlying native probability determines the second-moment point. -/
@[ext]
theorem ext (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Changing the basepoint bounds the new second moment by twice the old moment
plus twice the squared distance between the basepoints. -/
theorem secondMoment_le (μ : ProbabilityMeasure X) (o z : X) :
    (∫⁻ x, edist x z ^ 2 ∂(μ : Measure X)) ≤
      2 * (∫⁻ x, edist x o ^ 2 ∂(μ : Measure X)) + 2 * edist z o ^ 2 := by
  calc
    _ ≤ ∫⁻ x, (2 * edist x o ^ 2 + 2 * edist z o ^ 2) ∂(μ : Measure X) :=
      lintegral_mono fun x ↦ edist_sq_le_two_mul x o z
    _ = _ := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      simp

/-- Finiteness of a probability second moment is independent of its basepoint. -/
@[main_result, folklore]
theorem secondMoment_lt_top_iff (μ : ProbabilityMeasure X) (o z : X) :
    (∫⁻ x, edist x o ^ 2 ∂(μ : Measure X)) < ∞ ↔
      (∫⁻ x, edist x z ^ 2 ∂(μ : Measure X)) < ∞ := by
  suffices h : ∀ o z : X, (∫⁻ x, edist x o ^ 2 ∂(μ : Measure X)) < ∞ →
      (∫⁻ x, edist x z ^ 2 ∂(μ : Measure X)) < ∞ from ⟨h o z, h z o⟩
  intro o z h
  apply (secondMoment_le μ o z).trans_lt
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) h,
    ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top (n := 2) (edist_lt_top z o))⟩

/-- The same native probability regarded in a different moment domain. -/
def rebase (z : X) (μ : WassersteinTwoProbability o) : WassersteinTwoProbability z :=
  ⟨μ.toProbabilityMeasure, (secondMoment_lt_top_iff μ.toProbabilityMeasure o z).mp μ.finiteMoment⟩

/-- The actual Dirac probability with its finite second-moment proof. -/
def dirac (o x : X) : WassersteinTwoProbability o :=
  ⟨(Measure.dirac x).toProbabilityMeasure, by
    simpa using ENNReal.pow_lt_top (n := 2) (edist_lt_top x o)⟩

/-- A finite second moment derives the finite first moment by native Lp comparison. -/
theorem firstMoment_lt_top (μ : WassersteinTwoProbability o) :
    (∫⁻ x, edist x o ∂(μ.toProbabilityMeasure : Measure X)) < ∞ := by
  have h := lintegral_edist_le_root_sq (μ.toProbabilityMeasure : Measure X)
    id (fun _ ↦ o) (by fun_prop : Measurable (fun x : X ↦ dist x o)).aestronglyMeasurable
  exact h.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) μ.finiteMoment.ne)

/-- The actual first-moment probability, with its finiteness derived from the second moment. -/
def toWassersteinOneProbability (μ : WassersteinTwoProbability o) : WassersteinOneProbability o :=
  ⟨μ.toProbabilityMeasure, μ.firstMoment_lt_top⟩

omit [BorelSpace X] in
/-- The second-moment record belongs to the original unbundled feasible set. -/
theorem mem_secondMomentProbabilities (μ : WassersteinTwoProbability o) :
    (μ.toProbabilityMeasure : Measure X) ∈ secondMomentProbabilities o :=
  ⟨inferInstance, μ.finiteMoment⟩

/-- An actual equivalence with the original second-moment measure set.
No probability measure is removed by bundling the finite-moment proof. -/
def equivSecondMomentProbabilities (o : X) : WassersteinTwoProbability o ≃
    {μ : Measure X // μ ∈ secondMomentProbabilities o} where
  toFun μ := ⟨μ.toProbabilityMeasure, μ.mem_secondMomentProbabilities⟩
  invFun μ := ⟨⟨μ.1, μ.2.1⟩, μ.2.2⟩
  left_inv _ := ext rfl
  right_inv _ := rfl

/-- Rebasing preserves the underlying native probability. -/
theorem rebase_toProbabilityMeasure (z : X) (μ : WassersteinTwoProbability o) :
    (rebase z μ).toProbabilityMeasure = μ.toProbabilityMeasure := rfl

/-- The moment-space Dirac point contains the actual native Dirac probability. -/
theorem dirac_toProbabilityMeasure (o x : X) :
    (dirac o x).toProbabilityMeasure = (Measure.dirac x).toProbabilityMeasure := rfl

/-- The derived W1 point contains exactly the same native probability. -/
theorem toWassersteinOneProbability_toProbabilityMeasure (μ : WassersteinTwoProbability o) :
    μ.toWassersteinOneProbability.toProbabilityMeasure = μ.toProbabilityMeasure := rfl

omit [BorelSpace X] in
/-- The explicit equivalence with the old moment set preserves the original measure. -/
theorem equivSecondMomentProbabilities_apply (μ : WassersteinTwoProbability o) :
    (equivSecondMomentProbabilities o μ).val = (μ.toProbabilityMeasure : Measure X) := rfl

variable [SecondCountableTopology X] [StandardBorelSpace X]

/-- The proved coupling triangle and separation construct the actual extended W2 metric. -/
instance instEMetricSpace : EMetricSpace (WassersteinTwoProbability o) where
  edist μ ν := wassersteinTwoEDist (μ.toProbabilityMeasure : Measure X)
    (ν.toProbabilityMeasure : Measure X)
  edist_self μ := wassersteinTwoEDist_self _
  edist_comm μ ν := wassersteinTwoEDist_comm _ _
  edist_triangle μ ν ρ := wassersteinTwoEDist_triangle
  eq_of_edist_eq_zero {μ ν} h := by
    have heq : (μ.toProbabilityMeasure : Measure X) = (ν.toProbabilityMeasure : Measure X) :=
      wassersteinTwoEDist_eq_zero_iff.mp h
    exact ext (ProbabilityMeasure.toMeasure_injective heq)

/-- Finite second moments make the constructed extended W2 distance finite. -/
instance instMetricSpace : MetricSpace (WassersteinTwoProbability o) :=
  EMetricSpace.toMetricSpace fun μ ν ↦
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (wassersteinTwoCost_lt_top o μ.finiteMoment ν.finiteMoment).ne).ne

/-- The extended metric is exactly the square root of the original quadratic transport cost. -/
theorem edist_eq (μ ν : WassersteinTwoProbability o) :
    edist μ ν = wassersteinTwoEDist (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X) := rfl

/-- The real metric is the finite extended W2 distance converted to a real number. -/
theorem dist_eq (μ ν : WassersteinTwoProbability o) :
    dist μ ν = (wassersteinTwoEDist (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X)).toReal := rfl

/-- The constructed squared metric distance is exactly the original real quadratic
transport cost on its finite-second-moment domain. -/
@[main_result, folklore]
theorem dist_sq_eq_cost (μ ν : WassersteinTwoProbability o) :
    dist μ ν ^ 2 = (wassersteinTwoCost (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X)).toReal := by
  rw [dist_edist, edist_eq, ← ENNReal.toReal_pow]
  congr 1
  unfold wassersteinTwoEDist
  simpa only [one_div, Nat.cast_ofNat] using
    ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num)
      (wassersteinTwoCost (μ.toProbabilityMeasure : Measure X) (ν.toProbabilityMeasure : Measure X))

/-- The actual isometric equivalence between two choices of second-moment basepoint. -/
def rebaseIsometryEquiv (o z : X) : WassersteinTwoProbability o ≃ᵢ WassersteinTwoProbability z where
  toFun := rebase z
  invFun := rebase o
  left_inv _ := ext rfl
  right_inv _ := ext rfl
  isometry_toFun := fun _ _ ↦ rfl

/-- Actual Dirac probabilities embed the original metric space isometrically into W2. -/
@[main_result, folklore]
theorem isometry_dirac (o : X) : Isometry (dirac o) := by
  intro x y
  exact wassersteinTwoEDist_dirac x y

/-- The actual second-moment to first-moment map is 1-Lipschitz by W1 ≤ W2. -/
@[main_result, folklore]
theorem lipschitzWith_toWassersteinOneProbability (o : X) :
    LipschitzWith 1 (toWassersteinOneProbability (o := o)) := by
  intro μ ν
  change wassersteinOneEDist _ _ ≤ (1 : ℝ≥0∞) * wassersteinTwoEDist _ _
  simpa only [one_mul, toWassersteinOneProbability] using
    (wassersteinOneEDist_le_wassersteinTwoEDist
      (μ := (μ.toProbabilityMeasure : Measure X)) (ν := (ν.toProbabilityMeasure : Measure X)))

/-- The native probability projection is weakly continuous through the proved W1 projection. -/
@[main_result, folklore]
theorem continuous_toProbabilityMeasure (o : X) :
    Continuous (fun μ : WassersteinTwoProbability o ↦ μ.toProbabilityMeasure) :=
  (WassersteinOneProbability.continuous_toProbabilityMeasure o).comp
    (lipschitzWith_toWassersteinOneProbability o).continuous

end WassersteinTwoProbability
end ProbabilityTheory
