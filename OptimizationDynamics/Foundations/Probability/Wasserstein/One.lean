/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Gluing
import OptimizationDynamics.Foundations.Probability.Wasserstein.Separation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import OptimizationDynamics.Meta.Provenance

/-!
# The finite-first-moment Wasserstein-1 metric

The record stores a native probability measure and its finite first moment about
a basepoint. The existing transport cost supplies a genuine metric: triangle and
separation have been proved from couplings. Basepoint changes construct isometric
equivalences, and actual Dirac probabilities embed the original space isometrically.
The native probability projection is weakly continuous. `OneComplete` proves
completeness under state completeness; the converse weak-plus-moment convergence
criterion remains separate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A native probability measure with finite first moment about `o`.
Its W1 metric is constructed below from the existing transport cost. -/
structure WassersteinOneProbability (o : X) where
  /-- The underlying native probability measure. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- Its first moment about the chosen basepoint is finite. -/
  finiteMoment : (∫⁻ x, edist x o ∂(toProbabilityMeasure : Measure X)) < ∞

namespace WassersteinOneProbability

variable {o z : X} {μ ν : WassersteinOneProbability o}

omit [BorelSpace X] in
/-- The underlying native probability measure determines the moment-space point. -/
@[ext]
theorem ext (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Changing the moment basepoint adds at most the distance between the basepoints. -/
theorem firstMoment_le (μ : ProbabilityMeasure X) (o z : X) :
    (∫⁻ x, edist x z ∂(μ : Measure X)) ≤ (∫⁻ x, edist x o ∂(μ : Measure X)) + edist o z := by
  calc
    _ ≤ ∫⁻ x, (edist x o + edist o z) ∂(μ : Measure X) :=
      lintegral_mono fun x ↦ edist_triangle x o z
    _ = _ := by rw [lintegral_add_left (by fun_prop)]; simp

/-- Finiteness of a probability first moment is independent of its basepoint. -/
@[main_result, folklore]
theorem firstMoment_lt_top_iff (μ : ProbabilityMeasure X) (o z : X) :
    (∫⁻ x, edist x o ∂(μ : Measure X)) < ∞ ↔ (∫⁻ x, edist x z ∂(μ : Measure X)) < ∞ := by
  constructor
  · intro h
    exact (firstMoment_le μ o z).trans_lt (ENNReal.add_lt_top.mpr ⟨h, edist_lt_top o z⟩)
  · intro h
    exact (firstMoment_le μ z o).trans_lt (ENNReal.add_lt_top.mpr ⟨h, edist_lt_top z o⟩)

/-- The same native probability measure regarded in the new moment domain. -/
def rebase (z : X) (μ : WassersteinOneProbability o) : WassersteinOneProbability z :=
  ⟨μ.toProbabilityMeasure, (firstMoment_lt_top_iff μ.toProbabilityMeasure o z).mp μ.finiteMoment⟩

/-- The actual Dirac probability, with its finite first-moment proof. -/
def dirac (o x : X) : WassersteinOneProbability o :=
  ⟨(Measure.dirac x).toProbabilityMeasure, by simpa using edist_lt_top x o⟩

/-- Changing the moment basepoint preserves the underlying native probability. -/
theorem rebase_toProbabilityMeasure (z : X) (μ : WassersteinOneProbability o) :
    (rebase z μ).toProbabilityMeasure = μ.toProbabilityMeasure := rfl

/-- The moment-space Dirac point contains the actual native Dirac probability. -/
theorem dirac_toProbabilityMeasure (o x : X) :
    (dirac o x).toProbabilityMeasure = (Measure.dirac x).toProbabilityMeasure := rfl

variable [SecondCountableTopology X] [StandardBorelSpace X]

/-- The existing extended W1 cost gives the moment domain an extended metric.
All metric axioms follow from the proved coupling results. -/
instance instEMetricSpace : EMetricSpace (WassersteinOneProbability o) where
  edist μ ν := wassersteinOneEDist (μ.toProbabilityMeasure : Measure X)
    (ν.toProbabilityMeasure : Measure X)
  edist_self μ := wassersteinOneEDist_self _
  edist_comm μ ν := wassersteinOneEDist_comm _ _
  edist_triangle μ ν ρ := wassersteinOneEDist_triangle
  eq_of_edist_eq_zero {μ ν} h := by
    have heq : (μ.toProbabilityMeasure : Measure X) = (ν.toProbabilityMeasure : Measure X) :=
      (wassersteinOneEDist_eq_zero_iff (p := (μ.toProbabilityMeasure : Measure X))
        (q := (ν.toProbabilityMeasure : Measure X))).mp h
    exact ext (ProbabilityMeasure.toMeasure_injective heq)

/-- Finite first moments make every extended distance finite, giving a real W1 metric. -/
instance instMetricSpace : MetricSpace (WassersteinOneProbability o) :=
  EMetricSpace.toMetricSpace fun μ ν ↦
    (wassersteinOneEDist_lt_top o μ.finiteMoment ν.finiteMoment).ne

/-- The constructed extended metric is exactly the original coupling-infimum cost. -/
theorem edist_eq (μ ν : WassersteinOneProbability o) :
    edist μ ν = wassersteinOneEDist (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X) := rfl

/-- The constructed real metric is exactly the original real W1 cost on its finite domain. -/
@[main_result, folklore]
theorem dist_eq (μ ν : WassersteinOneProbability o) :
    dist μ ν = wassersteinOneDist (μ.toProbabilityMeasure : Measure X)
      (ν.toProbabilityMeasure : Measure X) := rfl

/-- The actual isometric equivalence between two choices of moment basepoint. -/
def rebaseIsometryEquiv (o z : X) : WassersteinOneProbability o ≃ᵢ WassersteinOneProbability z where
  toFun := rebase z
  invFun := rebase o
  left_inv _ := ext rfl
  right_inv _ := ext rfl
  isometry_toFun := fun _ _ ↦ rfl

/-- Actual Dirac probabilities embed the original metric space isometrically into W1. -/
@[main_result, folklore]
theorem isometry_dirac (o : X) : Isometry (dirac o) := by
  intro x y
  exact wassersteinOneEDist_dirac x y

/-- The native probability projection is continuous for the topology of weak
convergence, by the quantitative Lipschitz expectation bound and native Portmanteau. -/
@[main_result, folklore]
theorem continuous_toProbabilityMeasure (o : X) :
    Continuous (fun μ : WassersteinOneProbability o ↦ μ.toProbabilityMeasure) := by
  rw [continuous_iff_continuousAt]
  intro μ
  change Tendsto (fun ν : WassersteinOneProbability o ↦ ν.toProbabilityMeasure)
    (𝓝 μ) (𝓝 μ.toProbabilityMeasure)
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hfbound hflip
  obtain ⟨L, hL⟩ := hflip
  let f' : BoundedContinuousFunction X ℝ :=
    { toFun := f, continuous_toFun := hL.continuous, map_bounded' := hfbound }
  have hbound (ν : WassersteinOneProbability o) :
      ‖(∫ x, f x ∂(ν.toProbabilityMeasure : Measure X)) -
        ∫ x, f x ∂(μ.toProbabilityMeasure : Measure X)‖ ≤ (L : ℝ) * dist ν μ := by
    simpa only [dist_eq] using norm_integral_sub_le_mul_wassersteinOneDist hL
      (f'.integrable _) (f'.integrable _)
      (wassersteinOneEDist_lt_top o ν.finiteMoment μ.finiteMoment).ne
  have hdist : Tendsto (fun ν : WassersteinOneProbability o ↦ dist ν μ) (𝓝 μ) (𝓝 0) := by
    have hcont : Continuous (fun ν : WassersteinOneProbability o ↦ dist ν μ) :=
      continuous_id.dist continuous_const
    simpa only [dist_self] using hcont.tendsto μ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using hdist.const_mul (L : ℝ))

end WassersteinOneProbability
end ProbabilityTheory
