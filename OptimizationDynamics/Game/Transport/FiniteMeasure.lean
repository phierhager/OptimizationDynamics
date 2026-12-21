/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Transport.Measure
public import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Game.Transport.Compact
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exact finite representations of native transport

The original finite real coupling matrices and native measure couplings are
identified in both directions on finite measurable discrete spaces. Native
singleton masses reconstruct every finite measure. Their actual distance
integrals are the existing finite transport costs; taking the original infimum
over every native coupling gives exact equality with the original matrix value.

The proof reuses the existing weighted-Dirac coupling bridge and compact finite
transport attainment. Zero atom masses are allowed. No optimizer or alternate
coupling predicate is supplied.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set OptimizationDynamics
open scoped ENNReal
namespace OptimizationDynamics.Transport

variable {A B : Type*} [Fintype A] [Fintype B]
  [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B]

/-- The actual real masses of the singleton atoms of a native measure. -/
def atomWeights (μ : Measure A) (a : A) : ℝ := μ.real {a}

omit [Fintype A] [MeasurableSingletonClass A] in
/-- Native singleton masses are nonnegative. -/
@[folklore]
theorem atomWeights_nonneg (μ : Measure A) (a : A) : 0 ≤ atomWeights μ a := ENNReal.toReal_nonneg

/-- Every finite native measure on a finite measurable discrete space is exactly
the existing weighted Dirac measure of its actual atom masses. -/
@[folklore]
theorem weightMeasure_atomWeights (μ : Measure A) [IsFiniteMeasure μ] :
    weightMeasure (atomWeights μ) = μ := by
  classical
  have h (a : A) : ENNReal.ofReal (atomWeights μ a) = μ {a} :=
    ENNReal.ofReal_toReal (measure_ne_top μ _)
  simp only [weightMeasure, h]
  rw [← Measure.sum_fintype, Measure.sum_smul_dirac]

/-- A nonnegative finite weight vector is recovered from its original weighted
Dirac measure, including zero entries. -/
@[folklore]
theorem weightMeasure_real_singleton (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (a : A) :
    (weightMeasure p).real {a} = p a := by
  classical
  rw [measureReal_def, weightMeasure, ← Measure.sum_fintype,
    Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hp a)]

/-- The actual atom masses of a native probability form the existing real simplex. -/
@[folklore]
theorem atomWeights_mem_simplex (μ : Measure A) [IsProbabilityMeasure μ] :
    atomWeights μ ∈ simplex A := by
  refine ⟨atomWeights_nonneg μ, ?_⟩
  simpa only [atomWeights, Finset.coe_univ, measureReal_def, measure_univ, ENNReal.toReal_one] using
    sum_measureReal_singleton (μ := μ) (univ : Finset A)

omit [MeasurableSingletonClass A] in
/-- The existing weighted Dirac construction preserves probability mass. -/
@[folklore]
theorem isProbabilityMeasure_weightMeasure {p : A → ℝ} (hp : p ∈ simplex A) :
    IsProbabilityMeasure (weightMeasure p) := by
  refine ⟨?_⟩
  rw [weightMeasure_apply p MeasurableSet.univ]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp.1 a), hp.2, ENNReal.ofReal_one]

/-- Native finite-measure integration agrees with the original atomic weights. -/
@[folklore]
theorem integral_eq_atomWeights (μ : Measure A) [IsFiniteMeasure μ] (f : A → ℝ) :
    (∫ a, f a ∂μ) = ∑ a, atomWeights μ a * f a := by
  rw [integral_fintype Integrable.of_finite]
  rfl

/-- Every native finite coupling gives an original nonnegative real coupling
matrix by taking its actual singleton masses. No plan representation is assumed. -/
@[folklore]
theorem isCoupling_atomWeights {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure μ] {π : Measure (A × B)}
    (hπ : ProbabilityTheory.IsCoupling π μ ν) :
    IsCoupling (atomWeights μ) (atomWeights ν) (fun a b ↦ atomWeights π (a, b)) := by
  let := hπ.isFiniteMeasure
  let p (a : A) := ∑ b, atomWeights π (a, b)
  let q (b : B) := ∑ a, atomWeights π (a, b)
  have hm : IsCoupling p q (fun a b ↦ atomWeights π (a, b)) :=
    ⟨fun a b ↦ atomWeights_nonneg π _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hn := hm.isCoupling_weightMeasure
  change ProbabilityTheory.IsCoupling (weightMeasure (atomWeights π))
    (weightMeasure p) (weightMeasure q) at hn
  rw [weightMeasure_atomWeights] at hn
  refine ⟨fun a b ↦ atomWeights_nonneg π _, fun a ↦ ?_, fun b ↦ ?_⟩
  · have he := congrArg (fun η : Measure A ↦ η.real {a}) (hn.map_fst.symm.trans hπ.map_fst)
    rw [weightMeasure_real_singleton p
      (fun a ↦ sum_nonneg fun _ _ ↦ atomWeights_nonneg π _) a] at he
    exact he
  · have he := congrArg (fun η : Measure B ↦ η.real {b}) (hn.map_snd.symm.trans hπ.map_snd)
    rw [weightMeasure_real_singleton q
      (fun b ↦ sum_nonneg fun _ _ ↦ atomWeights_nonneg π _) b] at he
    exact he

/-- The original native distance integral is the original matrix transport cost
of the actual joint atom masses, embedded in the extended nonnegative reals. -/
@[folklore]
theorem lintegral_edist_eq_finite_cost [MetricSpace A] (π : Measure (A × A)) [IsFiniteMeasure π] :
    (∫⁻ x, edist x.1 x.2 ∂π) =
      ENNReal.ofReal (transportCost (fun a b ↦ dist a b)
        (fun a b ↦ atomWeights π (a, b))) := by
  rw [lintegral_fintype, Fintype.sum_prod_type, transportCost,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ sum_nonneg fun b _ ↦
      mul_nonneg (atomWeights_nonneg π _) dist_nonneg)]
  apply sum_congr rfl
  intro a _
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ mul_nonneg (atomWeights_nonneg π _) dist_nonneg)]
  apply sum_congr rfl
  intro b _
  rw [ENNReal.ofReal_mul (atomWeights_nonneg π _), edist_dist]
  simp only [atomWeights, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top π _)]
  exact mul_comm _ _

/-- **Exact finite native Wasserstein identification.** The existing infimum over
all native measure couplings equals the existing finite optimal transport value
of the actual marginal atoms. Feasibility and an optimal finite plan are derived. -/
@[main_result, folklore]
theorem wassersteinOneEDist_eq_finite_cost [MetricSpace A] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOneEDist μ ν = ENNReal.ofReal
      (optimalTransportCost (atomWeights μ) (atomWeights ν) (fun a b ↦ dist a b)) := by
  obtain ⟨π, hπ, hc⟩ := exists_optimalCoupling (atomWeights_nonneg μ) (atomWeights_nonneg ν)
    (by rw [(atomWeights_mem_simplex μ).2, (atomWeights_mem_simplex ν).2]) (fun a b ↦ dist a b)
  apply le_antisymm
  · have h := hπ.wassersteinOneEDist_le
    simpa only [weightMeasure_atomWeights, hc] using h
  · rw [wassersteinOneEDist]
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    let := hπ.isFiniteMeasure
    rw [lintegral_edist_eq_finite_cost]
    exact ENNReal.ofReal_le_ofReal (optimalTransportCost_le (isCoupling_atomWeights hπ) _)
end OptimizationDynamics.Transport
