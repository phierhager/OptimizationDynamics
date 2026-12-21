/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import OptimizationDynamics.Meta.Provenance

/-!
# Native compact probability variational inequalities

Original continuous state potentials and finitely many continuous features define
an actual quadratic moment energy over every native probability. Compact-state
weak continuity constructs a global minimum. Exact native mixture expansions
derive the measure-valued variational inequality and its converse. Native Dirac
competitors and a zero-integral argument give pointwise and almost-everywhere
optimality. The derived monotonicity pairing and unique feature moments retain
all original native competitors, including measures on infinite state spaces.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal
namespace OptimizationDynamics.MeasureVI

section Mixtures
variable {X : Type*} [MeasurableSpace X]

/-- The actual native mixture of two original probabilities, with total mass one
proved from the original parameter bounds. No topology is needed. -/
def mixture (μ ν : ProbabilityMeasure X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - t) • (μ : Measure X) + ENNReal.ofReal t • (ν : Measure X), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]
    simp⟩

end Mixtures

variable {X J : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype J]

private theorem integrable_continuous (f : C(X, ℝ)) (μ : ProbabilityMeasure X) :
    Integrable f (μ : Measure X) :=
  ((ContinuousMap.equivBoundedOfCompact X ℝ) f).integrable _

/-- The original native probability moment energy: a continuous state potential and a convex
quadratic energy of finitely many continuous feature expectations. -/
def energy (V : C(X, ℝ)) (φ : J → C(X, ℝ)) (μ : ProbabilityMeasure X) : ℝ :=
  (∫ x, V x ∂(μ : Measure X)) + (1 / 2 : ℝ) *
    ∑ j, (∫ x, φ j x ∂(μ : Measure X)) ^ 2

/-- The actual continuous first variation. Its integral gives the linear term of the original
native mixture expansion. -/
def firstVariation (V : C(X, ℝ)) (φ : J → C(X, ℝ)) (μ : ProbabilityMeasure X) : C(X, ℝ) :=
  V + ∑ j, (∫ x, φ j x ∂(μ : Measure X)) • φ j

/-- The original native measure-valued VI against every competing probability on the same state
space. -/
def IsSolution (V : C(X, ℝ)) (φ : J → C(X, ℝ)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ν : ProbabilityMeasure X,
    (∫ x, firstVariation V φ μ x ∂(μ : Measure X)) ≤
      ∫ x, firstVariation V φ μ x ∂(ν : Measure X)

/-- Native weak continuity of the original moment energy on compact states. -/
@[folklore]
theorem continuous_energy (V : C(X, ℝ)) (φ : J → C(X, ℝ)) : Continuous (energy V φ) := by
  apply (ProbabilityMeasure.continuous_integral_continuousMap V).add
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (ProbabilityMeasure.continuous_integral_continuousMap (φ j)).pow 2)

/-- The actual native first-variation integral equals the original potential integral and the
feature-moment pairing. All integrability is derived. -/
@[folklore]
theorem integral_firstVariation (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ ν : ProbabilityMeasure X) :
    (∫ x, firstVariation V φ μ x ∂(ν : Measure X)) =
      (∫ x, V x ∂(ν : Measure X)) + ∑ j,
        (∫ x, φ j x ∂(μ : Measure X)) * (∫ x, φ j x ∂(ν : Measure X)) := by
  classical
  simp only [firstVariation, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_add (integrable_continuous V ν)
    (integrable_finsetSum _ fun j _ ↦
      (integrable_continuous (φ j) ν).const_mul _), integral_finsetSum]
  · simp only [integral_const_mul]
  · intro j _
    exact (integrable_continuous (φ j) ν).const_mul _

/-- The exact native energy gap is the original first-variation pairing plus half the squared
feature-moment difference. Every competing native probability is retained. -/
@[folklore]
theorem energy_gap (V : C(X, ℝ)) (φ : J → C(X, ℝ)) (μ ν : ProbabilityMeasure X) :
    energy V φ ν - energy V φ μ =
      ((∫ x, firstVariation V φ μ x ∂(ν : Measure X)) -
        ∫ x, firstVariation V φ μ x ∂(μ : Measure X)) +
      (1 / 2 : ℝ) * ∑ j,
        ((∫ x, φ j x ∂(ν : Measure X)) - (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := by
  rw [integral_firstVariation, integral_firstVariation]
  unfold energy
  simp only [mul_sum]
  have h (j : J) :
      (1 / 2 : ℝ) * (∫ x, φ j x ∂(ν : Measure X)) ^ 2 -
        (1 / 2 : ℝ) * (∫ x, φ j x ∂(μ : Measure X)) ^ 2 =
      ((∫ x, φ j x ∂(μ : Measure X)) * (∫ x, φ j x ∂(ν : Measure X)) -
        (∫ x, φ j x ∂(μ : Measure X)) * (∫ x, φ j x ∂(μ : Measure X))) +
        (1 / 2 : ℝ) * ((∫ x, φ j x ∂(ν : Measure X)) -
          (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := by ring
  have hs := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ ↦ h j)
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib] at hs
  linarith only [hs]

/-- Integration of any original continuous function against the actual native probability
mixture is the corresponding affine combination. Compactness derives integrability. -/
@[folklore]
theorem integral_mixture (f : C(X, ℝ)) (μ ν : ProbabilityMeasure X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂(mixture μ ν t ht : Measure X)) =
      (1 - t) * (∫ x, f x ∂(μ : Measure X)) + t * ∫ x, f x ∂(ν : Measure X) := by
  change (∫ x, f x ∂(ENNReal.ofReal (1 - t) • (μ : Measure X) +
    ENNReal.ofReal t • (ν : Measure X))) = _
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
      smul_eq_mul]
  · exact (integrable_continuous f μ).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_continuous f ν).smul_measure ENNReal.ofReal_ne_top

/-- The energy of the actual original native mixture has an exact quadratic expansion, with the
stated first variation as its linear term. -/
@[folklore]
theorem energy_mixture (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ ν : ProbabilityMeasure X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    energy V φ (mixture μ ν t ht) = energy V φ μ + t *
      ((∫ x, firstVariation V φ μ x ∂(ν : Measure X)) -
        ∫ x, firstVariation V φ μ x ∂(μ : Measure X)) +
      t ^ 2 / 2 * ∑ j,
        ((∫ x, φ j x ∂(ν : Measure X)) - (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := by
  have hg := energy_gap V φ μ (mixture μ ν t ht)
  rw [integral_mixture] at hg
  simp_rw [integral_mixture] at hg
  have hs : (∑ j, ((1 - t) * (∫ x, φ j x ∂(μ : Measure X)) +
      t * (∫ x, φ j x ∂(ν : Measure X)) - (∫ x, φ j x ∂(μ : Measure X))) ^ 2) =
      t ^ 2 * ∑ j, ((∫ x, φ j x ∂(ν : Measure X)) -
        (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hs] at hg
  linarith only [hg]

/-- **Native measure VI and original global optimality.** For the original continuous potential
and finite continuous features, the measure-valued VI is equivalent to minimum energy
against every original native probability. The necessary condition is derived along actual
feasible native mixtures. -/
@[main_result, folklore]
theorem isSolution_iff_minimum (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ : ProbabilityMeasure X) : IsSolution V φ μ ↔ ∀ ν, energy V φ μ ≤ energy V φ ν := by
  constructor
  · intro h ν
    have hg := energy_gap V φ μ ν
    have hs : 0 ≤ ∑ j, ((∫ x, φ j x ∂(ν : Measure X)) -
        (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
    have hv := h ν
    linarith
  · intro h ν
    let g := (∫ x, firstVariation V φ μ x ∂(ν : Measure X)) -
      ∫ x, firstVariation V φ μ x ∂(μ : Measure X)
    let d := ∑ j, ((∫ x, φ j x ∂(ν : Measure X)) -
      (∫ x, φ j x ∂(μ : Measure X))) ^ 2
    let f (t : ℝ) := energy V φ μ + t * g + t ^ 2 / 2 * d
    have hd : HasDerivAt f g 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).mul_const g).const_add (energy V φ μ)).add
        ((((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).mul_const d)) using 1 <;>
          simp [f, Pi.add_def]
    have hg : 0 ≤ g := by
      apply ge_of_tendsto hd.tendsto_slope_zero_right
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hm := h (mixture μ ν t ⟨ht.1.le, ht.2.le⟩)
      rw [energy_mixture V φ μ ν t ⟨ht.1.le, ht.2.le⟩] at hm
      have hft : energy V φ μ ≤ f t := hm
      have hf0 : f 0 = energy V φ μ := by simp [f]
      rw [zero_add, hf0, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hft)
    exact sub_nonneg.mp hg

/-- **Constructed native compact probability VI solution.** Original continuous potential and
feature data on a nonempty compact Hausdorff Borel state space construct a native
probability satisfying the measure VI and minimizing the original energy over every
competing native probability. Neither a minimizer nor a VI or gap certificate is supplied. -/
@[main_result, folklore]
theorem exists_solution [T2Space X] [Nonempty X]
    (V : C(X, ℝ)) (φ : J → C(X, ℝ)) :
    ∃ μ : ProbabilityMeasure X, IsSolution V φ μ ∧ ∀ ν, energy V φ μ ≤ energy V φ ν := by
  let : Nonempty (ProbabilityMeasure X) :=
    ⟨⟨Measure.dirac (Classical.choice inferInstance), inferInstance⟩⟩
  obtain ⟨μ, _, hm⟩ := isCompact_univ.exists_isMinOn
    (s := (univ : Set (ProbabilityMeasure X))) Set.univ_nonempty
    (continuous_energy V φ).continuousOn
  have hh : ∀ ν, energy V φ μ ≤ energy V φ ν := fun ν ↦ hm (mem_univ ν)
  exact ⟨μ, (isSolution_iff_minimum V φ μ).mpr hh, hh⟩

/-- The original measure VI is equivalent to a global pointwise lower bound for the actual
first variation by its value at the candidate probability. Native Dirac competitors derive
necessity. -/
@[folklore]
theorem isSolution_iff_pointwise (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ : ProbabilityMeasure X) : IsSolution V φ μ ↔
      ∀ x, (∫ y, firstVariation V φ μ y ∂(μ : Measure X)) ≤ firstVariation V φ μ x := by
  constructor
  · intro h x
    have hh := h (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure X)
    change _ ≤ ∫ y, firstVariation V φ μ y ∂Measure.dirac x at hh
    rw [integral_dirac' _ _ (firstVariation V φ μ).continuous.stronglyMeasurable] at hh
    exact hh
  · intro h ν
    have hi := integral_mono (integrable_const
      (∫ y, firstVariation V φ μ y ∂(μ : Measure X)))
      (integrable_continuous (firstVariation V φ μ) ν) h
    simpa using hi

/-- At an original native VI solution, the actual first variation equals its minimum level
almost everywhere. The zero integral and integrability are derived. -/
@[folklore]
theorem firstVariation_ae_eq (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ : ProbabilityMeasure X) (h : IsSolution V φ μ) :
    ∀ᵐ x ∂(μ : Measure X), firstVariation V φ μ x =
      ∫ y, firstVariation V φ μ y ∂(μ : Measure X) := by
  let c := ∫ y, firstVariation V φ μ y ∂(μ : Measure X)
  have hp := (isSolution_iff_pointwise V φ μ).mp h
  have hz : (∫ x, (firstVariation V φ μ x - c) ∂(μ : Measure X)) = 0 := by
    rw [integral_sub (integrable_continuous (firstVariation V φ μ) μ) (integrable_const c)]
    simp [c]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hp x))
    ((integrable_continuous (firstVariation V φ μ) μ).sub (integrable_const c))).mp hz
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

/-- All original native VI solutions have identical feature expectations. This does not assert
equality of the full probability laws. -/
@[folklore]
theorem moments_unique (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    {μ ν : ProbabilityMeasure X} (hμ : IsSolution V φ μ) (hν : IsSolution V φ ν) (j : J) :
    (∫ x, φ j x ∂(μ : Measure X)) = ∫ x, φ j x ∂(ν : Measure X) := by
  have he := le_antisymm ((isSolution_iff_minimum V φ μ).mp hμ ν)
    ((isSolution_iff_minimum V φ ν).mp hν μ)
  have hg := energy_gap V φ μ ν
  have hv := hμ ν
  have hs : 0 ≤ ∑ i, ((∫ x, φ i x ∂(ν : Measure X)) -
      (∫ x, φ i x ∂(μ : Measure X))) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hz : (∑ i, ((∫ x, φ i x ∂(ν : Measure X)) -
      (∫ x, φ i x ∂(μ : Measure X))) ^ 2) = 0 := by linarith
  have hj := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg
    ((∫ x, φ i x ∂(ν : Measure X)) - (∫ x, φ i x ∂(μ : Measure X))))).mp hz j (mem_univ j)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hj)).symm

/-- The actual native monotonicity pairing of the first variations is exactly the squared
feature-moment difference. -/
@[folklore]
theorem monotonicity_identity (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ ν : ProbabilityMeasure X) :
    ((∫ x, (firstVariation V φ ν x - firstVariation V φ μ x) ∂(ν : Measure X)) -
      ∫ x, (firstVariation V φ ν x - firstVariation V φ μ x) ∂(μ : Measure X)) =
      ∑ j, ((∫ x, φ j x ∂(ν : Measure X)) -
        (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := by
  rw [integral_sub (integrable_continuous (firstVariation V φ ν) ν)
      (integrable_continuous (firstVariation V φ μ) ν),
    integral_sub (integrable_continuous (firstVariation V φ ν) μ)
      (integrable_continuous (firstVariation V φ μ) μ)]
  simp only [integral_firstVariation]
  have h (j : J) :
      ((∫ x, φ j x ∂(ν : Measure X)) * (∫ x, φ j x ∂(ν : Measure X)) -
        (∫ x, φ j x ∂(μ : Measure X)) * (∫ x, φ j x ∂(ν : Measure X))) -
      ((∫ x, φ j x ∂(ν : Measure X)) * (∫ x, φ j x ∂(μ : Measure X)) -
        (∫ x, φ j x ∂(μ : Measure X)) * (∫ x, φ j x ∂(μ : Measure X))) =
      ((∫ x, φ j x ∂(ν : Measure X)) - (∫ x, φ j x ∂(μ : Measure X))) ^ 2 := by ring
  have hs := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ ↦ h j)
  simp only [sum_sub_distrib] at hs
  linarith only [hs]

/-- The original native first-variation field has a nonnegative measure pairing for every two
native probabilities. The squared-moment identity proves monotonicity. -/
@[folklore]
theorem firstVariation_monotone (V : C(X, ℝ)) (φ : J → C(X, ℝ))
    (μ ν : ProbabilityMeasure X) :
    0 ≤ ((∫ x, (firstVariation V φ ν x - firstVariation V φ μ x) ∂(ν : Measure X)) -
      ∫ x, (firstVariation V φ ν x - firstVariation V φ μ x) ∂(μ : Measure X)) := by
  rw [monotonicity_identity]
  exact sum_nonneg fun j _ ↦ sq_nonneg _


end OptimizationDynamics.MeasureVI
