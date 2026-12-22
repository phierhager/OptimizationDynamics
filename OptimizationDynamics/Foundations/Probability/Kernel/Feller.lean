/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weakly continuous kernel actions and actual Cesàro laws

The probability action uses native measure–kernel composition. Weak continuity of
the original rows makes this action weakly continuous. Actual orbit averages have
a vanishing transition defect; tightness then produces an invariant probability
by the native Prokhorov theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {S : Type*} [MeasurableSpace S]

/-- The average of the first `n + 1` original probability laws. -/
noncomputable def cesaro (μ : ℕ → ProbabilityMeasure S) (n : ℕ) : ProbabilityMeasure S :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ range (n + 1), (μ i : Measure S), by
    constructor
    simp [Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel]⟩

theorem integral_cesaro (μ : ℕ → ProbabilityMeasure S) (n : ℕ) (g : S → ℝ)
    (hg : ∀ i, Integrable g (μ i : Measure S)) :
    ∫ x, g x ∂(cesaro μ n : Measure S) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), ∫ x, g x ∂(μ i : Measure S) := by
  simp only [cesaro, coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (fun i _ ↦ hg i)]

theorem lintegral_cesaro (μ : ℕ → ProbabilityMeasure S) (n : ℕ) (g : S → ℝ≥0∞) :
    ∫⁻ x, g x ∂(cesaro μ n : Measure S) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ range (n + 1), ∫⁻ x, g x ∂(μ i : Measure S) := by
  simp [cesaro, lintegral_smul_measure, lintegral_finsetSum_measure]

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsMarkovKernel K]

/-- The original kernel acting on native probability measures. -/
noncomputable def probabilityPush (μ : ProbabilityMeasure S) : ProbabilityMeasure S :=
  ⟨K ∘ₘ (μ : Measure S), inferInstance⟩

theorem integral_probabilityPush (μ : ProbabilityMeasure S) (g : S → ℝ)
    (hg : Integrable g (probabilityPush K μ : Measure S)) :
    ∫ y, g y ∂(probabilityPush K μ : Measure S) =
      ∫ x, ∫ y, g y ∂K x ∂(μ : Measure S) := by
  exact Kernel.integral_comp (κ := Kernel.const Unit (μ : Measure S)) (η := K) (a := ()) hg

variable [TopologicalSpace S] [OpensMeasurableSpace S]

/-- A weakly continuous original family of rows acts continuously on probabilities. -/
@[folklore]
theorem continuous_probabilityPush
    (hK : Continuous (fun x ↦ (K x).toProbabilityMeasure)) :
    Continuous (probabilityPush K) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have hc : Continuous (fun x ↦ ∫ y, g y ∂K x) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hK
  have hb (x : S) : ‖∫ y, g y ∂K x‖ ≤ ‖g‖ := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K x) (.of_forall g.norm_coe_le_norm)
  let Kg : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨_, hc⟩ (2 * ‖g‖)
    (fun x y ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        change ‖∫ y, g y ∂K x‖ + ‖∫ z, g z ∂K y‖ ≤ _
        linarith [hb x, hb y]))
  have heq (μ : ProbabilityMeasure S) :
      ∫ y, g y ∂(probabilityPush K μ : Measure S) = ∫ x, Kg x ∂(μ : Measure S) :=
    integral_probabilityPush K μ g (g.integrable _)
  simp_rw [heq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction Kg

/-- The exact transition defect of the actual averaged orbit telescopes to two
endpoint laws. Neither convergence nor invariance of any input law is required. -/
theorem integral_cesaro_probabilityPush_sub (μ : ProbabilityMeasure S) (g : S →ᵇ ℝ) (n : ℕ) :
    (∫ x, g x ∂(probabilityPush K (ProbabilityMeasure.cesaro
      (fun i ↦ (probabilityPush K)^[i] μ) n) : Measure S)) -
      (∫ x, g x ∂(ProbabilityMeasure.cesaro
        (fun i ↦ (probabilityPush K)^[i] μ) n : Measure S)) =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ((∫ x, g x ∂((probabilityPush K)^[n + 1] μ : Measure S)) -
          ∫ x, g x ∂(μ : Measure S)) := by
  have hi (ν : ProbabilityMeasure S) :
      Integrable (fun x ↦ ∫ y, g y ∂K x) (ν : Measure S) := by
    have h := (g.integrable (probabilityPush K ν : Measure S)).integral_comp
      (κ := Kernel.const Unit (ν : Measure S)) (η := K) (a := ())
    simpa only [Kernel.const_apply] using h
  rw [integral_probabilityPush K _ g (g.integrable _),
    ProbabilityMeasure.integral_cesaro _ _ _ (fun i ↦ hi _),
    ProbabilityMeasure.integral_cesaro _ _ _ (fun i ↦ g.integrable _), ← mul_sub]
  congr 1
  have hstep (i : ℕ) :
      (∫ x, ∫ y, g y ∂K x ∂((probabilityPush K)^[i] μ : Measure S)) =
        ∫ y, g y ∂((probabilityPush K)^[i + 1] μ : Measure S) := by
    rw [iterate_succ_apply']
    exact (integral_probabilityPush K _ g (g.integrable _)).symm
  simp_rw [hstep, ← sum_sub_distrib]
  exact sum_range_sub (fun i ↦ ∫ x, g x ∂((probabilityPush K)^[i] μ : Measure S)) (n + 1)

/-- The transition defect of the actual Cesàro laws tends to zero for every
bounded continuous test function. -/
theorem tendsto_integral_cesaro_probabilityPush_sub (μ : ProbabilityMeasure S) (g : S →ᵇ ℝ) :
    Tendsto (fun n ↦
      (∫ x, g x ∂(probabilityPush K (ProbabilityMeasure.cesaro
        (fun i ↦ (probabilityPush K)^[i] μ) n) : Measure S)) -
        ∫ x, g x ∂(ProbabilityMeasure.cesaro
          (fun i ↦ (probabilityPush K)^[i] μ) n : Measure S)) atTop (𝓝 0) := by
  have hb (ν : ProbabilityMeasure S) : ‖∫ x, g x ∂(ν : Measure S)‖ ≤ ‖g‖ := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (ν : Measure S)) (.of_forall g.norm_coe_le_norm)
  have hc : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖g‖)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖g‖)
  refine squeeze_zero_norm (fun n ↦ ?_) hc
  rw [integral_cesaro_probabilityPush_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_sub_le _ _).trans (by linarith [hb ((probabilityPush K)^[n + 1] μ), hb μ])

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MetricSpace S]
  [TopologicalSpace.SeparableSpace S] [BorelSpace S]
  (K : Kernel S S) [IsMarkovKernel K]

/-- **Krylov–Bogoliubov invariant probability.** Weak continuity of the original
kernel and tightness of its actual Cesàro orbit produce a native invariant
probability and a convergent subsequence of those same orbit averages. -/
@[main_result, folklore]
theorem krylov_bogoliubov_invariant_probability
    (hK : Continuous (fun x ↦ (K x).toProbabilityMeasure)) (μ₀ : ProbabilityMeasure S)
    (htight : IsTightMeasureSet (range (fun n ↦ (ProbabilityMeasure.cesaro
      (fun i ↦ (probabilityPush K)^[i] μ₀) n : Measure S)))) :
    ∃ μ : ProbabilityMeasure S, K.Invariant (μ : Measure S) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ ProbabilityMeasure.cesaro
          (fun i ↦ (probabilityPush K)^[i] μ₀) (φ n)) atTop (𝓝 μ) := by
  let σ : ℕ → ProbabilityMeasure S := ProbabilityMeasure.cesaro
    (fun i ↦ (probabilityPush K)^[i] μ₀)
  have htc : IsTightMeasureSet {((ν : ProbabilityMeasure S) : Measure S) | ν ∈ range σ} := by
    convert htight using 1
    ext ν
    simp [σ]
  obtain ⟨μ, _, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htc).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hp := (continuous_probabilityPush K hK).tendsto μ |>.comp hlim
  have heq : (probabilityPush K μ).toFiniteMeasure = μ.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro g
    have hg := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
    have hd := (tendsto_integral_cesaro_probabilityPush_sub K μ₀ g).comp hφ.tendsto_atTop
    have ht := (hg.tendsto _ |>.comp hp).sub (hg.tendsto _ |>.comp hlim)
    exact sub_eq_zero.mp (tendsto_nhds_unique ht hd)
  refine ⟨μ, ?_, φ, hφ, hlim⟩
  exact congrArg FiniteMeasure.toMeasure heq

/-- Every weakly continuous Markov kernel on a nonempty compact separable metric
space has an invariant probability, constructed from an arbitrary initial state. -/
@[main_result, folklore]
theorem compact_feller_invariant_probability [CompactSpace S]
    (hK : Continuous (fun x ↦ (K x).toProbabilityMeasure)) (x₀ : S) :
    ∃ μ : ProbabilityMeasure S, K.Invariant (μ : Measure S) := by
  have ht : IsTightMeasureSet (range (fun n ↦ (ProbabilityMeasure.cesaro
      (fun i ↦ (probabilityPush K)^[i]
        (Measure.dirac x₀).toProbabilityMeasure) n : Measure S))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun ε _ ↦ ⟨univ, isCompact_univ, by simp⟩
  obtain ⟨μ, hμ, _⟩ := krylov_bogoliubov_invariant_probability K hK _ ht
  exact ⟨μ, hμ⟩

end ProbabilityTheory.Kernel
