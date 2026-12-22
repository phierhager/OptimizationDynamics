/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Kernel.Feller
import Mathlib.MeasureTheory.Measure.Portmanteau
import OptimizationDynamics.Meta.Provenance

/-! # Invariant probabilities from original Foster–Lyapunov drift

A weakly continuous original Markov kernel, a continuous function with compact
sublevel sets, and an additive geometric drift inequality construct an actual
invariant probability with a finite moment. The drift derives tightness of the
actual Cesàro laws; native Prokhorov and Portmanteau provide their weak limit and
its moment bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsMarkovKernel K]

/-- Integrating the original additive drift controls one step of the actual law. -/
theorem lintegral_probabilityPush_drift {V : S → ℝ≥0} (hV : Measurable V) (a b : ℝ≥0)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ a * (V x : ℝ≥0∞) + b)
    (μ : ProbabilityMeasure S) :
    ∫⁻ y, (V y : ℝ≥0∞) ∂(probabilityPush K μ : Measure S) ≤
      a * (∫⁻ x, (V x : ℝ≥0∞) ∂(μ : Measure S)) + b := by
  have hm := hV.coe_nnreal_ennreal
  change ∫⁻ y, (V y : ℝ≥0∞) ∂(μ : Measure S).bind K ≤ _
  rw [Measure.lintegral_bind K.aemeasurable hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ∂(μ : Measure S)
      ≤ ∫⁻ x, a * (V x : ℝ≥0∞) + b ∂(μ : Measure S) := lintegral_mono hD
    _ = _ := by rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ hm, MeasureTheory.lintegral_const, measure_univ, mul_one]

/-- A scalar drift bound propagates along every actual marginal law. -/
theorem lintegral_iterate_probabilityPush_le {V : S → ℝ≥0} (hV : Measurable V) (a b M : ℝ≥0)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ a * (V x : ℝ≥0∞) + b)
    (hM : a * M + b ≤ M) (μ : ProbabilityMeasure S)
    (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂(μ : Measure S) ≤ M) (n : ℕ) :
    ∫⁻ x, (V x : ℝ≥0∞) ∂((probabilityPush K)^[n] μ : Measure S) ≤ M := by
  induction n with
  | zero => exact hμ
  | succ n ih =>
    rw [iterate_succ_apply']
    refine (lintegral_probabilityPush_drift K hV a b hD _).trans ?_
    calc
      _ ≤ (a : ℝ≥0∞) * M + b := by gcongr
      _ ≤ M := by exact_mod_cast hM

/-- The same moment bound holds for the actual Cesàro laws. -/
theorem lintegral_cesaro_iterate_probabilityPush_le {V : S → ℝ≥0} (hV : Measurable V)
    (a b M : ℝ≥0) (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ a * (V x : ℝ≥0∞) + b)
    (hM : a * M + b ≤ M) (μ : ProbabilityMeasure S)
    (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂(μ : Measure S) ≤ M) (n : ℕ) :
    ∫⁻ x, (V x : ℝ≥0∞) ∂(ProbabilityMeasure.cesaro
      (fun i ↦ (probabilityPush K)^[i] μ) n : Measure S) ≤ M := by
  rw [ProbabilityMeasure.lintegral_cesaro]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _i ∈ range (n + 1), (M : ℝ≥0∞) := by
      gcongr with i _
      exact lintegral_iterate_probabilityPush_le K hV a b M hD hM μ hμ i
    _ = M := by
      simp [card_range, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel]

end ProbabilityTheory.Kernel

namespace MeasureTheory

variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S]

/-- Compact sublevels and a uniform original moment bound imply tightness.
The measure family need not be a family of probabilities. -/
@[folklore]
theorem isTightMeasureSet_of_lintegral_le {V : S → ℝ≥0} (hV : Measurable V)
    (hcompact : ∀ R : ℝ≥0, IsCompact {x | V x ≤ R}) (M : ℝ≥0)
    {μs : Set (Measure S)} (hM : ∀ μ ∈ μs, ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≤ M) :
    IsTightMeasureSet μs := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have ht : Tendsto (fun n : ℕ ↦ (M : ℝ≥0∞) / n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
      (a := (M : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
  obtain ⟨n, hn, hne⟩ := ((ht.eventually (eventually_lt_nhds hε)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨{x | V x ≤ (n : ℝ≥0)}, hcompact _, fun μ hμ ↦ ?_⟩
  calc
    μ ({x | V x ≤ (n : ℝ≥0)}ᶜ) ≤ μ {x | (n : ℝ≥0∞) ≤ V x} := by
      apply measure_mono
      intro x hx
      have hx' : (n : ℝ≥0) < V x := lt_of_not_ge hx
      exact_mod_cast hx'.le
    _ ≤ (∫⁻ x, (V x : ℝ≥0∞) ∂μ) / n :=
      meas_ge_le_lintegral_div hV.coe_nnreal_ennreal.aemeasurable
        (by exact_mod_cast hne.ne') (ENNReal.natCast_ne_top n)
    _ ≤ (M : ℝ≥0∞) / n := ENNReal.div_le_div_right (hM μ hμ) _
    _ ≤ ε := hn.le

/-- Native Portmanteau passes a uniform continuous nonnegative moment bound to
the weak limit, even when the moment function is unbounded. -/
theorem ProbabilityMeasure.lintegral_le_of_tendsto [OpensMeasurableSpace S]
    [HasOuterApproxClosed S]
    {μs : ℕ → ProbabilityMeasure S} {μ : ProbabilityMeasure S}
    (hlim : Tendsto μs atTop (𝓝 μ)) {V : S → ℝ≥0} (hV : Continuous V) (M : ℝ≥0)
    (hM : ∀ n, ∫⁻ x, (V x : ℝ≥0∞) ∂(μs n : Measure S) ≤ M) :
    ∫⁻ x, (V x : ℝ≥0∞) ∂(μ : Measure S) ≤ M := by
  have hp := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (NNReal.continuous_coe.comp hV) (fun x ↦ (V x).coe_nonneg)
    (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)
  simp only [Function.comp_apply, ENNReal.ofReal_coe_nnreal] at hp
  exact hp.trans (liminf_le_of_le (by isBoundedDefault) fun c hc ↦ by
    obtain ⟨n, hn⟩ := hc.exists
    exact hn.trans (hM n))

end MeasureTheory

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MetricSpace S]
  [TopologicalSpace.SeparableSpace S] [BorelSpace S] (K : Kernel S S) [IsMarkovKernel K]

/-- **Foster–Lyapunov invariant probability.** Original weakly continuous kernel
rows and a continuous, inf-compact additive geometric drift function construct an
actual native invariant probability with a finite moment. Tightness, a weakly
convergent subsequence, and the invariant law are all conclusions. -/
@[main_result, folklore]
theorem foster_lyapunov_invariant_probability
    (hK : Continuous (fun x ↦ (K x).toProbabilityMeasure)) {V : S → ℝ≥0}
    (hV : Continuous V) (hcompact : ∀ R : ℝ≥0, IsCompact {x | V x ≤ R})
    (a b : ℝ≥0) (ha : a < 1)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ a * (V x : ℝ≥0∞) + b) (x₀ : S) :
    ∃ μ : ProbabilityMeasure S, K.Invariant (μ : Measure S) ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂(μ : Measure S) ≤ (V x₀ + b / (1 - a) : ℝ≥0) := by
  let M : ℝ≥0 := V x₀ + b / (1 - a)
  have hM : a * M + b ≤ M := by
    apply NNReal.coe_le_coe.mp
    have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
    change (a : ℝ) * ((V x₀ : ℝ) + ↑(b / (1 - a))) + b ≤
      (V x₀ : ℝ) + ↑(b / (1 - a))
    rw [NNReal.coe_div, NNReal.coe_sub ha.le, NNReal.coe_one]
    have heq : (1 - (a : ℝ)) * ((b : ℝ) / (1 - a)) = b :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr ha'.ne')
    nlinarith [(V x₀).coe_nonneg]
  let μ₀ := (Measure.dirac x₀).toProbabilityMeasure
  have hμ₀ : ∫⁻ x, (V x : ℝ≥0∞) ∂(μ₀ : Measure S) ≤ M := by
    simpa only [μ₀, Measure.coe_toProbabilityMeasure, lintegral_dirac] using
      (show (V x₀ : ℝ≥0∞) ≤ M by exact_mod_cast le_add_right (le_refl (V x₀)))
  have hb (n : ℕ) := lintegral_cesaro_iterate_probabilityPush_le K hV.measurable a b M hD hM
    μ₀ hμ₀ n
  have ht := isTightMeasureSet_of_lintegral_le hV.measurable hcompact M
    (μs := range (fun n ↦ (ProbabilityMeasure.cesaro
      (fun i ↦ (probabilityPush K)^[i] μ₀) n : Measure S)))
    (by rintro μ ⟨n, rfl⟩; exact hb n)
  obtain ⟨μ, hμ, φ, _, hlim⟩ := krylov_bogoliubov_invariant_probability K hK μ₀ ht
  exact ⟨μ, hμ, ProbabilityMeasure.lintegral_le_of_tendsto hlim hV M (fun n ↦ hb (φ n))⟩

end ProbabilityTheory.Kernel
