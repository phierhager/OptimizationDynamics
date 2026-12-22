/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoIntegral
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry

/-! # Multidimensional Itô Product Expectation and Weighted Energy Identities

This module develops the general multidimensional `L²` Itô calculus foundation for BSDEs,
coupled FBSDEs, and first- and second-order stochastic adjoint equations on an arbitrary filtered
probability space `(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional orthogonal filtered Brownian
system `W` (`IsOrthogonalFilteredBrownian W ℱ μ`) and state dimension `d : ℕ`
(`MultiState d = EuclideanSpace ℝ (Fin d)`).

## Main definitions

* `frobInner` / `frobNormSq`: Frobenius inner product and squared norm of `d × m` arrays.
* `HasMultiMRT`: multidimensional Brownian martingale representation property on `[0, T]`.

## Main results

* `multi_predictable_slice_measurable` / `multi_predictableL2_slice_stronglyMeasurable`:
  predictable slice measurability for arbitrary filtrations `ℱ`.
* `multiItoProduct_expected_subinterval` / `multiItoProduct_expected_eq`: unconditional
  multidimensional `L²` Itô product expectation formula on any subinterval `[s, t] ⊆ [0, T]`.
* `multi_bsde_energy_subinterval`: unweighted `L²` backward energy identity.
* `multi_bsde_exp_energy_subinterval`: exponentially weighted `L²` backward energy identity
  for multidimensional backward Itô processes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim

section PredictableAndFrobenius

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Frobenius inner product of two `d × m` real matrices represented as `Fin d → Fin m → ℝ`. -/
def frobInner {d m : ℕ} (A B : Fin d → Fin m → ℝ) : ℝ :=
  ∑ a : Fin d, ∑ j : Fin m, A a j * B a j

/-- Squared Frobenius norm `∑_{a, j} (A a j)²`. -/
def frobNormSq {d m : ℕ} (A : Fin d → Fin m → ℝ) : ℝ :=
  frobInner A A

lemma frobNormSq_nonneg {d m : ℕ} (A : Fin d → Fin m → ℝ) : 0 ≤ frobNormSq A := by
  dsimp only [frobNormSq, frobInner]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

lemma frobNormSq_eq_sum_sq {d m : ℕ} (A : Fin d → Fin m → ℝ) :
    frobNormSq A = ∑ a : Fin d, ∑ j : Fin m, (A a j) ^ 2 := by
  simp only [frobNormSq, frobInner, sq]

lemma frobInner_symm {d m : ℕ} (A B : Fin d → Fin m → ℝ) :
    frobInner A B = frobInner B A :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma frobInner_self_eq_zero_iff {d m : ℕ} (A : Fin d → Fin m → ℝ) :
    frobNormSq A = 0 ↔ ∀ a j, A a j = 0 := by
  rw [frobNormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h a j
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h a (Finset.mem_univ a)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp ha
  · intro h a _; exact Finset.sum_eq_zero fun j _ ↦ by simp [h a j]

/-- Freezing time maps `ℱ s` measurably into `ℱ.predictable` for any filtration `ℱ`. -/
theorem multi_predictable_slice_measurable (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    Measurable[ℱ s, ℱ.predictable] (fun ω : Ω ↦ (s, ω)) := by
  apply Measurable.of_comap_le
  rw [← generateFrom_predictableRect]
  refine MeasurableSpace.comap_le_iff_le_map.mpr (MeasurableSpace.generateFrom_le fun S hS ↦ ?_)
  change MeasurableSet[ℱ s] ((fun ω ↦ (s, ω)) ⁻¹' S)
  rcases hS with ⟨F₀, hF₀, rfl⟩ | ⟨a, b, _hab, F, hF, rfl⟩
  · by_cases hs : s = 0
    · subst hs; convert hF₀; ext ω; simp [Set.mem_singleton_iff]
    · convert MeasurableSet.empty; ext ω; simp [hs]
  · by_cases hmem : a < s ∧ s ≤ b
    · convert ℱ.mono hmem.1.le F hF
      ext ω; simp [Set.mem_Ioc, hmem]
    · convert MeasurableSet.empty
      ext ω; simp [Set.mem_Ioc, hmem]

omit [IsProbabilityMeasure μ] in
/-- Every fixed-time slice `ω ↦ φ (s, ω)` of a predictable `L²` process is `ℱ s`-strongly
measurable. -/
theorem multi_predictableL2_slice_stronglyMeasurable {T : ℝ≥0}
    (φ : PredictableL2 μ ℱ T) (s : ℝ≥0) :
    StronglyMeasurable[ℱ s] (fun ω ↦ φ (s, ω)) :=
  (Lp.stronglyMeasurable φ).comp_measurable (multi_predictable_slice_measurable ℱ s)

lemma measurableSet_predictableRect_Ioc (a b : ℝ≥0) (F : Set Ω) (hF : MeasurableSet[ℱ a] F) :
    MeasurableSet[ℱ.predictable] (Set.Ioc a b ×ˢ F) := by
  by_cases hab : a < b
  · rw [← generateFrom_predictableRect]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, hab, F, hF, rfl⟩)
  · simp [Set.Ioc_eq_empty hab]

lemma itoContinuousMod_stronglyAdapted (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (T : ℝ≥0) (j : Fin m) (γ : PredictableL2 μ ℱ T) (s : ℝ≥0) :
    StronglyMeasurable[ℱ s] (itoContinuousMod T (hW.measurable j) γ s) :=
  (itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
    (hW.continuous_eval j) γ).stronglyAdapted s

lemma restrict_Ioc_le_timeMeasureT {T s t : ℝ≥0} (htT : t ≤ T) :
    timeMeasure.restrict (Set.Ioc s t) ≤ timeMeasureT T := by
  unfold timeMeasureT
  exact Measure.restrict_mono (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ s) htT) le_rfl

instance instIsFiniteMeasure_timeMeasure_Ioc (s t : ℝ≥0) :
    IsFiniteMeasure (timeMeasure.restrict (Set.Ioc s t)) :=
  ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩

lemma int_add_pt {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ x, (f x + g x) ∂ν = (∫ x, f x ∂ν) + ∫ x, g x ∂ν := integral_add hf hg

lemma memLp_int_mul {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x ↦ f x * g x) ν := hf.integrable_mul hg

lemma integrable_add_pt {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν := hf.add hg

lemma int_finset_sum {α ι : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  have := integral_finsetSum s hf
  simpa only [Finset.sum_apply] using this

/-- Conditional expectation pull-out identity in `L²(μ)` for any sub-σ-algebra `m' ≤ mΩ`. -/
theorem multi_integral_mul_condExp_eq {m' : MeasurableSpace Ω} (hm : m' ≤ mΩ)
    {f g : Ω → ℝ} (hf_m : StronglyMeasurable[m'] f)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    ∫ ω, f ω * (μ[g | m']) ω ∂μ = ∫ ω, f ω * g ω ∂μ := by
  have hfg : Integrable (f * g) μ := hf2.integrable_mul hg2
  change ∫ ω, f ω * (μ[g | m']) ω ∂μ = ∫ ω, (f * g) ω ∂μ
  rw [← integral_condExp (μ := μ) hm (f := f * g)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf_m hfg
    (hg2.integrable one_le_two)).symm

omit [IsProbabilityMeasure μ] in
/-- `MemLp 2` of `φ` on `trimMeasureT T ℱ` yields `MemLp 2` on `(timeMeasureT T).prod μ`. -/
theorem predictableL2_memLp_prod {T : ℝ≥0} (φ : PredictableL2 μ ℱ T) :
    MemLp (fun p : ℝ≥0 × Ω ↦ ⇑φ p) 2 ((timeMeasureT T).prod μ) := by
  have hsm : StronglyMeasurable[ℱ.predictable] (fun p ↦ ⇑φ p) := Lp.stronglyMeasurable φ
  have hsm_prod : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ⇑φ p) :=
    hsm.mono ℱ.predictable_le_prod
  have hnorm : ∫⁻ p, ‖⇑φ p‖ₑ ^ (2 : ℝ) ∂((timeMeasureT T).prod μ) =
      ∫⁻ p, ‖⇑φ p‖ₑ ^ (2 : ℝ) ∂(trimMeasureT (μ := μ) T ℱ) :=
    (lintegral_trim ℱ.predictable_le_prod (hsm.enorm.pow_const 2)).symm
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hsm_prod.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]; rw [hnorm]
  have hlt := (Lp.memLp φ).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable φ)] at hlt
  simpa only [ENNReal.toReal_ofNat] using hlt

/-- `Integrable` of `φ₁ * φ₂` on `(timeMeasure.restrict (Ioc s t)).prod μ`. -/
theorem predictableL2_mul_integrable_Ioc {T s t : ℝ≥0} (htT : t ≤ T)
    (φ₁ φ₂ : PredictableL2 μ ℱ T) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⇑φ₁ p * ⇑φ₂ p)
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
  have hle : (timeMeasure.restrict (Set.Ioc s t)).prod μ ≤ (timeMeasureT T).prod μ :=
    Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl
  exact ((predictableL2_memLp_prod φ₁).integrable_mul
    (predictableL2_memLp_prod φ₂)).mono_measure hle

omit [IsProbabilityMeasure μ] in
lemma multiState_memLp_coord {ξ : Ω → MultiState d} (hξ : MemLp ξ 2 μ) (a : Fin d) :
    MemLp (fun ω ↦ ξ ω a) 2 μ :=
  hξ.norm.mono'
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_aestronglyMeasurable
      hξ.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ ω) a)

omit [IsProbabilityMeasure μ] in
/-- Characterization of `MemLp 2` for `MultiState d`-valued functions via coordinate `MemLp 2`. -/
lemma multiState_memLp_of_coords {ξ : Ω → MultiState d}
    (hsm : AEStronglyMeasurable ξ μ)
    (hcoords : ∀ a : Fin d, MemLp (fun ω ↦ ξ ω a) 2 μ) :
    MemLp ξ 2 μ := by
  have hnorm : (fun ω ↦ ‖ξ ω‖ ^ 2) = fun ω ↦ ∑ a : Fin d, (ξ ω a) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]
  have hint : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ := by
    rw [hnorm]
    exact integrable_finsetSum Finset.univ fun a _ ↦ (hcoords a).integrable_sq
  have hnm : MemLp (fun ω ↦ ‖ξ ω‖) 2 μ :=
    (memLp_two_iff_integrable_sq hsm.norm).mpr (by simpa [Real.norm_eq_abs, sq_abs] using hint)
  rw [memLp_iff, ← eLpNorm_norm (hf := hsm)]; exact hnm.eLpNorm_lt_top

/-- `HasMultiMRT hW T` asserts the multidimensional Brownian martingale representation property
on `[0, T]` in `L²(μ; MultiState d)`. -/
def HasMultiMRT {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) : Prop :=
  ∀ ξ : Ω → MultiState d, StronglyMeasurable[ℱ T] ξ → MemLp ξ 2 μ →
    ∃ (Y₀ : Ω → MultiState d) (Z : Fin d → Fin m → PredictableL2 μ ℱ T),
      StronglyMeasurable[ℱ 0] Y₀ ∧ MemLp Y₀ 2 μ ∧
      ξ =ᵐ[μ] fun ω ↦ Y₀ ω + multiItoIntegralAt hW T Z T ω

lemma memLp_const_snd_prod {s t : ℝ≥0} {ξ : Ω → ℝ} (hξ : MemLp ξ 2 μ) :
    MemLp (fun p : ℝ≥0 × Ω ↦ ξ p.2) 2 ((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  have hfin : ∫⁻ p : ℝ≥0 × Ω, ‖ξ p.2‖ₑ ^ (2 : ℝ) ∂(μr.prod μ) < ⊤ := by
    rw [lintegral_prod _ ((hξ.aestronglyMeasurable.enorm.pow_const 2).comp_snd)]
    simp only [lintegral_const]
    refine ENNReal.mul_lt_top ?_ (measure_lt_top μr Set.univ)
    have hlt := hξ.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hξ.aestronglyMeasurable] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp
      (by simpa only [ENNReal.toReal_ofNat] using hlt)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hξ.aestronglyMeasurable.comp_snd]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

lemma memLp_time_slice_of_predictableL2 {T : ℝ≥0} (φ : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, MemLp (fun r : ℝ≥0 ↦ ⇑φ (r, ω)) 2 (timeMeasureT T) := by
  have hp := predictableL2_memLp_prod φ
  have hsm := (Lp.stronglyMeasurable φ).mono ℱ.predictable_le_prod
  filter_upwards [hp.integrable_sq.prod_left_ae] with ω hsq
  exact (memLp_two_iff_integrable_sq
    (hsm.comp_measurable measurable_prodMk_right).aestronglyMeasurable).mpr hsq

lemma scalarDriftMod_sub_ae {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (β : PredictableL2 μ ℱ T) :
    (fun ω ↦ scalarDriftMod T ℱ β t ω - scalarDriftMod T ℱ β s ω) =ᵐ[μ]
      fun ω ↦ ∫ r in Set.Ioc s t, ⇑β (r, ω) ∂timeMeasure := by
  have hsT : s ≤ T := hst.trans htT
  filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ β,
    memLp_time_slice_of_predictableL2 β] with ω hω hmem
  have hI : IntegrableOn (fun r ↦ ⇑β (r, ω)) (Set.Ioc 0 T) timeMeasure :=
    hmem.integrable one_le_two
  rw [hω t htT, hω s hsT]
  have hsp : (∫ r in Set.Ioc 0 t, ⇑β (r, ω) ∂timeMeasure) =
      (∫ r in Set.Ioc 0 s, ⇑β (r, ω) ∂timeMeasure) +
      (∫ r in Set.Ioc s t, ⇑β (r, ω) ∂timeMeasure) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hI.mono_set (Set.Ioc_subset_Ioc_right hsT))
      (hI.mono_set (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ s) htT))
  linarith

lemma scalarDriftMod_memLp_at {T t : ℝ≥0} (htT : t ≤ T) (β : PredictableL2 μ ℱ T) :
    MemLp (scalarDriftMod T ℱ β t) 2 μ := by
  have h0 := (scalarDriftMod_memLp_and_sq_le T ℱ β (zero_le : (0 : ℝ≥0) ≤ t) htT).1
  have hz : ∀ ω, scalarDriftMod T ℱ β 0 ω = 0 := fun ω ↦
    congrArg (fun x : MultiState 1 ↦ x 0)
      (multiDriftProcess_zero T ℱ (fun _ : Fin 1 ↦ β) ω)
  simpa [hz] using h0

end PredictableAndFrobenius

/-! ### 2. Subinterval Itô Product Expectation Formula -/

section ItoProduct

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

lemma scalar_drift_memLp_prod {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (β : PredictableL2 μ ℱ T) :
    MemLp (fun p : ℝ≥0 × Ω ↦ scalarDriftMod T ℱ β p.1 p.2 - scalarDriftMod T ℱ β s p.2) 2
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  have hsm_proc : StronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ scalarDriftMod T ℱ β p.1 p.2 - scalarDriftMod T ℱ β s p.2) := by
    have h1 := (scalarDriftMod_isStronglyPredictable T ℱ β).mono ℱ.predictable_le_prod
    have h2 : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ scalarDriftMod T ℱ β s p.2) :=
      ((scalarDriftMod_stronglyAdapted T ℱ β s).mono (ℱ.le s)).comp_measurable measurable_snd
    exact h1.sub h2
  have hbound_ae : ∀ᵐ ω ∂μ, ∀ r ∈ Set.Ioc s t,
      (scalarDriftMod T ℱ β r ω - scalarDriftMod T ℱ β s ω) ^ 2 ≤
        ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑β (u, ω)) ^ 2 ∂timeMeasure := by
    filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ β,
      memLp_time_slice_of_predictableL2 β] with ω hω hmem r hr
    have hI : Integrable (fun u ↦ ⇑β (u, ω)) (timeMeasureT T) := hmem.integrable one_le_two
    have hsub : scalarDriftMod T ℱ β r ω - scalarDriftMod T ℱ β s ω =
        ∫ u in Set.Ioc s r, ⇑β (u, ω) ∂timeMeasure := by
      rw [hω r (hr.2.trans htT), hω s (hst.trans htT)]
      have hsp := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hI.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (hst.trans htT)) le_rfl))
        (hI.mono_measure (Measure.restrict_mono
          (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ s) (hr.2.trans htT)) le_rfl))
      rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hr.1.le] at hsp
      linarith
    rw [hsub]
    have hmem_sr : MemLp (fun u ↦ ⇑β (u, ω)) 2 (timeMeasure.restrict (Set.Ioc s r)) :=
      hmem.mono_measure (Measure.restrict_mono
        (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ s) (hr.2.trans htT)) le_rfl)
    have hmem_st : MemLp (fun u ↦ ⇑β (u, ω)) 2 μr :=
      hmem.mono_measure (Measure.restrict_mono
        (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ s) htT) le_rfl)
    calc (∫ u in Set.Ioc s r, ⇑β (u, ω) ∂timeMeasure) ^ 2
        ≤ (timeMeasure.restrict (Set.Ioc s r)).real Set.univ *
            ∫ u in Set.Ioc s r, (⇑β (u, ω)) ^ 2 ∂timeMeasure :=
          MathFin.sq_integral_le_measureReal_mul hmem_sr
      _ ≤ ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑β (u, ω)) ^ 2 ∂timeMeasure := by
          rw [measureReal_def, Measure.restrict_apply_univ, timeMeasure_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hr.1.le))]
          exact mul_le_mul (by
              have : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr.2
              linarith)
            (setIntegral_mono_set hmem_st.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun _ hu ↦ ⟨hu.1, hu.2.trans hr.2⟩))
            (integral_nonneg fun _ ↦ sq_nonneg _)
            (sub_nonneg.mpr (by exact_mod_cast hst))
  have hβ_sq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (⇑β p) ^ 2) (μr.prod μ) :=
    (predictableL2_memLp_prod β).integrable_sq.mono_measure
      (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
  have hβ_int : Integrable (fun ω ↦ ∫ u in Set.Ioc s t, (⇑β (u, ω)) ^ 2 ∂timeMeasure) μ :=
    hβ_sq_prod.integral_prod_right
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦
      ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑β (u, p.2)) ^ 2 ∂timeMeasure) (μr.prod μ) :=
    (hβ_int.const_mul ((t : ℝ) - s)).comp_snd (μ := μr)
  have hsq_int : Integrable
      (fun p : ℝ≥0 × Ω ↦ (scalarDriftMod T ℱ β p.1 p.2 - scalarDriftMod T ℱ β s p.2) ^ 2)
      (μr.prod μ) := by
    refine hdom.mono' (hsm_proc.pow 2).aestronglyMeasurable ?_
    have hprod_ae : ∀ᵐ p : ℝ≥0 × Ω ∂(μr.prod μ), ∀ r ∈ Set.Ioc s t,
        (scalarDriftMod T ℱ β r p.2 - scalarDriftMod T ℱ β s p.2) ^ 2 ≤
          ((t : ℝ) - s) * ∫ u in Set.Ioc s t, (⇑β (u, p.2)) ^ 2 ∂timeMeasure :=
      Measure.quasiMeasurePreserving_snd.ae hbound_ae
    have hmem_fst : ∀ᵐ p : ℝ≥0 × Ω ∂(μr.prod μ), p.1 ∈ Set.Ioc s t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hprod_ae, hmem_fst] with p hp hmem
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp p.1 hmem
  exact (memLp_two_iff_integrable_sq hsm_proc.aestronglyMeasurable).mpr hsq_int

lemma scalar_ito_memLp_prod (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (j : Fin m) (γ : PredictableL2 μ ℱ T) :
    MemLp (fun p : ℝ≥0 × Ω ↦
      itoContinuousMod T (hW.measurable j) γ p.1 p.2 -
        itoContinuousMod T (hW.measurable j) γ s p.2) 2
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  let M : ℝ≥0 → Ω → ℝ := fun r ω ↦ itoContinuousMod T (hW.measurable j) γ r ω
  have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M p.1 p.2 - M s p.2) := by
    have h1 := (itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) γ).mono ℱ.predictable_le_prod
    have h2 : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M s p.2) :=
      ((itoContinuousMod_stronglyAdapted hW T j γ s).mono (ℱ.le s)).comp_measurable measurable_snd
    exact h1.sub h2
  have hM_mem : ∀ r ≤ T, MemLp (M r) 2 μ := fun r hr ↦
    (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) γ hr).symm
  let C : ENNReal := ∫⁻ z, ‖⇑γ z‖ₑ ^ (2 : ℝ) ∂(trimMeasureT (μ := μ) T ℱ)
  have h_energy : ∀ r ∈ Set.Ioc s t,
      ∫⁻ ω, ‖M r ω - M s ω‖ₑ ^ (2 : ℝ) ∂μ ≤ C := by
    intro r hr
    have hrT : r ≤ T := hr.2.trans htT
    have hdiff_mem : MemLp (fun ω ↦ M r ω - M s ω) 2 μ :=
      (hM_mem r hrT).sub (hM_mem s (hst.trans htT))
    have hsq_eq : (∫⁻ ω, ‖M r ω - M s ω‖ₑ ^ (2 : ℝ) ∂μ) =
        ENNReal.ofReal (∫ ω, (M r ω - M s ω) ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdiff_mem.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      have : ‖M r ω - M s ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖M r ω - M s ω‖ ^ (2 : ℕ)) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        norm_cast
      rw [this, Real.norm_eq_abs, sq_abs]
    rw [hsq_eq]
    have h_isom : ∫ ω, (M r ω - M s ω) ^ 2 ∂μ =
        ∫ z in Set.Ioc s r ×ˢ Set.univ, (⇑γ z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
      have hae : (fun ω ↦ M r ω - M s ω) =ᵐ[μ] fun ω ↦
          itoProcessCLM (hW.brownian j) T r (hW.measurable j) γ ω -
            itoProcessCLM (hW.brownian j) T s (hW.measurable j) γ ω := by
        filter_upwards [itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) γ hrT,
          itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) γ (hst.trans htT)] with ω h1 h2
        change itoContinuousMod T (hW.measurable j) γ r ω -
            itoContinuousMod T (hW.measurable j) γ s ω = _
        rw [h1, h2]
      have h_orth : ∫ ω, (M r ω - M s ω) ^ 2 ∂μ =
          (∫ ω, (M r ω) ^ 2 ∂μ) - (∫ ω, (M s ω) ^ 2 ∂μ) := by
        have hcross : ∫ ω, M s ω * (M r ω - M s ω) ∂μ = 0 := by
          have hce : μ[fun ω ↦ M r ω - M s ω | ℱ s] =ᵐ[μ] 0 := by
            have hm := itoIntegralProcessGen_isMartingale (hW.brownian j) T (hW.measurable j) γ
              hr.1.le
            filter_upwards [condExp_sub ((hM_mem r hrT).integrable one_le_two)
                ((hM_mem s (hst.trans htT)).integrable one_le_two) (ℱ s),
              condExp_congr_ae (m := ℱ s) (itoContinuousMod_modification (hW.brownian j) T
                (hW.measurable j) (hW.continuous_eval j) γ hrT),
              itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
                (hW.continuous_eval j) γ (hst.trans htT),
              condExp_of_stronglyMeasurable (ℱ.le s)
                (itoContinuousMod_stronglyAdapted hW T j γ s)
                ((hM_mem s (hst.trans htT)).integrable one_le_two) |>.eventuallyEq,
              hm] with ω hsub hc1 h2 hc2 hmart
            have hsub' : (μ[fun ω ↦ M r ω - M s ω | ℱ s]) ω =
                (μ[M r | ℱ s]) ω - (μ[M s | ℱ s]) ω := hsub
            rw [hsub', hc1, hmart, ← h2]
            have hc2' : (μ[M s | ℱ s]) ω = M s ω := hc2
            rw [hc2', sub_self]; rfl
          calc ∫ ω, M s ω * (M r ω - M s ω) ∂μ
              = ∫ ω, M s ω * (μ[fun ω' ↦ M r ω' - M s ω' | ℱ s]) ω ∂μ :=
                (multi_integral_mul_condExp_eq (ℱ.le s)
                  (itoContinuousMod_stronglyAdapted hW T j γ s)
                  (hM_mem s (hst.trans htT)) hdiff_mem).symm
            _ = 0 := (integral_congr_ae (hce.mono fun ω hω ↦ by
                  have h0 : (μ[fun ω' ↦ M r ω' - M s ω' | ℱ s]) ω = 0 := by
                    simpa only [Pi.zero_apply] using hω
                  rw [h0, mul_zero])).trans (by simp)
        have hexp : ∀ ω, (M r ω) ^ 2 - (M s ω) ^ 2 =
            (M r ω - M s ω) ^ 2 + 2 * (M s ω * (M r ω - M s ω)) := fun ω ↦ by ring
        have h1 := integral_congr_ae (ae_of_all μ hexp)
        rw [integral_sub (hM_mem r hrT).integrable_sq (hM_mem s (hst.trans htT)).integrable_sq,
          integral_add (f := fun ω ↦ (M r ω - M s ω) ^ 2)
            (g := fun ω ↦ 2 * (M s ω * (M r ω - M s ω)))
            hdiff_mem.integrable_sq
            (((hM_mem s (hst.trans htT)).integrable_mul hdiff_mem).const_mul 2),
          integral_const_mul, hcross] at h1
        linarith
      rw [h_orth]
      have hnorm_at : ∀ u ≤ T, ∫ ω, (M u ω) ^ 2 ∂μ =
          ∫ z in Set.Ioc 0 u ×ˢ Set.univ, (⇑γ z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
        intro u hu
        have hm_eq : (fun ω ↦ (M u ω) ^ 2) =ᵐ[μ] fun ω ↦
            (itoProcessCLM (hW.brownian j) T u (hW.measurable j) γ ω) ^ 2 :=
          (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) γ hu).mono fun ω h ↦ by
              dsimp only; rw [show M u ω = _ from h]
        rw [integral_congr_ae hm_eq]
        have h_in : ∫ ω, (itoProcessCLM (hW.brownian j) T u (hW.measurable j) γ ω) ^ 2 ∂μ =
            ‖itoProcessCLM (hW.brownian j) T u (hW.measurable j) γ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
        rw [h_in, itoProcessCLM_norm_sq (hW.brownian j) hu (hW.measurable j) γ]
      rw [hnorm_at r hrT, hnorm_at s (hst.trans htT)]
      have hsplit : Set.Ioc 0 r ×ˢ (Set.univ : Set Ω) =
          (Set.Ioc 0 s ×ˢ Set.univ) ∪ (Set.Ioc s r ×ˢ Set.univ) := by
        rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hr.1.le]
      have hdisj : Disjoint (Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) (Set.Ioc s r ×ˢ Set.univ) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le_of_gt h2.1.1) h1.1.2
      have hsq_trim : Integrable (fun z ↦ (⇑γ z) ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
        (Lp.memLp γ).integrable_sq
      have hms1 : MeasurableSet[ℱ.predictable] (Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_predictableRect_Ioc 0 s _ MeasurableSet.univ
      have hms2 : MeasurableSet[ℱ.predictable] (Set.Ioc s r ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_predictableRect_Ioc s r _ MeasurableSet.univ
      rw [hsplit, setIntegral_union hdisj hms2 hsq_trim.integrableOn hsq_trim.integrableOn]
      ring
    rw [h_isom, ofReal_integral_eq_lintegral_ofReal (Lp.memLp γ).integrable_sq.integrableOn
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    calc ∫⁻ z in Set.Ioc s r ×ˢ (Set.univ : Set Ω), ENNReal.ofReal ((⇑γ z) ^ 2)
            ∂(trimMeasureT (μ := μ) T ℱ)
        ≤ ∫⁻ z, ENNReal.ofReal ((⇑γ z) ^ 2) ∂(trimMeasureT (μ := μ) T ℱ) :=
          setLIntegral_le_lintegral _ _
      _ = C := by
          dsimp only [C]
          refine lintegral_congr fun z ↦ ?_
          have : ENNReal.ofReal ((⇑γ z) ^ 2) = ENNReal.ofReal (‖⇑γ z‖ ^ (2 : ℕ)) := by
            simp [Real.norm_eq_abs, sq_abs]
          rw [this, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          norm_cast
  have hfin : ∫⁻ p : ℝ≥0 × Ω, ‖M p.1 p.2 - M s p.2‖ₑ ^ (2 : ℝ) ∂(μr.prod μ) < ⊤ := by
    rw [lintegral_prod _ (hsm.enorm.pow_const 2).aemeasurable]
    calc ∫⁻ r, ∫⁻ ω, ‖M r ω - M s ω‖ₑ ^ (2 : ℝ) ∂μ ∂μr
        ≤ ∫⁻ _r, C ∂μr :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc h_energy)
      _ = C * μr Set.univ := lintegral_const C
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ (measure_lt_top μr Set.univ)
          have hlt := (Lp.memLp γ).eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable γ)] at hlt
          exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp
            (by simpa only [ENNReal.toReal_ofNat] using hlt)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hsm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
end ItoProduct
section CompleteProductAndEnergy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

private lemma timeMeasure_singleton_zero (r : ℝ≥0) : timeMeasure ({r} : Set ℝ≥0) = 0 := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  change (volume.comap ((↑) : ℝ≥0 → ℝ)) {r} = 0
  rw [hemb.comap_apply]; simp [Set.image_singleton]

private lemma scalar_drift_mul_drift_ptwise {s t : ℝ≥0}
    {f g : ℝ≥0 → ℝ}
    (hf : Integrable f (timeMeasure.restrict (Set.Ioc s t)))
    (hg : Integrable g (timeMeasure.restrict (Set.Ioc s t))) :
    (∫ u in Set.Ioc s t, f u ∂timeMeasure) * (∫ r in Set.Ioc s t, g r ∂timeMeasure) =
      ∫ r in Set.Ioc s t,
        ((∫ u in Set.Ioc s r, f u ∂timeMeasure) * g r +
          f r * (∫ u in Set.Ioc s r, g u ∂timeMeasure)) ∂timeMeasure := by
  let μt : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μt.prod μt) := hf.mul_prod hg
  have hm1 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hm2 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hp1 := hprod.indicator hm1
  have hp2 := hprod.indicator hm2
  have h_split :
      ∫ p : ℝ≥0 × ℝ≥0, f p.1 * g p.2 ∂(μt.prod μt) =
        ∫ p, ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator (fun p ↦ f p.1 * g p.2) p ∂(μt.prod μt) +
        ∫ p, ({p : ℝ≥0 × ℝ≥0 | p.1 < p.2}).indicator (fun p ↦ f p.1 * g p.2) p ∂(μt.prod μt) := by
    rw [← integral_add hp1 hp2]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases h : p.2 ≤ p.1
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have h_eq1 : (fun r ↦ ∫ u, ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator
        (fun p ↦ f p.1 * g p.2) (r, u) ∂μt) =ᵐ[μt]
      fun r ↦ f r * (∫ u in Set.Ioc s r, g u ∂timeMeasure) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h_fn : (fun u ↦ ({p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}).indicator
          (fun p ↦ f p.1 * g p.2) (r, u)) =
        (Set.Iic r).indicator (fun u ↦ f r * g u) := by
      ext u; by_cases hu : u ≤ r <;> simp [Set.mem_Iic, hu]
    have h_inter : Set.Ioc s t ∩ Set.Iic r = Set.Ioc s r := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hr.2⟩, h.2⟩⟩
    rw [h_fn, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, h_inter, integral_const_mul]
  have h_eq2 : (fun r ↦ ∫ u, ({p : ℝ≥0 × ℝ≥0 | p.1 < p.2}).indicator
        (fun p ↦ f p.1 * g p.2) (u, r) ∂μt) =ᵐ[μt]
      fun r ↦ (∫ u in Set.Ioc s r, f u ∂timeMeasure) * g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h_fn : (fun u ↦ ({p : ℝ≥0 × ℝ≥0 | p.1 < p.2}).indicator
          (fun p ↦ f p.1 * g p.2) (u, r)) =
        (Set.Iio r).indicator (fun u ↦ f u * g r) := by
      ext u; by_cases hu : u < r <;> simp [Set.mem_Iio, hu]
    have h_set : (Set.Ioc s t ∩ Set.Iio r : Set ℝ≥0) =ᵐ[timeMeasure] Set.Ioc s r := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null ?_ (timeMeasure_singleton_zero r),
        measure_mono_null ?_ (timeMeasure_singleton_zero r)⟩
      · intro x ⟨hx1, hx2⟩; exact False.elim (hx2 ⟨hx1.1.1, hx1.2.le⟩)
      · intro x ⟨hx1, hx2⟩
        by_contra hne
        exact hx2 ⟨⟨hx1.1, hx1.2.trans hr.2⟩,
          lt_of_le_of_ne hx1.2 (fun h ↦ hne (Set.mem_singleton_iff.mpr (Subtype.ext h)))⟩
    rw [h_fn, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_comm, setIntegral_congr_set h_set, integral_mul_const]
  have hint1 : Integrable (fun r ↦ f r * ∫ u in Set.Ioc s r, g u ∂timeMeasure) μt :=
    hp1.integral_prod_left.congr h_eq1
  have hint2 : Integrable (fun r ↦ (∫ u in Set.Ioc s r, f u ∂timeMeasure) * g r) μt :=
    hp2.integral_prod_right.congr h_eq2
  rw [← integral_prod_mul f g, h_split, integral_prod _ hp1, integral_prod_symm _ hp2,
    integral_congr_ae h_eq1, integral_congr_ae h_eq2, add_comm]
  exact (integral_add hint2 hint1).symm

private lemma scalar_past_mul_drift_inc_eq {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {ξ : Ω → ℝ} (hξ : MemLp ξ 2 μ) (β : PredictableL2 μ ℱ T) :
    ∫ ω, ξ ω * (scalarDriftMod T ℱ β t ω - scalarDriftMod T ℱ β s ω) ∂μ =
      ∫ r in Set.Ioc s t, (∫ ω, ξ ω * ⇑β (r, ω) ∂μ) ∂timeMeasure := by
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  have hβ_mem_r : MemLp (fun p : ℝ≥0 × Ω ↦ ⇑β p) 2 (μr.prod μ) :=
    (predictableL2_memLp_prod β).mono_measure
      (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ξ p.2 * ⇑β p) (μr.prod μ) :=
    (memLp_const_snd_prod hξ).integrable_mul hβ_mem_r
  have h1 : ∫ ω, ξ ω * (scalarDriftMod T ℱ β t ω - scalarDriftMod T ℱ β s ω) ∂μ =
      ∫ ω, (∫ r, ξ ω * ⇑β (r, ω) ∂μr) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [scalarDriftMod_sub_ae hst htT β] with ω hω
    rw [hω, ← integral_const_mul]
  rw [h1, ← integral_integral_swap hprod_int]

private lemma scalar_drift_mul_ito_inc_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (j : Fin m) (β γ : PredictableL2 μ ℱ T) :
    ∫ ω, (scalarDriftMod T ℱ β t ω - scalarDriftMod T ℱ β s ω) *
        (itoContinuousMod T (hW.measurable j) γ t ω -
          itoContinuousMod T (hW.measurable j) γ s ω) ∂μ =
      ∫ r in Set.Ioc s t,
        (∫ ω, ⇑β (r, ω) *
          (itoContinuousMod T (hW.measurable j) γ r ω -
            itoContinuousMod T (hW.measurable j) γ s ω) ∂μ) ∂timeMeasure := by
  have hsT : s ≤ T := hst.trans htT
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  let M : ℝ≥0 → Ω → ℝ := fun r ω ↦ itoContinuousMod T (hW.measurable j) γ r ω
  have hM_mem : ∀ r ≤ T, MemLp (M r) 2 μ := fun r hr ↦
    (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) γ hr).symm
  have hΔM_mem : MemLp (fun ω ↦ M t ω - M s ω) 2 μ := (hM_mem t htT).sub (hM_mem s hsT)
  have hβ_mem_r : MemLp (fun p : ℝ≥0 × Ω ↦ ⇑β p) 2 (μr.prod μ) :=
    (predictableL2_memLp_prod β).mono_measure
      (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ⇑β p * (M t p.2 - M s p.2)) (μr.prod μ) :=
    hβ_mem_r.integrable_mul (memLp_const_snd_prod hΔM_mem)
  have h_eq1 : ∫ ω, (scalarDriftMod T ℱ β t ω - scalarDriftMod T ℱ β s ω) *
        (M t ω - M s ω) ∂μ =
      ∫ ω, (∫ r, ⇑β (r, ω) * (M t ω - M s ω) ∂μr) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [scalarDriftMod_sub_ae hst htT β] with ω hω
    rw [hω, ← integral_mul_const]
  rw [h_eq1, ← integral_integral_swap hprod_int]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  have h_sq_r : ∀ᵐ r ∂μr, Integrable (fun ω ↦ (⇑β (r, ω)) ^ 2) μ :=
    ae_mono (restrict_Ioc_le_timeMeasureT htT)
      (predictableL2_memLp_prod β).integrable_sq.prod_right_ae
  filter_upwards [h_sq_r, ae_restrict_mem measurableSet_Ioc] with r hr_sq hr
  have hβr_sm : StronglyMeasurable[ℱ r] (fun ω ↦ ⇑β (r, ω)) :=
    multi_predictableL2_slice_stronglyMeasurable β r
  have hβr_mem : MemLp (fun ω ↦ ⇑β (r, ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (hβr_sm.mono (ℱ.le r)).aestronglyMeasurable).mpr hr_sq
  have hce : μ[M t | ℱ r] =ᵐ[μ] M r := by
    have hmart := itoIntegralProcessGen_isMartingale (hW.brownian j) T (hW.measurable j) γ hr.2
    filter_upwards [hmart,
      condExp_congr_ae (m := ℱ r)
        (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) γ htT),
      itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) γ (hr.2.trans htT)] with ω h1 h2 h3
    exact h2.trans (h1.trans h3.symm)
  have hce_s : μ[M s | ℱ r] =ᵐ[μ] M s := by
    have hMs_sm : StronglyMeasurable[ℱ r] (M s) :=
      (itoContinuousMod_stronglyAdapted hW T j γ s).mono (ℱ.mono hr.1.le)
    exact (condExp_of_stronglyMeasurable (ℱ.le r) hMs_sm ((hM_mem s hsT).integrable one_le_two))
      |>.eventuallyEq
  have hce_sub : μ[fun ω ↦ M t ω - M s ω | ℱ r] =ᵐ[μ] fun ω ↦ M r ω - M s ω := by
    filter_upwards [condExp_sub ((hM_mem t htT).integrable one_le_two)
      ((hM_mem s hsT).integrable one_le_two) (ℱ r), hce, hce_s] with ω hs1 h1 h2
    have hs1' : (μ[fun ω ↦ M t ω - M s ω | ℱ r]) ω =
        (μ[M t | ℱ r]) ω - (μ[M s | ℱ r]) ω := hs1
    rw [hs1', h1, h2]
  calc ∫ ω, ⇑β (r, ω) * (M t ω - M s ω) ∂μ
      = ∫ ω, ⇑β (r, ω) * (μ[fun ω' ↦ M t ω' - M s ω' | ℱ r]) ω ∂μ :=
        (multi_integral_mul_condExp_eq (ℱ.le r) hβr_sm hβr_mem hΔM_mem).symm
    _ = ∫ ω, ⇑β (r, ω) * (M r ω - M s ω) ∂μ :=
        integral_congr_ae (hce_sub.mono fun ω hω ↦ by
          dsimp only; rw [hω])

private lemma scalar_drift_mul_drift_inc_eq {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (β₁ β₂ : PredictableL2 μ ℱ T) :
    ∫ ω, (scalarDriftMod T ℱ β₁ t ω - scalarDriftMod T ℱ β₁ s ω) *
        (scalarDriftMod T ℱ β₂ t ω - scalarDriftMod T ℱ β₂ s ω) ∂μ =
      ∫ r in Set.Ioc s t,
        (∫ ω, (scalarDriftMod T ℱ β₁ r ω - scalarDriftMod T ℱ β₁ s ω) * ⇑β₂ (r, ω) +
          ⇑β₁ (r, ω) * (scalarDriftMod T ℱ β₂ r ω - scalarDriftMod T ℱ β₂ s ω) ∂μ)
          ∂timeMeasure := by
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  have hβ1_r : MemLp (fun p : ℝ≥0 × Ω ↦ ⇑β₁ p) 2 (μr.prod μ) :=
    (predictableL2_memLp_prod β₁).mono_measure
      (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
  have hβ2_r : MemLp (fun p : ℝ≥0 × Ω ↦ ⇑β₂ p) 2 (μr.prod μ) :=
    (predictableL2_memLp_prod β₂).mono_measure
      (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
  have hi1 : Integrable (fun p : ℝ≥0 × Ω ↦
      (scalarDriftMod T ℱ β₁ p.1 p.2 - scalarDriftMod T ℱ β₁ s p.2) * ⇑β₂ p) (μr.prod μ) :=
    (scalar_drift_memLp_prod hst htT β₁).integrable_mul hβ2_r
  have hi2 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⇑β₁ p * (scalarDriftMod T ℱ β₂ p.1 p.2 - scalarDriftMod T ℱ β₂ s p.2)) (μr.prod μ) :=
    hβ1_r.integrable_mul (scalar_drift_memLp_prod hst htT β₂)
  have h_pt : ∀ᵐ ω ∂μ,
      (scalarDriftMod T ℱ β₁ t ω - scalarDriftMod T ℱ β₁ s ω) *
        (scalarDriftMod T ℱ β₂ t ω - scalarDriftMod T ℱ β₂ s ω) =
      ∫ r in Set.Ioc s t,
        ((scalarDriftMod T ℱ β₁ r ω - scalarDriftMod T ℱ β₁ s ω) * ⇑β₂ (r, ω) +
          ⇑β₁ (r, ω) * (scalarDriftMod T ℱ β₂ r ω - scalarDriftMod T ℱ β₂ s ω)) ∂timeMeasure := by
    filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ β₁,
      scalarDriftMod_eq_setIntegral_all T ℱ β₂,
      memLp_time_slice_of_predictableL2 β₁,
      memLp_time_slice_of_predictableL2 β₂] with ω h1 h2 hm1 hm2
    have hI1 : Integrable (fun r ↦ ⇑β₁ (r, ω)) (timeMeasureT T) := hm1.integrable one_le_two
    have hI2 : Integrable (fun r ↦ ⇑β₂ (r, ω)) (timeMeasureT T) := hm2.integrable one_le_two
    have hsub : ∀ {β : PredictableL2 μ ℱ T},
        (∀ u ≤ T, scalarDriftMod T ℱ β u ω = ∫ r in Set.Ioc 0 u, ⇑β (r, ω) ∂timeMeasure) →
        Integrable (fun r ↦ ⇑β (r, ω)) (timeMeasureT T) →
        ∀ u, s ≤ u → u ≤ T → scalarDriftMod T ℱ β u ω - scalarDriftMod T ℱ β s ω =
          ∫ r in Set.Ioc s u, ⇑β (r, ω) ∂timeMeasure := by
      intro β hb hI u hsu huT
      rw [hb u huT, hb s (hst.trans htT)]
      have hsp := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hI.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (hst.trans htT)) le_rfl))
        (hI.mono_measure (Measure.restrict_mono
          (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ s) huT) le_rfl))
      rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hsu] at hsp
      linarith
    rw [hsub h1 hI1 t hst htT, hsub h2 hI2 t hst htT]
    rw [scalar_drift_mul_drift_ptwise
        (hI1.mono_measure (restrict_Ioc_le_timeMeasureT htT))
        (hI2.mono_measure (restrict_Ioc_le_timeMeasureT htT))]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [hsub h1 hI1 r hr.1.le (hr.2.trans htT), hsub h2 hI2 r hr.1.le (hr.2.trans htT)]
  rw [integral_congr_ae h_pt]
  exact (integral_integral_swap (hi1.add hi2)).symm

private lemma scalar_ito_mul_ito_inc_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (j k : Fin m) (γ₁ γ₂ : PredictableL2 μ ℱ T) :
    ∫ ω, (itoContinuousMod T (hW.measurable j) γ₁ t ω -
            itoContinuousMod T (hW.measurable j) γ₁ s ω) *
          (itoContinuousMod T (hW.measurable k) γ₂ t ω -
            itoContinuousMod T (hW.measurable k) γ₂ s ω) ∂μ =
      if j = k then ∫ r in Set.Ioc s t, (∫ ω, ⇑γ₁ (r, ω) * ⇑γ₂ (r, ω) ∂μ) ∂timeMeasure else 0 := by
  have hsT : s ≤ T := hst.trans htT
  let M₁ : ℝ≥0 → Ω → ℝ := fun r ω ↦ itoContinuousMod T (hW.measurable j) γ₁ r ω
  let M₂ : ℝ≥0 → Ω → ℝ := fun r ω ↦ itoContinuousMod T (hW.measurable k) γ₂ r ω
  have hM1 : ∀ r ≤ T, MemLp (M₁ r) 2 μ := fun r hr ↦
    (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) γ₁ hr).symm
  have hM2 : ∀ r ≤ T, MemLp (M₂ r) 2 μ := fun r hr ↦
    (Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian k) T (hW.measurable k)
      (hW.continuous_eval k) γ₂ hr).symm
  have hcross1 : ∫ ω, M₁ s ω * (M₂ t ω - M₂ s ω) ∂μ = 0 := by
    have hce : μ[fun ω ↦ M₂ t ω - M₂ s ω | ℱ s] =ᵐ[μ] 0 := by
      have hm := itoIntegralProcessGen_isMartingale (hW.brownian k) T (hW.measurable k) γ₂ hst
      filter_upwards [condExp_sub ((hM2 t htT).integrable one_le_two)
          ((hM2 s hsT).integrable one_le_two) (ℱ s),
        condExp_congr_ae (m := ℱ s) (itoContinuousMod_modification (hW.brownian k) T
          (hW.measurable k) (hW.continuous_eval k) γ₂ htT),
        itoContinuousMod_modification (hW.brownian k) T (hW.measurable k)
          (hW.continuous_eval k) γ₂ hsT,
        (condExp_of_stronglyMeasurable (ℱ.le s)
          (itoContinuousMod_stronglyAdapted hW T k γ₂ s)
          ((hM2 s hsT).integrable one_le_two)).eventuallyEq,
        hm] with ω hsub hc1 h2 hc2 hmart
      have hsub' : (μ[fun ω ↦ M₂ t ω - M₂ s ω | ℱ s]) ω =
          (μ[M₂ t | ℱ s]) ω - (μ[M₂ s | ℱ s]) ω := hsub
      rw [hsub', hc1, hmart, ← h2]
      have hc2' : (μ[M₂ s | ℱ s]) ω = M₂ s ω := hc2
      rw [hc2', sub_self]; rfl
    calc ∫ ω, M₁ s ω * (M₂ t ω - M₂ s ω) ∂μ
        = ∫ ω, M₁ s ω * (μ[fun ω' ↦ M₂ t ω' - M₂ s ω' | ℱ s]) ω ∂μ :=
          (multi_integral_mul_condExp_eq (ℱ.le s)
            (itoContinuousMod_stronglyAdapted hW T j γ₁ s)
            (hM1 s hsT) ((hM2 t htT).sub (hM2 s hsT))).symm
      _ = 0 := (integral_congr_ae (hce.mono fun ω hω ↦ by
            have h0 : (μ[fun ω' ↦ M₂ t ω' - M₂ s ω' | ℱ s]) ω = 0 := by
              simpa only [Pi.zero_apply] using hω
            rw [h0, mul_zero])).trans (by simp)
  have hcross2 : ∫ ω, (M₁ t ω - M₁ s ω) * M₂ s ω ∂μ = 0 := by
    have hce : μ[fun ω ↦ M₁ t ω - M₁ s ω | ℱ s] =ᵐ[μ] 0 := by
      have hm := itoIntegralProcessGen_isMartingale (hW.brownian j) T (hW.measurable j) γ₁ hst
      filter_upwards [condExp_sub ((hM1 t htT).integrable one_le_two)
          ((hM1 s hsT).integrable one_le_two) (ℱ s),
        condExp_congr_ae (m := ℱ s) (itoContinuousMod_modification (hW.brownian j) T
          (hW.measurable j) (hW.continuous_eval j) γ₁ htT),
        itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) γ₁ hsT,
        (condExp_of_stronglyMeasurable (ℱ.le s)
          (itoContinuousMod_stronglyAdapted hW T j γ₁ s)
          ((hM1 s hsT).integrable one_le_two)).eventuallyEq,
        hm] with ω hsub hc1 h2 hc2 hmart
      have hsub' : (μ[fun ω ↦ M₁ t ω - M₁ s ω | ℱ s]) ω =
          (μ[M₁ t | ℱ s]) ω - (μ[M₁ s | ℱ s]) ω := hsub
      rw [hsub', hc1, hmart, ← h2]
      have hc2' : (μ[M₁ s | ℱ s]) ω = M₁ s ω := hc2
      rw [hc2', sub_self]; rfl
    calc ∫ ω, (M₁ t ω - M₁ s ω) * M₂ s ω ∂μ
        = ∫ ω, M₂ s ω * (M₁ t ω - M₁ s ω) ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
      _ = ∫ ω, M₂ s ω * (μ[fun ω' ↦ M₁ t ω' - M₁ s ω' | ℱ s]) ω ∂μ :=
          (multi_integral_mul_condExp_eq (ℱ.le s)
            (itoContinuousMod_stronglyAdapted hW T k γ₂ s)
            (hM2 s hsT) ((hM1 t htT).sub (hM1 s hsT))).symm
      _ = 0 := (integral_congr_ae (hce.mono fun ω hω ↦ by
            have h0 : (μ[fun ω' ↦ M₁ t ω' - M₁ s ω' | ℱ s]) ω = 0 := by
              simpa only [Pi.zero_apply] using hω
            rw [h0, mul_zero])).trans (by simp)
  have h_sub_eq : ∫ ω, (M₁ t ω - M₁ s ω) * (M₂ t ω - M₂ s ω) ∂μ =
      (∫ ω, M₁ t ω * M₂ t ω ∂μ) - (∫ ω, M₁ s ω * M₂ s ω ∂μ) := by
    have halg : ∀ ω, M₁ t ω * M₂ t ω - M₁ s ω * M₂ s ω =
        (M₁ t ω - M₁ s ω) * (M₂ t ω - M₂ s ω) +
          M₁ s ω * (M₂ t ω - M₂ s ω) + (M₁ t ω - M₁ s ω) * M₂ s ω := fun ω ↦ by ring
    have hi := integral_congr_ae (ae_of_all μ halg)
    have j1 : Integrable (fun ω ↦ (M₁ t ω - M₁ s ω) * (M₂ t ω - M₂ s ω)) μ :=
      memLp_int_mul ((hM1 t htT).sub (hM1 s hsT)) ((hM2 t htT).sub (hM2 s hsT))
    have j2 : Integrable (fun ω ↦ M₁ s ω * (M₂ t ω - M₂ s ω)) μ :=
      memLp_int_mul (hM1 s hsT) ((hM2 t htT).sub (hM2 s hsT))
    have j3 : Integrable (fun ω ↦ (M₁ t ω - M₁ s ω) * M₂ s ω) μ :=
      memLp_int_mul ((hM1 t htT).sub (hM1 s hsT)) (hM2 s hsT)
    rw [integral_sub (f := fun ω ↦ M₁ t ω * M₂ t ω) (g := fun ω ↦ M₁ s ω * M₂ s ω)
        (memLp_int_mul (hM1 t htT) (hM2 t htT))
        (memLp_int_mul (hM1 s hsT) (hM2 s hsT)),
      int_add_pt (integrable_add_pt j1 j2) j3,
      int_add_pt j1 j2,
      hcross1, hcross2] at hi
    linarith
  rw [h_sub_eq]
  have hprod_at : ∀ u ≤ T, ∫ ω, M₁ u ω * M₂ u ω ∂μ =
      ∫ ω, itoProcessCLM (hW.brownian j) T u (hW.measurable j) γ₁ ω *
        itoProcessCLM (hW.brownian k) T u (hW.measurable k) γ₂ ω ∂μ := fun u hu ↦
    integral_congr_ae (by
      filter_upwards [itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) γ₁ hu,
        itoContinuousMod_modification (hW.brownian k) T (hW.measurable k)
          (hW.continuous_eval k) γ₂ hu] with ω h1 h2
      dsimp only [M₁, M₂]; rw [h1, h2])
  rw [hprod_at t htT, hprod_at s hsT]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [itoProcessCLM_inner_eq hW j htT γ₁ γ₂, itoProcessCLM_inner_eq hW j hsT γ₁ γ₂]
    have hsplit : Set.Ioc 0 t ×ˢ (Set.univ : Set Ω) =
        (Set.Ioc 0 s ×ˢ Set.univ) ∪ (Set.Ioc s t ×ˢ Set.univ) := by
      rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst]
    have hdisj : Disjoint (Set.Ioc 0 s ×ˢ (Set.univ : Set Ω)) (Set.Ioc s t ×ˢ Set.univ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le_of_gt h2.1.1) h1.1.2
    have hmul_trim : Integrable (fun z ↦ ⇑γ₁ z * ⇑γ₂ z) (trimMeasureT (μ := μ) T ℱ) :=
      (Lp.memLp γ₁).integrable_mul (Lp.memLp γ₂)
    have hms2 : MeasurableSet[ℱ.predictable] (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_predictableRect_Ioc s t _ MeasurableSet.univ
    rw [hsplit, setIntegral_union hdisj hms2 hmul_trim.integrableOn hmul_trim.integrableOn,
      add_sub_cancel_left]
    have htrim_eq : ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), ⇑γ₁ z * ⇑γ₂ z
          ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, ⇑γ₁ z * ⇑γ₂ z ∂((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
      have hsm : StronglyMeasurable[ℱ.predictable] (fun z ↦ ⇑γ₁ z * ⇑γ₂ z) :=
        (Lp.stronglyMeasurable γ₁).mul (Lp.stronglyMeasurable γ₂)
      have htr : ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), ⇑γ₁ z * ⇑γ₂ z
            ∂(trimMeasureT (μ := μ) T ℱ) =
          ∫ z in Set.Ioc s t ×ˢ (Set.univ : Set Ω), ⇑γ₁ z * ⇑γ₂ z ∂((timeMeasureT T).prod μ) :=
        (setIntegral_trim (hm := ℱ.predictable_le_prod) hsm hms2).symm
      rw [htr]
      have hprod_eq : ((timeMeasureT T).prod μ).restrict (Set.Ioc s t ×ˢ Set.univ) =
          (timeMeasure.restrict (Set.Ioc s t)).prod μ := by
        rw [← Measure.prod_restrict, Measure.restrict_univ,
          show timeMeasureT T = timeMeasure.restrict (Set.Ioc 0 T) from rfl,
          Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc,
          max_eq_left (zero_le : (0 : ℝ≥0) ≤ s), min_eq_left htT]
      rw [hprod_eq]
    rw [htrim_eq, integral_prod _ (predictableL2_mul_integrable_Ioc htT γ₁ γ₂)]
  · simp only [hjk, ↓reduceIte]
    rw [cross_itoProcessCLM_integral_eq_zero hW hjk T t γ₁ γ₂,
      cross_itoProcessCLM_integral_eq_zero hW hjk T s γ₁ γ₂, sub_self]

/-- **Multidimensional unconditional `L²` Itô product expectation formula on `[s, t] ⊆ [0, T]`**
for arbitrary `(Ω, mΩ, ℱ, μ)`, orthogonal Brownian system `W` (`m` components), and state
dimension `d : ℕ`.

Adapted from [yongzhou1999]: differs from Chapter 1, Theorem 4.1 by proving the product
expectation unconditionally in `L²` via predictable slice measurability, martingale pull-out,
and multidimensional orthogonal Itô isometry without boundedness or smoothness assumptions. -/
@[main_result, cite yongzhou1999 "Chapter 1, Theorem 4.1 (Itô product expectation formula)"
  (relation := adapted)]
theorem multiItoProduct_expected_subinterval
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {X₁₀ X₂₀ : Ω → MultiState d}
    (hX₁₀_sm : StronglyMeasurable[ℱ 0] X₁₀) (hX₂₀_sm : StronglyMeasurable[ℱ 0] X₂₀)
    (hX₁₀_mem : MemLp X₁₀ 2 μ) (hX₂₀_mem : MemLp X₂₀ 2 μ)
    (b₁ b₂ : Fin d → PredictableL2 μ ℱ T)
    (H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let X₁ := multiItoProcess hW T X₁₀ b₁ H₁
    let X₂ := multiItoProcess hW T X₂₀ b₂ H₂
    (∫ ω, ⟪X₁ t ω, X₂ t ω⟫ ∂μ) - (∫ ω, ⟪X₁ s ω, X₂ s ω⟫ ∂μ) =
      ∫ r in Set.Ioc s t,
        (∫ ω, ⟪X₁ r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(b₂ a) (r, ω))⟫ +
          ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(b₁ a) (r, ω)), X₂ r ω⟫ +
          frobInner (fun a j ↦ ⇑(H₁ a j) (r, ω)) (fun a j ↦ ⇑(H₂ a j) (r, ω)) ∂μ)
        ∂timeMeasure := by
  intro X₁ X₂
  have hsT : s ≤ T := hst.trans htT
  have hX1_mem : ∀ u ≤ T, MemLp (X₁ u) 2 μ := fun u hu ↦
    multiItoProcess_memLp hW T hX₁₀_mem b₁ H₁ hu
  have hX2_mem : ∀ u ≤ T, MemLp (X₂ u) 2 μ := fun u hu ↦
    multiItoProcess_memLp hW T hX₂₀_mem b₂ H₂ hu
  have hX1_sm : ∀ u, StronglyMeasurable[ℱ u] (X₁ u) :=
    multiItoProcess_stronglyAdapted hW T hX₁₀_sm b₁ H₁
  have hX2_sm : ∀ u, StronglyMeasurable[ℱ u] (X₂ u) :=
    multiItoProcess_stronglyAdapted hW T hX₂₀_sm b₂ H₂
  let ΔD₁ : ℝ≥0 → Ω → MultiState d := fun u ω ↦
    multiDriftProcess T ℱ b₁ u ω - multiDriftProcess T ℱ b₁ s ω
  let ΔD₂ : ℝ≥0 → Ω → MultiState d := fun u ω ↦
    multiDriftProcess T ℱ b₂ u ω - multiDriftProcess T ℱ b₂ s ω
  let ΔM₁ : ℝ≥0 → Ω → MultiState d := fun u ω ↦
    multiItoIntegralAt hW T H₁ u ω - multiItoIntegralAt hW T H₁ s ω
  let ΔM₂ : ℝ≥0 → Ω → MultiState d := fun u ω ↦
    multiItoIntegralAt hW T H₂ u ω - multiItoIntegralAt hW T H₂ s ω
  have hdecomp₁ : ∀ u ω, X₁ u ω = X₁ s ω + ΔD₁ u ω + ΔM₁ u ω := fun u ω ↦ by
    dsimp only [X₁, multiItoProcess, ΔD₁, ΔM₁]; abel
  have hdecomp₂ : ∀ u ω, X₂ u ω = X₂ s ω + ΔD₂ u ω + ΔM₂ u ω := fun u ω ↦ by
    dsimp only [X₂, multiItoProcess, ΔD₂, ΔM₂]; abel
  have hD1_m : ∀ u, s ≤ u → u ≤ T → MemLp (ΔD₁ u) 2 μ := fun u hsu huT ↦
    multiDriftProcess_memLp_sub T ℱ b₁ hsu huT
  have hD2_m : ∀ u, s ≤ u → u ≤ T → MemLp (ΔD₂ u) 2 μ := fun u hsu huT ↦
    multiDriftProcess_memLp_sub T ℱ b₂ hsu huT
  have hM1_m : ∀ u ≤ T, MemLp (ΔM₁ u) 2 μ := fun u huT ↦
    (multiItoIntegralAt_memLp hW T H₁ huT).sub (multiItoIntegralAt_memLp hW T H₁ hsT)
  have hM2_m : ∀ u ≤ T, MemLp (ΔM₂ u) 2 μ := fun u huT ↦
    (multiItoIntegralAt_memLp hW T H₂ huT).sub (multiItoIntegralAt_memLp hW T H₂ hsT)
  have h_in_int : ∀ {f g : Ω → MultiState d}, MemLp f 2 μ → MemLp g 2 μ →
      Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := fun {f g} hf hg ↦ by
    have heq : (fun ω ↦ ⟪f ω, g ω⟫) = fun ω ↦ ∑ a : Fin d, f ω a * g ω a := by
      ext ω; rw [PiLp.inner_apply]; simp [mul_comm]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      (multiState_memLp_coord hf a).integrable_mul (multiState_memLp_coord hg a)
  have h_lhs : (∫ ω, ⟪X₁ t ω, X₂ t ω⟫ ∂μ) - (∫ ω, ⟪X₁ s ω, X₂ s ω⟫ ∂μ) =
      (∫ ω, ⟪X₁ s ω, ΔD₂ t ω⟫ ∂μ) + (∫ ω, ⟪ΔD₁ t ω, X₂ s ω⟫ ∂μ) +
      (∫ ω, ⟪ΔD₁ t ω, ΔD₂ t ω⟫ ∂μ) + (∫ ω, ⟪ΔD₁ t ω, ΔM₂ t ω⟫ ∂μ) +
      (∫ ω, ⟪ΔM₁ t ω, ΔD₂ t ω⟫ ∂μ) + (∫ ω, ⟪ΔM₁ t ω, ΔM₂ t ω⟫ ∂μ) := by
    have hpt : ∀ ω, ⟪X₁ t ω, X₂ t ω⟫ - ⟪X₁ s ω, X₂ s ω⟫ =
        ⟪X₁ s ω, ΔD₂ t ω⟫ + ⟪ΔD₁ t ω, X₂ s ω⟫ + ⟪ΔD₁ t ω, ΔD₂ t ω⟫ +
        ⟪ΔD₁ t ω, ΔM₂ t ω⟫ + ⟪ΔM₁ t ω, ΔD₂ t ω⟫ + ⟪ΔM₁ t ω, ΔM₂ t ω⟫ +
        ⟪X₁ s ω, ΔM₂ t ω⟫ + ⟪ΔM₁ t ω, X₂ s ω⟫ := fun ω ↦ by
      rw [hdecomp₁ t ω, hdecomp₂ t ω]
      simp only [inner_add_left, inner_add_right]; ring
    have hz1 : ∫ ω, ⟪X₁ s ω, ΔM₂ t ω⟫ ∂μ = 0 :=
      multiItoIntegralAt_orthogonal_past hW T H₂ hst htT (hX1_sm s) (hX1_mem s hsT)
    have hz2 : ∫ ω, ⟪ΔM₁ t ω, X₂ s ω⟫ ∂μ = 0 := by
      have := multiItoIntegralAt_orthogonal_past hW T H₁ hst htT (hX2_sm s) (hX2_mem s hsT)
      simpa [real_inner_comm] using this
    rw [← integral_sub (f := fun ω ↦ ⟪X₁ t ω, X₂ t ω⟫) (g := fun ω ↦ ⟪X₁ s ω, X₂ s ω⟫)
        (h_in_int (hX1_mem t htT) (hX2_mem t htT))
        (h_in_int (hX1_mem s hsT) (hX2_mem s hsT)),
      integral_congr_ae (ae_of_all μ hpt)]
    have i1 := h_in_int (hX1_mem s hsT) (hD2_m t hst htT)
    have i2 := h_in_int (hD1_m t hst htT) (hX2_mem s hsT)
    have i3 := h_in_int (hD1_m t hst htT) (hD2_m t hst htT)
    have i4 := h_in_int (hD1_m t hst htT) (hM2_m t htT)
    have i5 := h_in_int (hM1_m t htT) (hD2_m t hst htT)
    have i6 := h_in_int (hM1_m t htT) (hM2_m t htT)
    have i7 := h_in_int (hX1_mem s hsT) (hM2_m t htT)
    have i8 := h_in_int (hM1_m t htT) (hX2_mem s hsT)
    rw [int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
        (integrable_add_pt (integrable_add_pt (integrable_add_pt i1 i2) i3) i4) i5) i6) i7) i8,
      int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
        (integrable_add_pt (integrable_add_pt i1 i2) i3) i4) i5) i6) i7,
      int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
        (integrable_add_pt i1 i2) i3) i4) i5) i6,
      int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt i1 i2) i3) i4) i5,
      int_add_pt (integrable_add_pt (integrable_add_pt i1 i2) i3) i4,
      int_add_pt (integrable_add_pt i1 i2) i3,
      int_add_pt i1 i2, hz1, hz2]
    ring
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc s t)
  have hinner_eq : ∀ (u v : MultiState d), ⟪u, v⟫ = ∑ a : Fin d, u a * v a := fun u v ↦ by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have h_b_r : ∀ (b : Fin d → PredictableL2 μ ℱ T) (a : Fin d),
      MemLp (fun p : ℝ≥0 × Ω ↦ ⇑(b a) p) 2 (μr.prod μ) := fun b a ↦
    (predictableL2_memLp_prod (b a)).mono_measure
      (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
  have h_c_r : ∀ (X : Ω → MultiState d), MemLp X 2 μ → ∀ a : Fin d,
      MemLp (fun p : ℝ≥0 × Ω ↦ X p.2 a) 2 (μr.prod μ) := fun X hX a ↦
    memLp_const_snd_prod (multiState_memLp_coord hX a)
  have hi_p1 : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, X₁ s p.2 a * ⇑(b₂ a) p) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (h_c_r (X₁ s) (hX1_mem s hsT) a).integrable_mul (h_b_r b₂ a)
  have hi_p2 : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, ⇑(b₁ a) p * X₂ s p.2 a) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (h_b_r b₁ a).integrable_mul (h_c_r (X₂ s) (hX2_mem s hsT) a)
  have hi_p3 : Integrable (fun p : ℝ≥0 × Ω ↦
      ∑ a : Fin d, (ΔD₁ p.1 p.2 a * ⇑(b₂ a) p + ⇑(b₁ a) p * ΔD₂ p.1 p.2 a)) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      ((scalar_drift_memLp_prod hst htT (b₁ a)).integrable_mul (h_b_r b₂ a)).add
        ((h_b_r b₁ a).integrable_mul (scalar_drift_memLp_prod hst htT (b₂ a)))
  have hi_p4 : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, ⇑(b₁ a) p * ΔM₂ p.1 p.2 a) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_finsetSum Finset.univ fun j _ ↦
        memLp_int_mul (h_b_r b₁ a) (scalar_ito_memLp_prod hW hst htT j (H₂ a j))).congr
        (ae_of_all _ fun p ↦ by
          dsimp only; rw [← Finset.mul_sum]; congr 1
          change _ = (multiItoIntegralAt hW T H₂ p.1 p.2 - multiItoIntegralAt hW T H₂ s p.2) a
          simp [PiLp.sub_apply, multiItoIntegralAt_apply, Finset.sum_sub_distrib])
  have hi_p5 : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, ΔM₁ p.1 p.2 a * ⇑(b₂ a) p) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_finsetSum Finset.univ fun j _ ↦
        memLp_int_mul (scalar_ito_memLp_prod hW hst htT j (H₁ a j)) (h_b_r b₂ a)).congr
        (ae_of_all _ fun p ↦ by
          dsimp only; rw [← Finset.sum_mul]; congr 1
          change _ = (multiItoIntegralAt hW T H₁ p.1 p.2 - multiItoIntegralAt hW T H₁ s p.2) a
          simp [PiLp.sub_apply, multiItoIntegralAt_apply, Finset.sum_sub_distrib])
  have hi_p6 : Integrable (fun p : ℝ≥0 × Ω ↦
      frobInner (fun a j ↦ ⇑(H₁ a j) p) (fun a j ↦ ⇑(H₂ a j) p)) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        predictableL2_mul_integrable_Ioc htT (H₁ a j) (H₂ a j)
  have h_d1_a : ∀ u ω a, ΔD₁ u ω a =
      scalarDriftMod T ℱ (b₁ a) u ω - scalarDriftMod T ℱ (b₁ a) s ω := fun _ _ _ ↦ rfl
  have h_d2_a : ∀ u ω a, ΔD₂ u ω a =
      scalarDriftMod T ℱ (b₂ a) u ω - scalarDriftMod T ℱ (b₂ a) s ω := fun _ _ _ ↦ rfl
  have h_t1 : ∫ ω, ⟪X₁ s ω, ΔD₂ t ω⟫ ∂μ =
      ∫ r in Set.Ioc s t, (∫ ω, ∑ a : Fin d, X₁ s ω a * ⇑(b₂ a) (r, ω) ∂μ) ∂timeMeasure := by
    simp_rw [hinner_eq, h_d2_a]
    rw [int_finset_sum Finset.univ fun a _ ↦
      memLp_int_mul (multiState_memLp_coord (hX1_mem s hsT) a)
        (scalarDriftMod_memLp_and_sq_le T ℱ (b₂ a) hst htT).1]
    simp_rw [fun a ↦ scalar_past_mul_drift_inc_eq hst htT
      (multiState_memLp_coord (hX1_mem s hsT) a) (b₂ a)]
    rw [← int_finset_sum Finset.univ fun a _ ↦
      (memLp_int_mul (h_c_r (X₁ s) (hX1_mem s hsT) a) (h_b_r b₂ a)).integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_all_iff.mpr fun a ↦
      (memLp_int_mul (h_c_r (X₁ s) (hX1_mem s hsT) a) (h_b_r b₂ a)).prod_right_ae] with r hr
    exact (int_finset_sum Finset.univ fun a _ ↦ hr a).symm
  have h_t2 : ∫ ω, ⟪ΔD₁ t ω, X₂ s ω⟫ ∂μ =
      ∫ r in Set.Ioc s t, (∫ ω, ∑ a : Fin d, ⇑(b₁ a) (r, ω) * X₂ s ω a ∂μ) ∂timeMeasure := by
    simp_rw [hinner_eq, h_d1_a]
    rw [int_finset_sum Finset.univ fun a _ ↦
      memLp_int_mul (scalarDriftMod_memLp_and_sq_le T ℱ (b₁ a) hst htT).1
        (multiState_memLp_coord (hX2_mem s hsT) a)]
    simp_rw [fun a ↦ by
      have := scalar_past_mul_drift_inc_eq hst htT (multiState_memLp_coord (hX2_mem s hsT) a) (b₁ a)
      simpa only [mul_comm] using this]
    rw [← int_finset_sum Finset.univ fun a _ ↦
      (memLp_int_mul (h_b_r b₁ a) (h_c_r (X₂ s) (hX2_mem s hsT) a)).integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_all_iff.mpr fun a ↦
      (memLp_int_mul (h_b_r b₁ a) (h_c_r (X₂ s) (hX2_mem s hsT) a)).prod_right_ae] with r hr
    exact (int_finset_sum Finset.univ fun a _ ↦ hr a).symm
  have h_t3 : ∫ ω, ⟪ΔD₁ t ω, ΔD₂ t ω⟫ ∂μ =
      ∫ r in Set.Ioc s t,
        (∫ ω, ∑ a : Fin d, (ΔD₁ r ω a * ⇑(b₂ a) (r, ω) + ⇑(b₁ a) (r, ω) * ΔD₂ r ω a) ∂μ)
        ∂timeMeasure := by
    simp_rw [hinner_eq, h_d1_a, h_d2_a]
    rw [int_finset_sum Finset.univ fun a _ ↦
      memLp_int_mul (scalarDriftMod_memLp_and_sq_le T ℱ (b₁ a) hst htT).1
        (scalarDriftMod_memLp_and_sq_le T ℱ (b₂ a) hst htT).1]
    simp_rw [fun a ↦ scalar_drift_mul_drift_inc_eq hst htT (b₁ a) (b₂ a)]
    have hi_a : ∀ a : Fin d, Integrable (fun p : ℝ≥0 × Ω ↦
        (scalarDriftMod T ℱ (b₁ a) p.1 p.2 - scalarDriftMod T ℱ (b₁ a) s p.2) * ⇑(b₂ a) p +
          ⇑(b₁ a) p * (scalarDriftMod T ℱ (b₂ a) p.1 p.2 - scalarDriftMod T ℱ (b₂ a) s p.2))
        (μr.prod μ) := fun a ↦
      integrable_add_pt (memLp_int_mul (scalar_drift_memLp_prod hst htT (b₁ a)) (h_b_r b₂ a))
        (memLp_int_mul (h_b_r b₁ a) (scalar_drift_memLp_prod hst htT (b₂ a)))
    rw [← int_finset_sum Finset.univ fun a _ ↦ (hi_a a).integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_all_iff.mpr fun a ↦ (hi_a a).prod_right_ae] with r hr
    exact (int_finset_sum Finset.univ fun a _ ↦ hr a).symm
  have h_t4 : ∫ ω, ⟪ΔD₁ t ω, ΔM₂ t ω⟫ ∂μ =
      ∫ r in Set.Ioc s t, (∫ ω, ∑ a : Fin d, ⇑(b₁ a) (r, ω) * ΔM₂ r ω a ∂μ) ∂timeMeasure := by
    have hΔM2_eq : ∀ u ω a, ΔM₂ u ω a = ∑ j : Fin m,
        (itoContinuousMod T (hW.measurable j) (H₂ a j) u ω -
          itoContinuousMod T (hW.measurable j) (H₂ a j) s ω) := fun u ω a ↦ by
      change (multiItoIntegralAt hW T H₂ u ω - multiItoIntegralAt hW T H₂ s ω) a = _
      simp [PiLp.sub_apply, multiItoIntegralAt_apply, Finset.sum_sub_distrib]
    simp_rw [hinner_eq, h_d1_a]
    rw [int_finset_sum Finset.univ fun a _ ↦
      memLp_int_mul (scalarDriftMod_memLp_and_sq_le T ℱ (b₁ a) hst htT).1
        (multiState_memLp_coord (hM2_m t htT) a)]
    have hi_aj : ∀ (a : Fin d) (j : Fin m), Integrable (fun p : ℝ≥0 × Ω ↦
        ⇑(b₁ a) p * (itoContinuousMod T (hW.measurable j) (H₂ a j) p.1 p.2 -
          itoContinuousMod T (hW.measurable j) (H₂ a j) s p.2)) (μr.prod μ) := fun a j ↦
      (h_b_r b₁ a).integrable_mul (scalar_ito_memLp_prod hW hst htT j (H₂ a j))
    have hsum : ∀ a : Fin d, ∫ ω, (scalarDriftMod T ℱ (b₁ a) t ω - scalarDriftMod T ℱ (b₁ a) s ω) *
          ΔM₂ t ω a ∂μ =
        ∫ r in Set.Ioc s t, (∫ ω, ⇑(b₁ a) (r, ω) * ΔM₂ r ω a ∂μ) ∂timeMeasure := by
      intro a
      simp_rw [hΔM2_eq t _ a, Finset.mul_sum]
      have h_b1_m : MemLp (fun ω ↦
          scalarDriftMod T ℱ (b₁ a) t ω - scalarDriftMod T ℱ (b₁ a) s ω) 2 μ :=
        (scalarDriftMod_memLp_and_sq_le T ℱ (b₁ a) hst htT).1
      have h_m_j : ∀ j : Fin m, MemLp (fun ω ↦
          itoContinuousMod T (hW.measurable j) (H₂ a j) t ω -
            itoContinuousMod T (hW.measurable j) (H₂ a j) s ω) 2 μ := fun j ↦
        ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) (H₂ a j) htT).symm).sub
          ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) (H₂ a j) hsT).symm)
      rw [int_finset_sum Finset.univ fun j _ ↦ memLp_int_mul h_b1_m (h_m_j j)]
      simp_rw [fun j ↦ scalar_drift_mul_ito_inc_eq hW hst htT j (b₁ a) (H₂ a j)]
      rw [← int_finset_sum Finset.univ fun j _ ↦ (hi_aj a j).integral_prod_left]
      refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      filter_upwards [ae_all_iff.mpr fun j ↦ (hi_aj a j).prod_right_ae] with r hr
      rw [← int_finset_sum Finset.univ fun j _ ↦ hr j]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [hΔM2_eq r ω a, Finset.mul_sum])
    simp_rw [hsum]
    have hi_a : ∀ a : Fin d, Integrable (fun p : ℝ≥0 × Ω ↦ ⇑(b₁ a) p * ΔM₂ p.1 p.2 a)
        (μr.prod μ) := fun a ↦
      (integrable_finsetSum Finset.univ fun j _ ↦ hi_aj a j).congr
        (ae_of_all _ fun p ↦ by
          change ∑ j, ⇑(b₁ a) p * _ = ⇑(b₁ a) p * ΔM₂ p.1 p.2 a
          rw [hΔM2_eq p.1 p.2 a, Finset.mul_sum])
    rw [← int_finset_sum Finset.univ fun a _ ↦ (hi_a a).integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_all_iff.mpr fun a ↦ (hi_a a).prod_right_ae] with r hr
    exact (int_finset_sum Finset.univ fun a _ ↦ hr a).symm
  have h_t5 : ∫ ω, ⟪ΔM₁ t ω, ΔD₂ t ω⟫ ∂μ =
      ∫ r in Set.Ioc s t, (∫ ω, ∑ a : Fin d, ΔM₁ r ω a * ⇑(b₂ a) (r, ω) ∂μ) ∂timeMeasure := by
    have hΔM1_eq : ∀ u ω a, ΔM₁ u ω a = ∑ j : Fin m,
        (itoContinuousMod T (hW.measurable j) (H₁ a j) u ω -
          itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) := fun u ω a ↦ by
      change (multiItoIntegralAt hW T H₁ u ω - multiItoIntegralAt hW T H₁ s ω) a = _
      simp [PiLp.sub_apply, multiItoIntegralAt_apply, Finset.sum_sub_distrib]
    simp_rw [hinner_eq, h_d2_a]
    rw [int_finset_sum Finset.univ fun a _ ↦
      memLp_int_mul (multiState_memLp_coord (hM1_m t htT) a)
        (scalarDriftMod_memLp_and_sq_le T ℱ (b₂ a) hst htT).1]
    have hi_aj : ∀ (a : Fin d) (j : Fin m), Integrable (fun p : ℝ≥0 × Ω ↦
        (itoContinuousMod T (hW.measurable j) (H₁ a j) p.1 p.2 -
          itoContinuousMod T (hW.measurable j) (H₁ a j) s p.2) * ⇑(b₂ a) p) (μr.prod μ) :=
      fun a j ↦ memLp_int_mul (scalar_ito_memLp_prod hW hst htT j (H₁ a j)) (h_b_r b₂ a)
    have hsum : ∀ a : Fin d, ∫ ω, ΔM₁ t ω a *
          (scalarDriftMod T ℱ (b₂ a) t ω - scalarDriftMod T ℱ (b₂ a) s ω) ∂μ =
        ∫ r in Set.Ioc s t, (∫ ω, ΔM₁ r ω a * ⇑(b₂ a) (r, ω) ∂μ) ∂timeMeasure := by
      intro a
      simp_rw [hΔM1_eq t _ a, Finset.sum_mul]
      have h_b2_m : MemLp (fun ω ↦
          scalarDriftMod T ℱ (b₂ a) t ω - scalarDriftMod T ℱ (b₂ a) s ω) 2 μ :=
        (scalarDriftMod_memLp_and_sq_le T ℱ (b₂ a) hst htT).1
      have h_m_j : ∀ j : Fin m, MemLp (fun ω ↦
          itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
            itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) 2 μ := fun j ↦
        ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) (H₁ a j) htT).symm).sub
          ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) (H₁ a j) hsT).symm)
      rw [int_finset_sum Finset.univ fun j _ ↦ memLp_int_mul (h_m_j j) h_b2_m]
      have h_eq_j : ∀ j : Fin m,
          ∫ ω, (itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
              itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) *
            (scalarDriftMod T ℱ (b₂ a) t ω - scalarDriftMod T ℱ (b₂ a) s ω) ∂μ =
          ∫ r in Set.Ioc s t, (∫ ω, (itoContinuousMod T (hW.measurable j) (H₁ a j) r ω -
              itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) * ⇑(b₂ a) (r, ω) ∂μ)
            ∂timeMeasure := fun j ↦ by
        have h := scalar_drift_mul_ito_inc_eq hW hst htT j (b₂ a) (H₁ a j)
        simp_rw [mul_comm (scalarDriftMod T ℱ (b₂ a) t _ - _),
          mul_comm (⇑(b₂ a) (_, _))] at h
        exact h
      simp_rw [h_eq_j]
      rw [← int_finset_sum Finset.univ fun j _ ↦ (hi_aj a j).integral_prod_left]
      refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      filter_upwards [ae_all_iff.mpr fun j ↦ (hi_aj a j).prod_right_ae] with r hr
      rw [← int_finset_sum Finset.univ fun j _ ↦ hr j]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [hΔM1_eq r ω a, Finset.sum_mul])
    simp_rw [hsum]
    have hi_a : ∀ a : Fin d, Integrable (fun p : ℝ≥0 × Ω ↦ ΔM₁ p.1 p.2 a * ⇑(b₂ a) p)
        (μr.prod μ) := fun a ↦
      (integrable_finsetSum Finset.univ fun j _ ↦ hi_aj a j).congr
        (ae_of_all _ fun p ↦ by
          change ∑ j, _ * ⇑(b₂ a) p = ΔM₁ p.1 p.2 a * ⇑(b₂ a) p
          rw [hΔM1_eq p.1 p.2 a, Finset.sum_mul])
    rw [← int_finset_sum Finset.univ fun a _ ↦ (hi_a a).integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_all_iff.mpr fun a ↦ (hi_a a).prod_right_ae] with r hr
    exact (int_finset_sum Finset.univ fun a _ ↦ hr a).symm
  have h_t6 : ∫ ω, ⟪ΔM₁ t ω, ΔM₂ t ω⟫ ∂μ =
      ∫ r in Set.Ioc s t,
        (∫ ω, frobInner (fun a j ↦ ⇑(H₁ a j) (r, ω)) (fun a j ↦ ⇑(H₂ a j) (r, ω)) ∂μ)
        ∂timeMeasure := by
    have hΔM1_eq : ∀ ω a, ΔM₁ t ω a = ∑ j : Fin m,
        (itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
          itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) := fun ω a ↦ by
      change (multiItoIntegralAt hW T H₁ t ω - multiItoIntegralAt hW T H₁ s ω) a = _
      simp [PiLp.sub_apply, multiItoIntegralAt_apply, Finset.sum_sub_distrib]
    have hΔM2_eq : ∀ ω a, ΔM₂ t ω a = ∑ j : Fin m,
        (itoContinuousMod T (hW.measurable j) (H₂ a j) t ω -
          itoContinuousMod T (hW.measurable j) (H₂ a j) s ω) := fun ω a ↦ by
      change (multiItoIntegralAt hW T H₂ t ω - multiItoIntegralAt hW T H₂ s ω) a = _
      simp [PiLp.sub_apply, multiItoIntegralAt_apply, Finset.sum_sub_distrib]
    have h_m1 : ∀ a j, MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
        itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) 2 μ := fun a j ↦
      ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₁ a j) htT).symm).sub
        ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₁ a j) hsT).symm)
    have h_m2 : ∀ a j, MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) (H₂ a j) t ω -
        itoContinuousMod T (hW.measurable j) (H₂ a j) s ω) 2 μ := fun a j ↦
      ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₂ a j) htT).symm).sub
        ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (H₂ a j) hsT).symm)
    simp_rw [hinner_eq]
    rw [int_finset_sum Finset.univ fun a _ ↦
      memLp_int_mul (multiState_memLp_coord (hM1_m t htT) a)
        (multiState_memLp_coord (hM2_m t htT) a)]
    have h_a : ∀ a : Fin d, ∫ ω, ΔM₁ t ω a * ΔM₂ t ω a ∂μ =
        ∫ r in Set.Ioc s t, (∫ ω, ∑ j : Fin m, ⇑(H₁ a j) (r, ω) * ⇑(H₂ a j) (r, ω) ∂μ)
          ∂timeMeasure := by
      intro a
      simp_rw [hΔM1_eq _ a, hΔM2_eq _ a, Finset.sum_mul_sum]
      rw [int_finset_sum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ memLp_int_mul (h_m1 a j) (h_m2 a k)]
      have hj : ∀ j : Fin m, ∫ ω, ∑ k : Fin m,
            (itoContinuousMod T (hW.measurable j) (H₁ a j) t ω -
              itoContinuousMod T (hW.measurable j) (H₁ a j) s ω) *
            (itoContinuousMod T (hW.measurable k) (H₂ a k) t ω -
              itoContinuousMod T (hW.measurable k) (H₂ a k) s ω) ∂μ =
          ∫ r in Set.Ioc s t, (∫ ω, ⇑(H₁ a j) (r, ω) * ⇑(H₂ a j) (r, ω) ∂μ) ∂timeMeasure := by
        intro j
        rw [int_finset_sum Finset.univ fun k _ ↦ memLp_int_mul (h_m1 a j) (h_m2 a k),
          Finset.sum_eq_single j]
        · simpa using scalar_ito_mul_ito_inc_eq hW hst htT j j (H₁ a j) (H₂ a j)
        · intro k _ hkj
          simpa [hkj.symm] using scalar_ito_mul_ito_inc_eq hW hst htT j k (H₁ a j) (H₂ a k)
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hj]
      have hi_j : ∀ j : Fin m, Integrable (fun p : ℝ≥0 × Ω ↦ ⇑(H₁ a j) p * ⇑(H₂ a j) p)
          (μr.prod μ) := fun j ↦ predictableL2_mul_integrable_Ioc htT (H₁ a j) (H₂ a j)
      rw [← int_finset_sum Finset.univ fun j _ ↦ (hi_j j).integral_prod_left]
      refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      filter_upwards [ae_all_iff.mpr fun j ↦ (hi_j j).prod_right_ae] with r hr
      exact (int_finset_sum Finset.univ fun j _ ↦ hr j).symm
    simp_rw [h_a]
    have hi_a : ∀ a : Fin d, Integrable (fun p : ℝ≥0 × Ω ↦
        ∑ j : Fin m, ⇑(H₁ a j) p * ⇑(H₂ a j) p) (μr.prod μ) := fun a ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        predictableL2_mul_integrable_Ioc htT (H₁ a j) (H₂ a j)
    rw [← int_finset_sum Finset.univ fun a _ ↦ (hi_a a).integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_all_iff.mpr fun a ↦ (hi_a a).prod_right_ae] with r hr
    exact (int_finset_sum Finset.univ fun a _ ↦ hr a).symm
  have hadd := fun {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) ↦
    integral_add hf hg
  rw [h_lhs, h_t1, h_t2, h_t3, h_t4, h_t5, h_t6]
  have i1 := hi_p1.integral_prod_left
  have i2 := hi_p2.integral_prod_left
  have i3 := hi_p3.integral_prod_left
  have i4 := hi_p4.integral_prod_left
  have i5 := hi_p5.integral_prod_left
  have i6 := hi_p6.integral_prod_left
  rw [← int_add_pt i1 i2,
    ← int_add_pt (integrable_add_pt i1 i2) i3,
    ← int_add_pt (integrable_add_pt (integrable_add_pt i1 i2) i3) i4,
    ← int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt i1 i2) i3) i4) i5,
    ← int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
      (integrable_add_pt i1 i2) i3) i4) i5) i6]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [hi_p1.prod_right_ae, hi_p2.prod_right_ae, hi_p3.prod_right_ae,
    hi_p4.prod_right_ae, hi_p5.prod_right_ae, hi_p6.prod_right_ae] with r h1 h2 h3 h4 h5 h6
  rw [← int_add_pt h1 h2,
    ← int_add_pt (integrable_add_pt h1 h2) h3,
    ← int_add_pt (integrable_add_pt (integrable_add_pt h1 h2) h3) h4,
    ← int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt h1 h2) h3) h4) h5,
    ← int_add_pt (integrable_add_pt (integrable_add_pt (integrable_add_pt
      (integrable_add_pt h1 h2) h3) h4) h5) h6]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [hinner_eq, hinner_eq, hdecomp₁ r ω, hdecomp₂ r ω]
  simp only [PiLp.add_apply]
  simp_rw [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_add_distrib]
  have heq_b : ∀ (b : Fin d → PredictableL2 μ ℱ T) (x : Fin d),
      ((WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(b a) (r, ω))).ofLp x = ⇑(b x) (r, ω) :=
    fun _ _ ↦ rfl
  simp_rw [heq_b]
  ring

/-- Full-horizon `[0, t]` multidimensional Itô product expectation formula. -/
theorem multiItoProduct_expected_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T t : ℝ≥0} (htT : t ≤ T)
    {X₁₀ X₂₀ : Ω → MultiState d}
    (hX₁₀_sm : StronglyMeasurable[ℱ 0] X₁₀) (hX₂₀_sm : StronglyMeasurable[ℱ 0] X₂₀)
    (hX₁₀_mem : MemLp X₁₀ 2 μ) (hX₂₀_mem : MemLp X₂₀ 2 μ)
    (b₁ b₂ : Fin d → PredictableL2 μ ℱ T)
    (H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let X₁ := multiItoProcess hW T X₁₀ b₁ H₁
    let X₂ := multiItoProcess hW T X₂₀ b₂ H₂
    (∫ ω, ⟪X₁ t ω, X₂ t ω⟫ ∂μ) - (∫ ω, ⟪X₁₀ ω, X₂₀ ω⟫ ∂μ) =
      ∫ r in Set.Ioc 0 t,
        (∫ ω, ⟪X₁ r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(b₂ a) (r, ω))⟫ +
          ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(b₁ a) (r, ω)), X₂ r ω⟫ +
          frobInner (fun a j ↦ ⇑(H₁ a j) (r, ω)) (fun a j ↦ ⇑(H₂ a j) (r, ω)) ∂μ)
        ∂timeMeasure := by
  have h := multiItoProduct_expected_subinterval hW (zero_le : (0 : ℝ≥0) ≤ t) htT
    hX₁₀_sm hX₂₀_sm hX₁₀_mem hX₂₀_mem b₁ b₂ H₁ H₂
  simpa only [multiItoProcess_zero] using h

end CompleteProductAndEnergy

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
