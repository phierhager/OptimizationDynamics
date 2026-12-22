/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.NonautonomousSDE
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
import OptimizationDynamics.Probability.Multidim.StepGrid

/-! # Multidimensional Euler–Maruyama Grids and Continuous Interpolation (`4.25`)

Provides predictable `L²` cell constructors `stepCellL2` with exact drift/Itô integral
evaluations (`scalarDriftMod_stepCellL2`, `itoContinuousMod_stepCellL2`), time-dependent
SDE Euler regularity data `MultiSDEEulerTimeData`, the discrete Euler–Maruyama scheme
`multiEulerState`, and its continuous-time `multiItoProcess` representation
`multiEulerContinuous` agreeing almost surely with `multiEulerState` at every grid point.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.Multidim

section StepCells

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma memLp_multiState_of_coords_aux {d : ℕ} {f : Ω → MultiState d}
    (hsm : StronglyMeasurable f) (hcoords : ∀ a : Fin d, MemLp (fun ω ↦ f ω a) 2 μ) :
    MemLp f 2 μ := by
  have hnorm : (fun ω ↦ ‖f ω‖ ^ 2) = fun ω ↦ ∑ a : Fin d, (f ω a) ^ 2 := by
    ext ω; rw [EuclideanSpace.real_norm_sq_eq]
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
    rw [hnorm]
    exact integrable_finsetSum _ fun a _ ↦ (hcoords a).integrable_sq
  have hnm : MemLp (fun ω ↦ ‖f ω‖) 2 μ :=
    (memLp_two_iff_integrable_sq hsm.norm.aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hint)
  exact memLp_iff.mpr
    (by rw [← eLpNorm_norm _ hsm.aestronglyMeasurable]; exact hnm.eLpNorm_lt_top)

lemma memLp_multiState_of_coords {d : ℕ} {f : Ω → MultiState d}
    (hsm : StronglyMeasurable f) (hcoords : ∀ a : Fin d, MemLp (fun ω ↦ f ω a) 2 μ) :
    MemLp f 2 μ :=
  memLp_multiState_of_coords_aux hsm hcoords

/-- Indicator-amplitude cell function `(s, ω) ↦ 1_{(a, b]}(s) * c(ω)`. -/
def stepCellFun (a b : ℝ≥0) (c : Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω ↦ if a < s ∧ s ≤ b then c ω else 0

lemma stepCellFun_isStronglyPredictable {a b : ℝ≥0} (c : Ω → ℝ)
    (hc_m : StronglyMeasurable[ℱ a] c) :
    IsStronglyPredictable ℱ (stepCellFun a b c) := by
  have had : StronglyAdapted ℱ (stepCellFun a b c) := by
    intro s
    by_cases hs : a < s ∧ s ≤ b
    · rw [show stepCellFun a b c s = c from funext fun ω ↦ by simp [stepCellFun, hs]]
      exact hc_m.mono (ℱ.mono hs.1.le)
    · rw [show stepCellFun a b c s = 0 from funext fun ω ↦ by simp [stepCellFun, hs]]
      exact stronglyMeasurable_const
  refine had.isStronglyPredictable_of_leftContinuous fun ω s ↦ ?_
  by_cases hsa : s ≤ a
  · refine continuousWithinAt_const.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun r hr ↦ ?_) rfl
    have hr' : ¬ (a < r ∧ r ≤ b) := fun h ↦ not_lt.mpr (hr.le.trans hsa) h.1
    have hs' : ¬ (a < s ∧ s ≤ b) := fun h ↦ not_lt.mpr hsa h.1
    simp [stepCellFun, hr', hs']
  · have has : a < s := lt_of_not_ge hsa
    by_cases hsb : s ≤ b
    · have hnhds : Set.Ioi a ∈ 𝓝[Set.Iio s] s :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds has)
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
      filter_upwards [hnhds, self_mem_nhdsWithin] with r hra hrs
      have h1 : a < r ∧ r ≤ b := ⟨hra, hrs.le.trans hsb⟩
      have h2 : a < s ∧ s ≤ b := ⟨has, hsb⟩
      simp [stepCellFun, h1, h2]
    · have hbs : b < s := lt_of_not_ge hsb
      have hnhds : Set.Ioi b ∈ 𝓝[Set.Iio s] s :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbs)
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
      filter_upwards [hnhds] with r hrb
      have h1 : ¬ (a < r ∧ r ≤ b) := fun h ↦ not_lt.mpr h.2 hrb
      have h2 : ¬ (a < s ∧ s ≤ b) := fun h ↦ hsb h.2
      simp [stepCellFun, h1, h2]

lemma uncurry_stepCellFun (a b : ℝ≥0) (c : Ω → ℝ) :
    Function.uncurry (stepCellFun a b c) =
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) := by
  ext ⟨s, ω⟩
  simp [stepCellFun, Set.indicator_apply]

lemma memLp_stepCellFun [IsProbabilityMeasure μ] (T : ℝ≥0) {a b : ℝ≥0} (hbT : b ≤ T)
    (c : Ω → ℝ) (hc_m : StronglyMeasurable[ℱ a] c) (hc_mem : MemLp c 2 μ) :
    MemLp (Function.uncurry (stepCellFun a b c)) 2 (trimMeasureT (μ := μ) T ℱ) := by
  have hpred := stepCellFun_isStronglyPredictable (ℱ := ℱ) (b := b) c hc_m
  have hsm_amb : StronglyMeasurable (Function.uncurry (stepCellFun a b c)) :=
    hpred.mono ℱ.predictable_le_prod
  let f : ℝ≥0 → ℝ := (Set.Ioc a b).indicator (fun _ ↦ 1)
  have hf_int : Integrable f (timeMeasureT T) := by
    have hf_sub : Set.Ioc a b ⊆ Set.Ioc 0 T := fun s hs ↦ ⟨zero_le.trans_lt hs.1, hs.2.trans hbT⟩
    have hmeas : timeMeasureT T (Set.Ioc a b) < ⊤ := by
      rw [timeMeasureT, Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hf_sub,
        timeMeasure_Ioc]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((timeMeasureT T).restrict (Set.Ioc a b)) := ⟨by simp [hmeas]⟩
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hg_int : Integrable (fun ω ↦ ‖c ω‖ ^ 2) μ := hc_mem.integrable_norm_pow (by norm_num)
  have hprod_int : Integrable (fun z : ℝ≥0 × Ω ↦ f z.1 * ‖c z.2‖ ^ 2)
      ((timeMeasureT T).prod μ) :=
    hf_int.mul_prod hg_int
  have hnorm_eq : (fun z : ℝ≥0 × Ω ↦ f z.1 * ‖c z.2‖ ^ 2) =
      fun z ↦ ‖Function.uncurry (stepCellFun a b c) z‖ ^ 2 := by
    ext ⟨s, ω⟩
    by_cases hs : a < s ∧ s ≤ b
    · simp [stepCellFun, f, hs]
    · simp [stepCellFun, f, hs]
  have hmem_prod : MemLp (Function.uncurry (stepCellFun a b c)) 2 ((timeMeasureT T).prod μ) := by
    refine (memLp_two_iff_integrable_sq hsm_amb.aestronglyMeasurable).mpr ?_
    have hint : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Function.uncurry (stepCellFun a b c) z‖ ^ 2)
        ((timeMeasureT T).prod μ) := by
      rw [← hnorm_eq]
      exact hprod_int
    simpa only [Real.norm_eq_abs, sq_abs] using hint
  refine memLp_iff.mpr ?_
  rw [trimMeasureT, eLpNorm_trim _ hpred]
  exact hmem_prod.eLpNorm_lt_top

/-- Predictable `L²` cell `(a, b] × Ω` with spatially `ℱ_a`-measurable `L²` amplitude `c`. -/
noncomputable def stepCellL2 [IsProbabilityMeasure μ] (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    {a b : ℝ≥0} (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : StronglyMeasurable[ℱ a] c) (hc_mem : MemLp c 2 μ) :
    PredictableL2 μ ℱ T :=
  (memLp_stepCellFun T hbT c hc_m hc_mem).toLp (Function.uncurry (stepCellFun a b c))

section StepCellProps

variable [IsProbabilityMeasure μ]

lemma stepCellL2_ae {T a b : ℝ≥0} (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : StronglyMeasurable[ℱ a] c) (hc_mem : MemLp c 2 μ) :
    (⇑(stepCellL2 T ℱ hbT c hc_m hc_mem) : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ]
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) := by
  rw [← uncurry_stepCellFun a b c]
  exact (memLp_stepCellFun T hbT c hc_m hc_mem).coeFn_toLp

lemma stepCellL2_norm_sq {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : StronglyMeasurable[ℱ a] c) (hc_mem : MemLp c 2 μ) :
    ‖stepCellL2 T ℱ hbT c hc_m hc_mem‖ ^ 2 =
      ((b : ℝ) - a) * ∫ ω, (c ω) ^ 2 ∂μ := by
  have hnorm : ‖stepCellL2 T ℱ hbT c hc_m hc_mem‖ ^ 2 =
      ∫ z, (stepCellL2 T ℱ hbT c hc_m hc_mem z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
    rw [MathFin.lp_two_norm_sq]
  have hpred_sq : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
      ((Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) z) ^ 2) := by
    have hpred : StronglyMeasurable[ℱ.predictable] (Function.uncurry (stepCellFun a b c)) :=
      stepCellFun_isStronglyPredictable c hc_m
    rw [uncurry_stepCellFun] at hpred
    exact (continuous_pow 2).comp_stronglyMeasurable hpred
  have htrim : ∫ z, ((Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) z) ^ 2
      ∂trimMeasureT (μ := μ) T ℱ =
      ∫ z, ((Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) z) ^ 2
      ∂((timeMeasureT T).prod μ) :=
    (integral_trim ℱ.predictable_le_prod hpred_sq).symm
  rw [hnorm, integral_congr_ae (stepCellL2_ae hbT c hc_m hc_mem |>.mono fun z hz ↦ by rw [hz]),
    htrim]
  let f : ℝ≥0 → ℝ := (Set.Ioc a b).indicator (fun _ ↦ 1)
  have heq : (fun z : ℝ≥0 × Ω ↦
        ((Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) z) ^ 2) =
      fun z ↦ f z.1 * (c z.2) ^ 2 := by
    ext ⟨s, ω⟩
    have hm : (s, ω) ∈ Set.Ioc a b ×ˢ (Set.univ : Set Ω) ↔ s ∈ Set.Ioc a b := by simp
    by_cases hs : s ∈ Set.Ioc a b
    · simp [f, Set.indicator_of_mem hs, Set.indicator_of_mem (hm.mpr hs)]
    · simp [f, Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hm.mp hs)]
  rw [heq, integral_prod_mul f (fun ω ↦ c ω ^ 2)]
  congr 1
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 T := fun s hs ↦ ⟨zero_le.trans_lt hs.1, hs.2.trans hbT⟩
  rw [integral_indicator measurableSet_Ioc, timeMeasureT,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]

lemma scalarDriftMod_stepCellL2 {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : StronglyMeasurable[ℱ a] c) (hc_mem : MemLp c 2 μ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      scalarDriftMod T ℱ (stepCellL2 T ℱ hbT c hc_m hc_mem) t ω =
        c ω * (min (b : ℝ) (t : ℝ) - min (a : ℝ) (t : ℝ)) := by
  have h_ae : (⇑(stepCellL2 T ℱ hbT c hc_m hc_mem) : ℝ≥0 × Ω → ℝ)
      =ᵐ[(timeMeasureT T).prod μ]
      (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) :=
    ae_eq_of_ae_eq_trim (stepCellL2_ae hbT c hc_m hc_mem)
  have h_swap : (fun p : Ω × ℝ≥0 ↦ ⇑(stepCellL2 T ℱ hbT c hc_m hc_mem) p.swap)
      =ᵐ[μ.prod (timeMeasureT T)]
      fun p : Ω × ℝ≥0 ↦ (Set.Ioc a b ×ˢ (Set.univ : Set Ω)).indicator (fun z ↦ c z.2) p.swap :=
    (Measure.measurePreserving_swap (μ := μ)
      (ν := timeMeasureT T)).quasiMeasurePreserving.ae_eq_comp h_ae
  have h_slice : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T),
      ⇑(stepCellL2 T ℱ hbT c hc_m hc_mem) (s, ω) =
        (Set.Ioc a b).indicator (fun _ ↦ c ω) s := by
    filter_upwards [Measure.ae_ae_of_ae_prod h_swap] with ω hω
    filter_upwards [hω] with s hs
    dsimp only [Prod.swap] at hs
    have hm_iff : (s, ω) ∈ Set.Ioc a b ×ˢ (Set.univ : Set Ω) ↔ s ∈ Set.Ioc a b := by simp
    by_cases hsm : s ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hsm]
      rwa [Set.indicator_of_mem (hm_iff.mpr hsm)] at hs
    · rw [Set.indicator_of_notMem hsm]
      rwa [Set.indicator_of_notMem (mt hm_iff.mp hsm)] at hs
  filter_upwards [scalarDriftMod_eq_setIntegral_all (μ := μ) T ℱ
      (stepCellL2 T ℱ hbT c hc_m hc_mem), h_slice] with ω hω1 hω2 t htT
  rw [hω1 t htT]
  have h_sub : (fun s ↦ ⇑(stepCellL2 T ℱ hbT c hc_m hc_mem) (s, ω))
      =ᵐ[timeMeasure.restrict (Set.Ioc 0 t)] (Set.Ioc a b).indicator (fun _ ↦ c ω) :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) hω2
  rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp h_sub)]
  rw [← integral_indicator measurableSet_Ioc, Set.indicator_indicator,
    integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc)]
  have hinter : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioc a b = Set.Ioc (min a t) (min b t) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, min_lt_iff, le_min_iff]
    constructor
    · rintro ⟨⟨_, hst⟩, hsa, hsb⟩
      exact ⟨Or.inl hsa, hsb, hst⟩
    · rintro ⟨ha | ht, hsb, hst⟩
      · exact ⟨⟨zero_le.trans_lt ha, hst⟩, ha, hsb⟩
      · exact absurd hst (not_le.mpr ht)
  rw [hinter, setIntegral_const, smul_eq_mul, mul_comm, Measure.real, timeMeasure_Ioc,
    ENNReal.toReal_ofReal]
  · simp [NNReal.coe_min]
  · exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (min_le_min_right t hab))

lemma itoContinuousMod_stepCellL2 {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBmeas : ∀ u, Measurable (B u))
    (hBcont : ∀ ω, Continuous fun u : ℝ≥0 ↦ B u ω)
    {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : Ω → ℝ)
    (hc_m : StronglyMeasurable[ℱ a] c) (hc_mem : MemLp c 2 μ) {t : ℝ≥0} (htT : t ≤ T) :
    (fun ω ↦ itoContinuousMod T hBmeas (stepCellL2 T ℱ hbT c hc_m hc_mem) t ω)
      =ᵐ[μ] fun ω ↦ c ω * (B (min b t) ω - B (min a t) ω) := by
  let c_n : ℕ → Ω → ℝ := fun n ω ↦ if |c ω| ≤ (n : ℝ) then c ω else 0
  have hcm_m : Measurable[ℱ a] c := hc_m.measurable
  have hc_n_m : ∀ n, Measurable[ℱ a] (c_n n) := fun n ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hcm_m) measurable_const)
      hcm_m measurable_const
  have hc_n_le : ∀ n ω, |c_n n ω| ≤ (n : ℝ) := fun n ω ↦ by
    dsimp only [c_n]
    split_ifs with h
    · exact h
    · simp
  have hc_n_b : ∀ n, ∃ C : ℝ, ∀ ω, |c_n n ω| ≤ C := fun n ↦ ⟨(n : ℝ), hc_n_le n⟩
  have hc_n_mem : ∀ n, MemLp (c_n n) 2 μ := fun n ↦
    MemLp.of_bound ((hc_n_m n).mono (ℱ.le a) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (n : ℝ) (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hc_n_le n ω)
  let S_n : ℕ → TBoundedSP T ℱ := fun n ↦ singleIocT T ℱ hab hbT (c_n n) (hc_n_m n) (hc_n_b n)
  let φ := stepCellL2 T ℱ hbT c hc_m hc_mem
  let φ_n : ℕ → PredictableL2 μ ℱ T := fun n ↦ simpleAssemblyT T ℱ (S_n n)
  have hφ_eq : ∀ n, φ_n n = stepCellL2 T ℱ hbT (c_n n)
      (hc_n_m n).stronglyMeasurable (hc_n_mem n) := by
    intro n
    apply Lp.ext
    filter_upwards [coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := μ) T ℱ) (S_n n),
      stepCellL2_ae hbT (c_n n) (hc_n_m n).stronglyMeasurable (hc_n_mem n)] with z h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    change ⇑(S_n n).val z.1 z.2 = _
    rw [coeFn_singleIocT]
    by_cases hm : z ∈ Set.Ioc a b ×ˢ (Set.univ : Set Ω)
    · simp [Set.indicator_of_mem hm, Set.indicator_of_mem hm.1]
    · have hz1 : z.1 ∉ Set.Ioc a b := fun h ↦ hm ⟨h, Set.mem_univ _⟩
      simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem hz1]
  have hsub_eq : ∀ n, φ - φ_n n = stepCellL2 T ℱ hbT (fun ω ↦ c ω - c_n n ω)
      (hc_m.sub (hc_n_m n).stronglyMeasurable) (hc_mem.sub (hc_n_mem n)) := by
    intro n
    rw [hφ_eq n]
    apply Lp.ext
    dsimp only [φ]
    filter_upwards [Lp.coeFn_sub (stepCellL2 T ℱ hbT c hc_m hc_mem) (stepCellL2 T ℱ hbT (c_n n)
        (hc_n_m n).stronglyMeasurable (hc_n_mem n)),
      stepCellL2_ae hbT c hc_m hc_mem,
      stepCellL2_ae hbT (c_n n) (hc_n_m n).stronglyMeasurable (hc_n_mem n),
      stepCellL2_ae hbT (fun ω ↦ c ω - c_n n ω)
        (hc_m.sub (hc_n_m n).stronglyMeasurable) (hc_mem.sub (hc_n_mem n))]
      with z hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3]
    by_cases hm : z ∈ Set.Ioc a b ×ˢ (Set.univ : Set Ω)
    · simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_of_notMem hm]
  have h_diff_tendsto : Tendsto (fun n ↦ ∫ ω, (c ω - c_n n ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (F := fun n ω ↦ (c ω - c_n n ω) ^ 2)
        (f := fun _ ↦ 0) (fun ω ↦ (c ω) ^ 2)
        (fun n ↦ ((hc_m.mono (ℱ.le a)).sub
          ((hc_n_m n).mono (ℱ.le a) le_rfl).stronglyMeasurable).pow 2 |>.aestronglyMeasurable)
        hc_mem.integrable_sq (fun n ↦ ae_of_all _ fun ω ↦ by
          dsimp only [c_n]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          split_ifs with hcn
          · simp [sq_nonneg]
          · simp)
        (ae_of_all _ fun ω ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge |c ω|
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hn' : |c ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
          simp [c_n, hn'])
  have hφ_tendsto : Tendsto φ_n atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun n ↦ ‖φ_n n - φ‖) = fun n ↦
        Real.sqrt (((b : ℝ) - a) * ∫ ω, (c ω - c_n n ω) ^ 2 ∂μ) := by
      ext n
      rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _), hsub_eq n,
        stepCellL2_norm_sq hab hbT _ _ _]
    rw [hnorm_eq]
    simpa [mul_zero] using ((tendsto_const_nhds.mul h_diff_tendsto).sqrt)
  have hLp : Tendsto (fun n ↦ itoProcessCLM hB T t hBmeas (φ_n n)) atTop
      (𝓝 (itoProcessCLM hB T t hBmeas φ)) :=
    ((itoProcessCLM hB T t hBmeas).continuous.tendsto φ).comp hφ_tendsto
  let F : ℕ → Ω → ℝ := fun n ω ↦ c_n n ω * (B (min b t) ω - B (min a t) ω)
  have hFn_ae : ∀ n, F n =ᵐ[μ] ⇑(itoProcessCLM hB T t hBmeas (φ_n n)) := by
    intro n
    have h1 : (itoProcessCLM hB T t hBmeas (φ_n n) : Ω → ℝ) =ᵐ[μ]
        itoSimpleProcess hBmeas (S_n n).val t := by
      rw [itoProcessCLM_simpleAssemblyT hB T t hBmeas (S_n n)]
      exact (memLp_itoSimpleProcess hB hBmeas (S_n n).val t).coeFn_toLp
    exact EventuallyEq.trans (ae_of_all _ fun ω ↦ (itoSimpleProcess_singleIocT hBmeas T hab hbT
      (c_n n) (hc_n_m n) (hc_n_b n) t ω).symm) h1.symm
  have hFn_mem : ∀ n, MemLp (F n) 2 μ := fun n ↦ (Lp.memLp _).ae_eq (hFn_ae n).symm
  have heLp : Tendsto (fun n ↦ eLpNorm (F n - ⇑(itoProcessCLM hB T t hBmeas φ)) 2 μ)
      atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFn_mem
      (⇑(itoProcessCLM hB T t hBmeas φ)) (Lp.memLp _)).mp ?_
    have hto : (fun n ↦ (hFn_mem n).toLp (F n)) =
        fun n ↦ itoProcessCLM hB T t hBmeas (φ_n n) := by
      funext n
      exact Lp.ext ((hFn_mem n).coeFn_toLp.trans (hFn_ae n))
    rw [hto]
    simpa only [Lp.toLp_coeFn] using hLp
  have hmeasH : TendstoInMeasure μ F atTop (⇑(itoProcessCLM hB T t hBmeas φ)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  have hmeasG : TendstoInMeasure μ F atTop
      (fun ω ↦ c ω * (B (min b t) ω - B (min a t) ω)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hFn_mem n).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |c ω|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hn' : |c ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp [F, c_n, hn']
  have h_clm_eq := tendstoInMeasure_ae_unique hmeasH hmeasG
  exact (itoContinuousMod_modification hB T hBmeas hBcont φ htT).trans h_clm_eq

private lemma lp_coeFn_finsetSum {α ι : Type*} {mα : MeasurableSpace α} (ν : Measure α)
    (s : Finset ι) (f : ι → Lp ℝ 2 ν) :
    (⇑(∑ k ∈ s, f k) : α → ℝ) =ᵐ[ν] fun x ↦ ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero (E := ℝ) 2 ν).mono fun z hz ↦ by simpa using hz
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks]
    filter_upwards [Lp.coeFn_add (f k) (∑ j ∈ s, f j), ih] with z hz hih
    rw [Finset.sum_insert hks]
    simpa [Pi.add_apply] using hz.trans (congrArg (f k z + ·) hih)

lemma scalarDriftMod_sum_ae {ι : Type*} [Fintype ι] (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (f : ι → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, scalarDriftMod T ℱ (∑ k : ι, f k) t ω =
      ∑ k : ι, scalarDriftMod T ℱ (f k) t ω := by
  have hsum : (⇑(∑ k : ι, f k) : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun z ↦ ∑ k : ι, f k z := lp_coeFn_finsetSum (trimMeasureT (μ := μ) T ℱ) Finset.univ f
  have h_ae : (⇑(∑ k : ι, f k) : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ ∑ k : ι, f k z := ae_eq_of_ae_eq_trim hsum
  have h_swap := (Measure.measurePreserving_swap (μ := μ)
    (ν := timeMeasureT T)).quasiMeasurePreserving.ae_eq_comp h_ae
  have h_int : ∀ k : ι, ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ f k (s, ω)) (Set.Ioc 0 T) timeMeasure :=
    fun k ↦ (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (f k))).integrable one_le_two
      |>.prod_left_ae
  have h_all_eq : ∀ᵐ ω ∂μ, ∀ k : ι,
      scalarDriftMod T ℱ (f k) = scalarDriftMod T ℱ (f k) := ae_of_all _ fun _ _ ↦ rfl
  filter_upwards [scalarDriftMod_eq_setIntegral_all (μ := μ) T ℱ (∑ k : ι, f k),
    ae_all_iff.mpr fun k ↦ scalarDriftMod_eq_setIntegral_all (μ := μ) T ℱ (f k),
    Measure.ae_ae_of_ae_prod h_swap, ae_all_iff.mpr h_int] with ω hsum_int hk_int hslice hint t htT
  rw [hsum_int t htT]
  have h_sub : (fun s ↦ ⇑(∑ k : ι, f k) (s, ω)) =ᵐ[timeMeasure.restrict (Set.Ioc 0 t)]
      fun s ↦ ∑ k : ι, f k (s, ω) :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) hslice
  rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp h_sub),
    integral_finsetSum Finset.univ fun k _ ↦ (hint k).mono_set (Set.Ioc_subset_Ioc_right htT)]
  exact Finset.sum_congr rfl fun k _ ↦ (hk_int k t htT).symm

lemma itoContinuousMod_sum_ae_at {ι : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (hBcont : ∀ ω, Continuous fun u ↦ B u ω) (s : Finset ι) (f : ι → PredictableL2 μ ℱ T)
    {t : ℝ≥0} (htT : t ≤ T) :
    ∀ᵐ ω ∂μ, itoContinuousMod T hBmeas (∑ k ∈ s, f k) t ω =
      ∑ k ∈ s, itoContinuousMod T hBmeas (f k) t ω := by
  have hclm_sum : itoProcessCLM hB T t hBmeas (∑ k ∈ s, f k) =
      ∑ k ∈ s, itoProcessCLM hB T t hBmeas (f k) := map_sum _ _ _
  have hcoe_sum := lp_coeFn_finsetSum μ s (fun k ↦ itoProcessCLM hB T t hBmeas (f k))
  have hmod_all : ∀ᵐ ω ∂μ, ∀ k ∈ s,
      itoContinuousMod T hBmeas (f k) t ω = (itoProcessCLM hB T t hBmeas (f k) : Ω → ℝ) ω :=
    (ae_ball_iff s.countable_toSet).mpr fun k _ ↦
      itoContinuousMod_modification hB T hBmeas hBcont (f k) htT
  filter_upwards [itoContinuousMod_modification hB T hBmeas hBcont (∑ k ∈ s, f k) htT,
    hcoe_sum, hmod_all] with ω htot hcoe hmod
  rw [htot, hclm_sum, hcoe]
  exact Finset.sum_congr rfl fun k hk ↦ (hmod k hk).symm

end StepCellProps

end StepCells

section EulerDataAndGrid

/-- Time-dependent deterministic SDE data with spatial Lipschitz and time-Hölder-`1/2`
regularity for multidimensional Euler–Maruyama convergence (`4.25`). -/
structure MultiSDEEulerTimeData (d m : ℕ) where
  /-- Time- and state-dependent drift field `(t, x) ↦ b(t, x) ∈ ℝ^d`. -/
  drift : ℝ → MultiState d → MultiState d
  /-- Time- and state-dependent diffusion columns `(t, x, j) ↦ σ_j(t, x) ∈ ℝ^d`. -/
  diff : ℝ → MultiState d → Fin m → MultiState d
  /-- Spatial Lipschitz constant for `drift`. -/
  driftLip : ℝ≥0
  /-- Spatial Lipschitz constant for each diffusion column `diff · · j`. -/
  diffLip : ℝ≥0
  /-- Time-Hölder-`1/2` constant `K_t ≥ 0`. -/
  timeHolder : ℝ
  /-- Continuity of `(t, x) ↦ drift t x`. -/
  continuous_drift : Continuous (fun p : ℝ × MultiState d ↦ drift p.1 p.2)
  /-- Continuity of `(t, x) ↦ diff t x j`. -/
  continuous_diff : ∀ j : Fin m, Continuous (fun p : ℝ × MultiState d ↦ diff p.1 p.2 j)
  /-- Uniform spatial Lipschitzness of `drift`. -/
  drift_lip : ∀ t : ℝ, LipschitzWith driftLip (drift t)
  /-- Uniform spatial Lipschitzness of `diff`. -/
  diff_lip : ∀ (t : ℝ) (j : Fin m), LipschitzWith diffLip (fun x ↦ diff t x j)
  /-- Nonnegativity of `timeHolder`. -/
  timeHolder_nonneg : 0 ≤ timeHolder
  /-- Time-Hölder-`1/2` bound on `drift` with linear spatial growth. -/
  drift_time_holder : ∀ s t : ℝ, ∀ x : MultiState d,
    ‖drift t x - drift s x‖ ≤ timeHolder * (1 + ‖x‖) * Real.sqrt |t - s|
  /-- Time-Hölder-`1/2` bound on `diff` with linear spatial growth. -/
  diff_time_holder : ∀ (s t : ℝ) (x : MultiState d) (j : Fin m),
    ‖diff t x j - diff s x j‖ ≤ timeHolder * (1 + ‖x‖) * Real.sqrt |t - s|

/-- Convert `MultiSDEEulerTimeData` into `NonautonomousMultiSDEData`. -/
def MultiSDEEulerTimeData.toSDEData {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d m : ℕ} (S : MultiSDEEulerTimeData d m) :
    NonautonomousMultiSDEData ℱ μ d m :=
  NonautonomousMultiSDEData.ofDeterministic S.drift S.diff
    S.continuous_drift S.continuous_diff S.drift_lip S.diff_lip

/-- Autonomous spatial Lipschitz coefficients give `MultiSDEEulerTimeData` with
`timeHolder = 0`. -/
def MultiSDEEulerTimeData.ofAutonomous {d m : ℕ}
    (b : MultiState d → MultiState d) (σ : MultiState d → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : ∀ j, LipschitzWith Lσ (fun x ↦ σ x j)) :
    MultiSDEEulerTimeData d m where
  drift := fun _ x ↦ b x
  diff := fun _ x j ↦ σ x j
  driftLip := Lb
  diffLip := Lσ
  timeHolder := 0
  continuous_drift := hb.continuous.comp continuous_snd
  continuous_diff j := (hσ j).continuous.comp continuous_snd
  drift_lip _ := hb
  diff_lip _ j := hσ j
  timeHolder_nonneg := le_rfl
  drift_time_holder _ _ x := by simp
  diff_time_holder _ _ x j := by simp

/-- Discrete Euler–Maruyama grid times `t_k = k * h`. -/
def multiEulerTime (h : ℝ≥0) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * h

lemma multiEulerTime_zero (h : ℝ≥0) : multiEulerTime h 0 = 0 := by simp [multiEulerTime]

lemma multiEulerTime_mono (h : ℝ≥0) {a b : ℕ} (hab : a ≤ b) :
    multiEulerTime h a ≤ multiEulerTime h b :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) bot_le

lemma multiEulerTime_succ_sub (h : ℝ≥0) (k : ℕ) :
    (multiEulerTime h (k + 1) : ℝ) - (multiEulerTime h k : ℝ) = (h : ℝ) := by
  simp only [multiEulerTime]
  push_cast
  ring

/-- Discrete multidimensional Euler–Maruyama state recursion `X^E_k` with step size `h`
driven by `W : Fin m → ℝ≥0 → Ω → ℝ` from initial state `X₀`. -/
noncomputable def multiEulerState {Ω : Type*} {d m : ℕ}
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (X₀ : Ω → MultiState d) :
    ℕ → Ω → MultiState d
  | 0, ω => X₀ ω
  | k + 1, ω =>
    let t := (multiEulerTime h k : ℝ)
    let x := multiEulerState b σ W h X₀ k ω
    x + (h : ℝ) • b t x +
      ∑ j : Fin m, (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) • σ t x j

private lemma multiEulerState_eq_fin_sum {Ω : Type*} {d m : ℕ}
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (X₀ : Ω → MultiState d) (K : ℕ) (ω : Ω) :
    multiEulerState b σ W h X₀ K ω =
      X₀ ω + WithLp.toLp 2 (fun a : Fin d ↦
        (∑ k : Fin K, (h : ℝ) * b (multiEulerTime h k.val : ℝ)
          (multiEulerState b σ W h X₀ k.val ω) a) +
        ∑ j : Fin m, ∑ k : Fin K, σ (multiEulerTime h k.val : ℝ)
          (multiEulerState b σ W h X₀ k.val ω) j a *
          (W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω)) := by
  induction K with
  | zero => ext a; simp [multiEulerState]
  | succ K ih =>
    ext a
    have hih := congrArg (fun v : MultiState d ↦ v a) ih
    have h_apply : ∀ (s : Finset (Fin m)) (g : Fin m → MultiState d) (b : Fin d),
        (∑ j ∈ s, g j) b = ∑ j ∈ s, g j b := by
      intro s g b
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ihs => simp [Finset.sum_insert hjs, PiLp.add_apply, ihs]
    simp only [multiEulerState, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hih ⊢
    rw [hih, h_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Finset.sum_add_distrib]
    have hcomm : ∀ (f g : Fin m → ℝ), ∑ j : Fin m, f j * g j = ∑ j : Fin m, g j * f j :=
      fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

lemma multiEulerState_adapted_and_memLp
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (k : ℕ) (hkT : multiEulerTime h k ≤ T) :
    StronglyMeasurable[ℱ (multiEulerTime h k)] (multiEulerState S.drift S.diff W h X₀ k) ∧
      MemLp (multiEulerState S.drift S.diff W h X₀ k) 2 μ := by
  induction k with
  | zero =>
    rw [multiEulerTime_zero]
    exact ⟨hX₀, hX₀_mem⟩
  | succ k ih =>
    have hkk1 : multiEulerTime h k ≤ multiEulerTime h (k + 1) :=
      multiEulerTime_mono h (Nat.le_succ k)
    have hkT' : multiEulerTime h k ≤ T := hkk1.trans hkT
    obtain ⟨hk_m, hk_mem⟩ := ih hkT'
    let tk := multiEulerTime h k
    let tk1 := multiEulerTime h (k + 1)
    let Xk := multiEulerState S.drift S.diff W h X₀ k
    have hXk_tk1 : StronglyMeasurable[ℱ tk1] Xk := hk_m.mono (ℱ.mono hkk1)
    have hb_m : StronglyMeasurable[ℱ tk] (fun ω ↦ S.drift (tk : ℝ) (Xk ω)) :=
      (S.continuous_drift.comp
        (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable hk_m.measurable
    have hb_mem : MemLp (fun ω ↦ S.drift (tk : ℝ) (Xk ω)) 2 μ := by
      have hb_sm : StronglyMeasurable (fun ω ↦ S.drift (tk : ℝ) (Xk ω)) :=
        hb_m.mono (ℱ.le tk)
      have hnorm : ∀ ω, ‖S.drift (tk : ℝ) (Xk ω)‖ ≤
          (S.driftLip : ℝ) * ‖Xk ω‖ + ‖S.drift (tk : ℝ) 0‖ := fun ω ↦ by
        have h1 := (S.drift_lip (tk : ℝ)).dist_le_mul (Xk ω) 0
        rw [dist_eq_norm, dist_zero_right] at h1
        have h2 := norm_le_norm_add_norm_sub' (S.drift (tk : ℝ) (Xk ω)) (S.drift (tk : ℝ) 0)
        linarith
      exact (hk_mem.norm.const_mul (S.driftLip : ℝ) |>.add
        (memLp_const ‖S.drift (tk : ℝ) 0‖)).mono' hb_sm.aestronglyMeasurable
        (ae_of_all _ hnorm)
    have hdiff_m : ∀ j : Fin m, StronglyMeasurable[ℱ tk] (fun ω ↦ S.diff (tk : ℝ) (Xk ω) j) :=
      fun j ↦ ((S.continuous_diff j).comp
        (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable hk_m.measurable
    have hdiff_mem : ∀ j : Fin m, MemLp (fun ω ↦ S.diff (tk : ℝ) (Xk ω) j) 2 μ := by
      intro j
      have hsm := (hdiff_m j).mono (ℱ.le tk)
      have hnorm : ∀ ω, ‖S.diff (tk : ℝ) (Xk ω) j‖ ≤
          (S.diffLip : ℝ) * ‖Xk ω‖ + ‖S.diff (tk : ℝ) 0 j‖ := fun ω ↦ by
        have h1 := (S.diff_lip (tk : ℝ) j).dist_le_mul (Xk ω) 0
        rw [dist_eq_norm, dist_zero_right] at h1
        have h2 := norm_le_norm_add_norm_sub' (S.diff (tk : ℝ) (Xk ω) j) (S.diff (tk : ℝ) 0 j)
        linarith
      exact (hk_mem.norm.const_mul (S.diffLip : ℝ) |>.add
        (memLp_const ‖S.diff (tk : ℝ) 0 j‖)).mono' hsm.aestronglyMeasurable
        (ae_of_all _ hnorm)
    have hterm_m : ∀ j : Fin m, StronglyMeasurable[ℱ tk1] (fun ω ↦
        (W j tk1 ω - W j tk ω) • S.diff (tk : ℝ) (Xk ω) j) := by
      intro j
      have hW1 : StronglyMeasurable[ℱ tk1] (W j tk1) := (hW.brownian j).stronglyAdapted tk1
      have hW0 : StronglyMeasurable[ℱ tk1] (W j tk) :=
        ((hW.brownian j).stronglyAdapted tk).mono (ℱ.mono hkk1)
      have hσ_tk1 : StronglyMeasurable[ℱ tk1] (fun ω ↦ S.diff (tk : ℝ) (Xk ω) j) :=
        (hdiff_m j).mono (ℱ.mono hkk1)
      exact (hW1.sub hW0).smul hσ_tk1
    have hterm_mem : ∀ j : Fin m, MemLp (fun ω ↦
        (W j tk1 ω - W j tk ω) • S.diff (tk : ℝ) (Xk ω) j) 2 μ := by
      intro j
      refine memLp_multiState_of_coords ((hterm_m j).mono (ℱ.le tk1)) fun a ↦ ?_
      have hcoord_m : StronglyMeasurable[ℱ tk] (fun ω ↦ S.diff (tk : ℝ) (Xk ω) j a) :=
        (EuclideanSpace.proj a).continuous.stronglyMeasurable.comp_measurable
          (hdiff_m j).measurable
      have hcoord_mem : MemLp (fun ω ↦ S.diff (tk : ℝ) (Xk ω) j a) 2 μ := by
        refine (hdiff_mem j).norm.mono' (hcoord_m.mono (ℱ.le tk)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (S.diff (tk : ℝ) (Xk ω) j) a
      let cell := stepCellL2 T ℱ hkT (fun ω ↦ S.diff (tk : ℝ) (Xk ω) j a) hcoord_m hcoord_mem
      have hmod := itoContinuousMod_stepCellL2 (hW.brownian j) (hW.measurable j)
        (hW.continuous_eval j) hkk1 hkT _ hcoord_m hcoord_mem hkT
      have hclm := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) cell hkT
      have hmem_cell : MemLp (fun ω ↦ itoContinuousMod T (hW.measurable j) cell tk1 ω) 2 μ :=
        (Lp.memLp _).ae_eq hclm.symm
      refine hmem_cell.ae_eq ?_
      filter_upwards [hmod] with ω hω
      simpa [min_eq_left hkk1, min_eq_left le_rfl, PiLp.smul_apply, smul_eq_mul, mul_comm] using hω
    have hsum_m : StronglyMeasurable[ℱ tk1] (fun ω ↦ ∑ j : Fin m,
        (W j tk1 ω - W j tk ω) • S.diff (tk : ℝ) (Xk ω) j) := by
      let _ : MeasurableSpace Ω := (ℱ tk1 : MeasurableSpace Ω)
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hterm_m j
    have hsum_mem : MemLp (fun ω ↦ ∑ j : Fin m,
        (W j tk1 ω - W j tk ω) • S.diff (tk : ℝ) (Xk ω) j) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦ hterm_mem j
    refine ⟨(hXk_tk1.add ((hb_m.mono (ℱ.mono hkk1)).const_smul (h : ℝ))).add hsum_m,
      (hk_mem.add (hb_mem.const_smul (h : ℝ))).add hsum_mem⟩

lemma eulerFieldCoord_adapted_and_memLp
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (k : ℕ) (hkT : multiEulerTime h k ≤ T)
    (g : ℝ → MultiState d → MultiState d) (L : ℝ≥0)
    (hg_cont : Continuous (Function.uncurry g))
    (hg_lip : ∀ t, LipschitzWith L (g t)) (a : Fin d) :
    StronglyMeasurable[ℱ (multiEulerTime h k)]
        (fun ω ↦ g (multiEulerTime h k : ℝ) (multiEulerState S.drift S.diff W h X₀ k ω) a) ∧
      MemLp (fun ω ↦ g (multiEulerTime h k : ℝ)
        (multiEulerState S.drift S.diff W h X₀ k ω) a) 2 μ := by
  let tk := multiEulerTime h k
  let hm := multiEulerState_adapted_and_memLp hW T S hX₀ hX₀_mem h k hkT
  let Xk := multiEulerState S.drift S.diff W h X₀ k
  have hg_m : StronglyMeasurable[ℱ tk] (fun ω ↦ g (tk : ℝ) (Xk ω)) :=
    (hg_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.comp_measurable
      hm.1.measurable
  have hcm : StronglyMeasurable[ℱ tk] (fun ω ↦ g (tk : ℝ) (Xk ω) a) :=
    (EuclideanSpace.proj a).continuous.stronglyMeasurable.comp_measurable hg_m.measurable
  refine ⟨hcm, ?_⟩
  have hgm : MemLp (fun ω ↦ g (tk : ℝ) (Xk ω)) 2 μ := by
    have hnorm : ∀ ω, ‖g (tk : ℝ) (Xk ω)‖ ≤ (L : ℝ) * ‖Xk ω‖ + ‖g (tk : ℝ) 0‖ := fun ω ↦ by
      have h1 := (hg_lip (tk : ℝ)).dist_le_mul (Xk ω) 0
      rw [dist_eq_norm, dist_zero_right] at h1
      have h2 := norm_le_norm_add_norm_sub' (g (tk : ℝ) (Xk ω)) (g (tk : ℝ) 0)
      linarith
    exact (hm.2.norm.const_mul (L : ℝ) |>.add (memLp_const ‖g (tk : ℝ) 0‖)).mono'
      (hg_m.mono (ℱ.le tk)).aestronglyMeasurable (ae_of_all _ hnorm)
  refine hgm.norm.mono' (hcm.mono (ℱ.le tk)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact PiLp.norm_apply_le (g (tk : ℝ) (Xk ω)) a

/-- Predictable `L²` cell representing the Euler–Maruyama drift on `(t_k, t_{k+1}]`. -/
noncomputable def multiEulerDriftCell
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (k : ℕ) (hk1T : multiEulerTime h (k + 1) ≤ T) (a : Fin d) :
    PredictableL2 μ ℱ T :=
  let hkT := (multiEulerTime_mono h (Nat.le_succ k)).trans hk1T
  let hp := eulerFieldCoord_adapted_and_memLp hW T S hX₀ hX₀_mem h k hkT S.drift S.driftLip
    S.continuous_drift S.drift_lip a
  stepCellL2 T ℱ hk1T _ hp.1 hp.2

/-- Predictable `L²` cell representing Euler–Maruyama diffusion column `j` on `(t_k, t_{k+1}]`. -/
noncomputable def multiEulerDiffCell
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (k : ℕ) (hk1T : multiEulerTime h (k + 1) ≤ T) (a : Fin d) (j : Fin m) :
    PredictableL2 μ ℱ T :=
  let hkT := (multiEulerTime_mono h (Nat.le_succ k)).trans hk1T
  let hp := eulerFieldCoord_adapted_and_memLp hW T S hX₀ hX₀_mem h k hkT
    (fun t x ↦ S.diff t x j) S.diffLip (S.continuous_diff j) (fun t ↦ S.diff_lip t j) a
  stepCellL2 T ℱ hk1T _ hp.1 hp.2

lemma multiEulerDriftCell_ae
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (k : ℕ) (hk1T : multiEulerTime h (k + 1) ≤ T) (a : Fin d) :
    (⇑(multiEulerDriftCell hW T S hX₀ hX₀_mem h k hk1T a) : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ]
      (Set.Ioc (multiEulerTime h k) (multiEulerTime h (k + 1)) ×ˢ (Set.univ : Set Ω)).indicator
        (fun z ↦ S.drift (multiEulerTime h k : ℝ)
          (multiEulerState S.drift S.diff W h X₀ k z.2) a) := by
  dsimp only [multiEulerDriftCell]
  exact stepCellL2_ae hk1T _ _ _

lemma multiEulerDiffCell_ae
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (k : ℕ) (hk1T : multiEulerTime h (k + 1) ≤ T) (a : Fin d) (j : Fin m) :
    (⇑(multiEulerDiffCell hW T S hX₀ hX₀_mem h k hk1T a j) : ℝ≥0 × Ω → ℝ)
      =ᵐ[trimMeasureT (μ := μ) T ℱ]
      (Set.Ioc (multiEulerTime h k) (multiEulerTime h (k + 1)) ×ˢ (Set.univ : Set Ω)).indicator
        (fun z ↦ S.diff (multiEulerTime h k : ℝ)
          (multiEulerState S.drift S.diff W h X₀ k z.2) j a) := by
  dsimp only [multiEulerDiffCell]
  exact stepCellL2_ae hk1T _ _ _

/-- Cumulative piecewise-constant predictable drift integrand for the Euler–Maruyama
interpolation on `[0, multiEulerTime h N]`. -/
noncomputable def multiEulerDriftIntegrand
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T) :
    Fin d → PredictableL2 μ ℱ T :=
  fun a ↦ ∑ k : Fin N, multiEulerDriftCell hW T S hX₀ hX₀_mem h k.val
    ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a

/-- Cumulative piecewise-constant predictable diffusion integrand for the Euler–Maruyama
interpolation on `[0, multiEulerTime h N]`. -/
noncomputable def multiEulerDiffIntegrand
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T) :
    Fin d → Fin m → PredictableL2 μ ℱ T :=
  fun a j ↦ ∑ k : Fin N, multiEulerDiffCell hW T S hX₀ hX₀_mem h k.val
    ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a j

/-- Continuous-time multidimensional Euler–Maruyama interpolation process on `[0, T]`,
expressed directly as a `multiItoProcess`. -/
noncomputable def multiEulerContinuous
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T) :
    ℝ≥0 → Ω → MultiState d :=
  multiItoProcess hW T X₀
    (multiEulerDriftIntegrand hW T S hX₀ hX₀_mem h N hNT)
    (multiEulerDiffIntegrand hW T S hX₀ hX₀_mem h N hNT)

lemma multiEulerContinuous_isStronglyPredictable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T) :
    IsStronglyPredictable ℱ (multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT) :=
  multiItoProcess_isStronglyPredictable hW T hX₀ _ _

lemma multiEulerContinuous_memLp
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T) {t : ℝ≥0} (htT : t ≤ T) :
    MemLp (multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT t) 2 μ :=
  multiItoProcess_memLp hW T hX₀_mem _ _ htT

lemma multiEulerContinuous_at_grid
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (h : ℝ≥0) (N : ℕ) (hNT : multiEulerTime h N ≤ T) (K : ℕ) (hKN : K ≤ N) :
    (fun ω ↦ multiEulerContinuous hW T S hX₀ hX₀_mem h N hNT (multiEulerTime h K) ω)
      =ᵐ[μ] multiEulerState S.drift S.diff W h X₀ K := by
  let bE := multiEulerDriftIntegrand hW T S hX₀ hX₀_mem h N hNT
  let HE := multiEulerDiffIntegrand hW T S hX₀ hX₀_mem h N hNT
  have hK_le : multiEulerTime h K ≤ T := (multiEulerTime_mono h hKN).trans hNT
  have h_drift_sum : ∀ a : Fin d, (fun ω ↦ scalarDriftMod T ℱ (bE a) (multiEulerTime h K) ω) =ᵐ[μ]
      fun ω ↦ ∑ k : Fin K,
        (h : ℝ) * S.drift (multiEulerTime h k.val : ℝ)
          (multiEulerState S.drift S.diff W h X₀ k.val ω) a := by
    intro a
    have h_cell : ∀ k : Fin N, ∀ᵐ ω ∂μ,
        scalarDriftMod T ℱ (multiEulerDriftCell hW T S hX₀ hX₀_mem h k.val
          ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a)
          (multiEulerTime h K) ω =
          S.drift (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val ω) a *
            (min (multiEulerTime h (k.val + 1) : ℝ) (multiEulerTime h K : ℝ) -
              min (multiEulerTime h k.val : ℝ) (multiEulerTime h K : ℝ)) := by
      intro k
      have hk1T := (multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT
      dsimp only [multiEulerDriftCell]
      filter_upwards [scalarDriftMod_stepCellL2 (multiEulerTime_mono h (Nat.le_succ k.val))
          hk1T _ _ _] with ω hω
      exact hω (multiEulerTime h K) hK_le
    have h_lin := scalarDriftMod_sum_ae T ℱ (fun k : Fin N ↦
      multiEulerDriftCell hW T S hX₀ hX₀_mem h k.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a)
    filter_upwards [h_lin, ae_all_iff.mpr h_cell] with ω hlin hc
    rw [show bE a = ∑ k : Fin N, multiEulerDriftCell hW T S hX₀ hX₀_mem h k.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a from rfl,
      hlin (multiEulerTime h K) hK_le]
    simp_rw [hc]
    have hsplit := Finset.sum_fin_eq_sum_range (n := N)
      (c := fun k ↦ S.drift (multiEulerTime h k : ℝ)
        (multiEulerState S.drift S.diff W h X₀ k ω) a *
        (min (multiEulerTime h (k + 1) : ℝ) (multiEulerTime h K : ℝ) -
          min (multiEulerTime h k : ℝ) (multiEulerTime h K : ℝ)))
    have hrange : ∀ k : ℕ, k ∈ Finset.range N →
        (if hlt : k < N then S.drift (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) a *
            (min (multiEulerTime h (k + 1) : ℝ) (multiEulerTime h K : ℝ) -
              min (multiEulerTime h k : ℝ) (multiEulerTime h K : ℝ))
          else 0) =
        if k < K then (h : ℝ) * S.drift (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) a else 0 := by
      intro k hkN
      rw [Finset.mem_range] at hkN
      simp only [hkN, ↓reduceDIte]
      by_cases hkK : k < K
      · simp only [hkK, ↓reduceIte]
        have hk1K : k + 1 ≤ K := Nat.succ_le_of_lt hkK
        rw [min_eq_left (NNReal.coe_le_coe.mpr (multiEulerTime_mono h hk1K)),
          min_eq_left (NNReal.coe_le_coe.mpr (multiEulerTime_mono h hkK.le)),
          multiEulerTime_succ_sub, mul_comm]
      · simp only [hkK, ↓reduceIte]
        have hKk : K ≤ k := Nat.le_of_not_gt hkK
        rw [min_eq_right
            (NNReal.coe_le_coe.mpr (multiEulerTime_mono h (hKk.trans (Nat.le_succ k)))),
          min_eq_right (NNReal.coe_le_coe.mpr (multiEulerTime_mono h hKk)), sub_self, mul_zero]
    calc (∑ k : Fin N, S.drift (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val ω) a *
            (min (multiEulerTime h (k.val + 1) : ℝ) (multiEulerTime h K : ℝ) -
              min (multiEulerTime h k.val : ℝ) (multiEulerTime h K : ℝ)))
        = ∑ k ∈ Finset.range N, if hlt : k < N then _ else 0 := hsplit
      _ = ∑ k ∈ Finset.range N, if k < K then (h : ℝ) * S.drift (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) a else 0 :=
          Finset.sum_congr rfl hrange
      _ = ∑ k ∈ Finset.range K, (h : ℝ) * S.drift (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) a := by
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1.trans_le hKN, h1⟩⟩
      _ = ∑ k : Fin K, (h : ℝ) * S.drift (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val ω) a := by
          rw [← Fin.sum_univ_eq_sum_range]
  have h_ito_sum : ∀ (a : Fin d) (j : Fin m),
      (fun ω ↦ itoContinuousMod T (hW.measurable j) (HE a j) (multiEulerTime h K) ω) =ᵐ[μ]
      fun ω ↦ ∑ k : Fin K,
        S.diff (multiEulerTime h k.val : ℝ) (multiEulerState S.drift S.diff W h X₀ k.val ω) j a *
          (W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω) := by
    intro a j
    have h_cell : ∀ k : Fin N,
        (fun ω ↦ itoContinuousMod T (hW.measurable j) (multiEulerDiffCell hW T S hX₀ hX₀_mem h k.val
          ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a j)
          (multiEulerTime h K) ω) =ᵐ[μ]
        fun ω ↦ S.diff (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val ω) j a *
            (W j (min (multiEulerTime h (k.val + 1)) (multiEulerTime h K)) ω -
              W j (min (multiEulerTime h k.val) (multiEulerTime h K)) ω) := by
      intro k
      dsimp only [multiEulerDiffCell]
      exact itoContinuousMod_stepCellL2 (hW.brownian j) (hW.measurable j) (hW.continuous_eval j)
        (multiEulerTime_mono h (Nat.le_succ k.val))
        ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) _ _ _ hK_le
    have h_lin := itoContinuousMod_sum_ae_at (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) Finset.univ
      (fun k : Fin N ↦ multiEulerDiffCell hW T S hX₀ hX₀_mem h k.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a j) hK_le
    filter_upwards [h_lin, ae_all_iff.mpr h_cell] with ω hlin hc
    rw [show HE a j = ∑ k : Fin N, multiEulerDiffCell hW T S hX₀ hX₀_mem h k.val
        ((multiEulerTime_mono h (Nat.succ_le_of_lt k.isLt)).trans hNT) a j from rfl, hlin]
    simp_rw [hc]
    have hsplit := Finset.sum_fin_eq_sum_range (n := N)
      (c := fun k ↦ S.diff (multiEulerTime h k : ℝ)
        (multiEulerState S.drift S.diff W h X₀ k ω) j a *
        (W j (min (multiEulerTime h (k + 1)) (multiEulerTime h K)) ω -
          W j (min (multiEulerTime h k) (multiEulerTime h K)) ω))
    have hrange : ∀ k : ℕ, k ∈ Finset.range N →
        (if hlt : k < N then S.diff (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) j a *
            (W j (min (multiEulerTime h (k + 1)) (multiEulerTime h K)) ω -
              W j (min (multiEulerTime h k) (multiEulerTime h K)) ω)
          else 0) =
        if k < K then S.diff (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) j a *
            (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) else 0 := by
      intro k hkN
      rw [Finset.mem_range] at hkN
      simp only [hkN, ↓reduceDIte]
      by_cases hkK : k < K
      · simp only [hkK, ↓reduceIte,
          min_eq_left (multiEulerTime_mono h (Nat.succ_le_of_lt hkK)),
          min_eq_left (multiEulerTime_mono h hkK.le)]
      · simp only [hkK, ↓reduceIte]
        have hKk : K ≤ k := Nat.le_of_not_gt hkK
        rw [min_eq_right (multiEulerTime_mono h (hKk.trans (Nat.le_succ k))),
          min_eq_right (multiEulerTime_mono h hKk), sub_self, mul_zero]
    calc (∑ k : Fin N, S.diff (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val ω) j a *
            (W j (min (multiEulerTime h (k.val + 1)) (multiEulerTime h K)) ω -
              W j (min (multiEulerTime h k.val) (multiEulerTime h K)) ω))
        = ∑ k ∈ Finset.range N, if hlt : k < N then _ else 0 := hsplit
      _ = ∑ k ∈ Finset.range N, if k < K then S.diff (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) j a *
            (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) else 0 :=
          Finset.sum_congr rfl hrange
      _ = ∑ k ∈ Finset.range K, S.diff (multiEulerTime h k : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k ω) j a *
            (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) := by
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1.trans_le hKN, h1⟩⟩
      _ = ∑ k : Fin K, S.diff (multiEulerTime h k.val : ℝ)
            (multiEulerState S.drift S.diff W h X₀ k.val ω) j a *
            (W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω) := by
          rw [← Fin.sum_univ_eq_sum_range]
  filter_upwards [ae_all_iff.mpr h_drift_sum,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ h_ito_sum a j] with ω hd hi
  rw [multiEulerState_eq_fin_sum S.drift S.diff W h X₀ K ω]
  ext a
  simp only [multiEulerContinuous, multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
    PiLp.add_apply]
  have h_ito : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (HE a j) (multiEulerTime h K) ω) =
      ∑ j : Fin m, ∑ k : Fin K, S.diff (multiEulerTime h k.val : ℝ)
        (multiEulerState S.drift S.diff W h X₀ k.val ω) j a *
        (W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω) :=
    Finset.sum_congr rfl fun j _ ↦ hi a j
  rw [hd a, h_ito, add_assoc]

end EulerDataAndGrid

end OptimizationDynamics.Probability.Multidim
