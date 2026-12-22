/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
public import OptimizationDynamics.Probability.Multidim.StepGrid
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry

/-! # Multidimensional `C^{1,2}` Itô Formula for Simple Coefficients (Main Theorem)

This module finishes the proof of `multi_ito_formula_simple` by combining the `L¹`/`L²` convergence
of the discretized stochastic integral, space-time Taylor remainders, and quadratic variation
fluctuations along `refinedGrid`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Probability.Multidim

section CoreHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

lemma abs_integral_le_sqrt_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  have hsq := MathFin.sq_integral_le_measureReal_mul hf.abs
  have hsq' : (∫ ω, |f ω| ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
    simpa [measure_univ, ENNReal.toReal_one, one_mul, Pi.abs_apply, sq_abs] using hsq
  exact Real.le_sqrt_of_sq_le hsq'

private lemma setIntegral_abs_le_sqrt_mul {f : Ω → ℝ} (hf : MemLp f 2 μ) {E : Set Ω} :
    ∫ ω in E, |f ω| ∂μ ≤ Real.sqrt (μ.real E) * Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  have hfin : IsFiniteMeasure (μ.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_lt_top μ E⟩
  have hsq := MathFin.sq_integral_le_measureReal_mul (ν := μ.restrict E)
    (hf.abs.mono_measure Measure.restrict_le_self)
  rw [Measure.restrict_apply_univ, ← measureReal_def] at hsq
  have h_le : ∫ ω in E, |f ω| ^ 2 ∂μ ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
    simp_rw [sq_abs]
    exact setIntegral_le_integral hf.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hprod : (∫ ω in E, |f ω| ∂μ) ^ 2 ≤ μ.real E * ∫ ω, (f ω) ^ 2 ∂μ :=
    hsq.trans (mul_le_mul_of_nonneg_left h_le ENNReal.toReal_nonneg)
  calc ∫ ω in E, |f ω| ∂μ
      ≤ Real.sqrt (μ.real E * ∫ ω, (f ω) ^ 2 ∂μ) := Real.le_sqrt_of_sq_le hprod
    _ = Real.sqrt (μ.real E) * Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) :=
        Real.sqrt_mul ENNReal.toReal_nonneg _

omit [IsProbabilityMeasure μ] in
private lemma coe_finsetSum_tBoundedSP {T : ℝ≥0} {ι : Type*} (S : Finset ι)
    (G : ι → TBoundedSP T ℱ) (s : ℝ≥0) (ω : Ω) :
    ⇑(∑ k ∈ S, G k).val s ω = ∑ k ∈ S, ⇑(G k).val s ω := by
  classical
  induction S using Finset.induction with
  | empty => simp [SimpleProcess.apply_eq]
  | @insert k r hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    change ⇑((G k).val + (∑ i ∈ r, G i).val) s ω = _
    rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, ih]

omit [IsProbabilityMeasure μ] in
private lemma itoSimpleProcess_finsetSum {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ u, Measurable (B u))
    {T : ℝ≥0} {ι : Type*} (S : Finset ι) (G : ι → TBoundedSP T ℱ) (t : ℝ≥0) (ω : Ω) :
    itoSimpleProcess hBmeas (∑ k ∈ S, G k).val t ω =
      ∑ k ∈ S, itoSimpleProcess hBmeas (G k).val t ω := by
  classical
  induction S using Finset.induction with
  | empty => simp [itoSimpleProcess_apply, Finsupp.sum]
  | @insert k r hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    change itoSimpleProcess hBmeas ((G k).val + (∑ i ∈ r, G i).val) t ω = _
    rw [itoSimpleProcess_add, Pi.add_apply, ih]

/-- Uniform pointwise bound on a real-valued simple process `V`. -/
noncomputable def simpleCoeffBound (V : SimpleProcess ℝ ℱ) : ℝ :=
  (V.value.support.card : ℝ) * max 0 V.bounded_value.choose +
    max 0 V.bounded_valueBot.choose

lemma simpleCoeffBound_nonneg (V : SimpleProcess ℝ ℱ) : 0 ≤ simpleCoeffBound V := by
  unfold simpleCoeffBound; positivity

omit [IsProbabilityMeasure μ] in
lemma stepCoeff_abs_le_simpleCoeffBound (V : SimpleProcess ℝ ℱ) {N : ℕ}
    (ts : Fin (N + 1) → ℝ≥0) (t : ℝ≥0) (k : Fin N) (ω : Ω) :
    |stepCoeff V ts t k ω| ≤ simpleCoeffBound V := by
  unfold stepCoeff simpleCoeffBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ V.value.support,
        |if min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t then V.value p ω else 0|
      ≤ ∑ _p ∈ V.value.support, max 0 V.bounded_value.choose := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        by_cases hcond : min p.1 t ≤ ts k.castSucc ∧ ts k.succ ≤ min p.2 t
        · rw [ite_eq_left hcond]
          exact (V.bounded_value.choose_spec p hp ω).trans (le_max_right _ _)
        · rw [ite_eq_right hcond, abs_zero]
          exact le_max_left _ _
    _ = (V.value.support.card : ℝ) * max 0 V.bounded_value.choose := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (V.value.support.card : ℝ) * max 0 V.bounded_value.choose +
          max 0 V.bounded_valueBot.choose := le_add_of_nonneg_right (le_max_left _ _)

omit [IsProbabilityMeasure μ] in
lemma simple_pos_bound (V : SimpleProcess ℝ ℱ) {s : ℝ≥0} (hs : 0 < s) (ω : Ω) :
    |⇑V s ω| ≤ simpleCoeffBound V := by
  have hs_ns : s ∉ ({⊥} : Set ℝ≥0) := by
    simp only [Set.mem_singleton_iff, bot_eq_zero']
    exact hs.ne'
  rw [SimpleProcess.apply_eq, Set.indicator_of_notMem hs_ns, zero_add, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ V.value.support, |(Set.Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) s|
      ≤ ∑ _p ∈ V.value.support, max 0 V.bounded_value.choose := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        by_cases hsp : s ∈ Set.Ioc p.1 p.2
        · rw [Set.indicator_of_mem hsp]
          exact (V.bounded_value.choose_spec p hp ω).trans (le_max_right _ _)
        · rw [Set.indicator_of_notMem hsp, abs_zero]
          exact le_max_left _ _
    _ = (V.value.support.card : ℝ) * max 0 V.bounded_value.choose := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ simpleCoeffBound V := le_add_of_nonneg_right (le_max_left _ _)

omit [IsProbabilityMeasure μ] in
lemma simple_bound (V : SimpleProcess ℝ ℱ) (s : ℝ≥0) (ω : Ω) :
    |⇑V s ω| ≤ simpleCoeffBound V := by
  by_cases hs : 0 < s
  · exact simple_pos_bound V hs ω
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) bot_le
    subst hs0
    rw [SimpleProcess.apply_eq, Set.indicator_of_mem (by simp : (0 : ℝ≥0) ∈ ({⊥} : Set ℝ≥0)),
      Finsupp.sum, Finset.sum_eq_zero (fun _ _ ↦ Set.indicator_of_notMem (by simp) _),
      add_zero]
    exact ((V.bounded_valueBot.choose_spec ω).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_left (by positivity))

private lemma basisVec_norm_le_one (a : Fin d) : ‖basisVec d a‖ ≤ 1 := by
  rw [basisVec, PiLp.norm_single, Real.norm_eq_abs, abs_one]

omit [IsProbabilityMeasure μ] in
lemma fx_basis_abs_le (F : MultiItoSmoothData d) (s : ℝ) (x : MultiState d) (a : Fin d) :
    |F.fx s x (basisVec d a)| ≤ F.bound := by
  calc |F.fx s x (basisVec d a)|
      ≤ ‖F.fx s x‖ * ‖basisVec d a‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (F.fx s x) (basisVec d a)
    _ ≤ F.bound * 1 :=
        mul_le_mul (F.fx_bound _ _) (basisVec_norm_le_one a) (norm_nonneg _) F.bound_nonneg
    _ = F.bound := mul_one _

omit [IsProbabilityMeasure μ] in
lemma fxx_basis_abs_le (F : MultiItoSmoothData d) (s : ℝ) (x : MultiState d)
    (a b : Fin d) : |F.fxx s x (basisVec d a) (basisVec d b)| ≤ F.bound := by
  calc |F.fxx s x (basisVec d a) (basisVec d b)|
      ≤ ‖F.fxx s x (basisVec d a)‖ * ‖basisVec d b‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm (F.fxx s x (basisVec d a)) (basisVec d b)
    _ ≤ (‖F.fxx s x‖ * ‖basisVec d a‖) * ‖basisVec d b‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (F.bound * 1) * 1 :=
        mul_le_mul (mul_le_mul (F.fxx_bound _ _) (basisVec_norm_le_one a) (norm_nonneg _)
          F.bound_nonneg) (basisVec_norm_le_one b) (norm_nonneg _) (mul_nonneg F.bound_nonneg
          zero_le_one)
    _ = F.bound := by ring

private noncomputable def gridNoiseSimple (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (T : ℝ≥0) (F : MultiItoSmoothData d) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (U : Fin d → TBoundedSP T ℱ)
    (V : Fin d → Fin m → TBoundedSP T ℱ) {t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) (j : Fin m)
    (n : ℕ) : TBoundedSP T ℱ :=
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
    (Nat.succ_pos n)
  let K := grid.1
  let u := grid.2.1
  have hu := grid.2.2.2.1
  have hu_t := grid.2.2.2.2.2.1
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  ∑ k : Fin K,
    let c : Ω → ℝ := fun ω ↦
      ∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
        stepCoeff (V a j).val u t k ω
    have hc_m : Measurable[ℱ (u k.castSucc)] c :=
      (Finset.stronglyMeasurable_fun_sum _ fun a _ ↦ by
        have hXa : StronglyMeasurable[ℱ (u k.castSucc)] (X (u k.castSucc)) :=
          stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
            (fun a i ↦ (V a i).val) (u k.castSucc)
        let _ : MeasurableSpace Ω := (ℱ (u k.castSucc) : MeasurableSpace Ω)
        have hpair : StronglyMeasurable[ℱ (u k.castSucc)]
            (fun ω ↦ ((u k.castSucc : ℝ), X (u k.castSucc) ω)) :=
          (stronglyMeasurable_const (b := (u k.castSucc : ℝ))).prodMk hXa
        have hcont : Continuous (fun p : ℝ × MultiState d ↦ F.fx p.1 p.2 (basisVec d a)) :=
          F.continuous_fx.clm_apply continuous_const
        exact (hcont.comp_stronglyMeasurable hpair).mul
          (stepCoeff_stronglyMeasurable (V a j).val u hu t k)).measurable
    have hc_b : ∃ C : ℝ, ∀ ω, |c ω| ≤ C := by
      let CV : ℝ := ∑ a : Fin d, simpleCoeffBound (V a j).val
      have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦ simpleCoeffBound_nonneg (V a j).val
      refine ⟨(d : ℝ) * F.bound * CV, fun ω ↦ ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin d, |F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
            stepCoeff (V a j).val u t k ω|
          ≤ ∑ _a : Fin d, F.bound * CV := Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]
            have hle := (stepCoeff_abs_le_simpleCoeffBound (V a j).val u t k ω).trans
              (Finset.single_le_sum
                (fun b _ ↦ simpleCoeffBound_nonneg (V b j).val) (Finset.mem_univ a))
            exact mul_le_mul (fx_basis_abs_le F _ _ a) hle (abs_nonneg _) F.bound_nonneg
        _ = (d : ℝ) * F.bound * CV := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    singleIocT T ℱ (hu k.castSucc_lt_succ).le
      ((hu_t ▸ hu.monotone (Fin.le_last k.succ)).trans htT) c hc_m hc_b

lemma grid_ito_sum_tendsto (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (F : MultiItoSmoothData d) {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) (j : Fin m) :
    Tendsto (fun n : ℕ ↦
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
      ∫ ω, |∑ k : Fin grid.1,
          (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
            stepCoeff (V a j).val u t k ω) *
            (W j (u k.succ) ω - W j (u k.castSucc) ω) -
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff (μ := μ) T ℱ F
              (stepMultiProcess_isStronglyPredictable hW hX₀ (fun a ↦ (U a).val)
                (fun a i ↦ (V a i).val))
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω| ∂μ)
      atTop (𝓝 0) := by
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  let hX_pred := stepMultiProcess_isStronglyPredictable hW hX₀
    (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  let H := fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)
  let diff := multiItoDiffCoeff (μ := μ) T ℱ F hX_pred H j
  let CV : ℝ := ∑ a : Fin d, simpleCoeffBound (V a j).val
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦ simpleCoeffBound_nonneg (V a j).val
  have hCV_pos : ∀ a {s : ℝ≥0}, 0 < s → ∀ ω, |⇑(V a j).val s ω| ≤ CV := fun a {s} hs ω ↦
    (simple_pos_bound (V a j).val hs ω).trans
      (Finset.single_le_sum (fun b _ ↦ simpleCoeffBound_nonneg (V b j).val) (Finset.mem_univ a))
  let target : ℝ≥0 × Ω → ℝ := fun z ↦
    ∑ a : Fin d, F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * ⇑(V a j).val z.1 z.2
  have hdiff_ae : (⇑diff : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ] target := by
    have h1 := ae_eq_of_ae_eq_trim (multiItoDiffCoeff_ae_eq (μ := μ) T ℱ F hX_pred H j)
    have hV_ae : ∀ a : Fin d,
        (⇑(H a j) : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasureT T).prod μ] Function.uncurry ⇑(V a j).val :=
      fun a ↦ ae_eq_of_ae_eq_trim (coeFn_simpleAssemblyOfMeasure T ℱ _ (V a j))
    filter_upwards [h1, ae_all_iff.mpr hV_ae] with z hz1 hz2
    rw [hz1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hz2 a]; rfl
  let Gn : ℕ → TBoundedSP T ℱ := fun n ↦ gridNoiseSimple hW T F hX₀ U V ht0 htT j n
  have hGn_ito : ∀ n ω, itoSimpleProcess (hW.measurable j) (Gn n).val t ω =
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      ∑ k : Fin grid.1,
        (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
          stepCoeff (V a j).val u t k ω) *
          (W j (u k.succ) ω - W j (u k.castSucc) ω) := by
    intro n ω
    dsimp [Gn, gridNoiseSimple]
    rw [itoSimpleProcess_finsetSum (hW.measurable j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [itoSimpleProcess_singleIocT (hW.measurable j)]
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    have hu_t : grid.2.1 (Fin.last grid.1) = t := grid.2.2.2.2.2.1
    have h1 : min (grid.2.1 k.succ) t = grid.2.1 k.succ :=
      min_eq_left ((grid.2.2.2.1.monotone (Fin.le_last k.succ)).trans_eq hu_t)
    have h0 : min (grid.2.1 k.castSucc) t = grid.2.1 k.castSucc :=
      min_eq_left ((grid.2.2.2.1.monotone (Fin.le_last k.castSucc)).trans_eq hu_t)
    rw [h1, h0]
  have hGn_eval : ∀ (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc (0 : ℝ≥0) t) (ω : Ω),
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      ∃ k₀ : Fin grid.1, s ∈ Set.Ioc (u k₀.castSucc) (u k₀.succ) ∧
        (u k₀.succ : ℝ) - u k₀.castSucc ≤ (t : ℝ) / (n + 1 : ℕ) ∧
        ⇑(Gn n).val s ω =
          ∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) ω) (basisVec d a) *
            ⇑(V a j).val s ω := by
    intro n s hs ω
    dsimp only [Gn, gridNoiseSimple]
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hK := grid.2.2.1
    have hu := grid.2.2.2.1
    have hu0 := grid.2.2.2.2.1
    have hut := grid.2.2.2.2.2.1
    have hmesh := grid.2.2.2.2.2.2.1
    have hV := grid.2.2.2.2.2.2.2.2
    obtain ⟨k₀, hk₀, hk₀_uniq⟩ := existsUnique_grid_Ioc_mem hK hu hu0 hut hs
    refine ⟨k₀, hk₀, hmesh k₀, ?_⟩
    rw [coe_finsetSum_tBoundedSP]
    simp_rw [coeFn_singleIocT]
    rw [Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hk₀]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [simple_eq_stepCoeff_on_Ioc (V a j).val hu hut (hV a j) k₀ hk₀ ω]
    · intro k _ hkk
      have hnot : s ∉ Set.Ioc (u k.castSucc) (u k.succ) := fun hk ↦ hkk (hk₀_uniq k hk)
      exact Set.indicator_of_notMem hnot _
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  let sqErr : ℕ → ℝ := fun n ↦
    ∫ z, (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)).indicator
      (fun z ↦ (⇑(Gn n).val z.1 z.2 - target z) ^ 2) z ∂((timeMeasureT T).prod μ)
  have h_le_sqrt : ∀ n : ℕ,
      (let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      ∫ ω, |∑ k : Fin grid.1,
          (∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
            stepCoeff (V a j).val u t k ω) *
            (W j (u k.succ) ω - W j (u k.castSucc) ω) -
          itoContinuousMod T (hW.measurable j) diff t ω| ∂μ) ≤
        Real.sqrt (sqErr n) := by
    intro n
    dsimp only [sqErr]
    let clm := itoProcessCLM (hW.brownian j) T t (hW.measurable j)
    have hae_diff : (fun ω ↦ itoSimpleProcess (hW.measurable j) (Gn n).val t ω -
        itoContinuousMod T (hW.measurable j) diff t ω) =ᵐ[μ]
        (clm (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) : Ω → ℝ) := by
      have h_s : (clm (simpleAssemblyT (μ := μ) T ℱ (Gn n)) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ itoSimpleProcess (hW.measurable j) (Gn n).val t ω := by
        change (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ (Gn n)) : Ω → ℝ) =ᵐ[μ] _
        rw [itoProcessCLM_simpleAssemblyT (hW.brownian j) T t (hW.measurable j) (Gn n)]
        exact (memLp_itoSimpleProcess (hW.brownian j) (hW.measurable j) (Gn n).val t).coeFn_toLp
      have h_d := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) diff htT
      have h_lin := Lp.coeFn_sub (clm (simpleAssemblyT (μ := μ) T ℱ (Gn n))) (clm diff)
      rw [← map_sub clm] at h_lin
      filter_upwards [h_s, h_d, h_lin] with ω hs hd hl
      rw [← hs, hd, hl]; rfl
    have hmem : MemLp (fun ω ↦ itoSimpleProcess (hW.measurable j) (Gn n).val t ω -
        itoContinuousMod T (hW.measurable j) diff t ω) 2 μ :=
      (Lp.memLp (clm (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff))).ae_eq hae_diff.symm
    have hint_eq : ∫ ω, (itoSimpleProcess (hW.measurable j) (Gn n).val t ω -
        itoContinuousMod T (hW.measurable j) diff t ω) ^ 2 ∂μ =
        ‖clm (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff)‖ ^ 2 := by
      have h_in : ‖clm (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff)‖ ^ 2 =
          ∫ ω, ((clm (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) : Ω → ℝ) ω) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
      rw [h_in]
      exact integral_congr_ae (hae_diff.mono fun ω hω ↦ by simp [hω])
    have h_isom := itoProcessCLM_norm_sq (hW.brownian j) htT (hW.measurable j)
      (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff)
    have h_ae_trim : (⇑(simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) : ℝ≥0 × Ω → ℝ)
        =ᵐ[(timeMeasureT T).prod μ] fun z ↦ ⇑(Gn n).val z.1 z.2 - target z := by
      have hG_ae : (⇑(simpleAssemblyT (μ := μ) T ℱ (Gn n)) : ℝ≥0 × Ω → ℝ)
          =ᵐ[(timeMeasureT T).prod μ] Function.uncurry ⇑(Gn n).val :=
        ae_eq_of_ae_eq_trim (coeFn_simpleAssemblyOfMeasure T ℱ _ (Gn n))
      have hsub := ae_eq_of_ae_eq_trim (Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ (Gn n)) diff)
      filter_upwards [hsub, hG_ae, hdiff_ae] with z hs hG hd
      rw [hs, Pi.sub_apply, hG, hd]; rfl
    have h_trim_eq : ∫ z in Set.Ioc 0 t ×ˢ (Set.univ : Set Ω),
          ((simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
        ∫ z, (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)).indicator
          (fun z ↦ (⇑(Gn n).val z.1 z.2 - target z) ^ 2) z ∂((timeMeasureT T).prod μ) := by
      have hband : @MeasurableSet (ℝ≥0 × Ω) ℱ.predictable (Set.Ioc 0 t ×ˢ Set.univ) :=
        measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ
      have hsm_lp : StronglyMeasurable[ℱ.predictable]
          (fun z ↦ ((simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) z) ^ 2) :=
        (Lp.stronglyMeasurable _).pow 2
      have h_itrim := (integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
        (hsm_lp.indicator hband)).symm
      rw [← integral_indicator hband]
      change ∫ x, (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)).indicator
          (fun z ↦ ((simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) z) ^ 2) x
          ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod) = _
      rw [h_itrim]
      refine integral_congr_ae (h_ae_trim.mono fun z hz ↦ ?_)
      by_cases hzS : z ∈ Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)
      · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, hz]
      · rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzS]
    simp_rw [← hGn_ito n]
    refine (abs_integral_le_sqrt_integral_sq hmem).trans ?_
    rw [hint_eq]
    change Real.sqrt (‖clm (simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff)‖ ^ 2) ≤ _
    rw [h_isom, h_trim_eq]
  have hsq_tendsto : Tendsto sqErr atTop (𝓝 0) := by
    let B : ℝ := (2 * (d : ℝ) * F.bound * CV) ^ 2
    have hB0 : 0 ≤ B := sq_nonneg _
    have hint_B : Integrable (fun _ : ℝ≥0 × Ω ↦ B) ((timeMeasureT T).prod μ) :=
      integrable_const _
    dsimp only [sqErr]
    have h0_int : (∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasureT T).prod μ)) = 0 := by simp
    rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ ?_) hint_B (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · have h_ae_trim : (⇑(simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) : ℝ≥0 × Ω → ℝ)
          =ᵐ[(timeMeasureT T).prod μ] fun z ↦ ⇑(Gn n).val z.1 z.2 - target z := by
        have hG_ae : (⇑(simpleAssemblyT (μ := μ) T ℱ (Gn n)) : ℝ≥0 × Ω → ℝ)
            =ᵐ[(timeMeasureT T).prod μ] Function.uncurry ⇑(Gn n).val :=
          ae_eq_of_ae_eq_trim (coeFn_simpleAssemblyOfMeasure T ℱ _ (Gn n))
        have hsub := ae_eq_of_ae_eq_trim (Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ (Gn n)) diff)
        filter_upwards [hsub, hG_ae, hdiff_ae] with z hs hG hd
        rw [hs, Pi.sub_apply, hG, hd]; rfl
      have hlp_sm : StronglyMeasurable
          (fun z : ℝ≥0 × Ω ↦ ((simpleAssemblyT (μ := μ) T ℱ (Gn n) - diff) z) ^ 2) :=
        ((Lp.stronglyMeasurable _).mono ℱ.predictable_le_prod).pow 2
      have h_asm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (⇑(Gn n).val z.1 z.2 - target z) ^ 2)
          ((timeMeasureT T).prod μ) :=
        hlp_sm.aestronglyMeasurable.congr (h_ae_trim.mono fun z hz ↦ by dsimp only; rw [hz])
      exact h_asm.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    · by_cases hz : z ∈ Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hs : z.1 ∈ Set.Ioc (0 : ℝ≥0) t := hz.1
        obtain ⟨k₀, _hk₀, _hmesh, hev⟩ := hGn_eval n hs z.2
        rw [hev]
        let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
          (Nat.succ_pos n)
        let u := grid.2.1
        have h1 : |∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
            (basisVec d a) * ⇑(V a j).val z.1 z.2| ≤ (d : ℝ) * F.bound * CV := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ a : Fin d, |F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2) (basisVec d a) *
                ⇑(V a j).val z.1 z.2|
              ≤ ∑ _a : Fin d, F.bound * CV := Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCV_pos a hs.1 z.2) (abs_nonneg _)
                  F.bound_nonneg
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have h2 : |target z| ≤ (d : ℝ) * F.bound * CV := by
          dsimp [target]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ a : Fin d, |F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) * ⇑(V a j).val z.1 z.2|
              ≤ ∑ _a : Fin d, F.bound * CV := Finset.sum_le_sum fun a _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCV_pos a hs.1 z.2) (abs_nonneg _)
                  F.bound_nonneg
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have h_diff_le : |∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
            (basisVec d a) * ⇑(V a j).val z.1 z.2 - target z| ≤ 2 * (d : ℝ) * F.bound * CV :=
          (abs_sub _ _).trans (by linarith)
        calc (∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
              (basisVec d a) * ⇑(V a j).val z.1 z.2 - target z) ^ 2
            ≤ (2 * (d : ℝ) * F.bound * CV) ^ 2 :=
              sq_le_sq.mpr (by
                simpa [abs_of_nonneg (by have := F.bound_nonneg; positivity :
                  0 ≤ 2 * (d : ℝ) * F.bound * CV)] using h_diff_le)
          _ = B := rfl
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact hB0
    · by_cases hz : z ∈ Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)
      · have hs : z.1 ∈ Set.Ioc (0 : ℝ≥0) t := hz.1
        by_cases hd0 : d = 0
        · subst hd0
          have h0_fn : ∀ n, (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω)).indicator
              (fun z ↦ (⇑(Gn n).val z.1 z.2 - target z) ^ 2) z = 0 := fun n ↦ by
            obtain ⟨_k₀, _hk₀, _hmesh, hev⟩ := hGn_eval n hs z.2
            rw [Set.indicator_of_mem hz, hev]
            simp [target]
          simp_rw [h0_fn]
          exact tendsto_const_nhds
        · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
          have hne_d : Nonempty (Fin d) := ⟨⟨0, hdpos⟩⟩
          rw [Metric.tendsto_atTop]
          intro ε hε
          let δ₁ : ℝ := Real.sqrt ε / ((d : ℝ) * (CV + 1) + 1)
          have hδ₁ : 0 < δ₁ := by positivity
          have hcont_fx : ∀ a : Fin d,
              ContinuousAt (fun r : ℝ≥0 ↦ F.fx (r : ℝ) (X r z.2) (basisVec d a)) z.1 := by
            intro a
            have h1 : Continuous (fun r : ℝ≥0 ↦ ((r : ℝ), X r z.2)) :=
              NNReal.continuous_coe.prodMk (stepMultiProcess_continuous hW X₀ _ _ z.2)
            exact ((F.continuous_fx.clm_apply continuous_const).comp h1).continuousAt
          have h_delta : ∀ a : Fin d, ∃ δ : ℝ, 0 < δ ∧
              ∀ r : ℝ≥0, dist r z.1 < δ →
                |F.fx (r : ℝ) (X r z.2) (basisVec d a) -
                  F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)| < δ₁ := by
            intro a
            obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hcont_fx a) δ₁ hδ₁
            exact ⟨δ, hδ0, fun r hr ↦ by simpa [Real.dist_eq] using hδ hr⟩
          choose δ_fn hδ_pos hδ_spec using h_delta
          let δ := Finset.univ.inf' (@Finset.univ_nonempty (Fin d) _ hne_d) δ_fn
          have hδ0 : 0 < δ :=
            (Finset.lt_inf'_iff (@Finset.univ_nonempty (Fin d) _ hne_d)).mpr
              fun a _ ↦ hδ_pos a
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / (t : ℝ) by
            have : (0 : ℝ) < t := ht0; positivity)
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, Set.indicator_of_mem hz, abs_of_nonneg (sq_nonneg _)]
          obtain ⟨k₀, hk₀, hmesh_k₀, hev⟩ := hGn_eval n hs z.2
          rw [hev]
          let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
            (Nat.succ_pos n)
          let u := grid.2.1
          have hdist_le : dist (u k₀.castSucc) z.1 < δ := by
            have h1 : (u k₀.castSucc : ℝ) ≤ z.1 := by exact_mod_cast hk₀.1.le
            have h2 : (z.1 : ℝ) ≤ u k₀.succ := by exact_mod_cast hk₀.2
            have hlt_n : (t : ℝ) / (n + 1 : ℕ) < δ := by
              have h1' : (1 : ℝ) / (n + 1 : ℕ) ≤ 1 / (N + 1 : ℕ) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
              have h2' := lt_of_le_of_lt h1' (by simpa using hN)
              have htpos : (0 : ℝ) < t := ht0
              calc (t : ℝ) / (n + 1 : ℕ) = (t : ℝ) * (1 / (n + 1 : ℕ)) := by ring
                _ < (t : ℝ) * (δ / (t : ℝ)) := mul_lt_mul_of_pos_left h2' htpos
                _ = δ := by field_simp
            calc dist (u k₀.castSucc) z.1 = |(u k₀.castSucc : ℝ) - z.1| := rfl
              _ = (z.1 : ℝ) - u k₀.castSucc := (abs_of_nonpos (sub_nonpos.mpr h1)).trans (by ring)
              _ ≤ (u k₀.succ : ℝ) - u k₀.castSucc := sub_le_sub_right h2 _
              _ ≤ (t : ℝ) / (n + 1 : ℕ) := hmesh_k₀
              _ < δ := hlt_n
          have h_abs_sum : |∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
                (basisVec d a) * ⇑(V a j).val z.1 z.2 - target z| < Real.sqrt ε := by
            dsimp [target]
            rw [← Finset.sum_sub_distrib]
            have h_each : ∀ a : Fin d,
                |(F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2) (basisVec d a) -
                  F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) * ⇑(V a j).val z.1 z.2| <
                  Real.sqrt ε / d := by
              intro a
              have hda : δ ≤ δ_fn a := Finset.inf'_le _ (Finset.mem_univ a)
              have hfx_lt := hδ_spec a (u k₀.castSucc) (hdist_le.trans_le hda)
              rw [abs_mul]
              calc |F.fx _ _ _ - F.fx _ _ _| * |⇑(V a j).val z.1 z.2|
                  ≤ δ₁ * CV := mul_le_mul hfx_lt.le (hCV_pos a hs.1 z.2) (abs_nonneg _)
                    hδ₁.le
                _ < δ₁ * (CV + 1) := mul_lt_mul_of_pos_left (lt_add_one CV) hδ₁
                _ ≤ Real.sqrt ε / d := by
                    dsimp [δ₁]
                    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
                    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hd_pos]
                    nlinarith [Real.sqrt_nonneg ε]
            have h_fin_lt : ∑ a : Fin d, |(F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
                  (basisVec d a) - F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) *
                  ⇑(V a j).val z.1 z.2| < ∑ _a : Fin d, Real.sqrt ε / d :=
              Finset.sum_lt_sum_of_nonempty (@Finset.univ_nonempty (Fin d) _ hne_d)
                fun a _ ↦ h_each a
            have hsum_lt : ∑ a : Fin d, |(F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
                  (basisVec d a) - F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)) *
                  ⇑(V a j).val z.1 z.2| < Real.sqrt ε := by
              refine h_fin_lt.trans_eq ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
              field_simp
            calc |∑ a : Fin d, (F.fx _ _ _ * _ - F.fx _ _ _ * _)|
                = |∑ a : Fin d, (F.fx _ _ _ - F.fx _ _ _) * ⇑(V a j).val z.1 z.2| := by
                    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
              _ ≤ ∑ a : Fin d, |(F.fx _ _ _ - F.fx _ _ _) * ⇑(V a j).val z.1 z.2| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ < Real.sqrt ε := hsum_lt
          calc (∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
                (basisVec d a) * ⇑(V a j).val z.1 z.2 - target z) ^ 2
              = |∑ a : Fin d, F.fx (u k₀.castSucc : ℝ) (X (u k₀.castSucc) z.2)
                  (basisVec d a) * ⇑(V a j).val z.1 z.2 - target z| ^ 2 := (sq_abs _).symm
            _ < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ h_abs_sum (abs_nonneg _) (by norm_num)
            _ = ε := Real.sq_sqrt hε.le
      · simp [Set.indicator_of_notMem hz]
  have h_zero : Tendsto (fun n ↦ Real.sqrt (sqErr n)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le_sqrt h_zero

lemma stepMultiProcess_dx_integrable (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (T : ℝ≥0) (F : MultiItoSmoothData d) {X₀ : Ω → MultiState d}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) (n : ℕ) (k : Fin (refinedGrid (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) ht0 (n + 1) (Nat.succ_pos n)).1) :
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    Integrable (fun ω ↦
      ∫ θ in (0 : ℝ)..1, (1 - θ) *
        ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
          θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
          (X (u k.succ) ω - X (u k.castSucc) ω))
          (X (u k.succ) ω - X (u k.castSucc) ω)) μ := by
  intro grid u X
  let CU := ∑ a, simpleCoeffBound (U a).val
  let CV := ∑ a, ∑ i, simpleCoeffBound (V a i).val
  have hCU0 : 0 ≤ CU := Finset.sum_nonneg fun a _ ↦ simpleCoeffBound_nonneg _
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg _
  have hCU : ∀ a {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (U a).val ts t' k' ω| ≤ CU := fun a _ ts t' k' ω ↦
    (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans
      (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a))
  have hCV : ∀ a i {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (V a i).val ts t' k' ω| ≤ CV := fun a i _ ts t' k' ω ↦
    (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans <|
      (Finset.single_le_sum (fun j _ ↦ simpleCoeffBound_nonneg (V a j).val)
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun x _ ↦
          Finset.sum_nonneg fun j _ ↦ simpleCoeffBound_nonneg (V x j).val) (Finset.mem_univ a))
  have hmem := (stepMultiProcess_dx_fourth_moment hW hX₀
    (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) hCU0 hCV0 hCU hCV
    grid.2.2.2.1 grid.2.2.2.2.2.1 grid.2.2.2.2.2.2.2.1 grid.2.2.2.2.2.2.2.2 k).1
  have hX_meas : ∀ s, StronglyMeasurable (X s) := fun s ↦
    (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) s).mono (ℱ.le s)
  have h_ae : AEStronglyMeasurable (fun ω ↦
      ∫ θ in (0 : ℝ)..1, (1 - θ) *
        ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
          θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
          (X (u k.succ) ω - X (u k.castSucc) ω))
          (X (u k.succ) ω - X (u k.castSucc) ω)) μ := by
    have hcont : Continuous (fun (p : (MultiState d × MultiState d) × ℝ) ↦
        (1 - p.2) *
          ((F.fxx (u k.castSucc : ℝ) (p.1.1 + p.2 • (p.1.2 - p.1.1)) -
            F.fxx (u k.castSucc : ℝ) p.1.1) (p.1.2 - p.1.1)) (p.1.2 - p.1.1)) := by
      have hsub : Continuous (fun (p : (MultiState d × MultiState d) × ℝ) ↦ p.1.2 - p.1.1) :=
        continuous_fst.snd.sub continuous_fst.fst
      have hpt : Continuous (fun (p : (MultiState d × MultiState d) × ℝ) ↦
          p.1.1 + p.2 • (p.1.2 - p.1.1)) :=
        continuous_fst.fst.add (continuous_snd.smul hsub)
      have hf1 : Continuous (fun (p : (MultiState d × MultiState d) × ℝ) ↦
          F.fxx (u k.castSucc : ℝ) (p.1.1 + p.2 • (p.1.2 - p.1.1))) :=
        F.continuous_fxx.comp (continuous_const.prodMk hpt)
      have hf2 : Continuous (fun (p : (MultiState d × MultiState d) × ℝ) ↦
          F.fxx (u k.castSucc : ℝ) p.1.1) :=
        F.continuous_fxx.comp (continuous_const.prodMk continuous_fst.fst)
      exact (continuous_const.sub continuous_snd).mul
        ((((hf1.sub hf2).clm_apply hsub).clm_apply hsub))
    have h_int_cont : Continuous (fun p : MultiState d × MultiState d ↦
        ∫ θ in (0 : ℝ)..1, (1 - θ) *
          ((F.fxx (u k.castSucc : ℝ) (p.1 + θ • (p.2 - p.1)) -
            F.fxx (u k.castSucc : ℝ) p.1) (p.2 - p.1)) (p.2 - p.1)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1
    exact (h_int_cont.comp_stronglyMeasurable
      ((hX_meas (u k.castSucc)).prodMk (hX_meas (u k.succ)))).aestronglyMeasurable
  refine ((hmem.integrable one_le_two).const_mul (2 * F.bound)).mono' h_ae ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  calc |∫ θ in (0 : ℝ)..1, _|
      ≤ ∫ θ in (0 : ℝ)..1, |(1 - θ) * _| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ θ in (0 : ℝ)..1, (2 * F.bound) * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ hθ ↦ ?_
        · exact ((Continuous.abs (by
            have h1 : Continuous (fun θ : ℝ ↦
                F.fxx (u k.castSucc : ℝ)
                  (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω))) :=
              F.continuous_fxx.comp (continuous_const.prodMk
                (continuous_const.add (continuous_id.smul continuous_const)))
            exact (continuous_const.sub continuous_id).mul
              (((h1.sub continuous_const).clm_apply continuous_const).clm_apply
                continuous_const))).intervalIntegrable 0 1)
        · have h1θ : |1 - θ| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
          have hf_le : ‖F.fxx (u k.castSucc : ℝ)
                (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
              F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)‖ ≤ 2 * F.bound := by
            refine (norm_sub_le _ _).trans ?_
            linarith [F.fxx_bound (u k.castSucc : ℝ)
              (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)),
              F.fxx_bound (u k.castSucc : ℝ) (X (u k.castSucc) ω)]
          calc |(1 - θ) * _|
              = |1 - θ| * |((F.fxx _ _ - F.fxx _ _) _) _| := abs_mul _ _
            _ ≤ 1 * (2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) := by
                refine mul_le_mul h1θ ?_ (abs_nonneg _) zero_le_one
                have hn1 := ContinuousLinearMap.le_opNorm
                  ((F.fxx (u k.castSucc : ℝ)
                    (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                    F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                    (X (u k.succ) ω - X (u k.castSucc) ω))
                  (X (u k.succ) ω - X (u k.castSucc) ω)
                have hn2 := ContinuousLinearMap.le_opNorm
                  (F.fxx (u k.castSucc : ℝ)
                    (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                    F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                  (X (u k.succ) ω - X (u k.castSucc) ω)
                rw [Real.norm_eq_abs] at hn1
                calc |((F.fxx _ _ - F.fxx _ _) _) _| ≤ _ := hn1
                  _ ≤ (2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖) *
                        ‖X (u k.succ) ω - X (u k.castSucc) ω‖ :=
                      mul_le_mul_of_nonneg_right
                        (hn2.trans (mul_le_mul_of_nonneg_right hf_le (norm_nonneg _)))
                        (norm_nonneg _)
                  _ = _ := by ring
            _ = _ := one_mul _
    _ = (2 * F.bound) * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
        simp [intervalIntegral.integral_const]

omit [IsProbabilityMeasure μ] in
lemma sum_grid_diff_eq {K : ℕ} {t : ℝ≥0} (u : Fin (K + 1) → ℝ≥0)
    (hu0 : u 0 = 0) (hut : u (Fin.last K) = t) :
    ∑ k : Fin K, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) = (t : ℝ) := by
  have htel : ∑ k : Fin K, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) =
      (u (Fin.last K) : ℝ) - (u 0 : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin K, (u k.succ : ℝ) =
        (∑ i : Fin (K + 1), (u i : ℝ)) - (u 0 : ℝ) := by
      rw [Fin.sum_univ_succ]; ring
    have h2 : ∑ k : Fin K, (u k.castSucc : ℝ) =
        (∑ i : Fin (K + 1), (u i : ℝ)) - (u (Fin.last K) : ℝ) := by
      rw [Fin.sum_univ_castSucc]; ring
    rw [h1, h2]; ring
  rw [htel, hu0, hut, NNReal.coe_zero, sub_zero]

lemma stepMultiProcess_sub_zero_sq_integrable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    (s : ℝ≥0) :
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    Integrable (fun ω ↦ ‖X s ω - X₀ ω‖ ^ 2) μ := by
  intro X
  by_cases hs0 : s = 0
  · subst hs0
    have h0 : (fun ω ↦ ‖X 0 ω - X₀ ω‖ ^ 2) = fun _ ↦ 0 := funext fun ω ↦ by
      dsimp only [X]
      rw [stepMultiProcess_zero, sub_self, norm_zero, sq, mul_zero]
    rw [h0]; exact integrable_zero _ _ _
  · have hs : 0 < s := pos_iff_ne_zero.mpr hs0
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) hs 1 (Nat.succ_pos 0)
    let u := grid.2.1
    have hu0 : u 0 = 0 := grid.2.2.2.2.1
    have hus : u (Fin.last grid.1) = s := grid.2.2.2.2.2.1
    have hu_mono : StrictMono u := grid.2.2.2.1
    have hU_grid := grid.2.2.2.2.2.2.2.1
    have hV_grid := grid.2.2.2.2.2.2.2.2
    let CU := ∑ a, simpleCoeffBound (U a).val
    let CV := ∑ a, ∑ i, simpleCoeffBound (V a i).val
    have hCU0 : 0 ≤ CU := Finset.sum_nonneg fun a _ ↦ simpleCoeffBound_nonneg _
    have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
      Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg _
    have hCU : ∀ a {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
        |stepCoeff (U a).val ts t' k' ω| ≤ CU := fun a _ ts t' k' ω ↦
      (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans
        (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a))
    have hCV : ∀ a i {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
        |stepCoeff (V a i).val ts t' k' ω| ≤ CV := fun a i _ ts t' k' ω ↦
      (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans <|
        (Finset.single_le_sum (fun j _ ↦ simpleCoeffBound_nonneg (V a j).val)
          (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun x _ ↦
            Finset.sum_nonneg fun j _ ↦ simpleCoeffBound_nonneg (V x j).val) (Finset.mem_univ a))
    have h_tel : ∀ ω, X s ω - X₀ ω =
        ∑ k : Fin grid.1, (X (u k.succ) ω - X (u k.castSucc) ω) := by
      intro ω
      have h0 : X 0 ω = X₀ ω := stepMultiProcess_zero hW X₀ _ _ ω
      have hXu0 : X (u 0) ω = X 0 ω := by rw [hu0]
      have hXus : X (u (Fin.last grid.1)) ω = X s ω := by rw [hus]
      rw [← h0, ← hXu0, ← hXus, Finset.sum_sub_distrib]
      have h1 : ∑ k : Fin grid.1, X (u k.succ) ω =
          (∑ i : Fin (grid.1 + 1), X (u i) ω) - X (u 0) ω := by
        rw [Fin.sum_univ_succ]; abel
      have h2 : ∑ k : Fin grid.1, X (u k.castSucc) ω =
          (∑ i : Fin (grid.1 + 1), X (u i) ω) - X (u (Fin.last grid.1)) ω := by
        rw [Fin.sum_univ_castSucc]; abel
      rw [h1, h2]; abel
    have h_pw_le : ∀ ω, ‖X s ω - X₀ ω‖ ^ 2 ≤
        (grid.1 : ℝ) * ∑ k : Fin grid.1, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
      intro ω
      have hnorm : ‖X s ω - X₀ ω‖ ≤
          ∑ k : Fin grid.1, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ := by
        rw [h_tel ω]; exact norm_sum_le _ _
      have hnorm2 : (∑ k : Fin grid.1, ‖X (u k.succ) ω - X (u k.castSucc) ω‖) ^ 2 ≤
          (grid.1 : ℝ) * ∑ k : Fin grid.1, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
        simpa using sq_sum_fin_le (Finset.univ : Finset (Fin grid.1))
          (fun k ↦ ‖X (u k.succ) ω - X (u k.castSucc) ω‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hnorm2
    have hX_meas : ∀ u', StronglyMeasurable (X u') := fun u' ↦
      (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
        (fun a i ↦ (V a i).val) u').mono (ℱ.le u')
    refine ((integrable_finsetSum Finset.univ fun i _ ↦
      (stepMultiProcess_dx_fourth_moment hW hX₀ (fun a ↦ (U a).val)
        (fun a i ↦ (V a i).val) hCU0 hCV0 hCU hCV hu_mono hus hU_grid hV_grid
        i).1.integrable one_le_two).const_mul (grid.1 : ℝ)).mono' ?_ ?_
    · exact ((hX_meas s).sub (hX₀.mono (ℱ.le 0))).norm.pow 2 |>.aestronglyMeasurable
    · exact ae_of_all _ fun ω ↦ by
        have hpw := h_pw_le ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpw

private lemma space_taylor_rem_k_bound
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T)
    {CU CV C4 M4 C_L2 : ℝ} (hCU0 : 0 ≤ CU) (hCV0 : 0 ≤ CV) (hC4_nonneg : 0 ≤ C4)
    (hM4_nonneg : 0 ≤ M4)
    (hCU : ∀ a {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (U a).val ts t' k' ω| ≤ CU)
    (hCV : ∀ a i {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (V a i).val ts t' k' ω| ≤ CV)
    (hCU_pt : ∀ a s (ω : Ω), |⇑(U a).val s ω| ≤ CU)
    (hC4_def : C4 = 8 * (d : ℝ) ^ 2 * (CU ^ 4 * (t : ℝ) ^ 2 + 3 * (m : ℝ) ^ 4 * CV ^ 4))
    (hM4_def : M4 = Real.sqrt C4)
    (hCL2_def : C_L2 = 2 * (d : ℝ) * ((t : ℝ) * CU) ^ 2 +
      2 * (m : ℝ) * ∑ a, ∑ j, ‖simpleAssemblyT (μ := μ) T ℱ (V a j)‖ ^ 2)
    (r : ℕ) {R η δ δ₀ : ℝ} (hR_def : R = (r : ℝ) + ((r : ℝ) + 1))
    (hη_pos : 0 < η) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hδ_lt_δ₀ : δ < δ₀)
    (hδ₀ : ∀ p ∈ (Set.Icc (0 : ℝ) (t : ℝ) ×ˢ
        Metric.closedBall (0 : MultiState d) (R + 1)),
      ∀ q ∈ (Set.Icc (0 : ℝ) (t : ℝ) ×ˢ
        Metric.closedBall (0 : MultiState d) (R + 1)),
      dist p q < δ₀ → dist (Function.uncurry F.fxx p) (Function.uncurry F.fxx q) < η)
    (n : ℕ) (k : Fin (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)).1) :
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    ∫ ω, |∫ θ in (0 : ℝ)..1, (1 - θ) *
      ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
        θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
        (X (u k.succ) ω - X (u k.castSucc) ω))
        (X (u k.succ) ω - X (u k.castSucc) ω)| ∂μ ≤
      ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (η * M4 + 2 * F.bound * M4 *
        (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
         Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
         Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4))) := by
  intro grid u X
  have hX_meas : ∀ s, StronglyMeasurable (X s) := fun s ↦
    (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) s).mono (ℱ.le s)
  have hu0 : u 0 = 0 := grid.2.2.2.2.1
  have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
  have hu_mono : StrictMono u := grid.2.2.2.1
  have hu_mesh : ∀ k' : Fin grid.1,
      (u k'.succ : ℝ) - (u k'.castSucc : ℝ) ≤ (t : ℝ) / ((n : ℝ) + 1) := by
    intro k'; simpa [Nat.cast_add, Nat.cast_one] using grid.2.2.2.2.2.2.1 k'
  have hU_grid := grid.2.2.2.2.2.2.2.1
  have hV_grid := grid.2.2.2.2.2.2.2.2
  let Kcomp : Set (ℝ × MultiState d) :=
    Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Metric.closedBall (0 : MultiState d) (R + 1)
  let rem : Ω → ℝ := fun ω ↦
    ∫ θ in (0 : ℝ)..1, (1 - θ) *
      ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
        θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
        (X (u k.succ) ω - X (u k.castSucc) ω))
        (X (u k.succ) ω - X (u k.castSucc) ω)
  have hrem_int : Integrable rem μ := stepMultiProcess_dx_integrable hW T F hX₀ U V ht0 n k
  let Δu : ℝ := (u k.succ : ℝ) - (u k.castSucc : ℝ)
  have hΔu_nonneg : 0 ≤ Δu :=
    sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le)
  let E : Set Ω := {ω | R < ‖X (u k.castSucc) ω‖} ∪
    {ω | δ < ‖X (u k.succ) ω - X (u k.castSucc) ω‖}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const (hX_meas (u k.castSucc)).norm.measurable).union
      (measurableSet_lt measurable_const
        ((hX_meas (u k.succ)).sub (hX_meas (u k.castSucc))).norm.measurable)
  have hdx_mem := stepMultiProcess_dx_fourth_moment hW hX₀
    (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) hCU0 hCV0 hCU hCV
    hu_mono hut hU_grid hV_grid k
  have hdx_4 : ∫ ω, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4 ∂μ ≤ C4 * Δu ^ 2 :=
    hC4_def ▸ hdx_mem.2
  have hdx_sq_l2 : Real.sqrt (∫ ω, (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2 ∂μ) ≤
      M4 * Δu := by
    have hpow : ∀ ω, (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2 =
        ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4 := fun _ ↦ by ring
    simp_rw [hpow]
    calc Real.sqrt (∫ ω, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4 ∂μ)
        ≤ Real.sqrt (C4 * Δu ^ 2) := Real.sqrt_le_sqrt hdx_4
      _ = Real.sqrt C4 * Real.sqrt (Δu ^ 2) := Real.sqrt_mul hC4_nonneg _
      _ = M4 * Δu := by rw [← hM4_def, Real.sqrt_sq hΔu_nonneg]
  have h_split : ∫ ω, |rem ω| ∂μ =
      (∫ ω in Eᶜ, |rem ω| ∂μ) + (∫ ω in E, |rem ω| ∂μ) := by
    rw [add_comm]
    exact (integral_add_compl hE_meas hrem_int.abs).symm
  have h_good : ∫ ω in Eᶜ, |rem ω| ∂μ ≤ η * M4 * Δu := by
    have h_pw : ∀ ω ∈ Eᶜ, |rem ω| ≤ η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω
      have huk_t : (u k.castSucc : ℝ) ≤ (t : ℝ) :=
        NNReal.coe_le_coe.mpr ((hu_mono.monotone (Fin.le_last _)).trans_eq hut)
      have h_in_K : ((u k.castSucc : ℝ), X (u k.castSucc) ω) ∈ Kcomp := by
        refine ⟨⟨NNReal.coe_nonneg _, huk_t⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hω.1]
      calc |rem ω|
          ≤ ∫ θ in (0 : ℝ)..1, |(1 - θ) *
              ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
                θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                (X (u k.succ) ω - X (u k.castSucc) ω))
                (X (u k.succ) ω - X (u k.castSucc) ω)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ θ in (0 : ℝ)..1, η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ hθ ↦ ?_
            · exact ((Continuous.abs (by
                have h1 : Continuous (fun θ : ℝ ↦
                    F.fxx (u k.castSucc : ℝ)
                      (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω))) :=
                  F.continuous_fxx.comp (continuous_const.prodMk
                    (continuous_const.add (continuous_id.smul continuous_const)))
                exact (continuous_const.sub continuous_id).mul
                  (((h1.sub continuous_const).clm_apply continuous_const).clm_apply
                    continuous_const))).intervalIntegrable 0 1)
            · have hθ_abs : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
              have h1θ : |1 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
              have h_pt_K : ((u k.castSucc : ℝ),
                  X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) ∈ Kcomp := by
                refine ⟨⟨NNReal.coe_nonneg _, huk_t⟩, ?_⟩
                rw [Metric.mem_closedBall, dist_zero_right]
                calc ‖X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)‖
                    ≤ ‖X (u k.castSucc) ω‖ + ‖θ • (X (u k.succ) ω - X (u k.castSucc) ω)‖ :=
                      norm_add_le _ _
                  _ = ‖X (u k.castSucc) ω‖ + |θ| * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ := by
                      rw [norm_smul, Real.norm_eq_abs]
                  _ ≤ R + 1 * δ := add_le_add hω.1
                      (mul_le_mul hθ_abs hω.2 (norm_nonneg _) zero_le_one)
                  _ ≤ R + 1 := by linarith [hδ_le1]
              have h_dist : dist ((u k.castSucc : ℝ),
                  X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω))
                  ((u k.castSucc : ℝ), X (u k.castSucc) ω) < δ₀ := by
                rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
                calc |θ| * ‖X (u k.succ) ω - X (u k.castSucc) ω‖
                    ≤ 1 * δ := mul_le_mul hθ_abs hω.2 (norm_nonneg _) zero_le_one
                  _ < δ₀ := by linarith [hδ_lt_δ₀]
              have hf_small : ‖F.fxx (u k.castSucc : ℝ)
                    (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                  F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)‖ ≤ η := by
                simpa [dist_eq_norm] using (hδ₀ _ h_pt_K _ h_in_K h_dist).le
              calc |(1 - θ) * _|
                  = |1 - θ| * |((F.fxx _ _ - F.fxx _ _) _) _| := abs_mul _ _
                _ ≤ 1 * (η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) := by
                    refine mul_le_mul h1θ ?_ (abs_nonneg _) zero_le_one
                    have hn1 := ContinuousLinearMap.le_opNorm
                      ((F.fxx (u k.castSucc : ℝ)
                        (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                        (X (u k.succ) ω - X (u k.castSucc) ω))
                      (X (u k.succ) ω - X (u k.castSucc) ω)
                    have hn2 := ContinuousLinearMap.le_opNorm
                      (F.fxx (u k.castSucc : ℝ)
                        (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                      (X (u k.succ) ω - X (u k.castSucc) ω)
                    rw [Real.norm_eq_abs] at hn1
                    calc |((F.fxx _ _ - F.fxx _ _) _) _| ≤ _ := hn1
                      _ ≤ (η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖) *
                            ‖X (u k.succ) ω - X (u k.castSucc) ω‖ :=
                          mul_le_mul_of_nonneg_right
                            (hn2.trans (mul_le_mul_of_nonneg_right hf_small (norm_nonneg _)))
                            (norm_nonneg _)
                      _ = _ := by ring
                _ = _ := one_mul _
        _ = η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
            simp [intervalIntegral.integral_const]
    calc ∫ ω in Eᶜ, |rem ω| ∂μ
        ≤ ∫ ω in Eᶜ, η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 ∂μ := by
          refine setIntegral_mono_on hrem_int.abs.integrableOn
            (hdx_mem.1.integrable one_le_two |>.const_mul η |>.integrableOn) hE_meas.compl h_pw
      _ ≤ ∫ ω, η * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 ∂μ :=
          setIntegral_le_integral (hdx_mem.1.integrable one_le_two |>.const_mul η)
            (ae_of_all _ fun _ ↦ mul_nonneg hη_pos.le (sq_nonneg _))
      _ = η * ∫ ω, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ η * Real.sqrt (∫ ω, (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2 ∂μ) := by
          refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
          have h_ai := abs_integral_le_sqrt_integral_sq hdx_mem.1
          simpa using h_ai
      _ ≤ η * (M4 * Δu) := mul_le_mul_of_nonneg_left hdx_sq_l2 hη_pos.le
      _ = η * M4 * Δu := by ring
  have h_bad : ∫ ω in E, |rem ω| ∂μ ≤ 2 * F.bound * M4 *
      (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
       Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
       Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) * Δu := by
    have h_pw_bad : ∀ ω, |rem ω| ≤ 2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
      intro ω
      calc |rem ω|
          ≤ ∫ θ in (0 : ℝ)..1, |(1 - θ) *
              ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
                θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                (X (u k.succ) ω - X (u k.castSucc) ω))
                (X (u k.succ) ω - X (u k.castSucc) ω)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ θ in (0 : ℝ)..1, (2 * F.bound) * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ hθ ↦ ?_
            · exact ((Continuous.abs (by
                have h1 : Continuous (fun θ : ℝ ↦
                    F.fxx (u k.castSucc : ℝ)
                      (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω))) :=
                  F.continuous_fxx.comp (continuous_const.prodMk
                    (continuous_const.add (continuous_id.smul continuous_const)))
                exact (continuous_const.sub continuous_id).mul
                  (((h1.sub continuous_const).clm_apply continuous_const).clm_apply
                    continuous_const))).intervalIntegrable 0 1)
            · have h1θ : |1 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
              have hf_le : ‖F.fxx (u k.castSucc : ℝ)
                    (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                  F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)‖ ≤ 2 * F.bound := by
                refine (norm_sub_le _ _).trans ?_
                linarith [F.fxx_bound (u k.castSucc : ℝ)
                  (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)),
                  F.fxx_bound (u k.castSucc : ℝ) (X (u k.castSucc) ω)]
              calc |(1 - θ) * _|
                  = |1 - θ| * |((F.fxx _ _ - F.fxx _ _) _) _| := abs_mul _ _
                _ ≤ 1 * (2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) := by
                    refine mul_le_mul h1θ ?_ (abs_nonneg _) zero_le_one
                    have hn1 := ContinuousLinearMap.le_opNorm
                      ((F.fxx (u k.castSucc : ℝ)
                        (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                        (X (u k.succ) ω - X (u k.castSucc) ω))
                      (X (u k.succ) ω - X (u k.castSucc) ω)
                    have hn2 := ContinuousLinearMap.le_opNorm
                      (F.fxx (u k.castSucc : ℝ)
                        (X (u k.castSucc) ω + θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
                        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
                      (X (u k.succ) ω - X (u k.castSucc) ω)
                    rw [Real.norm_eq_abs] at hn1
                    calc |((F.fxx _ _ - F.fxx _ _) _) _| ≤ _ := hn1
                      _ ≤ (2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖) *
                            ‖X (u k.succ) ω - X (u k.castSucc) ω‖ :=
                          mul_le_mul_of_nonneg_right
                            (hn2.trans (mul_le_mul_of_nonneg_right hf_le (norm_nonneg _)))
                            (norm_nonneg _)
                      _ = _ := by ring
                _ = _ := one_mul _
        _ = 2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 := by
            simp [intervalIntegral.integral_const]
    have h_cs : ∫ ω in E, |rem ω| ∂μ ≤
        2 * F.bound * Real.sqrt (μ.real E) * (M4 * Δu) := by
      calc ∫ ω in E, |rem ω| ∂μ
          ≤ ∫ ω in E, 2 * F.bound * ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 ∂μ :=
            setIntegral_mono_on hrem_int.abs.integrableOn
              (hdx_mem.1.integrable one_le_two |>.const_mul (2 * F.bound) |>.integrableOn)
              hE_meas (fun ω _ ↦ h_pw_bad ω)
        _ = 2 * F.bound * ∫ ω in E, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2 ∂μ :=
            integral_const_mul _ _
        _ ≤ 2 * F.bound * (Real.sqrt (μ.real E) *
              Real.sqrt (∫ ω, (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2 ∂μ)) := by
            have hFb := F.bound_nonneg
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h_sai := setIntegral_abs_le_sqrt_mul hdx_mem.1 (E := E)
            simpa using h_sai
        _ ≤ 2 * F.bound * (Real.sqrt (μ.real E) * (M4 * Δu)) := by
            have hFb := F.bound_nonneg
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdx_sq_l2 (Real.sqrt_nonneg _)) (by positivity)
        _ = 2 * F.bound * Real.sqrt (μ.real E) * (M4 * Δu) := by
            rw [← mul_assoc]
    have hE_sub : E ⊆ {ω | (r : ℝ) ≤ ‖X₀ ω‖} ∪
        {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖} ∪
        {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖} := by
      intro ω hω
      rcases hω with hR | hδ
      · by_cases h0 : (r : ℝ) ≤ ‖X₀ ω‖
        · exact Or.inl (Or.inl h0)
        · refine Or.inl (Or.inr ?_)
          change (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖
          have htri : ‖X (u k.castSucc) ω‖ ≤ ‖X (u k.castSucc) ω - X₀ ω‖ + ‖X₀ ω‖ := by
            simpa [sub_add_cancel] using norm_add_le (X (u k.castSucc) ω - X₀ ω) (X₀ ω)
          have h0' : ‖X₀ ω‖ < (r : ℝ) := not_le.mp h0
          have hR' : (r : ℝ) + ((r : ℝ) + 1) < ‖X (u k.castSucc) ω‖ := hR_def ▸ hR
          linarith
      · exact Or.inr (show δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖ from le_of_lt hδ)
    have huk_le_t : u k.castSucc ≤ t :=
      (hu_mono.monotone (Fin.le_last _)).trans_eq hut
    have h_sub0_l2 : ∫ ω, ‖X (u k.castSucc) ω - X₀ ω‖ ^ 2 ∂μ ≤ C_L2 :=
      hCL2_def ▸ stepMultiProcess_sub_zero_l2_le hW T X₀ U V hCU0 hCU_pt htT huk_le_t
    have h_sub0_int : Integrable (fun ω ↦ ‖X (u k.castSucc) ω - X₀ ω‖ ^ 2) μ :=
      stepMultiProcess_sub_zero_sq_integrable hW T hX₀ U V (u k.castSucc)
    have h_dx_int : Integrable (fun ω ↦ ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4) μ := by
      have h4 : (fun ω ↦ ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4) =
          fun ω ↦ (‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 2) ^ 2 := funext fun _ ↦ by ring
      rw [h4]
      exact hdx_mem.1.integrable_sq
    have h_m1 : μ.real {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖} ≤
        C_L2 / ((r : ℝ) + 1) ^ 2 := by
      have hsub : {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖} ⊆
          {ω | ((r : ℝ) + 1) ^ 2 ≤ ‖X (u k.castSucc) ω - X₀ ω‖ ^ 2} := fun ω hω ↦
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1) hω 2
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        h_sub0_int (((r : ℝ) + 1) ^ 2)
      have hpos : (0 : ℝ) < ((r : ℝ) + 1) ^ 2 := by positivity
      calc μ.real {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖}
          ≤ μ.real {ω | ((r : ℝ) + 1) ^ 2 ≤ ‖X (u k.castSucc) ω - X₀ ω‖ ^ 2} :=
            measureReal_mono hsub
        _ ≤ (∫ ω, ‖X (u k.castSucc) ω - X₀ ω‖ ^ 2 ∂μ) / ((r : ℝ) + 1) ^ 2 :=
            (le_div_iff₀' hpos).mpr hmk
        _ ≤ C_L2 / ((r : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right h_sub0_l2 hpos.le
    have h_m2 : μ.real {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖} ≤
        C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4 := by
      have hsub : {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖} ⊆
          {ω | δ ^ 4 ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4} := fun ω hω ↦
        pow_le_pow_left₀ hδ_pos.le hω 4
      have hmk :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)
          h_dx_int (δ ^ 4)
      have hpos : (0 : ℝ) < δ ^ 4 := pow_pos hδ_pos 4
      have hΔu_le : Δu ≤ (t : ℝ) / ((n : ℝ) + 1) := hu_mesh k
      calc μ.real {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖}
          ≤ μ.real {ω | δ ^ 4 ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4} :=
            measureReal_mono hsub
        _ ≤ (∫ ω, ‖X (u k.succ) ω - X (u k.castSucc) ω‖ ^ 4 ∂μ) / δ ^ 4 :=
            (le_div_iff₀' hpos).mpr hmk
        _ ≤ (C4 * Δu ^ 2) / δ ^ 4 := div_le_div_of_nonneg_right hdx_4 hpos.le
        _ ≤ (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2) / δ ^ 4 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hΔu_nonneg hΔu_le 2) hC4_nonneg) hpos.le
    have h_sqrt_E : Real.sqrt (μ.real E) ≤
        Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
        Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
        Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) := by
      have h_muE : μ.real E ≤ μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} +
          μ.real {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖} +
          μ.real {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖} := by
        calc μ.real E
            ≤ μ.real ({ω | (r : ℝ) ≤ ‖X₀ ω‖} ∪
                {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖} ∪
                {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖}) :=
              measureReal_mono hE_sub
          _ ≤ μ.real ({ω | (r : ℝ) ≤ ‖X₀ ω‖} ∪
                {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖}) +
              μ.real {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖} :=
              measureReal_union_le _ _
          _ ≤ (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} +
                μ.real {ω | (r : ℝ) + 1 ≤ ‖X (u k.castSucc) ω - X₀ ω‖}) +
              μ.real {ω | δ ≤ ‖X (u k.succ) ω - X (u k.castSucc) ω‖} :=
              add_le_add (measureReal_union_le _ _) le_rfl
      have h_muE' : μ.real E ≤ μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} +
          C_L2 / ((r : ℝ) + 1) ^ 2 + C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4 :=
        h_muE.trans (add_le_add (add_le_add le_rfl h_m1) h_m2)
      have hsqrt_add : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
          Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := fun {x y} hx hy ↦
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy,
            Real.sqrt_nonneg x, Real.sqrt_nonneg y]⟩
      have hpos_x : 0 ≤ μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} := ENNReal.toReal_nonneg
      have hpos_y : 0 ≤ C_L2 / ((r : ℝ) + 1) ^ 2 :=
        div_nonneg (hCL2_def ▸ by positivity) (sq_nonneg _)
      have hpos_z : 0 ≤ C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4 :=
        div_nonneg (mul_nonneg hC4_nonneg (sq_nonneg _)) (pow_nonneg hδ_pos.le 4)
      have h_pos12 : 0 ≤ μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} + C_L2 / ((r : ℝ) + 1) ^ 2 :=
        add_nonneg hpos_x hpos_y
      calc Real.sqrt (μ.real E)
          ≤ Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} + C_L2 / ((r : ℝ) + 1) ^ 2 +
              C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) := Real.sqrt_le_sqrt h_muE'
        _ ≤ Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖} + C_L2 / ((r : ℝ) + 1) ^ 2) +
              Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) :=
            hsqrt_add h_pos12 hpos_z
        _ ≤ Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
              Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
              Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) :=
            add_le_add (hsqrt_add hpos_x hpos_y) le_rfl
    calc ∫ ω in E, |rem ω| ∂μ
        ≤ 2 * F.bound * Real.sqrt (μ.real E) * (M4 * Δu) := h_cs
      _ ≤ 2 * F.bound * (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
            Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
            Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) * (M4 * Δu) := by
          have hFb := F.bound_nonneg
          rw [mul_assoc (2 * F.bound)]
          refine (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h_sqrt_E (mul_nonneg hM4_nonneg hΔu_nonneg))
            (by positivity)).trans_eq ?_
          rw [← mul_assoc]
      _ = 2 * F.bound * M4 *
          (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
           Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
           Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) * Δu := by ring
  calc ∫ ω, |rem ω| ∂μ
      = (∫ ω in Eᶜ, |rem ω| ∂μ) + (∫ ω in E, |rem ω| ∂μ) := h_split
    _ ≤ η * M4 * Δu + 2 * F.bound * M4 *
        (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
         Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
         Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) * Δu :=
        add_le_add h_good h_bad
    _ = Δu * (η * M4 + 2 * F.bound * M4 *
        (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
         Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
         Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4))) := by
        rw [← add_mul, mul_comm _ Δu]

lemma space_taylor_remainder_tendsto
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) :
    Tendsto (fun n ↦
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
      ∫ ω, |∑ k : Fin grid.1, ∫ θ in (0 : ℝ)..1, (1 - θ) *
        ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
          θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
          (X (u k.succ) ω - X (u k.castSucc) ω))
          (X (u k.succ) ω - X (u k.castSucc) ω)| ∂μ) atTop (𝓝 0) := by
  let CU := ∑ a, simpleCoeffBound (U a).val
  let CV := ∑ a, ∑ i, simpleCoeffBound (V a i).val
  have hCU0 : 0 ≤ CU := Finset.sum_nonneg fun a _ ↦ simpleCoeffBound_nonneg _
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg _
  have hCU : ∀ a {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (U a).val ts t' k' ω| ≤ CU := fun a _ ts t' k' ω ↦
    (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans
      (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a))
  have hCV : ∀ a i {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (V a i).val ts t' k' ω| ≤ CV := fun a i _ ts t' k' ω ↦
    (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans <|
      (Finset.single_le_sum (fun j _ ↦ simpleCoeffBound_nonneg (V a j).val)
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun x _ ↦
          Finset.sum_nonneg fun j _ ↦ simpleCoeffBound_nonneg (V x j).val) (Finset.mem_univ a))
  have hCU_pt : ∀ a s (ω : Ω), |⇑(U a).val s ω| ≤ CU := fun a s ω ↦
    (simple_bound (U a).val s ω).trans
      (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a))
  obtain ⟨C4, hC4_def⟩ : ∃ C4 : ℝ, C4 =
      8 * (d : ℝ) ^ 2 * (CU ^ 4 * (t : ℝ) ^ 2 + 3 * (m : ℝ) ^ 4 * CV ^ 4) := ⟨_, rfl⟩
  have hC4_nonneg : 0 ≤ C4 := hC4_def ▸ by positivity
  obtain ⟨M4, hM4_def⟩ : ∃ M4 : ℝ, M4 = Real.sqrt C4 := ⟨_, rfl⟩
  have hM4_nonneg : 0 ≤ M4 := hM4_def ▸ Real.sqrt_nonneg _
  obtain ⟨C_L2, hCL2_def⟩ : ∃ C_L2 : ℝ, C_L2 =
      2 * (d : ℝ) * ((t : ℝ) * CU) ^ 2 +
        2 * (m : ℝ) * ∑ a, ∑ j, ‖simpleAssemblyT (μ := μ) T ℱ (V a j)‖ ^ 2 := ⟨_, rfl⟩
  have hC_L2_nonneg : 0 ≤ C_L2 := hCL2_def ▸ by positivity
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  have hX_meas : ∀ s, StronglyMeasurable (X s) := fun s ↦
    (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) s).mono (ℱ.le s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := ht0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Kscale, hKscale_def⟩ : ∃ Kscale : ℝ, Kscale = 2 * F.bound * M4 * (t : ℝ) + 1 := ⟨_, rfl⟩
  have hKscale_pos : 0 < Kscale := hKscale_def ▸ by have := F.bound_nonneg; positivity
  -- Step 1: pick r : ℕ large enough for X₀ tail and L² deviation tail
  have hX0_tail : Tendsto (fun r : ℕ ↦ Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖})) atTop (𝓝 0) := by
    have h_inter : (⋂ r : ℕ, {ω | (r : ℝ) ≤ ‖X₀ ω‖}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt ‖X₀ ω‖
    have h_meas_tend : Tendsto (fun r : ℕ ↦ μ {ω | (r : ℝ) ≤ ‖X₀ ω‖}) atTop (𝓝 0) := by
      have h0 : μ (⋂ r : ℕ, {ω | (r : ℝ) ≤ ‖X₀ ω‖}) = 0 := by rw [h_inter, measure_empty]
      rw [← h0]
      refine tendsto_measure_iInter_atTop (fun r ↦ ?_) (fun i j hij ω hω ↦ ?_)
        ⟨0, measure_ne_top μ _⟩
      · exact (measurableSet_le measurable_const
          (hX₀.mono (ℱ.le 0)).norm.measurable).nullMeasurableSet
      · have hω' : (j : ℝ) ≤ ‖X₀ ω‖ := hω
        exact (Nat.cast_le.mpr hij).trans hω'
    have h_real : Tendsto (fun r : ℕ ↦ μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_meas_tend
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp h_real
  have hCL2_tail : Tendsto (fun r : ℕ ↦ Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun r : ℕ ↦ C_L2 / ((r : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <|
        (tendsto_pow_atTop (two_ne_zero)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ).atTop_add tendsto_const_nhds)
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hdiv
  obtain ⟨r₁, hr₁⟩ := (Metric.tendsto_atTop.mp hX0_tail) (ε / (4 * Kscale)) (by positivity)
  obtain ⟨r₂, hr₂⟩ := (Metric.tendsto_atTop.mp hCL2_tail) (ε / (4 * Kscale)) (by positivity)
  let r : ℕ := max r₁ r₂
  have hr_X0 : Kscale * Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) < ε / 4 := by
    have h1 := hr₁ r (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    calc Kscale * Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖})
        < Kscale * (ε / (4 * Kscale)) := mul_lt_mul_of_pos_left h1 hKscale_pos
      _ = ε / 4 := by field_simp
  have hr_L2 : Kscale * Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) < ε / 4 := by
    have h2 := hr₂ r (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    calc Kscale * Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2)
        < Kscale * (ε / (4 * Kscale)) := mul_lt_mul_of_pos_left h2 hKscale_pos
      _ = ε / 4 := by field_simp
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = (r : ℝ) + ((r : ℝ) + 1) := ⟨_, rfl⟩
  -- Step 2: uniform continuity of F.fxx on [0, t] × closedBall 0 (R + 1)
  let Kcomp : Set (ℝ × MultiState d) :=
    Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Metric.closedBall (0 : MultiState d) (R + 1)
  have hKcomp : IsCompact Kcomp :=
    isCompact_Icc.prod (ProperSpace.isCompact_closedBall 0 (R + 1))
  have huc := Metric.uniformContinuousOn_iff.mp
    (hKcomp.uniformContinuousOn_of_continuous F.continuous_fxx.continuousOn)
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ε / (4 * (M4 * (t : ℝ) + 1)) := ⟨_, rfl⟩
  have hη_pos : 0 < η := hη_def ▸ by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc η hη_pos
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min 1 (δ₀ / 2) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_def ▸ lt_min zero_lt_one (half_pos hδ₀_pos)
  have hδ_le1 : δ ≤ 1 := hδ_def ▸ min_le_left _ _
  have hδ_lt_δ₀ : δ < δ₀ := hδ_def ▸ (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  -- Step 3: pick N large enough for increment tail
  have hdx_tail : Tendsto (fun n : ℕ ↦
      Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) atTop (𝓝 0) := by
      have htn : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ).atTop_add tendsto_const_nhds)
      simpa using ((tendsto_const_nhds.mul (htn.pow 2)).div_const (δ ^ 4))
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hdiv
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdx_tail) (ε / (4 * Kscale)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_dx : Kscale * Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) < ε / 4 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    calc Kscale * Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)
        < Kscale * (ε / (4 * Kscale)) := mul_lt_mul_of_pos_left h1 hKscale_pos
      _ = ε / 4 := by field_simp
  dsimp only
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  have hu0 : u 0 = 0 := grid.2.2.2.2.1
  have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
  have hu_mono : StrictMono u := grid.2.2.2.1
  have hu_mesh : ∀ k : Fin grid.1,
      (u k.succ : ℝ) - (u k.castSucc : ℝ) ≤ (t : ℝ) / ((n : ℝ) + 1) := by
    intro k
    simpa [Nat.cast_add, Nat.cast_one] using grid.2.2.2.2.2.2.1 k
  have hU_grid := grid.2.2.2.2.2.2.2.1
  have hV_grid := grid.2.2.2.2.2.2.2.2
  set rem : Fin grid.1 → Ω → ℝ := fun k ω ↦
    ∫ θ in (0 : ℝ)..1, (1 - θ) *
      ((F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω +
        θ • (X (u k.succ) ω - X (u k.castSucc) ω)) -
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω))
        (X (u k.succ) ω - X (u k.castSucc) ω))
        (X (u k.succ) ω - X (u k.castSucc) ω)
  have hrem_int : ∀ k, Integrable (rem k) μ := fun k ↦
    stepMultiProcess_dx_integrable hW T F hX₀ U V ht0 n k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have h_sum_tri : (∫ ω, |∑ k : Fin grid.1, rem k ω| ∂μ) ≤
      ∑ k : Fin grid.1, ∫ ω, |rem k ω| ∂μ := by
    calc ∫ ω, |∑ k : Fin grid.1, rem k ω| ∂μ
        ≤ ∫ ω, ∑ k : Fin grid.1, |rem k ω| ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) ?_
            (ae_of_all _ fun ω ↦ Finset.abs_sum_le_sum_abs _ _)
          exact integrable_finsetSum _ fun k _ ↦ (hrem_int k).abs
      _ = ∑ k : Fin grid.1, ∫ ω, |rem k ω| ∂μ :=
          integral_finsetSum _ fun k _ ↦ (hrem_int k).abs
  have h_k_bound : ∀ k : Fin grid.1, ∫ ω, |rem k ω| ∂μ ≤
      ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (η * M4 + 2 * F.bound * M4 *
        (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
         Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
         Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4))) := fun k ↦
    space_taylor_rem_k_bound hW T F hX₀ U V ht0 htT hCU0 hCV0 hC4_nonneg hM4_nonneg
      hCU hCV hCU_pt hC4_def hM4_def hCL2_def r hR_def hη_pos hδ_pos hδ_le1 hδ_lt_δ₀ hδ₀ n k
  refine h_sum_tri.trans_lt ?_
  calc ∑ k : Fin grid.1, ∫ ω, |rem k ω| ∂μ
      ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (η * M4 + 2 * F.bound * M4 *
          (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
           Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
           Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4))) :=
        Finset.sum_le_sum fun k _ ↦ h_k_bound k
    _ = (∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ))) * (η * M4 + 2 * F.bound * M4 *
          (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
           Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
           Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4))) := by
        rw [← Finset.sum_mul]
    _ = (t : ℝ) * η * M4 + (2 * F.bound * M4 * (t : ℝ)) *
          (Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
           Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
           Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) := by
        rw [sum_grid_diff_eq u hu0 hut]; ring
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
        have hm_pos : 0 < M4 * (t : ℝ) + 1 :=
          add_pos_of_nonneg_of_pos (mul_nonneg hM4_nonneg ht_pos.le) zero_lt_one
        have h_t1 : (t : ℝ) * η * M4 < ε / 4 := by
          rw [hη_def]
          have h_eq : (t : ℝ) * (ε / (4 * (M4 * (t : ℝ) + 1))) * M4 =
              (ε / 4) * ((M4 * (t : ℝ)) / (M4 * (t : ℝ) + 1)) := by
            have hm_ne : M4 * (t : ℝ) + 1 ≠ 0 := hm_pos.ne'
            field_simp
          rw [h_eq]
          refine (mul_lt_mul_of_pos_left ((div_lt_one hm_pos).mpr (lt_add_one _))
            (by linarith)).trans_eq (mul_one _)
        have hle_K : 2 * F.bound * M4 * (t : ℝ) ≤ Kscale :=
          hKscale_def ▸ le_add_of_nonneg_right zero_le_one
        have h_t2 : 2 * F.bound * M4 * (t : ℝ) * Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) <
            ε / 4 :=
          (mul_le_mul_of_nonneg_right hle_K (Real.sqrt_nonneg _)).trans_lt hr_X0
        have h_t3 : 2 * F.bound * M4 * (t : ℝ) * Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) < ε / 4 :=
          (mul_le_mul_of_nonneg_right hle_K (Real.sqrt_nonneg _)).trans_lt hr_L2
        have h_t4 : 2 * F.bound * M4 * (t : ℝ) *
            Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4) < ε / 4 :=
          (mul_le_mul_of_nonneg_right hle_K (Real.sqrt_nonneg _)).trans_lt hn_dx
        have h_t123 : (t : ℝ) * η * M4 +
            (2 * F.bound * M4 * (t : ℝ) * Real.sqrt (μ.real {ω | (r : ℝ) ≤ ‖X₀ ω‖}) +
              2 * F.bound * M4 * (t : ℝ) * Real.sqrt (C_L2 / ((r : ℝ) + 1) ^ 2) +
              2 * F.bound * M4 * (t : ℝ) * Real.sqrt (C4 * ((t : ℝ) / ((n : ℝ) + 1)) ^ 2 / δ ^ 4)) <
            ε / 4 + (ε / 4 + ε / 4 + ε / 4) :=
          add_lt_add h_t1 (add_lt_add (add_lt_add h_t2 h_t3) h_t4)
        rw [← mul_add, ← mul_add] at h_t123
        linarith [h_t123]
    _ = ε := by ring

end CoreHelpers

end OptimizationDynamics.Probability.Multidim
