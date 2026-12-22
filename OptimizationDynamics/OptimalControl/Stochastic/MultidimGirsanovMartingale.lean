/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovStep
import Mathlib.Analysis.PSeries
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonPredictableProcess

/-! # Multidimensional Doléans–Dade Martingale (`16.08`)
Approximation by `GridPredictableStep` sequences and `multidim_doleans_dade_martingale`. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonL2 MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace
namespace OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim
section GirsanovCore
variable {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
/-! ### Part 3: `L¹` convergence, Doléans–Dade martingale, and Girsanov theorem -/

/-- Exact Riemann-sum evaluation of `itoSimpleProcess` on `S.toTBoundedSP j` at a grid point
`S.grid K`. -/
theorem GridPredictableStep.itoSimple_toTBoundedSP {T : ℝ≥0}
    (S : GridPredictableStep m ℱ T) (j : Fin m)
    {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ u, Measurable (B u)) (K : Fin (S.steps + 1)) (ω : Ω) :
    itoSimpleProcess hBmeas (S.toTBoundedSP j).val (S.grid K) ω =
      ∑ k : Fin S.steps, if k.val < K.val then
        S.coeff k ω j * (B (S.grid k.succ) ω - B (S.grid k.castSucc) ω) else 0 := by
  let g : Fin S.steps → SimpleProcess ℝ ℱ := fun k ↦
    ⟨0, Finsupp.single (S.grid k.castSucc, S.grid k.succ) (S.coeff k · j),
      fun p hp ↦ by
        have hpeq : p = (S.grid k.castSucc, S.grid k.succ) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        subst hpeq; exact S.grid_mono k.castSucc_le_succ,
      measurable_const,
      fun p hp ↦ by
        have hpeq : p = (S.grid k.castSucc, S.grid k.succ) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        subst hpeq
        rw [Finsupp.single_eq_same]
        exact S.coeff_meas k j,
      ⟨0, fun _ ↦ by simp⟩,
      ⟨S.bound, fun p hp ω' ↦ by
        have hpeq : p = (S.grid k.castSucc, S.grid k.succ) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        subst hpeq; rw [Finsupp.single_eq_same, Real.norm_eq_abs]
        have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (S.coeff k ω' i))
          (Finset.mem_univ j)).trans (S.coeff_bound k ω')
        nlinarith [abs_nonneg (S.coeff k ω' j), sq_abs (S.coeff k ω' j), S.bound_nonneg]⟩⟩
  have hval : (S.toTBoundedSP j).val.value = ∑ k : Fin S.steps, (g k).value := by
    have hsum_val : ∀ (s : Finset (Fin S.steps)),
        (s.sum g).value = s.sum fun k ↦ (g k).value := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).value + (s.sum g).value = (g a).value + s.sum fun k ↦ (g k).value
        rw [ih]
    exact hsum_val Finset.univ
  rw [itoSimpleProcess_apply, hval]
  have hlin (s : Finset (Fin S.steps)) :
      (s.sum fun k ↦ (g k).value).sum (fun p v ↦
        v ω * (B (min p.2 (S.grid K)) ω - B (min p.1 (S.grid K)) ω)) =
      s.sum fun k ↦ (g k).value.sum (fun p v ↦
        v ω * (B (min p.2 (S.grid K)) ω - B (min p.1 (S.grid K)) ω)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ v₁ v₂ ↦ by
          change (v₁ ω + v₂ ω) * _ = v₁ ω * _ + v₂ ω * _; ring), ih]
  rw [hlin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (Finsupp.single (S.grid k.castSucc, S.grid k.succ) (S.coeff k · j)).sum
    (fun p v ↦ v ω * (B (min p.2 (S.grid K)) ω - B (min p.1 (S.grid K)) ω)) = _
  rw [Finsupp.sum_single_index (by simp)]
  by_cases hk : k.val < K.val
  · rw [ite_eq_left hk,
      min_eq_left (S.grid_mono (show k.val + 1 ≤ K.val by omega)),
      min_eq_left (S.grid_mono (show k.val ≤ K.val by omega))]
  · rw [ite_eq_right hk,
      min_eq_right (S.grid_mono (show K.val ≤ k.val + 1 by omega)),
      min_eq_right (S.grid_mono (show K.val ≤ k.val by omega)), sub_self, mul_zero]

/-- Exact finite-sum evaluation of `∫₀^{S.grid K} (S.eval j)² ds` for `S`. -/
theorem GridPredictableStep.integral_eval_sq_eq {T : ℝ≥0}
    (S : GridPredictableStep m ℱ T) (j : Fin m) (K : Fin (S.steps + 1)) (ω : Ω) :
    ∫ s in Ioc (0 : ℝ≥0) (S.grid K), (S.eval j s ω) ^ 2 ∂timeMeasure =
      ∑ k : Fin S.steps, if k.val < K.val then
        (((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * (S.coeff k ω j) ^ 2) else 0 := by
  have hcell_disj : Pairwise fun k₁ k₂ : Fin S.steps ↦
      Disjoint (Ioc (S.grid k₁.castSucc) (S.grid k₁.succ))
        (Ioc (S.grid k₂.castSucc) (S.grid k₂.succ)) := fun k₁ k₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro s hs1 hs2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr (hs1.2.trans (S.grid_mono (show k₁.val + 1 ≤ k₂.val by omega))) hs2.1
    · exact not_lt.mpr (hs2.2.trans (S.grid_mono (show k₂.val + 1 ≤ k₁.val by omega))) hs1.1
  have hsq_eq (s : ℝ≥0) : (S.eval j s ω) ^ 2 =
      ∑ k : Fin S.steps, (Ioc (S.grid k.castSucc) (S.grid k.succ)).indicator
        (fun _ ↦ (S.coeff k ω j) ^ 2) s := by
    unfold GridPredictableStep.eval
    by_cases hex : ∃ k : Fin S.steps, s ∈ Ioc (S.grid k.castSucc) (S.grid k.succ)
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.sum_eq_single k₀
            (fun k _ hk ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (hcell_disj hk.symm) hk₀) _)
            (fun h ↦ absurd (Finset.mem_univ k₀) h),
          Finset.sum_eq_single k₀
            (fun k _ hk ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (hcell_disj hk.symm) hk₀) _)
            (fun h ↦ absurd (Finset.mem_univ k₀) h),
          Set.indicator_of_mem hk₀, Set.indicator_of_mem hk₀]
    · push Not at hex
      rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _,
        Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _,
        zero_pow (by norm_num : 2 ≠ 0)]
  have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) (S.grid K))) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  simp_rw [hsq_eq]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_const ((S.coeff k ω j) ^ 2)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real]
  by_cases hk : k.val < K.val
  · have hinter : Ioc (0 : ℝ≥0) (S.grid K) ∩ Ioc (S.grid k.castSucc) (S.grid k.succ) =
        Ioc (S.grid k.castSucc) (S.grid k.succ) :=
      Set.inter_eq_right.mpr fun s hs ↦
        ⟨lt_of_le_of_lt bot_le hs.1, hs.2.trans (S.grid_mono (show k.val + 1 ≤ K.val by omega))⟩
    rw [ite_eq_left hk, hinter, MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast S.grid_mono k.castSucc_le_succ)),
      NNReal.coe_sub (S.grid_mono k.castSucc_le_succ), mul_comm]
  · rw [ite_eq_right hk]
    have hempty : Ioc (0 : ℝ≥0) (S.grid K) ∩ Ioc (S.grid k.castSucc) (S.grid k.succ) = ∅ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hsK⟩, ⟨hsk, _⟩⟩
      exact not_lt.mpr (hsK.trans (S.grid_mono (show K.val ≤ k.val by omega))) hsk
    simp [hempty]

/-- Exact finite-sum evaluation of `∫₀^{S.grid K} S.eval j ds` for `S`. -/
theorem GridPredictableStep.integral_eval_eq {T : ℝ≥0}
    (S : GridPredictableStep m ℱ T) (j : Fin m) (K : Fin (S.steps + 1)) (ω : Ω) :
    ∫ s in Ioc (0 : ℝ≥0) (S.grid K), S.eval j s ω ∂timeMeasure =
      ∑ k : Fin S.steps, if k.val < K.val then
        (((S.grid k.succ - S.grid k.castSucc : ℝ≥0) : ℝ) * S.coeff k ω j) else 0 := by
  have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) (S.grid K))) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  unfold GridPredictableStep.eval
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_const (S.coeff k ω j)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real]
  by_cases hk : k.val < K.val
  · have hinter : Ioc (0 : ℝ≥0) (S.grid K) ∩ Ioc (S.grid k.castSucc) (S.grid k.succ) =
        Ioc (S.grid k.castSucc) (S.grid k.succ) :=
      Set.inter_eq_right.mpr fun s hs ↦
        ⟨lt_of_le_of_lt bot_le hs.1, hs.2.trans (S.grid_mono (show k.val + 1 ≤ K.val by omega))⟩
    rw [ite_eq_left hk, hinter, MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast S.grid_mono k.castSucc_le_succ)),
      NNReal.coe_sub (S.grid_mono k.castSucc_le_succ), mul_comm]
  · rw [ite_eq_right hk]
    have hempty : Ioc (0 : ℝ≥0) (S.grid K) ∩ Ioc (S.grid k.castSucc) (S.grid k.succ) = ∅ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hsK⟩, ⟨hsk, _⟩⟩
      exact not_lt.mpr (hsK.trans (S.grid_mono (show K.val ≤ k.val by omega))) hsk
    simp [hempty]

/-- `S.eval j` is strongly predictable with respect to `ℱ`. -/
theorem GridPredictableStep.isStronglyPredictable {T : ℝ≥0}
    (S : GridPredictableStep m ℱ T) (j : Fin m) :
    IsStronglyPredictable ℱ (S.eval j) := by
  unfold GridPredictableStep.eval
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  let a := S.grid k.castSucc
  let b := S.grid k.succ
  let X := fun ω ↦ S.coeff k ω j
  have hX : Measurable[ℱ a] X := S.coeff_meas k j
  refine (Measurable.stronglyMeasurable ?_)
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  intro U hU
  have hprod : MeasurableSet[ℱ.predictable] (Ioc a b ×ˢ (X ⁻¹' U)) :=
    measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b (hX hU)
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ X z.2) z.1) ⁻¹' U =
        (Ioc a b ×ˢ (Set.univ : Set Ω))ᶜ ∪ (Ioc a b ×ˢ (X ⁻¹' U)) := by
      ext ⟨t, ω⟩; by_cases ht : t ∈ Ioc a b <;> simp [ht, h0]
    rw [hpre]
    exact (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b MeasurableSet.univ).compl.union hprod
  · have hpre : (fun z : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ X z.2) z.1) ⁻¹' U =
        Ioc a b ×ˢ (X ⁻¹' U) := by
      ext ⟨t, ω⟩; by_cases ht : t ∈ Ioc a b <;> simp [ht, h0]
    rw [hpre]; exact hprod

/-- Pointwise equality between `(S.toTBoundedSP j).val` and `S.eval j` on `Ioc 0 T`. -/
theorem GridPredictableStep.toTBoundedSP_apply {T : ℝ≥0}
    (S : GridPredictableStep m ℱ T) (j : Fin m) {t : ℝ≥0} (ht : t ∈ Ioc (0 : ℝ≥0) T) (ω : Ω) :
    (S.toTBoundedSP j).val t ω = S.eval j t ω := by
  let g (k : Fin S.steps) : SimpleProcess ℝ ℱ :=
    ⟨0, Finsupp.single (S.grid k.castSucc, S.grid k.succ) (S.coeff k · j),
      fun p hp ↦ by
        have hpeq : p = (S.grid k.castSucc, S.grid k.succ) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        subst hpeq; exact S.grid_mono k.castSucc_le_succ,
      measurable_const,
      fun p hp ↦ by
        have hpeq : p = (S.grid k.castSucc, S.grid k.succ) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        subst hpeq; rw [Finsupp.single_eq_same]; exact S.coeff_meas k j,
      ⟨0, fun _ ↦ by simp⟩,
      ⟨S.bound, fun p hp ω' ↦ by
        have hpeq : p = (S.grid k.castSucc, S.grid k.succ) := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hp (Finsupp.single_eq_of_ne hne)
        subst hpeq; rw [Finsupp.single_eq_same, Real.norm_eq_abs]
        have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (S.coeff k ω' i))
          (Finset.mem_univ j)).trans (S.coeff_bound k ω')
        nlinarith [abs_nonneg (S.coeff k ω' j), sq_abs (S.coeff k ω' j), S.bound_nonneg]⟩⟩
  have hsum_val : ∀ (s : Finset (Fin S.steps)),
      (s.sum g).value = s.sum fun k ↦ (g k).value := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (g a).value + (s.sum g).value = (g a).value + s.sum fun k ↦ (g k).value
      rw [ih]
  rw [SimpleProcess.apply_eq]
  have hbot0 : ({⊥} : Set ℝ≥0).indicator (fun _ ↦ (S.toTBoundedSP j).val.valueBot ω) t = 0 :=
    Set.indicator_of_notMem (by simp [ht.1.ne']) _
  rw [hbot0, zero_add]
  have hval : (S.toTBoundedSP j).val.value = ∑ k : Fin S.steps, (g k).value :=
    hsum_val Finset.univ
  rw [hval]
  have hlin (s : Finset (Fin S.steps)) :
      (s.sum fun k ↦ (g k).value).sum
        (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) =
      s.sum fun k ↦ (g k).value.sum
        (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun p _ _ ↦ by
          by_cases hm : t ∈ Ioc p.1 p.2 <;> simp [hm]), ih]
  rw [hlin]; unfold GridPredictableStep.eval
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (Finsupp.single (S.grid k.castSucc, S.grid k.succ) (S.coeff k · j)).sum
    (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) = _
  rw [Finsupp.sum_single_index (by simp)]

/-- Core helper: fast `L²`-convergent `GridPredictableStep` sequence whose grid contains every
point of `E ⊆ [0, T]`, together with a.e. convergence of its Doléans–Dade exponential `Z_n` at
every point of `E ∪ {T}` and uniform `L²` bound on `Z_n`. -/
theorem exists_girsanov_step_seq (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) {M : ℝ} (hM : 0 ≤ M)
    (hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∑ j : Fin m, (θ j z) ^ 2 ≤ M ^ 2)
    (E : Finset ℝ≥0) (hE : ∀ e ∈ E, e ≤ T) :
    ∃ (S : ℕ → GridPredictableStep m ℱ T),
      (∀ n, (S n).bound = M) ∧
      (∀ n, ∀ e ∈ E, e ∈ Set.range (S n).grid) ∧
      (∀ n, ∑ j : Fin m, ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j‖ ^ 2 ≤
        (m : ℝ) / ((n : ℝ) + 1) ^ 4) ∧
      (∀ t ≤ T, ∀ j : Fin m, ∀ᵐ ω ∂μ, Tendsto (fun n ↦
        ∫ s in Ioc (0 : ℝ≥0) t, (S n).eval j s ω ∂timeMeasure)
        atTop (𝓝 (∫ s in Ioc (0 : ℝ≥0) t, θ j (s, ω) ∂timeMeasure))) ∧
      (∀ t ≤ T, (∀ n, t ∈ Set.range (S n).grid) →
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦
          Real.exp ((∑ k : Fin (S n).steps,
            if (S n).grid k.succ ≤ t then
              ∑ j : Fin m, (S n).coeff k ω j *
                (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)
            else 0) -
            (1 / 2 : ℝ) * ∑ k : Fin (S n).steps,
              if (S n).grid k.succ ≤ t then
                (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                  ∑ j : Fin m, ((S n).coeff k ω j) ^ 2
              else 0)) atTop (𝓝 (doleansDadeExp hW T θ t ω))) := by
  let ν := trimMeasureT (μ := μ) T ℱ
  have h_approx (n : ℕ) : ∃ V : Fin m → TBoundedSP T ℱ,
      ∀ j : Fin m, ‖simpleAssemblyT (μ := μ) T ℱ (V j) - θ j‖ < 1 / ((n : ℝ) + 1) ^ 2 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    choose V hV using fun j : Fin m ↦
      (simpleAssemblyT_denseRange (μ := μ) T ℱ).exists_dist_lt (θ j) hpos
    exact ⟨V, fun j ↦ by have hj := hV j; rw [dist_comm, dist_eq_norm] at hj; exact hj⟩
  choose V hV using h_approx
  let S (n : ℕ) : GridPredictableStep m ℱ T :=
    GridPredictableStep.ofTBoundedSP T hM (V n) E hE
  have h_pos_t : ∀ᵐ z ∂ν, z.1 ∈ Ioc (0 : ℝ≥0) T := by
    rw [ae_iff]
    have hset : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ := by
      have h1 := measurableSet_predictable_Ioc_prod (𝓕 := ℱ) (0 : ℝ≥0) T MeasurableSet.univ
      convert h1.compl using 1; ext z; simp
    change ((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod {z | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ = 0
    rw [trim_measurableSet_eq ℱ.predictable_le_prod hset]
    have heq : {z : ℝ≥0 × Ω | z.1 ∈ Ioc (0 : ℝ≥0) T}ᶜ = (Ioc (0 : ℝ≥0) T)ᶜ ×ˢ Set.univ := by
      ext z; simp
    rw [heq, Measure.prod_prod, timeMeasureT,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
      measure_empty, zero_mul]
  have hL2_sq_eq (φ : PredictableL2 μ ℱ T) :
      ‖φ‖ ^ 2 = ∫ z, (φ z) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [inner, sq])
  have hS_l2 (n : ℕ) :
      ∑ j : Fin m, ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j‖ ^ 2 ≤
        (m : ℝ) / ((n : ℝ) + 1) ^ 4 := by
    have hcoe_sa (u : TBoundedSP T ℱ) :
        ∀ᵐ z ∂ν, (simpleAssemblyT (μ := μ) T ℱ u) z = u.val z.1 z.2 :=
      coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := μ) T ℱ) u
    have hsub_sq_int (u : TBoundedSP T ℱ) (j : Fin m) :
        Integrable (fun z : ℝ≥0 × Ω ↦ (u.val z.1 z.2 - θ j z) ^ 2) ν :=
      ((Lp.memLp (simpleAssemblyT (μ := μ) T ℱ u - θ j)).norm.integrable_sq).congr (by
        filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ u) (θ j),
          hcoe_sa u] with z hs h1
        rw [Real.norm_eq_abs, sq_abs, hs, Pi.sub_apply, h1])
    calc ∑ j : Fin m, ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j‖ ^ 2
        = ∫ z, ∑ j : Fin m, ((S n).eval j z.1 z.2 - θ j z) ^ 2 ∂ν := by
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hL2_sq_eq]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j))
              (θ j), hcoe_sa ((S n).toTBoundedSP j), h_pos_t] with z hs h1 hz
            rw [hs, Pi.sub_apply, h1, (S n).toTBoundedSP_apply j hz z.2]
          · intro j _
            exact (hsub_sq_int ((S n).toTBoundedSP j) j).congr
              (h_pos_t.mono fun z hz ↦ by dsimp only; rw [(S n).toTBoundedSP_apply j hz z.2])
      _ ≤ ∫ z, ∑ j : Fin m, ((V n j).val z.1 z.2 - θ j z) ^ 2 ∂ν := by
          refine integral_mono_ae
            (integrable_finsetSum _ fun j _ ↦
              (hsub_sq_int ((S n).toTBoundedSP j) j).congr
                (h_pos_t.mono fun z hz ↦ by dsimp only; rw [(S n).toTBoundedSP_apply j hz z.2]))
            (integrable_finsetSum _ fun j _ ↦ hsub_sq_int (V n j) j) ?_
          filter_upwards [hθ_bd, h_pos_t] with z hbd hz
          exact GridPredictableStep.ofTBoundedSP_eval_dist_le T hM (V n) E hE
            hz z.2 (fun j ↦ θ j z) hbd
      _ = ∑ j : Fin m, ‖simpleAssemblyT (μ := μ) T ℱ (V n j) - θ j‖ ^ 2 := by
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hL2_sq_eq]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ (V n j)) (θ j),
              hcoe_sa (V n j)] with z hs h1
            rw [hs, Pi.sub_apply, h1]
          · intro j _; exact hsub_sq_int (V n j) j
      _ ≤ ∑ _j : Fin m, (1 / ((n : ℝ) + 1) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hV n j).le 2
      _ = (m : ℝ) / ((n : ℝ) + 1) ^ 4 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_pow, ← pow_mul]
          norm_num; ring
  have hdiff_eq_fn (n : ℕ) (j : Fin m) : (fun z : ℝ≥0 × Ω ↦
        ((simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z) ^ 2)
      =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ ((S n).eval j z.1 z.2 - θ j z) ^ 2 := by
    have h1 : ∀ᵐ z ∂ν,
        (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z =
          (S n).eval j z.1 z.2 - θ j z := by
      filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j))
        (θ j), coeFn_simpleAssemblyOfMeasure T ℱ ν ((S n).toTBoundedSP j), h_pos_t]
        with z hs h2 hz
      rw [hs, Pi.sub_apply]
      have h2' : (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j)) z =
          ((S n).toTBoundedSP j).val z.1 z.2 := h2
      rw [h2', (S n).toTBoundedSP_apply j hz z.2]
    have hsub_sm : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦
        (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z -
          ((S n).eval j z.1 z.2 - θ j z)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hS_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (S n).eval j z.1 z.2) :=
        (S n).isStronglyPredictable j
      exact (Lp.stronglyMeasurable _).sub (hS_sm.sub (Lp.stronglyMeasurable (θ j)))
    have hm : MeasurableSet[ℱ.predictable]
        {z : ℝ≥0 × Ω | (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z ≠
          (S n).eval j z.1 z.2 - θ j z} := by
      convert hsub_sm.measurable (MeasurableSet.singleton (0 : ℝ)).compl using 1
      ext z; simp [sub_eq_zero]
    have h0 : ν {z : ℝ≥0 × Ω |
        (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z ≠
          (S n).eval j z.1 z.2 - θ j z} = 0 := ae_iff.mp h1
    have h0' : ((timeMeasureT T).prod μ) {z : ℝ≥0 × Ω |
        (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z ≠
          (S n).eval j z.1 z.2 - θ j z} = 0 := by
      rwa [show ν = ((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod from rfl,
        trim_measurableSet_eq ℱ.predictable_le_prod hm] at h0
    exact (ae_iff.mpr h0').mono fun z hz ↦ by dsimp only; rw [hz]
  have h_lin_ae (t : ℝ≥0) (ht : t ≤ T) (j : Fin m) : ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      ∫ s in Ioc (0 : ℝ≥0) t, (S n).eval j s ω ∂timeMeasure)
      atTop (𝓝 (∫ s in Ioc (0 : ℝ≥0) t, θ j (s, ω) ∂timeMeasure)) := by
    have hsum_inv4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
      have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)
      exact ((summable_nat_add_iff 1).mpr h0).congr fun n ↦ by push_cast; rw [one_div]
    have hS_meas_l (n : ℕ) :
        StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (S n).eval j z.1 z.2) :=
      ((S n).isStronglyPredictable j).mono ℱ.predictable_le_prod
    have h_tsum_d : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
        (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) ∂μ < ⊤ := by
      have hm_n (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal
          (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((((hS_meas_l n).sub ((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod)).pow 2)
            |>.integral_prod_left (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) t))).aemeasurable
      rw [lintegral_tsum hm_n]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n : ℕ ↦
          ENNReal.ofReal ((m : ℝ) / ((n : ℝ) + 1) ^ 4)) fun n ↦ ?_) ?_
      · have hdiff_m := memLp_prod_of_lp T ℱ
          (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j)
        have hdiff_eq := hdiff_eq_fn n j
        have hdiff_sq_i : Integrable (fun z : ℝ≥0 × Ω ↦ ((S n).eval j z.1 z.2 - θ j z) ^ 2)
            ((timeMeasureT T).prod μ) :=
          hdiff_m.integrable_sq.congr hdiff_eq
        have h_i_n : Integrable (fun ω ↦
            ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) μ :=
          (hdiff_sq_i.mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl))
            |>.integral_prod_right
        have h_eq_d : ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t,
              ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) ∂μ ≤
            ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j‖ ^ 2 := by
          rw [hL2_sq_eq]
          have htrim := integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
            ((Lp.stronglyMeasurable (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) -
              θ j)).pow 2)
          have htrim' : ∫ z, ((simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z) ^ 2
                ∂ν =
              ∫ z, ((S n).eval j z.1 z.2 - θ j z) ^ 2 ∂((timeMeasureT T).prod μ) :=
            htrim.symm.trans (integral_congr_ae hdiff_eq)
          rw [htrim', MeasureTheory.integral_prod_symm _ hdiff_sq_i]
          refine integral_mono_ae h_i_n hdiff_sq_i.integral_prod_right ?_
          filter_upwards [hdiff_sq_i.prod_left_ae] with ω hω
          exact setIntegral_mono_set hω (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right ht))
        exact (ofReal_integral_eq_lintegral_ofReal h_i_n
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (h_eq_d.trans
            ((Finset.single_le_sum (f := fun i : Fin m ↦
                ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP i) - θ i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hS_l2 n))))
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (hsum_inv4.mul_left (m : ℝ) |>.congr fun n ↦ by ring)]
        exact ENNReal.ofReal_lt_top
    have h_fin_ω := ae_lt_top' (AEMeasurable.tsum fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hS_meas_l n).sub ((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod)).pow 2)
          |>.integral_prod_left (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) t))).aemeasurable)
      h_tsum_d.ne
    have hθ_int_ω : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ (θ j (s, ω)) ^ 2) (Ioc (0 : ℝ≥0) t)
        timeMeasure :=
      ((memLp_prod_of_lp T ℱ (θ j)).integrable_sq.prod_left_ae).mono fun ω hω ↦
        IntegrableOn.mono_set hω (Ioc_subset_Ioc_right ht)
    filter_upwards [h_fin_ω, hθ_int_ω] with ω hω hθω
    have htend0 : Tendsto (fun n ↦
        ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) atTop (𝓝 0) :=
      ((ENNReal.summable_toReal hω.ne).congr fun n ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)).tendsto_atTop_zero
    have hfin_t : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
    have hθ_lp : MemLp (fun s ↦ θ j (s, ω)) 2 (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      (memLp_two_iff_integrable_sq
        (((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod |>.comp_measurable
          (measurable_prodMk_right (y := ω))).aestronglyMeasurable)).mpr hθω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      have hmul : Tendsto (fun n ↦ (t : ℝ) *
          ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure)
          atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := (t : ℝ))).mul htend0
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hmul
      rw [Real.sqrt_zero] at h0; exact h0)
    have hSn_bd (s : ℝ≥0) : |(S n).eval j s ω| ≤ M := by
      unfold GridPredictableStep.eval
      have hdisj : Pairwise fun k₁ k₂ : Fin (S n).steps ↦
          Disjoint (Ioc ((S n).grid k₁.castSucc) ((S n).grid k₁.succ))
            (Ioc ((S n).grid k₂.castSucc) ((S n).grid k₂.succ)) := fun k₁ k₂ hne ↦ by
        dsimp only; rw [Set.disjoint_left]; intro r hr1 hr2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt.mpr (hr1.2.trans ((S n).grid_mono (show k₁.val + 1 ≤ k₂.val by omega)))
            hr2.1
        · exact not_lt.mpr (hr2.2.trans ((S n).grid_mono (show k₂.val + 1 ≤ k₁.val by omega)))
            hr1.1
      by_cases hex : ∃ k : Fin (S n).steps, s ∈ Ioc ((S n).grid k.castSucc) ((S n).grid k.succ)
      · obtain ⟨k₀, hk₀⟩ := hex
        rw [Finset.sum_eq_single k₀
              (fun k _ hk ↦ Set.indicator_of_notMem
                (Set.disjoint_left.mp (hdisj hk.symm) hk₀) _)
              (fun h ↦ absurd (Finset.mem_univ k₀) h), Set.indicator_of_mem hk₀]
        have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg ((S n).coeff k₀ ω i))
          (Finset.mem_univ j)).trans ((S n).coeff_bound k₀ ω)
        have hsq' : ((S n).coeff k₀ ω j) ^ 2 ≤ M ^ 2 := by
          change ((S n).coeff k₀ ω j) ^ 2 ≤ (S n).bound ^ 2 at hsq
          have hbM : (S n).bound = M := rfl
          rwa [hbM] at hsq
        nlinarith [abs_nonneg ((S n).coeff k₀ ω j), sq_abs ((S n).coeff k₀ ω j)]
      · push Not at hex
        rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _, abs_zero]; exact hM
    have hSn_lp : MemLp (fun s ↦ (S n).eval j s ω) 2 (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      MemLp.of_bound
        ((Finset.measurable_sum _ fun k _ ↦
          measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable) M
        (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hSn_bd s)
    rw [Real.norm_eq_abs, ← integral_sub (hSn_lp.integrable one_le_two)
      (hθ_lp.integrable one_le_two)]
    have hcs := MathFin.sq_integral_le_measureReal_mul (hSn_lp.sub hθ_lp).abs
    have hvol_t : ((timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) Set.univ).toReal = (t : ℝ) := by
      simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]
    rw [hvol_t] at hcs
    have hcs' : (∫ s in Ioc (0 : ℝ≥0) t, |(S n).eval j s ω - θ j (s, ω)| ∂timeMeasure) ^ 2 ≤
        (t : ℝ) * ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure := by
      simpa only [Pi.abs_apply, Pi.sub_apply, sq_abs] using hcs
    exact abs_integral_le_integral_abs.trans (Real.le_sqrt_of_sq_le hcs')
  refine ⟨S, fun _ ↦ rfl,
    fun n e he ↦ GridPredictableStep.mem_range_grid_ofTBoundedSP T hM (V n) E hE he,
    hS_l2, h_lin_ae, fun t ht hmem_t ↦ ?_⟩
  have hsum_inv4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
    have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)
    exact ((summable_nat_add_iff 1).mpr h0).congr fun n ↦ by push_cast; rw [one_div]
  -- Coordinatewise a.e. convergence of Itô integral term (fast L² + Borel–Cantelli)
  have h_ito_ae (j : Fin m) : ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ t then
        (S n).coeff k ω j * (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0)
      atTop (𝓝 (itoContinuousMod T (hW.measurable j) (θ j) t ω)) := by
    let err (n : ℕ) (ω : Ω) : ℝ :=
      (∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ t then
        (S n).coeff k ω j * (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0) -
      itoContinuousMod T (hW.measurable j) (θ j) t ω
    have h_ae_eq (n : ℕ) : err n =ᵐ[μ] fun ω ↦
        itoProcessCLM (hW.brownian j) T t (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) ω := by
      obtain ⟨K, hK⟩ := hmem_t n
      have h1 : (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j))) =ᵐ[μ]
          itoSimpleProcess (hW.measurable j) ((S n).toTBoundedSP j).val t := by
        rw [itoProcessCLM_simpleAssemblyT (hW.brownian j) T t (hW.measurable j)
          ((S n).toTBoundedSP j)]
        exact (memLp_itoSimpleProcess (hW.brownian j) (hW.measurable j)
          ((S n).toTBoundedSP j).val t).coeFn_toLp
      have h2 := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (θ j) ht
      have h3 := (itoProcessCLM (hW.brownian j) T t (hW.measurable j)).map_sub
        (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j)) (θ j)
      filter_upwards [h1, h2, Lp.coeFn_sub
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j)))
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j) (θ j))] with ω h1ω h2ω hsubω
      have hgrid_eq : itoSimpleProcess (hW.measurable j) ((S n).toTBoundedSP j).val t ω =
          ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ t then
            (S n).coeff k ω j *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0 := by
        rw [← hK, (S n).itoSimple_toTBoundedSP j (hW.measurable j) K ω]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : k.val < K.val
        · rw [ite_eq_left hlt, ite_eq_left ((S n).grid_mono (show k.val + 1 ≤ K.val by omega))]
        · rw [ite_eq_right hlt]
          by_cases hle : (S n).grid k.succ ≤ (S n).grid K
          · rw [ite_eq_left hle]
            have heq1 : (S n).grid k.succ = (S n).grid K :=
              le_antisymm hle ((S n).grid_mono (show K.val ≤ k.val + 1 by omega))
            have heq2 : (S n).grid k.castSucc = (S n).grid K :=
              le_antisymm ((S n).grid_mono k.castSucc_le_succ |>.trans hle)
                ((S n).grid_mono (show K.val ≤ k.val by omega))
            rw [heq1, heq2, sub_self, mul_zero]
          · rw [ite_eq_right hle]
      dsimp only [err]
      rw [← hgrid_eq, ← h1ω, h2ω, ← Pi.sub_apply, ← hsubω, ← h3]
    have h_tsum_lt : ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((err n ω) ^ 2) ∂μ < ⊤ := by
      have hle : ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((err n ω) ^ 2) ∂μ ≤
          ∑' n : ℕ, ENNReal.ofReal ((m : ℝ) / ((n : ℝ) + 1) ^ 4) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        have hi : Integrable (fun ω ↦ (err n ω) ^ 2) μ :=
          (Lp.memLp (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
            (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j))).norm.integrable_sq
            |>.congr ((h_ae_eq n).mono fun ω hω ↦ by
              dsimp only; rw [hω, Real.norm_eq_abs, sq_abs])
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_eq : ∫ ω, (err n ω) ^ 2 ∂μ =
            ‖itoProcessCLM (hW.brownian j) T t (hW.measurable j)
              (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae ((h_ae_eq n).mono fun ω hω ↦ by
            dsimp only; rw [hω]; simp only [RCLike.inner_apply, conj_trivial]; ring)
        rw [h_eq]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (itoProcessCLM_norm_le (hW.brownian j) T t (hW.measurable j)
            (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j)) 2
        exact h1.trans ((Finset.single_le_sum
          (f := fun i : Fin m ↦ ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP i) - θ i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hS_l2 n))
      refine lt_of_le_of_lt hle ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (hsum_inv4.mul_left (m : ℝ) |>.congr fun n ↦ by ring)]
      exact ENNReal.ofReal_lt_top
    have hlt' : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((err n ω) ^ 2) ∂μ < ⊤ := by
      have hts : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((err n ω) ^ 2) ∂μ) =
          ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((err n ω) ^ 2) ∂μ :=
        lintegral_tsum (f := fun n ω ↦ ENNReal.ofReal ((err n ω) ^ 2))
          fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
            ((Lp.stronglyMeasurable (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
              (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j))).aemeasurable.congr
              (h_ae_eq n).symm |>.pow_const 2)
      rw [hts]; exact h_tsum_lt
    have h_fin_ae : ∀ᵐ ω ∂μ, ∑' n : ℕ, ENNReal.ofReal ((err n ω) ^ 2) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.stronglyMeasurable (itoProcessCLM (hW.brownian j) T t (hW.measurable j)
          (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j))).aemeasurable.congr
          (h_ae_eq n).symm |>.pow_const 2)) hlt'.ne
    filter_upwards [h_fin_ae] with ω hω
    have hsum_ω : Summable (fun n : ℕ ↦ (err n ω) ^ 2) := by
      have := ENNReal.tsum_toReal_eq
        fun n ↦ (ENNReal.ofReal_ne_top : ENNReal.ofReal ((err n ω) ^ 2) ≠ ⊤)
      exact ENNReal.summable_toReal hω.ne |>.congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    have htend0 : Tendsto (fun n ↦ (err n ω) ^ 2) atTop (𝓝 0) := hsum_ω.tendsto_atTop_zero
    have hsqrt : Tendsto (fun n ↦ |err n ω|) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp htend0
      rw [Real.sqrt_zero] at h0
      exact h0.congr fun n ↦ Real.sqrt_sq_eq_abs (err n ω)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [err, Real.norm_eq_abs] using hsqrt
  -- Coordinatewise a.e. convergence of drift `∫₀ᵗ (S_n.eval j)² ds → ∫₀ᵗ (θ j)² ds`
  have h_drift_ae (j : Fin m) : ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ t then
        (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) * ((S n).coeff k ω j) ^ 2 else 0)
      atTop (𝓝 (∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure)) := by
    have h_tsum_d : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
        (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) ∂μ < ⊤ := by
      rw [lintegral_tsum]
      · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum
          (g := fun n : ℕ ↦ ENNReal.ofReal ((m : ℝ) / ((n : ℝ) + 1) ^ 4)) fun n ↦ ?_) ?_
        · have hdiff_m := memLp_prod_of_lp T ℱ
            (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j)
          have hdiff_eq := hdiff_eq_fn n j
          have hdiff_sq_i : Integrable (fun z : ℝ≥0 × Ω ↦ ((S n).eval j z.1 z.2 - θ j z) ^ 2)
              ((timeMeasureT T).prod μ) :=
            hdiff_m.integrable_sq.congr hdiff_eq
          have h_i_n : Integrable (fun ω ↦
              ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) μ :=
            (hdiff_sq_i.mono_measure
              (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl))
              |>.integral_prod_right
          have h_eq_d : ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t,
                ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) ∂μ ≤
              ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j‖ ^ 2 := by
            rw [hL2_sq_eq]
            have htrim := integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
              ((Lp.stronglyMeasurable (simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) -
                θ j)).pow 2)
            have htrim' : ∫ z,
                  ((simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP j) - θ j) z) ^ 2 ∂ν =
                ∫ z, ((S n).eval j z.1 z.2 - θ j z) ^ 2 ∂((timeMeasureT T).prod μ) :=
              htrim.symm.trans (integral_congr_ae hdiff_eq)
            rw [htrim', MeasureTheory.integral_prod_symm _ hdiff_sq_i]
            exact integral_mono_ae h_i_n hdiff_sq_i.integral_prod_right
              (hdiff_sq_i.prod_left_ae.mono fun ω hω ↦ setIntegral_mono_set hω
                (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right ht)))
          exact (ofReal_integral_eq_lintegral_ofReal h_i_n
            (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (h_eq_d.trans
              ((Finset.single_le_sum (f := fun i : Fin m ↦
                  ‖simpleAssemblyT (μ := μ) T ℱ ((S n).toTBoundedSP i) - θ i‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (hS_l2 n))))
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (hsum_inv4.mul_left (m : ℝ) |>.congr fun n ↦ by ring)]
          exact ENNReal.ofReal_lt_top
      · intro n
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          ((((((S n).isStronglyPredictable j).mono ℱ.predictable_le_prod).sub
            ((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod)).pow 2)
            |>.integral_prod_left (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) t))).aemeasurable
    have h_fin_ω : ∀ᵐ ω ∂μ, ∑' n : ℕ, ENNReal.ofReal
        (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        ((((((S n).isStronglyPredictable j).mono ℱ.predictable_le_prod).sub
          ((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod)).pow 2)
          |>.integral_prod_left (μ := timeMeasure.restrict (Ioc (0 : ℝ≥0) t))).aemeasurable)
        h_tsum_d.ne
    have hθ_int_ω : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ (θ j (s, ω)) ^ 2) (Ioc (0 : ℝ≥0) t)
        timeMeasure :=
      ((memLp_prod_of_lp T ℱ (θ j)).integrable_sq.prod_left_ae).mono fun ω hω ↦
        IntegrableOn.mono_set hω (Ioc_subset_Ioc_right ht)
    filter_upwards [h_fin_ω, hθ_int_ω] with ω hω hθω
    have hsum_ω : Summable fun n : ℕ ↦
        ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure :=
      (ENNReal.summable_toReal hω.ne).congr fun n ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    have htend0 : Tendsto (fun n ↦
        ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure)
        atTop (𝓝 0) := hsum_ω.tendsto_atTop_zero
    have h_rewrite (n : ℕ) :
        ∑ k : Fin (S n).steps, (if (S n).grid k.succ ≤ t then
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) * ((S n).coeff k ω j) ^ 2
        else 0) = ∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω) ^ 2 ∂timeMeasure := by
      obtain ⟨K, hK⟩ := hmem_t n
      rw [← hK, (S n).integral_eval_sq_eq j K ω]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hlt : k.val < K.val
      · rw [ite_eq_left hlt, ite_eq_left ((S n).grid_mono (show k.val + 1 ≤ K.val by omega))]
      · rw [ite_eq_right hlt]
        by_cases hle : (S n).grid k.succ ≤ (S n).grid K
        · rw [ite_eq_left hle]
          have heq1 : (S n).grid k.succ = (S n).grid K :=
            le_antisymm hle ((S n).grid_mono (show K.val ≤ k.val + 1 by omega))
          have heq2 : (S n).grid k.castSucc = (S n).grid K :=
            le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hle)
              ((S n).grid_mono (show K.val ≤ k.val by omega))
          rw [heq1, heq2, tsub_self, NNReal.coe_zero, zero_mul]
        · rw [ite_eq_right hle]
    simp_rw [h_rewrite]
    -- Reverse triangle inequality in `L²(Ioc 0 t)`:
    -- `|‖S_n‖² - ‖θ‖²| ≤ ‖S_n - θ‖ (‖S_n - θ‖ + 2‖θ‖)`
    have hfin_t : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd (n : ℕ) :
        |∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω) ^ 2 ∂timeMeasure -
          ∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure| ≤
        Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) *
          (Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) +
            2 * Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure)) := by
      have hSn_bd (s : ℝ≥0) : |(S n).eval j s ω| ≤ M := by
        unfold GridPredictableStep.eval
        have hdisj : Pairwise fun k₁ k₂ : Fin (S n).steps ↦
            Disjoint (Ioc ((S n).grid k₁.castSucc) ((S n).grid k₁.succ))
              (Ioc ((S n).grid k₂.castSucc) ((S n).grid k₂.succ)) := fun k₁ k₂ hne ↦ by
          dsimp only; rw [Set.disjoint_left]; intro r hr1 hr2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact not_lt.mpr (hr1.2.trans ((S n).grid_mono (show k₁.val + 1 ≤ k₂.val by omega)))
              hr2.1
          · exact not_lt.mpr (hr2.2.trans ((S n).grid_mono (show k₂.val + 1 ≤ k₁.val by omega)))
              hr1.1
        by_cases hex : ∃ k : Fin (S n).steps, s ∈ Ioc ((S n).grid k.castSucc) ((S n).grid k.succ)
        · obtain ⟨k₀, hk₀⟩ := hex
          rw [Finset.sum_eq_single k₀
                (fun k _ hk ↦ Set.indicator_of_notMem
                  (Set.disjoint_left.mp (hdisj hk.symm) hk₀) _)
                (fun h ↦ absurd (Finset.mem_univ k₀) h), Set.indicator_of_mem hk₀]
          have hsq := (Finset.single_le_sum (fun i _ ↦ sq_nonneg ((S n).coeff k₀ ω i))
            (Finset.mem_univ j)).trans ((S n).coeff_bound k₀ ω)
          have hsq' : ((S n).coeff k₀ ω j) ^ 2 ≤ M ^ 2 := by
            change ((S n).coeff k₀ ω j) ^ 2 ≤ (S n).bound ^ 2 at hsq
            have hbM : (S n).bound = M := rfl
            rwa [hbM] at hsq
          nlinarith [abs_nonneg ((S n).coeff k₀ ω j), sq_abs ((S n).coeff k₀ ω j)]
        · push Not at hex
          rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _, abs_zero]; exact hM
      have hSn_m : Measurable (fun s ↦ (S n).eval j s ω) :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioc
      have hSn_lp : MemLp (fun s ↦ (S n).eval j s ω) 2 (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
        MemLp.of_bound hSn_m.aestronglyMeasurable M (ae_of_all _ fun s ↦ by
          simpa [Real.norm_eq_abs] using hSn_bd s)
      have hθ_lp : MemLp (fun s ↦ θ j (s, ω)) 2 (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) := by
        have hθ_m : AEStronglyMeasurable (fun s ↦ θ j (s, ω))
            (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
          ((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod |>.comp_measurable
            (measurable_prodMk_right (y := ω))).aestronglyMeasurable
        exact (memLp_two_iff_integrable_sq hθ_m).mpr hθω
      have hd_lp := hSn_lp.sub hθ_lp
      have htri := abs_sub_abs_le_abs_sub
        (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω) ^ 2 ∂timeMeasure)
        (∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure)
      have hcs : ∫ s in Ioc (0 : ℝ≥0) t,
          |(S n).eval j s ω - θ j (s, ω)| * |(S n).eval j s ω + θ j (s, ω)| ∂timeMeasure ≤
          Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) *
          Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω + θ j (s, ω)) ^ 2 ∂timeMeasure) := by
        have hinn := real_inner_le_norm (hd_lp.abs.toLp _) ((hSn_lp.add hθ_lp).abs.toLp _)
        have h_lhs : ⟪hd_lp.abs.toLp _, (hSn_lp.add hθ_lp).abs.toLp _⟫ =
            ∫ s in Ioc (0 : ℝ≥0) t,
              |(S n).eval j s ω - θ j (s, ω)| * |(S n).eval j s ω + θ j (s, ω)| ∂timeMeasure := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hd_lp.abs.coeFn_toLp, (hSn_lp.add hθ_lp).abs.coeFn_toLp] with s h1 h2
          rw [h1, h2]; simp [inner, mul_comm]
        have h_n1 : ‖hd_lp.abs.toLp _‖ =
            Real.sqrt
              (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hd_lp.abs.coeFn_toLp] with s h1
          rw [h1]; simp only [Pi.abs_apply, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
            ← sq, sq_abs]
        have h_n2 : ‖(hSn_lp.add hθ_lp).abs.toLp _‖ =
            Real.sqrt
              (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω + θ j (s, ω)) ^ 2 ∂timeMeasure) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [(hSn_lp.add hθ_lp).abs.coeFn_toLp] with s h1
          rw [h1]; simp only [Pi.abs_apply, Pi.add_apply, RCLike.inner_apply, conj_trivial,
            ← sq, sq_abs]
        rwa [h_lhs, h_n1, h_n2] at hinn
      have hsum_le : Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t,
            ((S n).eval j s ω + θ j (s, ω)) ^ 2 ∂timeMeasure) ≤
          Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) +
          2 * Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure) := by
        have htri_l2 := norm_add_le (hd_lp.toLp _) ((2 : ℝ) • hθ_lp.toLp _)
        have h_lhs : ‖hd_lp.toLp _ + (2 : ℝ) • hθ_lp.toLp _‖ =
            Real.sqrt
              (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω + θ j (s, ω)) ^ 2 ∂timeMeasure) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hd_lp.toLp _) ((2 : ℝ) • hθ_lp.toLp _), hd_lp.coeFn_toLp,
            Lp.coeFn_smul (2 : ℝ) (hθ_lp.toLp _), hθ_lp.coeFn_toLp] with s ha h1 hs h2
          rw [ha, Pi.add_apply, h1, hs, Pi.smul_apply, h2]
          simp only [Pi.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
        have h_n1 : ‖hd_lp.toLp _‖ =
            Real.sqrt
              (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hd_lp.coeFn_toLp] with s h1
          rw [h1]; simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring
        have h_n2 : ‖(2 : ℝ) • hθ_lp.toLp _‖ =
            2 * Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hθ_lp.coeFn_toLp] with s h1
          rw [h1]; simp only [RCLike.inner_apply, conj_trivial]; ring
        rwa [h_lhs, h_n1, h_n2] at htri_l2
      calc |∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω) ^ 2 ∂timeMeasure -
              ∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure|
          = |∫ s in Ioc (0 : ℝ≥0) t, (((S n).eval j s ω) ^ 2 - (θ j (s, ω)) ^ 2) ∂timeMeasure| := by
            rw [← integral_sub hSn_lp.integrable_sq hθω]
        _ ≤ ∫ s in Ioc (0 : ℝ≥0) t, |((S n).eval j s ω) ^ 2 - (θ j (s, ω)) ^ 2| ∂timeMeasure :=
            abs_integral_le_integral_abs
        _ = ∫ s in Ioc (0 : ℝ≥0) t,
              |(S n).eval j s ω - θ j (s, ω)| * |(S n).eval j s ω + θ j (s, ω)| ∂timeMeasure :=
            setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              rw [← abs_mul]; congr 1; ring
        _ ≤ Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) *
            Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω + θ j (s, ω)) ^ 2 ∂timeMeasure) :=
            hcs
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
    have hlim_rhs : Tendsto (fun n ↦
        Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) *
          (Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure) +
            2 * Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure)))
        atTop (𝓝 0) := by
      have hs0 : Tendsto (fun n ↦
          Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((S n).eval j s ω - θ j (s, ω)) ^ 2 ∂timeMeasure))
          atTop (𝓝 0) := by
        have h0 := (Real.continuous_sqrt.tendsto 0).comp htend0
        rw [Real.sqrt_zero] at h0; exact h0
      simpa using hs0.mul (hs0.add tendsto_const_nhds)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      simpa [Real.norm_eq_abs] using hbd n) hlim_rhs
  -- Combine coordinates and apply `Real.continuous_exp`
  filter_upwards [ae_all_iff.mpr h_ito_ae, ae_all_iff.mpr h_drift_ae] with ω hi hd
  have h1 : Tendsto (fun n ↦ ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ t then
      ∑ j : Fin m, (S n).coeff k ω j *
        (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0)
      atTop (𝓝 (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θ j) t ω)) := by
    refine (tendsto_finsetSum Finset.univ fun j _ ↦ hi j).congr fun n ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have h2 : Tendsto (fun n ↦ ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ t then
      (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
        ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 else 0)
      atTop (𝓝 (∑ j : Fin m, ∫ s in Ioc (0 : ℝ≥0) t, (θ j (s, ω)) ^ 2 ∂timeMeasure)) := by
    refine (tendsto_finsetSum Finset.univ fun j _ ↦ hd j).congr fun n ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [Finset.mul_sum]
  have h_goal := (Real.continuous_exp.tendsto _).comp
    (h1.sub ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h2))
  unfold doleansDadeExp; simp only [min_eq_left ht]
  exact h_goal

/-- Any strongly predictable process restricted to `Iic b` is jointly `ℬ(ℝ≥0) × ℱ b`-measurable,
so its time integral over `Ioc a b` is `ℱ b`-measurable. -/
theorem stronglyMeasurable_integral_Ioc_of_predictable
    {a b : ℝ≥0} {w : ℝ≥0 → Ω → ℝ} (hw : IsStronglyPredictable ℱ w) :
    StronglyMeasurable[ℱ b] (fun ω ↦ ∫ s in Ioc a b, w s ω ∂timeMeasure) := by
  let _ : MeasurableSpace Ω := ℱ b
  have h_sub := hw.measurable
  -- Direct generator induction on `ℱ.predictable`
  have h_gen : ∀ S, MeasurableSet[ℱ.predictable] S →
      MeasurableSet (S ∩ (Iic b ×ˢ (Set.univ : Set Ω))) := by
    intro S hS
    induction S, hS using MeasurableSpace.generateFrom_induction with
    | hC T hT =>
      rcases hT with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
      · exact (measurableSet_singleton ⊥ |>.prod (ℱ.mono bot_le A hA)).inter
          (measurableSet_Iic.prod MeasurableSet.univ)
      · by_cases hi : i < b
        · have heq : (Ioi i ×ˢ A) ∩ (Iic b ×ˢ Set.univ) = Ioc i b ×ˢ A := by
            ext ⟨t, ω⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Iic,
              Set.mem_univ, and_true, Set.mem_Ioc]; tauto
          rw [heq]; exact measurableSet_Ioc.prod (ℱ.mono hi.le A hA)
        · have heq : (Ioi i ×ˢ A) ∩ (Iic b ×ˢ Set.univ) = ∅ := by
            ext ⟨t, ω⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Iic,
              Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨ht1, _⟩, ht2⟩; exact not_lt.mpr (ht2.trans (not_lt.mp hi)) ht1
          rw [heq]; exact MeasurableSet.empty
    | empty => simp
    | compl T _ hT =>
      have heq : Tᶜ ∩ (Iic b ×ˢ Set.univ) =
          (Iic b ×ˢ Set.univ) \ (T ∩ (Iic b ×ˢ Set.univ)) := by ext z; simp [and_comm]
      rw [heq]; exact (measurableSet_Iic.prod MeasurableSet.univ).diff hT
    | iUnion f _ hf =>
      rw [Set.iUnion_inter]; exact MeasurableSet.iUnion hf
  let g : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (Iic b ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry w) (t, ω)
  have hg_m : Measurable (Function.uncurry g) := by
    intro U hU
    by_cases h0 : (0 : ℝ) ∈ U
    · have hpre : (Function.uncurry g) ⁻¹' U = (Iic b ×ˢ Set.univ)ᶜ ∪
          ((Function.uncurry w) ⁻¹' U ∩ (Iic b ×ˢ Set.univ)) := by
        ext ⟨t, ω⟩
        by_cases ht : t ≤ b
        · simp [g, ht]
        · simp [g, ht, h0]
      rw [hpre]
      exact (measurableSet_Iic.prod MeasurableSet.univ).compl.union
        (h_gen _ (h_sub hU))
    · have hpre : (Function.uncurry g) ⁻¹' U =
          (Function.uncurry w) ⁻¹' U ∩ (Iic b ×ˢ Set.univ) := by
        ext ⟨t, ω⟩
        by_cases ht : t ≤ b
        · simp [g, ht]
        · simp [g, ht, h0]
      rw [hpre]; exact h_gen _ (h_sub hU)
  have h_eq : (fun ω ↦ ∫ s in Ioc a b, g s ω ∂timeMeasure) =
      fun ω ↦ ∫ s in Ioc a b, w s ω ∂timeMeasure :=
    funext fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [g, hs.2]
  exact h_eq ▸ hg_m.stronglyMeasurable.integral_prod_left (μ := timeMeasure.restrict (Ioc a b))

/-- Complex conditional-expectation pull-out: if `past` is `𝒢`-strongly measurable and `curr` has
set integral `μ.real B` on every `B ∈ 𝒢`, then `∫ past * curr = ∫ past`. -/
lemma integral_mul_eq_of_setIntegral_one
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {past curr : Ω → ℂ} (hpast_sm : StronglyMeasurable[𝒢] past)
    (hpast_int : Integrable past μ) (hcurr_int : Integrable curr μ)
    (hprod_int : Integrable (fun ω ↦ past ω * curr ω) μ)
    (hcurr_one : ∀ B, MeasurableSet[𝒢] B → ∫ ω in B, curr ω ∂μ = ((μ.real B : ℝ) : ℂ)) :
    ∫ ω, past ω * curr ω ∂μ = ∫ ω, past ω ∂μ := by
  let _ : MeasurableSpace Ω := mΩ
  have hce_re : μ[fun ω ↦ (curr ω).re | 𝒢] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢
      (Complex.reCLM.integrable_comp hcurr_int)
      (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro B hB _
    have h1 := congrArg Complex.re (hcurr_one B hB)
    rw [Complex.ofReal_re] at h1
    have h2 : (∫ ω in B, curr ω ∂μ).re = ∫ ω in B, (curr ω).re ∂μ := by
      rw [← Complex.reCLM_apply]
      exact (Complex.reCLM.integral_comp_comm hcurr_int.integrableOn).symm
    exact (h2.symm.trans (h1.trans (show μ.real B = ∫ _ in B, (1 : ℝ) ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_one]))).symm
  have hce_im : μ[fun ω ↦ (curr ω).im | 𝒢] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢
      (Complex.imCLM.integrable_comp hcurr_int)
      (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro B hB _
    have h1 := congrArg Complex.im (hcurr_one B hB)
    rw [Complex.ofReal_im] at h1
    have h2 : (∫ ω in B, curr ω ∂μ).im = ∫ ω in B, (curr ω).im ∂μ := by
      rw [← Complex.imCLM_apply]
      exact (Complex.imCLM.integral_comp_comm hcurr_int.integrableOn).symm
    exact (h2.symm.trans (h1.trans (show (0 : ℝ) = ∫ _ in B, (0 : ℝ) ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_zero]))).symm
  have hpr_sm : StronglyMeasurable[𝒢] (fun ω ↦ (past ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hpast_sm
  have hpi_sm : StronglyMeasurable[𝒢] (fun ω ↦ (past ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hpast_sm
  have hcr_sm := Complex.continuous_re.comp_aestronglyMeasurable hcurr_int.aestronglyMeasurable
  have hci_sm := Complex.continuous_im.comp_aestronglyMeasurable hcurr_int.aestronglyMeasurable
  have hi_rr : Integrable (fun ω ↦ (past ω).re * (curr ω).re) μ :=
    hprod_int.norm.mono' ((hpr_sm.mono h𝒢).aestronglyMeasurable.mul hcr_sm)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, norm_mul]
        exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
          (abs_nonneg _) (norm_nonneg _))
  have hi_ii : Integrable (fun ω ↦ (past ω).im * (curr ω).im) μ :=
    hprod_int.norm.mono' ((hpi_sm.mono h𝒢).aestronglyMeasurable.mul hci_sm)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, norm_mul]
        exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
          (abs_nonneg _) (norm_nonneg _))
  have hi_ri : Integrable (fun ω ↦ (past ω).re * (curr ω).im) μ :=
    hprod_int.norm.mono' ((hpr_sm.mono h𝒢).aestronglyMeasurable.mul hci_sm)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, norm_mul]
        exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
          (abs_nonneg _) (norm_nonneg _))
  have hi_ir : Integrable (fun ω ↦ (past ω).im * (curr ω).re) μ :=
    hprod_int.norm.mono' ((hpi_sm.mono h𝒢).aestronglyMeasurable.mul hcr_sm)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, norm_mul]
        exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
          (abs_nonneg _) (norm_nonneg _))
  apply Complex.ext
  · have h1 : (∫ ω, past ω * curr ω ∂μ).re =
        ∫ ω, ((past ω).re * (curr ω).re - (past ω).im * (curr ω).im) ∂μ := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hprod_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_re _ _)
    have hp_rr : ∫ ω, μ[fun ω ↦ (past ω).re * (curr ω).re | 𝒢] ω ∂μ =
        ∫ ω, (past ω).re ∂μ := by
      have hp := condExp_mul_of_stronglyMeasurable_left (m := 𝒢) hpr_sm
        (show Integrable ((fun ω ↦ (past ω).re) * fun ω ↦ (curr ω).re) μ from hi_rr)
        (Complex.reCLM.integrable_comp hcurr_int)
      exact (integral_congr_ae hp).trans
        (integral_congr_ae (hce_re.mono fun ω hω ↦ by simp [hω]))
    have hp_ii : ∫ ω, μ[fun ω ↦ (past ω).im * (curr ω).im | 𝒢] ω ∂μ = 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left (m := 𝒢) hpi_sm
        (show Integrable ((fun ω ↦ (past ω).im) * fun ω ↦ (curr ω).im) μ from hi_ii)
        (Complex.imCLM.integrable_comp hcurr_int)
      have hz : ∫ ω, ((past ω).im * μ[fun ω ↦ (curr ω).im | 𝒢] ω) ∂μ = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hce_im.mono fun ω hω ↦ by simp [hω])]
        simp
      exact (integral_congr_ae hp).trans hz
    rw [h1, integral_sub hi_rr hi_ii,
      ← integral_condExp h𝒢 (f := fun ω ↦ (past ω).re * (curr ω).re),
      ← integral_condExp h𝒢 (f := fun ω ↦ (past ω).im * (curr ω).im),
      hp_rr, hp_ii, sub_zero, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hpast_int]; rfl
  · have h1 : (∫ ω, past ω * curr ω ∂μ).im =
        ∫ ω, ((past ω).re * (curr ω).im + (past ω).im * (curr ω).re) ∂μ := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hprod_int]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ Complex.mul_im _ _)
    have hp_ri : ∫ ω, μ[fun ω ↦ (past ω).re * (curr ω).im | 𝒢] ω ∂μ = 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left (m := 𝒢) hpr_sm
        (show Integrable ((fun ω ↦ (past ω).re) * fun ω ↦ (curr ω).im) μ from hi_ri)
        (Complex.imCLM.integrable_comp hcurr_int)
      have hz : ∫ ω, ((past ω).re * μ[fun ω ↦ (curr ω).im | 𝒢] ω) ∂μ = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hce_im.mono fun ω hω ↦ by simp [hω])]
        simp
      exact (integral_congr_ae hp).trans hz
    have hp_ir : ∫ ω, μ[fun ω ↦ (past ω).im * (curr ω).re | 𝒢] ω ∂μ =
        ∫ ω, (past ω).im ∂μ := by
      have hp := condExp_mul_of_stronglyMeasurable_left (m := 𝒢) hpi_sm
        (show Integrable ((fun ω ↦ (past ω).im) * fun ω ↦ (curr ω).re) μ from hi_ir)
        (Complex.reCLM.integrable_comp hcurr_int)
      exact (integral_congr_ae hp).trans
        (integral_congr_ae (hce_re.mono fun ω hω ↦ by simp [hω]))
    rw [h1, integral_add hi_ri hi_ir,
      ← integral_condExp h𝒢 (f := fun ω ↦ (past ω).re * (curr ω).im),
      ← integral_condExp h𝒢 (f := fun ω ↦ (past ω).im * (curr ω).re),
      hp_ri, hp_ir, zero_add, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hpast_int]; rfl

/-- **Multidimensional Doléans–Dade exponential martingale theorem (`16.08`):**
For any `m`-dimensional independent filtered Brownian system `(W, ℱ, μ)`, any finite horizon `T`,
and any uniformly bounded strongly predictable vector process `θ : Fin m → PredictableL2 μ ℱ T`
with `∑_j (θ_j(s, ω))² ≤ M²` a.e., the stochastic exponential `Z^θ` is a true `L²`-bounded
martingale with `𝔼[Z^θ_T] = 1` and `𝔼[(Z^θ_T)²] ≤ exp(M² T)`.

Adapted from [karatzasshreve1991]: differs from the scalar continuous-local-martingale Novikov
criterion by treating arbitrary dimension `m : ℕ` with a uniformly bounded predictable integrand
`θ` via radial `clampBall` step approximation and uniform `L²` integrability. -/
@[main_result, cite karatzasshreve1991 "Doléans–Dade exponential martingale" (relation := adapted)]
theorem multidim_doleans_dade_martingale (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) {M : ℝ} (hM : 0 ≤ M)
    (hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∑ j : Fin m, (θ j z) ^ 2 ≤ M ^ 2) :
    Integrable (doleansDadeExp hW T θ T) μ ∧
    ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 ∧
    (Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ 2) μ ∧
      ∫ ω, (doleansDadeExp hW T θ T ω) ^ 2 ∂μ ≤ Real.exp (M ^ 2 * (T : ℝ))) ∧
    ∀ {t : ℝ≥0}, t ≤ T → ∀ {A : Set Ω}, MeasurableSet[ℱ t] A →
      ∫ ω in A, doleansDadeExp hW T θ T ω ∂μ = ∫ ω in A, doleansDadeExp hW T θ t ω ∂μ := by
  have hZ_sm (t : ℝ≥0) : StronglyMeasurable (doleansDadeExp hW T θ t) := by
    unfold doleansDadeExp
    refine Real.continuous_exp.comp_stronglyMeasurable ?_
    refine (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_).sub
      (stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_))
    · exact ((itoContinuousMod_isStronglyPredictable (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (θ j)).stronglyAdapted (min t T)).mono (ℱ.le _)
    · exact (((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod).pow 2).integral_prod_left
  have hstep_mart (t : ℝ≥0) (ht : t ≤ T) :
      Integrable (doleansDadeExp hW T θ T) μ ∧
      (Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ 2) μ ∧
        ∫ ω, (doleansDadeExp hW T θ T ω) ^ 2 ∂μ ≤ Real.exp (M ^ 2 * (T : ℝ))) ∧
      ∀ {A : Set Ω}, MeasurableSet[ℱ t] A →
        ∫ ω in A, doleansDadeExp hW T θ T ω ∂μ = ∫ ω in A, doleansDadeExp hW T θ t ω ∂μ := by
    obtain ⟨S, hSb, hSE, _, _, h_ae_t⟩ :=
      exists_girsanov_step_seq hW T θ hM hθ_bd {t} (fun e he ↦ by
        rw [Finset.mem_singleton.mp he]; exact ht)
    have hmem_T (n : ℕ) : T ∈ Set.range (S n).grid := ⟨Fin.last _, (S n).grid_last⟩
    have hmem_t (n : ℕ) : t ∈ Set.range (S n).grid := hSE n t (Finset.mem_singleton_self t)
    let Z_n (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
      Real.exp ((∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ s then
        ∑ j : Fin m, (S n).coeff k ω j *
          (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0) -
        (1 / 2 : ℝ) * ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ s then
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
            ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 else 0)
    have hZ_n_sm (s : ℝ≥0) (n : ℕ) : StronglyMeasurable (Z_n s n) := by
      refine Real.continuous_exp.comp_stronglyMeasurable ?_
      refine ((Finset.measurable_sum _ fun k _ ↦ by
        split_ifs
        · exact Finset.measurable_sum _ fun j _ ↦
            (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).mul
              ((hW.measurable j ((S n).grid k.succ)).sub
                (hW.measurable j ((S n).grid k.castSucc)))
        · exact measurable_const).sub
        (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
          split_ifs
          · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
              (((S n).coeff_meas k j).mono (ℱ.le _) le_rfl).pow_const 2)
          · exact measurable_const))).stronglyMeasurable
    have hZn_l2_of (s : ℝ≥0) (hs : s ≤ T) (hmem_s : ∀ n, s ∈ Set.range (S n).grid) (n : ℕ) :
        Integrable (fun ω ↦ (Z_n s n ω) ^ 2) μ ∧
        ∫ ω, (Z_n s n ω) ^ 2 ∂μ ≤ Real.exp (M ^ 2 * (T : ℝ)) := by
      let c2 (k : Fin (S n).steps) (ω : Ω) (j : Fin m) : ℂ :=
        if (S n).grid k.succ ≤ s then ((2 * (S n).coeff k ω j : ℝ) : ℂ) else 0
      have h := (S n).setIntegral_cexp_eq hW c2
        (fun k j ↦ by
          dsimp only [c2]; split_ifs
          · exact Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul ((S n).coeff_meas k j))
          · exact measurable_const)
        (show 0 ≤ 2 * M by linarith) le_rfl
        (fun k ω ↦ by
          dsimp only [c2]; split_ifs
          · simp only [Complex.ofReal_re]
            calc ∑ j : Fin m, (2 * (S n).coeff k ω j) ^ 2
                = 4 * ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ 4 * M ^ 2 := mul_le_mul_of_nonneg_left
                  (by rw [← hSb n]; exact (S n).coeff_bound k ω) (by norm_num)
              _ = (2 * M) ^ 2 := by ring
          · simp only [Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              Finset.sum_const_zero]
            positivity)
        (fun k ω ↦ by dsimp only [c2]; split_ifs <;> simp)
        0 (Nat.zero_le _) MeasurableSet.univ
      let W_n (ω : Ω) : ℝ :=
        Real.exp ((∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ s then
          ∑ j : Fin m, (2 * (S n).coeff k ω j) *
            (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0) -
          (1 / 2 : ℝ) * ∑ k : Fin (S n).steps, if (S n).grid k.succ ≤ s then
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              ∑ j : Fin m, (2 * (S n).coeff k ω j) ^ 2 else 0)
      have hW_i : Integrable W_n μ := by
        have heq : (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps, if 0 ≤ k.val then
            (∑ j : Fin m, c2 k ω j *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                (∑ j : Fin m, (c2 k ω j) ^ 2) / 2
            else 0)) = fun ω ↦ (W_n ω : ℂ) := by
          ext ω; rw [Complex.ofReal_exp]; congr 1
          dsimp only [W_n, c2]
          simp only [Nat.zero_le, ite_true, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
            Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
          congr 1
          · refine Finset.sum_congr rfl fun (k : Fin (S n).steps) _ ↦ by
              by_cases hle : (S n).grid k.succ ≤ s <;> simp [hle]
          · refine Finset.sum_congr rfl fun (k : Fin (S n).steps) _ ↦ by
              by_cases hle : (S n).grid k.succ ≤ s
              · simp only [hle, ite_true]; push_cast; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              · simp [hle]
        rw [setIntegral_univ, heq, probReal_univ] at h
        by_contra hni
        have hnic : ¬ Integrable (fun ω ↦ (W_n ω : ℂ)) μ := fun hi ↦
          hni (by simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hi)
        rw [integral_undef hnic] at h; norm_num at h
      have hW_one : ∫ ω, W_n ω ∂μ = 1 := by
        have heq : (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps, if 0 ≤ k.val then
            (∑ j : Fin m, c2 k ω j *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                (∑ j : Fin m, (c2 k ω j) ^ 2) / 2
            else 0)) = fun ω ↦ (W_n ω : ℂ) := by
          ext ω; rw [Complex.ofReal_exp]; congr 1
          dsimp only [W_n, c2]
          simp only [Nat.zero_le, ite_true, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
            Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
          congr 1
          · refine Finset.sum_congr rfl fun (k : Fin (S n).steps) _ ↦ by
              by_cases hle : (S n).grid k.succ ≤ s <;> simp [hle]
          · refine Finset.sum_congr rfl fun (k : Fin (S n).steps) _ ↦ by
              by_cases hle : (S n).grid k.succ ≤ s
              · simp only [hle, ite_true]; push_cast; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              · simp [hle]
        rw [setIntegral_univ, heq, probReal_univ] at h
        have h_ofR : ∫ ω, (W_n ω : ℂ) ∂μ = ((∫ ω, W_n ω ∂μ : ℝ) : ℂ) := by
          rw [← Complex.ofRealCLM_apply]; exact Complex.ofRealCLM.integral_comp_comm hW_i
        rw [h_ofR] at h; exact_mod_cast h
      have h_pt (ω : Ω) : (Z_n s n ω) ^ 2 ≤ Real.exp (M ^ 2 * (T : ℝ)) * W_n ω := by
        dsimp only [Z_n, W_n]; rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have htel : ∑ k : Fin (S n).steps, (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) =
            (T : ℝ) := by
          have : ∀ j : ℕ, (hj : j ≤ (S n).steps) →
              ∑ k ∈ Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < j),
                (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) =
              ((S n).grid ⟨j, by omega⟩ : ℝ) := by
            intro j hj; induction j with
            | zero => simp [(S n).grid_zero]
            | succ d ih =>
              let idx : Fin (S n).steps := ⟨d, hj⟩
              have hf : Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < d + 1) =
                  insert idx (Finset.univ.filter (fun k : Fin (S n).steps ↦ k.val < d)) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                exact ⟨fun hk ↦ if h : k.val = d then Or.inl (Fin.ext h) else Or.inr (by omega),
                  fun h ↦ by
                    rcases h with rfl | hk
                    · change d < d + 1; omega
                    · omega⟩
              rw [hf, Finset.sum_insert (by simp [idx]), ih (by omega),
                NNReal.coe_sub ((S n).grid_mono idx.castSucc_le_succ)]
              change ((S n).grid ⟨d + 1, _⟩ : ℝ) - ((S n).grid ⟨d, _⟩ : ℝ) +
                ((S n).grid ⟨d, _⟩ : ℝ) = _; ring
          have hfull := this (S n).steps le_rfl
          have hlast_eq : (⟨(S n).steps, by omega⟩ : Fin ((S n).steps + 1)) =
              Fin.last (S n).steps := rfl
          rw [hlast_eq, (S n).grid_last] at hfull
          simpa [Fin.is_lt] using hfull
        have hsum_bd : ∑ k : Fin (S n).steps, (if (S n).grid k.succ ≤ s then
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 else 0) ≤ M ^ 2 * (T : ℝ) := by
          calc _ ≤ ∑ k : Fin (S n).steps,
                (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) * M ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ by
                  split_ifs
                  · exact mul_le_mul_of_nonneg_left
                      (by rw [← hSb n]; exact (S n).coeff_bound k ω) (NNReal.coe_nonneg _)
                  · positivity
            _ = M ^ 2 * (T : ℝ) := by rw [← Finset.sum_mul, htel, mul_comm]
        have h1 : ∑ k : Fin (S n).steps, (if (S n).grid k.succ ≤ s then
            ∑ j : Fin m, (2 * (S n).coeff k ω j) *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0) =
            2 * ∑ k : Fin (S n).steps, (if (S n).grid k.succ ≤ s then
              ∑ j : Fin m, (S n).coeff k ω j *
                (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · simp
        have h2 : ∑ k : Fin (S n).steps, (if (S n).grid k.succ ≤ s then
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              ∑ j : Fin m, (2 * (S n).coeff k ω j) ^ 2 else 0) =
            4 * ∑ k : Fin (S n).steps, (if (S n).grid k.succ ≤ s then
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
                ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · have h4 : ∑ j : Fin m, (2 * (S n).coeff k ω j) ^ 2 =
                4 * ∑ j : Fin m, ((S n).coeff k ω j) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [h4]; ring
          · simp
        rw [h1, h2]; linarith
      have hZ_i : Integrable (fun ω ↦ (Z_n s n ω) ^ 2) μ :=
        (hW_i.const_mul (Real.exp (M ^ 2 * (T : ℝ)))).mono'
          ((hZ_n_sm s n).pow 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_pt ω)
      refine ⟨hZ_i, ?_⟩
      calc ∫ ω, (Z_n s n ω) ^ 2 ∂μ
          ≤ ∫ ω, Real.exp (M ^ 2 * (T : ℝ)) * W_n ω ∂μ :=
            integral_mono hZ_i (hW_i.const_mul _) h_pt
        _ = Real.exp (M ^ 2 * (T : ℝ)) := by rw [integral_const_mul, hW_one, mul_one]
    have h_L1_T := tendsto_integral_norm_sub_of_l2_bound (Real.exp_pos _).le
      (f := fun n ω ↦ (Z_n T n ω : ℂ)) (g := fun ω ↦ (doleansDadeExp hW T θ T ω : ℂ))
      (fun n ↦
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hZ_n_sm T n)).aestronglyMeasurable)
      (Complex.continuous_ofReal.comp_stronglyMeasurable (hZ_sm T)).aestronglyMeasurable
      (fun n ↦ (hZn_l2_of T le_rfl hmem_T n).1.congr (ae_of_all _ fun ω ↦ by
        simp [Complex.norm_real]))
      (fun n ↦ by simpa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        using (hZn_l2_of T le_rfl hmem_T n).2)
      ((h_ae_t T le_rfl hmem_T).mono fun ω hω ↦ (Complex.continuous_ofReal.tendsto _).comp hω)
    have h_L1_t := tendsto_integral_norm_sub_of_l2_bound (Real.exp_pos _).le
      (f := fun n ω ↦ (Z_n t n ω : ℂ)) (g := fun ω ↦ (doleansDadeExp hW T θ t ω : ℂ))
      (fun n ↦
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hZ_n_sm t n)).aestronglyMeasurable)
      (Complex.continuous_ofReal.comp_stronglyMeasurable (hZ_sm t)).aestronglyMeasurable
      (fun n ↦ (hZn_l2_of t ht hmem_t n).1.congr (ae_of_all _ fun ω ↦ by
        simp [Complex.norm_real]))
      (fun n ↦ by simpa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        using (hZn_l2_of t ht hmem_t n).2)
      ((h_ae_t t ht hmem_t).mono fun ω hω ↦ (Complex.continuous_ofReal.tendsto _).comp hω)
    have hZ_int_T : Integrable (doleansDadeExp hW T θ T) μ :=
      (Complex.reCLM.integrable_comp h_L1_T.1).congr (ae_of_all _ fun _ ↦ rfl)
    have hZ_int_t : Integrable (doleansDadeExp hW T θ t) μ :=
      (Complex.reCLM.integrable_comp h_L1_t.1).congr (ae_of_all _ fun _ ↦ rfl)
    have hZ_l2_T : Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ 2) μ ∧
        ∫ ω, (doleansDadeExp hW T θ T ω) ^ 2 ∂μ ≤ Real.exp (M ^ 2 * (T : ℝ)) :=
      ⟨h_L1_T.2.1.congr (ae_of_all _ fun ω ↦ by
          simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]),
       by simpa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using h_L1_T.2.2.1⟩
    refine ⟨hZ_int_T, hZ_l2_T, fun {A} hA ↦ ?_⟩
    have hA0 : MeasurableSet A := ℱ.le t A hA
    have h_step_eq (n : ℕ) : ∫ ω in A, Z_n T n ω ∂μ = ∫ ω in A, Z_n t n ω ∂μ := by
      obtain ⟨K, hK⟩ := hmem_t n
      have h := (S n).setIntegral_cexp_eq hW (fun k ω j ↦ ((S n).coeff k ω j : ℂ))
        (fun k j ↦ Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j))
        hM le_rfl (fun k ω ↦ by simpa [hSb n] using (S n).coeff_bound k ω)
        (fun _ _ ↦ by simp) K.val (Nat.le_of_lt_succ K.isLt) (hK.symm ▸ hA)
      -- Pull `Z_n t n` out of `∫ in A, Z_n t n * tail_n` via `condExp`
      have h_Z_split (ω : Ω) : Z_n T n ω = Z_n t n ω *
          Real.exp (∑ k : Fin (S n).steps, if K.val ≤ k.val then
            (∑ j : Fin m, (S n).coeff k ω j *
              (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)) -
            (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
              (∑ j : Fin m, ((S n).coeff k ω j) ^ 2) / 2 else 0) := by
        dsimp only [Z_n]; rw [← Real.exp_add]; congr 1
        have hT_le (k : Fin (S n).steps) : (S n).grid k.succ ≤ T :=
          calc (S n).grid k.succ ≤ (S n).grid (Fin.last _) := (S n).grid_mono (Fin.le_last _)
            _ = T := (S n).grid_last
        simp_rw [ite_eq_left (hT_le _)]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : k.val < K.val
        · have hle : (S n).grid k.succ ≤ t :=
            hK ▸ (S n).grid_mono (show k.val + 1 ≤ K.val by omega)
          simp only [hle, ite_true, not_le.mpr hlt, ite_false]; ring
        · have hge : K.val ≤ k.val := Nat.le_of_not_lt hlt
          by_cases hle : (S n).grid k.succ ≤ t
          · have he1 : (S n).grid k.succ = t :=
              le_antisymm hle (hK ▸ (S n).grid_mono (show K.val ≤ k.val + 1 by omega))
            have he2 : (S n).grid k.castSucc = t :=
              le_antisymm (((S n).grid_mono k.castSucc_le_succ).trans hle)
                (hK ▸ (S n).grid_mono hge)
            simp only [ite_true, hge, he1, he2, sub_self, tsub_self]; simp
          · simp only [hle, ite_false, hge, ite_true]; ring
      let past (ω : Ω) : ℝ := A.indicator (Z_n t n) ω
      let curr (ω : Ω) : ℝ :=
        Real.exp (∑ k : Fin (S n).steps, if K.val ≤ k.val then
          (∑ j : Fin m, (S n).coeff k ω j *
            (W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω)) -
          (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℝ) *
            (∑ j : Fin m, ((S n).coeff k ω j) ^ 2) / 2 else 0)
      have hpast_sm : StronglyMeasurable[ℱ ((S n).grid K)] past := by
        rw [hK]
        refine (Real.continuous_exp.comp_stronglyMeasurable ?_).indicator hA
        refine ((Finset.measurable_sum _ fun k _ ↦ by
          split_ifs with hle
          · exact Finset.measurable_sum _ fun j _ ↦
              (((S n).coeff_meas k j).mono
                (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle)) le_rfl).mul
                ((((hW.brownian j).stronglyAdapted ((S n).grid k.succ)).mono
                    (ℱ.mono hle)).measurable.sub
                  (((hW.brownian j).stronglyAdapted ((S n).grid k.castSucc)).mono
                    (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle))).measurable)
          · exact measurable_const).sub
          (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by
            split_ifs with hle
            · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
                (((S n).coeff_meas k j).mono
                  (ℱ.mono (((S n).grid_mono k.castSucc_le_succ).trans hle)) le_rfl).pow_const 2)
            · exact measurable_const))).stronglyMeasurable
      have hcurr_i : Integrable curr μ := by
        have h1 := (S n).setIntegral_cexp_eq hW (fun k ω j ↦ ((S n).coeff k ω j : ℂ))
          (fun k j ↦ Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j))
          hM le_rfl (fun k ω ↦ by simpa [hSb n] using (S n).coeff_bound k ω)
          (fun _ _ ↦ by simp) K.val (Nat.le_of_lt_succ K.isLt) MeasurableSet.univ
        have heq : (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps, if K.val ≤ k.val then
            (∑ j : Fin m, ((S n).coeff k ω j : ℂ) *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                (∑ j : Fin m, ((S n).coeff k ω j : ℂ) ^ 2) / 2 else 0)) =
            fun ω ↦ (curr ω : ℂ) := by
          ext ω; rw [Complex.ofReal_exp]; congr 1
          push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        rw [setIntegral_univ, heq, probReal_univ] at h1
        by_contra hni
        have hnic : ¬ Integrable (fun ω ↦ (curr ω : ℂ)) μ := fun h ↦
          hni (by simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp h)
        rw [integral_undef hnic] at h1; norm_num at h1
      have hcurr_ce : μ[curr | ℱ ((S n).grid K)] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _) hcurr_i
          (fun _ _ _ ↦ integrableOn_const (by simp)) ?_
          stronglyMeasurable_const.aestronglyMeasurable).symm
        intro B hB _
        have hb := (S n).setIntegral_cexp_eq hW (fun k ω j ↦ ((S n).coeff k ω j : ℂ))
          (fun k j ↦ Complex.continuous_ofReal.measurable.comp ((S n).coeff_meas k j))
          hM le_rfl (fun k ω ↦ by simpa [hSb n] using (S n).coeff_bound k ω)
          (fun _ _ ↦ by simp) K.val (Nat.le_of_lt_succ K.isLt) hB
        have heq : (fun ω ↦ Complex.exp (∑ k : Fin (S n).steps, if K.val ≤ k.val then
            (∑ j : Fin m, ((S n).coeff k ω j : ℂ) *
              ((W j ((S n).grid k.succ) ω - W j ((S n).grid k.castSucc) ω : ℝ) : ℂ)) -
              (((S n).grid k.succ - (S n).grid k.castSucc : ℝ≥0) : ℂ) *
                (∑ j : Fin m, ((S n).coeff k ω j : ℂ) ^ 2) / 2 else 0)) =
            fun ω ↦ (curr ω : ℂ) := by
          ext ω; rw [Complex.ofReal_exp]; congr 1
          push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        rw [heq] at hb
        have h_ofR : ∫ ω in B, (curr ω : ℂ) ∂μ = ((∫ ω in B, curr ω ∂μ : ℝ) : ℂ) := by
          rw [← Complex.ofRealCLM_apply]
          exact Complex.ofRealCLM.integral_comp_comm hcurr_i.integrableOn
        rw [h_ofR] at hb
        rw [setIntegral_const, smul_eq_mul, mul_one]; exact_mod_cast hb.symm
      have hprod_i : Integrable (fun ω ↦ past ω * curr ω) μ := by
        have h1 : Integrable (Z_n T n) μ :=
          ((hZn_l2_of T le_rfl hmem_T n).1.add (integrable_const (1 : ℝ))).mono'
            (hZ_n_sm T n).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              change Z_n T n ω ≤ (Z_n T n ω) ^ 2 + 1
              nlinarith [sq_nonneg (Z_n T n ω - 1)])
        exact (h1.indicator hA0).congr (ae_of_all _ fun ω ↦ by
          by_cases hω : ω ∈ A
          · simp only [past, Set.indicator_of_mem hω, h_Z_split ω]; rfl
          · simp only [past, Set.indicator_of_notMem hω, zero_mul])
      calc ∫ ω in A, Z_n T n ω ∂μ
          = ∫ ω, past ω * curr ω ∂μ := by
              rw [← integral_indicator hA0]
              exact integral_congr_ae (ae_of_all _ fun ω ↦ by
                by_cases hω : ω ∈ A
                · simp only [past, Set.indicator_of_mem hω, h_Z_split ω]; rfl
                · simp only [past, Set.indicator_of_notMem hω, zero_mul])
        _ = ∫ ω, μ[past * curr | ℱ ((S n).grid K)] ω ∂μ := (integral_condExp (ℱ.le _)).symm
        _ = ∫ ω, past ω * μ[curr | ℱ ((S n).grid K)] ω ∂μ :=
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hpast_sm hprod_i hcurr_i)
        _ = ∫ ω, past ω ∂μ := integral_congr_ae (hcurr_ce.mono fun ω hω ↦ by simp [hω])
        _ = ∫ ω in A, Z_n t n ω ∂μ := integral_indicator hA0
    have ht_T : Tendsto (fun n ↦ ∫ ω in A, Z_n T n ω ∂μ) atTop
        (𝓝 (∫ ω in A, doleansDadeExp hW T θ T ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hZni (n : ℕ) : Integrable (Z_n T n) μ :=
        ((hZn_l2_of T le_rfl hmem_T n).1.add (integrable_const (1 : ℝ))).mono'
          (hZ_n_sm T n).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Z_n T n ω - 1)])
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_L1_T.2.2.2
      rw [Real.norm_eq_abs, ← integral_sub (hZni n).integrableOn hZ_int_T.integrableOn]
      refine abs_integral_le_integral_abs.trans ?_
      refine (setIntegral_mono_set ((hZni n).sub hZ_int_T).abs.integrableOn
        (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall (Set.subset_univ A))).trans ?_
      rw [setIntegral_univ]
      exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦ by
        change |Z_n T n ω - doleansDadeExp hW T θ T ω| =
          ‖(Z_n T n ω : ℂ) - (doleansDadeExp hW T θ T ω : ℂ)‖
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]))
    have ht_t : Tendsto (fun n ↦ ∫ ω in A, Z_n t n ω ∂μ) atTop
        (𝓝 (∫ ω in A, doleansDadeExp hW T θ t ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hZni (n : ℕ) : Integrable (Z_n t n) μ :=
        ((hZn_l2_of t ht hmem_t n).1.add (integrable_const (1 : ℝ))).mono'
          (hZ_n_sm t n).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Z_n t n ω - 1)])
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_L1_t.2.2.2
      rw [Real.norm_eq_abs, ← integral_sub (hZni n).integrableOn hZ_int_t.integrableOn]
      refine abs_integral_le_integral_abs.trans ?_
      refine (setIntegral_mono_set ((hZni n).sub hZ_int_t).abs.integrableOn
        (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall (Set.subset_univ A))).trans ?_
      rw [setIntegral_univ]
      exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦ by
        change |Z_n t n ω - doleansDadeExp hW T θ t ω| =
          ‖(Z_n t n ω : ℂ) - (doleansDadeExp hW T θ t ω : ℂ)‖
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]))
    exact tendsto_nhds_unique ht_T (ht_t.congr fun n ↦ (h_step_eq n).symm)
  obtain ⟨hZ_int, hZ_l2, hmart0⟩ := hstep_mart 0 bot_le
  have hZ_one : ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 := by
    have h0 := hmart0 (A := Set.univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h0
    rw [h0]
    have hZ0 (ω : Ω) : doleansDadeExp hW T θ 0 ω = 1 := by
      simp [doleansDadeExp, itoContinuousMod_zero]
    simp [hZ0]
  exact ⟨hZ_int, hZ_one, hZ_l2, fun {t} ht {A} hA ↦ (hstep_mart t ht).2.2 hA⟩

end GirsanovCore
end OptimizationDynamics.OptimalControl.Stochastic
