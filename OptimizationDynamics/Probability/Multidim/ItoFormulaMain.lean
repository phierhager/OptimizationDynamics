/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonProcessIsometry
import OptimizationDynamics.Probability.Multidim.ItoFormulaAlgebra
import OptimizationDynamics.Probability.Multidim.ItoFormulaCore
import OptimizationDynamics.Probability.Multidim.ItoFormulaGridError

/-! # Multidimensional `C^{1,2}` Itô Formula for Simple Coefficients (Main Theorem)

This module proves `multi_ito_formula_simple`, combining all `L¹`/`L²` convergence bounds along
`refinedGrid` and lifting the fixed-time identity to simultaneous path equality on `[0, T]`.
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

section SimpleFormulaMain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **Multidimensional time-dependent Itô formula for simple predictable coefficients.**
For `F ∈ C^{1,2}([0, T] × ℝ^d → ℝ)` with bounded derivatives, an `ℱ₀`-measurable initial state
`X₀`, and simple bounded predictable coefficients `U, V`, the multidimensional Itô process
`X = stepMultiProcess hW X₀ U V` satisfies almost surely for all `t ≤ T`:
`F.f t (X t) = F.f 0 (X₀) + ∫₀^t F.ft(s, X_s) ds + ∑ a ∫₀^t ∂_a F(s, X_s) U_a(s) ds`
`  + ∑ j ∫₀^t (∑ a ∂_a F(s, X_s) V_{a,j}(s)) dW^j_s`
`  + (1/2) ∑ j ∑ a ∑ b ∫₀^t ∂²_{a,b} F(s, X_s) V_{a,j}(s) V_{b,j}(s) ds`. -/
theorem multi_ito_formula_simple
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ) :
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    have hX_pred : IsStronglyPredictable ℱ X :=
      stepMultiProcess_isStronglyPredictable hW hX₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      F.f (t : ℝ) (X t ω) = F.f 0 (X₀ ω) +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) +
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) +
        ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
              ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) := by
  intro X hX_pred
  have hX_meas : ∀ s, StronglyMeasurable (X s) := fun s ↦
    (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) s).mono (ℱ.le s)
  have hX_cont : ∀ ω, Continuous (fun s ↦ X s ω) :=
    stepMultiProcess_continuous hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  let CU := ∑ a, simpleCoeffBound (U a).val
  let CV := ∑ a, ∑ i, simpleCoeffBound (V a i).val
  have hCU : ∀ a s ω, |⇑(U a).val s ω| ≤ CU := fun a s ω ↦
    (simple_bound (U a).val s ω).trans
      (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a))
  have hCV : ∀ a j s ω, |⇑(V a j).val s ω| ≤ CV := fun a j s ω ↦
    (simple_bound (V a j).val s ω).trans <|
      (Finset.single_le_sum (fun i _ ↦ simpleCoeffBound_nonneg (V a i).val)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun x _ ↦
          Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg (V x i).val) (Finset.mem_univ a))
  have hCU0 : 0 ≤ CU := Finset.sum_nonneg fun a _ ↦ simpleCoeffBound_nonneg _
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg _
  let RHS : ℝ≥0 → Ω → ℝ := fun t ω ↦
    F.f 0 (X₀ ω) +
      (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
      (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) +
      (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
        (multiItoDiffCoeff T ℱ F hX_pred
          (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) +
      ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure)
  have h_pt_ae : ∀ t ≤ T, (fun ω ↦ F.f (t : ℝ) (X t ω)) =ᵐ[μ] RHS t := by
    intro t htT
    by_cases ht0 : t = 0
    · subst ht0
      have h_ito0 : ∀ j : Fin m,
          (fun ω ↦ itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) 0 ω) =ᵐ[μ] 0 := by
        intro j
        have hmod := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (multiItoDiffCoeff T ℱ F hX_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) (zero_le (a := T))
        have hclm0 : (itoProcessCLM (hW.brownian j) T 0 (hW.measurable j))
            (multiItoDiffCoeff T ℱ F hX_pred
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) = 0 := by
          have hsq := itoProcessCLM_norm_sq (hW.brownian j) (zero_le (a := T))
            (hW.measurable j) (multiItoDiffCoeff T ℱ F hX_pred
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j)
          rw [Set.Ioc_self, Set.empty_prod, MeasureTheory.setIntegral_empty] at hsq
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        refine hmod.trans ?_
        rw [hclm0]
        exact Lp.coeFn_zero _ _ _
      have h_all : ∀ᵐ ω ∂μ, ∀ j : Fin m,
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) 0 ω = 0 :=
        ae_all_iff.mpr h_ito0
      filter_upwards [h_all] with ω hω
      have hX0_eq : X 0 ω = X₀ ω := stepMultiProcess_zero hW X₀ _ _ ω
      simp only [RHS, NNReal.coe_zero, hX0_eq, Set.Ioc_self, MeasureTheory.setIntegral_empty,
        Finset.sum_const_zero, mul_zero, add_zero]
      simp [hω]
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
      -- Fixed t > 0: all L¹ error terms converge to 0 along refinedGrid
      have hX_pred_unfold : IsStronglyPredictable ℱ X := hX_pred
      have h_ft_int : ∀ s ≤ T, ∀ ω, |F.ft (s : ℝ) (X s ω)| ≤ F.bound := fun s _ ω ↦
        F.ft_bound _ _
      have h_fx_int : ∀ a s (_ : s ≤ T) ω, |F.fx (s : ℝ) (X s ω) (basisVec d a)| ≤ F.bound :=
        fun a s _ ω ↦ fx_basis_abs_le F _ _ a
      have h_fxx_int : ∀ a b s (_ : s ≤ T) ω,
          |F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b)| ≤ F.bound :=
        fun a b s _ ω ↦ fxx_basis_abs_le F _ _ a b
      have h_ft_meas :
          StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) ω ↦ F.ft (s : ℝ) (X s ω)) := by
        have hX_sm : StronglyMeasurable (Function.uncurry X) :=
          hX_pred_unfold.mono ℱ.predictable_le_prod
        have ht_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
          (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable
        exact F.continuous_ft.comp_stronglyMeasurable (ht_sm.prodMk hX_sm)
      have h_fx_meas : ∀ a, StronglyMeasurable
          (Function.uncurry fun (s : ℝ≥0) ω ↦ F.fx (s : ℝ) (X s ω) (basisVec d a)) := fun a ↦ by
        have hX_sm : StronglyMeasurable (Function.uncurry X) :=
          hX_pred_unfold.mono ℱ.predictable_le_prod
        have ht_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
          (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable
        exact (Continuous.clm_apply (F.continuous_fx.comp (continuous_fst.prodMk continuous_snd))
          continuous_const).comp_stronglyMeasurable (ht_sm.prodMk hX_sm)
      have h_fxx_meas : ∀ a b, StronglyMeasurable
          (Function.uncurry fun (s : ℝ≥0) ω ↦
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b)) := fun a b ↦ by
        have hX_sm : StronglyMeasurable (Function.uncurry X) :=
          hX_pred_unfold.mono ℱ.predictable_le_prod
        have ht_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
          (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable
        exact (Continuous.clm_apply (Continuous.clm_apply
          (F.continuous_fxx.comp (continuous_fst.prodMk continuous_snd)) continuous_const)
          continuous_const).comp_stronglyMeasurable (ht_sm.prodMk hX_sm)
      -- Define the 8 error terms as functions of n and ω
      let errSpace := multiErrSpace hW F X U V ht_pos
      let errT1 := multiErrT1 hW F X U V ht_pos
      let errT2 := multiErrT2 hW F X U V ht_pos
      let errDrift := multiErrDrift hW F X U V ht_pos
      let errIto := multiErrIto hW F X U V ht_pos
        (fun j ω ↦ itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω)
      let errDDN := multiErrDDN hW F X U V ht_pos
      let errQV := multiErrQV hW F X U V ht_pos
      let errTrace := multiErrTrace hW F X U V ht_pos
      -- Prove the algebraic identity via `multi_ito_alg_eq`
      have h_alg : ∀ n ω, F.f (t : ℝ) (X t ω) - RHS t ω =
          errSpace n ω + errT1 n ω - errT2 n ω - (∑ a : Fin d, errDrift n a ω) +
          (∑ j : Fin m, errIto n j ω) + errDDN n ω + errQV n ω -
          ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, errTrace n j a b ω) :=
        multi_ito_alg_eq hW T F U V ht_pos
          (fun j ω ↦ itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω)
          h_fx_meas h_fxx_meas
      -- Next show all 8 error terms tend to 0 in L¹(μ)
      have ht_space : Tendsto (fun n ↦ ∫ ω, |errSpace n ω| ∂μ) atTop (𝓝 0) :=
        space_taylor_remainder_tendsto hW T F hX₀ U V ht_pos htT
      have ht_t1 : Tendsto (fun n ↦ ∫ ω, |errT1 n ω| ∂μ) atTop (𝓝 0) :=
        interval_ft_sub_grid_tendsto hW T F hX₀ U V ht_pos
      have ht_t2 : Tendsto (fun n ↦ ∫ ω, |errT2 n ω| ∂μ) atTop (𝓝 0) :=
        weighted_Ioc_sub_grid_tendsto T (fun ω ↦
          (F.continuous_ft.comp (NNReal.continuous_coe.prodMk (hX_cont ω))).continuousOn)
          ⟨F.bound, F.bound_nonneg, h_ft_int⟩ h_ft_meas ht_pos htT U V zero_le_one
          (fun _ _ _ ↦ 1) (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ by norm_num)
      have ht_drift : ∀ a : Fin d, Tendsto (fun n ↦ ∫ ω, |errDrift n a ω| ∂μ) atTop (𝓝 0) :=
        fun a ↦ weighted_Ioc_sub_grid_tendsto T (fun ω ↦
          (Continuous.clm_apply (F.continuous_fx.comp (NNReal.continuous_coe.prodMk
            (hX_cont ω))) continuous_const).continuousOn)
          ⟨F.bound, F.bound_nonneg, h_fx_int a⟩ (h_fx_meas a) ht_pos htT U V hCU0
          (fun n k ω ↦ stepCoeff (U a).val
            (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
              (Nat.succ_pos n)).2.1 t k ω)
          (fun n k ↦ (stepCoeff_stronglyMeasurable (U a).val _
            (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
              (Nat.succ_pos n)).2.2.2.1 t k).mono (ℱ.le _))
          (fun n k ω ↦ (stepCoeff_abs_le_simpleCoeffBound _ _ t k ω).trans (Finset.single_le_sum
            (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a)))
      have ht_ito : ∀ j : Fin m, Tendsto (fun n ↦ ∫ ω, |errIto n j ω| ∂μ) atTop (𝓝 0) :=
        fun j ↦ grid_ito_sum_tendsto hW T F hX₀ U V ht_pos htT j
      have ht_ddn : Tendsto (fun n ↦ ∫ ω, |errDDN n ω| ∂μ) atTop (𝓝 0) :=
        quad_drift_noise_tendsto hW T F hX₀ U V ht_pos
      have ht_qv : Tendsto (fun n ↦ ∫ ω, |errQV n ω| ∂μ) atTop (𝓝 0) :=
        qv_fluctuations_tendsto hW T F hX₀ U V ht_pos
      have ht_trace : ∀ j a b, Tendsto (fun n ↦ ∫ ω, |errTrace n j a b ω| ∂μ) atTop (𝓝 0) :=
        fun j a b ↦ weighted_Ioc_sub_grid_tendsto T (fun ω ↦
          (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp
            (NNReal.continuous_coe.prodMk (hX_cont ω))) continuous_const)
            continuous_const).continuousOn)
          ⟨F.bound, F.bound_nonneg, h_fxx_int a b⟩ (h_fxx_meas a b) ht_pos htT U V (sq_nonneg CV)
          (fun n k ω ↦
            let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
              (Nat.succ_pos n)
            stepCoeff (V a j).val grid.2.1 t k ω * stepCoeff (V b j).val grid.2.1 t k ω)
          (fun n k ↦
            ((stepCoeff_stronglyMeasurable (V a j).val _
              (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
                (Nat.succ_pos n)).2.2.2.1 t k).mono (ℱ.le _)).mul
              ((stepCoeff_stronglyMeasurable (V b j).val _
                (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
                  (Nat.succ_pos n)).2.2.2.1 t k).mono (ℱ.le _)))
          (fun n k ω ↦ by
            rw [abs_mul]
            have hv : ∀ a' j', |stepCoeff (V a' j').val
                (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
                  (Nat.succ_pos n)).2.1 t k ω| ≤ CV := fun a' j' ↦
              (stepCoeff_abs_le_simpleCoeffBound _ _ t k ω).trans <|
                (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V a' x).val)
                  (Finset.mem_univ j')).trans (Finset.single_le_sum (fun y _ ↦
                  Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                  (Finset.mem_univ a'))
            calc _ ≤ CV * CV := mul_le_mul (hv a j) (hv b j) (abs_nonneg _) hCV0
              _ = CV ^ 2 := by ring)
      have h_ito_int : ∀ j : Fin m, Integrable (fun ω ↦
          itoContinuousMod T (hW.measurable j)
            (multiItoDiffCoeff T ℱ F hX_pred
              (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) μ := fun j ↦ by
        have hmod := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
          (hW.continuous_eval j) (multiItoDiffCoeff T ℱ F hX_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) htT
        exact ((Lp.memLp _).integrable one_le_two).congr hmod.symm
      have h_diff_int : Integrable (fun ω ↦ F.f (t : ℝ) (X t ω) - RHS t ω) μ :=
        multi_ito_diff_integrable hW T F hX₀ U V htT
      have herr_int : ∀ n,
          Integrable (errSpace n) μ ∧ Integrable (errT1 n) μ ∧ Integrable (errT2 n) μ ∧
          (∀ a, Integrable (errDrift n a) μ) ∧ (∀ j, Integrable (errIto n j) μ) ∧
          Integrable (errDDN n) μ ∧ Integrable (errQV n) μ ∧
          (∀ j a b, Integrable (errTrace n j a b) μ) := by
        intro n
        let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht_pos (n + 1)
          (Nat.succ_pos n)
        let u := grid.2.1
        have hu0 : u 0 = 0 := grid.2.2.2.2.1
        have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
        have hu_mono : StrictMono u := grid.2.2.2.1
        have h_sp : Integrable (errSpace n) μ :=
          integrable_finsetSum _ fun k _ ↦ stepMultiProcess_dx_integrable hW T F hX₀ U V ht_pos n k
        have h_t1 : Integrable (errT1 n) μ := by
          refine (integrable_const (2 * F.bound * (t : ℝ))).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
          · refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_).aestronglyMeasurable
            have hcont : Continuous (Function.uncurry fun (x : MultiState d) (θ : ℝ) ↦
                F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) x *
                  ((u k.succ : ℝ) - (u k.castSucc : ℝ))) :=
              (F.continuous_ft.comp ((continuous_const.add
                (continuous_snd.mul continuous_const)).prodMk continuous_fst)).mul continuous_const
            exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont
              0 1).comp_stronglyMeasurable (hX_meas (u k.succ))).sub
              ((continuous_const.mul (F.continuous_ft.comp (continuous_const.prodMk
                continuous_id))).comp_stronglyMeasurable (hX_meas (u k.castSucc)))
          · rw [Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h_k : ∀ k : Fin grid.1,
                |(∫ θ in (0 : ℝ)..1, F.ft ((u k.castSucc : ℝ) + θ *
                    ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
                    ((u k.succ : ℝ) - (u k.castSucc : ℝ))) -
                  ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                    F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)| ≤
                ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound) := by
              intro k
              let Δu := (u k.succ : ℝ) - (u k.castSucc : ℝ)
              have hΔu : 0 ≤ Δu := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                (hu_mono k.castSucc_lt_succ).le)
              calc |(∫ θ in (0 : ℝ)..1,
                      F.ft ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω) * Δu) -
                      Δu * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)| ≤
                  (∫ θ in (0 : ℝ)..1, |F.ft ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω) * Δu|) +
                    |Δu * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)| :=
                  (abs_sub _ _).trans (add_le_add
                    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) le_rfl)
                _ ≤ (∫ _ in (0 : ℝ)..1, Δu * F.bound) + Δu * F.bound := by
                    refine add_le_add ?_ ?_
                    · refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp)
                        fun θ _ ↦ ?_
                      · exact ((Continuous.abs ((F.continuous_ft.comp ((continuous_const.add
                          (continuous_id.mul continuous_const)).prodMk continuous_const)).mul
                          continuous_const))).intervalIntegrable 0 1
                      · rw [abs_mul, abs_of_nonneg hΔu, mul_comm]
                        exact mul_le_mul_of_nonneg_left (F.ft_bound _ _) hΔu
                    · rw [abs_mul, abs_of_nonneg hΔu]
                      exact mul_le_mul_of_nonneg_left (F.ft_bound _ _) hΔu
                _ = Δu * (2 * F.bound) := by simp [intervalIntegral.integral_const]; ring
            calc ∑ k : Fin grid.1, _ ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                    (2 * F.bound) := Finset.sum_le_sum fun k _ ↦ h_k k
              _ = 2 * F.bound * (t : ℝ) := by
                  rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]; ring
        have h_t2 : Integrable (errT2 n) μ := by
          refine (integrable_const (2 * F.bound * (t : ℝ))).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
          · refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_).aestronglyMeasurable
            have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (u k.castSucc) (u k.succ))) :=
              ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
            exact ((h_ft_meas.sub ((h_ft_meas.comp_measurable (measurable_const.prodMk
              measurable_id)).comp_measurable measurable_snd)).mul_const 1).integral_prod_left
          · rw [Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h_k : ∀ k : Fin grid.1, |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                (F.ft (s : ℝ) (X s ω) - F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * 1
                  ∂timeMeasure| ≤
                ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound) := fun k ↦ by
              have hc : ContinuousOn (fun s : ℝ≥0 ↦ (F.ft (s : ℝ) (X s ω) -
                  F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * 1)
                  (Set.Ioc (u k.castSucc) (u k.succ)) :=
                (((F.continuous_ft.comp (NNReal.continuous_coe.prodMk (hX_cont ω))).sub
                  continuous_const).mul continuous_const).continuousOn
              have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * F.bound)
                  (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
                rw [IntegrableOn, integrable_const_iff]
                exact Or.inr ⟨by
                  rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
              have hint1 := hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
                  rw [Real.norm_eq_abs, mul_one]
                  have h1 := F.ft_bound (s : ℝ) (X s ω)
                  have h2 := F.ft_bound (u k.castSucc : ℝ) (X (u k.castSucc) ω)
                  exact (abs_sub _ _).trans (by linarith))
              calc |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                      (F.ft (s : ℝ) (X s ω) - F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * 1
                        ∂timeMeasure|
                  ≤ ∫ s in Set.Ioc (u k.castSucc) (u k.succ), 2 * F.bound ∂timeMeasure := by
                    rw [← Real.norm_eq_abs]
                    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint1.norm
                      hconst measurableSet_Ioc fun s _ ↦ by
                      rw [Real.norm_eq_abs, mul_one]
                      have h1 := F.ft_bound (s : ℝ) (X s ω)
                      have h2 := F.ft_bound (u k.castSucc : ℝ) (X (u k.castSucc) ω)
                      exact (abs_sub _ _).trans (by linarith))
                _ = ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound) := by
                    rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                        (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le))]
            calc ∑ k : Fin grid.1, _ ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                    (2 * F.bound) := Finset.sum_le_sum fun k _ ↦ h_k k
              _ = 2 * F.bound * (t : ℝ) := by
                  rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]; ring
        have h_dr : ∀ a, Integrable (errDrift n a) μ := by
          intro a
          refine (integrable_const (2 * F.bound * CU * (t : ℝ))).mono' ?_
            (ae_of_all _ fun ω ↦ ?_)
          · refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_).aestronglyMeasurable
            have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (u k.castSucc) (u k.succ))) :=
              ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
            have hstep : StronglyMeasurable (stepCoeff (U a).val u t k) :=
              (stepCoeff_stronglyMeasurable (U a).val u hu_mono t k).mono (ℱ.le _)
            exact (((h_fx_meas a).sub (((h_fx_meas a).comp_measurable
              (measurable_const.prodMk measurable_id)).comp_measurable measurable_snd)).mul
              (hstep.comp_measurable measurable_snd)).integral_prod_left
          · rw [Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h_k : ∀ k : Fin grid.1, |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                (F.fx (s : ℝ) (X s ω) (basisVec d a) -
                  F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)) *
                stepCoeff (U a).val u t k ω ∂timeMeasure| ≤
                ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound * CU) := fun k ↦ by
              have hc : ContinuousOn (fun s : ℝ≥0 ↦ (F.fx (s : ℝ) (X s ω) (basisVec d a) -
                  F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)) *
                  stepCoeff (U a).val u t k ω) (Set.Ioc (u k.castSucc) (u k.succ)) :=
                (((Continuous.clm_apply (F.continuous_fx.comp (NNReal.continuous_coe.prodMk
                  (hX_cont ω))) continuous_const).sub continuous_const).mul
                  continuous_const).continuousOn
              have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * F.bound * CU)
                  (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
                rw [IntegrableOn, integrable_const_iff]
                exact Or.inr ⟨by
                  rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
              have hcu : |stepCoeff (U a).val u t k ω| ≤ CU :=
                (stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans (Finset.single_le_sum
                  (fun x _ ↦ simpleCoeffBound_nonneg (U x).val) (Finset.mem_univ a))
              have hint1 := hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  have h1 := fx_basis_abs_le F (s : ℝ) (X s ω) a
                  have h2 := fx_basis_abs_le F (u k.castSucc : ℝ) (X (u k.castSucc) ω) a
                  exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hcu (abs_nonneg _)
                    (mul_nonneg (by norm_num) F.bound_nonneg))
              calc |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                      (F.fx (s : ℝ) (X s ω) (basisVec d a) -
                        F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)) *
                        stepCoeff (U a).val u t k ω ∂timeMeasure|
                  ≤ ∫ s in Set.Ioc (u k.castSucc) (u k.succ), 2 * F.bound * CU ∂timeMeasure := by
                    rw [← Real.norm_eq_abs]
                    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint1.norm
                      hconst measurableSet_Ioc fun s _ ↦ by
                      rw [Real.norm_eq_abs, abs_mul]
                      have h1 := fx_basis_abs_le F (s : ℝ) (X s ω) a
                      have h2 := fx_basis_abs_le F (u k.castSucc : ℝ) (X (u k.castSucc) ω) a
                      exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hcu (abs_nonneg _)
                        (mul_nonneg (by norm_num) F.bound_nonneg))
                _ = ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound * CU) := by
                    rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                        (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le))]
            calc ∑ k : Fin grid.1, _ ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                    (2 * F.bound * CU) := Finset.sum_le_sum fun k _ ↦ h_k k
              _ = 2 * F.bound * CU * (t : ℝ) := by
                  rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]; ring
        have h_it : ∀ j, Integrable (errIto n j) μ := by
          intro j
          refine (integrable_finsetSum _ fun k _ ↦ ?_).sub (h_ito_int j)
          have h_c_sm : StronglyMeasurable (fun ω ↦ ∑ a : Fin d,
              F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) *
                stepCoeff (V a j).val u t k ω) :=
            Finset.stronglyMeasurable_fun_sum _ fun a _ ↦
              ((Continuous.clm_apply (F.continuous_fx.comp (continuous_const.prodMk
                continuous_id)) continuous_const).comp_stronglyMeasurable
                (hX_meas (u k.castSucc))).mul
                ((stepCoeff_stronglyMeasurable (V a j).val u hu_mono t k).mono (ℱ.le _))
          have h_c_bdd : ∀ ω, ‖∑ a : Fin d, F.fx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
              (basisVec d a) * stepCoeff (V a j).val u t k ω‖ ≤ (d : ℝ) * F.bound * CV := by
            intro ω; rw [Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ a : Fin d, |F.fx _ _ (basisVec d a) * stepCoeff (V a j).val u t k ω|
                ≤ ∑ _a : Fin d, F.bound * CV := by
                  refine Finset.sum_le_sum fun a _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_mul (fx_basis_abs_le F _ _ a)
                    ((stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans <|
                      (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V a x).val)
                        (Finset.mem_univ j)).trans (Finset.single_le_sum (fun y _ ↦
                        Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                        (Finset.mem_univ a)))
                    (abs_nonneg _) F.bound_nonneg
              _ = (d : ℝ) * F.bound * CV := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          have hw : MemLp (fun ω ↦ W j (u k.succ) ω - W j (u k.castSucc) ω) 2 μ :=
            (hW.increment_memLp_four j (hu_mono k.castSucc_lt_succ).le).mono_exponent
              (by norm_num)
          exact (hw.integrable one_le_two).bdd_mul h_c_sm.aestronglyMeasurable
            (ae_of_all _ h_c_bdd)
        have h_dd : Integrable (errDDN n) μ := by
          refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul ?_ _
          refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
          let Δu := (u k.succ : ℝ) - (u k.castSucc : ℝ)
          have h_f_bdd : ∀ ω, ‖F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω)
              (basisVec d a) (basisVec d b)‖ ≤ F.bound := fun ω ↦ by
            simpa [Real.norm_eq_abs] using fxx_basis_abs_le F _ _ a b
          have h_f_sm : StronglyMeasurable (fun ω ↦ F.fxx (u k.castSucc : ℝ)
              (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) :=
            (Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp
              (continuous_const.prodMk continuous_id)) continuous_const)
              continuous_const).comp_stronglyMeasurable (hX_meas (u k.castSucc))
          have h_u1_bdd : ∀ ω, ‖stepCoeff (U a).val u t k ω * Δu‖ ≤ CU * |Δu| := fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right ((stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans
              (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val)
                (Finset.mem_univ a))) (abs_nonneg _)
          have h_u2_bdd : ∀ ω, ‖stepCoeff (U b).val u t k ω * Δu‖ ≤ CU * |Δu| := fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right ((stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans
              (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (U x).val)
                (Finset.mem_univ b))) (abs_nonneg _)
          have h_u1_sm : StronglyMeasurable (fun ω ↦ stepCoeff (U a).val u t k ω * Δu) :=
            ((stepCoeff_stronglyMeasurable (U a).val u hu_mono t k).mono (ℱ.le _)).mul_const _
          have h_u2_sm : StronglyMeasurable (fun ω ↦ stepCoeff (U b).val u t k ω * Δu) :=
            ((stepCoeff_stronglyMeasurable (U b).val u hu_mono t k).mono (ℱ.le _)).mul_const _
          have h_v1_int : Integrable (fun ω ↦ ∑ i : Fin m, stepCoeff (V a i).val u t k ω *
              (W i (u k.succ) ω - W i (u k.castSucc) ω)) μ := by
            refine integrable_finsetSum _ fun i _ ↦ ?_
            have hw : MemLp (fun ω ↦ W i (u k.succ) ω - W i (u k.castSucc) ω) 2 μ :=
              (hW.increment_memLp_four i (hu_mono k.castSucc_lt_succ).le).mono_exponent
                (by norm_num)
            have hv_sm : StronglyMeasurable (stepCoeff (V a i).val u t k) :=
              (stepCoeff_stronglyMeasurable (V a i).val u hu_mono t k).mono (ℱ.le _)
            have hv_bdd : ∀ ω, ‖stepCoeff (V a i).val u t k ω‖ ≤ CV := fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact (stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans <|
                (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V a x).val)
                  (Finset.mem_univ i)).trans (Finset.single_le_sum (fun y _ ↦
                  Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                  (Finset.mem_univ a))
            exact (hw.integrable one_le_two).bdd_mul hv_sm.aestronglyMeasurable
              (ae_of_all _ hv_bdd)
          have h_v2_int : Integrable (fun ω ↦ ∑ j : Fin m, stepCoeff (V b j).val u t k ω *
              (W j (u k.succ) ω - W j (u k.castSucc) ω)) μ := by
            refine integrable_finsetSum _ fun j _ ↦ ?_
            have hw : MemLp (fun ω ↦ W j (u k.succ) ω - W j (u k.castSucc) ω) 2 μ :=
              (hW.increment_memLp_four j (hu_mono k.castSucc_lt_succ).le).mono_exponent
                (by norm_num)
            have hv_sm : StronglyMeasurable (stepCoeff (V b j).val u t k) :=
              (stepCoeff_stronglyMeasurable (V b j).val u hu_mono t k).mono (ℱ.le _)
            have hv_bdd : ∀ ω, ‖stepCoeff (V b j).val u t k ω‖ ≤ CV := fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact (stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans <|
                (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V b x).val)
                  (Finset.mem_univ j)).trans (Finset.single_le_sum (fun y _ ↦
                  Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                  (Finset.mem_univ b))
            exact (hw.integrable one_le_two).bdd_mul hv_sm.aestronglyMeasurable
              (ae_of_all _ hv_bdd)
          have h_main_int : Integrable (fun ω ↦
              stepCoeff (U a).val u t k ω * Δu * (stepCoeff (U b).val u t k ω * Δu) +
              stepCoeff (U a).val u t k ω * Δu *
                (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
                  (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
              (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
                  (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
                (stepCoeff (U b).val u t k ω * Δu)) μ := by
            have h_u12_int : Integrable (fun ω ↦
                stepCoeff (U a).val u t k ω * Δu * (stepCoeff (U b).val u t k ω * Δu)) μ :=
              (integrable_const ((CU * |Δu|) * (CU * |Δu|))).mono'
                (h_u1_sm.mul h_u2_sm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (h_u1_bdd ω) (h_u2_bdd ω) (abs_nonneg _)
                    (mul_nonneg hCU0 (abs_nonneg _)))
            refine (h_u12_int.add ?_).add ?_
            · exact Integrable.bdd_mul h_v2_int h_u1_sm.aestronglyMeasurable
                (ae_of_all _ h_u1_bdd)
            · exact (Integrable.bdd_mul h_v1_int h_u2_sm.aestronglyMeasurable
                (ae_of_all _ h_u2_bdd)).congr (ae_of_all _ fun ω ↦ mul_comm _ _)
          exact (Integrable.bdd_mul h_main_int
            h_f_sm.aestronglyMeasurable (ae_of_all _ h_f_bdd)).congr
            (ae_of_all _ fun ω ↦ mul_comm _ _)
        have h_qv_i : Integrable (errQV n) μ := by
          refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul
            (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
              integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_) _
          have hX_s := hX_meas (u k.castSucc)
          have hc_m : StronglyMeasurable (fun ω ↦
              F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
                stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω) :=
            (((Continuous.clm_apply (Continuous.clm_apply
              (F.continuous_fxx.comp (continuous_const.prodMk continuous_id)) continuous_const)
              continuous_const).comp_stronglyMeasurable hX_s).mul
              ((stepCoeff_stronglyMeasurable (V a i).val u hu_mono t k).mono (ℱ.le _))).mul
              ((stepCoeff_stronglyMeasurable (V b j).val u hu_mono t k).mono (ℱ.le _))
          have hc_bdd : ∀ ω, ‖F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)
              (basisVec d b) * stepCoeff (V a i).val u t k ω *
              stepCoeff (V b j).val u t k ω‖ ≤ F.bound * CV ^ 2 := fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hv : ∀ a' j', |stepCoeff (V a' j').val u t k ω| ≤ CV := fun a' j' ↦
              (stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans <|
                (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V a' x).val)
                  (Finset.mem_univ j')).trans (Finset.single_le_sum (fun y _ ↦
                  Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                  (Finset.mem_univ a'))
            calc _ ≤ F.bound * CV * CV := mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b)
                  (hv a i) (abs_nonneg _) F.bound_nonneg) (hv b j) (abs_nonneg _)
                  (mul_nonneg F.bound_nonneg hCV0)
              _ = F.bound * CV ^ 2 := by ring
          have h42 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
            rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          let _ : ENNReal.HolderTriple 4 4 2 := ⟨h42⟩
          have hw1 := hW.increment_memLp_four i (hu_mono k.castSucc_lt_succ).le
          have hw2 := hW.increment_memLp_four j (hu_mono k.castSucc_lt_succ).le
          have h_prod : MemLp (fun ω ↦ (W i (u k.succ) ω - W i (u k.castSucc) ω) *
              (W j (u k.succ) ω - W j (u k.castSucc) ω)) 2 μ :=
            hw1.mul hw2
          exact ((h_prod.sub (memLp_const _)).integrable one_le_two).bdd_mul
            hc_m.aestronglyMeasurable (ae_of_all _ hc_bdd)
        have h_tr : ∀ j a b, Integrable (errTrace n j a b) μ := by
          intro j a b
          refine (integrable_const (2 * F.bound * CV ^ 2 * (t : ℝ))).mono' ?_
            (ae_of_all _ fun ω ↦ ?_)
          · refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_).aestronglyMeasurable
            have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (u k.castSucc) (u k.succ))) :=
              ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
            have hstep : StronglyMeasurable (fun ω ↦
                stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) :=
              ((stepCoeff_stronglyMeasurable (V a j).val u hu_mono t k).mono (ℱ.le _)).mul
                ((stepCoeff_stronglyMeasurable (V b j).val u hu_mono t k).mono (ℱ.le _))
            exact (((h_fxx_meas a b).sub (((h_fxx_meas a b).comp_measurable
              (measurable_const.prodMk measurable_id)).comp_measurable measurable_snd)).mul
              (hstep.comp_measurable measurable_snd)).integral_prod_left
          · rw [Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h_k : ∀ k : Fin grid.1, |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                (F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) -
                  F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) *
                (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω) ∂timeMeasure| ≤
                ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound * CV ^ 2) := fun k ↦ by
              have hc : ContinuousOn (fun s : ℝ≥0 ↦
                  (F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) -
                    F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)) *
                  (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω))
                  (Set.Ioc (u k.castSucc) (u k.succ)) :=
                (((Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp
                  (NNReal.continuous_coe.prodMk (hX_cont ω))) continuous_const)
                  continuous_const).sub continuous_const).mul continuous_const).continuousOn
              have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * F.bound * CV ^ 2)
                  (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
                rw [IntegrableOn, integrable_const_iff]
                exact Or.inr ⟨by
                  rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
              have hv_sq : |stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω| ≤
                  CV ^ 2 := by
                rw [abs_mul]
                have hv : ∀ a' j', |stepCoeff (V a' j').val u t k ω| ≤ CV := fun a' j' ↦
                  (stepCoeff_abs_le_simpleCoeffBound _ u t k ω).trans <|
                    (Finset.single_le_sum (fun x _ ↦ simpleCoeffBound_nonneg (V a' x).val)
                      (Finset.mem_univ j')).trans (Finset.single_le_sum (fun y _ ↦
                      Finset.sum_nonneg fun x _ ↦ simpleCoeffBound_nonneg (V y x).val)
                      (Finset.mem_univ a'))
                calc _ ≤ CV * CV := mul_le_mul (hv a j) (hv b j) (abs_nonneg _) hCV0
                  _ = CV ^ 2 := by ring
              have hint1 := hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
                  rw [Real.norm_eq_abs, abs_mul]
                  have h1 := fxx_basis_abs_le F (s : ℝ) (X s ω) a b
                  have h2 := fxx_basis_abs_le F (u k.castSucc : ℝ) (X (u k.castSucc) ω) a b
                  exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hv_sq (abs_nonneg _)
                    (mul_nonneg (by norm_num) F.bound_nonneg))
              calc |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                      (F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) -
                        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)
                          (basisVec d b)) *
                        (stepCoeff (V a j).val u t k ω * stepCoeff (V b j).val u t k ω)
                          ∂timeMeasure|
                  ≤ ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
                      2 * F.bound * CV ^ 2 ∂timeMeasure := by
                    rw [← Real.norm_eq_abs]
                    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint1.norm
                      hconst measurableSet_Ioc fun s _ ↦ by
                      rw [Real.norm_eq_abs, abs_mul]
                      have h1 := fxx_basis_abs_le F (s : ℝ) (X s ω) a b
                      have h2 := fxx_basis_abs_le F (u k.castSucc : ℝ) (X (u k.castSucc) ω) a b
                      exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hv_sq (abs_nonneg _)
                        (mul_nonneg (by norm_num) F.bound_nonneg))
                _ = ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound * CV ^ 2) := by
                    rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                        (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le))]
            calc ∑ k : Fin grid.1, _ ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                    (2 * F.bound * CV ^ 2) := Finset.sum_le_sum fun k _ ↦ h_k k
              _ = 2 * F.bound * CV ^ 2 * (t : ℝ) := by
                  rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]; ring
        exact ⟨h_sp, h_t1, h_t2, h_dr, h_it, h_dd, h_qv_i, h_tr⟩
      let errNorm : ℕ → ℝ := fun n ↦
        (∫ ω, |errSpace n ω| ∂μ) + (∫ ω, |errT1 n ω| ∂μ) + (∫ ω, |errT2 n ω| ∂μ) +
        (∑ a : Fin d, ∫ ω, |errDrift n a ω| ∂μ) + (∑ j : Fin m, ∫ ω, |errIto n j ω| ∂μ) +
        (∫ ω, |errDDN n ω| ∂μ) + (∫ ω, |errQV n ω| ∂μ) +
        ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, ∫ ω, |errTrace n j a b ω| ∂μ)
      have h_le_errNorm : ∀ n, ∫ ω, |F.f (t : ℝ) (X t ω) - RHS t ω| ∂μ ≤ errNorm n := by
        intro n
        obtain ⟨hsp, ht1i, ht2i, hdri, hiti, hddi, hqvi, htri⟩ := herr_int n
        have h_pw : ∀ ω, |F.f (t : ℝ) (X t ω) - RHS t ω| ≤
            |errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
            (∑ a : Fin d, |errDrift n a ω|) + (∑ j : Fin m, |errIto n j ω|) +
            |errDDN n ω| + |errQV n ω| +
            ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, |errTrace n j a b ω|) := by
          intro ω
          rw [h_alg n ω]
          have h1 := abs_sub (errSpace n ω + errT1 n ω - errT2 n ω - ∑ a, errDrift n a ω +
            ∑ j, errIto n j ω + errDDN n ω + errQV n ω)
            ((1 / 2 : ℝ) * ∑ j, ∑ a, ∑ b, errTrace n j a b ω)
          have h2 := abs_add_le (errSpace n ω + errT1 n ω - errT2 n ω - ∑ a, errDrift n a ω +
            ∑ j, errIto n j ω + errDDN n ω) (errQV n ω)
          have h3 := abs_add_le (errSpace n ω + errT1 n ω - errT2 n ω - ∑ a, errDrift n a ω +
            ∑ j, errIto n j ω) (errDDN n ω)
          have h4 := abs_add_le (errSpace n ω + errT1 n ω - errT2 n ω - ∑ a, errDrift n a ω)
            (∑ j, errIto n j ω)
          have h5 := abs_sub (errSpace n ω + errT1 n ω - errT2 n ω) (∑ a, errDrift n a ω)
          have h6 := abs_sub (errSpace n ω + errT1 n ω) (errT2 n ω)
          have h7 := abs_add_le (errSpace n ω) (errT1 n ω)
          have hd_sum : |∑ a : Fin d, errDrift n a ω| ≤ ∑ a : Fin d, |errDrift n a ω| :=
            Finset.abs_sum_le_sum_abs _ _
          have hi_sum : |∑ j : Fin m, errIto n j ω| ≤ ∑ j : Fin m, |errIto n j ω| :=
            Finset.abs_sum_le_sum_abs _ _
          have htr_sum : |(1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
              errTrace n j a b ω| ≤
              (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, |errTrace n j a b ω| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _))) (by positivity)
          linarith [h1, h2, h3, h4, h5, h6, h7, hd_sum, hi_sum, htr_sum]
        have h_int_rhs : Integrable (fun ω ↦
            |errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
            (∑ a : Fin d, |errDrift n a ω|) + (∑ j : Fin m, |errIto n j ω|) +
            |errDDN n ω| + |errQV n ω| +
            ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, |errTrace n j a b ω|)) μ :=
          (((((((hsp.abs.add ht1i.abs).add ht2i.abs).add
            (integrable_finsetSum _ fun a _ ↦ (hdri a).abs)).add
            (integrable_finsetSum _ fun j _ ↦ (hiti j).abs)).add hddi.abs).add hqvi.abs).add
            ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun a _ ↦
              integrable_finsetSum _ fun b _ ↦ (htri j a b).abs).const_mul _))
        calc ∫ ω, |F.f (t : ℝ) (X t ω) - RHS t ω| ∂μ
            ≤ ∫ ω, (|errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
                (∑ a : Fin d, |errDrift n a ω|) + (∑ j : Fin m, |errIto n j ω|) +
                |errDDN n ω| + |errQV n ω| +
                ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
                  |errTrace n j a b ω|)) ∂μ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_int_rhs
                (ae_of_all _ h_pw)
          _ = errNorm n := by
              have hd_i : Integrable (fun ω ↦ ∑ a : Fin d, |errDrift n a ω|) μ :=
                integrable_finsetSum Finset.univ fun a _ ↦ (hdri a).abs
              have hi_i : Integrable (fun ω ↦ ∑ j : Fin m, |errIto n j ω|) μ :=
                integrable_finsetSum Finset.univ fun j _ ↦ (hiti j).abs
              have htr_sum_i : Integrable (fun ω ↦ ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
                  |errTrace n j a b ω|) μ :=
                integrable_finsetSum Finset.univ fun j _ ↦
                  integrable_finsetSum Finset.univ fun a _ ↦
                    integrable_finsetSum Finset.univ fun b _ ↦ (htri j a b).abs
              have htr_i : Integrable (fun ω ↦ (1 / 2 : ℝ) *
                  ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, |errTrace n j a b ω|) μ :=
                htr_sum_i.const_mul (1 / 2 : ℝ)
              rw [integral_add (f := fun ω ↦ |errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
                  (∑ a : Fin d, |errDrift n a ω|) + (∑ j : Fin m, |errIto n j ω|) +
                  |errDDN n ω| + |errQV n ω|)
                ((((((hsp.abs.add ht1i.abs).add ht2i.abs).add hd_i).add hi_i).add
                  hddi.abs).add hqvi.abs) htr_i]
              rw [integral_add (f := fun ω ↦ |errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
                  (∑ a : Fin d, |errDrift n a ω|) + (∑ j : Fin m, |errIto n j ω|) +
                  |errDDN n ω|)
                (((((hsp.abs.add ht1i.abs).add ht2i.abs).add hd_i).add hi_i).add hddi.abs)
                hqvi.abs]
              rw [integral_add (f := fun ω ↦ |errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
                  (∑ a : Fin d, |errDrift n a ω|) + (∑ j : Fin m, |errIto n j ω|))
                ((((hsp.abs.add ht1i.abs).add ht2i.abs).add hd_i).add hi_i) hddi.abs]
              rw [integral_add (f := fun ω ↦ |errSpace n ω| + |errT1 n ω| + |errT2 n ω| +
                  (∑ a : Fin d, |errDrift n a ω|))
                (((hsp.abs.add ht1i.abs).add ht2i.abs).add hd_i) hi_i]
              rw [integral_add (f := fun ω ↦ |errSpace n ω| + |errT1 n ω| + |errT2 n ω|)
                ((hsp.abs.add ht1i.abs).add ht2i.abs) hd_i]
              rw [integral_add (f := fun ω ↦ |errSpace n ω| + |errT1 n ω|)
                (hsp.abs.add ht1i.abs) ht2i.abs]
              rw [integral_add hsp.abs ht1i.abs]
              rw [integral_finsetSum Finset.univ fun a _ ↦ (hdri a).abs,
                integral_finsetSum Finset.univ fun j _ ↦ (hiti j).abs, integral_const_mul,
                integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
                  integrable_finsetSum Finset.univ fun b _ ↦ (htri j a b).abs]
              dsimp only [errNorm]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [integral_finsetSum Finset.univ fun a _ ↦
                integrable_finsetSum Finset.univ fun b _ ↦ (htri j a b).abs]
              exact Finset.sum_congr rfl fun a _ ↦
                integral_finsetSum Finset.univ fun b _ ↦ (htri j a b).abs
      have ht_errNorm : Tendsto errNorm atTop (𝓝 0) := by
        have ht_dr_sum : Tendsto (fun n ↦ ∑ a : Fin d, ∫ ω, |errDrift n a ω| ∂μ) atTop (𝓝 0) := by
          have hs := tendsto_finsetSum Finset.univ fun a _ ↦ ht_drift a
          simpa only [Finset.sum_const_zero] using hs
        have ht_it_sum : Tendsto (fun n ↦ ∑ j : Fin m, ∫ ω, |errIto n j ω| ∂μ) atTop (𝓝 0) := by
          have hs := tendsto_finsetSum Finset.univ fun j _ ↦ ht_ito j
          simpa only [Finset.sum_const_zero] using hs
        have ht_tr_sum : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
            ∫ ω, |errTrace n j a b ω| ∂μ) atTop (𝓝 0) := by
          have hs := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
            (tendsto_finsetSum Finset.univ fun j _ ↦
              tendsto_finsetSum Finset.univ fun a _ ↦
                tendsto_finsetSum Finset.univ fun b _ ↦ ht_trace j a b)
          simpa only [Finset.sum_const_zero, mul_zero] using hs
        have hall := (((((((ht_space.add ht_t1).add ht_t2).add ht_dr_sum).add
          ht_it_sum).add ht_ddn).add ht_qv).add ht_tr_sum)
        simpa only [add_zero] using hall
      have h_int_zero : ∫ ω, |F.f (t : ℝ) (X t ω) - RHS t ω| ∂μ = 0 := by
        refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht_errNorm
          (Eventually.of_forall h_le_errNorm)) (integral_nonneg fun _ ↦ abs_nonneg _)
      have hae_abs : (fun ω ↦ |F.f (t : ℝ) (X t ω) - RHS t ω|) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) h_diff_int.abs).mp
          h_int_zero
      filter_upwards [hae_abs] with ω hω
      exact sub_eq_zero.mp (abs_eq_zero.mp hω)
  have hLHS_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun (t : ℝ≥0) ↦ F.f (t : ℝ) (X t ω)) (Set.Icc 0 T) :=
    ae_of_all _ fun ω ↦
      (F.continuous_f.comp (NNReal.continuous_coe.prodMk (hX_cont ω))).continuousOn
  have h_ito_cont : ∀ᵐ ω ∂μ, ∀ j : Fin m, ContinuousOn (fun t ↦
      itoContinuousMod T (hW.measurable j)
        (multiItoDiffCoeff T ℱ F hX_pred
          (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr fun j ↦ itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) _
  have hRHS_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ RHS t ω) (Set.Icc 0 T) := by
    filter_upwards [h_ito_cont] with ω hω
    have hc0 : ContinuousOn (fun _ : ℝ≥0 ↦ F.f 0 (X₀ ω)) (Set.Icc 0 T) := continuousOn_const
    have hc_ft : ContinuousOn (fun t ↦
        ∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) (Set.Icc 0 T) := by
      have hint : IntegrableOn (fun (s : ℝ≥0) ↦ F.ft (s : ℝ) (X s ω))
          (Set.Ioc 0 T) timeMeasure := by
        have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound) (Set.Ioc 0 T) timeMeasure := by
          rw [IntegrableOn, integrable_const_iff]
          exact Or.inr ⟨by
            rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
        exact hconst.mono' ((F.continuous_ft.comp (NNReal.continuous_coe.prodMk
          (hX_cont ω))).continuousOn.aestronglyMeasurable measurableSet_Ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
            simpa [Real.norm_eq_abs] using F.ft_bound _ _)
      exact continuousOn_setIntegral_Ioc_timeMeasure T hint F.bound_nonneg
        (fun s _ ↦ F.ft_bound _ _)
    have hc_fx : ContinuousOn (fun t ↦ ∑ a : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) (Set.Icc 0 T) := by
      refine continuousOn_finsetSum _ fun a _ ↦ ?_
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CU) (Set.Ioc 0 T) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
          rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω) :=
        ((Continuous.clm_apply (F.continuous_fx.comp (NNReal.continuous_coe.prodMk (hX_cont ω)))
          continuous_const).stronglyMeasurable).mul
          (((U a).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            (measurable_id.prodMk measurable_const))
      have hint := hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCU a s ω) (abs_nonneg _) F.bound_nonneg)
      exact continuousOn_setIntegral_Ioc_timeMeasure T hint
        (mul_nonneg F.bound_nonneg hCU0) fun s _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCU a s ω) (abs_nonneg _) F.bound_nonneg
    have hc_fxx : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) (Set.Icc 0 T) := by
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_finsetSum _ fun a _ ↦ continuousOn_finsetSum _ fun b _ ↦ ?_)
      have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CV * CV) (Set.Ioc 0 T) timeMeasure := by
        rw [IntegrableOn, integrable_const_iff]
        exact Or.inr ⟨by
          rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω) :=
        (((Continuous.clm_apply (Continuous.clm_apply (F.continuous_fxx.comp
          (NNReal.continuous_coe.prodMk (hX_cont ω))) continuous_const)
          continuous_const).stronglyMeasurable).mul
          (((V a j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            (measurable_id.prodMk measurable_const))).mul
          (((V b j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
            (measurable_id.prodMk measurable_const))
      have hint := hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a j s ω)
            (abs_nonneg _) F.bound_nonneg) (hCV b j s ω) (abs_nonneg _)
            (mul_nonneg F.bound_nonneg hCV0))
      exact continuousOn_setIntegral_Ioc_timeMeasure T hint
        (mul_nonneg (mul_nonneg F.bound_nonneg hCV0) hCV0) fun s _ ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a j s ω)
          (abs_nonneg _) F.bound_nonneg) (hCV b j s ω) (abs_nonneg _)
          (mul_nonneg F.bound_nonneg hCV0)
    exact (((hc0.add hc_ft).add hc_fx).add (continuousOn_finsetSum _ fun j _ ↦ hω j)).add hc_fxx
  exact MathFin.FilteredIto.ae_forall_eq_of_continuousOn T hLHS_cont hRHS_cont h_pt_ae

end SimpleFormulaMain

end OptimizationDynamics.Probability.Multidim
