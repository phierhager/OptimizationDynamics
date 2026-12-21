/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
public import OptimizationDynamics.Probability.Multidim.StepGrid
import OptimizationDynamics.Probability.Multidim.ItoFormulaCore

/-! # Multidimensional `C^{1,2}` Itô Formula for Simple Coefficients (Completion)

This module completes `multi_ito_formula_simple` by proving convergence of the time, drift,
mixed quadratic, trace, and quadratic-variation error terms, and lifting the fixed-time `L¹`
identity to a simultaneous pathwise identity on `[0, T]`.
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

section SimpleFormulaProof

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

lemma weighted_Ioc_sub_grid_tendsto (T : ℝ≥0)
    {g : ℝ≥0 → Ω → ℝ} (hg_cont : ∀ ω, ContinuousOn (fun s ↦ g s ω) (Set.Icc 0 T))
    (hg_bdd : ∃ C, 0 ≤ C ∧ ∀ s ≤ T, ∀ ω, |g s ω| ≤ C)
    (hg_meas : StronglyMeasurable (Function.uncurry g))
    {t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {Cw : ℝ} (hCw : 0 ≤ Cw)
    (w : ∀ n : ℕ, Fin (refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)).1 → Ω → ℝ)
    (hw_meas : ∀ n k, StronglyMeasurable (w n k))
    (hw_bdd : ∀ n k ω, |w n k ω| ≤ Cw) :
    Tendsto (fun n ↦
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      ∫ ω, |∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
        (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure| ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hCb⟩ := hg_bdd
  let M : ℝ := 2 * C * Cw * (t : ℝ)
  have hM0 : 0 ≤ M := by positivity
  conv_rhs => rw [← show (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ (integrable_const _) ?_ ?_
  · intro n
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hterm_meas : ∀ k : Fin grid.1, StronglyMeasurable (fun ω ↦
        ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
          (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure) := by
      intro k
      have h_sub : StronglyMeasurable (fun ω ↦ g (u k.castSucc) ω) :=
        hg_meas.comp_measurable (measurable_const.prodMk measurable_id)
      have h_joint : StronglyMeasurable (Function.uncurry fun s ω ↦
          (g s ω - g (u k.castSucc) ω) * w n k ω) :=
        ((hg_meas.sub (h_sub.comp_measurable measurable_snd)).mul
          ((hw_meas n k).comp_measurable measurable_snd))
      have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (u k.castSucc) (u k.succ))) :=
        ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact h_joint.integral_prod_left
    have hsm : StronglyMeasurable (fun ω ↦ ∑ k : Fin grid.1,
        ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
          (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ hterm_meas k
    exact (continuous_abs.comp_stronglyMeasurable hsm).aestronglyMeasurable
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_abs]
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hu0 : u 0 = 0 := grid.2.2.2.2.1
    have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
    have hu_mono : StrictMono u := grid.2.2.2.1
    calc |∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
          (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure|
        ≤ ∑ k : Fin grid.1, |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
            (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
            2 * C * Cw ∂timeMeasure := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
          · have h_sub_bdd : ∀ s ∈ Set.Ioc (u k.castSucc) (u k.succ),
                ‖(g s ω - g (u k.castSucc) ω) * w n k ω‖ ≤ 2 * C * Cw := by
              intro s hs
              have h_uks : u k.succ ≤ t :=
                (hu_mono.monotone (Fin.le_last _)).trans_eq hut
              have h_ukc : u k.castSucc ≤ t :=
                (hu_mono.monotone (Fin.le_last _)).trans_eq hut
              have hs_le_T : s ≤ T := (hs.2.trans h_uks).trans htT
              have huk_le_T : u k.castSucc ≤ T := h_ukc.trans htT
              rw [Real.norm_eq_abs, abs_mul]
              have hb1 := hCb s hs_le_T ω
              have hb2 := hCb (u k.castSucc) huk_le_T ω
              exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (hw_bdd n k ω) (abs_nonneg _)
                (by positivity)
            have h_int_const : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * C * Cw)
                (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
              rw [IntegrableOn, integrable_const_iff]
              exact Or.inr ⟨by
                rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
            have h_uks : u k.succ ≤ t :=
              (hu_mono.monotone (Fin.le_last _)).trans_eq hut
            have h_cont_on : ContinuousOn (fun s ↦ g s ω - g (u k.castSucc) ω)
                (Set.Ioc (u k.castSucc) (u k.succ)) :=
              (hg_cont ω |>.mono fun s hs ↦ ⟨bot_le, (hs.2.trans h_uks).trans htT⟩).sub
                continuousOn_const
            exact (h_int_const.mono' ((h_cont_on.aestronglyMeasurable measurableSet_Ioc).mul_const
              _ |>.norm) (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
                simpa [Real.norm_eq_abs] using h_sub_bdd s hs))
          · rw [IntegrableOn, integrable_const_iff]
            exact Or.inr ⟨by
              rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
          · have h_uks : u k.succ ≤ t :=
              (hu_mono.monotone (Fin.le_last _)).trans_eq hut
            have h_ukc : u k.castSucc ≤ t :=
              (hu_mono.monotone (Fin.le_last _)).trans_eq hut
            have hs_le_T : s ≤ T := (hs.2.trans h_uks).trans htT
            have huk_le_T : u k.castSucc ≤ T := h_ukc.trans htT
            rw [Real.norm_eq_abs, abs_mul]
            have hb1 := hCb s hs_le_T ω
            have hb2 := hCb (u k.castSucc) huk_le_T ω
            exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (hw_bdd n k ω) (abs_nonneg _)
              (by positivity)
      _ = ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * C * Cw) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
              (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le))]
      _ = M := by
          rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]; ring
  · refine ae_of_all _ fun ω ↦ ?_
    have huc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
        (hg_cont ω |>.mono (Set.Icc_subset_Icc_right htT)))
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / ((Cw + 1) * (t : ℝ) + 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := huc η (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos (show (0 : ℝ) < t from ht0))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs]
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hu0 : u 0 = 0 := grid.2.2.2.2.1
    have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
    have hu_mono : StrictMono u := grid.2.2.2.1
    have hu_mesh : ∀ k : Fin grid.1,
        (u k.succ : ℝ) - (u k.castSucc : ℝ) ≤ (t : ℝ) / ((n : ℝ) + 1) := by
      intro k; simpa [Nat.cast_add, Nat.cast_one] using grid.2.2.2.2.2.2.1 k
    have h_small : (t : ℝ) / ((n : ℝ) + 1) < δ := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      calc (t : ℝ) / ((n : ℝ) + 1) = (t : ℝ) * (1 / ((n : ℝ) + 1)) := by ring
        _ ≤ (t : ℝ) * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ < (t : ℝ) * (δ / (t : ℝ)) := mul_lt_mul_of_pos_left hN ht0
        _ = δ := mul_div_cancel₀ _ (ne_of_gt ht0)
    calc |∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
          (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure|
        ≤ ∑ k : Fin grid.1, |∫ s in Set.Ioc (u k.castSucc) (u k.succ),
            (g s ω - g (u k.castSucc) ω) * w n k ω ∂timeMeasure| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
            η * Cw ∂timeMeasure := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
          · have h_sub_bdd : ∀ s ∈ Set.Ioc (u k.castSucc) (u k.succ),
                ‖(g s ω - g (u k.castSucc) ω) * w n k ω‖ ≤ 2 * C * Cw := by
              intro s hs
              have h_uks : u k.succ ≤ t :=
                (hu_mono.monotone (Fin.le_last _)).trans_eq hut
              have h_ukc : u k.castSucc ≤ t :=
                (hu_mono.monotone (Fin.le_last _)).trans_eq hut
              have hs_le_T : s ≤ T := (hs.2.trans h_uks).trans htT
              have huk_le_T : u k.castSucc ≤ T := h_ukc.trans htT
              rw [Real.norm_eq_abs, abs_mul]
              have hb1 := hCb s hs_le_T ω
              have hb2 := hCb (u k.castSucc) huk_le_T ω
              exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (hw_bdd n k ω) (abs_nonneg _)
                (by positivity)
            have h_int_const : IntegrableOn (fun _ : ℝ≥0 ↦ 2 * C * Cw)
                (Set.Ioc (u k.castSucc) (u k.succ)) timeMeasure := by
              rw [IntegrableOn, integrable_const_iff]
              exact Or.inr ⟨by
                rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
            have h_uks : u k.succ ≤ t :=
              (hu_mono.monotone (Fin.le_last _)).trans_eq hut
            have h_cont_on : ContinuousOn (fun s ↦ g s ω - g (u k.castSucc) ω)
                (Set.Ioc (u k.castSucc) (u k.succ)) :=
              (hg_cont ω |>.mono fun s hs ↦ ⟨bot_le, (hs.2.trans h_uks).trans htT⟩).sub
                continuousOn_const
            exact (h_int_const.mono' ((h_cont_on.aestronglyMeasurable measurableSet_Ioc).mul_const
              _ |>.norm) (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
                simpa [Real.norm_eq_abs] using h_sub_bdd s hs))
          · rw [IntegrableOn, integrable_const_iff]
            exact Or.inr ⟨by
              rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
          · have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) t :=
              ⟨bot_le, hs.2.trans ((hu_mono.monotone (Fin.le_last _)).trans_eq hut)⟩
            have huk_mem : u k.castSucc ∈ Set.Icc (0 : ℝ≥0) t :=
              ⟨bot_le, (hu_mono.monotone (Fin.le_last _)).trans_eq hut⟩
            have hdist : dist s (u k.castSucc) < δ := by
              rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
              have hsl : (s : ℝ) - (u k.castSucc : ℝ) ≤ (u k.succ : ℝ) - (u k.castSucc : ℝ) :=
                sub_le_sub_right (NNReal.coe_le_coe.mpr hs.2) _
              exact (hsl.trans (hu_mesh k)).trans_lt h_small
            have hgs := (hδ s hs_mem (u k.castSucc) huk_mem hdist).le
            rw [Real.dist_eq] at hgs
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul hgs (hw_bdd n k ω) (abs_nonneg _) (by positivity)
      _ = (t : ℝ) * (η * Cw) := by
          have hsum : ∑ k : Fin grid.1, ∫ s in Set.Ioc (u k.castSucc) (u k.succ),
              η * Cw ∂timeMeasure =
              ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (η * Cw) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le))]
          rw [hsum, ← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]
      _ < ε := by
          dsimp only [η]
          have hden : (0 : ℝ) < (Cw + 1) * (t : ℝ) + 1 := by positivity
          calc (t : ℝ) * (ε / ((Cw + 1) * (t : ℝ) + 1) * Cw)
              = ε * ((Cw * (t : ℝ)) / ((Cw + 1) * (t : ℝ) + 1)) := by ring
            _ < ε * 1 := by
                refine mul_lt_mul_of_pos_left ?_ hε
                rw [div_lt_one hden]; nlinarith [show (0 : ℝ) ≤ t from NNReal.coe_nonneg _]
            _ = ε := mul_one _

lemma interval_ft_sub_grid_tendsto
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) :
    Tendsto (fun n ↦
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
      ∫ ω, |∑ k : Fin grid.1,
        ((∫ θ in (0 : ℝ)..1,
          F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) -
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))| ∂μ)
      atTop (𝓝 0) := by
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  have hX_meas : ∀ s, StronglyMeasurable (X s) := fun s ↦
    (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) s).mono (ℱ.le s)
  conv_rhs => rw [← show (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * F.bound * (t : ℝ)) ?_
    (integrable_const _) ?_ ?_
  · intro n
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hsm : StronglyMeasurable (fun ω ↦ ∑ k : Fin grid.1,
        ((∫ θ in (0 : ℝ)..1,
          F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) -
        ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
      have hcont : Continuous (fun (p : MultiState d × ℝ) ↦
          F.ft ((u k.castSucc : ℝ) + p.2 * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) p.1 *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) :=
        (F.continuous_ft.comp ((continuous_const.add
          (continuous_snd.mul continuous_const)).prodMk continuous_fst)).mul continuous_const
      have h_int_cont : Continuous (fun y : MultiState d ↦ ∫ θ in (0 : ℝ)..1,
          F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) y *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1
      have h1 : StronglyMeasurable (fun ω ↦ ∫ θ in (0 : ℝ)..1,
          F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) (X (u k.succ) ω) *
            ((u k.succ : ℝ) - (u k.castSucc : ℝ))) :=
        h_int_cont.comp_stronglyMeasurable (hX_meas (u k.succ))
      have h2 : StronglyMeasurable (fun ω ↦
          ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) :=
        continuous_const.mul (F.continuous_ft.comp (continuous_const.prodMk continuous_id))
          |>.comp_stronglyMeasurable (hX_meas (u k.castSucc))
      exact h1.sub h2
    exact (continuous_abs.comp_stronglyMeasurable hsm).aestronglyMeasurable
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_abs]
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hu0 : u 0 = 0 := grid.2.2.2.2.1
    have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
    have hu_mono : StrictMono u := grid.2.2.2.1
    calc |∑ k : Fin grid.1, _|
        ≤ ∑ k : Fin grid.1, |((∫ θ in (0 : ℝ)..1,
            F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))
              (X (u k.succ) ω) * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) -
            ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * (2 * F.bound) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let Δu : ℝ := (u k.succ : ℝ) - (u k.castSucc : ℝ)
          have hΔu : 0 ≤ Δu := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
            (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le)
          have h_rw : (∫ θ in (0 : ℝ)..1, F.ft ((u k.castSucc : ℝ) + θ * Δu)
              (X (u k.succ) ω) * Δu) - Δu * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) =
              ∫ θ in (0 : ℝ)..1, (F.ft ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω) -
                F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * Δu := by
            have hc : (∫ _ in (0 : ℝ)..1, F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) * Δu) =
                Δu * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) := by
              simp [intervalIntegral.integral_const]; ring
            rw [← hc, ← intervalIntegral.integral_sub]
            · refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
            · exact ((F.continuous_ft.comp ((continuous_const.add
                (continuous_id.mul continuous_const)).prodMk continuous_const)).mul
                continuous_const).intervalIntegrable 0 1
            · exact continuous_const.intervalIntegrable 0 1
          rw [h_rw]
          calc |∫ θ in (0 : ℝ)..1, _|
              ≤ ∫ θ in (0 : ℝ)..1, |(F.ft ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω) -
                  F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * Δu| :=
                intervalIntegral.abs_integral_le_integral_abs (by norm_num)
            _ ≤ ∫ θ in (0 : ℝ)..1, Δu * (2 * F.bound) := by
                refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ _ ↦ ?_
                · exact ((Continuous.abs ((F.continuous_ft.comp ((continuous_const.add
                    (continuous_id.mul continuous_const)).prodMk continuous_const) |>.sub
                    continuous_const).mul continuous_const))).intervalIntegrable 0 1
                · rw [abs_mul, abs_of_nonneg hΔu]
                  have hb1 := F.ft_bound ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω)
                  have hb2 := F.ft_bound (u k.castSucc : ℝ) (X (u k.castSucc) ω)
                  calc |F.ft _ _ - F.ft _ _| * Δu
                      ≤ (2 * F.bound) * Δu :=
                        mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hΔu
                    _ = Δu * (2 * F.bound) := mul_comm _ _
            _ = Δu * (2 * F.bound) := by simp [intervalIntegral.integral_const]
      _ = 2 * F.bound * (t : ℝ) := by
          rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]; ring
  · refine ae_of_all _ fun ω ↦ ?_
    have hXc : ContinuousOn (fun s : ℝ≥0 ↦ X s ω) (Set.Icc 0 t) :=
      (stepMultiProcess_continuous hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ω).continuousOn
    obtain ⟨Rω, hRω⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hXc
    let Kω : Set (ℝ × MultiState d) :=
      Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Metric.closedBall (0 : MultiState d) Rω
    have hKω : IsCompact Kω := isCompact_Icc.prod (ProperSpace.isCompact_closedBall 0 Rω)
    have huc_ft := Metric.uniformContinuousOn_iff.mp
      (hKω.uniformContinuousOn_of_continuous F.continuous_ft.continuousOn)
    have huc_X := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hXc)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / ((t : ℝ) + 1)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc_ft η (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_X δ₁ hδ₁_pos
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos (show (0 : ℝ) < t from ht0))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs]
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hu0 : u 0 = 0 := grid.2.2.2.2.1
    have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
    have hu_mono : StrictMono u := grid.2.2.2.1
    have hu_mesh : ∀ k : Fin grid.1,
        (u k.succ : ℝ) - (u k.castSucc : ℝ) ≤ (t : ℝ) / ((n : ℝ) + 1) := by
      intro k; simpa [Nat.cast_add, Nat.cast_one] using grid.2.2.2.2.2.2.1 k
    have h_small : (t : ℝ) / ((n : ℝ) + 1) < δ := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      calc (t : ℝ) / ((n : ℝ) + 1) = (t : ℝ) * (1 / ((n : ℝ) + 1)) := by ring
        _ ≤ (t : ℝ) * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ < (t : ℝ) * (δ / (t : ℝ)) := mul_lt_mul_of_pos_left hN ht0
        _ = δ := mul_div_cancel₀ _ (ne_of_gt ht0)
    calc |∑ k : Fin grid.1, _|
        ≤ ∑ k : Fin grid.1, |((∫ θ in (0 : ℝ)..1,
            F.ft ((u k.castSucc : ℝ) + θ * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))
              (X (u k.succ) ω) * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) -
            ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * η := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let Δu : ℝ := (u k.succ : ℝ) - (u k.castSucc : ℝ)
          have hΔu : 0 ≤ Δu := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
            (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le)
          have hΔu_lt : Δu < δ := (hu_mesh k).trans_lt h_small
          have h_rw : (∫ θ in (0 : ℝ)..1, F.ft ((u k.castSucc : ℝ) + θ * Δu)
              (X (u k.succ) ω) * Δu) - Δu * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) =
              ∫ θ in (0 : ℝ)..1, (F.ft ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω) -
                F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * Δu := by
            have hc : (∫ _ in (0 : ℝ)..1, F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) * Δu) =
                Δu * F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω) := by
              simp [intervalIntegral.integral_const]; ring
            rw [← hc, ← intervalIntegral.integral_sub]
            · refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
            · exact ((F.continuous_ft.comp ((continuous_const.add
                (continuous_id.mul continuous_const)).prodMk continuous_const)).mul
                continuous_const).intervalIntegrable 0 1
            · exact continuous_const.intervalIntegrable 0 1
          rw [h_rw]
          calc |∫ θ in (0 : ℝ)..1, _|
              ≤ ∫ θ in (0 : ℝ)..1, |(F.ft ((u k.castSucc : ℝ) + θ * Δu) (X (u k.succ) ω) -
                  F.ft (u k.castSucc : ℝ) (X (u k.castSucc) ω)) * Δu| :=
                intervalIntegral.abs_integral_le_integral_abs (by norm_num)
            _ ≤ ∫ θ in (0 : ℝ)..1, Δu * η := by
                refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ hθ ↦ ?_
                · exact ((Continuous.abs ((F.continuous_ft.comp ((continuous_const.add
                    (continuous_id.mul continuous_const)).prodMk continuous_const) |>.sub
                    continuous_const).mul continuous_const))).intervalIntegrable 0 1
                · have h_uks_mem : u k.succ ∈ Set.Icc (0 : ℝ≥0) t :=
                    ⟨bot_le, (hu_mono.monotone (Fin.le_last _)).trans_eq hut⟩
                  have h_ukc_mem : u k.castSucc ∈ Set.Icc (0 : ℝ≥0) t :=
                    ⟨bot_le, (hu_mono.monotone (Fin.le_last _)).trans_eq hut⟩
                  have h_in1 : (((u k.castSucc : ℝ) + θ * Δu), X (u k.succ) ω) ∈ Kω := by
                    refine ⟨⟨by nlinarith [hθ.1, hΔu, NNReal.coe_nonneg (u k.castSucc)],
                      by nlinarith [hθ.2, hΔu, NNReal.coe_le_coe.mpr h_uks_mem.2]⟩, ?_⟩
                    rw [Metric.mem_closedBall, dist_zero_right]
                    exact hRω _ h_uks_mem
                  have h_in2 : ((u k.castSucc : ℝ), X (u k.castSucc) ω) ∈ Kω := by
                    refine ⟨⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr h_ukc_mem.2⟩, ?_⟩
                    rw [Metric.mem_closedBall, dist_zero_right]
                    exact hRω _ h_ukc_mem
                  have hdist_u : dist (u k.succ) (u k.castSucc) < δ₂ := by
                    rw [NNReal.dist_eq, abs_of_nonneg hΔu]
                    exact hΔu_lt.trans_le (min_le_right _ _)
                  have hdist_X : dist (X (u k.succ) ω) (X (u k.castSucc) ω) < δ₁ :=
                    hδ₂ _ h_uks_mem _ h_ukc_mem hdist_u
                  have hdist_prod : dist (((u k.castSucc : ℝ) + θ * Δu), X (u k.succ) ω)
                      ((u k.castSucc : ℝ), X (u k.castSucc) ω) < δ₁ := by
                    rw [Prod.dist_eq, max_lt_iff]
                    refine ⟨?_, hdist_X⟩
                    rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
                      abs_of_nonneg hθ.1, abs_of_nonneg hΔu]
                    nlinarith [hθ.2, hΔu_lt.trans_le (min_le_left _ _)]
                  have hft_sm := (hδ₁ _ h_in1 _ h_in2 hdist_prod).le
                  rw [Real.dist_eq] at hft_sm
                  rw [abs_mul, abs_of_nonneg hΔu]
                  exact (mul_le_mul_of_nonneg_right hft_sm hΔu).trans_eq (mul_comm _ _)
            _ = Δu * η := by simp [intervalIntegral.integral_const]
      _ = (t : ℝ) * η := by rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]
      _ < ε := by
          dsimp only [η]
          calc (t : ℝ) * (ε / ((t : ℝ) + 1)) = ε * ((t : ℝ) / ((t : ℝ) + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
            _ = ε := mul_one _

lemma quad_drift_noise_tendsto
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (_hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) :
    Tendsto (fun n ↦
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
      ∫ ω, |∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        (stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
        (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)| ∂μ)
      atTop (𝓝 0) := by
  let CU := ∑ a, simpleCoeffBound (U a).val
  have hCU0 : 0 ≤ CU := Finset.sum_nonneg fun _ _ ↦ simpleCoeffBound_nonneg _
  let CV := ∑ a, ∑ i, simpleCoeffBound (V a i).val
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ simpleCoeffBound_nonneg _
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
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  let M : ℝ := (1 / 2 : ℝ) * (d : ℝ) ^ 2 * F.bound
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) F.bound_nonneg
  have h_le : ∀ n,
      (let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      ∫ ω, |∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        (stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
        (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)| ∂μ) ≤
      M * (CU ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1))) +
        2 * (m : ℝ) * CU * CV * ((t : ℝ) * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)))) := by
    intro n
    dsimp only
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    have hu0 : u 0 = 0 := grid.2.2.2.2.1
    have hut : u (Fin.last grid.1) = t := grid.2.2.2.2.2.1
    have hu_mono : StrictMono u := grid.2.2.2.1
    have hu_mesh : ∀ k : Fin grid.1,
        (u k.succ : ℝ) - (u k.castSucc : ℝ) ≤ (t : ℝ) / ((n : ℝ) + 1) := by
      intro k; simpa [Nat.cast_add, Nat.cast_one] using grid.2.2.2.2.2.2.1 k
    let g_maj : Ω → ℝ := fun ω ↦ ∑ k : Fin grid.1, M *
      (CU ^ 2 * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) ^ 2 +
        2 * CU * CV * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω|)
    have h_w_int : ∀ (k : Fin grid.1) (j : Fin m),
        Integrable (fun ω ↦ |W j (u k.succ) ω - W j (u k.castSucc) ω|) μ :=
      fun k j ↦ ((hW.increment_memLp_four j
        (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le).mono_exponent
        (by norm_num)).integrable one_le_two |>.abs
    have h_gmaj_int : Integrable g_maj μ := by
      refine integrable_finsetSum _ fun k _ ↦ (Integrable.const_mul ?_ M)
      refine (integrable_const _).add ?_
      exact (integrable_finsetSum _ fun j _ ↦ h_w_int k j).const_mul _
    have h_pw : ∀ ω, |∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        (stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ))) +
        stepCoeff (U a).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
          (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
            (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
        (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
            (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
          (stepCoeff (U b).val u t k ω * ((u k.succ : ℝ) - (u k.castSucc : ℝ)))) *
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b)| ≤ g_maj ω := by
      intro ω
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      let Δu : ℝ := (u k.succ : ℝ) - (u k.castSucc : ℝ)
      have hΔu : 0 ≤ Δu := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      have h_ab : ∀ a b,
          |((stepCoeff (U a).val u t k ω * Δu * (stepCoeff (U b).val u t k ω * Δu) +
            stepCoeff (U a).val u t k ω * Δu *
              (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
                (W j (u k.succ) ω - W j (u k.castSucc) ω)) +
            (∑ i : Fin m, stepCoeff (V a i).val u t k ω *
                (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
              (stepCoeff (U b).val u t k ω * Δu)) *
            F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b))| ≤
          F.bound * (CU ^ 2 * Δu ^ 2 + 2 * CU * CV * Δu *
            ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω|) := by
        intro a b
        have h_rhs0 : 0 ≤ CU ^ 2 * Δu ^ 2 + 2 * CU * CV * Δu *
            ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω| :=
          add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCU0) hCV0) hΔu)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        rw [abs_mul]
        refine (mul_le_mul ?_ (fxx_basis_abs_le F _ _ a b) (abs_nonneg _) h_rhs0).trans_eq
          (mul_comm _ _)
        have ht1 : |stepCoeff (U a).val u t k ω * Δu * (stepCoeff (U b).val u t k ω * Δu)| ≤
            CU ^ 2 * Δu ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hΔu]
          calc |stepCoeff (U a).val u t k ω| * Δu * (|stepCoeff (U b).val u t k ω| * Δu)
              ≤ CU * Δu * (CU * Δu) := mul_le_mul
                  (mul_le_mul_of_nonneg_right (hCU a u t k ω) hΔu)
                  (mul_le_mul_of_nonneg_right (hCU b u t k ω) hΔu)
                  (mul_nonneg (abs_nonneg _) hΔu) (mul_nonneg hCU0 hΔu)
            _ = CU ^ 2 * Δu ^ 2 := by ring
        have ht2 : |stepCoeff (U a).val u t k ω * Δu *
            (∑ j : Fin m, stepCoeff (V b j).val u t k ω *
              (W j (u k.succ) ω - W j (u k.castSucc) ω))| ≤
            CU * CV * Δu * ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hΔu]
          have h_sum_v : |∑ j : Fin m, stepCoeff (V b j).val u t k ω *
                (W j (u k.succ) ω - W j (u k.castSucc) ω)| ≤
              CV * ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hCV b j u t k ω) (abs_nonneg _)
          calc |stepCoeff (U a).val u t k ω| * Δu *
                |∑ j : Fin m, stepCoeff (V b j).val u t k ω *
                  (W j (u k.succ) ω - W j (u k.castSucc) ω)|
              ≤ (CU * Δu) * (CV * ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω|) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hCU a u t k ω) hΔu) h_sum_v
                  (abs_nonneg _) (mul_nonneg hCU0 hΔu)
            _ = CU * CV * Δu * ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω| := by ring
        have ht3 : |(∑ i : Fin m, stepCoeff (V a i).val u t k ω *
              (W i (u k.succ) ω - W i (u k.castSucc) ω)) *
            (stepCoeff (U b).val u t k ω * Δu)| ≤
            CU * CV * Δu * ∑ i : Fin m, |W i (u k.succ) ω - W i (u k.castSucc) ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hΔu]
          have h_sum_v : |∑ i : Fin m, stepCoeff (V a i).val u t k ω *
                (W i (u k.succ) ω - W i (u k.castSucc) ω)| ≤
              CV * ∑ i : Fin m, |W i (u k.succ) ω - W i (u k.castSucc) ω| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hCV a i u t k ω) (abs_nonneg _)
          calc |∑ i : Fin m, stepCoeff (V a i).val u t k ω *
                  (W i (u k.succ) ω - W i (u k.castSucc) ω)| *
                (|stepCoeff (U b).val u t k ω| * Δu)
              ≤ (CV * ∑ i : Fin m, |W i (u k.succ) ω - W i (u k.castSucc) ω|) * (CU * Δu) :=
                mul_le_mul h_sum_v (mul_le_mul_of_nonneg_right (hCU b u t k ω) hΔu)
                  (mul_nonneg (abs_nonneg _) hΔu)
                  (mul_nonneg hCV0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            _ = CU * CV * Δu * ∑ i : Fin m, |W i (u k.succ) ω - W i (u k.castSucc) ω| := by ring
        calc |_+_+_|
            ≤ |_| + |_| + |_| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ CU ^ 2 * Δu ^ 2 + _ + _ := add_le_add (add_le_add ht1 ht2) ht3
          _ = _ := by ring
      calc (1 / 2 : ℝ) * ∑ a : Fin d, |∑ b : Fin d, _|
          ≤ (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, |(_ : ℝ)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
              (by positivity)
        _ ≤ (1 / 2 : ℝ) * ∑ _a : Fin d, ∑ _b : Fin d,
              F.bound * (CU ^ 2 * Δu ^ 2 + 2 * CU * CV * Δu *
                ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
              Finset.sum_le_sum fun b _ ↦ h_ab a b) (by positivity)
        _ = M * (CU ^ 2 * Δu ^ 2 + 2 * CU * CV * Δu *
              ∑ j : Fin m, |W j (u k.succ) ω - W j (u k.castSucc) ω|) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
            ring
    calc ∫ ω, |_| ∂μ
        ≤ ∫ ω, g_maj ω ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_gmaj_int
            (ae_of_all _ h_pw)
      _ = ∑ k : Fin grid.1, M * (CU ^ 2 * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) ^ 2 +
            2 * CU * CV * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              ∑ j : Fin m, ∫ ω, |W j (u k.succ) ω - W j (u k.castSucc) ω| ∂μ) := by
          rw [integral_finsetSum _ fun k _ ↦ (Integrable.const_mul ?_ M)]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_const_mul,
              integral_add (integrable_const _)
                ((integrable_finsetSum _ fun j _ ↦ h_w_int k j).const_mul _),
              integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ h_w_int k j]
          · exact (integrable_const _).add
              ((integrable_finsetSum _ fun j _ ↦ h_w_int k j).const_mul _)
      _ ≤ ∑ k : Fin grid.1, M * (CU ^ 2 * (((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              ((t : ℝ) / ((n : ℝ) + 1))) +
            2 * CU * CV * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              ((m : ℝ) * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)))) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ hM0
          let Δu : ℝ := (u k.succ : ℝ) - (u k.castSucc : ℝ)
          have hΔu : 0 ≤ Δu := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
            (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le)
          have hΔu_le : Δu ≤ (t : ℝ) / ((n : ℝ) + 1) := hu_mesh k
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (by nlinarith [hΔu, hΔu_le]) (sq_nonneg _)
          · refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCU0) hCV0) hΔu)
            calc ∑ j : Fin m, ∫ ω, |W j (u k.succ) ω - W j (u k.castSucc) ω| ∂μ
                ≤ ∑ _j : Fin m, Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have h_w2 : ∫ ω, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 ∂μ = Δu := by
                    have hle := (hu_mono k.castSucc_lt_succ).le
                    simpa [Δu, max_eq_left hle, min_eq_right hle] using
                      MathFin.ItoIsometryAdapted.integral_increment_sq
                        (hW.brownian j).toIsPreBrownianReal hle
                  calc ∫ ω, |W j (u k.succ) ω - W j (u k.castSucc) ω| ∂μ
                      ≤ Real.sqrt (∫ ω, (W j (u k.succ) ω - W j (u k.castSucc) ω) ^ 2 ∂μ) :=
                        abs_integral_le_sqrt_integral_sq
                          ((hW.increment_memLp_four j
                            (hu_mono (Fin.castSucc_lt_succ (n := grid.1))).le).mono_exponent
                            (by norm_num))
                    _ = Real.sqrt Δu := by rw [h_w2]
                    _ ≤ Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hΔu_le
              _ = (m : ℝ) * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
      _ = M * (CU ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1))) +
            2 * (m : ℝ) * CU * CV * ((t : ℝ) * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)))) := by
          have h_sum1 : ∑ k : Fin grid.1, M * (CU ^ 2 * (((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
              ((t : ℝ) / ((n : ℝ) + 1))) +
              2 * CU * CV * ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                ((m : ℝ) * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)))) =
              ∑ k : Fin grid.1, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) *
                (M * (CU ^ 2 * ((t : ℝ) / ((n : ℝ) + 1)) +
                  2 * (m : ℝ) * CU * CV * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1)))) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h_sum1, ← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]
          ring
  have h_top : Tendsto (fun n : ℕ ↦ M * (CU ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1))) +
      2 * (m : ℝ) * CU * CV * ((t : ℝ) * Real.sqrt ((t : ℝ) / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
    have htn : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ).atTop_add tendsto_const_nhds)
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((t : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp htn
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul htn)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul hsqrt)))
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_le h_top

private lemma qv_fluctuations_ij_l2_mem
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {CV : ℝ} (hCV0 : 0 ≤ CV)
    (hCV : ∀ a i {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (V a i).val ts t' k' ω| ≤ CV)
    {t : ℝ≥0} {K : ℕ} {u : Fin (K + 1) → ℝ≥0} (hu_mono : StrictMono u)
    (hu0 : u 0 = 0) (hut : u (Fin.last K) = t)
    {meshBound : ℝ} (hmesh : ∀ k : Fin K, (u k.succ : ℝ) - (u k.castSucc : ℝ) ≤ meshBound)
    (a b : Fin d) (i j : Fin m) :
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    let q : Ω → ℝ := fun ω ↦ ∑ k : Fin K,
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
        stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
        ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
          (W j (u k.succ) ω - W j (u k.castSucc) ω) -
          (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))
    MemLp q 2 μ ∧ ∫ ω, (q ω) ^ 2 ∂μ ≤ 3 * (F.bound * CV ^ 2) ^ 2 * ((t : ℝ) * meshBound) := by
  intro X q
  let C : ℝ := F.bound * CV ^ 2
  have hC : 0 ≤ C := mul_nonneg F.bound_nonneg (sq_nonneg _)
  have h_l2 : ∫ ω, (q ω) ^ 2 ∂μ ≤ 3 * C ^ 2 * ((t : ℝ) * meshBound) := by
    let c : Fin K → Ω → ℝ := fun k ω ↦
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
        stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω
    have hc_m : ∀ k, StronglyMeasurable[ℱ (u k.castSucc)] (c k) := by
      intro k
      have hX_s := stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
        (fun a i ↦ (V a i).val) (u k.castSucc)
      let _ : MeasurableSpace Ω := (ℱ (u k.castSucc) : MeasurableSpace Ω)
      have hpair : StronglyMeasurable[ℱ (u k.castSucc)]
          (fun ω ↦ ((u k.castSucc : ℝ), X (u k.castSucc) ω)) :=
        (stronglyMeasurable_const (b := (u k.castSucc : ℝ))).prodMk hX_s
      have hcont : Continuous (fun p : ℝ × MultiState d ↦
          F.fxx p.1 p.2 (basisVec d a) (basisVec d b)) :=
        (F.continuous_fxx.clm_apply continuous_const).clm_apply continuous_const
      have hv1 := stepCoeff_stronglyMeasurable (V a i).val u hu_mono t k
      have hv2 := stepCoeff_stronglyMeasurable (V b j).val u hu_mono t k
      exact ((hcont.comp_stronglyMeasurable hpair).mul hv1).mul hv2
    have hc_b : ∀ k ω, |c k ω| ≤ C := by
      intro k ω
      rw [abs_mul, abs_mul]
      calc |F.fxx _ _ (basisVec d a) (basisVec d b)| *
            |stepCoeff (V a i).val u t k ω| * |stepCoeff (V b j).val u t k ω|
          ≤ F.bound * CV * CV := mul_le_mul
              (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a i u t k ω)
                (abs_nonneg _) F.bound_nonneg)
              (hCV b j u t k ω) (abs_nonneg _) (mul_nonneg F.bound_nonneg hCV0)
        _ = C := by dsimp only [C]; ring
    have hsum_sq : ∑ k : Fin K, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) ^ 2 ≤
        (t : ℝ) * meshBound := by
      calc ∑ k : Fin K, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) ^ 2
          ≤ ∑ k : Fin K, ((u k.succ : ℝ) - (u k.castSucc : ℝ)) * meshBound := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hΔ : 0 ≤ (u k.succ : ℝ) - (u k.castSucc : ℝ) := sub_nonneg.mpr
              (NNReal.coe_le_coe.mpr (hu_mono (Fin.castSucc_lt_succ (n := K))).le)
            nlinarith [hmesh k]
        _ = (t : ℝ) * meshBound := by rw [← Finset.sum_mul, sum_grid_diff_eq u hu0 hut]
    by_cases hij : i = j
    · subst hij
      simp only [q, ↓reduceIte, ← sq]
      exact (integral_diag_qv_sum_le hW i hu_mono hc_m hC hc_b).trans <|
        (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C]) (Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
    · simp only [q, hij, ↓reduceIte, sub_zero]
      exact (integral_cross_qv_sum_le hW hij hu_mono hc_m hC hc_b).trans
        (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
  have h_mem : MemLp q 2 μ := by
    have hq_fn : q = ∑ k : Fin K, fun ω ↦
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
            (W j (u k.succ) ω - W j (u k.castSucc) ω) -
            (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0)) := by
      ext ω; simp [q]
    rw [hq_fn]
    refine memLp_finsetSum' Finset.univ fun k _ ↦ ?_
    have hX_s := (stepMultiProcess_stronglyAdapted hW hX₀ (fun a ↦ (U a).val)
      (fun a i ↦ (V a i).val) (u k.castSucc)).mono (ℱ.le _)
    have hc_m : StronglyMeasurable (fun ω ↦
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω) :=
      (((Continuous.clm_apply (Continuous.clm_apply
        (F.continuous_fxx.comp (continuous_const.prodMk continuous_id)) continuous_const)
        continuous_const).comp_stronglyMeasurable hX_s).mul
        ((stepCoeff_stronglyMeasurable (V a i).val u hu_mono t k).mono (ℱ.le _))).mul
        ((stepCoeff_stronglyMeasurable (V b j).val u hu_mono t k).mono (ℱ.le _))
    have hc_bdd : ∀ ω, ‖F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a)
        (basisVec d b) * stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω‖ ≤ C := by
      intro ω; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ F.bound * CV * CV := mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b)
              (hCV a i u t k ω) (abs_nonneg _) F.bound_nonneg) (hCV b j u t k ω)
              (abs_nonneg _) (mul_nonneg F.bound_nonneg hCV0)
        _ = C := by dsimp only [C]; ring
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
    have h_diff : MemLp (fun ω ↦ (W i (u k.succ) ω - W i (u k.castSucc) ω) *
        (W j (u k.succ) ω - W j (u k.castSucc) ω) -
        (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0)) 2 μ :=
      h_prod.sub (memLp_const _)
    refine (h_diff.const_mul C).mono
      (hc_m.aestronglyMeasurable.mul h_diff.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul C, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using hc_bdd ω) (abs_nonneg _)
  exact ⟨h_mem, h_l2⟩

lemma qv_fluctuations_tendsto
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (ht0 : 0 < t) :
    Tendsto (fun n ↦
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      let u := grid.2.1
      let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
      ∫ ω, |∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
        ∑ i : Fin m, ∑ j : Fin m,
          F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
            stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
            ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
              (W j (u k.succ) ω - W j (u k.castSucc) ω) -
              (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))| ∂μ)
      atTop (𝓝 0) := by
  let CV := ∑ a, ∑ i, simpleCoeffBound (V a i).val
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ simpleCoeffBound_nonneg _
  have hCV : ∀ a i {N : ℕ} (ts : Fin (N + 1) → NNReal) (t' : NNReal) (k' : Fin N) (ω : Ω),
      |stepCoeff (V a i).val ts t' k' ω| ≤ CV := fun a i _ ts t' k' ω ↦
    (stepCoeff_abs_le_simpleCoeffBound _ ts t' k' ω).trans <|
      (Finset.single_le_sum (fun j _ ↦ simpleCoeffBound_nonneg (V a j).val)
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun x _ ↦
          Finset.sum_nonneg fun j _ ↦ simpleCoeffBound_nonneg (V x j).val) (Finset.mem_univ a))
  let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
  let C : ℝ := F.bound * CV ^ 2
  let q_ij : ℕ → Fin d → Fin d → Fin m → Fin m → Ω → ℝ := fun n a b i j ω ↦
    let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
      (Nat.succ_pos n)
    let u := grid.2.1
    ∑ k : Fin grid.1,
      F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
        stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
        ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
          (W j (u k.succ) ω - W j (u k.castSucc) ω) -
          (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))
  have h_mem_l2 : ∀ n a b i j,
      MemLp (q_ij n a b i j) 2 μ ∧
      ∫ ω, (q_ij n a b i j ω) ^ 2 ∂μ ≤ 3 * C ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1))) :=
    fun n a b i j ↦ by
      let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
        (Nat.succ_pos n)
      exact qv_fluctuations_ij_l2_mem hW T F hX₀ U V hCV0 hCV grid.2.2.2.1
        grid.2.2.2.2.1 grid.2.2.2.2.2.1
        (fun k ↦ by simpa [Nat.cast_add, Nat.cast_one] using grid.2.2.2.2.2.2.1 k) a b i j
  have h_each : ∀ a b i j, Tendsto (fun n ↦ ∫ ω, |q_ij n a b i j ω| ∂μ) atTop (𝓝 0) := by
    intro a b i j
    have h_l1 : ∀ n, ∫ ω, |q_ij n a b i j ω| ∂μ ≤
        Real.sqrt (3 * C ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1)))) := fun n ↦
      (abs_integral_le_sqrt_integral_sq (h_mem_l2 n a b i j).1).trans
        (Real.sqrt_le_sqrt (h_mem_l2 n a b i j).2)
    have h_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (3 * C ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1)))))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 3 * C ^ 2 * ((t : ℝ) * ((t : ℝ) / ((n : ℝ) + 1))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := 3 * C ^ 2)).mul
          ((tendsto_const_nhds (x := (t : ℝ))).mul h1)
        simpa only [mul_zero] using h2
      rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hdiv
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) h_l1 h_lim
  have h_sum_lim : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m,
      ∑ j : Fin m, ∫ ω, |q_ij n a b i j ω| ∂μ) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum Finset.univ fun b _ ↦
        tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦ h_each a b i j
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hs
    simpa only [Finset.sum_const_zero, mul_zero] using hmul
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h_sum_lim
  dsimp only
  let grid := refinedGrid (fun a ↦ (U a).val) (fun a i ↦ (V a i).val) ht0 (n + 1)
    (Nat.succ_pos n)
  let u := grid.2.1
  have h_eq : ∀ ω, ∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
      ∑ i : Fin m, ∑ j : Fin m,
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
            (W j (u k.succ) ω - W j (u k.castSucc) ω) -
            (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0)) =
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m, q_ij n a b i j ω := by
    intro ω
    rw [← Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin grid.1)))]
    rfl
  have h_eq' : (fun ω ↦ |∑ k : Fin grid.1, (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d,
      ∑ i : Fin m, ∑ j : Fin m,
        F.fxx (u k.castSucc : ℝ) (X (u k.castSucc) ω) (basisVec d a) (basisVec d b) *
          stepCoeff (V a i).val u t k ω * stepCoeff (V b j).val u t k ω *
          ((W i (u k.succ) ω - W i (u k.castSucc) ω) *
            (W j (u k.succ) ω - W j (u k.castSucc) ω) -
            (if i = j then ((u k.succ : ℝ) - (u k.castSucc : ℝ)) else 0))|) =
      fun ω ↦ (1 / 2 : ℝ) * |∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m,
        q_ij n a b i j ω| := by
    ext ω; rw [h_eq ω, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  rw [h_eq', integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_int_abs : ∀ a b i j, Integrable (fun ω ↦ |q_ij n a b i j ω|) μ :=
    fun a b i j ↦ ((h_mem_l2 n a b i j).1.integrable one_le_two).abs
  calc ∫ ω, |∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m, q_ij n a b i j ω| ∂μ
      ≤ ∫ ω, ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m, |q_ij n a b i j ω| ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) ?_ (ae_of_all _ fun ω ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                Finset.abs_sum_le_sum_abs _ _))))
        exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_int_abs a b i j
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m, ∫ ω, |q_ij n a b i j ω| ∂μ := by
        rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_int_abs a b i j]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ h_int_abs a b i j]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_int_abs a b i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ h_int_abs a b i j

lemma continuousOn_setIntegral_Ioc_timeMeasure (T : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg_int : IntegrableOn g (Set.Ioc 0 T) timeMeasure) {C : ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ s ≤ T, |g s| ≤ C) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, g s ∂timeMeasure) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  refine ⟨ε / (C + 1), by positivity, fun t ht hdist ↦ ?_⟩
  have h_diff : ∀ {a b : ℝ≥0}, a ≤ b → b ≤ T →
      |∫ s in Set.Ioc (0 : ℝ≥0) b, g s ∂timeMeasure -
        ∫ s in Set.Ioc (0 : ℝ≥0) a, g s ∂timeMeasure| ≤ C * ((b : ℝ) - (a : ℝ)) := by
    intro a b hab hbT
    have ha0 : (0 : ℝ≥0) ≤ a := bot_le
    have h_uni : Set.Ioc (0 : ℝ≥0) b = Set.Ioc 0 a ∪ Set.Ioc a b :=
      (Set.Ioc_union_Ioc_eq_Ioc ha0 hab).symm
    have hint : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
        IntegrableOn g (Set.Ioc u v) timeMeasure := fun {u v} _ hvT ↦
      hg_int.mono_set (Set.Ioc_subset_Ioc bot_le hvT)
    rw [h_uni, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
      (hint ha0 (hab.trans hbT)) (hint hab hbT), add_sub_cancel_left]
    calc |∫ s in Set.Ioc a b, g s ∂timeMeasure|
        ≤ ∫ s in Set.Ioc a b, C ∂timeMeasure := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on (hint hab hbT).norm ?_ measurableSet_Ioc fun s hs ↦ ?_
          · rw [IntegrableOn, integrable_const_iff]
            exact Or.inr ⟨by
              rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
          · simpa [Real.norm_eq_abs] using hg_bdd s (hs.2.trans hbT)
      _ = C * ((b : ℝ) - (a : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), mul_comm]
  rw [Real.dist_eq]
  rw [NNReal.dist_eq] at hdist
  rcases le_total t t₀ with hle | hle
  · calc |∫ s in Set.Ioc 0 t, g s ∂timeMeasure - ∫ s in Set.Ioc 0 t₀, g s ∂timeMeasure|
        = |∫ s in Set.Ioc 0 t₀, g s ∂timeMeasure - ∫ s in Set.Ioc 0 t, g s ∂timeMeasure| :=
          abs_sub_comm _ _
      _ ≤ C * ((t₀ : ℝ) - (t : ℝ)) := h_diff hle ht₀.2
      _ ≤ C * |(t : ℝ) - (t₀ : ℝ)| :=
          mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hC
      _ < ε := by
          calc C * |(t : ℝ) - (t₀ : ℝ)| ≤ C * (ε / (C + 1)) := by
                rcases le_or_gt |(t : ℝ) - (t₀ : ℝ)| (ε / (C + 1)) with h' | _
                · exact mul_le_mul_of_nonneg_left h' hC
                · linarith
            _ < ε := by
                calc C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
                  _ < ε * 1 :=
                      mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
                  _ = ε := mul_one _
  · calc |∫ s in Set.Ioc 0 t, g s ∂timeMeasure - ∫ s in Set.Ioc 0 t₀, g s ∂timeMeasure|
        ≤ C * ((t : ℝ) - (t₀ : ℝ)) := h_diff hle ht.2
      _ ≤ C * |(t : ℝ) - (t₀ : ℝ)| := mul_le_mul_of_nonneg_left (le_abs_self _) hC
      _ < ε := by
          have h1 : |(t : ℝ) - (t₀ : ℝ)| < ε / (C + 1) := hdist
          calc C * |(t : ℝ) - (t₀ : ℝ)| ≤ C * (ε / (C + 1)) :=
                mul_le_mul_of_nonneg_left h1.le hC
            _ = ε * (C / (C + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
            _ = ε := mul_one _

lemma telescope_fin {K : ℕ} (g : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (g k.succ - g k.castSucc) = g (Fin.last K) - g 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin K, g k.succ = (∑ i : Fin (K + 1), g i) - g 0 := by
    rw [Fin.sum_univ_succ]; ring
  have h2 : ∑ k : Fin K, g k.castSucc = (∑ i : Fin (K + 1), g i) - g (Fin.last K) := by
    rw [Fin.sum_univ_castSucc]; ring
  rw [h1, h2]; ring

lemma multi_ito_diff_integrable
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0) (F : MultiItoSmoothData d)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (U : Fin d → TBoundedSP T ℱ) (V : Fin d → Fin m → TBoundedSP T ℱ)
    {t : ℝ≥0} (htT : t ≤ T) :
    let X := stepMultiProcess hW X₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
    let RHS : ℝ≥0 → Ω → ℝ := fun t ω ↦
      F.f 0 (X₀ ω) +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) +
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F
            (stepMultiProcess_isStronglyPredictable hW hX₀ (fun a ↦ (U a).val)
              (fun a i ↦ (V a i).val))
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) +
        ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
              ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure)
    Integrable (fun ω ↦ F.f (t : ℝ) (X t ω) - RHS t ω) μ := by
  intro X RHS
  have hX_pred : IsStronglyPredictable ℱ X :=
    stepMultiProcess_isStronglyPredictable hW hX₀ (fun a ↦ (U a).val) (fun a i ↦ (V a i).val)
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
  have hCV0 : 0 ≤ CV := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun i _ ↦ simpleCoeffBound_nonneg _
  have h_ft_meas :
      StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) ω ↦ F.ft (s : ℝ) (X s ω)) := by
    have hX_sm : StronglyMeasurable (Function.uncurry X) :=
      hX_pred.mono ℱ.predictable_le_prod
    have ht_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable
    exact F.continuous_ft.comp_stronglyMeasurable (ht_sm.prodMk hX_sm)
  have h_fx_meas : ∀ a, StronglyMeasurable
      (Function.uncurry fun (s : ℝ≥0) ω ↦ F.fx (s : ℝ) (X s ω) (basisVec d a)) := fun a ↦ by
    have hX_sm : StronglyMeasurable (Function.uncurry X) :=
      hX_pred.mono ℱ.predictable_le_prod
    have ht_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable
    exact (Continuous.clm_apply (F.continuous_fx.comp (continuous_fst.prodMk continuous_snd))
      continuous_const).comp_stronglyMeasurable (ht_sm.prodMk hX_sm)
  have h_fxx_meas : ∀ a b, StronglyMeasurable
      (Function.uncurry fun (s : ℝ≥0) ω ↦ F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b)) :=
    fun a b ↦ by
    have hX_sm : StronglyMeasurable (Function.uncurry X) :=
      hX_pred.mono ℱ.predictable_le_prod
    have ht_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable
    exact (Continuous.clm_apply (Continuous.clm_apply
      (F.continuous_fxx.comp (continuous_fst.prodMk continuous_snd)) continuous_const)
      continuous_const).comp_stronglyMeasurable (ht_sm.prodMk hX_sm)
  have h_ito_int : ∀ j : Fin m, Integrable (fun ω ↦
      itoContinuousMod T (hW.measurable j)
        (multiItoDiffCoeff T ℱ F hX_pred
          (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) μ := fun j ↦ by
    have hmod := itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
      (hW.continuous_eval j) (multiItoDiffCoeff T ℱ F hX_pred
        (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) htT
    exact ((Lp.memLp _).integrable one_le_two).congr hmod.symm
  have h_xt_l2 : Integrable (fun ω ↦ ‖X t ω - X₀ ω‖ ^ 2) μ :=
    stepMultiProcess_sub_zero_sq_integrable hW T hX₀ U V t
  have h_fdiff_int : Integrable (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) μ := by
    have h_sm : StronglyMeasurable (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) :=
      (F.continuous_f.comp (continuous_const.prodMk continuous_id)
        |>.comp_stronglyMeasurable (hX_meas t)).sub
        (F.continuous_f.comp (continuous_const.prodMk continuous_id)
          |>.comp_stronglyMeasurable (hX₀.mono (ℱ.le 0)))
    have h_maj : Integrable (fun ω ↦ F.bound * (t : ℝ) + F.bound * (1 + ‖X t ω - X₀ ω‖ ^ 2) +
        F.bound * ‖X t ω - X₀ ω‖ ^ 2) μ :=
      ((integrable_const _).add (((integrable_const _).add h_xt_l2).const_mul _)).add
        (h_xt_l2.const_mul _)
    refine h_maj.mono' h_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, taylor2_space_time F 0 (t : ℝ) (X₀ ω) (X t ω)]
    have h1 : |∫ θ in (0 : ℝ)..1, F.ft (0 + θ * ((t : ℝ) - 0)) (X t ω) * ((t : ℝ) - 0)| ≤
        F.bound * (t : ℝ) := by
      calc |∫ θ in (0 : ℝ)..1, _|
          ≤ ∫ θ in (0 : ℝ)..1, |F.ft (0 + θ * ((t : ℝ) - 0)) (X t ω) * ((t : ℝ) - 0)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _ in (0 : ℝ)..1, F.bound * (t : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ _ ↦ ?_
            · exact ((Continuous.abs ((F.continuous_ft.comp ((continuous_const.add
                (continuous_id.mul continuous_const)).prodMk continuous_const)).mul
                continuous_const))).intervalIntegrable 0 1
            · rw [sub_zero, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
              exact mul_le_mul_of_nonneg_right (F.ft_bound _ _) (NNReal.coe_nonneg _)
        _ = F.bound * (t : ℝ) := by simp [intervalIntegral.integral_const]
    have h2 : |F.fx 0 (X₀ ω) (X t ω - X₀ ω)| ≤ F.bound * (1 + ‖X t ω - X₀ ω‖ ^ 2) := by
      have hn := ContinuousLinearMap.le_opNorm (F.fx 0 (X₀ ω)) (X t ω - X₀ ω)
      rw [Real.norm_eq_abs] at hn
      have h1x : ‖X t ω - X₀ ω‖ ≤ 1 + ‖X t ω - X₀ ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X t ω - X₀ ω‖ - 1)]
      calc |F.fx 0 (X₀ ω) (X t ω - X₀ ω)|
          ≤ ‖F.fx 0 (X₀ ω)‖ * ‖X t ω - X₀ ω‖ := hn
        _ ≤ F.bound * ‖X t ω - X₀ ω‖ :=
            mul_le_mul_of_nonneg_right (F.fx_bound _ _) (norm_nonneg _)
        _ ≤ F.bound * (1 + ‖X t ω - X₀ ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1x F.bound_nonneg
    have h3 : |∫ θ in (0 : ℝ)..1, (1 - θ) *
        (F.fxx 0 (X₀ ω + θ • (X t ω - X₀ ω)) (X t ω - X₀ ω)) (X t ω - X₀ ω)| ≤
        F.bound * ‖X t ω - X₀ ω‖ ^ 2 := by
      calc |∫ θ in (0 : ℝ)..1, _|
          ≤ ∫ θ in (0 : ℝ)..1, |(1 - θ) *
              (F.fxx 0 (X₀ ω + θ • (X t ω - X₀ ω)) (X t ω - X₀ ω)) (X t ω - X₀ ω)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _ in (0 : ℝ)..1, F.bound * ‖X t ω - X₀ ω‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) fun θ hθ ↦ ?_
            · exact ((Continuous.abs ((continuous_const.sub continuous_id).mul
                (((F.continuous_fxx.comp (continuous_const.prodMk
                  (continuous_const.add (continuous_id.smul continuous_const)))).clm_apply
                  continuous_const).clm_apply continuous_const)))).intervalIntegrable 0 1
            · have h1θ : |1 - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
              have hn1 := ContinuousLinearMap.le_opNorm
                (F.fxx 0 (X₀ ω + θ • (X t ω - X₀ ω)) (X t ω - X₀ ω)) (X t ω - X₀ ω)
              have hn2 := ContinuousLinearMap.le_opNorm
                (F.fxx 0 (X₀ ω + θ • (X t ω - X₀ ω))) (X t ω - X₀ ω)
              rw [Real.norm_eq_abs] at hn1
              rw [abs_mul]
              calc |1 - θ| * |F.fxx 0 (X₀ ω + θ • (X t ω - X₀ ω)) (X t ω - X₀ ω)
                      (X t ω - X₀ ω)|
                  ≤ 1 * (F.bound * ‖X t ω - X₀ ω‖ ^ 2) := by
                    refine mul_le_mul h1θ ?_ (abs_nonneg _) zero_le_one
                    calc _ ≤ _ := hn1
                      _ ≤ (F.bound * ‖X t ω - X₀ ω‖) * ‖X t ω - X₀ ω‖ :=
                          mul_le_mul_of_nonneg_right
                            (hn2.trans (mul_le_mul_of_nonneg_right (F.fxx_bound _ _)
                              (norm_nonneg _))) (norm_nonneg _)
                      _ = _ := by ring
                _ = _ := one_mul _
        _ = F.bound * ‖X t ω - X₀ ω‖ ^ 2 := by simp [intervalIntegral.integral_const]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have h_time_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) μ := by
    have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (F.bound * (t : ℝ))).mono'
      h_ft_meas.integral_prod_left.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure|
        ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, F.bound ∂timeMeasure := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hc : ContinuousOn (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (X s ω)) (Set.Ioc 0 t) :=
            (F.continuous_ft.comp (NNReal.continuous_coe.prodMk (hX_cont ω))).continuousOn
          have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound) (Set.Ioc 0 t) timeMeasure := by
            rw [IntegrableOn, integrable_const_iff]
            exact Or.inr ⟨by
              rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
          refine setIntegral_mono_on (hconst.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
              simpa [Real.norm_eq_abs] using F.ft_bound (s : ℝ) (X s ω))).norm
            hconst measurableSet_Ioc fun s _ ↦ by
            simpa [Real.norm_eq_abs] using F.ft_bound (s : ℝ) (X s ω)
      _ = F.bound * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero,
            sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg _), mul_comm]
  have h_drift_int : Integrable (fun ω ↦ ∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
      F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) μ := by
    refine integrable_finsetSum _ fun a _ ↦ ?_
    have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (F.bound * CU * (t : ℝ))).mono'
      (((h_fx_meas a).mul ((U a).val.isStronglyPredictable.mono
        ℱ.predictable_le_prod)).integral_prod_left.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω) :=
      ((h_fx_meas a).comp_measurable (measurable_id.prodMk measurable_const)).mul
        (((U a).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const))
    have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CU) (Set.Ioc 0 t) timeMeasure := by
      rw [IntegrableOn, integrable_const_iff]
      exact Or.inr ⟨by
        rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hint1 : IntegrableOn (fun (s : ℝ≥0) ↦
        F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω) (Set.Ioc 0 t) timeMeasure :=
      hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCU a s ω) (abs_nonneg _)
            F.bound_nonneg)
    calc |∫ (s : ℝ≥0) in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure|
        ≤ ∫ (s : ℝ≥0) in Set.Ioc (0 : ℝ≥0) t, F.bound * CU ∂timeMeasure := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint1.norm hconst
            measurableSet_Ioc fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (fx_basis_abs_le F _ _ a) (hCU a s ω) (abs_nonneg _)
              F.bound_nonneg)
      _ = F.bound * CU * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero,
            sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg _), mul_comm]
  have h_trace_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d,
      ∑ b : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure) μ := by
    refine Integrable.const_mul (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_) _
    have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (F.bound * CV * CV * (t : ℝ))).mono'
      ((((h_fxx_meas a b).mul ((V a j).val.isStronglyPredictable.mono
        ℱ.predictable_le_prod)).mul ((V b j).val.isStronglyPredictable.mono
        ℱ.predictable_le_prod)).integral_prod_left.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω) :=
      (((h_fxx_meas a b).comp_measurable (measurable_id.prodMk measurable_const)).mul
        (((V a j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const))).mul
        (((V b j).val.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const))
    have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ F.bound * CV * CV)
        (Set.Ioc 0 t) timeMeasure := by
      rw [IntegrableOn, integrable_const_iff]
      exact Or.inr ⟨by
        rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hint1 : IntegrableOn (fun (s : ℝ≥0) ↦
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
          ⇑(V a j).val s ω * ⇑(V b j).val s ω) (Set.Ioc 0 t) timeMeasure :=
      hconst.mono' hsm.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a j s ω)
            (abs_nonneg _) F.bound_nonneg) (hCV b j s ω) (abs_nonneg _)
            (mul_nonneg F.bound_nonneg hCV0))
    calc |∫ (s : ℝ≥0) in Set.Ioc (0 : ℝ≥0) t,
          F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
            ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure|
        ≤ ∫ (s : ℝ≥0) in Set.Ioc (0 : ℝ≥0) t, F.bound * CV * CV ∂timeMeasure := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint1.norm hconst
            measurableSet_Ioc fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (fxx_basis_abs_le F _ _ a b) (hCV a j s ω)
              (abs_nonneg _) F.bound_nonneg) (hCV b j s ω) (abs_nonneg _)
              (mul_nonneg F.bound_nonneg hCV0))
      _ = F.bound * CV * CV * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, timeMeasure_Ioc, NNReal.coe_zero,
            sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg _), mul_comm]
  have h_diff_eq : (fun ω ↦ F.f (t : ℝ) (X t ω) - RHS t ω) = fun ω ↦
      (F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω)) -
      ((∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (X s ω) ∂timeMeasure) +
        (∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t,
          F.fx (s : ℝ) (X s ω) (basisVec d a) * ⇑(U a).val s ω ∂timeMeasure) +
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j)
          (multiItoDiffCoeff T ℱ F hX_pred
            (fun a i ↦ simpleAssemblyT (μ := μ) T ℱ (V a i)) j) t ω) +
        ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
          ∫ s in Set.Ioc (0 : ℝ≥0) t,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b) *
              ⇑(V a j).val s ω * ⇑(V b j).val s ω ∂timeMeasure)) := by
    ext ω; dsimp only [RHS]; ring
  rw [h_diff_eq]
  exact h_fdiff_int.sub
    (((h_time_int.add h_drift_int).add (integrable_finsetSum _ fun j _ ↦ h_ito_int j)).add
      h_trace_int)

end SimpleFormulaProof

end OptimizationDynamics.Probability.Multidim
