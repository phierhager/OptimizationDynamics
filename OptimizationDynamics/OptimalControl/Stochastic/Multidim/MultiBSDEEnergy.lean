/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiItoProduct

/-! # Weighted `L²` Energy Identities for Multidimensional Backward Itô Processes

This module proves the unweighted and exponentially weighted `L²` backward energy identities
(`multi_bsde_energy_subinterval`, `multi_bsde_exp_energy_subinterval`) and product-space
square-integrability (`multiItoProcess_memLp_prod`) for multidimensional Itô processes.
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

section Energy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

private lemma timeMeasure_singleton_zero (r : ℝ≥0) : timeMeasure ({r} : Set ℝ≥0) = 0 := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  change (volume.comap ((↑) : ℝ≥0 → ℝ)) {r} = 0
  rw [hemb.comap_apply]; simp [Set.image_singleton]

private lemma multi_neg_drift_ae {T s t : ℝ≥0} (htT : t ≤ T)
    (β : Fin d → PredictableL2 μ ℱ T) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure.restrict (Set.Ioc s t)).prod μ),
      ∀ a : Fin d, ⇑(-β a) p = -⇑(β a) p := by
  refine ae_all_iff.mpr fun a ↦ ?_
  have htrim : (fun p : ℝ≥0 × Ω ↦ ⇑(-β a) p) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun p ↦ -⇑(β a) p := Lp.coeFn_neg (β a)
  have hsm : StronglyMeasurable[ℱ.predictable] (fun p ↦ (⇑(-β a) p, -⇑(β a) p)) :=
    (Lp.stronglyMeasurable (-β a)).prodMk (Lp.stronglyMeasurable (β a)).neg
  have hnull : ((timeMeasureT T).prod μ) {p | ⇑(-β a) p ≠ -⇑(β a) p} = 0 := by
    have hms : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | ⇑(-β a) p ≠ -⇑(β a) p} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable (-β a)).measurable
        (Lp.stronglyMeasurable (β a)).neg.measurable |>.compl
    rw [← trim_measurableSet_eq ℱ.predictable_le_prod hms]
    exact htrim
  exact ae_mono (Measure.prod_mono (restrict_Ioc_le_timeMeasureT htT) le_rfl)
    (show ∀ᵐ p ∂((timeMeasureT T).prod μ), ⇑(-β a) p = -⇑(β a) p from hnull)

lemma multiItoProcess_memLp_prod
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    {Y₀ : Ω → MultiState d}
    (_hY₀_sm : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    (b : Fin d → PredictableL2 μ ℱ T) (H : Fin d → Fin m → PredictableL2 μ ℱ T) (a : Fin d) :
    MemLp (fun p : ℝ≥0 × Ω ↦ multiItoProcess hW T Y₀ b H p.1 p.2 a) 2
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
  have h1 := memLp_const_snd_prod (s := s) (t := t) (multiState_memLp_coord hY₀_mem a)
  have h2 := memLp_const_snd_prod (s := s) (t := t) (scalarDriftMod_memLp_at (hst.trans htT) (b a))
  have h3 := scalar_drift_memLp_prod hst htT (b a)
  have h4 : MemLp (fun p : ℝ≥0 × Ω ↦ multiItoIntegralAt hW T H p.1 p.2 a) 2
      ((timeMeasure.restrict (Set.Ioc s t)).prod μ) := by
    have hsum : MemLp (∑ j ∈ Finset.univ, fun p : ℝ≥0 × Ω ↦
        itoContinuousMod T (hW.measurable j) (H a j) p.1 p.2) 2
        ((timeMeasure.restrict (Set.Ioc s t)).prod μ) :=
      memLp_finsetSum' Finset.univ fun j _ ↦ by
        have hm0 := memLp_const_snd_prod (s := s) (t := t)
          ((Lp.memLp _).ae_eq (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
            (hW.continuous_eval j) (H a j) (hst.trans htT)).symm)
        have hmd := scalar_ito_memLp_prod hW hst htT j (H a j)
        exact (hm0.add hmd).ae_eq (ae_of_all _ fun p ↦ by dsimp only [Pi.add_apply]; ring)
    exact hsum.ae_eq (ae_of_all _ fun p ↦ by
      simp [Finset.sum_apply, multiItoIntegralAt_apply])
  have htot := ((h1.add h2).add h3).add h4
  refine htot.ae_eq (ae_of_all _ fun p ↦ ?_)
  dsimp only [Pi.add_apply, multiItoProcess, multiDriftProcess]
  simp only [PiLp.add_apply]; ring

/-- **Unweighted `L²` backward energy identity** on `[t, T]` for any multidimensional backward
Itô process `Y_s = Y₀ - ∫₀ˢ β dr + ∫₀ˢ Z dW_r`. -/
theorem multi_bsde_energy_subinterval
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T t : ℝ≥0} (htT : t ≤ T)
    {Y₀ : Ω → MultiState d}
    (hY₀_sm : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    (β : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let Y := multiItoProcess hW T Y₀ (fun a ↦ -β a) Z
    (∫ ω, ‖Y t ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, (∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ) ∂timeMeasure =
      (∫ ω, ‖Y T ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T,
          (∫ ω, 2 * ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (r, ω))⟫ ∂μ)
          ∂timeMeasure := by
  intro Y
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc t T)
  have hprod := multiItoProduct_expected_subinterval hW htT le_rfl
    hY₀_sm hY₀_sm hY₀_mem hY₀_mem (fun a ↦ -β a) (fun a ↦ -β a) Z Z
  dsimp only at hprod
  simp_rw [real_inner_self_eq_norm_sq] at hprod
  have hZ_int : Integrable (fun p : ℝ≥0 × Ω ↦ frobNormSq (fun a j ↦ ⇑(Z a j) p)) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        predictableL2_mul_integrable_Ioc le_rfl (Z a j) (Z a j)
  have hYβ_int : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ⟪Y p.1 p.2, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) p)⟫) (μr.prod μ) := by
    have hsum : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, Y p.1 p.2 a * ⇑(β a) p) (μr.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        (multiItoProcess_memLp_prod hW htT le_rfl hY₀_sm hY₀_mem (fun a ↦ -β a) Z a).integrable_mul
          ((predictableL2_memLp_prod (β a)).mono_measure
            (Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl))
    refine (hsum.const_mul 2).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]; simp [mul_comm]
  have hr_neg : ∀ᵐ r ∂μr, ∀ᵐ ω ∂μ, ∀ a : Fin d, ⇑(-β a) (r, ω) = -⇑(β a) (r, ω) :=
    (ae_all_iff.mpr fun a ↦ by
      have hnull : (μr.prod μ) {p : ℝ≥0 × Ω | ⇑(-β a) p ≠ -⇑(β a) p} = 0 := by
        have h1 := multi_neg_drift_ae (μ := μ) (ℱ := ℱ) (s := t) (t := T) le_rfl β
        exact measure_mono_null (fun p hp ↦ fun h ↦ hp (h a)) h1
      have hms : MeasurableSet {p : ℝ≥0 × Ω | ⇑(-β a) p = -⇑(β a) p} :=
        measurableSet_eq_fun
          ((Lp.stronglyMeasurable (-β a)).mono ℱ.predictable_le_prod).measurable
          ((Lp.stronglyMeasurable (β a)).neg.mono ℱ.predictable_le_prod).measurable
      exact (Measure.ae_prod_iff_ae_ae hms).mp (by
        change (μr.prod μ) {p | ⇑(-β a) p ≠ -⇑(β a) p} = 0; exact hnull))
    |>.mono fun r hr ↦ ae_all_iff.mpr hr
  have hr_eq : ∫ r in Set.Ioc t T,
        (∫ ω, ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(-β a) (r, ω))⟫ +
          ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(-β a) (r, ω)), Y r ω⟫ +
          frobInner (fun a j ↦ ⇑(Z a j) (r, ω)) (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ) ∂timeMeasure =
      (∫ r in Set.Ioc t T, (∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ) ∂timeMeasure) -
      (∫ r in Set.Ioc t T,
        (∫ ω, 2 * ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (r, ω))⟫ ∂μ)
        ∂timeMeasure) := by
    rw [← integral_sub hZ_int.integral_prod_left hYβ_int.integral_prod_left]
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [hr_neg, hZ_int.prod_right_ae, hYβ_int.prod_right_ae] with r hr hZr hYβr
    rw [← integral_sub hZr hYβr]
    refine integral_congr_ae (hr.mono fun ω hω ↦ ?_)
    have hb : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(-β a) (r, ω)) =
        -(WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (r, ω)) := by
      ext a; exact hω a
    dsimp only
    rw [hb, inner_neg_right, inner_neg_left, real_inner_comm _ (Y r ω)]
    dsimp only [frobNormSq]; ring
  rw [hr_eq] at hprod
  linarith

/-- **Exponentially weighted `L²` backward energy identity** on `[t, T]` for any `ρ : ℝ` and
multidimensional backward Itô process `Y_s = Y₀ - ∫₀ˢ β dr + ∫₀ˢ Z dW_r` (proved via 1D Fubini
integration by parts from `multi_bsde_energy_subinterval`). -/
theorem multi_bsde_exp_energy_subinterval
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T t : ℝ≥0} (htT : t ≤ T) (ρ : ℝ)
    {Y₀ : Ω → MultiState d}
    (hY₀_sm : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    (β : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let Y := multiItoProcess hW T Y₀ (fun a ↦ -β a) Z
    Real.exp (ρ * (t : ℝ)) * (∫ ω, ‖Y t ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
          (ρ * (∫ ω, ‖Y r ω‖ ^ 2 ∂μ) +
            ∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ) ∂timeMeasure =
      Real.exp (ρ * (T : ℝ)) * (∫ ω, ‖Y T ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, 2 * ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (r, ω))⟫ ∂μ)
          ∂timeMeasure := by
  intro Y
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc t T)
  let φ : ℝ≥0 → ℝ := fun r ↦ ∫ ω, ‖Y r ω‖ ^ 2 ∂μ
  let ψ : ℝ≥0 → ℝ := fun r ↦
    (∫ ω, 2 * ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (r, ω))⟫ ∂μ) -
    (∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ)
  have hY_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y p.1 p.2‖ ^ 2) (μr.prod μ) :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      (multiItoProcess_memLp_prod hW htT le_rfl hY₀_sm hY₀_mem (fun a ↦ -β a) Z a).integrable_sq)
      |>.congr (ae_of_all _ fun p ↦ (EuclideanSpace.real_norm_sq_eq (Y p.1 p.2)).symm)
  have hφ_int : Integrable φ μr := hY_sq_int.integral_prod_left
  have hZ_p : Integrable (fun p : ℝ≥0 × Ω ↦ frobNormSq (fun a j ↦ ⇑(Z a j) p)) (μr.prod μ) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        predictableL2_mul_integrable_Ioc le_rfl (Z a j) (Z a j)
  have hYβ_p : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ⟪Y p.1 p.2, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) p)⟫) (μr.prod μ) := by
    have hsum : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, Y p.1 p.2 a * ⇑(β a) p) (μr.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        (multiItoProcess_memLp_prod hW htT le_rfl hY₀_sm hY₀_mem (fun a ↦ -β a) Z a).integrable_mul
          ((predictableL2_memLp_prod (β a)).mono_measure
            (Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl))
    refine (hsum.const_mul 2).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]; simp [mul_comm]
  have hψ_int : Integrable ψ μr := hYβ_p.integral_prod_left.sub hZ_p.integral_prod_left
  have h_en : ∀ r, t ≤ r → r ≤ T → φ r = φ T + ∫ u in Set.Ioc r T, ψ u ∂timeMeasure := by
    intro r htr hrT
    have h := multi_bsde_energy_subinterval hW hrT hY₀_sm hY₀_mem β Z
    dsimp only at h
    have hsub : Measure.restrict timeMeasure (Set.Ioc r T) ≤ μr :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_left htr) le_rfl
    have hsp : ∫ u in Set.Ioc r T, ψ u ∂timeMeasure =
        (∫ u in Set.Ioc r T, (∫ ω, 2 * ⟪Y u ω,
            (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (u, ω))⟫ ∂μ) ∂timeMeasure) -
        (∫ u in Set.Ioc r T, (∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (u, ω)) ∂μ) ∂timeMeasure) :=
      integral_sub (hYβ_p.integral_prod_left.mono_measure hsub)
        (hZ_p.integral_prod_left.mono_measure hsub)
    dsimp only [φ] at *
    linarith
  have hexp_int : ∀ a b : ℝ≥0, a ≤ b →
      ∫ r in Set.Ioc a b, ρ * Real.exp (ρ * (r : ℝ)) ∂timeMeasure =
        Real.exp (ρ * (b : ℝ)) - Real.exp (ρ * (a : ℝ)) := by
    intro a b hab
    have hemb : Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure = volume.restrict (Set.Ici 0) := by
      have h := (MeasurableEmbedding.subtype_coe (s := Set.Ici (0 : ℝ))
        measurableSet_Ici).map_comap (volume : Measure ℝ)
      rw [Subtype.range_coe] at h
      exact h
    have h1 : ∫ r in Set.Ioc a b, ρ * Real.exp (ρ * (r : ℝ)) ∂timeMeasure =
        ∫ x in Set.Ioc (a : ℝ) (b : ℝ), ρ * Real.exp (ρ * x) ∂volume := by
      have hsub := (MeasurableEmbedding.subtype_coe measurableSet_Ici).setIntegral_map
        (μ := timeMeasure) (g := fun x : ℝ ↦ ρ * Real.exp (ρ * x)) (s := Set.Ioc (a : ℝ) (b : ℝ))
      change ∫ (y : ℝ) in Set.Ioc ↑a ↑b, ρ * Real.exp (ρ * y)
          ∂Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure = _ at hsub
      have h_ic : Set.Ioc (a : ℝ) (b : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Ioc (a : ℝ) (b : ℝ) :=
        Set.inter_eq_self_of_subset_left fun _ hx ↦ a.coe_nonneg.trans hx.1.le
      rw [hemb, Measure.restrict_restrict measurableSet_Ioc, h_ic] at hsub
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
        ext r; simp [Set.mem_Ioc]
      change ∫ (y : ℝ) in Set.Ioc ↑a ↑b, ρ * Real.exp (ρ * y) ∂volume =
          ∫ (x : ℝ≥0) in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc ↑a ↑b,
            ρ * Real.exp (ρ * ↑x) ∂timeMeasure at hsub
      rw [hpre] at hsub
      exact hsub.symm
    rw [h1, ← intervalIntegral.integral_of_le (by exact_mod_cast hab)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.exp (ρ * x))
      (fun x _ ↦ by
        have h := (Real.hasDerivAt_exp (ρ * x)).comp x ((hasDerivAt_id x).const_mul ρ)
        exact (h.congr_deriv (by ring)))
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        |>.intervalIntegrable _ _)
  have hexp_bdd : ∀ r ∈ Set.Ioc t T, |Real.exp (ρ * (r : ℝ))| ≤
      Real.exp (|ρ| * (T : ℝ)) := fun r hr ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg r.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ)))
  have hρexp_φ_int : Integrable (fun r : ℝ≥0 ↦ ρ * Real.exp (ρ * (r : ℝ)) * φ r) μr :=
    (hφ_int.const_mul (|ρ| * Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ ρ * Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hφ_nn : 0 ≤ φ r := integral_nonneg fun _ ↦ sq_nonneg _
        rw [abs_of_nonneg hφ_nn]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hexp_bdd r hr) (abs_nonneg ρ)) hφ_nn)
  have hexp_ψ_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) * ψ r) μr :=
    (hψ_int.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hexp_bdd r hr) (norm_nonneg _))
  -- Key Fubini identity: ∫_{(t,T]} ρ e^{ρ r} (∫_{(r,T]} ψ u du) dr =
  -- ∫_{(t,T]} (e^{ρ u} - e^{ρ t}) ψ u du.
  have hfub : ∫ r in Set.Ioc t T, ρ * Real.exp (ρ * (r : ℝ)) *
        (∫ u in Set.Ioc r T, ψ u ∂timeMeasure) ∂timeMeasure =
      ∫ u in Set.Ioc t T, (Real.exp (ρ * (u : ℝ)) - Real.exp (ρ * (t : ℝ))) * ψ u ∂timeMeasure := by
    let S : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
    have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
    have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦
        S.indicator (fun q ↦ ρ * Real.exp (ρ * (q.1 : ℝ)) * ψ q.2) p) (μr.prod μr) := by
      have hf : Integrable (fun r : ℝ≥0 ↦ ρ * Real.exp (ρ * (r : ℝ))) μr :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))).continuousOn.integrableOn_Icc
          |>.mono_set Set.Ioc_subset_Icc_self
      exact (hf.mul_prod hψ_int).indicator hS
    have hL : ∫ r in Set.Ioc t T, ρ * Real.exp (ρ * (r : ℝ)) *
          (∫ u in Set.Ioc r T, ψ u ∂timeMeasure) ∂timeMeasure =
        ∫ p, S.indicator (fun q ↦ ρ * Real.exp (ρ * (q.1 : ℝ)) * ψ q.2) p ∂(μr.prod μr) := by
      rw [integral_prod _ hprod_int]
      refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h_fn : (fun u ↦ S.indicator (fun q ↦ ρ * Real.exp (ρ * (q.1 : ℝ)) * ψ q.2) (r, u)) =
          (Set.Ioi r).indicator (fun u ↦ ρ * Real.exp (ρ * (r : ℝ)) * ψ u) := by
        ext u; by_cases hu : r < u <;> simp [S, Set.mem_Ioi, hu]
      have h_inter : Set.Ioc t T ∩ Set.Ioi r = Set.Ioc r T := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hr.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [h_fn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_comm, h_inter, integral_const_mul]
    have hR : ∫ p, S.indicator (fun q ↦ ρ * Real.exp (ρ * (q.1 : ℝ)) * ψ q.2) p ∂(μr.prod μr) =
        ∫ u in Set.Ioc t T,
          (Real.exp (ρ * (u : ℝ)) - Real.exp (ρ * (t : ℝ))) * ψ u ∂timeMeasure := by
      rw [integral_prod_symm _ hprod_int]
      refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h_fn : (fun r ↦ S.indicator (fun q ↦ ρ * Real.exp (ρ * (q.1 : ℝ)) * ψ q.2) (r, u)) =
          (Set.Iio u).indicator (fun r ↦ ρ * Real.exp (ρ * (r : ℝ)) * ψ u) := by
        ext r; by_cases hr : r < u <;> simp [S, Set.mem_Iio, hr]
      have h_set : (Set.Ioc t T ∩ Set.Iio u : Set ℝ≥0) =ᵐ[timeMeasure] Set.Ioc t u := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null ?_ (timeMeasure_singleton_zero u),
          measure_mono_null ?_ (timeMeasure_singleton_zero u)⟩
        · intro x ⟨hx1, hx2⟩; exact False.elim (hx2 ⟨hx1.1.1, hx1.2.le⟩)
        · intro x ⟨hx1, hx2⟩
          by_contra hne
          exact hx2 ⟨⟨hx1.1, hx1.2.trans hu.2⟩,
            lt_of_le_of_ne hx1.2 (fun h ↦ hne (Set.mem_singleton_iff.mpr (Subtype.ext h)))⟩
      rw [h_fn, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm, setIntegral_congr_set h_set, integral_mul_const, hexp_int t u hu.1.le]
    rw [hL, hR]
  have hmain : ∫ r in Set.Ioc t T, ρ * Real.exp (ρ * (r : ℝ)) * φ r ∂timeMeasure =
      (Real.exp (ρ * (T : ℝ)) - Real.exp (ρ * (t : ℝ))) * φ T +
      ∫ u in Set.Ioc t T, (Real.exp (ρ * (u : ℝ)) - Real.exp (ρ * (t : ℝ))) * ψ u ∂timeMeasure := by
    have h_eq : ∀ r ∈ Set.Ioc t T, ρ * Real.exp (ρ * (r : ℝ)) * φ r =
        ρ * Real.exp (ρ * (r : ℝ)) * φ T +
          ρ * Real.exp (ρ * (r : ℝ)) * ∫ u in Set.Ioc r T, ψ u ∂timeMeasure := fun r hr ↦ by
      rw [h_en r hr.1.le hr.2]; ring
    have hf_c : Integrable (fun r : ℝ≥0 ↦ ρ * Real.exp (ρ * (r : ℝ)) * φ T) μr :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe))).continuousOn.integrableOn_Icc
        |>.mono_set Set.Ioc_subset_Icc_self).mul_const (φ T)
    have hf_i : Integrable (fun r : ℝ≥0 ↦
        ρ * Real.exp (ρ * (r : ℝ)) * ∫ u in Set.Ioc r T, ψ u ∂timeMeasure) μr :=
      (hρexp_φ_int.sub hf_c).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        dsimp only [Pi.sub_apply]; linarith [h_eq r hr])
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq, integral_add hf_c hf_i,
      integral_mul_const, hexp_int t T htT, hfub]
  have hexp_ψ_split : ∫ u in Set.Ioc t T,
        (Real.exp (ρ * (u : ℝ)) - Real.exp (ρ * (t : ℝ))) * ψ u ∂timeMeasure =
      (∫ u in Set.Ioc t T, Real.exp (ρ * (u : ℝ)) * ψ u ∂timeMeasure) -
      Real.exp (ρ * (t : ℝ)) * ∫ u in Set.Ioc t T, ψ u ∂timeMeasure := by
    rw [← integral_const_mul, ← integral_sub hexp_ψ_int (hψ_int.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hψ_split : ∫ u in Set.Ioc t T, ψ u ∂timeMeasure =
      (∫ u in Set.Ioc t T, (∫ ω, 2 * ⟪Y u ω,
          (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (u, ω))⟫ ∂μ) ∂timeMeasure) -
      (∫ u in Set.Ioc t T, (∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (u, ω)) ∂μ) ∂timeMeasure) :=
    integral_sub hYβ_p.integral_prod_left hZ_p.integral_prod_left
  have hexp_Z_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
      ∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ) μr :=
    (hZ_p.integral_prod_left.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hZ_p.integral_prod_left.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hexp_bdd r hr) (norm_nonneg _))
  have hexp_Yβ_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
      ∫ ω, 2 * ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(β a) (r, ω))⟫ ∂μ) μr :=
    (hYβ_p.integral_prod_left.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hYβ_p.integral_prod_left.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hexp_bdd r hr) (norm_nonneg _))
  have hL_split : ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        (ρ * φ r + ∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ) ∂timeMeasure =
      (∫ r in Set.Ioc t T, ρ * Real.exp (ρ * (r : ℝ)) * φ r ∂timeMeasure) +
      (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ ∂timeMeasure) := by
    rw [← integral_add hρexp_φ_int hexp_Z_int]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)
  have hR_split : ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) * ψ r ∂timeMeasure =
      (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ∫ ω, 2 * ⟪Y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun a ↦ ⇑(β a) (r, ω))⟫ ∂μ ∂timeMeasure) -
      (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ∫ ω, frobNormSq (fun a j ↦ ⇑(Z a j) (r, ω)) ∂μ ∂timeMeasure) := by
    rw [← integral_sub hexp_Yβ_int hexp_Z_int]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by dsimp only [ψ]; ring)
  have ht_en := h_en t le_rfl htT
  rw [hexp_ψ_split, hR_split] at hmain
  rw [hL_split]
  have hmul := congrArg (fun x : ℝ ↦ Real.exp (ρ * (t : ℝ)) * x) ht_en
  dsimp only [φ] at hmul hmain hL_split hR_split
  linarith

end Energy

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
