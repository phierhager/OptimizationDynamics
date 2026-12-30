/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.SignedRieszMarkov

/-!
# Tests for Signed Riesz–Markov–Kakutani Representation Theorem

1. **`signed_dirac_pair_on_Icc`**: on `K = Icc (0 : ℝ) 1`, `Λ f = 2 * f 0 - 3 * f 1` is uniquely
   represented by the mutually singular regular finite Borel measures `ν⁺ = 2 • δ₀`,
   `ν⁻ = 3 • δ₁` with exact total-variation norm `‖Λ‖ = 5`.
2. **`signed_density_on_Icc`**: on `K = Icc (0 : ℝ) 1`,
   `Λ f = ∫ x in Icc 0 1, (x - 1/2) * f x` has exact total-variation norm `‖Λ‖ = 1 / 4`, realized
   by the mutually singular regular finite Borel measures `ν⁺, ν⁻` from
   `signed_riesz_markov_kakutani`.
3. **`non_unique_without_mutually_singular`**: `δ₀ + δ₀ - δ₀ = δ₀` shows that dropping mutual
   singularity breaks uniqueness and strictly increases total mass (`3 > 1 = ‖Λ‖`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.Test.Foundations.SignedRieszMarkov

open OptimizationDynamics.Foundations.MeasureTheory.SignedRieszMarkov

abbrev I01 : Type := Icc (0 : ℝ) 1

def pt0 : I01 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
def pt1 : I01 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

/-- **Signed Dirac combination on `[0, 1]`**: `Λ f = 2 * f 0 - 3 * f 1` has `‖Λ‖ = 5` and
`ν⁺ = 2 • δ₀`, `ν⁻ = 3 • δ₁` as its unique mutually singular regular representation. -/
theorem signed_dirac_pair_on_Icc :
    let Λ : StrongDual ℝ C(I01, ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ 2 * f pt0 - 3 * f pt1
          map_add' := fun f g ↦ by change 2 * (f pt0 + g pt0) - 3 * (f pt1 + g pt1) = _; ring
          map_smul' := fun c f ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            change 2 * (c * f pt0) - 3 * (c * f pt1) = _; ring }
        5 fun f ↦ by
          rw [Real.norm_eq_abs]; change |2 * f pt0 - 3 * f pt1| ≤ 5 * ‖f‖
          have h0 : |f pt0| ≤ ‖f‖ := f.norm_coe_le_norm pt0
          have h1 : |f pt1| ≤ ‖f‖ := f.norm_coe_le_norm pt1
          calc |2 * f pt0 - 3 * f pt1|
              ≤ |2 * f pt0| + |3 * f pt1| := abs_sub _ _
            _ = 2 * |f pt0| + 3 * |f pt1| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            _ ≤ 5 * ‖f‖ := by linarith
    ‖Λ‖ = 5 ∧
    (2 : ℝ≥0∞) • Measure.dirac pt0 ⟂ₘ (3 : ℝ≥0∞) • Measure.dirac pt1 ∧
    (∀ f : C(I01, ℝ), Λ f =
      ∫ x, f x ∂((2 : ℝ≥0∞) • Measure.dirac pt0) -
      ∫ x, f x ∂((3 : ℝ≥0∞) • Measure.dirac pt1)) ∧
    (((2 : ℝ≥0∞) • Measure.dirac pt0) univ + ((3 : ℝ≥0∞) • Measure.dirac pt1) univ).toReal = 5 := by
  intro Λ
  have hnorm_le : ‖Λ‖ ≤ 5 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hnorm_ge : 5 ≤ ‖Λ‖ := by
    let g : C(I01, ℝ) := ⟨fun x ↦ 1 - 2 * x.1, by fun_prop⟩
    have hg_norm : ‖g‖ ≤ 1 := (ContinuousMap.norm_le g zero_le_one).mpr fun x ↦ by
      change |1 - 2 * x.1| ≤ 1
      rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2]
    have hg_val : Λ g = 5 := by
      change 2 * (1 - 2 * (0 : ℝ)) - 3 * (1 - 2 * (1 : ℝ)) = 5; norm_num
    have hbd := Λ.le_opNorm g
    rw [hg_val, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)] at hbd
    exact hbd.trans (by
      calc ‖Λ‖ * ‖g‖ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg Λ)
        _ = ‖Λ‖ := mul_one _)
  have hms : (2 : ℝ≥0∞) • Measure.dirac pt0 ⟂ₘ (3 : ℝ≥0∞) • Measure.dirac pt1 := by
    refine ⟨{pt1}, measurableSet_singleton pt1, ?_, ?_⟩
    · have hne : pt0 ≠ pt1 := by
        intro h; have := congrArg Subtype.val h; norm_num [pt0, pt1] at this
      simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton pt1), hne]
    · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton pt1).compl]
  have hrep : ∀ f : C(I01, ℝ), Λ f =
      ∫ x, f x ∂((2 : ℝ≥0∞) • Measure.dirac pt0) -
      ∫ x, f x ∂((3 : ℝ≥0∞) • Measure.dirac pt1) := fun f ↦ by
    rw [integral_smul_measure, integral_smul_measure,
        integral_dirac' f pt0 f.continuous.stronglyMeasurable,
        integral_dirac' f pt1 f.continuous.stronglyMeasurable]
    simp [Λ, smul_eq_mul]
  have hmass :
      (((2 : ℝ≥0∞) • Measure.dirac pt0) univ +
        ((3 : ℝ≥0∞) • Measure.dirac pt1) univ).toReal = 5 := by
    simp [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]; norm_num
  exact ⟨le_antisymm hnorm_le hnorm_ge, hms, hrep, hmass⟩

/-- **Signed density functional on `[0, 1]`**:
`Λ f = ∫ x in Icc 0 1, (x - 1/2) * f x` has exact total-variation norm `‖Λ‖ = 1 / 4`, realized
by mutually singular regular finite Borel measures `ν⁺, ν⁻` with `(ν⁺ univ + ν⁻ univ).toReal = 1/4`.
-/
theorem signed_density_on_Icc :
    let Λ : StrongDual ℝ C(I01, ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ ∫ x in Icc (0 : ℝ) 1,
            (x - 1 / 2) * (if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)
          map_add' := fun f g ↦ by
            let F : C(I01, ℝ) → ℝ → ℝ := fun h x ↦
              (x - 1 / 2) * (if hx : x ∈ Icc (0 : ℝ) 1 then h ⟨x, hx⟩ else 0)
            have hi : ∀ h : C(I01, ℝ), IntegrableOn (F h) (Icc (0 : ℝ) 1) volume := fun h ↦ by
              refine (integrable_const ((1 / 2 : ℝ) * ‖h‖)).mono' ?_ ?_
              · have hc : ContinuousOn (F h) (Icc 0 1) :=
                  (continuousOn_id.sub continuousOn_const).mul
                    (continuousOn_iff_continuous_domRestrict.mpr
                      (h.continuous.congr fun x ↦
                        (dite_eq_left (t := fun hx ↦ h ⟨x.1, hx⟩) (e := fun _ ↦ 0) x.2).symm))
                exact hc.aestronglyMeasurable measurableSet_Icc
              · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
                rw [Real.norm_eq_abs]; dsimp [F]; rw [dite_eq_left hx, abs_mul]
                exact mul_le_mul (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
                  (h.norm_coe_le_norm ⟨x, hx⟩) (abs_nonneg _) (by norm_num)
            have heq : EqOn (F (f + g)) (fun x ↦ F f x + F g x) (Icc 0 1) := fun x hx ↦ by
              dsimp [F]; simp only [dite_eq_left hx]; ring
            exact (setIntegral_congr_fun measurableSet_Icc heq).trans
              (integral_add (hi f) (hi g))
          map_smul' := fun c f ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
            simp only [dite_eq_left hx, ContinuousMap.smul_apply, smul_eq_mul]; ring }
        (1 / 4) fun f ↦ by
          rw [Real.norm_eq_abs]
          have hbd : ∫ x in Icc (0 : ℝ) 1, |x - 1 / 2| = 1 / 4 := by
            rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le
              (by norm_num : (0 : ℝ) ≤ 1)]
            have hsp : ∫ x in (0 : ℝ)..1, |x - 1 / 2| =
                (∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - x)) +
                (∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2)) := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (by apply Continuous.intervalIntegrable; fun_prop)
                (by apply Continuous.intervalIntegrable; fun_prop)]
              exact congrArg₂ (· + ·)
                (intervalIntegral.integral_congr fun x hx ↦ by
                  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
                  rw [abs_of_nonpos (by linarith [hx.2])]; ring)
                (intervalIntegral.integral_congr fun x hx ↦ by
                  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
                  exact abs_of_nonneg (by linarith [hx.1]))
            rw [hsp, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
                  (Continuous.intervalIntegrable (by fun_prop) _ _),
                intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
                  (Continuous.intervalIntegrable (by fun_prop) _ _)]
            simp [integral_id]; norm_num
          calc |∫ x in Icc (0 : ℝ) 1,
                (x - 1 / 2) * (if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)|
              ≤ ∫ x in Icc (0 : ℝ) 1,
                |(x - 1 / 2) * (if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ x in Icc (0 : ℝ) 1, |x - 1 / 2| * ‖f‖ :=
                integral_mono_ae (by
                  refine (integrable_const ((1 / 2 : ℝ) * ‖f‖)).mono' ?_ ?_
                  · have hc : ContinuousOn (fun x : ℝ ↦
                        |(x - 1 / 2) * (if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)|)
                        (Icc 0 1) :=
                      ((continuousOn_id.sub continuousOn_const).mul
                        ((continuousOn_iff_continuous_domRestrict (s := Icc (0 : ℝ) 1)
                          (f := fun x : ℝ ↦ if hx : x ∈ Icc 0 1 then f ⟨x, hx⟩ else 0)).mpr
                          (f.continuous.congr fun x ↦ by
                            change f x =
                              if hx : x.1 ∈ Icc 0 1 then f ⟨x.1, hx⟩ else 0
                            exact (dite_eq_left (t := fun hx ↦ f ⟨x.1, hx⟩)
                              (e := fun _ ↦ 0) x.2).symm))).abs
                    exact hc.aestronglyMeasurable measurableSet_Icc
                  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
                    rw [Real.norm_eq_abs, abs_abs, dite_eq_left hx, abs_mul]
                    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
                      (f.norm_coe_le_norm ⟨x, hx⟩) (abs_nonneg _) (by norm_num))
                  ((continuous_id.sub continuous_const).abs.mul continuous_const
                    |>.integrableOn_Icc)
                  (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
                      rw [dite_eq_left hx, abs_mul]
                      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm ⟨x, hx⟩) (abs_nonneg _))
            _ = (∫ x in Icc (0 : ℝ) 1, |x - 1 / 2|) * ‖f‖ := integral_mul_const _ _
            _ = (1 / 4) * ‖f‖ := by rw [hbd]
    ∃ (νp νm : Measure I01),
      IsFiniteMeasure νp ∧ IsFiniteMeasure νm ∧ νp.Regular ∧ νm.Regular ∧ νp ⟂ₘ νm ∧
      (∀ f : C(I01, ℝ), Λ f = ∫ x, f x ∂νp - ∫ x, f x ∂νm) ∧
      (νp univ + νm univ).toReal = 1 / 4 := by
  intro Λ
  obtain ⟨νp, νm, hfp, hfm, hrp, hrm, hms, hrep, htv⟩ := signed_riesz_markov_kakutani Λ
  have hnorm : ‖Λ‖ = 1 / 4 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let g : ℕ → C(I01, ℝ) := fun k ↦
      ⟨fun x ↦ max (-1) (min 1 ((k : ℝ) * (x.1 - 1 / 2))), by fun_prop⟩
    have hgn : ∀ k, ‖g k‖ ≤ 1 := fun k ↦
      (ContinuousMap.norm_le (g k) zero_le_one).mpr fun x ↦ by
        change |max (-1) (min 1 ((k : ℝ) * (x.1 - 1 / 2)))| ≤ 1
        rw [abs_le]; constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (min_le_left _ _)
    have hlim : Tendsto (fun k : ℕ ↦ Λ (g k)) atTop
        (𝓝 (∫ x in Icc (0 : ℝ) 1, |x - 1 / 2|)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |x - 1 / 2|) ?_ ?_ ?_ ?_
      · intro k
        have hc : ContinuousOn (fun x : ℝ ↦
            (x - 1 / 2) * (if hx : x ∈ Icc (0 : ℝ) 1 then g k ⟨x, hx⟩ else 0)) (Icc 0 1) :=
          (continuousOn_id.sub continuousOn_const).mul
            (continuousOn_iff_continuous_domRestrict.mpr ((g k).continuous.congr fun x ↦
              (dite_eq_left (t := fun hx ↦ g k ⟨x.1, hx⟩) (e := fun _ ↦ 0) x.2).symm))
        exact hc.aestronglyMeasurable measurableSet_Icc
      · exact (continuous_id.sub continuous_const).abs.integrableOn_Icc
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, dite_eq_left hx, abs_mul]
        exact (mul_le_mul_of_nonneg_left ((g k).norm_coe_le_norm ⟨x, hx⟩ |>.trans (hgn k))
          (abs_nonneg _)).trans_eq (mul_one _)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        by_cases h1 : x = 1 / 2
        · subst h1; simp
        · rcases lt_or_gt_of_ne h1 with hlt | hgt
          · refine tendsto_const_nhds.congr' ?_
            obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 2 - x)⁻¹)
            filter_upwards [eventually_ge_atTop N] with k hk
            rw [dite_eq_left hx]; dsimp [g]
            have hle : (k : ℝ) * (x - 1 / 2) ≤ -1 := by
              have : (1 / 2 - x)⁻¹ < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
              have hpos : 0 < 1 / 2 - x := by linarith
              have hkp : (0 : ℝ) < k := lt_trans (inv_pos.mpr hpos) this
              have hmul := (inv_lt_comm₀ hpos hkp).mp this
              have := mul_le_mul_of_nonneg_left hmul.le hkp.le
              rw [mul_inv_cancel₀ hkp.ne'] at this; linarith
            rw [min_eq_right (by linarith), max_eq_left hle, abs_of_neg (by linarith)]; ring
          · refine tendsto_const_nhds.congr' ?_
            obtain ⟨N, hN⟩ := exists_nat_gt ((x - 1 / 2)⁻¹)
            filter_upwards [eventually_ge_atTop N] with k hk
            rw [dite_eq_left hx]; dsimp [g]
            have hge : 1 ≤ (k : ℝ) * (x - 1 / 2) := by
              have : (x - 1 / 2)⁻¹ < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
              have hpos : 0 < x - 1 / 2 := by linarith
              have hkp : (0 : ℝ) < k := lt_trans (inv_pos.mpr hpos) this
              have hmul := (inv_lt_comm₀ hpos hkp).mp this
              have := mul_le_mul_of_nonneg_left hmul.le hkp.le
              rw [mul_inv_cancel₀ hkp.ne'] at this; linarith
            rw [min_eq_left hge, max_eq_right (by norm_num), abs_of_pos (by linarith)]; ring
    have hval : ∫ x in Icc (0 : ℝ) 1, |x - 1 / 2| = 1 / 4 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le
        (by norm_num : (0 : ℝ) ≤ 1)]
      have hsp : ∫ x in (0 : ℝ)..1, |x - 1 / 2| =
          (∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - x)) +
          (∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
        exact congrArg₂ (· + ·)
          (intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
            rw [abs_of_nonpos (by linarith [hx.2])]; ring)
          (intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
            exact abs_of_nonneg (by linarith [hx.1]))
      rw [hsp, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [integral_id]; norm_num
    rw [hval] at hlim
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε
    have hk_bd : Λ (g k) ≤ ‖Λ‖ := (le_abs_self _).trans ((Λ.le_opNorm (g k)).trans (by
      calc ‖Λ‖ * ‖g k‖ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left (hgn k) (norm_nonneg Λ)
        _ = ‖Λ‖ := mul_one _))
    have := hk k le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  exact ⟨νp, νm, hfp, hfm, hrp, hrm, hms, hrep, htv.trans hnorm⟩

/-- **Non-uniqueness without mutual singularity**: `(2 • δ₀, δ₀)` and `(δ₀, 0)` represent the
same functional `f ↦ f 0`, yet `2 • δ₀ ≠ δ₀` and the non-singular total mass is `3 > 1 = ‖Λ‖`. -/
theorem non_unique_without_mutually_singular :
    (∀ f : C(I01, ℝ),
      ∫ x, f x ∂((2 : ℝ≥0∞) • Measure.dirac pt0) - ∫ x, f x ∂(Measure.dirac pt0) =
      ∫ x, f x ∂(Measure.dirac pt0) - ∫ x, f x ∂(0 : Measure I01)) ∧
    ((2 : ℝ≥0∞) • Measure.dirac pt0 : Measure I01) ≠ Measure.dirac pt0 ∧
    (((2 : ℝ≥0∞) • Measure.dirac pt0) univ + (Measure.dirac pt0) univ).toReal = 3 := by
  refine ⟨fun f ↦ ?_, fun heq ↦ ?_, ?_⟩
  · rw [integral_smul_measure, integral_dirac' f pt0 f.continuous.stronglyMeasurable,
        integral_zero_measure]
    simp [smul_eq_mul]; ring
  · have := congrArg (fun m : Measure I01 ↦ m univ) heq
    simp [Measure.smul_apply] at this
  · simp [Measure.smul_apply]; norm_num

end OptimizationDynamics.Test.Foundations.SignedRieszMarkov
