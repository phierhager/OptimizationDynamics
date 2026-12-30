/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.DunfordPettisTheorem

/-!
# Tests for de la Vallée-Poussin, Vitali Convergence, and Dunford–Pettis Theorems

1. **`ui_inv_sqrt_l1_convergent`**: `f n x = x^(-1/2) * 1_{(1/(n+1), 1]}(x)` on
   `volume.restrict [0, 1]` satisfies the de la Vallée-Poussin criterion with `φ(t) = t^(3/2)`
   (bounded in `L^(3/2)`, not in `L²`), hence is `UniformIntegrable f 1 μ` and converges in `L¹`
   to `x ↦ x^(-1/2)`.
2. **`non_ui_spike_counterexample`**: `f n x = (n + 1) * 1_{(0, 1/(n+1)]}(x)` on
   `volume.restrict [0, 1]` satisfies `∫ |f n| = 1` and `f n → 0` in measure, yet fails `L¹`
   convergence and fails `UniformIntegrable f 1 μ`.
3. **`weak_not_strong_dyadic_indicators`**: alternating dyadic square waves
   `f n x = 1_{E n}(x)` on `volume.restrict [0, 1]` are bounded (hence uniformly integrable) and
   converge weakly to `1/2` in `Lp ℝ 1 μ` via `dunford_pettis_set_integral_iff`, yet satisfy
   `‖f n - 1/2‖₁ = 1/2` for every `n : ℕ`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal symmDiff

namespace OptimizationDynamics.Test.Foundations.DunfordPettisTheorem

open OptimizationDynamics.Foundations.MeasureTheory.DunfordPettisTheorem

private lemma lp_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 1 μ) :
    Integrable (f : α → ℝ) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp f)

/-- **Uniformly integrable non-`L²` family**: `f n x = x^(-1/2) * 1_{(1/(n+1), 1]}(x)` on `[0, 1]`
is uniformly integrable via de la Vallée-Poussin (`φ(t) = t^(3/2)`) and converges in `L¹` to
`x ↦ x^(-1/2)` by Vitali's convergence theorem. -/
theorem ui_inv_sqrt_l1_convergent :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := fun x ↦ x ^ (-(1 / 2 : ℝ))
    let f : ℕ → ℝ → ℝ := fun n x ↦ (Ioc ((n + 1 : ℝ)⁻¹) 1).indicator g x
    UniformIntegrable f 1 μ ∧
    Tendsto (fun n : ℕ ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  intro μ g f
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hgm : AEStronglyMeasurable g μ :=
    (measurable_id.pow_const (-(1 / 2 : ℝ))).aestronglyMeasurable
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n ↦
    hgm.indicator measurableSet_Ioc
  have hφ_int : Integrable (fun x : ℝ ↦ |g x| ^ (3 / 2 : ℝ)) μ := by
    have hr : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(3 / 4 : ℝ)) (by norm_num)).1
    refine (hr.congr_set_ae Ioc_ae_eq_Icc.symm).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [show g x = x ^ (-(1 / 2 : ℝ)) from rfl, abs_of_nonneg (Real.rpow_nonneg hx.1 _),
        ← Real.rpow_mul hx.1]
    norm_num
  have hUI : UniformIntegrable f 1 μ := by
    refine (delaValleePoussin_iff f).mpr ⟨hfm, fun t ↦ t ^ (3 / 2 : ℝ), ?_, ?_, ?_, ?_,
      ∫ x, |g x| ^ (3 / 2 : ℝ) ∂μ, fun n ↦ ?_⟩
    · exact fun t₁ ht₁ t₂ _ hle ↦ Real.rpow_le_rpow ht₁ hle (by norm_num)
    · exact convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)
    · exact fun t ht ↦ Real.rpow_nonneg ht _
    · have heq : (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) / t) =ᶠ[atTop] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one,
            mul_div_cancel_right₀ _ ht.ne']
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' heq.symm
    · have hle : ∀ x, |f n x| ^ (3 / 2 : ℝ) ≤ |g x| ^ (3 / 2 : ℝ) := fun x ↦ by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
        dsimp [f]; by_cases hx : x ∈ Ioc ((n + 1 : ℝ)⁻¹) 1 <;> simp [hx]
      have hfi : Integrable (fun x ↦ |f n x| ^ (3 / 2 : ℝ)) μ :=
        hφ_int.mono' ((hfm n).aemeasurable.norm.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle x)
      exact ⟨hfi, integral_mono hfi hφ_int hle⟩
  have hμ0 : μ ({0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null inter_subset_left (Real.volume_singleton)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (ae_iff.mpr (by simp [hμ0]) : ∀ᵐ x ∂μ, x ≠ 0)] with x hx hx0
    have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    have hinv : (n + 1 : ℝ)⁻¹ < x := by
      have : x⁻¹ < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
      exact (inv_lt_comm₀ (by positivity) hxp).mpr this
    have hmem : x ∈ Ioc ((n + 1 : ℝ)⁻¹) 1 := ⟨hinv, hx.2⟩
    simp [f, hmem]
  have htm : TendstoInMeasure μ f atTop g :=
    tendstoInMeasure_of_tendsto_ae hfm hae
  exact ⟨hUI, ((vitali_convergence_iff hfm hgm).mpr ⟨htm, hUI⟩).2.2⟩

/-- **Non-UI counterexample (sharpness of Vitali & Dunford–Pettis)**:
`f n x = (n + 1) * 1_{(0, 1/(n+1)]}(x)` on `volume.restrict [0, 1]` satisfies `∫ |f n| = 1`
and `f n → 0` in measure, yet fails `L¹` convergence and is NOT uniformly integrable. -/
theorem non_ui_spike_counterexample :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℕ → ℝ → ℝ := fun n x ↦ (Ioc 0 ((n + 1 : ℝ)⁻¹)).indicator (fun _ ↦ (n + 1 : ℝ)) x
    (∀ n : ℕ, ∫ x, |f n x| ∂μ = 1) ∧
    TendstoInMeasure μ f atTop 0 ∧
    ¬ UniformIntegrable f 1 μ := by
  intro μ f
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n ↦
    aestronglyMeasurable_const.indicator measurableSet_Ioc
  have hI : ∀ n : ℕ, ∫ x, |f n x| ∂μ = 1 := fun n ↦ by
    have hnn : ∀ x, |f n x| = f n x := fun x ↦ by
      dsimp [f]
      by_cases hx : x ∈ Ioc 0 ((n + 1 : ℝ)⁻¹)
      · rw [Set.indicator_of_mem hx, abs_of_pos (by positivity)]
      · rw [Set.indicator_of_notMem hx, abs_zero]
    simp_rw [hnn]
    rw [show f n = (Ioc 0 ((n + 1 : ℝ)⁻¹)).indicator (fun _ ↦ (n + 1 : ℝ)) from rfl,
        integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
    have hsub : Ioc 0 ((n + 1 : ℝ)⁻¹) ⊆ Icc (0 : ℝ) 1 := fun x ⟨h1, h2⟩ ↦
      ⟨h1.le, h2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1)))⟩
    rw [Measure.real, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity),
        inv_mul_cancel₀ (by positivity)]
  have hμ0 : μ ({0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (ae_iff.mpr (by simp [hμ0]) : ∀ᵐ x ∂μ, x ≠ 0)] with x hx hx0
    have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    have hinv : (n + 1 : ℝ)⁻¹ < x := by
      have : x⁻¹ < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
      exact (inv_lt_comm₀ (by positivity) hxp).mpr this
    have hnm : x ∉ Ioc 0 ((n + 1 : ℝ)⁻¹) := fun ⟨_, h2⟩ ↦ not_lt_of_ge h2 hinv
    simp [f, hnm]
  have htm : TendstoInMeasure μ f atTop 0 :=
    tendstoInMeasure_of_tendsto_ae hfm hae
  have hnotUI : ¬ UniformIntegrable f 1 μ := fun hUI ↦ by
    have hconv := ((vitali_convergence_iff hfm
      (g := fun _ : ℝ ↦ (0 : ℝ)) aestronglyMeasurable_const).mpr ⟨htm, hUI⟩).2.2
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      hconv.congr fun n ↦ by simpa only [sub_zero] using hI n
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  exact ⟨hI, htm, hnotUI⟩

/-- **Weakly-convergent non-strongly-convergent sequence in `L¹([0, 1])`**:
alternating dyadic square waves `f n x = 1_{E n}(x)` are bounded (hence uniformly integrable) and
converge weakly to the constant `1/2` in `Lp ℝ 1 μ`, yet satisfy `‖f n - 1/2‖₁ = 1/2` for all
`n : ℕ`. -/
theorem weak_not_strong_dyadic_indicators :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ (f : ℕ → Lp ℝ 1 μ) (g : Lp ℝ 1 μ),
      (∀ n, ‖f n - g‖ = 1 / 2) ∧
      (∀ Λ : StrongDual ℝ (Lp ℝ 1 μ), Tendsto (fun n ↦ Λ (f n)) atTop (𝓝 (Λ g))) := by
  intro μ
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let E : ℕ → Set ℝ := fun n ↦
    ⋃ k ∈ Finset.range (2 ^ n), Ico ((2 * k : ℝ) / (2 ^ (n + 1) : ℝ))
      (((2 * k + 1 : ℝ)) / (2 ^ (n + 1) : ℝ))
  have hE_m : ∀ n, MeasurableSet (E n) := fun n ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
  let f : ℕ → Lp ℝ 1 μ := fun n ↦
    (memLp_indicator_const 1 (hE_m n) (1 : ℝ) (Or.inr (measure_ne_top μ (E n)))).toLp
      ((E n).indicator fun _ ↦ (1 : ℝ))
  let g : Lp ℝ 1 μ :=
    (memLp_const ((1 / 2 : ℝ))).toLp (fun _ : ℝ ↦ (1 / 2 : ℝ))
  have hf_coe : ∀ n, (f n : ℝ → ℝ) =ᵐ[μ] (E n).indicator fun _ ↦ (1 : ℝ) := fun n ↦
    MemLp.coeFn_toLp (memLp_indicator_const 1 (hE_m n) (1 : ℝ) (Or.inr (measure_ne_top μ (E n))))
  have hg_coe : (g : ℝ → ℝ) =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) :=
    MemLp.coeFn_toLp (memLp_const (1 / 2 : ℝ))
  have hUI : UniformIntegrable (fun n ↦ (f n : ℝ → ℝ)) 1 μ := by
    refine (uniformIntegrable_iff (le_refl 1) ENNReal.one_ne_top).mpr
      ⟨fun n ↦ Lp.aestronglyMeasurable (f n), fun _ _ ↦ ⟨2, fun n ↦ ?_⟩⟩
    have hae : ({x | (2 : ℝ≥0) ≤ ‖(f n : ℝ → ℝ) x‖₊}.indicator (f n : ℝ → ℝ)) =ᵐ[μ]
        (0 : ℝ → ℝ) := by
      filter_upwards [hf_coe n] with x hx
      have hle : ‖(f n : ℝ → ℝ) x‖₊ ≤ 1 := by
        rw [hx]; by_cases hxs : x ∈ E n <;> simp [hxs]
      have hnot : ¬ (2 : ℝ≥0) ≤ ‖(f n : ℝ → ℝ) x‖₊ := by
        intro h; have : (2 : ℝ≥0) ≤ 1 := h.trans hle; norm_num at this
      exact Set.indicator_of_notMem
        (show x ∉ {y | (2 : ℝ≥0) ≤ ‖(f n : ℝ → ℝ) y‖₊} from hnot) (f n : ℝ → ℝ)
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact @bot_le ℝ≥0∞ _ _ _
  have hE_meas : ∀ n : ℕ, μ.real (E n) = 1 / 2 := fun n ↦ by
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ n) : Set ℕ)
        fun k ↦ Ico ((2 * k : ℝ) / (2 ^ (n + 1) : ℝ))
          (((2 * k + 1 : ℝ)) / (2 ^ (n + 1) : ℝ)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro x ⟨hl1, hu1⟩ ⟨hl2, hu2⟩
      have hpos : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
      have h1 : (2 * k₁ : ℝ) < (2 * k₂ + 1 : ℝ) :=
        (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hl1 hu2)
      have h2 : (2 * k₂ : ℝ) < (2 * k₁ + 1 : ℝ) :=
        (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hl2 hu1)
      have h1' : 2 * k₁ < 2 * k₂ + 1 := by exact_mod_cast h1
      have h2' : 2 * k₂ < 2 * k₁ + 1 := by exact_mod_cast h2
      omega
    have hsub : E n ⊆ Icc (0 : ℝ) 1 := by
      rintro x hx; simp only [E, mem_iUnion, Finset.mem_range] at hx
      obtain ⟨k, hk, hl, hu⟩ := hx
      have hpos : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
      refine ⟨(div_nonneg (by positivity) hpos.le).trans hl, hu.le.trans ?_⟩
      rw [div_le_one hpos]
      have : 2 * k + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
      exact_mod_cast this
    have hE_vol : volume (E n) = ∑ k ∈ Finset.range (2 ^ n),
        volume (Ico ((2 * k : ℝ) / (2 ^ (n + 1) : ℝ)) (((2 * k + 1 : ℝ)) / (2 ^ (n + 1) : ℝ))) :=
      measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ico
    have hterm : ∀ k : ℕ,
        volume (Ico ((2 * k : ℝ) / (2 ^ (n + 1) : ℝ)) (((2 * k + 1 : ℝ)) / (2 ^ (n + 1) : ℝ))) =
          ENNReal.ofReal ((2 ^ (n + 1) : ℝ)⁻¹) := fun k ↦ by
      rw [Real.volume_Ico]; congr 1
      have hpos : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
      field_simp [hpos.ne']; ring
    rw [Measure.real, Measure.restrict_apply (hE_m n), inter_eq_left.mpr hsub, hE_vol]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  have hdist : ∀ n, ‖f n - g‖ = 1 / 2 := fun n ↦ by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (f n - g))]
    have hae : (fun x ↦ ‖(f n - g : Lp ℝ 1 μ) x‖ₑ) =ᵐ[μ] fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) := by
      filter_upwards [Lp.coeFn_sub (f n) g, hf_coe n, hg_coe] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      by_cases hxs : x ∈ E n
      · rw [Set.indicator_of_mem hxs, Real.enorm_eq_ofReal_abs]; norm_num
      · rw [Set.indicator_of_notMem hxs, Real.enorm_eq_ofReal_abs]; norm_num
    rw [lintegral_congr_ae hae, lintegral_const]
    have hμ1 : μ univ = 1 := by simp [μ]
    rw [hμ1, mul_one, ENNReal.toReal_ofReal (by norm_num)]
  have hI_Ico : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ x in Ico a b, (f n : ℝ → ℝ) x ∂μ) atTop (𝓝 ((b - a) / 2)) := by
    intro a b ha hab hb
    have hbd : ∀ n : ℕ,
        |∫ x in Ico a b, (f n : ℝ → ℝ) x ∂μ - (b - a) / 2| ≤ (2 ^ (n + 1) : ℝ)⁻¹ * 2 := by
      intro n
      let δ : ℝ := (2 ^ (n + 1) : ℝ)⁻¹
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      let kL : ℕ := Nat.ceil (a / (2 * δ))
      let kR : ℕ := Nat.floor (b / (2 * δ))
      let U : Set ℝ := ⋃ k ∈ Finset.Ico kL kR, Ico ((2 * k : ℝ) * δ) ((2 * k + 2 : ℝ) * δ)
      have hU_m : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
      have hU_sub : U ⊆ Ico a b := by
        rintro x hx; simp only [U, mem_iUnion, Finset.mem_Ico] at hx
        obtain ⟨k, ⟨h1, h2⟩, hl, hu⟩ := hx
        have hka : a ≤ (2 * k : ℝ) * δ := by
          have := (Nat.le_ceil (a / (2 * δ))).trans (Nat.cast_le.mpr h1)
          rw [div_le_iff₀ (by linarith)] at this; linarith
        have hkb : (2 * k + 2 : ℝ) * δ ≤ b := by
          have := (Nat.cast_le.mpr (show k + 1 ≤ kR from h2)).trans
            (Nat.floor_le (div_nonneg (ha.trans hab) (by linarith)))
          rw [le_div_iff₀ (by linarith)] at this; push_cast at this; linarith
        exact ⟨hka.trans hl, lt_of_lt_of_le hu hkb⟩
      have hU_half : ∫ x in U, (f n : ℝ → ℝ) x ∂μ = μ.real U / 2 := by
        have hdisj : Set.PairwiseDisjoint (Finset.Ico kL kR : Set ℕ)
            fun k ↦ Ico ((2 * k : ℝ) * δ) ((2 * k + 2 : ℝ) * δ) := by
          intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Set.disjoint_left]; rintro x ⟨hl1, hu1⟩ ⟨hl2, hu2⟩
          have h1 : (2 * k₁ : ℝ) < (2 * k₂ + 2 : ℝ) := by nlinarith [lt_of_le_of_lt hl1 hu2]
          have h2 : (2 * k₂ : ℝ) < (2 * k₁ + 2 : ℝ) := by nlinarith [lt_of_le_of_lt hl2 hu1]
          have h1' : 2 * k₁ < 2 * k₂ + 2 := by exact_mod_cast h1
          have h2' : 2 * k₂ < 2 * k₁ + 2 := by exact_mod_cast h2
          omega
        have hpair : ∀ k ∈ Finset.Ico kL kR,
            ∫ x in Ico ((2 * k : ℝ) * δ) ((2 * k + 2 : ℝ) * δ), (f n : ℝ → ℝ) x ∂μ = δ := by
          intro k hk
          have hk_lt : k < 2 ^ n := by
            have hkR : k < kR := (Finset.mem_Ico.mp hk).2
            have h1 : (kR : ℝ) ≤ b / (2 * δ) :=
              Nat.floor_le (div_nonneg (ha.trans hab) (by linarith))
            have h2 : b / (2 * δ) ≤ (2 ^ n : ℝ) := by
              rw [div_le_iff₀ (by linarith)]; dsimp [δ]; rw [pow_succ]; field_simp; linarith
            exact_mod_cast (lt_of_lt_of_le (Nat.cast_lt.mpr hkR) (h1.trans h2))
          have hsub_pair : Ico ((2 * k : ℝ) * δ) ((2 * k + 1 : ℝ) * δ) ⊆
              Ico ((2 * k : ℝ) * δ) ((2 * k + 2 : ℝ) * δ) :=
            fun x ⟨hl, hu⟩ ↦ ⟨hl, lt_of_lt_of_le hu (by linarith)⟩
          have hsub_Icc : Ico ((2 * k : ℝ) * δ) ((2 * k + 1 : ℝ) * δ) ⊆ Icc (0 : ℝ) 1 := by
            intro x ⟨hl, hu⟩
            refine ⟨(mul_nonneg (by positivity) hδ_pos.le).trans hl, hu.le.trans ?_⟩
            dsimp [δ]; rw [mul_inv_le_iff₀ (by positivity), one_mul, pow_succ]
            exact_mod_cast (by omega : 2 * k + 1 ≤ 2 ^ n * 2)
          have hae_eq : (f n : ℝ → ℝ) =ᵐ[μ.restrict (Ico ((2 * k : ℝ) * δ) ((2 * k + 2 : ℝ) * δ))]
              (Ico ((2 * k : ℝ) * δ) ((2 * k + 1 : ℝ) * δ)).indicator (fun _ ↦ (1 : ℝ)) := by
            filter_upwards [(hf_coe n).restrict, ae_restrict_mem measurableSet_Ico]
              with x h1 ⟨hxl, hxu⟩
            rw [h1]
            have hiff : x ∈ E n ↔ x ∈ Ico ((2 * k : ℝ) * δ) ((2 * k + 1 : ℝ) * δ) := by
              constructor
              · intro hxE; simp only [E, mem_iUnion, Finset.mem_range] at hxE
                obtain ⟨j, _, hjl, hju⟩ := hxE
                have heq : j = k := by
                  have hlt1 : (2 * j : ℝ) < (2 * k + 2 : ℝ) := by
                    have : (2 * j : ℝ) * δ < (2 * k + 2 : ℝ) * δ :=
                      lt_of_le_of_lt (by simpa [δ, div_eq_mul_inv] using hjl) hxu
                    nlinarith
                  have hlt2 : (2 * k : ℝ) < (2 * j + 1 : ℝ) := by
                    have : (2 * k : ℝ) * δ < (2 * j + 1 : ℝ) * δ :=
                      lt_of_le_of_lt hxl (by simpa [δ, div_eq_mul_inv] using hju)
                    nlinarith
                  have h1' : 2 * j < 2 * k + 2 := by exact_mod_cast hlt1
                  have h2' : 2 * k < 2 * j + 1 := by exact_mod_cast hlt2
                  omega
                subst heq; simpa [δ, div_eq_mul_inv] using (⟨hjl, hju⟩ : _ ≤ x ∧ x < _)
              · intro hxI; simp only [E, mem_iUnion, Finset.mem_range]
                exact ⟨k, hk_lt, by simpa [δ, div_eq_mul_inv] using hxI⟩
            by_cases hxm : x ∈ Ico ((2 * k : ℝ) * δ) ((2 * k + 1 : ℝ) * δ)
            · simp [hxm, hiff.mpr hxm]
            · simp [hxm, hiff.not.mpr hxm]
          rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ico,
              setIntegral_const, smul_eq_mul, mul_one, Measure.real,
              Measure.restrict_restrict measurableSet_Ico,
              Measure.restrict_apply measurableSet_Ico,
              inter_eq_left.mpr (subset_inter hsub_pair hsub_Icc),
              Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
          ring
        rw [integral_biUnion_finset (Finset.Ico kL kR) (fun _ _ ↦ measurableSet_Ico) hdisj
            (fun _ _ ↦ (lp_int (f n)).integrableOn),
            Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
        have hμU : μ.real U = ((Finset.Ico kL kR).card : ℝ) * (2 * δ) := by
          have hsub_U : U ⊆ Icc (0 : ℝ) 1 :=
            hU_sub.trans fun x ⟨hl, hu⟩ ↦ ⟨ha.trans hl, hu.le.trans hb⟩
          rw [Measure.real, Measure.restrict_apply hU_m, inter_eq_left.mpr hsub_U,
              measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
          have ht : ∀ k : ℕ, volume (Ico ((2 * k : ℝ) * δ) ((2 * k + 2 : ℝ) * δ)) =
              ENNReal.ofReal (2 * δ) := fun _ ↦ by rw [Real.volume_Ico]; congr 1; ring
          rw [Finset.sum_congr rfl (fun k _ ↦ ht k), Finset.sum_const, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
        rw [hμU]; ring
      have hdiff_bd : μ.real (Ico a b \ U) ≤ 4 * δ := by
        by_cases hLR : kL ≤ kR
        · have hsub_d : Ico a b \ U ⊆
              Ico a ((2 * kL : ℝ) * δ) ∪ Ico ((2 * kR : ℝ) * δ) b := by
            rintro x ⟨⟨hxa, hxb⟩, hxU⟩
            by_cases h1 : x < (2 * kL : ℝ) * δ
            · exact Or.inl ⟨hxa, h1⟩
            · push Not at h1
              by_cases h2 : (2 * kR : ℝ) * δ ≤ x
              · exact Or.inr ⟨h2, hxb⟩
              · push Not at h2
                exfalso; apply hxU
                simp only [U, mem_iUnion, Finset.mem_Ico]
                let k : ℕ := Nat.floor (x / (2 * δ))
                have hk1 : kL ≤ k := Nat.le_floor (by rw [le_div_iff₀ (by linarith)]; linarith)
                have hk2 : k < kR := by
                  have : (k : ℝ) < (kR : ℝ) := lt_of_le_of_lt
                    (Nat.floor_le (div_nonneg (ha.trans hxa) (by linarith)))
                    (by rw [div_lt_iff₀ (by linarith)]; linarith)
                  exact_mod_cast this
                refine ⟨k, ⟨hk1, hk2⟩, ?_, ?_⟩
                · have hfl : (k : ℝ) ≤ x / (2 * δ) :=
                    Nat.floor_le (div_nonneg (ha.trans hxa) (by linarith))
                  rw [le_div_iff₀ (by linarith)] at hfl; linarith
                · have hfu : x / (2 * δ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
                  rw [div_lt_iff₀ (by linarith)] at hfu; linarith
          have hL_bd : (2 * kL : ℝ) * δ - a ≤ 2 * δ := by
            have hce : (kL : ℝ) < a / (2 * δ) + 1 :=
              Nat.ceil_lt_add_one (div_nonneg ha (by linarith : (0 : ℝ) ≤ 2 * δ))
            have hmul : (kL : ℝ) * (2 * δ) ≤ (a / (2 * δ) + 1) * (2 * δ) :=
              mul_le_mul_of_nonneg_right hce.le (by linarith)
            rw [add_mul, div_mul_cancel₀ _ (by linarith), one_mul] at hmul; linarith
          have hR_bd : b - (2 * kR : ℝ) * δ ≤ 2 * δ := by
            have := Nat.lt_floor_add_one (b / (2 * δ))
            rw [div_lt_iff₀ (by linarith)] at this; linarith
          have hI1 : μ.real (Ico a ((2 * kL : ℝ) * δ)) ≤ 2 * δ := by
            rw [Measure.real, Measure.restrict_apply measurableSet_Ico]
            calc (volume (Ico a ((2 * kL : ℝ) * δ) ∩ Icc 0 1)).toReal
                ≤ (volume (Ico a ((2 * kL : ℝ) * δ))).toReal :=
                  ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
                    (measure_mono inter_subset_left)
              _ ≤ 2 * δ := by
                  rw [Real.volume_Ico]
                  by_cases hpos' : 0 ≤ (2 * kL : ℝ) * δ - a
                  · rwa [ENNReal.toReal_ofReal hpos']
                  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos'), ENNReal.toReal_zero]
                    linarith
          have hI2 : μ.real (Ico ((2 * kR : ℝ) * δ) b) ≤ 2 * δ := by
            rw [Measure.real, Measure.restrict_apply measurableSet_Ico]
            calc (volume (Ico ((2 * kR : ℝ) * δ) b ∩ Icc 0 1)).toReal
                ≤ (volume (Ico ((2 * kR : ℝ) * δ) b)).toReal :=
                  ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
                    (measure_mono inter_subset_left)
              _ ≤ 2 * δ := by
                  rw [Real.volume_Ico]
                  by_cases hpos' : 0 ≤ b - (2 * kR : ℝ) * δ
                  · rwa [ENNReal.toReal_ofReal hpos']
                  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos'), ENNReal.toReal_zero]
                    linarith
          calc μ.real (Ico a b \ U)
              ≤ μ.real (Ico a ((2 * kL : ℝ) * δ) ∪ Ico ((2 * kR : ℝ) * δ) b) :=
                measureReal_mono hsub_d
            _ ≤ μ.real (Ico a ((2 * kL : ℝ) * δ)) + μ.real (Ico ((2 * kR : ℝ) * δ) b) :=
                measureReal_union_le _ _
            _ ≤ 2 * δ + 2 * δ := add_le_add hI1 hI2
            _ = 4 * δ := by ring
        · push Not at hLR
          have hba : b - a ≤ 4 * δ := by
            have h1 : (kL : ℝ) - 1 < a / (2 * δ) := by
              have hce : (kL : ℝ) < a / (2 * δ) + 1 :=
                Nat.ceil_lt_add_one (div_nonneg ha (by linarith : (0 : ℝ) ≤ 2 * δ))
              linarith
            have h2 : b / (2 * δ) < (kR : ℝ) + 1 := Nat.lt_floor_add_one _
            have h3 : (kR : ℝ) + 1 ≤ (kL : ℝ) := by exact_mod_cast (by omega : kR + 1 ≤ kL)
            have : b / (2 * δ) - a / (2 * δ) < 2 := by linarith
            rw [← sub_div, div_lt_iff₀ (by linarith)] at this; linarith
          calc μ.real (Ico a b \ U) ≤ μ.real (Ico a b) := measureReal_mono Set.sdiff_subset
            _ = b - a := by
                have hsub : Ico a b ⊆ Icc (0 : ℝ) 1 :=
                  fun x ⟨hl, hu⟩ ↦ ⟨ha.trans hl, hu.le.trans hb⟩
                rw [Measure.real, Measure.restrict_apply measurableSet_Ico,
                    inter_eq_left.mpr hsub, Real.volume_Ico,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
            _ ≤ 4 * δ := hba
      have hsplit : ∫ x in Ico a b, (f n : ℝ → ℝ) x ∂μ =
          (∫ x in U, (f n : ℝ → ℝ) x ∂μ) + (∫ x in Ico a b \ U, (f n : ℝ → ℝ) x ∂μ) := by
        have hdisj : Disjoint U (Ico a b \ U) := disjoint_sdiff_self_right
        rw [← setIntegral_union hdisj (measurableSet_Ico.diff hU_m)
              (lp_int (f n)).integrableOn (lp_int (f n)).integrableOn,
            union_sdiff_cancel hU_sub]
      have hdiff_I : 0 ≤ ∫ x in Ico a b \ U, (f n : ℝ → ℝ) x ∂μ ∧
          ∫ x in Ico a b \ U, (f n : ℝ → ℝ) x ∂μ ≤ μ.real (Ico a b \ U) := by
        constructor
        · refine integral_nonneg_of_ae (by
            filter_upwards [(hf_coe n).restrict] with x hx
            rw [hx]; by_cases hm : x ∈ E n <;> simp [hm])
        · calc ∫ x in Ico a b \ U, (f n : ℝ → ℝ) x ∂μ
              ≤ ∫ _x in Ico a b \ U, (1 : ℝ) ∂μ :=
                integral_mono_ae (lp_int (f n)).integrableOn (integrable_const 1).integrableOn
                  (by filter_upwards [(hf_coe n).restrict] with x hx
                      rw [hx]; by_cases hm : x ∈ E n <;> simp [hm])
            _ = μ.real (Ico a b \ U) := by simp
      have hμ_ab : μ.real (Ico a b) = b - a := by
        have hsub : Ico a b ⊆ Icc (0 : ℝ) 1 := fun x ⟨hl, hu⟩ ↦ ⟨ha.trans hl, hu.le.trans hb⟩
        rw [Measure.real, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub,
            Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      have hμ_split : μ.real U + μ.real (Ico a b \ U) = b - a := by
        rw [← measureReal_union disjoint_sdiff_self_right (measurableSet_Ico.diff hU_m)
              (measure_ne_top μ _) (measure_ne_top μ _),
            union_sdiff_cancel hU_sub, hμ_ab]
      rw [hsplit, hU_half, abs_le]; constructor <;> linarith
    have ht0 : Tendsto (fun n : ℕ ↦ (2 ^ (n + 1) : ℝ)⁻¹ * 2) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      refine h.congr fun n ↦ ?_
      rw [one_div, inv_pow, pow_succ, mul_inv]; ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ abs_nonneg _) hbd ht0)
  have hset_t : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n : ℕ ↦ ∫ x in s, (f n : ℝ → ℝ) x ∂μ) atTop
        (𝓝 (∫ x in s, (g : ℝ → ℝ) x ∂μ)) := fun s hs ↦ by
    have hI_all : ∀ a b : ℝ, a ≤ b →
        Tendsto (fun n : ℕ ↦ ∫ x in Ico a b, (f n : ℝ → ℝ) x ∂μ) atTop
          (𝓝 (μ.real (Ico a b) / 2)) := fun a b hab ↦ by
      let a' : ℝ := max a 0
      let b' : ℝ := min b 1
      have hμ1 : μ ({1} : Set ℝ) = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton 1)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      have hsub_ae : Ico a b =ᵐ[μ] Ico a' b' := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          (ae_iff.mpr (by simp [hμ1]) : ∀ᵐ x ∂μ, x ≠ 1)] with x hx hx1
        have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
        change (Ico a b x) = (Ico a' b' x)
        exact propext ⟨fun h ↦ ⟨max_le h.1 hx.1, lt_min h.2 hx_lt1⟩,
          fun h ↦ ⟨(le_max_left a 0).trans h.1, lt_of_lt_of_le h.2 (min_le_left b 1)⟩⟩
      by_cases hle : a' ≤ b'
      · have hμ_eq : μ.real (Ico a b) = b' - a' := by
          rw [measureReal_congr hsub_ae, Measure.real,
              Measure.restrict_apply measurableSet_Ico,
              inter_eq_left.mpr (show Ico a' b' ⊆ Icc (0 : ℝ) 1 from fun x hx ↦
                ⟨(le_max_right a 0).trans hx.1, hx.2.le.trans (min_le_right b 1)⟩),
              Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
        rw [hμ_eq]
        exact (hI_Ico a' b' (le_max_right a 0) hle (min_le_right b 1)).congr fun n ↦
          setIntegral_congr_set hsub_ae.symm
      · push Not at hle
        have hemp : Ico a' b' = ∅ := Ico_eq_empty_of_le hle.le
        have hμ0 : μ.real (Ico a b) = 0 := by
          rw [measureReal_congr hsub_ae, hemp, measureReal_empty]
        rw [hμ0, zero_div]
        exact tendsto_const_nhds.congr fun n ↦ by
          rw [setIntegral_congr_set hsub_ae, hemp, setIntegral_empty]
    have hbd_f : ∀ n (s₁ s₂ : Set ℝ), MeasurableSet s₁ → MeasurableSet s₂ →
        |∫ x in s₁, (f n : ℝ → ℝ) x ∂μ - ∫ x in s₂, (f n : ℝ → ℝ) x ∂μ| ≤
          μ.real (s₁ ∆ s₂) := fun n s₁ s₂ hs₁ hs₂ ↦ by
      have h01 : ∀ᵐ x ∂μ, 0 ≤ (f n : ℝ → ℝ) x ∧ (f n : ℝ → ℝ) x ≤ 1 :=
        (hf_coe n).mono fun x hx ↦ by rw [hx]; by_cases h : x ∈ E n <;> simp [h]
      have hsplit : ∫ x in s₁, (f n : ℝ → ℝ) x ∂μ - ∫ x in s₂, (f n : ℝ → ℝ) x ∂μ =
          (∫ x in s₁ \ s₂, (f n : ℝ → ℝ) x ∂μ) - (∫ x in s₂ \ s₁, (f n : ℝ → ℝ) x ∂μ) := by
        have h1 : ∫ x in s₁, (f n : ℝ → ℝ) x ∂μ =
            (∫ x in s₁ ∩ s₂, (f n : ℝ → ℝ) x ∂μ) + (∫ x in s₁ \ s₂, (f n : ℝ → ℝ) x ∂μ) := by
          rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
                (hs₁.diff hs₂) (lp_int (f n)).integrableOn (lp_int (f n)).integrableOn,
              inter_union_sdiff]
        have h2 : ∫ x in s₂, (f n : ℝ → ℝ) x ∂μ =
            (∫ x in s₁ ∩ s₂, (f n : ℝ → ℝ) x ∂μ) + (∫ x in s₂ \ s₁, (f n : ℝ → ℝ) x ∂μ) := by
          rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_left)
                (hs₂.diff hs₁) (lp_int (f n)).integrableOn (lp_int (f n)).integrableOn,
              inter_comm s₁ s₂, inter_union_sdiff]
        linarith
      have hle_set : ∀ t : Set ℝ, MeasurableSet t →
          0 ≤ ∫ x in t, (f n : ℝ → ℝ) x ∂μ ∧ ∫ x in t, (f n : ℝ → ℝ) x ∂μ ≤ μ.real t := fun t _ ↦
        ⟨integral_nonneg_of_ae ((h01.filter_mono ae_restrict_le).mono fun _ h ↦ h.1),
         (integral_mono_ae (lp_int (f n)).integrableOn (integrable_const 1).integrableOn
            ((h01.filter_mono ae_restrict_le).mono fun _ h ↦ h.2)).trans_eq (by simp)⟩
      have hb1 := hle_set (s₁ \ s₂) (hs₁.diff hs₂)
      have hb2 := hle_set (s₂ \ s₁) (hs₂.diff hs₁)
      have hμ_sd : μ.real (s₁ \ s₂) + μ.real (s₂ \ s₁) = μ.real (s₁ ∆ s₂) := by
        rw [← measureReal_union disjoint_sdiff_sdiff (hs₂.diff hs₁)
              (measure_ne_top μ _) (measure_ne_top μ _)]
        rfl
      rw [hsplit, abs_le]; constructor <;> linarith
    let C : Set ℝ → Prop := fun t ↦
      Tendsto (fun n : ℕ ↦ ∫ x in t, (f n : ℝ → ℝ) x ∂μ) atTop (𝓝 (μ.real t / 2))
    have hpi : IsPiSystem {t : Set ℝ | ∃ a b : ℝ, t = Ico a b} := by
      rintro s₁ ⟨a₁, b₁, rfl⟩ s₂ ⟨a₂, b₂, rfl⟩ _
      exact ⟨max a₁ a₂, min b₁ b₂, Ico_inter_Ico⟩
    have hgen : Real.measurableSpace = MeasurableSpace.generateFrom
        {t : Set ℝ | ∃ a b : ℝ, t = Ico a b} := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun t ⟨_, _, ht⟩ ↦
        ht ▸ measurableSet_Ico)
      refine (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ico ℝ)).le.trans ?_
      exact MeasurableSpace.generateFrom_mono fun s ⟨a, b, _, hs⟩ ↦ ⟨a, b, hs.symm⟩
    have hC_s : C s := by
      refine MeasurableSpace.induction_on_inter hgen hpi (by simp [C]) ?_ ?_ ?_ s hs
      · rintro _ ⟨a, b, rfl⟩
        by_cases hab : a ≤ b
        · exact hI_all a b hab
        · simp [C, Ico_eq_empty_of_le (le_of_not_ge hab)]
      · intro t ht hCt
        have hcomp : ∀ n, ∫ x in tᶜ, (f n : ℝ → ℝ) x ∂μ =
            (∫ x, (f n : ℝ → ℝ) x ∂μ) - ∫ x in t, (f n : ℝ → ℝ) x ∂μ := fun n ↦ by
          linarith [integral_add_compl ht (lp_int (f n))]
        have htot : Tendsto (fun n : ℕ ↦ ∫ x, (f n : ℝ → ℝ) x ∂μ) atTop (𝓝 (1 / 2)) :=
          tendsto_const_nhds.congr fun n ↦ by
            rw [integral_congr_ae (hf_coe n), integral_indicator (hE_m n),
                setIntegral_const, smul_eq_mul, mul_one, hE_meas n]
        have hμc : μ.real tᶜ / 2 = 1 / 2 - μ.real t / 2 := by
          have := measureReal_add_measureReal_compl ht (μ := μ)
          have h1 : μ.real univ = 1 := by simp [μ]
          linarith
        dsimp [C]; rw [hμc]
        exact (htot.sub hCt).congr fun n ↦ (hcomp n).symm
      · intro t hdisj htm hCt
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        have hsum_t : HasSum (fun k : ℕ ↦ μ.real (t k)) (μ.real (⋃ k : ℕ, t k)) := by
          have h1 := measure_iUnion hdisj htm (μ := μ)
          have hfin : ∑' k : ℕ, μ (t k) ≠ ⊤ := by rw [← h1]; exact measure_ne_top μ _
          have hhs : HasSum (fun k : ℕ ↦ (μ (t k)).toReal) (∑' k : ℕ, (μ (t k)).toReal) :=
            (ENNReal.summable_toReal hfin).hasSum
          rwa [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ (t k)), ← h1] at hhs
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsum_t.tendsto_sum_nat (ε / 4) (by positivity)
        let U : Set ℝ := ⋃ k ∈ Finset.range K, t k
        have hU_m : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ ↦ htm k
        have hU_sub : U ⊆ ⋃ k : ℕ, t k := by
          rintro x hx; simp only [U, mem_iUnion, Finset.mem_range] at hx ⊢
          obtain ⟨k, _, hk⟩ := hx; exact ⟨k, hk⟩
        have hsum_eq : μ.real U = ∑ k ∈ Finset.range K, μ.real (t k) := by
          rw [Measure.real, measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj hne)
                (fun k _ ↦ htm k), ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (t k))]
          rfl
        have htail_μ : μ.real ((⋃ k : ℕ, t k) \ U) < ε / 4 := by
          rw [measureReal_sdiff hU_sub hU_m, hsum_eq]
          have := hK K le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
        have hfin_t : Tendsto (fun n : ℕ ↦ ∫ x in U, (f n : ℝ → ℝ) x ∂μ) atTop
            (𝓝 ((∑ k ∈ Finset.range K, μ.real (t k)) / 2)) := by
          have h1 : ∀ n, ∫ x in U, (f n : ℝ → ℝ) x ∂μ =
              ∑ k ∈ Finset.range K, ∫ x in t k, (f n : ℝ → ℝ) x ∂μ := fun n ↦
            integral_biUnion_finset (Finset.range K) (fun k _ ↦ htm k)
              (fun k₁ _ k₂ _ hne ↦ hdisj hne) (fun k _ ↦ (lp_int (f n)).integrableOn)
          simp_rw [h1, Finset.sum_div]
          exact tendsto_finsetSum _ fun k _ ↦ hCt k
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_t (ε / 4) (by positivity)
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 : |∫ x in ⋃ k : ℕ, t k, (f n : ℝ → ℝ) x ∂μ -
            ∫ x in U, (f n : ℝ → ℝ) x ∂μ| < ε / 4 := by
          refine lt_of_le_of_lt (hbd_f n _ _ (MeasurableSet.iUnion htm) hU_m) ?_
          rwa [symmDiff_of_ge hU_sub]
        have h2 : |∫ x in U, (f n : ℝ → ℝ) x ∂μ -
            (∑ k ∈ Finset.range K, μ.real (t k)) / 2| < ε / 4 := by
          simpa [Real.dist_eq] using hN n hn
        have h3 : |(∑ k ∈ Finset.range K, μ.real (t k)) / 2 - μ.real (⋃ k : ℕ, t k) / 2| <
            ε / 8 := by
          have := hK K le_rfl; rw [Real.dist_eq] at this
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        rw [Real.dist_eq]
        linarith [abs_sub_le (∫ x in ⋃ k : ℕ, t k, (f n : ℝ → ℝ) x ∂μ)
          (∫ x in U, (f n : ℝ → ℝ) x ∂μ) (μ.real (⋃ k : ℕ, t k) / 2),
          abs_sub_le (∫ x in U, (f n : ℝ → ℝ) x ∂μ)
          ((∑ k ∈ Finset.range K, μ.real (t k)) / 2) (μ.real (⋃ k : ℕ, t k) / 2)]
    rw [integral_congr_ae hg_coe.restrict, setIntegral_const, smul_eq_mul]
    have hC_s' := hC_s; dsimp [C] at hC_s'
    simpa only [one_mul, mul_comm, div_eq_mul_inv] using hC_s'
  exact ⟨f, g, hdist, (dunford_pettis_set_integral_iff hUI).mpr hset_t⟩

end OptimizationDynamics.Test.Foundations.DunfordPettisTheorem
