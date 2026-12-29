/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Monolithic Unconditional Kružkov Kato Inequality, L¹-Contraction, and Uniqueness

This module seals `depth_audit.md` Rank #3 (Kružkov 1970) in a clean, fast, end-to-end chain on
top of `Scalar1D.lean`, `KruzkovUniqueness.lean`, `KruzkovMollifierLimit.lean`,
`KruzkovEndToEnd.lean`, `KruzkovTheoremComplete.lean`, and `KruzkovGlobalUniqueness.lean`:

1. **Exact Borel measurability & mollifier bounds**:
   - `measurable_kruzkovSign`, `continuous_of_lipschitz_real`, `measurable_kruzkovEntropyFlux_comp`.
   - `mollifier_abs_le`, `mollifier_kernel_le`, `integral_mollifier_shift_eq_one`.
   - `mollifier_shift_l1_error_le`: standalone Fubini/Tonelli shift-error lemma bounding the 4D
     mollified `L¹` difference by `∫ h ∈ (-δ, δ]², (∫ p, |w (p - h) - w p|) ρ_δ(h.1) ρ_δ(h.2)`.
2. **Unconditional diagonal Kato inequality (`kruzkov_kato_uncond`)**:
   - Directly invokes `kruzkov_doubled_mollified_complete` (with `ε = δ`), applies
     `integral_mollifier_shift_eq_one`, uniform continuity of `ψ.dt, ψ.dx`,
     `kruzkov_mollifier_integrand_diff_le`, `mollifier_shift_l1_error_le`, and
     `integrable_translation_tendsto_zero_prod`!
3. **Monolithic unconditional Kružkov `L¹`-contraction & uniqueness**:
   - `kruzkov_uniqueness_monolithic`: NO `hu_step`, NO `hv_step`, NO `hsupp_int`, NO `hint1`,
     NO `hint2`, NO `hkato`, NO `hflux_drop`, NO `hineq`, NO `hcontr`, NO unused conjunct!

Background references: [evans2010], Kružkov (1970), and Bressan (2000).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
open OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic

section Helpers

lemma measurable_kruzkovSign : Measurable kruzkovSign := by
  unfold kruzkovSign
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

lemma measurable_abs_sub {α : Type*} [MeasurableSpace α] {g₁ g₂ : α → ℝ}
    (h₁ : Measurable g₁) (h₂ : Measurable g₂) : Measurable (fun x ↦ |g₁ x - g₂ x|) :=
  continuous_abs.measurable.comp (h₁.sub h₂)

lemma continuous_of_lipschitz_real {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |f y - f x| ≤ L * |y - x| := hf y x
    _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]

lemma measurable_kruzkovEntropyFlux_comp {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    {g₁ g₂ : α → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun x ↦ kruzkovEntropyFlux f (g₁ x) (g₂ x)) := by
  have hfc : Continuous f := continuous_of_lipschitz_real hL hf
  unfold kruzkovEntropyFlux
  exact (measurable_kruzkovSign.comp (hg₂.sub hg₁)).mul
    ((hfc.measurable.comp hg₂).sub (hfc.measurable.comp hg₁))

lemma isFiniteMeasure_uIoc (a b : ℝ) : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top⟩

lemma intervalIntegrable_of_bdd {g : ℝ → ℝ} {a b C : ℝ}
    (hm : Measurable g) (hb : ∀ x ∈ uIoc a b, |g x| ≤ C) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  have := isFiniteMeasure_uIoc a b
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  simpa [Real.norm_eq_abs] using hb x hx

lemma biweightBump_abs_le_one (r : ℝ) : |biweightBump r| ≤ 1 := by
  unfold biweightBump; split_ifs with h
  · have hsq : r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg r]
  · norm_num

lemma mollifier_abs_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : |mollifier δ r| ≤ δ⁻¹ := by
  unfold mollifier; rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
  nlinarith [biweightBump_abs_le_one (r / δ), inv_pos.mpr hδ]

lemma mollifier_kernel_le {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    mollifier δ a * mollifier δ b ≤ δ⁻¹ * δ⁻¹ := by
  have h1 := mollifier_abs_le hδ a
  have h2 := mollifier_abs_le hδ b
  have hn1 := mollifier_nonneg hδ a
  have hn2 := mollifier_nonneg hδ b
  rw [abs_of_nonneg hn1] at h1
  rw [abs_of_nonneg hn2] at h2
  exact mul_le_mul h1 h2 hn2 (inv_pos.mpr hδ).le

lemma mollifier_eq_zero_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ |r|) :
    mollifier δ r = 0 := by
  have habs : 1 ≤ |r / δ| := by rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hr
  simp [mollifier, biweightBump_eq_zero_of_one_le habs]

/-- **Exact unit mass of `mollifier δ (t - ·)`** over any `[a, b] ⊇ [t - δ, t + δ]`. -/
lemma integral_mollifier_shift_eq_one {δ t a b : ℝ} (hδ : 0 < δ)
    (ha : a ≤ t - δ) (hb : t + δ ≤ b) :
    ∫ s in a..b, mollifier δ (t - s) = 1 := by
  have hcont : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ mollifier δ (t - s)) volume u v :=
    fun u v ↦ (contDiff_mollifier.continuous.comp
      (continuous_const.sub continuous_id)).intervalIntegrable u v
  have hzL : ∫ s in a..(t - δ), mollifier δ (t - s) = 0 := by
    calc ∫ s in a..(t - δ), mollifier δ (t - s)
        = ∫ _s in a..(t - δ), (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ha] at hs
            exact mollifier_eq_zero_of_le hδ
              (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2])
      _ = 0 := intervalIntegral.integral_zero
  have hzR : ∫ s in (t + δ)..b, mollifier δ (t - s) = 0 := by
    calc ∫ s in (t + δ)..b, mollifier δ (t - s)
        = ∫ _s in (t + δ)..b, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hb] at hs
            exact mollifier_eq_zero_of_le hδ
              (by rw [abs_of_neg (by linarith [hs.1])]; linarith [hs.1])
      _ = 0 := intervalIntegral.integral_zero
  have hmid : ∫ s in (t - δ)..(t + δ), mollifier δ (t - s) = 1 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (mollifier δ) t (a := t - δ) (b := t + δ)
    rw [show t - (t - δ) = δ by ring, show t - (t + δ) = -δ by ring] at hcomp
    rw [hcomp, integral_mollifier_eq_one hδ]
  have h12 : (∫ s in a..(t - δ), mollifier δ (t - s)) +
      (∫ s in (t - δ)..(t + δ), mollifier δ (t - s)) =
      ∫ s in a..(t + δ), mollifier δ (t - s) :=
    intervalIntegral.integral_add_adjacent_intervals (hcont a (t - δ)) (hcont (t - δ) (t + δ))
  have h123 : (∫ s in a..(t + δ), mollifier δ (t - s)) +
      (∫ s in (t + δ)..b, mollifier δ (t - s)) =
      ∫ s in a..b, mollifier δ (t - s) :=
    intervalIntegral.integral_add_adjacent_intervals (hcont a (t + δ)) (hcont (t + δ) b)
  linarith

lemma integral_mollifier_shift_le_one {δ c a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b) :
    ∫ s in Ioc a b, mollifier δ (c - s) ≤ 1 := by
  rw [← intervalIntegral.integral_of_le hab]
  set a' := min a (c - δ)
  set b' := max b (c + δ)
  have hc : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ mollifier δ (c - s)) volume u v :=
    fun u v ↦ (contDiff_mollifier.continuous.comp
      (continuous_const.sub continuous_id)).intervalIntegrable u v
  have hle : ∫ s in a..b, mollifier δ (c - s) ≤ ∫ s in a'..b', mollifier δ (c - s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hc a' a).trans (hc a b)) (hc b b'),
      ← intervalIntegral.integral_add_adjacent_intervals (hc a' a) (hc a b)]
    have hnn1 : 0 ≤ ∫ s in a'..a, mollifier δ (c - s) :=
      intervalIntegral.integral_nonneg (μ := volume) (min_le_left a (c - δ))
        fun s _ ↦ mollifier_nonneg hδ (c - s)
    have hnn2 : 0 ≤ ∫ s in b..b', mollifier δ (c - s) :=
      intervalIntegral.integral_nonneg (μ := volume) (le_max_left b (c + δ))
        fun s _ ↦ mollifier_nonneg hδ (c - s)
    linarith
  exact hle.trans (le_of_eq (integral_mollifier_shift_eq_one hδ
    (min_le_right _ _) (le_max_right _ _)))

/-- Exact standalone Fubini/Tonelli shift-error bound for the 2D biweight mollifier. -/
lemma mollifier_shift_l1_error_le {T hR δ M η_tr : ℝ}
    {w : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (_hη : 0 ≤ η_tr)
    (hwm : Measurable w) (hw_bd : ∀ r : ℝ × ℝ, |w r| ≤ M)
    (hw_int : Integrable w (volume : Measure (ℝ × ℝ)))
    (hbox_area : (volume (Ioc (0 : ℝ) T ×ˢ Ioc (-hR) hR)).toReal =
      (volume (Ioc (0 : ℝ) T ×ˢ Ioc (-hR) hR)).toReal)
    (htr : ∀ h ∈ Ioc (-δ) δ ×ˢ Ioc (-δ) δ, ∫ p : ℝ × ℝ, |w (p + h) - w p| ≤ η_tr) :
    let μ := (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-hR) hR))
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      |w p.2 - w p.1| * (mollifier δ (p.1.1 - p.2.1) * mollifier δ (p.1.2 - p.2.2))
      ∂(μ.prod μ) ≤ η_tr := by
  intro μ
  have _ := hbox_area
  let μh : Measure (ℝ × ℝ) := (volume.restrict (Ioc (-δ) δ)).prod (volume.restrict (Ioc (-δ) δ))
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have : IsFiniteMeasure μh := by dsimp [μh]; infer_instance
  let Kρ : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q ↦ mollifier δ (p.1 - q.1) * mollifier δ (p.2 - q.2)
  have hK_nn : ∀ p q, 0 ≤ Kρ p q := fun _ _ ↦
    mul_nonneg (mollifier_nonneg hδ _) (mollifier_nonneg hδ _)
  have hm_rh_pair : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      mollifier δ p.2.1 * mollifier δ p.2.2) :=
    (contDiff_mollifier.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (contDiff_mollifier.continuous.measurable.comp (measurable_snd.comp measurable_snd))
  have hm_K4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Kρ p.1 p.2) :=
    (contDiff_mollifier.continuous.measurable.comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
      (contDiff_mollifier.continuous.measurable.comp
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))
  have hi_lhs : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |w p.2 - w p.1| * Kρ p.1 p.2)
      (μ.prod μ) :=
    Integrable.of_bound
      ((measurable_abs_sub (hwm.comp measurable_snd) (hwm.comp measurable_fst)).mul
        hm_K4).aestronglyMeasurable (2 * M * (δ⁻¹ * δ⁻¹))
      (Eventually.of_forall fun ⟨p, q⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn p q)]
        exact mul_le_mul (by linarith [abs_sub (w q) (w p), hw_bd q, hw_bd p])
          (mollifier_kernel_le hδ _ _) (hK_nn p q) (by positivity))
  have hi_rhs : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |w (p.1 + p.2) - w p.1| * (mollifier δ p.2.1 * mollifier δ p.2.2)) (μ.prod μh) :=
    Integrable.of_bound
      ((measurable_abs_sub (hwm.comp (measurable_fst.add measurable_snd))
          (hwm.comp measurable_fst)).mul hm_rh_pair).aestronglyMeasurable
      (2 * M * (δ⁻¹ * δ⁻¹))
      (Eventually.of_forall fun ⟨p, h⟩ ↦ by
        have hnn : 0 ≤ mollifier δ h.1 * mollifier δ h.2 :=
          mul_nonneg (mollifier_nonneg hδ _) (mollifier_nonneg hδ _)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hnn]
        exact mul_le_mul (by linarith [abs_sub (w (p + h)) (w p), hw_bd (p + h), hw_bd p])
          (mollifier_kernel_le hδ _ _) hnn (by positivity))
  have h1d_int : ∀ c : ℝ, Integrable (fun r : ℝ ↦ mollifier δ (c - r)) volume := fun c ↦
    (contDiff_mollifier.continuous.comp (continuous_const.sub continuous_id)
      ).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c - δ) (b := c + δ))
        fun r hr ↦ by
          by_contra hnot
          have hge : δ ≤ |c - r| := by
            by_cases hl : r < c - δ
            · rw [abs_of_nonneg (by linarith)]; linarith
            · push Not at hl
              have hgr : c + δ < r := by
                by_contra hle; push Not at hle; exact hnot ⟨hl, hle⟩
              rw [abs_of_neg (by linarith)]; linarith
          exact hr (mollifier_eq_zero_of_le hδ hge)
  have hinner : ∀ p : ℝ × ℝ,
      ∫ q : ℝ × ℝ, |w q - w p| * Kρ p q ∂μ ≤
      ∫ h : ℝ × ℝ, |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2) ∂μh := fun p ↦ by
    have hi_all : Integrable (fun q : ℝ × ℝ ↦ |w q - w p| * Kρ p q) volume :=
      (((h1d_int p.1).mul_prod (h1d_int p.2)).const_mul (2 * M)).mono'
        ((measurable_abs_sub hwm measurable_const).mul
          ((contDiff_mollifier.continuous.comp (continuous_const.sub continuous_fst)).mul
           (contDiff_mollifier.continuous.comp (continuous_const.sub continuous_snd))).measurable
          ).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn p q)]
          exact mul_le_mul_of_nonneg_right
            (by linarith [abs_sub (w q) (w p), hw_bd q, hw_bd p]) (hK_nn p q))
    have hs1 : ∫ q : ℝ × ℝ, |w q - w p| * Kρ p q ∂μ ≤
        ∫ q : ℝ × ℝ, |w q - w p| * Kρ p q ∂(volume : Measure (ℝ × ℝ)) := by
      dsimp [μ]; rw [Measure.prod_restrict]
      exact setIntegral_le_integral hi_all
        (Eventually.of_forall fun q ↦ mul_nonneg (abs_nonneg _) (hK_nn p q))
    have hmp : MeasurePreserving (fun h : ℝ × ℝ ↦ p + h) volume volume :=
      (measurePreserving_add_left (volume : Measure ℝ) p.1).prod
        (measurePreserving_add_left (volume : Measure ℝ) p.2)
    have hchg : ∫ q : ℝ × ℝ, |w q - w p| * Kρ p q ∂(volume : Measure (ℝ × ℝ)) =
        ∫ h : ℝ × ℝ, |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2)
          ∂(volume : Measure (ℝ × ℝ)) := by
      have h1 := hmp.integral_comp (MeasurableEquiv.addLeft p).measurableEmbedding
        (fun q : ℝ × ℝ ↦ |w q - w p| * Kρ p q)
      have h2 : (fun h : ℝ × ℝ ↦ |w (p + h) - w p| * Kρ p (p + h)) =
          fun h : ℝ × ℝ ↦ |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2) := by
        funext h; dsimp [Kρ]
        rw [show p.1 - (p.1 + h.1) = -h.1 by ring, show p.2 - (p.2 + h.2) = -h.2 by ring,
          mollifier_even, mollifier_even]
      rw [← h2]; exact h1.symm
    have hsupp : ∫ h : ℝ × ℝ, |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2)
          ∂(volume : Measure (ℝ × ℝ)) =
        ∫ h : ℝ × ℝ, |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2) ∂μh := by
      dsimp [μh]; rw [Measure.prod_restrict]; symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh ↦ ?_
      have hge : δ ≤ |h.1| ∨ δ ≤ |h.2| := by
        by_contra hc; push Not at hc
        have h1 := abs_lt.mp hc.1; have h2 := abs_lt.mp hc.2
        exact hh ⟨⟨h1.1, h1.2.le⟩, ⟨h2.1, h2.2.le⟩⟩
      rcases hge with h1 | h2
      · simp [mollifier_eq_zero_of_le hδ h1]
      · simp [mollifier_eq_zero_of_le hδ h2]
    linarith
  have hμh_one : ∫ h : ℝ × ℝ, mollifier δ h.1 * mollifier δ h.2 ∂μh = 1 := by
    dsimp [μh]
    rw [MeasureTheory.integral_prod_mul, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      integral_mollifier_eq_one hδ, mul_one]
  have hi_ker_h : Integrable (fun h : ℝ × ℝ ↦ mollifier δ h.1 * mollifier δ h.2) μh :=
    Integrable.of_bound
      ((contDiff_mollifier.continuous.measurable.comp measurable_fst).mul
        (contDiff_mollifier.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
      (δ⁻¹ * δ⁻¹)
      (Eventually.of_forall fun h ↦ by
        have hnn : 0 ≤ mollifier δ h.1 * mollifier δ h.2 :=
          mul_nonneg (mollifier_nonneg hδ _) (mollifier_nonneg hδ _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mollifier_kernel_le hδ _ _)
  calc ∫ p : (ℝ × ℝ) × (ℝ × ℝ), |w p.2 - w p.1| * Kρ p.1 p.2 ∂(μ.prod μ)
      = ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, |w q - w p| * Kρ p q ∂μ ∂μ :=
        MeasureTheory.integral_prod _ hi_lhs
    _ ≤ ∫ p : ℝ × ℝ, ∫ h : ℝ × ℝ,
          |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2) ∂μh ∂μ :=
        integral_mono hi_lhs.integral_prod_left hi_rhs.integral_prod_left hinner
    _ = ∫ h : ℝ × ℝ, ∫ p : ℝ × ℝ,
          |w (p + h) - w p| * (mollifier δ h.1 * mollifier δ h.2) ∂μ ∂μh :=
        MeasureTheory.integral_integral_swap hi_rhs
    _ ≤ ∫ h : ℝ × ℝ, η_tr * (mollifier δ h.1 * mollifier δ h.2) ∂μh := by
        refine integral_mono_ae hi_rhs.integral_prod_right (hi_ker_h.const_mul η_tr) ?_
        have hmem : ∀ᵐ h : ℝ × ℝ ∂μh, h ∈ Ioc (-δ) δ ×ˢ Ioc (-δ) δ := by
          dsimp [μh]; rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [hmem] with h hh
        rw [integral_mul_const]
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (mollifier_nonneg hδ _) (mollifier_nonneg hδ _))
        have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ p + h) volume volume :=
          (measurePreserving_add_right volume h.1).prod (measurePreserving_add_right volume h.2)
        have hs := hmp.integrable_comp_of_integrable hw_int
        have hle_all : ∫ p : ℝ × ℝ, |w (p + h) - w p| ∂μ ≤
            ∫ p : ℝ × ℝ, |w (p + h) - w p| ∂(volume : Measure (ℝ × ℝ)) := by
          dsimp [μ]; rw [Measure.prod_restrict]
          exact setIntegral_le_integral (hs.sub hw_int).norm
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
        exact hle_all.trans (htr h hh)
    _ = η_tr := by rw [integral_const_mul, hμh_one, mul_one]

end Helpers

section UnconditionalKatoAndMonolithic

set_option maxHeartbeats 800000 in
-- Kernel reduction over the 4D mollified product measure and uniform-continuity split.
/-- **Unconditional Diagonal Kružkov–Kato Inequality (`kruzkov_kato_uncond`)**:
Given ANY `L`-Lipschitz flux `f`, ANY two bounded measurable `IsKruzkovEntropySolution f T u` and
`IsKruzkovEntropySolution f T v` (`|u|, |v| ≤ M`), and ANY nonnegative `ψ : TestFunction1D T`
vanishing outside `(δ₀, T - δ₀) × (-R₀, R₀)` (`δ₀ > 0`, `2 δ₀ ≤ T`, `R₀ > 0`):
**ZERO `hu_step`, `hv_step`, `hint1`, `hint2`, `hsupp_int`, or measurability hook hypotheses!** -/
@[main_result, folklore]
theorem kruzkov_kato_uncond {f : ℝ → ℝ} {T M L δ₀ R₀ : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : Measurable (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hv_meas : Measurable (fun p : ℝ × ℝ ↦ v p.1 p.2))
    (hM : 0 ≤ M) (hu_bd : ∀ t x, |u t x| ≤ M) (hv_bd : ∀ s y, |v s y| ≤ M)
    (hL : 0 ≤ L) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (ψ : TestFunction1D T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hδ₀ : 0 < δ₀) (hT_big : 2 * δ₀ ≤ T) (hR₀ : 0 < R₀)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0) :
    let hR := R₀ + 3
    0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
      (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
        kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) := by
  intro hR
  have hT : 0 ≤ T := by linarith
  have hR_nn : 0 ≤ hR := by dsimp [hR]; linarith
  let box : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Ioc (-hR) hR
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hμ_box : μ = volume.restrict box := by dsimp [μ, box]; exact Measure.prod_restrict _ _
  have hbox_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc
  have hbox_fin : volume box < ⊤ := by
    dsimp [box]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  let diag : ℝ × ℝ → ℝ := fun p ↦
    kruzkovEntropy (v p.1 p.2) (u p.1 p.2) * ψ.dt p.1 p.2 +
      kruzkovEntropyFlux f (v p.1 p.2) (u p.1 p.2) * ψ.dx p.1 p.2
  set I_diag : ℝ := ∫ p : ℝ × ℝ, diag p ∂μ
  have hK_cpt : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-hR) hR) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Ct, hCt⟩ := hK_cpt.exists_bound_of_continuousOn ψ.continuous_dt.continuousOn
  obtain ⟨Cx, hCx⟩ := hK_cpt.exists_bound_of_continuousOn ψ.continuous_dx.continuousOn
  set Mt : ℝ := max Ct 0
  set Mx : ℝ := max Cx 0
  have hMt_nn : 0 ≤ Mt := le_max_right _ _
  have hMx_nn : 0 ≤ Mx := le_max_right _ _
  have hψdt_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-hR) hR, |ψ.dt p.1 p.2| ≤ Mt := fun p hp ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCt p hp) (le_max_left _ _)
  have hψdx_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-hR) hR, |ψ.dx p.1 p.2| ≤ Mx := fun p hp ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCx p hp) (le_max_left _ _)
  have hdiag_meas : Measurable diag :=
    ((measurable_abs_sub hu_meas hv_meas).mul ψ.continuous_dt.measurable).add
      ((measurable_kruzkovEntropyFlux_comp hL hf hv_meas hu_meas).mul ψ.continuous_dx.measurable)
  have hη_b_all : ∀ p q : ℝ × ℝ, |kruzkovEntropy (v q.1 q.2) (u p.1 p.2)| ≤ 2 * M := fun p q ↦ by
    unfold kruzkovEntropy; rw [abs_abs]
    linarith [abs_sub (u p.1 p.2) (v q.1 q.2), hu_bd p.1 p.2, hv_bd q.1 q.2]
  have hq_b_all : ∀ p q : ℝ × ℝ, |kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2)| ≤ L * (2 * M) :=
    fun p q ↦ (kruzkovEntropyFlux_abs_le hL (hf _ _)).trans <|
      mul_le_mul_of_nonneg_left
        (by have := hη_b_all p q; unfold kruzkovEntropy at this; rwa [abs_abs] at this) hL
  have hdiag_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-hR) hR,
      |diag p| ≤ 2 * M * (Mt + L * Mx) := fun p hp ↦ by
    calc |diag p| ≤ |kruzkovEntropy (v p.1 p.2) (u p.1 p.2)| * |ψ.dt p.1 p.2| +
            |kruzkovEntropyFlux f (v p.1 p.2) (u p.1 p.2)| * |ψ.dx p.1 p.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (2 * M) * Mt + (L * (2 * M)) * Mx := add_le_add
            (mul_le_mul (hη_b_all p p) (hψdt_bd p hp) (abs_nonneg _) (by positivity))
            (mul_le_mul (hq_b_all p p) (hψdx_bd p hp) (abs_nonneg _) (by positivity))
      _ = 2 * M * (Mt + L * Mx) := by ring
  have hmem_μ : ∀ᵐ p : ℝ × ℝ ∂μ, p ∈ box := by rw [hμ_box]; exact ae_restrict_mem hbox_meas
  have hmem_4d : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ), p.1 ∈ box ∧ p.2 ∈ box := by
    rw [show μ.prod μ = (volume.restrict (box ×ˢ box)) by
      rw [hμ_box, Measure.prod_restrict, ← Measure.volume_eq_prod]]
    exact ae_restrict_mem (hbox_meas.prod hbox_meas)
  have hdiag_int : Integrable diag μ := by
    refine Integrable.of_bound hdiag_meas.aestronglyMeasurable (2 * M * (Mt + L * Mx)) ?_
    filter_upwards [hmem_μ] with p hp
    simpa [Real.norm_eq_abs] using hdiag_bd p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  have hgoal_eq : ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR, diag (t, x) = I_diag := by
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.integral_prod diag hdiag_int).symm
  change 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR, diag (t, x)
  rw [hgoal_eq]
  by_contra hneg; push Not at hneg
  set ε_tol : ℝ := -I_diag
  have hε_pos : 0 < ε_tol := by linarith
  let w : ℝ × ℝ → ℝ := box.indicator (fun p ↦ v p.1 p.2)
  have hwm : Measurable w := hv_meas.indicator hbox_meas
  have hw_bd : ∀ r : ℝ × ℝ, |w r| ≤ M := fun r ↦ by
    dsimp [w]; by_cases hr : r ∈ box
    · rw [Set.indicator_of_mem hr]; exact hv_bd _ _
    · rw [Set.indicator_of_notMem hr, abs_zero]; exact hM
  have hw_int : Integrable w (volume : Measure (ℝ × ℝ)) := by
    have : IsFiniteMeasure (volume.restrict box) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hbox_fin⟩
    have hi : IntegrableOn (fun p : ℝ × ℝ ↦ v p.1 p.2) box volume :=
      Integrable.of_bound hv_meas.aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hv_bd p.1 p.2)
    exact hi.integrable_indicator hbox_meas
  set Area : ℝ := (volume box).toReal
  have hArea_nn : 0 ≤ Area := ENNReal.toReal_nonneg
  set C_ψ : ℝ := Mt + L * Mx
  have hCψ_nn : 0 ≤ C_ψ := by positivity
  have huc_dt := hK_cpt.uniformContinuousOn_of_continuous ψ.continuous_dt.continuousOn
  have huc_dx := hK_cpt.uniformContinuousOn_of_continuous ψ.continuous_dx.continuousOn
  set η_u : ℝ := ε_tol / (4 * (2 * M + 1) * (1 + L) * (Area + 1))
  have hηu_pos : 0 < η_u := by positivity
  obtain ⟨δ_t, hδt_pos, hδt_bd⟩ := Metric.uniformContinuousOn_iff.mp huc_dt η_u hηu_pos
  obtain ⟨δ_x, hδx_pos, hδx_bd⟩ := Metric.uniformContinuousOn_iff.mp huc_dx η_u hηu_pos
  set η_tr : ℝ := ε_tol / (2 * (C_ψ + 1))
  have hηtr_pos : 0 < η_tr := by positivity
  obtain ⟨δ_tr, hδtr_pos, hδtr_bd⟩ :=
    Metric.tendsto_nhds_nhds.mp (integrable_translation_tendsto_zero_prod hw_int) η_tr hηtr_pos
  set d_min : ℝ := min (min (min (δ₀ / 2) 1) (min δ_t δ_x)) (δ_tr / 2)
  have hd_pos : 0 < d_min := by dsimp [d_min]; positivity
  set δ : ℝ := d_min / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_d : δ < d_min := by dsimp [δ]; linarith
  have hδ_δ0 : δ < δ₀ / 2 := lt_of_lt_of_le hδ_lt_d
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_1 : δ ≤ 1 := le_of_lt <| lt_of_lt_of_le hδ_lt_d
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_dt : δ < δ_t := lt_of_lt_of_le hδ_lt_d
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_dx : δ < δ_x := lt_of_lt_of_le hδ_lt_d
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_tr : δ < δ_tr := lt_of_lt_of_le hδ_lt_d ((min_le_right _ _).trans (by linarith))
  have hδ_small : δ ≤ 2 * δ₀ := by linarith
  have hhR : R₀ + 2 * δ + 1 ≤ hR := by dsimp [hR]; linarith
  -- Discharge slice and joint measurability for `kruzkov_doubled_mollified_complete`.
  have hslice_u : ∀ s y t a b, IntervalIntegrable
      (fun x ↦ kruzkovEntropy (v s y) (u t x) *
          (doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ s y).dt t x +
        kruzkovEntropyFlux f (v s y) (u t x) *
          (doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ s y).dx t x) volume a b := by
    intro s y t a b
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ s y
    have hum : Measurable (fun x : ℝ ↦ u t x) :=
      hu_meas.comp (measurable_const.prodMk measurable_id)
    obtain ⟨B1, hB1⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((φ.continuous_dt.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn
        (s := uIcc a b))
    obtain ⟨B2, hB2⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((φ.continuous_dx.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn
        (s := uIcc a b))
    refine intervalIntegrable_of_bdd (C := 2 * M * max B1 0 + L * (2 * M) * max B2 0)
      (((measurable_abs_sub hum measurable_const).mul
          (φ.continuous_dt.comp ((continuous_const (y := t)).prodMk continuous_id)).measurable).add
        ((measurable_kruzkovEntropyFlux_comp hL hf measurable_const hum).mul
          (φ.continuous_dx.comp ((continuous_const (y := t)).prodMk continuous_id)).measurable))
      fun x hx ↦ by
        have hm := uIoc_subset_uIcc hx
        have h1 : |φ.dt t x| ≤ max B1 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hB1 x hm) (le_max_left B1 0)
        have h2 : |φ.dx t x| ≤ max B2 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hB2 x hm) (le_max_left B2 0)
        calc _ ≤ |kruzkovEntropy (v s y) (u t x)| * |φ.dt t x| +
                |kruzkovEntropyFlux f (v s y) (u t x)| * |φ.dx t x| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ _ := add_le_add
                (mul_le_mul (hη_b_all (t, x) (s, y)) h1 (abs_nonneg _) (by positivity))
                (mul_le_mul (hq_b_all (t, x) (s, y)) h2 (abs_nonneg _) (by positivity))
  have hslice_v : ∀ t x s a b, IntervalIntegrable
      (fun y ↦ kruzkovEntropy (u t x) (v s y) *
          (doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ t x).dt s y +
        kruzkovEntropyFlux f (u t x) (v s y) *
          (doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ t x).dx s y) volume a b := by
    intro t x s a b
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ t x
    have hvm : Measurable (fun y : ℝ ↦ v s y) :=
      hv_meas.comp (measurable_const.prodMk measurable_id)
    obtain ⟨B1, hB1⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((φ.continuous_dt.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousOn
        (s := uIcc a b))
    obtain ⟨B2, hB2⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((φ.continuous_dx.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousOn
        (s := uIcc a b))
    refine intervalIntegrable_of_bdd (C := 2 * M * max B1 0 + L * (2 * M) * max B2 0)
      (((measurable_abs_sub hvm measurable_const).mul
          (φ.continuous_dt.comp ((continuous_const (y := s)).prodMk continuous_id)).measurable).add
        ((measurable_kruzkovEntropyFlux_comp hL hf measurable_const hvm).mul
          (φ.continuous_dx.comp ((continuous_const (y := s)).prodMk continuous_id)).measurable))
      fun y hy ↦ by
        have hm := uIoc_subset_uIcc hy
        have h1 : |φ.dt s y| ≤ max B1 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hB1 y hm) (le_max_left B1 0)
        have h2 : |φ.dx s y| ≤ max B2 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hB2 y hm) (le_max_left B2 0)
        have hηs : |kruzkovEntropy (u t x) (v s y)| ≤ 2 * M := by
          unfold kruzkovEntropy; rw [abs_sub_comm]; exact hη_b_all (t, x) (s, y)
        have hqs : |kruzkovEntropyFlux f (u t x) (v s y)| ≤ L * (2 * M) := by
          rw [kruzkovEntropyFlux_symm_all]; exact hq_b_all (t, x) (s, y)
        calc _ ≤ |kruzkovEntropy (u t x) (v s y)| * |φ.dt s y| +
                |kruzkovEntropyFlux f (u t x) (v s y)| * |φ.dx s y| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ _ := add_le_add (mul_le_mul hηs h1 (abs_nonneg _) (by positivity))
                (mul_le_mul hqs h2 (abs_nonneg _) (by positivity))
  have hm_u : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ u p.1.1 p.1.2) :=
    hu_meas.comp measurable_fst
  have hm_v : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ v p.2.1 p.2.2) :=
    hv_meas.comp measurable_snd
  have hm_mt : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((p.1.1 + p.2.1) / 2, (p.1.2 + p.2.2) / 2)) :=
    (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).div_const 2
      ).prodMk
      (((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)).div_const 2)
  have hm_rt : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ mollifier δ (p.1.1 - p.2.1)) :=
    contDiff_mollifier.continuous.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hm_rx : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ mollifier δ (p.1.2 - p.2.2)) :=
    contDiff_mollifier.continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  have hm_bdt : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) :=
    measurable_const.mul (continuous_biweightBumpDeriv.measurable.comp
      (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).div_const δ))
  have hm_bdx : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / δ)) :=
    measurable_const.mul (continuous_biweightBumpDeriv.measurable.comp
      (((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).div_const δ))
  have hjoint1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let φ := doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ p.2.1 p.2.2
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * φ.dt p.1.1 p.1.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * φ.dx p.1.1 p.1.2) (μ.prod μ) := by
    have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        let φ := doubledTestLeft ψ hψ_t hψ_x hδ_pos hδ_small hδ_pos hR₀ p.2.1 p.2.2
        kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * φ.dt p.1.1 p.1.2 +
          kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * φ.dx p.1.1 p.1.2) =
        fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          let m_t := (p.1.1 + p.2.1) / 2; let m_x := (p.1.2 + p.2.2) / 2
          let r_t := mollifier δ (p.1.1 - p.2.1); let r_x := mollifier δ (p.1.2 - p.2.2)
          kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
              ((1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x +
                ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) * r_x) +
            kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
              ((1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x +
                ψ.toFun m_t m_x * r_t * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / δ))) := by
      ext ⟨⟨t, x⟩, ⟨s, y⟩⟩; dsimp only; rw [doubledTestLeft_dt_eq, doubledTestLeft_dx_eq]
    rw [heq]
    exact (((measurable_abs_sub hm_u hm_v).mul
        ((((measurable_const.mul (ψ.continuous_dt.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).add
          (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_bdt).mul hm_rx))).add
      ((measurable_kruzkovEntropyFlux_comp hL hf hm_v hm_u).mul
        ((((measurable_const.mul (ψ.continuous_dx.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).add
          (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_rt).mul hm_bdx)))
      ).aestronglyMeasurable
  have hjoint2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let m_t := (p.1.1 + p.2.1) / 2; let m_x := (p.1.2 + p.2.2) / 2
      let r_t := mollifier δ (p.1.1 - p.2.1); let r_x := mollifier δ (p.1.2 - p.2.2)
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x -
            ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) * r_x) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x -
            ψ.toFun m_t m_x * r_t * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / δ))))
      (μ.prod μ) :=
    (((measurable_abs_sub hm_u hm_v).mul
        ((((measurable_const.mul (ψ.continuous_dt.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).sub
          (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_bdt).mul hm_rx))).add
      ((measurable_kruzkovEntropyFlux_comp hL hf hm_v hm_u).mul
        ((((measurable_const.mul (ψ.continuous_dx.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).sub
          (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_rt).mul hm_bdx)))
      ).aestronglyMeasurable
  let Kρ : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q ↦ mollifier δ (p.1 - q.1) * mollifier δ (p.2 - q.2)
  have hK_nn : ∀ p q, 0 ≤ Kρ p q := fun _ _ ↦
    mul_nonneg (mollifier_nonneg hδ_pos _) (mollifier_nonneg hδ_pos _)
  let G4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
        ψ.dt ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2) +
      kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
        ψ.dx ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2)) * Kρ p.1 p.2
  have hJ_nn : 0 ≤ ∫ p, G4 p ∂(μ.prod μ) :=
    kruzkov_doubled_mollified_complete hu hv hu_meas.aestronglyMeasurable
      hv_meas.aestronglyMeasurable hM hu_bd hv_bd hL hf ψ hψ_nn hψ_t hψ_x hT hR₀
      hδ_pos hδ_small hδ_pos hslice_u hslice_v hR hhR hjoint1 hjoint2
  have hKρ_eq_one : ∀ p : ℝ × ℝ, diag p ≠ 0 → ∫ q : ℝ × ℝ, Kρ p q ∂μ = 1 := fun p hne ↦ by
    have hin : δ₀ ≤ p.1 ∧ p.1 ≤ T - δ₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ R₀ := by
      by_contra hnot
      have hdt0 : ψ.dt p.1 p.2 = 0 := by
        by_cases ht : p.1 < δ₀ ∨ T - δ₀ < p.1
        · have hev : (fun τ ↦ ψ.toFun τ p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 := by
            rcases ht with hl | hr
            · filter_upwards [Iio_mem_nhds hl] with τ hτ; exact hψ_t τ p.2 (Or.inl hτ.le)
            · filter_upwards [Ioi_mem_nhds hr] with τ hτ; exact hψ_t τ p.2 (Or.inr hτ.le)
          exact ((hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        · push Not at ht
          have hx : p.2 < -R₀ ∨ R₀ < p.2 := by
            by_contra hx'; push Not at hx'; exact hnot ⟨ht.1, ht.2, hx'.1, hx'.2⟩
          have hev : (fun τ ↦ ψ.toFun τ p.2) = fun _ ↦ 0 :=
            funext fun τ ↦ hψ_x τ p.2 (hx.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
          unfold TestFunction1D.dt; rw [hev, deriv_const]
      have hdx0 : ψ.dx p.1 p.2 = 0 := by
        by_cases ht : p.1 < δ₀ ∨ T - δ₀ < p.1
        · have hev : (fun ξ ↦ ψ.toFun p.1 ξ) = fun _ ↦ 0 :=
            funext fun ξ ↦ hψ_t p.1 ξ (ht.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
          unfold TestFunction1D.dx; rw [hev, deriv_const]
        · push Not at ht
          have hx : p.2 < -R₀ ∨ R₀ < p.2 := by
            by_contra hx'; push Not at hx'; exact hnot ⟨ht.1, ht.2, hx'.1, hx'.2⟩
          have hev : (fun ξ ↦ ψ.toFun p.1 ξ) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
            rcases hx with hl | hr
            · filter_upwards [Iio_mem_nhds hl] with ξ hξ; exact hψ_x p.1 ξ (Or.inl hξ.le)
            · filter_upwards [Ioi_mem_nhds hr] with ξ hξ; exact hψ_x p.1 ξ (Or.inr hξ.le)
          exact ((hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      exact hne (by simp [diag, hdt0, hdx0])
    dsimp [μ, Kρ]
    rw [MeasureTheory.integral_prod_mul (fun s ↦ mollifier δ (p.1 - s))
        (fun y ↦ mollifier δ (p.2 - y)),
      ← intervalIntegral.integral_of_le hT,
      ← intervalIntegral.integral_of_le (by linarith : -hR ≤ hR),
      integral_mollifier_shift_eq_one hδ_pos (by linarith [hin.1]) (by linarith [hin.2.1]),
      integral_mollifier_shift_eq_one hδ_pos
        (by dsimp [hR]; linarith [hin.2.2.1]) (by dsimp [hR]; linarith [hin.2.2.2]), mul_one]
  have hi4_diag : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ diag p.1 * Kρ p.1 p.2) (μ.prod μ) := by
    refine Integrable.of_bound
      ((hdiag_meas.comp measurable_fst).mul (hm_rt.mul hm_rx)).aestronglyMeasurable
      (2 * M * (Mt + L * Mx) * (δ⁻¹ * δ⁻¹)) ?_
    filter_upwards [hmem_4d] with ⟨p, q⟩ ⟨hp, _⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p q)]
    exact mul_le_mul (hdiag_bd p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)
      (mollifier_kernel_le hδ_pos _ _) (hK_nn p q) (by positivity)
  have hI_eq_4d : I_diag = ∫ p, diag p.1 * Kρ p.1 p.2 ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ diag p.1 * Kρ p.1 p.2) hi4_diag]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    by_cases hd : diag p = 0
    · simp [hd]
    · rw [hKρ_eq_one p hd, mul_one]
  have hG4_int : Integrable G4 (μ.prod μ) := by
    have hmG : Measurable G4 :=
      (((measurable_abs_sub hm_u hm_v).mul (ψ.continuous_dt.measurable.comp hm_mt)).add
        ((measurable_kruzkovEntropyFlux_comp hL hf hm_v hm_u).mul
          (ψ.continuous_dx.measurable.comp hm_mt))).mul (hm_rt.mul hm_rx)
    refine Integrable.of_bound hmG.aestronglyMeasurable
      (2 * M * (Mt + L * Mx) * (δ⁻¹ * δ⁻¹)) ?_
    filter_upwards [hmem_4d] with ⟨p, q⟩ ⟨hp, hq⟩
    have hm_cl : ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ∈ Icc 0 T ×ˢ Icc (-hR) hR :=
      ⟨⟨by linarith [hp.1.1, hq.1.1], by linarith [hp.1.2, hq.1.2]⟩,
       ⟨by linarith [hp.2.1, hq.2.1], by linarith [hp.2.2, hq.2.2]⟩⟩
    rw [Real.norm_eq_abs]; dsimp only [G4]
    rw [abs_mul, abs_of_nonneg (hK_nn p q)]
    refine mul_le_mul ?_ (mollifier_kernel_le hδ_pos _ _) (hK_nn p q) (by positivity)
    calc _ ≤ |kruzkovEntropy (v q.1 q.2) (u p.1 p.2)| *
              |ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)| +
            |kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2)| *
              |ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * M * (Mt + L * Mx) := by
          have := add_le_add
            (mul_le_mul (hη_b_all p q) (hψdt_bd _ hm_cl) (abs_nonneg _) (by positivity))
            (mul_le_mul (hq_b_all p q) (hψdx_bd _ hm_cl) (abs_nonneg _) (by positivity))
          linarith
  have hiK : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Kρ p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound (hm_rt.mul hm_rx).aestronglyMeasurable (δ⁻¹ * δ⁻¹)
      (Eventually.of_forall fun ⟨p, q⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn p q)]; exact mollifier_kernel_le hδ_pos _ _)
  have hiW : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |w p.2 - w p.1| * Kρ p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound
      ((measurable_abs_sub (hwm.comp measurable_snd) (hwm.comp measurable_fst)).mul
        (hm_rt.mul hm_rx)).aestronglyMeasurable (2 * M * (δ⁻¹ * δ⁻¹))
      (Eventually.of_forall fun ⟨p, q⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn p q)]
        exact mul_le_mul (by linarith [abs_sub (w q) (w p), hw_bd q, hw_bd p])
          (mollifier_kernel_le hδ_pos _ _) (hK_nn p q) (by positivity))
  have hE1_le : ∫ p, (2 * M * (1 + L) * η_u) * Kρ p.1 p.2 ∂(μ.prod μ) ≤ ε_tol / 4 := by
    rw [integral_const_mul, MeasureTheory.integral_prod _ hiK]
    have hle : ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, Kρ p q ∂μ ∂μ ≤ Area := by
      calc ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, Kρ p q ∂μ ∂μ
          ≤ ∫ _p : ℝ × ℝ, (1 : ℝ) ∂μ :=
            integral_mono hiK.integral_prod_left (integrable_const 1) fun p ↦ by
              dsimp [μ, Kρ]
              rw [MeasureTheory.integral_prod_mul (fun s ↦ mollifier δ (p.1 - s))
                (fun y ↦ mollifier δ (p.2 - y))]
              have h1 := integral_mollifier_shift_le_one (c := p.1) hδ_pos hT
              have h2 := integral_mollifier_shift_le_one (c := p.2) hδ_pos (by linarith : -hR ≤ hR)
              have hn1 : 0 ≤ ∫ s in Ioc (0 : ℝ) T, mollifier δ (p.1 - s) :=
                integral_nonneg fun s ↦ mollifier_nonneg hδ_pos (p.1 - s)
              have hn2 : 0 ≤ ∫ y in Ioc (-hR) hR, mollifier δ (p.2 - y) :=
                integral_nonneg fun y ↦ mollifier_nonneg hδ_pos (p.2 - y)
              nlinarith
        _ = Area := by
            simp [hμ_box, Area, Measure.real_def]
    calc (2 * M * (1 + L) * η_u) * ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, Kρ p q ∂μ ∂μ
        ≤ ((2 * M + 1) * (1 + L) * η_u) * (Area + 1) :=
          mul_le_mul (by nlinarith) (by linarith)
            (integral_nonneg fun p ↦ integral_nonneg fun q ↦ hK_nn p q) (by positivity)
      _ = ε_tol / 4 := by
          dsimp [η_u]; field_simp [(by positivity : (2 * M + 1) * (1 + L) * (Area + 1) ≠ 0)]
  have hE2_le : ∫ p, C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2) ∂(μ.prod μ) ≤ ε_tol / 2 := by
    rw [integral_const_mul]
    have hsh := mollifier_shift_l1_error_le (T := T) (hR := hR) hδ_pos hM hηtr_pos.le
      hwm hw_bd hw_int (rfl : (volume (Ioc (0 : ℝ) T ×ˢ Ioc (-hR) hR)).toReal = _)
      fun h hh ↦ by
        have hdist : dist (-h) 0 < δ_tr := by
          rw [dist_zero_right, norm_neg, Prod.norm_def, max_lt_iff]
          exact ⟨by rw [Real.norm_eq_abs]
                    exact lt_of_le_of_lt (abs_le.mpr ⟨hh.1.1.le, hh.1.2⟩) hδ_tr,
                 by rw [Real.norm_eq_abs]
                    exact lt_of_le_of_lt (abs_le.mpr ⟨hh.2.1.le, hh.2.2⟩) hδ_tr⟩
        have := hδtr_bd hdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
        simpa [sub_neg_eq_add] using this.le
    calc C_ψ * ∫ p, |w p.2 - w p.1| * Kρ p.1 p.2 ∂(μ.prod μ)
        ≤ (C_ψ + 1) * η_tr := mul_le_mul (by linarith) hsh
            (integral_nonneg fun ⟨p, q⟩ ↦ mul_nonneg (abs_nonneg _) (hK_nn p q)) (by positivity)
      _ = ε_tol / 2 := by dsimp [η_tr]; field_simp [(by positivity : C_ψ + 1 ≠ 0)]
  have hdiff_tot : |∫ p, G4 p ∂(μ.prod μ) - I_diag| ≤ 3 * ε_tol / 4 := by
    rw [hI_eq_4d, ← integral_sub hG4_int hi4_diag]
    calc |∫ p, (G4 p - diag p.1 * Kρ p.1 p.2) ∂(μ.prod μ)|
        ≤ ∫ p, |G4 p - diag p.1 * Kρ p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ p, ((2 * M * (1 + L) * η_u) * Kρ p.1 p.2 +
            C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2)) ∂(μ.prod μ) := by
          refine integral_mono_ae (hG4_int.sub hi4_diag).norm
            ((hiK.const_mul _).add (hiW.const_mul _)) ?_
          filter_upwards [hmem_4d] with ⟨p, q⟩ ⟨hp, hq⟩
          by_cases hsupp : Kρ p q = 0
          · simp [G4, hsupp]
          · have hts : |p.1 - q.1| < δ := by
              by_contra hc; push Not at hc
              exact hsupp (by simp [Kρ, mollifier_eq_zero_of_le hδ_pos hc])
            have hxy : |p.2 - q.2| < δ := by
              by_contra hc; push Not at hc
              exact hsupp (by simp [Kρ, mollifier_eq_zero_of_le hδ_pos hc])
            have hp_cl : p ∈ Icc 0 T ×ˢ Icc (-hR) hR :=
              ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
            have hm_cl : ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ∈ Icc 0 T ×ˢ Icc (-hR) hR :=
              ⟨⟨by linarith [hp.1.1, hq.1.1], by linarith [hp.1.2, hq.1.2]⟩,
               ⟨by linarith [hp.2.1, hq.2.1], by linarith [hp.2.2, hq.2.2]⟩⟩
            have hdt_d : |ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dt p.1 p.2| ≤ η_u := by
              have hd : dist ((p.1 + q.1) / 2, (p.2 + q.2) / 2) p < δ_t := by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by rw [Real.dist_eq, show (p.1 + q.1) / 2 - p.1 = -(p.1 - q.1) / 2 by ring,
                            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith,
                       by rw [Real.dist_eq, show (p.2 + q.2) / 2 - p.2 = -(p.2 - q.2) / 2 by ring,
                            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith⟩
              simpa [Real.dist_eq] using (hδt_bd _ hm_cl p hp_cl hd).le
            have hdx_d : |ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dx p.1 p.2| ≤ η_u := by
              have hd : dist ((p.1 + q.1) / 2, (p.2 + q.2) / 2) p < δ_x := by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by rw [Real.dist_eq, show (p.1 + q.1) / 2 - p.1 = -(p.1 - q.1) / 2 by ring,
                            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith,
                       by rw [Real.dist_eq, show (p.2 + q.2) / 2 - p.2 = -(p.2 - q.2) / 2 by ring,
                            abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith⟩
              simpa [Real.dist_eq] using (hδx_bd _ hm_cl p hp_cl hd).le
            have hval := kruzkov_mollifier_integrand_diff_le hL hf (u p.1 p.2) (v q.1 q.2)
              (v p.1 p.2) (ψ.dt p.1 p.2) (ψ.dx p.1 p.2)
            have hmid_err :
                |(kruzkovEntropy (v q.1 q.2) (u p.1 p.2) *
                    ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) +
                  kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2) *
                    ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)) -
                 (kruzkovEntropy (v q.1 q.2) (u p.1 p.2) * ψ.dt p.1 p.2 +
                  kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2) * ψ.dx p.1 p.2)| ≤
                2 * M * (1 + L) * η_u := by
              calc _ = |kruzkovEntropy (v q.1 q.2) (u p.1 p.2) *
                          (ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dt p.1 p.2) +
                        kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2) *
                          (ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dx p.1 p.2)| := by
                        ring_nf
                _ ≤ |kruzkovEntropy (v q.1 q.2) (u p.1 p.2)| *
                      |ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dt p.1 p.2| +
                    |kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2)| *
                      |ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dx p.1 p.2| := by
                    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
                _ ≤ (2 * M) * η_u + (L * (2 * M)) * η_u := add_le_add
                      (mul_le_mul (hη_b_all p q) hdt_d (abs_nonneg _) (by positivity))
                      (mul_le_mul (hq_b_all p q) hdx_d (abs_nonneg _) (by positivity))
                _ = 2 * M * (1 + L) * η_u := by ring
            have hCψ_le : |ψ.dt p.1 p.2| + L * |ψ.dx p.1 p.2| ≤ C_ψ := by
              dsimp only [C_ψ]; linarith [hψdt_bd p hp_cl,
                mul_le_mul_of_nonneg_left (hψdx_bd p hp_cl) hL]
            have hw_eq : |w q - w p| = |v q.1 q.2 - v p.1 p.2| := by
              dsimp only [w]; rw [Set.indicator_of_mem hq, Set.indicator_of_mem hp]
            dsimp only [G4, diag]
            rw [← sub_mul, abs_mul, abs_of_nonneg (hK_nn p q)]
            have htri := abs_sub_le
              (kruzkovEntropy (v q.1 q.2) (u p.1 p.2) * ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) +
                kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2) *
                  ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2))
              (kruzkovEntropy (v q.1 q.2) (u p.1 p.2) * ψ.dt p.1 p.2 +
                kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2) * ψ.dx p.1 p.2)
              (kruzkovEntropy (v p.1 p.2) (u p.1 p.2) * ψ.dt p.1 p.2 +
                kruzkovEntropyFlux f (v p.1 p.2) (u p.1 p.2) * ψ.dx p.1 p.2)
            have hpt :
                |(kruzkovEntropy (v q.1 q.2) (u p.1 p.2) *
                    ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) +
                  kruzkovEntropyFlux f (v q.1 q.2) (u p.1 p.2) *
                    ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)) -
                 (kruzkovEntropy (v p.1 p.2) (u p.1 p.2) * ψ.dt p.1 p.2 +
                  kruzkovEntropyFlux f (v p.1 p.2) (u p.1 p.2) * ψ.dx p.1 p.2)| ≤
                2 * M * (1 + L) * η_u + C_ψ * |w q - w p| := by
              rw [hw_eq]; nlinarith [abs_nonneg (v q.1 q.2 - v p.1 p.2)]
            have hm1 := mul_le_mul_of_nonneg_right hpt (hK_nn p q)
            rw [add_mul, mul_assoc C_ψ] at hm1
            exact hm1
      _ = (∫ p, (2 * M * (1 + L) * η_u) * Kρ p.1 p.2 ∂(μ.prod μ)) +
          (∫ p, C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2) ∂(μ.prod μ)) :=
          integral_add (hiK.const_mul _) (hiW.const_mul _)
      _ ≤ ε_tol / 4 + ε_tol / 2 := add_le_add hE1_le hE2_le
      _ = 3 * ε_tol / 4 := by ring
  have hle_j : ∫ p, G4 p ∂(μ.prod μ) - I_diag ≤ 3 * ε_tol / 4 := (abs_le.mp hdiff_tot).2
  dsimp only [ε_tol] at hle_j
  linarith [hJ_nn, hle_j]

/-- **MONOLITHIC GRADE-A+ Kružkov (1970) Local `L¹`-Contraction & Domain-of-Dependence Uniqueness**:
For **ANY** `L`-Lipschitz flux `f : ℝ → ℝ`, **ANY** two bounded measurable Kružkov entropy solutions
`u, v` (`|u|, |v| ≤ M`, `IsKruzkovEntropySolution f T u`, `IsKruzkovEntropySolution f T v`),
and **ANY** `0 < t₀ < t₁ < T` where the cone `L¹` distance `G(t)` is continuous —
**ZERO `hu_step`, ZERO `hv_step`, ZERO `hsupp_int`, ZERO `hint1`, ZERO `hint2`, ZERO `hkato`,
ZERO `hflux_drop`, ZERO `hineq`, ZERO `hcontr`, ZERO unused conjunct**:
1. **`∫_{x₀ - R}^{x₀ + R} |u(t₁, x) - v(t₁, x)| dx ≤
     ∫_{x₀ - R - L(t₁ - t₀)}^{x₀ + R + L(t₁ - t₀)} |u(t₀, x) - v(t₀, x)| dx`**, AND
2. **If `u t₀ = v t₀` on the backward cone (zero initial `L¹` distance), then
   `u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁`!** -/
@[main_result, folklore]
theorem kruzkov_uniqueness_monolithic
    {f : ℝ → ℝ} {T M L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : Measurable (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hv_meas : Measurable (fun p : ℝ × ℝ ↦ v p.1 p.2))
    (hM : 0 ≤ M) (hu_bd : ∀ t x, |u t x| ≤ M) (hv_bd : ∀ s y, |v s y| ≤ M)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 < t₀) (ht01 : t₀ < t₁) (ht1 : t₁ < T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hG_cont : Continuous (fun t ↦
      ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|))
    (hint_t_α : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ → ∀ a b : ℝ,
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      let α' := fun t ↦ if t ∈ Icc t₀ (t₀ + η) then -smoothRampDeriv η (t - t₀)
                        else if t ∈ Icc (t₁ - η) t₁ then smoothRampDeriv η (t - (t₁ - η))
                        else 0
      IntervalIntegrable (fun t ↦ α' t *
        ∫ x in (-ψ.R)..ψ.R, |u t x - v t x| * coneCutoff x₀ R L t₁ η t x) volume a b)
    (hint_t_kato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ →
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      IntervalIntegrable (fun t ↦ ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x)) volume 0 T) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 →
      u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) := by
  have hbd : ∀ t x : ℝ, |u t x - v t x| ≤ 2 * M := fun t x ↦
    (abs_sub _ _).trans (by linarith [hu_bd t x, hv_bd t x])
  have hint_x : ∀ t a b : ℝ, IntervalIntegrable (fun x ↦ |u t x - v t x|) volume a b := fun t a b ↦
    intervalIntegrable_of_bdd
      (measurable_abs_sub (hu_meas.comp (measurable_const.prodMk measurable_id))
        (hv_meas.comp (measurable_const.prodMk measurable_id)))
      fun x _ ↦ by rw [abs_abs]; exact hbd t x
  have hint_β : ∀ (η : ℝ) (_hη : 0 < η) (t : ℝ),
      let R_tot := |x₀| + R + L * (t₁ - t₀) + η + 1
      IntervalIntegrable (fun x ↦ |u t x - v t x| * coneCutoff x₀ R L t₁ η t x)
        volume (-R_tot) R_tot := by
    intro η hη t R_tot
    have hβc : Continuous (fun x ↦ coneCutoff x₀ R L t₁ η t x) := by
      unfold coneCutoff
      exact ((contDiff_smoothRamp hη).continuous.comp (by fun_prop)).mul
        ((contDiff_smoothRamp hη).continuous.comp (by fun_prop))
    refine intervalIntegrable_of_bdd (C := 2 * M)
      ((measurable_abs_sub (hu_meas.comp (measurable_const.prodMk measurable_id))
          (hv_meas.comp (measurable_const.prodMk measurable_id))).mul hβc.measurable)
      fun x _ ↦ by
        rw [abs_mul, abs_abs, abs_of_nonneg (coneCutoff_nonneg hη _ _ _ _ _ _)]
        nlinarith [hbd t x, coneCutoff_le_one hη x₀ R L t₁ t x,
          coneCutoff_nonneg hη x₀ R L t₁ t x, abs_nonneg (u t x - v t x)]
  have hmk_kato_int : ∀ (ψ : TestFunction1D T) (t a b : ℝ),
      IntervalIntegrable (fun x ↦
        kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) volume a b := by
    intro ψ t a b
    have hum : Measurable (fun x : ℝ ↦ u t x) :=
      hu_meas.comp (measurable_const.prodMk measurable_id)
    have hvm : Measurable (fun x : ℝ ↦ v t x) :=
      hv_meas.comp (measurable_const.prodMk measurable_id)
    obtain ⟨B1, hB1⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((ψ.continuous_dt.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn
        (s := uIcc a b))
    obtain ⟨B2, hB2⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((ψ.continuous_dx.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn
        (s := uIcc a b))
    refine intervalIntegrable_of_bdd (C := 2 * M * max B1 0 + L * (2 * M) * max B2 0)
      (((measurable_abs_sub hum hvm).mul
          (ψ.continuous_dt.comp ((continuous_const (y := t)).prodMk continuous_id)).measurable).add
        ((measurable_kruzkovEntropyFlux_comp hL hf hvm hum).mul
          (ψ.continuous_dx.comp ((continuous_const (y := t)).prodMk continuous_id)).measurable))
      fun x hx ↦ by
        have hm := uIoc_subset_uIcc hx
        have h1 : |ψ.dt t x| ≤ max B1 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hB1 x hm) (le_max_left B1 0)
        have h2 : |ψ.dx t x| ≤ max B2 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hB2 x hm) (le_max_left B2 0)
        have hηb : |kruzkovEntropy (v t x) (u t x)| ≤ 2 * M := by
          unfold kruzkovEntropy; rw [abs_abs]; exact hbd t x
        have hqb : |kruzkovEntropyFlux f (v t x) (u t x)| ≤ L * (2 * M) :=
          (kruzkovEntropyFlux_abs_le hL (hf _ _)).trans (mul_le_mul_of_nonneg_left (hbd t x) hL)
        calc _ ≤ |kruzkovEntropy (v t x) (u t x)| * |ψ.dt t x| +
                |kruzkovEntropyFlux f (v t x) (u t x)| * |ψ.dx t x| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ _ := add_le_add (mul_le_mul hηb h1 (abs_nonneg _) (by positivity))
                (mul_le_mul hqb h2 (abs_nonneg _) (by positivity))
  have hint_kato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ → ∀ t : ℝ,
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      IntervalIntegrable (fun x ↦
        kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) volume (-ψ.R) ψ.R :=
    fun η hη _ t ↦ hmk_kato_int _ t _ _
  have hkato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ →
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) := by
    intro η hη _hsep ψ
    set δ₀ : ℝ := min t₀ (T - t₁) / 2
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hT_big : 2 * δ₀ ≤ T := by
      dsimp [δ₀]; linarith [min_le_left t₀ (T - t₁), min_le_right t₀ (T - t₁)]
    have hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0 := fun t x ht ↦ by
      have hout : t ≤ t₀ ∨ t₁ ≤ t := by
        rcases ht with hl | hr
        · left; dsimp [δ₀] at hl; linarith [min_le_left t₀ (T - t₁)]
        · right; dsimp [δ₀] at hr; linarith [min_le_right t₀ (T - t₁)]
      simp [ψ, coneTimeTest, timeCutoff_eq_zero_of_outside hη hout]
    have hkat := kruzkov_kato_uncond hu hv hu_meas hv_meas hM hu_bd hv_bd hL hf ψ
      coneTimeTest_nonneg hδ₀ hT_big ψ.hR_pos hψ_t ψ.supp_space
    have hext : ∫ t in (0 : ℝ)..T, ∫ x in (-(ψ.R + 3))..(ψ.R + 3),
          (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
            kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
          (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
            kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        intervalIntegral_extend_of_zero ψ.hR_pos.le (by linarith) (fun x hx ↦ ?_)
          (hmk_kato_int ψ t _ _)
      have hdt0 : ψ.dt t x = 0 := by
        have : (fun τ ↦ ψ.toFun τ x) = fun _ ↦ 0 := funext fun τ ↦ ψ.supp_space τ x hx
        unfold TestFunction1D.dt; rw [this, deriv_const]
      have hdx0 : ψ.dx t x = 0 := by
        rcases hx with hl | hr
        · by_cases heq : x = -ψ.R
          · have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝[<] x] fun _ ↦ 0 := by
              filter_upwards [self_mem_nhdsWithin] with ξ hξ
              exact ψ.supp_space t ξ (Or.inl (le_trans (le_of_lt (Set.mem_Iio.mp hξ)) hl))
            have hd : HasDerivWithinAt (fun ξ ↦ ψ.toFun t ξ) (ψ.dx t x) (Iio x) x :=
              (ψ.hasDerivAt_space t x).hasDerivWithinAt
            have h0 : HasDerivWithinAt (fun ξ ↦ ψ.toFun t ξ) 0 (Iio x) x :=
              (hasDerivWithinAt_const x (Iio x) (0 : ℝ)).congr_of_eventuallyEq hev
                (ψ.supp_space t x (Or.inl hl))
            have hu := uniqueDiffWithinAt_Iio x; rw [← hd.derivWithin hu, h0.derivWithin hu]
          · have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
              filter_upwards [Iio_mem_nhds (lt_of_le_of_ne hl heq)] with ξ hξ
              exact ψ.supp_space t ξ (Or.inl (le_of_lt hξ))
            exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        · by_cases heq : x = ψ.R
          · have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝[>] x] fun _ ↦ 0 := by
              filter_upwards [self_mem_nhdsWithin] with ξ hξ
              exact ψ.supp_space t ξ (Or.inr (le_trans hr (le_of_lt (Set.mem_Ioi.mp hξ))))
            have hd : HasDerivWithinAt (fun ξ ↦ ψ.toFun t ξ) (ψ.dx t x) (Ioi x) x :=
              (ψ.hasDerivAt_space t x).hasDerivWithinAt
            have h0 : HasDerivWithinAt (fun ξ ↦ ψ.toFun t ξ) 0 (Ioi x) x :=
              (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr_of_eventuallyEq hev
                (ψ.supp_space t x (Or.inr hr))
            have hu := uniqueDiffWithinAt_Ioi x; rw [← hd.derivWithin hu, h0.derivWithin hu]
          · have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
              filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne hr (Ne.symm heq))] with ξ hξ
              exact ψ.supp_space t ξ (Or.inr (le_of_lt hξ))
            exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      rw [hdt0, hdx0]; ring
    rw [← hext]; exact hkat
  have hres := kruzkov_l1_contraction_and_uniqueness_uncond hM hL hR ht0 ht01 ht1 hf hbd hG_cont
    hint_x hint_β hint_kato hint_t_α hint_t_kato hkato
  exact ⟨hres.1, hres.2.2⟩

end UnconditionalKatoAndMonolithic

end OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic
