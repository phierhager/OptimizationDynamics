/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complete End-to-End Kružkov Kato Inequality, L¹-Contraction, and Uniqueness

This module proves the complete 1D Kružkov (1970) well-posedness chain on top of `Scalar1D.lean`,
`KruzkovUniqueness.lean`, `KruzkovMollifierLimit.lean`, and `KruzkovEndToEnd.lean`, directly from
`IsKruzkovEntropySolution`, joint `L^∞` bounds (`AEStronglyMeasurable` + a.e. bound), and
`C([0, T]; L¹_loc(ℝ))` time-continuity — with zero assumed `hslice_*`, `hjoint*`, `hint_*`,
`hkato`, `hflux_drop`, or `hG_cont` hypotheses:

1. **Support, derivative, measurability, and `L^∞` representative helpers**:
   - `intervalIntegral_extend_of_zero`, `doubledTestLeft_dt_eq`, `doubledTestLeft_dx_eq`,
     `doubled_mollifier_vanish_of_large_x`, `doubledTestLeft_eq_zero_of_large_x`,
     `doubledTestLeft_derivs_zero_of_large_x`, `intervalIntegral_doubled_eq_test_domain`.
   - `isKruzkovEntropySolution_congr_ae`, `exists_measurable_bdd_ae_eq`.
   - `mollifier_shift_l1_error_le` and `integral_mollifier_shift_eq_one`.
2. **Unconditional doubled inequality & diagonal Kato inequality**:
   - `kruzkov_doubled_mollified_complete`: derives the 4D mollified Kružkov inequality directly
     from `IsKruzkovEntropySolution` and a.e. `L^∞` bounds (zero `hslice_*`, `hjoint*`, `hint_*`).
   - `kruzkov_kato_inequality_complete`: passes `δ = ε → 0⁺` via `L¹(ℝ²)` translation continuity
     to obtain the diagonal Kato inequality unconditionally.
3. **Unconditional flux elimination, `L¹`-contraction, and local uniqueness**:
   - `hasDerivAt_timeCutoff_disjoint`, `coneCutoff_spatial_integral_bounds`,
     `coneTimeTest_pointwise_le`, `continuousOn_cone_l1_of_l1loc`.
   - `kruzkov_l1_contraction_and_uniqueness_complete`: derives cone `L¹`-contraction and a.e.
     domain-of-dependence uniqueness for all `0 ≤ t₀ ≤ t₁ ≤ T`, `0 ≤ R` from
     `IsKruzkovEntropySolution`, `L^∞`, and `C([0, T]; L¹_loc(ℝ))` alone.

Background references: [evans2010], [kruzkov1970], and [bressan2000].
-/

set_option linter.style.longFile 2600

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete

section SupportAndDerivatives

/-- Extending a symmetric interval integral `∫_{-a}^{a} g` to `∫_{-b}^{b} g` when `g` vanishes
outside `(-a, a)` and `0 ≤ a ≤ b`. -/
lemma intervalIntegral_extend_of_zero {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hzero : ∀ x : ℝ, (x ≤ -a ∨ a ≤ x) → g x = 0)
    (hint : IntervalIntegrable g volume (-b) b) :
    ∫ x in (-b)..b, g x = ∫ x in (-a)..a, g x := by
  have hmem : ∀ u v : ℝ, -b ≤ u → u ≤ v → v ≤ b → IntervalIntegrable g volume u v :=
    fun u v hu huv hv ↦ hint.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le (by linarith)]
      exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h1 : IntervalIntegrable g volume (-b) (-a) :=
    hmem (-b) (-a) le_rfl (by linarith) (by linarith)
  have h2 : IntervalIntegrable g volume (-a) a := hmem (-a) a (by linarith) (by linarith) hab
  have h3 : IntervalIntegrable g volume a b := hmem a b (by linarith) hab le_rfl
  have hz1 : ∫ x in (-b)..(-a), g x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith)] at hx
    exact hzero x (Or.inl hx.2)
  have hz3 : ∫ x in a..b, g x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hab] at hx
    exact hzero x (Or.inr hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hz1, hz3, zero_add, add_zero]

/-- Both partial derivatives of a `TestFunction1D T` vanish on `x ≤ -φ.R ∨ φ.R ≤ x`. -/
lemma testFunction1D_derivs_zero_of_outside {T : ℝ} (φ : TestFunction1D T)
    (t x : ℝ) (hx : x ≤ -φ.R ∨ φ.R ≤ x) :
    φ.dt t x = 0 ∧ φ.dx t x = 0 := by
  have hdt : φ.dt t x = 0 := by
    have hev : (fun τ ↦ φ.toFun τ x) = fun _ ↦ 0 :=
      funext fun τ ↦ φ.supp_space τ x hx
    unfold TestFunction1D.dt; rw [hev, deriv_const]
  have hdx : φ.dx t x = 0 := by
    rcases hx with hl | hr
    · by_cases heq : x = -φ.R
      · have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝[<] x] fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with ξ hξ
          exact φ.supp_space t ξ (Or.inl (le_trans (le_of_lt (Set.mem_Iio.mp hξ)) hl))
        have hd : HasDerivWithinAt (fun ξ ↦ φ.toFun t ξ) (φ.dx t x) (Iio x) x :=
          (φ.hasDerivAt_space t x).hasDerivWithinAt
        have h0 : HasDerivWithinAt (fun ξ ↦ φ.toFun t ξ) 0 (Iio x) x :=
          (hasDerivWithinAt_const x (Iio x) (0 : ℝ)).congr_of_eventuallyEq hev
            (φ.supp_space t x (Or.inl hl))
        have hu := uniqueDiffWithinAt_Iio x
        rw [← hd.derivWithin hu, h0.derivWithin hu]
      · have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds (lt_of_le_of_ne hl heq)] with ξ hξ
          exact φ.supp_space t ξ (Or.inl (le_of_lt hξ))
        exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    · by_cases heq : x = φ.R
      · have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝[>] x] fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with ξ hξ
          exact φ.supp_space t ξ (Or.inr (le_trans hr (le_of_lt (Set.mem_Ioi.mp hξ))))
        have hd : HasDerivWithinAt (fun ξ ↦ φ.toFun t ξ) (φ.dx t x) (Ioi x) x :=
          (φ.hasDerivAt_space t x).hasDerivWithinAt
        have h0 : HasDerivWithinAt (fun ξ ↦ φ.toFun t ξ) 0 (Ioi x) x :=
          (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr_of_eventuallyEq hev
            (φ.supp_space t x (Or.inr hr))
        have hu := uniqueDiffWithinAt_Ioi x
        rw [← hd.derivWithin hu, h0.derivWithin hu]
      · have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne hr (Ne.symm heq))] with ξ hξ
          exact φ.supp_space t ξ (Or.inr (le_of_lt hξ))
        exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  exact ⟨hdt, hdx⟩

/-- Exact time partial derivative of `doubledTestLeft` in `(t, x)`. -/
lemma doubledTestLeft_dt_eq {T δ₀ R₀ δ ε : ℝ} (ψ : TestFunction1D T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε) (hR₀ : 0 < R₀)
    (s y t x : ℝ) :
    (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dt t x =
      (1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) +
        ψ.toFun ((t + s) / 2) ((x + y) / 2) *
          (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y) :=
  (doubled_test_time_deriv_add ψ hδ t x s y).1.deriv

/-- Exact space partial derivative of `doubledTestLeft` in `(t, x)`. -/
lemma doubledTestLeft_dx_eq {T δ₀ R₀ δ ε : ℝ} (ψ : TestFunction1D T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε) (hR₀ : 0 < R₀)
    (s y t x : ℝ) :
    (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dx t x =
      (1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) +
        ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) *
          (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε)) :=
  (doubled_test_space_deriv_add ψ hε t x s y).1.deriv

/-- Universal spatial support bound: `ψ((t + s)/2, (x + y)/2) * mollifier ε (x - y) = 0` for all
`(t, x, s, y) ∈ ℝ⁴` whenever `R₀ + 2 * ε ≤ |x|`. -/
lemma doubled_mollifier_vanish_of_large_x {T R₀ ε : ℝ} (ψ : TestFunction1D T)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hε : 0 < ε) {t x s y : ℝ} (hx : R₀ + 2 * ε ≤ |x|) :
    ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier ε (x - y) = 0 := by
  by_cases hxy : ε ≤ |x - y|
  · have habs : 1 ≤ |(x - y) / ε| := by
      rw [abs_div, abs_of_pos hε, one_le_div hε]; exact hxy
    simp [mollifier, biweightBump_eq_zero_of_one_le habs]
  · push Not at hxy
    have habs : 2 * R₀ ≤ |x + y| := by
      have htri : |2 * x| ≤ |x + y| + |x - y| := by
        calc |2 * x| = |(x + y) + (x - y)| := by ring_nf
          _ ≤ |x + y| + |x - y| := abs_add_le _ _
      have h2x : |2 * x| = 2 * |x| := by rw [abs_mul]; norm_num
      linarith
    have hmid : (x + y) / 2 ≤ -R₀ ∨ R₀ ≤ (x + y) / 2 := by
      rcases le_or_gt 0 (x + y) with hnn | hneg
      · right; rw [abs_of_nonneg hnn] at habs; linarith
      · left; rw [abs_of_neg hneg] at habs; linarith
    simp [hψ_x _ _ hmid]

/-- Exact universal `doubledTestLeft` vanishing outside `[-H, H]` for `H := R₀ + 2 * ε`. -/
lemma doubledTestLeft_eq_zero_of_large_x {T δ₀ R₀ δ ε : ℝ} (ψ : TestFunction1D T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε) (hR₀ : 0 < R₀)
    {s y t x : ℝ} (hx : R₀ + 2 * ε ≤ |x|) :
    (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).toFun t x = 0 := by
  dsimp [doubledTestLeft]
  have hz := doubled_mollifier_vanish_of_large_x (t := t) (s := s) (y := y) ψ hψ_x hε hx
  calc ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y)
      = mollifier δ (t - s) * (ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier ε (x - y)) := by
          ring
    _ = 0 := by rw [hz, mul_zero]

/-- Derivative of `doubledTestLeft` vanishes identically wherever `|x| > R₀ + 2 * ε`. -/
lemma doubledTestLeft_derivs_zero_of_large_x {T δ₀ R₀ δ ε : ℝ} (ψ : TestFunction1D T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε) (hR₀ : 0 < R₀)
    {s y t x : ℝ} (hx : R₀ + 2 * ε < |x|) :
    (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dt t x = 0 ∧
    (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dx t x = 0 := by
  set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y
  have hdt : φ.dt t x = 0 := by
    have hev : (fun τ ↦ φ.toFun τ x) = fun _ ↦ 0 :=
      funext fun τ ↦ doubledTestLeft_eq_zero_of_large_x ψ hψ_t hψ_x hδ hδ_small hε hR₀ hx.le
    unfold TestFunction1D.dt
    rw [hev, deriv_const]
  have hdx : φ.dx t x = 0 := by
    have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with ξ hξ
      exact doubledTestLeft_eq_zero_of_large_x ψ hψ_t hψ_x hδ hδ_small hε hR₀ (le_of_lt hξ)
    unfold TestFunction1D.dx
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
  exact ⟨hdt, hdx⟩

/-- Exact equality `∫_{-hR}^{hR} = ∫_{-φ.R}^{φ.R}` for any `hR ≥ R₀ + 2 * ε + 1` and `(s, y)`. -/
lemma intervalIntegral_doubled_eq_test_domain {T δ₀ R₀ δ ε hR : ℝ} (ψ : TestFunction1D T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε) (hR₀ : 0 < R₀)
    (hhR : R₀ + 2 * ε + 1 ≤ hR)
    (s y t : ℝ) (g : ℝ → ℝ)
    (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hg_zero : ∀ x : ℝ,
      (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dt t x = 0 →
      (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dx t x = 0 → g x = 0) :
    let φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y
    ∫ x in (-hR)..hR, g x = ∫ x in (-φ.R)..φ.R, g x := by
  intro φ
  set a := R₀ + 2 * ε + 1
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hz_a : ∀ x : ℝ, (x ≤ -a ∨ a ≤ x) → g x = 0 := fun x hx ↦ by
    have habs : R₀ + 2 * ε < |x| := by
      rcases hx with hl | hr
      · rw [abs_of_neg (by dsimp [a] at hl; linarith)]; dsimp [a] at hl; linarith
      · rw [abs_of_nonneg (by dsimp [a] at hr; linarith)]; dsimp [a] at hr; linarith
    have ⟨hdt, hdx⟩ :=
      doubledTestLeft_derivs_zero_of_large_x ψ hψ_t hψ_x hδ hδ_small hε hR₀
        (s := s) (y := y) (t := t) habs
    exact hg_zero x hdt hdx
  have hz_φ : ∀ x : ℝ, (x ≤ -φ.R ∨ φ.R ≤ x) → g x = 0 := fun x hx ↦ by
    have ⟨hdt, hdx⟩ := testFunction1D_derivs_zero_of_outside φ t x hx
    exact hg_zero x hdt hdx
  rw [intervalIntegral_extend_of_zero ha_nn hhR hz_a (hg_int _ _)]
  by_cases hcmp : a ≤ φ.R
  · exact (intervalIntegral_extend_of_zero ha_nn hcmp hz_a (hg_int _ _)).symm
  · exact intervalIntegral_extend_of_zero φ.hR_pos.le (le_of_not_ge hcmp) hz_φ (hg_int _ _)

end SupportAndDerivatives

section MeasurabilityAndMollifierHelpers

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

/-- Any bounded a.e.-strongly-measurable function on a finite measure space is integrable. -/
lemma integrable_of_bdd_box {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable g μ) (hb : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hm C (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

lemma biweightBump_abs_le_one (r : ℝ) : |biweightBump r| ≤ 1 := by
  unfold biweightBump; split_ifs with h
  · have hsq : r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg r]
  · norm_num

lemma biweightBumpDeriv_abs_le_four (r : ℝ) : |biweightBumpDeriv r| ≤ 4 := by
  unfold biweightBumpDeriv; split_ifs with h
  · have hr := abs_le.mp h
    have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4),
      abs_of_nonneg h1]
    nlinarith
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

/-- Exact unit mass of `mollifier δ (t - ·)` over any `[a, b] ⊇ [t - δ, t + δ]`. -/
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

/-- Exact Fubini/Tonelli shift-error bound for the 2D biweight mollifier. -/
lemma mollifier_shift_l1_error_le {T hR δ M η_tr : ℝ}
    {w : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hwm : Measurable w) (hw_bd : ∀ r : ℝ × ℝ, |w r| ≤ M)
    (hw_int : Integrable w (volume : Measure (ℝ × ℝ)))
    (htr : ∀ h ∈ Ioc (-δ) δ ×ˢ Ioc (-δ) δ, ∫ p : ℝ × ℝ, |w (p + h) - w p| ≤ η_tr) :
    let μ := (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-hR) hR))
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      |w p.2 - w p.1| * (mollifier δ (p.1.1 - p.2.1) * mollifier δ (p.1.2 - p.2.2))
      ∂(μ.prod μ) ≤ η_tr := by
  intro μ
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

/-- Replace an `AEStronglyMeasurable`, a.e.-bounded function `u : ℝ → ℝ → ℝ` on `(0, T) × ℝ`
by a Borel-`Measurable` function `u'` bounded pointwise by `M` everywhere and equal to `u` a.e.
on `(0, T) × ℝ`. -/
lemma exists_measurable_bdd_ae_eq {T M : ℝ} {u : ℝ → ℝ → ℝ} (hM : 0 ≤ M)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M) :
    ∃ u' : ℝ → ℝ → ℝ,
      Measurable (fun p : ℝ × ℝ ↦ u' p.1 p.2) ∧
      (∀ t x : ℝ, |u' t x| ≤ M) ∧
      (fun p : ℝ × ℝ ↦ u' p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
        (fun p : ℝ × ℝ ↦ u p.1 p.2) := by
  let g : ℝ × ℝ → ℝ := hu_meas.mk (fun p : ℝ × ℝ ↦ u p.1 p.2)
  have hg_meas : Measurable g := hu_meas.stronglyMeasurable_mk.measurable
  have hg_ae : (fun p : ℝ × ℝ ↦ u p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume] g :=
    hu_meas.ae_eq_mk
  let u' : ℝ → ℝ → ℝ := fun t x ↦ max (-M) (min M (g (t, x)))
  refine ⟨u', measurable_const.max (measurable_const.min hg_meas), fun t x ↦ ?_, ?_⟩
  · dsimp only [u']
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hu_bd, hg_ae] with p hp hgp
    dsimp only [u']
    rw [← hgp]
    have hle := abs_le.mp hp
    rw [min_eq_right hle.2, max_eq_right hle.1]

/-- Invariance of `IsKruzkovEntropySolution f T` under a.e. equality on `(0, T) × ℝ`. -/
lemma isKruzkovEntropySolution_congr_ae {f : ℝ → ℝ} {T : ℝ} {u u' : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu : IsKruzkovEntropySolution f T u)
    (hae : (fun p : ℝ × ℝ ↦ u' p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume]
      (fun p : ℝ × ℝ ↦ u p.1 p.2)) :
    IsKruzkovEntropySolution f T u' := by
  intro k φ hφ_nn
  have hae_t : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc 0 T)),
      ∀ᵐ x : ℝ ∂volume, u' t x = u t x :=
    Measure.ae_ae_of_ae_prod hae
  have hcongr : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        (kruzkovEntropy k (u' t x) * φ.dt t x + kruzkovEntropyFlux f k (u' t x) * φ.dx t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        (kruzkovEntropy k (u t x) * φ.dt t x + kruzkovEntropyFlux f k (u t x) * φ.dx t x) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_congr_ae ?_
    filter_upwards [hae_t] with t ht
    rw [intervalIntegral.integral_of_le (by linarith [φ.hR_pos]),
      intervalIntegral.integral_of_le (by linarith [φ.hR_pos])]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ht] with x hx
    simp [hx]
  rw [hcongr]
  exact hu k φ hφ_nn

/-- Uniform compact-set bounds for `φ.dt` and `φ.dx` of any `TestFunction1D T`. -/
lemma testFunction1D_deriv_bounds {T : ℝ} (φ : TestFunction1D T) (a b : ℝ) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, |φ.dt t x| ≤ B₁) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, |φ.dx t x| ≤ B₂) := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn φ.continuous_dt.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn φ.continuous_dx.continuousOn
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun t ht x hx ↦ ?_,
    fun t ht x hx ↦ ?_⟩
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC₁ (t, x) ⟨ht, hx⟩) (le_max_left _ _)
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC₂ (t, x) ⟨ht, hx⟩) (le_max_left _ _)

/-- Automatic `IntervalIntegrable` of a spatial Kato integrand slice for bounded measurable
`u, v`. -/
lemma intervalIntegrable_kato_slice {f : ℝ → ℝ} {T M L : ℝ} {u v : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hu_meas : Measurable (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hv_meas : Measurable (fun p : ℝ × ℝ ↦ v p.1 p.2))
    (hu_bd : ∀ t x, |u t x| ≤ M) (hv_bd : ∀ t x, |v t x| ≤ M)
    (ψ : TestFunction1D T) (t a b : ℝ) :
    IntervalIntegrable (fun x ↦
      kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
        kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) volume a b := by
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
      have hbd : |u t x - v t x| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hu_bd t x, hv_bd t x])
      have hηb : |kruzkovEntropy (v t x) (u t x)| ≤ 2 * M := by
        unfold kruzkovEntropy; rw [abs_abs]; exact hbd
      have hqb : |kruzkovEntropyFlux f (v t x) (u t x)| ≤ L * (2 * M) :=
        (kruzkovEntropyFlux_abs_le hL (hf _ _)).trans (mul_le_mul_of_nonneg_left hbd hL)
      calc _ ≤ |kruzkovEntropy (v t x) (u t x)| * |ψ.dt t x| +
              |kruzkovEntropyFlux f (v t x) (u t x)| * |ψ.dx t x| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ _ := add_le_add (mul_le_mul hηb h1 (abs_nonneg _) (by positivity))
              (mul_le_mul hqb h2 (abs_nonneg _) (by positivity))

end MeasurabilityAndMollifierHelpers

section CompleteKatoAndUniqueness

/-- **Unconditional doubled mollified Kružkov inequality** ([kruzkov1970]):
directly from `IsKruzkovEntropySolution f T u` and `IsKruzkovEntropySolution f T v`,
`AEStronglyMeasurable`, and a.e. `L^∞` bounds on `(0, T) × ℝ` — zero `hslice_u`, `hslice_v`,
`hjoint1`, `hjoint2`, `hint1`, `hint2`, `hu_step`, `hv_step`, or pointwise `hu_bd`/`hv_bd`.
Adapted; differs from [kruzkov1970] in formalization scope. -/
@[main_result, cite kruzkov1970 "Section 3, proof of Thm. 1 (doubling)" (relation := adapted)]
theorem kruzkov_doubled_mollified_complete {f : ℝ → ℝ} {T M L δ₀ R₀ δ ε : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
    (hL : 0 ≤ L) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (ψ : TestFunction1D T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hT : 0 ≤ T) (hR₀ : 0 < R₀) (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε)
    (hR : ℝ) (hhR : R₀ + 2 * ε + 1 ≤ hR) :
    let μ := (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))
    0 ≤ ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dt ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dx ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2)) *
        (mollifier δ (p.1.1 - p.2.1) * mollifier ε (p.1.2 - p.2.2))
      ∂(μ.prod μ) := by
  intro μ
  have hR_nn : 0 ≤ hR := by linarith
  have hμ_fin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨u', hu'_meas, hu'_bd, hu'_ae⟩ := exists_measurable_bdd_ae_eq hM hu_meas hu_bd
  obtain ⟨v', hv'_meas, hv'_bd, hv'_ae⟩ := exists_measurable_bdd_ae_eq hM hv_meas hv_bd
  have hu' : IsKruzkovEntropySolution f T u' := isKruzkovEntropySolution_congr_ae hT hu hu'_ae
  have hv' : IsKruzkovEntropySolution f T v' := isKruzkovEntropySolution_congr_ae hT hv hv'_ae
  -- Transfer the 4D integral from `(u', v')` back to `(u, v)` using a.e. equality on `μ`.
  have hμ_le : μ ≤ (volume.restrict (Ioc 0 T)).prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hu'_μ : (fun p : ℝ × ℝ ↦ u' p.1 p.2) =ᵐ[μ] (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    ae_mono hμ_le hu'_ae
  have hv'_μ : (fun p : ℝ × ℝ ↦ v' p.1 p.2) =ᵐ[μ] (fun p : ℝ × ℝ ↦ v p.1 p.2) :=
    ae_mono hμ_le hv'_ae
  have hu'_4d : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ), u' p.1.1 p.1.2 = u p.1.1 p.1.2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hu'_μ
  have hv'_4d : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ), v' p.2.1 p.2.2 = v p.2.1 p.2.2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hv'_μ
  suffices hgoal' :
      0 ≤ ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
        (kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
            ψ.dt ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2) +
          kruzkovEntropyFlux f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
            ψ.dx ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2)) *
          (mollifier δ (p.1.1 - p.2.1) * mollifier ε (p.1.2 - p.2.2))
        ∂(μ.prod μ) by
    refine hgoal'.trans_eq (integral_congr_ae ?_)
    filter_upwards [hu'_4d, hv'_4d] with p hpu hpv
    simp [hpu, hpv]
  -- Uniform bounds on `ψ`, `ψ.dt`, `ψ.dx`.
  have hK_cpt : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-R₀) R₀) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK_cpt.exists_bound_of_continuousOn ψ.contDiff.continuous.continuousOn
  obtain ⟨Ct, hCt⟩ := hK_cpt.exists_bound_of_continuousOn ψ.continuous_dt.continuousOn
  obtain ⟨Cx, hCx⟩ := hK_cpt.exists_bound_of_continuousOn ψ.continuous_dx.continuousOn
  have hψ_bd : ∀ t x : ℝ, |ψ.toFun t x| ≤ max C₀ 0 := fun t x ↦ by
    by_cases ht : t ≤ δ₀ ∨ T - δ₀ ≤ t
    · simp [hψ_t t x ht]
    · by_cases hx : x ≤ -R₀ ∨ R₀ ≤ x
      · simp [hψ_x t x hx]
      · push Not at ht hx
        have hδ0 : 0 ≤ δ₀ := by linarith
        have hmem : (t, x) ∈ Icc 0 T ×ˢ Icc (-R₀) R₀ :=
          ⟨⟨by linarith, by linarith⟩, ⟨hx.1.le, hx.2.le⟩⟩
        exact le_trans (by simpa [Real.norm_eq_abs] using hC₀ (t, x) hmem) (le_max_left _ _)
  have hψdt_bd : ∀ t x : ℝ, |ψ.dt t x| ≤ max Ct 0 := fun t x ↦ by
    by_cases ht : t < δ₀ ∨ T - δ₀ < t
    · have hev : (fun τ ↦ ψ.toFun τ x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        rcases ht with hl | hr
        · filter_upwards [Iio_mem_nhds hl] with τ hτ; exact hψ_t τ x (Or.inl (le_of_lt hτ))
        · filter_upwards [Ioi_mem_nhds hr] with τ hτ; exact hψ_t τ x (Or.inr (le_of_lt hτ))
      have hd0 : ψ.dt t x = 0 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      simp [hd0]
    · by_cases hx : x < -R₀ ∨ R₀ < x
      · have hev : (fun τ ↦ ψ.toFun τ x) = fun _ ↦ 0 :=
          funext fun τ ↦ hψ_x τ x (hx.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
        have hd0 : ψ.dt t x = 0 := by unfold TestFunction1D.dt; rw [hev, deriv_const]
        simp [hd0]
      · push Not at ht hx
        have hδ0 : 0 ≤ δ₀ := by linarith
        have hmem : (t, x) ∈ Icc 0 T ×ˢ Icc (-R₀) R₀ :=
          ⟨⟨by linarith, by linarith⟩, ⟨hx.1, hx.2⟩⟩
        exact le_trans (by simpa [Real.norm_eq_abs] using hCt (t, x) hmem) (le_max_left _ _)
  have hψdx_bd : ∀ t x : ℝ, |ψ.dx t x| ≤ max Cx 0 := fun t x ↦ by
    by_cases ht : t < δ₀ ∨ T - δ₀ < t
    · have hev : (fun ξ ↦ ψ.toFun t ξ) = fun _ ↦ 0 :=
        funext fun ξ ↦ hψ_t t ξ (ht.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le))
      have hd0 : ψ.dx t x = 0 := by unfold TestFunction1D.dx; rw [hev, deriv_const]
      simp [hd0]
    · by_cases hx : x < -R₀ ∨ R₀ < x
      · have hev : (fun ξ ↦ ψ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          rcases hx with hl | hr
          · filter_upwards [Iio_mem_nhds hl] with ξ hξ; exact hψ_x t ξ (Or.inl (le_of_lt hξ))
          · filter_upwards [Ioi_mem_nhds hr] with ξ hξ; exact hψ_x t ξ (Or.inr (le_of_lt hξ))
        have hd0 : ψ.dx t x = 0 := ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        simp [hd0]
      · push Not at ht hx
        have hδ0 : 0 ≤ δ₀ := by linarith
        have hmem : (t, x) ∈ Icc 0 T ×ˢ Icc (-R₀) R₀ :=
          ⟨⟨by linarith, by linarith⟩, ⟨hx.1, hx.2⟩⟩
        exact le_trans (by simpa [Real.norm_eq_abs] using hCx (t, x) hmem) (le_max_left _ _)
  let B_dt : ℝ := (1 / 2) * max Ct 0 * δ⁻¹ * ε⁻¹ + max C₀ 0 * (δ⁻¹ * δ⁻¹ * 4) * ε⁻¹
  let B_dx : ℝ := (1 / 2) * max Cx 0 * δ⁻¹ * ε⁻¹ + max C₀ 0 * δ⁻¹ * (ε⁻¹ * ε⁻¹ * 4)
  let B_tot : ℝ := (2 * M) * B_dt + (L * (2 * M)) * B_dx
  have hη_bd : ∀ t x s y : ℝ, |kruzkovEntropy (v' s y) (u' t x)| ≤ 2 * M := fun t x s y ↦ by
    unfold kruzkovEntropy; rw [abs_abs]
    linarith [abs_sub (u' t x) (v' s y), hu'_bd t x, hv'_bd s y]
  have hq_bd : ∀ t x s y : ℝ, |kruzkovEntropyFlux f (v' s y) (u' t x)| ≤ L * (2 * M) :=
    fun t x s y ↦ (kruzkovEntropyFlux_abs_le hL (hf _ _)).trans <|
      mul_le_mul_of_nonneg_left
        (by have := hη_bd t x s y; unfold kruzkovEntropy at this; rwa [abs_abs] at this) hL
  have hBdt_bd : ∀ sgn : ℝ, |sgn| = 1 → ∀ t x s y : ℝ,
      |(1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) +
        sgn * (ψ.toFun ((t + s) / 2) ((x + y) / 2) *
          (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y))| ≤ B_dt := by
    intro sgn hsgn t x s y
    calc _ ≤ |(1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((x + y) / 2) *
              mollifier δ (t - s) * mollifier ε (x - y)| +
            |sgn * (ψ.toFun ((t + s) / 2) ((x + y) / 2) *
              (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y))| :=
          abs_add_le _ _
      _ = (1 / 2 : ℝ) * |ψ.dt ((t + s) / 2) ((x + y) / 2)| *
            |mollifier δ (t - s)| * |mollifier ε (x - y)| +
          |ψ.toFun ((t + s) / 2) ((x + y) / 2)| *
            (δ⁻¹ * δ⁻¹ * |biweightBumpDeriv ((t - s) / δ)|) * |mollifier ε (x - y)| := by
          simp only [abs_mul, hsgn, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (inv_pos.mpr hδ)]
      _ ≤ B_dt := by
          dsimp [B_dt]
          refine add_le_add ?_ ?_
          · have h1 := hψdt_bd ((t + s) / 2) ((x + y) / 2)
            have h2 := mollifier_abs_le hδ (t - s)
            have h3 := mollifier_abs_le hε (x - y)
            gcongr
          · have h1 := hψ_bd ((t + s) / 2) ((x + y) / 2)
            have h2 := biweightBumpDeriv_abs_le_four ((t - s) / δ)
            have h3 := mollifier_abs_le hε (x - y)
            gcongr
  have hBdx_bd : ∀ sgn : ℝ, |sgn| = 1 → ∀ t x s y : ℝ,
      |(1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) +
        sgn * (ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) *
          (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε)))| ≤ B_dx := by
    intro sgn hsgn t x s y
    calc _ ≤ |(1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((x + y) / 2) *
              mollifier δ (t - s) * mollifier ε (x - y)| +
            |sgn * (ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) *
              (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε)))| :=
          abs_add_le _ _
      _ = (1 / 2 : ℝ) * |ψ.dx ((t + s) / 2) ((x + y) / 2)| *
            |mollifier δ (t - s)| * |mollifier ε (x - y)| +
          |ψ.toFun ((t + s) / 2) ((x + y) / 2)| * |mollifier δ (t - s)| *
            (ε⁻¹ * ε⁻¹ * |biweightBumpDeriv ((x - y) / ε)|) := by
          simp only [abs_mul, hsgn, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (inv_pos.mpr hε)]
      _ ≤ B_dx := by
          dsimp [B_dx]
          refine add_le_add ?_ ?_
          · have h1 := hψdx_bd ((t + s) / 2) ((x + y) / 2)
            have h2 := mollifier_abs_le hδ (t - s)
            have h3 := mollifier_abs_le hε (x - y)
            gcongr
          · have h1 := hψ_bd ((t + s) / 2) ((x + y) / 2)
            have h2 := mollifier_abs_le hδ (t - s)
            have h3 := biweightBumpDeriv_abs_le_four ((x - y) / ε)
            gcongr
  let Φdt : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x s y ↦
    (1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) +
      ψ.toFun ((t + s) / 2) ((x + y) / 2) *
        (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y)
  let Φds : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x s y ↦
    (1 / 2 : ℝ) * ψ.dt ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) -
      ψ.toFun ((t + s) / 2) ((x + y) / 2) *
        (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y)
  let Φdx : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x s y ↦
    (1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) +
      ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) *
        (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε))
  let Φdy : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x s y ↦
    (1 / 2 : ℝ) * ψ.dx ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y) -
      ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) *
        (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε))
  have hm_u : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ u' p.1.1 p.1.2) :=
    hu'_meas.comp measurable_fst
  have hm_v : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ v' p.2.1 p.2.2) :=
    hv'_meas.comp measurable_snd
  have hm_mt : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((p.1.1 + p.2.1) / 2, (p.1.2 + p.2.2) / 2)) :=
    (((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).div_const 2
      ).prodMk
      (((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd)).div_const 2)
  have hm_rt : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ mollifier δ (p.1.1 - p.2.1)) :=
    contDiff_mollifier.continuous.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hm_rx : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ mollifier ε (p.1.2 - p.2.2)) :=
    contDiff_mollifier.continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  have hm_bdt : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) :=
    measurable_const.mul (continuous_biweightBumpDeriv.measurable.comp
      (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).div_const δ))
  have hm_bdx : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / ε)) :=
    measurable_const.mul (continuous_biweightBumpDeriv.measurable.comp
      (((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).div_const ε))
  have hΦdt_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Φdt p.1.1 p.1.2 p.2.1 p.2.2) :=
    ((((measurable_const.mul (ψ.continuous_dt.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).add
      (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_bdt).mul hm_rx))
  have hΦds_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Φds p.1.1 p.1.2 p.2.1 p.2.2) :=
    ((((measurable_const.mul (ψ.continuous_dt.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).sub
      (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_bdt).mul hm_rx))
  have hΦdx_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Φdx p.1.1 p.1.2 p.2.1 p.2.2) :=
    ((((measurable_const.mul (ψ.continuous_dx.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).add
      (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_rt).mul hm_bdx))
  have hΦdy_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Φdy p.1.1 p.1.2 p.2.1 p.2.2) :=
    ((((measurable_const.mul (ψ.continuous_dx.measurable.comp hm_mt)).mul hm_rt).mul hm_rx).sub
      (((ψ.contDiff.continuous.measurable.comp hm_mt).mul hm_rt).mul hm_bdx))
  have hint1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) * Φdt p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) * Φdx p.1.1 p.1.2 p.2.1 p.2.2)
      (μ.prod μ) := by
    refine integrable_of_bdd_box (C := B_tot)
      (((measurable_abs_sub hm_u hm_v).mul hΦdt_m).add
        ((measurable_kruzkovEntropyFlux_comp hL hf hm_v hm_u).mul hΦdx_m)).aestronglyMeasurable
      fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_
    calc _ ≤ |kruzkovEntropy (v' s y) (u' t x) * Φdt t x s y| +
              |kruzkovEntropyFlux f (v' s y) (u' t x) * Φdx t x s y| := abs_add_le _ _
      _ = |kruzkovEntropy (v' s y) (u' t x)| * |Φdt t x s y| +
            |kruzkovEntropyFlux f (v' s y) (u' t x)| * |Φdx t x s y| := by rw [abs_mul, abs_mul]
      _ ≤ B_tot := add_le_add
            (mul_le_mul (hη_bd t x s y)
              (by simpa [Φdt] using hBdt_bd 1 (by norm_num) t x s y)
              (abs_nonneg _) (by positivity))
            (mul_le_mul (hq_bd t x s y)
              (by simpa [Φdx] using hBdx_bd 1 (by norm_num) t x s y)
              (abs_nonneg _) (by positivity))
  have hint2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) * Φds p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) * Φdy p.1.1 p.1.2 p.2.1 p.2.2)
      (μ.prod μ) := by
    refine integrable_of_bdd_box (C := B_tot)
      (((measurable_abs_sub hm_u hm_v).mul hΦds_m).add
        ((measurable_kruzkovEntropyFlux_comp hL hf hm_v hm_u).mul hΦdy_m)).aestronglyMeasurable
      fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_
    calc _ ≤ |kruzkovEntropy (v' s y) (u' t x) * Φds t x s y| +
              |kruzkovEntropyFlux f (v' s y) (u' t x) * Φdy t x s y| := abs_add_le _ _
      _ = |kruzkovEntropy (v' s y) (u' t x)| * |Φds t x s y| +
            |kruzkovEntropyFlux f (v' s y) (u' t x)| * |Φdy t x s y| := by rw [abs_mul, abs_mul]
      _ ≤ B_tot := add_le_add
            (mul_le_mul (hη_bd t x s y)
              (by simpa [Φds, sub_eq_add_neg] using hBdt_bd (-1) (by norm_num) t x s y)
              (abs_nonneg _) (by positivity))
            (mul_le_mul (hq_bd t x s y)
              (by simpa [Φdy, sub_eq_add_neg] using hBdx_bd (-1) (by norm_num) t x s y)
              (abs_nonneg _) (by positivity))
  have hslice_u : ∀ s y t a b, IntervalIntegrable
      (fun x ↦ kruzkovEntropy (v' s y) (u' t x) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dt t x +
        kruzkovEntropyFlux f (v' s y) (u' t x) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dx t x) volume a b := by
    intro s y t a b
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y
    have hum : Measurable (fun x : ℝ ↦ u' t x) :=
      hu'_meas.comp (measurable_const.prodMk measurable_id)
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
        calc _ ≤ |kruzkovEntropy (v' s y) (u' t x)| * |φ.dt t x| +
                |kruzkovEntropyFlux f (v' s y) (u' t x)| * |φ.dx t x| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ _ := add_le_add
                (mul_le_mul (hη_bd t x s y) h1 (abs_nonneg _) (by positivity))
                (mul_le_mul (hq_bd t x s y) h2 (abs_nonneg _) (by positivity))
  have hslice_v : ∀ t x s a b, IntervalIntegrable
      (fun y ↦ kruzkovEntropy (u' t x) (v' s y) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x).dt s y +
        kruzkovEntropyFlux f (u' t x) (v' s y) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x).dx s y) volume a b := by
    intro t x s a b
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x
    have hvm : Measurable (fun y : ℝ ↦ v' s y) :=
      hv'_meas.comp (measurable_const.prodMk measurable_id)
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
        have hηs : |kruzkovEntropy (u' t x) (v' s y)| ≤ 2 * M := by
          unfold kruzkovEntropy; rw [abs_sub_comm]; exact hη_bd t x s y
        have hqs : |kruzkovEntropyFlux f (u' t x) (v' s y)| ≤ L * (2 * M) := by
          rw [kruzkovEntropyFlux_symm_all]; exact hq_bd t x s y
        calc _ ≤ |kruzkovEntropy (u' t x) (v' s y)| * |φ.dt s y| +
                |kruzkovEntropyFlux f (u' t x) (v' s y)| * |φ.dx s y| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ _ := add_le_add (mul_le_mul hηs h1 (abs_nonneg _) (by positivity))
                (mul_le_mul hqs h2 (abs_nonneg _) (by positivity))
  have hu_step : ∀ s y : ℝ,
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v' s y) (u' t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v' s y) (u' t x) * Φdx t x s y) := fun s y ↦ by
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y
    have hcongr : ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v' s y) (u' t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v' s y) (u' t x) * Φdx t x s y) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        (kruzkovEntropy (v' s y) (u' t x) * φ.dt t x +
          kruzkovEntropyFlux f (v' s y) (u' t x) * φ.dx t x) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have heq : (fun x ↦ kruzkovEntropy (v' s y) (u' t x) * Φdt t x s y +
            kruzkovEntropyFlux f (v' s y) (u' t x) * Φdx t x s y) =
          fun x ↦ kruzkovEntropy (v' s y) (u' t x) * φ.dt t x +
            kruzkovEntropyFlux f (v' s y) (u' t x) * φ.dx t x := by
        ext x; dsimp only [Φdt, Φdx, φ]
        rw [doubledTestLeft_dt_eq, doubledTestLeft_dx_eq]
      rw [heq]
      exact intervalIntegral_doubled_eq_test_domain ψ hψ_t hψ_x hδ hδ_small hε hR₀ hhR s y t _
        (hslice_u s y t) fun x hdt hdx ↦ by dsimp only [φ] at *; rw [hdt, hdx]; ring
    rw [hcongr]
    exact hu' (v' s y) φ fun t x ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifier_nonneg hε _)
  have hv_step : ∀ t x : ℝ,
      0 ≤ ∫ s in (0 : ℝ)..T, ∫ y in (-hR)..hR,
        (kruzkovEntropy (u' t x) (v' s y) * Φds t x s y +
          kruzkovEntropyFlux f (u' t x) (v' s y) * Φdy t x s y) := fun t x ↦ by
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x
    have hcongr : ∫ s in (0 : ℝ)..T, ∫ y in (-hR)..hR,
        (kruzkovEntropy (u' t x) (v' s y) * Φds t x s y +
          kruzkovEntropyFlux f (u' t x) (v' s y) * Φdy t x s y) =
        ∫ s in (0 : ℝ)..T, ∫ y in (-φ.R)..φ.R,
        (kruzkovEntropy (u' t x) (v' s y) * φ.dt s y +
          kruzkovEntropyFlux f (u' t x) (v' s y) * φ.dx s y) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : (fun y ↦ kruzkovEntropy (u' t x) (v' s y) * Φds t x s y +
            kruzkovEntropyFlux f (u' t x) (v' s y) * Φdy t x s y) =
          fun y ↦ kruzkovEntropy (u' t x) (v' s y) * φ.dt s y +
            kruzkovEntropyFlux f (u' t x) (v' s y) * φ.dx s y := by
        ext y; dsimp only [Φds, Φdy, φ]
        rw [doubledTestLeft_dt_eq, doubledTestLeft_dx_eq,
          show (s + t) / 2 = (t + s) / 2 by ring, show (y + x) / 2 = (x + y) / 2 by ring,
          show s - t = -(t - s) by ring, show y - x = -(x - y) by ring,
          mollifier_even, mollifier_even, neg_div, neg_div]
        have hodd : ∀ r : ℝ, biweightBumpDeriv (-r) = -biweightBumpDeriv r := fun r ↦ by
          unfold biweightBumpDeriv; simp only [abs_neg]; split_ifs <;> ring
        rw [hodd, hodd]; ring
      rw [heq]
      exact intervalIntegral_doubled_eq_test_domain ψ hψ_t hψ_x hδ hδ_small hε hR₀ hhR t x s _
        (hslice_v t x s) fun y hdt hdx ↦ by dsimp only [φ] at *; rw [hdt, hdx]; ring
    rw [hcongr]
    exact hv' (u' t x) φ fun s y ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifier_nonneg hε _)
  have hdbl := kruzkov_doubled_inequality hu' hv' Φdt Φdx Φds Φdy hu_step hv_step hT hR_nn
    hint1 hint2
  refine le_trans hdbl (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_)
  dsimp only [Φdt, Φds, Φdx, Φdy]
  ring

set_option maxHeartbeats 800000 in
-- Kernel reduction over the 4D mollified product measure and uniform-continuity split.
/-- **Unconditional Diagonal Kružkov–Kato Inequality** ([kruzkov1970]):
directly from `IsKruzkovEntropySolution f T u`, `IsKruzkovEntropySolution f T v`,
`AEStronglyMeasurable`, and a.e. `L^∞` bounds — passes `δ = ε → 0⁺` via
`kruzkov_doubled_mollified_complete`, `mollifier_shift_l1_error_le`, and
`integrable_translation_tendsto_zero_prod`.
Adapted; differs from [kruzkov1970] in formalization scope. -/
@[main_result, cite kruzkov1970 "Section 3, proof of Thm. 1 (Kato)" (relation := adapted)]
theorem kruzkov_kato_inequality_complete {f : ℝ → ℝ} {T M L δ₀ R₀ : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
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
  obtain ⟨u', hu'_meas, hu'_bd, hu'_ae⟩ := exists_measurable_bdd_ae_eq hM hu_meas hu_bd
  obtain ⟨v', hv'_meas, hv'_bd, hv'_ae⟩ := exists_measurable_bdd_ae_eq hM hv_meas hv_bd
  have hu' : IsKruzkovEntropySolution f T u' := isKruzkovEntropySolution_congr_ae hT hu hu'_ae
  have hv' : IsKruzkovEntropySolution f T v' := isKruzkovEntropySolution_congr_ae hT hv hv'_ae
  have hcongr_diag : ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hu'_ae, Measure.ae_ae_of_ae_prod hv'_ae] with t ht1 ht2
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ht1, ae_restrict_of_ae ht2] with x hx1 hx2
    simp [hx1, hx2]
  rw [← hcongr_diag]
  let diag : ℝ × ℝ → ℝ := fun p ↦
    kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
      kruzkovEntropyFlux f (v' p.1 p.2) (u' p.1 p.2) * ψ.dx p.1 p.2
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
    ((measurable_abs_sub hu'_meas hv'_meas).mul ψ.continuous_dt.measurable).add
      ((measurable_kruzkovEntropyFlux_comp hL hf hv'_meas hu'_meas).mul ψ.continuous_dx.measurable)
  have hη_b_all : ∀ p q : ℝ × ℝ, |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2)| ≤ 2 * M := fun p q ↦ by
    unfold kruzkovEntropy; rw [abs_abs]
    linarith [abs_sub (u' p.1 p.2) (v' q.1 q.2), hu'_bd p.1 p.2, hv'_bd q.1 q.2]
  have hq_b_all : ∀ p q : ℝ × ℝ, |kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2)| ≤ L * (2 * M) :=
    fun p q ↦ (kruzkovEntropyFlux_abs_le hL (hf _ _)).trans <|
      mul_le_mul_of_nonneg_left
        (by have := hη_b_all p q; unfold kruzkovEntropy at this; rwa [abs_abs] at this) hL
  have hdiag_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-hR) hR,
      |diag p| ≤ 2 * M * (Mt + L * Mx) := fun p hp ↦ by
    calc |diag p| ≤ |kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2)| * |ψ.dt p.1 p.2| +
            |kruzkovEntropyFlux f (v' p.1 p.2) (u' p.1 p.2)| * |ψ.dx p.1 p.2| := by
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
  let w : ℝ × ℝ → ℝ := box.indicator (fun p ↦ v' p.1 p.2)
  have hwm : Measurable w := hv'_meas.indicator hbox_meas
  have hw_bd : ∀ r : ℝ × ℝ, |w r| ≤ M := fun r ↦ by
    dsimp [w]; by_cases hr : r ∈ box
    · rw [Set.indicator_of_mem hr]; exact hv'_bd _ _
    · rw [Set.indicator_of_notMem hr, abs_zero]; exact hM
  have hw_int : Integrable w (volume : Measure (ℝ × ℝ)) := by
    have : IsFiniteMeasure (volume.restrict box) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hbox_fin⟩
    have hi : IntegrableOn (fun p : ℝ × ℝ ↦ v' p.1 p.2) box volume :=
      Integrable.of_bound hv'_meas.aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hv'_bd p.1 p.2)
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
  let Kρ : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q ↦ mollifier δ (p.1 - q.1) * mollifier δ (p.2 - q.2)
  have hK_nn : ∀ p q, 0 ≤ Kρ p q := fun _ _ ↦
    mul_nonneg (mollifier_nonneg hδ_pos _) (mollifier_nonneg hδ_pos _)
  let G4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    (kruzkovEntropy (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
        ψ.dt ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2) +
      kruzkovEntropyFlux f (v' p.2.1 p.2.2) (u' p.1.1 p.1.2) *
        ψ.dx ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2)) * Kρ p.1 p.2
  have hJ_nn : 0 ≤ ∫ p, G4 p ∂(μ.prod μ) :=
    kruzkov_doubled_mollified_complete hu' hv' hu'_meas.aestronglyMeasurable
      hv'_meas.aestronglyMeasurable hM
      (Eventually.of_forall fun p ↦ hu'_bd p.1 p.2)
      (Eventually.of_forall fun p ↦ hv'_bd p.1 p.2)
      hL hf ψ hψ_nn hψ_t hψ_x hT hR₀ hδ_pos hδ_small hδ_pos hR hhR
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
  have hm_u : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ u' p.1.1 p.1.2) :=
    hu'_meas.comp measurable_fst
  have hm_v : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ v' p.2.1 p.2.2) :=
    hv'_meas.comp measurable_snd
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
    calc _ ≤ |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2)| *
              |ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)| +
            |kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2)| *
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
        _ = Area := by simp [hμ_box, Area, Measure.real_def]
    calc (2 * M * (1 + L) * η_u) * ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, Kρ p q ∂μ ∂μ
        ≤ ((2 * M + 1) * (1 + L) * η_u) * (Area + 1) :=
          mul_le_mul (by nlinarith) (by linarith)
            (integral_nonneg fun p ↦ integral_nonneg fun q ↦ hK_nn p q) (by positivity)
      _ = ε_tol / 4 := by
          dsimp [η_u]; field_simp [(by positivity : (2 * M + 1) * (1 + L) * (Area + 1) ≠ 0)]
  have hE2_le : ∫ p, C_ψ * (|w p.2 - w p.1| * Kρ p.1 p.2) ∂(μ.prod μ) ≤ ε_tol / 2 := by
    rw [integral_const_mul]
    have hsh := mollifier_shift_l1_error_le (T := T) (hR := hR) hδ_pos hM hwm hw_bd hw_int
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
            have hval := kruzkov_mollifier_integrand_diff_le hL hf (u' p.1 p.2) (v' q.1 q.2)
              (v' p.1 p.2) (ψ.dt p.1 p.2) (ψ.dx p.1 p.2)
            have hmid_err :
                |(kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                    ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) +
                  kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2) *
                    ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)) -
                 (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                  kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2) * ψ.dx p.1 p.2)| ≤
                2 * M * (1 + L) * η_u := by
              calc _ = |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                          (ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dt p.1 p.2) +
                        kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2) *
                          (ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dx p.1 p.2)| := by
                        ring_nf
                _ ≤ |kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2)| *
                      |ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dt p.1 p.2| +
                    |kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2)| *
                      |ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) - ψ.dx p.1 p.2| := by
                    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
                _ ≤ (2 * M) * η_u + (L * (2 * M)) * η_u := add_le_add
                      (mul_le_mul (hη_b_all p q) hdt_d (abs_nonneg _) (by positivity))
                      (mul_le_mul (hq_b_all p q) hdx_d (abs_nonneg _) (by positivity))
                _ = 2 * M * (1 + L) * η_u := by ring
            have hCψ_le : |ψ.dt p.1 p.2| + L * |ψ.dx p.1 p.2| ≤ C_ψ := by
              dsimp only [C_ψ]; linarith [hψdt_bd p hp_cl,
                mul_le_mul_of_nonneg_left (hψdx_bd p hp_cl) hL]
            have hw_eq : |w q - w p| = |v' q.1 q.2 - v' p.1 p.2| := by
              dsimp only [w]; rw [Set.indicator_of_mem hq, Set.indicator_of_mem hp]
            dsimp only [G4, diag]
            rw [← sub_mul, abs_mul, abs_of_nonneg (hK_nn p q)]
            have htri := abs_sub_le
              (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                  ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) +
                kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2) *
                  ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2))
              (kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2) * ψ.dx p.1 p.2)
              (kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                kruzkovEntropyFlux f (v' p.1 p.2) (u' p.1 p.2) * ψ.dx p.1 p.2)
            have hpt :
                |(kruzkovEntropy (v' q.1 q.2) (u' p.1 p.2) *
                    ψ.dt ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) +
                  kruzkovEntropyFlux f (v' q.1 q.2) (u' p.1 p.2) *
                    ψ.dx ((p.1 + q.1) / 2) ((p.2 + q.2) / 2)) -
                 (kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
                  kruzkovEntropyFlux f (v' p.1 p.2) (u' p.1 p.2) * ψ.dx p.1 p.2)| ≤
                2 * M * (1 + L) * η_u + C_ψ * |w q - w p| := by
              rw [hw_eq]; nlinarith [abs_nonneg (v' q.1 q.2 - v' p.1 p.2)]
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

/-- Exact `timeCutoff` derivative on all three regions when `0 < η` and `2 * η < t₁ - t₀`:
- `[t₀, t₀ + η]`: `-smoothRampDeriv η (t - t₀) ≥ 0`,
- `[t₁ - η, t₁]`: `smoothRampDeriv η (t - (t₁ - η)) ≤ 0`,
- elsewhere: `0`. -/
lemma hasDerivAt_timeCutoff_disjoint {η t₀ t₁ t : ℝ} (hη : 0 < η) (hsep : 2 * η < t₁ - t₀) :
    HasDerivAt (timeCutoff η t₀ t₁)
      (if t ∈ Icc t₀ (t₀ + η) then -smoothRampDeriv η (t - t₀)
       else if t ∈ Icc (t₁ - η) t₁ then smoothRampDeriv η (t - (t₁ - η))
       else 0) t := by
  have hd1 : HasDerivAt (fun s ↦ 1 - smoothRamp η (s - t₀)) (-smoothRampDeriv η (t - t₀)) t := by
    have hsub : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hc := (hasDerivAt_smoothRamp hη (t - t₀)).comp t hsub
    exact ((hasDerivAt_const t (1 : ℝ)).sub hc).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ smoothRamp η (s - (t₁ - η)))
      (smoothRampDeriv η (t - (t₁ - η))) t := by
    have hsub : HasDerivAt (fun s ↦ s - (t₁ - η)) 1 t := (hasDerivAt_id t).sub_const _
    have hc := (hasDerivAt_smoothRamp hη (t - (t₁ - η))).comp t hsub
    exact hc.congr_deriv (by ring)
  have hprod := hd1.mul hd2
  refine hprod.congr_deriv ?_
  by_cases hA : t ∈ Icc t₀ (t₀ + η)
  · simp only [hA, ↓reduceIte]
    have hsr2 : smoothRamp η (t - (t₁ - η)) = 1 := by
      simp [smoothRamp, show t - (t₁ - η) ≤ 0 by linarith [hA.2]]
    have hsd2 : smoothRampDeriv η (t - (t₁ - η)) = 0 := by
      simp [smoothRampDeriv, show t - (t₁ - η) ≤ 0 by linarith [hA.2]]
    rw [hsr2, hsd2]; ring
  · by_cases hB : t ∈ Icc (t₁ - η) t₁
    · simp only [hA, hB, ↓reduceIte]
      have hsr1 : smoothRamp η (t - t₀) = 0 := by
        simp [smoothRamp, show ¬ t - t₀ ≤ 0 by linarith [hB.1], show η ≤ t - t₀ by linarith [hB.1]]
      have hsd1 : smoothRampDeriv η (t - t₀) = 0 := by
        simp [smoothRampDeriv, show ¬ t - t₀ ≤ 0 by linarith [hB.1],
          show η ≤ t - t₀ by linarith [hB.1]]
      rw [hsr1, hsd1]; ring
    · simp only [hA, hB, ↓reduceIte]
      have hsd1 : smoothRampDeriv η (t - t₀) = 0 := by
        unfold smoothRampDeriv
        by_cases hle : t ≤ t₀
        · simp [show t - t₀ ≤ 0 by linarith]
        · push Not at hle
          have hgt : t₀ + η < t := by
            by_contra hc; push Not at hc; exact hA ⟨hle.le, hc⟩
          simp [show ¬ t - t₀ ≤ 0 by linarith, show η ≤ t - t₀ by linarith]
      have hsd2 : smoothRampDeriv η (t - (t₁ - η)) = 0 := by
        unfold smoothRampDeriv
        by_cases hle : t ≤ t₁ - η
        · simp [show t - (t₁ - η) ≤ 0 by linarith]
        · push Not at hle
          have hgt : t₁ < t := by
            by_contra hc; push Not at hc; exact hB ⟨hle.le, hc⟩
          simp [show ¬ t - (t₁ - η) ≤ 0 by linarith, show η ≤ t - (t₁ - η) by linarith]
      rw [hsd1, hsd2]; ring

/-- Lower bracket: `coneCutoff x₀ R L t₁ η t x = 1` inside `|x - x₀| ≤ R + L * (t₁ - t)`. -/
lemma coneCutoff_eq_one_inside' {x₀ R L t₁ η t x : ℝ}
    (hx : |x - x₀| ≤ R + L * (t₁ - t)) :
    coneCutoff x₀ R L t₁ η t x = 1 := by
  have hb := abs_le.mp hx
  unfold coneCutoff smoothRamp
  simp [show x - x₀ - R - L * (t₁ - t) ≤ 0 by linarith,
    show x₀ - x - R - L * (t₁ - t) ≤ 0 by linarith]

/-- Upper bracket: `coneCutoff x₀ R L t₁ η t x = 0` outside `R + L * (t₁ - t) + η ≤ |x - x₀|`. -/
lemma coneCutoff_eq_zero_outside' {x₀ R L t₁ η t x : ℝ} (hη : 0 < η)
    (hx : R + L * (t₁ - t) + η ≤ |x - x₀|) :
    coneCutoff x₀ R L t₁ η t x = 0 := by
  unfold coneCutoff
  rcases le_or_gt 0 (x - x₀) with hnn | hneg
  · rw [abs_of_nonneg hnn] at hx
    have : smoothRamp η (x - x₀ - R - L * (t₁ - t)) = 0 := by
      unfold smoothRamp
      simp [show ¬ x - x₀ - R - L * (t₁ - t) ≤ 0 by linarith,
        show η ≤ x - x₀ - R - L * (t₁ - t) by linarith]
    simp [this]
  · rw [abs_of_neg hneg] at hx
    have : smoothRamp η (x₀ - x - R - L * (t₁ - t)) = 0 := by
      unfold smoothRamp
      simp [show ¬ x₀ - x - R - L * (t₁ - t) ≤ 0 by linarith,
        show η ≤ x₀ - x - R - L * (t₁ - t) by linarith]
    simp [this]

lemma coneCutoff_nonneg' {η : ℝ} (hη : 0 < η) (x₀ R L t₁ t x : ℝ) :
    0 ≤ coneCutoff x₀ R L t₁ η t x :=
  mul_nonneg (smoothRamp_nonneg hη _) (smoothRamp_nonneg hη _)

lemma coneCutoff_le_one' {η : ℝ} (hη : 0 < η) (x₀ R L t₁ t x : ℝ) :
    coneCutoff x₀ R L t₁ η t x ≤ 1 := by
  unfold coneCutoff
  nlinarith [smoothRamp_le_one hη (x - x₀ - R - L * (t₁ - t)),
    smoothRamp_nonneg hη (x₀ - x - R - L * (t₁ - t)),
    smoothRamp_le_one hη (x₀ - x - R - L * (t₁ - t))]

/-- Exact pointwise flux-elimination inequality for `coneTimeTest` when `2 * η < t₁ - t₀`. -/
lemma coneTimeTest_pointwise_le' {f : ℝ → ℝ} {T L x₀ R t₀ t₁ η : ℝ}
    (ht0 : 0 ≤ t₀) (ht1 : t₁ ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L) (hη : 0 < η)
    (hsep : 2 * η < t₁ - t₀)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (t x u v : ℝ) :
    let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0 ht1 hR hL hη (by linarith)
    let α' := if t ∈ Icc t₀ (t₀ + η) then -smoothRampDeriv η (t - t₀)
              else if t ∈ Icc (t₁ - η) t₁ then smoothRampDeriv η (t - (t₁ - η))
              else 0
    kruzkovEntropy v u * ψ.dt t x + kruzkovEntropyFlux f v u * ψ.dx t x ≤
      α' * (|u - v| * coneCutoff x₀ R L t₁ η t x) := by
  intro ψ α'
  have hα := hasDerivAt_timeCutoff_disjoint (t₀ := t₀) (t₁ := t₁) (t := t) hη hsep
  have hβ := coneCutoff_cancels_flux (x₀ := x₀) (R := R) (t₁ := t₁) (t := t) (x := x) hL hη
  have hdt : ψ.dt t x = α' * coneCutoff x₀ R L t₁ η t x +
      timeCutoff η t₀ t₁ t *
        (L * smoothRampDeriv η (x - x₀ - R - L * (t₁ - t)) *
          smoothRamp η (x₀ - x - R - L * (t₁ - t)) +
         L * smoothRamp η (x - x₀ - R - L * (t₁ - t)) *
          smoothRampDeriv η (x₀ - x - R - L * (t₁ - t))) :=
    (hα.mul hβ.1).deriv
  have hdx : ψ.dx t x = timeCutoff η t₀ t₁ t *
      (smoothRampDeriv η (x - x₀ - R - L * (t₁ - t)) *
        smoothRamp η (x₀ - x - R - L * (t₁ - t)) -
       smoothRamp η (x - x₀ - R - L * (t₁ - t)) *
        smoothRampDeriv η (x₀ - x - R - L * (t₁ - t))) :=
    (hβ.2.1.const_mul (timeCutoff η t₀ t₁ t)).deriv
  have hflux := kruzkov_cone_flux_elimination (x₀ := x₀) (R := R) (t₁ := t₁) (t := t) (x := x)
    hL hη (hf u v) (timeCutoff_nonneg hη t₀ t₁ t)
  rw [hdt, hdx]
  unfold kruzkovEntropy at hflux ⊢
  linarith

/-- Spatial integral bracket for `|u - v| * coneCutoff` with exact `4 * M * η` strip error. -/
lemma coneCutoff_spatial_integral_bounds' {M x₀ R L t₀ t₁ η t : ℝ} {u v : ℝ → ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hη : 0 < η) (ht : t ∈ Icc t₀ t₁)
    (hbd : ∀ x : ℝ, |u x - v x| ≤ 2 * M)
    (hintβ : IntervalIntegrable (fun x ↦ |u x - v x| * coneCutoff x₀ R L t₁ η t x)
      volume (-(|x₀| + R + L * (t₁ - t₀) + η + 1)) (|x₀| + R + L * (t₁ - t₀) + η + 1)) :
    let w := R + L * (t₁ - t)
    let R_tot := |x₀| + R + L * (t₁ - t₀) + η + 1
    (∫ x in (x₀ - w)..(x₀ + w), |u x - v x| ≤
      ∫ x in (-R_tot)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x) ∧
    (∫ x in (-R_tot)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x ≤
      (∫ x in (x₀ - w)..(x₀ + w), |u x - v x|) + 4 * M * η) := by
  intro w R_tot
  have hw_nn : 0 ≤ w := by
    have : 0 ≤ L * (t₁ - t) := mul_nonneg hL (by linarith [ht.2])
    dsimp [w]; linarith
  have hw_le : w ≤ R + L * (t₁ - t₀) := by
    have : L * (t₁ - t) ≤ L * (t₁ - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL
    dsimp [w]; linarith
  have hlo_sub : -R_tot ≤ x₀ - w - η := by
    have : -x₀ ≤ |x₀| := neg_le_abs x₀; dsimp [R_tot]; linarith
  have hhi_sub : x₀ + w + η ≤ R_tot := by
    have : x₀ ≤ |x₀| := le_abs_self x₀; dsimp [R_tot]; linarith
  have hsub_i : ∀ a b : ℝ, -R_tot ≤ a → a ≤ b → b ≤ R_tot →
      IntervalIntegrable (fun x ↦ |u x - v x| * coneCutoff x₀ R L t₁ η t x) volume a b :=
    fun a b ha hab hb ↦ hintβ.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
      exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hzL : ∫ x in (-R_tot)..(x₀ - w - η), |u x - v x| * coneCutoff x₀ R L t₁ η t x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hlo_sub] at hx
    have h0 : coneCutoff x₀ R L t₁ η t x = 0 := coneCutoff_eq_zero_outside' hη <| by
      rw [abs_of_neg (by linarith [hx.2])]; dsimp [w] at hx ⊢; linarith [hx.2]
    simp [h0]
  have hzR : ∫ x in (x₀ + w + η)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hhi_sub] at hx
    have h0 : coneCutoff x₀ R L t₁ η t x = 0 := coneCutoff_eq_zero_outside' hη <| by
      rw [abs_of_nonneg (by linarith [hx.1])]; dsimp [w] at hx ⊢; linarith [hx.1]
    simp [h0]
  have hmid_eq : ∫ x in (x₀ - w)..(x₀ + w), |u x - v x| * coneCutoff x₀ R L t₁ η t x =
      ∫ x in (x₀ - w)..(x₀ + w), |u x - v x| := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [coneCutoff_eq_one_inside' (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩), mul_one]
  have hsplit : ∫ x in (-R_tot)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x =
      (∫ x in (x₀ - w - η)..(x₀ - w), |u x - v x| * coneCutoff x₀ R L t₁ η t x) +
      (∫ x in (x₀ - w)..(x₀ + w), |u x - v x|) +
      (∫ x in (x₀ + w)..(x₀ + w + η), |u x - v x| * coneCutoff x₀ R L t₁ η t x) := by
    have i1 := hsub_i (-R_tot) (x₀ - w - η) le_rfl hlo_sub (by linarith)
    have i2 := hsub_i (x₀ - w - η) (x₀ - w) hlo_sub (by linarith) (by linarith)
    have i3 := hsub_i (x₀ - w) (x₀ + w) (by linarith) (by linarith) (by linarith)
    have i4 := hsub_i (x₀ + w) (x₀ + w + η) (by linarith) (by linarith) hhi_sub
    have i5 := hsub_i (x₀ + w + η) R_tot (by linarith) hhi_sub le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (((i1.trans i2).trans i3).trans i4) i5,
      ← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
      ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      hzL, hzR, hmid_eq]
    ring
  have hstrip_nn : ∀ a b : ℝ, a ≤ b → -R_tot ≤ a → b ≤ R_tot →
      0 ≤ ∫ x in a..b, |u x - v x| * coneCutoff x₀ R L t₁ η t x := fun a b hab _ _ ↦
    intervalIntegral.integral_nonneg hab fun x _ ↦
      mul_nonneg (abs_nonneg _) (coneCutoff_nonneg' hη _ _ _ _ _ _)
  have hstrip_hi : ∀ a b : ℝ, a ≤ b → -R_tot ≤ a → b ≤ R_tot →
      ∫ x in a..b, |u x - v x| * coneCutoff x₀ R L t₁ η t x ≤ (2 * M) * (b - a) :=
    fun a b hab ha hb ↦ by
      calc ∫ x in a..b, |u x - v x| * coneCutoff x₀ R L t₁ η t x
          ≤ ∫ _x in a..b, (2 * M) :=
            intervalIntegral.integral_mono_on hab (hsub_i a b ha hab hb) intervalIntegrable_const
              fun x _ ↦ by
                have h1 := coneCutoff_le_one' hη x₀ R L t₁ t x
                have h2 := coneCutoff_nonneg' hη x₀ R L t₁ t x
                nlinarith [hbd x, abs_nonneg (u x - v x)]
        _ = (2 * M) * (b - a) := by simp; ring
  rw [hsplit]
  constructor
  · linarith [hstrip_nn (x₀ - w - η) (x₀ - w) (by linarith) hlo_sub (by linarith),
      hstrip_nn (x₀ + w) (x₀ + w + η) (by linarith) (by linarith) hhi_sub]
  · linarith [hstrip_hi (x₀ - w - η) (x₀ - w) (by linarith) hlo_sub (by linarith),
      hstrip_hi (x₀ + w) (x₀ + w + η) (by linarith) (by linarith) hhi_sub]

/-- Continuity of the backward-cone `L¹` distance `G(t) = ∫_{a(t)}^{b(t)} |u t x - v t x| dx` on
`[0, t₁]` derived directly from `C([0, T]; L¹_loc(ℝ))` continuity and slice a.e. `L^∞` bounds. -/
lemma continuousOn_cone_l1_of_l1loc {T M L x₀ R t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R) (ht1 : t₁ ≤ T)
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |u t x - u s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |v t x - v s x|) (𝓝[Icc 0 T] s) (𝓝 0)) :
    ContinuousOn (fun t ↦
      ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|) (Icc 0 t₁) := by
  by_cases ht1_nn : 0 ≤ t₁
  swap
  · exact fun t ht ↦ False.elim (by linarith [ht.1, ht.2])
  let a : ℝ → ℝ := fun t ↦ x₀ - R - L * (t₁ - t)
  let b : ℝ → ℝ := fun t ↦ x₀ + R + L * (t₁ - t)
  let K : ℝ := |x₀| + R + L * t₁ + 1
  have hK_nn : 0 ≤ K := by
    dsimp [K]; linarith [abs_nonneg x₀, mul_nonneg hL ht1_nn]
  have hI_int : ∀ t ∈ Icc (0 : ℝ) T, ∀ c d : ℝ,
      IntervalIntegrable (fun x ↦ |u t x - v t x|) volume c d := fun t ht c d ↦ by
    rw [intervalIntegrable_iff]
    have := isFiniteMeasure_uIoc c d
    refine Integrable.of_bound (((hu_slice t ht).sub (hv_slice t ht)).norm.restrict)
      (2 * M) ?_
    filter_upwards [ae_restrict_of_ae (hu_bd t ht), ae_restrict_of_ae (hv_bd t ht)] with x hux hvx
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hdiff_int : ∀ t s : ℝ, t ∈ Icc (0 : ℝ) T → s ∈ Icc (0 : ℝ) T → ∀ c d : ℝ,
      IntervalIntegrable (fun x ↦ |u t x - u s x|) volume c d ∧
      IntervalIntegrable (fun x ↦ |v t x - v s x|) volume c d := fun t s ht hs c d ↦ by
    have := isFiniteMeasure_uIoc c d
    refine ⟨?_, ?_⟩
    · rw [intervalIntegrable_iff]
      refine Integrable.of_bound (((hu_slice t ht).sub (hu_slice s hs)).norm.restrict)
        (2 * M) ?_
      filter_upwards [ae_restrict_of_ae (hu_bd t ht), ae_restrict_of_ae (hu_bd s hs)] with x h1 h2
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
    · rw [intervalIntegrable_iff]
      refine Integrable.of_bound (((hv_slice t ht).sub (hv_slice s hs)).norm.restrict)
        (2 * M) ?_
      filter_upwards [ae_restrict_of_ae (hv_bd t ht), ae_restrict_of_ae (hv_bd s hs)] with x h1 h2
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  intro s hs
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht1⟩
  have hsub : Icc (0 : ℝ) t₁ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht1
  have hlip_bd : ∀ t ∈ Icc (0 : ℝ) t₁,
      |(∫ x in a t..b t, |u t x - v t x|) - (∫ x in a s..b s, |u s x - v s x|)| ≤
        (∫ x in (-K)..K, |u t x - u s x|) + (∫ x in (-K)..K, |v t x - v s x|) +
          4 * M * L * |t - s| := fun t ht ↦ by
    have htT : t ∈ Icc (0 : ℝ) T := hsub ht
    have hat_le : a t ≤ b t := by
      have : 0 ≤ L * (t₁ - t) := mul_nonneg hL (by linarith [ht.2])
      dsimp [a, b]; linarith
    have has_le : a s ≤ b s := by
      have : 0 ≤ L * (t₁ - s) := mul_nonneg hL (by linarith [hs.2])
      dsimp [a, b]; linarith
    have ha_in : ∀ τ ∈ Icc (0 : ℝ) t₁, -K ≤ a τ ∧ a τ ≤ K := fun τ hτ ↦ by
      have h1 : 0 ≤ L * (t₁ - τ) := mul_nonneg hL (by linarith [hτ.2])
      have h2 : L * (t₁ - τ) ≤ L * t₁ := mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hL
      have hx1 : -x₀ ≤ |x₀| := neg_le_abs x₀
      have hx2 : x₀ ≤ |x₀| := le_abs_self x₀
      dsimp [a, K]; constructor <;> linarith
    have hb_in : ∀ τ ∈ Icc (0 : ℝ) t₁, -K ≤ b τ ∧ b τ ≤ K := fun τ hτ ↦ by
      have h1 : 0 ≤ L * (t₁ - τ) := mul_nonneg hL (by linarith [hτ.2])
      have h2 : L * (t₁ - τ) ≤ L * t₁ := mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hL
      have hx1 : -x₀ ≤ |x₀| := neg_le_abs x₀
      have hx2 : x₀ ≤ |x₀| := le_abs_self x₀
      dsimp [b, K]; constructor <;> linarith
    have htri1 : |(∫ x in a t..b t, |u t x - v t x|) - (∫ x in a s..b s, |u s x - v s x|)| ≤
        |(∫ x in a t..b t, |u t x - v t x|) - (∫ x in a t..b t, |u s x - v s x|)| +
        |(∫ x in a t..b t, |u s x - v s x|) - (∫ x in a s..b s, |u s x - v s x|)| :=
      abs_sub_le _ _ _
    have hpart1 :
        |(∫ x in a t..b t, |u t x - v t x|) - (∫ x in a t..b t, |u s x - v s x|)| ≤
          (∫ x in (-K)..K, |u t x - u s x|) + (∫ x in (-K)..K, |v t x - v s x|) := by
      have ⟨hiu, hiv⟩ := hdiff_int t s htT hsT (-K) K
      have hiu_ab : IntervalIntegrable (fun x ↦ |u t x - u s x|) volume (a t) (b t) :=
        hiu.mono_set (by
          rw [uIcc_of_le hat_le, uIcc_of_le (by linarith)]
          exact fun x hx ↦ ⟨(ha_in t ht).1.trans hx.1, hx.2.trans (hb_in t ht).2⟩)
      have hiv_ab : IntervalIntegrable (fun x ↦ |v t x - v s x|) volume (a t) (b t) :=
        hiv.mono_set (by
          rw [uIcc_of_le hat_le, uIcc_of_le (by linarith)]
          exact fun x hx ↦ ⟨(ha_in t ht).1.trans hx.1, hx.2.trans (hb_in t ht).2⟩)
      rw [← intervalIntegral.integral_sub (hI_int t htT _ _) (hI_int s hsT _ _)]
      calc |∫ x in a t..b t, (|u t x - v t x| - |u s x - v s x|)|
          ≤ ∫ x in a t..b t, |(|u t x - v t x| - |u s x - v s x|)| :=
            intervalIntegral.abs_integral_le_integral_abs hat_le
        _ ≤ ∫ x in a t..b t, (|u t x - u s x| + |v t x - v s x|) :=
            intervalIntegral.integral_mono_on hat_le
              ((hI_int t htT _ _).sub (hI_int s hsT _ _)).norm (hiu_ab.add hiv_ab) fun x _ ↦ by
                have hrev := abs_abs_sub_abs_le_abs_sub (u t x - v t x) (u s x - v s x)
                have hsub_eq : (u t x - v t x) - (u s x - v s x) =
                    (u t x - u s x) - (v t x - v s x) := by ring
                rw [hsub_eq] at hrev
                exact hrev.trans (abs_sub _ _)
        _ = (∫ x in a t..b t, |u t x - u s x|) + (∫ x in a t..b t, |v t x - v s x|) :=
            intervalIntegral.integral_add hiu_ab hiv_ab
        _ ≤ (∫ x in (-K)..K, |u t x - u s x|) + (∫ x in (-K)..K, |v t x - v s x|) := by
            have hmono : ∀ (g : ℝ → ℝ), (∀ x, 0 ≤ g x) →
                IntervalIntegrable g volume (-K) K →
                ∫ x in a t..b t, g x ≤ ∫ x in (-K)..K, g x := fun g hnn hi ↦ by
              have i1 : IntervalIntegrable g volume (-K) (a t) := hi.mono_set (by
                rw [uIcc_of_le (ha_in t ht).1, uIcc_of_le (by linarith)]
                exact fun x hx ↦ ⟨hx.1, hx.2.trans (ha_in t ht).2⟩)
              have i2 : IntervalIntegrable g volume (a t) (b t) := hi.mono_set (by
                rw [uIcc_of_le hat_le, uIcc_of_le (by linarith)]
                exact fun x hx ↦ ⟨(ha_in t ht).1.trans hx.1, hx.2.trans (hb_in t ht).2⟩)
              have i3 : IntervalIntegrable g volume (b t) K := hi.mono_set (by
                rw [uIcc_of_le (hb_in t ht).2, uIcc_of_le (by linarith)]
                exact fun x hx ↦ ⟨(hb_in t ht).1.trans hx.1, hx.2⟩)
              rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
                ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
              have hnn1 : 0 ≤ ∫ x in (-K)..(a t), g x :=
                intervalIntegral.integral_nonneg (ha_in t ht).1 (fun x _ ↦ hnn x)
              have hnn3 : 0 ≤ ∫ x in (b t)..K, g x :=
                intervalIntegral.integral_nonneg (hb_in t ht).2 (fun x _ ↦ hnn x)
              linarith
            exact add_le_add
              (hmono _ (fun _ ↦ abs_nonneg _) hiu) (hmono _ (fun _ ↦ abs_nonneg _) hiv)
    have hpart2 :
        |(∫ x in a t..b t, |u s x - v s x|) - (∫ x in a s..b s, |u s x - v s x|)| ≤
          4 * M * L * |t - s| := by
      have heq : (∫ x in a t..b t, |u s x - v s x|) - (∫ x in a s..b s, |u s x - v s x|) =
          (∫ x in a t..a s, |u s x - v s x|) + (∫ x in b s..b t, |u s x - v s x|) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hI_int s hsT (a t) (a s)) (hI_int s hsT (a s) (b s))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hI_int s hsT (a t) (b s)) (hI_int s hsT (b s) (b t))
        linarith
      have hseg_bd : ∀ c d : ℝ, |∫ x in c..d, (|u s x - v s x|)| ≤ 2 * M * |d - c| :=
        fun c d ↦ by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
          filter_upwards [hu_bd s hsT, hv_bd s hsT] with x hux hvx _
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith)
      rw [heq]
      calc |(∫ x in a t..a s, |u s x - v s x|) + (∫ x in b s..b t, |u s x - v s x|)|
          ≤ |∫ x in a t..a s, (|u s x - v s x|)| + |∫ x in b s..b t, (|u s x - v s x|)| :=
            abs_add_le _ _
        _ ≤ 2 * M * |a s - a t| + 2 * M * |b t - b s| :=
            add_le_add (hseg_bd (a t) (a s)) (hseg_bd (b s) (b t))
        _ = 4 * M * L * |t - s| := by
            have ha_d : |a s - a t| = L * |t - s| := by
              dsimp [a]; rw [show x₀ - R - L * (t₁ - s) - (x₀ - R - L * (t₁ - t)) =
                -(L * (t - s)) by ring, abs_neg, abs_mul, abs_of_nonneg hL]
            have hb_d : |b t - b s| = L * |t - s| := by
              dsimp [b]; rw [show x₀ + R + L * (t₁ - t) - (x₀ + R + L * (t₁ - s)) =
                -(L * (t - s)) by ring, abs_neg, abs_mul, abs_of_nonneg hL]
            rw [ha_d, hb_d]; ring
    linarith
  have hlim_rhs : Tendsto (fun t ↦
      (∫ x in (-K)..K, |u t x - u s x|) + (∫ x in (-K)..K, |v t x - v s x|) +
        4 * M * L * |t - s|) (𝓝[Icc 0 t₁] s) (𝓝 0) := by
    have h1 := (hu_cont s hsT (-K) K).mono_left (nhdsWithin_mono s hsub)
    have h2 := (hv_cont s hsT (-K) K).mono_left (nhdsWithin_mono s hsub)
    have h3 : Tendsto (fun t ↦ 4 * M * L * |t - s|) (𝓝[Icc 0 t₁] s) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ 4 * M * L * |t - s|) := by fun_prop
      simpa [sub_self, abs_zero, mul_zero] using
        (hc.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 t₁))
    simpa using (h1.add h2).add h3
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hlim_rhs) ε hε] with t ht hlt
  have hnn : 0 ≤ (∫ x in (-K)..K, |u t x - u s x|) + (∫ x in (-K)..K, |v t x - v s x|) +
      4 * M * L * |t - s| :=
    add_nonneg (add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _))
      (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hlip_bd t ht) hlt

/-- Convert slice-wise a.e. bounds into a joint product-measure a.e. bound using a measurable
representative. -/
lemma ae_prod_abs_le_of_slice {T M : ℝ} {w : ℝ → ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hw_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x : ℝ ∂volume, |w t x| ≤ M) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |w p.1 p.2| ≤ M := by
  let g : ℝ × ℝ → ℝ := hw_meas.mk (fun p : ℝ × ℝ ↦ w p.1 p.2)
  have hg_meas : Measurable g := hw_meas.stronglyMeasurable_mk.measurable
  have hg_ae : (fun p : ℝ × ℝ ↦ w p.1 p.2) =ᵐ[(volume.restrict (Ioc 0 T)).prod volume] g :=
    hw_meas.ae_eq_mk
  have hg_bd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |g p| ≤ M := by
    have hset : MeasurableSet {p : ℝ × ℝ | |g p| ≤ M} :=
      measurableSet_le (continuous_abs.measurable.comp hg_meas) measurable_const
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ ↦ |g p| ≤ M) hset]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ae_of_ae_prod hg_ae]
      with t ht hgt
    filter_upwards [hw_bd t (Ioc_subset_Icc_self ht), hgt] with x hbx hgx
    rwa [← hgx]
  filter_upwards [hg_bd, hg_ae] with p hbp hgp
  rwa [hgp]

/-- Strictly interior 1D Kružkov local `L¹`-contraction (`0 < a < b < T`, `0 ≤ R`). -/
lemma kruzkov_l1_contraction_interior
    {f : ℝ → ℝ} {T M L x₀ R a b : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hM : 0 ≤ M)
    (hu_bd_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |u p.1 p.2| ≤ M)
    (hv_bd_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), |v p.1 p.2| ≤ M)
    (hG_cont : ContinuousOn (fun t ↦
      ∫ x in (x₀ - R - L * (b - t))..(x₀ + R + L * (b - t)), |u t x - v t x|) (Icc a b))
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 < a) (hab : a < b) (hb : b < T)
    (hf : ∀ r s : ℝ, |f r - f s| ≤ L * |r - s|) :
    ∫ x in (x₀ - R)..(x₀ + R), |u b x - v b x| ≤
      ∫ x in (x₀ - R - L * (b - a))..(x₀ + R + L * (b - a)), |u a x - v a x| := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨u', hu'_meas, hu'_bd, hu'_ae⟩ := exists_measurable_bdd_ae_eq hM hu_meas hu_bd_prod
  obtain ⟨v', hv'_meas, hv'_bd, hv'_ae⟩ := exists_measurable_bdd_ae_eq hM hv_meas hv_bd_prod
  have hu' : IsKruzkovEntropySolution f T u' := isKruzkovEntropySolution_congr_ae hT hu hu'_ae
  have hv' : IsKruzkovEntropySolution f T v' := isKruzkovEntropySolution_congr_ae hT hv hv'_ae
  let G : ℝ → ℝ := fun t ↦
    ∫ x in (x₀ - R - L * (b - t))..(x₀ + R + L * (b - t)), |u t x - v t x|
  let G' : ℝ → ℝ := fun t ↦
    ∫ x in (x₀ - R - L * (b - t))..(x₀ + R + L * (b - t)), |u' t x - v' t x|
  have hG_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc 0 T)), G' t = G t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu'_ae, Measure.ae_ae_of_ae_prod hv'_ae]
      with t htu htv
    dsimp only [G, G']
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [htu, htv] with x hx1 hx2 _
    simp [hx1, hx2]
  have hflux_ineq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (b - η + s) ≤
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (a + s) + 4 * M * η) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (b - a) / 2)] with η ⟨hη, hηlt⟩
    have hsep : 2 * η < b - a := by linarith
    set ψ := coneTimeTest (T := T) a b x₀ R L η ha.le hb.le hR hL hη hab.le
    set δ₀ : ℝ := min a (T - b) / 2
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hT_big : 2 * δ₀ ≤ T := by
      dsimp [δ₀]; linarith [min_le_left a (T - b), min_le_right a (T - b)]
    have hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0 := fun t x ht ↦ by
      have hout : t ≤ a ∨ b ≤ t := by
        rcases ht with hl | hr
        · left; dsimp [δ₀] at hl; linarith [min_le_left a (T - b)]
        · right; dsimp [δ₀] at hr; linarith [min_le_right a (T - b)]
      simp [ψ, coneTimeTest, timeCutoff_eq_zero_of_outside hη hout]
    have hkat := kruzkov_kato_inequality_complete hu' hv' hu'_meas.aestronglyMeasurable
      hv'_meas.aestronglyMeasurable hM
      (Eventually.of_forall fun p ↦ hu'_bd p.1 p.2)
      (Eventually.of_forall fun p ↦ hv'_bd p.1 p.2)
      hL hf ψ coneTimeTest_nonneg hδ₀ hT_big ψ.hR_pos hψ_t ψ.supp_space
    have hkato : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x) := by
      have hext : ∫ t in (0 : ℝ)..T, ∫ x in (-(ψ.R + 3))..(ψ.R + 3),
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x) =
          ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x) := by
        refine intervalIntegral.integral_congr fun t _ ↦
          intervalIntegral_extend_of_zero ψ.hR_pos.le (by linarith) (fun x hx ↦ ?_)
            (intervalIntegrable_kato_slice hM hL hf hu'_meas hv'_meas hu'_bd hv'_bd ψ t _ _)
        have ⟨hdt0, hdx0⟩ := testFunction1D_derivs_zero_of_outside ψ t x hx
        rw [hdt0, hdx0]; ring
      rw [← hext]; exact hkat
    let α' : ℝ → ℝ := fun t ↦
      if t ∈ Icc a (a + η) then -smoothRampDeriv η (t - a)
      else if t ∈ Icc (b - η) b then smoothRampDeriv η (t - (b - η))
      else 0
    let F : ℝ → ℝ := fun t ↦ ∫ x in (-ψ.R)..ψ.R, |u' t x - v' t x| * coneCutoff x₀ R L b η t x
    have hbd' : ∀ t x : ℝ, |u' t x - v' t x| ≤ 2 * M := fun t x ↦
      (abs_sub _ _).trans (by linarith [hu'_bd t x, hv'_bd t x])
    have hα'_cont : Continuous α' :=
      ((contDiff_timeCutoff hη a b).continuous_deriv (by decide)).congr fun t ↦
        (hasDerivAt_timeCutoff_disjoint (t₀ := a) (t₁ := b) (t := t) hη hsep).deriv
    have hβ_cont : Continuous (fun p : ℝ × ℝ ↦ coneCutoff x₀ R L b η p.1 p.2) := by
      unfold coneCutoff
      exact ((contDiff_smoothRamp hη).continuous.comp (by fun_prop)).mul
        ((contDiff_smoothRamp hη).continuous.comp (by fun_prop))
    have hF_meas : Measurable F := by
      have hm_in : Measurable (fun p : ℝ × ℝ ↦
          |u' p.1 p.2 - v' p.1 p.2| * coneCutoff x₀ R L b η p.1 p.2) :=
        (measurable_abs_sub hu'_meas hv'_meas).mul hβ_cont.measurable
      have hF_eq : F = fun t ↦ ∫ x in Ioc (-ψ.R) ψ.R,
          |u' t x - v' t x| * coneCutoff x₀ R L b η t x :=
        funext fun t ↦ intervalIntegral.integral_of_le (by linarith [ψ.hR_pos])
      rw [hF_eq]
      exact hm_in.stronglyMeasurable.integral_prod_right.measurable
    have hF_bd : ∀ t : ℝ, |F t| ≤ 2 * M * (2 * ψ.R) := fun t ↦ by
      dsimp only [F]
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in (-ψ.R)..ψ.R, |u' t x - v' t x| * coneCutoff x₀ R L b η t x‖
          ≤ (2 * M) * |ψ.R - (-ψ.R)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_abs,
                abs_of_nonneg (coneCutoff_nonneg' hη _ _ _ _ _ _)]
              nlinarith [hbd' t x, coneCutoff_le_one' hη x₀ R L b t x,
                coneCutoff_nonneg' hη x₀ R L b t x, abs_nonneg (u' t x - v' t x)]
        _ = 2 * M * (2 * ψ.R) := by rw [show ψ.R - (-ψ.R) = 2 * ψ.R by ring,
            abs_of_nonneg (by linarith [ψ.hR_pos])]
    have hint_t_α : ∀ c d : ℝ, IntervalIntegrable (fun t ↦ α' t * F t) volume c d := fun c d ↦ by
      obtain ⟨Cα, hCα⟩ := isCompact_uIcc.exists_bound_of_continuousOn
        (hα'_cont.continuousOn (s := uIcc c d))
      refine intervalIntegrable_of_bdd (C := max Cα 0 * (2 * M * (2 * ψ.R)))
        (hα'_cont.measurable.mul hF_meas) fun t ht ↦ ?_
      rw [abs_mul]
      exact mul_le_mul
        (le_trans (by simpa [Real.norm_eq_abs] using hCα t (uIoc_subset_uIcc ht)) (le_max_left _ _))
        (hF_bd t) (abs_nonneg _) (le_max_right _ _)
    have hint_β : ∀ t : ℝ, IntervalIntegrable
        (fun x ↦ |u' t x - v' t x| * coneCutoff x₀ R L b η t x) volume (-ψ.R) ψ.R := fun t ↦
      intervalIntegrable_of_bdd (C := 2 * M)
        ((measurable_abs_sub (hu'_meas.comp (measurable_const.prodMk measurable_id))
            (hv'_meas.comp (measurable_const.prodMk measurable_id))).mul
          (hβ_cont.comp ((continuous_const (y := t)).prodMk continuous_id)).measurable)
        fun x _ ↦ by
          rw [abs_mul, abs_abs, abs_of_nonneg (coneCutoff_nonneg' hη _ _ _ _ _ _)]
          nlinarith [hbd' t x, coneCutoff_le_one' hη x₀ R L b t x,
            coneCutoff_nonneg' hη x₀ R L b t x, abs_nonneg (u' t x - v' t x)]
    have hint_t_kato : IntervalIntegrable (fun t ↦ ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x)) volume 0 T := by
      obtain ⟨B1, B2, _, _, hB1, hB2⟩ := testFunction1D_deriv_bounds ψ (-ψ.R) ψ.R
      have hm_in : Measurable (fun p : ℝ × ℝ ↦
          kruzkovEntropy (v' p.1 p.2) (u' p.1 p.2) * ψ.dt p.1 p.2 +
            kruzkovEntropyFlux f (v' p.1 p.2) (u' p.1 p.2) * ψ.dx p.1 p.2) :=
        ((measurable_abs_sub hu'_meas hv'_meas).mul ψ.continuous_dt.measurable).add
          ((measurable_kruzkovEntropyFlux_comp hL hf hv'_meas hu'_meas).mul
            ψ.continuous_dx.measurable)
      have hrew : (fun t : ℝ ↦ ∫ x in (-ψ.R)..ψ.R,
          (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
            kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x)) =
          fun t : ℝ ↦ ∫ x in Ioc (-ψ.R) ψ.R,
            (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
              kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x) :=
        funext fun t ↦ intervalIntegral.integral_of_le (by linarith [ψ.hR_pos])
      refine intervalIntegrable_of_bdd (C := (2 * M * B1 + L * (2 * M) * B2) * (2 * ψ.R))
        (by rw [hrew]; exact hm_in.stronglyMeasurable.integral_prod_right.measurable) fun t ht ↦ ?_
      rw [uIoc_of_le hT] at ht
      have ht_cl : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
      rw [← Real.norm_eq_abs]
      calc ‖∫ x in (-ψ.R)..ψ.R,
              (kruzkovEntropy (v' t x) (u' t x) * ψ.dt t x +
                kruzkovEntropyFlux f (v' t x) (u' t x) * ψ.dx t x)‖
          ≤ (2 * M * B1 + L * (2 * M) * B2) * |ψ.R - (-ψ.R)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
              rw [uIoc_of_le (by linarith [ψ.hR_pos])] at hx
              have hx_cl : x ∈ Icc (-ψ.R) ψ.R := Ioc_subset_Icc_self hx
              rw [Real.norm_eq_abs]
              have hηb : |kruzkovEntropy (v' t x) (u' t x)| ≤ 2 * M := by
                unfold kruzkovEntropy; rw [abs_abs]; exact hbd' t x
              have hqb : |kruzkovEntropyFlux f (v' t x) (u' t x)| ≤ L * (2 * M) :=
                (kruzkovEntropyFlux_abs_le hL (hf _ _)).trans
                  (mul_le_mul_of_nonneg_left (hbd' t x) hL)
              calc _ ≤ |kruzkovEntropy (v' t x) (u' t x)| * |ψ.dt t x| +
                      |kruzkovEntropyFlux f (v' t x) (u' t x)| * |ψ.dx t x| := by
                    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
                _ ≤ _ := add_le_add
                      (mul_le_mul hηb (hB1 t ht_cl x hx_cl) (abs_nonneg _) (by positivity))
                      (mul_le_mul hqb (hB2 t ht_cl x hx_cl) (abs_nonneg _) (by positivity))
        _ = (2 * M * B1 + L * (2 * M) * B2) * (2 * ψ.R) := by
            rw [show ψ.R - (-ψ.R) = 2 * ψ.R by ring, abs_of_nonneg (by linarith [ψ.hR_pos])]
    have hstep1 : 0 ≤ ∫ t in (0 : ℝ)..T, α' t * F t := by
      refine hkato.trans ?_
      refine intervalIntegral.integral_mono_on hT hint_t_kato (hint_t_α 0 T) fun t _ ↦ ?_
      have hle := intervalIntegral.integral_mono_on (by linarith [ψ.hR_pos])
        (intervalIntegrable_kato_slice hM hL hf hu'_meas hv'_meas hu'_bd hv'_bd ψ t (-ψ.R) ψ.R)
        ((hint_β t).const_mul (α' t)) fun x _ ↦
          coneTimeTest_pointwise_le' ha.le hb.le hR hL hη hsep hf t x (u' t x) (v' t x)
      simpa [F, intervalIntegral.integral_const_mul] using hle
    have hsplit : ∫ t in (0 : ℝ)..T, α' t * F t =
        (∫ t in a..(a + η), (-smoothRampDeriv η (t - a)) * F t) -
        (∫ t in (b - η)..b, (-smoothRampDeriv η (t - (b - η))) * F t) := by
      have i1 := hint_t_α 0 a
      have i2 := hint_t_α a (a + η)
      have i3 := hint_t_α (a + η) (b - η)
      have i4 := hint_t_α (b - η) b
      have i5 := hint_t_α b T
      have hz1 : ∫ t in (0 : ℝ)..a, α' t * F t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ha.le] at ht
        by_cases h0 : t = a
        · subst h0; dsimp only [α']; rw [ite_eq_left ⟨le_rfl, by linarith⟩]; simp [smoothRampDeriv]
        · dsimp only [α']
          rw [ite_eq_right (fun h ↦ h0 (le_antisymm ht.2 h.1)),
            ite_eq_right (fun h ↦ by linarith [h.1, ht.2]), zero_mul]
      have hz3 : ∫ t in (a + η)..(b - η), α' t * F t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le (by linarith)] at ht
        by_cases h0 : t = a + η
        · subst h0; dsimp only [α']; rw [ite_eq_left ⟨by linarith, le_rfl⟩]
          simp [smoothRampDeriv, not_le.mpr hη]
        · by_cases h1 : t = b - η
          · subst h1; dsimp only [α']
            rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨le_rfl, by linarith⟩]
            simp [smoothRampDeriv]
          · dsimp only [α']
            rw [ite_eq_right (fun h ↦ h0 (le_antisymm h.2 ht.1)),
              ite_eq_right (fun h ↦ h1 (le_antisymm ht.2 h.1)), zero_mul]
      have hz5 : ∫ t in b..T, α' t * F t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hb.le] at ht
        by_cases h1 : t = b
        · subst h1; dsimp only [α']
          rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨by linarith, le_rfl⟩]
          simp [smoothRampDeriv, not_le.mpr hη]
        · dsimp only [α']
          rw [ite_eq_right (fun h ↦ by linarith [h.2, ht.1]),
            ite_eq_right (fun h ↦ h1 (le_antisymm h.2 ht.1)), zero_mul]
      have he2 : ∫ t in a..(a + η), α' t * F t =
          ∫ t in a..(a + η), (-smoothRampDeriv η (t - a)) * F t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; dsimp only [α']; rw [ite_eq_left ht]
      have he4 : ∫ t in (b - η)..b, α' t * F t =
          -(∫ t in (b - η)..b, (-smoothRampDeriv η (t - (b - η))) * F t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith)] at ht
        have hnot : ¬ t ∈ Icc a (a + η) := fun h ↦ by linarith [h.2, ht.1]
        dsimp only [α']; rw [ite_eq_right hnot, ite_eq_left ht]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals (((i1.trans i2).trans i3).trans i4) i5,
        ← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
        ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
        hz1, hz3, hz5, he2, he4]
      ring
    rw [hsplit] at hstep1
    have hshift0 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (a + s) =
        ∫ t in a..(a + η), (-smoothRampDeriv η (t - a)) * F t := by
      have := intervalIntegral.integral_comp_add_left
        (fun t ↦ (-smoothRampDeriv η (t - a)) * F t) a (a := 0) (b := η)
      simpa [add_zero] using this
    have hshift1 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (b - η + s) =
        ∫ t in (b - η)..b, (-smoothRampDeriv η (t - (b - η))) * F t := by
      have := intervalIntegral.integral_comp_add_left
        (fun t ↦ (-smoothRampDeriv η (t - (b - η))) * F t) (b - η) (a := 0) (b := η)
      simpa [sub_add_cancel] using this
    have hwt_eq : EqOn (fun s ↦ -smoothRampDeriv η s)
        (fun s ↦ 6 * s * (η - s) / η ^ 3) (uIcc 0 η) := by
      intro s hs; rw [uIcc_of_le hη.le] at hs; unfold smoothRampDeriv
      by_cases h0 : s = 0
      · subst h0; simp
      · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
        by_cases h1 : s = η
        · subst h1; simp [not_le.mpr hη]
        · have hlt : s < η := lt_of_le_of_ne hs.2 h1
          simp only [not_le.mpr hp, not_le.mpr hlt, ↓reduceIte]; ring
    have hwt_cont : ContinuousOn (fun s ↦ -smoothRampDeriv η s) (Icc 0 η) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3).continuousOn).congr
        fun s hs ↦ hwt_eq (by rw [uIcc_of_le hη.le]; exact hs)
    have hG_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G (a + s) + 4 * M * η))
        volume 0 η := by
      have hc : ContinuousOn (fun s : ℝ ↦ (-smoothRampDeriv η s) * (G (a + s) + 4 * M * η))
          (Icc 0 η) :=
        hwt_cont.mul ((hG_cont.comp (by fun_prop : Continuous fun s ↦ a + s).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).add continuousOn_const)
      exact hc.intervalIntegrable_of_Icc hη.le
    have hG_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G (b - η + s))
        volume 0 η := by
      have hc : ContinuousOn (fun s : ℝ ↦ (-smoothRampDeriv η s) * G (b - η + s)) (Icc 0 η) :=
        hwt_cont.mul (hG_cont.comp (by fun_prop : Continuous fun s ↦ b - η + s).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact hc.intervalIntegrable_of_Icc hη.le
    have hF_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * F (a + s)) volume 0 η := by
      have h' : IntervalIntegrable (fun s ↦ α' (a + s) * F (a + s)) volume 0 η := by
        have h := (hint_t_α a (a + η)).comp_add_left a
        rw [show a - a = 0 by ring, show a + η - a = η by ring] at h
        exact h
      refine h'.congr fun s hs ↦ ?_
      rw [uIoc_of_le hη.le] at hs
      dsimp only [α']; rw [ite_eq_left ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        add_sub_cancel_left]
    have hF_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * F (b - η + s))
        volume 0 η := by
      have h' : IntervalIntegrable (fun s ↦ -(α' (b - η + s) * F (b - η + s))) volume 0 η := by
        have h := (hint_t_α (b - η) b).comp_add_left (b - η)
        rw [show b - η - (b - η) = 0 by ring, show b - (b - η) = η by ring] at h
        exact h.neg
      refine h'.congr fun s hs ↦ ?_
      rw [uIoc_of_le hη.le] at hs
      have hnot : ¬ b - η + s ∈ Icc a (a + η) := fun hm ↦ by linarith [hm.2, hs.1]
      dsimp only [α']; rw [ite_eq_right hnot,
        ite_eq_left ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel_left]; ring
    have hG'_eq0 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G' (a + s) + 4 * M * η) =
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (a + s) + 4 * M * η) := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) a
      have hae_s : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 η)), G' (a + s) = G (a + s) := by
        have hsub : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc a (a + η))), G' t = G t :=
          ae_mono (Measure.restrict_mono
            (Ioc_subset_Ioc (by linarith) (by linarith)) le_rfl) hG_ae
        rw [ae_restrict_iff' measurableSet_Ioc] at hsub ⊢
        filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with s hs hs_mem
        exact hs ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      rw [intervalIntegral.integral_of_le hη.le, intervalIntegral.integral_of_le hη.le]
      refine integral_congr_ae ?_
      filter_upwards [hae_s] with s hs
      rw [hs]
    have hG'_eq1 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G' (b - η + s) =
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (b - η + s) := by
      have hmp := measurePreserving_add_left (volume : Measure ℝ) (b - η)
      have hae_s : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 η)), G' (b - η + s) = G (b - η + s) := by
        have hsub : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (b - η) b)), G' t = G t :=
          ae_mono (Measure.restrict_mono
            (Ioc_subset_Ioc (by linarith) (by linarith)) le_rfl) hG_ae
        rw [ae_restrict_iff' measurableSet_Ioc] at hsub ⊢
        filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with s hs hs_mem
        exact hs ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      rw [intervalIntegral.integral_of_le hη.le, intervalIntegral.integral_of_le hη.le]
      refine integral_congr_ae ?_
      filter_upwards [hae_s] with s hs
      rw [hs]
    have hG'_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G' (a + s) + 4 * M * η))
        volume 0 η := by
      refine hG_i0.congr_ae ?_
      have hmp := measurePreserving_add_left (volume : Measure ℝ) a
      have hsub : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc a (a + η))), G' t = G t :=
        ae_mono (Measure.restrict_mono
          (Ioc_subset_Ioc (by linarith) (by linarith)) le_rfl) hG_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hsub
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with s hs hs_mem
      rw [uIoc_of_le hη.le] at hs_mem
      rw [hs ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩]
    have hG'_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G' (b - η + s))
        volume 0 η := by
      refine hG_i1.congr_ae ?_
      have hmp := measurePreserving_add_left (volume : Measure ℝ) (b - η)
      have hsub : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (b - η) b)), G' t = G t :=
        ae_mono (Measure.restrict_mono
          (Ioc_subset_Ioc (by linarith) (by linarith)) le_rfl) hG_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hsub
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hmp.quasiMeasurePreserving.ae hsub] with s hs hs_mem
      rw [uIoc_of_le hη.le] at hs_mem
      rw [hs ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩]
    have hlo_cmp : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G' (b - η + s) ≤
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (b - η + s) :=
      intervalIntegral.integral_mono_on hη.le hG'_i1 hF_i1 fun s hs ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr (smoothRampDeriv_nonpos hη s))
        have hb' := (coneCutoff_spatial_integral_bounds' (x₀ := x₀) (R := R) (L := L)
          (t₀ := a) (t₁ := b) (η := η) (t := b - η + s) hL hR hη
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbd' _) (hint_β _)).1
        have hG_eq : G' (b - η + s) =
            ∫ x in (x₀ - (R + L * (b - (b - η + s))))..(x₀ + (R + L * (b - (b - η + s)))),
              |u' (b - η + s) x - v' (b - η + s) x| := by
          dsimp only [G']; congr 1 <;> ring
        rw [hG_eq]; exact hb'
    have hhi_cmp : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (a + s) ≤
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G' (a + s) + 4 * M * η) :=
      intervalIntegral.integral_mono_on hη.le hF_i0 hG'_i0 fun s hs ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr (smoothRampDeriv_nonpos hη s))
        have hb' := (coneCutoff_spatial_integral_bounds' (x₀ := x₀) (R := R) (L := L)
          (t₀ := a) (t₁ := b) (η := η) (t := a + s) hL hR hη
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbd' _) (hint_β _)).2
        have hG_eq : G' (a + s) =
            ∫ x in (x₀ - (R + L * (b - (a + s))))..(x₀ + (R + L * (b - (a + s)))),
              |u' (a + s) x - v' (a + s) x| := by
          dsimp only [G']; congr 1 <;> ring
        rw [hG_eq]; exact hb'
    linarith
  have hcontr : G b ≤ G a := by
    by_contra hgt; push Not at hgt
    set ε : ℝ := (G b - G a) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hc_a : ContinuousWithinAt G (Icc a b) a := hG_cont a ⟨le_rfl, hab.le⟩
    have hc_b : ContinuousWithinAt G (Icc a b) b := hG_cont b ⟨hab.le, le_rfl⟩
    obtain ⟨δ₀, hδ₀, hbd₀⟩ :=
      Metric.continuousWithinAt_iff.mp hc_a ε hε
    obtain ⟨δ₁, hδ₁, hbd₁⟩ :=
      Metric.continuousWithinAt_iff.mp hc_b ε hε
    set δM : ℝ := ε / (4 * M + 1)
    have hδM : 0 < δM := by positivity
    obtain ⟨η, hη_ineq, hηp, hηlt⟩ :=
      (hflux_ineq.and (Ioo_mem_nhdsGT (lt_min (lt_min (lt_min hδ₀ hδ₁) hδM)
        (by linarith : 0 < (b - a) / 2)))).exists
    have hηδ₀ : η < δ₀ :=
      lt_of_lt_of_le hηlt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hηδ₁ : η < δ₁ :=
      lt_of_lt_of_le hηlt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hηM : 4 * M * η ≤ ε := by
      have h1 : η < ε / (4 * M + 1) :=
        lt_of_lt_of_le hηlt ((min_le_left _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 4 * M + 1)
      have h3 : (4 * M + 1) * (ε / (4 * M + 1)) = ε := by
        field_simp [(by positivity : 4 * M + 1 ≠ 0)]
      nlinarith
    have hηba : η < (b - a) / 2 := lt_of_lt_of_le hηlt (min_le_right _ _)
    have hwt_eq : EqOn (fun s ↦ -smoothRampDeriv η s)
        (fun s ↦ 6 * s * (η - s) / η ^ 3) (uIcc 0 η) := by
      intro s hs; rw [uIcc_of_le hηp.le] at hs; unfold smoothRampDeriv
      by_cases h0 : s = 0
      · subst h0; simp
      · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
        by_cases h1 : s = η
        · subst h1; simp [not_le.mpr hηp]
        · have hlt : s < η := lt_of_le_of_ne hs.2 h1
          simp only [not_le.mpr hp, not_le.mpr hlt, ↓reduceIte]; ring
    have hwt_cont : ContinuousOn (fun s ↦ -smoothRampDeriv η s) (Icc 0 η) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3).continuousOn).congr
        fun s hs ↦ hwt_eq (by rw [uIcc_of_le hηp.le]; exact hs)
    have hwt_int : IntervalIntegrable (fun s ↦ -smoothRampDeriv η s) volume 0 η :=
      hwt_cont.intervalIntegrable_of_Icc hηp.le
    have hG_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G (a + s) + 4 * M * η))
        volume 0 η :=
      (hwt_cont.mul ((hG_cont.comp (by fun_prop : Continuous fun s ↦ a + s).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).add continuousOn_const)
      ).intervalIntegrable_of_Icc hηp.le
    have hG_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G (b - η + s))
        volume 0 η :=
      (hwt_cont.mul (hG_cont.comp (by fun_prop : Continuous fun s ↦ b - η + s).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)).intervalIntegrable_of_Icc hηp.le
    have hlo : G b - ε ≤ ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (b - η + s) := by
      have hc : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G b - ε) = G b - ε := by
        rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hηp.le (hwt_int.mul_const _) hG_i1 fun s hs ↦ ?_
      have hd : |b - η + s - b| < δ₁ := by
        rw [show b - η + s - b = -(η - s) by ring, abs_neg, abs_of_nonneg (by linarith [hs.2])]
        linarith [hs.1, hηδ₁]
      have hmem : b - η + s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := hbd₁ hmem (by simpa [Real.dist_eq] using hd)
      rw [Real.dist_eq, abs_lt] at this
      exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s))
    have hhi : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (a + s) + 4 * M * η) ≤
        G a + 2 * ε := by
      have hc : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G a + 2 * ε) = G a + 2 * ε := by
        rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hηp.le hG_i0 (hwt_int.mul_const _) fun s hs ↦ ?_
      have hd : |a + s - a| < δ₀ := by
        rw [show a + s - a = s by ring, abs_of_nonneg hs.1]; linarith [hs.2, hηδ₀]
      have hmem : a + s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have := hbd₀ hmem (by simpa [Real.dist_eq] using hd)
      rw [Real.dist_eq, abs_lt] at this
      exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s))
    dsimp only [ε] at hlo hhi; linarith
  simpa [G] using hcontr

/-- **Complete Unconditional 1D Kružkov (1970) Local `L¹`-Contraction & Uniqueness**
([kruzkov1970]):
for any `L`-Lipschitz flux `f : ℝ → ℝ`, any two bounded measurable Kružkov entropy solutions
`u, v ∈ L^∞((0, T) × ℝ) ∩ C([0, T]; L¹_loc(ℝ))`, and any `0 ≤ t₀ ≤ t₁ ≤ T`, `0 ≤ R`, `x₀ : ℝ`:
- **Zero `hkato`, zero `hflux_drop`, zero `hG_cont`, zero `hint_*`, zero `hslice_*`,
  zero `hjoint*`, zero vacuous conjuncts.**
Derives:
1. `∫_{x₀ - R}^{x₀ + R} |u(t₁, x) - v(t₁, x)| dx ≤
    ∫_{x₀ - R - L(t₁ - t₀)}^{x₀ + R + L(t₁ - t₀)} |u(t₀, x) - v(t₀, x)| dx`, AND
2. `u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁` whenever `u t₀ =ᵐ v t₀` on the
   backward characteristic cone! -/
@[main_result, cite kruzkov1970 "Theorem 1 (1D autonomous)" (relation := specializes)]
theorem kruzkov_l1_contraction_and_uniqueness_complete
    {f : ℝ → ℝ} {T M L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hu_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) volume)
    (hv_slice : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) volume)
    (hM : 0 ≤ M)
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ ∂volume, |v t x| ≤ M)
    (hu_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |u t x - u s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hv_cont : ∀ s ∈ Icc 0 T, ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |v t x - v s x|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 ≤ t₀) (ht01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 →
      u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) := by
  have hG_cont : ContinuousOn (fun t ↦
      ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|) (Icc 0 t₁) :=
    continuousOn_cone_l1_of_l1loc hM hL hR ht1 hu_slice hv_slice hu_bd hv_bd hu_cont hv_cont
  let G : ℝ → ℝ := fun t ↦
    ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|
  have hu_bd_prod := ae_prod_abs_le_of_slice hu_meas hu_bd
  have hv_bd_prod := ae_prod_abs_le_of_slice hv_meas hv_bd
  have hcontr : G t₁ ≤ G t₀ := by
    by_cases heq : t₀ = t₁
    · subst heq; exact le_rfl
    · have ht01_lt : t₀ < t₁ := lt_of_le_of_ne ht01 heq
      let aseq : ℕ → ℝ := fun n ↦ t₀ + (t₁ - t₀) / ((n : ℝ) + 4)
      let bseq : ℕ → ℝ := fun n ↦ t₁ - (t₁ - t₀) / ((n : ℝ) + 4)
      have hstep : ∀ n : ℕ, G (bseq n) ≤ G (aseq n) := fun n ↦ by
        have hd_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 4) := by positivity
        have hd_lt : (t₁ - t₀) / ((n : ℝ) + 4) < (t₁ - t₀) / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        have ha_pos : 0 < aseq n := by dsimp [aseq]; linarith
        have hab_lt : aseq n < bseq n := by dsimp [aseq, bseq]; linarith
        have hb_lt : bseq n < t₁ := by dsimp [bseq]; linarith
        have hb_T : bseq n < T := lt_of_lt_of_le hb_lt ht1
        have hR'_nn : 0 ≤ R + L * (t₁ - bseq n) :=
          add_nonneg hR (mul_nonneg hL (by linarith))
        have hG'_cont : ContinuousOn (fun t ↦
            ∫ x in (x₀ - (R + L * (t₁ - bseq n)) - L * (bseq n - t))..
                   (x₀ + (R + L * (t₁ - bseq n)) + L * (bseq n - t)),
              |u t x - v t x|) (Icc (aseq n) (bseq n)) :=
          (continuousOn_cone_l1_of_l1loc (x₀ := x₀) (R := R + L * (t₁ - bseq n)) (t₁ := bseq n)
            hM hL hR'_nn hb_T.le hu_slice hv_slice hu_bd hv_bd hu_cont hv_cont).mono
            fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
        have hres := kruzkov_l1_contraction_interior (x₀ := x₀) (R := R + L * (t₁ - bseq n))
          hu hv hu_meas hv_meas hM hu_bd_prod hv_bd_prod hG'_cont hL hR'_nn ha_pos hab_lt hb_T hf
        have hL_eq : (∫ x in (x₀ - (R + L * (t₁ - bseq n)))..(x₀ + (R + L * (t₁ - bseq n))),
            |u (bseq n) x - v (bseq n) x|) = G (bseq n) := by
          dsimp only [G]; congr 1 <;> ring
        have hR_eq : (∫ x in (x₀ - (R + L * (t₁ - bseq n)) - L * (bseq n - aseq n))..
            (x₀ + (R + L * (t₁ - bseq n)) + L * (bseq n - aseq n)),
            |u (aseq n) x - v (aseq n) x|) = G (aseq n) := by
          dsimp only [G]; congr 1 <;> ring
        rw [hL_eq, hR_eq] at hres
        exact hres
      have hdiv0 : Tendsto (fun n : ℕ ↦ (t₁ - t₀) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using hinv.const_mul (t₁ - t₀)
      have ha_t : Tendsto aseq atTop (𝓝[Icc 0 t₁] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [aseq] using hdiv0.const_add t₀)
          (Eventually.of_forall fun n ↦ by
            have hd_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 4) := by positivity
            have hd_le : (t₁ - t₀) / ((n : ℝ) + 4) ≤ t₁ - t₀ :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by dsimp [aseq]; linarith, by dsimp [aseq]; linarith⟩)
      have hb_t : Tendsto bseq atTop (𝓝[Icc 0 t₁] t₁) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [bseq] using hdiv0.const_sub t₁)
          (Eventually.of_forall fun n ↦ by
            have hd_pos : 0 < (t₁ - t₀) / ((n : ℝ) + 4) := by positivity
            have hd_le : (t₁ - t₀) / ((n : ℝ) + 4) ≤ t₁ - t₀ :=
              div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact ⟨by dsimp [bseq]; linarith, by dsimp [bseq]; linarith⟩)
      exact le_of_tendsto_of_tendsto
        ((hG_cont t₁ ⟨by linarith, le_rfl⟩).tendsto.comp hb_t)
        ((hG_cont t₀ ⟨ht0, ht01⟩).tendsto.comp ha_t)
        (Eventually.of_forall hstep)
  have hcontr' : ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| := by
    simpa [G] using hcontr
  refine ⟨hcontr', fun hinit ↦ ?_⟩
  have hint_t1 : IntervalIntegrable (fun x ↦ |u t₁ x - v t₁ x|) volume (x₀ - R) (x₀ + R) := by
    rw [intervalIntegrable_iff]
    have := isFiniteMeasure_uIoc (x₀ - R) (x₀ + R)
    have ht1T : t₁ ∈ Icc (0 : ℝ) T := ⟨by linarith, ht1⟩
    refine Integrable.of_bound (((hu_slice t₁ ht1T).sub (hv_slice t₁ ht1T)).norm.restrict)
      (2 * M) ?_
    filter_upwards [ae_restrict_of_ae (hu_bd t₁ ht1T), ae_restrict_of_ae (hv_bd t₁ ht1T)]
      with x h1 h2
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)
  exact kruzkov_local_uniqueness_ae hR hcontr' hint_t1 hinit

end CompleteKatoAndUniqueness

end OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
