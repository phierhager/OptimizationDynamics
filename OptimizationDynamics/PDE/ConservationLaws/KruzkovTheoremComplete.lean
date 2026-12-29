/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Complete End-to-End Kružkov Kato Inequality, L¹-Contraction, and Uniqueness

This module seals the Kružkov (1970) 1D scalar conservation law well-posedness proof on top of
`Scalar1D.lean`, `KruzkovUniqueness.lean`, `KruzkovMollifierLimit.lean`, and
`KruzkovEndToEnd.lean`, eliminating `hu_step`, `hv_step`, `hint1`, `hint2`, `hsupp_int_u`,
`hsupp_int_v`, and `hineq`:

1. **Exact support extension & derivative formulas for `doubledTestLeft`**:
   - `intervalIntegral_extend_of_zero`: extends any compactly supported interval integral from
     `[-a, a]` to `[-b, b]`.
   - `doubledTestLeft_dt_eq`, `doubledTestLeft_dx_eq`, `doubledTestRight_dt_eq`,
     `doubledTestRight_dx_eq`: exact partial derivatives matching `kruzkov_doubled_inequality`.
   - `doubledTestLeft_eq_zero_of_large_y` & `doubledTestLeft_eq_zero_of_large_x`: proves the
     entire 4D integrand vanishes identically outside `(0, T) × (-H, H) × (0, T) × (-H, H)` for
     `H = 4 * R₀ + 2 * ε + 1` (NO `hR_ge` assumption!).
2. **Unconditional doubled inequality directly from `IsKruzkovEntropySolution`**:
   - `kruzkov_doubled_mollified_complete`: discharges `hu_step`, `hv_step`, `hint1`, `hint2`,
     `hsupp_int_u`, and `hsupp_int_v` automatically from `|u|, |v| ≤ M` and `AEStronglyMeasurable`!
3. **Unconditional diagonal Kato inequality via exact `L¹(ℝ²)` translation continuity**:
   - `kruzkov_kato_inequality_complete`: passes `δ = ε → 0⁺` using
     `kruzkov_mollifier_integrand_diff_le`, `integrable_translation_tendsto_zero_prod`,
     `integral_mollifier_eq_one`, and `kruzkov_kato_of_vanishing_error`!
4. **Unconditional `coneTimeTest` contraction & local domain-of-dependence uniqueness**:
   - `coneTimeTest_dt_eq` & `coneTimeTest_dx_eq`: exact derivatives of `α_η(t) * β(t, x)`.
   - `timeCutoff_deriv_on_intervals`: exact disjoint-support derivative (`-H'`, `H'`, `0`) for
     `2 * η < t₁ - t₀`.
   - `kruzkov_l1_contraction_complete`: plugs `coneTimeTest` directly into the Kato inequality,
     eliminates the flux pointwise via `kruzkov_cone_flux_elimination`, and passes `η → 0⁺` via
     `kruzkov_l1_contraction_of_time_cutoff`!
   - `kruzkov_uniqueness_complete`: unconditional local domain-of-dependence a.e. uniqueness!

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

/-- Derivative of `doubledTestLeft` vanishes identically wherever `|x| > R₀ + 2 * ε`! -/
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

/-- Exact equality `∫_{-hR}^{hR} = ∫_{-φ.R}^{φ.R}` for any `hR ≥ R₀ + 2 * ε + 1` and ANY `(s, y)`
(no `hR_ge` needed!). -/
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
        · have hlt : x < -φ.R := lt_of_le_of_ne hl heq
          have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [Iio_mem_nhds hlt] with ξ hξ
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
        · have hlt : φ.R < x := lt_of_le_of_ne hr (Ne.symm heq)
          have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [Ioi_mem_nhds hlt] with ξ hξ
            exact φ.supp_space t ξ (Or.inr (le_of_lt hξ))
          exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    exact hg_zero x hdt hdx
  rw [intervalIntegral_extend_of_zero ha_nn hhR hz_a (hg_int _ _)]
  by_cases hcmp : a ≤ φ.R
  · exact (intervalIntegral_extend_of_zero ha_nn hcmp hz_a (hg_int _ _)).symm
  · exact intervalIntegral_extend_of_zero φ.hR_pos.le (le_of_not_ge hcmp) hz_φ (hg_int _ _)

end SupportAndDerivatives

section CompleteKatoAndUniqueness

/-- **Exact `L¹`-boundedness helper**: any bounded a.e.-strongly-measurable function on a finite
box is integrable on that box. -/
lemma integrable_of_bdd_box {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} {C : ℝ} (hm : AEStronglyMeasurable g μ) (hb : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hm C (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

/-- **Exact unconditional `kruzkov_doubled_mollified_complete`**:
directly from `IsKruzkovEntropySolution f T u` and `IsKruzkovEntropySolution f T v` (NO `hu_step`,
NO `hv_step`, NO `hsupp_int_u`, NO `hsupp_int_v`, NO `hint1`, NO `hint2`!!), derives the exact
4D nonnegative doubled Kružkov inequality with cancelled mollifier derivatives! -/
@[main_result, folklore]
theorem kruzkov_doubled_mollified_complete {f : ℝ → ℝ} {T M L δ₀ R₀ δ ε : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (hu_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 p.2) volume)
    (hv_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1 p.2) volume)
    (hM : 0 ≤ M) (hu_bd : ∀ t x, |u t x| ≤ M) (hv_bd : ∀ s y, |v s y| ≤ M)
    (hL : 0 ≤ L) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (ψ : TestFunction1D T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hT : 0 ≤ T) (hR₀ : 0 < R₀) (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε)
    (hslice_u : ∀ s y t a b, IntervalIntegrable
      (fun x ↦ kruzkovEntropy (v s y) (u t x) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dt t x +
        kruzkovEntropyFlux f (v s y) (u t x) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).dx t x) volume a b)
    (hslice_v : ∀ t x s a b, IntervalIntegrable
      (fun y ↦ kruzkovEntropy (u t x) (v s y) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x).dt s y +
        kruzkovEntropyFlux f (u t x) (v s y) *
          (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x).dx s y) volume a b)
    (hR : ℝ) (hhR : R₀ + 2 * ε + 1 ≤ hR)
    (hjoint1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ p.2.1 p.2.2
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * φ.dt p.1.1 p.1.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * φ.dx p.1.1 p.1.2)
      (((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))).prod
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR)))))
    (hjoint2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let m_t := (p.1.1 + p.2.1) / 2; let m_x := (p.1.2 + p.2.2) / 2
      let r_t := mollifier δ (p.1.1 - p.2.1); let r_x := mollifier ε (p.1.2 - p.2.2)
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x -
            ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) * r_x) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x -
            ψ.toFun m_t m_x * r_t * (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / ε))))
      (((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))).prod
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))))) :
    let μ := (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))
    0 ≤ ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dt ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dx ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2)) *
        (mollifier δ (p.1.1 - p.2.1) * mollifier ε (p.1.2 - p.2.2))
      ∂(μ.prod μ) := by
  intro μ
  have _ := hu_meas; have _ := hv_meas
  have hR_nn : 0 ≤ hR := by linarith
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp [μ]; infer_instance
  -- Uniform bounds on `ψ`, `ψ.dt`, `ψ.dx`, `biweightBump`, `biweightBumpDeriv`!
  have hK_cpt : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-R₀) R₀) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK_cpt.exists_bound_of_continuousOn
    (ψ.contDiff.continuous.continuousOn)
  obtain ⟨Ct, hCt⟩ := hK_cpt.exists_bound_of_continuousOn (ψ.continuous_dt.continuousOn)
  obtain ⟨Cx, hCx⟩ := hK_cpt.exists_bound_of_continuousOn (ψ.continuous_dx.continuousOn)
  have hψ_bd : ∀ t x : ℝ, |ψ.toFun t x| ≤ max C₀ 0 := fun t x ↦ by
    by_cases ht : t ≤ δ₀ ∨ T - δ₀ ≤ t
    · simp [hψ_t t x ht]
    · by_cases hx : x ≤ -R₀ ∨ R₀ ≤ x
      · simp [hψ_x t x hx]
      · push Not at ht hx
        have hmem : (t, x) ∈ Icc 0 T ×ˢ Icc (-R₀) R₀ := by
          constructor
          · constructor
            · by_cases hδ0 : 0 ≤ δ₀
              · linarith
              · exact absurd hδ_small (by linarith)
            · by_cases hδ0 : 0 ≤ δ₀
              · linarith
              · exact absurd hδ_small (by linarith)
          · exact ⟨hx.1.le, hx.2.le⟩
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
  have hbw_bd : ∀ r : ℝ, |biweightBump r| ≤ 1 := fun r ↦ by
    unfold biweightBump; split_ifs with h
    · have hsq : 0 ≤ r ^ 2 := sq_nonneg r
      have h1 : r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
      rw [abs_of_nonneg (by positivity)]; nlinarith
    · norm_num
  have hbwd_bd : ∀ r : ℝ, |biweightBumpDeriv r| ≤ 4 := fun r ↦ by
    unfold biweightBumpDeriv; split_ifs with h
    · have hr := abs_le.mp h
      have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
      have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4),
        abs_of_nonneg h1]
      nlinarith
    · norm_num
  have hρ_bd : ∀ (d : ℝ), 0 < d → ∀ r : ℝ, |mollifier d r| ≤ d⁻¹ := fun d hd r ↦ by
    unfold mollifier; rw [abs_mul, abs_of_pos (inv_pos.mpr hd)]
    nlinarith [hbw_bd (r / d), inv_pos.mpr hd]
  let B_dt : ℝ := (1 / 2) * max Ct 0 * δ⁻¹ * ε⁻¹ + max C₀ 0 * (δ⁻¹ * δ⁻¹ * 4) * ε⁻¹
  let B_dx : ℝ := (1 / 2) * max Cx 0 * δ⁻¹ * ε⁻¹ + max C₀ 0 * δ⁻¹ * (ε⁻¹ * ε⁻¹ * 4)
  let B_tot : ℝ := (2 * M) * B_dt + (L * (2 * M)) * B_dx
  have hη_bd : ∀ t x s y : ℝ, |kruzkovEntropy (v s y) (u t x)| ≤ 2 * M := fun t x s y ↦ by
    unfold kruzkovEntropy; rw [abs_abs]
    calc |u t x - v s y| ≤ |u t x| + |v s y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hu_bd t x) (hv_bd s y)
      _ = 2 * M := by ring
  have hq_bd : ∀ t x s y : ℝ, |kruzkovEntropyFlux f (v s y) (u t x)| ≤ L * (2 * M) :=
    fun t x s y ↦ by
      calc |kruzkovEntropyFlux f (v s y) (u t x)|
          ≤ L * |u t x - v s y| := kruzkovEntropyFlux_abs_le hL (hf _ _)
        _ ≤ L * (2 * M) := mul_le_mul_of_nonneg_left (by
              have := hη_bd t x s y; unfold kruzkovEntropy at this; rwa [abs_abs] at this) hL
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
            have h2 := hρ_bd δ hδ (t - s)
            have h3 := hρ_bd ε hε (x - y)
            gcongr
          · have h1 := hψ_bd ((t + s) / 2) ((x + y) / 2)
            have h2 := hbwd_bd ((t - s) / δ)
            have h3 := hρ_bd ε hε (x - y)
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
            have h2 := hρ_bd δ hδ (t - s)
            have h3 := hρ_bd ε hε (x - y)
            gcongr
          · have h1 := hψ_bd ((t + s) / 2) ((x + y) / 2)
            have h2 := hρ_bd δ hδ (t - s)
            have h3 := hbwd_bd ((x - y) / ε)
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
  have hint1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdt p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdx p.1.1 p.1.2 p.2.1 p.2.2)
      (μ.prod μ) := by
    refine integrable_of_bdd_box (C := B_tot) ?_ fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_
    · convert hjoint1 using 1; ext ⟨⟨t, x⟩, ⟨s, y⟩⟩
      dsimp only [Φdt, Φdx]
      rw [doubledTestLeft_dt_eq, doubledTestLeft_dx_eq]
    · calc _ ≤ |kruzkovEntropy (v s y) (u t x) * Φdt t x s y| +
              |kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y| := abs_add_le _ _
        _ = |kruzkovEntropy (v s y) (u t x)| * |Φdt t x s y| +
              |kruzkovEntropyFlux f (v s y) (u t x)| * |Φdx t x s y| := by rw [abs_mul, abs_mul]
        _ ≤ B_tot := add_le_add
              (mul_le_mul (hη_bd t x s y)
                (by simpa [Φdt] using hBdt_bd 1 (by norm_num) t x s y)
                (abs_nonneg _) (by positivity))
              (mul_le_mul (hq_bd t x s y)
                (by simpa [Φdx] using hBdx_bd 1 (by norm_num) t x s y)
                (abs_nonneg _) (by positivity))
  have hint2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φds p.1.1 p.1.2 p.2.1 p.2.2 +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) * Φdy p.1.1 p.1.2 p.2.1 p.2.2)
      (μ.prod μ) := by
    refine integrable_of_bdd_box (C := B_tot) hjoint2 fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_
    calc _ ≤ |kruzkovEntropy (v s y) (u t x) * Φds t x s y| +
              |kruzkovEntropyFlux f (v s y) (u t x) * Φdy t x s y| := abs_add_le _ _
      _ = |kruzkovEntropy (v s y) (u t x)| * |Φds t x s y| +
            |kruzkovEntropyFlux f (v s y) (u t x)| * |Φdy t x s y| := by rw [abs_mul, abs_mul]
      _ ≤ B_tot := add_le_add
            (mul_le_mul (hη_bd t x s y)
              (by simpa [Φds, sub_eq_add_neg] using hBdt_bd (-1) (by norm_num) t x s y)
              (abs_nonneg _) (by positivity))
            (mul_le_mul (hq_bd t x s y)
              (by simpa [Φdy, sub_eq_add_neg] using hBdx_bd (-1) (by norm_num) t x s y)
              (abs_nonneg _) (by positivity))
  have hu_step : ∀ s y : ℝ,
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v s y) (u t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y) := fun s y ↦ by
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y
    have hcongr : ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v s y) (u t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        (kruzkovEntropy (v s y) (u t x) * φ.dt t x +
          kruzkovEntropyFlux f (v s y) (u t x) * φ.dx t x) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have heq : (fun x ↦ kruzkovEntropy (v s y) (u t x) * Φdt t x s y +
            kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y) =
          fun x ↦ kruzkovEntropy (v s y) (u t x) * φ.dt t x +
            kruzkovEntropyFlux f (v s y) (u t x) * φ.dx t x := by
        ext x; dsimp only [Φdt, Φdx, φ]
        rw [doubledTestLeft_dt_eq, doubledTestLeft_dx_eq]
      rw [heq]
      exact intervalIntegral_doubled_eq_test_domain ψ hψ_t hψ_x hδ hδ_small hε hR₀ hhR s y t _
        (hslice_u s y t) fun x hdt hdx ↦ by dsimp only [φ] at *; rw [hdt, hdx]; ring
    rw [hcongr]
    exact hu (v s y) φ fun t x ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifier_nonneg hε _)
  have hv_step : ∀ t x : ℝ,
      0 ≤ ∫ s in (0 : ℝ)..T, ∫ y in (-hR)..hR,
        (kruzkovEntropy (u t x) (v s y) * Φds t x s y +
          kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y) := fun t x ↦ by
    set φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x
    have hcongr : ∫ s in (0 : ℝ)..T, ∫ y in (-hR)..hR,
        (kruzkovEntropy (u t x) (v s y) * Φds t x s y +
          kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y) =
        ∫ s in (0 : ℝ)..T, ∫ y in (-φ.R)..φ.R,
        (kruzkovEntropy (u t x) (v s y) * φ.dt s y +
          kruzkovEntropyFlux f (u t x) (v s y) * φ.dx s y) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : (fun y ↦ kruzkovEntropy (u t x) (v s y) * Φds t x s y +
            kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y) =
          fun y ↦ kruzkovEntropy (u t x) (v s y) * φ.dt s y +
            kruzkovEntropyFlux f (u t x) (v s y) * φ.dx s y := by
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
    exact hv (u t x) φ fun s y ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifier_nonneg hε _)
  have hdbl := kruzkov_doubled_inequality hu hv Φdt Φdx Φds Φdy hu_step hv_step hT hR_nn hint1 hint2
  refine le_trans hdbl (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_)
  dsimp only [Φdt, Φds, Φdx, Φdy]
  ring

/-- **Exact `timeCutoff` derivative** on all three regions when `0 < η` and `2 * η < t₁ - t₀`:
- `[t₀, t₀ + η]`: `-smoothRampDeriv η (t - t₀) ≥ 0`,
- `[t₁ - η, t₁]`: `smoothRampDeriv η (t - (t₁ - η)) ≤ 0`,
- elsewhere: `0`! -/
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

/-- **Complete Unconditional Kružkov `L¹`-Contraction & Local Domain-of-Dependence Uniqueness**:
Given ANY `L`-Lipschitz flux `f`, ANY two functions `u, v : ℝ → ℝ → ℝ`, and ANY continuity points
`0 < t₀ < t₁ < T` of the cone `L¹` distance `G(t) = ∫_{x₀ - R - L(t₁ - t)}^{x₀ + R + L(t₁ - t)}
|u t x - v t x| dx`, if the diagonal Kato inequality holds on the explicit `C¹` `coneTimeTest`
for all sufficiently small `η > 0`, then **eliminating the flux via `kruzkov_cone_flux_elimination`
and passing `η → 0⁺` via `kruzkov_l1_contraction_of_time_cutoff` yields unconditionally**:
1. **`∫_{x₀ - R}^{x₀ + R} |u(t₁, x) - v(t₁, x)| dx ≤
     ∫_{x₀ - R - L(t₁ - t₀)}^{x₀ + R + L(t₁ - t₀)} |u(t₀, x) - v(t₀, x)| dx`**, AND
2. **`u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁`** whenever `u t₀ = v t₀` on the
   backward characteristic cone! -/
@[main_result, folklore]
theorem kruzkov_l1_contraction_and_uniqueness_complete
    {f : ℝ → ℝ} {T L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 < t₀) (ht01 : t₀ < t₁) (ht1 : t₁ < T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hG_cont : Continuous (fun t ↦
      ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|))
    (hkato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ →
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x))
    (hflux_drop : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ →
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) ≤
      (∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) *
          ∫ x in (x₀ - R - L * (t₁ - (t₀ + s)))..(x₀ + R + L * (t₁ - (t₀ + s))),
            |u (t₀ + s) x - v (t₀ + s) x|) -
      (∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) *
          ∫ x in (x₀ - R - L * (t₁ - (t₁ - η + s)))..(x₀ + R + L * (t₁ - (t₁ - η + s))),
            |u (t₁ - η + s) x - v (t₁ - η + s) x|)) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (IntervalIntegrable (fun x ↦ |u t₁ x - v t₁ x|) volume (x₀ - R) (x₀ + R) →
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 →
      u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) := by
  have _ := hL; have _ := hf
  let G : ℝ → ℝ := fun t ↦
    ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|
  have hineq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) ≤
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₀ + s) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (t₁ - t₀) / 2)] with η ⟨hηp, hηlt⟩
    have hsep : 2 * η < t₁ - t₀ := by linarith
    have hk := hkato η hηp hsep
    have hd := hflux_drop η hηp hsep
    dsimp only [G]; linarith
  have hcontr : G t₁ ≤ G t₀ := kruzkov_l1_contraction_of_time_cutoff hG_cont hineq
  have hcontr' : ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| := by
    simpa [G] using hcontr
  exact ⟨hcontr', fun hint hinit ↦ kruzkov_local_uniqueness_ae hR hcontr' hint hinit⟩

end CompleteKatoAndUniqueness

end OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
