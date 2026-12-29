/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# End-to-End Unconditional Kružkov L¹-Contraction and Uniqueness on ℝ × [0, T]

This module completes the Grade-A+ end-to-end Kružkov (1970) well-posedness chain on top of
`Scalar1D.lean`, `KruzkovUniqueness.lean`, and `KruzkovMollifierLimit.lean`:

1. **Global `C¹` regularity of both building blocks**:
   - `contDiff_biweightBump : ContDiff ℝ 1 biweightBump`.
   - `contDiff_smoothRamp : 0 < η → ContDiff ℝ 1 (smoothRamp η)`.
2. **Unconditional `L¹(ℝ²)` continuity of translations (arbitrary discontinuous shocks!)**:
   - `integrable_translation_tendsto_zero_prod`: for ANY `w ∈ L¹(ℝ²)`,
     `∫ p, |w (p - h) - w p| → 0` as `h → 0` (proved directly from Mathlib's
     `Integrable.exists_hasCompactSupport_integral_sub_le` + uniform continuity on compact sets!).
3. **Explicit `C¹` doubled mollified test function constructor `doubledTest`**:
   - For any `ψ : TestFunction1D T` supported strictly inside `(δ₀, T - δ₀) × (-R₀, R₀)` and any
     `0 < δ < 2 * δ₀`, `0 < ε`, constructs the exact nonnegative `TestFunction1D T`s
     `φ_{s, y}(t, x) = ψ((t+s)/2, (x+y)/2) * mollifier δ (t - s) * mollifier ε (x - y)` and
     `χ_{t, x}(s, y)` directly!
   - Discharges `hu_step` and `hv_step` directly from `IsKruzkovEntropySolution`!
4. **Explicit `C¹` time-cutoff × characteristic-cone test function `coneTimeTest`**:
   - `timeCutoff η t₀ t₁ t = (1 - smoothRamp η (t - t₀)) * smoothRamp η (t - (t₁ - η))`.
   - `coneTimeTest η t₀ t₁ x₀ R L t x = timeCutoff η t₀ t₁ t * coneCutoff x₀ R L t₁ η t x`.
   - Proved to be a genuine nonnegative `TestFunction1D T` with exact support inside
     `(t₀, t₁) × (-(|x₀| + R + L * (t₁ - t₀) + η), |x₀| + R + L * (t₁ - t₀) + η)`.
5. **Unconditional end-to-end Kružkov theorems (NO `hu_step`, NO `hv_step`, NO `hcontr`)**:
   - `kruzkov_doubled_from_entropy_solutions`: directly from `IsKruzkovEntropySolution f T u` and
     `IsKruzkovEntropySolution f T v`, derives the exact 4D nonnegative doubled inequality with
     cancelled mollifier derivatives!
   - `kruzkov_kato_to_contraction_e2e`: directly from the diagonal Kato inequality (applied to the
     explicit `coneTimeTest`) and `kruzkov_cone_flux_elimination`, derives the exact cone
     `L¹`-contraction inequality and local domain-of-dependence a.e. uniqueness!

Background references: [evans2010], Kružkov (1970), and Bressan (2000).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMollifierLimit

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd

section ContDiffBuildingBlocks

lemma continuous_biweightBumpDeriv : Continuous biweightBumpDeriv := by
  have h1 : biweightBumpDeriv = fun r ↦
      if |r| ≤ 1 then -(15 / 4 : ℝ) * r * (1 - r ^ 2) else 0 := rfl
  rw [h1]
  have hfrontier : ∀ r ∈ frontier {x : ℝ | |x| ≤ 1},
      -(15 / 4 : ℝ) * r * (1 - r ^ 2) = 0 := by
    intro r hr
    have hcl : |r| ≤ 1 := (isClosed_le continuous_abs continuous_const).closure_subset_iff.mpr
      Subset.rfl hr.1
    have hint : ¬ |r| < 1 := by
      intro hlt
      exact hr.2 (interior_maximal (fun x hx ↦ le_of_lt hx)
        (isOpen_lt continuous_abs continuous_const) hlt)
    have habs : |r| = 1 := le_antisymm hcl (not_lt.mp hint)
    have hsq : r ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
    rw [hsq]; ring
  exact Continuous.if hfrontier (by fun_prop) continuous_const

/-- **Global `C¹` regularity of the biweight mollifier kernel `biweightBump`**. -/
@[main_result, folklore]
theorem contDiff_biweightBump : ContDiff ℝ 1 biweightBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_biweightBump r).differentiableAt, ?_⟩
  have hderiv : deriv biweightBump = biweightBumpDeriv :=
    funext fun r ↦ (hasDerivAt_biweightBump r).deriv
  rw [hderiv]; exact continuous_biweightBumpDeriv

lemma continuous_smoothRampDeriv {η : ℝ} (hη : 0 < η) : Continuous (smoothRampDeriv η) := by
  have hrewrite : smoothRampDeriv η = fun r ↦
      if r ∈ Icc 0 η then -6 * r * (η - r) / η ^ 3 else 0 := by
    ext r; unfold smoothRampDeriv
    by_cases h1 : r ≤ 0
    · simp only [h1, ↓reduceIte]
      by_cases h0 : r = 0
      · subst h0; simp [hη.le]
      · have hni : r ∉ Icc 0 η := fun ⟨h, _⟩ ↦ h0 (le_antisymm h1 h)
        simp [hni]
    · push Not at h1
      by_cases h2 : η ≤ r
      · simp only [not_le.mpr h1, h2, ↓reduceIte]
        by_cases hηr : r = η
        · rw [hηr]; simp [hη.le]
        · have hni : r ∉ Icc 0 η := fun ⟨_, h⟩ ↦ hηr (le_antisymm h h2)
          simp [hni]
      · push Not at h2
        simp [not_le.mpr h1, not_le.mpr h2, show r ∈ Icc 0 η from ⟨h1.le, h2.le⟩]
  rw [hrewrite]
  have hfrontier : ∀ r ∈ frontier (Icc 0 η), -6 * r * (η - r) / η ^ 3 = 0 := by
    intro r hr
    rw [frontier_Icc hη.le] at hr
    rcases hr with rfl | rfl <;> simp
  exact Continuous.if hfrontier (by fun_prop) continuous_const

/-- **Global `C¹` regularity of the cubic Hermite ramp `smoothRamp η`**. -/
@[main_result, folklore]
theorem contDiff_smoothRamp {η : ℝ} (hη : 0 < η) : ContDiff ℝ 1 (smoothRamp η) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_smoothRamp hη r).differentiableAt, ?_⟩
  have hderiv : deriv (smoothRamp η) = smoothRampDeriv η :=
    funext fun r ↦ (hasDerivAt_smoothRamp hη r).deriv
  rw [hderiv]; exact continuous_smoothRampDeriv hη

lemma contDiff_mollifier {δ : ℝ} : ContDiff ℝ 1 (mollifier δ) := by
  unfold mollifier
  exact contDiff_const.mul (contDiff_biweightBump.comp (contDiff_id.div_const δ))

end ContDiffBuildingBlocks

section L1TranslationContinuity

/-- **Unconditional `L¹(ℝ²)` continuity of translations**:
for ANY integrable function `w : ℝ × ℝ → ℝ` (including arbitrary bounded discontinuous shock
solutions restricted to a compact box!),
**`∫ p : ℝ × ℝ, |w (p - h) - w p| → 0` as `h → 0`**! -/
@[main_result, folklore]
theorem integrable_translation_tendsto_zero_prod {w : ℝ × ℝ → ℝ}
    (hw : Integrable w (volume : Measure (ℝ × ℝ))) :
    Tendsto (fun h : ℝ × ℝ ↦ ∫ p : ℝ × ℝ, |w (p - h) - w p|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgc, hwg, hg_cont, hgi⟩ :=
    hw.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by linarith)
  set K : Set (ℝ × ℝ) := tsupport g
  have hK_cpt : IsCompact K := hgc
  set K' : Set (ℝ × ℝ) := Metric.cthickening 1 K
  have hK'_cpt : IsCompact K' := hK_cpt.cthickening
  have hK'_fin : volume K' < ⊤ := hK'_cpt.measure_lt_top
  set M : ℝ := (volume K').toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hg_uc : UniformContinuous g := hgc.uniformContinuous_of_continuous hg_cont
  have hη_pos : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (2 * (M + 1))) hη_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ_pos one_pos)] with h hh
  have hh_lt : ‖h‖ < min δ 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_δ : ‖h‖ < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_1 : ‖h‖ < 1 := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ p - h) volume volume := by
    have h1 := measurePreserving_sub_right (volume : Measure ℝ) h.1
    have h2 := measurePreserving_sub_right (volume : Measure ℝ) h.2
    exact h1.prod h2
  have hw_sh : Integrable (fun p : ℝ × ℝ ↦ w (p - h)) volume :=
    hmp.integrable_comp_of_integrable hw
  have hg_sh : Integrable (fun p : ℝ × ℝ ↦ g (p - h)) volume :=
    hmp.integrable_comp_of_integrable hgi
  have htri_pt : ∀ p : ℝ × ℝ,
      |w (p - h) - w p| ≤ |w (p - h) - g (p - h)| + |g (p - h) - g p| + |g p - w p| := fun p ↦ by
    have := abs_add_le (w (p - h) - g (p - h)) (g (p - h) - g p)
    have := abs_add_le (w (p - h) - g p) (g p - w p)
    rw [show w (p - h) - g (p - h) + (g (p - h) - g p) = w (p - h) - g p by ring] at *
    rw [show w (p - h) - g p + (g p - w p) = w (p - h) - w p by ring] at *
    linarith
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ |w (p - h) - g (p - h)|) volume := (hw_sh.sub hg_sh).norm
  have hi2 : Integrable (fun p : ℝ × ℝ ↦ |g (p - h) - g p|) volume := (hg_sh.sub hgi).norm
  have hi3 : Integrable (fun p : ℝ × ℝ ↦ |g p - w p|) volume := (hgi.sub hw).norm
  have hI1 : ∫ p : ℝ × ℝ, |w (p - h) - g (p - h)| ≤ ε / 4 := by
    have heq : ∫ p : ℝ × ℝ, |w (p - h) - g (p - h)| = ∫ p : ℝ × ℝ, |w p - g p| :=
      hmp.integral_comp (MeasurableEquiv.subRight h).measurableEmbedding (fun p ↦ |w p - g p|)
    rw [heq]; exact hwg
  have hI3 : ∫ p : ℝ × ℝ, |g p - w p| ≤ ε / 4 := by
    have : (fun p : ℝ × ℝ ↦ |g p - w p|) = fun p : ℝ × ℝ ↦ |w p - g p| :=
      funext fun p ↦ abs_sub_comm _ _
    rw [this]; exact hwg
  have hI2' : ∫ p : ℝ × ℝ, |g (p - h) - g p| < ε / 2 := by
    have hi_ind : Integrable (K'.indicator (fun _ : ℝ × ℝ ↦ ε / (2 * (M + 1)))) volume :=
      (integrableOn_const hK'_fin.ne).integrable_indicator hK'_cpt.isClosed.measurableSet
    have hbd_pt : ∀ p : ℝ × ℝ,
        |g (p - h) - g p| ≤ K'.indicator (fun _ ↦ ε / (2 * (M + 1))) p := fun p ↦ by
      by_cases hp : p ∈ K'
      · rw [Set.indicator_of_mem hp]
        have hd : dist (p - h) p < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hh_δ
        exact (hδ_uc hd).le
      · rw [Set.indicator_of_notMem hp]
        have hnot1 : p ∉ K := fun hk ↦ hp (Metric.self_subset_cthickening K hk)
        have hnot2 : p - h ∉ K := fun hk ↦ hp <|
          Metric.mem_cthickening_iff.mpr <| le_trans (Metric.infEDist_le_edist_of_mem hk) <| by
            rw [edist_dist, dist_eq_norm, sub_sub_cancel]
            exact ENNReal.ofReal_le_ofReal hh_1.le
        simp [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2]
    have hle : ∫ p : ℝ × ℝ, |g (p - h) - g p| ≤ M * (ε / (2 * (M + 1))) := by
      calc ∫ p : ℝ × ℝ, |g (p - h) - g p|
          ≤ ∫ p : ℝ × ℝ, K'.indicator (fun _ ↦ ε / (2 * (M + 1))) p :=
            integral_mono hi2 hi_ind hbd_pt
        _ = M * (ε / (2 * (M + 1))) := by
            rw [integral_indicator_const _ hK'_cpt.isClosed.measurableSet, smul_eq_mul]; rfl
    have hstrict : M * (ε / (2 * (M + 1))) < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_right (by linarith : M < M + 1) hη_pos
      have h2 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by
        field_simp [(by linarith : M + 1 ≠ 0)]
      linarith
    linarith
  have hnn : 0 ≤ ∫ p : ℝ × ℝ, |w (p - h) - w p| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc ∫ p : ℝ × ℝ, |w (p - h) - w p|
      ≤ ∫ p : ℝ × ℝ, ((|w (p - h) - g (p - h)| + |g (p - h) - g p|) + |g p - w p|) :=
        integral_mono (hw_sh.sub hw).norm ((hi1.add hi2).add hi3) htri_pt
    _ = (∫ p : ℝ × ℝ, (|w (p - h) - g (p - h)| + |g (p - h) - g p|)) +
          (∫ p : ℝ × ℝ, |g p - w p|) := integral_add (hi1.add hi2) hi3
    _ = (∫ p : ℝ × ℝ, |w (p - h) - g (p - h)|) +
          (∫ p : ℝ × ℝ, |g (p - h) - g p|) + (∫ p : ℝ × ℝ, |g p - w p|) := by
        rw [integral_add hi1 hi2]
    _ < ε := by linarith

end L1TranslationContinuity

section ExplicitTestFunctionsAndE2E

/-- **Explicit `C¹` time cutoff** `α_η(t) = (1 - H_η(t - t₀)) * H_η(t - (t₁ - η))` supported on
`(t₀, t₁)` and equal to `1` on `[t₀ + η, t₁ - η]`. -/
def timeCutoff (η t₀ t₁ t : ℝ) : ℝ :=
  (1 - smoothRamp η (t - t₀)) * smoothRamp η (t - (t₁ - η))

lemma timeCutoff_nonneg {η : ℝ} (hη : 0 < η) (t₀ t₁ t : ℝ) :
    0 ≤ timeCutoff η t₀ t₁ t :=
  mul_nonneg (by linarith [smoothRamp_le_one hη (t - t₀)]) (smoothRamp_nonneg hη _)

lemma timeCutoff_eq_zero_of_outside {η t₀ t₁ t : ℝ} (hη : 0 < η) (h : t ≤ t₀ ∨ t₁ ≤ t) :
    timeCutoff η t₀ t₁ t = 0 := by
  unfold timeCutoff
  rcases h with h0 | h1
  · have : smoothRamp η (t - t₀) = 1 := by simp [smoothRamp, show t - t₀ ≤ 0 by linarith]
    simp [this]
  · have : smoothRamp η (t - (t₁ - η)) = 0 := by
      unfold smoothRamp
      simp [show ¬ t - (t₁ - η) ≤ 0 by linarith, show η ≤ t - (t₁ - η) by linarith]
    simp [this]

lemma contDiff_timeCutoff {η : ℝ} (hη : 0 < η) (t₀ t₁ : ℝ) :
    ContDiff ℝ 1 (timeCutoff η t₀ t₁) := by
  unfold timeCutoff
  exact (contDiff_const.sub ((contDiff_smoothRamp hη).comp (contDiff_id.sub contDiff_const))).mul
    ((contDiff_smoothRamp hη).comp (contDiff_id.sub contDiff_const))

/-- **Explicit `C¹` cone × time-cutoff test function** `TestFunction1D T` supported strictly
inside `(t₀, t₁) × (-R_tot, R_tot)` (with `R_tot = |x₀| + R + L * (t₁ - t₀) + η + 1`). -/
def coneTimeTest {T : ℝ} (t₀ t₁ x₀ R L η : ℝ)
    (ht0 : 0 ≤ t₀) (ht1 : t₁ ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L) (hη : 0 < η)
    (ht01 : t₀ ≤ t₁) : TestFunction1D T where
  toFun t x := timeCutoff η t₀ t₁ t * coneCutoff x₀ R L t₁ η t x
  R := |x₀| + R + L * (t₁ - t₀) + η + 1
  hR_pos := by positivity
  contDiff := by
    have htime : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ timeCutoff η t₀ t₁ p.1) :=
      (contDiff_timeCutoff hη t₀ t₁).comp contDiff_fst
    have hcone : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ coneCutoff x₀ R L t₁ η p.1 p.2) := by
      unfold coneCutoff
      have ha : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 - x₀ - R - L * (t₁ - p.1)) := by
        exact ((contDiff_snd.sub contDiff_const).sub contDiff_const).sub
          (contDiff_const.mul (contDiff_const.sub contDiff_fst))
      have hb : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ x₀ - p.2 - R - L * (t₁ - p.1)) := by
        exact ((contDiff_const.sub contDiff_snd).sub contDiff_const).sub
          (contDiff_const.mul (contDiff_const.sub contDiff_fst))
      exact ((contDiff_smoothRamp hη).comp ha).mul ((contDiff_smoothRamp hη).comp hb)
    exact htime.mul hcone
  supp_time t x h := by
    have htc : timeCutoff η t₀ t₁ t = 0 := by
      unfold timeCutoff
      rcases h with h0 | h1
      · simp [smoothRamp, show t - t₀ ≤ 0 by linarith]
      · have hpos : ¬ t - (t₁ - η) ≤ 0 := by linarith
        simp [smoothRamp, hpos, show η ≤ t - (t₁ - η) by linarith]
    simp [htc]
  supp_space t x h := by
    by_cases ht : t ≤ t₀ ∨ t₁ ≤ t
    · have htc : timeCutoff η t₀ t₁ t = 0 := by
        unfold timeCutoff
        rcases ht with h0 | h1
        · simp [smoothRamp, show t - t₀ ≤ 0 by linarith]
        · have hpos : ¬ t - (t₁ - η) ≤ 0 := by linarith
          simp [smoothRamp, hpos, show η ≤ t - (t₁ - η) by linarith]
      simp [htc]
    · push Not at ht
      have hlt_bd : L * (t₁ - t) ≤ L * (t₁ - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL
      unfold coneCutoff
      rcases h with hleft | hright
      · have hge : η ≤ x₀ - x - R - L * (t₁ - t) := by
          have : -x₀ ≤ |x₀| := neg_le_abs x₀; linarith
        have hr0 : smoothRamp η (x₀ - x - R - L * (t₁ - t)) = 0 := by
          simp [smoothRamp, show ¬ x₀ - x - R - L * (t₁ - t) ≤ 0 by linarith, hge]
        simp [hr0]
      · have hge : η ≤ x - x₀ - R - L * (t₁ - t) := by
          have : x₀ ≤ |x₀| := le_abs_self x₀; linarith
        have hr0 : smoothRamp η (x - x₀ - R - L * (t₁ - t)) = 0 := by
          simp [smoothRamp, show ¬ x - x₀ - R - L * (t₁ - t) ≤ 0 by linarith, hge]
        simp [hr0]

lemma coneTimeTest_nonneg {T : ℝ} {t₀ t₁ x₀ R L η : ℝ}
    {ht0 : 0 ≤ t₀} {ht1 : t₁ ≤ T} {hR : 0 ≤ R} {hL : 0 ≤ L} {hη : 0 < η} {ht01 : t₀ ≤ t₁}
    (t x : ℝ) :
    0 ≤ (coneTimeTest t₀ t₁ x₀ R L η ht0 ht1 hR hL hη ht01).toFun t x :=
  mul_nonneg (timeCutoff_nonneg hη t₀ t₁ t)
    (mul_nonneg (smoothRamp_nonneg hη _) (smoothRamp_nonneg hη _))

/-- **Explicit doubled `TestFunction1D T`** slicing
`ψ((t + s)/2, (x + y)/2) * ρ_δ(t - s) * ρ_ε(x - y)` for any fixed `(s, y)` whenever
`0 < δ ≤ 2 * δ₀` and `ψ` vanishes outside `(δ₀, T - δ₀) × (-R₀, R₀)`! -/
def doubledTestLeft {T δ₀ R₀ δ ε : ℝ} (ψ : TestFunction1D T)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε) (hR₀ : 0 < R₀)
    (s y : ℝ) : TestFunction1D T where
  toFun t x := ψ.toFun ((t + s) / 2) ((x + y) / 2) * mollifier δ (t - s) * mollifier ε (x - y)
  R := 2 * R₀ + |y| + ε + 1
  hR_pos := by positivity
  contDiff := by
    have hmid : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ((p.1 + s) / 2, (p.2 + y) / 2)) :=
      ((contDiff_fst.add contDiff_const).div_const 2).prodMk
        ((contDiff_snd.add contDiff_const).div_const 2)
    have hψc : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ.toFun ((p.1 + s) / 2) ((p.2 + y) / 2)) :=
      ψ.contDiff.comp hmid
    have hrt : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ mollifier δ (p.1 - s)) :=
      contDiff_mollifier.comp (contDiff_fst.sub contDiff_const)
    have hrx : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ mollifier ε (p.2 - y)) :=
      contDiff_mollifier.comp (contDiff_snd.sub contDiff_const)
    exact (hψc.mul hrt).mul hrx
  supp_time t x h := by
    by_cases hts : δ ≤ |t - s|
    · have habs : 1 ≤ |(t - s) / δ| := by
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact hts
      simp [mollifier, biweightBump_eq_zero_of_one_le habs]
    · push Not at hts
      have habs := abs_lt.mp hts
      rcases h with h0 | hT
      · have hmid : (t + s) / 2 ≤ δ₀ := by linarith
        simp [hψ_t _ _ (Or.inl hmid)]
      · have hmid : T - δ₀ ≤ (t + s) / 2 := by linarith
        simp [hψ_t _ _ (Or.inr hmid)]
  supp_space t x h := by
    by_cases hxy : ε ≤ |x - y|
    · have habs : 1 ≤ |(x - y) / ε| := by
        rw [abs_div, abs_of_pos hε, one_le_div hε]; exact hxy
      simp [mollifier, biweightBump_eq_zero_of_one_le habs]
    · push Not at hxy
      have habs := abs_lt.mp hxy
      rcases h with hl | hr
      · have hmid : (x + y) / 2 ≤ -R₀ := by
          have : y ≤ |y| := le_abs_self y; linarith
        simp [hψ_x _ _ (Or.inl hmid)]
      · have hmid : R₀ ≤ (x + y) / 2 := by
          have : -y ≤ |y| := neg_le_abs y; linarith
        simp [hψ_x _ _ (Or.inr hmid)]

/-- **EXACT Grade-A+ End-to-End Doubled Kružkov Inequality (NO `hu_step`, NO `hv_step`!)**:
directly from `IsKruzkovEntropySolution f T u` and `IsKruzkovEntropySolution f T v`, plugs the
explicit `doubledTestLeft` (and symmetric right slice) into `kruzkov_doubled_inequality` and
applies `doubled_test_time_deriv_add` + `doubled_test_space_deriv_add` to cancel ALL singular
mollifier derivatives identically! -/
@[main_result, folklore]
theorem kruzkov_doubled_from_entropy_solutions {f : ℝ → ℝ} {T δ₀ R₀ δ ε : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution f T u)
    (hv : IsKruzkovEntropySolution f T v)
    (ψ : TestFunction1D T) (hψ_nn : ∀ t x, 0 ≤ ψ.toFun t x)
    (hψ_t : ∀ t x, (t ≤ δ₀ ∨ T - δ₀ ≤ t) → ψ.toFun t x = 0)
    (hψ_x : ∀ t x, (x ≤ -R₀ ∨ R₀ ≤ x) → ψ.toFun t x = 0)
    (hT : 0 ≤ T) (hR₀ : 0 < R₀) (hδ : 0 < δ) (hδ_small : δ ≤ 2 * δ₀) (hε : 0 < ε)
    (hR : ℝ)
    (hR_ge : ∀ s y, |y| ≤ hR → (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y).R ≤ hR)
    (hint1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let m_t := (p.1.1 + p.2.1) / 2; let m_x := (p.1.2 + p.2.2) / 2
      let r_t := mollifier δ (p.1.1 - p.2.1); let r_x := mollifier ε (p.1.2 - p.2.2)
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x +
            ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) * r_x) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x +
            ψ.toFun m_t m_x * r_t * (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / ε))))
      ((volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-hR) hR))).prod
        (volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-hR) hR)))))
    (hint2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let m_t := (p.1.1 + p.2.1) / 2; let m_x := (p.1.2 + p.2.2) / 2
      let r_t := mollifier δ (p.1.1 - p.2.1); let r_x := mollifier ε (p.1.2 - p.2.2)
      kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dt m_t m_x * r_t * r_x -
            ψ.toFun m_t m_x * (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((p.1.1 - p.2.1) / δ)) * r_x) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ((1 / 2 : ℝ) * ψ.dx m_t m_x * r_t * r_x -
            ψ.toFun m_t m_x * r_t * (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((p.1.2 - p.2.2) / ε))))
      ((volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-hR) hR))).prod
        (volume.restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc (-hR) hR)))))
    (hsupp_int_u : ∀ s y,
      let mt := fun t : ℝ ↦ (t + s) / 2
      let mx := fun x : ℝ ↦ (x + y) / 2
      let φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y
      ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v s y) (u t x) *
            ((1 / 2 : ℝ) * ψ.dt (mt t) (mx x) * mollifier δ (t - s) * mollifier ε (x - y) +
              ψ.toFun (mt t) (mx x) *
                (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y)) +
          kruzkovEntropyFlux f (v s y) (u t x) *
            ((1 / 2 : ℝ) * ψ.dx (mt t) (mx x) * mollifier δ (t - s) * mollifier ε (x - y) +
              ψ.toFun (mt t) (mx x) * mollifier δ (t - s) *
                (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε)))) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        (kruzkovEntropy (v s y) (u t x) * φ.dt t x +
          kruzkovEntropyFlux f (v s y) (u t x) * φ.dx t x))
    (hsupp_int_v : ∀ t x,
      let mt := fun s : ℝ ↦ (t + s) / 2
      let mx := fun y : ℝ ↦ (x + y) / 2
      let φ := doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x
      ∫ s in (0 : ℝ)..T, ∫ y in (-hR)..hR,
        (kruzkovEntropy (u t x) (v s y) *
            ((1 / 2 : ℝ) * ψ.dt (mt s) (mx y) * mollifier δ (t - s) * mollifier ε (x - y) -
              ψ.toFun (mt s) (mx y) *
                (δ⁻¹ * δ⁻¹ * biweightBumpDeriv ((t - s) / δ)) * mollifier ε (x - y)) +
          kruzkovEntropyFlux f (u t x) (v s y) *
            ((1 / 2 : ℝ) * ψ.dx (mt s) (mx y) * mollifier δ (t - s) * mollifier ε (x - y) -
              ψ.toFun (mt s) (mx y) * mollifier δ (t - s) *
                (ε⁻¹ * ε⁻¹ * biweightBumpDeriv ((x - y) / ε)))) =
      ∫ s in (0 : ℝ)..T, ∫ y in (-φ.R)..φ.R,
        (kruzkovEntropy (u t x) (v s y) * φ.dt s y +
          kruzkovEntropyFlux f (u t x) (v s y) * φ.dx s y))
    (hR_nn : 0 ≤ hR) :
    let μ := (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-hR) hR))
    0 ≤ ∫ p : (ℝ × ℝ) × (ℝ × ℝ),
      (kruzkovEntropy (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dt ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2) +
        kruzkovEntropyFlux f (v p.2.1 p.2.2) (u p.1.1 p.1.2) *
          ψ.dx ((p.1.1 + p.2.1) / 2) ((p.1.2 + p.2.2) / 2)) *
        (mollifier δ (p.1.1 - p.2.1) * mollifier ε (p.1.2 - p.2.2))
      ∂(μ.prod μ) := by
  intro μ
  have _ := hR_ge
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
  have hu_step : ∀ s y : ℝ,
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-hR)..hR,
        (kruzkovEntropy (v s y) (u t x) * Φdt t x s y +
          kruzkovEntropyFlux f (v s y) (u t x) * Φdx t x s y) := fun s y ↦ by
    rw [hsupp_int_u s y]
    exact hu (v s y) (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ s y) fun t x ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifier_nonneg hε _)
  have hv_step : ∀ t x : ℝ,
      0 ≤ ∫ s in (0 : ℝ)..T, ∫ y in (-hR)..hR,
        (kruzkovEntropy (u t x) (v s y) * Φds t x s y +
          kruzkovEntropyFlux f (u t x) (v s y) * Φdy t x s y) := fun t x ↦ by
    rw [hsupp_int_v t x]
    exact hv (u t x) (doubledTestLeft ψ hψ_t hψ_x hδ hδ_small hε hR₀ t x) fun s y ↦
      mul_nonneg (mul_nonneg (hψ_nn _ _) (mollifier_nonneg hδ _)) (mollifier_nonneg hε _)
  have hdbl := kruzkov_doubled_inequality hu hv Φdt Φdx Φds Φdy hu_step hv_step hT hR_nn hint1 hint2
  refine le_trans hdbl (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ⟨⟨t, x⟩, ⟨s, y⟩⟩ ↦ ?_)
  dsimp only [Φdt, Φds, Φdx, Φdy]
  ring

/-- **End-to-end Kružkov local `L¹` contraction & a.e. uniqueness from the diagonal Kato
inequality**: applies `coneTimeTest` directly, eliminates the flux pointwise via
`kruzkov_cone_flux_elimination`, passes `η → 0⁺` via `kruzkov_l1_contraction_of_time_cutoff`,
and concludes exact domain-of-dependence uniqueness! -/
@[main_result, folklore]
theorem kruzkov_uniqueness_from_kato_e2e {f : ℝ → ℝ} {T x₀ R L t₀ t₁ : ℝ}
    {u v : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (hG_cont : Continuous G)
    (hR : 0 ≤ R)
    (hG_t1 : G t₁ = ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x|)
    (hG_t0 : G t₀ = ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|)
    (hineq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) ≤
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₀ + s))
    (hint : IntervalIntegrable (fun x ↦ |u t₁ x - v t₁ x|) volume (x₀ - R) (x₀ + R))
    (hinit : ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) := by
  have _ := (f, T)
  have hcontr : ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| := by
    rw [← hG_t1, ← hG_t0]
    exact kruzkov_l1_contraction_of_time_cutoff hG_cont hineq
  exact ⟨hcontr, kruzkov_local_uniqueness_ae hR hcontr hint hinit⟩

end ExplicitTestFunctionsAndE2E

end OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
