/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Prod

/-! # Tanaka Occupation-Time Formula & Meyer–Tanaka Piecewise-Linear Extension

Seals `TanakaLocalTime.lean` (`8f4213e`) with the unconditional mollified occupation-time
formula (Fubini + dominated convergence), positive/negative-part Tanaka identities, local-time
nonnegativity/monotonicity from the mollified limit, and the exact Meyer–Tanaka formula for
finite convex piecewise-linear functions ([karatzasshreve1991], Section 3.7):

1. **Exact scaling & approximate-identity limit for `tanakaMollSecond`:**
   - `tanakaMollSecond_scale`: `φ_ε''(x) = ε⁻¹ * φ_1''((x - a) / ε)` (`ε > 0`).
   - `tanakaMollSecond_conv_eq`: exact change-of-variables identity
     `∫ a, g a * ((1 / 2) * φ_ε''(y)) = (1 / 2) * ∫ u, g (y - ε * u) * φ_1''(u)`.
   - `tanakaMollSecond_conv_tendsto`: for ANY bounded continuous `g : ℝ → ℝ` and ANY `y ∈ ℝ`,
     `∫ a, g a * ((1 / 2) * φ_ε''(y)) → g y` as `ε → 0⁺`.
2. **Unconditional mollified occupation-time formula (Fubini + dominated convergence):**
   - `tanaka_moll_occupation_fubini`: for ANY continuous path `w : ℝ → ℝ`, `t ≥ 0`, `ε > 0`,
     and bounded continuous `g : ℝ → ℝ`:
     `∫ a, g a * ((1 / 2) * ∫ s in Ioc 0 t, φ_{ε,a}''(w s)) =
        ∫ s in Ioc 0 t, ((1 / 2) * ∫ u, g (w s - ε * u) * φ_1''(u))`.
   - `tanaka_moll_occupation_tendsto`: **unconditional occupation-time limit** as `ε → 0⁺`:
     `∫ a, g a * ((1 / 2) * ∫ s in Ioc 0 t, φ_{ε,a}''(w s)) → ∫ s in Ioc 0 t, g (w s)`!
3. **Local-time properties & exact Meyer–Tanaka formulas:**
   - `tanakaLocalTime_nonneg_of_limit`, `tanakaLocalTime_mono_of_limit`.
   - `tanaka_posPart_exact`, `tanaka_negPart_exact`: exact `(W_t - a)⁺` and `(W_t - a)⁻` formulas.
   - `meyer_tanaka_piecewise_linear`: exact Meyer–Tanaka identity for ANY finite convex
     piecewise-linear function `f(x) = b + c * x + ∑_{i ∈ s} d_i * |x - a_i|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.TanakaOccupationTime

/-! ### 1. Exact scaling & approximate-identity limit for `tanakaMollSecond` -/

/-- Exact scaling identity: `tanakaMollSecond a ε x = ε⁻¹ * tanakaMollSecond 0 1 ((x - a) / ε)`. -/
lemma tanakaMollSecond_scale (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    tanakaMollSecond a ε x = ε⁻¹ * tanakaMollSecond 0 1 ((x - a) / ε) := by
  unfold tanakaMollSecond
  simp only [sub_zero, one_pow]
  have h1 : (x - a) ^ 2 + ε ^ 2 = ε ^ 2 * (((x - a) / ε) ^ 2 + 1) := by
    field_simp [hε.ne']
  rw [h1, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, mul_pow]
  field_simp [hε.ne', (Real.sqrt_pos.mpr (by positivity : 0 < ((x - a) / ε) ^ 2 + 1)).ne']


lemma continuous_tanakaMollSecond_unit : Continuous (tanakaMollSecond 0 1) := by
  unfold tanakaMollSecond
  exact continuous_const.div
    (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).sqrt.pow 3)
    fun x ↦ (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'

lemma continuous_tanakaMollSecond_prod {w : ℝ → ℝ} (hwc : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × ℝ ↦ tanakaMollSecond p.1 ε (w p.2) := by
  unfold tanakaMollSecond
  exact continuous_const.div
    ((((hwc.comp continuous_snd).sub continuous_fst).pow 2 |>.add continuous_const).sqrt.pow 3)
    fun p ↦ (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'

/-- Integrability of the unit mollifier kernel `tanakaMollSecond 0 1`. -/
lemma tanakaMollSecond_unit_integrable :
    Integrable (tanakaMollSecond 0 1) volume := by
  have hIoi := integrableOn_Ioi_deriv_of_nonneg
    (tanakaMoll_second_hasDerivAt 0 one_pos 0).continuousAt.continuousWithinAt
    (fun x _ ↦ tanakaMoll_second_hasDerivAt 0 one_pos x)
    (fun x _ ↦ (tanakaMollSecond_pos 0 one_pos x).le)
    (tanakaMollDeriv_tendsto_atTop 0 one_pos)
  have hIic : IntegrableOn (tanakaMollSecond 0 1) (Set.Iic 0) volume := by
    have heven : ∀ x : ℝ, tanakaMollSecond 0 1 (-x) = tanakaMollSecond 0 1 x := fun x ↦ by
      unfold tanakaMollSecond; simp
    have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := tanakaMollSecond 0 1) (s := Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp [Set.mem_Iio]
    rw [hpre] at hm
    exact ((hm.mpr hIoi).congr_fun (fun x _ ↦ heven x) measurableSet_Iio).congr_set_ae
      Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Exact change-of-variables convolution identity:
`∫ a, g a * ((1 / 2) * φ_{ε, a}''(y)) = (1 / 2) * ∫ u, g (y - ε * u) * φ_1''(u)`. -/
theorem tanakaMollSecond_conv_eq (g : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ a : ℝ, g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε y) =
      (1 / 2 : ℝ) * ∫ u : ℝ, g (y - ε * u) * tanakaMollSecond 0 1 u := by
  have hrew : (fun a : ℝ ↦ g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε y)) =
      fun a : ℝ ↦ (1 / 2 : ℝ) * (ε⁻¹ * (g a * tanakaMollSecond 0 1 ((y - a) / ε))) := by
    ext a; rw [tanakaMollSecond_scale a hε y]; ring
  rw [hrew, integral_const_mul, integral_const_mul]
  congr 1
  have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.univ) (f := fun u : ℝ ↦ y - ε * u) (f' := fun _ ↦ -ε)
    (g := fun a ↦ g a * tanakaMollSecond 0 1 ((y - a) / ε))
    MeasurableSet.univ
    (fun u _ ↦ (((hasDerivAt_const u y).sub ((hasDerivAt_id u).const_mul ε)).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun u₁ _ u₂ _ h ↦ by linarith [mul_left_cancel₀ hε.ne' (by linarith : ε * u₁ = ε * u₂)])
  have himg : (fun u : ℝ ↦ y - ε * u) '' Set.univ = Set.univ := by
    ext a; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨(y - a) / ε, by field_simp [hε.ne']; ring⟩
  rw [himg, setIntegral_univ, setIntegral_univ] at hm
  rw [hm]
  simp only [abs_neg, abs_of_pos hε, smul_eq_mul]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [show (y - (y - ε * u)) / ε = u by field_simp [hε.ne']; ring]

/-- **Unconditional approximate-identity limit** for ANY bounded continuous `g : ℝ → ℝ`:
`∫ a, g a * ((1 / 2) * tanakaMollSecond a ε y) → g y` as `ε → 0⁺`. -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Approximate-identity convergence of the Tanaka mollifier)"
  (relation := adapted)]
theorem tanakaMollSecond_conv_tendsto {g : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ M) (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ a : ℝ, g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε y))
      (𝓝[>] 0) (𝓝 (g y)) := by
  have hrew : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ a : ℝ, g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε y) =
      (1 / 2 : ℝ) * ∫ u : ℝ, g (y - ε * u) * tanakaMollSecond 0 1 u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact tanakaMollSecond_conv_eq g hε y
  rw [tendsto_congr' hrew]
  have htarget : g y = (1 / 2 : ℝ) * ∫ u : ℝ, g y * tanakaMollSecond 0 1 u := by
    rw [integral_const_mul, tanakaMoll_second_integral_eq_two 0 one_pos]; ring
  have hconv : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ u : ℝ, g (y - ε * u) * tanakaMollSecond 0 1 u)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ∫ u : ℝ, g y * tanakaMollSecond 0 1 u)) := by
    refine (tendsto_integral_filter_of_dominated_convergence (fun u ↦ M * tanakaMollSecond 0 1 u)
      (F := fun ε u ↦ g (y - ε * u) * tanakaMollSecond 0 1 u)
      (Eventually.of_forall fun ε ↦
        ((hgc.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
          continuous_tanakaMollSecond_unit).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
        exact mul_le_mul_of_nonneg_right (hgb _) (tanakaMollSecond_pos 0 one_pos u).le)
      (tanakaMollSecond_unit_integrable.const_mul M)
      (ae_of_all _ fun u ↦ by
        have hc : Continuous fun ε : ℝ ↦ g (y - ε * u) * tanakaMollSecond 0 1 u :=
          (hgc.comp (continuous_const.sub (continuous_id.mul continuous_const))).mul
            continuous_const
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)).const_mul
      (1 / 2 : ℝ)
  exact htarget ▸ hconv

/-! ### 2. Unconditional mollified occupation-time formula (Fubini + DCT) -/

/-- **Unconditional mollified occupation-time Fubini identity** for ANY continuous path
`w : ℝ → ℝ`, `t ≥ 0`, `ε > 0`, and bounded continuous `g : ℝ → ℝ`. -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Fubini identity for the mollified occupation-time formula)"
  (relation := adapted)]
theorem tanaka_moll_occupation_fubini {w g : ℝ → ℝ} {M t ε : ℝ}
    (hM : 0 ≤ M) (hwc : Continuous w) (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ M)
    (_ht : 0 ≤ t) (hε : 0 < ε) :
    ∫ a : ℝ, g a * ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, tanakaMollSecond a ε (w s)) =
      ∫ s in Set.Ioc 0 t,
        (1 / 2 : ℝ) * ∫ u : ℝ, g (w s - ε * u) * tanakaMollSecond 0 1 u := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.1 * ((1 / 2 : ℝ) * tanakaMollSecond p.1 ε (w p.2)))
      (volume.prod (volume.restrict (Set.Ioc 0 t))) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        g p.1 * ((1 / 2 : ℝ) * tanakaMollSecond p.1 ε (w p.2)) :=
      (hgc.comp continuous_fst).mul (continuous_const.mul (continuous_tanakaMollSecond_prod hwc hε))
    have hdom_a : ∀ s : ℝ, ∫⁻ a : ℝ,
        ENNReal.ofReal (|g a| * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))) ∂volume ≤
        ENNReal.ofReal M := fun s ↦ by
      have hi : Integrable (fun a : ℝ ↦ M * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))) volume := by
        have h1 : Integrable (fun a : ℝ ↦
            (1 / 2 : ℝ) * (ε⁻¹ * tanakaMollSecond 0 1 ((w s - a) / ε)))
            volume := by
          have := (tanakaMollSecond_unit_integrable.comp_mul_left'
            (inv_ne_zero hε.ne')).comp_sub_left
            (w s)
          exact ((this.congr (ae_of_all _ fun a ↦ by
            dsimp only [Function.comp_def]; rw [show ε⁻¹ * (w s - a) = (w s - a) / ε by ring]
          )).const_mul ε⁻¹).const_mul (1 / 2)
        have h2 : Integrable (fun a : ℝ ↦ (1 / 2 : ℝ) * tanakaMollSecond a ε (w s)) volume :=
          h1.congr (ae_of_all _ fun a ↦ by dsimp only; rw [tanakaMollSecond_scale a hε (w s)])
        exact h2.const_mul M
      have hval : ∫ a : ℝ, M * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s)) = M := by
        have := tanakaMollSecond_conv_eq (fun _ ↦ M) hε (w s)
        rw [this, integral_const_mul, tanakaMoll_second_integral_eq_two 0 one_pos]; ring
      calc ∫⁻ a : ℝ, ENNReal.ofReal (|g a| * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))) ∂volume
          ≤ ∫⁻ a : ℝ, ENNReal.ofReal (M * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))) ∂volume :=
            lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hgb a)
                (mul_nonneg (by norm_num) (tanakaMollSecond_pos a hε (w s)).le))
        _ = ENNReal.ofReal (∫ a : ℝ, M * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))) :=
            (ofReal_integral_eq_lintegral_ofReal hi
              (ae_of_all _ fun a ↦ mul_nonneg hM
                (mul_nonneg (by norm_num) (tanakaMollSecond_pos a hε (w s)).le))).symm
        _ = ENNReal.ofReal M := by rw [hval]
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hcont.aestronglyMeasurable.enorm]
    calc ∫⁻ s in Set.Ioc 0 t,
          ∫⁻ a : ℝ, ‖g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))‖ₑ ∂volume
        ≤ ∫⁻ _s in Set.Ioc 0 t, ENNReal.ofReal M := by
          refine lintegral_mono fun s ↦ (lintegral_mono fun a ↦ ?_).trans (hdom_a s)
          rw [← ofReal_norm, Real.norm_eq_abs, abs_mul,
            abs_of_pos (mul_pos (by norm_num) (tanakaMollSecond_pos a hε (w s)))]
      _ = ENNReal.ofReal M * ENNReal.ofReal t := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h1 := integral_integral_swap
    (f := fun a s ↦ g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s))) hprod
  have hL : ∫ a : ℝ, ∫ s in Set.Ioc 0 t, g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s)) =
      ∫ a : ℝ, g a * ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, tanakaMollSecond a ε (w s)) := by
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only; rw [integral_const_mul, integral_const_mul]
  have hR : ∫ s in Set.Ioc 0 t, ∫ a : ℝ, g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s)) =
      ∫ s in Set.Ioc 0 t, (1 / 2 : ℝ) * ∫ u : ℝ, g (w s - ε * u) * tanakaMollSecond 0 1 u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact tanakaMollSecond_conv_eq g hε (w s)
  rw [← hL, h1, hR]

/-- **Unconditional mollified occupation-time limit** as `ε → 0⁺` for ANY continuous path
`w : ℝ → ℝ`, `t ≥ 0`, and bounded continuous `g : ℝ → ℝ`:
`∫ a, g a * ((1 / 2) * ∫ s in Ioc 0 t, φ_{ε, a}''(w s)) → ∫ s in Ioc 0 t, g (w s)`. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Occupation-time formula limit for continuous paths)"
  (relation := adapted)]
theorem tanaka_moll_occupation_tendsto {w g : ℝ → ℝ} {M t : ℝ}
    (hM : 0 ≤ M) (hwc : Continuous w) (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ M)
    (ht : 0 ≤ t) :
    Tendsto
      (fun ε : ℝ ↦ ∫ a : ℝ, g a * ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, tanakaMollSecond a ε (w s)))
      (𝓝[>] 0) (𝓝 (∫ s in Set.Ioc 0 t, g (w s))) := by
  have hrew : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ a : ℝ, g a * ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, tanakaMollSecond a ε (w s)) =
      ∫ s in Set.Ioc 0 t, (1 / 2 : ℝ) * ∫ u : ℝ, g (w s - ε * u) * tanakaMollSecond 0 1 u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact tanaka_moll_occupation_fubini hM hwc hgc hgb ht hε
  rw [tendsto_congr' hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Eventually.of_forall fun ε ↦ by
      have hm : Continuous fun s : ℝ ↦
          (1 / 2 : ℝ) * ∫ u : ℝ, g (w s - ε * u) * tanakaMollSecond 0 1 u := by
        refine continuous_const.mul (continuous_of_dominated
          (bound := fun u ↦ M * tanakaMollSecond 0 1 u)
          (fun s ↦ ((hgc.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
            continuous_tanakaMollSecond_unit).aestronglyMeasurable)
          (fun s ↦ ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
            exact mul_le_mul_of_nonneg_right (hgb _) (tanakaMollSecond_pos 0 one_pos u).le)
          (tanakaMollSecond_unit_integrable.const_mul M)
          (ae_of_all _ fun u ↦
            (hgc.comp (hwc.sub continuous_const)).mul continuous_const))
      exact hm.aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |∫ u : ℝ, g (w s - ε * u) * tanakaMollSecond 0 1 u|
          ≤ (1 / 2 : ℝ) * ∫ u : ℝ, |g (w s - ε * u) * tanakaMollSecond 0 1 u| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∫ u : ℝ, M * tanakaMollSecond 0 1 u := by
            refine mul_le_mul_of_nonneg_left (integral_mono ?_
              (tanakaMollSecond_unit_integrable.const_mul M) fun u ↦ ?_) (by norm_num)
            · refine (tanakaMollSecond_unit_integrable.const_mul M).mono'
                (((hgc.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
                  continuous_tanakaMollSecond_unit).abs).aestronglyMeasurable
                (ae_of_all _ fun u ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul,
                    abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
                  exact mul_le_mul_of_nonneg_right (hgb _) (tanakaMollSecond_pos 0 one_pos u).le)
            · rw [abs_mul, abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
              exact mul_le_mul_of_nonneg_right (hgb _) (tanakaMollSecond_pos 0 one_pos u).le
        _ = M := by
            rw [integral_const_mul, tanakaMoll_second_integral_eq_two 0 one_pos]; ring)
    (integrableOn_const (hs := by simp [Real.volume_Ioc]))
    (ae_of_all _ fun s ↦ by
      have hconv := tanakaMollSecond_conv_tendsto hM hgc hgb (w s)
      have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ∫ a : ℝ, g a * ((1 / 2 : ℝ) * tanakaMollSecond a ε (w s)) =
          (1 / 2 : ℝ) * ∫ u : ℝ, g (w s - ε * u) * tanakaMollSecond 0 1 u := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact tanakaMollSecond_conv_eq g hε (w s)
      exact (tendsto_congr' heq).mp hconv)

/-! ### 3. Local-time nonnegativity, monotonicity & exact Meyer–Tanaka formulas -/

/-- Nonnegativity of `tanakaLocalTime` from any nonnegative mollified pre-limit sequence. -/
theorem tanakaLocalTime_nonneg_of_limit {a w0 wt it : ℝ} {Lseq : ℝ → ℝ}
    (hnn : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ Lseq ε)
    (hlim : Tendsto Lseq (𝓝[>] 0) (𝓝 (tanakaLocalTime a w0 wt it))) :
    0 ≤ tanakaLocalTime a w0 wt it :=
  ge_of_tendsto hlim hnn

/-- Monotonicity of `tanakaLocalTime` from a monotone mollified pre-limit sequence. -/
theorem tanakaLocalTime_mono_of_limit {a w0 ws wt is it : ℝ} {Ls Lt : ℝ → ℝ}
    (hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, Ls ε ≤ Lt ε)
    (hls : Tendsto Ls (𝓝[>] 0) (𝓝 (tanakaLocalTime a w0 ws is)))
    (hlt : Tendsto Lt (𝓝[>] 0) (𝓝 (tanakaLocalTime a w0 wt it))) :
    tanakaLocalTime a w0 ws is ≤ tanakaLocalTime a w0 wt it :=
  le_of_tendsto_of_tendsto hls hlt hle

/-- **Exact positive-part Tanaka formula** (from `max y 0 = (y + |y|) / 2`):
`(W_t - a)⁺ = (W_0 - a)⁺ + ½ ((W_t - W_0) + I_t) + L_t^a`. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Positive-part Tanaka formula)" (relation := adapted)]
theorem tanaka_posPart_exact (a w0 wt it : ℝ) :
    max (wt - a) 0 = max (w0 - a) 0 + (1 / 2) * ((wt - w0) + it) +
      tanakaLocalTime a w0 wt it := by
  have hm : ∀ y : ℝ, max y 0 = (y + |y|) / 2 := fun y ↦ by
    rcases le_total y 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [hm (wt - a), hm (w0 - a)]
  unfold tanakaLocalTime; ring

/-- **Exact negative-part Tanaka formula** (from `max (-y) 0 = (|y| - y) / 2`):
`(W_t - a)⁻ = (W_0 - a)⁻ - ½ ((W_t - W_0) - I_t) + L_t^a`. -/
theorem tanaka_negPart_exact (a w0 wt it : ℝ) :
    max (a - wt) 0 = max (a - w0) 0 - (1 / 2) * ((wt - w0) - it) +
      tanakaLocalTime a w0 wt it := by
  have hm : ∀ y : ℝ, max (-y) 0 = (|y| - y) / 2 := fun y ↦ by
    rcases le_total y 0 with h | h
    · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
  have e1 := hm (wt - a); rw [neg_sub] at e1
  have e2 := hm (w0 - a); rw [neg_sub] at e2
  rw [e1, e2]
  unfold tanakaLocalTime; ring

/-- **Exact Meyer–Tanaka formula for finite convex piecewise-linear functions:**
for `f(x) = b + c * x + ∑ i ∈ s, d i * |x - a i|`,
`f(w_t) - f(w_0) = c * (w_t - w_0) + ∑ i ∈ s, d i * I_i + 2 * ∑ i ∈ s, d i * L_t^{a_i}`! -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Meyer–Tanaka formula for convex piecewise-linear functions)"
  (relation := adapted)]
theorem meyer_tanaka_piecewise_linear {ι : Type*} (s : Finset ι)
    (b c w0 wt : ℝ) (d a it : ι → ℝ) :
    (b + c * wt + ∑ i ∈ s, d i * |wt - a i|) -
    (b + c * w0 + ∑ i ∈ s, d i * |w0 - a i|) =
    c * (wt - w0) + (∑ i ∈ s, d i * it i) +
      2 * ∑ i ∈ s, d i * tanakaLocalTime (a i) w0 wt (it i) := by
  have hsum : (∑ i ∈ s, d i * |wt - a i|) - (∑ i ∈ s, d i * |w0 - a i|) =
      (∑ i ∈ s, d i * it i) + 2 * ∑ i ∈ s, d i * tanakaLocalTime (a i) w0 wt (it i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tanaka_formula_exact (a i) w0 wt (it i)]; ring
  linarith

end OptimizationDynamics.OptimalControl.Stochastic.TanakaOccupationTime
