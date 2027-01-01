/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.OptimalControl.Stochastic.TimeDependentDynkin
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
`∫ a, g a * ((1 / 2) * tanakaMollSecond a ε y) → g y` as `ε → 0⁺`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`w : ℝ → ℝ`, `t ≥ 0`, `ε > 0`, and bounded continuous `g : ℝ → ℝ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`∫ a, g a * ((1 / 2) * ∫ s in Ioc 0 t, φ_{ε, a}''(w s)) → ∫ s in Ioc 0 t, g (w s)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`(W_t - a)⁺ = (W_0 - a)⁺ + ½ ((W_t - W_0) + I_t) + L_t^a`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`f(w_t) - f(w_0) = c * (w_t - w_0) + ∑ i ∈ s, d i * I_i + 2 * ∑ i ∈ s, d i * L_t^{a_i}`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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

/-! ### 4. Actual Brownian Occupation-Times, Occupation-Density & Meyer–Tanaka (`wienerMeasure`) -/

section BrownianOccupationTime

open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral

/-- **Pathwise Occupation-Times Limit on Actual Brownian Motion (`wienerMeasure`):**
for ANY bounded continuous `g : ℝ → ℝ` and ANY `t : ℝ≥0`, almost every Brownian path `ω` obeys
`∫ a, g a * ((1 / 2) * ∫ s in (0, t], tanakaMollSecond a ε (ω s)) → ∫ s in (0, t], g (ω s)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Pathwise Brownian occupation-time limit on wienerMeasure)"
  (relation := adapted)]
theorem brownian_occupation_time_pathwise_ae {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ M) (t : ℝ≥0) :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      Tendsto (fun ε : ℝ ↦
        ∫ a : ℝ, g a * ((1 / 2 : ℝ) *
          ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), tanakaMollSecond a ε (ω (Real.toNNReal s))))
        (𝓝[>] 0)
        (𝓝 (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g (ω (Real.toNNReal s)))) :=
  ae_of_all _ fun ω ↦
    tanaka_moll_occupation_tendsto hM (ω.continuous.comp continuous_real_toNNReal)
      hgc hgb t.coe_nonneg

/-- **Exact Brownian Occupation-Density Expectation Formula (`wienerMeasure`):**
links the **ACTUAL** `brownianLocalTime T a t` directly to `∫₀ᵗ g(W_s) ds` for **ANY**
compactly supported continuous `g : ℝ → ℝ` and `t ≤ T`:
`2 * ∫ a, g a * E[brownianLocalTime T a t] = E[∫₀ᵗ g(W_s) ds]` (Karatzas–Shreve Cor. 3.7.6)!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Exact Brownian occupation-density identity on wienerMeasure)"
  (relation := adapted)]
theorem brownian_occupation_density_expectation {T t : ℝ≥0} (htT : t ≤ T)
    {g : ℝ → ℝ} (hgc : Continuous g) (hsupp : HasCompactSupport g) :
    2 * ∫ a : ℝ, g a * (∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure) =
      ∫ ω : C(ℝ≥0, ℝ),
        (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g (ω (Real.toNNReal s))) ∂wienerMeasure := by
  obtain ⟨M, hM_bd⟩ := hsupp.exists_bound_of_continuous hgc
  set Mg := max M 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hgb : ∀ x, |g x| ≤ Mg := fun x ↦ by
    have := hM_bd x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  let Lε (ε : ℝ) (a : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    (1 / 2 : ℝ) * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), tanakaMollSecond a ε (ω (Real.toNNReal s))
  -- Step 1: `∫ ω, ∫ a, g a * Lε ε a ω → ∫ ω, ∫₀ᵗ g(ω s) ds` by DCT in `ω`.
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ ω : C(ℝ≥0, ℝ), (∫ a : ℝ, g a * Lε ε a ω) ∂wienerMeasure)
      (𝓝[>] 0)
      (𝓝 (∫ ω : C(ℝ≥0, ℝ),
        (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g (ω (Real.toNNReal s))) ∂wienerMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Mg * (t : ℝ))
      (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hrew : (fun ω : C(ℝ≥0, ℝ) ↦ ∫ a : ℝ, g a * Lε ε a ω) = fun ω ↦
            ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (1 / 2 : ℝ) *
              ∫ u : ℝ, g (ω (Real.toNNReal s) - ε * u) * tanakaMollSecond 0 1 u :=
          funext fun ω ↦ tanaka_moll_occupation_fubini hMg_nn
            (ω.continuous.comp continuous_real_toNNReal) hgc hgb t.coe_nonneg hε
        rw [hrew]
        have hcm : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ (1 / 2 : ℝ) *
            ∫ u : ℝ, g (p.1 (Real.toNNReal p.2) - ε * u) * tanakaMollSecond 0 1 u) :=
          continuous_const.mul (continuous_of_dominated
            (bound := fun u ↦ Mg * tanakaMollSecond 0 1 u)
            (fun p ↦ ((hgc.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
              continuous_tanakaMollSecond_unit).aestronglyMeasurable)
            (fun p ↦ ae_of_all _ fun u ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
              exact mul_le_mul_of_nonneg_right (hgb _) (tanakaMollSecond_pos 0 one_pos u).le)
            (tanakaMollSecond_unit_integrable.const_mul Mg)
            (ae_of_all _ fun u ↦
              (hgc.comp ((continuous_eval.comp (continuous_fst.prodMk
                (continuous_real_toNNReal.comp continuous_snd))).sub continuous_const)).mul
                continuous_const))
        exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
          hcm.stronglyMeasurable).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact ae_of_all _ fun ω ↦ by
          have hfub_w := tanaka_moll_occupation_fubini hMg_nn
            (ω.continuous.comp continuous_real_toNNReal) hgc hgb t.coe_nonneg hε
          dsimp only [Function.comp_def] at hfub_w
          dsimp only [Lε]; rw [Real.norm_eq_abs, hfub_w]
          calc |∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (1 / 2 : ℝ) *
                  ∫ u : ℝ, g (ω (Real.toNNReal s) - ε * u) * tanakaMollSecond 0 1 u|
              ≤ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), |(1 / 2 : ℝ) *
                  ∫ u : ℝ, g (ω (Real.toNNReal s) - ε * u) * tanakaMollSecond 0 1 u| :=
                  abs_integral_le_integral_abs
            _ ≤ ∫ _s in Set.Ioc (0 : ℝ) (t : ℝ), Mg := by
                  refine setIntegral_mono_on ?_
                    (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun s _ ↦ ?_
                  · have hc : Continuous fun s : ℝ ↦ |(1 / 2 : ℝ) *
                        ∫ u : ℝ, g (ω (Real.toNNReal s) - ε * u) * tanakaMollSecond 0 1 u| :=
                      (continuous_const.mul (continuous_of_dominated
                        (bound := fun u ↦ Mg * tanakaMollSecond 0 1 u)
                        (fun s ↦ ((hgc.comp (continuous_const.sub
                          (continuous_const.mul continuous_id))).mul
                          continuous_tanakaMollSecond_unit).aestronglyMeasurable)
                        (fun s ↦ ae_of_all _ fun u ↦ by
                          rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, Function.comp_def]
                          rw [abs_mul, abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
                          exact mul_le_mul_of_nonneg_right (hgb _)
                            (tanakaMollSecond_pos 0 one_pos u).le)
                        (tanakaMollSecond_unit_integrable.const_mul Mg)
                        (ae_of_all _ fun u ↦
                          (hgc.comp ((ω.continuous.comp continuous_real_toNNReal).sub
                            continuous_const)).mul continuous_const))).abs
                    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                      Set.Ioc_subset_Icc_self
                  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                    calc (1 / 2 : ℝ) * |∫ u : ℝ, g (ω (Real.toNNReal s) - ε * u) *
                            tanakaMollSecond 0 1 u|
                        ≤ (1 / 2 : ℝ) * ∫ u : ℝ, Mg * tanakaMollSecond 0 1 u := by
                            refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
                              (integral_mono ?_ (tanakaMollSecond_unit_integrable.const_mul Mg)
                                fun u ↦ by
                                  rw [abs_mul, abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
                                  exact mul_le_mul_of_nonneg_right (hgb _)
                                    (tanakaMollSecond_pos 0 one_pos u).le)) (by norm_num)
                            exact (tanakaMollSecond_unit_integrable.const_mul Mg).mono'
                              (((hgc.comp (continuous_const.sub
                                (continuous_const.mul continuous_id))).mul
                                continuous_tanakaMollSecond_unit).abs).aestronglyMeasurable
                              (ae_of_all _ fun u ↦ by
                                rw [Real.norm_eq_abs, abs_abs, abs_mul,
                                  abs_of_pos (tanakaMollSecond_pos 0 one_pos u)]
                                exact mul_le_mul_of_nonneg_right (hgb _)
                                  (tanakaMollSecond_pos 0 one_pos u).le)
                      _ = Mg := by
                            rw [integral_const_mul, tanakaMoll_second_integral_eq_two 0 one_pos]
                            ring
            _ = Mg * (t : ℝ) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
                    ENNReal.toReal_ofReal t.coe_nonneg]; ring)
      (integrable_const _)
      (brownian_occupation_time_pathwise_ae hMg_nn hgc hgb t)
  -- Clean direct DCT in `a` via `E[Lε ε a] → 2 * E[brownianLocalTime T a t]`!
  have hEL_conv : ∀ a : ℝ,
      Tendsto (fun ε : ℝ ↦ ∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure)
        (𝓝[>] 0) (𝓝 (2 * ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure)) := fun a ↦ by
    have hL2 := (tanaka_brownian_local_time_l2_tendsto htT a).2
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hev := (Metric.tendsto_nhds.mp hL2) ((δ / 2) ^ 2) (sq_pos_of_pos (half_pos hδ))
    filter_upwards [self_mem_nhdsWithin, hev] with ε (hε : 0 < ε) hε_bd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hε_bd
    have hconv_s : ∀ ω : C(ℝ≥0, ℝ), (1 / 2 : ℝ) * Lε ε a ω =
        (1 / 4 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s)
          ∂brownianTimeMeasure := fun ω ↦ by
      have hi_eq : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), tanakaMollSecond a ε (ω (Real.toNNReal s)) =
          ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s) ∂brownianTimeMeasure := by
        simpa [Real.toNNReal_coe] using
          (timeMeasure_integral_Ioc
            0 t (fun s ↦ tanakaMollSecond a ε (ω (Real.toNNReal s)))).symm
      dsimp [Lε]; rw [hi_eq]; ring
    have hdiff_i : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
        (1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) wienerMeasure := by
      have hm := tanaka_moll_brownian_ae htT a hε
      have hi1 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
          (1 / 2 : ℝ) * ((tanakaMoll a ε (ω t) - |ω t - a|) -
            (tanakaMoll a ε (ω 0) - |ω 0 - a|))) wienerMeasure := by
        have hcm : Continuous (tanakaMoll a ε) := by
          unfold tanakaMoll
          exact (((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt
        have hcont : Continuous (fun ω : C(ℝ≥0, ℝ) ↦
            (1 / 2 : ℝ) * ((tanakaMoll a ε (ω t) - |ω t - a|) -
              (tanakaMoll a ε (ω 0) - |ω 0 - a|))) :=
          continuous_const.mul
            (((hcm.comp (continuous_eval_const t)).sub
              (((continuous_eval_const t).sub continuous_const).abs)).sub
              ((hcm.comp (continuous_eval_const 0)).sub
                (((continuous_eval_const 0).sub continuous_const).abs)))
        exact (integrable_const (ε / 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have h1 := tanakaMoll_approx_abs a hε.le (ω t)
          have h0 := tanakaMoll_approx_abs a hε.le (ω 0)
          have hd : |(tanakaMoll a ε (ω t) - |ω t - a|) - (tanakaMoll a ε (ω 0) - |ω 0 - a|)| ≤ ε :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          linarith)
      have hi2 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
          (1 / 2 : ℝ) * (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
            wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)) wienerMeasure :=
        ((((Lp.memLp (wienerItoIntegralAt T t (tanakaMollPred T a ε hε))).integrable
          one_le_two).congr (wienerItoIntegralProcess_modification T
            (tanakaMollPred T a ε hε) htT).symm).sub
          (((Lp.memLp (wienerItoIntegralAt T t (tanakaSgnPred T a))).integrable
            one_le_two).congr (wienerItoIntegralProcess_modification T
              (tanakaSgnPred T a) htT).symm)).const_mul (1 / 2)
      exact (hi1.sub hi2).congr (hm.mono fun ω hω ↦ by
        change _ - _ = (1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω
        rw [hconv_s ω]; unfold brownianLocalTime; linarith)
    set m := ∫ ω : C(ℝ≥0, ℝ), ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) ∂wienerMeasure
    have h1 := integral_nonneg (μ := wienerMeasure)
      (f := fun ω ↦ (((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) - m) ^ 2)
      fun _ ↦ sq_nonneg _
    have heq_m : m = (1 / 2 : ℝ) * (∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure) -
        ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure := by
      have hi_L : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ brownianLocalTime T a t ω) wienerMeasure := by
        have hlaw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval t
        have hi_wt : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ ω t) wienerMeasure := by
          have h2 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 t) :=
            (memLp_id_gaussianReal (μ := 0) (v := t) 1).integrable le_rfl
          rw [← hlaw.map_eq] at h2
          exact (integrable_map_measure h2.aestronglyMeasurable
            (ContinuousMap.measurable_eval t).aemeasurable).mp h2
        have hi_abs : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ |ω t - a|) wienerMeasure :=
          (hi_wt.sub (integrable_const a)).abs
        have hi_I := ((Lp.memLp (wienerItoIntegralAt T t (tanakaSgnPred T a))).integrable
          one_le_two).congr (wienerItoIntegralProcess_modification T (tanakaSgnPred T a) htT).symm
        exact (((hi_abs.sub (integrable_const |0 - a|)).sub hi_I).const_mul (1 / 2)).congr
          (wiener_eval_zero_ae.mono fun ω h0 ↦ by
            change (1 / 2 : ℝ) * (|ω t - a| - |0 - a| -
              wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) = brownianLocalTime T a t ω
            unfold brownianLocalTime; rw [h0])
      have hi_half : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ (1 / 2 : ℝ) * Lε ε a ω) wienerMeasure :=
        (hdiff_i.add hi_L).congr (ae_of_all _ fun ω ↦ by
          change ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) +
            brownianLocalTime T a t ω = _; ring)
      rw [show m = (∫ ω : C(ℝ≥0, ℝ), (1 / 2 : ℝ) * Lε ε a ω ∂wienerMeasure) -
          ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure from
            integral_sub hi_half hi_L, integral_const_mul]
    have hi_sq' : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
        ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) ^ 2) wienerMeasure := by
      have hm := tanaka_moll_brownian_ae htT a hε
      have hlp := (Lp.memLp (wienerItoIntegralAt T t (tanakaMollPred T a ε hε))).sub
        (Lp.memLp (wienerItoIntegralAt T t (tanakaSgnPred T a)))
      exact ((integrable_const ((1 / 2 : ℝ) * ε ^ 2)).add
        ((hlp.integrable_norm_pow (by norm_num)).congr (by
          filter_upwards [wienerItoIntegralProcess_modification T (tanakaMollPred T a ε hε) htT,
            wienerItoIntegralProcess_modification T (tanakaSgnPred T a) htT] with ω h1 h2
          rw [Pi.sub_apply, ← h1, ← h2, Real.norm_eq_abs, sq_abs]) |>.const_mul (1 / 2))).mono'
        (hdiff_i.aestronglyMeasurable.pow 2)
        (hm.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hconv_s ω]
          have h1 := tanakaMoll_approx_abs a hε.le (ω t)
          have h0 := tanakaMoll_approx_abs a hε.le (ω 0)
          have hd : |(tanakaMoll a ε (ω t) - |ω t - a|) - (tanakaMoll a ε (ω 0) - |ω 0 - a|)| ≤ ε :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have he : (1 / 4 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s)
                ∂brownianTimeMeasure - brownianLocalTime T a t ω =
              (1 / 2 : ℝ) * ((tanakaMoll a ε (ω t) - |ω t - a|) -
                (tanakaMoll a ε (ω 0) - |ω 0 - a|)) -
              (1 / 2 : ℝ) * (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
                wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) := by
            unfold brownianLocalTime; linarith
          rw [he]
          have hsq : ((tanakaMoll a ε (ω t) - |ω t - a|) -
              (tanakaMoll a ε (ω 0) - |ω 0 - a|)) ^ 2 ≤ ε ^ 2 := by nlinarith [abs_le.mp hd]
          have hmix := sq_nonneg (((tanakaMoll a ε (ω t) - |ω t - a|) -
              (tanakaMoll a ε (ω 0) - |ω 0 - a|)) +
            (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
              wienerItoIntegralProcess T (tanakaSgnPred T a) t ω))
          have hle_pt : (1 / 2 * ((tanakaMoll a ε (ω t) - |ω t - a|) -
              (tanakaMoll a ε (ω 0) - |ω 0 - a|)) -
            1 / 2 * (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
              wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)) ^ 2 ≤
            1 / 2 * ε ^ 2 +
            1 / 2 * (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
              wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 := by
            linarith [hsq, hmix]
          exact hle_pt)
    have hexp : ∫ ω : C(ℝ≥0, ℝ),
          (((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) - m) ^ 2 ∂wienerMeasure =
        (∫ ω : C(ℝ≥0, ℝ), ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) ^ 2
          ∂wienerMeasure) - m ^ 2 := by
      have hrew : (fun ω ↦ (((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) - m) ^ 2) =
          fun ω ↦ (((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) ^ 2 -
            2 * m * ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω)) + m ^ 2 :=
        funext fun _ ↦ by ring
      have hsub_i : Integrable (fun ω ↦
          ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) ^ 2 -
            2 * m * ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω)) wienerMeasure :=
        hi_sq'.sub (hdiff_i.const_mul (2 * m))
      rw [hrew, integral_add hsub_i (integrable_const (m ^ 2)),
        integral_sub hi_sq' (hdiff_i.const_mul (2 * m)), integral_const_mul, integral_const]
      simp [m]; ring
    have hmsq_lt : m ^ 2 < (δ / 2) ^ 2 := by
      have hconv_eq : ∫ ω, ((1 / 2 : ℝ) * Lε ε a ω - brownianLocalTime T a t ω) ^ 2
            ∂wienerMeasure =
          ∫ ω, ((1 / 4 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s)
            ∂brownianTimeMeasure - brownianLocalTime T a t ω) ^ 2 ∂wienerMeasure :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hconv_s ω])
      linarith
    have hm_lt : |m| < δ / 2 := by nlinarith [sq_abs m, abs_nonneg m]
    rw [Real.dist_eq, show (∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure) -
        2 * ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure = 2 * m by linarith,
      abs_mul, abs_of_pos two_pos]
    linarith
  -- Step 3: Swap Fubini & DCT in `a` on the compact support of `g`!
  have hEL_bd : ∀ a : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      |∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure| ≤ 2 * Real.sqrt ((t : ℝ) / (2 * Real.pi)) + 1 := by
    intro a ε hε hε1
    have hnn : 0 ≤ ∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure :=
      integral_nonneg fun ω ↦ mul_nonneg (by norm_num)
        (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ (tanakaMollSecond_pos a hε _).le)
    rw [abs_of_nonneg hnn]
    have hm := tanaka_moll_brownian_ae htT a hε
    have hI0 : ∫ ω : C(ℝ≥0, ℝ), wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω
        ∂wienerMeasure = 0 :=
      wienerItoIntegralProcess_integral_eq_zero htT (tanakaMollPred T a ε hε)
    have hpw : (fun ω : C(ℝ≥0, ℝ) ↦ Lε ε a ω) ≤ᵐ[wienerMeasure]
        fun ω ↦ |ω t| + ε - wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω := by
      filter_upwards [hm, wiener_eval_zero_ae] with ω hω h0
      have hconv : ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), tanakaMollSecond a ε (ω (Real.toNNReal s)) =
          ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s) ∂brownianTimeMeasure := by
        simpa [Real.toNNReal_coe] using
          (timeMeasure_integral_Ioc
            0 t (fun s ↦ tanakaMollSecond a ε (ω (Real.toNNReal s)))).symm
      dsimp [Lε]; rw [hconv]
      have h1 := (tanakaMoll_approx_abs a hε.le (ω t)).2
      have h2 := (tanakaMoll_approx_abs a hε.le (ω 0)).1
      have h4 : |ω t - a| - |ω 0 - a| ≤ |ω t| := by
        have := abs_sub_abs_le_abs_sub (ω t - a) (-a)
        simp only [h0, zero_sub, abs_neg, sub_neg_eq_add, sub_add_cancel] at this ⊢
        linarith
      linarith
    have hlaw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval t
    have hi_abs : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ |ω t|) wienerMeasure := by
      have h2 : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 t) :=
        (memLp_id_gaussianReal (μ := 0) (v := t) 1).integrable le_rfl |>.abs
      rw [← hlaw.map_eq] at h2
      exact (integrable_map_measure h2.aestronglyMeasurable
        (ContinuousMap.measurable_eval t).aemeasurable).mp h2
    have hi_I : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
        wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω) wienerMeasure :=
      ((Lp.memLp (wienerItoIntegralAt T t (tanakaMollPred T a ε hε))).integrable one_le_two).congr
        (wienerItoIntegralProcess_modification T (tanakaMollPred T a ε hε) htT).symm
    have habs : (1 / 2 : ℝ) * ∫ ω : C(ℝ≥0, ℝ), |ω t| ∂wienerMeasure =
        Real.sqrt ((t : ℝ) / (2 * Real.pi)) := by
      have hm : ∫ ω : C(ℝ≥0, ℝ), |ω t| ∂wienerMeasure = ∫ w : ℝ, |w| ∂(gaussianReal 0 t) := by
        rw [← hlaw.map_eq, integral_map (ContinuousMap.measurable_eval t).aemeasurable
          continuous_abs.aestronglyMeasurable]
      rw [hm]; exact tanaka_expected_local_time_zero t
    have hLε_i : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Lε ε a ω) wienerMeasure :=
      ((hi_abs.add (integrable_const ε)).sub hi_I).mono'
        (by
          have hsc : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦
              tanakaMollSecond a ε (p.1 (Real.toNNReal p.2))) :=
            (continuous_tanakaMollSecond a hε).comp
              (continuous_eval.comp (continuous_fst.prodMk
                (continuous_real_toNNReal.comp continuous_snd)))
          exact ((MeasureTheory.StronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
            hsc.stronglyMeasurable).aestronglyMeasurable).const_mul _)
        (hpw.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num)
            (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ (tanakaMollSecond_pos a hε _).le))]
          exact hω)
    calc ∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure
        ≤ ∫ ω : C(ℝ≥0, ℝ), (|ω t| + ε -
            wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω) ∂wienerMeasure :=
            integral_mono_ae hLε_i ((hi_abs.add (integrable_const ε)).sub hi_I) hpw
      _ = 2 * Real.sqrt ((t : ℝ) / (2 * Real.pi)) + ε := by
            have h_add : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ |ω t| + ε) wienerMeasure :=
              hi_abs.add (integrable_const ε)
            rw [integral_sub h_add hi_I, integral_add hi_abs (integrable_const ε), hI0,
              sub_zero, integral_const, smul_eq_mul]
            have h1 : wienerMeasure.real Set.univ = 1 := by simp [Measure.real]
            rw [h1, one_mul]; linarith [habs]
      _ ≤ 2 * Real.sqrt ((t : ℝ) / (2 * Real.pi)) + 1 := by linarith
  have hlim2 : Tendsto (fun ε : ℝ ↦
      ∫ a : ℝ, g a * (∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure))
      (𝓝[>] 0)
      (𝓝 (2 * ∫ a : ℝ, g a * ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure)) := by
    let dom : ℝ → ℝ := (tsupport g).indicator
      (fun _ ↦ Mg * (2 * Real.sqrt ((t : ℝ) / (2 * Real.pi)) + 1))
    have hdom_i : Integrable dom volume :=
      (integrableOn_const hsupp.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport g).measurableSet
    have hlim2' := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ)) dom
      (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
        have hsc : Continuous (fun p : ℝ × C(ℝ≥0, ℝ) ↦ Lε ε p.1 p.2) :=
          continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ ε⁻¹)
            (fun p ↦ ((continuous_tanakaMollSecond p.1 hε).comp
              (p.2.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable)
            (fun p ↦ ae_of_all _ fun s ↦ by
              rw [Real.norm_of_nonneg (tanakaMollSecond_pos p.1 hε _).le]
              unfold tanakaMollSecond
              have hd : ε ≤ Real.sqrt ((p.2 (Real.toNNReal s) - p.1) ^ 2 + ε ^ 2) := by
                calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
                  _ ≤ Real.sqrt ((p.2 (Real.toNNReal s) - p.1) ^ 2 + ε ^ 2) :=
                    Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.2 (Real.toNNReal s) - p.1)])
              calc ε ^ 2 / Real.sqrt _ ^ 3 ≤ ε ^ 2 / ε ^ 3 :=
                    div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hε 3)
                      (pow_le_pow_left₀ hε.le hd 3)
                _ = ε⁻¹ := by field_simp [hε.ne'])
            (integrableOn_const (by simp [Real.volume_Ioc]))
            (ae_of_all _ fun s ↦ by
              unfold tanakaMollSecond
              exact continuous_const.div
                (((((continuous_eval_const (Real.toNNReal s)).comp continuous_snd).sub
                  continuous_fst).pow 2 |>.add continuous_const).sqrt.pow 3)
                fun p ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'))
        exact hgc.aestronglyMeasurable.mul
          (MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := wienerMeasure)
            hsc.stronglyMeasurable).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
        exact ae_of_all _ fun a ↦ by
          by_cases ha : a ∈ tsupport g
          · simp only [dom, Set.indicator_of_mem ha, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hgb a) (hEL_bd a hε0 hε1.le) (abs_nonneg _) hMg_nn
          · have hg0 : g a = 0 := image_eq_zero_of_notMem_tsupport ha
            simp [dom, Set.indicator_of_notMem ha, hg0])
      hdom_i
      (ae_of_all _ fun a ↦ (hEL_conv a).const_mul (g a))
    have heq_lim : ∫ a : ℝ, g a * (2 * ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure) =
        2 * ∫ a : ℝ, g a * ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T a t ω ∂wienerMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by ring)
    rwa [heq_lim] at hlim2'
  -- Fubini equality for every `ε > 0`!
  have hfub : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ ω : C(ℝ≥0, ℝ), (∫ a : ℝ, g a * Lε ε a ω) ∂wienerMeasure =
      ∫ a : ℝ, g a * (∫ ω : C(ℝ≥0, ℝ), Lε ε a ω ∂wienerMeasure) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hprod_i : Integrable (fun p : C(ℝ≥0, ℝ) × ℝ ↦ g p.2 * Lε ε p.2 p.1)
        (wienerMeasure.prod volume) := by
      have hsc : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ Lε ε p.2 p.1) :=
        continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ ε⁻¹)
          (fun p ↦ ((continuous_tanakaMollSecond p.2 hε).comp
            (p.1.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable)
          (fun p ↦ ae_of_all _ fun s ↦ by
            rw [Real.norm_of_nonneg (tanakaMollSecond_pos p.2 hε _).le]
            unfold tanakaMollSecond
            have hd : ε ≤ Real.sqrt ((p.1 (Real.toNNReal s) - p.2) ^ 2 + ε ^ 2) := by
              calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
                _ ≤ Real.sqrt ((p.1 (Real.toNNReal s) - p.2) ^ 2 + ε ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1 (Real.toNNReal s) - p.2)])
            calc ε ^ 2 / Real.sqrt _ ^ 3 ≤ ε ^ 2 / ε ^ 3 :=
                  div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hε 3)
                    (pow_le_pow_left₀ hε.le hd 3)
              _ = ε⁻¹ := by field_simp [hε.ne'])
          (integrableOn_const (by simp [Real.volume_Ioc]))
          (ae_of_all _ fun s ↦ by
            unfold tanakaMollSecond
            exact continuous_const.div
              (((((continuous_eval_const (Real.toNNReal s)).comp continuous_fst).sub
                continuous_snd).pow 2 |>.add continuous_const).sqrt.pow 3)
              fun p ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'))
      have hdom : Integrable (fun p : C(ℝ≥0, ℝ) × ℝ ↦
          (tsupport g).indicator (fun _ ↦ Mg * ((1 / 2 : ℝ) * (ε⁻¹ * (t : ℝ)))) p.2)
          (wienerMeasure.prod volume) :=
        ((integrableOn_const hsupp.measure_lt_top.ne).integrable_indicator
          (isClosed_tsupport g).measurableSet).comp_snd wienerMeasure
      exact hdom.mono' ((hgc.comp continuous_snd).mul hsc).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          by_cases ha : p.2 ∈ tsupport g
          · simp only [Set.indicator_of_mem ha, Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (hgb p.2) ?_ (abs_nonneg _) hMg_nn
            dsimp [Lε]; rw [abs_of_nonneg (mul_nonneg (by norm_num)
              (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ (tanakaMollSecond_pos _ hε _).le))]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            calc ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), tanakaMollSecond p.2 ε (p.1 (Real.toNNReal s))
                ≤ ∫ _s in Set.Ioc (0 : ℝ) (t : ℝ), ε⁻¹ :=
                  setIntegral_mono_on
                    (((continuous_tanakaMollSecond p.2 hε).comp
                      (p.1.continuous.comp
                        continuous_real_toNNReal)).continuousOn.integrableOn_compact
                      isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
                    (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc fun s _ ↦ by
                      unfold tanakaMollSecond
                      have hd : ε ≤ Real.sqrt ((p.1 (Real.toNNReal s) - p.2) ^ 2 + ε ^ 2) := by
                        calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
                          _ ≤ Real.sqrt ((p.1 (Real.toNNReal s) - p.2) ^ 2 + ε ^ 2) :=
                            Real.sqrt_le_sqrt
                              (by linarith [sq_nonneg (p.1 (Real.toNNReal s) - p.2)])
                      calc ε ^ 2 / Real.sqrt _ ^ 3 ≤ ε ^ 2 / ε ^ 3 :=
                            div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hε 3)
                              (pow_le_pow_left₀ hε.le hd 3)
                        _ = ε⁻¹ := by field_simp [hε.ne']
              _ = ε⁻¹ * (t : ℝ) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
                    ENNReal.toReal_ofReal t.coe_nonneg]; ring
          · simp [Set.indicator_of_notMem ha, image_eq_zero_of_notMem_tsupport ha])
    rw [integral_integral_swap hprod_i]
    exact integral_congr_ae (ae_of_all _ fun a ↦ by dsimp only; rw [integral_const_mul])
  exact tendsto_nhds_unique hlim2 ((tendsto_congr' hfub).mp hlim1)

/-- **Exact positive-part Tanaka formula on actual Brownian motion (`wienerMeasure`).**
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Positive-part Tanaka formula on Brownian motion)" (relation := adapted)]
theorem tanaka_posPart_brownian (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    max (ω t - a) 0 = max (ω 0 - a) 0 +
      (1 / 2 : ℝ) * ((ω t - ω 0) + wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) +
      brownianLocalTime T a t ω :=
  tanaka_posPart_exact a (ω 0) (ω t) (wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)

/-- **Exact negative-part Tanaka formula on actual Brownian motion (`wienerMeasure`).** -/
theorem tanaka_negPart_brownian (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    max (a - ω t) 0 = max (a - ω 0) 0 -
      (1 / 2 : ℝ) * ((ω t - ω 0) - wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) +
      brownianLocalTime T a t ω :=
  tanaka_negPart_exact a (ω 0) (ω t) (wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)

end BrownianOccupationTime

end OptimizationDynamics.OptimalControl.Stochastic.TanakaOccupationTime
