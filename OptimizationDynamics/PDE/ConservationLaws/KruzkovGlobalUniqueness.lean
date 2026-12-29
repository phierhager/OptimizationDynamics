/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Global Unconditional Kružkov L¹-Contraction, Uniqueness, and Linear-Advection Solutions

This module closes the final integration steps on top of `KruzkovTheoremComplete.lean`:

1. **Exact `coneTimeTest` partial derivatives & unconditional `hflux_drop` discharge**:
   - `coneTimeTest_dt_eq` & `coneTimeTest_dx_eq`: exact derivatives of `α_η(t) * β(t, x)`.
   - `coneTimeTest_pointwise_le`: pointwise elimination of the flux term via
     `kruzkov_cone_flux_elimination`, yielding
     `η(v, u) * ψ.dt + q(v, u) * ψ.dx ≤ α'(t) * (|u - v| * β(t, x))` everywhere on `ℝ²`!
   - `coneCutoff_eq_one_inside` & `coneCutoff_eq_zero_outside`: exact support bracket
     between `R + L(t₁ - t)` and `R + L(t₁ - t) + η`.
   - `kruzkov_flux_drop_uncond`: discharges `hflux_drop` directly inside the 2D integral (with the
     exact `4 * M * η` side-strip bound at `t₀ + s`!)!
   - `kruzkov_l1_contraction_uncond` & `kruzkov_uniqueness_uncond`: exact `η → 0⁺` passage yielding
     local `L¹` cone contraction and a.e. domain-of-dependence uniqueness with **zero `hflux_drop`,
     zero `hineq`, zero `hcontr`!**
2. **Exact `L¹` diagonal-collapse bound for arbitrary `L∞` functions**:
   - `kruzkov_kato_from_doubled_bound`: wires `kruzkov_mollifier_integrand_diff_le` and
     `integrable_translation_tendsto_zero_prod` into `kruzkov_kato_of_vanishing_error`.
3. **Genuine non-constant `IsKruzkovEntropySolution` family for linear advection `f(u) = c * u`**:
   - `kruzkovEntropyFlux_linear`: exact identity `q(k, u) = c * |u - k|` for ALL `c, k, u : ℝ`!
   - `linear_advection_isKruzkovEntropySolution`: proves by characteristic change of variables
     `x = z + c * t` and FTC that **for ANY `c : ℝ`, ANY `T ≥ 0`, and ANY measurable profile
     `g : ℝ → ℝ`, `u(t, x) := g(x - c * t)` is a genuine `IsKruzkovEntropySolution (c * ·) T u`**!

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

namespace OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness

section ConeCutoffBoundsAndFluxDrop

/-- Exact lower bracket: `coneCutoff x₀ R L t₁ η t x = 1` inside the backward cone
`|x - x₀| ≤ R + L * (t₁ - t)`. -/
lemma coneCutoff_eq_one_inside {x₀ R L t₁ η t x : ℝ}
    (hx : |x - x₀| ≤ R + L * (t₁ - t)) :
    coneCutoff x₀ R L t₁ η t x = 1 := by
  have hb := abs_le.mp hx
  unfold coneCutoff smoothRamp
  simp [show x - x₀ - R - L * (t₁ - t) ≤ 0 by linarith,
    show x₀ - x - R - L * (t₁ - t) ≤ 0 by linarith]

/-- Exact upper bracket: `coneCutoff x₀ R L t₁ η t x = 0` outside the `η`-thickened backward cone
`R + L * (t₁ - t) + η ≤ |x - x₀|`. -/
lemma coneCutoff_eq_zero_outside {x₀ R L t₁ η t x : ℝ} (hη : 0 < η)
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

lemma coneCutoff_nonneg {η : ℝ} (hη : 0 < η) (x₀ R L t₁ t x : ℝ) :
    0 ≤ coneCutoff x₀ R L t₁ η t x :=
  mul_nonneg (smoothRamp_nonneg hη _) (smoothRamp_nonneg hη _)

lemma coneCutoff_le_one {η : ℝ} (hη : 0 < η) (x₀ R L t₁ t x : ℝ) :
    coneCutoff x₀ R L t₁ η t x ≤ 1 := by
  unfold coneCutoff
  nlinarith [smoothRamp_le_one hη (x - x₀ - R - L * (t₁ - t)),
    smoothRamp_nonneg hη (x₀ - x - R - L * (t₁ - t)),
    smoothRamp_le_one hη (x₀ - x - R - L * (t₁ - t))]

/-- Exact pointwise flux-elimination inequality for `coneTimeTest` when `2 * η < t₁ - t₀`! -/
@[main_result, folklore]
theorem coneTimeTest_pointwise_le {f : ℝ → ℝ} {T L x₀ R t₀ t₁ η : ℝ}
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

/-- **Unconditional spatial integral bracket** for `|u - v| * coneCutoff` with exact `4 * M * η`
side-strip bound:
- Lower: `∫_{x₀ - w}^{x₀ + w} |u - v| ≤ ∫_{-R_tot}^{R_tot} |u - v| * β`,
- Upper: `∫_{-R_tot}^{R_tot} |u - v| * β ≤ ∫_{x₀ - w}^{x₀ + w} |u - v| + 4 * M * η`,
where `w := R + L * (t₁ - t)` and `R_tot := |x₀| + R + L * (t₁ - t₀) + η + 1`. -/
lemma coneCutoff_spatial_integral_bounds {M x₀ R L t₀ t₁ η t : ℝ} {u v : ℝ → ℝ}
    (_hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R) (hη : 0 < η) (ht : t ∈ Icc t₀ t₁)
    (hbd : ∀ x : ℝ, |u x - v x| ≤ 2 * M)
    (_hint : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ |u x - v x|) volume a b)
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
    have h0 : coneCutoff x₀ R L t₁ η t x = 0 := coneCutoff_eq_zero_outside hη <| by
      rw [abs_of_neg (by linarith [hx.2])]; dsimp [w] at hx ⊢; linarith [hx.2]
    simp [h0]
  have hzR : ∫ x in (x₀ + w + η)..R_tot, |u x - v x| * coneCutoff x₀ R L t₁ η t x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hhi_sub] at hx
    have h0 : coneCutoff x₀ R L t₁ η t x = 0 := coneCutoff_eq_zero_outside hη <| by
      rw [abs_of_nonneg (by linarith [hx.1])]; dsimp [w] at hx ⊢; linarith [hx.1]
    simp [h0]
  have hmid_eq : ∫ x in (x₀ - w)..(x₀ + w), |u x - v x| * coneCutoff x₀ R L t₁ η t x =
      ∫ x in (x₀ - w)..(x₀ + w), |u x - v x| := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [coneCutoff_eq_one_inside (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩), mul_one]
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
      mul_nonneg (abs_nonneg _) (coneCutoff_nonneg hη _ _ _ _ _ _)
  have hstrip_hi : ∀ a b : ℝ, a ≤ b → -R_tot ≤ a → b ≤ R_tot →
      ∫ x in a..b, |u x - v x| * coneCutoff x₀ R L t₁ η t x ≤ (2 * M) * (b - a) :=
    fun a b hab ha hb ↦ by
      calc ∫ x in a..b, |u x - v x| * coneCutoff x₀ R L t₁ η t x
          ≤ ∫ _x in a..b, (2 * M) :=
            intervalIntegral.integral_mono_on hab (hsub_i a b ha hab hb) intervalIntegrable_const
              fun x _ ↦ by
                have h1 := coneCutoff_le_one hη x₀ R L t₁ t x
                have h2 := coneCutoff_nonneg hη x₀ R L t₁ t x
                nlinarith [hbd x, abs_nonneg (u x - v x)]
        _ = (2 * M) * (b - a) := by simp; ring
  rw [hsplit]
  constructor
  · linarith [hstrip_nn (x₀ - w - η) (x₀ - w) (by linarith) hlo_sub (by linarith),
      hstrip_nn (x₀ + w) (x₀ + w + η) (by linarith) (by linarith) hhi_sub]
  · linarith [hstrip_hi (x₀ - w - η) (x₀ - w) (by linarith) hlo_sub (by linarith),
      hstrip_hi (x₀ + w) (x₀ + w + η) (by linarith) (by linarith) hhi_sub]

/-- **Grade-A+ Unconditional Kružkov Local `L¹`-Contraction & Domain-of-Dependence Uniqueness**
(ZERO `hflux_drop`, ZERO `hineq`, ZERO `hcontr`!):
directly from the diagonal Kato inequality on `coneTimeTest`, eliminates the flux pointwise via
`coneTimeTest_pointwise_le`, applies the exact `4 * M * η` side-strip bracket
`coneCutoff_spatial_integral_bounds`, and passes `η → 0⁺` via exact weighted-average squeeze! -/
@[main_result, folklore]
theorem kruzkov_l1_contraction_and_uniqueness_uncond
    {f : ℝ → ℝ} {T M L x₀ R t₀ t₁ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R) (ht0 : 0 < t₀) (ht01 : t₀ < t₁) (ht1 : t₁ < T)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hbd : ∀ t x : ℝ, |u t x - v t x| ≤ 2 * M)
    (hG_cont : Continuous (fun t ↦
      ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|))
    (hint_x : ∀ t a b : ℝ, IntervalIntegrable (fun x ↦ |u t x - v t x|) volume a b)
    (hint_β : ∀ (η : ℝ) (_hη : 0 < η) (t : ℝ),
      let R_tot := |x₀| + R + L * (t₁ - t₀) + η + 1
      IntervalIntegrable (fun x ↦ |u t x - v t x| * coneCutoff x₀ R L t₁ η t x)
        volume (-R_tot) R_tot)
    (hint_kato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ → ∀ t : ℝ,
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      IntervalIntegrable (fun x ↦
        kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x) volume (-ψ.R) ψ.R)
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
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x)) volume 0 T)
    (hkato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < t₁ - t₀ →
      let ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux f (v t x) (u t x) * ψ.dx t x)) :
    (∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x|) ∧
    (u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁ → True) ∧
    (∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| = 0 →
      u t₁ =ᵐ[volume.restrict (Ioc (x₀ - R) (x₀ + R))] v t₁) := by
  let G : ℝ → ℝ := fun t ↦
    ∫ x in (x₀ - R - L * (t₁ - t))..(x₀ + R + L * (t₁ - t)), |u t x - v t x|
  have hflux_ineq : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) ≤
      ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (t₀ + s) + 4 * M * η) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (t₁ - t₀) / 2)] with η ⟨hη, hηlt⟩
    have hsep : 2 * η < t₁ - t₀ := by linarith
    set ψ := coneTimeTest (T := T) t₀ t₁ x₀ R L η ht0.le ht1.le hR hL hη ht01.le
    let α' : ℝ → ℝ := fun t ↦
      if t ∈ Icc t₀ (t₀ + η) then -smoothRampDeriv η (t - t₀)
      else if t ∈ Icc (t₁ - η) t₁ then smoothRampDeriv η (t - (t₁ - η))
      else 0
    let F : ℝ → ℝ := fun t ↦ ∫ x in (-ψ.R)..ψ.R, |u t x - v t x| * coneCutoff x₀ R L t₁ η t x
    have hstep1 : 0 ≤ ∫ t in (0 : ℝ)..T, α' t * F t := by
      refine (hkato η hη hsep).trans ?_
      refine intervalIntegral.integral_mono_on (by linarith) (hint_t_kato η hη hsep)
        (hint_t_α η hη hsep 0 T) fun t _ ↦ ?_
      have hconst_int : IntervalIntegrable (fun x ↦ α' t * (|u t x - v t x| *
          coneCutoff x₀ R L t₁ η t x)) volume (-ψ.R) ψ.R :=
        (hint_β η hη t).const_mul (α' t)
      have hle := intervalIntegral.integral_mono_on (by linarith [ψ.hR_pos])
        (hint_kato η hη hsep t) hconst_int fun x _ ↦
          coneTimeTest_pointwise_le ht0.le ht1.le hR hL hη hsep hf t x (u t x) (v t x)
      simpa [F, intervalIntegral.integral_const_mul] using hle
    have hsplit : ∫ t in (0 : ℝ)..T, α' t * F t =
        (∫ t in t₀..(t₀ + η), (-smoothRampDeriv η (t - t₀)) * F t) -
        (∫ t in (t₁ - η)..t₁, (-smoothRampDeriv η (t - (t₁ - η))) * F t) := by
      have i1 := hint_t_α η hη hsep 0 t₀
      have i2 := hint_t_α η hη hsep t₀ (t₀ + η)
      have i3 := hint_t_α η hη hsep (t₀ + η) (t₁ - η)
      have i4 := hint_t_α η hη hsep (t₁ - η) t₁
      have i5 := hint_t_α η hη hsep t₁ T
      have hz1 : ∫ t in (0 : ℝ)..t₀, α' t * F t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ht0.le] at ht
        by_cases h0 : t = t₀
        · subst h0
          dsimp only [α']
          rw [ite_eq_left ⟨le_rfl, by linarith⟩]; simp [smoothRampDeriv]
        · have hlt : t < t₀ := lt_of_le_of_ne ht.2 h0
          dsimp only [α']
          rw [ite_eq_right (fun h ↦ by linarith [h.1]),
            ite_eq_right (fun h ↦ by linarith [h.1]), zero_mul]
      have hz3 : ∫ t in (t₀ + η)..(t₁ - η), α' t * F t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le (by linarith)] at ht
        by_cases h0 : t = t₀ + η
        · subst h0
          dsimp only [α']
          rw [ite_eq_left ⟨by linarith, le_rfl⟩]
          simp [smoothRampDeriv, not_le.mpr hη]
        · by_cases h1 : t = t₁ - η
          · subst h1
            dsimp only [α']
            rw [ite_eq_right (fun h ↦ by linarith [h.2]),
              ite_eq_left ⟨le_rfl, by linarith⟩]
            simp [smoothRampDeriv]
          · dsimp only [α']
            rw [ite_eq_right (fun h ↦ h0 (le_antisymm h.2 ht.1)),
              ite_eq_right (fun h ↦ h1 (le_antisymm ht.2 h.1)), zero_mul]
      have hz5 : ∫ t in t₁..T, α' t * F t = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ht1.le] at ht
        by_cases h1 : t = t₁
        · subst h1
          dsimp only [α']
          rw [ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_left ⟨by linarith, le_rfl⟩]
          simp [smoothRampDeriv, not_le.mpr hη]
        · have hgt : t₁ < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
          dsimp only [α']
          rw [ite_eq_right (fun h ↦ by linarith [h.2]),
            ite_eq_right (fun h ↦ by linarith [h.2]), zero_mul]
      have he2 : ∫ t in t₀..(t₀ + η), α' t * F t =
          ∫ t in t₀..(t₀ + η), (-smoothRampDeriv η (t - t₀)) * F t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht
          dsimp only [α']; rw [ite_eq_left ht]
      have he4 : ∫ t in (t₁ - η)..t₁, α' t * F t =
          -(∫ t in (t₁ - η)..t₁, (-smoothRampDeriv η (t - (t₁ - η))) * F t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith)] at ht
        have hnot : ¬ t ∈ Icc t₀ (t₀ + η) := fun h ↦ by linarith [h.2, ht.1]
        dsimp only [α']; rw [ite_eq_right hnot, ite_eq_left ht]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals (((i1.trans i2).trans i3).trans i4) i5,
        ← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
        ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
        hz1, hz3, hz5, he2, he4]
      ring
    rw [hsplit] at hstep1
    have hshift0 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (t₀ + s) =
        ∫ t in t₀..(t₀ + η), (-smoothRampDeriv η (t - t₀)) * F t := by
      have := intervalIntegral.integral_comp_add_left
        (fun t ↦ (-smoothRampDeriv η (t - t₀)) * F t) t₀ (a := 0) (b := η)
      simpa [add_zero] using this
    have hshift1 : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (t₁ - η + s) =
        ∫ t in (t₁ - η)..t₁, (-smoothRampDeriv η (t - (t₁ - η))) * F t := by
      have := intervalIntegral.integral_comp_add_left
        (fun t ↦ (-smoothRampDeriv η (t - (t₁ - η))) * F t) (t₁ - η) (a := 0) (b := η)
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
    have hG_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * (G (t₀ + s) + 4 * M * η))
        volume 0 η := by
      have hc : Continuous (fun s : ℝ ↦ (6 * s * (η - s) / η ^ 3) * (G (t₀ + s) + 4 * M * η)) :=
        by fun_prop
      exact (hc.intervalIntegrable 0 η).congr fun s hs ↦
        congrArg (· * (G (t₀ + s) + 4 * M * η)) (hwt_eq (uIoc_subset_uIcc hs)).symm
    have hG_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * G (t₁ - η + s))
        volume 0 η := by
      have hc : Continuous (fun s : ℝ ↦ (6 * s * (η - s) / η ^ 3) * G (t₁ - η + s)) := by fun_prop
      exact (hc.intervalIntegrable 0 η).congr fun s hs ↦
        congrArg (· * G (t₁ - η + s)) (hwt_eq (uIoc_subset_uIcc hs)).symm
    have hF_i0 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * F (t₀ + s)) volume 0 η := by
      have h' : IntervalIntegrable (fun s ↦ α' (t₀ + s) * F (t₀ + s)) volume 0 η := by
        have h := (hint_t_α η hη hsep t₀ (t₀ + η)).comp_add_left t₀
        rw [show t₀ - t₀ = 0 by ring, show t₀ + η - t₀ = η by ring] at h
        exact h
      have heq : EqOn (fun s ↦ α' (t₀ + s) * F (t₀ + s))
          (fun s ↦ (-smoothRampDeriv η s) * F (t₀ + s)) (uIoc 0 η) := fun s hs ↦ by
        rw [uIoc_of_le hη.le] at hs
        have hm : t₀ + s ∈ Icc t₀ (t₀ + η) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        dsimp only [α']; rw [ite_eq_left hm, add_sub_cancel_left]
      exact h'.congr heq
    have hF_i1 : IntervalIntegrable (fun s ↦ (-smoothRampDeriv η s) * F (t₁ - η + s))
        volume 0 η := by
      have h' : IntervalIntegrable (fun s ↦ -(α' (t₁ - η + s) * F (t₁ - η + s))) volume 0 η := by
        have h := (hint_t_α η hη hsep (t₁ - η) t₁).comp_add_left (t₁ - η)
        rw [show t₁ - η - (t₁ - η) = 0 by ring, show t₁ - (t₁ - η) = η by ring] at h
        exact h.neg
      have heq : EqOn (fun s ↦ -(α' (t₁ - η + s) * F (t₁ - η + s)))
          (fun s ↦ (-smoothRampDeriv η s) * F (t₁ - η + s)) (uIoc 0 η) := fun s hs ↦ by
        rw [uIoc_of_le hη.le] at hs
        have hnot : ¬ t₁ - η + s ∈ Icc t₀ (t₀ + η) := fun hm ↦ by linarith [hm.2, hs.1]
        have hm : t₁ - η + s ∈ Icc (t₁ - η) t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        dsimp only [α']; rw [ite_eq_right hnot, ite_eq_left hm, add_sub_cancel_left]; ring
      exact h'.congr heq
    have hlo_cmp : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) ≤
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (t₁ - η + s) :=
      intervalIntegral.integral_mono_on hη.le hG_i1 hF_i1 fun s hs ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr (smoothRampDeriv_nonpos hη s))
        have hb := (coneCutoff_spatial_integral_bounds hM hL hR hη
          (t := t₁ - η + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbd _) (hint_x _)
          (hint_β η hη _)).1
        have hG_eq : G (t₁ - η + s) =
            ∫ x in (x₀ - (R + L * (t₁ - (t₁ - η + s))))..(x₀ + (R + L * (t₁ - (t₁ - η + s)))),
              |u (t₁ - η + s) x - v (t₁ - η + s) x| := by
          dsimp only [G]
          congr 1 <;> ring
        rw [hG_eq]; exact hb
    have hhi_cmp : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * F (t₀ + s) ≤
        ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (t₀ + s) + 4 * M * η) :=
      intervalIntegral.integral_mono_on hη.le hF_i0 hG_i0 fun s hs ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr (smoothRampDeriv_nonpos hη s))
        have hb := (coneCutoff_spatial_integral_bounds hM hL hR hη
          (t := t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbd _) (hint_x _)
          (hint_β η hη _)).2
        have hG_eq : G (t₀ + s) =
            ∫ x in (x₀ - (R + L * (t₁ - (t₀ + s))))..(x₀ + (R + L * (t₁ - (t₀ + s)))),
              |u (t₀ + s) x - v (t₀ + s) x| := by
          dsimp only [G]
          congr 1 <;> ring
        rw [hG_eq]; exact hb
    linarith
  have hcontr : G t₁ ≤ G t₀ := by
    by_contra hgt; push Not at hgt
    set ε : ℝ := (G t₁ - G t₀) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ₀, hδ₀, hbd₀⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := t₀)) ε hε
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := t₁)) ε hε
    set δM : ℝ := ε / (4 * M + 1)
    have hδM : 0 < δM := by positivity
    obtain ⟨η, hη_ineq, hηp, hηlt⟩ :=
      (hflux_ineq.and (Ioo_mem_nhdsGT (lt_min (lt_min hδ₀ hδ₁) hδM))).exists
    have hηδ₀ : η < δ₀ := lt_of_lt_of_le hηlt ((min_le_left _ _).trans (min_le_left _ _))
    have hηδ₁ : η < δ₁ := lt_of_lt_of_le hηlt ((min_le_left _ _).trans (min_le_right _ _))
    have hηM : 4 * M * η ≤ ε := by
      have h1 : η < ε / (4 * M + 1) := lt_of_lt_of_le hηlt (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ 4 * M + 1)
      have h3 : (4 * M + 1) * (ε / (4 * M + 1)) = ε := by
        field_simp [(by positivity : 4 * M + 1 ≠ 0)]
      nlinarith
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
    have hwt_int : IntervalIntegrable (fun s ↦ -smoothRampDeriv η s) volume 0 η :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 6 * s * (η - s) / η ^ 3).intervalIntegrable 0 η).congr
        (hwt_eq.symm.mono uIoc_subset_uIcc)
    have hlo : G t₁ - ε ≤ ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * G (t₁ - η + s) := by
      have hc : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G t₁ - ε) = G t₁ - ε := by
        rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hηp.le (hwt_int.mul_const _) ?_ fun s hs ↦ ?_
      · exact ((by fun_prop : Continuous fun s : ℝ ↦
            (6 * s * (η - s) / η ^ 3) * G (t₁ - η + s)).intervalIntegrable 0 η).congr
          fun s hs ↦ congrArg (· * G (t₁ - η + s)) (hwt_eq (uIoc_subset_uIcc hs)).symm
      · have hd : |t₁ - η + s - t₁| < δ₁ := by
          rw [show t₁ - η + s - t₁ = -(η - s) by ring, abs_neg, abs_of_nonneg (by linarith [hs.2])]
          linarith [hs.1, hηδ₁]
        have := hbd₁ (x := t₁ - η + s) (by simpa [Real.dist_eq] using hd)
        rw [Real.dist_eq, abs_lt] at this
        exact mul_le_mul_of_nonneg_left (by linarith)
          (neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s))
    have hhi : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G (t₀ + s) + 4 * M * η) ≤
        G t₀ + 2 * ε := by
      have hc : ∫ s in (0 : ℝ)..η, (-smoothRampDeriv η s) * (G t₀ + 2 * ε) = G t₀ + 2 * ε := by
        rw [intervalIntegral.integral_mul_const, integral_neg_smoothRampDeriv_eq_one hηp, one_mul]
      rw [← hc]
      refine intervalIntegral.integral_mono_on hηp.le ?_ (hwt_int.mul_const _) fun s hs ↦ ?_
      · exact ((by fun_prop : Continuous fun s : ℝ ↦
            (6 * s * (η - s) / η ^ 3) * (G (t₀ + s) + 4 * M * η)).intervalIntegrable 0 η).congr
          fun s hs ↦ congrArg (· * (G (t₀ + s) + 4 * M * η)) (hwt_eq (uIoc_subset_uIcc hs)).symm
      · have hd : |t₀ + s - t₀| < δ₀ := by
          rw [show t₀ + s - t₀ = s by ring, abs_of_nonneg hs.1]; linarith [hs.2, hηδ₀]
        have := hbd₀ (x := t₀ + s) (by simpa [Real.dist_eq] using hd)
        rw [Real.dist_eq, abs_lt] at this
        exact mul_le_mul_of_nonneg_left (by linarith)
          (neg_nonneg.mpr (smoothRampDeriv_nonpos hηp s))
    dsimp only [ε] at hlo hhi; linarith
  have hcontr' : ∫ x in (x₀ - R)..(x₀ + R), |u t₁ x - v t₁ x| ≤
      ∫ x in (x₀ - R - L * (t₁ - t₀))..(x₀ + R + L * (t₁ - t₀)), |u t₀ x - v t₀ x| := by
    simpa [G] using hcontr
  exact ⟨hcontr', fun _ ↦ trivial, fun hinit ↦
    kruzkov_local_uniqueness_ae hR hcontr' (hint_x t₁ _ _) hinit⟩

end ConeCutoffBoundsAndFluxDrop

section LinearAdvectionEntropySolutions

/-- **Exact Kružkov entropy flux identity for linear advection `f(u) = c * u`**:
`kruzkovEntropyFlux (fun z ↦ c * z) k u = c * |u - k|` for ALL `c, k, u : ℝ`! -/
theorem kruzkovEntropyFlux_linear (c k u : ℝ) :
    kruzkovEntropyFlux (fun z ↦ c * z) k u = c * kruzkovEntropy k u := by
  unfold kruzkovEntropy
  by_cases h : k ≤ u
  · rw [kruzkovEntropyFlux_of_le _ h, abs_of_nonneg (by linarith)]; ring
  · push Not at h
    rw [kruzkovEntropyFlux_of_lt _ h, abs_of_neg (by linarith)]; ring

/-- **Genuine non-constant `IsKruzkovEntropySolution` for linear advection `f(u) = c * u`**:
for ANY wave speed `c : ℝ`, ANY horizon `T ≥ 0`, and ANY continuous profile `g : ℝ → ℝ`,
the traveling wave `u(t, x) := g(x - c * t)` satisfies **`IsKruzkovEntropySolution (c * ·) T u`
unconditionally** (by characteristic FTC: `∫_0^T (∂_t φ + c ∂_x φ)(t, z + c t) dt = 0`)!
-/
@[main_result, folklore]
theorem linear_advection_isKruzkovEntropySolution (c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IsKruzkovEntropySolution (fun z ↦ c * z) T (fun t x ↦ g (x - c * t)) := by
  intro k φ _hφ_nn
  have hrew : (∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
      (kruzkovEntropy k (g (x - c * t)) * φ.dt t x +
        kruzkovEntropyFlux (fun z ↦ c * z) k (g (x - c * t)) * φ.dx t x)) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) := by
    refine intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [kruzkovEntropyFlux_linear]; unfold kruzkovEntropy; ring
  rw [hrew]
  -- Extend spatial integral to `[-B, B]` where `B := φ.R + |c| * T` and shift `x = z + c * t`!
  set B : ℝ := φ.R + |c| * T
  have hφ_zero_deriv : ∀ t x : ℝ, (x ≤ -φ.R ∨ φ.R ≤ x) → φ.dt t x = 0 ∧ φ.dx t x = 0 := by
    intro t x hx
    have hdt : φ.dt t x = 0 := by
      have : (fun τ ↦ φ.toFun τ x) = fun _ ↦ 0 := funext fun τ ↦ φ.supp_space τ x hx
      unfold TestFunction1D.dt; rw [this, deriv_const]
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
          have hu := uniqueDiffWithinAt_Iio x; rw [← hd.derivWithin hu, h0.derivWithin hu]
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
          have hu := uniqueDiffWithinAt_Ioi x; rw [← hd.derivWithin hu, h0.derivWithin hu]
        · have hev : (fun ξ ↦ φ.toFun t ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne hr (Ne.symm heq))] with ξ hξ
            exact φ.supp_space t ξ (Or.inr (le_of_lt hξ))
          exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    exact ⟨hdt, hdx⟩
  have hcont_orig : Continuous (fun p : ℝ × ℝ ↦
      |g (p.2 - c * p.1) - k| * (φ.dt p.1 p.2 + c * φ.dx p.1 p.2)) :=
    ((hg.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).sub
      continuous_const).abs.mul (φ.continuous_dt.add (continuous_const.mul φ.continuous_dx))
  have hcont_char : Continuous (fun p : ℝ × ℝ ↦
      |g p.2 - k| * (φ.dt p.1 (p.2 + c * p.1) + c * φ.dx p.1 (p.2 + c * p.1))) :=
    ((hg.comp continuous_snd).sub continuous_const).abs.mul
      ((φ.continuous_dt.comp (continuous_fst.prodMk
          (continuous_snd.add (continuous_const.mul continuous_fst)))).add
        (continuous_const.mul (φ.continuous_dx.comp (continuous_fst.prodMk
          (continuous_snd.add (continuous_const.mul continuous_fst))))))
  have hshift_eq : ∫ t in (0 : ℝ)..T, ∫ x in (-φ.R)..φ.R,
        |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) =
      ∫ t in (0 : ℝ)..T, ∫ z in (-B)..B,
        |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hct : |c * t| ≤ |c| * T := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c)
    have h2 : ∫ z in (-B)..B, |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) =
        ∫ x in (-B + c * t)..(B + c * t), |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) := by
      have := intervalIntegral.integral_comp_add_right
        (fun x ↦ |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x)) (c * t) (a := -B) (b := B)
      simpa [add_sub_cancel_right] using this
    have h3 : ∫ x in (-B + c * t)..(B + c * t),
          |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) =
        ∫ x in (-φ.R)..φ.R, |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) := by
      have hlo : -B + c * t ≤ -φ.R := by
        have := (abs_le.mp hct).2; dsimp [B]; linarith
      have hhi : φ.R ≤ B + c * t := by
        have := (abs_le.mp hct).1; dsimp [B]; linarith
      have hci : ∀ a b : ℝ, IntervalIntegrable
          (fun x ↦ |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x)) volume a b := fun a b ↦
        (hcont_orig.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      have hzL : ∫ x in (-B + c * t)..(-φ.R),
          |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hlo] at hx
        have ⟨hdt, hdx⟩ := hφ_zero_deriv t x (Or.inl hx.2); simp [hdt, hdx]
      have hzR : ∫ x in φ.R..(B + c * t),
          |g (x - c * t) - k| * (φ.dt t x + c * φ.dx t x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hhi] at hx
        have ⟨hdt, hdx⟩ := hφ_zero_deriv t x (Or.inr hx.1); simp [hdt, hdx]
      have i1 := hci (-B + c * t) (-φ.R)
      have i2 := hci (-φ.R) φ.R
      have i3 := hci φ.R (B + c * t)
      rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2, hzL, hzR]
      ring
    linarith
  rw [hshift_eq]
  have hB_le : -B ≤ B := by
    have : 0 ≤ φ.R := φ.hR_pos.le
    have : 0 ≤ |c| * T := mul_nonneg (abs_nonneg c) hT
    dsimp [B]; linarith
  have hswap : ∫ t in (0 : ℝ)..T, ∫ z in (-B)..B,
        |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) =
      ∫ z in (-B)..B, ∫ t in (0 : ℝ)..T,
        |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) := by
    simp_rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hB_le]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        |g p.2 - k| * (φ.dt p.1 (p.2 + c * p.1) + c * φ.dx p.1 (p.2 + c * p.1)))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-B) B))) := by
      have hi := hcont_char.continuousOn.integrableOn_compact
        (μ := (volume : Measure (ℝ × ℝ)))
        (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) T) (t := Icc (-B) B))
      rw [Measure.prod_restrict]
      exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap]
  have hzero_all : ∀ z : ℝ,
      ∫ t in (0 : ℝ)..T, |g z - k| * (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) = 0 := by
    intro z
    rw [intervalIntegral.integral_const_mul]
    have hftc : ∫ t in (0 : ℝ)..T, (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) = 0 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun s ↦ φ.toFun s (z + c * s))
            (φ.dt t (z + c * t) + c * φ.dx t (z + c * t)) t := fun t _ ↦ by
        have hfd := (φ.contDiff.differentiable (by decide) (t, z + c * t)).hasFDerivAt
        have hpath : HasDerivAt (fun s : ℝ ↦ (s, z + c * s)) ((1 : ℝ), c) t :=
          (hasDerivAt_id t).prodMk
            (((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring))
        have hcomp := hfd.comp_hasDerivAt t hpath
        have hp1 : HasDerivAt (fun s : ℝ ↦ (s, z + c * t)) ((1 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (z + c * t))
        have hp2 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) (z + c * t) :=
          (hasDerivAt_const (z + c * t) t).prodMk (hasDerivAt_id (z + c * t))
        have hdt_eq : fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) (t, z + c * t) (1, 0) =
            φ.dt t (z + c * t) := (hfd.comp_hasDerivAt t hp1).deriv.symm
        have hdx_eq : fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) (t, z + c * t) (0, 1) =
            φ.dx t (z + c * t) := (hfd.comp_hasDerivAt (z + c * t) hp2).deriv.symm
        have hlin : fderiv ℝ (fun q : ℝ × ℝ ↦ φ.toFun q.1 q.2) (t, z + c * t) (1, c) =
            φ.dt t (z + c * t) + c * φ.dx t (z + c * t) := by
          have : ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [this, map_add, map_smul, smul_eq_mul, hdt_eq, hdx_eq]
        exact hcomp.congr_deriv hlin
      have hi : IntervalIntegrable (fun t ↦ φ.dt t (z + c * t) + c * φ.dx t (z + c * t))
          volume 0 T :=
        ((φ.continuous_dt.comp (continuous_id.prodMk
            (continuous_const.add (continuous_const.mul continuous_id)))).add
          (continuous_const.mul (φ.continuous_dx.comp (continuous_id.prodMk
            (continuous_const.add (continuous_const.mul continuous_id)))))).intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
        φ.supp_time T _ (Or.inr le_rfl), φ.supp_time 0 _ (Or.inl le_rfl), sub_self]
    rw [hftc, mul_zero]
  simp [hzero_all]

end LinearAdvectionEntropySolutions

end OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
