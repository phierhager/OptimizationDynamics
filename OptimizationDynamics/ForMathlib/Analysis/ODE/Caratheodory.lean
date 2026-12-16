/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/Caratheodory.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ac]).
Changes: native mathlib absolute-continuity calculus, public proved existence-based
constructors, explicit interval uniqueness, and standard continuous-map uniqueness.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.ForMathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonlinear $L^1$-Lipschitz Carathéodory ODEs, $L^1$ Grönwall Inequalities, and Adjoint Duality

Carathéodory ODE theory with $L^1$-integrable time-dependent Lipschitz bounds on Banach and
Hilbert spaces: forward and backward $L^1$ integral Grönwall inequalities, Banach-space
AC-to-integral equivalence, global forward and backward well-posedness via Bielecki contraction
with quantitative $L^1$ perturbation bounds, backward linear $L^1$ adjoint ODEs with homogeneous
uniqueness and $L^1$-AC adjoint duality, and concrete positive/negative witnesses on $\mathbb{R}$.

## Main declarations

* `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1`,
  `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right`: forward/backward $L^1$ Grönwall.
* `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral`,
  `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right`:
  Banach-space AC-to-integral characterizations.
* `ODE.IsCaratheodoryLipschitzOn`, `ODE.isCaratheodoryLipschitzOn_def`,
  `ODE.isCaratheodoryLipschitzOn_iff`, `ODE.IsCaratheodoryLipschitzOn.integrableOn_comp`,
  `ODE.IsCaratheodoryLipschitzOn.reverse`.
* `ODE.IsCaratheodoryLipschitzOn.forwardSol`, `forwardSol_initial`, `continuousOn_forwardSol`,
  `absolutelyContinuousOnInterval_forwardSol`, `forwardSol_eq_add_intervalIntegral`,
  `forwardSol_ae_hasDerivAt`, `ODE.norm_sub_le_of_eq_add_intervalIntegral`,
  `eqOn_forwardSol_of_eq_add_intervalIntegral`.
* `ODE.IsCaratheodoryLipschitzOn.backwardSol`, `backwardSol_terminal`, `continuousOn_backwardSol`,
  `absolutelyContinuousOnInterval_backwardSol`, `backwardSol_eq_sub_intervalIntegral`,
  `backwardSol_ae_hasDerivAt`, `ODE.norm_sub_le_of_eq_sub_intervalIntegral`,
  `eqOn_backwardSol_of_eq_sub_intervalIntegral`.
* `ODE.isCaratheodoryLipschitzOn_linear`, `ODE.isCaratheodoryLipschitzOn_neg_adjoint`,
  `ODE.existsUnique_backwardAdjointSol`, `ODE.eqOn_zero_of_backwardAdjoint_eq_zero`,
  `ODE.eqOn_zero_of_backwardAdjoint_terminal_zero`,
  `ODE.eqOn_zero_of_backwardAdjoint_initial_zero`, `ODE.inner_adjoint_sub_eq_integral`.
* `ODE.isCaratheodoryLipschitzOn_indicator_mul`, `ODE.not_isCaratheodoryLipschitzOn_sq`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ODE

section Helpers

private lemma measurePreserving_sub_left_restrict_Icc (a b : ℝ) :
    MeasurePreserving (fun s ↦ a + b - s)
      (volume.restrict (Icc a b)) (volume.restrict (Icc a b)) := by
  have hpre : (fun s ↦ a + b - s) ⁻¹' Icc a b = Icc a b := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)).restrict_preimage
    (s := Icc a b) measurableSet_Icc
  rwa [hpre] at hmp

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg.mono_set (Icc_subset_Icc hc.1 hd.2))

private lemma mapsTo_sub_left_Icc (a b : ℝ) : MapsTo (fun r ↦ a + b - r) (Icc a b) (Icc a b) :=
  fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩

end Helpers

/-! ### $L^1$ integral Grönwall inequalities -/

section L1Gronwall

/-- **Forward $L^1$ integral Grönwall inequality.**
If `u` is continuous on `[a, b]`, `k ∈ L¹([a, b])` with `0 ≤ k` a.e. on `[a, b]`, and
`u t ≤ C + ∫ s in a..t, k s * u s` on `[a, b]`, then `u t ≤ C * Real.exp (∫ s in a..t, k s)`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "le_mul_exp_integral_of_le_add_integral_mul_l1"]
theorem le_mul_exp_integral_of_le_add_integral_mul_l1 {u k : ℝ → ℝ} {a b C : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hk : IntegrableOn k (Icc a b))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, u t ≤ C + ∫ s in a..t, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ C * Real.exp (∫ s in a..t, k s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  have hku_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (integrableOn_mul_continuousOn hk hu)
  let K : ℝ → ℝ := fun r ↦ ∫ s in a..r, k s
  let I : ℝ → ℝ := fun r ↦ ∫ s in a..r, k s * u s
  let Φ : ℝ → ℝ := fun r ↦ (C + I r) * Real.exp (-K r)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t :=
    ((((LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hku_i.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc)).mul
      ((hk_i.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc).neg
        |>.comp_of_contDiffAt
        fun _ _ ↦ Real.contDiff_exp.contDiffAt)).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hd_nonpos : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hk_i.ae_hasDerivAt_integral, hku_i.ae_hasDerivAt_integral,
      (ae_restrict_iff' measurableSet_Icc).mp hk₀] with s hsK hsI hsk hst
    have hsb : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hdΦ : HasDerivAt Φ (k s * (u s - (C + I s)) * Real.exp (-K s)) s :=
      (((hsI (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).const_add C).mul
        (hsK (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).neg.exp).congr_deriv
        (by simp only [K, I, Pi.neg_apply]; ring)
    rw [hdΦ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hsk hsb) (sub_nonpos.mpr (hle s hsb))) (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  have hΦt_le : Φ t ≤ C := by linarith [show Φ a = C by simp [Φ, K, I]]
  have hcancel : Φ t * Real.exp (K t) = C + I t := by
    simp only [Φ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact (hle t ht).trans (by linarith [mul_le_mul_of_nonneg_right hΦt_le (Real.exp_nonneg (K t))])

/-- **Backward $L^1$ integral Grönwall inequality.**
If `u` is continuous on `[a, b]`, `k ∈ L¹([a, b])` with `0 ≤ k` a.e. on `[a, b]`, and
`u t ≤ C + ∫ s in t..b, k s * u s` on `[a, b]`, then `u t ≤ C * Real.exp (∫ s in t..b, k s)`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "le_mul_exp_integral_of_le_add_integral_mul_l1_right"]
theorem le_mul_exp_integral_of_le_add_integral_mul_l1_right {u k : ℝ → ℝ} {a b C : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hk : IntegrableOn k (Icc a b))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hle : ∀ t ∈ Icc a b, u t ≤ C + ∫ s in t..b, k s * u s) :
    ∀ t ∈ Icc a b, u t ≤ C * Real.exp (∫ s in t..b, k s) := by
  intro t ht
  have hmap := mapsTo_sub_left_Icc a b
  have hmp := measurePreserving_sub_left_restrict_Icc a b
  have hu' : ContinuousOn (fun r ↦ u (a + b - r)) (Icc a b) :=
    hu.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hle' : ∀ r ∈ Icc a b, u (a + b - r) ≤ C + ∫ s in a..r, k (a + b - s) * u (a + b - s) := by
    intro r hr
    have hcomp : (∫ s in a..r, k (a + b - s) * u (a + b - s)) =
        ∫ τ in (a + b - r)..b, k τ * u τ := by
      simpa only [add_sub_cancel_left] using
        intervalIntegral.integral_comp_sub_left (fun τ ↦ k τ * u τ) (a + b) (a := a) (b := r)
    rw [hcomp]; exact hle (a + b - r) (hmap hr)
  have hres := le_mul_exp_integral_of_le_add_integral_mul_l1 hu'
    (hmp.integrable_comp_of_integrable hk) (hmp.quasiMeasurePreserving.ae hk₀)
    hle' (a + b - t) (hmap ht)
  have hcomp_k : (∫ s in a..(a + b - t), k (a + b - s)) = ∫ τ in t..b, k τ := by
    simpa only [sub_sub_cancel, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_left k (a + b) (a := a) (b := a + b - t)
  simpa only [Function.comp_apply, sub_sub_cancel, hcomp_k] using hres

end L1Gronwall

/-! ### AC-to-integral characterization in Banach spaces -/

section ACIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space AC-to-integral characterization (forward form).**
For `a ≤ b` and `g ∈ L¹([a, b], E)`, `x` is absolutely continuous on `[a, b]` with
`HasDerivAt x (g t) t` for a.e. `t ∈ [a, b]` iff `x t = x a + ∫ s in a..t, g s` on `[a, b]`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "ACIntegral, forward characterization"]
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    {x g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) :
    (AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g t) t) ↔
    ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, g s := by
  have hg_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have hP_ac : AbsolutelyContinuousOnInterval (fun t ↦ x a + ∫ s in a..t, g s) a b :=
    ((LipschitzWith.const (x a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hg_i.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc)
  constructor
  · rintro ⟨hx_ac, hderiv⟩
    have hh_deriv : ∀ᵐ t, t ∈ uIcc a b →
        HasDerivAt (fun r ↦ x r - (x a + ∫ s in a..r, g s)) 0 t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv,
        hg_i.ae_hasDerivAt_integral] with t htx htg ht
      exact ((htx (uIcc_of_le hab ▸ ht)).sub
        ((htg ht a left_mem_uIcc).const_add (x a))).congr_deriv (sub_self _)
    obtain ⟨C, hC⟩ := (hx_ac.sub hP_ac).const_of_ae_hasDerivAt_zero hh_deriv
    have hC0 : C = 0 := by
      simpa only [Pi.sub_apply, intervalIntegral.integral_same, add_zero, sub_self] using
        (hC a left_mem_uIcc).symm
    intro t ht; have h := hC t (uIcc_of_le hab ▸ ht); rw [hC0] at h; exact sub_eq_zero.mp h
  · intro heq
    refine ⟨hP_ac.congr fun t ht ↦ (heq t (uIcc_of_le hab ▸ ht)).symm, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hg_i.ae_hasDerivAt_integral, hne_a, hne_b] with t htg hta htb ht
    refine ((htg (uIcc_of_le hab ▸ ht) a left_mem_uIcc).const_add (x a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' hta) (ht.2.lt_of_ne htb)] with u hu
    exact heq u (Ioo_subset_Icc_self hu)

/-- **Banach-space AC-to-integral characterization (backward form).**
For `a ≤ b` and `g ∈ L¹([a, b], E)`, `x` is absolutely continuous on `[a, b]` with
`HasDerivAt x (g t) t` for a.e. `t ∈ [a, b]` iff `x t = x b - ∫ s in t..b, g s` on `[a, b]`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "ACIntegral, backward characterization"]
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    {x g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntegrableOn g (Icc a b)) :
    (AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g t) t) ↔
    ∀ t ∈ Icc a b, x t = x b - ∫ s in t..b, g s := by
  rw [absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab hg]
  have hsplit : ∀ t ∈ Icc a b, (∫ s in a..t, g s) + (∫ s in t..b, g s) = ∫ s in a..b, g s :=
    fun t ht ↦ intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hg (left_mem_Icc.mpr hab) ht ht.1)
      (intervalIntegrable_of_integrableOn_Icc hg ht (right_mem_Icc.mpr hab) ht.2)
  exact ⟨fun h t ht ↦ by rw [h b (right_mem_Icc.mpr hab), ← hsplit t ht, h t ht]; abel,
    fun h t ht ↦ by rw [h a (left_mem_Icc.mpr hab), ← hsplit t ht, h t ht]; abel⟩

end ACIntegral

/-! ### Nonlinear $L^1$-Lipschitz Carathéodory ODEs -/

section CaratheodoryPredicate

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector field `f : ℝ → E → E` is **$L^1$-Carathéodory-Lipschitz** on `[a, b]` with weight
`k : ℝ → ℝ` if `a ≤ b`, `k ∈ L¹([a, b])` is a.e. nonnegative, `t ↦ f t x` is a.e. strongly
measurable on `[a, b]` for all `x`, `t ↦ f t 0` is integrable on `[a, b]`, and
`‖f t x - f t y‖ ≤ k t * ‖x - y‖` for all `x, y : E` and a.e. `t ∈ [a, b]`.
See [paperlib2026ac]. -/
@[cite paperlib2026ac "IsCaratheodoryLipschitzOn"]
def IsCaratheodoryLipschitzOn (f : ℝ → E → E) (a b : ℝ) (k : ℝ → ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn k (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) ∧
    (∀ x, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b))) ∧
    IntegrableOn (fun t ↦ f t 0) (Icc a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x y, ‖f t x - f t y‖ ≤ k t * ‖x - y‖)

/-- Definitional unfolding of `ODE.IsCaratheodoryLipschitzOn`. -/
theorem isCaratheodoryLipschitzOn_def (f : ℝ → E → E) (a b : ℝ) (k : ℝ → ℝ) :
    IsCaratheodoryLipschitzOn f a b k =
      (a ≤ b ∧ IntegrableOn k (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) ∧
        (∀ x, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b))) ∧
        IntegrableOn (fun t ↦ f t 0) (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x y, ‖f t x - f t y‖ ≤ k t * ‖x - y‖)) := rfl

@[simp, grind =]
theorem isCaratheodoryLipschitzOn_iff (f : ℝ → E → E) (a b : ℝ) (k : ℝ → ℝ) :
    IsCaratheodoryLipschitzOn f a b k ↔
      a ≤ b ∧ IntegrableOn k (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) ∧
        (∀ x, AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b))) ∧
        IntegrableOn (fun t ↦ f t 0) (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x y, ‖f t x - f t y‖ ≤ k t * ‖x - y‖) := Iff.rfl

section Accessors
variable {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}

theorem IsCaratheodoryLipschitzOn.le (hf : IsCaratheodoryLipschitzOn f a b k) : a ≤ b := hf.1

theorem IsCaratheodoryLipschitzOn.integrableOn_bound (hf : IsCaratheodoryLipschitzOn f a b k) :
    IntegrableOn k (Icc a b) := hf.2.1

theorem IsCaratheodoryLipschitzOn.ae_nonneg (hf : IsCaratheodoryLipschitzOn f a b k) :
    ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t := hf.2.2.1

theorem IsCaratheodoryLipschitzOn.aestronglyMeasurable (hf : IsCaratheodoryLipschitzOn f a b k)
    (x : E) : AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc a b)) := hf.2.2.2.1 x

theorem IsCaratheodoryLipschitzOn.integrableOn_zero (hf : IsCaratheodoryLipschitzOn f a b k) :
    IntegrableOn (fun t ↦ f t 0) (Icc a b) := hf.2.2.2.2.1

theorem IsCaratheodoryLipschitzOn.ae_lipschitz (hf : IsCaratheodoryLipschitzOn f a b k) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x y, ‖f t x - f t y‖ ≤ k t * ‖x - y‖ := hf.2.2.2.2.2

/-- **Carathéodory composition integrability.** If `f` is $L^1$-Carathéodory-Lipschitz on `[a, b]`
and `x` is continuous on `[a, b]`, then `t ↦ f t (x t)` is integrable on `[a, b]`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "IsCaratheodoryLipschitzOn.integrableOn_comp"]
theorem IsCaratheodoryLipschitzOn.integrableOn_comp (hf : IsCaratheodoryLipschitzOn f a b k)
    {x : ℝ → E} (hx : ContinuousOn x (Icc a b)) :
    IntegrableOn (fun t ↦ f t (x t)) (Icc a b) := by
  rcases hf.le.eq_or_lt with rfl | hab
  · simp [IntegrableOn, Icc_self]
  have hba : 0 < b - a := sub_pos.mpr hab
  let g (n i : ℕ) : ℝ := a + (i : ℝ) / ((n : ℝ) + 1) * (b - a)
  let idx (n : ℕ) (t : ℝ) : ℕ := min n ⌊((n : ℝ) + 1) * (t - a) / (b - a)⌋₊
  let p (n : ℕ) (t : ℝ) : ℝ := g n (idx n t)
  have hp_mem (n : ℕ) (t : ℝ) : p n t ∈ Icc a b := by
    have h1 : (idx n t : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast (min_le_left n _).trans (Nat.le_succ n))
    have h0 : 0 ≤ (idx n t : ℝ) / ((n : ℝ) + 1) := by positivity
    exact ⟨by dsimp only [p, g]; nlinarith, by dsimp only [p, g]; nlinarith⟩
  have hp_dist (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) : ‖p n t - t‖ ≤ (b - a) / ((n : ℝ) + 1) := by
    set u : ℝ := ((n : ℝ) + 1) * (t - a) / (b - a)
    have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)) hba.le
    have hu1 : u ≤ (n : ℝ) + 1 := (div_le_iff₀ hba).mpr (by nlinarith [ht.2])
    have hbnd : (idx n t : ℝ) ≤ u ∧ u - (idx n t : ℝ) ≤ 1 := by
      by_cases hfl : ⌊u⌋₊ ≤ n
      · rw [show idx n t = ⌊u⌋₊ from min_eq_right hfl]
        exact ⟨Nat.floor_le hu0, by linarith [Nat.lt_floor_add_one u]⟩
      · have hfl' : n + 1 ≤ ⌊u⌋₊ := Nat.succ_le_of_lt (not_le.mp hfl)
        rw [show idx n t = n from min_eq_left (Nat.le_of_succ_le hfl')]
        have h1 : (n : ℝ) + 1 ≤ u := by
          have : ((n + 1 : ℕ) : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfl'
          push_cast at this; exact this.trans (Nat.floor_le hu0)
        exact ⟨by linarith, by linarith⟩
    have hdiff : t - p n t = (u - (idx n t : ℝ)) * ((b - a) / ((n : ℝ) + 1)) := by
      have hpos1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [p, g, u]; field_simp [hba.ne', hpos1]; ring
    have hnn : 0 ≤ t - p n t := by
      rw [hdiff]; exact mul_nonneg (sub_nonneg.mpr hbnd.1) (by positivity)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hnn, hdiff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbnd.2 (by positivity)
  have hmeas_step (n : ℕ) :
      AEStronglyMeasurable (fun t ↦ f t (x (p n t))) (volume.restrict (Icc a b)) := by
    have hidx_m : Measurable (idx n) := measurable_const.min (Nat.measurable_floor.comp
      (((measurable_id.sub measurable_const).const_mul ((n : ℝ) + 1)).div_const (b - a)))
    have hsum : (fun t ↦ f t (x (p n t))) = fun t ↦
        ∑ i ∈ Finset.range (n + 1), {s | idx n s = i}.indicator (fun s ↦ f s (x (g n i))) t := by
      ext t
      refine Eq.symm ((Finset.sum_eq_single (idx n t)
        (fun i _ hi ↦ by simp [Set.indicator_of_notMem, Ne.symm hi])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))
          hnot)).trans (by simp [p]))
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hf.aestronglyMeasurable (x (g n i))).indicator (hidx_m (measurableSet_singleton i))
  have htend_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ f t (x (p n t))) atTop (𝓝 (f t (x t))) := by
    filter_upwards [hf.ae_lipschitz, hf.ae_nonneg, ae_restrict_mem measurableSet_Icc]
      with t hlip hk0 ht
    have hp_tend : Tendsto (fun n ↦ p n t) atTop (𝓝 t) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ hp_dist n ht) (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    have hx_tend : Tendsto (fun n ↦ x (p n t)) atTop (𝓝 (x t)) :=
      (hx t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hp_tend (Eventually.of_forall fun n ↦ hp_mem n t))
    have hcont_f : Continuous (f t) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (k t)) fun z y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk0]; exact hlip z y).continuous
    exact (hcont_f.tendsto (x t)).comp hx_tend
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  refine ((hf.integrableOn_bound.mul_const (max M 0)).add hf.integrableOn_zero.norm).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas_step htend_ae) ?_
  filter_upwards [hf.ae_lipschitz, hf.ae_nonneg, ae_restrict_mem measurableSet_Icc]
    with t hlip hk0 ht
  calc ‖f t (x t)‖ = ‖(f t (x t) - f t 0) + f t 0‖ := by abel_nf
    _ ≤ ‖f t (x t) - f t 0‖ + ‖f t 0‖ := norm_add_le _ _
    _ ≤ k t * ‖x t - 0‖ + ‖f t 0‖ := by gcongr; exact hlip (x t) 0
    _ = k t * ‖x t‖ + ‖f t 0‖ := by rw [sub_zero]
    _ ≤ k t * max M 0 + ‖f t 0‖ := by gcongr; exact (hM t ht).trans (le_max_left M 0)

/-- Time-reversal invariance of `ODE.IsCaratheodoryLipschitzOn`. -/
theorem IsCaratheodoryLipschitzOn.reverse (hf : IsCaratheodoryLipschitzOn f a b k) :
    IsCaratheodoryLipschitzOn (fun s x ↦ -f (a + b - s) x) a b (fun s ↦ k (a + b - s)) := by
  have hmp := measurePreserving_sub_left_restrict_Icc a b
  refine ⟨hf.le, hmp.integrable_comp_of_integrable hf.integrableOn_bound,
    hmp.quasiMeasurePreserving.ae hf.ae_nonneg,
    fun x ↦ ((hf.aestronglyMeasurable x).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).neg,
    (hmp.integrable_comp_of_integrable hf.integrableOn_zero).neg, ?_⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hf.ae_lipschitz] with s hs x y
  simpa only [neg_sub_neg, norm_sub_rev] using hs y x

end Accessors
end CaratheodoryPredicate

/-! ### Bielecki contraction and forward Carathéodory solutions -/

section ForwardCaratheodory

private lemma integral_mul_exp_two_mul_integral {k : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hk : IntegrableOn k (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, k s * Real.exp (2 * ∫ τ in a..s, k τ)) =
      (Real.exp (2 * ∫ τ in a..t, k τ) - 1) / 2 := by
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, k τ
  let Ψ : ℝ → ℝ := fun r ↦ Real.exp (2 * K r) / 2
  have hK_ac := hk_i.absolutelyContinuousOnInterval_intervalIntegral_banach left_mem_uIcc
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a t :=
    ((hK_ac.const_mul 2).comp_of_contDiffAt (φ := fun r ↦ Real.exp r / 2)
      fun _ _ ↦ (Real.contDiff_exp.div_const 2).contDiffAt).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hcongr : ∀ᵐ s, s ∈ uIoc a t → k s * Real.exp (2 * K s) = deriv Ψ s := by
    filter_upwards [hk_i.ae_hasDerivAt_integral] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    have hdK := hs (uIcc_of_le hab ▸ ⟨hst.1.le, hst.2.trans ht.2⟩) a left_mem_uIcc
    exact ((((hdK.const_mul 2).exp).div_const 2).congr_deriv (by ring)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp only [Ψ, K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring

section Bielecki

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def bieleckiScale {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hk : IntegrableOn k (Icc a b)) (c : ℝ) (u : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t ↦ Real.exp (c * ∫ s in a..(t : ℝ), k s) • u t, by
    have h := intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at h
    exact (Real.continuous_exp.comp
      (continuous_const.mul (h.comp_continuous continuous_subtype_val Subtype.prop))).smul
      u.continuous⟩

private lemma bieleckiScale_neg_cancel {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hk : IntegrableOn k (Icc a b)) (c : ℝ) (u : C(Icc a b, E)) :
    bieleckiScale hab hk c (bieleckiScale hab hk (-c) u) = u := by
  ext t; simp only [bieleckiScale, ContinuousMap.coe_mk, smul_smul, ← Real.exp_add]
  rw [show c * (∫ s in a..(t : ℝ), k s) + -c * (∫ s in a..(t : ℝ), k s) = 0 by ring,
    Real.exp_zero, one_smul]

private noncomputable def caratheodoryPicard {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) (u : C(Icc a b, E)) : C(Icc a b, E) :=
  ⟨fun t ↦ x₀ + ∫ s in a..(t : ℝ), f s (IccExtend hf.le u s), by
    have hI : IntegrableOn (fun s ↦ f s (IccExtend hf.le u s)) (uIcc a b) := by
      rw [uIcc_of_le hf.le]; exact hf.integrableOn_comp u.continuous.Icc_extend'.continuousOn
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hf.le] at h
    exact continuous_const.add (h.comp_continuous continuous_subtype_val Subtype.prop)⟩

private noncomputable def caratheodoryContraction {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) (w : C(Icc a b, E)) : C(Icc a b, E) :=
  bieleckiScale hf.le hf.integrableOn_bound (-2)
    (caratheodoryPicard hf x₀ (bieleckiScale hf.le hf.integrableOn_bound 2 w))

private lemma contractingWith_caratheodoryContraction {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    ContractingWith (1 / 2 : ℝ≥0) (caratheodoryContraction hf x₀) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
  intro t
  set u₁ := bieleckiScale hf.le hf.integrableOn_bound 2 w₁
  set u₂ := bieleckiScale hf.le hf.integrableOn_bound 2 w₂
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, k τ
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hf.le
  have hi (u : C(Icc a b, E)) : IntervalIntegrable (fun s ↦ f s (IccExtend hf.le u s)) volume a t :=
    intervalIntegrable_of_integrableOn_Icc
      (hf.integrableOn_comp u.continuous.Icc_extend'.continuousOn) ha t.2 t.2.1
  have hK_cont : ContinuousOn K (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hf.le ▸ hf.integrableOn_bound)
    rwa [uIcc_of_le hf.le] at h
  have hdom_int : IntervalIntegrable (fun s ↦ k s * Real.exp (2 * K s) * dist w₁ w₂) volume a t :=
    intervalIntegrable_of_integrableOn_Icc
      ((integrableOn_mul_continuousOn hf.integrableOn_bound
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hK_cont))).mul_const _)
      ha t.2 t.2.1
  have hpt : ∀ᵐ s, s ∈ Ioc a (t : ℝ) →
      ‖f s (IccExtend hf.le u₁ s) - f s (IccExtend hf.le u₂ s)‖ ≤
        k s * Real.exp (2 * K s) * dist w₁ w₂ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf.ae_lipschitz,
      (ae_restrict_iff' measurableSet_Icc).mp hf.ae_nonneg] with s hslip hsk hst
    have hsb : s ∈ Icc a b := ⟨hst.1.le, hst.2.trans t.2.2⟩
    rw [IccExtend_of_mem hf.le u₁ hsb, IccExtend_of_mem hf.le u₂ hsb]
    have hdiff : ‖u₁ ⟨s, hsb⟩ - u₂ ⟨s, hsb⟩‖ ≤ Real.exp (2 * K s) * dist w₁ w₂ := by
      change ‖Real.exp (2 * K s) • w₁ ⟨s, hsb⟩ - Real.exp (2 * K s) • w₂ ⟨s, hsb⟩‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) ⟨s, hsb⟩) (Real.exp_nonneg _)
    calc ‖f s (u₁ ⟨s, hsb⟩) - f s (u₂ ⟨s, hsb⟩)‖
      _ ≤ k s * ‖u₁ ⟨s, hsb⟩ - u₂ ⟨s, hsb⟩‖ := hslip hsb _ _
      _ ≤ k s * (Real.exp (2 * K s) * dist w₁ w₂) := mul_le_mul_of_nonneg_left hdiff (hsk hsb)
      _ = k s * Real.exp (2 * K s) * dist w₁ w₂ := by ring
  have hnorm_P : ‖caratheodoryPicard hf x₀ u₁ t - caratheodoryPicard hf x₀ u₂ t‖ ≤
      (Real.exp (2 * K t) / 2) * dist w₁ w₂ := by
    change ‖(x₀ + ∫ s in a..(t : ℝ), f s (IccExtend hf.le u₁ s)) -
      (x₀ + ∫ s in a..(t : ℝ), f s (IccExtend hf.le u₂ s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    calc ‖∫ s in a..(t : ℝ), (f s (IccExtend hf.le u₁ s) - f s (IccExtend hf.le u₂ s))‖
      _ ≤ ∫ s in a..(t : ℝ), k s * Real.exp (2 * K s) * dist w₁ w₂ :=
          intervalIntegral.norm_integral_le_of_norm_le t.2.1 hpt hdom_int
      _ = (∫ s in a..(t : ℝ), k s * Real.exp (2 * K s)) * dist w₁ w₂ :=
          intervalIntegral.integral_mul_const _ _
      _ = ((Real.exp (2 * K t) - 1) / 2) * dist w₁ w₂ := by
          rw [integral_mul_exp_two_mul_integral hf.le hf.integrableOn_bound t.2]
      _ ≤ (Real.exp (2 * K t) / 2) * dist w₁ w₂ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  rw [dist_eq_norm]
  change ‖Real.exp (-2 * K t) • caratheodoryPicard hf x₀ u₁ t -
    Real.exp (-2 * K t) • caratheodoryPicard hf x₀ u₂ t‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-2 * K t) * ‖caratheodoryPicard hf x₀ u₁ t - caratheodoryPicard hf x₀ u₂ t‖
    _ ≤ Real.exp (-2 * K t) * ((Real.exp (2 * K t) / 2) * dist w₁ w₂) :=
        mul_le_mul_of_nonneg_left hnorm_P (Real.exp_nonneg _)
    _ = (Real.exp (-2 * K t) * Real.exp (2 * K t)) * (1 / 2 * dist w₁ w₂) := by ring
    _ = 1 / 2 * dist w₁ w₂ := by
        rw [← Real.exp_add, show -2 * K t + 2 * K t = 0 by ring, Real.exp_zero, one_mul]

section ForwardSol

variable [CompleteSpace E] {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}

private noncomputable def forwardSolMap (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    C(Icc a b, E) :=
  let _ : Nonempty C(Icc a b, E) := ⟨ContinuousMap.const _ x₀⟩
  bieleckiScale hf.le hf.integrableOn_bound 2
    ((contractingWith_caratheodoryContraction hf x₀).fixedPoint (caratheodoryContraction hf x₀))

/-- **Constructed forward Carathéodory solution.** From the six field-regularity
conditions alone, a continuous solution of the integral equation exists on the whole interval.
This differs from the private fixed-point constructor in [paperlib2026ac] by exposing proved
existence before choosing the public solution. No trajectory is supplied. -/
@[main_result, cite paperlib2026ac "ForwardSol, Bielecki construction" (relation := adapted)]
theorem IsCaratheodoryLipschitzOn.exists_forward_solution
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    ∃ x : ℝ → E, ContinuousOn x (Icc a b) ∧
      ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) := by
  let _ : Nonempty C(Icc a b, E) := ⟨ContinuousMap.const _ x₀⟩
  have hfix : caratheodoryPicard hf x₀ (forwardSolMap hf x₀) = forwardSolMap hf x₀ := by
    have h1 := congrArg (bieleckiScale hf.le hf.integrableOn_bound 2)
      ((contractingWith_caratheodoryContraction hf x₀).fixedPoint_isFixedPt)
    simpa only [forwardSolMap, caratheodoryContraction, bieleckiScale_neg_cancel] using h1
  refine ⟨IccExtend hf.le (forwardSolMap hf x₀),
    (forwardSolMap hf x₀).continuous.Icc_extend'.continuousOn, ?_⟩
  intro t ht
  simpa only [caratheodoryPicard, ContinuousMap.coe_mk, IccExtend_of_mem hf.le _ ht] using
    congrArg (fun u : C(Icc a b, E) ↦ u ⟨t, ht⟩) hfix.symm

/-- An actual forward solution chosen from proved existence. Uniqueness is on the interval;
values outside that interval are immaterial. This differs from the private fixed-point
selection in [paperlib2026ac] by choosing from a public existence theorem. -/
@[cite paperlib2026ac "IsCaratheodoryLipschitzOn.forwardSol" (relation := adapted)]
noncomputable def IsCaratheodoryLipschitzOn.forwardSol (hf : IsCaratheodoryLipschitzOn f a b k)
    (x₀ : E) : ℝ → E := (hf.exists_forward_solution x₀).choose

/-- Continuity of the constructed forward solution on its interval. -/
theorem IsCaratheodoryLipschitzOn.continuousOn_forwardSol (hf : IsCaratheodoryLipschitzOn f a b k)
    (x₀ : E) : ContinuousOn (hf.forwardSol x₀) (Icc a b) :=
  (hf.exists_forward_solution x₀).choose_spec.1

/-- The constructed forward solution satisfies the actual integral equation. -/
theorem IsCaratheodoryLipschitzOn.forwardSol_eq_add_intervalIntegral
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    ∀ t ∈ Icc a b, hf.forwardSol x₀ t = x₀ + ∫ s in a..t, f s (hf.forwardSol x₀ s) :=
  (hf.exists_forward_solution x₀).choose_spec.2

@[simp, grind =]
theorem IsCaratheodoryLipschitzOn.forwardSol_initial (hf : IsCaratheodoryLipschitzOn f a b k)
    (x₀ : E) : hf.forwardSol x₀ a = x₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    hf.forwardSol_eq_add_intervalIntegral x₀ a (left_mem_Icc.mpr hf.le)

/-- Absolute continuity of `hf.forwardSol x₀` on `[a, b]`. -/
theorem IsCaratheodoryLipschitzOn.absolutelyContinuousOnInterval_forwardSol
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    AbsolutelyContinuousOnInterval (hf.forwardSol x₀) a b :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hf.le
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₀))).mpr fun t ht ↦ by
      rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ t ht).1

/-- Almost-everywhere differential equation satisfied by `hf.forwardSol x₀` on `[a, b]`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "IsCaratheodoryLipschitzOn.ae_hasDerivAt_forwardSol"]
theorem IsCaratheodoryLipschitzOn.forwardSol_ae_hasDerivAt
    (hf : IsCaratheodoryLipschitzOn f a b k) (x₀ : E) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.forwardSol x₀) (f t (hf.forwardSol x₀ t)) t :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hf.le
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₀))).mpr fun t ht ↦ by
      rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ t ht).2

/-- Compatibility name for the forward solution's a.e. differential equation. -/
alias IsCaratheodoryLipschitzOn.ae_hasDerivAt_forwardSol :=
  IsCaratheodoryLipschitzOn.forwardSol_ae_hasDerivAt

end ForwardSol
end Bielecki

section ForwardPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quantitative $L^1$-Grönwall perturbation bound (forward form).**
For `f₁` $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `k` and continuous integral solutions
`x₁, x₂` (with `s ↦ f₂ s (x₂ s)` integrable on `[a, b]`), every `t ∈ [a, b]` satisfies
`‖x₁ t - x₂ t‖ ≤ (‖x₁ a - x₂ a‖ + ∫ s in a..t, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) * exp (∫ a..t, k)`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "norm_sub_le_of_eq_add_intervalIntegral"]
theorem norm_sub_le_of_eq_add_intervalIntegral {f₁ f₂ : ℝ → E → E} {x₁ x₂ : ℝ → E}
    {a b : ℝ} {k : ℝ → ℝ} (hf₁ : IsCaratheodoryLipschitzOn f₁ a b k)
    (hx₁ : ContinuousOn x₁ (Icc a b)) (hx₂ : ContinuousOn x₂ (Icc a b))
    (hf₂_int : IntegrableOn (fun s ↦ f₂ s (x₂ s)) (Icc a b))
    (h₁ : ∀ t ∈ Icc a b, x₁ t = x₁ a + ∫ s in a..t, f₁ s (x₁ s))
    (h₂ : ∀ t ∈ Icc a b, x₂ t = x₂ a + ∫ s in a..t, f₂ s (x₂ s)) :
    ∀ t ∈ Icc a b, ‖x₁ t - x₂ t‖ ≤
      (‖x₁ a - x₂ a‖ + ∫ s in a..t, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) *
        Real.exp (∫ s in a..t, k s) := by
  intro t ht
  have hf₁x₁ := hf₁.integrableOn_comp hx₁
  have hdiff_int : IntegrableOn (fun s ↦ ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) (Icc a b) :=
    ((hf₁.integrableOn_comp hx₂).sub hf₂_int).norm
  have hu_all : ContinuousOn (fun r ↦ ‖x₁ r - x₂ r‖) (Icc a b) := (hx₁.sub hx₂).norm
  have hku_all := integrableOn_mul_continuousOn hf₁.integrableOn_bound hu_all
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hf₁.le
  let C : ℝ := ‖x₁ a - x₂ a‖ + ∫ s in a..t, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖
  have hgr : ∀ r ∈ Icc a t, ‖x₁ r - x₂ r‖ ≤ C + ∫ s in a..r, k s * ‖x₁ s - x₂ s‖ := by
    intro r hr
    have hrb : r ∈ Icc a b := hsub hr
    have h1_i := intervalIntegrable_of_integrableOn_Icc hf₁x₁ ha hrb hr.1
    have h2_i := intervalIntegrable_of_integrableOn_Icc hf₂_int ha hrb hr.1
    have hku_i := intervalIntegrable_of_integrableOn_Icc hku_all ha hrb hr.1
    have hrem_i := intervalIntegrable_of_integrableOn_Icc hdiff_int ha hrb hr.1
    have hpt : ∀ᵐ s, s ∈ Ioc a r →
        ‖f₁ s (x₁ s) - f₂ s (x₂ s)‖ ≤ k s * ‖x₁ s - x₂ s‖ + ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₁.ae_lipschitz] with s hslip hsr
      calc ‖f₁ s (x₁ s) - f₂ s (x₂ s)‖
        _ = ‖(f₁ s (x₁ s) - f₁ s (x₂ s)) + (f₁ s (x₂ s) - f₂ s (x₂ s))‖ := by abel_nf
        _ ≤ ‖f₁ s (x₁ s) - f₁ s (x₂ s)‖ + ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖ := norm_add_le _ _
        _ ≤ k s * ‖x₁ s - x₂ s‖ + ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖ := by
            gcongr; exact hslip ⟨hsr.1.le, hsr.2.trans hrb.2⟩ _ _
    have hrem_le : (∫ s in a..r, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) ≤
        ∫ s in a..t, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖ :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (intervalIntegrable_of_integrableOn_Icc hdiff_int ha ht ht.1)
    have hdiff_eq : x₁ r - x₂ r = (x₁ a - x₂ a) + ∫ s in a..r, (f₁ s (x₁ s) - f₂ s (x₂ s)) := by
      rw [h₁ r hrb, h₂ r hrb, intervalIntegral.integral_sub h1_i h2_i]; abel
    calc ‖x₁ r - x₂ r‖
      _ ≤ ‖x₁ a - x₂ a‖ + ‖∫ s in a..r, (f₁ s (x₁ s) - f₂ s (x₂ s))‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ ‖x₁ a - x₂ a‖ + ∫ s in a..r, (k s * ‖x₁ s - x₂ s‖ + ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) := by
          gcongr; exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (hku_i.add hrem_i)
      _ = ‖x₁ a - x₂ a‖ + (∫ s in a..r, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) +
            ∫ s in a..r, k s * ‖x₁ s - x₂ s‖ := by
          rw [intervalIntegral.integral_add hku_i hrem_i]; ring
      _ ≤ C + ∫ s in a..r, k s * ‖x₁ s - x₂ s‖ := by linarith
  exact le_mul_exp_integral_of_le_add_integral_mul_l1 (hu_all.mono hsub)
    (hf₁.integrableOn_bound.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hf₁.ae_nonneg) hgr t ⟨ht.1, le_rfl⟩

/-- **Uniqueness of forward Carathéodory solutions on `[a, b]`.**
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "ForwardPerturbation, forward uniqueness"]
theorem IsCaratheodoryLipschitzOn.eqOn_forwardSol_of_eq_add_intervalIntegral [CompleteSpace E]
    {f : ℝ → E → E} {x : ℝ → E} {a b : ℝ} {k : ℝ → ℝ} {x₀ : E}
    (hf : IsCaratheodoryLipschitzOn f a b k) (hx : ContinuousOn x (Icc a b))
    (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s)) :
    EqOn x (hf.forwardSol x₀) (Icc a b) := by
  have hxa : x a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hsol a (left_mem_Icc.mpr hf.le)
  intro t ht
  have hbound := norm_sub_le_of_eq_add_intervalIntegral hf hx (hf.continuousOn_forwardSol x₀)
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₀))
    (fun r hr ↦ by rw [hxa]; exact hsol r hr)
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ r hr)
    t ht
  simp only [hxa, hf.forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

end ForwardPerturbation
end ForwardCaratheodory

/-! ### Backward Carathéodory ODEs via time reversal -/

section BackwardCaratheodory

section BackwardExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}

/-- The constructed backward Carathéodory solution, unique on `[a, b]`, of
`p(t) = p_b - ∫ s in t..b, f s (p s)` (i.e., `p' = f t (p t)` a.e. with `p(b) = p_b`). -/
noncomputable def IsCaratheodoryLipschitzOn.backwardSol (hf : IsCaratheodoryLipschitzOn f a b k)
    (p_b : E) : ℝ → E := fun t ↦ hf.reverse.forwardSol p_b (a + b - t)

@[simp, grind =]
theorem IsCaratheodoryLipschitzOn.backwardSol_terminal (hf : IsCaratheodoryLipschitzOn f a b k)
    (p_b : E) : hf.backwardSol p_b b = p_b := by simp [backwardSol]

/-- Continuity of `hf.backwardSol p_b` on `[a, b]`. -/
theorem IsCaratheodoryLipschitzOn.continuousOn_backwardSol (hf : IsCaratheodoryLipschitzOn f a b k)
    (p_b : E) : ContinuousOn (hf.backwardSol p_b) (Icc a b) :=
  (hf.reverse.continuousOn_forwardSol p_b).comp
    (continuous_const.sub continuous_id).continuousOn (mapsTo_sub_left_Icc a b)

/-- Backward integral equation satisfied by `hf.backwardSol p_b` on `[a, b]`. -/
theorem IsCaratheodoryLipschitzOn.backwardSol_eq_sub_intervalIntegral
    (hf : IsCaratheodoryLipschitzOn f a b k) (p_b : E) :
    ∀ t ∈ Icc a b, hf.backwardSol p_b t = p_b - ∫ s in t..b, f s (hf.backwardSol p_b s) := by
  intro t ht
  have hfwd := hf.reverse.forwardSol_eq_add_intervalIntegral p_b (a + b - t)
    (mapsTo_sub_left_Icc a b ht)
  have hcomp : (∫ s in a..(a + b - t), -f (a + b - s) (hf.reverse.forwardSol p_b s)) =
      -∫ τ in t..b, f τ (hf.backwardSol p_b τ) := by
    rw [intervalIntegral.integral_neg]; congr 1
    simpa only [backwardSol, sub_sub_cancel, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_left
        (fun τ ↦ f τ (hf.reverse.forwardSol p_b (a + b - τ))) (a + b) (a := a) (b := a + b - t)
  change hf.reverse.forwardSol p_b (a + b - t) = _
  rw [hfwd, hcomp, sub_eq_add_neg]

/-- Absolute continuity of `hf.backwardSol p_b` on `[a, b]`. -/
theorem IsCaratheodoryLipschitzOn.absolutelyContinuousOnInterval_backwardSol
    (hf : IsCaratheodoryLipschitzOn f a b k) (p_b : E) :
    AbsolutelyContinuousOnInterval (hf.backwardSol p_b) a b :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right hf.le
    (hf.integrableOn_comp (hf.continuousOn_backwardSol p_b))).mpr fun t ht ↦ by
      rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral p_b t ht).1

/-- Almost-everywhere differential equation satisfied by `hf.backwardSol p_b` on `[a, b]`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "IsCaratheodoryLipschitzOn.ae_hasDerivAt_backwardSol"]
theorem IsCaratheodoryLipschitzOn.backwardSol_ae_hasDerivAt
    (hf : IsCaratheodoryLipschitzOn f a b k) (p_b : E) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.backwardSol p_b) (f t (hf.backwardSol p_b t)) t :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right hf.le
    (hf.integrableOn_comp (hf.continuousOn_backwardSol p_b))).mpr fun t ht ↦ by
      rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral p_b t ht).2

/-- Compatibility name for the backward solution's a.e. differential equation. -/
alias IsCaratheodoryLipschitzOn.ae_hasDerivAt_backwardSol :=
  IsCaratheodoryLipschitzOn.backwardSol_ae_hasDerivAt

end BackwardExistence

section BackwardPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quantitative $L^1$-Grönwall perturbation bound (backward form).**
For `f₁` $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `k` and continuous backward solutions
`p₁, p₂` (with `s ↦ f₂ s (p₂ s)` integrable on `[a, b]`), every `t ∈ [a, b]` satisfies
`‖p₁ t - p₂ t‖ ≤ (‖p₁ b - p₂ b‖ + ∫ s in t..b, ‖f₁ s (p₂ s) - f₂ s (p₂ s)‖) * exp (∫ t..b, k)`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "norm_sub_le_of_eq_sub_intervalIntegral"]
theorem norm_sub_le_of_eq_sub_intervalIntegral {f₁ f₂ : ℝ → E → E} {p₁ p₂ : ℝ → E}
    {a b : ℝ} {k : ℝ → ℝ} (hf₁ : IsCaratheodoryLipschitzOn f₁ a b k)
    (hp₁ : ContinuousOn p₁ (Icc a b)) (hp₂ : ContinuousOn p₂ (Icc a b))
    (hf₂_int : IntegrableOn (fun s ↦ f₂ s (p₂ s)) (Icc a b))
    (h₁ : ∀ t ∈ Icc a b, p₁ t = p₁ b - ∫ s in t..b, f₁ s (p₁ s))
    (h₂ : ∀ t ∈ Icc a b, p₂ t = p₂ b - ∫ s in t..b, f₂ s (p₂ s)) :
    ∀ t ∈ Icc a b, ‖p₁ t - p₂ t‖ ≤
      (‖p₁ b - p₂ b‖ + ∫ s in t..b, ‖f₁ s (p₂ s) - f₂ s (p₂ s)‖) *
        Real.exp (∫ s in t..b, k s) := by
  intro t ht
  have hmap := mapsTo_sub_left_Icc a b
  have hx₁ : ContinuousOn (fun r ↦ p₁ (a + b - r)) (Icc a b) :=
    hp₁.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hx₂ : ContinuousOn (fun r ↦ p₂ (a + b - r)) (Icc a b) :=
    hp₂.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hg₂ : IntegrableOn (fun s ↦ -f₂ (a + b - s) (p₂ (a + b - s))) (Icc a b) :=
    ((measurePreserving_sub_left_restrict_Icc a b).integrable_comp_of_integrable hf₂_int).neg
  have hrev_eq : ∀ {f : ℝ → E → E} {p : ℝ → E},
      (∀ r ∈ Icc a b, p r = p b - ∫ s in r..b, f s (p s)) →
      ∀ r ∈ Icc a b, p (a + b - r) =
        p (a + b - a) + ∫ s in a..r, -f (a + b - s) (p (a + b - s)) := by
    intro f p hp r hr
    have hcomp : (∫ s in a..r, -f (a + b - s) (p (a + b - s))) =
        -∫ τ in (a + b - r)..b, f τ (p τ) := by
      rw [intervalIntegral.integral_neg]; congr 1
      simpa only [add_sub_cancel_left] using
        intervalIntegral.integral_comp_sub_left (fun τ ↦ f τ (p τ)) (a + b) (a := a) (b := r)
    rw [hcomp, ← sub_eq_add_neg]
    simpa only [add_sub_cancel_left] using hp (a + b - r) (hmap hr)
  have hres := norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun s z ↦ -f₂ (a + b - s) z) hf₁.reverse hx₁ hx₂ hg₂
    (hrev_eq h₁) (hrev_eq h₂) (a + b - t) (hmap ht)
  have hcomp_diff :
      (∫ s in a..(a + b - t),
        ‖-f₁ (a + b - s) (p₂ (a + b - s)) - -f₂ (a + b - s) (p₂ (a + b - s))‖) =
      ∫ τ in t..b, ‖f₁ τ (p₂ τ) - f₂ τ (p₂ τ)‖ := by
    simp_rw [neg_sub_neg, norm_sub_rev]
    simpa only [sub_sub_cancel, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_left
        (fun τ ↦ ‖f₁ τ (p₂ τ) - f₂ τ (p₂ τ)‖) (a + b) (a := a) (b := a + b - t)
  have hcomp_k : (∫ s in a..(a + b - t), k (a + b - s)) = ∫ τ in t..b, k τ := by
    simpa only [sub_sub_cancel, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_left k (a + b) (a := a) (b := a + b - t)
  simpa only [sub_sub_cancel, add_sub_cancel_left, hcomp_diff, hcomp_k] using hres

/-- **Uniqueness of backward Carathéodory solutions on `[a, b]`.**
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "BackwardPerturbation, backward uniqueness"]
theorem IsCaratheodoryLipschitzOn.eqOn_backwardSol_of_eq_sub_intervalIntegral [CompleteSpace E]
    {f : ℝ → E → E} {p : ℝ → E} {a b : ℝ} {k : ℝ → ℝ} {p_b : E}
    (hf : IsCaratheodoryLipschitzOn f a b k) (hp : ContinuousOn p (Icc a b))
    (hsol : ∀ t ∈ Icc a b, p t = p_b - ∫ s in t..b, f s (p s)) :
    EqOn p (hf.backwardSol p_b) (Icc a b) := by
  have hpb : p b = p_b := by
    simpa only [intervalIntegral.integral_same, sub_zero] using hsol b (right_mem_Icc.mpr hf.le)
  intro t ht
  have hbound := norm_sub_le_of_eq_sub_intervalIntegral hf hp (hf.continuousOn_backwardSol p_b)
    (hf.integrableOn_comp (hf.continuousOn_backwardSol p_b))
    (fun r hr ↦ by rw [hpb]; exact hsol r hr)
    (fun r hr ↦ by
      rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral p_b r hr)
    t ht
  simp only [hpb, hf.backwardSol_terminal, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

end BackwardPerturbation
end BackwardCaratheodory

/-! ### Linear $L^1$ adjoint ODEs and $L^1$-AC adjoint duality -/

section LinearAndAdjoint

/-- An affine-linear vector field `(t, x) ↦ A t x + g t` with `A ∈ L¹([a, b], E →L[ℝ] E)` and
`g ∈ L¹([a, b], E)` is $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `t ↦ ‖A t‖`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "isCaratheodoryLipschitzOn_linear"]
theorem isCaratheodoryLipschitzOn_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    IsCaratheodoryLipschitzOn (fun t x ↦ A t x + g t) a b (fun t ↦ ‖A t‖) := by
  refine ⟨hab, hAnorm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun x ↦ ((ContinuousLinearMap.apply ℝ E x).continuous.comp_aestronglyMeasurable hA).add
      hg.aestronglyMeasurable,
    by simpa only [map_zero, zero_add] using hg, Eventually.of_forall fun t x y ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, ← map_sub]; exact (A t).le_opNorm (x - y)

section HilbertAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : ℝ → H →L[ℝ] H} {a b : ℝ}

/-- The negated adjoint affine vector field `(t, p) ↦ -(A t).adjoint p - g t` on a real Hilbert
space is $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `t ↦ ‖A t‖`. -/
theorem isCaratheodoryLipschitzOn_neg_adjoint {g : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    IsCaratheodoryLipschitzOn (fun t p ↦ -(A t).adjoint p - g t) a b (fun t ↦ ‖A t‖) := by
  have hAdj_norm : (fun t ↦ ‖-(A t).adjoint‖) = fun t ↦ ‖A t‖ := by
    ext t; rw [norm_neg, LinearIsometryEquiv.norm_map]
  have hlin := isCaratheodoryLipschitzOn_linear hab
    (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA).neg
    (hAdj_norm ▸ hAnorm) hg.neg
  simpa only [hAdj_norm, neg_apply, Pi.neg_apply, sub_eq_add_neg] using hlin

private lemma integral_neg_adjoint_sub {g p : ℝ → H} {t : ℝ} :
    (∫ s in t..b, (-(A s).adjoint (p s) - g s)) = -∫ s in t..b, ((A s).adjoint (p s) + g s) := by
  rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by abel

/-- **Global existence and uniqueness for backward linear $L^1$ adjoint ODEs on a real Hilbert
space.** Given `A ∈ L¹([a, b], H →L[ℝ] H)`, `g ∈ L¹([a, b], H)`, and `p_b ∈ H`, there exists
an AC curve `p`, unique on `[a, b]` among continuous integral solutions, with `p b = p_b` and
`p t = p_b + ∫ s in t..b, ((A s).adjoint (p s) + g s)` (i.e., `p' = -(A t).adjoint p - g` a.e.).
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "existsUnique_backwardAdjointSol"]
theorem existsUnique_backwardAdjointSol {g : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) (hg : IntegrableOn g (Icc a b)) (p_b : H) :
    ∃ p : ℝ → H,
      AbsolutelyContinuousOnInterval p a b ∧ p b = p_b ∧
      (∀ t ∈ Icc a b, p t = p_b + ∫ s in t..b, ((A s).adjoint (p s) + g s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (-(A t).adjoint (p t) - g t) t) ∧
      ∀ q : ℝ → H, ContinuousOn q (Icc a b) →
        (∀ t ∈ Icc a b, q t = p_b + ∫ s in t..b, ((A s).adjoint (q s) + g s)) →
        EqOn q p (Icc a b) := by
  have hf := isCaratheodoryLipschitzOn_neg_adjoint hab hA hAnorm hg
  refine ⟨hf.backwardSol p_b, hf.absolutelyContinuousOnInterval_backwardSol p_b,
    hf.backwardSol_terminal p_b, fun t ht ↦ by
      rw [hf.backwardSol_eq_sub_intervalIntegral p_b t ht, integral_neg_adjoint_sub,
        sub_neg_eq_add],
    hf.ae_hasDerivAt_backwardSol p_b,
    fun q hq hq_sol ↦ hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hq fun t ht ↦ by
      rw [integral_neg_adjoint_sub, sub_neg_eq_add]; exact hq_sol t ht⟩

/-- **Homogeneous uniqueness for backward linear $L^1$ adjoint ODEs from any vanishing time.**
If `p` is continuous on `[a, b]` with `p t = p b + ∫ s in t..b, (A s).adjoint (p s)` and
`p t₀ = 0` at some `t₀ ∈ [a, b]`, then `p t = 0` for all `t ∈ [a, b]`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "eqOn_zero_of_backwardAdjoint_eq_zero"]
theorem eqOn_zero_of_backwardAdjoint_eq_zero {p : ℝ → H} {t₀ : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hsol : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s))
    (ht₀ : t₀ ∈ Icc a b) (hp₀ : p t₀ = 0) :
    ∀ t ∈ Icc a b, p t = 0 := by
  have hf := isCaratheodoryLipschitzOn_neg_adjoint hab hA hAnorm (integrableOn_zero (μ := volume))
  have hint_iv : IntervalIntegrable (fun s ↦ (A s).adjoint (p s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.integrableOn_comp hp).neg.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc)
  have hku_int := integrableOn_mul_continuousOn hAnorm hp.norm
  have hsub_t : ∀ t ∈ Icc a b, p t = -∫ s in t₀..t, (A s).adjoint (p s) := by
    intro t ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₀) (uIcc_of_le hab ▸ ht)))
      (hint_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht) right_mem_uIcc))
    have ht₀_eq := hsol t₀ ht₀
    rw [hp₀, ← hadj] at ht₀_eq
    rw [hsol t ht]
    refine eq_neg_of_add_eq_zero_left ?_
    calc (p b + ∫ s in t..b, (A s).adjoint (p s)) + ∫ s in t₀..t, (A s).adjoint (p s)
      _ = p b + ((∫ s in t₀..t, (A s).adjoint (p s)) + ∫ s in t..b, (A s).adjoint (p s)) := by abel
      _ = 0 := ht₀_eq.symm
  have hnorm_adj : ∀ s, ‖(A s).adjoint (p s)‖ ≤ ‖A s‖ * ‖p s‖ := fun s ↦ by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A s)]
    exact (A s).adjoint.le_opNorm (p s)
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    simpa only [zero_mul, norm_le_zero_iff] using
      le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0) (hp.norm.mono hsub)
        (hAnorm.mono_set hsub) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (fun r hr ↦ by
          rw [zero_add, hsub_t r (hsub hr), norm_neg]
          exact intervalIntegral.norm_integral_le_of_norm_le hr.1
            (Eventually.of_forall fun s _ ↦ hnorm_adj s)
            (intervalIntegrable_of_integrableOn_Icc hku_int ht₀ (hsub hr) hr.1))
        t ⟨hle, ht.2⟩
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    simpa only [zero_mul, norm_le_zero_iff] using
      le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := 0) (hp.norm.mono hsub)
        (hAnorm.mono_set hsub) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (fun r hr ↦ by
          rw [zero_add, hsub_t r (hsub hr), intervalIntegral.integral_symm, neg_neg]
          exact intervalIntegral.norm_integral_le_of_norm_le hr.2
            (Eventually.of_forall fun s _ ↦ hnorm_adj s)
            (intervalIntegrable_of_integrableOn_Icc hku_int (hsub hr) ht₀ hr.2))
        t ⟨ht.1, hle⟩

/-- Homogeneous uniqueness for backward linear $L^1$ adjoint ODEs when `p b = 0`. -/
theorem eqOn_zero_of_backwardAdjoint_terminal_zero {p : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hsol : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) (hpb : p b = 0) :
    ∀ t ∈ Icc a b, p t = 0 :=
  eqOn_zero_of_backwardAdjoint_eq_zero hab hA hAnorm hp hsol (right_mem_Icc.mpr hab) hpb

/-- Homogeneous uniqueness for backward linear $L^1$ adjoint ODEs when `p a = 0`. -/
theorem eqOn_zero_of_backwardAdjoint_initial_zero {p : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hsol : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, (A s).adjoint (p s)) (hpa : p a = 0) :
    ∀ t ∈ Icc a b, p t = 0 :=
  eqOn_zero_of_backwardAdjoint_eq_zero hab hA hAnorm hp hsol (left_mem_Icc.mpr hab) hpa

/-- **$L^1$-AC Adjoint Duality Identity on a real Hilbert space.**
If `y, p` are continuous on `[a, b]` solving `y t = y a + ∫ s in a..t, (A s (y s) + v s)` and
`p t = p b + ∫ s in t..b, ((A s).adjoint (p s) + g s)` with `A, v, g ∈ L¹([a, b])`, then
`⟪p b, y b⟫ - ⟪p a, y a⟫ = ∫ t in a..b, (⟪p t, v t⟫ - ⟪g t, y t⟫)`.
See [paperlib2026ac]. -/
@[main_result, cite paperlib2026ac "inner_adjoint_sub_eq_integral"]
theorem inner_adjoint_sub_eq_integral {v g y p : ℝ → H} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hv : IntegrableOn v (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hy_cont : ContinuousOn y (Icc a b)) (hp_cont : ContinuousOn p (Icc a b))
    (hy : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, (A s (y s) + v s))
    (hp : ∀ t ∈ Icc a b, p t = p b + ∫ s in t..b, ((A s).adjoint (p s) + g s)) :
    inner ℝ (p b) (y b) - inner ℝ (p a) (y a) =
      ∫ t in a..b, (inner ℝ (p t) (v t) - inner ℝ (g t) (y t)) := by
  have hy_ac :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      ((isCaratheodoryLipschitzOn_linear hab hA hAnorm hv).integrableOn_comp hy_cont)).mpr hy
  have hp_ac :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right hab
      ((isCaratheodoryLipschitzOn_neg_adjoint hab hA hAnorm hg).integrableOn_comp hp_cont)).mpr
        fun t ht ↦ by rw [integral_neg_adjoint_sub, sub_neg_eq_add]; exact hp t ht
  have hφ_ac : AbsolutelyContinuousOnInterval (fun t ↦ inner ℝ (p t) (y t)) a b :=
    (hp_ac.1.prodMk hy_ac.1).comp_of_contDiffAt
      (φ := fun q : H × H ↦ inner ℝ q.1 q.2) fun _ _ ↦ contDiff_inner.contDiffAt
  rw [← hφ_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp_ac.2,
    (ae_restrict_iff' measurableSet_Icc).mp hy_ac.2] with t hpt hyt ht
  have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)
  rw [((hpt ht_Icc).inner ℝ (hyt ht_Icc)).deriv, inner_sub_left, inner_neg_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left]
  ring

end HilbertAdjoint
end LinearAndAdjoint

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- **Positive discontinuous witness:** `(t, x) ↦ 1_{[0, 1]}(t) · x` on `[0, 2]` is
$L^1$-Carathéodory-Lipschitz on `ℝ` with discontinuous indicator weight `1_{[0, 1]}`. -/
theorem isCaratheodoryLipschitzOn_indicator_mul :
    IsCaratheodoryLipschitzOn
      (fun t (x : ℝ) ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * x) 0 2
      ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
  let k : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hk_meas : Measurable k := measurable_const.indicator measurableSet_Icc
  have hk_int : IntegrableOn k (Icc 0 2) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hk_nn : ∀ t : ℝ, 0 ≤ k t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  refine ⟨by norm_num, hk_int, Eventually.of_forall hk_nn,
    fun x ↦ (hk_meas.mul measurable_const).aestronglyMeasurable,
    by simpa only [mul_zero] using integrableOn_zero, Eventually.of_forall fun t x y ↦ ?_⟩
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn t), Real.norm_eq_abs]

/-- **Negative non-Lipschitz witness:** `(t, x) ↦ x ^ 2` on `ℝ` is not globally
$L^1$-Carathéodory-Lipschitz on `[0, 1]` for any weight `k : ℝ → ℝ`. -/
theorem not_isCaratheodoryLipschitzOn_sq (k : ℝ → ℝ) :
    ¬ IsCaratheodoryLipschitzOn (fun _ (x : ℝ) ↦ x ^ 2) 0 1 k := by
  intro hf
  have hne : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 1)) h0
    norm_num [Measure.restrict_apply_self, Real.volume_Icc] at h1
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨hne⟩
  obtain ⟨t, ht⟩ := hf.ae_lipschitz.exists
  have hspec := ht (|k t| + 1) 0
  simp only [sq, zero_mul, sub_zero, Real.norm_eq_abs] at hspec
  have hpos : 0 < |k t| + 1 := by positivity
  rw [abs_of_nonneg (mul_nonneg hpos.le hpos.le), abs_of_pos hpos] at hspec
  nlinarith [le_abs_self (k t)]

end Witnesses

end ODE
