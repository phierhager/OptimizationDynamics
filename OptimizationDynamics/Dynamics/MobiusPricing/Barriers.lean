/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.MetricTools
public import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Dynamics.MobiusPricing.MetricComparison

/-!
# Stationary barriers and restart for metric pricing dynamics

Clipped shifts of the stationary profile serve as sub- and supersolutions.
The active types determine the damping condition. Time translation yields
the restart estimate and cutoff envelopes.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open PDE.Viscosity TransportDamping

namespace PricingGame

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-! ### Elementary facts -/

theorem w_pos_of_lt {c e : ℝ} (he : 0 < e) (hle : e ≤ G.w c) : 0 < G.w c := he.trans_le hle

/-- The Hamiltonian at the shifted rest point, evaluated at the slope of the rest point. -/
theorem singularH_rest_add (G : PricingGame) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (y : ℝ)
    (hD : 0 < G.rest c - G.μ c) :
    singularH G.A G.B G.μ c (G.rest c + y) (G.B c / G.A c * (G.rest c - G.μ c))
      = G.A c * y / (G.rest c - G.μ c) := by
  have hA := G.hApos c hc
  have hB := G.hBpos c hc
  unfold singularH
  field_simp
  ring

/-- The Hamiltonian below the rest point, evaluated at the slope of the rest point. -/
theorem singularH_rest_sub (G : PricingGame) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (y : ℝ)
    (hD : 0 < G.rest c - G.μ c) :
    singularH G.A G.B G.μ c (G.rest c - y) (G.B c / G.A c * (G.rest c - G.μ c))
      = -(G.A c * y / (G.rest c - G.μ c)) := by
  have h := G.singularH_rest_add hc (-y) hD
  rw [← sub_eq_add_neg] at h
  rw [h]
  ring

/-- `μ ≤ β*` and `β* ≤ μ 1 ≤ …`: the cost gap bounds the markup of the rest point. -/
theorem rest_sub_le_w (G : PricingGame) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    G.rest c - G.μ c ≤ G.w c := by
  have := (G.rest_bounds hc).2
  unfold PricingGame.w
  linarith

theorem w_le_R' (G : PricingGame) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.μ 1 - G.μ c ≤ G.R :=
  G.w_le_R hc

theorem mu_le_top (G : PricingGame) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.μ c ≤ G.μ 1 :=
  G.hμ hc ⟨zero_le_one, le_rfl⟩ hc.2

/-! ### The barriers -/

/-- **The upper envelope barrier is a supersolution.** -/
theorem rest_envelope_super (hφ : SeparableMetric G.μ φ φmin φmax L) {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t) (T : ℝ) :
    IsMetricSuper φ G.A G.B G.μ T (fun t c ↦ min (G.μ 1) (G.rest c + e t)) := by
  refine isMetricSuper_min_cap (Ut := fun t _ ↦ ed t)
    (Uc := fun _ c ↦ G.B c / G.A c * (G.rest c - G.μ c))
    (fun c hc ↦ (G.hBpos c hc).le) ?_ ?_ ?_ ?_ ?_
  · intro t ht c _ _
    exact (hed t ht.1.le).const_add (G.rest c)
  · intro t _ c hc _
    exact (G.rest_hasDerivAt hc).add_const (e t)
  · intro t ht c hc _
    have := (G.rest_bounds (Ico_subset_Icc_self hc)).1
    linarith [hepos t ht.1.le]
  · intro t ht c hc hlt
    have h1 := (G.rest_bounds (Ico_subset_Icc_self hc)).1
    exact (hφ.min_pos.le).trans (hφ.lower c (Ico_subset_Icc_self hc) _
      (by linarith [hepos t ht.1.le]) hlt.le)
  · intro t ht c hc hlt hUc
    have hcI := Ico_subset_Icc_self hc
    have hA := G.hApos c hc
    have hB := G.hBpos c hc
    have he := hepos t ht.1.le
    have hD : 0 < G.rest c - G.μ c := by
      by_contra hD
      push Not at hD
      have : G.B c / G.A c * (G.rest c - G.μ c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB.le hA.le) hD
      linarith
    have hDw : G.rest c - G.μ c ≤ G.w c := G.rest_sub_le_w hcI
    have hew : e t ≤ G.w c := by
      have := (G.rest_bounds hcI).1
      unfold PricingGame.w
      linarith
    have hw := w_pos_of_lt he hew
    have hφU : φmin ≤ φ c (G.rest c + e t) :=
      hφ.lower c hcI _ (by linarith [(G.rest_bounds hcI).1]) hlt.le
    change 0 ≤ ed t + φ c (G.rest c + e t) *
      singularH G.A G.B G.μ c (G.rest c + e t) (G.B c / G.A c * (G.rest c - G.μ c))
    rw [G.singularH_rest_add hc (e t) hD]
    have hcr := hcrit t ht.1.le c hc hew
    -- `−e' ≤ φmin A e / w ≤ φmin A e / D ≤ φ A e / D`
    have h1 : -(ed t) ≤ φmin * G.A c * e t / G.w c := by
      rw [le_div_iff₀ hw]; linarith
    have h2 : φmin * G.A c * e t / G.w c ≤ φmin * (G.A c * e t / (G.rest c - G.μ c)) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hD hDw) hφ.min_pos.le
    have h3 : φmin * (G.A c * e t / (G.rest c - G.μ c))
        ≤ φ c (G.rest c + e t) * (G.A c * e t / (G.rest c - G.μ c)) :=
      mul_le_mul_of_nonneg_right hφU (by positivity)
    linarith

/-- **The lower envelope barrier is a subsolution.** -/
theorem rest_envelope_sub (hφ : SeparableMetric G.μ φ φmin φmax L) {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t) (T : ℝ) :
    IsMetricSub φ G.A G.B G.μ T (fun t c ↦ max (G.μ c) (G.rest c - e t)) := by
  refine isMetricSub_max_anchor (Ut := fun t _ ↦ -ed t)
    (Uc := fun _ c ↦ G.B c / G.A c * (G.rest c - G.μ c))
    (fun c hc ↦ (G.hBpos c hc).le) (fun c hc ↦ (G.hApos c hc).le) ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc
    have hcI := Ico_subset_Icc_self hc
    exact hφ.min_pos.le.trans (hφ.lower c hcI _ le_rfl (G.mu_le_top hcI))
  · intro t ht c _ _
    exact (hed t ht.1.le).const_sub (G.rest c)
  · intro t _ c hc _
    exact (G.rest_hasDerivAt hc).sub_const (e t)
  · intro t ht c hc hlt
    have hcI := Ico_subset_Icc_self hc
    have h2 := (G.rest_bounds hcI).2
    exact hφ.min_pos.le.trans (hφ.lower c hcI _ hlt.le (by linarith [hepos t ht.1.le]))
  · intro t ht c hc hlt
    have hA := G.hApos c hc
    have hB := G.hBpos c hc
    have he := hepos t ht.1.le
    change 0 < G.B c / G.A c * (G.rest c - G.μ c)
    exact mul_pos (div_pos hB hA) (by linarith)
  · intro t ht c hc hlt
    have hcI := Ico_subset_Icc_self hc
    have hA := G.hApos c hc
    have he := hepos t ht.1.le
    have hD : 0 < G.rest c - G.μ c := by linarith
    have hDw : G.rest c - G.μ c ≤ G.w c := G.rest_sub_le_w hcI
    have hew : e t ≤ G.w c := by linarith
    have hw := w_pos_of_lt he hew
    have hφU : φmin ≤ φ c (G.rest c - e t) :=
      hφ.lower c hcI _ hlt.le (by linarith [(G.rest_bounds hcI).2])
    change -ed t + φ c (G.rest c - e t) *
      singularH G.A G.B G.μ c (G.rest c - e t) (G.B c / G.A c * (G.rest c - G.μ c)) ≤ 0
    rw [G.singularH_rest_sub hc (e t) hD]
    have hcr := hcrit t ht.1.le c hc hew
    have h1 : -(ed t) ≤ φmin * G.A c * e t / G.w c := by
      rw [le_div_iff₀ hw]; linarith
    have h2 : φmin * G.A c * e t / G.w c ≤ φmin * (G.A c * e t / (G.rest c - G.μ c)) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hD hDw) hφ.min_pos.le
    have h3 : φmin * (G.A c * e t / (G.rest c - G.μ c))
        ≤ φ c (G.rest c - e t) * (G.A c * e t / (G.rest c - G.μ c)) :=
      mul_le_mul_of_nonneg_right hφU (by positivity)
    have e4 : φ c (G.rest c - e t) * -(G.A c * e t / (G.rest c - G.μ c))
        = -(φ c (G.rest c - e t) * (G.A c * e t / (G.rest c - G.μ c))) := by ring
    rw [e4]
    linarith

/-! ### Theorem 1(ii): the envelope criterion -/

/-- **Theorem 1(ii), envelope criterion, in every separable geometry.**  If `e > 0` has
derivative `ed`, `e 0 ≥ R`, and `−e'(t) w(c) ≤ φmin A(c) e(t)` whenever `e(t) ≤ w(c)`, then the
solution stays within `e` of the rest point. -/
theorem IsMetricSolution.envelope (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : G.R ≤ e 0)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ e t := by
  intro t ht c hc
  obtain ⟨hβ0, hβT⟩ := hβ
  obtain ⟨hβc, hβtop, hβmem, hsub, hsup⟩ := hβT t ht
  have hcomp := G.metricComparison hφ t ht
  have hecont : ContinuousOn (fun q : ℝ × ℝ ↦ e q.1) (pricingStrip t) := fun q hq ↦
    ((hed q.1 hq.1.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hrestc : ContinuousOn (fun q : ℝ × ℝ ↦ G.rest q.2) (pricingStrip t) :=
    (G.rest_continuous.comp continuous_snd).continuousOn
  have hμc : ContinuousOn (fun q : ℝ × ℝ ↦ G.μ q.2) (pricingStrip t) :=
    G.hμc.comp continuousOn_snd (fun q hq ↦ hq.2)
  have hR0 := G.R_nonneg
  -- upper barrier
  have hup := hcomp β (fun t c ↦ min (G.μ 1) (G.rest c + e t)) hβc.upperSemicontinuousOn
    ((continuousOn_const.inf (hrestc.add hecont)).lowerSemicontinuousOn)
    (fun q hq ↦ (hβmem q.1 hq.1 q.2 hq.2).2)
    (fun q hq ↦ ⟨le_min (G.mu_le_top hq.2)
      (by linarith [(G.rest_bounds hq.2).1, hepos q.1 hq.1.1]), min_le_left _ _⟩)
    hsub (G.rest_envelope_super hφ hed hepos hcrit t)
    (fun c hc ↦ by
      have hm := hβmem 0 ⟨le_rfl, ht⟩ c hc
      have h1 := (G.rest_bounds hc).1
      have h2 := G.w_le_R' hc
      exact le_min hm.2 (by linarith))
    (fun s hs ↦ by
      rw [hβtop s hs, G.rest_one]
      exact le_min le_rfl (by linarith [hepos s hs.1]))
    t ⟨ht, le_rfl⟩ c hc
  -- lower barrier
  have hlo := hcomp (fun t c ↦ max (G.μ c) (G.rest c - e t)) β
    ((hμc.sup (hrestc.sub hecont)).upperSemicontinuousOn)
    hβc.lowerSemicontinuousOn
    (fun q hq ↦ max_le (G.mu_le_top hq.2)
      (by linarith [(G.rest_bounds hq.2).2, hepos q.1 hq.1.1]))
    (fun q hq ↦ hβmem q.1 hq.1 q.2 hq.2)
    (G.rest_envelope_sub hφ hed hepos hcrit t) hsup
    (fun c hc ↦ by
      have hm := hβmem 0 ⟨le_rfl, ht⟩ c hc
      have h1 := (G.rest_bounds hc).2
      have h2 := G.w_le_R' hc
      exact max_le hm.1 (by unfold PricingGame.R at h2 hinit; linarith))
    (fun s hs ↦ by
      rw [hβtop s hs, G.rest_one]
      exact max_le le_rfl (by linarith [hepos s hs.1]))
    t ⟨ht, le_rfl⟩ c hc
  have h1 : β t c ≤ G.rest c + e t := hup.trans (min_le_right _ _)
  have h2 : G.rest c - e t ≤ β t c := (le_max_right _ _).trans hlo
  rw [abs_le]
  constructor <;> linarith

/-! ### Theorem 1(ii): restart, cutoff and convergence -/

/-- **Theorem 1(ii), restart, in every separable geometry.**  A uniform error bound at time `S`
persists at all later times. -/
theorem IsMetricSolution.restart (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {S t δ : ℝ} (hS : 0 ≤ S) (hSt : S ≤ t)
    (herr : ∀ c ∈ Icc (0 : ℝ) 1, |β S c - G.rest c| ≤ δ) :
    ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ δ := by
  intro c hc
  have ht : 0 ≤ t := hS.trans hSt
  obtain ⟨-, hβT⟩ := hβ
  obtain ⟨hβc, hβtop, hβmem, hsol⟩ := hβT t ht
  -- the shifted solution on `[0, t − S]`
  have hbd : ∃ K, ∀ q ∈ pricingStrip t, |β q.1 q.2| ≤ K := by
    refine ⟨|G.μ 0| + |G.μ 1|, fun q hq ↦ ?_⟩
    have hm := hβmem q.1 hq.1 q.2 hq.2
    have h0 : G.μ 0 ≤ G.μ q.2 := G.hμ ⟨le_rfl, zero_le_one⟩ hq.2 hq.2.1
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (G.μ 0), le_abs_self (G.μ 1), abs_nonneg (G.μ 0),
      abs_nonneg (G.μ 1)]
  have hsh := hsol.shift hS hSt hbd
  set T' := t - S with hT'
  have hT'0 : 0 ≤ T' := by linarith
  set γ : ℝ → ℝ → ℝ := fun τ c ↦ β (S + τ) c with hγ
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (S + q.1, q.2)) (pricingStrip T') (pricingStrip t) :=
    fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  have hγc : ContinuousOn (fun q : ℝ × ℝ ↦ γ q.1 q.2) (pricingStrip T') :=
    hβc.comp (by fun_prop) hmaps
  have hγmem : ∀ q ∈ pricingStrip T', G.μ q.2 ≤ γ q.1 q.2 ∧ γ q.1 q.2 ≤ G.μ 1 :=
    fun q hq ↦ hβmem (S + q.1) (hmaps hq).1 q.2 hq.2
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (herr 0 ⟨le_rfl, zero_le_one⟩)
  -- compare with the constant envelopes `δ' > δ`
  refine le_of_forall_gt_imp_ge_of_dense fun δ' hδ' ↦ ?_
  have hδ'0 : 0 < δ' := hδ0.trans_lt hδ'
  have hed : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun _ : ℝ ↦ δ') 0 s := fun s _ ↦ hasDerivAt_const s δ'
  have hepos : ∀ s : ℝ, 0 ≤ s → 0 < (fun _ : ℝ ↦ δ') s := fun _ _ ↦ hδ'0
  have hcrit : ∀ s : ℝ, 0 ≤ s → ∀ c ∈ Ico (0 : ℝ) 1, (fun _ : ℝ ↦ δ') s ≤ G.w c →
      -((fun _ : ℝ ↦ (0 : ℝ)) s) * G.w c ≤ φmin * G.A c * (fun _ : ℝ ↦ δ') s := by
    intro s _ c hc _
    simp only [neg_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hφ.min_pos.le (G.hApos c hc).le) hδ'0.le
  have hcomp := G.metricComparison hφ T' hT'0
  have hrestc : ContinuousOn (fun q : ℝ × ℝ ↦ G.rest q.2) (pricingStrip T') :=
    (G.rest_continuous.comp continuous_snd).continuousOn
  have hμc : ContinuousOn (fun q : ℝ × ℝ ↦ G.μ q.2) (pricingStrip T') :=
    G.hμc.comp continuousOn_snd (fun q hq ↦ hq.2)
  have hTT : T' ∈ Icc (0 : ℝ) T' := ⟨hT'0, le_rfl⟩
  have hup := hcomp γ (fun _ c ↦ min (G.μ 1) (G.rest c + δ')) hγc.upperSemicontinuousOn
    ((continuousOn_const.inf (hrestc.add continuousOn_const)).lowerSemicontinuousOn)
    (fun q hq ↦ (hγmem q hq).2)
    (fun q hq ↦ ⟨le_min (G.mu_le_top hq.2) (by linarith [(G.rest_bounds hq.2).1]),
      min_le_left _ _⟩)
    hsh.1 (G.rest_envelope_super hφ hed hepos hcrit T')
    (fun c hc ↦ by
      have hm := hγmem (0, c) ⟨⟨le_rfl, hT'0⟩, hc⟩
      have he := herr c hc
      simp only [hγ, add_zero] at hm ⊢
      exact le_min hm.2 (by linarith [(abs_le.mp he).2]))
    (fun s hs ↦ by
      simp only [hγ]
      rw [hβtop (S + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, G.rest_one]
      exact le_min le_rfl (by linarith))
    T' hTT c hc
  have hlo := hcomp (fun _ c ↦ max (G.μ c) (G.rest c - δ')) γ
    ((hμc.sup (hrestc.sub continuousOn_const)).upperSemicontinuousOn)
    hγc.lowerSemicontinuousOn
    (fun q hq ↦ max_le (G.mu_le_top hq.2) (by linarith [(G.rest_bounds hq.2).2]))
    hγmem (G.rest_envelope_sub hφ hed hepos hcrit T') hsh.2
    (fun c hc ↦ by
      have hm := hγmem (0, c) ⟨⟨le_rfl, hT'0⟩, hc⟩
      have he := herr c hc
      simp only [hγ, add_zero] at hm ⊢
      exact max_le hm.1 (by linarith [(abs_le.mp he).1]))
    (fun s hs ↦ by
      simp only [hγ]
      rw [hβtop (S + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, G.rest_one]
      exact max_le le_rfl (by linarith))
    T' hTT c hc
  have hγt : γ T' c = β t c := by simp only [hγ, hT']; ring_nf
  rw [hγt] at hup hlo
  have h1 : β t c ≤ G.rest c + δ' := hup.trans (min_le_right _ _)
  have h2 : G.rest c - δ' ≤ β t c := (le_max_right _ _).trans hlo
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 1(ii), cutoff bound, in every separable geometry.** -/
theorem IsMetricSolution.cutoff (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {d a : ℝ} (hd : d ∈ Ico (0 : ℝ) 1)
    (ha : 0 < a) (haA : ∀ c ∈ Icc (0 : ℝ) d, a ≤ G.A c) (hR : 0 < G.R) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - G.rest c| ≤ G.w d + G.R * Real.exp (-(φmin * a / G.R) * t) := by
  have hwd : 0 ≤ G.w d := G.w_nonneg (Ico_subset_Icc_self hd)
  have hm := hφ.min_pos
  have hlam : 0 < φmin * a / G.R := div_pos (mul_pos hm ha) hR
  apply hβ.envelope hφ (e := fun t ↦ G.w d + G.R * Real.exp (-(φmin * a / G.R) * t))
    (ed := fun t ↦ G.R * (Real.exp (-(φmin * a / G.R) * t) * (-(φmin * a / G.R))))
  · intro t _
    have h := ((hasDerivAt_id t).const_mul (-(φmin * a / G.R))).exp.const_mul G.R
    simpa using h.const_add (G.w d)
  · intro t _
    have := Real.exp_pos (-(φmin * a / G.R) * t)
    positivity
  · simpa using hwd
  · intro t ht c hc hact
    set z := G.R * Real.exp (-(φmin * a / G.R) * t) with hz
    have hz0 : 0 < z := mul_pos hR (Real.exp_pos _)
    have hzle : z ≤ G.w c := by linarith
    have hwR : G.w c ≤ G.R := G.w_le_R (Ico_subset_Icc_self hc)
    have hcd : c ≤ d := by
      by_contra hcon
      push Not at hcon
      have hmono := G.hμ (Ico_subset_Icc_self hd) (Ico_subset_Icc_self hc) hcon.le
      unfold PricingGame.w at hact hwd
      linarith
    have hAc := haA c ⟨hc.1, hcd⟩
    have hAc0 : 0 ≤ G.A c := (G.hApos c hc).le
    change -(G.R * (Real.exp (-(φmin * a / G.R) * t) * -(φmin * a / G.R))) * G.w c ≤
      φmin * G.A c * (G.w d + G.R * Real.exp (-(φmin * a / G.R) * t))
    have e1 : -(G.R * (Real.exp (-(φmin * a / G.R) * t) * -(φmin * a / G.R)))
        = (φmin * a / G.R) * z := by rw [hz]; ring
    rw [e1]
    have h2 : (φmin * a / G.R) * z * G.w c ≤ (φmin * a / G.R) * z * G.R :=
      mul_le_mul_of_nonneg_left hwR (mul_nonneg hlam.le hz0.le)
    have h3 : (φmin * a / G.R) * z * G.R = φmin * a * z := by field_simp
    have h4 : φmin * a * z ≤ φmin * G.A c * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAc hm.le) hz0.le
    have h5 : φmin * G.A c * z ≤ φmin * G.A c * (G.w d + z) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hm.le hAc0)
    linarith

/-- **Theorem 1(ii), the case `R = 0`.** -/
theorem IsMetricSolution.eq_rest_of_R_eq_zero {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) (hR : G.R = 0) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, β t c = G.rest c := by
  intro t ht c hc
  have hm := (hβ.2 t ht).2.2.1 t ⟨ht, le_rfl⟩ c hc
  have h3 := G.rest_bounds hc
  have hμc : G.μ c = G.μ 1 := by
    have := G.hμ ⟨le_rfl, zero_le_one⟩ hc hc.1
    have h4 := G.hμ hc ⟨zero_le_one, le_rfl⟩ hc.2
    unfold PricingGame.R at hR
    linarith
  linarith [hm.1, hm.2]

/-- **Lemma B.7, lower barriers, in every separable geometry.**  A classical subsolution of
`(GF_φ)` with positive slope, above the anchor, below the solution at `t = 0` and at `c = 1`,
stays below the solution. -/
theorem IsMetricSolution.lowerBarrier (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {W Wt Wc : ℝ → ℝ → ℝ}
    (hWcont : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (pricingStrip T))
    (hWt : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s ↦ W s c) (Wt t c) t)
    (hWc : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y ↦ W t y) (Wc t c) c)
    (hWμ : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, G.μ c ≤ W t c)
    (hWpos : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, 0 < Wc t c)
    (hsub : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1,
      Wt t c ≤ φ c (W t c) * (G.A c - G.B c * (W t c - G.μ c) / Wc t c))
    (hW0 : ∀ c ∈ Icc (0 : ℝ) 1, W 0 c ≤ b c) (hW1 : ∀ t : ℝ, 0 ≤ t → W t 1 ≤ G.μ 1) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, W t c ≤ β t c := by
  intro t ht c hc
  obtain ⟨hβ0, hβT⟩ := hβ
  obtain ⟨hβc, hβtop, hβmem, hsol⟩ := hβT t ht
  -- `W ≤ μ 1`: `W(s, ·)` is increasing for `s > 0`, and `W(0, ·) ≤ b ≤ μ 1`
  have hWcap : ∀ q ∈ pricingStrip t, W q.1 q.2 ≤ G.μ 1 := by
    intro q hq
    rcases eq_or_lt_of_le hq.1.1 with h0 | hpos
    · rw [← h0]
      have hb := (hβmem 0 ⟨le_rfl, ht⟩ q.2 hq.2).2
      rw [hβ0 q.2 hq.2] at hb
      have := hW0 q.2 hq.2
      linarith
    · have hcW : ContinuousOn (W q.1) (Icc 0 1) := by
        have := hWcont t ht
        exact this.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy ↦ ⟨hq.1, hy⟩)
      have hmono : MonotoneOn (W q.1) (Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcW ?_ ?_
        · intro y hy
          rw [interior_Icc] at hy
          exact (hWc q.1 hpos y ⟨hy.1.le, hy.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          rw [(hWc q.1 hpos y ⟨hy.1.le, hy.2⟩).deriv]
          exact (hWpos q.1 hpos y ⟨hy.1.le, hy.2⟩).le
      exact (hmono hq.2 ⟨zero_le_one, le_rfl⟩ hq.2.2).trans (hW1 q.1 hq.1.1)
  have hWsub : IsMetricSub φ G.A G.B G.μ t W := by
    refine isMetricSub_of_classical (fun c hc ↦ (G.hBpos c hc).le)
      (fun s hs c hc ↦ hWt s hs.1 c hc) (fun s hs c hc ↦ hWc s hs.1 c hc)
      (fun s hs c hc ↦ hWμ s hs.1 c hc) ?_ (fun s hs c hc ↦ hWpos s hs.1 c hc) ?_
    · intro s hs c hc
      exact hφ.min_pos.le.trans (hφ.lower c (Ico_subset_Icc_self hc) _ (hWμ s hs.1 c hc)
        (hWcap (s, c) ⟨⟨hs.1.le, hs.2⟩, Ico_subset_Icc_self hc⟩))
    · intro s hs c hc
      have h := hsub s hs.1 c hc
      unfold singularH
      have e : φ c (W s c) * (G.A c - G.B c * (W s c - G.μ c) / Wc s c)
          = -(φ c (W s c) * (-G.A c + G.B c * (W s c - G.μ c) / Wc s c)) := by ring
      rw [e] at h
      linarith
  have := G.metricComparison hφ t ht W β (hWcont t ht).upperSemicontinuousOn
    hβc.lowerSemicontinuousOn hWcap (fun q hq ↦ hβmem q.1 hq.1 q.2 hq.2) hWsub hsol.2
    (fun c hc ↦ (hW0 c hc).trans (hβ0 c hc).ge)
    (fun s hs ↦ (hW1 s hs.1).trans (hβtop s hs).ge)
  exact this t ⟨ht, le_rfl⟩ c hc

/-! ### Theorem 1(i): monotonicity -/

/-- **Theorem 1(i), monotonicity.**  The solution is nondecreasing in the type at every time. -/
theorem IsMetricSolution.monotone {b : ℝ → ℝ} (hb : G.Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (β t) (Icc 0 1) := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0]
    intro x hx y hy hxy
    rw [hβ.1 x hx, hβ.1 y hy]
    exact hb.2.1 hx hy hxy
  · obtain ⟨hβc, -, hβmem, hsol⟩ := hβ.2 t ht
    exact hsol.monotoneOn hβc G.hμ (fun s hs c hc ↦ (hβmem s hs c hc).1) ⟨hpos, le_rfl⟩

/-! ### The Euclidean geometry -/

end PricingGame

end OptimizationDynamics.Game.MobiusPricing
