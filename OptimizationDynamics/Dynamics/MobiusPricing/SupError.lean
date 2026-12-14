/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.TransportDamping.PowerDecay
public import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow
public import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ENatToNat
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
import OptimizationDynamics.Dynamics.MobiusPricing.Barriers
import OptimizationDynamics.Dynamics.MobiusPricing.MetricComparison

/-!
# The sup-norm error and its upper Dini derivative

The trajectory can be restarted from any time and compared with an
envelope starting at its current sup-norm error.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open PDE.Viscosity TransportDamping MeasureTheory Interval

namespace PricingGame

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-! ### The restart as a solution -/

/-- **Time invariance.**  The solution restarted at a time `S ≥ 0` is the solution from the
strategy `β(S, ·)`. -/
theorem IsMetricSolution.timeShift {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {S : ℝ} (hS : 0 ≤ S) :
    G.IsMetricSolution φ (β S) (fun τ c ↦ β (S + τ) c) := by
  refine ⟨fun c _ ↦ by simp, fun T hT ↦ ?_⟩
  obtain ⟨hβc, hβtop, hβmem, hsol⟩ := hβ.2 (S + T) (by linarith)
  have hbd : ∃ K, ∀ q ∈ pricingStrip (S + T), |β q.1 q.2| ≤ K := by
    refine ⟨|G.μ 0| + |G.μ 1|, fun q hq ↦ ?_⟩
    have hm := hβmem q.1 hq.1 q.2 hq.2
    have h0 : G.μ 0 ≤ G.μ q.2 := G.hμ ⟨le_rfl, zero_le_one⟩ hq.2 hq.2.1
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (G.μ 0), le_abs_self (G.μ 1), abs_nonneg (G.μ 0),
      abs_nonneg (G.μ 1)]
  have hsh := hsol.shift hS (by linarith) hbd
  rw [add_sub_cancel_left] at hsh
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (S + q.1, q.2)) (pricingStrip T)
      (pricingStrip (S + T)) :=
    fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  refine ⟨hβc.comp (by fun_prop) hmaps, fun s hs ↦ hβtop (S + s) ?_,
    fun s hs c hc ↦ hβmem (S + s) ?_ c hc, hsh⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-! ### (1) The envelope criterion from the current error -/

/-- **Envelope criterion from the initial error.**  As `IsMetricSolution.envelope`, with the
hypothesis `e 0 ≥ R` replaced by `|β(0, c) − β*(c)| ≤ e 0` on `[0,1]`. -/
theorem IsMetricSolution.envelope_of_init (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, |β 0 c - G.rest c| ≤ e 0)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ e t := by
  intro t ht c hc
  obtain ⟨-, hβT⟩ := hβ
  obtain ⟨hβc, hβtop, hβmem, hsub, hsup⟩ := hβT t ht
  have hcomp := G.metricComparison hφ t ht
  have hecont : ContinuousOn (fun q : ℝ × ℝ ↦ e q.1) (pricingStrip t) := fun q hq ↦
    ((hed q.1 hq.1.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hrestc : ContinuousOn (fun q : ℝ × ℝ ↦ G.rest q.2) (pricingStrip t) :=
    (G.rest_continuous.comp continuous_snd).continuousOn
  have hμc : ContinuousOn (fun q : ℝ × ℝ ↦ G.μ q.2) (pricingStrip t) :=
    G.hμc.comp continuousOn_snd (fun q hq ↦ hq.2)
  -- upper barrier
  have hup := hcomp β (fun t c ↦ min (G.μ 1) (G.rest c + e t)) hβc.upperSemicontinuousOn
    ((continuousOn_const.inf (hrestc.add hecont)).lowerSemicontinuousOn)
    (fun q hq ↦ (hβmem q.1 hq.1 q.2 hq.2).2)
    (fun q hq ↦ ⟨le_min (G.mu_le_top hq.2)
      (by linarith [(G.rest_bounds hq.2).1, hepos q.1 hq.1.1]), min_le_left _ _⟩)
    hsub (G.rest_envelope_super hφ hed hepos hcrit t)
    (fun c hc ↦ by
      have hm := hβmem 0 ⟨le_rfl, ht⟩ c hc
      exact le_min hm.2 (by linarith [(abs_le.mp (hinit c hc)).2]))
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
      exact max_le hm.1 (by linarith [(abs_le.mp (hinit c hc)).1]))
    (fun s hs ↦ by
      rw [hβtop s hs, G.rest_one]
      exact max_le le_rfl (by linarith [hepos s hs.1]))
    t ⟨ht, le_rfl⟩ c hc
  have h1 : β t c ≤ G.rest c + e t := hup.trans (min_le_right _ _)
  have h2 : G.rest c - e t ≤ β t c := (le_max_right _ _).trans hlo
  rw [abs_le]
  constructor <;> linarith

/-- **(1) The envelope criterion from any time.**  If at a time `t₀ ≥ 0` the error is at most
`e 0`, and `e > 0` satisfies the envelope criterion, then `|β(t₀ + s, ·) − β*| ≤ e s` for all
`s ≥ 0`. -/
theorem IsMetricSolution.envelope_from (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, |β t₀ c - G.rest c| ≤ e 0)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t) :
    ∀ s : ℝ, 0 ≤ s → ∀ c ∈ Icc (0 : ℝ) 1, |β (t₀ + s) c - G.rest c| ≤ e s :=
  (hβ.timeShift ht₀).envelope_of_init hφ hed hepos (fun c hc ↦ by simpa using hinit c hc) hcrit

/-! ### The Lyapunov functional -/

/-- The uniform error `V(t) = sup_{c ∈ [0,1]} |β(t, c) − β*(c)|`. -/
noncomputable def supError (G : PricingGame) (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun c ↦ |β t c - G.rest c|) '' Icc 0 1)

/-- A uniform pointwise bound bounds `V`. -/
theorem supError_le {β : ℝ → ℝ → ℝ} {t M : ℝ}
    (h : ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ M) : G.supError β t ≤ M :=
  csSup_le ((nonempty_Icc.mpr zero_le_one).image _) (by
    rintro _ ⟨c, hc, rfl⟩
    exact h c hc)

theorem supError_nonneg (β : ℝ → ℝ → ℝ) (t : ℝ) (hbd : ∀ c ∈ Icc (0 : ℝ) 1,
    |β t c - G.rest c| ≤ G.R) : 0 ≤ G.supError β t :=
  (abs_nonneg _).trans (le_csSup ⟨G.R, by rintro _ ⟨c, hc, rfl⟩; exact hbd c hc⟩
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- Along a solution the error is at most `R`. -/
theorem IsMetricSolution.abs_sub_le_R {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t) :
    ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ G.R := by
  intro c hc
  have hm := (hβ.2 t ht).2.2.1 t ⟨ht, le_rfl⟩ c hc
  have h1 := G.rest_bounds hc
  have h2 := G.w_le_R' hc
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

/-- Along a solution, `V(t)` bounds every pointwise error at time `t`. -/
theorem IsMetricSolution.abs_sub_le_supError {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t) :
    ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ G.supError β t := fun c hc ↦
  le_csSup ⟨G.R, by rintro _ ⟨c', hc', rfl⟩; exact hβ.abs_sub_le_R ht c' hc'⟩
    ⟨c, hc, rfl⟩

theorem IsMetricSolution.supError_nonneg {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G.supError β t :=
  G.supError_nonneg β t (hβ.abs_sub_le_R ht)

theorem IsMetricSolution.supError_le_R {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t) : G.supError β t ≤ G.R :=
  supError_le (hβ.abs_sub_le_R ht)

/-- **(1) in terms of `V`.**  Every envelope with `e 0 ≥ V(t₀)` bounds `V(t₀ + ·)`. -/
theorem IsMetricSolution.supError_le_of_envelope (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : G.supError β t₀ ≤ e 0)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t) {s : ℝ} (hs : 0 ≤ s) :
    G.supError β (t₀ + s) ≤ e s :=
  supError_le (hβ.envelope_from hφ ht₀ hed hepos
    (fun c hc ↦ (hβ.abs_sub_le_supError ht₀ c hc).trans hinit) hcrit s hs)

/-- **`V` is nonincreasing.** -/
theorem IsMetricSolution.supError_antitone (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ s) : G.supError β s ≤ G.supError β t :=
  supError_le (hβ.restart hφ ht hts (hβ.abs_sub_le_supError ht))

/-! ### (2) Power dissipation -/

/-- **(2) Power dissipation.**  If `A ≥ a w^p` on `[0,1)` with `a > 0` and real `p ≥ 1`, then
`V(t + s) ≤ powerDecay p (φmin a) (V t) s` for all `t, s ≥ 0`: `V` lies below the solution of
`e' = −φmin a e^p` started from its current value. -/
theorem IsMetricSolution.supError_power (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {p a : ℝ} (hp : 1 ≤ p)
    (ha : 0 < a) (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ^ p ≤ G.A c) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    G.supError β (t + s) ≤ powerDecay p (φmin * a) (G.supError β t) s := by
  have hma : 0 ≤ φmin * a := (mul_pos hφ.min_pos ha).le
  have hV0 := hβ.supError_nonneg ht
  rcases eq_or_lt_of_le hV0 with hV | hV
  · -- `V t = 0`: the solution sits at the rest point from time `t` on
    rw [← hV]
    refine (supError_le (M := 0) ?_).trans (powerDecay_nonneg hp hma le_rfl hs)
    exact hβ.restart hφ ht (by linarith) (fun c hc ↦ hV ▸ hβ.abs_sub_le_supError ht c hc)
  · have hgrowth' : ∀ c ∈ Ico (0 : ℝ) 1, φmin * a * G.w c ^ p ≤ φmin * G.A c := by
      intro c hc
      have := mul_le_mul_of_nonneg_left (hgrowth c hc) hφ.min_pos.le
      linarith
    refine hβ.supError_le_of_envelope hφ ht
      (fun t ht ↦ powerDecay_hasDerivAt hp hma hV0 ht)
      (fun t ht ↦ powerDecay_pos hp hma hV ht) (by simp) ?_ hs
    intro t ht c hc hle
    have h := power_envelope_criterion hp hma hV0 hgrowth' t ht c hc hle
    rw [neg_neg]
    linarith

/-- **(2), `p = 1`.**  `V(t + s) ≤ V(t) e^{−φmin a s}`. -/
theorem IsMetricSolution.supError_power_one (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {a : ℝ} (ha : 0 < a)
    (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ≤ G.A c) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    G.supError β (t + s) ≤ G.supError β t * Real.exp (-(φmin * a * s)) := by
  have h := hβ.supError_power hφ le_rfl ha (fun c hc ↦ by simpa using hgrowth c hc) ht hs
  rwa [powerDecay_one] at h

/-- The Bernoulli profile from a positive value, in the form `(R^{1−p} + (p−1) k s)^{−1/(p−1)}`. -/
theorem powerDecay_eq_rpow {p k R s : ℝ} (hp : 1 < p) (hk : 0 ≤ k) (hR : 0 < R) (hs : 0 ≤ s) :
    powerDecay p k R s = (R ^ (1 - p) + (p - 1) * k * s) ^ (-1 / (p - 1)) := by
  rw [powerDecay_of_one_lt hp]
  have hB := powerDecay_base_pos hp.le hk hR.le hs
  have hRR : R ^ (1 - p) * R ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hR]
    simp
  have hsplit : R ^ (1 - p) + (p - 1) * k * s
      = R ^ (1 - p) * (1 + (p - 1) * k * R ^ (p - 1) * s) := by
    rw [mul_add, mul_one]
    congr 1
    calc (p - 1) * k * s = R ^ (1 - p) * R ^ (p - 1) * ((p - 1) * k * s) := by rw [hRR, one_mul]
      _ = R ^ (1 - p) * ((p - 1) * k * R ^ (p - 1) * s) := by ring
  have hR1 : (R ^ (1 - p)) ^ (-1 / (p - 1)) = R := by
    rw [← Real.rpow_mul hR.le]
    have : (1 - p) * (-1 / (p - 1)) = 1 := by
      field_simp [(sub_pos.mpr hp).ne']
      ring
    rw [this, Real.rpow_one]
  rw [hsplit, Real.mul_rpow (Real.rpow_nonneg hR.le _) hB.le, hR1]

/-- **(2), `p > 1`.**  `V(t + s) ≤ (V(t)^{1−p} + (p − 1) φmin a s)^{−1/(p−1)}` when `V t > 0`. -/
theorem IsMetricSolution.supError_power_gt_one (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {p a : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ^ p ≤ G.A c) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hV : 0 < G.supError β t) :
    G.supError β (t + s)
      ≤ (G.supError β t ^ (1 - p) + (p - 1) * (φmin * a) * s) ^ (-1 / (p - 1)) := by
  have h := hβ.supError_power hφ hp.le ha hgrowth ht hs
  rwa [powerDecay_eq_rpow hp (mul_pos hφ.min_pos ha).le hV hs] at h

/-- **(2), the dissipation inequality.**  The upper right Dini derivative of `V` is at most
`−φmin a V^p`: for every `ε > 0` there is `s₀ > 0` with
`V(t + s) ≤ V(t) − s (φmin a V(t)^p − ε)` for `0 < s < s₀`. -/
theorem IsMetricSolution.supError_dini (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {p a : ℝ} (hp : 1 ≤ p)
    (ha : 0 < a) (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ^ p ≤ G.A c) {t : ℝ} (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ →
      G.supError β (t + s) ≤ G.supError β t - s * (φmin * a * G.supError β t ^ p - ε) := by
  have hma : 0 ≤ φmin * a := (mul_pos hφ.min_pos ha).le
  set V := G.supError β t with hVdef
  have hV0 : 0 ≤ V := hβ.supError_nonneg ht
  have hd := powerDecay_hasDerivAt (t := 0) hp hma hV0 le_rfl
  rw [powerDecay_zero] at hd
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).def hε
  obtain ⟨s₀, hs₀, hball⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  have hdist : dist s 0 < s₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hss
  have h1 := hball hdist
  simp only [zero_add, powerDecay_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs] at h1
  have h2 := (abs_le.mp h1).2
  have h3 := hβ.supError_power hφ hp ha hgrowth ht hs.le
  rw [← hVdef] at h3
  nlinarith

/-! ### (3) General dissipation -/

/-- The dissipation rate `Ψ(v) = inf {A(c)/w(c) : c ∈ [0,1), w(c) ≥ v}`. -/
noncomputable def dissipationRate (G : PricingGame) (v : ℝ) : ℝ :=
  sInf ((fun c ↦ G.A c / G.w c) '' {c | c ∈ Ico (0 : ℝ) 1 ∧ v ≤ G.w c})

theorem dissipationRate_le {v c : ℝ} (hv : 0 < v) (hc : c ∈ Ico (0 : ℝ) 1)
    (hvc : v ≤ G.w c) : G.dissipationRate v ≤ G.A c / G.w c := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, ⟨hc, hvc⟩, rfl⟩
  rintro _ ⟨c', ⟨hc', hvc'⟩, rfl⟩
  exact div_nonneg (G.hApos c' hc').le (hv.le.trans hvc')

/-- **`Ψ` is positive on `(0, R]`**: the types with `w ≥ v` form a compact subset of `[0,1)`,
on which `A/w` is continuous and positive. -/
theorem dissipationRate_pos {v : ℝ} (hv : 0 < v) (hvR : v ≤ G.R) :
    0 < G.dissipationRate v := by
  have hwc : ContinuousOn G.w (Icc 0 1) := continuousOn_const.sub G.hμc
  set S := Icc (0 : ℝ) 1 ∩ G.w ⁻¹' Ici v with hS
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hwc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  have hw1 : G.w 1 = 0 := by simp [PricingGame.w]
  have hSIco : ∀ c ∈ S, c ∈ Ico (0 : ℝ) 1 := by
    intro c hc
    refine ⟨hc.1.1, lt_of_le_of_ne hc.1.2 ?_⟩
    rintro rfl
    have : v ≤ G.w 1 := hc.2
    linarith
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [PricingGame.w, PricingGame.R]
    using hvR⟩
  have hfc : ContinuousOn (fun c ↦ G.A c / G.w c) S :=
    (G.hAc.mono inter_subset_left).div (hwc.mono inter_subset_left)
      (fun c hc ↦ (hv.trans_le hc.2).ne')
  obtain ⟨c₀, hc₀, hmin⟩ := hSc.exists_isMinOn ⟨0, h0S⟩ hfc
  have hm : 0 < G.A c₀ / G.w c₀ := div_pos (G.hApos c₀ (hSIco c₀ hc₀)) (hv.trans_le hc₀.2)
  refine hm.trans_le (le_csInf ⟨_, ⟨0, ⟨⟨le_rfl, zero_lt_one⟩, h0S.2⟩, rfl⟩⟩ ?_)
  rintro _ ⟨c, ⟨hc, hvc⟩, rfl⟩
  exact hmin ⟨Ico_subset_Icc_self hc, hvc⟩

/-- The envelope criterion from `−e' ≤ φmin Ψ(e) e`. -/
theorem envelope_criterion_of_dissipationRate (hφ : SeparableMetric G.μ φ φmin φmax L)
    {e ed : ℝ → ℝ} (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hode : ∀ t : ℝ, 0 ≤ t → -(ed t) ≤ φmin * G.dissipationRate (e t) * e t) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ φmin * G.A c * e t := by
  intro t ht c hc hle
  have he := hepos t ht
  have hw : 0 < G.w c := he.trans_le hle
  have hΨ := G.dissipationRate_le he hc hle
  have h1 := mul_le_mul_of_nonneg_right (hode t ht) hw.le
  have h2 : φmin * G.dissipationRate (e t) * e t * G.w c ≤ φmin * (G.A c / G.w c) * e t * G.w c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΨ hφ.min_pos.le) he.le) hw.le
  have h3 : φmin * (G.A c / G.w c) * e t * G.w c = φmin * G.A c * e t := by
    field_simp
  linarith

/-- **(3) General dissipation.**  Every differentiable positive `e` with `e 0 ≥ V(t₀)` and
`−e' ≤ φmin Ψ(e) e` bounds `V(t₀ + ·)`.  (The comparison ODE is `e' = −φmin Ψ(e) e`.) -/
theorem IsMetricSolution.supError_general (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {e ed : ℝ → ℝ}
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : G.supError β t₀ ≤ e 0)
    (hode : ∀ t : ℝ, 0 ≤ t → -(ed t) ≤ φmin * G.dissipationRate (e t) * e t)
    {s : ℝ} (hs : 0 ≤ s) : G.supError β (t₀ + s) ≤ e s :=
  hβ.supError_le_of_envelope hφ ht₀ hed hepos hinit
    (G.envelope_criterion_of_dissipationRate hφ hepos hode) hs

end PricingGame

namespace PricingGame

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-- **Positivity of the Lyapunov functional.**  Along a solution, `V(t) > 0` exactly when
`β(t,·)` differs from the rest point somewhere on `[0,1]`. -/
theorem IsMetricSolution.supError_pos_iff {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t) :
    0 < G.supError β t ↔ ∃ c ∈ Icc (0 : ℝ) 1, β t c ≠ G.rest c := by
  constructor
  · intro hpos
    by_contra h
    have h' : ∀ c ∈ Icc (0 : ℝ) 1, β t c = G.rest c := fun c hc ↦ by
      by_contra hne
      exact h ⟨c, hc, hne⟩
    have : G.supError β t ≤ 0 := supError_le fun c hc ↦ by rw [h' c hc, sub_self, abs_zero]
    linarith
  · rintro ⟨c, hc, hne⟩
    exact (abs_pos.2 (sub_ne_zero.2 hne)).trans_le (hβ.abs_sub_le_supError ht c hc)

/-- **`Ψ` is nondecreasing on `(0, R]`.** -/
theorem dissipationRate_mono {v v' : ℝ} (hv : 0 < v) (hvv : v ≤ v') (hv'R : v' ≤ G.R) :
    G.dissipationRate v ≤ G.dissipationRate v' := by
  have h0 : v' ≤ G.w 0 := by simpa [PricingGame.w, PricingGame.R] using hv'R
  refine le_csInf ⟨_, ⟨0, ⟨⟨le_rfl, zero_lt_one⟩, h0⟩, rfl⟩⟩ ?_
  rintro _ ⟨c, ⟨hc, hvc⟩, rfl⟩
  exact G.dissipationRate_le hv hc (hvv.trans hvc)

/-- Strict dissipation using an arbitrary fraction `θ` of the current error. -/
theorem IsMetricSolution.supError_dini_fraction (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < G.supError β t) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ →
      G.supError β (t + s) ≤ G.supError β t - s *
        (φmin * G.dissipationRate (θ * G.supError β t) * ((1 - θ) * G.supError β t) - ε) := by
  set V := G.supError β t with hVdef
  have hVR : V ≤ G.R := hβ.supError_le_R ht
  have hlow : 0 < θ * V := mul_pos hθ hpos
  have hhigh : 0 < (1 - θ) * V := mul_pos (sub_pos.mpr hθ') hpos
  have hΨpos : 0 < G.dissipationRate (θ * V) :=
    G.dissipationRate_pos hlow ((mul_le_of_le_one_left hpos.le hθ'.le).trans hVR)
  set r := φmin * G.dissipationRate (θ * V) with hr
  have hr0 : 0 < r := mul_pos hφ.min_pos hΨpos
  let e : ℝ → ℝ := fun s ↦ θ * V + (1 - θ) * V * Real.exp (-r * s)
  let ed : ℝ → ℝ := fun s ↦ (1 - θ) * V * (Real.exp (-r * s) * (-r))
  have hderiv (s : ℝ) : HasDerivAt e (ed s) s := by
    have h : HasDerivAt (fun x ↦ Real.exp (-r * x)) (Real.exp (-r * s) * (-r)) s := by
      simpa only [id, mul_one] using ((hasDerivAt_id s).const_mul (-r)).exp
    exact (h.const_mul ((1 - θ) * V)).const_add (θ * V)
  have hepos (s : ℝ) (_ : 0 ≤ s) : 0 < e s :=
    add_pos hlow (mul_pos hhigh (Real.exp_pos _))
  have he0 : e 0 = V := by simp [e]; ring
  have hode (s : ℝ) (hs : 0 ≤ s) : -(ed s) ≤ φmin * G.dissipationRate (e s) * e s := by
    have helo : θ * V ≤ e s := le_add_of_nonneg_right (mul_pos hhigh (Real.exp_pos _)).le
    have hehi : e s ≤ G.R := by
      have he1 := mul_le_of_le_one_right hhigh.le
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr0.le) hs))
      dsimp [e]
      linarith only [he1, hVR]
    have hmono := G.dissipationRate_mono hlow helo hehi
    have heq : -(ed s) = r * (e s - θ * V) := by simp only [ed, e]; ring
    rw [heq]
    calc r * (e s - θ * V) ≤ r * e s :=
          mul_le_mul_of_nonneg_left (sub_le_self _ hlow.le) hr0.le
      _ = φmin * G.dissipationRate (θ * V) * e s := rfl
      _ ≤ φmin * G.dissipationRate (e s) * e s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hφ.min_pos.le) (hepos s hs).le
  have hbound (s : ℝ) (hs : 0 ≤ s) : G.supError β (t + s) ≤ e s :=
    hβ.supError_general hφ ht (fun s _ ↦ hderiv s) hepos (by rw [he0]) hode hs
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hderiv 0)).def hε
  obtain ⟨s₀, hs₀, hball⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  have hdist : dist s 0 < s₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs]
  have h1 := hball hdist
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs, he0] at h1
  have hed0 : ed 0 = -(r * ((1 - θ) * V)) := by simp [ed]; ring
  rw [hed0] at h1
  have h2 := (abs_le.mp h1).2
  have h3 := hbound s hs.le
  linarith only [h2, h3]

end PricingGame

end OptimizationDynamics.Game.MobiusPricing
