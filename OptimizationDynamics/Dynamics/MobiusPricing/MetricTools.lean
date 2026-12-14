/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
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
import OptimizationDynamics.PDE.Viscosity.Comparison

/-!
# Classical tests, barriers and time shifts for the metric pricing equation

The one-sided contact calculus yields classical-to-viscosity implications
and permits time shifts and the monotonicity of the pricing profile.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open PDE.Viscosity TransportDamping

/-- Time horizon for the normalized type interval. -/
abbrev pricingStrip (T : ℝ) : Set (ℝ × ℝ) := strip T 0 1

/-! ### Elementary facts -/

/-- **The weighted Hamiltonian is antitone in the slope above the anchor**: for a weight `w ≥ 0`,
`B(c) ≥ 0`, `z ≥ μ(c)` and slopes `0 < u ≤ u'`, `w H(c, z, u') ≤ w H(c, z, u)`. -/
theorem mul_singularH_le_of_slope_le {A B μ : ℝ → ℝ} {w c z u u' : ℝ} (hw : 0 ≤ w)
    (hB : 0 ≤ B c) (hz : μ c ≤ z) (hu : 0 < u) (huu : u ≤ u') :
    w * singularH A B μ c z u' ≤ w * singularH A B μ c z u := by
  have hnum : 0 ≤ B c * (z - μ c) := mul_nonneg hB (by linarith)
  have h := div_le_div_of_nonneg_left hnum hu huu
  refine mul_le_mul_of_nonneg_left ?_ hw
  unfold singularH
  linarith

/-- The quartic `(σ − a)⁴` and its derivative. -/
private theorem hasDerivAt_quartic_sub (a s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (σ - a) ^ 4) (4 * (s - a) ^ 3) s := by
  have h := ((hasDerivAt_id s).sub_const a).fun_pow 4
  simpa using h

/-- The one-sided quadratic `(y − b)₊² = (max (y − b) 0)²` is differentiable, with derivative
`2 (y − b)₊`. -/
theorem hasDerivAt_max_sub_zero_sq (b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max (y - b) 0) ^ 2) (2 * max (x - b) 0) x := by
  rcases lt_trichotomy x b with hx | hx | hx
  · -- left of `b` the function vanishes near `x`
    have hev : (fun y : ℝ ↦ (max (y - b) 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [max_eq_right (by linarith [mem_Iio.mp hy] : y - b ≤ 0)]
      ring
    rw [max_eq_right (by linarith : x - b ≤ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · -- at `b` both one-sided derivatives vanish
    subst hx
    rw [sub_self, max_self, mul_zero]
    have hl : HasDerivWithinAt (fun y : ℝ ↦ (max (y - x) 0) ^ 2) 0 (Iic x) x := by
      refine (hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr (fun y hy ↦ ?_) ?_
      · rw [max_eq_right (by linarith [mem_Iic.mp hy] : y - x ≤ 0)]
        ring
      · simp
    have hr : HasDerivWithinAt (fun y : ℝ ↦ (max (y - x) 0) ^ 2) 0 (Ici x) x := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (y - x) ^ 2) 0 x := by
        simpa using hasDerivAt_sq_sub x x
      refine h0.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · rw [max_eq_left (by linarith [mem_Ici.mp hy] : 0 ≤ y - x)]
      · simp
    have h := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · -- right of `b` the function is `(y − b)²` near `x`
    have hev : (fun y : ℝ ↦ (max (y - b) 0) ^ 2) =ᶠ[𝓝 x] fun y ↦ (y - b) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_left (by linarith [mem_Ioi.mp hy] : 0 ≤ y - b)]
    rw [max_eq_left (by linarith : 0 ≤ x - b)]
    exact (hasDerivAt_sq_sub b x).congr_of_eventuallyEq hev

/-! ### Classical sub- and supersolutions -/

section Classical

variable {φ : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ} {T : ℝ} {U Ut Uc : ℝ → ℝ → ℝ}

/-- **A classical subsolution with positive slope is a metric subsolution.**  At a contact from
above, `ψ_t ≤ U_t` (from the past) and `ψ_c ≥ U_c > 0` (from the right); above the anchor the
weighted Hamiltonian is antitone in the slope, and on the anchor the equation reads
`U_t ≤ φ(c, μ(c)) A(c)`. -/
theorem isMetricSub_of_classical (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c ≤ U t c)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ φ c (U t c))
    (hUc_pos : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, 0 < Uc t c)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1,
      Ut t c + φ c (U t c) * singularH A B μ c (U t c) (Uc t c) ≤ 0) :
    IsMetricSub φ A B μ T U := by
  intro ψ ψt ψc t c ht hc hψt hψc _ _ hmax
  have htime : ψt t c ≤ Ut t c :=
    time_le_of_isMaxOn_strip (u := U) (φ := ψ) ht ⟨hc.1, hc.2.le⟩ (hUt t ht c hc) (hψt t c) hmax
  have hcost : Uc t c ≤ ψc t c :=
    space_le_of_isMaxOn_strip (u := U) (φ := ψ) ⟨ht.1.le, ht.2⟩ hc (hUc t ht c hc) (hψc t c) hmax
  have hpos := hUc_pos t ht c hc
  have hpde' := hpde t ht c hc
  refine ⟨fun _ ↦ ⟨hpos.trans_le hcost, ?_⟩, fun hle ↦ ?_⟩
  · have h := mul_singularH_le_of_slope_le (A := A) (hφ t ht c hc) (hB c hc) (hμU t ht c hc)
      hpos hcost
    linarith
  · have hUμ : U t c = μ c := le_antisymm hle (hμU t ht c hc)
    unfold singularH at hpde'
    rw [hUμ, sub_self, mul_zero, zero_div, add_zero] at hpde'
    linarith

/-- **A classical supersolution is a metric supersolution.**  At a contact from below with
positive test slope, `ψ_t ≥ U_t` and `0 < ψ_c ≤ U_c`, so the equation is only needed where the
slope of `U` is positive; above the anchor the weighted Hamiltonian is antitone in the slope. -/
theorem isMetricSuper_of_classical (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c ≤ U t c)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ φ c (U t c))
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, 0 < Uc t c →
      0 ≤ Ut t c + φ c (U t c) * singularH A B μ c (U t c) (Uc t c)) :
    IsMetricSuper φ A B μ T U := by
  intro ψ ψt ψc t c ht hc hψt hψc _ _ hmin hψpos
  have htime : Ut t c ≤ ψt t c :=
    le_time_of_isMinOn_strip (u := U) (φ := ψ) ht ⟨hc.1, hc.2.le⟩ (hUt t ht c hc) (hψt t c) hmin
  have hcost : ψc t c ≤ Uc t c :=
    le_space_of_isMinOn_strip (u := U) (φ := ψ) ⟨ht.1.le, ht.2⟩ hc (hUc t ht c hc) (hψc t c) hmin
  have h := mul_singularH_le_of_slope_le (A := A) (hφ t ht c hc) (hB c hc) (hμU t ht c hc)
    hψpos hcost
  have hpde' := hpde t ht c hc (hψpos.trans_le hcost)
  linarith

/-- **A classical solution with positive slope is a metric solution.** -/
theorem isMetricSolution_of_classical (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c ≤ U t c)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ φ c (U t c))
    (hUc_pos : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, 0 < Uc t c)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1,
      Ut t c + φ c (U t c) * singularH A B μ c (U t c) (Uc t c) = 0) :
    IsMetricSolution φ A B μ T U :=
  ⟨isMetricSub_of_classical hB hUt hUc hμU hφ hUc_pos fun t ht c hc ↦ (hpde t ht c hc).le,
    isMetricSuper_of_classical hB hUt hUc hμU hφ fun t ht c hc _ ↦ (hpde t ht c hc).ge⟩

end Classical

/-! ### Barriers capped at the top price and floored at the anchor -/

section Barriers

variable {φ : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ} {T : ℝ} {U Ut Uc : ℝ → ℝ → ℝ}

/-- **A classical supersolution capped at the top price is a metric supersolution.**  The
hypotheses are only asked where `U` lies below the cap `μ(1)`; at the cap a positive test slope
cannot touch `min (μ 1) U` from below. -/
theorem isMetricSuper_min_cap (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, U t c < μ 1 →
      HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, U t c < μ 1 →
      HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, U t c < μ 1 → μ c ≤ U t c)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, U t c < μ 1 → 0 ≤ φ c (U t c))
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, U t c < μ 1 → 0 < Uc t c →
      0 ≤ Ut t c + φ c (U t c) * singularH A B μ c (U t c) (Uc t c)) :
    IsMetricSuper φ A B μ T (fun t c ↦ min (μ 1) (U t c)) := by
  intro ψ ψt ψc t c ht hc hψt hψc _ _ hmin hψpos
  rcases lt_or_ge (U t c) (μ 1) with hlt | hge
  · -- below the cap: a contact from below of `min (μ 1) U` is one of `U`
    have hw : min (μ 1) (U t c) = U t c := min_eq_right hlt.le
    have hminU : IsMinOn (fun q : ℝ × ℝ ↦ U q.1 q.2 - ψ q.1 q.2) (pricingStrip T) (t, c) := by
      intro q hq
      have h1 : min (μ 1) (U t c) - ψ t c ≤ min (μ 1) (U q.1 q.2) - ψ q.1 q.2 := hmin hq
      have h2 : min (μ 1) (U q.1 q.2) ≤ U q.1 q.2 := min_le_right _ _
      change U t c - ψ t c ≤ U q.1 q.2 - ψ q.1 q.2
      linarith
    have htime : Ut t c ≤ ψt t c :=
      le_time_of_isMinOn_strip (u := U) (φ := ψ) ht ⟨hc.1, hc.2.le⟩ (hUt t ht c hc hlt)
        (hψt t c) hminU
    have hcost : ψc t c ≤ Uc t c :=
      le_space_of_isMinOn_strip (u := U) (φ := ψ) ⟨ht.1.le, ht.2⟩ hc (hUc t ht c hc hlt)
        (hψc t c) hminU
    have h := mul_singularH_le_of_slope_le (A := A) (hφ t ht c hc hlt) (hB c hc)
      (hμU t ht c hc hlt) hψpos hcost
    have hpde' := hpde t ht c hc hlt (hψpos.trans_le hcost)
    change 0 ≤ ψt t c + φ c (min (μ 1) (U t c)) * singularH A B μ c (min (μ 1) (U t c)) (ψc t c)
    rw [hw]
    linarith
  · -- at the cap: the test function is maximal along the right costs, so `ψ_c ≤ 0`
    exfalso
    have hw : min (μ 1) (U t c) = μ 1 := min_eq_left hge
    have hminc : IsMinOn (fun q : ℝ × ℝ ↦ (fun _ _ ↦ μ 1 : ℝ → ℝ → ℝ) q.1 q.2 - ψ q.1 q.2)
        (pricingStrip T) (t, c) := by
      intro q hq
      have h1 : min (μ 1) (U t c) - ψ t c ≤ min (μ 1) (U q.1 q.2) - ψ q.1 q.2 := hmin hq
      have h2 : min (μ 1) (U q.1 q.2) ≤ μ 1 := min_le_left _ _
      change μ 1 - ψ t c ≤ μ 1 - ψ q.1 q.2
      rw [hw] at h1
      linarith
    have h := le_space_of_isMinOn_strip (u := fun _ _ ↦ μ 1) (φ := ψ) ⟨ht.1.le, ht.2⟩ hc
      (hasDerivAt_const c (μ 1)) (hψc t c) hminc
    linarith

/-- **A classical subsolution floored at the anchor is a metric subsolution.**  The hypotheses
are only asked where `U` lies strictly above the anchor; on the anchor `max μ U` is minimal along
the past times, so `ψ_t ≤ 0 ≤ φ(c, μ(c)) A(c)`. -/
theorem isMetricSub_max_anchor (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hA : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ A c) (hφμ : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ φ c (μ c))
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c < U t c →
      HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c < U t c →
      HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hφ : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c < U t c → 0 ≤ φ c (U t c))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c < U t c → 0 < Uc t c)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1, μ c < U t c →
      Ut t c + φ c (U t c) * singularH A B μ c (U t c) (Uc t c) ≤ 0) :
    IsMetricSub φ A B μ T (fun t c ↦ max (μ c) (U t c)) := by
  intro ψ ψt ψc t c ht hc hψt hψc _ _ hmax
  rcases lt_or_ge (μ c) (U t c) with hlt | hge
  · -- above the anchor: a contact from above of `max μ U` is one of `U`
    have hw : max (μ c) (U t c) = U t c := max_eq_right hlt.le
    have hmaxU : IsMaxOn (fun q : ℝ × ℝ ↦ U q.1 q.2 - ψ q.1 q.2) (pricingStrip T) (t, c) := by
      intro q hq
      have h1 : max (μ q.2) (U q.1 q.2) - ψ q.1 q.2 ≤ max (μ c) (U t c) - ψ t c := hmax hq
      have h2 : U q.1 q.2 ≤ max (μ q.2) (U q.1 q.2) := le_max_right _ _
      change U q.1 q.2 - ψ q.1 q.2 ≤ U t c - ψ t c
      rw [hw] at h1
      linarith
    have htime : ψt t c ≤ Ut t c :=
      time_le_of_isMaxOn_strip (u := U) (φ := ψ) ht ⟨hc.1, hc.2.le⟩ (hUt t ht c hc hlt)
        (hψt t c) hmaxU
    have hcost : Uc t c ≤ ψc t c :=
      space_le_of_isMaxOn_strip (u := U) (φ := ψ) ⟨ht.1.le, ht.2⟩ hc (hUc t ht c hc hlt)
        (hψc t c) hmaxU
    have hp := hpos t ht c hc hlt
    have h := mul_singularH_le_of_slope_le (A := A) (hφ t ht c hc hlt) (hB c hc) hlt.le hp hcost
    have hpde' := hpde t ht c hc hlt
    refine ⟨fun _ ↦ ⟨hp.trans_le hcost, ?_⟩, fun hle ↦ ?_⟩
    · change ψt t c + φ c (max (μ c) (U t c)) * singularH A B μ c (max (μ c) (U t c)) (ψc t c) ≤ 0
      rw [hw]
      linarith
    · exfalso
      have h' : max (μ c) (U t c) ≤ μ c := hle
      rw [hw] at h'
      linarith
  · -- on the anchor: the test function is minimal along the past times, so `ψ_t ≤ 0`
    have hw : max (μ c) (U t c) = μ c := max_eq_left hge
    refine ⟨fun hlt ↦ ?_, fun _ ↦ ?_⟩
    · exfalso
      have h' : μ c < max (μ c) (U t c) := hlt
      rw [hw] at h'
      exact lt_irrefl _ h'
    · have hmaxμ : IsMaxOn (fun q : ℝ × ℝ ↦ (fun _ y ↦ μ y : ℝ → ℝ → ℝ) q.1 q.2 - ψ q.1 q.2)
          (pricingStrip T) (t, c) := by
        intro q hq
        have h1 : max (μ q.2) (U q.1 q.2) - ψ q.1 q.2 ≤ max (μ c) (U t c) - ψ t c := hmax hq
        have h2 : μ q.2 ≤ max (μ q.2) (U q.1 q.2) := le_max_left _ _
        change μ q.2 - ψ q.1 q.2 ≤ μ c - ψ t c
        rw [hw] at h1
        linarith
      have htime := time_le_of_isMaxOn_strip (u := fun _ y ↦ μ y) (φ := ψ) ht ⟨hc.1, hc.2.le⟩
        (hasDerivAt_const t (μ c)) (hψt t c) hmaxμ
      have h := mul_nonneg (hφμ c hc) (hA c hc)
      linarith

end Barriers

/-! ### Congruence -/

/-! ### Restart -/

section Shift

variable {φ : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}

/-- **Restart of subsolutions.**  A bounded metric subsolution on `[0,T]`, restarted at a time
`S ≥ 0`, is a metric subsolution on `[0, T − S]`.  The quartic `λ (σ − S − t)⁴` added to the
translated test function removes the times before `S` without changing the derivatives at the
contact point.  (The bound `S ≤ T` is not used: for `S > T` the statement is vacuous.) -/
theorem IsMetricSub.shift (h : IsMetricSub φ A B μ T v) {S : ℝ} (hS : 0 ≤ S) (_hST : S ≤ T)
    (hv : ∃ K, ∀ q ∈ pricingStrip T, |v q.1 q.2| ≤ K) :
    IsMetricSub φ A B μ (T - S) (fun t c ↦ v (S + t) c) := by
  obtain ⟨K, hK⟩ := hv
  intro ψ ψt ψc t c ht hc hψt hψc hψtc hψcc hmax
  have ht₁ : S + t ∈ Ioc (0 : ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp₁ : ((S + t, c) : ℝ × ℝ) ∈ pricingStrip T := ⟨⟨ht₁.1.le, ht₁.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hsh : Continuous (fun q : ℝ × ℝ ↦ ((q.1 - S, q.2) : ℝ × ℝ)) := by fun_prop
  have hψS : Continuous (fun q : ℝ × ℝ ↦ ψ (q.1 - S) q.2) :=
    (testFun_continuous hψt hψc hψtc hψcc).comp hsh
  obtain ⟨C, hC⟩ := (isCompact_strip T 0 1).exists_bound_of_continuousOn hψS.continuousOn
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK _ hp₁)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ hp₁)
  have ht4 : (0 : ℝ) < t ^ 4 := by have := ht.1; positivity
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = (2 * K + 2 * C + 1) / t ^ 4 := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlamt : lam * t ^ 4 = 2 * K + 2 * C + 1 := by
    rw [hlamdef, div_mul_cancel₀ _ ht4.ne']
  -- the localised test function has a maximum over the original box at `(S + t, c)`
  have hmax' : IsMaxOn (fun q : ℝ × ℝ ↦
      v q.1 q.2 - (ψ (q.1 - S) q.2 + lam * (q.1 - (S + t)) ^ 4)) (pricingStrip T) (S + t, c) := by
    intro q hq
    change v q.1 q.2 - (ψ (q.1 - S) q.2 + lam * (q.1 - (S + t)) ^ 4)
      ≤ v (S + t) c - (ψ (S + t - S) c + lam * (S + t - (S + t)) ^ 4)
    rw [add_sub_cancel_left, sub_self]
    have hz : lam * (0 : ℝ) ^ 4 = 0 := by ring
    rw [hz]
    rcases le_or_gt S q.1 with hSq | hqS
    · -- after the restart time: the shifted maximum
      have hq' : ((q.1 - S, q.2) : ℝ × ℝ) ∈ pricingStrip (T - S) :=
        ⟨⟨by linarith, by linarith [hq.1.2]⟩, hq.2⟩
      have h1 : v (S + (q.1 - S)) q.2 - ψ (q.1 - S) q.2 ≤ v (S + t) c - ψ t c := hmax hq'
      rw [add_sub_cancel] at h1
      have h2 : 0 ≤ lam * (q.1 - (S + t)) ^ 4 := by positivity
      linarith
    · -- before the restart time: the quartic dominates
      have hd : t ≤ S + t - q.1 := by linarith
      have hq4 : t ^ 4 ≤ (q.1 - (S + t)) ^ 4 := by
        calc t ^ 4 ≤ (S + t - q.1) ^ 4 := pow_le_pow_left₀ ht.1.le hd 4
          _ = (q.1 - (S + t)) ^ 4 := by ring
      have hbig : 2 * K + 2 * C + 1 ≤ lam * (q.1 - (S + t)) ^ 4 := by
        rw [← hlamt]
        exact mul_le_mul_of_nonneg_left hq4 hlam.le
      have hv1 := abs_le.mp (hK q hq)
      have hv2 := abs_le.mp (hK _ hp₁)
      have hψ1 := hC q hq
      have hψ2 := hC _ hp₁
      rw [Real.norm_eq_abs] at hψ1 hψ2
      have hψ1' := abs_le.mp hψ1
      have hψ2' := abs_le.mp hψ2
      simp only [add_sub_cancel_left] at hψ2'
      linarith
  have h' := h (fun σ x ↦ ψ (σ - S) x + lam * (σ - (S + t)) ^ 4)
    (fun σ x ↦ ψt (σ - S) x + lam * (4 * (σ - (S + t)) ^ 3)) (fun σ x ↦ ψc (σ - S) x)
    (S + t) c ht₁ hc
    (fun s x ↦ ((hψt (s - S) x).comp_sub_const s S).add
      ((hasDerivAt_quartic_sub (S + t) s).const_mul lam))
    (fun s x ↦ (hψc (s - S) x).add_const _)
    ((hψtc.comp hsh).add (by fun_prop)) (hψcc.comp hsh) hmax'
  simp only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at h'
  exact h'

/-- **Restart of supersolutions**, the mirror of `IsMetricSub.shift`. -/
theorem IsMetricSuper.shift (h : IsMetricSuper φ A B μ T v) {S : ℝ} (hS : 0 ≤ S) (_hST : S ≤ T)
    (hv : ∃ K, ∀ q ∈ pricingStrip T, |v q.1 q.2| ≤ K) :
    IsMetricSuper φ A B μ (T - S) (fun t c ↦ v (S + t) c) := by
  obtain ⟨K, hK⟩ := hv
  intro ψ ψt ψc t c ht hc hψt hψc hψtc hψcc hmin hψpos
  have ht₁ : S + t ∈ Ioc (0 : ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp₁ : ((S + t, c) : ℝ × ℝ) ∈ pricingStrip T := ⟨⟨ht₁.1.le, ht₁.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hsh : Continuous (fun q : ℝ × ℝ ↦ ((q.1 - S, q.2) : ℝ × ℝ)) := by fun_prop
  have hψS : Continuous (fun q : ℝ × ℝ ↦ ψ (q.1 - S) q.2) :=
    (testFun_continuous hψt hψc hψtc hψcc).comp hsh
  obtain ⟨C, hC⟩ := (isCompact_strip T 0 1).exists_bound_of_continuousOn hψS.continuousOn
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK _ hp₁)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ hp₁)
  have ht4 : (0 : ℝ) < t ^ 4 := by have := ht.1; positivity
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = (2 * K + 2 * C + 1) / t ^ 4 := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlamt : lam * t ^ 4 = 2 * K + 2 * C + 1 := by
    rw [hlamdef, div_mul_cancel₀ _ ht4.ne']
  have hmin' : IsMinOn (fun q : ℝ × ℝ ↦
      v q.1 q.2 - (ψ (q.1 - S) q.2 - lam * (q.1 - (S + t)) ^ 4)) (pricingStrip T) (S + t, c) := by
    intro q hq
    change v (S + t) c - (ψ (S + t - S) c - lam * (S + t - (S + t)) ^ 4)
      ≤ v q.1 q.2 - (ψ (q.1 - S) q.2 - lam * (q.1 - (S + t)) ^ 4)
    rw [add_sub_cancel_left, sub_self]
    have hz : lam * (0 : ℝ) ^ 4 = 0 := by ring
    rw [hz]
    rcases le_or_gt S q.1 with hSq | hqS
    · have hq' : ((q.1 - S, q.2) : ℝ × ℝ) ∈ pricingStrip (T - S) :=
        ⟨⟨by linarith, by linarith [hq.1.2]⟩, hq.2⟩
      have h1 : v (S + t) c - ψ t c ≤ v (S + (q.1 - S)) q.2 - ψ (q.1 - S) q.2 := hmin hq'
      rw [add_sub_cancel] at h1
      have h2 : 0 ≤ lam * (q.1 - (S + t)) ^ 4 := by positivity
      linarith
    · have hd : t ≤ S + t - q.1 := by linarith
      have hq4 : t ^ 4 ≤ (q.1 - (S + t)) ^ 4 := by
        calc t ^ 4 ≤ (S + t - q.1) ^ 4 := pow_le_pow_left₀ ht.1.le hd 4
          _ = (q.1 - (S + t)) ^ 4 := by ring
      have hbig : 2 * K + 2 * C + 1 ≤ lam * (q.1 - (S + t)) ^ 4 := by
        rw [← hlamt]
        exact mul_le_mul_of_nonneg_left hq4 hlam.le
      have hv1 := abs_le.mp (hK q hq)
      have hv2 := abs_le.mp (hK _ hp₁)
      have hψ1 := hC q hq
      have hψ2 := hC _ hp₁
      rw [Real.norm_eq_abs] at hψ1 hψ2
      have hψ1' := abs_le.mp hψ1
      have hψ2' := abs_le.mp hψ2
      simp only [add_sub_cancel_left] at hψ2'
      linarith
  have h' := h (fun σ x ↦ ψ (σ - S) x - lam * (σ - (S + t)) ^ 4)
    (fun σ x ↦ ψt (σ - S) x - lam * (4 * (σ - (S + t)) ^ 3)) (fun σ x ↦ ψc (σ - S) x)
    (S + t) c ht₁ hc
    (fun s x ↦ ((hψt (s - S) x).comp_sub_const s S).sub
      ((hasDerivAt_quartic_sub (S + t) s).const_mul lam))
    (fun s x ↦ (hψc (s - S) x).sub_const _)
    ((hψtc.comp hsh).sub (by fun_prop)) (hψcc.comp hsh) hmin'
    (by simpa only [add_sub_cancel_left] using hψpos)
  simp only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero] at h'
  exact h'

/-- **Restart of solutions.** -/
theorem IsMetricSolution.shift (h : IsMetricSolution φ A B μ T v) {S : ℝ} (hS : 0 ≤ S)
    (hST : S ≤ T) (hv : ∃ K, ∀ q ∈ pricingStrip T, |v q.1 q.2| ≤ K) :
    IsMetricSolution φ A B μ (T - S) (fun t c ↦ v (S + t) c) :=
  ⟨h.1.shift hS hST hv, h.2.shift hS hST hv⟩

end Shift

/-! ### Monotonicity in the type -/

/-- **Subsolutions are nondecreasing in the type.**  The time slices of a continuous metric
subsolution above a nondecreasing anchor are nondecreasing: at a decrease, a test function of
negative slope touches from above, above the anchor. -/
theorem IsMetricSub.monotoneOn {φ : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (h : IsMetricSub φ A B μ T v)
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (pricingStrip T))
    (hμ : MonotoneOn μ (Icc 0 1))
    (hvμ : ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, μ c ≤ v t c)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) : MonotoneOn (v t) (Icc 0 1) := by
  intro c₁ hc₁ c₂ hc₂ h12
  by_contra hlt
  rw [not_le] at hlt
  have h12' : c₁ < c₂ := lt_of_le_of_ne h12 (fun he ↦ by rw [he] at hlt; exact lt_irrefl _ hlt)
  have hne : c₂ - c₁ ≠ 0 := (sub_pos.mpr h12').ne'
  have htQ : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hp₁ : ((t, c₁) : ℝ × ℝ) ∈ pricingStrip T := ⟨htQ, hc₁⟩
  have hp₂ : ((t, c₂) : ℝ × ℝ) ∈ pricingStrip T := ⟨htQ, hc₂⟩
  -- the constants: the drop `γ`, the slope `a`, the radius `ρ` and the penalty `K`
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = v t c₁ - v t c₂ := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = γ / (2 * (c₂ - c₁)) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; exact div_pos hγ (by linarith)
  have ha12 : a * (c₂ - c₁) = γ / 2 := by
    rw [hadef, div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
  obtain ⟨M, hM⟩ := (isCompact_strip T 0 1).exists_bound_of_continuousOn hv
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ hp₁)
  obtain ⟨ρ₀, hρ₀, hcont⟩ :=
    Metric.continuousWithinAt_iff.mp (hv _ hp₂) (γ / 8) (by positivity)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (ρ₀ / 2) (min (t / 2) (γ / (8 * a))) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by positivity) (lt_min (by linarith [ht.1]) (by positivity))
  have hρ₁ : ρ < ρ₀ := by
    rw [hρdef]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hρ₂ : ρ ≤ t / 2 := by
    rw [hρdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ₃ : a * ρ ≤ γ / 8 := by
    have h1 : ρ ≤ γ / (8 * a) := by
      rw [hρdef]
      exact (min_le_right _ _).trans (min_le_right _ _)
    calc a * ρ ≤ a * (γ / (8 * a)) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = γ / 8 := by rw [← mul_div_assoc, mul_comm 8 a, mul_div_mul_left _ _ ha.ne']
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 * M + a + 1) / ρ ^ 2 := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  have hKρ : K * ρ ^ 2 = 2 * M + a + 1 := by
    rw [hKdef, div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
  -- the test function `−a (x − c₁) + K ((s − t)² + (x − c₂)₊²)`
  set ψ : ℝ → ℝ → ℝ := fun s x ↦ -(a * (x - c₁)) + K * ((s - t) ^ 2 + (max (x - c₂) 0) ^ 2)
    with hψdef
  set ψt : ℝ → ℝ → ℝ := fun s _ ↦ K * (2 * (s - t)) with hψtdef
  set ψc : ℝ → ℝ → ℝ := fun _ x ↦ -a + K * (2 * max (x - c₂) 0) with hψcdef
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s := fun s x ↦
    (((hasDerivAt_sq_sub t s).add_const ((max (x - c₂) 0) ^ 2)).const_mul K).const_add _
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x := by
    intro s x
    have h1 : HasDerivAt (fun y : ℝ ↦ -(a * (y - c₁))) (-(a * 1)) x :=
      (((hasDerivAt_id x).sub_const c₁).const_mul a).neg
    have h2 := ((hasDerivAt_max_sub_zero_sq c₂ x).const_add ((s - t) ^ 2)).const_mul K
    have h3 := h1.add h2
    rw [mul_one] at h3
    exact h3
  have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := by
    simp only [hψtdef]; fun_prop
  have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := by
    simp only [hψcdef]; fun_prop
  have hψcont : Continuous (fun q : ℝ × ℝ ↦ ψ q.1 q.2) :=
    testFun_continuous hψt hψc hψtc hψcc
  -- the maximum of `v − ψ` over the box, at least `v(t, c₁)`
  obtain ⟨⟨s, x⟩, hqQ, hqmax⟩ := (isCompact_strip T 0 1).exists_isMaxOn ⟨_, hp₁⟩
    (hv.sub hψcont.continuousOn)
  have hψ₁ : ψ t c₁ = 0 := by
    simp only [hψdef, sub_self, max_eq_right (by linarith : c₁ - c₂ ≤ 0)]
    ring
  have hD : v t c₁ ≤ v s x + a * (x - c₁) - K * (s - t) ^ 2 - K * (max (x - c₂) 0) ^ 2 := by
    have h1 : v t c₁ - ψ t c₁ ≤ v s x - ψ s x := hqmax hp₁
    have e : ψ s x = -(a * (x - c₁)) + K * ((s - t) ^ 2 + (max (x - c₂) 0) ^ 2) := rfl
    rw [hψ₁, sub_zero, e] at h1
    linarith
  have hvq : |v s x| ≤ M := by
    have h1 := hM _ hqQ
    rwa [Real.norm_eq_abs] at h1
  have hv₁ : |v t c₁| ≤ M := by
    have h1 := hM _ hp₁
    rwa [Real.norm_eq_abs] at h1
  have hvq' := abs_le.mp hvq
  have hv₁' := abs_le.mp hv₁
  have hax : a * (x - c₁) ≤ a := by
    have h1 : x - c₁ ≤ 1 := by linarith [hqQ.2.2, hc₁.1]
    calc a * (x - c₁) ≤ a * 1 := mul_le_mul_of_nonneg_left h1 ha.le
      _ = a := mul_one a
  have hKm : 0 ≤ K * (max (x - c₂) 0) ^ 2 := by positivity
  have hKs : 0 ≤ K * (s - t) ^ 2 := by positivity
  -- the maximum point is close to `t` in time
  have hst : |s - t| < ρ := by
    by_contra hfar
    rw [not_lt] at hfar
    have hsq : ρ ^ 2 ≤ (s - t) ^ 2 := by
      calc ρ ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ hρ.le hfar 2
        _ = (s - t) ^ 2 := sq_abs _
    have hbig : K * ρ ^ 2 ≤ K * (s - t) ^ 2 := mul_le_mul_of_nonneg_left hsq hK
    linarith [hvq'.2, hv₁'.1]
  -- and lies to the left of `c₂`
  have hxc₂ : x < c₂ := by
    by_contra hright
    rw [not_lt] at hright
    rcases le_or_gt (c₂ + ρ) x with hfar | hnear
    · -- far to the right: the penalty dominates
      have hm : max (x - c₂) 0 = x - c₂ := max_eq_left (by linarith)
      have hsq : ρ ^ 2 ≤ (max (x - c₂) 0) ^ 2 := by
        rw [hm]
        exact pow_le_pow_left₀ hρ.le (by linarith) 2
      have hbig : K * ρ ^ 2 ≤ K * (max (x - c₂) 0) ^ 2 := mul_le_mul_of_nonneg_left hsq hK
      linarith [hvq'.2, hv₁'.1]
    · -- near `(t, c₂)`: continuity
      have hdist : dist ((s, x) : ℝ × ℝ) (t, c₂) < ρ₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt (hst.trans hρ₁) ?_
        rw [abs_lt]
        constructor <;> linarith
      have hvc : |v s x - v t c₂| < γ / 8 := by
        have h1 := hcont hqQ hdist
        rwa [Real.dist_eq] at h1
      have hvc' := abs_lt.mp hvc
      have hax' : a * (x - c₁) ≤ γ / 2 + γ / 8 := by
        have e : a * (x - c₁) = a * (c₂ - c₁) + a * (x - c₂) := by ring
        have h2 : a * (x - c₂) ≤ a * ρ := mul_le_mul_of_nonneg_left (by linarith) ha.le
        linarith
      linarith [hvc'.2]
  -- the maximum point is a tested point
  have hs₀ : 0 < s := by
    have h1 := (abs_lt.mp hst).1
    linarith [ht.1]
  have hx₁ : x < 1 := hxc₂.trans_le hc₂.2
  have hxI : x ∈ Icc (0 : ℝ) 1 := hqQ.2
  -- above the anchor
  have hanchor : μ x < v s x := by
    rcases le_or_gt c₁ x with hx | hx
    · have h1 : a * (x - c₁) ≤ a * (c₂ - c₁) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      have h2 : μ x ≤ μ c₂ := hμ hxI hc₂ hxc₂.le
      have h3 := hvμ t htQ c₂ hc₂
      linarith
    · have h1 : 0 < a * (c₁ - x) := mul_pos ha (by linarith)
      have h2 : μ x ≤ μ c₁ := hμ hxI hc₁ hx.le
      have h3 := hvμ t htQ c₁ hc₁
      have e : a * (x - c₁) = -(a * (c₁ - x)) := by ring
      linarith
  -- the subsolution test demands a positive slope, but `ψ_c = −a` there
  have hsub := ((h ψ ψt ψc s x ⟨hs₀, hqQ.1.2⟩ ⟨hqQ.2.1, hx₁⟩ hψt hψc hψtc hψcc hqmax).1
    hanchor).1
  have hψcx : ψc s x = -a := by
    simp only [hψcdef, max_eq_right (by linarith : x - c₂ ≤ 0)]
    ring
  rw [hψcx] at hsub
  linarith

/-- **Solutions are nondecreasing in the type.** -/
theorem IsMetricSolution.monotoneOn {φ : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ} {T : ℝ}
    {v : ℝ → ℝ → ℝ} (h : IsMetricSolution φ A B μ T v)
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (pricingStrip T))
    (hμ : MonotoneOn μ (Icc 0 1))
    (hvμ : ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, μ c ≤ v t c)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) : MonotoneOn (v t) (Icc 0 1) :=
  h.1.monotoneOn hv hμ hvμ ht

end OptimizationDynamics.Game.MobiusPricing
