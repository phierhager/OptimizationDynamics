/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import OptimizationDynamics.Meta.Provenance

/-!
# Allocation games and their stationary equilibrium

The payment term separates as a markup times an allocation probability.
The antitone allocation curve gives an explicit weighted-tail average for
the stationary strategy and a global deviation bound.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### The payoff and membership (i) -/

/-- The interim payoff of an allocation game: margin `κ (z − m c)` times the allocation
`Q(x(z))` at the implied type of the price. -/
noncomputable def allocationPayoff (κ : ℝ) (m Q : ℝ → ℝ) (c : ℝ) (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  κ * (z - m c) * Q (impliedType β z)

/-- **(i) Allocation games are Möbius pricing games** with coefficients `(κ Q, κ q, m)`; only
`Q' = −q` on `(0,1)` is used. -/
theorem allocationPayoff_isMobius {κ : ℝ} {m Q q : ℝ → ℝ}
    (hQ : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (-q c) c) :
    IsMobiusPricingGame (allocationPayoff κ m Q) (fun c ↦ κ * Q c) (fun c ↦ κ * q c) m := by
  intro c hc β hβm hβc u hu hβd
  have hx := impliedType_hasDerivAt hβm hβc hc hu.ne' hβd
  have hxc := impliedType_apply hβm (Ioo_subset_Icc_self hc)
  have hQ' : HasDerivAt Q (-q c) (impliedType β (β c)) := by
    rw [hxc]
    exact hQ c hc
  have h := (((hasDerivAt_id' (β c)).sub_const (m c)).const_mul κ).fun_mul (hQ'.comp (β c) hx)
  have hd : κ * 1 * (Q ∘ impliedType β) (β c) + κ * (β c - m c) * (-q c * u⁻¹) =
      κ * Q c - κ * q c * (β c - m c) / u := by
    simp only [Function.comp_apply, hxc]
    field_simp
    ring
  rw [hd] at h
  exact h

/-! ### The hypotheses and the rest point (ii) -/

/-- The hypotheses of Theorem 2(b) on the allocation `Q`, its rate `q = −Q'` and the anchor `m`. -/
structure AllocationData (Q q m : ℝ → ℝ) : Prop where
  continuousOn_Q : ContinuousOn Q (Icc 0 1)
  hasDerivAt_Q : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (-q c) c
  continuousOn_q : ContinuousOn q (Icc 0 1)
  q_nonneg : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ q c
  Q_one : Q 1 = 0
  Q_pos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < Q c
  continuousOn_m : ContinuousOn m (Icc 0 1)
  strictMonoOn_m : StrictMonoOn m (Icc 0 1)

/-- The closed-form rest point: the average of `m` over `[c,1]` with weights `q / Q c`. -/
noncomputable def allocRest (Q q m : ℝ → ℝ) (c : ℝ) : ℝ :=
  if c < 1 then (∫ t in c..1, q t * m t) / Q c else m 1

theorem allocRest_of_lt {Q q m : ℝ → ℝ} {c : ℝ} (hc : c < 1) :
    allocRest Q q m c = (∫ t in c..1, q t * m t) / Q c := ite_eq_left hc

theorem allocRest_one (Q q m : ℝ → ℝ) : allocRest Q q m 1 = m 1 := ite_eq_right (lt_irrefl 1)

theorem intervalIntegrable_of_continuousOn_Icc01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume a b :=
  (hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

namespace AllocationData

variable {Q q m : ℝ → ℝ} (hD : AllocationData Q q m)
include hD

theorem continuousOn_qm : ContinuousOn (fun t ↦ q t * m t) (Icc 0 1) :=
  hD.continuousOn_q.mul hD.continuousOn_m

theorem intervalIntegrable_q {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable q volume a b :=
  intervalIntegrable_of_continuousOn_Icc01 hD.continuousOn_q ha hb

theorem intervalIntegrable_qm {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ q t * m t) volume a b :=
  intervalIntegrable_of_continuousOn_Icc01 hD.continuousOn_qm ha hb

theorem intervalIntegrable_q_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ q t * f t) volume a b :=
  intervalIntegrable_of_continuousOn_Icc01 (hD.continuousOn_q.mul hf) ha hb

/-- `Q x = ∫_x^1 q`. -/
theorem Q_eq_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Q x = ∫ t in x..1, q t := by
  have h := integral_eq_sub_of_hasDerivAt_of_le (f := Q) (f' := fun t ↦ -q t) hx.2
    (hD.continuousOn_Q.mono (Icc_subset_Icc hx.1 le_rfl))
    (fun t ht ↦ hD.hasDerivAt_Q t ⟨hx.1.trans_lt ht.1, ht.2⟩) (hD.intervalIntegrable_q hx
      one_mem).neg
  rw [intervalIntegral.integral_neg, hD.Q_one] at h
  linarith

/-- `Q x − Q y = ∫_x^y q`. -/
theorem Q_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Q x - Q y = ∫ t in x..y, q t := by
  rw [hD.Q_eq_integral hx, hD.Q_eq_integral hy]
  have := integral_add_adjacent_intervals (hD.intervalIntegrable_q hx hy)
    (hD.intervalIntegrable_q hy one_mem)
  linarith

theorem Q_antitoneOn : AntitoneOn Q (Icc 0 1) := fun x hx y hy hxy ↦ by
  have h := hD.Q_sub hx hy
  have h0 : 0 ≤ ∫ t in x..y, q t :=
    integral_nonneg hxy fun t ht ↦ hD.q_nonneg t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  linarith

/-- `∫_x^y q (f − a) = ∫_x^y q f − a ∫_x^y q`. -/
theorem integral_q_mul_sub {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (a : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ t in x..y, q t * (f t - a) = (∫ t in x..y, q t * f t) - a * ∫ t in x..y, q t := by
  have e : (fun t ↦ q t * (f t - a)) = fun t ↦ q t * f t - a * q t := by
    funext t
    ring
  rw [e, intervalIntegral.integral_sub (hD.intervalIntegrable_q_mul hf hx hy)
    ((hD.intervalIntegrable_q hx hy).const_mul a),
    intervalIntegral.integral_const_mul]

/-- `Q x · allocRest x = ∫_x^1 q m`. -/
theorem mul_allocRest {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Q x * allocRest Q q m x = ∫ t in x..1, q t * m t := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · rw [allocRest_of_lt hlt]
    have := (hD.Q_pos x ⟨hx.1, hlt⟩).ne'
    field_simp
  · rw [hD.Q_one, zero_mul, integral_same]

/-- `Q x · (allocRest x − a) = ∫_x^1 q (m − a)`. -/
theorem mul_allocRest_sub (a : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Q x * (allocRest Q q m x - a) = ∫ t in x..1, q t * (m t - a) := by
  rw [hD.integral_q_mul_sub hD.continuousOn_m a hx one_mem, ← hD.mul_allocRest hx,
    ← hD.Q_eq_integral hx]
  ring

/-- **The key identity.**  `Q x · (allocRest y − allocRest x) = ∫_x^y q (allocRest y − m)`. -/
theorem Q_mul_allocRest_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Q x * (allocRest Q q m y - allocRest Q q m x) =
      ∫ t in x..y, q t * (allocRest Q q m y - m t) := by
  have hA := hD.mul_allocRest hx
  have hB := hD.mul_allocRest hy
  have hC := hD.Q_sub hx hy
  have hDd := integral_add_adjacent_intervals (hD.intervalIntegrable_qm hx hy)
    (hD.intervalIntegrable_qm hy one_mem)
  have hE : ∫ t in x..y, q t * (allocRest Q q m y - m t) =
      allocRest Q q m y * (∫ t in x..y, q t) - ∫ t in x..y, q t * m t := by
    have e : (fun t ↦ q t * (allocRest Q q m y - m t)) =
        fun t ↦ allocRest Q q m y * q t - q t * m t := by
      funext t
      ring
    rw [e, intervalIntegral.integral_sub ((hD.intervalIntegrable_q hx hy).const_mul _)
      (hD.intervalIntegrable_qm hx hy),
      intervalIntegral.integral_const_mul]
  rw [hE]
  linear_combination hB - hA + allocRest Q q m y * hC + hDd

theorem m_le_of_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    m x ≤ m y :=
  hD.strictMonoOn_m.monotoneOn hx hy hxy

/-- **`m < allocRest` on `[0,1)`.** -/
theorem lt_allocRest {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : m x < allocRest Q q m x := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
  set d := (x + 1) / 2 with hd
  have hxd : x < d := by rw [hd]; linarith [hx.2]
  have hd1 : d < 1 := by rw [hd]; linarith [hx.2]
  have hdI : d ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hxd.le, hd1.le⟩
  have hcont : ContinuousOn (fun t ↦ m t - m x) (Icc 0 1) :=
    hD.continuousOn_m.sub continuousOn_const
  have hpos : 0 < Q x * (allocRest Q q m x - m x) := by
    rw [hD.mul_allocRest_sub (m x) hxI,
      ← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hxI hdI)
        (hD.intervalIntegrable_q_mul hcont hdI one_mem)]
    have h1 : 0 ≤ ∫ t in x..d, q t * (m t - m x) :=
      integral_nonneg hxd.le fun t ht ↦
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hd1.le⟩
        mul_nonneg (hD.q_nonneg t htI) (sub_nonneg.2 (hD.m_le_of_le hxI htI ht.1))
    have h2 : (m d - m x) * Q d ≤ ∫ t in d..1, q t * (m t - m x) := by
      rw [hD.Q_eq_integral hdI, ← intervalIntegral.integral_const_mul]
      refine integral_mono_on hd1.le ((hD.intervalIntegrable_q hdI one_mem).const_mul _)
        (hD.intervalIntegrable_q_mul hcont hdI one_mem) fun t ht ↦ ?_
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hdI.1.trans ht.1, ht.2⟩
      have := hD.m_le_of_le hdI htI ht.1
      nlinarith [hD.q_nonneg t htI]
    have h3 : 0 < (m d - m x) * Q d :=
      mul_pos (sub_pos.2 (hD.strictMonoOn_m hxI hdI hxd)) (hD.Q_pos d ⟨hdI.1, hd1⟩)
    linarith
  exact sub_pos.1 (pos_of_mul_pos_right hpos (hD.Q_pos x hx).le)

theorem le_allocRest {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : m x ≤ allocRest Q q m x := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact (hD.lt_allocRest ⟨hx.1, hlt⟩).le
  · rw [allocRest_one]

/-- **`allocRest < m 1` on `[0,1)`.** -/
theorem allocRest_lt {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : allocRest Q q m x < m 1 := by
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx
  have hQx := hD.Q_pos x hx
  -- a point `d ∈ (x,1)` with `Q d = Q x / 2`
  obtain ⟨d, hd, hQd⟩ := intermediate_value_Ioo' hx.2.le
    (hD.continuousOn_Q.mono (Icc_subset_Icc hx.1 le_rfl))
    (show Q x / 2 ∈ Ioo (Q 1) (Q x) from ⟨by rw [hD.Q_one]; positivity, by linarith⟩)
  have hdI : d ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hd.1.le, hd.2.le⟩
  have hcont : ContinuousOn (fun t ↦ m t - m 1) (Icc 0 1) :=
    hD.continuousOn_m.sub continuousOn_const
  have hkey := hD.mul_allocRest_sub (m 1) hxI
  rw [← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hxI hdI)
    (hD.intervalIntegrable_q_mul hcont hdI one_mem)] at hkey
  have h1 : ∫ t in x..d, q t * (m t - m 1) ≤ (m d - m 1) * (Q x - Q d) := by
    rw [hD.Q_sub hxI hdI, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on hd.1.le (hD.intervalIntegrable_q_mul hcont hxI hdI)
      ((hD.intervalIntegrable_q hxI hdI).const_mul _) fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hdI.2⟩
    have := hD.m_le_of_le htI hdI ht.2
    nlinarith [hD.q_nonneg t htI]
  have h2 : ∫ t in d..1, q t * (m t - m 1) ≤ 0 := by
    have := integral_mono_on (f := fun t ↦ q t * (m t - m 1)) (g := fun _ ↦ (0 : ℝ)) hd.2.le
      (hD.intervalIntegrable_q_mul hcont hdI one_mem) intervalIntegrable_const fun t ht ↦ by
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hdI.1.trans ht.1, ht.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hD.q_nonneg t htI)
          (sub_nonpos.2 (hD.m_le_of_le htI one_mem ht.2))
    simpa using this
  have h3 : (m d - m 1) * (Q x - Q d) < 0 := by
    rw [hQd]
    exact mul_neg_of_neg_of_pos (sub_neg.2 (hD.strictMonoOn_m hdI one_mem hd.2)) (by linarith)
  have h4 : Q x * (allocRest Q q m x - m 1) < 0 := by linarith
  have h5 := (neg_of_mul_neg_right h4 hQx.le)
  linarith

theorem allocRest_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : allocRest Q q m x ≤ m 1 := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact (hD.allocRest_lt ⟨hx.1, hlt⟩).le
  · rw [allocRest_one]

/-- `allocRest` is nondecreasing on `[0,1]`. -/
theorem allocRest_monotoneOn : MonotoneOn (allocRest Q q m) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.2.lt_or_eq with hx1 | rfl
  · have hk := hD.Q_mul_allocRest_sub hx hy
    have h0 : 0 ≤ ∫ t in x..y, q t * (allocRest Q q m y - m t) :=
      integral_nonneg hxy fun t ht ↦ by
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
        exact mul_nonneg (hD.q_nonneg t htI)
          (sub_nonneg.2 ((hD.m_le_of_le htI hy ht.2).trans (hD.le_allocRest hy)))
    have h1 : 0 ≤ Q x * (allocRest Q q m y - allocRest Q q m x) := hk ▸ h0
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 (hD.Q_pos x ⟨hx.1, hx1⟩))
  · rw [le_antisymm hxy hy.2]

/-- **`allocRest` is continuous on `[0,1]`.**  At `1` it is squeezed between `m` and `m 1`. -/
theorem allocRest_continuousOn : ContinuousOn (allocRest Q q m) (Icc 0 1) := by
  intro x hx
  rcases hx.2.lt_or_eq with hx1 | rfl
  · -- below the top: a quotient of continuous functions
    have hI : ContinuousOn (fun y ↦ ∫ t in y..1, q t * m t) (Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0 : ℝ)) (b := 1)
        (f := fun t ↦ q t * m t) (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact hD.continuousOn_qm.integrableOn_Icc)
      rwa [uIcc_of_le zero_le_one] at h
    have hq : ContinuousWithinAt (fun y ↦ (∫ t in y..1, q t * m t) / Q y) (Icc 0 1) x :=
      (hI x hx).div (hD.continuousOn_Q x hx) (hD.Q_pos x ⟨hx.1, hx1⟩).ne'
    refine hq.congr_of_eventuallyEq ?_ (allocRest_of_lt hx1)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx1)] with y hy
    exact allocRest_of_lt hy
  · -- at the top: `m y ≤ allocRest y ≤ m 1`
    change Tendsto (allocRest Q q m) (𝓝[Icc 0 1] 1) (𝓝 (allocRest Q q m 1))
    rw [allocRest_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hD.continuousOn_m 1 hx)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hD.le_allocRest hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hD.allocRest_le hy

/-- **The derivative of the rest point** on `(0,1)`: `allocRest' = q (allocRest − m) / Q`. -/
theorem allocRest_hasDerivAt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (allocRest Q q m) (q c * (allocRest Q q m c - m c) / Q c) c := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hQc := hD.Q_pos c ⟨hc.1.le, hc.2⟩
  have hI : HasDerivAt (fun y ↦ ∫ t in y..1, q t * m t) (-(q c * m c)) c :=
    integral_hasDerivAt_left (hD.intervalIntegrable_qm hcI one_mem)
      ((hD.continuousOn_qm.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo c hc)
      (hD.continuousOn_qm.continuousAt (Icc_mem_nhds hc.1 hc.2))
  have hdiv := hI.div (hD.hasDerivAt_Q c hc) hQc.ne'
  have heq : allocRest Q q m =ᶠ[𝓝 c] fun y ↦ (∫ t in y..1, q t * m t) / Q y :=
    Filter.eventually_of_mem (Iio_mem_nhds hc.2) fun y hy ↦ allocRest_of_lt hy
  refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [allocRest_of_lt hc.2]
  field_simp
  ring

/-- **The rest identity** `Q · allocRest' = q · (allocRest − m)` on `(0,1)`. -/
theorem allocRest_identity {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Q c * (q c * (allocRest Q q m c - m c) / Q c) = q c * (allocRest Q q m c - m c) := by
  have := (hD.Q_pos c ⟨hc.1.le, hc.2⟩).ne'
  field_simp

/-- **Strict monotonicity, exactly.**  The rest point is strictly increasing on `[0,1]` iff the
allocation `Q` is strictly decreasing on `[0,1]`.  (If `q = 0` on a subinterval, `Q` and the
rest point are both flat there.) -/
theorem allocRest_strictMonoOn_iff :
    StrictMonoOn (allocRest Q q m) (Icc 0 1) ↔ StrictAntiOn Q (Icc 0 1) := by
  constructor
  · intro h x hx y hy hxy
    refine lt_of_le_of_ne (hD.Q_antitoneOn hx hy hxy.le) fun heq ↦ ?_
    have hx1 : x < 1 := hxy.trans_le hy.2
    have hint : ∫ t in x..y, q t = 0 := by rw [← hD.Q_sub hx hy, heq, sub_self]
    have hk := hD.Q_mul_allocRest_sub hx hy
    have hcont : ContinuousOn (fun t ↦ allocRest Q q m y - m t) (Icc 0 1) :=
      continuousOn_const.sub hD.continuousOn_m
    have hup : ∫ t in x..y, q t * (allocRest Q q m y - m t) ≤
        (allocRest Q q m y - m x) * ∫ t in x..y, q t := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_mono_on hxy.le (hD.intervalIntegrable_q_mul hcont hx hy)
        ((hD.intervalIntegrable_q hx hy).const_mul _)
        fun t ht ↦ ?_
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      have := hD.m_le_of_le hx htI ht.1
      nlinarith [hD.q_nonneg t htI]
    have hlo : 0 ≤ ∫ t in x..y, q t * (allocRest Q q m y - m t) :=
      integral_nonneg hxy.le fun t ht ↦ by
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
        exact mul_nonneg (hD.q_nonneg t htI)
          (sub_nonneg.2 ((hD.m_le_of_le htI hy ht.2).trans (hD.le_allocRest hy)))
    rw [hint, mul_zero] at hup
    have h0 : Q x * (allocRest Q q m y - allocRest Q q m x) = 0 := by linarith
    have h1 := (mul_eq_zero.1 h0).resolve_left (hD.Q_pos x ⟨hx.1, hx1⟩).ne'
    exact (h hx hy hxy).ne (by linarith)
  · intro h x hx y hy hxy
    have hx1 : x < 1 := hxy.trans_le hy.2
    rcases hy.2.lt_or_eq with hy1 | rfl
    · have hk := hD.Q_mul_allocRest_sub hx hy
      have hcont : ContinuousOn (fun t ↦ allocRest Q q m y - m t) (Icc 0 1) :=
        continuousOn_const.sub hD.continuousOn_m
      have hlow : (allocRest Q q m y - m y) * (Q x - Q y) ≤
          ∫ t in x..y, q t * (allocRest Q q m y - m t) := by
        rw [hD.Q_sub hx hy, ← intervalIntegral.integral_const_mul]
        refine integral_mono_on hxy.le ((hD.intervalIntegrable_q hx hy).const_mul _)
          (hD.intervalIntegrable_q_mul hcont hx hy) fun t ht ↦ ?_
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
        have := hD.m_le_of_le htI hy ht.2
        nlinarith [hD.q_nonneg t htI]
      have hpos : 0 < (allocRest Q q m y - m y) * (Q x - Q y) :=
        mul_pos (sub_pos.2 (hD.lt_allocRest ⟨hy.1, hy1⟩)) (sub_pos.2 (h hx hy hxy))
      have h1 : 0 < Q x * (allocRest Q q m y - allocRest Q q m x) := by linarith
      exact sub_pos.1 (pos_of_mul_pos_right h1 (hD.Q_pos x ⟨hx.1, hx1⟩).le)
    · rw [allocRest_one]
      exact hD.allocRest_lt ⟨hx.1, hx1⟩

/-- Where the rest point is flat, so is the allocation. -/
theorem Q_eq_of_allocRest_eq {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (heq : allocRest Q q m x = allocRest Q q m y) : Q x = Q y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx heq.symm (le_of_not_ge hxy)).symm
  rcases hxy.lt_or_eq with hlt | rfl
  · rcases hy.2.lt_or_eq with hy1 | rfl
    · have hk := hD.Q_mul_allocRest_sub hx hy
      rw [heq, sub_self, mul_zero] at hk
      have hcont : ContinuousOn (fun t ↦ allocRest Q q m y - m t) (Icc 0 1) :=
        continuousOn_const.sub hD.continuousOn_m
      have hlow : (allocRest Q q m y - m y) * (Q x - Q y) ≤
          ∫ t in x..y, q t * (allocRest Q q m y - m t) := by
        rw [hD.Q_sub hx hy, ← intervalIntegral.integral_const_mul]
        refine integral_mono_on hxy ((hD.intervalIntegrable_q hx hy).const_mul _)
          (hD.intervalIntegrable_q_mul hcont hx hy) fun t ht ↦ ?_
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
        have := hD.m_le_of_le htI hy ht.2
        nlinarith [hD.q_nonneg t htI]
      have hpos : 0 < allocRest Q q m y - m y := sub_pos.2 (hD.lt_allocRest ⟨hy.1, hy1⟩)
      have hnn : 0 ≤ Q x - Q y := sub_nonneg.2 (hD.Q_antitoneOn hx hy hxy)
      have : Q x - Q y ≤ 0 := by
        by_contra hneg
        have := mul_pos hpos (lt_of_not_ge hneg)
        linarith
      linarith
    · rw [allocRest_one] at heq
      exact absurd heq (hD.allocRest_lt ⟨hx.1, hlt⟩).ne
  · rfl

/-! ### (iii) The rest point is an equilibrium -/

/-- **The mimicking payoff is single-peaked.**  For `c, x ∈ [0,1]`,
`(allocRest x − m c) Q x ≤ (allocRest c − m c) Q c`: both sides are `∫_·^1 q (m − m c)`. -/
theorem mimic_le {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    (allocRest Q q m x - m c) * Q x ≤ (allocRest Q q m c - m c) * Q c := by
  have hcont : ContinuousOn (fun t ↦ m t - m c) (Icc 0 1) :=
    hD.continuousOn_m.sub continuousOn_const
  rw [mul_comm, mul_comm _ (Q c), hD.mul_allocRest_sub (m c) hx, hD.mul_allocRest_sub (m c) hc]
  rcases le_total c x with hcx | hxc
  · rw [← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hc hx)
    (hD.intervalIntegrable_q_mul hcont hx one_mem)]
    have : 0 ≤ ∫ t in c..x, q t * (m t - m c) :=
      integral_nonneg hcx fun t ht ↦ by
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans ht.1, ht.2.trans hx.2⟩
        exact mul_nonneg (hD.q_nonneg t htI) (sub_nonneg.2 (hD.m_le_of_le hc htI ht.1))
    linarith
  · rw [← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hx hc)
    (hD.intervalIntegrable_q_mul hcont hc one_mem)]
    have := integral_mono_on (f := fun t ↦ q t * (m t - m c)) (g := fun _ ↦ (0 : ℝ)) hxc
      (hD.intervalIntegrable_q_mul hcont hx hc) intervalIntegrable_const fun t ht ↦ by
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hc.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hD.q_nonneg t htI)
          (sub_nonpos.2 (hD.m_le_of_le htI hc ht.2))
    simp only [intervalIntegral.integral_zero] at this
    linarith

/-- **(iii), against all prices.**  For `κ ≥ 0`, no type `c ∈ [0,1]` gains by posting any price
`z` instead of `allocRest c` when the rivals use `allocRest`. -/
theorem allocationPayoff_le {κ : ℝ} (hκ : 0 ≤ κ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    allocationPayoff κ m Q c (allocRest Q q m) z ≤
      allocationPayoff κ m Q c (allocRest Q q m) (allocRest Q q m c) := by
  set β := allocRest Q q m with hβdef
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hβc : ContinuousOn β (Icc 0 1) := hD.allocRest_continuousOn
  have hβm : MonotoneOn β (Icc 0 1) := hD.allocRest_monotoneOn
  have h01 : β 0 ≤ β 1 := hβm h0 one_mem zero_le_one
  have hmim : ∀ x ∈ Icc (0 : ℝ) 1, κ * (β x - m c) * Q x ≤ κ * (β c - m c) * Q c :=
    fun x hx ↦ by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD.mimic_le hc hx) hκ
  -- the on-path payoff is the mimicking payoff of `c` itself
  have hon : allocationPayoff κ m Q c β (β c) = κ * (β c - m c) * Q c := by
    have hz : β c ∈ Icc (β 0) (β 1) := ⟨hβm h0 hc hc.1, hβm hc one_mem hc.2⟩
    have hx' := impliedType_spec hβc hz
    rw [allocationPayoff, hD.Q_eq_of_allocRest_eq (impliedType_mem_Icc hβc _) hc hx']
  rw [hon]
  rcases lt_or_ge z (β 0) with hlo | hlo
  · -- undercutting the whole range: dominated by mimicking type `0`
    rw [allocationPayoff, impliedType_of_le hlo.le]
    calc κ * (z - m c) * Q 0 ≤ κ * (β 0 - m c) * Q 0 := by
          have hQ0 : 0 ≤ Q 0 := (hD.Q_pos 0 ⟨le_rfl, zero_lt_one⟩).le
          have : κ * (z - m c) ≤ κ * (β 0 - m c) :=
            mul_le_mul_of_nonneg_left (by linarith) hκ
          exact mul_le_mul_of_nonneg_right this hQ0
      _ ≤ κ * (β c - m c) * Q c := hmim 0 h0
  rcases le_or_gt z (β 1) with hhi | hhi
  · -- a price in the range: the price of its implied type
    have hx := impliedType_mem_Icc hβc z
    have hxz := impliedType_spec hβc ⟨hlo, hhi⟩
    calc allocationPayoff κ m Q c β z
        = κ * (β (impliedType β z) - m c) * Q (impliedType β z) := by rw [allocationPayoff, hxz]
      _ ≤ κ * (β c - m c) * Q c := hmim _ hx
  · -- overpricing the whole range: never allocated
    have hnot : ¬ z ≤ β 0 := fun h ↦ absurd (h.trans h01) (not_le.2 hhi)
    have himp : impliedType β z = 1 := by
      rw [impliedType, ite_eq_right hnot, ite_eq_left hhi.le]
    rw [allocationPayoff, himp, hD.Q_one, mul_zero]
    have := hmim 1 one_mem
    rwa [hD.Q_one, mul_zero] at this

/-- **(iii) The rest point is a symmetric Bayes–Nash equilibrium** of the allocation game
(`κ ≥ 0`), with no strictness assumption on `Q`.
See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 2(b), allocation equilibrium"]
theorem allocRest_isSymmetricBNE {κ : ℝ} (hκ : 0 ≤ κ) :
    IsSymmetricBNE (allocationPayoff κ m Q) m (allocRest Q q m) :=
  isSymmetricBNE_of_forall fun _ hc z ↦ hD.allocationPayoff_le hκ hc z

/-! ### (iv) Uniqueness -/

end AllocationData

/-! ### Strict monotonicity can fail -/

end OptimizationDynamics.Game.MobiusPricing
