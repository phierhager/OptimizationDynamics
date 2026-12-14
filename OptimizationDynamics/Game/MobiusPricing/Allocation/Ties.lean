/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Allocation.Basic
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
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Meta.Provenance

/-!
# Equilibrium uniqueness under tie-breaking

The tie rule is part of the hypothesis. Revealed payoff inequalities recover
the stationary profile, including when a candidate profile starts with pooling.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open Set Filter Topology MeasureTheory intervalIntegral

private theorem mem01_one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

private theorem mem01_zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one

/-! ### Revealed preference determines the payoff -/

section Revealed

variable {m Q F G : ℝ → ℝ}

/-- The pairwise bound: two solutions of the revealed-preference inequalities differ by at most
`(m y − m x)(Q x − Q y)` in their increments over `[x, y]`. -/
theorem revealed_increment_le
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F y + (m y - m x) * Q y ≤ F x)
    (hG : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G y + (m y - m x) * Q y ≤ G x)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |(F x - G x) - (F y - G y)| ≤ (m y - m x) * (Q x - Q y) := by
  have h1 := hF x hx y hy
  have h2 := hF y hy x hx
  have h3 := hG x hx y hy
  have h4 := hG y hy x hx
  rw [abs_le]
  constructor <;> nlinarith

/-- **Revealed preference pins down the payoff.**  Let `m` be continuous and nondecreasing and
`Q` nonincreasing on `[0,1]`.  If `F` and `G` both satisfy the revealed-preference inequalities
`F y + (m y − m x) Q y ≤ F x` on `[0,1]`, then `F − G` is constant on `[0,1]`. -/
theorem eq_of_revealed (hm : ContinuousOn m (Icc 0 1)) (hmm : MonotoneOn m (Icc 0 1))
    (hQ : AntitoneOn Q (Icc 0 1))
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F y + (m y - m x) * Q y ≤ F x)
    (hG : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G y + (m y - m x) * Q y ≤ G x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : F x - G x = F 1 - G 1 := by
  set D : ℝ → ℝ := fun t ↦ F t - G t with hD
  have hC : 0 ≤ Q x - Q 1 := sub_nonneg.2 (hQ hx mem01_one hx.2)
  -- for every `ε > 0`: `|D x − D 1| ≤ ε (Q x − Q 1)`
  have key : ∀ ε > 0, |D x - D 1| ≤ ε * (Q x - Q 1) := by
    intro ε hε
    obtain ⟨δ, hδ, hδm⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hm) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - x) / δ)
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith [hx.2]) hδ.le) hN
    set h := (1 - x) / N with hh
    have hh0 : 0 ≤ h := div_nonneg (by linarith [hx.2]) hN0.le
    have hhδ : h < δ := by
      rw [hh, div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    have ht : ∀ k : ℕ, k ≤ N → x + k * h ∈ Icc (0 : ℝ) 1 := by
      intro k hk
      have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
      have hkh : (k:ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hk' hh0
      have hNh : (N:ℝ) * h = 1 - x := by rw [hh]; field_simp
      exact ⟨by nlinarith [hx.1, hh0, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith⟩
    have step : ∀ k : ℕ, k ≤ N →
        |D x - D (x + k * h)| ≤ ε * (Q x - Q (x + k * h)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk1 : k ≤ N := Nat.le_of_succ_le hk
        have ha := ht k hk1
        have hb := ht (k + 1) hk
        have IH := ih hk1
        push_cast at hb ⊢
        have hab : x + k * h ≤ x + (k + 1) * h := by nlinarith
        have hinc := revealed_increment_le hF hG ha hb
        have hmε : m (x + (k + 1) * h) - m (x + k * h) ≤ ε := by
          have hd : dist (x + (k + 1) * h) (x + k * h) < δ := by
            rw [Real.dist_eq, show x + (k + 1) * h - (x + k * h) = h by ring, abs_of_nonneg hh0]
            exact hhδ
          have := hδm _ hb _ ha hd
          rw [Real.dist_eq] at this
          exact (le_abs_self _).trans this.le
        have hQd : 0 ≤ Q (x + k * h) - Q (x + (k + 1) * h) := sub_nonneg.2 (hQ ha hb hab)
        have hmd : 0 ≤ m (x + (k + 1) * h) - m (x + k * h) := sub_nonneg.2 (hmm ha hb hab)
        have htri : |D x - D (x + (k + 1) * h)| ≤
            |D x - D (x + k * h)| + |D (x + k * h) - D (x + (k + 1) * h)| := by
          have := abs_add_le (D x - D (x + k * h)) (D (x + k * h) - D (x + (k + 1) * h))
          rwa [sub_add_sub_cancel] at this
        have hprod : (m (x + (k + 1) * h) - m (x + k * h)) *
            (Q (x + k * h) - Q (x + (k + 1) * h)) ≤
              ε * (Q (x + k * h) - Q (x + (k + 1) * h)) :=
          mul_le_mul_of_nonneg_right hmε hQd
        simp only [hD] at htri hinc IH ⊢
        linarith
    have hfin := step N le_rfl
    have hxN : x + N * h = 1 := by rw [hh]; field_simp; ring
    rwa [hxN] at hfin
  -- hence `D x = D 1`
  by_contra hne
  have ha : 0 < |D x - D 1| := abs_pos.2 (sub_ne_zero.2 hne)
  have h := key (|D x - D 1| / (Q x - Q 1 + 1)) (div_pos ha (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h
  nlinarith

end Revealed

namespace AllocationData

variable {Q q m : ℝ → ℝ} (hD : AllocationData Q q m)
include hD

theorem Q_nonneg_tie {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ Q c := by
  have := hD.Q_antitoneOn hc mem01_one hc.2
  rwa [hD.Q_one] at this

/-- **Revealed preference forces the rest point.**  If `β 1 = m 1` and no type gains by
mimicking another type, `(β c' − m c) Q c' ≤ (β c − m c) Q c` for all `c, c' ∈ [0,1]`, then
`β = allocRest Q q m` on `[0,1]`.  No monotonicity, continuity or differentiability of `β` is
assumed. -/
theorem eqOn_allocRest_of_revealed {β : ℝ → ℝ} (hβ1 : β 1 = m 1)
    (hrev : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, (β c' - m c) * Q c' ≤ (β c - m c) * Q c) :
    EqOn β (allocRest Q q m) (Icc 0 1) := by
  intro c hc
  have h := eq_of_revealed (F := fun t ↦ (β t - m t) * Q t)
    (G := fun t ↦ (allocRest Q q m t - m t) * Q t) hD.continuousOn_m
    hD.strictMonoOn_m.monotoneOn hD.Q_antitoneOn
    (fun x hx y hy ↦ by have := hrev x hx y hy; linarith)
    (fun x hx y hy ↦ by have := hD.mimic_le hx hy; linarith) hc
  simp only [hD.Q_one, mul_zero, sub_zero] at h
  rcases hc.2.lt_or_eq with hc1 | rfl
  · have hQ := (hD.Q_pos c ⟨hc.1, hc1⟩).ne'
    have : (β c - allocRest Q q m c) * Q c = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hQ)
  · rw [hβ1, allocRest_one]

/-- **Uniqueness among strictly increasing strategies** (`κ > 0`).  Every symmetric equilibrium
of the allocation game that is strictly increasing and feasible (`m ≤ β ≤ m 1`) on `[0,1]` is
the rest point.  Neither continuity nor differentiability of `β` is assumed, and `Q` need not be
strictly decreasing. -/
theorem bne_eq_allocRest_of_strictMonoOn {κ : ℝ} (hκ : 0 < κ) {β : ℝ → ℝ}
    (hβm : StrictMonoOn β (Icc 0 1)) (hfeas : ∀ c ∈ Icc (0 : ℝ) 1, m c ≤ β c ∧ β c ≤ m 1)
    (hNE : IsSymmetricBNE (allocationPayoff κ m Q) m β) :
    EqOn β (allocRest Q q m) (Icc 0 1) := by
  refine hD.eqOn_allocRest_of_revealed
    (le_antisymm (hfeas 1 mem01_one).2 (hfeas 1 mem01_one).1) fun c hc c' hc' ↦ ?_
  rcases le_or_gt (m c) (β c') with h | h
  · have := hNE c hc (β c') ⟨h, (hfeas c' hc').2⟩
    simp only [allocationPayoff, impliedType_apply hβm hc, impliedType_apply hβm hc',
      mul_assoc] at this
    exact le_of_mul_le_mul_left this hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD.Q_nonneg_tie hc')).trans
      (mul_nonneg (sub_nonneg.2 (hfeas c hc).1) (hD.Q_nonneg_tie hc))

end AllocationData

/-! ### Tie rules for nondecreasing strategies -/

section Ties

/-- The lower generalized inverse `sup ({s ∈ [0,1] | β s < z} ∪ {0})`: the rival types that
certainly lose to the price `z` lie below it. -/
noncomputable def tieLower (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup ({s ∈ Icc (0 : ℝ) 1 | β s < z} ∪ {0})

/-- The upper generalized inverse `inf ({s ∈ [0,1] | z < β s} ∪ {1})`: the rival types that
certainly win against the price `z` lie above it. -/
noncomputable def tieUpper (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf ({s ∈ Icc (0 : ℝ) 1 | z < β s} ∪ {1})

/-- A **tie rule** for the allocation `Q` against the common strategy `β`: the allocation `P z`
at the price `z` lies between `Q` at the upper and at the lower generalized inverse, and is
strictly below the latter whenever the two differ (ties are not all resolved in favour of the
player). -/
structure IsAllocTieRule (Q β P : ℝ → ℝ) : Prop where
  le_P : ∀ z, Q (tieUpper β z) ≤ P z
  P_le : ∀ z, P z ≤ Q (tieLower β z)
  P_lt : ∀ z, Q (tieUpper β z) < Q (tieLower β z) → P z < Q (tieLower β z)

/-- The payoff `κ (z − m c) P z` of the allocation game when the allocation at the price `z`
against the rivals' strategy is `P z` (the strategy argument is absorbed into `P`). -/
def tiePayoff (κ : ℝ) (m P : ℝ → ℝ) : ℝ → (ℝ → ℝ) → ℝ → ℝ :=
  fun c _ z ↦ κ * (z - m c) * P z

variable {β : ℝ → ℝ}

private theorem lowerSet_bdd (z : ℝ) : BddAbove ({s ∈ Icc (0 : ℝ) 1 | β s < z} ∪ {0}) :=
  ⟨1, fun s hs ↦ by
    rcases hs with hs | hs
    · exact hs.1.2
    · rw [mem_singleton_iff.1 hs]; exact zero_le_one⟩

private theorem upperSet_bdd (z : ℝ) : BddBelow ({s ∈ Icc (0 : ℝ) 1 | z < β s} ∪ {1}) :=
  ⟨0, fun s hs ↦ by
    rcases hs with hs | hs
    · exact hs.1.1
    · rw [mem_singleton_iff.1 hs]; exact zero_le_one⟩

theorem le_tieLower {z s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : β s < z) : s ≤ tieLower β z :=
  le_csSup (lowerSet_bdd z) (Or.inl ⟨hs, h⟩)

theorem tieUpper_le {z s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : z < β s) : tieUpper β z ≤ s :=
  csInf_le (upperSet_bdd z) (Or.inl ⟨hs, h⟩)

theorem tieLower_le {z a : ℝ} (ha : 0 ≤ a) (h : ∀ s ∈ Icc (0 : ℝ) 1, β s < z → s ≤ a) :
    tieLower β z ≤ a :=
  csSup_le ⟨0, Or.inr rfl⟩ fun s hs ↦ by
    rcases hs with hs | hs
    · exact h s hs.1 hs.2
    · rw [mem_singleton_iff.1 hs]; exact ha

theorem le_tieUpper {z a : ℝ} (ha : a ≤ 1) (h : ∀ s ∈ Icc (0 : ℝ) 1, z < β s → a ≤ s) :
    a ≤ tieUpper β z :=
  le_csInf ⟨1, Or.inr rfl⟩ fun s hs ↦ by
    rcases hs with hs | hs
    · exact h s hs.1 hs.2
    · rw [mem_singleton_iff.1 hs]; exact ha

theorem tieLower_mem (z : ℝ) : tieLower β z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csSup (lowerSet_bdd z) (Or.inr rfl), tieLower_le zero_le_one fun _ hs _ ↦ hs.2⟩

theorem tieUpper_mem (z : ℝ) : tieUpper β z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_tieUpper zero_le_one fun _ hs _ ↦ hs.1, csInf_le (upperSet_bdd z) (Or.inr rfl)⟩

/-- Every price strictly below `p` has its upper inverse below the lower inverse of `p`. -/
theorem tieUpper_le_tieLower {z p : ℝ} (hzp : z < p) :
    tieUpper β z ≤ tieLower β p := by
  by_contra h
  push Not at h
  have hl := tieLower_mem (β := β) p
  have hu := tieUpper_mem (β := β) z
  set s := (tieLower β p + tieUpper β z) / 2 with hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hu.2]⟩
  have hβs : p ≤ β s := by
    by_contra h'
    have := le_tieLower hsI (lt_of_not_ge h')
    linarith
  have := tieUpper_le hsI (hzp.trans_le hβs)
  linarith

/-- For a strictly increasing strategy the lower inverse of the price of a type is that type. -/
theorem tieLower_apply (hβ : StrictMonoOn β (Icc 0 1)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    tieLower β (β c) = c := by
  refine le_antisymm (tieLower_le hc.1 fun s hs h ↦ ((hβ.lt_iff_lt hs hc).1 h).le) ?_
  by_contra h
  push Not at h
  have hl := tieLower_mem (β := β) (β c)
  have hsI : (tieLower β (β c) + c) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hl.1], by linarith [hc.2]⟩
  have := le_tieLower hsI (hβ hsI hc (by linarith))
  linarith

/-- For a strictly increasing strategy the two generalized inverses agree at every price (no
continuity needed), so a tie rule is unique: `P = Q ∘ tieLower β`. -/
theorem tieUpper_eq_tieLower (hβ : StrictMonoOn β (Icc 0 1)) (z : ℝ) :
    tieUpper β z = tieLower β z := by
  have hl := tieLower_mem (β := β) z
  have hu := tieUpper_mem (β := β) z
  refine le_antisymm ?_ ?_
  · by_contra h
    push Not at h
    set s := (tieLower β z + tieUpper β z) / 2 with hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hu.2]⟩
    have h1 : β s ≤ z := by
      by_contra h'
      have := tieUpper_le hsI (lt_of_not_ge h')
      linarith
    set s' := (tieLower β z + s) / 2 with hs'
    have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hu.2]⟩
    have := le_tieLower hs'I ((hβ hs'I hsI (by linarith)).trans_le h1)
    linarith
  · by_contra h
    push Not at h
    -- a type `t > tieUpper β z` that loses for sure, and a type `t' < t` that wins for sure
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup (s := {s ∈ Icc (0 : ℝ) 1 | β s < z} ∪ {0})
      ⟨0, Or.inr rfl⟩ h
    rcases ht with ht | ht
    · obtain ⟨t', ht', ht't⟩ := exists_lt_of_csInf_lt (s := {s ∈ Icc (0 : ℝ) 1 | z < β s} ∪ {1})
        ⟨1, Or.inr rfl⟩ hut
      rcases ht' with ht' | ht'
      · have := hβ ht'.1 ht.1 ht't
        linarith [ht.2, ht'.2]
      · rw [mem_singleton_iff.1 ht'] at ht't
        linarith [ht.1.2]
    · rw [mem_singleton_iff.1 ht] at hut
      linarith [hu.1]

end Ties

/-- For a strictly increasing strategy, `Q ∘ tieLower β` is a tie rule (and the only one,
`IsAllocTieRule.eq_of_strictMonoOn`). -/
theorem isTieRule_of_strictMonoOn (Q : ℝ → ℝ) {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 1)) :
    IsAllocTieRule Q β (fun z ↦ Q (tieLower β z)) where
  le_P := fun z ↦ by rw [tieUpper_eq_tieLower hβ]
  P_le := fun _ ↦ le_rfl
  P_lt := fun z h ↦ by rw [tieUpper_eq_tieLower hβ] at h; exact absurd h (lt_irrefl _)

theorem IsAllocTieRule.eq_of_strictMonoOn {Q β P : ℝ → ℝ} (hP : IsAllocTieRule Q β P)
    (hβ : StrictMonoOn β (Icc 0 1)) (z : ℝ) : P z = Q (tieLower β z) :=
  le_antisymm (hP.P_le z) (by rw [← tieUpper_eq_tieLower hβ]; exact hP.le_P z)

/-- For a continuous strictly increasing strategy the lower inverse is the implied type of
`LastIterate.Model.Game`. -/
theorem tieLower_eq_impliedType {β : ℝ → ℝ} (hβm : StrictMonoOn β (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) (z : ℝ) : tieLower β z = impliedType β z := by
  rcases lt_or_ge z (β 0) with h0 | h0
  · rw [impliedType_of_le h0.le]
    refine le_antisymm (tieLower_le le_rfl fun s hs h ↦ ?_) (tieLower_mem z).1
    exact ((hβm.lt_iff_lt hs mem01_zero).1 (h.trans h0)).le
  rcases le_or_gt z (β 1) with h1 | h1
  · have hx := impliedType_mem_Icc hβc z
    have hxz := impliedType_spec hβc ⟨h0, h1⟩
    conv_lhs => rw [← hxz]
    exact tieLower_apply hβm hx
  · rw [impliedType_of_ge hβm h1.le]
    exact le_antisymm (tieLower_mem z).2 (le_tieLower mem01_one h1)

/-! ### Uniqueness with ties -/

namespace AllocationData

variable {Q q m : ℝ → ℝ} (hD : AllocationData Q q m)
include hD

/-- **No pooling.**  If `Q` is strictly decreasing and `κ > 0`, a nondecreasing feasible
symmetric equilibrium under a tie rule is strictly increasing on `[0,1]`.  A pool `β c = β c'`
(`c < c'`) at the price `p` gives `Q(tieUpper p) ≤ Q c' < Q c ≤ Q(tieLower p)`, so the
tie rule awards strictly less than `ℓ = Q(tieLower p)` at `p`, while every lower price earns
at least `ℓ`; as `p > m c' > m c`, type `c` gains by undercutting slightly. -/
theorem strictMonoOn_of_tie (hQs : StrictAntiOn Q (Icc 0 1)) {κ : ℝ} (hκ : 0 < κ)
    {β P : ℝ → ℝ} (hβm : MonotoneOn β (Icc 0 1))
    (hfeas : ∀ c ∈ Icc (0 : ℝ) 1, m c ≤ β c ∧ β c ≤ m 1) (hP : IsAllocTieRule Q β P)
    (hNE : IsSymmetricBNE (tiePayoff κ m P) m β) : StrictMonoOn β (Icc 0 1) := by
  intro c hc c' hc' hcc'
  refine lt_of_le_of_ne (hβm hc hc' hcc'.le) fun heq ↦ ?_
  set p := β c with hp
  have hlow : tieLower β p ≤ c := tieLower_le hc.1 fun s hs h ↦ by
    by_contra h'
    push Not at h'
    have := hβm hc hs h'.le
    linarith
  have hup : c' ≤ tieUpper β p := le_tieUpper hc'.2 fun s hs h ↦ by
    by_contra h'
    push Not at h'
    have := hβm hs hc' h'.le
    linarith
  have hQlt : Q (tieUpper β p) < Q (tieLower β p) :=
    ((hD.Q_antitoneOn hc' (tieUpper_mem p) hup).trans_lt (hQs hc hc' hcc')).trans_le
      (hD.Q_antitoneOn (tieLower_mem p) hc hlow)
  have hPlt := hP.P_lt p hQlt
  set ℓ := Q (tieLower β p) with hℓdef
  have hP0 : 0 ≤ P p := (hD.Q_nonneg_tie (tieUpper_mem p)).trans (hP.le_P p)
  have hℓ : 0 < ℓ := hP0.trans_lt hPlt
  have hund : ∀ z < p, ℓ ≤ P z := fun z hz ↦
    (hD.Q_antitoneOn (tieUpper_mem z) (tieLower_mem p)
      (tieUpper_le_tieLower hz)).trans (hP.le_P z)
  have ha : 0 < p - m c := by
    have h1 := (hfeas c' hc').1
    have h2 := hD.strictMonoOn_m hc hc' hcc'
    rw [← heq] at h1
    linarith
  set z := m c + (p - m c) * (ℓ + P p) / (2 * ℓ) with hz
  have hz1 : m c ≤ z := by
    have : 0 ≤ (p - m c) * (ℓ + P p) / (2 * ℓ) := by positivity
    linarith
  have hz2 : z < p := by
    have : (p - m c) * (ℓ + P p) / (2 * ℓ) < p - m c := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hdev := hNE c hc z ⟨hz1, hz2.le.trans (hfeas c hc).2⟩
  simp only [tiePayoff, mul_assoc] at hdev
  have h2 : (z - m c) * P z ≤ (p - m c) * P p := le_of_mul_le_mul_left hdev hκ
  have h1 : (z - m c) * ℓ ≤ (z - m c) * P z :=
    mul_le_mul_of_nonneg_left (hund z hz2) (by linarith)
  have h3 : (z - m c) * ℓ = (p - m c) * (ℓ + P p) / 2 := by
    rw [hz]
    field_simp
    ring
  nlinarith

/-- **Uniqueness among all nondecreasing strategies, with ties.**  Let `Q` be strictly
decreasing and `κ > 0`.  If a nondecreasing feasible strategy `β` (`m ≤ β ≤ m 1` on `[0,1]`;
flat parts and jumps allowed) is a symmetric equilibrium of the allocation game under some tie
rule `P`, then `β = allocRest Q q m` on `[0,1]`. -/
theorem bne_eq_allocRest_of_tie (hQs : StrictAntiOn Q (Icc 0 1)) {κ : ℝ} (hκ : 0 < κ)
    {β P : ℝ → ℝ} (hβm : MonotoneOn β (Icc 0 1))
    (hfeas : ∀ c ∈ Icc (0 : ℝ) 1, m c ≤ β c ∧ β c ≤ m 1) (hP : IsAllocTieRule Q β P)
    (hNE : IsSymmetricBNE (tiePayoff κ m P) m β) : EqOn β (allocRest Q q m) (Icc 0 1) := by
  have hβs := hD.strictMonoOn_of_tie hQs hκ hβm hfeas hP hNE
  have hPβ : ∀ c ∈ Icc (0 : ℝ) 1, P (β c) = Q c := fun c hc ↦ by
    rw [hP.eq_of_strictMonoOn hβs, tieLower_apply hβs hc]
  refine hD.eqOn_allocRest_of_revealed
    (le_antisymm (hfeas 1 mem01_one).2 (hfeas 1 mem01_one).1) fun c hc c' hc' ↦ ?_
  rcases le_or_gt (m c) (β c') with h | h
  · have := hNE c hc (β c') ⟨h, (hfeas c' hc').2⟩
    simp only [tiePayoff, hPβ c hc, hPβ c' hc', mul_assoc] at this
    exact le_of_mul_le_mul_left this hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD.Q_nonneg_tie hc')).trans
      (mul_nonneg (sub_nonneg.2 (hfeas c hc).1) (hD.Q_nonneg_tie hc))

/-- The rest point is a symmetric equilibrium under every tie rule (`κ ≥ 0`, `Q` strictly
decreasing): its tie rule is forced to be `Q ∘ impliedType`, the allocation game of Theorem 2(b).
-/
theorem allocRest_isSymmetricBNE_tie (hQs : StrictAntiOn Q (Icc 0 1)) {κ : ℝ} (hκ : 0 ≤ κ)
    {P : ℝ → ℝ} (hP : IsAllocTieRule Q (allocRest Q q m) P) :
    IsSymmetricBNE (tiePayoff κ m P) m (allocRest Q q m) := by
  have hβs := hD.allocRest_strictMonoOn_iff.2 hQs
  have hPz : ∀ z, P z = Q (impliedType (allocRest Q q m) z) := fun z ↦ by
    rw [hP.eq_of_strictMonoOn hβs, tieLower_eq_impliedType hβs hD.allocRest_continuousOn]
  intro c hc z hz
  have := hD.allocRest_isSymmetricBNE hκ c hc z hz
  simpa only [tiePayoff, hPz, allocationPayoff] using this

/-- **Existence and uniqueness among nondecreasing strategies, with ties** (`κ > 0`, `Q`
strictly decreasing, e.g. `q > 0` on `(0,1)`).  The rest point is nondecreasing and feasible,
admits a tie rule, and is a symmetric equilibrium under every tie rule; every nondecreasing
feasible symmetric equilibrium under any tie rule equals it on `[0,1]`.
See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 2(b), uniqueness under the tie rule"]
theorem existsUnique_bne_of_tie (hQs : StrictAntiOn Q (Icc 0 1)) {κ : ℝ} (hκ : 0 < κ) :
    (MonotoneOn (allocRest Q q m) (Icc 0 1) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, m c ≤ allocRest Q q m c ∧ allocRest Q q m c ≤ m 1) ∧
      IsAllocTieRule Q (allocRest Q q m) (fun z ↦ Q (tieLower (allocRest Q q m) z)) ∧
      ∀ P, IsAllocTieRule Q (allocRest Q q m) P →
        IsSymmetricBNE (tiePayoff κ m P) m (allocRest Q q m)) ∧
    ∀ β P : ℝ → ℝ, MonotoneOn β (Icc 0 1) → (∀ c ∈ Icc (0 : ℝ) 1, m c ≤ β c ∧ β c ≤ m 1) →
      IsAllocTieRule Q β P → IsSymmetricBNE (tiePayoff κ m P) m β →
        EqOn β (allocRest Q q m) (Icc 0 1) :=
  ⟨⟨hD.allocRest_monotoneOn, fun _ hc ↦ ⟨hD.le_allocRest hc, hD.allocRest_le hc⟩,
      isTieRule_of_strictMonoOn Q (hD.allocRest_strictMonoOn_iff.2 hQs),
      fun _ hP ↦ hD.allocRest_isSymmetricBNE_tie hQs hκ.le hP⟩,
    fun _ _ hβm hfeas hP hNE ↦ hD.bne_eq_allocRest_of_tie hQs hκ hβm hfeas hP hNE⟩

end AllocationData

end OptimizationDynamics.Game.MobiusPricing
