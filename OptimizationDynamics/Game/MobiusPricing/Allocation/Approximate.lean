/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Allocation.Basic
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
import OptimizationDynamics.Meta.Provenance

/-!
# Payoff guarantees from uniform proximity to the equilibrium profile

The argument bounds the change in cutoff type under a uniform perturbation,
using a lower chord bound on the stationary profile. The resulting payoff
guarantee holds for every admissible tie rule.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open Set Filter Topology MeasureTheory

/-! ### Generalized inverses and the sandwich -/

section GeneralizedInverse

/-- The lower generalized inverse `sup ({s ∈ [0,1] | β s < z} ∪ {0})`: every rival type in
`[0,1]` with a price below `z` lies below it. -/
noncomputable def lowerImplied (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup ({s ∈ Icc (0 : ℝ) 1 | β s < z} ∪ {0})

/-- The upper generalized inverse `inf ({s ∈ [0,1] | z < β s} ∪ {1})`: every rival type in
`[0,1]` with a price above `z` lies above it. -/
noncomputable def upperImplied (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf ({s ∈ Icc (0 : ℝ) 1 | z < β s} ∪ {1})

variable {β βs : ℝ → ℝ} {z δ : ℝ}

private theorem lowerSet_bdd (β : ℝ → ℝ) (z : ℝ) :
    BddAbove ({s ∈ Icc (0 : ℝ) 1 | β s < z} ∪ {0}) :=
  ⟨1, by rintro s (hs | rfl) <;> [exact hs.1.2; exact zero_le_one]⟩

private theorem upperSet_bdd (β : ℝ → ℝ) (z : ℝ) :
    BddBelow ({s ∈ Icc (0 : ℝ) 1 | z < β s} ∪ {1}) :=
  ⟨0, by rintro s (hs | rfl) <;> [exact hs.1.1; exact zero_le_one]⟩

theorem le_lowerImplied {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hβ : β s < z) : s ≤ lowerImplied β z :=
  le_csSup (lowerSet_bdd β z) (Or.inl ⟨hs, hβ⟩)

theorem upperImplied_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hβ : z < β s) : upperImplied β z ≤ s :=
  csInf_le (upperSet_bdd β z) (Or.inl ⟨hs, hβ⟩)

theorem lowerImplied_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ s ∈ Icc (0 : ℝ) 1, β s < z → s ≤ a) :
    lowerImplied β z ≤ a :=
  csSup_le ⟨0, Or.inr rfl⟩ (by rintro s (hs | rfl) <;> [exact h s hs.1 hs.2; exact ha])

theorem le_upperImplied {a : ℝ} (ha : a ≤ 1) (h : ∀ s ∈ Icc (0 : ℝ) 1, z < β s → a ≤ s) :
    a ≤ upperImplied β z :=
  le_csInf ⟨1, Or.inr rfl⟩ (by rintro s (hs | rfl) <;> [exact h s hs.1 hs.2; exact ha])

theorem lowerImplied_mem_Icc (β : ℝ → ℝ) (z : ℝ) : lowerImplied β z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csSup (lowerSet_bdd β z) (Or.inr rfl), lowerImplied_le zero_le_one fun _ hs _ ↦ hs.2⟩

theorem upperImplied_mem_Icc (β : ℝ → ℝ) (z : ℝ) : upperImplied β z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_upperImplied zero_le_one fun _ hs _ ↦ hs.1, csInf_le (upperSet_bdd β z) (Or.inr rfl)⟩

/-- A type below the implied type of a price `w` bids below `w`. -/
theorem lt_of_lt_impliedType (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsw : s < impliedType βs w) : βs s < w := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  by_cases h0 : w ≤ βs 0
  · rw [impliedType_of_le h0] at hsw
    exact absurd hs.1 (not_le.2 hsw)
  by_cases hw1 : βs 1 ≤ w
  · rw [impliedType_of_ge hm hw1] at hsw
    exact (hm hs h1 hsw).trans_le hw1
  · have hx := impliedType_right_inv hc ⟨lt_of_not_ge h0, lt_of_not_ge hw1⟩
    rw [← hx]
    exact hm hs (impliedType_mem_Icc hc w) hsw

/-- A type above the implied type of a price `w` bids above `w`. -/
theorem lt_of_impliedType_lt (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsw : impliedType βs w < s) : w < βs s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_cases hw0 : w ≤ βs 0
  · rw [impliedType_of_le hw0] at hsw
    exact hw0.trans_lt (hm h0 hs hsw)
  by_cases hw1 : βs 1 ≤ w
  · rw [impliedType_of_ge hm hw1] at hsw
    exact absurd hs.2 (not_le.2 hsw)
  · have hx := impliedType_right_inv hc ⟨lt_of_not_ge hw0, lt_of_not_ge hw1⟩
    rw [← hx]
    exact hm (impliedType_mem_Icc hc w) hs hsw

/-- The implied type is monotone in the price. -/
theorem impliedType_monotone (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1)) :
    Monotone (impliedType βs) := by
  intro w₁ w₂ hw
  by_contra hlt
  obtain ⟨s, h1, h2⟩ := exists_between (lt_of_not_ge hlt)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨(impliedType_mem_Icc hc w₂).1.trans h1.le,
    h2.le.trans (impliedType_mem_Icc hc w₁).2⟩
  linarith [lt_of_impliedType_lt hm hc hs h1, lt_of_lt_impliedType hm hc hs h2]

/-- The implied type is continuous in the price (it is monotone onto `[0,1]`). -/
theorem impliedType_continuous (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1)) :
    Continuous (impliedType βs) := by
  let e : ℝ → Icc (0 : ℝ) 1 := fun w ↦ ⟨impliedType βs w, impliedType_mem_Icc hc w⟩
  have he : Continuous e :=
    Monotone.continuous_of_surjective (fun _ _ h ↦ impliedType_monotone hm hc h)
      fun s ↦ ⟨βs s, Subtype.ext (impliedType_apply hm s.2)⟩
  exact continuous_subtype_val.comp he

/-- An implied type is a type whose price does not exceed the given price, once the price is at
least the lowest price. -/
theorem le_of_impliedType (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
    {w : ℝ} (hw : βs 0 ≤ w) : βs (impliedType βs w) ≤ w := by
  by_cases hw1 : βs 1 ≤ w
  · rwa [impliedType_of_ge hm hw1]
  · exact (impliedType_spec hc ⟨hw, (lt_of_not_ge hw1).le⟩).le

section Sandwich

variable (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
  (hδ : ∀ c ∈ Icc (0 : ℝ) 1, |β c - βs c| ≤ δ)
include hm hc hδ

/-- **Sandwich, lower inverse from below.**  `x*(z − δ) ≤ lowerImplied β z`. -/
theorem impliedType_sub_le_lowerImplied (z : ℝ) :
    impliedType βs (z - δ) ≤ lowerImplied β z := by
  refine le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact hs0.le.trans (lowerImplied_mem_Icc β z).1
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs.le.trans (impliedType_mem_Icc hc _).2⟩
  have h1 := lt_of_lt_impliedType hm hc hsI hs
  have h2 := (abs_le.1 (hδ s hsI)).2
  exact le_lowerImplied hsI (by linarith)

/-- **Sandwich, upper inverse from above.**  `upperImplied β z ≤ x*(z + δ)`. -/
theorem upperImplied_le_impliedType_add (z : ℝ) :
    upperImplied β z ≤ impliedType βs (z + δ) := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
  rcases lt_or_ge 1 s with hs1 | hs1
  · exact (upperImplied_mem_Icc β z).2.trans hs1.le
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(impliedType_mem_Icc hc _).1.trans hs.le, hs1⟩
  have h1 := lt_of_impliedType_lt hm hc hsI hs
  have h2 := (abs_le.1 (hδ s hsI)).1
  exact upperImplied_le hsI (by linarith)

/-- **Sandwich, lower inverse from above.**  `lowerImplied β z ≤ x*(z + δ)`. -/
theorem lowerImplied_le_impliedType_add (z : ℝ) :
    lowerImplied β z ≤ impliedType βs (z + δ) := by
  refine lowerImplied_le (impliedType_mem_Icc hc _).1 fun s hs hβ ↦ ?_
  by_contra hlt
  have h1 := lt_of_impliedType_lt hm hc hs (lt_of_not_ge hlt)
  have h2 := (abs_le.1 (hδ s hs)).1
  linarith

/-- **Sandwich, upper inverse from below.**  `x*(z − δ) ≤ upperImplied β z`. -/
theorem impliedType_sub_le_upperImplied (z : ℝ) :
    impliedType βs (z - δ) ≤ upperImplied β z := by
  refine le_upperImplied (impliedType_mem_Icc hc _).2 fun s hs hβ ↦ ?_
  by_contra hlt
  have h1 := lt_of_lt_impliedType hm hc hs (lt_of_not_ge hlt)
  have h2 := (abs_le.1 (hδ s hs)).2
  linarith

/-- **The sandwich.**  Both generalized inverses of `β` at `z`, and everything between them,
lie in `[x*(z − δ), x*(z + δ)]`. -/
theorem uIcc_implied_subset (z : ℝ) :
    uIcc (lowerImplied β z) (upperImplied β z) ⊆
      Icc (impliedType βs (z - δ)) (impliedType βs (z + δ)) :=
  uIcc_subset_Icc
    ⟨impliedType_sub_le_lowerImplied hm hc hδ z, lowerImplied_le_impliedType_add hm hc hδ z⟩
    ⟨impliedType_sub_le_upperImplied hm hc hδ z, upperImplied_le_impliedType_add hm hc hδ z⟩

end Sandwich

end GeneralizedInverse

/-! ### Allocation games: a quantitative ε-equilibrium under every tie rule -/

namespace AllocationData

variable {Q q m : ℝ → ℝ} (hD : AllocationData Q q m)
include hD

theorem Q_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ Q x := by
  rcases hx.2.lt_or_eq with h | rfl
  · exact (hD.Q_pos x ⟨hx.1, h⟩).le
  · exact hD.Q_one.ge

/-- **Allocation games: every tie rule gives an `ε`-equilibrium near the rest point.**
Let `β* = allocRest Q q m` have slope at least `u₋ > 0` on `[0,1]` (chord form) and let `Q`
be `q₊`-Lipschitz there.  Let `|β − β*| ≤ δ` and `m ≤ β` on `[0,1]`, and let `P` be a winning
probability between losing and winning all ties: `Q (upperImplied β z) ≤ P z ≤
Q (lowerImplied β z)`.  Then for `κ > 0`, no type `c ∈ [0,1]` gains more than
`2 δ κ Q 0 + 2 δ κ q₊ (β* c − m c) / u₋` by posting any price `z` instead of `β c`.
See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 2(b), quantitative approximate equilibrium"]
theorem approxEquilibrium {κ : ℝ} (hκ : 0 < κ) {uMin qMax : ℝ} (hu : 0 < uMin)
    (hslope : ∀ c x : ℝ, 0 ≤ c → c ≤ x → x ≤ 1 →
      uMin * (x - c) ≤ allocRest Q q m x - allocRest Q q m c)
    (hlip : ∀ c x : ℝ, 0 ≤ c → c ≤ x → x ≤ 1 → Q c - Q x ≤ qMax * (x - c))
    {δ : ℝ} (hδ0 : 0 ≤ δ) {β : ℝ → ℝ}
    (hδ : ∀ c ∈ Icc (0 : ℝ) 1, |β c - allocRest Q q m c| ≤ δ)
    (hmβ : ∀ c ∈ Icc (0 : ℝ) 1, m c ≤ β c)
    {P : ℝ → ℝ} (hP : ∀ z, Q (upperImplied β z) ≤ P z ∧ P z ≤ Q (lowerImplied β z))
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    κ * (z - m c) * P z - κ * (β c - m c) * P (β c) ≤
      2 * δ * κ * Q 0 + 2 * δ * κ * qMax * (allocRest Q q m c - m c) / uMin := by
  set βs := allocRest Q q m with hβs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : StrictMonoOn βs (Icc 0 1) := fun a ha b hb hab ↦ by
    have := hslope a b ha.1 hab.le hb.2
    nlinarith
  have hcont : ContinuousOn βs (Icc 0 1) := hD.allocRest_continuousOn
  have hQa := hD.Q_antitoneOn
  have hQ0 : ∀ x ∈ Icc (0 : ℝ) 1, Q x ≤ Q 0 := fun x hx ↦ hQa h0 hx hx.1
  have hqMax : 0 ≤ qMax := by
    have := hlip 0 1 le_rfl zero_le_one le_rfl
    rw [hD.Q_one] at this
    linarith [hD.Q_pos 0 ⟨le_rfl, zero_lt_one⟩]
  have hmark : 0 ≤ βs c - m c := sub_nonneg.2 (hD.le_allocRest hc)
  have hQc := hD.Q_nonneg hc
  set E₀ := κ * (βs c - m c) * Q c with hE₀
  have hE0 : 0 ≤ E₀ := mul_nonneg (mul_nonneg hκ.le hmark) hQc
  -- the deviation payoff is at most the equilibrium payoff plus `κ δ Q 0`
  have hup : κ * (z - m c) * P z ≤ E₀ + κ * δ * Q 0 := by
    have hQ00 := hD.Q_nonneg h0
    rcases lt_or_ge z (m c) with hz | hz
    · have hPz : 0 ≤ P z := (hD.Q_nonneg (upperImplied_mem_Icc β z)).trans (hP z).1
      have : κ * (z - m c) * P z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith)) hPz
      nlinarith [mul_nonneg (mul_nonneg hκ.le hδ0) hQ00]
    · set x := impliedType βs (z - δ)
      have hx := impliedType_mem_Icc hcont (z - δ)
      have hPx : P z ≤ Q x := (hP z).2.trans
        (hQa hx (lowerImplied_mem_Icc β z) (impliedType_sub_le_lowerImplied hm hcont hδ z))
      have hdev : κ * (z - δ - m c) * Q x ≤ E₀ := by
        have := hD.allocationPayoff_le hκ.le hc (z - δ)
        rwa [allocationPayoff, allocationPayoff, ← hβs, impliedType_apply hm hc] at this
      have hQx := hQ0 x hx
      calc κ * (z - m c) * P z ≤ κ * (z - m c) * Q x :=
            mul_le_mul_of_nonneg_left hPx (mul_nonneg hκ.le (by linarith))
        _ = κ * (z - δ - m c) * Q x + κ * δ * Q x := by ring
        _ ≤ E₀ + κ * δ * Q 0 := by gcongr
  -- the equilibrium payoff of `β` is at least the rest-point payoff minus the loss
  have hlow : E₀ - κ * δ * Q 0 - 2 * δ * κ * qMax * (βs c - m c) / uMin ≤
      κ * (β c - m c) * P (β c) := by
    set z₁ := β c + δ
    set x := impliedType βs z₁
    have hx := impliedType_mem_Icc hcont z₁
    have hβc := abs_le.1 (hδ c hc)
    have hz₁ : βs c ≤ z₁ := by linarith
    have hcx : c ≤ x := by
      by_contra hlt
      linarith [lt_of_impliedType_lt hm hcont hc (lt_of_not_ge hlt)]
    have hxz : βs x ≤ z₁ :=
      le_of_impliedType hm hcont ((hm.monotoneOn h0 hc hc.1).trans hz₁)
    have hxc : x - c ≤ 2 * δ / uMin := by
      rw [le_div_iff₀ hu]
      nlinarith [hslope c x hc.1 hcx hx.2]
    have hQx : Q c - qMax * (2 * δ / uMin) ≤ Q x := by
      have := hlip c x hc.1 hcx hx.2
      nlinarith [mul_le_mul_of_nonneg_left hxc hqMax]
    have hPx : Q x ≤ P (β c) := (hQa (upperImplied_mem_Icc β (β c)) hx
      (upperImplied_le_impliedType_add hm hcont hδ (β c))).trans (hP (β c)).1
    have hQx0 := hD.Q_nonneg hx
    have hmβc := sub_nonneg.2 (hmβ c hc)
    calc E₀ - κ * δ * Q 0 - 2 * δ * κ * qMax * (βs c - m c) / uMin
        = κ * (βs c - m c) * (Q c - qMax * (2 * δ / uMin)) - κ * δ * Q 0 := by
          rw [hE₀]; field_simp; ring
      _ ≤ κ * (βs c - m c) * Q x - κ * δ * Q x := by
          gcongr
          exact hQ0 x hx
      _ ≤ κ * (β c - m c) * Q x := by nlinarith [mul_nonneg hκ.le hQx0]
      _ ≤ κ * (β c - m c) * P (β c) := mul_le_mul_of_nonneg_left hPx (mul_nonneg hκ.le hmβc)
  have : 2 * δ * κ * Q 0 = κ * δ * Q 0 + κ * δ * Q 0 := by ring
  linarith

/-! ### Allocation games: convergence of outcomes -/

end AllocationData

/-! ### First-price auctions: explicit constant and rate -/

end OptimizationDynamics.Game.MobiusPricing
