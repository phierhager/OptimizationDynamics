/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Data.Rat.Floor

/-!
# Ordinary dyadic interval certificates

Classical floor and ceiling characterize the narrowest interval on a fixed
binary grid. A strict interval of width at most `2^-k` requires at least `k`
fractional grid bits. These are encoding-specific statements, not bounds on
symbolic or floating-exponent representations.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.DyadicBracket

/-- Fractional-bit scale for an ordinary fixed binary grid. -/
def scale (p : ℕ) : ℚ := (2 : ℚ) ^ p

theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity

/-- Integer grid points below a rational are bounded by its floor. -/
theorem lower_le_floor {x : ℚ} {a : ℤ} {p : ℕ}
    (h : (a : ℚ) / scale p ≤ x) : a ≤ ⌊x * scale p⌋ := by
  apply Int.le_floor.mpr
  exact (div_le_iff₀ (scale_pos p)).mp h

/-- Integer grid points above a rational dominate its ceiling. -/
theorem ceil_le_upper {y : ℚ} {b : ℤ} {p : ℕ}
    (h : y ≤ (b : ℚ) / scale p) : ⌈y * scale p⌉ ≤ b := by
  apply Int.ceil_le.mpr
  exact (le_div_iff₀ (scale_pos p)).mp h

/-- The tight floor/ceiling bracket has the smallest integer width on its grid. -/
theorem width_minimum {x y : ℚ} {a b : ℤ} {p : ℕ}
    (ha : (a : ℚ) / scale p ≤ x) (hb : y ≤ (b : ℚ) / scale p) :
    ⌈y * scale p⌉ - ⌊x * scale p⌋ ≤ b - a := by
  have hl := lower_le_floor ha
  have hu := ceil_le_upper hb
  omega

/-- Tight endpoints contain the input interval without an approximation premise. -/
theorem contains (x y : ℚ) (p : ℕ) :
    (⌊x * scale p⌋ : ℚ) / scale p ≤ x ∧
      y ≤ (⌈y * scale p⌉ : ℚ) / scale p := by
  constructor
  · exact (div_le_iff₀ (scale_pos p)).mpr (Int.floor_le _)
  · exact (le_div_iff₀ (scale_pos p)).mpr (Int.le_ceil _)

/-- A positive interval forces two distinct integer endpoints. -/
theorem endpoints_lt {x y : ℚ} {a b : ℤ} {p : ℕ} (hxy : x < y)
    (ha : (a : ℚ) / scale p ≤ x) (hb : y ≤ (b : ℚ) / scale p) : a < b := by
  have h : (a : ℚ) / scale p < (b : ℚ) / scale p := lt_of_le_of_lt ha (hxy.trans_le hb)
  have h' : (a : ℚ) < (b : ℚ) := (div_lt_div_iff_of_pos_right (scale_pos p)).mp h
  exact_mod_cast h'

/-- No grid coarser than `k` can contain a strict interval within width `2^-k`. -/
theorem accuracy_requires_precision {x y : ℚ} {a b : ℤ} {p k : ℕ}
    (hxy : x < y) (ha : (a : ℚ) / scale p ≤ x) (hb : y ≤ (b : ℚ) / scale p)
    (hw : ((b - a : ℤ) : ℚ) / scale p ≤ 1 / scale k) : k ≤ p := by
  have hab : (1 : ℚ) ≤ ((b - a : ℤ) : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ b - a by have := endpoints_lt hxy ha hb; omega)
  have hscale : scale k ≤ scale p := by
    have h := (div_le_div_iff₀ (scale_pos p) (scale_pos k)).mp hw
    nlinarith [scale_pos k]
  by_contra hn
  have hp : p < k := by omega
  have hpow : (2 : ℚ) ^ p < (2 : ℚ) ^ k := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) hp)
  exact (not_lt_of_ge hscale) hpow

/-- When a `k+1` certificate is needed, rejection at grid `k` proves global
minimality: still coarser grids are already excluded by positive width. -/
theorem precision_minimum {x y : ℚ} {p k : ℕ} (hxy : x < y)
    (hp : p = k ∨ p = k + 1)
    (hcoarse : p = k + 1 → 1 < ⌈y * scale k⌉ - ⌊x * scale k⌋)
    {a b : ℤ} {q : ℕ} (ha : (a : ℚ) / scale q ≤ x)
    (hb : y ≤ (b : ℚ) / scale q)
    (hw : ((b - a : ℤ) : ℚ) / scale q ≤ 1 / scale k) : p ≤ q := by
  have hk := accuracy_requires_precision hxy ha hb hw
  rcases hp with rfl | rfl
  · exact hk
  · by_contra hn
    have hq : q = k := by omega
    subst q
    have hb' : (b - a : ℤ) ≤ 1 := by
      have h : ((b - a : ℤ) : ℚ) ≤ 1 :=
        (div_le_div_iff_of_pos_right (scale_pos k)).mp hw
      exact_mod_cast h
    have hmin := width_minimum ha hb
    have hfail := hcoarse rfl
    omega

/-- Denominator three gives a sharper floor error than the generic unit bound. -/
theorem third_floor_error (z : ℤ) :
    (z : ℚ) / 3 - (⌊(z : ℚ) / 3⌋ : ℚ) ≤ 2 / 3 := by
  have hf : ⌊(z : ℚ) / 3⌋ = z / 3 := by
    simpa using Int.floor_div_natCast (z : ℚ) 3
  rw [hf]
  have he : z % 3 + 3 * (z / 3) = z := Int.emod_add_mul_ediv z 3
  have hr : z % 3 ≤ 2 := by omega
  have heq : ((z % 3 : ℤ) : ℚ) + 3 * ((z / 3 : ℤ) : ℚ) = (z : ℚ) := by
    exact_mod_cast he
  have hrem : ((z % 3 : ℤ) : ℚ) ≤ 2 := by exact_mod_cast hr
  linarith

/-- A third-grid lower endpoint and a bounded gap fit into two grid cells. -/
theorem two_cells_of_third {x y : ℚ} {p : ℕ} (z : ℤ)
    (hx : x * scale p = (z : ℚ) / 3)
    (hgap : y - x ≤ 4 / (3 * scale p)) :
    ⌈y * scale p⌉ - ⌊x * scale p⌋ ≤ 2 := by
  have hf := third_floor_error z
  rw [← hx] at hf
  have hg : (y - x) * scale p ≤ 4 / 3 := by
    apply (le_div_iff₀ (scale_pos p)).mp
    convert hgap using 1; field_simp
  have hy : y * scale p ≤ (⌊x * scale p⌋ : ℚ) + 2 := by nlinarith
  have hc : ⌈y * scale p⌉ ≤ ⌊x * scale p⌋ + 2 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hy
  omega

/-- An exact upper grid point eliminates upper-rounding loss at a boundary. -/
theorem two_cells_of_integer_upper {x y : ℚ} {p : ℕ} (z : ℤ)
    (hy : y * scale p = z) (hgap : y - x ≤ 2 / scale p) :
    ⌈y * scale p⌉ - ⌊x * scale p⌋ ≤ 2 := by
  have hg : (y - x) * scale p ≤ 2 := (le_div_iff₀ (scale_pos p)).mp hgap
  have hl : z - 2 ≤ ⌊x * scale p⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  simpa only [hy, Int.ceil_intCast] using (show z - ⌊x * scale p⌋ ≤ 2 by omega)

/-- Clearing a sparse upper bound preserves an unevaluated large power.
This is the arithmetic condition used by the independent integer auditor. -/
theorem sparse_upper_iff (c b : ℤ) (a : ℚ) (p e : ℕ) :
    (c : ℚ) / 6 + a / (3 * scale e) ≤ (b : ℚ) / scale p ↔
      2 * a * scale p ≤ (6 * (b : ℚ) - (c : ℚ) * scale p) * scale e := by
  have hp := scale_pos p
  have he := scale_pos e
  have hEq : (c : ℚ) / 6 + a / (3 * scale e) - (b : ℚ) / scale p =
      (2 * a * scale p - (6 * (b : ℚ) - (c : ℚ) * scale p) * scale e) /
        (6 * scale e * scale p) := by
    field_simp
    ring
  rw [← sub_nonpos, hEq, div_le_iff₀ (by positivity), zero_mul]
  exact sub_nonpos

end OptimizationDynamics.Precision.DyadicBracket
