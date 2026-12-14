/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Discrete stationary states of slope-clamped transport–damping

A terminal value determines the stationary profile by backward recursion.
The equation below the cap and the saturation condition at the cap
are the discrete counterparts of the two stationary regimes.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

/-- The stationary value of the slope-clamped equation at one node. `a` is the transport
coefficient, `d` is the damping weight of the cell, `s` is the next value, `m` is the anchor,
`ℓ` is the slope floor and `C` is the cap. -/
noncomputable def flooredStationaryValue (a d s m ℓ C : ℝ) : ℝ :=
  max ((a * s + d * m) / (a + d)) (min (m + ℓ * a) C)

/-- The stationary profile whose terminal value is the anchor at the last grid node. -/
noncomputable def flooredGridRest (N : ℕ) (A Δ μ : ℕ → ℝ) (ℓ : ℝ) (k : ℕ) : ℝ :=
  if k < N then flooredStationaryValue (A k) (Δ k) (flooredGridRest N A Δ μ ℓ (k + 1))
    (μ k) ℓ (μ N)
  else μ N
termination_by N - k

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ : ℝ}

/-- The backward recursion below the terminal node. -/
theorem flooredGridRest_of_lt {k : ℕ} (hk : k < N) :
    flooredGridRest N A Δ μ ℓ k =
      flooredStationaryValue (A k) (Δ k) (flooredGridRest N A Δ μ ℓ (k + 1)) (μ k) ℓ (μ N) := by
  rw [flooredGridRest, ite_eq_left hk]

/-- From the last grid node onward the profile takes the terminal anchor value. -/
theorem flooredGridRest_of_ge {k : ℕ} (hk : N ≤ k) : flooredGridRest N A Δ μ ℓ k = μ N := by
  rw [flooredGridRest, ite_eq_right (not_lt.2 hk)]

/-- Scalar form of the rest-point formula: it lies below the cap. -/
theorem flooredStationaryValue_le_cap {a d ℓ s m C : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hs : s ≤ C)
    (hm : m ≤ C) : flooredStationaryValue a d s m ℓ C ≤ C := by
  unfold flooredStationaryValue
  refine max_le ?_ (min_le_right _ _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left hm hd.le]

/-- Scalar form of the rest identity below the cap. -/
theorem flooredStationaryValue_equation_of_lt_cap {a d ℓ s m C r : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hr : r = flooredStationaryValue a d s m ℓ C) (hlt : r < C) :
    a * max (s - r) (ℓ * d) = d * (r - m) ∧ ℓ * a ≤ r - m := by
  unfold flooredStationaryValue at hr
  have hpos : 0 < a + d := by linarith
  have hmin : min (m + ℓ * a) C = m + ℓ * a := by
    rcases le_total (m + ℓ * a) C with h1 | h1
    · exact min_eq_left h1
    · exfalso
      have : C ≤ r := by rw [hr, min_eq_right h1]; exact le_max_right _ _
      linarith
  rw [hmin] at hr
  have hb2 : m + ℓ * a ≤ r := by rw [hr]; exact le_max_right _ _
  refine ⟨?_, by linarith⟩
  rw [mul_max_of_nonneg _ _ ha]
  rcases le_total ((a * s + d * m) / (a + d)) (m + ℓ * a) with hc | hc
  · rw [max_eq_right hc] at hr
    rw [div_le_iff₀ hpos] at hc
    rw [max_eq_right]
    · rw [hr]; ring
    · rw [hr]; nlinarith
  · rw [max_eq_left hc] at hr
    have h1 : r * (a + d) = a * s + d * m := by rw [hr]; field_simp
    have h2 : a * (s - r) = d * (r - m) := by linear_combination -h1
    rw [max_eq_left, h2]
    rw [h2]
    have h3 : d * (ℓ * a) ≤ d * (r - m) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    linarith

/-- Scalar form: at the cap, the floor target lies above the cap. -/
theorem flooredStationaryValue_saturates {a d ℓ s m C r : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hℓ : 0 ≤ ℓ)
    (hs : s ≤ C) (hr : r = flooredStationaryValue a d s m ℓ C) (heq : r = C) :
    C - m ≤ ℓ * a := by
  unfold flooredStationaryValue at hr
  by_contra hcon
  have hcon' : ℓ * a < C - m := not_le.mp hcon
  have hpos : 0 < a + d := by linarith
  have hb2 : m + ℓ * a < C := by linarith
  rw [min_eq_left hb2.le] at hr
  have hb1 : C ≤ (a * s + d * m) / (a + d) := by
    rcases le_total ((a * s + d * m) / (a + d)) (m + ℓ * a) with hc | hc
    · rw [max_eq_right hc] at hr; linarith
    · rw [max_eq_left hc] at hr; linarith
  rw [le_div_iff₀ hpos] at hb1
  have h1 : 0 ≤ ℓ * a := mul_nonneg hℓ ha
  have h2 : 0 < d * (C - m) := mul_pos hd (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hs ha]

/-- The floored stationary profile stays between the node's anchor and the cap. -/
theorem flooredGridRest_bounds (hA : ∀ k < N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k ≤ N, μ k ≤ μ N) (hℓ : 0 ≤ ℓ) {k : ℕ} (hk : k ≤ N) :
    μ k ≤ flooredGridRest N A Δ μ ℓ k ∧ flooredGridRest N A Δ μ ℓ k ≤ μ N := by
  refine Nat.decreasingInduction (motive := fun i _ ↦
    μ i ≤ flooredGridRest N A Δ μ ℓ i ∧ flooredGridRest N A Δ μ ℓ i ≤ μ N) ?_ ?_ hk
  · intro k hk ih
    rw [flooredGridRest_of_lt hk]
    exact ⟨le_max_of_le_right
      (le_min (le_add_of_nonneg_right (mul_nonneg hℓ (hA k hk))) (hμ k hk.le)),
      flooredStationaryValue_le_cap (hA k hk) (hΔ k hk) ih.2 (hμ k hk.le)⟩
  · simp [flooredGridRest_of_ge (le_refl N)]

/-- The floored stationary profile satisfies the discrete equation at each unsaturated node.
This is the stationary equation of [bichler2026], where the update uses the same slope floor. -/
@[cite bichler2026 "Theorem 3(a), stationary equation below the cap"]
theorem flooredGridRest_equation_of_lt_cap (hA : ∀ k < N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    {k : ℕ} (hk : k < N) (hlt : flooredGridRest N A Δ μ ℓ k < μ N) :
    A k * max (flooredGridRest N A Δ μ ℓ (k + 1) - flooredGridRest N A Δ μ ℓ k) (ℓ * Δ k)
        = Δ k * (flooredGridRest N A Δ μ ℓ k - μ k) ∧
      ℓ * A k ≤ flooredGridRest N A Δ μ ℓ k - μ k :=
  flooredStationaryValue_equation_of_lt_cap (hA k hk) (hΔ k hk) (flooredGridRest_of_lt hk) hlt

/-- If a stationary node is at the cap, its slope floor can sustain the entire markup. -/
theorem flooredGridRest_cap_gap_le (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k ≤ N, μ k ≤ μ N) (hℓ : 0 ≤ ℓ) {k : ℕ} (hk : k ≤ N)
    (heq : flooredGridRest N A Δ μ ℓ k = μ N) : μ N - μ k ≤ ℓ * A k := by
  rcases hk.lt_or_eq with hk | rfl
  · exact flooredStationaryValue_saturates (hA k hk.le) (hΔ k hk) hℓ
      (flooredGridRest_bounds (fun i hi ↦ hA i hi.le) hΔ hμ hℓ hk).2
      (flooredGridRest_of_lt hk) heq
  · rw [sub_self]
    exact mul_nonneg hℓ (hA _ le_rfl)

end OptimizationDynamics.TransportDamping
