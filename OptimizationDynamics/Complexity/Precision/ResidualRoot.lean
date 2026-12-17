/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Residual certificates for scaled near-square roots

Classical remainder arithmetic verifies a scaled root without forming its
expanded square. A rational bracket gives a one-correction algorithm. The
bit envelope distinguishes literal output from avoidable intermediates; it
is not an unrestricted optimization or symbolic-representation lower bound.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.ResidualRoot

/-- Recentered integer-root certificate, with no square of the large endpoint. -/
@[main_result, folklore]
theorem residual_iff (r d t u : ℕ) :
    r * t + u = Nat.sqrt ((r * r + d) * (t * t)) ↔
      u * (2 * r * t + u) ≤ d * (t * t) ∧
        d * (t * t) < (u + 1) * (2 * r * t + u + 1) := by
  rw [Nat.eq_sqrt]
  constructor <;> intro h <;> rcases h with ⟨ha, hb⟩ <;> constructor <;> nlinarith

private theorem div_neighbors (a b : ℕ) (hb : 0 < b) (ha : a ≤ b * (b + 1)) :
    a / b ≤ a / (b + 1) + 1 := by
  have hup := Nat.mul_div_le a b
  have hlo := Nat.lt_mul_div_succ a (by omega : 0 < b + 1)
  by_contra hn
  have hbig : a / (b + 1) + 2 ≤ a / b := by omega
  have hmul := Nat.mul_le_mul_left b hbig
  have hlow := Nat.mul_div_le a (b + 1)
  nlinarith

private theorem residual_bracket (r d t u : ℕ) (hr : 0 < r) (ht : 0 < t)
    (hd : d ≤ 2 * r)
    (heq : r * t + u = Nat.sqrt ((r * r + d) * (t * t))) :
    d * t / (2 * r + 1) ≤ u ∧ u ≤ d * t / (2 * r) := by
  obtain ⟨hlo, hhi⟩ := (residual_iff r d t u).mp heq
  have hut : u < t := by
    by_contra hn
    have htu : t ≤ u := by omega
    have hsq := Nat.mul_self_le_mul_self htu
    have hlin := Nat.mul_le_mul_left (2 * r * t) htu
    have hdt := Nat.mul_le_mul_right (t * t) hd
    nlinarith
  constructor
  · have hdiv := Nat.mul_div_le (d * t) (2 * r + 1)
    by_contra hn
    have hbad : u + 1 ≤ d * t / (2 * r + 1) := by omega
    have hprod := Nat.mul_le_mul_right (2 * r + 1) hbad
    have hbase : (u + 1) * (2 * r + 1) ≤ d * t := by nlinarith
    have hscaled := Nat.mul_le_mul_right t hbase
    have hsmall := Nat.mul_le_mul_left (u + 1) (show u + 1 ≤ t by omega)
    nlinarith
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r)).mpr
    by_contra hn
    have hbad : d * t + 1 ≤ u * (2 * r) := by omega
    have hscaled := Nat.mul_le_mul_right t hbad
    nlinarith

private theorem candidate_product_lt (R r u : ℕ) (hR : 1 ≤ R) (hr' : r < 2 * R)
    (hu : u ≤ 1025) :
    u * (2 * r * (512 * R) + u) < 2 ^ 22 * R * R := by
  have hR2 : 1 ≤ R * R := by nlinarith
  have hscale := Nat.mul_lt_mul_of_pos_right hr' (by nlinarith : 0 < R)
  have hi : 2 * r * (512 * R) + u ≤ 3073 * R * R := by nlinarith
  have hprod := Nat.mul_le_mul hu hi
  norm_num at *
  nlinarith

private theorem correction_bound (R r d u : ℕ) (hR : 1 ≤ R) (hr : R ≤ r)
    (hd : d ≤ 4)
    (heq : r * (512 * R) + u = Nat.sqrt ((r * r + d) * ((512 * R) * (512 * R)))) :
    u ≤ 1024 := by
  obtain ⟨hl, _⟩ := (residual_iff r d (512 * R) u).mp heq
  have hd' := Nat.mul_le_mul_right ((512 * R) * (512 * R)) hd
  have hr' := Nat.mul_le_mul_right (512 * R) hr
  by_contra hn
  have hu : 1025 ≤ u := by omega
  have hu' := Nat.mul_le_mul_left (2 * r * (512 * R)) hu
  have hm := Nat.mul_le_mul_left (512 * R) hr'
  nlinarith

/-- A dyadic magnitude band has small residual comparisons but large literal
output and expanded radicand. This is a representation-specific resource
envelope from classical integer-root and binary-size inequalities. -/
@[main_result, folklore]
theorem near_square_bit_envelope (H r d u : ℕ) (hH : 9 ≤ H)
    (hr : 2 ^ H ≤ r) (hr' : r < 2 * 2 ^ H) (hd : d ≤ 4)
    (heq : r * (512 * 2 ^ H) + u =
      Nat.sqrt ((r * r + d) * ((512 * 2 ^ H) * (512 * 2 ^ H)))) :
    u ≤ 1024 ∧
      (∀ j ≤ 1025, Nat.size (j * (2 * r * (512 * 2 ^ H) + j)) ≤ 2 * H + 22) ∧
      2 * H + 10 ≤ Nat.size (r * (512 * 2 ^ H) + u) ∧
      4 * H + 19 ≤ Nat.size ((r * r + d) * ((512 * 2 ^ H) * (512 * 2 ^ H))) ∧
      d * (512 * 2 ^ H) / (2 * r) ≤
        d * (512 * 2 ^ H) / (2 * r + 1) + 1 := by
  have hR : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have hR512 : 512 ≤ 2 ^ H := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hH
  have hu := correction_bound (2 ^ H) r d u hR hr hd heq
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · intro j hj
    apply Nat.size_le.mpr
    have h := candidate_product_lt (2 ^ H) r j hR hr' hj
    convert h using 1
    rw [pow_add, Nat.mul_comm 2 H, pow_mul]
    norm_num
    ring
  · apply Nat.lt_size.mpr
    have hrr := Nat.mul_le_mul_right (2 ^ H) hr
    have hpow : 2 ^ (2 * H + 9) = 512 * (2 ^ H) * (2 ^ H) := by
      rw [pow_add, Nat.mul_comm 2 H, pow_mul]
      norm_num
      ring
    rw [hpow]
    nlinarith
  · apply Nat.succ_le_of_lt
    apply Nat.lt_size.mpr
    have hrr := Nat.mul_self_le_mul_self hr
    have hmul := Nat.mul_le_mul_right ((512 * 2 ^ H) * (512 * 2 ^ H)) hrr
    have hpow : 2 ^ (4 * H + 18) =
        (2 ^ H * 2 ^ H) * ((512 * 2 ^ H) * (512 * 2 ^ H)) := by
      rw [pow_add, Nat.mul_comm 4 H, pow_mul]
      norm_num
      ring
    change 2 ^ (4 * H + 18) ≤ _
    rw [hpow]
    nlinarith
  · apply div_neighbors
    · omega
    · have hd' := Nat.mul_le_mul_right (512 * 2 ^ H) hd
      have hr2 := Nat.mul_self_le_mul_self hr
      have hm := Nat.mul_le_mul_right (2 ^ H) hR512
      nlinarith

/-- One quotient estimate and at most one downward correction. -/
def correction (r d t : ℕ) : ℕ :=
  let a := d * t / (2 * r)
  if a * (2 * r * t + a) ≤ d * (t * t) then a else a - 1

/-- A rational bracket of width at most one makes one residual correction
exact. Wider brackets require a different algorithm or a root fallback. -/
@[main_result, folklore]
theorem single_correction (r d t : ℕ) (hr : 0 < r) (ht : 0 < t)
    (hd : d ≤ 2 * r) (hclose : d * t / (2 * r) ≤ d * t / (2 * r + 1) + 1) :
    r * t + correction r d t = Nat.sqrt ((r * r + d) * (t * t)) := by
  let n := Nat.sqrt ((r * r + d) * (t * t))
  have hbase : r * t ≤ n := by
    apply Nat.le_sqrt.mpr
    nlinarith
  let u := n - r * t
  have heq : r * t + u = Nat.sqrt ((r * r + d) * (t * t)) := by
    dsimp [u, n]
    omega
  obtain ⟨hl, hu⟩ := residual_bracket r d t u hr ht hd heq
  let a := d * t / (2 * r)
  have hneigh : a ≤ u + 1 := by dsimp [a]; omega
  dsimp [correction]
  split_ifs with h
  · have hsq : (r * t + a) * (r * t + a) ≤ (r * r + d) * (t * t) := by
      dsimp [a]
      nlinarith
    have hle := Nat.le_sqrt.mpr hsq
    omega
  · obtain ⟨hlo, _⟩ := (residual_iff r d t u).mp heq
    have hne : u ≠ a := by
      intro hbad
      apply h
      simpa [hbad, a] using hlo
    have hueq : u = a - 1 := by dsimp [a] at *; omega
    rw [← hueq]
    exact heq

end OptimizationDynamics.Precision.ResidualRoot
