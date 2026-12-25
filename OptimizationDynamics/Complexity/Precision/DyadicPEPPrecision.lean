/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricBellman
public import OptimizationDynamics.Complexity.Precision.DyadicBracket

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring.RingNF

/-!
# Exact denominator exponent and minimum ordinary precision for geometric PEP intervals

We prove two representation results for the bilateral-geometric exact value `G_T`
(`Geometric.upperAfter`) and its analytic lower bound `L_T = T/2 - C_{T mod 2}`:

1. **Exact reduced denominator (L-48)**: For `T = 3q + 3 + j` (`j < 3`), the reduced
   denominator of `G_T` is exactly `2^e` with `e = q + 3` for `j = 0` and `e = q + 2`
   for `j ∈ {1, 2}`. In particular its binary bit length is `e + 1 = Θ(T)`. We also
   record the root three-step recurrence `G_{T+3} = G_T / 2 + (T + 5 - T % 2) / 4`.

2. **Minimum ordinary-precision rule (L-50)**: Enclosing `[L_T, G_T]` in an ordinary
   dyadic interval `[a / 2^p, b / 2^p]` of width at most `2^(-k)` is feasible iff
   `k ≤ q` (for `j ∈ {0, 1}`) or `k ≤ q + 1` (for `j = 2`). For every feasible request,
   the minimum fractional grid precision is `p = k` or `p = k + 1`, with the extra bit
   needed precisely when
   `(k = 0 ∧ T ∈ {3, 5, 7}) ∨ (1 ≤ k ∧ ((j = 1 ∧ k = q) ∨ (j = 2 ∧ k = q + 1)))`.
   At the minimum precision the tight floor/ceiling bracket has width exactly `2^(-k)`,
   and its endpoints/denominator have binary size `Θ(log T + k)`.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.DyadicPEP

open OptimizationDynamics.ScalarPerturbation
open OptimizationDynamics.Precision.DyadicBracket

/-- Lower center `L_{n+3} = (n+3)/2 - C_{(n+3) mod 2}` of the parity-limit interval. -/
def lowerCenter (n : ℕ) : ℚ :=
  ((n + 3 : ℕ) : ℚ) / 2 - if (n + 3) % 2 = 0 then 5 / 6 else 2 / 3

/-- Upper endpoint `U_{n+3} = G_{n+3}` of the parity-limit interval. -/
abbrev upperEndpoint (n : ℕ) : ℚ := Geometric.upperAfter n

/-- Integer numerator `c ∈ {4, 5}` in `L_T = (3T - c) / 6`. -/
def centerOffset (n : ℕ) : ℤ := if (n + 3) % 2 = 0 then 5 else 4

/-- Exact integer representation `L_{n+3} = (3(n+3) - c) / 6`. -/
theorem lowerCenter_eq_div_six (n : ℕ) :
    lowerCenter n = ((3 * (n + 3 : ℤ) - centerOffset n : ℤ) : ℚ) / 6 := by
  unfold lowerCenter centerOffset
  split_ifs <;> push_cast <;> ring

/-- Exact positive gap `U_{n+3} - L_{n+3} = d_j / 2^q`. -/
theorem gap_eq_coeff_div (n : ℕ) :
    upperEndpoint n - lowerCenter n =
      Geometric.coefficient (n % 3) / (2 : ℚ) ^ (n / 3) := by
  rw [upperEndpoint, Geometric.upperAfter_closed]
  unfold lowerCenter
  ring

/-- The gap is always strictly positive. -/
theorem lowerCenter_lt_upperEndpoint (n : ℕ) : lowerCenter n < upperEndpoint n := by
  have h : 0 < Geometric.coefficient (n % 3) := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with hj | hj | hj <;> norm_num [Geometric.coefficient, hj]
  have hd : 0 < (2 : ℚ) ^ (n / 3) := by positivity
  linarith [gap_eq_coeff_div n, div_pos h hd]

/-! ### L-48: Exact reduced denominator power `2^e` for `G_T` -/

/-- Exact exponent `e` such that `(G_{n+3}).den = 2^e`. -/
def geomDenomExp (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 + 3 else n / 3 + 2

/-- Three-round root recurrence for `G_T` (`docs/research/geometric_pep.md`). -/
theorem upperAfter_add_three (n : ℕ) :
    Geometric.upperAfter (n + 3) =
      Geometric.upperAfter n / 2 +
        (if (n + 3) % 2 = 0 then ((n + 3 : ℕ) : ℚ) + 5 else ((n + 3 : ℕ) : ℚ) + 4) / 4 := by
  rw [Geometric.upperAfter_eq_gap, Geometric.upperAfter_eq_gap, Geometric.gap_three]
  have hp : (n + 3 + 3) % 2 = if (n + 3) % 2 = 0 then 1 else 0 := by split_ifs <;> omega
  by_cases h : (n + 3) % 2 = 0
  · simp only [h, hp, ite_true, Nat.one_ne_zero, ite_false]
    push_cast; ring
  · simp only [h, hp, ite_false, ite_true]
    push_cast; ring

/-- Any rational equal to `m / 2^e` with odd integer `m` has reduced denominator `2^e`. -/
private theorem rat_den_eq_two_pow_of_odd {x : ℚ} {m : ℤ} {e : ℕ}
    (hx : x = (m : ℚ) / (2 : ℚ) ^ e) (hodd : Odd m) : x.den = 2 ^ e := by
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
  have hEqQ : (x.num : ℚ) * (2 : ℚ) ^ e = (m : ℚ) * (x.den : ℚ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = (m : ℚ) / (2 : ℚ) ^ e := by
      rw [Rat.num_div_den]; exact hx
    exact (div_eq_div_iff hden_pos.ne' hpow_pos.ne').mp h1
  have hEqZ : x.num * (2 ^ e : ℤ) = m * (x.den : ℤ) := by exact_mod_cast hEqQ
  have hEqN : x.num.natAbs * 2 ^ e = m.natAbs * x.den := by
    have := congrArg Int.natAbs hEqZ
    simpa [Int.natAbs_mul] using this
  have hcop1 : Nat.Coprime x.den x.num.natAbs := x.reduced.symm
  have hcop2 : Nat.Coprime (2 ^ e) m.natAbs := by
    have hm_odd : m.natAbs % 2 = 1 := by
      rcases hodd with ⟨k, rfl⟩; omega
    have h2 : Nat.Coprime 2 m.natAbs := by
      unfold Nat.Coprime
      have hd := Nat.gcd_dvd_left 2 m.natAbs
      have hm := Nat.gcd_dvd_right 2 m.natAbs
      have hpos : 0 < Nat.gcd 2 m.natAbs := Nat.gcd_pos_of_pos_left m.natAbs (by decide)
      have hle : Nat.gcd 2 m.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hd
      by_contra hne
      have h2eq : Nat.gcd 2 m.natAbs = 2 := by omega
      rw [h2eq] at hm
      omega
    exact h2.pow_left e
  have hdvd1 : x.den ∣ 2 ^ e := hcop1.dvd_of_dvd_mul_left ⟨m.natAbs, by linarith⟩
  have hdvd2 : 2 ^ e ∣ x.den := hcop2.dvd_of_dvd_mul_left ⟨x.num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

private theorem two_pow_mod_three (q : ℕ) :
    (2 : ℤ) ^ q % 3 = if q % 2 = 0 then 1 else 2 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [pow_succ]
    have h : (q + 1) % 2 = if q % 2 = 0 then 1 else 0 := by split_ifs <;> omega
    by_cases hq : q % 2 = 0
    · simp only [hq, h, ite_true, Nat.one_ne_zero, ite_false] at ih ⊢
      omega
    · simp only [hq, h, ite_false, ite_true] at ih ⊢
      omega

private theorem two_pow_even_int (t : ℕ) (ht : 1 ≤ t) : (2 : ℤ) ^ t % 2 = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm, pow_add, pow_one]
  omega

private theorem odd_of_three_mul_odd {a k : ℤ} (h : a = 3 * k) (ha : a % 2 = 1) : Odd k :=
  ⟨k / 2, by omega⟩

private theorem odd_add_even_mul_pow {t : ℤ} {c : ℕ} (hc : 1 ≤ c) {k : ℤ} (hk : Odd k) :
    Odd (t * (2 : ℤ) ^ c + k) := by
  rcases hk with ⟨s, rfl⟩
  have hev : (t * (2 : ℤ) ^ c) % 2 = 0 := by
    rw [Int.mul_emod, two_pow_even_int c hc]; simp
  exact ⟨(t * (2 : ℤ) ^ c) / 2 + s, by omega⟩

/-- Helper: verify `(n + 3)/2 - C + d / 2^q` has reduced denominator `2^e` via `3 ∣ (a - b*2^q)`. -/
private theorem upperAfter_den_case {n q e c : ℕ} {a b : ℤ}
    (hc : 1 ≤ c) (he : e = c + 1) (ha_odd : a % 2 = 1) (hb_even : b % 2 = 0)
    (hdiv : 3 ∣ a - b * (2 : ℤ) ^ q)
    (hval : Geometric.upperAfter n =
      ((n + 3 : ℤ) : ℚ) / 2 + ((a - b * (2 : ℤ) ^ q : ℤ) : ℚ) / (3 * (2 : ℚ) ^ e)) :
    (Geometric.upperAfter n).den = 2 ^ e := by
  obtain ⟨k, hk⟩ := hdiv
  have hodd_a : (a - b * (2 : ℤ) ^ q) % 2 = 1 := by
    rw [Int.sub_emod, Int.mul_emod, hb_even, ha_odd]; simp
  have hodd_k : Odd k := odd_of_three_mul_odd hk hodd_a
  let m : ℤ := (n + 3 : ℤ) * (2 : ℤ) ^ c + k
  have hm_odd : Odd m := odd_add_even_mul_pow hc hodd_k
  apply rat_den_eq_two_pow_of_odd (m := m) _ hm_odd
  rw [hval, hk]
  have he' : (2 : ℚ) ^ e = 2 * (2 : ℚ) ^ c := by rw [he, pow_succ']
  dsimp [m]; push_cast; rw [he']
  have hpos : (2 : ℚ) ^ c ≠ 0 := by positivity
  field_simp

/-- Exact reduced denominator power of `G_{n+3}`: `2^(q+3)` when `j=0`, `2^(q+2)` when `j=1,2`. -/
theorem upperAfter_den (n : ℕ) :
    (Geometric.upperAfter n).den = 2 ^ geomDenomExp n := by
  have hj : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hmod2 : (2 : ℤ) ^ (n / 3) % 3 = if (n / 3) % 2 = 0 then 1 else 2 :=
    two_pow_mod_three (n / 3)
  have hclosed := Geometric.upperAfter_closed n
  rcases hj with hj0 | hj1 | hj2
  · have hExp : geomDenomExp n = n / 3 + 3 := by simp [geomDenomExp, hj0]
    rw [hExp]
    by_cases hqp : (n / 3) % 2 = 0
    · have hTp : (n + 3) % 2 = 1 := by omega
      apply upperAfter_den_case (q := n / 3) (c := n / 3 + 2) (a := 13) (b := 16)
        (by omega) rfl (by decide) (by decide)
      · rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod, hmod2]
        simp [hqp]
      · rw [hclosed, hj0]
        simp only [hTp, Nat.one_ne_zero, ite_false, Geometric.coefficient, ite_true]
        push_cast; rw [pow_add (2 : ℚ) (n / 3) 3]; field_simp; ring
    · have hTp : (n + 3) % 2 = 0 := by omega
      apply upperAfter_den_case (q := n / 3) (c := n / 3 + 2) (a := 13) (b := 20)
        (by omega) rfl (by decide) (by decide)
      · rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod, hmod2]
        simp [hqp]
      · rw [hclosed, hj0]
        simp only [hTp, ite_true, Geometric.coefficient]
        push_cast; rw [pow_add (2 : ℚ) (n / 3) 3]; field_simp; ring
  · have hExp : geomDenomExp n = n / 3 + 2 := by simp [geomDenomExp, hj1]
    rw [hExp]
    by_cases hqp : (n / 3) % 2 = 0
    · have hTp : (n + 3) % 2 = 0 := by omega
      apply upperAfter_den_case (q := n / 3) (c := n / 3 + 1) (a := 7) (b := 10)
        (by omega) rfl (by decide) (by decide)
      · rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod, hmod2]
        simp [hqp]
      · rw [hclosed, hj1]
        simp only [hTp, ite_true, Geometric.coefficient, Nat.one_ne_zero, ite_false]
        push_cast; rw [pow_add (2 : ℚ) (n / 3) 2]; field_simp; ring
    · have hTp : (n + 3) % 2 = 1 := by omega
      apply upperAfter_den_case (q := n / 3) (c := n / 3 + 1) (a := 7) (b := 8)
        (by omega) rfl (by decide) (by decide)
      · rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod, hmod2]
        simp [hqp]
      · rw [hclosed, hj1]
        simp only [hTp, Nat.one_ne_zero, ite_false, Geometric.coefficient, ite_true]
        push_cast; rw [pow_add (2 : ℚ) (n / 3) 2]; field_simp; ring
  · have hExp : geomDenomExp n = n / 3 + 2 := by simp [geomDenomExp, hj2]
    rw [hExp]
    by_cases hqp : (n / 3) % 2 = 0
    · have hTp : (n + 3) % 2 = 1 := by omega
      apply upperAfter_den_case (q := n / 3) (c := n / 3 + 1) (a := 5) (b := 8)
        (by omega) rfl (by decide) (by decide)
      · rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod, hmod2]
        simp [hqp]
      · rw [hclosed, hj2]
        simp only [hTp, Nat.one_ne_zero, ite_false, Geometric.coefficient,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        push_cast; rw [pow_add (2 : ℚ) (n / 3) 2]; field_simp; ring
    · have hTp : (n + 3) % 2 = 0 := by omega
      apply upperAfter_den_case (q := n / 3) (c := n / 3 + 1) (a := 5) (b := 10)
        (by omega) rfl (by decide) (by decide)
      · rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod, hmod2]
        simp [hqp]
      · rw [hclosed, hj2]
        simp only [hTp, ite_true, Geometric.coefficient,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
        push_cast; rw [pow_add (2 : ℚ) (n / 3) 2]; field_simp; ring

/-- The exact binary bit length of the reduced denominator of `G_{n+3}` is `Θ(n)`. -/
theorem upperAfter_den_size (n : ℕ) :
    Nat.size (Geometric.upperAfter n).den = geomDenomExp n + 1 := by
  rw [upperAfter_den, Nat.size_pow]

/-- Explicit linear lower and upper bounds on the expanded denominator bit length. -/
theorem upperAfter_den_size_theta (n : ℕ) :
    n / 3 + 3 ≤ Nat.size (Geometric.upperAfter n).den ∧
      Nat.size (Geometric.upperAfter n).den ≤ n / 3 + 4 := by
  rw [upperAfter_den_size]
  unfold geomDenomExp
  split_ifs <;> omega

/-! ### L-50: Complete minimum ordinary-precision rule -/

/-- Feasibility condition for enclosing `[L_{n+3}, G_{n+3}]` within width `2^(-k)`. -/
def isFeasible (n k : ℕ) : Prop :=
  if n % 3 = 2 then k ≤ n / 3 + 1 else k ≤ n / 3

/-- Exact characterization of when the extra fractional bit `p = k + 1` is required. -/
def needsExtraBit (n k : ℕ) : Prop :=
  (k = 0 ∧ (n + 3 = 3 ∨ n + 3 = 5 ∨ n + 3 = 7)) ∨
    (1 ≤ k ∧ ((n % 3 = 1 ∧ k = n / 3) ∨ (n % 3 = 2 ∧ k = n / 3 + 1)))

instance (n k : ℕ) : Decidable (isFeasible n k) := by
  unfold isFeasible; infer_instance

instance (n k : ℕ) : Decidable (needsExtraBit n k) := by
  unfold needsExtraBit; infer_instance

/-- Selected minimum ordinary fractional grid precision. -/
def minPrecision (n k : ℕ) : ℕ := if needsExtraBit n k then k + 1 else k

/-- Predicate: grid precision `p` admits an ordinary dyadic bracket enclosing
`[L_{n+3}, G_{n+3}]` of width at most `2^(-k)`. -/
def validBracketAt (n k p : ℕ) : Prop :=
  ∃ a b : ℤ,
    (a : ℚ) / scale p ≤ lowerCenter n ∧
      upperEndpoint n ≤ (b : ℚ) / scale p ∧
      ((b - a : ℤ) : ℚ) / scale p ≤ 1 / scale k

/-- Feasibility holds iff the interval width `G_{n+3} - L_{n+3}` is at most `2^(-k)`. -/
theorem gap_le_inv_scale_iff (n k : ℕ) :
    upperEndpoint n - lowerCenter n ≤ 1 / scale k ↔ isFeasible n k := by
  rw [gap_eq_coeff_div]
  unfold scale isFeasible
  have hd : (0 : ℚ) < (2 : ℚ) ^ (n / 3) := by positivity
  have hk : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  rw [div_le_div_iff₀ hd hk, one_mul]
  set q := n / 3
  set j := n % 3
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with hj0 | hj1 | hj2
  · simp only [hj0, show (0 : ℕ) ≠ 2 by decide, ite_false, Geometric.coefficient, ite_true]
    constructor
    · intro h
      by_contra hn
      have hpow : (2 : ℚ) ^ (q + 1) ≤ (2 : ℚ) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q + 1 ≤ k)
      rw [pow_succ] at hpow
      linarith
    · intro h
      have hpow : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ q := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      linarith
  · simp only [hj1, show (1 : ℕ) ≠ 2 by decide, ite_false, Geometric.coefficient,
      Nat.one_ne_zero, ite_true]
    constructor
    · intro h
      by_contra hn
      have hpow : (2 : ℚ) ^ (q + 1) ≤ (2 : ℚ) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q + 1 ≤ k)
      rw [pow_succ] at hpow
      have hpos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
      nlinarith
    · intro h
      have hpow : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ q := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      have hpos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
      nlinarith
  · simp only [hj2, ite_true, Geometric.coefficient,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
    constructor
    · intro h
      by_contra hn
      have hpow : (2 : ℚ) ^ (q + 2) ≤ (2 : ℚ) ^ k := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q + 2 ≤ k)
      rw [pow_add] at hpow
      norm_num at hpow
      have hpos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
      nlinarith
    · intro h
      have hpow : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ (q + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [pow_succ] at hpow
      have hpos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
      nlinarith

/-- Fractional part of `2^k * L_{n+3}` for `k ≥ 1`: `2/3` if `T ≡ k (mod 2)`, `1/3` otherwise. -/
private theorem lowerCenter_scaled_frac {n k : ℕ} (hk : 1 ≤ k) :
    lowerCenter n * scale k - (⌊lowerCenter n * scale k⌋ : ℚ) =
      if (n + 3) % 2 = k % 2 then 2 / 3 else 1 / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, lowerCenter_eq_div_six, show scale (m + 1) = 2 * (2 : ℚ) ^ m by
    unfold scale; rw [pow_succ]; ring]
  have hmul : ((3 * (n + 3 : ℤ) - centerOffset n : ℤ) : ℚ) / 6 * (2 * (2 : ℚ) ^ m) =
      (((3 * (n + 3 : ℤ) - centerOffset n) * (2 : ℤ) ^ m : ℤ) : ℚ) / 3 := by
    push_cast; ring
  rw [hmul]
  set z : ℤ := (3 * (n + 3 : ℤ) - centerOffset n) * (2 : ℤ) ^ m
  have hf : ⌊(z : ℚ) / 3⌋ = z / 3 := by simpa using Int.floor_div_natCast (z : ℚ) 3
  rw [hf]
  have he : ((z % 3 : ℤ) : ℚ) + 3 * ((z / 3 : ℤ) : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv z 3
  have hrem : (z : ℚ) / 3 - ((z / 3 : ℤ) : ℚ) = ((z % 3 : ℤ) : ℚ) / 3 := by linarith
  rw [hrem]
  have h2m := two_pow_mod_three m
  have hrem_eq : z % 3 = if (n + 3) % 2 = (m + 1) % 2 then 2 else 1 := by
    have hmul_mod : z % 3 = ((-centerOffset n) * ((2 : ℤ) ^ m % 3)) % 3 := by
      dsimp [z]
      rw [Int.mul_emod]
      have h3 : (3 * (n + 3 : ℤ) - centerOffset n) % 3 = (-centerOffset n) % 3 := by omega
      rw [h3, ← Int.mul_emod]
      conv_rhs => rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [hmul_mod, h2m]
    unfold centerOffset
    by_cases hT : (n + 3) % 2 = 0 <;> by_cases hmp : m % 2 = 0
    · have h1 : (m + 1) % 2 = 1 := by omega
      simp [hT, hmp, h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      have hmp1 : m % 2 = 1 := by omega
      simp [hT, hmp1, h1]
    · have h1 : (m + 1) % 2 = 1 := by omega
      have hT1 : (n + 3) % 2 = 1 := by omega
      simp [hT1, hmp, h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      have hT1 : (n + 3) % 2 = 1 := by omega
      have hmp1 : m % 2 = 1 := by omega
      simp [hT1, hmp1, h1]
  rw [hrem_eq]
  split_ifs <;> norm_num

/-- Fractional part of `L_{n+3}` (at `k = 0`): `1/6` if `T` even, `5/6` if `T` odd. -/
private theorem lowerCenter_frac (n : ℕ) :
    lowerCenter n - (⌊lowerCenter n⌋ : ℚ) =
      if (n + 3) % 2 = 0 then 1 / 6 else 5 / 6 := by
  rw [lowerCenter_eq_div_six]
  set z : ℤ := 3 * (n + 3 : ℤ) - centerOffset n
  have hf : ⌊(z : ℚ) / 6⌋ = z / 6 := by simpa using Int.floor_div_natCast (z : ℚ) 6
  rw [hf]
  have he : ((z % 6 : ℤ) : ℚ) + 6 * ((z / 6 : ℤ) : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv z 6
  have hrem : (z : ℚ) / 6 - ((z / 6 : ℤ) : ℚ) = ((z % 6 : ℤ) : ℚ) / 6 := by linarith
  rw [hrem]
  dsimp [z, centerOffset]
  split_ifs with hT
  · have : (3 * (n + 3 : ℤ) - 5) % 6 = 1 := by omega
    rw [this]; norm_num
  · have : (3 * (n + 3 : ℤ) - 4) % 6 = 5 := by omega
    rw [this]; norm_num

/-- A one-cell bracket at grid `p` exists iff `frac(L * 2^p) + (U - L) * 2^p ≤ 1`. -/
private theorem one_cell_iff (x y : ℚ) (hxy : x < y) (p : ℕ) :
    ⌈y * scale p⌉ - ⌊x * scale p⌋ = 1 ↔
      (x * scale p - (⌊x * scale p⌋ : ℚ)) + (y - x) * scale p ≤ 1 := by
  have hlt : ⌊x * scale p⌋ < ⌈y * scale p⌉ :=
    endpoints_lt hxy (contains x y p).1 (contains x y p).2
  constructor
  · intro h
    have hceil : ⌈y * scale p⌉ = ⌊x * scale p⌋ + 1 := by omega
    have hy : y * scale p ≤ (⌈y * scale p⌉ : ℚ) := Int.le_ceil _
    rw [hceil] at hy
    push_cast at hy
    linarith
  · intro h
    have hy : y * scale p ≤ ((⌊x * scale p⌋ + 1 : ℤ) : ℚ) := by push_cast; linarith
    have hc : ⌈y * scale p⌉ ≤ ⌊x * scale p⌋ + 1 := Int.ceil_le.mpr hy
    omega

/-- At grid `k`, the tight bracket fits in one cell (width `2^(-k)`) iff `¬ needsExtraBit n k`. -/
theorem tight_width_k_iff {n k : ℕ} (hfeas : isFeasible n k) :
    ⌈upperEndpoint n * scale k⌉ - ⌊lowerCenter n * scale k⌋ = 1 ↔ ¬ needsExtraBit n k := by
  rw [one_cell_iff (lowerCenter n) (upperEndpoint n) (lowerCenter_lt_upperEndpoint n) k,
    gap_eq_coeff_div]
  set q := n / 3
  set j := n % 3
  have hn : 3 * q + j = n := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hfeas' : if j = 2 then k ≤ q + 1 else k ≤ q := hfeas
  cases k with
  | zero =>
    have h1 : lowerCenter n * scale 0 - (⌊lowerCenter n * scale 0⌋ : ℚ) =
        if (n + 3) % 2 = 0 then 1 / 6 else 5 / 6 := by
      simpa [scale] using lowerCenter_frac n
    rw [h1]
    simp only [scale, pow_zero, mul_one, needsExtraBit, true_and,
      show ¬ (1 : ℕ) ≤ 0 by decide, false_and, or_false]
    have hpow_ge : ∀ t : ℕ, 2 ≤ t → (4 : ℚ) ≤ (2 : ℚ) ^ t := fun t ht ↦ by
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
      exact_mod_cast this
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
    by_cases hT : (n + 3) % 2 = 0
    · rw [ite_eq_left hT]
      have hne : ¬ (n + 3 = 3 ∨ n + 3 = 5 ∨ n + 3 = 7) := by omega
      have hq1 : (1 : ℚ) ≤ (2 : ℚ) ^ q := by exact_mod_cast Nat.one_le_two_pow
      have hcle : Geometric.coefficient j ≤ 7 / 12 := by
        rcases hj with h | h | h <;> simp [Geometric.coefficient, h] <;> norm_num
      have hdiv : Geometric.coefficient j / (2 : ℚ) ^ q ≤ 7 / 12 :=
        (div_le_iff₀ hpow_pos).mpr (by nlinarith)
      exact ⟨fun _ ↦ hne, fun _ ↦ by linarith⟩
    · rw [ite_eq_right hT]
      rcases hj with hj0 | hj1 | hj2
      · rw [hj0]; norm_num [Geometric.coefficient]
        by_cases hq0 : q = 0
        · rw [hq0, show n = 0 by omega]; norm_num
        · have hq2 : 2 ≤ q := by omega
          have hne : ¬ n = 0 ∧ ¬ n = 2 ∧ ¬ n = 4 := by omega
          have h4 := hpow_ge q hq2
          exact ⟨fun _ ↦ hne, fun _ ↦ by
            have hd : (13 / 24 : ℚ) / (2 : ℚ) ^ q ≤ 1 / 6 :=
              (div_le_iff₀ hpow_pos).mpr (by linarith)
            linarith⟩
      · rw [hj1]; norm_num [Geometric.coefficient]
        by_cases hq1 : q = 1
        · rw [hq1, show n = 4 by omega]; norm_num
        · have hq3 : 3 ≤ q := by omega
          have hne : ¬ n = 0 ∧ ¬ n = 2 ∧ ¬ n = 4 := by omega
          have h4 := hpow_ge q (by omega)
          exact ⟨fun _ ↦ hne, fun _ ↦ by
            have hd : (7 / 12 : ℚ) / (2 : ℚ) ^ q ≤ 1 / 6 :=
              (div_le_iff₀ hpow_pos).mpr (by linarith)
            linarith⟩
      · rw [hj2]; norm_num [Geometric.coefficient]
        by_cases hq0 : q = 0
        · rw [hq0, show n = 2 by omega]; norm_num
        · have hq2 : 2 ≤ q := by omega
          have hne : ¬ n = 0 ∧ ¬ n = 2 ∧ ¬ n = 4 := by omega
          have h4 := hpow_ge q hq2
          exact ⟨fun _ ↦ hne, fun _ ↦ by
            have hd : (5 / 12 : ℚ) / (2 : ℚ) ^ q ≤ 1 / 6 :=
              (div_le_iff₀ hpow_pos).mpr (by linarith)
            linarith⟩
  | succ m =>
    set k := m + 1
    have hk : 1 ≤ k := by omega
    rw [lowerCenter_scaled_frac hk]
    have hneed : needsExtraBit n k ↔
        (n % 3 = 1 ∧ k = n / 3) ∨ (n % 3 = 2 ∧ k = n / 3 + 1) := by
      unfold needsExtraBit
      simp [show k ≠ 0 by omega, hk]
    rw [hneed]
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
    have hscale_div : Geometric.coefficient j / (2 : ℚ) ^ q * scale k =
        Geometric.coefficient j * (2 : ℚ) ^ k / (2 : ℚ) ^ q := by
      unfold scale; ring
    rw [hscale_div]
    rcases hj with hj0 | hj1 | hj2
    · have hj0' : n % 3 = 0 := hj0
      have hfeas0 : k ≤ q := by rw [hj0] at hfeas'; simpa using hfeas'
      have hne : ¬ ((n % 3 = 1 ∧ k = n / 3) ∨ (n % 3 = 2 ∧ k = n / 3 + 1)) := by omega
      rw [hj0, show Geometric.coefficient 0 = 13 / 24 by norm_num [Geometric.coefficient]]
      refine ⟨fun _ ↦ hne, fun _ ↦ ?_⟩
      by_cases hqk : q = k
      · have hpar_ne : (n + 3) % 2 ≠ k % 2 := by omega
        rw [ite_eq_right hpar_ne, hqk]
        have hposk : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp; norm_num
      · have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ q := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ q)
        rw [pow_succ] at hpow
        have hposk : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
        have hg : (13 / 24 : ℚ) * (2 : ℚ) ^ k / (2 : ℚ) ^ q ≤ 1 / 3 := by
          rw [div_le_iff₀ hpow_pos]; linarith
        split_ifs <;> linarith
    · have hj1' : n % 3 = 1 := hj1
      have hfeas1 : k ≤ q := by rw [hj1] at hfeas'; simpa using hfeas'
      rw [hj1, show Geometric.coefficient 1 = 7 / 12 by norm_num [Geometric.coefficient]]
      by_cases hqk : q = k
      · have hpar_eq : (n + 3) % 2 = k % 2 := by omega
        have heq_rhs : (n % 3 = 1 ∧ k = n / 3) ∨ (n % 3 = 2 ∧ k = n / 3 + 1) :=
          Or.inl ⟨hj1', hqk.symm⟩
        rw [ite_eq_left hpar_eq, hqk]
        refine ⟨fun h ↦ ?_, fun hn ↦ absurd heq_rhs hn⟩
        have hposk : (2 : ℚ) ^ k ≠ 0 := by positivity
        have hv : (7 / 12 : ℚ) * (2 : ℚ) ^ k / (2 : ℚ) ^ k = 7 / 12 := by field_simp
        rw [hv] at h; norm_num at h
      · have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ q := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ q)
        rw [pow_succ] at hpow
        have hposk : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
        have hg : (7 / 12 : ℚ) * (2 : ℚ) ^ k / (2 : ℚ) ^ q ≤ 1 / 3 := by
          rw [div_le_iff₀ hpow_pos]; linarith
        have hne_rhs : ¬ ((n % 3 = 1 ∧ k = n / 3) ∨ (n % 3 = 2 ∧ k = n / 3 + 1)) := by omega
        exact ⟨fun _ ↦ hne_rhs, fun _ ↦ by split_ifs <;> linarith⟩
    · have hj2' : n % 3 = 2 := hj2
      have hfeas2 : k ≤ q + 1 := by rw [hj2] at hfeas'; simpa using hfeas'
      rw [hj2, show Geometric.coefficient 2 = 5 / 12 by norm_num [Geometric.coefficient]]
      by_cases hqk : k = q + 1
      · have hpar_eq : (n + 3) % 2 = k % 2 := by omega
        rw [ite_eq_left hpar_eq, hqk]
        refine ⟨fun h ↦ ?_, fun hn ↦ absurd (Or.inr ⟨hj2', by omega⟩) hn⟩
        have hdiv : (5 / 12 : ℚ) * (2 : ℚ) ^ (q + 1) / (2 : ℚ) ^ q = 5 / 6 := by
          rw [pow_succ]; field_simp; ring
        rw [hdiv] at h; norm_num at h
      · have hne_rhs : ¬ ((n % 3 = 1 ∧ k = n / 3) ∨ (n % 3 = 2 ∧ k = n / 3 + 1)) := by omega
        refine ⟨fun _ ↦ hne_rhs, fun _ ↦ ?_⟩
        by_cases hqeq : q = k
        · have hpar_ne : (n + 3) % 2 ≠ k % 2 := by omega
          rw [ite_eq_right hpar_ne, hqeq]
          have hposk : (2 : ℚ) ^ k ≠ 0 := by positivity
          have hv : (5 / 12 : ℚ) * (2 : ℚ) ^ k / (2 : ℚ) ^ k = 5 / 12 := by field_simp
          rw [hv]; norm_num
        · have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ q := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ q)
          rw [pow_succ] at hpow
          have hposk : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
          have hg : (5 / 12 : ℚ) * (2 : ℚ) ^ k / (2 : ℚ) ^ q ≤ 1 / 3 := by
            rw [div_le_iff₀ hpow_pos]; linarith
          split_ifs <;> linarith

/-- Whenever `needsExtraBit n k` holds, the tight bracket at precision `k + 1` uses
exactly two grid cells (hence has width exactly `2^(-k)`). -/
theorem tight_width_k_succ_eq_two {n k : ℕ} (hextra : needsExtraBit n k) :
    ⌈upperEndpoint n * scale (k + 1)⌉ - ⌊lowerCenter n * scale (k + 1)⌋ = 2 := by
  have hsum_bounds :
      (1 : ℚ) < (lowerCenter n * scale (k + 1) - (⌊lowerCenter n * scale (k + 1)⌋ : ℚ)) +
        (upperEndpoint n - lowerCenter n) * scale (k + 1) ∧
      (lowerCenter n * scale (k + 1) - (⌊lowerCenter n * scale (k + 1)⌋ : ℚ)) +
        (upperEndpoint n - lowerCenter n) * scale (k + 1) ≤ 2 := by
    rw [lowerCenter_scaled_frac (by omega : 1 ≤ k + 1), gap_eq_coeff_div]
    rcases hextra with ⟨rfl, hT⟩ | ⟨_, ⟨hj1, hk⟩ | ⟨hj2, hk⟩⟩
    · rcases hT with h | h | h
      · have hn0 : n = 0 := by omega
        subst hn0; norm_num [Geometric.coefficient, scale]
      · have hn2 : n = 2 := by omega
        subst hn2; norm_num [Geometric.coefficient, scale]
      · have hn4 : n = 4 := by omega
        subst hn4; norm_num [Geometric.coefficient, scale]
    · have hpar : (n + 3) % 2 ≠ (k + 1) % 2 := by omega
      rw [ite_eq_right hpar, hj1, hk]
      simp only [Geometric.coefficient, Nat.one_ne_zero, ite_false, ite_true, scale, pow_succ]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (n / 3) := by positivity
      constructor <;> (field_simp; norm_num)
    · have hpar : (n + 3) % 2 ≠ (k + 1) % 2 := by omega
      rw [ite_eq_right hpar, hj2, hk]
      simp only [Geometric.coefficient, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ite_false, scale, pow_add]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (n / 3) := by positivity
      constructor <;> (field_simp; norm_num)
  have hnot1 : ¬ ⌈upperEndpoint n * scale (k + 1)⌉ - ⌊lowerCenter n * scale (k + 1)⌋ = 1 := by
    rw [one_cell_iff _ _ (lowerCenter_lt_upperEndpoint n)]
    linarith [hsum_bounds.1]
  have hpos : ⌊lowerCenter n * scale (k + 1)⌋ < ⌈upperEndpoint n * scale (k + 1)⌉ :=
    endpoints_lt (lowerCenter_lt_upperEndpoint n)
      (contains (lowerCenter n) (upperEndpoint n) (k + 1)).1
      (contains (lowerCenter n) (upperEndpoint n) (k + 1)).2
  have hy : upperEndpoint n * scale (k + 1) ≤
      ((⌊lowerCenter n * scale (k + 1)⌋ + 2 : ℤ) : ℚ) := by push_cast; linarith [hsum_bounds.2]
  have hc := Int.ceil_le.mpr hy
  omega

/-- Exact minimum ordinary-precision theorem (L-50): for every feasible `(n, k)`,
`minPrecision n k` is the least fractional grid precision admitting an enclosing
dyadic bracket of width at most `2^(-k)`, and the tight bracket achieves width
exactly `2^(-k)`. -/
theorem minPrecision_isLeast {n k : ℕ} (hfeas : isFeasible n k) :
    IsLeast { p : ℕ | validBracketAt n k p } (minPrecision n k) := by
  have hmem : validBracketAt n k (minPrecision n k) := by
    let p := minPrecision n k
    refine ⟨⌊lowerCenter n * scale p⌋, ⌈upperEndpoint n * scale p⌉,
      (contains (lowerCenter n) (upperEndpoint n) p).1,
      (contains (lowerCenter n) (upperEndpoint n) p).2, ?_⟩
    dsimp only [p]
    by_cases hex : needsExtraBit n k
    · have hp : minPrecision n k = k + 1 := by simp [minPrecision, hex]
      rw [hp, tight_width_k_succ_eq_two hex]
      unfold scale
      rw [pow_succ]
      push_cast
      have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
      field_simp
      exact le_rfl
    · have hp : minPrecision n k = k := by simp [minPrecision, hex]
      rw [hp, (tight_width_k_iff hfeas).mpr hex]
      push_cast
      exact le_rfl
  refine ⟨hmem, ?_⟩
  intro q ⟨a, b, ha, hb, hw⟩
  apply precision_minimum (lowerCenter_lt_upperEndpoint n)
    (by unfold minPrecision; split_ifs <;> simp)
    (fun hpk ↦ ?_) ha hb hw
  have hex : needsExtraBit n k := by
    by_contra hn
    simp [minPrecision, hn] at hpk
  have hne1 : ⌈upperEndpoint n * scale k⌉ - ⌊lowerCenter n * scale k⌋ ≠ 1 := by
    intro h1
    exact ((tight_width_k_iff hfeas).mp h1) hex
  have hpos : ⌊lowerCenter n * scale k⌋ < ⌈upperEndpoint n * scale k⌉ :=
    endpoints_lt (lowerCenter_lt_upperEndpoint n)
      (contains (lowerCenter n) (upperEndpoint n) k).1
      (contains (lowerCenter n) (upperEndpoint n) k).2
  omega

/-- Complete feasibility iff characterization across all ordinary dyadic grids `p`. -/
theorem exists_validBracket_iff (n k : ℕ) :
    (∃ p : ℕ, validBracketAt n k p) ↔ isFeasible n k := by
  constructor
  · rintro ⟨p, a, b, ha, hb, hw⟩
    apply (gap_le_inv_scale_iff n k).mp
    have hdiff : ((b - a : ℤ) : ℚ) / scale p = (b : ℚ) / scale p - (a : ℚ) / scale p := by
      push_cast; ring
    linarith
  · intro hfeas
    exact ⟨minPrecision n k, (minPrecision_isLeast hfeas).1⟩

/-- Exact tight width `2^(-k)` at the minimum precision. -/
theorem tight_width_exact {n k : ℕ} (hfeas : isFeasible n k) :
    let p := minPrecision n k
    ((⌈upperEndpoint n * scale p⌉ - ⌊lowerCenter n * scale p⌋ : ℤ) : ℚ) / scale p =
      1 / scale k := by
  intro p
  by_cases hex : needsExtraBit n k
  · have hp : p = k + 1 := by simp [p, minPrecision, hex]
    rw [hp, tight_width_k_succ_eq_two hex]
    simp only [scale, pow_succ, Int.cast_ofNat]
    field_simp
  · have hp : p = k := by simp [p, minPrecision, hex]
    rw [hp, (tight_width_k_iff hfeas).mpr hex]
    simp only [Int.cast_one]

/-- Actor-independent sparse upper-bound check specialized to `(L_{n+3}, G_{n+3})`
(reusing `DyadicBracket.sparse_upper_iff`). -/
theorem sparse_upper_check (n : ℕ) (b : ℤ) (p : ℕ) :
    upperEndpoint n ≤ (b : ℚ) / scale p ↔
      2 * (if n % 3 = 0 then (13 : ℚ) else if n % 3 = 1 then 7 else 5) * scale p ≤
        (6 * (b : ℚ) - ((3 * (n + 3 : ℤ) - centerOffset n : ℤ) : ℚ) * scale p) *
          scale (geomDenomExp n) := by
  have heq : upperEndpoint n =
      ((3 * (n + 3 : ℤ) - centerOffset n : ℤ) : ℚ) / 6 +
        (if n % 3 = 0 then (13 : ℚ) else if n % 3 = 1 then 7 else 5) /
          (3 * scale (geomDenomExp n)) := by
    have hg := gap_eq_coeff_div n
    rw [lowerCenter_eq_div_six] at hg
    have hc : Geometric.coefficient (n % 3) / (2 : ℚ) ^ (n / 3) =
        (if n % 3 = 0 then (13 : ℚ) else if n % 3 = 1 then 7 else 5) /
          (3 * scale (geomDenomExp n)) := by
      unfold Geometric.coefficient geomDenomExp scale
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with hj | hj | hj <;> simp only [hj, Nat.one_ne_zero,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_true, ite_false,
        pow_add] <;> norm_num <;> ring
    linarith
  rw [heq]
  exact sparse_upper_iff (3 * (n + 3 : ℤ) - centerOffset n) b _ p (geomDenomExp n)

/-- Ordinary approximate endpoints require `Θ(log T + k)` binary bits (versus `Θ(T)` for
the expanded exact denominator in `upperAfter_den_size_theta`). -/
theorem approximate_endpoint_size_theta {n k : ℕ} (_hfeas : isFeasible n k) :
    let p := minPrecision n k
    let l := ⌊lowerCenter n * scale p⌋
    k + 1 ≤ Nat.size (2 ^ p) ∧
      Nat.size (2 ^ p) ≤ k + 2 ∧
      l.natAbs < (n + 3) * 2 ^ p ∧
      Nat.size l.natAbs ≤ Nat.size (n + 3) + k + 1 := by
  intro p l
  have hp_lo : k ≤ p := by unfold p minPrecision; split_ifs <;> omega
  have hp_hi : p ≤ k + 1 := by unfold p minPrecision; split_ifs <;> omega
  have hpos : (0 : ℚ) ≤ lowerCenter n := by
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
    unfold lowerCenter; split_ifs <;> push_cast <;> linarith
  have hl_nonneg : 0 ≤ l := Int.floor_nonneg.mpr (mul_nonneg hpos (scale_pos p).le)
  have hhalf : lowerCenter n ≤ ((n + 3 : ℕ) : ℚ) / 2 := by
    unfold lowerCenter; split_ifs <;> linarith
  refine ⟨by rw [Nat.size_pow]; omega, by rw [Nat.size_pow]; omega, ?_, ?_⟩
  · have hlt : lowerCenter n < ((n + 3 : ℕ) : ℚ) := by
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
      push_cast at hhalf ⊢; linarith
    have hfl : (l : ℚ) < ((n + 3) * 2 ^ p : ℕ) := by
      have h1 : (l : ℚ) ≤ lowerCenter n * scale p := Int.floor_le _
      have h2 : lowerCenter n * scale p < ((n + 3 : ℕ) : ℚ) * scale p :=
        mul_lt_mul_of_pos_right hlt (scale_pos p)
      simpa [scale] using h1.trans_lt h2
    have hflN : (l.natAbs : ℚ) < ((n + 3) * 2 ^ p : ℕ) := by
      have : (l.natAbs : ℤ) = l := Int.natAbs_of_nonneg hl_nonneg
      rw [← Int.cast_natCast, this]; exact hfl
    exact_mod_cast hflN
  · apply Nat.size_le.mpr
    have hfl : (l : ℚ) ≤ ((n + 3 : ℕ) : ℚ) * (2 : ℚ) ^ (p - 1) := by
      have h1 : (l : ℚ) ≤ lowerCenter n * scale p := Int.floor_le _
      have h2 : lowerCenter n * scale p ≤ ((n + 3 : ℕ) : ℚ) / 2 * scale p :=
        mul_le_mul_of_nonneg_right hhalf (scale_pos p).le
      have h12 := h1.trans h2
      cases hp : p with
      | zero =>
        rw [hp] at h12
        simp only [scale, pow_zero, mul_one, Nat.zero_sub] at h12 ⊢
        have hn0 : (0 : ℚ) ≤ ((n + 3 : ℕ) : ℚ) := by positivity
        exact h12.trans (by linarith)
      | succ m =>
        rw [hp] at h12
        have heq : ((n + 3 : ℕ) : ℚ) / 2 * scale (m + 1) =
            ((n + 3 : ℕ) : ℚ) * (2 : ℚ) ^ m := by
          unfold scale; rw [pow_succ]; ring
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        exact h12.trans_eq heq
    have hflN : l.natAbs ≤ (n + 3) * 2 ^ (p - 1) := by
      have hcast : (l.natAbs : ℚ) = (l : ℚ) := by
        have hz : (l.natAbs : ℤ) = l := Int.natAbs_of_nonneg hl_nonneg
        rw [← Int.cast_natCast, hz]
      have hq : (l.natAbs : ℚ) ≤ (((n + 3) * 2 ^ (p - 1) : ℕ) : ℚ) := by
        rw [hcast]
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hfl
      exact_mod_cast hq
    have hsize_T : n + 3 < 2 ^ Nat.size (n + 3) := Nat.size_le.mp le_rfl
    have hpow_le : 2 ^ (p - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    calc
      l.natAbs ≤ (n + 3) * 2 ^ (p - 1) := hflN
      _ < 2 ^ Nat.size (n + 3) * 2 ^ k :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow_le)
          (Nat.mul_lt_mul_of_pos_right hsize_T (by positivity))
      _ = 2 ^ (Nat.size (n + 3) + k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (Nat.size (n + 3) + k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end OptimizationDynamics.Precision.DyadicPEP
