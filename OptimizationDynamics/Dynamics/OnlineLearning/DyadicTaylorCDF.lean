/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Size

/-!
# Directed dyadic Taylor/squaring CDF enclosures and denominator obstruction

This module formalizes the two core theorems of `docs/research/dyadic_sampling.md`:

1. **Denominator bit-length lower bound (L-12).** For a dyadic argument `x = m / 2^p`
   with `m > 0` odd, `p ≥ 1`, `N ≥ 1`, the reduced denominator of the truncated
   exponential Taylor sum `S_N(x) = ∑_{k=0}^N x^k / k!` has 2-adic valuation
   exactly `p * N + v₂(N!)`. After `s` squarings and the sigmoid map `t ↦ t/(1+t)`,
   the reduced denominator of `S_N(x)^{2^s} / (1 + S_N(x)^{2^s})` has binary length
   at least `2^s * (p * N + v₂(N!)) + 1`.
2. **Directed dyadic Taylor/squaring error envelope (L-10).** For `0 ≤ x ≤ 1/2`,
   `N ≥ 1`, work unit `M = 2^w`, and `κ = 2^s`:
   - The truncated exponential remainder satisfies `exp x - S_N(x) ≤ x^N / (N + 1)!`.
   - Each directed term bound has error `< 2 / M`.
   - Outward-rounded squaring amplifies log-width by `2` plus `2 / M` per step.
   - Applying the `1/4` Lipschitz bound for `Real.sigmoid` and final endpoint
     rounding yields total CDF enclosure width at most
     `κ * x^N / (4 * (N + 1)!) + (κ * (N + 1) + 2) / 2^w`.
   - We also verify the parameter sufficiency `w = m + 20, N = 24, κ ≤ 64` for
     total depth-`m` width `< 2^{-m} / 64`, and the operand growth bound `u_s < 5^{2^s}`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.DyadicTaylorCDF

/-! ### L-12: Exact rational denominator 2-adic valuation and bit-length lower bound -/

/-- Truncated exponential Taylor sum `S_N(x) = ∑_{k=0}^N x^k / k!` over `ℚ`. -/
def taylorExpQ (N : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ range (N + 1), x ^ k / (k.factorial : ℚ)

/-- Common-denominator numerator of `S_N(m / 2^p)` over `2^{pN} * N!`. -/
def taylorNum (m p N : ℕ) : ℕ :=
  ∑ k ∈ range (N + 1), m ^ k * 2 ^ (p * (N - k)) * (N.factorial / k.factorial)

theorem taylorExpQ_eq_div (m p N : ℕ) :
    taylorExpQ N ((m : ℚ) / (2 : ℚ) ^ p) =
      (taylorNum m p N : ℚ) / ((2 : ℚ) ^ (p * N) * (N.factorial : ℚ)) := by
  unfold taylorExpQ taylorNum
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hdvd : k.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hkN
  have hfac : (N.factorial : ℚ) = ((N.factorial / k.factorial : ℕ) : ℚ) * (k.factorial : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hpow : (2 : ℚ) ^ (p * N) = (2 : ℚ) ^ (p * k) * (2 : ℚ) ^ (p * (N - k)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hkN]
  have hkf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2pk : (2 : ℚ) ^ (p * k) ≠ 0 := by positivity
  have h2pr : (2 : ℚ) ^ (p * (N - k)) ≠ 0 := by positivity
  have hNf : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  rw [div_pow, ← pow_mul, hpow, hfac]
  have hq_ne : ((N.factorial / k.factorial : ℕ) : ℚ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfac; exact hNf hfac
  field_simp [h2pk, h2pr, hkf, hq_ne]

/-- When `m` is odd and `p ≥ 1`, the common-denominator numerator of `S_N(m / 2^p)` is odd. -/
theorem taylorNum_odd {m p N : ℕ} (hm : Odd m) (hp : 1 ≤ p) : Odd (taylorNum m p N) := by
  unfold taylorNum
  rw [sum_range_succ]
  have hlast : m ^ N * 2 ^ (p * (N - N)) * (N.factorial / N.factorial) = m ^ N := by
    simp [Nat.div_self (Nat.factorial_pos N)]
  rw [hlast]
  have heven : Even (∑ k ∈ range N, m ^ k * 2 ^ (p * (N - k)) * (N.factorial / k.factorial)) := by
    apply Finset.even_sum
    intro k hk
    have hklt : k < N := mem_range.mp hk
    have hpos : 1 ≤ p * (N - k) := Nat.mul_pos hp (Nat.sub_pos_of_lt hklt)
    have h2 : 2 ∣ 2 ^ (p * (N - k)) := dvd_pow_self 2 (by omega)
    exact (even_iff_two_dvd.mpr h2).mul_left _ |>.mul_right _
  exact Even.add_odd heven (hm.pow)

theorem taylorExpQ_pos {m p N : ℕ} (hm : 0 < m) :
    0 < taylorExpQ N ((m : ℚ) / (2 : ℚ) ^ p) := by
  rw [taylorExpQ_eq_div]
  have hnum : 0 < taylorNum m p N := by
    unfold taylorNum
    have hle := single_le_sum (f := fun k ↦ m ^ k * 2 ^ (p * (N - k)) * (N.factorial / k.factorial))
      (fun k _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self N))
    have hNpos : 0 < m ^ N * 2 ^ (p * (N - N)) * (N.factorial / N.factorial) := by
      simp [Nat.div_self (Nat.factorial_pos N), Nat.pow_pos hm]
    exact lt_of_lt_of_le hNpos hle
  positivity

/-- **Exact 2-adic valuation of the reduced denominator of `S_N(m / 2^p)` (L-12).** -/
theorem padicValNat_taylorExpQ_den {m p N : ℕ} (hm : Odd m) (hp : 1 ≤ p) :
    padicValNat 2 (taylorExpQ N ((m : ℚ) / (2 : ℚ) ^ p)).den =
      p * N + padicValNat 2 N.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set q := taylorExpQ N ((m : ℚ) / (2 : ℚ) ^ p) with hq
  set num := taylorNum m p N with hnum
  set den := 2 ^ (p * N) * N.factorial with hden
  have hqeq : q = (num : ℚ) / (den : ℚ) := by
    simpa [q, num, den] using taylorExpQ_eq_div m p N
  have hqpos : 0 < q := by
    apply taylorExpQ_pos
    obtain ⟨t, ht⟩ := hm
    omega
  have hnum_odd : Odd num := taylorNum_odd hm hp
  have hnum_ne : num ≠ 0 := by obtain ⟨t, ht⟩ := hnum_odd; omega
  have hden_ne : den ≠ 0 := by dsimp [den]; positivity
  have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hqnum_nat_ne : q.num.toNat ≠ 0 := by omega
  have hqden_ne : q.den ≠ 0 := q.den_pos.ne'
  have hcross_q : (q.num : ℚ) * (den : ℚ) = (num : ℚ) * (q.den : ℚ) := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = (num : ℚ) / (den : ℚ) := by
      calc (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        _ = (num : ℚ) / (den : ℚ) := hqeq
    have hqden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hqden_ne
    have hden0 : (den : ℚ) ≠ 0 := by exact_mod_cast hden_ne
    exact (div_eq_div_iff hqden0 hden0).mp hnd
  have hcross : q.num.toNat * den = num * q.den := by
    have hcast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hqnum_pos.le
    have : ((q.num.toNat * den : ℕ) : ℚ) = ((num * q.den : ℕ) : ℚ) := by
      push_cast
      rw [show (q.num.toNat : ℚ) = (q.num : ℚ) by exact_mod_cast hcast]
      exact hcross_q
    exact_mod_cast this
  have hv := congrArg (padicValNat 2) hcross
  rw [padicValNat.mul hqnum_nat_ne hden_ne, padicValNat.mul hnum_ne hqden_ne] at hv
  have hv_num : padicValNat 2 num = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    exact fun h ↦ (Nat.not_even_iff_odd.mpr hnum_odd) (even_iff_two_dvd.mpr h)
  have hv_den : padicValNat 2 den = p * N + padicValNat 2 N.factorial := by
    dsimp [den]
    rw [padicValNat.mul (by positivity) (Nat.factorial_ne_zero N),
      padicValNat.prime_pow]
  have hqnum_not_even : ¬ 2 ∣ q.num.toNat := by
    intro h2
    have h2_right : 2 ∣ num * q.den := hcross ▸ dvd_mul_of_dvd_left h2 den
    have h2_qden : 2 ∣ q.den := by
      rcases (Nat.prime_two.dvd_mul.mp h2_right) with h | h
      · exact absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hnum_odd)
      · exact h
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hnatAbs : q.num.toNat = q.num.natAbs := by omega
    rw [hnatAbs] at h2
    have : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2 h2_qden
    norm_num at this
  have hv_qnum : padicValNat 2 q.num.toNat = 0 := padicValNat.eq_zero_of_not_dvd hqnum_not_even
  omega

/-- Exact reduced denominator of `q^{2^s} / (1 + q^{2^s})` for any positive rational `q`. -/
theorem sigmoid_rat_pow_den (q : ℚ) (hq : 0 < q) (s : ℕ) :
    (q ^ (2 ^ s) / (1 + q ^ (2 ^ s))).den = q.num.toNat ^ (2 ^ s) + q.den ^ (2 ^ s) := by
  set a := q.num.toNat
  set b := q.den
  have ha_cast : (a : ℚ) = q.num := by
    have hpos : 0 ≤ q.num := (Rat.num_pos.mpr hq).le
    exact_mod_cast Int.toNat_of_nonneg hpos
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hqeq : q = (a : ℚ) / (b : ℚ) := by
    rw [ha_cast]
    exact (Rat.num_div_den q).symm
  have hfrac : q ^ (2 ^ s) / (1 + q ^ (2 ^ s)) =
      ((a ^ (2 ^ s) : ℕ) : ℚ) / ((a ^ (2 ^ s) + b ^ (2 ^ s) : ℕ) : ℚ) := by
    rw [hqeq, div_pow]
    push_cast
    have hbp : (b : ℚ) ^ (2 ^ s) ≠ 0 := by positivity
    have hsum : (a : ℚ) ^ (2 ^ s) + (b : ℚ) ^ (2 ^ s) ≠ 0 := by
      have hbpos : 0 < (b : ℚ) ^ (2 ^ s) := by exact_mod_cast Nat.pow_pos q.den_pos
      have hanonneg : 0 ≤ (a : ℚ) ^ (2 ^ s) := by positivity
      linarith
    field_simp
    ring
  have hcop_ab : Nat.Coprime a b := by
    have hpos : 0 ≤ q.num := (Rat.num_pos.mpr hq).le
    have : a = q.num.natAbs := by omega
    rw [this]
    exact q.reduced
  have hcop_pow : Nat.Coprime (a ^ (2 ^ s)) (b ^ (2 ^ s)) :=
    hcop_ab.pow (2 ^ s) (2 ^ s)
  have hcop_sum : Nat.Coprime (a ^ (2 ^ s)) (a ^ (2 ^ s) + b ^ (2 ^ s)) := by
    rw [add_comm]
    exact Nat.coprime_add_self_right.mpr hcop_pow
  rw [hfrac]
  have hd_pos : 0 < ((a ^ (2 ^ s) + b ^ (2 ^ s) : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_pos_right _ (Nat.pow_pos q.den_pos)
  have hcop_z : (Int.natAbs ((a ^ (2 ^ s) : ℕ) : ℤ)).Coprime
      (Int.natAbs ((a ^ (2 ^ s) + b ^ (2 ^ s) : ℕ) : ℤ)) := by
    simpa only [Int.natAbs_natCast] using hcop_sum
  have hden := Rat.den_div_eq_of_coprime (a := ((a ^ (2 ^ s) : ℕ) : ℤ))
    (b := ((a ^ (2 ^ s) + b ^ (2 ^ s) : ℕ) : ℤ)) hd_pos hcop_z
  have hden' := congrArg Int.toNat hden
  simp only [Int.cast_natCast, Int.toNat_natCast] at hden'
  exact hden'

/-- **Denominator bit-length lower bound (L-12).** For `x = m / 2^p` with `m` odd, `p ≥ 1`,
`N ≥ 1`, the reduced denominator of `f = S_N(x)^{2^s} / (1 + S_N(x)^{2^s})` satisfies
`2^{2^s * (p * N + v₂(N!))} < f.den`, hence its binary length `Nat.size f.den` (and
`Nat.log 2 f.den + 1`) is at least `2^s * (p * N + v₂(N!)) + 1`. -/
theorem taylor_squaring_den_bitlength_ge {m p N s : ℕ} (hm : Odd m) (hp : 1 ≤ p) :
    let q := taylorExpQ N ((m : ℚ) / (2 : ℚ) ^ p)
    let f := q ^ (2 ^ s) / (1 + q ^ (2 ^ s))
    2 ^ (2 ^ s * (p * N + padicValNat 2 N.factorial)) < f.den ∧
    2 ^ s * (p * N + padicValNat 2 N.factorial) + 1 ≤ Nat.size f.den ∧
    2 ^ s * (p * N + padicValNat 2 N.factorial) + 1 ≤ Nat.log 2 f.den + 1 := by
  intro q f
  have hqpos : 0 < q := by
    apply taylorExpQ_pos
    obtain ⟨t, ht⟩ := hm
    omega
  have hv : padicValNat 2 q.den = p * N + padicValNat 2 N.factorial :=
    padicValNat_taylorExpQ_den hm hp
  have hdvd : 2 ^ (p * N + padicValNat 2 N.factorial) ∣ q.den := by
    rw [← hv]
    exact pow_padicValNat_dvd
  have hpow_le : 2 ^ (p * N + padicValNat 2 N.factorial) ≤ q.den :=
    Nat.le_of_dvd q.den_pos hdvd
  have hden_eq : f.den = q.num.toNat ^ (2 ^ s) + q.den ^ (2 ^ s) :=
    sigmoid_rat_pow_den q hqpos s
  have hpow_le_den : 2 ^ (2 ^ s * (p * N + padicValNat 2 N.factorial)) ≤ q.den ^ (2 ^ s) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hpow_le (2 ^ s)
  have ha_pos : 0 < q.num.toNat ^ (2 ^ s) := by
    apply Nat.pow_pos
    have := Rat.num_pos.mpr hqpos
    omega
  have hlt : 2 ^ (2 ^ s * (p * N + padicValNat 2 N.factorial)) < f.den := by
    rw [hden_eq]
    omega
  have hlog : 2 ^ s * (p * N + padicValNat 2 N.factorial) ≤ Nat.log 2 f.den :=
    Nat.le_log_of_pow_le (by norm_num) hlt.le
  have hsize : 2 ^ s * (p * N + padicValNat 2 N.factorial) + 1 ≤ Nat.size f.den := by
    by_contra h
    push Not at h
    have hbd : f.den < 2 ^ (2 ^ s * (p * N + padicValNat 2 N.factorial)) :=
      Nat.size_le.mp (Nat.le_of_lt_succ h)
    omega
  exact ⟨hlt, hsize, by omega⟩

/-! ### L-10: Directed dyadic Taylor/squaring error envelope -/

/-- Exact real truncated exponential sum `S_N(x) = ∑_{k=0}^N x^k / k!`. -/
noncomputable def taylorExpR (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), x ^ k / (k.factorial : ℝ)

/-- **Taylor remainder bound (L-10).** For `0 ≤ x ≤ 1/2` and `N ≥ 1`,
`exp x - S_N(x) ≤ x^N / (N + 1)!`. -/
theorem exp_sub_taylorExpR_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.exp x - taylorExpR N x ∧
    Real.exp x - taylorExpR N x ≤ x ^ N / ((N + 1).factorial : ℝ) := by
  constructor
  · exact sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hx0 (N + 1))
  · have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
    have hb := Real.exp_bound habs (show 0 < N + 1 by omega)
    have hlo := (abs_le.mp hb).2
    rw [abs_of_nonneg hx0] at hlo
    have hfac : ((N + 1).factorial : ℝ) = (N.factorial : ℝ) * ((N : ℝ) + 1) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
    have hterm : x * (((N : ℝ) + 2) / ((N : ℝ) + 1)) ≤ 1 := by
      have hratio : ((N : ℝ) + 2) / ((N : ℝ) + 1) ≤ 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      nlinarith
    have hrew : x ^ (N + 1) * (((N + 1 : ℕ) : ℝ) + 1) /
        (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) =
        (x ^ N / ((N + 1).factorial : ℝ)) * (x * (((N : ℝ) + 2) / ((N : ℝ) + 1))) := by
      rw [pow_succ]
      push_cast
      field_simp
      ring
    unfold taylorExpR
    have hgoal : x ^ (N + 1) * (((N + 1 : ℕ) : ℝ) + 1) /
        (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤
        x ^ N / ((N + 1).factorial : ℝ) := by
      rw [hrew]
      nlinarith [div_nonneg (pow_nonneg hx0 N) hpos.le]
    have hgoal' : x ^ (N + 1) * (((N + 1).succ : ℝ) /
        (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ))) ≤
        x ^ N / ((N + 1).factorial : ℝ) := by
      have : x ^ (N + 1) * (((N + 1).succ : ℝ) /
          (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ))) =
          x ^ (N + 1) * (((N + 1 : ℕ) : ℝ) + 1) /
          (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_succ, mul_div_assoc]
      rw [this]; exact hgoal
    exact hlo.trans hgoal'

/-- Abstract specification of a directed dyadic Taylor/squaring step at work precision `M = 2^w`.
Each step keeps real-valued endpoints `lo ≤ hi` on the `1/M` grid that bracket the exact value
and differ by at most `1/M` rounding error per side. -/
structure DyadicTermBounds (x : ℝ) (w : ℕ) (N : ℕ) where
  /-- Lower endpoint of term `k` in real units (exact multiple of `2^{-w}`). -/
  lo : ℕ → ℝ
  /-- Upper endpoint of term `k` in real units (exact multiple of `2^{-w}`). -/
  hi : ℕ → ℝ
  /-- Base term `k = 0` is exact `1`. -/
  lo_zero : lo 0 = 1
  /-- Base term `k = 0` is exact `1`. -/
  hi_zero : hi 0 = 1
  /-- Lower term recurrence: floor rounding loses at most `2^{-w}`. -/
  lo_step : ∀ k < N,
    lo k * x / ((k : ℝ) + 1) - (2 : ℝ)⁻¹ ^ w ≤ lo (k + 1) ∧
    lo (k + 1) ≤ lo k * x / ((k : ℝ) + 1)
  /-- Upper term recurrence: ceiling rounding gains at most `2^{-w}`. -/
  hi_step : ∀ k < N,
    hi k * x / ((k : ℝ) + 1) ≤ hi (k + 1) ∧
    hi (k + 1) ≤ hi k * x / ((k : ℝ) + 1) + (2 : ℝ)⁻¹ ^ w

/-- Every directed term bound brackets the exact term `x^k / k!` with error strictly less than
`2 * 2^{-w}` on each side (total width `< 4 * 2^{-w}`). -/
theorem dyadic_term_error_lt_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {w N : ℕ}
    (T : DyadicTermBounds x w N) :
    ∀ k ≤ N,
      T.lo k ≤ x ^ k / (k.factorial : ℝ) ∧
      x ^ k / (k.factorial : ℝ) - T.lo k < 2 * (2 : ℝ)⁻¹ ^ w ∧
      x ^ k / (k.factorial : ℝ) ≤ T.hi k ∧
      T.hi k - x ^ k / (k.factorial : ℝ) < 2 * (2 : ℝ)⁻¹ ^ w := by
  have hMpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ w := by positivity
  intro k hk
  induction k with
  | zero =>
    simp [T.lo_zero, T.hi_zero]
  | succ k ih =>
    have ⟨hlo, helo, hhi, hehi⟩ := ih (Nat.le_of_succ_le hk)
    have ⟨hlo_lb, hlo_ub⟩ := T.lo_step k (Nat.lt_of_succ_le hk)
    have ⟨hhi_lb, hhi_ub⟩ := T.hi_step k (Nat.lt_of_succ_le hk)
    have hnext : x ^ (k + 1) / ((k + 1).factorial : ℝ) =
        (x ^ k / (k.factorial : ℝ)) * (x / ((k : ℝ) + 1)) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp
    have hratio_nonneg : 0 ≤ x / ((k : ℝ) + 1) := by positivity
    have hratio_le : x / ((k : ℝ) + 1) ≤ 1 / 2 := by
      calc x / ((k : ℝ) + 1) ≤ x / 1 :=
            div_le_div_of_nonneg_left hx0 zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = x := div_one x
        _ ≤ 1 / 2 := hx1
    have hlo_next : T.lo (k + 1) ≤ x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [hnext]
      have hsub := mul_le_mul_of_nonneg_right hlo hratio_nonneg
      rw [mul_div_assoc] at hlo_ub
      exact hlo_ub.trans hsub
    have hhi_next : x ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ T.hi (k + 1) := by
      rw [hnext]
      have hsub := mul_le_mul_of_nonneg_right hhi hratio_nonneg
      rw [mul_div_assoc] at hhi_lb
      exact hsub.trans hhi_lb
    have hlo_err : x ^ (k + 1) / ((k + 1).factorial : ℝ) - T.lo (k + 1) < 2 * (2 : ℝ)⁻¹ ^ w := by
      rw [hnext]
      rw [mul_div_assoc] at hlo_lb
      have hdiff := mul_le_mul_of_nonneg_right helo.le hratio_nonneg
      have hbound : (2 * (2 : ℝ)⁻¹ ^ w) * (x / ((k : ℝ) + 1)) ≤ (2 : ℝ)⁻¹ ^ w := by nlinarith
      calc (x ^ k / (k.factorial : ℝ)) * (x / ((k : ℝ) + 1)) - T.lo (k + 1)
          ≤ (x ^ k / (k.factorial : ℝ)) * (x / ((k : ℝ) + 1)) -
              (T.lo k * (x / ((k : ℝ) + 1)) - (2 : ℝ)⁻¹ ^ w) := by linarith
        _ = (x ^ k / (k.factorial : ℝ) - T.lo k) * (x / ((k : ℝ) + 1)) + (2 : ℝ)⁻¹ ^ w := by ring
        _ < 2 * (2 : ℝ)⁻¹ ^ w := by
            by_cases hr : x / ((k : ℝ) + 1) = 0
            · rw [hr, mul_zero, zero_add]; linarith
            · have hrpos : 0 < x / ((k : ℝ) + 1) := lt_of_le_of_ne hratio_nonneg (Ne.symm hr)
              have hlt := mul_lt_mul_of_pos_right helo hrpos
              linarith
    have hhi_err : T.hi (k + 1) - x ^ (k + 1) / ((k + 1).factorial : ℝ) < 2 * (2 : ℝ)⁻¹ ^ w := by
      rw [hnext]
      rw [mul_div_assoc] at hhi_ub
      have hdiff := mul_le_mul_of_nonneg_right hehi.le hratio_nonneg
      have hbound : (2 * (2 : ℝ)⁻¹ ^ w) * (x / ((k : ℝ) + 1)) ≤ (2 : ℝ)⁻¹ ^ w := by nlinarith
      calc T.hi (k + 1) - (x ^ k / (k.factorial : ℝ)) * (x / ((k : ℝ) + 1))
          ≤ (T.hi k * (x / ((k : ℝ) + 1)) + (2 : ℝ)⁻¹ ^ w) -
              (x ^ k / (k.factorial : ℝ)) * (x / ((k : ℝ) + 1)) := by linarith
        _ = (T.hi k - x ^ k / (k.factorial : ℝ)) * (x / ((k : ℝ) + 1)) + (2 : ℝ)⁻¹ ^ w := by ring
        _ < 2 * (2 : ℝ)⁻¹ ^ w := by
            by_cases hr : x / ((k : ℝ) + 1) = 0
            · rw [hr, mul_zero, zero_add]; linarith
            · have hrpos : 0 < x / ((k : ℝ) + 1) := lt_of_le_of_ne hratio_nonneg (Ne.symm hr)
              have hlt := mul_lt_mul_of_pos_right hehi hrpos
              linarith
    exact ⟨hlo_next, hlo_err, hhi_next, hhi_err⟩

/-- Initial exponential enclosure width before squaring:
`1 ≤ L_0 ≤ exp x ≤ U_0` and `U_0 - L_0 ≤ x^N / (N + 1)! + (4N + 2) * 2^{-w}`. -/
theorem initial_exp_enclosure {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {w N : ℕ} (hN : 1 ≤ N)
    (T : DyadicTermBounds x w N) (rem : ℝ)
    (hrem_lo : T.hi N / ((N : ℝ) + 1) ≤ rem)
    (hrem_hi : rem ≤ T.hi N / ((N : ℝ) + 1) + (2 : ℝ)⁻¹ ^ w)
    (hlo_nonneg : ∀ k ≤ N, 0 ≤ T.lo k) :
    let L0 := ∑ k ∈ range (N + 1), T.lo k
    let U0 := (∑ k ∈ range (N + 1), T.hi k) + rem
    1 ≤ L0 ∧ L0 ≤ Real.exp x ∧ Real.exp x ≤ U0 ∧
    U0 - L0 ≤ x ^ N / ((N + 1).factorial : ℝ) + (4 * (N : ℝ) + 2) * (2 : ℝ)⁻¹ ^ w := by
  intro L0 U0
  have hterm := dyadic_term_error_lt_two hx0 hx1 T
  have hMpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ w := by positivity
  have hL0_ge_one : 1 ≤ L0 := by
    dsimp [L0]
    have h0 := single_le_sum (f := T.lo)
      (fun k hk ↦ hlo_nonneg k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      (mem_range.mpr (Nat.zero_lt_succ N))
    rwa [T.lo_zero] at h0
  have hL0_le_exp : L0 ≤ Real.exp x := by
    calc L0 ≤ taylorExpR N x :=
          sum_le_sum fun k hk ↦ (hterm k (Nat.lt_succ_iff.mp (mem_range.mp hk))).1
      _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx0 (N + 1)
  have ⟨_, htail⟩ := exp_sub_taylorExpR_le hx0 hx1 hN
  have hfac_div : x ^ N / ((N + 1).factorial : ℝ) =
      (x ^ N / (N.factorial : ℝ)) / ((N : ℝ) + 1) := by
    rw [Nat.factorial_succ]; push_cast; rw [div_div, mul_comm ((N : ℝ) + 1)]
  have hrem_ge : x ^ N / ((N + 1).factorial : ℝ) ≤ rem := by
    have hhiN := (hterm N le_rfl).2.2.1
    rw [hfac_div]
    exact (div_le_div_of_nonneg_right hhiN (by positivity)).trans hrem_lo
  have hsum_hi : taylorExpR N x ≤ ∑ k ∈ range (N + 1), T.hi k :=
    sum_le_sum fun k hk ↦ (hterm k (Nat.lt_succ_iff.mp (mem_range.mp hk))).2.2.1
  have hexp_le_U0 : Real.exp x ≤ U0 := by
    dsimp [U0]; linarith
  have hsum_diff : (∑ k ∈ range (N + 1), T.hi k) - L0 ≤ 4 * (N : ℝ) * (2 : ℝ)⁻¹ ^ w := by
    dsimp [L0]
    rw [← sum_sub_distrib, sum_range_succ']
    simp only [T.hi_zero, T.lo_zero, sub_self, add_zero]
    calc ∑ k ∈ range N, (T.hi (k + 1) - T.lo (k + 1))
        ≤ ∑ _k ∈ range N, (4 * (2 : ℝ)⁻¹ ^ w) := by
          apply sum_le_sum
          intro k hk
          have ht := hterm (k + 1) (Nat.succ_le_of_lt (mem_range.mp hk))
          linarith [ht.2.1, ht.2.2.2]
      _ = 4 * (N : ℝ) * (2 : ℝ)⁻¹ ^ w := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hrem_le : rem ≤ x ^ N / ((N + 1).factorial : ℝ) + 2 * (2 : ℝ)⁻¹ ^ w := by
    have hhiN_err := (hterm N le_rfl).2.2.2
    have hN1 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hdiv_err : (2 * (2 : ℝ)⁻¹ ^ w) / ((N : ℝ) + 1) ≤ (2 : ℝ)⁻¹ ^ w := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hdiv_hi : T.hi N / ((N : ℝ) + 1) ≤
        x ^ N / ((N + 1).factorial : ℝ) + (2 : ℝ)⁻¹ ^ w := by
      rw [hfac_div]
      calc T.hi N / ((N : ℝ) + 1)
          ≤ (x ^ N / (N.factorial : ℝ) + 2 * (2 : ℝ)⁻¹ ^ w) / ((N : ℝ) + 1) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (x ^ N / (N.factorial : ℝ)) / ((N : ℝ) + 1) +
            (2 * (2 : ℝ)⁻¹ ^ w) / ((N : ℝ) + 1) := add_div _ _ _
        _ ≤ _ := by linarith
    linarith
  exact ⟨hL0_ge_one, hL0_le_exp, hexp_le_U0, by dsimp [U0]; linarith⟩

/-- One outward-rounded squaring step doubles log-width and adds at most `2 * 2^{-w}`. -/
theorem squaring_log_width_step {L U L' U' : ℝ} {w : ℕ}
    (hL : 1 ≤ L) (hLU : L ≤ U)
    (hL'_ge : 1 ≤ L') (hL'_lo : L ^ 2 - (2 : ℝ)⁻¹ ^ w ≤ L') (hL'_hi : L' ≤ L ^ 2)
    (hU'_lo : U ^ 2 ≤ U') (hU'_hi : U' ≤ U ^ 2 + (2 : ℝ)⁻¹ ^ w) :
    Real.log U' - Real.log L' ≤ 2 * (Real.log U - Real.log L) + 2 * (2 : ℝ)⁻¹ ^ w := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hUpos : 0 < U := lt_of_lt_of_le hLpos hLU
  have hL'pos : 0 < L' := lt_of_lt_of_le zero_lt_one hL'_ge
  have hU2pos : 0 < U ^ 2 := by positivity
  have hU'pos : 0 < U' := lt_of_lt_of_le hU2pos hU'_lo
  have hU_term : Real.log U' - Real.log (U ^ 2) ≤ (2 : ℝ)⁻¹ ^ w := by
    rw [← Real.log_div hU'pos.ne' hU2pos.ne']
    calc Real.log (U' / U ^ 2) ≤ U' / U ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (U' - U ^ 2) / U ^ 2 := by field_simp
      _ ≤ (2 : ℝ)⁻¹ ^ w / U ^ 2 := div_le_div_of_nonneg_right (by linarith) hU2pos.le
      _ ≤ (2 : ℝ)⁻¹ ^ w := by
          apply div_le_self (by positivity)
          nlinarith
  have hL_term : Real.log (L ^ 2) - Real.log L' ≤ (2 : ℝ)⁻¹ ^ w := by
    rw [← Real.log_div (by positivity) hL'pos.ne']
    calc Real.log (L ^ 2 / L') ≤ L ^ 2 / L' - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (L ^ 2 - L') / L' := by field_simp
      _ ≤ (2 : ℝ)⁻¹ ^ w / L' := div_le_div_of_nonneg_right (by linarith) hL'pos.le
      _ ≤ (2 : ℝ)⁻¹ ^ w := div_le_self (by positivity) hL'_ge
  have hlog_sq (a : ℝ) (ha : 0 < a) : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]; norm_num
  have hU2 := hlog_sq U hUpos
  have hL2 := hlog_sq L hLpos
  linarith

/-- Induction over `s` outward-rounded squarings:
`log U_s - log L_s ≤ 2^s * (log U_0 - log L_0) + 2 * (2^s - 1) * 2^{-w}`. -/
theorem squaring_log_width_iterate {w : ℕ} (L U : ℕ → ℝ) (s : ℕ)
    (hL : ∀ j ≤ s, 1 ≤ L j)
    (hLU : ∀ j ≤ s, L j ≤ U j)
    (hstep : ∀ j < s,
      (L j) ^ 2 - (2 : ℝ)⁻¹ ^ w ≤ L (j + 1) ∧ L (j + 1) ≤ (L j) ^ 2 ∧
      (U j) ^ 2 ≤ U (j + 1) ∧ U (j + 1) ≤ (U j) ^ 2 + (2 : ℝ)⁻¹ ^ w) :
    Real.log (U s) - Real.log (L s) ≤
      (2 : ℝ) ^ s * (Real.log (U 0) - Real.log (L 0)) +
        2 * ((2 : ℝ) ^ s - 1) * (2 : ℝ)⁻¹ ^ w := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hih := ih (fun j hj ↦ hL j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hLU j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have ⟨hl1, hl2, hu1, hu2⟩ := hstep s (Nat.lt_succ_self s)
    have hs := squaring_log_width_step (hL s (Nat.le_succ s)) (hLU s (Nat.le_succ s))
      (hL (s + 1) le_rfl) hl1 hl2 hu1 hu2
    rw [pow_succ]
    linarith

/-- **Directed dyadic Taylor/squaring CDF error envelope (L-10).**
With `κ = 2^s`, `0 ≤ x ≤ 1/2`, `N ≥ 1`, work precision `w`, and outward rounding
to `2^{-w}` after `t ↦ t / (1 + t)`, the resulting CDF interval `[clo, chi]`
brackets `Real.sigmoid (κ * x)` (and symmetrically `Real.sigmoid (-κ * x)` via
reflection) and satisfies
`chi - clo ≤ κ * x^N / (4 * (N + 1)!) + (κ * (N + 1) + 2) * 2^{-w}`. -/
theorem dyadic_cdf_width_envelope {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {w N s : ℕ} (hN : 1 ≤ N)
    (T : DyadicTermBounds x w N) (rem : ℝ)
    (hrem_lo : T.hi N / ((N : ℝ) + 1) ≤ rem)
    (hrem_hi : rem ≤ T.hi N / ((N : ℝ) + 1) + (2 : ℝ)⁻¹ ^ w)
    (hlo_nonneg : ∀ k ≤ N, 0 ≤ T.lo k)
    (L U : ℕ → ℝ)
    (hL0 : L 0 = ∑ k ∈ range (N + 1), T.lo k)
    (hU0 : U 0 = (∑ k ∈ range (N + 1), T.hi k) + rem)
    (hL_ge : ∀ j ≤ s, 1 ≤ L j)
    (hLU : ∀ j ≤ s, L j ≤ U j)
    (hstep : ∀ j < s,
      (L j) ^ 2 - (2 : ℝ)⁻¹ ^ w ≤ L (j + 1) ∧ L (j + 1) ≤ (L j) ^ 2 ∧
      (U j) ^ 2 ≤ U (j + 1) ∧ U (j + 1) ≤ (U j) ^ 2 + (2 : ℝ)⁻¹ ^ w)
    {clo chi : ℝ}
    (hclo_lo : L s / (1 + L s) - (2 : ℝ)⁻¹ ^ w ≤ clo)
    (hclo_hi : clo ≤ L s / (1 + L s))
    (hchi_lo : U s / (1 + U s) ≤ chi)
    (hchi_hi : chi ≤ U s / (1 + U s) + (2 : ℝ)⁻¹ ^ w) :
    let κ : ℝ := (2 : ℝ) ^ s
    clo ≤ Real.sigmoid (κ * x) ∧ Real.sigmoid (κ * x) ≤ chi ∧
    chi - clo ≤ κ * x ^ N / (4 * ((N + 1).factorial : ℝ)) +
      (κ * ((N : ℝ) + 1) + 2) * (2 : ℝ)⁻¹ ^ w := by
  intro κ
  have hinit := initial_exp_enclosure hx0 hx1 hN T rem hrem_lo hrem_hi hlo_nonneg
  rw [← hL0, ← hU0] at hinit
  have ⟨hL0_1, hL0_exp, hexp_U0, hwidth0⟩ := hinit
  have hexp_sq (j : ℕ) (hj : j ≤ s) :
      L j ≤ Real.exp ((2 : ℝ) ^ j * x) ∧ Real.exp ((2 : ℝ) ^ j * x) ≤ U j := by
    induction j with
    | zero => simpa using And.intro hL0_exp hexp_U0
    | succ j ih =>
      have ⟨ihL, ihU⟩ := ih (Nat.le_of_succ_le hj)
      have ⟨_, hl2, hu1, _⟩ := hstep j (Nat.lt_of_succ_le hj)
      have hsq : Real.exp ((2 : ℝ) ^ (j + 1) * x) = (Real.exp ((2 : ℝ) ^ j * x)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; rw [pow_succ]; ring
      rw [hsq]
      have hLj_nn : 0 ≤ L j := by linarith [hL_ge j (Nat.le_of_succ_le hj)]
      exact ⟨hl2.trans (pow_le_pow_left₀ hLj_nn ihL 2),
        (pow_le_pow_left₀ (Real.exp_pos _).le ihU 2).trans hu1⟩
  have ⟨hLs_exp, hexp_Us⟩ := hexp_sq s le_rfl
  have hLs_pos : 0 < L s := lt_of_lt_of_le zero_lt_one (hL_ge s le_rfl)
  have hUs_pos : 0 < U s := lt_of_lt_of_le hLs_pos (hLU s le_rfl)
  have hsig_eq (t : ℝ) (ht : 0 < t) : Real.sigmoid (Real.log t) = t / (1 + t) := by
    rw [OptimizationDynamics.OrderedSimplex.sigmoid_eq_exp_div, Real.exp_log ht]
  have hlog_bounds : Real.log (L s) ≤ κ * x ∧ κ * x ≤ Real.log (U s) := by
    constructor
    · rw [← Real.log_exp (κ * x)]
      exact Real.log_le_log hLs_pos hLs_exp
    · rw [← Real.log_exp (κ * x)]
      exact Real.log_le_log (Real.exp_pos _) hexp_Us
  have hsig_mono : Monotone Real.sigmoid := by
    intro a b hab
    rw [Real.sigmoid, Real.sigmoid]
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 + Real.exp (-b) ≤ 1 + Real.exp (-a) := by
      linarith
    exact inv_anti₀ (by positivity : 0 < 1 + Real.exp (-b)) h2
  have hcontainL : clo ≤ Real.sigmoid (κ * x) := by
    calc clo ≤ L s / (1 + L s) := hclo_hi
      _ = Real.sigmoid (Real.log (L s)) := (hsig_eq (L s) hLs_pos).symm
      _ ≤ Real.sigmoid (κ * x) := hsig_mono hlog_bounds.1
  have hcontainU : Real.sigmoid (κ * x) ≤ chi := by
    calc Real.sigmoid (κ * x) ≤ Real.sigmoid (Real.log (U s)) := hsig_mono hlog_bounds.2
      _ = U s / (1 + U s) := hsig_eq (U s) hUs_pos
      _ ≤ chi := hchi_lo
  have hlog0 : Real.log (U 0) - Real.log (L 0) ≤ U 0 - L 0 := by
    have hL0pos : 0 < L 0 := lt_of_lt_of_le zero_lt_one hL0_1
    have hU0pos : 0 < U 0 := lt_of_lt_of_le hL0pos (hLU 0 (Nat.zero_le s))
    rw [← Real.log_div hU0pos.ne' hL0pos.ne']
    calc Real.log (U 0 / L 0) ≤ U 0 / L 0 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (U 0 - L 0) / L 0 := by field_simp
      _ ≤ U 0 - L 0 := div_le_self (sub_nonneg.mpr (hLU 0 (Nat.zero_le s))) hL0_1
  have hlogs := squaring_log_width_iterate L U s hL_ge hLU hstep
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hlogs' : Real.log (U s) - Real.log (L s) ≤
      κ * (x ^ N / ((N + 1).factorial : ℝ)) +
        (4 * κ * ((N : ℝ) + 1) - 2) * (2 : ℝ)⁻¹ ^ w := by
    have h1 := mul_le_mul_of_nonneg_left (hlog0.trans hwidth0) hκ_pos.le
    dsimp [κ] at h1 ⊢
    linarith
  have hsig_diff : U s / (1 + U s) - L s / (1 + L s) ≤
      (1 / 4 : ℝ) * (Real.log (U s) - Real.log (L s)) := by
    rw [← hsig_eq (U s) hUs_pos, ← hsig_eq (L s) hLs_pos]
    have hlip := OptimizationDynamics.OrderedSimplex.lipschitzWith_sigmoid_quarter.dist_le_mul
      (Real.log (U s)) (Real.log (L s))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hnonneg : 0 ≤ Real.log (U s) - Real.log (L s) :=
      sub_nonneg.mpr (Real.log_le_log hLs_pos (hLU s le_rfl))
    rw [abs_of_nonneg hnonneg] at hlip
    push_cast at hlip
    linarith [le_abs_self (Real.sigmoid (Real.log (U s)) - Real.sigmoid (Real.log (L s)))]
  have hMpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ w := by positivity
  refine ⟨hcontainL, hcontainU, ?_⟩
  have hterm_eq : (1 / 4 : ℝ) * (κ * (x ^ N / ((N + 1).factorial : ℝ))) =
      κ * x ^ N / (4 * ((N + 1).factorial : ℝ)) := by ring
  linarith

/-- **Depth-`m` budget sufficiency (L-10).** For `m ≤ 24`, `κ ≤ 64`, `w = m + 20`, `N = 24`,
`0 ≤ x ≤ 1/2`, even after adding the `2^{-m} / 256` input-rounding width, total CDF width is
strictly below `2^{-m} / 64`. -/
theorem region_query_budget_sufficient {m : ℕ} (hm : m ≤ 24) {κ x : ℝ}
    (hκ : κ ≤ 64) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    κ * x ^ 24 / (4 * (25 : ℕ).factorial) + (κ * 25 + 2) * (2 : ℝ)⁻¹ ^ (m + 20) +
      (2 : ℝ)⁻¹ ^ m / 256 < (2 : ℝ)⁻¹ ^ m / 64 := by
  have hx24 : x ^ 24 ≤ (1 / 2 : ℝ) ^ 24 := pow_le_pow_left₀ hx0 hx1 24
  have hterm1 : κ * x ^ 24 / (4 * (25 : ℕ).factorial) ≤
      64 * (1 / 2 : ℝ) ^ 24 / (4 * (25 : ℕ).factorial) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul hκ hx24 (by positivity) (by norm_num)
  have hpow_ge : (2 : ℝ)⁻¹ ^ 24 ≤ (2 : ℝ)⁻¹ ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hterm2 : (κ * 25 + 2) * (2 : ℝ)⁻¹ ^ (m + 20) ≤
      (1602 : ℝ) / (2 : ℝ) ^ 20 * (2 : ℝ)⁻¹ ^ m := by
    rw [pow_add]
    have hcoeff : κ * 25 + 2 ≤ 1602 := by linarith
    have h20 : (2 : ℝ)⁻¹ ^ 20 = 1 / (2 : ℝ) ^ 20 := by simp [inv_pow]
    rw [h20]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) m]
  have hconst : 64 * (1 / 2 : ℝ) ^ 24 / (4 * (25 : ℕ).factorial) <
      (1 / 64 - 1 / 256 - 1602 / (2 : ℝ) ^ 20) * (2 : ℝ)⁻¹ ^ 24 := by
    norm_num [Nat.factorial]
  have hmul : (1 / 64 - 1 / 256 - 1602 / (2 : ℝ) ^ 20) * (2 : ℝ)⁻¹ ^ 24 ≤
      (1 / 64 - 1 / 256 - 1602 / (2 : ℝ) ^ 20) * (2 : ℝ)⁻¹ ^ m :=
    mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
  have hr1 : (2 : ℝ)⁻¹ ^ m / 256 = (1 / 256) * (2 : ℝ)⁻¹ ^ m := by ring
  have hr2 : (2 : ℝ)⁻¹ ^ m / 64 = (1 / 64) * (2 : ℝ)⁻¹ ^ m := by ring
  linarith

/-- Operand growth bound for squaring: if `1/2 ≤ u_j`, `u_0 < 4`, and `u_{j+1} ≤ u_j^2 + 2^{-w}`
with `w ≥ 0`, then `u_{j+1} + 1 ≤ (u_j + 1)^2` and `u_s < 5^{2^s}`. -/
theorem squaring_upper_bound {w s : ℕ} (u : ℕ → ℝ)
    (hu0 : u 0 < 4)
    (hge : ∀ j ≤ s, 1 / 2 ≤ u j)
    (hstep : ∀ j < s, u (j + 1) ≤ (u j) ^ 2 + (2 : ℝ)⁻¹ ^ w) :
    u s < (5 : ℝ) ^ (2 ^ s) := by
  have h1 : ∀ j ≤ s, u j + 1 ≤ (5 : ℝ) ^ (2 ^ j) := by
    intro j hj
    induction j with
    | zero => norm_num; linarith
    | succ j ih =>
      have hih := ih (Nat.le_of_succ_le hj)
      have hs := hstep j (Nat.lt_of_succ_le hj)
      have h2w : (2 : ℝ)⁻¹ ^ w ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hj_ge : 1 / 2 ≤ u j := hge j (Nat.le_of_succ_le hj)
      have hsq : u (j + 1) + 1 ≤ (u j + 1) ^ 2 := by nlinarith
      have hpow : (u j + 1) ^ 2 ≤ ((5 : ℝ) ^ (2 ^ j)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hih 2
      have heq : ((5 : ℝ) ^ (2 ^ j)) ^ 2 = (5 : ℝ) ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, pow_succ]
      calc u (j + 1) + 1 ≤ (u j + 1) ^ 2 := hsq
        _ ≤ ((5 : ℝ) ^ (2 ^ j)) ^ 2 := hpow
        _ = (5 : ℝ) ^ (2 ^ (j + 1)) := heq
  have hs := h1 s le_rfl
  linarith

end OptimizationDynamics.DyadicTaylorCDF
