/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.ResidualRoot
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring.RingNF

/-!
# Bit-work bounds for supplied near-square literal root output

We define an explicit elementary bit-operation and bit-storage cost model for
binary arithmetic on natural numbers (add, subtract, compare, shift, schoolbook
small-factor multiplication, binary long division, and literal binary/hex
output). For a batch of `n` supplied near-squares in a dyadic magnitude band,
both literal construction (using `ResidualRoot.correction`) and independent
admission (checking `ResidualRoot.residual_iff`) run in `O(nH)` elementary bit
operations and `O(nH)` stored bits, matching the `Ω(nH)` literal output lower
bound.

This formalizes the cost-model argument in `docs/research/residual_roots.md`
(roadmap D-35) in general parametric form as well as the exact `D-34` band.
It does not formalize Python/GMP internals or lower-bound compressed, symbolic,
or shared output representations.
-/

@[expose] public section

namespace OptimizationDynamics.Precision.ResidualBitWork

open scoped BigOperators

/-- Binary bit length of a natural number (`Nat.size`). -/
abbrev bitLen (x : ℕ) : ℕ := Nat.size x

/-- Bit length is monotone. -/
theorem bitLen_mono {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp le_rfl))

/-- Elementary bit cost of adding two natural numbers. -/
def addCost (a b : ℕ) : ℕ := max (bitLen a) (bitLen b) + 1

/-- Elementary bit cost of subtracting two natural numbers. -/
def subCost (a b : ℕ) : ℕ := max (bitLen a) (bitLen b) + 1

/-- Elementary bit cost of comparing two natural numbers. -/
def cmpCost (a b : ℕ) : ℕ := max (bitLen a) (bitLen b) + 1

/-- Elementary bit cost of shifting `a` left by `s` bits. -/
def shiftLeftCost (a s : ℕ) : ℕ := bitLen a + s + 1

/-- Schoolbook bit cost of multiplying `q` by `a` (at most `bitLen q` shifted adds). -/
def mulSmallCost (q a : ℕ) : ℕ := (bitLen q + 1) * (bitLen a + bitLen q + 1)

/-- Schoolbook binary long-division bit cost: one compare/subtract step per quotient bit. -/
def divSmallCost (a b : ℕ) : ℕ := (bitLen (a / b) + 1) * (bitLen b + bitLen (a / b) + 1)

/-- Number of hexadecimal digits needed to write the literal numerator `x`. -/
def hexDigits (x : ℕ) : ℕ := (bitLen x + 3) / 4

/-- Elementary cost of writing (or parsing) the literal binary numerator `x`. -/
def bitOutCost (x : ℕ) : ℕ := bitLen x

/-- A supplied near-square root query `sqrt(r^2 + d)` scaled by `t = 2^(H + cExp)`. -/
structure NearSquare (H dMax cExp : ℕ) where
  /-- Integer part of the unshifted root. -/
  r : ℕ
  /-- Nonnegative remainder above `r^2`. -/
  d : ℕ
  /-- Band lower bound `2^H ≤ r`. -/
  hr_lo : 2 ^ H ≤ r
  /-- Band upper bound `r < 2^(H+1)`. -/
  hr_hi : r < 2 * 2 ^ H
  /-- Remainder upper bound `d ≤ dMax`. -/
  hd_le : d ≤ dMax

/-- Scale factor `t = 2^(H + cExp)`. -/
def scaleFactor (H cExp : ℕ) : ℕ := 2 ^ (H + cExp)

/-- The canonical D-34 band parameters: `d ≤ 4`, `t = 512 * 2^H = 2^(H + 9)`. -/
abbrev BandD34 (H : ℕ) := NearSquare H 4 9

theorem scaleFactor_nine (H : ℕ) : scaleFactor H 9 = 512 * 2 ^ H := by
  unfold scaleFactor
  rw [pow_add]
  norm_num
  ring

/-- The literal target numerator `floor(t * sqrt(r^2 + d))`. -/
def literalRoot {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) : ℕ :=
  let t := scaleFactor H cExp
  Nat.sqrt ((x.r * x.r + x.d) * (t * t))

/-- The candidate quotient estimate `A = floor(d * t / (2 * r))`. -/
def quotientEst {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) : ℕ :=
  x.d * scaleFactor H cExp / (2 * x.r)

/-- The correction term `u` computed by `ResidualRoot.correction`. -/
def residualCorrection {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) : ℕ :=
  ResidualRoot.correction x.r x.d (scaleFactor H cExp)

/-- The literal output produced by the residual algorithm. -/
def residualOutput {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) : ℕ :=
  x.r * scaleFactor H cExp + residualCorrection x

/-- Elementary bit work of constructing the residual root and its literal output. -/
def produceWork {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) : ℕ :=
  let t := scaleFactor H cExp
  let s := H + cExp
  let dt := x.d * t
  let twoR := 2 * x.r
  let a := dt / twoR
  let twoRT := twoR * t
  let inner := twoRT + a
  let prod := a * inner
  let rhs := x.d * (t * t)
  let u := if prod ≤ rhs then a else a - 1
  let rt := x.r * t
  let out := rt + u
  shiftLeftCost x.d s +
    shiftLeftCost x.r 1 +
    divSmallCost dt twoR +
    shiftLeftCost twoR s +
    addCost twoRT a +
    mulSmallCost a inner +
    shiftLeftCost x.d (2 * s) +
    cmpCost prod rhs +
    subCost a 1 +
    shiftLeftCost x.r s +
    addCost rt u +
    bitOutCost out +
    hexDigits out

/-- Elementary bit work of independent admission via `ResidualRoot.residual_iff`
and literal numerator parsing/writing. -/
def verifyWork {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) (u : ℕ) : ℕ :=
  let t := scaleFactor H cExp
  let s := H + cExp
  let twoR := 2 * x.r
  let twoRT := twoR * t
  let loInner := twoRT + u
  let hiInner := twoRT + (u + 1)
  let loProd := u * loInner
  let hiProd := (u + 1) * hiInner
  let rhs := x.d * (t * t)
  let out := x.r * t + u
  shiftLeftCost x.r 1 +
    shiftLeftCost twoR s +
    addCost twoRT u +
    mulSmallCost u loInner +
    addCost u 1 +
    addCost twoRT (u + 1) +
    mulSmallCost (u + 1) hiInner +
    shiftLeftCost x.d (2 * s) +
    cmpCost loProd rhs +
    cmpCost rhs hiProd +
    shiftLeftCost x.r s +
    addCost (x.r * t) u +
    bitOutCost out +
    hexDigits out

/-- Total stored bits for one supplied root input, its residual intermediates,
and the literal output numerator. -/
def storageBits {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) (u : ℕ) : ℕ :=
  let t := scaleFactor H cExp
  let twoR := 2 * x.r
  let twoRT := twoR * t
  let rhs := x.d * (t * t)
  let prodLo := u * (twoRT + u)
  let prodHi := (u + 1) * (twoRT + u + 1)
  let out := x.r * t + u
  bitLen x.r + bitLen x.d + bitLen t + bitLen u +
    bitLen twoRT + bitLen rhs + bitLen prodLo + bitLen prodHi + bitLen out

/-! ### General parametric bounds -/

private theorem two_pow_pos (e : ℕ) : 0 < 2 ^ e := Nat.pow_pos (by decide : 0 < 2)

private theorem mul_pow_two_lt_pow {a m e : ℕ} (ha : a < 2 ^ m) :
    a * 2 ^ e < 2 ^ (m + e) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right ha (two_pow_pos e)

/-- General upper bound on the quotient estimate `d * t / (2 * r)` independent of `H`. -/
theorem quotientEst_le {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    quotientEst x ≤ dMax * 2 ^ cExp / 2 := by
  unfold quotientEst scaleFactor
  have h4 : 2 * 2 ^ H ≤ 2 * x.r := Nat.mul_le_mul_left 2 x.hr_lo
  have hpos : 0 < 2 * 2 ^ H := Nat.mul_pos (by decide) (two_pow_pos H)
  have hdiv : x.d * 2 ^ (H + cExp) / (2 * x.r) ≤ x.d * 2 ^ (H + cExp) / (2 * 2 ^ H) :=
    Nat.div_le_div_left h4 hpos
  have hsimp : x.d * 2 ^ (H + cExp) / (2 * 2 ^ H) = x.d * 2 ^ cExp / 2 := by
    rw [pow_add, show x.d * (2 ^ H * 2 ^ cExp) = (x.d * 2 ^ cExp) * 2 ^ H by ring,
      Nat.mul_div_mul_right _ _ (two_pow_pos H)]
  exact hdiv.trans (hsimp.le.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ x.hd_le)))

/-- The quotient estimate's bit length depends only on `(dMax, cExp)`, never on `H`. -/
theorem bitLen_quotientEst_le {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    bitLen (quotientEst x) ≤ bitLen (dMax * 2 ^ cExp / 2) :=
  bitLen_mono (quotientEst_le x)

theorem bitLen_r_le {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    bitLen x.r ≤ H + 1 := by
  apply Nat.size_le.mpr
  simpa [pow_succ, mul_comm] using x.hr_hi

theorem bitLen_scaleFactor (H cExp : ℕ) :
    bitLen (scaleFactor H cExp) = H + cExp + 1 := by
  unfold scaleFactor
  exact Nat.size_pow

theorem bitLen_d_le {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    bitLen x.d ≤ bitLen dMax :=
  bitLen_mono x.hd_le

theorem bitLen_twoR_le {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    bitLen (2 * x.r) ≤ H + 2 := by
  apply Nat.size_le.mpr
  have h : 2 * x.r < 2 * (2 * 2 ^ H) := Nat.mul_lt_mul_of_pos_left x.hr_hi (by decide)
  have hp : 2 ^ (H + 2) = 2 * (2 * 2 ^ H) := by rw [pow_add]; ring
  omega

theorem bitLen_mul_two_pow_le {a m e : ℕ} (ha : bitLen a ≤ m) :
    bitLen (a * 2 ^ e) ≤ m + e :=
  Nat.size_le.mpr (mul_pow_two_lt_pow (Nat.size_le.mp ha))

theorem bitLen_add_le {a b m : ℕ} (ha : bitLen a ≤ m) (hb : bitLen b ≤ m) :
    bitLen (a + b) ≤ m + 1 := by
  apply Nat.size_le.mpr
  have ha' : a < 2 ^ m := Nat.size_le.mp ha
  have hb' : b < 2 ^ m := Nat.size_le.mp hb
  rw [pow_succ]
  omega

theorem bitLen_mul_le {a b ma mb : ℕ} (ha : bitLen a ≤ ma) (hb : bitLen b ≤ mb) :
    bitLen (a * b) ≤ ma + mb := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.size_le.mp ha) (Nat.size_le.mp hb)

/-- General parametric lower bound on the literal root numerator: `Ω(H + cExp)`. -/
theorem literalRoot_bitLen_ge {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    2 * H + cExp + 1 ≤ bitLen (literalRoot x) := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_size.mpr
  unfold literalRoot scaleFactor
  apply Nat.le_sqrt.mpr
  have hr2 : 2 ^ H * 2 ^ H ≤ x.r * x.r := Nat.mul_self_le_mul_self x.hr_lo
  have hpow : 2 ^ (2 * H + cExp) * 2 ^ (2 * H + cExp) =
      (2 ^ H * 2 ^ H) * (2 ^ (H + cExp) * 2 ^ (H + cExp)) := by
    simp only [← pow_add]
    congr 1
    omega
  rw [hpow]
  exact Nat.mul_le_mul_right _ (hr2.trans (Nat.le_add_right _ _))

private theorem hexDigits_le (x : ℕ) : hexDigits x ≤ bitLen x + 1 := by
  unfold hexDigits; omega

private theorem hexDigits_ge {x m : ℕ} (h : m ≤ bitLen x) : (m + 3) / 4 ≤ hexDigits x := by
  unfold hexDigits; omega

private theorem bitLen_succ_le {u q : ℕ} (hu : bitLen u ≤ q) : bitLen (u + 1) ≤ q + 1 := by
  apply Nat.size_le.mpr
  have hu' : u < 2 ^ q := Nat.size_le.mp hu
  have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  rw [pow_succ]
  omega

/-- General parametric per-root `O(H + cExp + bitLen dMax)` production work bound. -/
theorem produceWork_le_general {H dMax cExp : ℕ} (x : NearSquare H dMax cExp) :
    let q := bitLen (dMax * 2 ^ cExp / 2)
    let b := bitLen dMax
    produceWork x ≤ (3 * q + 22) * (H + cExp + b + q + 4) := by
  intro q b
  have hr : bitLen x.r ≤ H + 1 := bitLen_r_le x
  have hd : bitLen x.d ≤ b := bitLen_d_le x
  have htwoR : bitLen (2 * x.r) ≤ H + 2 := bitLen_twoR_le x
  have ha : bitLen (x.d * scaleFactor H cExp / (2 * x.r)) ≤ q :=
    bitLen_quotientEst_le x
  have htwoRT : bitLen (2 * x.r * scaleFactor H cExp) ≤ (H + 2) + (H + cExp) :=
    bitLen_mul_two_pow_le htwoR
  have hinner : bitLen (2 * x.r * scaleFactor H cExp +
      x.d * scaleFactor H cExp / (2 * x.r)) ≤ (2 * H + cExp + q + 2) + 1 :=
    bitLen_add_le (by omega) (by omega)
  have hprod : bitLen ((x.d * scaleFactor H cExp / (2 * x.r)) *
      (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r))) ≤
      q + (2 * H + cExp + q + 3) :=
    bitLen_mul_le ha hinner
  have hrhs : bitLen (x.d * (scaleFactor H cExp * scaleFactor H cExp)) ≤ b + 2 * (H + cExp) := by
    have ht2 : scaleFactor H cExp * scaleFactor H cExp = 2 ^ (2 * (H + cExp)) := by
      unfold scaleFactor; rw [← pow_add]; congr 1; omega
    rw [ht2]
    exact bitLen_mul_two_pow_le hd
  have hrt : bitLen (x.r * scaleFactor H cExp) ≤ (H + 1) + (H + cExp) :=
    bitLen_mul_two_pow_le hr
  have hu : bitLen (if (x.d * scaleFactor H cExp / (2 * x.r)) *
      (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) ≤
      x.d * (scaleFactor H cExp * scaleFactor H cExp)
      then x.d * scaleFactor H cExp / (2 * x.r)
      else x.d * scaleFactor H cExp / (2 * x.r) - 1) ≤ q := by
    split_ifs
    · exact ha
    · exact (bitLen_mono (Nat.sub_le _ 1)).trans ha
  have hout : bitLen (x.r * scaleFactor H cExp +
      if (x.d * scaleFactor H cExp / (2 * x.r)) *
        (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) ≤
        x.d * (scaleFactor H cExp * scaleFactor H cExp)
      then x.d * scaleFactor H cExp / (2 * x.r)
      else x.d * scaleFactor H cExp / (2 * x.r) - 1) ≤ (2 * H + cExp + q + 1) + 1 :=
    bitLen_add_le (by omega) (by omega)
  have hhex := hexDigits_le (x.r * scaleFactor H cExp +
      if (x.d * scaleFactor H cExp / (2 * x.r)) *
        (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) ≤
        x.d * (scaleFactor H cExp * scaleFactor H cExp)
      then x.d * scaleFactor H cExp / (2 * x.r)
      else x.d * scaleFactor H cExp / (2 * x.r) - 1)
  unfold produceWork addCost subCost cmpCost shiftLeftCost mulSmallCost divSmallCost bitOutCost
  dsimp only
  set M := H + cExp + b + q + 4
  have hb1 : bitLen 1 = 1 := by decide
  have h1 : bitLen x.d + (H + cExp) + 1 ≤ M := by omega
  have h2 : bitLen x.r + 1 + 1 ≤ M := by omega
  have hm3 : (bitLen (x.d * scaleFactor H cExp / (2 * x.r)) + 1) *
      (bitLen (2 * x.r) + bitLen (x.d * scaleFactor H cExp / (2 * x.r)) + 1) ≤
      (q + 1) * M := Nat.mul_le_mul (by omega) (by omega)
  have h4 : bitLen (2 * x.r) + (H + cExp) + 1 ≤ 2 * M := by omega
  have h5 : max (bitLen (2 * x.r * scaleFactor H cExp))
      (bitLen (x.d * scaleFactor H cExp / (2 * x.r))) + 1 ≤ 2 * M := by omega
  have hm6 : (bitLen (x.d * scaleFactor H cExp / (2 * x.r)) + 1) *
      (bitLen (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) +
        bitLen (x.d * scaleFactor H cExp / (2 * x.r)) + 1) ≤ (q + 1) * (2 * M) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h7 : bitLen x.d + 2 * (H + cExp) + 1 ≤ 2 * M := by omega
  have h8 : max (bitLen ((x.d * scaleFactor H cExp / (2 * x.r)) *
      (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r))))
      (bitLen (x.d * (scaleFactor H cExp * scaleFactor H cExp))) + 1 ≤ 2 * M := by omega
  have h9 : max (bitLen (x.d * scaleFactor H cExp / (2 * x.r))) (bitLen 1) + 1 ≤ M := by omega
  have h10 : bitLen x.r + (H + cExp) + 1 ≤ 2 * M := by omega
  have h11 : max (bitLen (x.r * scaleFactor H cExp))
      (bitLen (if (x.d * scaleFactor H cExp / (2 * x.r)) *
        (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) ≤
        x.d * (scaleFactor H cExp * scaleFactor H cExp)
      then x.d * scaleFactor H cExp / (2 * x.r)
      else x.d * scaleFactor H cExp / (2 * x.r) - 1)) + 1 ≤ 2 * M := by omega
  have h12 : bitLen (x.r * scaleFactor H cExp +
      if (x.d * scaleFactor H cExp / (2 * x.r)) *
        (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) ≤
        x.d * (scaleFactor H cExp * scaleFactor H cExp)
      then x.d * scaleFactor H cExp / (2 * x.r)
      else x.d * scaleFactor H cExp / (2 * x.r) - 1) ≤ 2 * M := by omega
  have h13 : hexDigits (x.r * scaleFactor H cExp +
      if (x.d * scaleFactor H cExp / (2 * x.r)) *
        (2 * x.r * scaleFactor H cExp + x.d * scaleFactor H cExp / (2 * x.r)) ≤
        x.d * (scaleFactor H cExp * scaleFactor H cExp)
      then x.d * scaleFactor H cExp / (2 * x.r)
      else x.d * scaleFactor H cExp / (2 * x.r) - 1) ≤ 2 * M := by omega
  calc
    _ ≤ M + M + (q + 1) * M + 2 * M + 2 * M + (q + 1) * (2 * M) +
          2 * M + 2 * M + M + 2 * M + 2 * M + 2 * M + 2 * M := by omega
    _ = (3 * q + 22) * M := by ring

/-- General parametric per-root verification work bound for any correction `u` with
`bitLen u ≤ q`. -/
theorem verifyWork_le_general {H dMax cExp : ℕ} (x : NearSquare H dMax cExp)
    {u q : ℕ} (hu : bitLen u ≤ q) :
    let b := bitLen dMax
    verifyWork x u ≤ (4 * q + 28) * (H + cExp + b + q + 4) := by
  intro b
  have hr : bitLen x.r ≤ H + 1 := bitLen_r_le x
  have hd : bitLen x.d ≤ b := bitLen_d_le x
  have htwoR : bitLen (2 * x.r) ≤ H + 2 := bitLen_twoR_le x
  have htwoRT : bitLen (2 * x.r * scaleFactor H cExp) ≤ (H + 2) + (H + cExp) :=
    bitLen_mul_two_pow_le htwoR
  have hu1 : bitLen (u + 1) ≤ q + 1 := bitLen_succ_le hu
  have hloI : bitLen (2 * x.r * scaleFactor H cExp + u) ≤ 2 * H + cExp + q + 3 :=
    bitLen_add_le (by omega) (by omega)
  have hhiI : bitLen (2 * x.r * scaleFactor H cExp + (u + 1)) ≤ 2 * H + cExp + q + 3 :=
    bitLen_add_le (by omega) (by omega)
  have hloP : bitLen (u * (2 * x.r * scaleFactor H cExp + u)) ≤ q + (2 * H + cExp + q + 3) :=
    bitLen_mul_le hu hloI
  have hhiP : bitLen ((u + 1) * (2 * x.r * scaleFactor H cExp + (u + 1))) ≤
      (q + 1) + (2 * H + cExp + q + 3) :=
    bitLen_mul_le hu1 hhiI
  have hrhs : bitLen (x.d * (scaleFactor H cExp * scaleFactor H cExp)) ≤ b + 2 * (H + cExp) := by
    have ht2 : scaleFactor H cExp * scaleFactor H cExp = 2 ^ (2 * (H + cExp)) := by
      unfold scaleFactor; rw [← pow_add]; congr 1; omega
    rw [ht2]
    exact bitLen_mul_two_pow_le hd
  have hrt : bitLen (x.r * scaleFactor H cExp) ≤ (H + 1) + (H + cExp) :=
    bitLen_mul_two_pow_le hr
  have hout : bitLen (x.r * scaleFactor H cExp + u) ≤ 2 * H + cExp + q + 2 :=
    bitLen_add_le (by omega) (by omega)
  have hhex := hexDigits_le (x.r * scaleFactor H cExp + u)
  unfold verifyWork addCost cmpCost shiftLeftCost mulSmallCost bitOutCost
  dsimp only
  set M := H + cExp + b + q + 4
  have hb1 : bitLen 1 = 1 := by decide
  have hm1 : (bitLen u + 1) * (bitLen (2 * x.r * scaleFactor H cExp + u) + bitLen u + 1) ≤
      (q + 1) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (bitLen (u + 1) + 1) *
      (bitLen (2 * x.r * scaleFactor H cExp + (u + 1)) + bitLen (u + 1) + 1) ≤
      (q + 2) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ M + 2 * M + 2 * M + (q + 1) * (2 * M) + M + 2 * M + (q + 2) * (2 * M) +
          2 * M + 2 * M + 2 * M + 2 * M + 2 * M + 2 * M + 2 * M := by omega
    _ = (4 * q + 28) * M := by ring

/-- General parametric per-root storage bound in bits. -/
theorem storageBits_le_general {H dMax cExp : ℕ} (x : NearSquare H dMax cExp)
    {u q : ℕ} (hu : bitLen u ≤ q) :
    let b := bitLen dMax
    storageBits x u ≤ 14 * (H + cExp + b + q + 4) := by
  intro b
  have hr : bitLen x.r ≤ H + 1 := bitLen_r_le x
  have hd : bitLen x.d ≤ b := bitLen_d_le x
  have ht : bitLen (scaleFactor H cExp) = H + cExp + 1 := bitLen_scaleFactor H cExp
  have htwoR : bitLen (2 * x.r) ≤ H + 2 := bitLen_twoR_le x
  have htwoRT : bitLen (2 * x.r * scaleFactor H cExp) ≤ (H + 2) + (H + cExp) :=
    bitLen_mul_two_pow_le htwoR
  have hrhs : bitLen (x.d * (scaleFactor H cExp * scaleFactor H cExp)) ≤ b + 2 * (H + cExp) := by
    have ht2 : scaleFactor H cExp * scaleFactor H cExp = 2 ^ (2 * (H + cExp)) := by
      unfold scaleFactor; rw [← pow_add]; congr 1; omega
    rw [ht2]
    exact bitLen_mul_two_pow_le hd
  have hu1 : bitLen (u + 1) ≤ q + 1 := bitLen_succ_le hu
  have hloI : bitLen (2 * x.r * scaleFactor H cExp + u) ≤ 2 * H + cExp + q + 3 :=
    bitLen_add_le (by omega) (by omega)
  have hhiI : bitLen (2 * x.r * scaleFactor H cExp + u + 1) ≤ 2 * H + cExp + q + 4 := by
    have : 2 * x.r * scaleFactor H cExp + u + 1 =
        2 * x.r * scaleFactor H cExp + (u + 1) := by omega
    rw [this]
    exact bitLen_add_le (by omega) (by omega)
  have hloP : bitLen (u * (2 * x.r * scaleFactor H cExp + u)) ≤ q + (2 * H + cExp + q + 3) :=
    bitLen_mul_le hu hloI
  have hhiP : bitLen ((u + 1) * (2 * x.r * scaleFactor H cExp + u + 1)) ≤
      (q + 1) + (2 * H + cExp + q + 4) :=
    bitLen_mul_le hu1 hhiI
  have hrt : bitLen (x.r * scaleFactor H cExp) ≤ (H + 1) + (H + cExp) :=
    bitLen_mul_two_pow_le hr
  have hout : bitLen (x.r * scaleFactor H cExp + u) ≤ 2 * H + cExp + q + 2 :=
    bitLen_add_le (by omega) (by omega)
  unfold storageBits
  dsimp only
  omega

/-! ### Exact D-34 band specialization and matching `Θ(nH)` batch bounds (D-35) -/

/-- On the D-34 band (`H ≥ 9`, `2^H ≤ r < 2^(H+1)`, `d ≤ 4`, `t = 512 * 2^H`),
`residualOutput` computes the exact literal floor numerator. -/
theorem bandD34_exact {H : ℕ} (hH : 9 ≤ H) (x : BandD34 H) :
    residualOutput x = literalRoot x := by
  unfold residualOutput residualCorrection literalRoot
  rw [scaleFactor_nine]
  have hr_pos : 0 < x.r := lt_of_lt_of_le (two_pow_pos H) x.hr_lo
  have ht_pos : 0 < 512 * 2 ^ H := Nat.mul_pos (by decide) (two_pow_pos H)
  have hd_le_2r : x.d ≤ 2 * x.r := by
    have := x.hd_le; have := x.hr_lo
    have hR512 : 512 ≤ 2 ^ H := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hH
    omega
  have hclose : x.d * (512 * 2 ^ H) / (2 * x.r) ≤
      x.d * (512 * 2 ^ H) / (2 * x.r + 1) + 1 := by
    let n := Nat.sqrt ((x.r * x.r + x.d) * ((512 * 2 ^ H) * (512 * 2 ^ H)))
    have hbase : x.r * (512 * 2 ^ H) ≤ n := Nat.le_sqrt.mpr (by nlinarith)
    have heq : x.r * (512 * 2 ^ H) + (n - x.r * (512 * 2 ^ H)) = n := by omega
    exact (ResidualRoot.near_square_bit_envelope H x.r x.d (n - x.r * (512 * 2 ^ H))
      hH x.hr_lo x.hr_hi x.hd_le heq).2.2.2.2
  exact ResidualRoot.single_correction x.r x.d (512 * 2 ^ H) hr_pos ht_pos hd_le_2r hclose

/-- On the D-34 band, the exact correction satisfies `u ≤ 1024` (hence `bitLen u ≤ 11`). -/
theorem bandD34_correction_le {H : ℕ} (hH : 9 ≤ H) (x : BandD34 H) :
    residualCorrection x ≤ 1024 ∧ bitLen (residualCorrection x) ≤ 11 := by
  have heq : x.r * (512 * 2 ^ H) + residualCorrection x =
      Nat.sqrt ((x.r * x.r + x.d) * ((512 * 2 ^ H) * (512 * 2 ^ H))) := by
    simpa [residualOutput, literalRoot, scaleFactor_nine] using bandD34_exact hH x
  have hu : residualCorrection x ≤ 1024 :=
    (ResidualRoot.near_square_bit_envelope H x.r x.d (residualCorrection x)
      hH x.hr_lo x.hr_hi x.hd_le heq).1
  exact ⟨hu, Nat.size_le.mpr (by omega)⟩

/-- On the D-34 band, the literal output requires at least `2H + 10` binary bits. -/
theorem bandD34_output_bitLen_ge {H : ℕ} (hH : 9 ≤ H) (x : BandD34 H) :
    2 * H + 10 ≤ bitLen (literalRoot x) := by
  have heq : x.r * (512 * 2 ^ H) + residualCorrection x =
      Nat.sqrt ((x.r * x.r + x.d) * ((512 * 2 ^ H) * (512 * 2 ^ H))) := by
    simpa [residualOutput, literalRoot, scaleFactor_nine] using bandD34_exact hH x
  have h := (ResidualRoot.near_square_bit_envelope H x.r x.d (residualCorrection x)
    hH x.hr_lo x.hr_hi x.hd_le heq).2.2.1
  simpa [literalRoot, scaleFactor_nine, ← heq] using h

/-- Explicit constant for single-root D-34 production bit work (`O(H)`). -/
def prodConstD34 : ℕ := 264

/-- Explicit constant for single-root D-34 verification bit work (`O(H)`). -/
def verConstD34 : ℕ := 350

/-- Explicit constant for single-root D-34 storage bits (`O(H)`). -/
def memConstD34 : ℕ := 70

/-- Single-root `O(H)` upper bounds on the D-34 band. -/
theorem bandD34_single_upper {H : ℕ} (hH : 9 ≤ H) (x : BandD34 H) :
    produceWork x ≤ prodConstD34 * H ∧
      verifyWork x (residualCorrection x) ≤ verConstD34 * H ∧
      storageBits x (residualCorrection x) ≤ memConstD34 * H := by
  have hq : bitLen (4 * 2 ^ 9 / 2) = 11 := by decide
  have hb : bitLen 4 = 3 := by decide
  have hu : bitLen (residualCorrection x) ≤ 11 := (bandD34_correction_le hH x).2
  have hp := produceWork_le_general x
  have hv := verifyWork_le_general x hu
  have hs := storageBits_le_general x hu
  dsimp only at hp hv hs
  rw [hq, hb] at hp
  rw [hb] at hv hs
  refine ⟨?_, ?_, ?_⟩
  · unfold prodConstD34; omega
  · unfold verConstD34; omega
  · unfold memConstD34; omega

/-- Matching `Θ(nH)` theorem for a batch of `n` supplied near-squares in the D-34 band:
every literal output is exact, construction and independent verification both take `O(nH)`
elementary bit work and `O(nH)` stored bits, and writing the required `n` literal numerators
takes `Ω(nH)` binary bits and `Ω(nH)` hexadecimal digits. -/
theorem near_square_batch_theta_nH {n H : ℕ} (hH : 9 ≤ H) (xs : Fin n → BandD34 H) :
    (∀ i : Fin n, residualOutput (xs i) = literalRoot (xs i)) ∧
      (∑ i : Fin n, produceWork (xs i)) ≤ prodConstD34 * n * H ∧
      (∑ i : Fin n, verifyWork (xs i) (residualCorrection (xs i))) ≤ verConstD34 * n * H ∧
      (∑ i : Fin n, storageBits (xs i) (residualCorrection (xs i))) ≤ memConstD34 * n * H ∧
      n * (2 * H + 10) ≤ (∑ i : Fin n, bitOutCost (literalRoot (xs i))) ∧
      n * ((2 * H + 13) / 4) ≤ (∑ i : Fin n, hexDigits (literalRoot (xs i))) := by
  refine ⟨fun i ↦ bandD34_exact hH (xs i), ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ∑ i : Fin n, produceWork (xs i) ≤ ∑ _i : Fin n, prodConstD34 * H :=
        Finset.sum_le_sum fun i _ ↦ (bandD34_single_upper hH (xs i)).1
      _ = n * (prodConstD34 * H) := by simp
      _ = prodConstD34 * n * H := by ring
  · calc
      ∑ i : Fin n, verifyWork (xs i) (residualCorrection (xs i)) ≤
          ∑ _i : Fin n, verConstD34 * H :=
        Finset.sum_le_sum fun i _ ↦ (bandD34_single_upper hH (xs i)).2.1
      _ = n * (verConstD34 * H) := by simp
      _ = verConstD34 * n * H := by ring
  · calc
      ∑ i : Fin n, storageBits (xs i) (residualCorrection (xs i)) ≤
          ∑ _i : Fin n, memConstD34 * H :=
        Finset.sum_le_sum fun i _ ↦ (bandD34_single_upper hH (xs i)).2.2
      _ = n * (memConstD34 * H) := by simp
      _ = memConstD34 * n * H := by ring
  · calc
      n * (2 * H + 10) = ∑ _i : Fin n, (2 * H + 10) := by simp
      _ ≤ ∑ i : Fin n, bitOutCost (literalRoot (xs i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        unfold bitOutCost
        exact bandD34_output_bitLen_ge hH (xs i)
  · calc
      n * ((2 * H + 13) / 4) = ∑ _i : Fin n, ((2 * H + 13) / 4) := by simp
      _ ≤ ∑ i : Fin n, hexDigits (literalRoot (xs i)) :=
        Finset.sum_le_sum fun i _ ↦ hexDigits_ge (bandD34_output_bitLen_ge hH (xs i))

end OptimizationDynamics.Precision.ResidualBitWork
