/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.CDFTransfer
public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# General-grid uniform FTRL and cumulative Gini (CRPS) entropy

This module formalizes L-29 from `docs/research/uniform_sampling.md`:

1. **Negative cumulative Gini / CRPS regularizer.** On an arbitrary ordered finite grid
   `x_0 < ... < x_n` with positive gaps `d_i = x_{i+1} - x_i > 0`, span `S = ∑ d_i`, and
   radius `R > 0`, define
   `Φ_U(p) = R * ∑_i d_i * (P_i^2 - P_i)`,
   where `P_i = ∑_{j ≤ i} p_j` are prefix probabilities.
   We prove the exact CRPS/energy identity `−Φ_U(p)/R = ∑ d_i P_i (1 - P_i)`,
   exact quadratic Bregman identity, strong convexity in prefix coordinates,
   and existence of a maximizer of `t · p - Φ_U(p)` on `simplex (Fin (n + 1))`.
2. **Smoothness and general-grid spatial-energy regret bound.**
   For the conjugate `F_U(t) = max_{p ∈ Δ} (t · p - Φ_U(p))`:
   - `F_U(0) = R * S / 4` (attained at `(1/2, 0, ..., 0, 1/2)`),
   - `F_U(t) ≥ max_i t_i`,
   - One-step smoothness: `F_U(t + h) - F_U(t) - p · h ≤ (1 / (4R)) * ∑_i (h_{i+1} - h_i)^2 / d_i`,
   - Regret bound: `∑_t p_t · g_t - min_i C_{T,i} ≤ R*S / (4η) + (η / (4R)) * ∑_t E_x(g_t)`.
3. **Finite midpoint quantization and CDF transfer.**
     - With `M` midpoint sites `z_j = R * (2j + 1 - M) / M`, exact CDF discrepancy
     is `≤ 1 / (2M)` against the continuous uniform CDF on `[-R, R]`.
   - Combined with `CDFTransfer.abs_cumulativeLoss_sub_le`,
     `∑_t E_M[g_t] - min_i C_{T,i} ≤ R*S/(4η) + (η/(4R))*∑_t E_x(g_t) + (1/(2M))*∑_t V(g_t)`.
   - Exact integer atom count formula for `R = 1`:
     `K(r) = min M (max 0 ⌊(M * r + M + 1) / 2⌋)`.
   - Unit-grid, `R = S = 1` specialization at `η = 1 / √T`: `≤ √T / 2 + T / (2M)`.
   - Direct binary interval sampling expected bits for `M = 2^b`, `0 < K < M`:
     `E N = 2 - 2^{1 - (b - v₂(K))} < 2`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace OptimizationDynamics.UniformGridFTRL

/-- Prefix probability `P_i = ∑_{j ≤ i} p_j` for `i : Fin n` on `Fin (n + 1)`. -/
def prefixProb {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin (n + 1), if j.val ≤ i.val then p j else 0

/-- Negative cumulative Gini / CRPS regularizer `Φ_U(p) = R * ∑_i d_i * (P_i^2 - P_i)`. -/
def giniReg {n : ℕ} (d : Fin n → ℝ) (R : ℝ) (p : Fin (n + 1) → ℝ) : ℝ :=
  R * ∑ i : Fin n, d i * ((prefixProb p i) ^ 2 - prefixProb p i)

/-- Spatial loss energy `E_x(g) = ∑_i (g_{i+1} - g_i)^2 / d_i`. -/
noncomputable def spatialEnergy {n : ℕ} (d : Fin n → ℝ) (g : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, (g i.succ - g i.castSucc) ^ 2 / d i

/-- Discrete spatial variation `V(g) = ∑_i |g_{i+1} - g_i|`. -/
def variation {n : ℕ} (g : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, |g i.succ - g i.castSucc|

/-- Exact summation-by-parts identity on `Fin (n + 1)`:
for any two vectors `p, q` with equal total sum,
`∑_j h_j (q_j - p_j) = - ∑_i (h_{i+1} - h_i) (Q_i - P_i)`. -/
theorem dot_sub_eq_neg_sum_prefix {n : ℕ} (h p q : Fin (n + 1) → ℝ)
    (hmass : ∑ j : Fin (n + 1), p j = ∑ j : Fin (n + 1), q j) :
    ∑ j : Fin (n + 1), h j * (q j - p j) =
      - ∑ i : Fin n, (h i.succ - h i.castSucc) * (prefixProb q i - prefixProb p i) := by
  have htel (j : Fin (n + 1)) :
      h j = h 0 + ∑ i : Fin n, if i.val < j.val then h i.succ - h i.castSucc else 0 := by
    cases n with
    | zero =>
      have : j = 0 := Fin.eq_zero j
      subst this
      simp only [Fin.isValue, Fin.val_zero, not_lt_zero, ↓reduceIte, sum_const_zero, add_zero]
    | succ n =>
      have hcast : ∀ k : ℕ, (hk : k ≤ n + 1) →
          h ⟨k, by omega⟩ = h 0 + ∑ i : Fin n.succ,
            if i.val < k then h i.succ - h i.castSucc else 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have ih' := ihk (by omega)
          have hsum : (∑ i : Fin n.succ,
              if i.val < k + 1 then h i.succ - h i.castSucc else 0) =
              (∑ i : Fin n.succ, if i.val < k then h i.succ - h i.castSucc else 0) +
              (h ⟨k + 1, by omega⟩ - h ⟨k, by omega⟩) := by
            let kf : Fin n.succ := ⟨k, by omega⟩
            have hdiff : ∀ i : Fin n.succ,
                (if i.val < k + 1 then h i.succ - h i.castSucc else 0) -
                (if i.val < k then h i.succ - h i.castSucc else 0) =
                if i = kf then h kf.succ - h kf.castSucc else 0 := by
              intro i
              by_cases hi : i = kf
              · subst hi; simp [kf]
              · have hne : i.val ≠ k := fun he ↦ hi (Fin.ext he)
                by_cases hlt : i.val < k
                · simp [hi, hlt, Nat.lt_succ_of_lt hlt]
                · have hngt : ¬ i.val < k + 1 := by omega
                  simp [hi, hlt, hngt]
            have : (∑ i : Fin n.succ, if i.val < k + 1 then h i.succ - h i.castSucc else 0) -
                (∑ i : Fin n.succ, if i.val < k then h i.succ - h i.castSucc else 0) =
                h kf.succ - h kf.castSucc := by
              rw [← sum_sub_distrib]
              simp_rw [hdiff]
              simp
            have hkf1 : kf.succ = ⟨k + 1, by omega⟩ := rfl
            have hkf2 : kf.castSucc = ⟨k, by omega⟩ := rfl
            rw [hkf1, hkf2] at this
            linarith
          rw [hsum]
          linarith
      exact hcast j.val (by omega)
  have h1 : ∑ j : Fin (n + 1), h j * (q j - p j) =
      ∑ j : Fin (n + 1), (∑ i : Fin n, if i.val < j.val then h i.succ - h i.castSucc else 0) *
        (q j - p j) := by
    conv_lhs =>
      arg 2; ext j; rw [htel j, add_mul]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hmass, sub_self, mul_zero, zero_add]
  rw [h1]
  have hswap : ∑ j : Fin (n + 1),
        (∑ i : Fin n, if i.val < j.val then h i.succ - h i.castSucc else 0) * (q j - p j) =
      ∑ i : Fin n, (h i.succ - h i.castSucc) *
        (∑ j : Fin (n + 1), if i.val < j.val then q j - p j else 0) := by
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [hswap, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have hcomp : (∑ j : Fin (n + 1), if i.val < j.val then q j - p j else 0) =
      -(prefixProb q i - prefixProb p i) := by
    have hsplit : (∑ j : Fin (n + 1), if j.val ≤ i.val then q j - p j else 0) +
        (∑ j : Fin (n + 1), if i.val < j.val then q j - p j else 0) = 0 := by
      rw [← sum_add_distrib]
      have : ∀ j : Fin (n + 1),
          (if j.val ≤ i.val then q j - p j else 0) +
          (if i.val < j.val then q j - p j else 0) = q j - p j := by
        intro j
        by_cases hle : j.val ≤ i.val
        · simp [hle, not_lt.mpr hle]
        · simp [hle, lt_of_not_ge hle]
      simp_rw [this]
      rw [sum_sub_distrib, hmass, sub_self]
    have hpref : (∑ j : Fin (n + 1), if j.val ≤ i.val then q j - p j else 0) =
        prefixProb q i - prefixProb p i := by
      unfold prefixProb
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      split_ifs <;> ring
    linarith
  rw [hcomp]; ring

/-- **Exact quadratic Bregman identity for `giniReg`.** -/
theorem giniReg_quadratic_expansion {n : ℕ} (d : Fin n → ℝ) (R : ℝ)
    (p q : Fin (n + 1) → ℝ) :
    giniReg d R q - giniReg d R p =
      R * (∑ i : Fin n, d i * (2 * prefixProb p i - 1) * (prefixProb q i - prefixProb p i)) +
      R * (∑ i : Fin n, d i * (prefixProb q i - prefixProb p i) ^ 2) := by
  unfold giniReg
  rw [← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- **Strong convexity of `giniReg` around any simplex maximizer `p` of `t · · - Φ_U`.** -/
theorem giniReg_optimality_strong_convex {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {R : ℝ} (hR : 0 < R) (t : Fin (n + 1) → ℝ)
    {p q : Fin (n + 1) → ℝ} (hp : p ∈ simplex (Fin (n + 1))) (hq : q ∈ simplex (Fin (n + 1)))
    (hopt : ∀ r ∈ simplex (Fin (n + 1)),
      (∑ j, t j * r j) - giniReg d R r ≤ (∑ j, t j * p j) - giniReg d R p) :
    (∑ j, t j * (q j - p j)) - (giniReg d R q - giniReg d R p) ≤
      - R * ∑ i : Fin n, d i * (prefixProb q i - prefixProb p i) ^ 2 := by
  let lin : ℝ := (∑ j, t j * (q j - p j)) -
    R * ∑ i : Fin n, d i * (2 * prefixProb p i - 1) * (prefixProb q i - prefixProb p i)
  let quad : ℝ := R * ∑ i : Fin n, d i * (prefixProb q i - prefixProb p i) ^ 2
  have hlin_le : lin ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hquad_nn : 0 ≤ quad := by
      dsimp [quad]
      exact mul_nonneg hR.le (sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    have hcomb (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : α * lin - α ^ 2 * quad ≤ 0 := by
      let r : Fin (n + 1) → ℝ := fun j ↦ (1 - α) * p j + α * q j
      have hr : r ∈ simplex (Fin (n + 1)) :=
        convex_simplex hp hq (by linarith) hα0 (by ring)
      have hpr (i : Fin n) : prefixProb r i - prefixProb p i =
          α * (prefixProb q i - prefixProb p i) := by
        unfold prefixProb
        rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp [r]
        split_ifs <;> ring
      have hobj : (∑ j, t j * r j) - giniReg d R r - ((∑ j, t j * p j) - giniReg d R p) =
          α * lin - α ^ 2 * quad := by
        have hdot : (∑ j, t j * r j) - (∑ j, t j * p j) = α * ∑ j, t j * (q j - p j) := by
          rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intro j _; dsimp [r]; ring
        have hreg := giniReg_quadratic_expansion d R p r
        have hlin_eq :
            ∑ i : Fin n, d i * (2 * prefixProb p i - 1) * (prefixProb r i - prefixProb p i) =
            α * ∑ i : Fin n, d i * (2 * prefixProb p i - 1) *
              (prefixProb q i - prefixProb p i) := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; rw [hpr i]; ring
        have hq_eq : ∑ i : Fin n, d i * (prefixProb r i - prefixProb p i) ^ 2 =
            α ^ 2 * ∑ i : Fin n, d i * (prefixProb q i - prefixProb p i) ^ 2 := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; rw [hpr i]; ring
        rw [hlin_eq, hq_eq] at hreg
        dsimp [lin, quad]
        linarith
      linarith [hopt r hr]
    by_cases hq0 : quad = 0
    · have := hcomb 1 zero_le_one le_rfl; linarith
    · have hqpos : 0 < quad := lt_of_le_of_ne hquad_nn (Ne.symm hq0)
      let α := min 1 (lin / (2 * quad))
      have hα0 : 0 ≤ α := le_min zero_le_one (by positivity)
      have hα1 : α ≤ 1 := min_le_left _ _
      have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
      have hα_le : α * quad ≤ lin / 2 := by
        have := min_le_right 1 (lin / (2 * quad))
        calc α * quad ≤ (lin / (2 * quad)) * quad := mul_le_mul_of_nonneg_right this hqpos.le
          _ = lin / 2 := by field_simp
      have hc := hcomb α hα0 hα1
      nlinarith
  have hreg := giniReg_quadratic_expansion d R p q
  dsimp [lin, quad] at hlin_le
  linarith

/-- Continuity of `giniReg` on `Fin (n + 1) → ℝ`. -/
theorem continuous_giniReg {n : ℕ} (d : Fin n → ℝ) (R : ℝ) :
    Continuous (giniReg d R) := by
  unfold giniReg prefixProb
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul continuous_const
  have hc : Continuous fun p : Fin (n + 1) → ℝ ↦
      ∑ j : Fin (n + 1), if j.val ≤ i.val then p j else 0 :=
    continuous_finsetSum _ fun j _ ↦ by
      split_ifs
      · exact continuous_apply j
      · exact continuous_const
  exact (hc.pow 2).sub hc

/-- Existence of a simplex maximizer for `p ↦ t · p - Φ_U(p)` by compactness of `simplex`. -/
theorem exists_gini_maximizer {n : ℕ} (d : Fin n → ℝ) (R : ℝ) (t : Fin (n + 1) → ℝ) :
    ∃ p ∈ simplex (Fin (n + 1)), ∀ q ∈ simplex (Fin (n + 1)),
      (∑ j, t j * q j) - giniReg d R q ≤ (∑ j, t j * p j) - giniReg d R p := by
  have hne : (simplex (Fin (n + 1))).Nonempty := ⟨Pi.single 0 1, single_mem_simplex 0⟩
  have hcont : Continuous fun p : Fin (n + 1) → ℝ ↦ (∑ j, t j * p j) - giniReg d R p :=
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)).sub
      (continuous_giniReg d R)
  obtain ⟨p, hp, hmax⟩ := isCompact_simplex.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp, fun q hq ↦ hmax hq⟩

/-- The conjugate value `F_U(t) = sup_{p ∈ Δ} (t · p - Φ_U(p))`. -/
noncomputable def giniConj {n : ℕ} (d : Fin n → ℝ) (R : ℝ) (t : Fin (n + 1) → ℝ) : ℝ :=
  ⨆ p : simplex (Fin (n + 1)), (∑ j, t j * p.1 j) - giniReg d R p.1

/-- Characterization of `giniConj` at any maximizer `p`. -/
theorem giniConj_eq_of_isMax {n : ℕ} {d : Fin n → ℝ} {R : ℝ} {t : Fin (n + 1) → ℝ}
    {p : Fin (n + 1) → ℝ} (hp : p ∈ simplex (Fin (n + 1)))
    (hopt : ∀ q ∈ simplex (Fin (n + 1)),
      (∑ j, t j * q j) - giniReg d R q ≤ (∑ j, t j * p j) - giniReg d R p) :
    giniConj d R t = (∑ j, t j * p j) - giniReg d R p := by
  unfold giniConj
  have : Nonempty (simplex (Fin (n + 1))) := ⟨⟨p, hp⟩⟩
  apply le_antisymm
  · exact ciSup_le fun q ↦ hopt q.1 q.2
  · have hbdd : BddAbove (Set.range fun q : simplex (Fin (n + 1)) ↦
        (∑ j, t j * q.1 j) - giniReg d R q.1) :=
      ⟨(∑ j, t j * p j) - giniReg d R p, by rintro _ ⟨q, rfl⟩; exact hopt q.1 q.2⟩
    exact le_ciSup hbdd ⟨p, hp⟩

/-- `giniReg d R p ≥ -R * S / 4` for every simplex point `p`. -/
theorem giniReg_ge {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {R : ℝ} (hR : 0 ≤ R)
    (p : Fin (n + 1) → ℝ) :
    - R * (∑ i : Fin n, d i) / 4 ≤ giniReg d R p := by
  unfold giniReg
  have hsum : - (∑ i : Fin n, d i) / 4 ≤
      ∑ i : Fin n, d i * ((prefixProb p i) ^ 2 - prefixProb p i) := by
    have : - (∑ i : Fin n, d i) / 4 = ∑ i : Fin n, d i * (-1 / 4 : ℝ) := by
      rw [← sum_mul]; ring
    rw [this]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hd i)
    nlinarith [sq_nonneg (prefixProb p i - 1 / 2)]
  nlinarith

/-- At `t = 0`, `F_U(0) = R * S / 4` (for `n ≥ 1`, attained at `(1/2, 0, ..., 0, 1/2)`). -/
theorem giniConj_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {R : ℝ} (hR : 0 ≤ R) :
    giniConj d R 0 ≤ R * (∑ i : Fin n, d i) / 4 := by
  obtain ⟨p, hp, hopt⟩ := exists_gini_maximizer d R 0
  rw [giniConj_eq_of_isMax hp hopt]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_sub]
  linarith [giniReg_ge hd hR p]

/-- For every coordinate `i`, `giniReg` vanishes on the vertex `Pi.single i 1`. -/
theorem giniReg_single {n : ℕ} (d : Fin n → ℝ) (R : ℝ) (i : Fin (n + 1)) :
    giniReg d R (Pi.single i 1) = 0 := by
  unfold giniReg
  have hp (k : Fin n) : prefixProb (Pi.single i 1) k = 0 ∨ prefixProb (Pi.single i 1) k = 1 := by
    unfold prefixProb
    have hdiff : ∀ j : Fin (n + 1),
        (if j.val ≤ k.val then (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j else 0) =
        if j = i then (if i.val ≤ k.val then 1 else 0) else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hsum : (∑ j : Fin (n + 1),
        if j.val ≤ k.val then (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j else 0) =
        if i.val ≤ k.val then 1 else 0 := by
      simp_rw [hdiff]; simp
    rw [hsum]
    split_ifs <;> simp
  have hzero :
      ∑ k : Fin n, d k * ((prefixProb (Pi.single i 1) k) ^ 2 - prefixProb (Pi.single i 1) k) =
        0 := by
    apply sum_eq_zero
    intro k _
    rcases hp k with h | h <;> simp [h]
  rw [hzero, mul_zero]

/-- `F_U(t) ≥ max_i t_i` (every vertex has `Φ_U = 0`). -/
theorem le_giniConj {n : ℕ} (d : Fin n → ℝ) (R : ℝ) (t : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    t i ≤ giniConj d R t := by
  obtain ⟨p, hp, hopt⟩ := exists_gini_maximizer d R t
  rw [giniConj_eq_of_isMax hp hopt]
  have h := hopt (Pi.single i 1) (single_mem_simplex i)
  rw [giniReg_single, sub_zero] at h
  have hdot : ∑ j : Fin (n + 1), t j * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j = t i := by
    have : ∀ j : Fin (n + 1),
        t j * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j = if j = i then t i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [this]
    simp
  rwa [hdot] at h

/-- **One-step smoothness of `F_U` in spatial energy (L-29, eq. (2)).** -/
theorem giniConj_smoothness {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {R : ℝ} (hR : 0 < R) (t h : Fin (n + 1) → ℝ)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ simplex (Fin (n + 1)))
    (hopt : ∀ r ∈ simplex (Fin (n + 1)),
      (∑ j, t j * r j) - giniReg d R r ≤ (∑ j, t j * p j) - giniReg d R p) :
    giniConj d R (t + h) - giniConj d R t - (∑ j, p j * h j) ≤
      spatialEnergy d h / (4 * R) := by
  obtain ⟨q, hq, hoptq⟩ := exists_gini_maximizer d R (t + h)
  rw [giniConj_eq_of_isMax hq hoptq, giniConj_eq_of_isMax hp hopt]
  have hsc := giniReg_optimality_strong_convex hd hR t hp hq hopt
  have hgap :
      ((∑ j, (t + h) j * q j) - giniReg d R q) -
      ((∑ j, t j * p j) - giniReg d R p) - (∑ j, p j * h j) =
      ((∑ j, t j * (q j - p j)) - (giniReg d R q - giniReg d R p)) +
      (∑ j, h j * (q j - p j)) := by
    simp only [Pi.add_apply, add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
    have : ∑ j : Fin (n + 1), h j * p j = ∑ j : Fin (n + 1), p j * h j :=
      sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  rw [hgap]
  have hsbp := dot_sub_eq_neg_sum_prefix h p q (by rw [hp.2, hq.2])
  rw [hsbp]
  have hcs :
      (- ∑ i : Fin n, (h i.succ - h i.castSucc) * (prefixProb q i - prefixProb p i)) -
        R * ∑ i : Fin n, d i * (prefixProb q i - prefixProb p i) ^ 2 ≤
      spatialEnergy d h / (4 * R) := by
    unfold spatialEnergy
    have hdiv_sum : (∑ i : Fin n, (h i.succ - h i.castSucc) ^ 2 / d i) / (4 * R) =
        ∑ i : Fin n, (h i.succ - h i.castSucc) ^ 2 / d i / (4 * R) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [hdiv_sum, ← sum_neg_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have hdi : 0 < d i := hd i
    set δ := prefixProb q i - prefixProb p i
    set Δ := h i.succ - h i.castSucc
    have hsq : 0 ≤ (2 * R * d i * δ + Δ) ^ 2 / (4 * R * d i) := by positivity
    have hid : Δ ^ 2 / d i / (4 * R) - (-(Δ * δ) - R * (d i * δ ^ 2)) =
        (2 * R * d i * δ + Δ) ^ 2 / (4 * R * d i) := by
      field_simp
      ring
    linarith
  linarith

/-- **General-grid spatial-energy regret bound (L-29, eq. (3)).** -/
theorem gini_ftrl_regret_le {n T : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    (g : Fin T → Fin (n + 1) → ℝ)
    (p : Fin T → Fin (n + 1) → ℝ)
    (hp : ∀ t, p t ∈ simplex (Fin (n + 1)))
    (hopt : ∀ t, ∀ r ∈ simplex (Fin (n + 1)),
      (∑ j, (-η * ∑ s : Fin T, if s.val < t.val then g s j else 0) * r j) - giniReg d R r ≤
      (∑ j, (-η * ∑ s : Fin T, if s.val < t.val then g s j else 0) * p t j) - giniReg d R (p t))
    (iStar : Fin (n + 1)) :
    (∑ t : Fin T, ∑ j : Fin (n + 1), p t j * g t j) - (∑ t : Fin T, g t iStar) ≤
      R * (∑ i : Fin n, d i) / (4 * η) + (η / (4 * R)) * ∑ t : Fin T, spatialEnergy d (g t) := by
  let cum (k : ℕ) (j : Fin (n + 1)) : ℝ :=
    -η * ∑ s : Fin T, if s.val < k then g s j else 0
  have hstep (t : Fin T) :
      η * (∑ j : Fin (n + 1), p t j * g t j) ≤
        giniConj d R (cum t.val) - giniConj d R (cum (t.val + 1)) +
          η ^ 2 / (4 * R) * spatialEnergy d (g t) := by
    let h : Fin (n + 1) → ℝ := fun j ↦ -η * g t j
    have hcum_succ : cum (t.val + 1) = cum t.val + h := by
      ext j
      simp only [cum, h, Pi.add_apply]
      have hdiff : ∀ s : Fin T,
          (if s.val < t.val + 1 then g s j else 0) -
          (if s.val < t.val then g s j else 0) = if s = t then g t j else 0 := by
        intro s
        by_cases hs : s = t
        · subst hs; simp
        · have hne : s.val ≠ t.val := fun he ↦ hs (Fin.ext he)
          by_cases hlt : s.val < t.val
          · simp [hs, hlt, Nat.lt_succ_of_lt hlt]
          · simp [hs, hlt, (show ¬ s.val < t.val + 1 by omega)]
      have hsum : (∑ s : Fin T, if s.val < t.val + 1 then g s j else 0) =
          (∑ s : Fin T, if s.val < t.val then g s j else 0) + g t j := by
        have : (∑ s : Fin T, if s.val < t.val + 1 then g s j else 0) -
            (∑ s : Fin T, if s.val < t.val then g s j else 0) = g t j := by
          rw [← sum_sub_distrib]; simp_rw [hdiff]; simp
        linarith
      rw [hsum]; ring
    have hsm := giniConj_smoothness hd hR (cum t.val) h (hp t) (hopt t)
    rw [← hcum_succ] at hsm
    have hdot : ∑ j : Fin (n + 1), p t j * h j = -η * ∑ j : Fin (n + 1), p t j * g t j := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; dsimp [h]; ring
    have hen : spatialEnergy d h = η ^ 2 * spatialEnergy d (g t) := by
      unfold spatialEnergy
      rw [mul_sum]
      apply sum_congr rfl
      intro i _; dsimp [h]; ring
    rw [hdot, hen] at hsm
    have hrew : η ^ 2 * spatialEnergy d (g t) / (4 * R) =
        η ^ 2 / (4 * R) * spatialEnergy d (g t) := by ring
    linarith
  have htel : (∑ t : Fin T, (giniConj d R (cum t.val) - giniConj d R (cum (t.val + 1)))) =
      giniConj d R (cum 0) - giniConj d R (cum T) := by
    let f : ℕ → ℝ := fun k ↦ giniConj d R (cum k)
    have h := Finset.sum_range_sub' f T
    have heq : (∑ t : Fin T, (f t.val - f (t.val + 1))) = ∑ x ∈ range T, (f x - f (x + 1)) :=
      Fin.sum_univ_eq_sum_range (fun x ↦ f x - f (x + 1)) T
    exact heq.trans h
  have hsum := sum_le_sum fun t (_ : t ∈ univ) ↦ hstep t
  rw [← mul_sum, sum_add_distrib, ← mul_sum, htel] at hsum
  have hcum0 : cum 0 = 0 := by ext j; simp [cum]
  have h0 : giniConj d R (cum 0) ≤ R * (∑ i : Fin n, d i) / 4 := by
    rw [hcum0]; exact giniConj_zero (fun i ↦ (hd i).le) hR.le
  have hT : -η * (∑ t : Fin T, g t iStar) ≤ giniConj d R (cum T) := by
    have hle := le_giniConj d R (cum T) iStar
    have hcumT : cum T iStar = -η * ∑ t : Fin T, g t iStar := by
      simp [cum]
    rwa [hcumT] at hle
  have hη_bound : η * ((∑ t : Fin T, ∑ j : Fin (n + 1), p t j * g t j) -
      ∑ t : Fin T, g t iStar) ≤
      R * (∑ i : Fin n, d i) / 4 + η ^ 2 / (4 * R) * ∑ t : Fin T, spatialEnergy d (g t) := by
    linarith
  calc _ ≤ (R * (∑ i : Fin n, d i) / 4 +
        η ^ 2 / (4 * R) * ∑ t : Fin T, spatialEnergy d (g t)) / η :=
        (le_div_iff₀ hη).mpr (by linarith)
    _ = R * (∑ i : Fin n, d i) / (4 * η) +
        (η / (4 * R)) * ∑ t : Fin T, spatialEnergy d (g t) := by
        field_simp

/-! ### Finite midpoint uniform CDF and exact discrepancy `≤ 1 / (2M)` -/

/-- Continuous uniform CDF on `[-R, R]`. -/
noncomputable def uniformCDF (R r : ℝ) : ℝ :=
  max 0 (min 1 ((r + R) / (2 * R)))

/-- Midpoint `z_j = R * (2j + 1 - M) / M` for `j : Fin M`. -/
noncomputable def uniformMidpoint (R : ℝ) (M j : ℕ) : ℝ :=
  R * (2 * (j : ℝ) + 1 - (M : ℝ)) / (M : ℝ)

/-- Exact integer CDF atom count for `R = 1` (L-29, eq. (5)):
`K(r) = min M (max 0 ⌊(M * r + M + 1) / 2⌋)`. -/
noncomputable def uniformAtomCount (M : ℕ) (r : ℝ) : ℕ :=
  min M (Int.toNat (max 0 ⌊((M : ℝ) * r + (M : ℝ) + 1) / 2⌋))

/-- **Exact CDF atom count identity (L-29, eq. (5)).** For `M ≥ 1` and `R = 1`,
`uniformAtomCount M r` equals the exact number of midpoint sites `z_j ≤ r`. -/
theorem uniformAtomCount_eq_card {M : ℕ} (hM : 1 ≤ M) (r : ℝ) :
    uniformAtomCount M r =
      ((range M).filter fun j ↦ uniformMidpoint 1 M j ≤ r).card := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let t : ℝ := ((M : ℝ) * r + (M : ℝ) + 1) / 2
  have hiff (j : ℕ) : uniformMidpoint 1 M j ≤ r ↔ (j : ℝ) + 1 ≤ t := by
    unfold uniformMidpoint
    rw [one_mul, div_le_iff₀ hMpos]
    dsimp [t]
    constructor <;> intro h <;> linarith
  have hset : ((range M).filter fun j ↦ uniformMidpoint 1 M j ≤ r) =
      range (uniformAtomCount M r) := by
    ext j
    simp only [mem_filter, mem_range, hiff, uniformAtomCount]
    constructor
    · intro ⟨hjM, hjt⟩
      refine lt_min hjM ?_
      have hj1 : ((j + 1 : ℕ) : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; exact hjt)
      have hmax : ((j + 1 : ℕ) : ℤ) ≤ max 0 ⌊t⌋ := le_trans hj1 (le_max_right _ _)
      have hle_toNat : j + 1 ≤ Int.toNat (max 0 ⌊t⌋) := by
        have := (Int.ofNat_le.mp (hmax.trans_eq (Int.toNat_of_nonneg (le_max_left 0 _)).symm))
        exact this
      exact Nat.lt_of_succ_le hle_toNat
    · intro hj
      have hjM : j < M := lt_of_lt_of_le hj (min_le_left _ _)
      have hjt_nat : j < Int.toNat (max 0 ⌊t⌋) := lt_of_lt_of_le hj (min_le_right _ _)
      have hpos : (j + 1 : ℤ) ≤ max 0 ⌊t⌋ := by omega
      have hfl : ((j + 1 : ℤ) : ℝ) ≤ (⌊t⌋ : ℝ) := by
        have : (j + 1 : ℤ) ≤ ⌊t⌋ := by
          rcases le_max_iff.mp hpos with h0 | hfl
          · omega
          · exact hfl
        exact_mod_cast this
      exact ⟨hjM, by have := Int.floor_le t; push_cast at hfl; linarith⟩
  rw [hset, card_range]

/-- **Uniform midpoint CDF discrepancy `≤ 1 / (2M)` (L-29).** -/
theorem uniformMidpointCDF_discrepancy {M : ℕ} (hM : 1 ≤ M) (r : ℝ) :
    |(uniformAtomCount M r : ℝ) / (M : ℝ) - uniformCDF 1 r| ≤ 1 / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set t : ℝ := ((M : ℝ) * r + (M : ℝ) + 1) / 2
  set u : ℝ := (r + 1) / 2
  have htu : t = (M : ℝ) * u + 1 / 2 := by dsimp [t, u]; ring
  have hK : (uniformAtomCount M r : ℝ) = min (M : ℝ) (max 0 (⌊t⌋ : ℝ)) := by
    unfold uniformAtomCount
    rw [Nat.cast_min]
    congr 1
    by_cases h0 : 0 ≤ ⌊t⌋
    · rw [max_eq_right h0, max_eq_right (by exact_mod_cast h0)]
      exact_mod_cast Int.toNat_of_nonneg h0
    · push Not at h0
      rw [max_eq_left h0.le, max_eq_left (by exact_mod_cast h0.le)]
      simp
  have hCDF : uniformCDF 1 r = max 0 (min 1 u) := by
    unfold uniformCDF
    have heq : (r + 1) / (2 * 1) = u := by dsimp [u]; ring
    rw [heq]
  have hraw : |(⌊t⌋ : ℝ) - (M : ℝ) * u| ≤ 1 / 2 := by
    have hfl_le : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hfl_gt : t - 1 < (⌊t⌋ : ℝ) := Int.sub_one_lt_floor t
    rw [abs_le]
    constructor <;> linarith
  have hclamp : |min (M : ℝ) (max 0 (⌊t⌋ : ℝ)) - max 0 (min (M : ℝ) ((M : ℝ) * u))| ≤ 1 / 2 := by
    have hlip_max (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
      rw [abs_le]
      have ha1 : a - b ≤ |a - b| := le_abs_self _
      have ha2 : b - a ≤ |a - b| := by linarith [neg_le_abs (a - b)]
      constructor
      · by_cases ha : c ≤ a <;> by_cases hb : c ≤ b
        · rw [max_eq_right ha, max_eq_right hb]; linarith
        · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb)]; linarith
        · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb]; linarith
        · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb)]
          linarith [abs_nonneg (a - b)]
      · by_cases ha : c ≤ a <;> by_cases hb : c ≤ b
        · rw [max_eq_right ha, max_eq_right hb]; linarith
        · rw [max_eq_right ha, max_eq_left (le_of_not_ge hb)]; linarith
        · rw [max_eq_left (le_of_not_ge ha), max_eq_right hb]; linarith
        · rw [max_eq_left (le_of_not_ge ha), max_eq_left (le_of_not_ge hb)]
          linarith [abs_nonneg (a - b)]
    have hlip_min (a b c : ℝ) : |min c a - min c b| ≤ |a - b| := by
      rw [abs_le]
      have ha1 : a - b ≤ |a - b| := le_abs_self _
      have ha2 : b - a ≤ |a - b| := by linarith [neg_le_abs (a - b)]
      constructor
      · by_cases ha : c ≤ a <;> by_cases hb : c ≤ b
        · rw [min_eq_left ha, min_eq_left hb]; linarith [abs_nonneg (a - b)]
        · rw [min_eq_left ha, min_eq_right (le_of_not_ge hb)]; linarith
        · rw [min_eq_right (le_of_not_ge ha), min_eq_left hb]; linarith
        · rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb)]; linarith
      · by_cases ha : c ≤ a <;> by_cases hb : c ≤ b
        · rw [min_eq_left ha, min_eq_left hb]; linarith [abs_nonneg (a - b)]
        · rw [min_eq_left ha, min_eq_right (le_of_not_ge hb)]; linarith
        · rw [min_eq_right (le_of_not_ge ha), min_eq_left hb]; linarith
        · rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb)]; linarith
    have hcomm : min (M : ℝ) (max 0 ((M : ℝ) * u)) = max 0 (min (M : ℝ) ((M : ℝ) * u)) := by
      by_cases hu0 : (M : ℝ) * u ≤ 0
      · rw [max_eq_left hu0, min_eq_right hMpos.le, min_eq_right (hu0.trans hMpos.le),
          max_eq_left hu0]
      · push Not at hu0
        rw [max_eq_right hu0.le]
        exact (max_eq_right (le_min hMpos.le hu0.le)).symm
    rw [← hcomm]
    exact (hlip_min _ _ _).trans ((hlip_max _ _ _).trans hraw)
  have hMu : max 0 (min (M : ℝ) ((M : ℝ) * u)) / (M : ℝ) = max 0 (min 1 u) := by
    have h1 : min (M : ℝ) ((M : ℝ) * u) = (M : ℝ) * min 1 u := by
      rw [mul_min_of_nonneg _ _ hMpos.le, mul_one]
    have h2 : max 0 ((M : ℝ) * min 1 u) = (M : ℝ) * max 0 (min 1 u) := by
      rw [mul_max_of_nonneg _ _ hMpos.le, mul_zero]
    rw [h1, h2, mul_div_cancel_left₀ _ hMpos.ne']
  rw [hK, hCDF, ← hMu, ← sub_div, abs_div, abs_of_pos hMpos]
  calc _ ≤ (1 / 2) / (M : ℝ) := div_le_div_of_nonneg_right hclamp hMpos.le
    _ = 1 / (2 * (M : ℝ)) := by ring

/-- **Direct binary interval sampling expected bits (L-29).**
For `M = 2^b` and an interior cutoff `0 < K < M`, let `d = b - v₂(K)`.
The exact expected number of MSB-first prefix bits needed to separate the cutoff is
`∑_{l=0}^{d-1} 2^{-l} = 2 - 2^{1-d} < 2`. -/
theorem binary_cutoff_expected_bits {b K : ℕ} (hK0 : 0 < K) (hKM : K < 2 ^ b) :
    let d := b - padicValNat 2 K
    1 ≤ d ∧ ∑ l ∈ range d, (2 : ℝ)⁻¹ ^ l = 2 - 2 * (2 : ℝ)⁻¹ ^ d ∧
      ∑ l ∈ range d, (2 : ℝ)⁻¹ ^ l < 2 := by
  intro d
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow_dvd : 2 ^ padicValNat 2 K ∣ K := pow_padicValNat_dvd
  have hpow_le : 2 ^ padicValNat 2 K ≤ K := Nat.le_of_dvd hK0 hpow_dvd
  have hv_lt : padicValNat 2 K < b := by
    by_contra hge
    push Not at hge
    have : 2 ^ b ≤ 2 ^ padicValNat 2 K := Nat.pow_le_pow_right (by norm_num) hge
    omega
  have hsum : ∀ n : ℕ, ∑ l ∈ range n, (2 : ℝ)⁻¹ ^ l = 2 - 2 * (2 : ℝ)⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  refine ⟨by omega, hsum d, ?_⟩
  rw [hsum d]
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
  linarith

end OptimizationDynamics.UniformGridFTRL
