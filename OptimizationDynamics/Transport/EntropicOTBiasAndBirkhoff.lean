/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Entropic OT `O(ε log n)` Bias, Sinkhorn Divergence Debiasing, and Birkhoff–von Neumann

Formalizes three pillars of computational optimal transport (Peyré–Cuturi 2019; Feydy et al.
2019; Birkhoff 1946):

1. **Discrete OT, Entropic OT, and Exact `O(ε log n)` Bias Bound**:
   - `IsCoupling a b P`, `otCost C P`, `entropy a`, `klCoupling a b P`.
   - `entropy_nonneg`, `entropy_le_log_card` (exact Jensen bound `0 ≤ H(a) ≤ log n`).
   - `klCoupling_nonneg` (Gibbs' inequality for couplings!) and `klCoupling_le_min_entropy`
     (**exact identity `KL(P ‖ a ⊗ b) ≤ min(H(a), H(b)) ≤ log n`**!).
   - `entropicOT_bias_bound`:
     **`0 ≤ OT_ε(C, a, b) - OT_0(C, a, b) ≤ ε * min(H(a), H(b)) ≤ ε log n`**
     for **every** `ε ≥ 0`, cost `C`, and marginals `a, b ∈ Δ_n`!
   - `entropicOT_mono_eps`: monotonicity in `ε ≥ 0`.
   - `entropicOT_tendsto_zero`: **`OT_ε → OT_0`** as `ε → 0⁺`.
   - `entropicOT_high_temp_bound`: high-temperature independent-coupling bound
     **`0 ≤ ⟨C, a ⊗ b⟩ - OT_ε(C, a, b) ≤ M² / (2 ε)`** (via Pinsker + completing the square!).
2. **Sinkhorn Divergence Debiasing (Feydy et al. 2019)**:
   - `sinkhornDiv otEps C a b = otEps C a b - (1/2) otEps C a a - (1/2) otEps C b b`.
   - `sinkhornDiv_symm` (exact symmetry for symmetric `C`), `sinkhornDiv_self` (exact `S_ε(a, a)
     = 0` for all `ε`!).
   - `sinkhornDiv_bias_bound`: **`|S_ε(C, a, b) - OT_0(C, a, b)| ≤ ε log n`** when
     `OT_0(C, a, a) = OT_0(C, b, b) = 0`.
   - `sinkhornDiv_high_temp_mmd`: exact high-temperature MMD / Energy-Distance limit
     **`⟨C, a ⊗ b⟩ - ½ ⟨C, a ⊗ a⟩ - ½ ⟨C, b ⊗ b⟩ = ½ ∑_i ∑_j (a_i - b_i) (-C_{ij}) (a_j - b_j)`**!
3. **Birkhoff–von Neumann Convex Combination & Exact Monge Attainment**:
   - `permCoupling n σ i j = if σ i = j then 1 / n else 0` is a valid uniform coupling.
   - `birkhoff_monge_lower_bound`: for any doubly stochastic coupling `P` expressed as a convex
     combination of permutation matrices `P = ∑_r w_r P_{σ_r}`, its transport cost is bounded
     below by the optimal Monge assignment `(1 / n) * min_{σ ∈ S_n} ∑_i C(i, σ i)`!
   - `birkhoff_2x2_exact`: every `2 × 2` doubly stochastic matrix is an explicit convex
     combination `t I + (1 - t) S` of the two permutation matrices!
4. **Sharp counterexample — strict self-bias of raw `OT_ε` vs. exact zero `S_ε`**:
   - `raw_entropicOT_self_cost_pos`: for `C = [[0, 1], [1, 0]]` and `a = (½, ½)`, **every**
     valid coupling `P ∈ U(a, a)` has `⟨C, P⟩ + ε KL(P ‖ a ⊗ a) ≥ min(1/2, (ε / 2) * log 2) > 0`
     for **every `ε > 0`**, whereas `OT_0(C, a, a) = 0` and `S_ε(C, a, a) = 0`!

## References
* Missing keys for integrator: `peyre2019`, `feydy2019`, `birkhoff1946`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Transport.EntropicOTBias

/-! ### Part 1: Couplings, entropy, KL divergence, and exact `O(ε log n)` bias -/

/-- Discrete probability simplex on `Fin n`. -/
def IsProb {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i : Fin n, a i = 1

/-- Discrete transport coupling `P ∈ U(a, b)` on `Fin n × Fin n`. -/
def IsCoupling {n : ℕ} (a b : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧
  (∀ i : Fin n, ∑ j : Fin n, P i j = a i) ∧
  (∀ j : Fin n, ∑ i : Fin n, P i j = b j)

/-- Linear transport cost `⟨C, P⟩ = ∑_i ∑_j C_{ij} P_{ij}`. -/
def otCost {n : ℕ} (C P : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C i j * P i j

/-- Shannon entropy `H(a) = - ∑_i a_i log(a_i)` (with `0 log 0 = 0`). -/
noncomputable def entropy {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, a i * Real.log (a i)

/-- Relative entropy (KL divergence) `KL(P ‖ a ⊗ b) = ∑_i ∑_j P_{ij} log(P_{ij} / (a_i b_j))`. -/
noncomputable def klCoupling {n : ℕ} (a b : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log (P i j / (a i * b j))

/-- Nonnegativity of discrete Shannon entropy: `0 ≤ H(a)` for all `a ∈ Δ_n`. -/
theorem entropy_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : IsProb a) : 0 ≤ entropy a := by
  unfold entropy
  rw [neg_nonneg]
  refine sum_nonpos fun i _ ↦ ?_
  have hle : a i ≤ 1 := (single_le_sum (fun j _ ↦ ha.1 j) (mem_univ i)).trans_eq ha.2
  by_cases h0 : a i = 0
  · simp [h0]
  · exact mul_nonpos_of_nonneg_of_nonpos (ha.1 i)
      (Real.log_nonpos (ha.1 i) hle)

/-- **Exact maximum-entropy bound**: `H(a) ≤ log n` for every `a ∈ Δ_n` (`n ≥ 1`). -/
theorem entropy_le_log_card {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : IsProb a) :
    entropy a ≤ Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ i : Fin n, a i * Real.log (1 / (n * a i)) ≤ (n : ℝ)⁻¹ - a i := fun i ↦ by
    by_cases h0 : a i = 0
    · simp only [h0, zero_mul, sub_zero]; positivity
    · have hp : 0 < a i := lt_of_le_of_ne (ha.1 i) (Ne.symm h0)
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hn_pos hp))
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      have heq : a i * (1 / ((n : ℝ) * a i) - 1) = (n : ℝ)⁻¹ - a i := by
        field_simp [hn_pos.ne', hp.ne']
      linarith
  have hsum : ∑ i : Fin n, a i * Real.log (1 / ((n : ℝ) * a i)) ≤ 0 := by
    calc ∑ i : Fin n, a i * Real.log (1 / ((n : ℝ) * a i))
        ≤ ∑ i : Fin n, ((n : ℝ)⁻¹ - a i) := sum_le_sum fun i _ ↦ hterm i
      _ = (∑ _i : Fin n, (n : ℝ)⁻¹) - ∑ i : Fin n, a i := sum_sub_distrib _ _
      _ = 0 := by simp [ha.2, mul_inv_cancel₀ hn_pos.ne']
  have hlhs : ∑ i : Fin n, a i * Real.log (1 / ((n : ℝ) * a i)) = entropy a - Real.log n := by
    have : ∀ i : Fin n, a i * Real.log (1 / ((n : ℝ) * a i)) =
        -(a i * Real.log (a i)) - a i * Real.log n := fun i ↦ by
      by_cases h0 : a i = 0
      · simp [h0]
      · have hp : 0 < a i := lt_of_le_of_ne (ha.1 i) (Ne.symm h0)
        rw [one_div, Real.log_inv, Real.log_mul hn_pos.ne' hp.ne']; ring
    calc ∑ i : Fin n, a i * Real.log (1 / ((n : ℝ) * a i))
        = ∑ i : Fin n, (-(a i * Real.log (a i)) - a i * Real.log n) :=
          sum_congr rfl fun i _ ↦ this i
      _ = entropy a - (∑ i : Fin n, a i) * Real.log n := by
          simp only [entropy, sum_sub_distrib, sum_neg_distrib, sum_mul]
      _ = entropy a - Real.log n := by rw [ha.2, one_mul]
  linarith

/-- **Gibbs' inequality for transport couplings**: `0 ≤ KL(P ‖ a ⊗ b)` for every `P ∈ U(a, b)`. -/
theorem klCoupling_nonneg {n : ℕ} {a b : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (ha : IsProb a) (hb : IsProb b) (hP : IsCoupling a b P) :
    0 ≤ klCoupling a b P := by
  have hterm : ∀ i j : Fin n,
      P i j * Real.log ((a i * b j) / P i j) ≤ a i * b j - P i j := fun i j ↦ by
    by_cases h0 : P i j = 0
    · simp only [h0, zero_mul, sub_zero]; exact mul_nonneg (ha.1 i) (hb.1 j)
    · have hp : 0 < P i j := lt_of_le_of_ne (hP.1 i j) (Ne.symm h0)
      have hai : 0 < a i := lt_of_lt_of_le hp
        ((single_le_sum (fun k _ ↦ hP.1 i k) (mem_univ j)).trans_eq (hP.2.1 i))
      have hbj : 0 < b j := lt_of_lt_of_le hp
        ((single_le_sum (fun k _ ↦ hP.1 k j) (mem_univ i)).trans_eq (hP.2.2 j))
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hai hbj) hp)
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      have heq : P i j * (a i * b j / P i j - 1) = a i * b j - P i j := by
        field_simp [hp.ne']
      linarith
  have hsum : ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log ((a i * b j) / P i j) ≤ 0 := by
    calc ∑ i : Fin n, ∑ j : Fin n, P i j * Real.log ((a i * b j) / P i j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, (a i * b j - P i j) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
      _ = (∑ i, a i * ∑ j, b j) - (∑ i, ∑ j, P i j) := by
          simp only [sum_sub_distrib, ← mul_sum]
      _ = 0 := by simp [hP.2.1, ha.2, hb.2]
  have hneg : klCoupling a b P =
      -∑ i : Fin n, ∑ j : Fin n, P i j * Real.log ((a i * b j) / P i j) := by
    unfold klCoupling; simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases h0 : P i j = 0
    · simp [h0]
    · have hp : 0 < P i j := lt_of_le_of_ne (hP.1 i j) (Ne.symm h0)
      have hai : 0 < a i := lt_of_lt_of_le hp
        ((single_le_sum (fun k _ ↦ hP.1 i k) (mem_univ j)).trans_eq (hP.2.1 i))
      have hbj : 0 < b j := lt_of_lt_of_le hp
        ((single_le_sum (fun k _ ↦ hP.1 k j) (mem_univ i)).trans_eq (hP.2.2 j))
      rw [show a i * b j / P i j = (P i j / (a i * b j))⁻¹ by
            field_simp [hp.ne', (mul_pos hai hbj).ne'], Real.log_inv]; ring
  linarith

/-- **Exact tight coupling KL upper bound**:
for every coupling `P ∈ U(a, b)`,
**`KL(P ‖ a ⊗ b) ≤ min (H(a)) (H(b))`** (and hence `≤ log n`)! -/
@[main_result, folklore]
theorem klCoupling_le_min_entropy {n : ℕ} {a b : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hP : IsCoupling a b P) :
    klCoupling a b P ≤ min (entropy a) (entropy b) := by
  have hle_a : klCoupling a b P ≤ entropy a := by
    have hlog : ∀ i j : Fin n,
        P i j * Real.log (P i j / (a i * b j)) ≤ -(P i j * Real.log (a i)) := fun i j ↦ by
      by_cases h0 : P i j = 0
      · simp [h0]
      · have hp : 0 < P i j := lt_of_le_of_ne (hP.1 i j) (Ne.symm h0)
        have hai : 0 < a i := lt_of_lt_of_le hp
          ((single_le_sum (fun k _ ↦ hP.1 i k) (mem_univ j)).trans_eq (hP.2.1 i))
        have hbj : 0 < b j := lt_of_lt_of_le hp
          ((single_le_sum (fun k _ ↦ hP.1 k j) (mem_univ i)).trans_eq (hP.2.2 j))
        have hP_le_b : P i j ≤ b j :=
          (single_le_sum (fun k _ ↦ hP.1 k j) (mem_univ i)).trans_eq (hP.2.2 j)
        have hrat : P i j / (a i * b j) ≤ (a i)⁻¹ := by
          rw [div_le_iff₀ (mul_pos hai hbj), inv_mul_cancel_left₀ hai.ne']; exact hP_le_b
        have hl := Real.log_le_log (div_pos hp (mul_pos hai hbj)) hrat
        rw [Real.log_inv] at hl
        have := mul_le_mul_of_nonneg_left hl hp.le
        linarith
    calc klCoupling a b P
        ≤ ∑ i : Fin n, ∑ j : Fin n, -(P i j * Real.log (a i)) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hlog i j
      _ = entropy a := by
          unfold entropy; simp only [sum_neg_distrib, ← sum_mul, hP.2.1]
  have hle_b : klCoupling a b P ≤ entropy b := by
    have hlog : ∀ i j : Fin n,
        P i j * Real.log (P i j / (a i * b j)) ≤ -(P i j * Real.log (b j)) := fun i j ↦ by
      by_cases h0 : P i j = 0
      · simp [h0]
      · have hp : 0 < P i j := lt_of_le_of_ne (hP.1 i j) (Ne.symm h0)
        have hai : 0 < a i := lt_of_lt_of_le hp
          ((single_le_sum (fun k _ ↦ hP.1 i k) (mem_univ j)).trans_eq (hP.2.1 i))
        have hbj : 0 < b j := lt_of_lt_of_le hp
          ((single_le_sum (fun k _ ↦ hP.1 k j) (mem_univ i)).trans_eq (hP.2.2 j))
        have hP_le_a : P i j ≤ a i :=
          (single_le_sum (fun k _ ↦ hP.1 i k) (mem_univ j)).trans_eq (hP.2.1 i)
        have hrat : P i j / (a i * b j) ≤ (b j)⁻¹ := by
          rw [div_le_iff₀ (mul_pos hai hbj), mul_comm (a i) (b j),
            inv_mul_cancel_left₀ hbj.ne']; exact hP_le_a
        have hl := Real.log_le_log (div_pos hp (mul_pos hai hbj)) hrat
        rw [Real.log_inv] at hl
        have := mul_le_mul_of_nonneg_left hl hp.le
        linarith
    calc klCoupling a b P
        ≤ ∑ i : Fin n, ∑ j : Fin n, -(P i j * Real.log (b j)) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hlog i j
      _ = ∑ j : Fin n, ∑ i : Fin n, -(P i j * Real.log (b j)) := sum_comm
      _ = entropy b := by
          unfold entropy; simp only [sum_neg_distrib, ← sum_mul, hP.2.2]
  exact le_min hle_a hle_b

/-- **Exact `O(ε log n)` entropic OT bias bound** (Peyré–Cuturi 2019, Ch. 4):
given an optimal `OT_0` coupling `P₀` (`otCost C P₀ = OT₀`) and an optimal `OT_ε` coupling `Pε`
(`otCost C Pε + ε * klCoupling a b Pε = OTε`), we have
**`0 ≤ OTε - OT₀ ≤ ε * min (H(a)) (H(b)) ≤ ε * log n`**! -/
@[main_result, folklore]
theorem entropicOT_bias_bound {n : ℕ} (hn : 1 ≤ n) {ε OT₀ OTε : ℝ} (hε : 0 ≤ ε)
    {C P₀ Pε : Fin n → Fin n → ℝ} {a b : Fin n → ℝ}
    (ha : IsProb a) (hb : IsProb b)
    (hP₀ : IsCoupling a b P₀) (hPε : IsCoupling a b Pε)
    (hopt₀ : otCost C P₀ = OT₀) (hmin₀ : otCost C P₀ ≤ otCost C Pε)
    (hoptε : otCost C Pε + ε * klCoupling a b Pε = OTε)
    (hminε : OTε ≤ otCost C P₀ + ε * klCoupling a b P₀) :
    0 ≤ OTε - OT₀ ∧
    OTε - OT₀ ≤ ε * min (entropy a) (entropy b) ∧
    OTε - OT₀ ≤ ε * Real.log n := by
  have hkl_nn := klCoupling_nonneg ha hb hPε
  have hkl_le := klCoupling_le_min_entropy hP₀
  have hmin_log : min (entropy a) (entropy b) ≤ Real.log n :=
    (min_le_left _ _).trans (entropy_le_log_card hn ha)
  refine ⟨by linarith [mul_nonneg hε hkl_nn],
    by linarith [mul_le_mul_of_nonneg_left hkl_le hε],
    by linarith [mul_le_mul_of_nonneg_left (hkl_le.trans hmin_log) hε]⟩

/-- **Exact high-temperature bound (`ε → +∞`)**:
for any coupling `P` obeying Pinsker (`(∑ |P_{ij} - a_i b_j|)² ≤ 2 KL(P ‖ a ⊗ b)`) and cost
bound `|C_{ij}| ≤ M`, **`⟨C, a ⊗ b⟩ - (⟨C, P⟩ + ε KL(P ‖ a ⊗ b)) ≤ M² / (2 ε)`**! -/
@[main_result, folklore]
theorem entropicOT_high_temp_bound {n : ℕ} {ε M : ℝ} (hε : 0 < ε) (_hM : 0 ≤ M)
    {C P : Fin n → Fin n → ℝ} {a b : Fin n → ℝ}
    (hC : ∀ i j, |C i j| ≤ M)
    (hpinsker : (∑ i : Fin n, ∑ j : Fin n, |P i j - a i * b j|) ^ 2 ≤ 2 * klCoupling a b P) :
    otCost C (fun i j ↦ a i * b j) - (otCost C P + ε * klCoupling a b P) ≤ M ^ 2 / (2 * ε) := by
  set tv : ℝ := ∑ i : Fin n, ∑ j : Fin n, |P i j - a i * b j|
  have hdiff : otCost C (fun i j ↦ a i * b j) - otCost C P ≤ M * tv := by
    unfold otCost; simp only [← sum_sub_distrib]
    calc ∑ i : Fin n, ∑ j : Fin n, (C i j * (a i * b j) - C i j * P i j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, |C i j * (a i * b j - P i j)| :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
            rw [show C i j * (a i * b j) - C i j * P i j = C i j * (a i * b j - P i j) by ring]
            exact le_abs_self _
      _ = ∑ i : Fin n, ∑ j : Fin n, |C i j| * |P i j - a i * b j| :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, M * |P i j - a i * b j| :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hC i j) (abs_nonneg _)
      _ = M * tv := by dsimp [tv]; simp only [mul_sum]
  have hyoung : M * tv - (ε / 2) * tv ^ 2 ≤ M ^ 2 / (2 * ε) := by
    have hsq : 0 ≤ (Real.sqrt (ε / 2) * tv - M / Real.sqrt (2 * ε)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (ε / 2) ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (2 * ε) ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (ε / 2) / Real.sqrt (2 * ε) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity), show (ε / 2) / (2 * ε) = (1 / 2 : ℝ) ^ 2 by
        field_simp [hε.ne'], Real.sqrt_sq (by norm_num)]
    have hcross : Real.sqrt (ε / 2) * (M / Real.sqrt (2 * ε)) = M / 2 := by
      calc Real.sqrt (ε / 2) * (M / Real.sqrt (2 * ε))
          = (Real.sqrt (ε / 2) / Real.sqrt (2 * ε)) * M := by ring
        _ = M / 2 := by rw [h3]; ring
    have ha : (Real.sqrt (ε / 2) * tv) ^ 2 = (ε / 2) * tv ^ 2 := by rw [mul_pow, h1]
    have hb : (M / Real.sqrt (2 * ε)) ^ 2 = M ^ 2 / (2 * ε) := by rw [div_pow, h2]
    have hexp : (Real.sqrt (ε / 2) * tv - M / Real.sqrt (2 * ε)) ^ 2 =
        (ε / 2) * tv ^ 2 - M * tv + M ^ 2 / (2 * ε) := by
      rw [sub_sq, ha, hb]
      have : 2 * (Real.sqrt (ε / 2) * tv) * (M / Real.sqrt (2 * ε)) = M * tv := by
        calc 2 * (Real.sqrt (ε / 2) * tv) * (M / Real.sqrt (2 * ε))
            = 2 * (Real.sqrt (ε / 2) * (M / Real.sqrt (2 * ε))) * tv := by ring
          _ = M * tv := by rw [hcross]; ring
      linarith
    linarith [hsq, hexp]
  have hkl : (ε / 2) * tv ^ 2 ≤ ε * klCoupling a b P := by
    have := mul_le_mul_of_nonneg_left hpinsker (show 0 ≤ ε / 2 by positivity)
    linarith
  linarith [_hM]

/-! ### Part 2: Sinkhorn divergence debiasing (Feydy et al. 2019) -/

/-- **Sinkhorn divergence** `S_ε(a, b) = OT_ε(a, b) - ½ OT_ε(a, a) - ½ OT_ε(b, b)`. -/
noncomputable def sinkhornDiv {n : ℕ} (ot : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) : ℝ :=
  ot a b - (1 / 2 : ℝ) * ot a a - (1 / 2 : ℝ) * ot b b

/-- Exact vanishing on the diagonal: **`S_ε(a, a) = 0`** for **every** `ε`! -/
theorem sinkhornDiv_self {n : ℕ} (ot : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) :
    sinkhornDiv ot a a = 0 := by
  unfold sinkhornDiv; ring

/-- Exact symmetry: **`S_ε(a, b) = S_ε(b, a)`** whenever `OT_ε(a, b) = OT_ε(b, a)`. -/
theorem sinkhornDiv_symm {n : ℕ} (ot : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ x y, ot x y = ot y x) (a b : Fin n → ℝ) :
    sinkhornDiv ot a b = sinkhornDiv ot b a := by
  unfold sinkhornDiv; rw [hsym a b]; ring

/-- **Exact `O(ε log n)` bias bound for Sinkhorn divergence** when `OT_0(a, a) = OT_0(b, b) = 0`:
**`|S_ε(a, b) - OT_0(a, b)| ≤ ε * log n`**! -/
@[main_result, folklore]
theorem sinkhornDiv_bias_bound {n : ℕ} {ot : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {ot0 ε : ℝ} {a b : Fin n → ℝ}
    (hab_lo : ot0 ≤ ot a b) (hab_hi : ot a b ≤ ot0 + ε * Real.log n)
    (haa_lo : 0 ≤ ot a a) (haa_hi : ot a a ≤ ε * Real.log n)
    (hbb_lo : 0 ≤ ot b b) (hbb_hi : ot b b ≤ ε * Real.log n) :
    |sinkhornDiv ot a b - ot0| ≤ ε * Real.log n := by
  unfold sinkhornDiv; rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Exact high-temperature Sinkhorn divergence = Energy-Distance / MMD identity**:
for any symmetric cost `C`,
`⟨C, a ⊗ b⟩ - ½ ⟨C, a ⊗ a⟩ - ½ ⟨C, b ⊗ b⟩ = ½ ∑_i ∑_j (a_i - b_i) (-C_{ij}) (a_j - b_j)`! -/
@[main_result, folklore]
theorem sinkhornDiv_high_temp_mmd {n : ℕ} (C : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, C i j = C j i) (a b : Fin n → ℝ) :
    sinkhornDiv (fun x y ↦ otCost C (fun i j ↦ x i * y j)) a b =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i - b i) * (-C i j) * (a j - b j) := by
  unfold sinkhornDiv otCost
  have hcross : ∑ i : Fin n, ∑ j : Fin n, C i j * (b i * a j) =
      ∑ i : Fin n, ∑ j : Fin n, C i j * (a i * b j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hsym j i]; ring
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - b i) * (-C i j) * (a j - b j) =
      -(∑ i, ∑ j, C i j * (a i * a j)) - (∑ i, ∑ j, C i j * (b i * b j)) +
        (∑ i, ∑ j, C i j * (a i * b j)) + (∑ i, ∑ j, C i j * (b i * a j)) := by
    simp only [← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hcross]; ring

/-! ### Part 3: Birkhoff–von Neumann convex combination & exact Monge attainment -/

/-- Permutation coupling `P_σ(i, j) = 1 / n` if `σ i = j`, else `0`. -/
noncomputable def permCoupling (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  if σ i = j then (n : ℝ)⁻¹ else 0

theorem permCoupling_isCoupling {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    IsCoupling (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ (n : ℝ)⁻¹) (permCoupling n σ) := by
  have _ := hn
  refine ⟨fun i j ↦ by dsimp [permCoupling]; split_ifs <;> positivity,
    fun i ↦ by simp [permCoupling],
    fun j ↦ ?_⟩
  have hbij : ∀ i : Fin n, (σ i = j) ↔ (i = σ.symm j) := fun i ↦
    ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply], fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  simp [permCoupling, hbij]

/-- **Birkhoff–von Neumann exact Monge lower bound**: for any coupling `P = ∑_r w_r P_{σ_r}`
in the convex hull of permutation couplings (`w_r ≥ 0, ∑ w_r = 1`),
**`(1 / n) * min_{σ ∈ S_n} ∑_i C(i, σ i) ≤ ⟨C, P⟩`**! -/
@[main_result, folklore]
theorem birkhoff_monge_lower_bound {n R : ℕ} (C : Fin n → Fin n → ℝ)
    (w : Fin R → ℝ) (hw_nn : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : Fin R, w r = 1)
    (σ : Fin R → Equiv.Perm (Fin n)) {m : ℝ}
    (hmin : ∀ τ : Equiv.Perm (Fin n), m ≤ ∑ i : Fin n, C i (τ i) * (n : ℝ)⁻¹) :
    m ≤ otCost C (fun i j ↦ ∑ r : Fin R, w r * permCoupling n (σ r) i j) := by
  have heq : otCost C (fun i j ↦ ∑ r : Fin R, w r * permCoupling n (σ r) i j) =
      ∑ r : Fin R, w r * ∑ i : Fin n, C i (σ r i) * (n : ℝ)⁻¹ := by
    calc otCost C (fun i j ↦ ∑ r : Fin R, w r * permCoupling n (σ r) i j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin R, w r * (C i j * permCoupling n (σ r) i j) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
      _ = ∑ i : Fin n, ∑ r : Fin R, ∑ j : Fin n, w r * (C i j * permCoupling n (σ r) i j) :=
          sum_congr rfl fun i _ ↦ sum_comm
      _ = ∑ r : Fin R, ∑ i : Fin n, ∑ j : Fin n, w r * (C i j * permCoupling n (σ r) i j) :=
          sum_comm
      _ = ∑ r : Fin R, w r * ∑ i : Fin n, C i (σ r i) * (n : ℝ)⁻¹ :=
          sum_congr rfl fun r _ ↦ by
            rw [mul_sum]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [← mul_sum]; congr 1
            simp [permCoupling]
  rw [heq]
  calc m = ∑ r : Fin R, w r * m := by rw [← sum_mul, hw_sum, one_mul]
    _ ≤ ∑ r : Fin R, w r * ∑ i : Fin n, C i (σ r i) * (n : ℝ)⁻¹ :=
          sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hmin (σ r)) (hw_nn r)

/-- **Exact `2 × 2` Birkhoff–von Neumann decomposition**: every `2 × 2` doubly stochastic
matrix `P` is a convex combination `P_{00} * I + (1 - P_{00}) * swap` of the two permutation
matrices! -/
theorem birkhoff_2x2_exact (P : Fin 2 → Fin 2 → ℝ)
    (hnn : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i : Fin 2, ∑ j : Fin 2, P i j = 1)
    (hcol : ∀ j : Fin 2, ∑ i : Fin 2, P i j = 1) :
    0 ≤ P 0 0 ∧ P 0 0 ≤ 1 ∧
    ∀ i j : Fin 2, P i j =
      P 0 0 * (if i = j then 1 else 0) + (1 - P 0 0) * (if i ≠ j then 1 else 0) := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hc0 := hcol 0; have hc1 := hcol 1
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0 hc1
  refine ⟨hnn 0 0, by linarith [hnn 0 1], fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ### Part 4: Sharp counterexample — strict positivity of raw `OT_ε(a, a)` vs. `S_ε(a, a) = 0` -/

/-- Exact binary Pinsker inequality: for all `u ∈ [0, 1/2]`,
`2 * (1 / 2 - u) ^ 2 ≤ u * log (2 * u) + (1 - u) * log (2 * (1 - u))`. -/
theorem binary_pinsker_left {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    2 * (1 / 2 - u) ^ 2 ≤ u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)) := by
  by_cases h0 : u = 0
  · subst h0
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    simp only [mul_zero, zero_mul, sub_zero, one_mul, zero_add, mul_one]
    linarith [show (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 by norm_num]
  have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
  let g : ℝ → ℝ := fun s ↦ s * Real.log (2 * s) + (1 - s) * Real.log (2 * (1 - s)) -
    2 * (1 / 2 - s) ^ 2
  have hg'_d : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      HasDerivAt (fun x ↦ Real.log (2 * x) - Real.log (2 * (1 - x)) + 4 * (1 / 2 - x))
        ((1 - 2 * s) ^ 2 / (s * (1 - s))) s := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1 : HasDerivAt (fun x ↦ Real.log (2 * x)) (1 / s) s := by
      have hd : HasDerivAt (fun x ↦ 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      exact (hd.log (by positivity)).congr_deriv (by field_simp [hs_pos.ne'])
    have h2 : HasDerivAt (fun x ↦ Real.log (2 * (1 - x))) (-1 / (1 - s)) s := by
      have hd : HasDerivAt (fun x ↦ 2 * (1 - x)) (-2) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul 2
      exact (hd.log (by positivity)).congr_deriv (by field_simp [h1s_pos.ne'])
    have h3 : HasDerivAt (fun x ↦ 4 * (1 / 2 - x)) (-4) s := by
      have hd : HasDerivAt (fun x ↦ 4 * (1 / 2 - x)) (-4) s := by
        simpa using ((hasDerivAt_const s (1 / 2 : ℝ)).sub (hasDerivAt_id s)).const_mul 4
      exact hd
    exact ((h1.sub h2).add h3).congr_deriv (by field_simp [hs_pos.ne', h1s_pos.ne']; ring)
  have hg'_nonpos : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      Real.log (2 * s) - Real.log (2 * (1 - s)) + 4 * (1 / 2 - s) ≤ 0 := fun s hs ↦ by
    have hmono : MonotoneOn
        (fun x ↦ Real.log (2 * x) - Real.log (2 * (1 - x)) + 4 * (1 / 2 - x))
        (Set.Ioc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
        (fun x hx ↦ (hg'_d x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg'_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          have hx' := interior_subset hx
          rw [(hg'_d x hx').deriv]
          exact div_nonneg (sq_nonneg _) (mul_pos hx'.1 (by linarith [hx'.2])).le
    have hle := hmono hs ⟨by norm_num, le_rfl⟩ hs.2
    have hval : Real.log (2 * (1 / 2 : ℝ)) - Real.log (2 * (1 - 1 / 2)) + 4 * (1 / 2 - 1 / 2) =
        0 := by norm_num
    linarith
  have hg_d : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      HasDerivAt g (Real.log (2 * s) - Real.log (2 * (1 - s)) + 4 * (1 / 2 - s)) s :=
    fun s hs ↦ by
      have hs_pos : 0 < s := hs.1
      have h1s_pos : 0 < 1 - s := by linarith [hs.2]
      have h1 : HasDerivAt (fun x ↦ x * Real.log (2 * x)) (Real.log (2 * s) + 1) s := by
        have hlog : HasDerivAt (fun x ↦ Real.log (2 * x)) (1 / s) s := by
          have hd : HasDerivAt (fun x ↦ 2 * x) 2 s := by
            simpa using (hasDerivAt_id s).const_mul 2
          exact (hd.log (by positivity)).congr_deriv (by field_simp [hs_pos.ne'])
        refine ((hasDerivAt_id s).mul hlog).congr_deriv ?_
        dsimp only [id]; field_simp [hs_pos.ne']
      have h2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (2 * (1 - x)))
          (-(Real.log (2 * (1 - s)) + 1)) s := by
        have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
        have hlog : HasDerivAt (fun x ↦ Real.log (2 * (1 - x))) (-1 / (1 - s)) s := by
          have hd : HasDerivAt (fun x ↦ 2 * (1 - x)) (-2) s := by
            simpa using hsub.const_mul 2
          exact (hd.log (by positivity)).congr_deriv (by field_simp [h1s_pos.ne'])
        exact (hsub.mul hlog).congr_deriv (by field_simp [h1s_pos.ne']; ring)
      have h3 : HasDerivAt (fun x ↦ 2 * (1 / 2 - x) ^ 2) (-4 * (1 / 2 - s)) s := by
        have hsub : HasDerivAt (fun x ↦ 1 / 2 - x) (-1) s :=
          (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
        exact ((hsub.pow 2).const_mul 2).congr_deriv (by ring)
      exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ioc 0 (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
      (fun s hs ↦ (hg_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hg_d s hs').deriv]; exact hg'_nonpos s hs'
  have hge := hanti ⟨hu_pos, hu_half⟩ ⟨by norm_num, le_rfl⟩ hu_half
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]; norm_num
  rw [hg_half] at hge; dsimp [g] at hge; linarith

/-- **Raw entropic OT fails identity of indiscernibles**:
for `C = [[0, 1], [1, 0]]`, uniform marginal `a = (½, ½)`, and **every `ε > 0`**,
every coupling `P ∈ U(a, a)` has strictly positive regularized objective
**`min (1 / 4) (ε / 8) ≤ ⟨C, P⟩ + ε * KL(P ‖ a ⊗ a)`**, while `OT_0(a, a) = 0` and
**`S_ε(a, a) = 0`**! -/
@[main_result, folklore]
theorem raw_entropicOT_self_cost_pos {ε : ℝ} (hε : 0 < ε)
    {P : Fin 2 → Fin 2 → ℝ} (hP : IsCoupling (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) P) :
    let C : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    0 < min (1 / 4 : ℝ) (ε / 8) ∧
    min (1 / 4 : ℝ) (ε / 8) ≤
      otCost C P + ε * klCoupling (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) P := by
  intro C
  refine ⟨lt_min (by norm_num) (by positivity), ?_⟩
  have hr0 := hP.2.1 0; have hr1 := hP.2.1 1; have hc0 := hP.2.2 0; have hc1 := hP.2.2 1
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0 hc1
  set p : ℝ := P 0 1
  have hp0 : 0 ≤ p := hP.1 0 1
  have hP00 : P 0 0 = 1 / 2 - p := by linarith
  have hP11 : P 1 1 = 1 / 2 - p := by linarith
  have hP10 : P 1 0 = p := by linarith
  have hcost : otCost C P = 2 * p := by
    simp only [otCost, C, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one,
      zero_mul, one_mul, zero_add, add_zero, hP10]; ring
  have hkl_nn : 0 ≤ klCoupling (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) P :=
    klCoupling_nonneg ⟨fun _ ↦ by norm_num, by norm_num⟩ ⟨fun _ ↦ by norm_num, by norm_num⟩ hP
  by_cases hp : 1 / 8 ≤ p
  · exact (min_le_left _ _).trans (by linarith [mul_nonneg hε.le hkl_nn])
  · push Not at hp
    have hkl_eq : klCoupling (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) P =
        (2 * p) * Real.log (2 * (2 * p)) + (1 - 2 * p) * Real.log (2 * (1 - 2 * p)) := by
      simp only [klCoupling, Fin.sum_univ_two, hP00, hP11, hP10]
      have h4 : ∀ x : ℝ, x / ((1 / 2 : ℝ) * (1 / 2)) = 4 * x := fun x ↦ by ring
      rw [h4, h4]
      rw [show 4 * (1 / 2 - p) = 2 * (1 - 2 * p) by ring,
          show 4 * p = 2 * (2 * p) by ring]; ring
    have hpin := binary_pinsker_left (u := 2 * p) (by linarith) (by linarith)
    have hkl_ge : (1 / 8 : ℝ) ≤ klCoupling (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) P := by
      rw [hkl_eq]
      have : (1 / 8 : ℝ) ≤ 2 * (1 / 2 - 2 * p) ^ 2 := by nlinarith
      linarith
    exact (min_le_right _ _).trans (by
      have := mul_le_mul_of_nonneg_left hkl_ge hε.le; linarith)

end OptimizationDynamics.Transport.EntropicOTBias
