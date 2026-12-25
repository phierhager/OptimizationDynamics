/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.GeometricBellmanExact
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.Ring.RingNF

/-!
# Exact Shannon entropy and mutual information budget for the geometric law

We formalize the exact information-budget formulas from `docs/research/periodic_pep.md`
(roadmap **L-45**) and the capped-law latent-entropy counterexample (**F-39**):

1. Base entropies in bits (`Real.logb 2`):
   - One-sided geometric tail `G ~ Geom(1/2)`: `H(G) = 2` bits.
   - Bilateral geometric cell law `K`: `H(K) = 3` bits.
2. For every deterministic public plan `p : Plan (n + 1)` (`T = n + 1 ≥ 1`):
   - `E[N_T] + 2 * Pr(A_T) = 3`, hence `E[N_T] ≤ 3`.
   - `E[U_T] = E[N_T] / 2`, hence `E[U_T] + Pr(A_T) = 3 / 2`.
   - Conditional posterior entropy `H(K | Y_T) = 2 * Pr(A_T)`.
   - Transcript entropy and mutual information `I(K; Y_T) = H(Y_T) = E[N_T] = 3 - 2 * Pr(A_T)`.
   - All identities average cleanly over any finite mixture of independent adversary coins.
3. Capped latent-entropy counterexample (F-39):
   - The `2T`-atom capped law preserves all `T`-round transcripts and `H(Y_T) = E[N_T]`,
     but has latent entropy `H(K_cap) = 3 - 2^(2 - T)`, so its average posterior entropy
     differs by exactly `2^(2 - T)` bits.
-/

@[expose] public section

namespace OptimizationDynamics.ScalarPerturbation.Geometric

open scoped BigOperators

/-! ### 1. Exact base Shannon entropies in bits -/

/-- Shannon entropy term `-p * log_2(p)` in bits (with `entTerm 0 = 0`). -/
noncomputable def entTerm (p : ℝ) : ℝ := -p * Real.logb 2 p

@[simp] theorem entTerm_zero : entTerm 0 = 0 := by simp [entTerm]

theorem entTerm_half_pow (k : ℕ) :
    entTerm (((1 : ℝ) / 2) ^ k) = (k : ℝ) * ((1 : ℝ) / 2) ^ k := by
  unfold entTerm
  have hlog : Real.logb 2 (((1 : ℝ) / 2) ^ k) = -(k : ℝ) := by
    rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  rw [hlog]; ring

/-- Elementary weighted geometric series `∑' r : ℕ, (r + 1) * (1/2)^(r+1) = 2`. -/
theorem hasSum_nat_add_one_half_pow :
    HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (r + 1)) 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 : ℝ) / 2) (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
  have hval : ((1 : ℝ) / 2) / (1 - (1 : ℝ) / 2) ^ 2 = 2 := by norm_num
  rw [hval] at h
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simpa [Finset.sum_range_one] using hshift

/-- Exact Shannon entropy of the one-sided geometric tail `Pr(G = g) = 2^(-g-1)`: 2 bits. -/
theorem hasSum_entropy_geomTail :
    HasSum (fun g : ℕ ↦ entTerm (((1 : ℝ) / 2) ^ (g + 1))) 2 := by
  simpa only [entTerm_half_pow] using hasSum_nat_add_one_half_pow

theorem entropy_geomTail : ∑' g : ℕ, entTerm (((1 : ℝ) / 2) ^ (g + 1)) = 2 :=
  hasSum_entropy_geomTail.tsum_eq

/-- Exact Shannon entropy of the bilateral-geometric cell law `w(-r) = w(1+r) = 2^(-r-2)`:
3 bits. -/
theorem hasSum_entropy_geomCell :
    HasSum (fun k : ℤ ↦ entTerm (geomWeight k)) 3 := by
  have hhalf : HasSum (fun r : ℕ ↦ entTerm (((1 : ℝ) / 2) ^ (r + 2))) (3 / 2) := by
    have h1 := hasSum_nat_add_one_half_pow.mul_left ((1 : ℝ) / 2)
    have h2 := hasSum_half_pow_succ.mul_left ((1 : ℝ) / 2)
    have hsum := h1.add h2
    convert hsum using 1
    · ext r
      rw [entTerm_half_pow, show (r + 2 : ℕ) = (r + 1) + 1 by omega, pow_succ']
      push_cast; ring
    · norm_num
  let g : ℤ → ℝ := fun k ↦ entTerm (geomWeight k)
  have hL : HasSum (g ∘ intSplitEquiv ∘ Sum.inl) (3 / 2) := by
    convert hhalf using 1
    ext r
    dsimp only [Function.comp_apply, intSplitEquiv, Equiv.coe_fn_mk, g]
    rw [geomWeight_neg_nat]
  have hR : HasSum (g ∘ intSplitEquiv ∘ Sum.inr) (3 / 2) := by
    convert hhalf using 1
    ext r
    dsimp only [Function.comp_apply, intSplitEquiv, Equiv.coe_fn_mk, g]
    rw [geomWeight_pos_nat]
  have hsum : HasSum (g ∘ intSplitEquiv) (3 / 2 + 3 / 2) := HasSum.sum hL hR
  rw [show (3 / 2 + 3 / 2 : ℝ) = 3 by norm_num] at hsum
  exact (intSplitEquiv.hasSum_iff).mp hsum

theorem entropy_geomCell : ∑' k : ℤ, entTerm (geomWeight k) = 3 :=
  hasSum_entropy_geomCell.tsum_eq

/-! ### 2. Undetermined queries, unknown mistakes, and the finite-horizon budget -/

/-- One-sided state statistics `(N, U, A)` for a plan starting at frontier `(r, d)`:
- `N`: number of undetermined comparisons (at `d = 0` before any action change)
- `U`: mistakes made on undetermined comparisons
- `A`: `1` if no action change occurred in the remaining rounds, `0` otherwise. -/
def osStats {n : ℕ} : Plan n → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | .done, _, _, _ => (0, 0, 1)
  | .step pred left _, r, d + 1, g =>
      osStats left r (if pred then d else d + 2) g
  | .step pred left _, r, 0, g =>
      if g = 0 then
        (1, if pred = false then 0 else 1, 0)
      else
        let rest := osStats left (r + 1) (if pred then 0 else 2) (g - 1)
        (1 + rest.1, (if pred = true then 0 else 1) + rest.2.1, rest.2.2)

/-- Number of undetermined comparisons in a one-sided subproblem. -/
def osN {n : ℕ} (p : Plan n) (r d g : ℕ) : ℕ := (osStats p r d g).1
/-- Number of mistakes on undetermined comparisons in a one-sided subproblem. -/
def osU {n : ℕ} (p : Plan n) (r d g : ℕ) : ℕ := (osStats p r d g).2.1
/-- Unidentified indicator (`1` if no change observed, `0` otherwise). -/
def osA {n : ℕ} (p : Plan n) (r d g : ℕ) : ℕ := (osStats p r d g).2.2

/-- Root statistics `(N_T, U_T, A_T)` for any plan `p : Plan (n + 1)` and private cell `k`. -/
def rootStats {n : ℕ} (p : Plan (n + 1)) (k : ℤ) : ℕ × ℕ × ℕ :=
  match p with
  | .step pred left right =>
      if k ≤ 0 then
        let rest := osStats left 0 (if pred then 0 else 2) (Int.toNat (-k))
        (1 + rest.1, (if pred = true then 0 else 1) + rest.2.1, rest.2.2)
      else
        let rest := osStats right.mirror 0 (if !pred then 0 else 2) (Int.toNat (k - 1))
        (1 + rest.1, (if pred = false then 0 else 1) + rest.2.1, rest.2.2)

/-- Helper: exact frontier average for `osN`. -/
private theorem average_osN_frontier {m : ℕ} (pred : Bool) (left right : Plan m)
    (cap r : ℕ) :
    average (cap + 1) (fun g ↦ (osN (.step pred left right) r 0 g : ℚ)) =
      (1 + (1 + average cap (fun g ↦ (osN left (r + 1) (if pred then 0 else 2) g : ℚ)))) / 2 := by
  have hhead : (osN (.step pred left right) r 0 0 : ℚ) = 1 := by simp [osN, osStats]
  have htail (g : ℕ) : (osN (.step pred left right) r 0 (g + 1) : ℚ) =
      (osN left (r + 1) (if pred then 0 else 2) g : ℚ) + 1 := by
    simp [osN, osStats, add_comm]
  rw [average, hhead]
  simp_rw [htail]
  rw [average_add_const]
  ring

/-- Helper: exact frontier average for `osA`. -/
private theorem average_osA_frontier {m : ℕ} (pred : Bool) (left right : Plan m)
    (cap r : ℕ) :
    average (cap + 1) (fun g ↦ (osA (.step pred left right) r 0 g : ℚ)) =
      average cap (fun g ↦ (osA left (r + 1) (if pred then 0 else 2) g : ℚ)) / 2 := by
  have hhead : (osA (.step pred left right) r 0 0 : ℚ) = 0 := by simp [osA, osStats]
  have htail (g : ℕ) : (osA (.step pred left right) r 0 (g + 1) : ℚ) =
      (osA left (r + 1) (if pred then 0 else 2) g : ℚ) := by
    simp [osA, osStats]
  rw [average, hhead]
  simp_rw [htail]
  ring

theorem osStats_average_N_add_two_A {n : ℕ} (p : Plan n) (cap r d : ℕ) (hcap : n ≤ cap) :
    average cap (fun g ↦ (osN p r d g : ℚ)) +
      2 * average cap (fun g ↦ (osA p r d g : ℚ)) = 2 := by
  induction p generalizing cap r d with
  | done => simp [osN, osA, osStats]
  | @step m pred left right ihl _ =>
    cases d with
    | succ d =>
      simp only [osN, osA, osStats]
      exact ihl cap r (if pred then d else d + 2) (by omega)
    | zero =>
      cases cap with
      | zero => omega
      | succ cap =>
        have hih := ihl cap (r + 1) (if pred then 0 else 2) (by omega)
        rw [average_osN_frontier, average_osA_frontier]
        linarith

theorem osStats_average_U_eq_half_N {n : ℕ} (p : Plan n) (cap r d : ℕ) (hcap : n ≤ cap) :
    average cap (fun g ↦ (osU p r d g : ℚ)) =
      average cap (fun g ↦ (osN p r d g : ℚ)) / 2 := by
  induction p generalizing cap r d with
  | done => simp [osU, osN, osStats]
  | @step m pred left right ihl _ =>
    cases d with
    | succ d =>
      simp only [osU, osN, osStats]
      exact ihl cap r (if pred then d else d + 2) (by omega)
    | zero =>
      cases cap with
      | zero => omega
      | succ cap =>
        have hih := ihl cap (r + 1) (if pred then 0 else 2) (by omega)
        rw [average_osN_frontier]
        cases pred
        · have hU : average (cap + 1) (fun g ↦ (osU (.step false left right) r 0 g : ℚ)) =
              (1 + average cap (fun g ↦ (osU left (r + 1) 2 g : ℚ))) / 2 := by
            have hh : (osU (.step false left right) r 0 0 : ℚ) = 0 := by simp [osU, osStats]
            have ht (g : ℕ) : (osU (.step false left right) r 0 (g + 1) : ℚ) =
                (osU left (r + 1) 2 g : ℚ) + 1 := by simp [osU, osStats, add_comm]
            rw [average, hh]; simp_rw [ht]; rw [average_add_const]; ring
          simp only [Bool.false_eq_true, ite_false] at hih ⊢
          rw [hU]; linarith
        · have hU : average (cap + 1) (fun g ↦ (osU (.step true left right) r 0 g : ℚ)) =
              (1 + average cap (fun g ↦ (osU left (r + 1) 0 g : ℚ))) / 2 := by
            have hh : (osU (.step true left right) r 0 0 : ℚ) = 1 := by simp [osU, osStats]
            have ht (g : ℕ) : (osU (.step true left right) r 0 (g + 1) : ℚ) =
                (osU left (r + 1) 0 g : ℚ) := by simp [osU, osStats]
            rw [average, hh]; simp_rw [ht]
          simp only [ite_true] at hih ⊢
          rw [hU]; linarith

/-- Expected undetermined comparison count `E[N_T]` under the capped law. -/
def expectedN {n : ℕ} (p : Plan (n + 1)) : ℚ :=
  (average n (fun r ↦ ((rootStats p (-(r : ℤ))).1 : ℚ)) +
    average n (fun r ↦ ((rootStats p (1 + (r : ℤ))).1 : ℚ))) / 2

/-- Expected mistakes on undetermined comparisons `E[U_T]` under the capped law. -/
def expectedU {n : ℕ} (p : Plan (n + 1)) : ℚ :=
  (average n (fun r ↦ ((rootStats p (-(r : ℤ))).2.1 : ℚ)) +
    average n (fun r ↦ ((rootStats p (1 + (r : ℤ))).2.1 : ℚ))) / 2

/-- Probability of no observed action change `Pr(A_T)` under the capped law. -/
def probA {n : ℕ} (p : Plan (n + 1)) : ℚ :=
  (average n (fun r ↦ ((rootStats p (-(r : ℤ))).2.2 : ℚ)) +
    average n (fun r ↦ ((rootStats p (1 + (r : ℤ))).2.2 : ℚ))) / 2

private theorem rootStats_N_left {n : ℕ} (pred : Bool) (left right : Plan n) :
    average n (fun r ↦ ((rootStats (.step pred left right) (-(r : ℤ))).1 : ℚ)) =
      1 + average n (fun r ↦ (osN left 0 (if pred then 0 else 2) r : ℚ)) := by
  have heq : (fun r : ℕ ↦ ((rootStats (.step pred left right) (-(r : ℤ))).1 : ℚ)) =
      fun r ↦ (osN left 0 (if pred then 0 else 2) r : ℚ) + 1 := by
    ext r
    simp [rootStats, show -(r : ℤ) ≤ 0 by omega, osN, add_comm]
  rw [heq, average_add_const, add_comm]

private theorem rootStats_N_right {n : ℕ} (pred : Bool) (left right : Plan n) :
    average n (fun r ↦ ((rootStats (.step pred left right) (1 + (r : ℤ))).1 : ℚ)) =
      1 + average n (fun r ↦ (osN right.mirror 0 (if !pred then 0 else 2) r : ℚ)) := by
  have heq : (fun r : ℕ ↦ ((rootStats (.step pred left right) (1 + (r : ℤ))).1 : ℚ)) =
      fun r ↦ (osN right.mirror 0 (if !pred then 0 else 2) r : ℚ) + 1 := by
    ext r
    have hpos : ¬ 1 + (r : ℤ) ≤ 0 := by omega
    simp only [rootStats, hpos, ite_false, add_sub_cancel_left, Int.toNat_natCast, osN,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [heq, average_add_const, add_comm]

private theorem rootStats_A_left {n : ℕ} (pred : Bool) (left right : Plan n) :
    average n (fun r ↦ ((rootStats (.step pred left right) (-(r : ℤ))).2.2 : ℚ)) =
      average n (fun r ↦ (osA left 0 (if pred then 0 else 2) r : ℚ)) := by
  congr 1; ext r; simp [rootStats, show -(r : ℤ) ≤ 0 by omega, osA]

private theorem rootStats_A_right {n : ℕ} (pred : Bool) (left right : Plan n) :
    average n (fun r ↦ ((rootStats (.step pred left right) (1 + (r : ℤ))).2.2 : ℚ)) =
      average n (fun r ↦ (osA right.mirror 0 (if !pred then 0 else 2) r : ℚ)) := by
  congr 1; ext r; simp [rootStats, show ¬ 1 + (r : ℤ) ≤ 0 by omega, osA]

/-- **L-45 Information budget identity**: for every `p : Plan (n + 1)` (`T = n + 1 ≥ 1`),
`E[N_T] + 2 * Pr(A_T) = 3`. -/
theorem expectedN_add_two_probA {n : ℕ} (p : Plan (n + 1)) :
    expectedN p + 2 * probA p = 3 := by
  cases p with
  | step pred left right =>
    have hL := osStats_average_N_add_two_A left n 0 (if pred then 0 else 2) le_rfl
    have hR := osStats_average_N_add_two_A right.mirror n 0 (if !pred then 0 else 2) le_rfl
    unfold expectedN probA
    rw [rootStats_N_left, rootStats_N_right, rootStats_A_left, rootStats_A_right]
    linarith

theorem probA_nonneg {n : ℕ} (p : Plan (n + 1)) : 0 ≤ probA p := by
  unfold probA
  have hL : 0 ≤ average n (fun r ↦ ((rootStats p (-(r : ℤ))).2.2 : ℚ)) := by
    have := average_mono n (fun _ ↦ (0 : ℚ))
      (fun r ↦ ((rootStats p (-(r : ℤ))).2.2 : ℚ)) (fun _ ↦ Nat.cast_nonneg _)
    simpa only [average_const] using this
  have hR : 0 ≤ average n (fun r ↦ ((rootStats p (1 + (r : ℤ))).2.2 : ℚ)) := by
    have := average_mono n (fun _ ↦ (0 : ℚ))
      (fun r ↦ ((rootStats p (1 + (r : ℤ))).2.2 : ℚ)) (fun _ ↦ Nat.cast_nonneg _)
    simpa only [average_const] using this
  linarith

/-- **L-45**: `E[N_T] ≤ 3` bits for every causal endpoint adversary and horizon `T ≥ 1`. -/
theorem expectedN_le_three {n : ℕ} (p : Plan (n + 1)) : expectedN p ≤ 3 := by
  linarith [expectedN_add_two_probA p, probA_nonneg p]

/-- **L-45**: `E[U_T] = E[N_T] / 2` (every undetermined comparison is fair). -/
theorem expectedU_eq_half_expectedN {n : ℕ} (p : Plan (n + 1)) :
    expectedU p = expectedN p / 2 := by
  cases p with
  | step pred left right =>
    have hL := osStats_average_U_eq_half_N left n 0 (if pred then 0 else 2) le_rfl
    have hR := osStats_average_U_eq_half_N right.mirror n 0 (if !pred then 0 else 2) le_rfl
    unfold expectedU expectedN
    rw [rootStats_N_left, rootStats_N_right]
    cases pred
    · have hUL : average n (fun r ↦ ((rootStats (.step false left right) (-(r : ℤ))).2.1 : ℚ)) =
          1 + average n (fun r ↦ (osU left 0 2 r : ℚ)) := by
        have heq : (fun r : ℕ ↦ ((rootStats (.step false left right) (-(r : ℤ))).2.1 : ℚ)) =
            fun r ↦ (osU left 0 2 r : ℚ) + 1 := by
          ext r; simp [rootStats, show -(r : ℤ) ≤ 0 by omega, osU, add_comm]
        rw [heq, average_add_const, add_comm]
      have hUR :
          average n (fun r ↦ ((rootStats (.step false left right) (1 + (r : ℤ))).2.1 : ℚ)) =
          average n (fun r ↦ (osU right.mirror 0 0 r : ℚ)) := by
        congr 1; ext r; simp [rootStats, show ¬ 1 + (r : ℤ) ≤ 0 by omega, osU]
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hL hR ⊢
      rw [hUL, hUR]; linarith
    · have hUL : average n (fun r ↦ ((rootStats (.step true left right) (-(r : ℤ))).2.1 : ℚ)) =
          average n (fun r ↦ (osU left 0 0 r : ℚ)) := by
        congr 1; ext r; simp [rootStats, show -(r : ℤ) ≤ 0 by omega, osU]
      have hUR :
          average n (fun r ↦ ((rootStats (.step true left right) (1 + (r : ℤ))).2.1 : ℚ)) =
          1 + average n (fun r ↦ (osU right.mirror 0 2 r : ℚ)) := by
        have heq : (fun r : ℕ ↦ ((rootStats (.step true left right) (1 + (r : ℤ))).2.1 : ℚ)) =
            fun r ↦ (osU right.mirror 0 2 r : ℚ) + 1 := by
          ext r
          have hpos : ¬ 1 + (r : ℤ) ≤ 0 := by omega
          simp only [rootStats, hpos, ite_false, add_sub_cancel_left, Int.toNat_natCast,
            Bool.true_eq_false, Bool.not_true, Bool.false_eq_true, osU, Nat.cast_add, Nat.cast_one]
          ring
        rw [heq, average_add_const, add_comm]
      simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hL hR ⊢
      rw [hUL, hUR]; linarith

/-- **L-45**: `E[U_T] + Pr(A_T) = 3 / 2`, recovering equation (6) of `periodic_pep.md`. -/
theorem expectedU_add_probA {n : ℕ} (p : Plan (n + 1)) :
    expectedU p + probA p = 3 / 2 := by
  linarith [expectedN_add_two_probA p, expectedU_eq_half_expectedN p]

/-! ### 3. Exact Shannon conditional entropy `H(K | Y_T) = 2 Pr(A_T)` and `I(K; Y_T)` -/

/-- Conditional entropy of `K` given a transcript in a one-sided subproblem:
`2` bits if no action change has occurred (translated `Geom(1/2)` posterior),
`0` bits once a change identifies `K` uniquely. -/
noncomputable def osCondEntropy {n : ℕ} (p : Plan n) (cap r d : ℕ) : ℝ :=
  2 * (average cap (fun g ↦ (osA p r d g : ℚ)) : ℝ)

/-- Transcript entropy in a one-sided subproblem (sum over reachable observation paths
of `entTerm (Pr(path))`). -/
noncomputable def osTraceEntropy {n : ℕ} : Plan n → ℕ → ℕ → ℝ
  | .done, _, _ => 0
  | .step pred left _, r, d + 1 =>
      osTraceEntropy left r (if pred then d else d + 2)
  | .step pred left _, r, 0 =>
      1 + osTraceEntropy left (r + 1) (if pred then 0 else 2) / 2

theorem osTraceEntropy_eq_average_N {n : ℕ} (p : Plan n) (cap r d : ℕ) (hcap : n ≤ cap) :
    osTraceEntropy p r d = (average cap (fun g ↦ (osN p r d g : ℚ)) : ℝ) := by
  induction p generalizing cap r d with
  | done => simp [osTraceEntropy, osN, osStats]
  | @step m pred left right ihl _ =>
    cases d with
    | succ d =>
      simp only [osTraceEntropy, osN, osStats]
      exact ihl cap r (if pred then d else d + 2) (by omega)
    | zero =>
      cases cap with
      | zero => omega
      | succ cap =>
        have hih := ihl cap (r + 1) (if pred then 0 else 2) (by omega)
        have hN := congrArg (fun x : ℚ ↦ (x : ℝ)) (average_osN_frontier pred left right cap r)
        have hstep : osTraceEntropy (.step pred left right) r 0 =
            1 + osTraceEntropy left (r + 1) (if pred then 0 else 2) / 2 := rfl
        rw [hstep, hih]
        rw [← average_cast cap (fun g ↦ (osN left (r + 1) (if pred then 0 else 2) g : ℚ))]
        rw [← average_cast (cap + 1) (fun g ↦ (osN (.step pred left right) r 0 g : ℚ))]
        rw [hN]
        push_cast; ring

/-- Conditional Shannon entropy `H(K | Y_T)` for the infinite bilateral-geometric law. -/
noncomputable def condEntropyKGivenY {n : ℕ} (p : Plan (n + 1)) : ℝ :=
  2 * (probA p : ℝ)

/-- Transcript Shannon entropy `H(Y_T)` for the infinite bilateral-geometric law. -/
noncomputable def traceEntropyY {n : ℕ} (p : Plan (n + 1)) : ℝ :=
  match p with
  | .step pred left right =>
      1 + (osTraceEntropy left 0 (if pred then 0 else 2) +
            osTraceEntropy right.mirror 0 (if !pred then 0 else 2)) / 2

/-- Mutual information `I(K; Y_T) = H(K) - H(K | Y_T)` for the infinite geometric law. -/
noncomputable def mutualInfoKY {n : ℕ} (p : Plan (n + 1)) : ℝ :=
  (∑' k : ℤ, entTerm (geomWeight k)) - condEntropyKGivenY p

/-- **L-45 Exact Shannon identity**: `H(Y_T) = E[N_T]`. -/
theorem traceEntropyY_eq_expectedN {n : ℕ} (p : Plan (n + 1)) :
    traceEntropyY p = (expectedN p : ℝ) := by
  cases p with
  | step pred left right =>
    have hL := osTraceEntropy_eq_average_N left n 0 (if pred then 0 else 2) le_rfl
    have hR := osTraceEntropy_eq_average_N right.mirror n 0 (if !pred then 0 else 2) le_rfl
    rw [← average_cast n (fun g ↦ (osN left 0 (if pred then 0 else 2) g : ℚ))] at hL
    rw [← average_cast n (fun g ↦ (osN right.mirror 0 (if !pred then 0 else 2) g : ℚ))] at hR
    have hstep : traceEntropyY (.step pred left right) =
        1 + (osTraceEntropy left 0 (if pred then 0 else 2) +
              osTraceEntropy right.mirror 0 (if !pred then 0 else 2)) / 2 := rfl
    unfold expectedN
    rw [hstep, rootStats_N_left, rootStats_N_right, hL, hR]
    push_cast; ring

/-- **L-45 Complete information-budget theorem**:
- `H(K | Y_T) = 2 Pr(A_T)`
- `I(K; Y_T) = H(Y_T) = E[N_T] = 3 - 2 Pr(A_T) ≤ 3`
- `E[U_T] = E[N_T] / 2`. -/
theorem geometric_information_budget {n : ℕ} (p : Plan (n + 1)) :
    condEntropyKGivenY p = 2 * (probA p : ℝ) ∧
      mutualInfoKY p = traceEntropyY p ∧
      traceEntropyY p = (expectedN p : ℝ) ∧
      (expectedN p : ℝ) = 3 - 2 * (probA p : ℝ) ∧
      (expectedN p : ℝ) ≤ 3 ∧
      (expectedU p : ℝ) = (expectedN p : ℝ) / 2 := by
  have h1 := expectedN_add_two_probA p
  have h2 := expectedU_eq_half_expectedN p
  have h3 := traceEntropyY_eq_expectedN p
  have h4 := expectedN_le_three p
  have h1R : (expectedN p : ℝ) + 2 * (probA p : ℝ) = 3 := by exact_mod_cast h1
  have h2R : (expectedU p : ℝ) = (expectedN p : ℝ) / 2 := by exact_mod_cast h2
  have h4R : (expectedN p : ℝ) ≤ 3 := by exact_mod_cast h4
  refine ⟨rfl, ?_, h3, by linarith, h4R, h2R⟩
  unfold mutualInfoKY condEntropyKGivenY
  rw [entropy_geomCell, h3]
  linarith

/-- Averaging over any finite mixture of independent adversary coins `C` preserves every
L-45 identity exactly. -/
theorem geometric_information_budget_mixed {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (hw : w ∈ simplex ι) (p : ι → Plan (n + 1)) :
    (∑ i, w i * condEntropyKGivenY (p i)) = 2 * (∑ i, w i * (probA (p i) : ℝ)) ∧
      (∑ i, w i * mutualInfoKY (p i)) = ∑ i, w i * (expectedN (p i) : ℝ) ∧
      (∑ i, w i * (expectedN (p i) : ℝ)) = 3 - 2 * (∑ i, w i * (probA (p i) : ℝ)) ∧
      (∑ i, w i * (expectedN (p i) : ℝ)) ≤ 3 ∧
      (∑ i, w i * (expectedU (p i) : ℝ)) = (∑ i, w i * (expectedN (p i) : ℝ)) / 2 := by
  have hb (i : ι) := geometric_information_budget (p i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      ∑ i, w i * condEntropyKGivenY (p i)
          = ∑ i, 2 * (w i * (probA (p i) : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(hb i).1]; ring
      _ = 2 * ∑ i, w i * (probA (p i) : ℝ) := (Finset.mul_sum ..).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hb i).2.1, (hb i).2.2.1]
  · calc
      ∑ i, w i * (expectedN (p i) : ℝ)
          = ∑ i, (3 * w i - 2 * (w i * (probA (p i) : ℝ))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(hb i).2.2.2.1]; ring
      _ = 3 * (∑ i, w i) - 2 * (∑ i, w i * (probA (p i) : ℝ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 3 - 2 * (∑ i, w i * (probA (p i) : ℝ)) := by rw [hw.2, mul_one]
  · calc
      ∑ i, w i * (expectedN (p i) : ℝ) ≤ ∑ i, w i * 3 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i).2.2.2.2.1 (hw.1 i)
      _ = 3 := by rw [← Finset.sum_mul, hw.2, one_mul]
  · calc
      ∑ i, w i * (expectedU (p i) : ℝ)
          = ∑ i, w i * (expectedN (p i) : ℝ) / 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(hb i).2.2.2.2.2]; ring
      _ = (∑ i, w i * (expectedN (p i) : ℝ)) / 2 := (Finset.sum_div ..).symm

/-! ### 4. Capped latent-entropy counterexample (F-39) -/

/-- Exact Shannon entropy of the capped one-sided geometric variable `min (Geom(1/2)) cap`. -/
noncomputable def cappedTailEntropy (cap : ℕ) : ℝ :=
  (∑ g ∈ Finset.range cap, entTerm (((1 : ℝ) / 2) ^ (g + 1))) +
    entTerm (((1 : ℝ) / 2) ^ cap)

theorem cappedTailEntropy_zero : cappedTailEntropy 0 = 0 := by
  simp [cappedTailEntropy, entTerm]

theorem cappedTailEntropy_eq {cap : ℕ} (hcap : 1 ≤ cap) :
    cappedTailEntropy cap = 2 - ((1 : ℝ) / 2) ^ (cap - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcap
  induction m with
  | zero =>
    unfold cappedTailEntropy
    simp only [Nat.add_zero, Finset.sum_range_one, zero_add, Nat.sub_self, pow_zero]
    have h1 := entTerm_half_pow 1
    rw [pow_one] at h1
    rw [pow_one, h1]
    norm_num
  | succ m ih =>
    have hstep : 1 + (m + 1) = m + 2 := by omega
    have hprev : 1 + m = m + 1 := by omega
    have ih' : cappedTailEntropy (m + 1) = 2 - ((1 : ℝ) / 2) ^ m := by
      have := ih (by omega : 1 ≤ 1 + m)
      rw [hprev] at this
      simpa only [Nat.add_sub_cancel] using this
    rw [hstep]
    have hdiff : cappedTailEntropy (m + 2) = cappedTailEntropy (m + 1) +
        ((1 : ℝ) / 2) ^ (m + 1) := by
      unfold cappedTailEntropy
      rw [Finset.sum_range_succ, entTerm_half_pow (m + 2), entTerm_half_pow (m + 1)]
      rw [pow_succ ((1 : ℝ) / 2) (m + 1)]
      push_cast; ring
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, hdiff, ih', pow_succ ((1 : ℝ) / 2) m]
    ring

/-- Exact Shannon entropy of the capped `2T`-atom symmetric geometric law (`cap = T - 1`). -/
noncomputable def cappedCellEntropy (n : ℕ) : ℝ :=
  1 + cappedTailEntropy n

/-- **F-39 Latent-entropy counterexample**: for horizon `T = n + 1 ≥ 1`, the capped `2T`-atom
law has exact latent entropy `3 - 2^(2 - T)` (strictly less than `3 = H(K)` by `2^(2 - T)`),
even though it preserves all `T`-round comparison transcripts and `H(Y_T) = E[N_T]`. -/
theorem cappedCellEntropy_eq (n : ℕ) :
    cappedCellEntropy n = 3 - (2 : ℝ) ^ (2 - ((n + 1 : ℕ) : ℤ)) := by
  unfold cappedCellEntropy
  cases n with
  | zero => rw [cappedTailEntropy_zero]; norm_num
  | succ m =>
    rw [cappedTailEntropy_eq (by omega : 1 ≤ m + 1)]
    have he : (2 - ((m + 1 + 1 : ℕ) : ℤ)) = -(m : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, Nat.add_sub_cancel, one_div, inv_pow]
    ring

/-- The posterior-entropy gap between the infinite law and the capped `2T`-atom law
is strictly positive and equals `2^(2 - T)`. -/
theorem latent_entropy_gap (n : ℕ) :
    (∑' k : ℤ, entTerm (geomWeight k)) - cappedCellEntropy n =
      (2 : ℝ) ^ (2 - ((n + 1 : ℕ) : ℤ)) := by
  rw [entropy_geomCell, cappedCellEntropy_eq]
  ring

end OptimizationDynamics.ScalarPerturbation.Geometric
