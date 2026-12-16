/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/ConditionalGradient.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026z]).
Changes: reusable scalar recurrence and gap telescope without algorithm, curvature,
linear oracle or trajectory predicates.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-! # Scalar canonical quadratic recurrences and dyadic-window gap certificates -/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics

/-- A canonical quadratic recurrence has inverse-linear decay after its first step,
independently of the initial value. This differs from [paperlib2026z] by separating
the purely real inequality from all trajectory, derivative and oracle objects. -/
@[main_result, cite paperlib2026z (relation := adapted)]
theorem canonical_quadratic_recurrence_rate {u : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ k : ℕ, u (k + 1) ≤ (1 - 2 / ((k : ℝ) + 2)) * u k +
      A / 2 * (2 / ((k : ℝ) + 2)) ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    u n ≤ 2 * A / ((n : ℝ) + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h0 := hstep 0
    norm_num at h0 ⊢
    linarith
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
    have hnext := hstep (m + 1)
    set d : ℝ := (m + 1 : ℕ) + 2
    have hd_pos : 0 < d := by positivity
    have hcoef : 0 ≤ 1 - 2 / d := by
      apply sub_nonneg.mpr
      apply (div_le_one hd_pos).mpr
      dsimp only [d]
      linarith only [Nat.cast_nonneg (α := ℝ) (m + 1)]
    have hcomb : u (m + 1 + 1) ≤ 2 * A * (d - 1) / d ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hprev hcoef
      have halg : (1 - 2 / d) * (2 * A / d) + A / 2 * (2 / d) ^ 2 =
          2 * A * (d - 1) / d ^ 2 := by field_simp; ring
      change u (m + 1 + 1) ≤ (1 - 2 / d) * u (m + 1) + A / 2 * (2 / d) ^ 2 at hnext
      change (1 - 2 / d) * u (m + 1) ≤ (1 - 2 / d) * (2 * A / d) at hm
      linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    have hsq : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
    nlinarith

/-- Nonnegative objective errors, dominating linearization gaps and canonical
quadratic descent yield a small gap in each dyadic window. This differs from
[paperlib2026z] by isolating the scalar telescope and counting argument, without
requiring any oracle, trajectory, smoothness or minimum object. -/
@[main_result, cite paperlib2026z (relation := adapted)]
theorem canonical_quadratic_recurrence_gap_certificate {u g : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hu : ∀ k, 0 ≤ u k) (hgap : ∀ k, u k ≤ g k)
    (hstep : ∀ k : ℕ, u (k + 1) ≤ u k - (2 / ((k : ℝ) + 2)) * g k +
      A / 2 * (2 / ((k : ℝ) + 2)) ^ 2) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), g k ≤ 9 * A / (2 * ((K : ℝ) + 1)) := by
  classical
  let η (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)
  have hη (k : ℕ) : 0 < η k := by dsimp only [η]; positivity
  have hIcc : (Finset.Icc K (2 * K)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  obtain ⟨kMin, hkMin, hleast⟩ := Finset.exists_min_image (Finset.Icc K (2 * K)) g hIcc
  refine ⟨kMin, hkMin, ?_⟩
  set m := g kMin
  have hm : 0 ≤ m := (hu kMin).trans (hgap kMin)
  have hdescent (k : ℕ) : η k * g k ≤ u k - u (k + 1) + A / 2 * η k ^ 2 := by
    have hh := hstep k
    change u (k + 1) ≤ u k - η k * g k + A / 2 * η k ^ 2 at hh
    linarith
  have hsum_lhs : m ≤ ∑ k ∈ Finset.Icc K (2 * K), η k * g k := by
    have hh : ∑ _k ∈ Finset.Icc K (2 * K), (1 / ((K : ℝ) + 1)) * m ≤
        ∑ k ∈ Finset.Icc K (2 * K), η k * g k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_hi : k ≤ 2 * K := (Finset.mem_Icc.mp hk).2
      have hη_low : 1 / ((K : ℝ) + 1) ≤ η k := by
        dsimp only [η]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hk_hi
        linarith
      exact mul_le_mul hη_low (hleast k hk) hm (hη k).le
    rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - K = K + 1 by omega,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hh
    have heq : ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1) * m) = m := by field_simp
    rwa [heq] at hh
  have hsum_rhs : ∑ k ∈ Finset.Icc K (2 * K),
      (u k - u (k + 1) + A / 2 * η k ^ 2) ≤
      2 * A / ((K : ℝ) + 2) + 2 * A * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have htel : ∑ k ∈ Finset.Icc K (2 * K), (u k - u (k + 1)) =
        u K - u (2 * K + 1) := by
      have hh := Finset.sum_Icc_sub (m := K) (n := 2 * K) (by omega) (fun k ↦ -u k)
      simpa [sub_eq_add_neg, add_comm] using hh
    rw [htel]
    have hrate : u K ≤ 2 * A / ((K : ℝ) + 2) := by
      apply canonical_quadratic_recurrence_rate hA _ hK
      intro k
      have hh := hstep k
      have hmul := mul_le_mul_of_nonneg_left (hgap k) (hη k).le
      change η k * u k ≤ η k * g k at hmul
      change u (k + 1) ≤ (1 - η k) * u k + A / 2 * η k ^ 2
      change u (k + 1) ≤ u k - η k * g k + A / 2 * η k ^ 2 at hh
      linarith
    have hsquare : ∑ k ∈ Finset.Icc K (2 * K), A / 2 * η k ^ 2 ≤
        2 * A * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 := by
      have hh : ∑ k ∈ Finset.Icc K (2 * K), A / 2 * η k ^ 2 ≤
          ∑ _k ∈ Finset.Icc K (2 * K), A / 2 * (2 / ((K : ℝ) + 2)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lo : K ≤ k := (Finset.mem_Icc.mp hk).1
        have hη_high : η k ≤ 2 / ((K : ℝ) + 2) := by
          dsimp only [η]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right hk_lo 2
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hη k).le hη_high 2) (by positivity)
      refine hh.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - K = K + 1 by omega,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith only [hrate, hsquare, hu (2 * K + 1)]
  have hmid := hsum_lhs.trans ((Finset.sum_le_sum fun k _ ↦ hdescent k).trans hsum_rhs)
  refine hmid.trans ?_
  have heq : 2 * A / ((K : ℝ) + 2) + 2 * A * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 =
      2 * A * (2 * (K : ℝ) + 3) / ((K : ℝ) + 2) ^ 2 := by field_simp; ring
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hA, Nat.cast_nonneg (α := ℝ) K]

end OptimizationDynamics
