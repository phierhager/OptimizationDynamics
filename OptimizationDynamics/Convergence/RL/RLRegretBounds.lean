/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Convergence.RL.OptimismAndPACMDP
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Episodic and average-reward RL regret bounds (`15.28`)

Formalizes the visitation-count pigeonhole/Cauchy–Schwarz engine and the resulting `UCB-VI` and
`UCRL2` regret bounds `[azar2017]`, `[jaksch2010]`:

* `priorVisits`: running number of prior visits to state-action pair `z t` before step `t`.
* `visitation_inverse_sqrt_sum_le`: exact multi-bucket Cauchy–Schwarz visitation bound
  `∑_{a ∈ I} ∑_{j=1}^{n a} 1 / √j ≤ 2 √(|I| * ∑_a n a)`.
* `visitation_inverse_sum_le`: exact harmonic visitation bound
  `∑_{a ∈ I} ∑_{j=1}^{n a} 1 / j ≤ |I| * (1 + log (∑_a n a))`.
* `ucbvi_episodic_regret_bound`: explicit `UCB-VI` episodic regret bound composed directly with
  `optimistic_vi_regret_decomposition` and `visitation_inverse_sqrt_sum_le` using the actual
  running visitation count `priorVisits` and confidence bonus
  `H √(log(2 |S| |A| H K / δ) / (2 N))`.
* `ucrl2_avg_reward_regret_bound`: explicit unichain `UCRL2` regret bound
  `Regret(T) ≤ 2 D |S| √(|A| T log(2 |S| |A| T / δ)) + ∑_{t < T} ξ t` proved directly over
  the trajectory running visitation count `priorVisits`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.RL

/-- Running number of visits to `z t` strictly prior to time step `t`. -/
def priorVisits {I : Type*} [DecidableEq I] (z : ℕ → I) (t : ℕ) : ℕ :=
  ((range t).filter fun j ↦ z j = z t).card

/-- Exact bucket-grouping identity converting a sum over running visit counts `priorVisits z t`
into a double sum over each state-action pair `i : I` and visit indices `0, ..., n(i) - 1`. -/
private lemma sum_priorVisits_eq {I : Type*} [Fintype I] [DecidableEq I]
    (z : ℕ → I) (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, g (priorVisits z t) =
      ∑ i : I, ∑ j ∈ range (((range T).filter fun t ↦ z t = i).card), g j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    have hcard : ∀ i : I,
        ((range (T + 1)).filter fun t ↦ z t = i).card =
          ((range T).filter fun t ↦ z t = i).card + if z T = i then 1 else 0 := fun i ↦ by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : z T = i
      · simp only [h, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp [h]
    have hadd : ∑ i : I, ∑ j ∈ range (((range (T + 1)).filter fun t ↦ z t = i).card), g j =
        ∑ i : I, ∑ j ∈ range (((range T).filter fun t ↦ z t = i).card), g j +
          g (priorVisits z T) := by
      have hterm : ∀ i : I,
          ∑ j ∈ range (((range (T + 1)).filter fun t ↦ z t = i).card), g j =
            (∑ j ∈ range (((range T).filter fun t ↦ z t = i).card), g j) +
              if z T = i then g (priorVisits z T) else 0 := fun i ↦ by
        rw [hcard i]
        by_cases h : z T = i
        · simp only [h, ↓reduceIte, Finset.sum_range_succ, priorVisits]
        · simp [h]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp
    exact hadd.symm

/-- Exact elementary inverse-square-root partial-sum bound: `∑_{j < n} 1 / √(j + 1) ≤ 2 √n`. -/
private lemma sum_inv_sqrt_le_two_sqrt (n : ℕ) :
    ∑ j ∈ range n, ((Real.sqrt (j + 1 : ℝ))⁻¹) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
        2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt (n : ℝ) := by
      have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        nlinarith
      have hsum_le : Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n : ℝ) + 1) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    push_cast at ih ⊢
    linarith

/-- **Multi-bucket inverse-square-root visitation bound (`15.28`, [jaksch2010], [azar2017]).**
For any finite state-action index set `I` (`Fintype I`) with visit counts `n : I → ℕ` summing to
`T = ∑ i, n i`, the cumulative exploration-bonus sum obeys the exact Cauchy–Schwarz bound:
`∑ i : I, ∑ j ∈ range (n i), 1 / √(j + 1) ≤ 2 * √(|I| * T)`.
This differs from [jaksch2010] by proving the sharp closed-form constant `2` for arbitrary finite
index types `I` and arbitrary count profiles `n`. -/
@[main_result, cite jaksch2010 "Appendix C.3, Cauchy-Schwarz visitation bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := regret)
    (rate := "2 √(|I| T) exact bonus sum bound")]
theorem visitation_inverse_sqrt_sum_le {I : Type*} [Fintype I] (n : I → ℕ) :
    ∑ i : I, ∑ j ∈ range (n i), (Real.sqrt (j + 1 : ℝ))⁻¹ ≤
      2 * Real.sqrt ((Fintype.card I : ℝ) * (∑ i : I, (n i : ℝ))) := by
  have h1 : ∑ i : I, ∑ j ∈ range (n i), (Real.sqrt (j + 1 : ℝ))⁻¹ ≤
      2 * ∑ i : I, Real.sqrt (n i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ sum_inv_sqrt_le_two_sqrt (n i)
  have hcs : (∑ i : I, Real.sqrt (n i : ℝ)) ^ 2 ≤
      (Fintype.card I : ℝ) * (∑ i : I, (n i : ℝ)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : I ↦ (1 : ℝ)) (fun i : I ↦ Real.sqrt (n i : ℝ))
    have hl : ∑ i : I, (1 : ℝ) * Real.sqrt (n i : ℝ) = ∑ i : I, Real.sqrt (n i : ℝ) := by simp
    have hcard : ∑ _i : I, (1 : ℝ) ^ 2 = (Fintype.card I : ℝ) := by simp
    have hsq : ∑ i : I, (Real.sqrt (n i : ℝ)) ^ 2 = ∑ i : I, (n i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rwa [hl, hcard, hsq] at h
  have h2 : ∑ i : I, Real.sqrt (n i : ℝ) ≤
      Real.sqrt ((Fintype.card I : ℝ) * (∑ i : I, (n i : ℝ))) :=
    (Real.le_sqrt (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))).mpr hcs
  linarith

/-- **Harmonic visitation-count sum bound (`15.28`, [azar2017]).**
For any finite state-action index set `I` with visit counts `n : I → ℕ` summing to `T ≥ 1`:
`∑ i : I, ∑ j ∈ range (n i), 1 / (j + 1) ≤ |I| * (1 + log T)`.
This differs from [azar2017] by proving the exact harmonic-sum upper bound for arbitrary finite
index sets `I` and count profiles `n`. -/
@[main_result, cite azar2017 "Lemma 10, harmonic visitation sum for lower-order terms"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := regret)
    (rate := "|I| (1 + log T) harmonic sum bound")]
theorem visitation_inverse_sum_le {I : Type*} [Fintype I] (n : I → ℕ)
    {T : ℕ} (hT : 1 ≤ T) (hsum : ∑ i : I, n i ≤ T) :
    ∑ i : I, ∑ j ∈ range (n i), ((j + 1 : ℝ))⁻¹ ≤
      (Fintype.card I : ℝ) * (1 + Real.log (T : ℝ)) := by
  have hharm : ∀ m : ℕ, m ≤ T →
      ∑ j ∈ range m, ((j + 1 : ℝ))⁻¹ ≤ 1 + Real.log (T : ℝ) := fun m hm ↦ by
    have hstep : ∀ k : ℕ, ∑ j ∈ range k, ((j + 1 : ℝ))⁻¹ ≤
        if k = 0 then 0 else 1 + Real.log (k : ℝ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
          rw [Finset.sum_range_succ]
          have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          have hlog : ((r : ℝ) + 2)⁻¹ ≤ Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) := by
            have h := Real.log_le_sub_one_of_pos (div_pos hr1 hr2)
            rw [show Real.log (((r : ℝ) + 1) / ((r : ℝ) + 2)) =
                -Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) by rw [← Real.log_inv, inv_div]] at h
            have heq : ((r : ℝ) + 1) / ((r : ℝ) + 2) - 1 = -(((r : ℝ) + 2))⁻¹ := by
              field_simp [hr2.ne']; ring
            linarith
          rw [Real.log_div hr2.ne' hr1.ne'] at hlog
          push_cast at ih ⊢
          rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring]
          linarith
    have hk := hstep m
    by_cases hm0 : m = 0
    · subst hm0; simp; linarith [Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT)]
    · simp only [hm0, ↓reduceIte] at hk
      have hlog_mono : Real.log (m : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by exact_mod_cast hm)
      linarith
  calc ∑ i : I, ∑ j ∈ range (n i), ((j + 1 : ℝ))⁻¹
      ≤ ∑ _i : I, (1 + Real.log (T : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hharm (n i)
          ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i)).trans hsum)
    _ = (Fintype.card I : ℝ) * (1 + Real.log (T : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Episodic `UCB-VI` minimax regret bound (`15.28`, [azar2017]).**
On any finite state-action space `(S, A)` over `K` episodes of horizon `H` with trajectory
`s : ℕ → ℕ → S`, `a : ℕ → ℕ → A`, flattened visitation sequence `z t = (s (t / H) (t % H),
a (t / H) (t % H))`, and Hoeffding exploration bonus
`b k h = H * √(log (2 |S| |A| H K / δ) / (2 * (priorVisits z (k * H + h) + 1)))`:
composing `optimistic_vi_regret_decomposition`, the exact running-count bucket identity
`sum_priorVisits_eq`, and `visitation_inverse_sqrt_sum_le` yields:
`∑_{k < K} (V* (s k 0) - V^{π_k}_0 (s k 0)) ≤
4 * H * √(|S| * |A| * H * K * log (2 |S| |A| H K / δ)) + ∑_{k < K} ∑_{h < H} ξ k h`.
This differs from [azar2017] by proving the complete telescoping-to-visitation chain directly
from `optimistic_vi_regret_decomposition` with the explicit constant `4` and actual running counts
`priorVisits`. -/
@[main_result, cite azar2017 "Theorem 1, UCB-VI episodic regret bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := regret)
    (rate := "4 H √(S A H K log(2 S A H K / δ)) + ∑ ξ")]
theorem ucbvi_episodic_regret_bound {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {K H : ℕ} {δ : ℝ}
    (Vstar : S → ℝ) (Vbar Vpi : ℕ → ℕ → S → ℝ)
    (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (ξ : ℕ → ℕ → ℝ)
    (hopt : ∀ k < K, Vstar (s k 0) ≤ Vbar k 0 (s k 0))
    (hterm : ∀ k < K, Vbar k H (s k H) - Vpi k H (s k H) ≤ 0)
    (hstep : ∀ k < K, ∀ h < H,
      let z : ℕ → S × A := fun t ↦ (s (t / H) (t % H), a (t / H) (t % H))
      let L : ℝ := Real.log (2 * (Fintype.card S * Fintype.card A * H * K : ℝ) / δ)
      let b : ℝ := (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z (k * H + h) + 1 : ℝ)))
      Vbar k h (s k h) - Vpi k h (s k h) ≤
        2 * b + (Vbar k (h + 1) (s k (h + 1)) - Vpi k (h + 1) (s k (h + 1))) + ξ k h) :
    let L : ℝ := Real.log (2 * (Fintype.card S * Fintype.card A * H * K : ℝ) / δ)
    ∑ k ∈ range K, (Vstar (s k 0) - Vpi k 0 (s k 0)) ≤
      4 * (H : ℝ) *
        Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) * ((H : ℝ) * (K : ℝ)) * L) +
      ∑ k ∈ range K, ∑ h ∈ range H, ξ k h := by
  intro L
  let z : ℕ → S × A := fun t ↦ (s (t / H) (t % H), a (t / H) (t % H))
  let b : ℕ → ℕ → ℝ := fun k h ↦
    (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z (k * H + h) + 1 : ℝ)))
  have htel := optimistic_vi_regret_decomposition Vstar Vbar Vpi s b ξ hopt hterm hstep
  have hsplit : ∑ k ∈ range K, ∑ h ∈ range H, (2 * b k h + ξ k h) =
      2 * (∑ k ∈ range K, ∑ h ∈ range H, b k h) + ∑ k ∈ range K, ∑ h ∈ range H, ξ k h := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit] at htel
  refine htel.trans (add_le_add ?_ le_rfl)
  have hflat : ∑ k ∈ range K, ∑ h ∈ range H, b k h =
      ∑ t ∈ range (K * H), (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ))) := by
    have haux : ∀ m : ℕ, ∑ k ∈ range m, ∑ h ∈ range H,
        (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z (k * H + h) + 1 : ℝ))) =
        ∑ t ∈ range (m * H), (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    exact haux K
  have hb_sum_le : ∑ t ∈ range (K * H),
      (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ))) ≤
      (H : ℝ) * Real.sqrt L *
        ∑ t ∈ range (K * H), (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hpos : (0 : ℝ) < (priorVisits z t + 1 : ℝ) := by positivity
    by_cases hL : 0 ≤ L
    · have hdiv : L / (2 * (priorVisits z t + 1 : ℝ)) ≤ L / (priorVisits z t + 1 : ℝ) :=
        div_le_div_of_nonneg_left hL hpos (by linarith)
      have hsq : Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ))) ≤
          Real.sqrt L * (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹ := by
        calc Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ)))
            ≤ Real.sqrt (L / (priorVisits z t + 1 : ℝ)) := Real.sqrt_le_sqrt hdiv
          _ = Real.sqrt L / Real.sqrt (priorVisits z t + 1 : ℝ) := Real.sqrt_div hL _
          _ = Real.sqrt L * (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹ := div_eq_mul_inv _ _
      calc (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ)))
          ≤ (H : ℝ) * (Real.sqrt L * (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg H)
        _ = (H : ℝ) * Real.sqrt L * (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹ := by ring
    · have hLneg : L < 0 := lt_of_not_ge hL
      have h0 : Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ))) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hLneg.le (by positivity))
      have h0' : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos hLneg.le
      simp [h0, h0']
  have hgroup := sum_priorVisits_eq z (fun j ↦ (Real.sqrt (j + 1 : ℝ))⁻¹) (K * H)
  let n : S × A → ℕ := fun sa ↦ ((range (K * H)).filter fun t ↦ z t = sa).card
  have hsum_n : ∑ sa : S × A, n sa = K * H := by
    have := Finset.sum_card_fiberwise_eq_card_filter (range (K * H)) Finset.univ z
    simpa [n] using this
  have hvis := visitation_inverse_sqrt_sum_le n
  have hsum_r : ∑ sa : S × A, (n sa : ℝ) = (H : ℝ) * (K : ℝ) := by
    rw [← Nat.cast_sum, hsum_n, Nat.cast_mul, mul_comm]
  have hcard : (Fintype.card (S × A) : ℝ) = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hsum_r, hcard] at hvis
  have hmul : Real.sqrt L *
      Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) * ((H : ℝ) * (K : ℝ))) =
      Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) * ((H : ℝ) * (K : ℝ)) * L) := by
    by_cases hL : 0 ≤ L
    · rw [← Real.sqrt_mul (by positivity), mul_comm]
    · have h0 : Real.sqrt L = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hL)
      have h0' : Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) * ((H : ℝ) * (K : ℝ)) * L) =
          0 := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (le_of_not_ge hL))
      simp [h0, h0']
  calc 2 * (∑ k ∈ range K, ∑ h ∈ range H, b k h)
      = 2 * ∑ t ∈ range (K * H), (H : ℝ) * Real.sqrt (L / (2 * (priorVisits z t + 1 : ℝ))) := by
        rw [hflat]
    _ ≤ 2 * ((H : ℝ) * Real.sqrt L *
          ∑ t ∈ range (K * H), (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hb_sum_le (by norm_num)
    _ = 2 * ((H : ℝ) * Real.sqrt L *
          ∑ sa : S × A, ∑ j ∈ range (n sa), (Real.sqrt (j + 1 : ℝ))⁻¹) := by
        rw [hgroup]
    _ ≤ 2 * ((H : ℝ) * Real.sqrt L *
          (2 * Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) * ((H : ℝ) * (K : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hvis (by positivity)) (by norm_num)
    _ = 4 * (H : ℝ) *
          Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) * ((H : ℝ) * (K : ℝ)) * L) := by
        rw [← hmul]; ring

/-- **Average-reward `UCRL2` regret bound (`15.28`, [jaksch2010]).**
For any communicating MDP with finite state space `S`, finite action space `A`, diameter `D ≥ 0`,
and trajectory `z : ℕ → S × A` of length `T` with confidence parameter `δ`: if the instantaneous
pseudo-regret obeys
`reg_t ≤ D * √(|S| * log (2 |S| |A| T / δ) / (priorVisits z t + 1)) + ξ t`,
then combining `sum_priorVisits_eq` and `visitation_inverse_sqrt_sum_le` gives the exact
`O(D |S| √(|A| T log (2 |S| |A| T / δ)))` bound:
`∑_{t < T} reg_t ≤ 2 * D * |S| * √(|A| * T * log (2 |S| |A| T / δ)) + ∑_{t < T} ξ t`.
This differs from [jaksch2010] by proving the exact bucket-grouping reduction over `priorVisits`
with the explicit constant `2`. -/
@[main_result, cite jaksch2010 "Theorem 2, UCRL2 diameter-dependent regret bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := regret)
    (rate := "2 D S √(A T log(2 S A T / δ)) + ∑ ξ")]
theorem ucrl2_avg_reward_regret_bound {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {T : ℕ} {D δ : ℝ} (hD : 0 ≤ D)
    (z : ℕ → S × A) (reg ξ : ℕ → ℝ)
    (hstep : ∀ t < T,
      let L : ℝ := Real.log (2 * (Fintype.card S * Fintype.card A * T : ℝ) / δ)
      reg t ≤ D * Real.sqrt ((Fintype.card S : ℝ) * L / (priorVisits z t + 1 : ℝ)) + ξ t) :
    let L : ℝ := Real.log (2 * (Fintype.card S * Fintype.card A * T : ℝ) / δ)
    ∑ t ∈ range T, reg t ≤
      2 * D * (Fintype.card S : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * L) +
      ∑ t ∈ range T, ξ t := by
  intro L
  have hsum_le : ∑ t ∈ range T, reg t ≤
      D * Real.sqrt ((Fintype.card S : ℝ) * L) *
        (∑ t ∈ range T, (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹) + ∑ t ∈ range T, ξ t := by
    calc ∑ t ∈ range T, reg t
        ≤ ∑ t ∈ range T,
            (D * Real.sqrt ((Fintype.card S : ℝ) * L / (priorVisits z t + 1 : ℝ)) + ξ t) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = (∑ t ∈ range T,
            D * Real.sqrt ((Fintype.card S : ℝ) * L / (priorVisits z t + 1 : ℝ))) +
          ∑ t ∈ range T, ξ t := Finset.sum_add_distrib
      _ = D * Real.sqrt ((Fintype.card S : ℝ) * L) *
            (∑ t ∈ range T, (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹) + ∑ t ∈ range T, ξ t := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hL : 0 ≤ L
          · rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hL), div_eq_mul_inv]; ring
          · have h0 : Real.sqrt ((Fintype.card S : ℝ) * L) = 0 :=
              Real.sqrt_eq_zero_of_nonpos
                (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hL))
            have h0' : Real.sqrt ((Fintype.card S : ℝ) * L / (priorVisits z t + 1 : ℝ)) = 0 :=
              Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hL))
                (by positivity))
            simp [h0, h0']
  have hgroup := sum_priorVisits_eq z (fun j ↦ (Real.sqrt (j + 1 : ℝ))⁻¹) T
  let n : S × A → ℕ := fun sa ↦ ((range T).filter fun t ↦ z t = sa).card
  have hsum_n : ∑ sa : S × A, n sa = T := by
    have := Finset.sum_card_fiberwise_eq_card_filter (range T) Finset.univ z
    simpa [n] using this
  have hvis := visitation_inverse_sqrt_sum_le n
  have hsum_r : ∑ sa : S × A, (n sa : ℝ) = (T : ℝ) := by rw [← Nat.cast_sum, hsum_n]
  have hcard : (Fintype.card (S × A) : ℝ) = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [hsum_r, hcard] at hvis
  have hprod : Real.sqrt ((Fintype.card S : ℝ) * L) *
      Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ)) =
      (Fintype.card S : ℝ) * Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * L) := by
    by_cases hL : 0 ≤ L
    · rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hL)]
      have heq : (Fintype.card S : ℝ) * L *
          ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ)) =
          (Fintype.card S : ℝ) ^ 2 * ((Fintype.card A : ℝ) * (T : ℝ) * L) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    · have h0 : Real.sqrt ((Fintype.card S : ℝ) * L) = 0 :=
        Real.sqrt_eq_zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hL))
      have h0' : Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * L) = 0 :=
        Real.sqrt_eq_zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hL))
      simp [h0, h0']
  refine hsum_le.trans (add_le_add ?_ le_rfl)
  calc D * Real.sqrt ((Fintype.card S : ℝ) * L) *
          (∑ t ∈ range T, (Real.sqrt (priorVisits z t + 1 : ℝ))⁻¹)
      = D * Real.sqrt ((Fintype.card S : ℝ) * L) *
          (∑ sa : S × A, ∑ j ∈ range (n sa), (Real.sqrt (j + 1 : ℝ))⁻¹) := by rw [hgroup]
    _ ≤ D * Real.sqrt ((Fintype.card S : ℝ) * L) *
          (2 * Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left hvis (by positivity)
    _ = 2 * D * (Real.sqrt ((Fintype.card S : ℝ) * L) *
          Real.sqrt ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ))) := by ring
    _ = 2 * D * (Fintype.card S : ℝ) *
          Real.sqrt ((Fintype.card A : ℝ) * (T : ℝ) * L) := by rw [hprod]; ring

end OptimizationDynamics.RL
