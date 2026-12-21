/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.BanditKL
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Bandit Lower Bounds (`12.18`)

Establishes finite-time minimax (`[auer2002]`) and asymptotic instance-dependent (`[lai1985]`)
lower bounds for sequential `K`-armed stochastic bandit policies on explicit trajectory spaces:

1. **Sequential divergence decomposition**: `trajKL_eq_sum_expectedPulls_mul_kl`.
2. **Minimax Bernoulli lower bound** (`[auer2002]`):
   `auer_minimax_bernoulli_lower_bound` (`Ω(√(K T))` with explicit constant `1 / (16 √2)`).
3. **Lai–Robbins asymptotic lower bounds** (`[lai1985]`):
   `lai_robbins_pull_count_lower_bound` and `lai_robbins_regret_lower_bound` in `EReal`.
-/

@[expose] public section

open Finset Filter Real
open scoped Topology

namespace OptimizationDynamics.BanditLowerBound

/-! ### Part 2: Finite-outcome Bernoulli trajectories and divergence decomposition -/

/-- Recursive trajectory type of a `T`-round `K`-armed bandit interaction with binary rewards. -/
def Traj (K : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => Traj K t × (Fin K × Bool)

instance instFintypeTraj (K : ℕ) : ∀ t, Fintype (Traj K t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    let _ := instFintypeTraj K t
    inferInstanceAs (Fintype (Traj K t × (Fin K × Bool)))

instance instDecidableEqTraj (K : ℕ) : ∀ t, DecidableEq (Traj K t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t + 1 =>
    let _ := instDecidableEqTraj K t
    inferInstanceAs (DecidableEq (Traj K t × (Fin K × Bool)))

/-- A general randomized adaptive policy for a `K`-armed Bernoulli bandit. -/
structure Policy (K : ℕ) where
  /-- Action probabilities given past history. -/
  prob : (t : ℕ) → Traj K t → Fin K → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ t h a, 0 ≤ prob t h a
  /-- Probabilities sum to `1` over all arms. -/
  sum_prob : ∀ t h, ∑ a : Fin K, prob t h a = 1

/-- Trajectory probability induced by policy `pol` and Bernoulli arm means `ν`. -/
def trajProb (K : ℕ) (pol : Policy K) (ν : Fin K → ℝ) : (t : ℕ) → Traj K t → ℝ
  | 0, _ => 1
  | t + 1, (h, (a, r)) => trajProb K pol ν t h * pol.prob t h a * bernoulliPMF (ν a) r

lemma trajProb_nonneg {K : ℕ} (pol : Policy K) {ν : Fin K → ℝ}
    (hν : ∀ i, ν i ∈ Set.Icc 0 1) : ∀ t τ, 0 ≤ trajProb K pol ν t τ
  | 0, _ => zero_le_one
  | t + 1, (h, (a, r)) =>
    mul_nonneg (mul_nonneg (trajProb_nonneg pol hν t h) (pol.prob_nonneg t h a))
      (bernoulliPMF_nonneg (hν a).1 (hν a).2 r)

lemma sum_trajProb_eq_one {K : ℕ} (pol : Policy K) (ν : Fin K → ℝ) :
    ∀ t, ∑ τ : Traj K t, trajProb K pol ν t τ = 1
  | 0 => by change ∑ _ : Unit, (1 : ℝ) = 1; simp
  | t + 1 => by
    change ∑ p : Traj K t × (Fin K × Bool),
      trajProb K pol ν t p.1 * pol.prob t p.1 p.2.1 * bernoulliPMF (ν p.2.1) p.2.2 = 1
    rw [Fintype.sum_prod_type]
    have hstep (h : Traj K t) :
        ∑ ar : Fin K × Bool, trajProb K pol ν t h * pol.prob t h ar.1 * bernoulliPMF (ν ar.1) ar.2 =
          trajProb K pol ν t h := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, sum_bernoulliPMF, mul_one]
      rw [← mul_sum, pol.sum_prob, mul_one]
    simp_rw [hstep]
    exact sum_trajProb_eq_one pol ν t

/-- Number of times arm `i` was pulled along trajectory `τ`. -/
def pullCount {K : ℕ} (i : Fin K) : (t : ℕ) → Traj K t → ℕ
  | 0, _ => 0
  | t + 1, (h, (a, _)) => pullCount i t h + if a = i then 1 else 0

lemma sum_pullCount_eq {K : ℕ} : ∀ t (τ : Traj K t), ∑ i : Fin K, pullCount i t τ = t
  | 0, _ => by simp [pullCount]
  | t + 1, (h, (a, _)) => by
    change ∑ i : Fin K, (pullCount i t h + if a = i then 1 else 0) = t + 1
    rw [sum_add_distrib]
    simp [sum_pullCount_eq t h]

/-- Expected pull count of arm `i` after `T` rounds. -/
def expectedPulls (K : ℕ) (pol : Policy K) (ν : Fin K → ℝ) (i : Fin K) (T : ℕ) : ℝ :=
  ∑ τ : Traj K T, trajProb K pol ν T τ * (pullCount i T τ : ℝ)

lemma expectedPulls_nonneg {K : ℕ} (pol : Policy K) {ν : Fin K → ℝ}
    (hν : ∀ i, ν i ∈ Set.Icc 0 1) (i : Fin K) (T : ℕ) :
    0 ≤ expectedPulls K pol ν i T :=
  sum_nonneg fun τ _ ↦ mul_nonneg (trajProb_nonneg pol hν T τ) (Nat.cast_nonneg _)

lemma sum_expectedPulls_eq {K : ℕ} (pol : Policy K) (ν : Fin K → ℝ) (T : ℕ) :
    ∑ i : Fin K, expectedPulls K pol ν i T = T := by
  unfold expectedPulls
  rw [sum_comm]
  have hpt (τ : Traj K T) : ∑ i : Fin K, trajProb K pol ν T τ * (pullCount i T τ : ℝ) =
      trajProb K pol ν T τ * (T : ℝ) := by
    rw [← mul_sum, ← Nat.cast_sum, sum_pullCount_eq T τ]
  simp_rw [hpt, ← sum_mul, sum_trajProb_eq_one pol ν T, one_mul]

/-- Expected pseudo-regret after `T` rounds: `∑ i, (μ^* - ν i) * E_ν[N_T(i)]`. -/
def expectedRegret (K : ℕ) [NeZero K] (pol : Policy K) (ν : Fin K → ℝ) (T : ℕ) : ℝ :=
  let μStar := univ.sup' univ_nonempty ν
  ∑ i : Fin K, (μStar - ν i) * expectedPulls K pol ν i T

lemma expectedRegret_eq_sub {K : ℕ} [NeZero K] (pol : Policy K) (ν : Fin K → ℝ) (T : ℕ) :
    expectedRegret K pol ν T =
      univ.sup' univ_nonempty ν * T - ∑ i : Fin K, ν i * expectedPulls K pol ν i T := by
  unfold expectedRegret
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, sum_expectedPulls_eq]

private lemma trajProb_eq_zero_of_eq_zero {K : ℕ} (pol : Policy K) {ν ν' : Fin K → ℝ}
    (hν' : ∀ i, ν' i ∈ Set.Ioo 0 1) :
    ∀ (t : ℕ) (τ : Traj K t), trajProb K pol ν' t τ = 0 → trajProb K pol ν t τ = 0
  | 0, _, hz => by simp [trajProb] at hz
  | s + 1, (h, a, r), hz => by
    simp only [trajProb, mul_eq_zero] at hz ⊢
    rcases hz with (h1 | h2) | h3
    · left; left; exact trajProb_eq_zero_of_eq_zero pol hν' s h h1
    · left; right; exact h2
    · exact absurd h3 (bernoulliPMF_pos (hν' a).1 (hν' a).2 r).ne'

/-- **Sequential divergence decomposition** for Bernoulli bandit trajectories:
`KL(P_ν ‖ P_{ν'}) = ∑ i, E_ν[N_T(i)] * d(ν i, ν' i)`.
Handles arbitrary adaptive randomized policies, including zero action probabilities. -/
lemma trajKL_eq_sum_expectedPulls_mul_kl {K : ℕ} (pol : Policy K) {ν ν' : Fin K → ℝ}
    (hν : ∀ i, ν i ∈ Set.Icc 0 1) (hν' : ∀ i, ν' i ∈ Set.Ioo 0 1) :
    ∀ T, discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) =
      ∑ i : Fin K, expectedPulls K pol ν i T * bernoulliKL (ν i) (ν' i)
  | 0 => by simp [discreteKL, expectedPulls, trajProb, pullCount]
  | t + 1 => by
    have hq_zero_of_p_zero : ∀ τ, trajProb K pol ν' t τ = 0 → trajProb K pol ν t τ = 0 :=
      trajProb_eq_zero_of_eq_zero pol hν' t
    have hsplit (τ : Traj K t) (a : Fin K) (r : Bool) :
        (if trajProb K pol ν (t + 1) (τ, (a, r)) = 0 then 0
          else trajProb K pol ν (t + 1) (τ, (a, r)) *
            Real.log (trajProb K pol ν (t + 1) (τ, (a, r)) /
              trajProb K pol ν' (t + 1) (τ, (a, r)))) =
        (if trajProb K pol ν t τ = 0 then 0
          else trajProb K pol ν t τ *
            Real.log (trajProb K pol ν t τ / trajProb K pol ν' t τ)) *
          (pol.prob t τ a * bernoulliPMF (ν a) r) +
        (trajProb K pol ν t τ * pol.prob t τ a) *
          (if bernoulliPMF (ν a) r = 0 then 0
            else bernoulliPMF (ν a) r *
              Real.log (bernoulliPMF (ν a) r / bernoulliPMF (ν' a) r)) := by
      simp only [trajProb]
      by_cases hp : trajProb K pol ν t τ = 0
      · simp [hp]
      · by_cases ha : pol.prob t τ a = 0
        · simp [ha]
        · by_cases hb : bernoulliPMF (ν a) r = 0
          · simp [hb]
          · have hq : trajProb K pol ν' t τ ≠ 0 := fun h0 ↦ hp (hq_zero_of_p_zero τ h0)
            have hb' : bernoulliPMF (ν' a) r ≠ 0 :=
              (bernoulliPMF_pos (hν' a).1 (hν' a).2 r).ne'
            have hmul_ne : trajProb K pol ν t τ * pol.prob t τ a * bernoulliPMF (ν a) r ≠ 0 :=
              mul_ne_zero (mul_ne_zero hp ha) hb
            simp only [hmul_ne, hp, hb, ↓reduceIte]
            have hrat :
                trajProb K pol ν t τ * pol.prob t τ a * bernoulliPMF (ν a) r /
                  (trajProb K pol ν' t τ * pol.prob t τ a * bernoulliPMF (ν' a) r) =
                (trajProb K pol ν t τ / trajProb K pol ν' t τ) *
                  (bernoulliPMF (ν a) r / bernoulliPMF (ν' a) r) := by
              field_simp [ha, hq, hb']
            rw [hrat, Real.log_mul (div_ne_zero hp hq) (div_ne_zero hb hb')]
            ring
    have hstep1 :
        ∑ τ : Traj K t, ∑ a : Fin K, ∑ r : Bool,
          (if trajProb K pol ν t τ = 0 then 0
            else trajProb K pol ν t τ *
              Real.log (trajProb K pol ν t τ / trajProb K pol ν' t τ)) *
            (pol.prob t τ a * bernoulliPMF (ν a) r) =
        discreteKL (trajProb K pol ν t) (trajProb K pol ν' t) := by
      unfold discreteKL
      refine sum_congr rfl fun τ _ ↦ ?_
      have hr_sum (a : Fin K) : ∑ r : Bool,
          (if trajProb K pol ν t τ = 0 then 0 else trajProb K pol ν t τ *
            Real.log (trajProb K pol ν t τ / trajProb K pol ν' t τ)) *
            (pol.prob t τ a * bernoulliPMF (ν a) r) =
          (if trajProb K pol ν t τ = 0 then 0 else trajProb K pol ν t τ *
            Real.log (trajProb K pol ν t τ / trajProb K pol ν' t τ)) * pol.prob t τ a := by
        simp_rw [← mul_assoc, ← mul_sum, sum_bernoulliPMF, mul_one]
      simp_rw [hr_sum, ← mul_sum, pol.sum_prob, mul_one]
    have hstep2 :
        ∑ τ : Traj K t, ∑ a : Fin K, ∑ r : Bool,
          (trajProb K pol ν t τ * pol.prob t τ a) *
            (if bernoulliPMF (ν a) r = 0 then 0
              else bernoulliPMF (ν a) r *
                Real.log (bernoulliPMF (ν a) r / bernoulliPMF (ν' a) r)) =
        ∑ i : Fin K,
          (∑ τ : Traj K t, trajProb K pol ν t τ * pol.prob t τ i) * bernoulliKL (ν i) (ν' i) := by
      have hbkl (a : Fin K) :
          ∑ r : Bool, (if bernoulliPMF (ν a) r = 0 then 0
            else bernoulliPMF (ν a) r *
              Real.log (bernoulliPMF (ν a) r / bernoulliPMF (ν' a) r)) =
          bernoulliKL (ν a) (ν' a) := by
        rw [Fintype.sum_bool]; rfl
      simp_rw [← mul_sum, hbkl]
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ (sum_mul _ _ _).symm
    have hpulls_step (i : Fin K) :
        expectedPulls K pol ν i (t + 1) =
          expectedPulls K pol ν i t + ∑ τ : Traj K t, trajProb K pol ν t τ * pol.prob t τ i := by
      unfold expectedPulls
      change ∑ p : Traj K t × (Fin K × Bool),
        trajProb K pol ν t p.1 * pol.prob t p.1 p.2.1 * bernoulliPMF (ν p.2.1) p.2.2 *
          ((pullCount i t p.1 + if p.2.1 = i then 1 else 0 : ℕ) : ℝ) = _
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Nat.cast_add, mul_add, sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun τ _ ↦ ?_
        have hr (a : Fin K) :
            ∑ r : Bool, trajProb K pol ν t τ * pol.prob t τ a * bernoulliPMF (ν a) r *
              (pullCount i t τ : ℝ) =
            trajProb K pol ν t τ * (pullCount i t τ : ℝ) * pol.prob t τ a := by
          have hrew (r : Bool) : trajProb K pol ν t τ * pol.prob t τ a * bernoulliPMF (ν a) r *
              (pullCount i t τ : ℝ) =
              (trajProb K pol ν t τ * pol.prob t τ a * (pullCount i t τ : ℝ)) *
                bernoulliPMF (ν a) r := by ring
          simp_rw [hrew, ← mul_sum, sum_bernoulliPMF, mul_one]; ring
        simp_rw [hr, ← mul_sum, pol.sum_prob, mul_one]
      · refine sum_congr rfl fun τ _ ↦ ?_
        have hr (a : Fin K) :
            ∑ r : Bool, trajProb K pol ν t τ * pol.prob t τ a * bernoulliPMF (ν a) r *
              ((if a = i then (1 : ℕ) else 0 : ℕ) : ℝ) =
            if a = i then trajProb K pol ν t τ * pol.prob t τ a else 0 := by
          split_ifs with h
          · simp_rw [Nat.cast_one, mul_one, ← mul_sum, sum_bernoulliPMF, mul_one]
          · simp
        simp_rw [hr, sum_ite_eq', mem_univ, ite_eq_left]
    calc discreteKL (trajProb K pol ν (t + 1)) (trajProb K pol ν' (t + 1))
        = ∑ τ : Traj K t, ∑ a : Fin K, ∑ r : Bool,
            ((if trajProb K pol ν t τ = 0 then 0
              else trajProb K pol ν t τ *
                Real.log (trajProb K pol ν t τ / trajProb K pol ν' t τ)) *
              (pol.prob t τ a * bernoulliPMF (ν a) r) +
            (trajProb K pol ν t τ * pol.prob t τ a) *
              (if bernoulliPMF (ν a) r = 0 then 0
                else bernoulliPMF (ν a) r *
                  Real.log (bernoulliPMF (ν a) r / bernoulliPMF (ν' a) r))) := by
          unfold discreteKL
          change ∑ p : Traj K t × (Fin K × Bool), _ = _
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun τ _ ↦ ?_
          rw [Fintype.sum_prod_type]
          exact sum_congr rfl fun a _ ↦ sum_congr rfl fun r _ ↦ hsplit τ a r
      _ = discreteKL (trajProb K pol ν t) (trajProb K pol ν' t) +
            ∑ i : Fin K,
              (∑ τ : Traj K t, trajProb K pol ν t τ * pol.prob t τ i) *
                bernoulliKL (ν i) (ν' i) := by
          simp_rw [sum_add_distrib]
          rw [hstep1, hstep2]
      _ = ∑ i : Fin K, expectedPulls K pol ν i t * bernoulliKL (ν i) (ν' i) +
            ∑ i : Fin K,
              (∑ τ : Traj K t, trajProb K pol ν t τ * pol.prob t τ i) *
                bernoulliKL (ν i) (ν' i) := by
          rw [trajKL_eq_sum_expectedPulls_mul_kl pol hν hν' t]
      _ = ∑ i : Fin K, expectedPulls K pol ν i (t + 1) * bernoulliKL (ν i) (ν' i) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by rw [hpulls_step i, add_mul]

/-- The action pulled at 0-indexed round `s < T` along trajectory `τ : Traj K T`. -/
def pulledAt {K : ℕ} : ∀ {T : ℕ}, Traj K T → Fin T → Fin K
  | 0, _, s => Fin.elim0 s
  | _ + 1, (h, (a, _)), s =>
    Fin.lastCases a (fun s' ↦ pulledAt h s') s

lemma pullCount_eq_sum_pulledAt {K : ℕ} (i : Fin K) :
    ∀ {T : ℕ} (τ : Traj K T),
      (pullCount i T τ : ℝ) = ∑ s : Fin T, if pulledAt τ s = i then (1 : ℝ) else 0
  | 0, _ => by simp [pullCount]
  | _ + 1, (h, (a, _)) => by
    rw [pullCount, Nat.cast_add, Fin.sum_univ_castSucc]
    simp only [pulledAt, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [pullCount_eq_sum_pulledAt i h]
    split_ifs <;> simp

/-- Comparing expected pull counts of two Bernoulli environments via Pinsker's inequality,
allowing zero probabilities in the policy `pol`. -/
lemma expectedPulls_sub_le_mul_sqrt_kl {K : ℕ} (pol : Policy K) {ν ν' : Fin K → ℝ}
    (hν : ∀ i, ν i ∈ Set.Icc 0 1) (hν' : ∀ i, ν' i ∈ Set.Ioo 0 1) (j : Fin K) (T : ℕ) :
    expectedPulls K pol ν' j T - expectedPulls K pol ν j T ≤
      (T : ℝ) * Real.sqrt (discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) / 2) := by
  -- Use Finset.filter for the nonzero support of trajProb' — actually when pol.prob = 0,
  -- both trajProb ν and trajProb ν' are 0!
  let supp : Finset (Traj K T) := univ.filter (fun τ ↦ 0 < trajProb K pol ν' T τ)
  have hzero_p : ∀ τ, trajProb K pol ν' T τ = 0 → trajProb K pol ν T τ = 0 :=
    trajProb_eq_zero_of_eq_zero pol hν' T
  have hν'_Icc : ∀ i, ν' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(hν' i).1.le, (hν' i).2.le⟩
  let p : supp → ℝ := fun τ ↦ trajProb K pol ν T τ.1
  let q : supp → ℝ := fun τ ↦ trajProb K pol ν' T τ.1
  have hp_nn : ∀ τ, 0 ≤ p τ := fun τ ↦ trajProb_nonneg pol hν T τ.1
  have hq_pos' : ∀ τ, 0 < q τ := fun τ ↦ (mem_filter.mp τ.2).2
  have hp_sum : ∑ τ : supp, p τ = 1 := by
    change ∑ τ : supp, trajProb K pol ν T τ.1 = 1
    rw [Finset.sum_coe_sort supp (fun τ ↦ trajProb K pol ν T τ), ← sum_trajProb_eq_one pol ν T]
    refine sum_subset (filter_subset _ _) fun τ _ hnot ↦ ?_
    have h0 : trajProb K pol ν' T τ = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ τ, hlt⟩))
        (trajProb_nonneg pol hν'_Icc T τ)
    exact hzero_p τ h0
  have hq_sum : ∑ τ : supp, q τ = 1 := by
    change ∑ τ : supp, trajProb K pol ν' T τ.1 = 1
    rw [Finset.sum_coe_sort supp (fun τ ↦ trajProb K pol ν' T τ), ← sum_trajProb_eq_one pol ν' T]
    refine sum_subset (filter_subset _ _) fun τ _ hnot ↦ ?_
    exact le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ τ, hlt⟩))
      (trajProb_nonneg pol hν'_Icc T τ)
  have hkl_eq : discreteKL p q = discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) := by
    unfold discreteKL
    dsimp only [p, q]
    rw [Finset.sum_coe_sort supp (fun τ ↦ if trajProb K pol ν T τ = 0 then 0 else
      trajProb K pol ν T τ * Real.log (trajProb K pol ν T τ / trajProb K pol ν' T τ))]
    refine sum_subset (filter_subset _ _) fun τ _ hnot ↦ ?_
    have h0 : trajProb K pol ν' T τ = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ τ, hlt⟩))
        (trajProb_nonneg pol hν'_Icc T τ)
    simp [hzero_p τ h0]
  have hdiff_round (s : Fin T) :
      (∑ τ : supp, q τ * (if pulledAt τ.1 s = j then (1 : ℝ) else 0)) -
        (∑ τ : supp, p τ * (if pulledAt τ.1 s = j then (1 : ℝ) else 0)) ≤
      Real.sqrt (discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) / 2) := by
    let A : Finset supp := univ.filter (fun τ ↦ pulledAt τ.1 s = j)
    have hsum_eq (f : supp → ℝ) :
        ∑ τ : supp, f τ * (if pulledAt τ.1 s = j then (1 : ℝ) else 0) = ∑ τ ∈ A, f τ := by
      simp [A, sum_filter]
    rw [hsum_eq q, hsum_eq p]
    have hpinsk := pinsker_event_sq_le hp_nn hp_sum hq_pos' hq_sum A
    rw [hkl_eq] at hpinsk
    have hsq : (∑ τ ∈ A, q τ - ∑ τ ∈ A, p τ) ^ 2 ≤
        discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) / 2 := by
      nlinarith
    have habs : |∑ τ ∈ A, q τ - ∑ τ ∈ A, p τ| ≤
        Real.sqrt (discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) / 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    exact (le_abs_self _).trans habs
  have hexp_eq (f : Fin K → ℝ) (hf0 : ∀ τ, trajProb K pol ν' T τ = 0 → trajProb K pol f T τ = 0) :
      expectedPulls K pol f j T =
        ∑ s : Fin T, ∑ τ : supp, trajProb K pol f T τ.1 *
          (if pulledAt τ.1 s = j then (1 : ℝ) else 0) := by
    unfold expectedPulls
    simp_rw [pullCount_eq_sum_pulledAt j, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_coe_sort supp (fun τ ↦ trajProb K pol f T τ *
      (if pulledAt τ s = j then (1 : ℝ) else 0))]
    symm
    refine sum_subset (filter_subset _ _) fun τ _ hnot ↦ ?_
    have h0 : trajProb K pol ν' T τ = 0 :=
      le_antisymm (by simpa [supp] using hnot) (trajProb_nonneg pol hν'_Icc T τ)
    simp [hf0 τ h0]
  rw [hexp_eq ν' (fun _ h ↦ h), hexp_eq ν hzero_p, ← sum_sub_distrib]
  calc ∑ s : Fin T,
        ((∑ τ : supp, q τ * (if pulledAt τ.1 s = j then (1 : ℝ) else 0)) -
          (∑ τ : supp, p τ * (if pulledAt τ.1 s = j then (1 : ℝ) else 0)))
      ≤ ∑ _s : Fin T, Real.sqrt (discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) / 2) :=
        sum_le_sum fun s _ ↦ hdiff_round s
    _ = (T : ℝ) * Real.sqrt (discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) / 2) := by
        simp

/-- Bretagnolle–Huber inequality on Bernoulli bandit trajectories, allowing zero probabilities
in the policy `pol`. -/
lemma traj_bretagnolle_huber {K : ℕ} (pol : Policy K) {ν ν' : Fin K → ℝ}
    (hν : ∀ i, ν i ∈ Set.Icc 0 1) (hν' : ∀ i, ν' i ∈ Set.Ioo 0 1) (T : ℕ) (A : Finset (Traj K T)) :
    (1 / 2 : ℝ) * Real.exp (-discreteKL (trajProb K pol ν T) (trajProb K pol ν' T)) ≤
      ∑ τ ∈ Aᶜ, trajProb K pol ν T τ + ∑ τ ∈ A, trajProb K pol ν' T τ := by
  have hzero_p : ∀ τ, trajProb K pol ν' T τ = 0 → trajProb K pol ν T τ = 0 :=
    trajProb_eq_zero_of_eq_zero pol hν' T
  have hν'_Icc : ∀ i, ν' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(hν' i).1.le, (hν' i).2.le⟩
  let supp : Finset (Traj K T) := univ.filter (fun τ ↦ 0 < trajProb K pol ν' T τ)
  let p : supp → ℝ := fun τ ↦ trajProb K pol ν T τ.1
  let q : supp → ℝ := fun τ ↦ trajProb K pol ν' T τ.1
  have hp_nn : ∀ τ, 0 ≤ p τ := fun τ ↦ trajProb_nonneg pol hν T τ.1
  have hq_pos' : ∀ τ, 0 < q τ := fun τ ↦ (mem_filter.mp τ.2).2
  have hp_sum : ∑ τ : supp, p τ = 1 := by
    change ∑ τ : supp, trajProb K pol ν T τ.1 = 1
    rw [Finset.sum_coe_sort supp (fun τ ↦ trajProb K pol ν T τ), ← sum_trajProb_eq_one pol ν T]
    exact sum_subset (filter_subset _ _) fun τ _ hnot ↦
      hzero_p τ (le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ τ, hlt⟩))
        (trajProb_nonneg pol hν'_Icc T τ))
  have hq_sum : ∑ τ : supp, q τ = 1 := by
    change ∑ τ : supp, trajProb K pol ν' T τ.1 = 1
    rw [Finset.sum_coe_sort supp (fun τ ↦ trajProb K pol ν' T τ), ← sum_trajProb_eq_one pol ν' T]
    exact sum_subset (filter_subset _ _) fun τ _ hnot ↦
      le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ τ, hlt⟩))
        (trajProb_nonneg pol hν'_Icc T τ)
  have hkl_eq : discreteKL p q = discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) := by
    unfold discreteKL
    dsimp only [p, q]
    rw [Finset.sum_coe_sort supp (fun τ ↦ if trajProb K pol ν T τ = 0 then 0 else
      trajProb K pol ν T τ * Real.log (trajProb K pol ν T τ / trajProb K pol ν' T τ))]
    exact sum_subset (filter_subset _ _) fun τ _ hnot ↦ by
      have h0 : trajProb K pol ν' T τ = 0 :=
        le_antisymm (not_lt.mp fun hlt ↦ hnot (mem_filter.mpr ⟨mem_univ τ, hlt⟩))
          (trajProb_nonneg pol hν'_Icc T τ)
      simp [hzero_p τ h0]
  let As : Finset supp := univ.filter (fun τ ↦ τ.1 ∈ A)
  have hbh := bretagnolle_huber_le hp_nn hp_sum hq_pos' hq_sum As
  rw [hkl_eq] at hbh
  have h1 : ∑ τ ∈ Asᶜ, p τ ≤ ∑ τ ∈ Aᶜ, trajProb K pol ν T τ := by
    have heq : ∑ τ ∈ Asᶜ, p τ = ∑ τ ∈ supp.filter (fun τ ↦ τ ∉ A), trajProb K pol ν T τ := by
      rw [show Asᶜ = univ.filter (fun τ : supp ↦ τ.1 ∉ A) by ext τ; simp [As]]
      rw [Finset.sum_filter,
        Finset.sum_coe_sort supp (fun τ ↦ if τ ∉ A then trajProb K pol ν T τ else 0),
        ← Finset.sum_filter]
    rw [heq]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ ↦ trajProb_nonneg pol hν T τ)
    intro τ hτ; exact mem_compl.mpr (mem_filter.mp hτ).2
  have h2 : ∑ τ ∈ As, q τ ≤ ∑ τ ∈ A, trajProb K pol ν' T τ := by
    have heq : ∑ τ ∈ As, q τ = ∑ τ ∈ supp.filter (fun τ ↦ τ ∈ A), trajProb K pol ν' T τ := by
      rw [Finset.sum_filter,
        Finset.sum_coe_sort supp (fun τ ↦ if τ ∈ A then trajProb K pol ν' T τ else 0),
        ← Finset.sum_filter]
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (fun τ hτ ↦ (mem_filter.mp hτ).2)
      (fun τ _ _ ↦ trajProb_nonneg pol hν'_Icc T τ)
  linarith

/-! ### Part 3: Minimax lower bounds (`[auer2002]`) -/

/-- **Auer–Cesa-Bianchi–Freund–Schapire minimax Bernoulli lower bound** (`[auer2002]`):
for any `K ≥ 2`, horizon `T ≥ K`, and adaptive randomized policy `pol`, there exists a Bernoulli
bandit instance `ν : Fin K → ℝ` with means in `[1/2, 3/4]` whose expected pseudo-regret is at
least `(1 / (16 √2)) √(K T)`.
This statement differs from `[auer2002]` by formulating the two-point Bernoulli family on
explicit finite trajectory spaces with the explicit constant `1 / (16 √2)`. -/
@[main_result, cite auer2002 "Theorem 5.1, minimax bandit lower bound" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := lowerBound)
    (rate := "Omega(sqrt(K * T))")]
theorem auer_minimax_bernoulli_lower_bound {K T : ℕ} [NeZero K]
    (hK : 2 ≤ K) (hT : K ≤ T) (pol : Policy K) :
    ∃ ν : Fin K → ℝ, (∀ i, ν i ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) ∧
      1 / (16 * Real.sqrt 2) * Real.sqrt ((K : ℝ) * T) ≤ expectedRegret K pol ν T := by
  let ν₀ : Fin K → ℝ := fun _ ↦ 1 / 2
  have hν₀_Icc : ∀ i, ν₀ i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [ν₀]
  have hsum_pulls := sum_expectedPulls_eq pol ν₀ T
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  -- Pigeonhole: pick arm j with E_{ν₀}[N_T(j)] ≤ T / K.
  have hmin : ∃ j : Fin K, expectedPulls K pol ν₀ j T ≤ (T : ℝ) / K := by
    by_contra hall
    push Not at hall
    have : (T : ℝ) < ∑ i : Fin K, expectedPulls K pol ν₀ i T := by
      calc (T : ℝ) = ∑ _ : Fin K, (T : ℝ) / K := by
            simp [card_univ]; field_simp [hK_pos.ne']
        _ < ∑ i : Fin K, expectedPulls K pol ν₀ i T :=
            sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hall i
    linarith
  obtain ⟨j, hj⟩ := hmin
  let ε : ℝ := (1 / 4) * Real.sqrt ((K : ℝ) / (2 * T))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    have hd : (K : ℝ) / (2 * T) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : K ≤ 2 * T)
    calc ε ≤ (1 / 4) * Real.sqrt 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by norm_num)
      _ = 1 / 4 := by simp
  let νj : Fin K → ℝ := fun i ↦ if i = j then 1 / 2 + ε else 1 / 2
  have hνj_Ioo : ∀ i, νj i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    dsimp [νj]; split_ifs <;> constructor <;> linarith
  have hνj_Icc : ∀ i, νj i ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := fun i ↦ by
    dsimp [νj]; split_ifs <;> constructor <;> linarith
  -- KL divergence between P_{ν₀} and P_{νj}.
  have hkl : discreteKL (trajProb K pol ν₀ T) (trajProb K pol νj T) ≤
      ((T : ℝ) / K) * (4 * ε ^ 2) := by
    rw [trajKL_eq_sum_expectedPulls_mul_kl pol hν₀_Icc hνj_Ioo T]
    have hsum_eq : ∑ i : Fin K, expectedPulls K pol ν₀ i T * bernoulliKL (ν₀ i) (νj i) =
        expectedPulls K pol ν₀ j T * bernoulliKL (1 / 2) (1 / 2 + ε) := by
      rw [sum_eq_single j]
      · simp [ν₀, νj]
      · intro i _ hi
        have hzero : bernoulliKL (1 / 2) (1 / 2) = 0 := by simp [bernoulliKL]
        simp only [ν₀, νj, ite_eq_right hi, hzero, mul_zero]
      · simp
    rw [hsum_eq]
    have hbd := bernoulliKL_half_le hε_pos.le hε_le
    calc expectedPulls K pol ν₀ j T * bernoulliKL (1 / 2) (1 / 2 + ε)
        ≤ expectedPulls K pol ν₀ j T * (4 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hbd (expectedPulls_nonneg pol hν₀_Icc j T)
      _ ≤ ((T : ℝ) / K) * (4 * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
  have hdiff_le : expectedPulls K pol νj j T - expectedPulls K pol ν₀ j T ≤
      (T : ℝ) * Real.sqrt (discreteKL (trajProb K pol ν₀ T) (trajProb K pol νj T) / 2) :=
    expectedPulls_sub_le_mul_sqrt_kl pol hν₀_Icc hνj_Ioo j T
  have hkl_num : ((T : ℝ) / K) * (4 * ε ^ 2) = 1 / 8 := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hK_pos.ne', hT_pos.ne']
    ring
  have hsqrt_le :
      Real.sqrt (discreteKL (trajProb K pol ν₀ T) (trajProb K pol νj T) / 2) ≤ 1 / 4 := by
    calc Real.sqrt (discreteKL (trajProb K pol ν₀ T) (trajProb K pol νj T) / 2)
        ≤ Real.sqrt ((1 / 8) / 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 4 := by
          rw [show (1 / 8 : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpulls_j_le : expectedPulls K pol νj j T ≤ (3 / 4 : ℝ) * T := by
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hTK : (T : ℝ) / K ≤ (T : ℝ) / 2 := div_le_div_of_nonneg_left hT_pos.le (by norm_num) hK2
    have hTmul : (T : ℝ) * Real.sqrt (discreteKL (trajProb K pol ν₀ T) (trajProb K pol νj T) / 2) ≤
        (T : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hsqrt_le hT_pos.le
    linarith
  have hreg_eq : expectedRegret K pol νj T = ε * ((T : ℝ) - expectedPulls K pol νj j T) := by
    have hsup : univ.sup' univ_nonempty νj = 1 / 2 + ε := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun i _ ↦ by dsimp [νj]; split_ifs <;> linarith
      · exact (show 1 / 2 + ε = νj j by simp [νj]).le.trans (Finset.le_sup' νj (mem_univ j))
    unfold expectedRegret
    rw [hsup]
    have : ∑ i : Fin K, ((1 / 2 + ε) - νj i) * expectedPulls K pol νj i T =
        ∑ i : Fin K, ε * (if i = j then 0 else expectedPulls K pol νj i T) := by
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [νj]; split_ifs <;> ring
    rw [this, ← mul_sum]
    have hrest : ∑ i : Fin K, (if i = j then (0 : ℝ) else expectedPulls K pol νj i T) =
        (T : ℝ) - expectedPulls K pol νj j T := by
      have htot := sum_expectedPulls_eq pol νj T
      have hsp : ∑ i : Fin K, expectedPulls K pol νj i T =
          expectedPulls K pol νj j T +
            ∑ i : Fin K, (if i = j then (0 : ℝ) else expectedPulls K pol νj i T) := by
        rw [← add_sum_erase _ _ (mem_univ j)]
        congr 1
        rw [← add_sum_erase _ _ (mem_univ j)]
        simp only [↓reduceIte, zero_add]
        exact sum_congr rfl fun i hi ↦ by rw [ite_eq_right (ne_of_mem_erase hi)]
      linarith
    rw [hrest]
  refine ⟨νj, hνj_Icc, ?_⟩
  rw [hreg_eq]
  have hprod : ε * ((1 / 4 : ℝ) * T) = 1 / (16 * Real.sqrt 2) * Real.sqrt ((K : ℝ) * T) := by
    dsimp [ε]
    have hsq : Real.sqrt ((K : ℝ) / (2 * T)) * T =
        Real.sqrt ((K : ℝ) * T) / Real.sqrt 2 := by
      rw [show (K : ℝ) / (2 * T) = ((K : ℝ) / T) / 2 by ring,
        Real.sqrt_div (by positivity), div_mul_eq_mul_div]
      rw [show Real.sqrt ((K : ℝ) / T) * T = Real.sqrt ((K : ℝ) * T) by
        calc Real.sqrt ((K : ℝ) / T) * T
            = Real.sqrt ((K : ℝ) / T) * Real.sqrt (T ^ 2) := by rw [Real.sqrt_sq hT_pos.le]
          _ = Real.sqrt ((K : ℝ) / T * T ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt ((K : ℝ) * T) := by congr 1; field_simp [hT_pos.ne']]
    calc (1 / 4 * Real.sqrt ((K : ℝ) / (2 * T))) * ((1 / 4 : ℝ) * T)
        = (1 / 16) * (Real.sqrt ((K : ℝ) / (2 * T)) * T) := by ring
      _ = (1 / 16) * (Real.sqrt ((K : ℝ) * T) / Real.sqrt 2) := by rw [hsq]
      _ = 1 / (16 * Real.sqrt 2) * Real.sqrt ((K : ℝ) * T) := by ring
  calc 1 / (16 * Real.sqrt 2) * Real.sqrt ((K : ℝ) * T)
      = ε * ((1 / 4 : ℝ) * T) := hprod.symm
    _ ≤ ε * ((T : ℝ) - expectedPulls K pol νj j T) :=
        mul_le_mul_of_nonneg_left (by linarith) hε_pos.le

/-! ### Part 4: Lai–Robbins asymptotic lower bound (`[lai1985]`) -/

/-- A policy is **uniformly good** (consistent) in the sense of `[lai1985]` if for every
interior Bernoulli instance `ν ∈ (0, 1)^K` and every `α > 0`, `E_ν[R_T] / T^α → 0` as `T → ∞`. -/
def IsUniformlyGood (K : ℕ) [NeZero K] (pol : Policy K) : Prop :=
  ∀ ν : Fin K → ℝ, (∀ i, ν i ∈ Set.Ioo (0 : ℝ) 1) →
    ∀ α : ℝ, 0 < α → Tendsto (fun T : ℕ ↦ expectedRegret K pol ν T / (T : ℝ) ^ α) atTop (𝓝 0)

/-- **Lai–Robbins asymptotic pull-count lower bound** (`[lai1985]`):
for any uniformly good policy `pol`, any interior Bernoulli instance `ν ∈ (0, 1)^K`, and any
suboptimal arm `i` (`ν i < μ^*`),
`1 / d(ν i, μ^*) ≤ liminf_{T → ∞} E_ν[N_T(i)] / log T` in `EReal`.
This statement differs from `[lai1985]` by restricting to interior Bernoulli rewards, allowing
non-unique optimal arms, and stating the limit inferior in `EReal` to avoid boundedness junk
values. -/
@[main_result, cite lai1985 "Theorem 1, asymptotic bandit pull-count lower bound"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := lowerBound)
    (rate := "liminf E[N_T(i)] / log T >= 1 / d(mu_i, mu^*)")]
theorem lai_robbins_pull_count_lower_bound {K : ℕ} [NeZero K] {pol : Policy K}
    (hgood : IsUniformlyGood K pol) {ν : Fin K → ℝ} (hν : ∀ i, ν i ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin K} (hsub : ν i < univ.sup' univ_nonempty ν) :
    ((1 / bernoulliKL (ν i) (univ.sup' univ_nonempty ν) : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ ((expectedPulls K pol ν i T / Real.log T : ℝ) : EReal)) atTop := by
  set μStar := univ.sup' univ_nonempty ν
  have hμ_pos : 0 < μStar := lt_trans (hν i).1 hsub
  have hμ_lt1 : μStar < 1 := by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty ν
    exact lt_of_le_of_lt (by simpa [μStar] using hj.le) (hν j).2
  have hν_Icc : ∀ j, ν j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hν j).1.le, (hν j).2.le⟩
  have hΔ_pos : 0 < μStar - ν i := sub_pos.mpr hsub
  have hkl_pos : 0 < bernoulliKL (ν i) μStar := by
    have hpin := two_mul_sq_le_bernoulliKL (hν i).1.le (hν i).2.le hμ_pos hμ_lt1
    have hsq : 0 < (ν i - μStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsub.ne)
    linarith
  -- Step 1: for any ε > 0 with μStar + ε < 1 and any α ∈ (0, 1), eventually
  -- (1 - α) / d(ν i, μStar + ε) ≤ E_ν[N_T(i)] / log T.
  have hstep : ∀ ε : ℝ, 0 < ε → μStar + ε < 1 → ∀ α : ℝ, 0 < α → α < 1 →
      ∀ᶠ T : ℕ in atTop,
        (1 - α) / bernoulliKL (ν i) (μStar + ε) ≤ expectedPulls K pol ν i T / Real.log T := by
    intro ε hε0 hε1 α hα0 hα1
    let ν' : Fin K → ℝ := fun j ↦ if j = i then μStar + ε else ν j
    have hν'_Ioo : ∀ j, ν' j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
      dsimp [ν']; split_ifs
      · exact ⟨by linarith, hε1⟩
      · exact hν j
    have hν'_Icc : ∀ j, ν' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hν'_Ioo j).1.le, (hν'_Ioo j).2.le⟩
    have hkl'_pos : 0 < bernoulliKL (ν i) (μStar + ε) := by
      have hpin := two_mul_sq_le_bernoulliKL (hν i).1.le (hν i).2.le (by linarith) hε1
      have : 0 < (ν i - (μStar + ε)) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
    have hsup' : univ.sup' univ_nonempty ν' = μStar + ε := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun j _ ↦ by
          dsimp [ν']; split_ifs
          · exact le_rfl
          · exact (Finset.le_sup' ν (mem_univ j)).trans (by linarith)
      · exact (show μStar + ε = ν' i by simp [ν']).le.trans (Finset.le_sup' ν' (mem_univ i))
    -- Use consistency with exponent β = α / 2.
    set β : ℝ := α / 2
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hev1 : ∀ᶠ T : ℕ in atTop, expectedRegret K pol ν T / (T : ℝ) ^ β ≤ (μStar - ν i) / 4 :=
      ((Metric.tendsto_atTop.mp (hgood ν hν β hβ_pos)) ((μStar - ν i) / 4) (by linarith)) |>
        fun ⟨N, hN⟩ ↦ eventually_atTop.mpr ⟨N, fun T hT ↦ by
          have := hN T hT; rw [Real.dist_eq, sub_zero] at this
          exact (le_abs_self _).trans this.le⟩
    have hev2 : ∀ᶠ T : ℕ in atTop, expectedRegret K pol ν' T / (T : ℝ) ^ β ≤ ε / 4 :=
      ((Metric.tendsto_atTop.mp (hgood ν' hν'_Ioo β hβ_pos)) (ε / 4) (by linarith)) |>
        fun ⟨N, hN⟩ ↦ eventually_atTop.mpr ⟨N, fun T hT ↦ by
          have := hN T hT; rw [Real.dist_eq, sub_zero] at this
          exact (le_abs_self _).trans this.le⟩
    have hev3 : ∀ᶠ T : ℕ in atTop, (2 : ℕ) ≤ T := eventually_ge_atTop 2
    have hev4 : ∀ᶠ T : ℕ in atTop, Real.log 2 ≤ β * Real.log (T : ℝ) := by
      have htend : Tendsto (fun T : ℕ ↦ β * Real.log (T : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hβ_pos
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact htend.eventually_ge_atTop (Real.log 2)
    filter_upwards [hev1, hev2, hev3, hev4] with T hR1 hR2 hT2 hlog2
    have hT_pos : (0 : ℝ) < T := by positivity
    have hlogT_pos : 0 < Real.log (T : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hTβ_pos : 0 < (T : ℝ) ^ β := Real.rpow_pos_of_pos hT_pos β
    have hR1' : expectedRegret K pol ν T ≤ (μStar - ν i) / 4 * (T : ℝ) ^ β :=
      (div_le_iff₀ hTβ_pos).mp hR1
    have hR2' : expectedRegret K pol ν' T ≤ ε / 4 * (T : ℝ) ^ β :=
      (div_le_iff₀ hTβ_pos).mp hR2
    -- Markov bounds on event A = {τ | (pullCount i T τ : ℝ) ≤ T / 2}.
    let A : Finset (Traj K T) := univ.filter (fun τ ↦ (pullCount i T τ : ℝ) ≤ (T : ℝ) / 2)
    have hmarkov1 : ∑ τ ∈ Aᶜ, trajProb K pol ν T τ ≤
        (2 / (T : ℝ)) * expectedPulls K pol ν i T := by
      have h1 : (T : ℝ) / 2 * ∑ τ ∈ Aᶜ, trajProb K pol ν T τ ≤ expectedPulls K pol ν i T := by
        rw [mul_sum]
        calc ∑ τ ∈ Aᶜ, (T : ℝ) / 2 * trajProb K pol ν T τ
            ≤ ∑ τ ∈ Aᶜ, trajProb K pol ν T τ * (pullCount i T τ : ℝ) := by
              refine sum_le_sum fun τ hτ ↦ ?_
              have hgt : (T : ℝ) / 2 < (pullCount i T τ : ℝ) := by
                simpa [A] using hτ
              nlinarith [trajProb_nonneg pol hν_Icc T τ]
          _ ≤ expectedPulls K pol ν i T :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _)
                fun τ _ _ ↦ mul_nonneg (trajProb_nonneg pol hν_Icc T τ) (Nat.cast_nonneg _)
      have hmul := (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 / T)).mpr h1
      have hcancel : (2 / (T : ℝ)) * ((T : ℝ) / 2) = 1 := by field_simp [hT_pos.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    have hmarkov2 : ∑ τ ∈ A, trajProb K pol ν' T τ ≤
        (2 / (T : ℝ)) * ((T : ℝ) - expectedPulls K pol ν' i T) := by
      have h1 : (T : ℝ) / 2 * ∑ τ ∈ A, trajProb K pol ν' T τ ≤
          (T : ℝ) - expectedPulls K pol ν' i T := by
        have hcomp : (T : ℝ) - expectedPulls K pol ν' i T =
            ∑ τ : Traj K T, trajProb K pol ν' T τ * ((T : ℝ) - (pullCount i T τ : ℝ)) := by
          unfold expectedPulls
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sum_trajProb_eq_one pol ν' T, one_mul]
        rw [hcomp, mul_sum]
        calc ∑ τ ∈ A, (T : ℝ) / 2 * trajProb K pol ν' T τ
            ≤ ∑ τ ∈ A, trajProb K pol ν' T τ * ((T : ℝ) - (pullCount i T τ : ℝ)) := by
              refine sum_le_sum fun τ hτ ↦ ?_
              have hle : (pullCount i T τ : ℝ) ≤ (T : ℝ) / 2 := (mem_filter.mp hτ).2
              nlinarith [trajProb_nonneg pol hν'_Icc T τ]
          _ ≤ ∑ τ : Traj K T, trajProb K pol ν' T τ * ((T : ℝ) - (pullCount i T τ : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ ↦ by
                have hle_T : pullCount i T τ ≤ T := by
                  have hsum := sum_pullCount_eq T τ
                  calc pullCount i T τ ≤ ∑ j : Fin K, pullCount j T τ :=
                        single_le_sum (f := fun j ↦ pullCount j T τ)
                          (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
                    _ = T := hsum
                exact mul_nonneg (trajProb_nonneg pol hν'_Icc T τ)
                  (sub_nonneg.mpr (Nat.cast_le.mpr hle_T))
      have hmul := (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 / T)).mpr h1
      have hcancel : (2 / (T : ℝ)) * ((T : ℝ) / 2) = 1 := by field_simp [hT_pos.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    have hN1 : expectedPulls K pol ν i T ≤ expectedRegret K pol ν T / (μStar - ν i) := by
      rw [le_div_iff₀ hΔ_pos]
      unfold expectedRegret
      have hterm := single_le_sum
        (f := fun j ↦ (μStar - ν j) * expectedPulls K pol ν j T)
        (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (Finset.le_sup' ν (mem_univ j)))
          (expectedPulls_nonneg pol hν_Icc j T))
        (mem_univ i)
      linarith
    have hN2 : (T : ℝ) - expectedPulls K pol ν' i T ≤ expectedRegret K pol ν' T / ε := by
      rw [le_div_iff₀ hε0]
      unfold expectedRegret
      rw [hsup']
      have htot := sum_expectedPulls_eq pol ν' T
      have hsub_eq : (T : ℝ) - expectedPulls K pol ν' i T =
          ∑ j ∈ univ.erase i, expectedPulls K pol ν' j T := by
        linarith [add_sum_erase univ (fun j ↦ expectedPulls K pol ν' j T) (mem_univ i)]
      rw [hsub_eq, sum_mul, ← add_sum_erase univ _ (mem_univ i)]
      have h0 : ((μStar + ε) - ν' i) * expectedPulls K pol ν' i T = 0 := by simp [ν']
      rw [h0, zero_add]
      refine sum_le_sum fun j hj ↦ ?_
      have hji : j ≠ i := ne_of_mem_erase hj
      have hjle : ν' j ≤ μStar := by
        simp only [ν', ite_eq_right hji]; exact Finset.le_sup' ν (mem_univ j)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (expectedPulls_nonneg pol hν'_Icc j T)
    have hsum_err : ∑ τ ∈ Aᶜ, trajProb K pol ν T τ + ∑ τ ∈ A, trajProb K pol ν' T τ ≤
        (T : ℝ) ^ β / (T : ℝ) := by
      have h1 : expectedPulls K pol ν i T ≤ (1 / 4 : ℝ) * (T : ℝ) ^ β := by
        calc expectedPulls K pol ν i T ≤ expectedRegret K pol ν T / (μStar - ν i) := hN1
          _ ≤ ((μStar - ν i) / 4 * (T : ℝ) ^ β) / (μStar - ν i) :=
              div_le_div_of_nonneg_right hR1' hΔ_pos.le
          _ = (1 / 4 : ℝ) * (T : ℝ) ^ β := by field_simp [hΔ_pos.ne']
      have h2 : (T : ℝ) - expectedPulls K pol ν' i T ≤ (1 / 4 : ℝ) * (T : ℝ) ^ β := by
        calc (T : ℝ) - expectedPulls K pol ν' i T ≤ expectedRegret K pol ν' T / ε := hN2
          _ ≤ (ε / 4 * (T : ℝ) ^ β) / ε := div_le_div_of_nonneg_right hR2' hε0.le
          _ = (1 / 4 : ℝ) * (T : ℝ) ^ β := by field_simp [hε0.ne']
      have h2_nn : 0 ≤ 2 / (T : ℝ) := by positivity
      calc ∑ τ ∈ Aᶜ, trajProb K pol ν T τ + ∑ τ ∈ A, trajProb K pol ν' T τ
          ≤ (2 / (T : ℝ)) * expectedPulls K pol ν i T +
              (2 / (T : ℝ)) * ((T : ℝ) - expectedPulls K pol ν' i T) := add_le_add hmarkov1 hmarkov2
        _ = (2 / (T : ℝ)) * (expectedPulls K pol ν i T + ((T : ℝ) - expectedPulls K pol ν' i T)) :=
              by ring
        _ ≤ (2 / (T : ℝ)) * ((1 / 4 : ℝ) * (T : ℝ) ^ β + (1 / 4 : ℝ) * (T : ℝ) ^ β) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) h2_nn
        _ = (T : ℝ) ^ β / (T : ℝ) := by ring
    have hbh := traj_bretagnolle_huber pol hν_Icc hν'_Ioo T A
    have hkl_eq : discreteKL (trajProb K pol ν T) (trajProb K pol ν' T) =
        expectedPulls K pol ν i T * bernoulliKL (ν i) (μStar + ε) := by
      rw [trajKL_eq_sum_expectedPulls_mul_kl pol hν_Icc hν'_Ioo T, sum_eq_single i]
      · simp [ν']
      · intro j _ hji
        have hzero : bernoulliKL (ν j) (ν j) = 0 := by simp [bernoulliKL]
        simp [ν', hji, hzero]
      · simp
    rw [hkl_eq] at hbh
    have hexp_le : (1 / 2 : ℝ) * Real.exp (-(expectedPulls K pol ν i T *
        bernoulliKL (ν i) (μStar + ε))) ≤ (T : ℝ) ^ β / (T : ℝ) := hbh.trans hsum_err
    have hlog_ineq : Real.log ((1 / 2 : ℝ) * Real.exp (-(expectedPulls K pol ν i T *
        bernoulliKL (ν i) (μStar + ε)))) ≤ Real.log ((T : ℝ) ^ β / (T : ℝ)) :=
      Real.log_le_log (by positivity) hexp_le
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_div hTβ_pos.ne' hT_pos.ne', Real.log_rpow hT_pos,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog_ineq
    have hbound : (1 - α) * Real.log (T : ℝ) ≤
        expectedPulls K pol ν i T * bernoulliKL (ν i) (μStar + ε) := by
      have hα : α = 2 * β := by dsimp [β]; ring
      rw [hα]; linarith
    rw [div_le_div_iff₀ hkl'_pos hlogT_pos]
    linarith
  -- Step 2: take sup over α → 0⁺ and ε → 0⁺ via continuity of bernoulliKL.
  have hlim_ge : ∀ ε : ℝ, 0 < ε → μStar + ε < 1 → ∀ α : ℝ, 0 < α → α < 1 →
      (((1 - α) / bernoulliKL (ν i) (μStar + ε) : ℝ) : EReal) ≤
        Filter.liminf
          (fun T : ℕ ↦ ((expectedPulls K pol ν i T / Real.log T : ℝ) : EReal)) atTop := by
    intro ε hε0 hε1 α hα0 hα1
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hstep ε hε0 hε1 α hα0 hα1] with T hT
    exact EReal.coe_le_coe_iff.mpr hT
  have hcont : ContinuousAt (fun ε : ℝ ↦ bernoulliKL (ν i) (μStar + ε)) 0 := by
    have hc : ContinuousAt (fun q : ℝ ↦ bernoulliKL (ν i) q) (μStar + 0) :=
      (continuousOn_bernoulliKL_right (hν i).1 (hν i).2).continuousAt
        (IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩)
    exact ContinuousAt.comp (g := fun q : ℝ ↦ bernoulliKL (ν i) q)
      (f := fun ε : ℝ ↦ μStar + ε) hc (continuousAt_const.add continuousAt_id)
  -- Show for every c < 1 / d(ν i, μStar), c ≤ liminf.
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := EReal.exists_between_coe_real hlt
  have hlim_c : Tendsto (fun ε : ℝ ↦ (1 - ε) / bernoulliKL (ν i) (μStar + ε))
      (𝓝[>] 0) (𝓝 (1 / bernoulliKL (ν i) μStar)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 1) :=
      ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)
        |>.trans_eq (by simp)
    have h2 : Tendsto (fun ε : ℝ ↦ bernoulliKL (ν i) (μStar + ε))
        (𝓝[>] 0) (𝓝 (bernoulliKL (ν i) μStar)) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    exact h1.div h2 hkl_pos.ne'
  have hev_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < (1 - ε) / bernoulliKL (ν i) (μStar + ε) :=
    hlim_c.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hc_lt))
  have hev_sm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (min 1 (1 - μStar)) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (sub_pos.mpr hμ_lt1))
  obtain ⟨ε, hε_gt, hε_mem⟩ := (hev_gt.and hev_sm).exists
  have hε0 : 0 < ε := hε_mem.1
  have hε1 : ε < 1 := lt_of_lt_of_le hε_mem.2 (min_le_left _ _)
  have hμε : μStar + ε < 1 := by
    have := lt_of_lt_of_le hε_mem.2 (min_le_right _ _); linarith
  have hle := (EReal.coe_le_coe_iff.mpr hε_gt.le).trans (hlim_ge ε hε0 hμε ε hε0 hε1)
  exact not_lt_of_ge hle hc_gt

/-- **Lai–Robbins asymptotic regret lower bound** (`[lai1985]`):
for any uniformly good policy `pol` and any interior Bernoulli instance `ν ∈ (0, 1)^K`,
`∑_{Δ_i > 0} Δ_i / d(ν i, μ^*) ≤ liminf_{T → ∞} E_ν[R_T] / log T` in `EReal`.
This statement differs from `[lai1985]` by restricting to interior Bernoulli rewards and stating
the limit inferior in `EReal`. -/
@[main_result, cite lai1985 "Theorem 2, asymptotic bandit regret lower bound"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := lowerBound)
    (rate := "liminf E[R_T] / log T >= sum_{Delta_i > 0} Delta_i / d(mu_i, mu^*)")]
theorem lai_robbins_regret_lower_bound {K : ℕ} [NeZero K] {pol : Policy K}
    (hgood : IsUniformlyGood K pol) {ν : Fin K → ℝ} (hν : ∀ i, ν i ∈ Set.Ioo (0 : ℝ) 1) :
    let μStar := univ.sup' univ_nonempty ν
    ((∑ i ∈ univ.filter (fun j ↦ ν j < μStar),
      (μStar - ν i) / bernoulliKL (ν i) μStar : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ ((expectedRegret K pol ν T / Real.log T : ℝ) : EReal)) atTop := by
  set μStar := univ.sup' univ_nonempty ν
  let subArms : Finset (Fin K) := univ.filter (fun j ↦ ν j < μStar)
  have hterm_ge (i : Fin K) (hi : i ∈ subArms) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ T : ℕ in atTop,
        ((μStar - ν i) / bernoulliKL (ν i) μStar - δ) ≤
          (μStar - ν i) * (expectedPulls K pol ν i T / Real.log T) := by
    have hsub : ν i < μStar := (mem_filter.mp hi).2
    have hΔ : 0 < μStar - ν i := sub_pos.mpr hsub
    have hli := lai_robbins_pull_count_lower_bound hgood hν hsub
    have hlt : (((1 / bernoulliKL (ν i) μStar - δ / (μStar - ν i) : ℝ) : EReal)) <
        Filter.liminf (fun T : ℕ ↦ ((expectedPulls K pol ν i T / Real.log T : ℝ) : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith [div_pos hδ hΔ])).trans_le hli
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with T hT
    have hTr : 1 / bernoulliKL (ν i) μStar - δ / (μStar - ν i) <
        expectedPulls K pol ν i T / Real.log T := EReal.coe_lt_coe_iff.mp hT
    have hm := mul_le_mul_of_nonneg_left hTr.le hΔ.le
    have hsimp : (μStar - ν i) * (1 / bernoulliKL (ν i) μStar - δ / (μStar - ν i)) =
        (μStar - ν i) / bernoulliKL (ν i) μStar - δ := by field_simp [hΔ.ne']
    linarith
  have hsum_ev : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ T : ℕ in atTop,
        (∑ i ∈ subArms, (μStar - ν i) / bernoulliKL (ν i) μStar) - δ ≤
          expectedRegret K pol ν T / Real.log T := by
    intro δ hδ
    by_cases hne : subArms.Nonempty
    · have hcard : (0 : ℝ) < subArms.card := by exact_mod_cast hne.card_pos
      have hev : ∀ᶠ T : ℕ in atTop,
          ∀ i ∈ subArms,
            (μStar - ν i) / bernoulliKL (ν i) μStar - δ / subArms.card ≤
              (μStar - ν i) * (expectedPulls K pol ν i T / Real.log T) :=
        (eventually_all_finset subArms).mpr fun i hi ↦
          hterm_ge i hi (δ / subArms.card) (by positivity)
      filter_upwards [hev, eventually_ge_atTop 2] with T hT hT2
      have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hsum_le :
          ∑ i ∈ subArms, ((μStar - ν i) / bernoulliKL (ν i) μStar - δ / subArms.card) ≤
            ∑ i ∈ subArms, (μStar - ν i) * (expectedPulls K pol ν i T / Real.log T) :=
        sum_le_sum hT
      have hlhs : ∑ i ∈ subArms, ((μStar - ν i) / bernoulliKL (ν i) μStar - δ / subArms.card) =
          (∑ i ∈ subArms, (μStar - ν i) / bernoulliKL (ν i) μStar) - δ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
      have hrhs : ∑ i ∈ subArms, (μStar - ν i) * (expectedPulls K pol ν i T / Real.log T) =
          expectedRegret K pol ν T / Real.log T := by
        unfold expectedRegret
        rw [sum_div]
        have hν_Icc : ∀ j, ν j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hν j).1.le, (hν j).2.le⟩
        rw [show (∑ i : Fin K, (μStar - ν i) * expectedPulls K pol ν i T / Real.log T) =
            ∑ i ∈ subArms, (μStar - ν i) * expectedPulls K pol ν i T / Real.log T by
          symm
          refine sum_subset (filter_subset _ _) fun j _ hnot ↦ ?_
          have hge : μStar ≤ ν j := by simpa [subArms] using hnot
          have hle : ν j ≤ μStar := Finset.le_sup' ν (mem_univ j)
          simp [le_antisymm hle hge]]
        exact sum_congr rfl fun i _ ↦ by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      filter_upwards [eventually_ge_atTop 2] with T hT2
      have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hν_Icc : ∀ j, ν j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hν j).1.le, (hν j).2.le⟩
      have hreg_nn : 0 ≤ expectedRegret K pol ν T :=
        sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (Finset.le_sup' ν (mem_univ j)))
          (expectedPulls_nonneg pol hν_Icc j T)
      rw [hne, sum_empty, zero_sub]
      exact (neg_nonpos.mpr hδ.le).trans (div_nonneg hreg_nn hlog_pos.le)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := EReal.exists_between_coe_real hlt
  set δ := (∑ i ∈ subArms, (μStar - ν i) / bernoulliKL (ν i) μStar) - c
  have hle : (c : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ ((expectedRegret K pol ν T / Real.log T : ℝ) : EReal)) atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hsum_ev δ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc_lt))] with T hT
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact not_lt_of_ge hle hc_gt

end OptimizationDynamics.BanditLowerBound
