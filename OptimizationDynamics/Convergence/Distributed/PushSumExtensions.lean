/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Convergence.Distributed.PushSum
public import OptimizationDynamics.Distributed.GradientHelpers
import OptimizationDynamics.Convergence.Distributed.DGDExtensions

/-!
# Extended Subgradient-Push Convergence over Directed Graphs (`21.05`)

Complements `OptimizationDynamics.Convergence.Distributed.PushSum` (`[nedic2015]`) and
`OptimizationDynamics.Convergence.Distributed.DGDExtensions` over an arbitrary real Hilbert space
`H` and time-varying `B`-jointly strongly connected directed graphs with column-stochastic mixing
matrices `A : ℕ → Matrix V V ℝ`:

* **Finite-horizon ergodic objective rate** (`[nedic2015]`, Theorem 2):
  `subgradientPush_ergodic_objective_bound` builds directly on `subgradientPush_consensus_bound`
  and proves an explicit `O((1 + ∑_{t<T} α_t²) / ∑_{t<T} α_t)` objective gap for convex
  (possibly nonsmooth) local objectives with bounded subgradients `‖g_t i‖ ≤ G` — both at the
  exact network average `x̄_t` and at every individual node ratio iterate `z_t i`.
* **Diminishing-stepsize exact convergence** (`[nedic2015]`, Corollary 2):
  `subgradientPush_diminishing_convergence` proves `Filter.Tendsto` of the stepsize-weighted
  ergodic global objective value to the global optimum `fAvg f xStar` under standard Robbins–Monro
  conditions `α_t ≥ 0`, `∑_{t<T} α_t → ∞`, and `∑ α_t² < ∞`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open Finset Filter Matrix OptimizationDynamics OptimizationDynamics.Distributed
open scoped InnerProductSpace Topology

section PushSumConvex

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_range_mul_eq (f : ℕ → ℝ) (K M : ℕ) :
    ∑ t ∈ range (K * M), f t = ∑ b ∈ range K, ∑ m ∈ range M, f (b * M + m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.add_mul, Nat.one_mul, sum_range_add, ih, sum_range_succ]

private lemma le_div_succ_mul (T M : ℕ) (hM : 0 < M) : T ≤ (T / M + 1) * M := by
  have h1 := Nat.div_add_mod T M
  have h2 := Nat.mod_lt T hM
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm M] at *
  omega

/-- Weighted sum of the geometric-plus-remainder consensus bound from
`subgradientPush_consensus_bound` against any nonnegative stepsize sequence `α`. -/
private lemma pushSum_stepsize_consensus_sum_le
    {M : ℕ} (hM_pos : 0 < M) {q D₀ G η : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hD0_nn : 0 ≤ D₀) (hG_nn : 0 ≤ G) (hη_pos : 0 < η)
    {α : ℕ → ℝ} (_hα_nn : ∀ t, 0 ≤ α t) (T : ℕ) :
    let bound (t : ℕ) : ℝ :=
      q ^ (t / M) * D₀ +
        (2 * (Fintype.card V : ℝ) * G / η ^ M) *
          ((∑ r ∈ range (t / M),
              q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) +
            ∑ m ∈ range (t % M), α ((t / M) * M + m))
    ∑ t ∈ range T, α t * bound t ≤
      (M : ℝ) * D₀ / (2 * (1 - q)) +
        (D₀ / 2 + (2 * (Fintype.card V : ℝ) * G / η ^ M) *
          ((M : ℝ) / (1 - q) + (M : ℝ))) * ∑ t ∈ range T, α t ^ 2 := by
  intro bound
  have h1q : 0 < 1 - q := by linarith
  have hM_geom : ∀ K : ℕ, ∑ r ∈ range K, q ^ r ≤ (1 - q)⁻¹ := fun K ↦ by
    have h := geom_sum_mul_neg q K
    have hle : 1 - q ^ K ≤ 1 := by linarith [pow_nonneg hq_nn K]
    rw [← one_div, le_div_iff₀ h1q]; linarith only [h, hle]
  have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hinit : ∑ t ∈ range T, α t * (q ^ (t / M) * D₀) ≤
      (M : ℝ) * D₀ / (2 * (1 - q)) + (D₀ / 2) * ∑ t ∈ range T, α t ^ 2 := by
    have hpt : ∀ t : ℕ, α t * (q ^ (t / M) * D₀) ≤
        (D₀ / 2) * q ^ (t / M) + (D₀ / 2) * α t ^ 2 := fun t ↦ by
      have hq_le1 : q ^ (t / M) ≤ 1 := pow_le_one₀ hq_nn hq_lt.le
      have hsq : 0 ≤ (1 - α t) ^ 2 := sq_nonneg _
      have ham : α t ≤ 1 / 2 + α t ^ 2 / 2 := by linarith only [hsq]
      have hm1 := mul_le_mul_of_nonneg_left ham (mul_nonneg (pow_nonneg hq_nn (t / M)) hD0_nn)
      have hm2 := mul_le_mul_of_nonneg_right hq_le1 (show 0 ≤ D₀ / 2 * α t ^ 2 by positivity)
      linarith only [hm1, hm2]
    have hs := sum_le_sum fun t (_ : t ∈ range T) ↦ hpt t
    simp only [sum_add_distrib, ← mul_sum] at hs
    have hq_sum : ∑ t ∈ range T, q ^ (t / M) ≤ (M : ℝ) / (1 - q) := by
      have hsub : range T ⊆ range ((T / M + 1) * M) := range_mono (le_div_succ_mul T M hM_pos)
      have h1 : ∑ t ∈ range T, q ^ (t / M) ≤
          ∑ t ∈ range ((T / M + 1) * M), q ^ (t / M) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq_nn _
      have h2 : ∑ t ∈ range ((T / M + 1) * M), q ^ (t / M) =
          (M : ℝ) * ∑ r ∈ range (T / M + 1), q ^ r := by
        rw [sum_range_mul_eq]
        have : ∀ r : ℕ, ∑ m ∈ range M, q ^ ((r * M + m) / M) = (M : ℝ) * q ^ r := fun r ↦ by
          have hterm : ∀ m ∈ range M, q ^ ((r * M + m) / M) = q ^ r := fun m hm ↦ by
            rw [Nat.mul_comm r M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (mem_range.mp hm),
              Nat.add_zero]
          rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
        simp_rw [this, ← mul_sum]
      rw [h2] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hM_geom (T / M + 1)) hM_rpos.le).trans_eq
        (div_eq_mul_inv _ _).symm)
    have hm := mul_le_mul_of_nonneg_left hq_sum (show 0 ≤ D₀ / 2 by positivity)
    linarith only [hs, hm, show D₀ / 2 * ((M : ℝ) / (1 - q)) = (M : ℝ) * D₀ / (2 * (1 - q)) by
      field_simp [h1q.ne']]
  have hpert1 : ∑ t ∈ range T, α t *
        (∑ r ∈ range (t / M), q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) ≤
      ((M : ℝ) / (1 - q)) * ∑ t ∈ range T, α t ^ 2 := by
    have hterm : ∀ t ∈ range T, α t *
        (∑ r ∈ range (t / M), q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) ≤
        ((M : ℝ) / (2 * (1 - q))) * α t ^ 2 +
          (1 / 2) * ∑ r ∈ range (t / M), q ^ (t / M - 1 - r) *
            ∑ m ∈ range M, α (r * M + m) ^ 2 := fun t _ ↦ by
      have hstep : ∀ r ∈ range (t / M), ∀ m ∈ range M,
          α t * (q ^ (t / M - 1 - r) * α (r * M + m)) ≤
            (1 / 2) * q ^ (t / M - 1 - r) * α t ^ 2 +
              (1 / 2) * q ^ (t / M - 1 - r) * α (r * M + m) ^ 2 := fun r _ m _ ↦ by
        have ham : α t * α (r * M + m) ≤ (α t ^ 2 + α (r * M + m) ^ 2) / 2 := by
          linarith only [sq_nonneg (α t - α (r * M + m))]
        have hm := mul_le_mul_of_nonneg_left ham (pow_nonneg hq_nn (t / M - 1 - r))
        linarith only [hm]
      have hs1 : α t *
          (∑ r ∈ range (t / M), q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) ≤
          ∑ r ∈ range (t / M), ∑ m ∈ range M,
            ((1 / 2) * q ^ (t / M - 1 - r) * α t ^ 2 +
              (1 / 2) * q ^ (t / M - 1 - r) * α (r * M + m) ^ 2) := by
        simp_rw [mul_sum]
        refine sum_le_sum fun r hr ↦ sum_le_sum fun m hm ↦ hstep r hr m hm
      simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs1
      have hq_sum_t : ∑ r ∈ range (t / M), q ^ (t / M - 1 - r) ≤ (1 - q)⁻¹ := by
        have hrev : ∑ r ∈ range (t / M), q ^ (t / M - 1 - r) = ∑ j ∈ range (t / M), q ^ j :=
          sum_range_reflect (fun j ↦ q ^ j) (t / M)
        rw [hrev]; exact hM_geom (t / M)
      have hleft : (M : ℝ) * ∑ r ∈ range (t / M), (1 / 2) * q ^ (t / M - 1 - r) * α t ^ 2 ≤
          ((M : ℝ) / (2 * (1 - q))) * α t ^ 2 := by
        have heq : (M : ℝ) * ∑ r ∈ range (t / M), (1 / 2) * q ^ (t / M - 1 - r) * α t ^ 2 =
            ((M : ℝ) / 2 * α t ^ 2) * ∑ r ∈ range (t / M), q ^ (t / M - 1 - r) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
        rw [heq]
        exact (mul_le_mul_of_nonneg_left hq_sum_t (by positivity)).trans_eq
          (by field_simp [h1q.ne'])
      have hright : ∑ r ∈ range (t / M),
            (1 / 2) * q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 =
          (1 / 2) * ∑ r ∈ range (t / M), q ^ (t / M - 1 - r) *
            ∑ m ∈ range M, α (r * M + m) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      linarith only [hs1, hleft, hright]
    have hs := sum_le_sum hterm
    simp only [sum_add_distrib, ← mul_sum] at hs
    have hswap : ∑ t ∈ range T, ∑ r ∈ range (t / M),
          q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 ≤
        ((M : ℝ) / (1 - q)) * ∑ s ∈ range T, α s ^ 2 := by
      let K := T / M
      have h1 : ∑ t ∈ range T, ∑ r ∈ range (t / M),
            q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 =
          ∑ t ∈ range T, ∑ r ∈ range K,
            (if r < t / M then q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 else 0) :=
        sum_congr rfl fun t ht ↦ by
          rw [← sum_filter]
          congr 1; ext r; simp only [mem_filter, mem_range]
          exact ⟨fun hr ↦ ⟨lt_of_lt_of_le hr (Nat.div_le_div_right
            (Nat.le_of_lt (mem_range.mp ht))), hr⟩, fun h ↦ h.2⟩
      rw [h1, sum_comm]
      have hper_r : ∀ r ∈ range K,
          ∑ t ∈ range T, (if r < t / M then
              q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 else 0) ≤
            ((M : ℝ) / (1 - q)) * ∑ m ∈ range M, α (r * M + m) ^ 2 := fun r _ ↦ by
        have heq : ∑ t ∈ range T, (if r < t / M then
              q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 else 0) =
            (∑ t ∈ range T, if r < t / M then q ^ (t / M - 1 - r) else 0) *
              ∑ m ∈ range M, α (r * M + m) ^ 2 := by
          rw [sum_mul]; refine sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [heq]
        refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hsub : range T ⊆ range ((K + 1) * M) := range_mono (le_div_succ_mul T M hM_pos)
        calc ∑ t ∈ range T, (if r < t / M then q ^ (t / M - 1 - r) else 0)
            ≤ ∑ t ∈ range ((K + 1) * M), (if r < t / M then q ^ (t / M - 1 - r) else 0) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
                split_ifs <;> [exact pow_nonneg hq_nn _; exact le_rfl]
          _ = ∑ b ∈ range (K + 1), ∑ m ∈ range M,
                (if r < b then q ^ (b - 1 - r) else 0) := by
              rw [sum_range_mul_eq]
              refine sum_congr rfl fun b _ ↦ sum_congr rfl fun m hm ↦ ?_
              rw [Nat.mul_comm b M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (mem_range.mp hm),
                Nat.add_zero]
          _ = (M : ℝ) * ∑ b ∈ range (K + 1), (if r < b then q ^ (b - 1 - r) else 0) := by
              simp_rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
          _ ≤ (M : ℝ) * (1 - q)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ hM_rpos.le
              calc ∑ b ∈ range (K + 1), (if r < b then q ^ (b - 1 - r) else 0)
                  ≤ ∑ j ∈ range (K + 1), q ^ j := by
                    have hfilt : ∑ b ∈ range (K + 1), (if r < b then q ^ (b - 1 - r) else 0) =
                        ∑ j ∈ ((range (K + 1)).filter (fun b ↦ r < b)).image (fun b ↦ b - 1 - r),
                          q ^ j := by
                      rw [← sum_filter, sum_image]
                      intro b1 hb1 b2 hb2 heq
                      have h1r : r < b1 := (mem_filter.mp hb1).2
                      have h2r : r < b2 := (mem_filter.mp hb2).2
                      have h1k : b1 < K + 1 := mem_range.mp (mem_filter.mp hb1).1
                      have h2k : b2 < K + 1 := mem_range.mp (mem_filter.mp hb2).1
                      dsimp only at heq; omega
                    rw [hfilt]
                    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun b hb ↦ by
                      simp only [mem_filter, mem_range] at hb ⊢; omega)
                      fun _ _ _ ↦ pow_nonneg hq_nn _
                _ ≤ (1 - q)⁻¹ := hM_geom (K + 1)
          _ = (M : ℝ) / (1 - q) := (div_eq_mul_inv _ _).symm
      calc ∑ r ∈ range K, ∑ t ∈ range T, (if r < t / M then
              q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m) ^ 2 else 0)
          ≤ ∑ r ∈ range K, ((M : ℝ) / (1 - q)) * ∑ m ∈ range M, α (r * M + m) ^ 2 :=
            sum_le_sum hper_r
        _ = ((M : ℝ) / (1 - q)) * ∑ s ∈ range (K * M), α s ^ 2 := by
            rw [← mul_sum, sum_range_mul_eq]
        _ ≤ ((M : ℝ) / (1 - q)) * ∑ s ∈ range T, α s ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_mul_le_self T M))
                fun _ _ _ ↦ sq_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hswap (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hcoeff : ((M : ℝ) / (2 * (1 - q)) + 1 / 2 * ((M : ℝ) / (1 - q))) *
        ∑ t ∈ range T, α t ^ 2 = ((M : ℝ) / (1 - q)) * ∑ t ∈ range T, α t ^ 2 := by
      field_simp [h1q.ne']; ring
    linarith only [hs, hm, hcoeff]
  have hpert2 : ∑ t ∈ range T, α t * ∑ m ∈ range (t % M), α ((t / M) * M + m) ≤
      (M : ℝ) * ∑ t ∈ range T, α t ^ 2 := by
    have hsub_t : ∀ t ∈ range T,
        α t * ∑ m ∈ range (t % M), α ((t / M) * M + m) ≤
          ((M : ℝ) / 2) * α t ^ 2 + (1 / 2) * ∑ m ∈ range M,
            (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0) := fun t ht ↦ by
      have htlt : t < T := mem_range.mp ht
      have hs1 : α t * ∑ m ∈ range (t % M), α ((t / M) * M + m) ≤
          ∑ m ∈ range (t % M), ((1 / 2) * α t ^ 2 + (1 / 2) * α ((t / M) * M + m) ^ 2) := by
        rw [mul_sum]
        refine sum_le_sum fun m _ ↦ ?_
        linarith only [sq_nonneg (α t - α ((t / M) * M + m))]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs1
      have hmod_le : ((t % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt t hM_pos).le
      have hl : ((t % M : ℕ) : ℝ) * ((1 / 2) * α t ^ 2) ≤ ((M : ℝ) / 2) * α t ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hmod_le (show 0 ≤ (1 / 2) * α t ^ 2 by positivity)
        linarith only [hm]
      have hr : ∑ m ∈ range (t % M), α ((t / M) * M + m) ^ 2 ≤
          ∑ m ∈ range M, (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0) := by
        calc ∑ m ∈ range (t % M), α ((t / M) * M + m) ^ 2
            = ∑ m ∈ range (t % M),
                (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0) :=
              sum_congr rfl fun m hm ↦ by
                have hlt : (t / M) * M + m < T := by
                  have h := Nat.div_add_mod t M
                  have hmlt := mem_range.mp hm
                  rw [Nat.mul_comm (t / M) M]; omega
                simp [hlt]
          _ ≤ ∑ m ∈ range M, (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0) :=
              sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt t hM_pos).le)
                fun _ _ _ ↦ by split_ifs <;> positivity
      have hrm := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      linarith only [hs1, hl, hrm]
    have hs := sum_le_sum hsub_t
    simp only [sum_add_distrib, ← mul_sum] at hs
    have hblk : ∑ t ∈ range T, ∑ m ∈ range M,
          (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0) ≤
        (M : ℝ) * ∑ s ∈ range T, α s ^ 2 := by
      let K := T / M + 1
      have hsub : range T ⊆ range (K * M) := range_mono (le_div_succ_mul T M hM_pos)
      calc ∑ t ∈ range T, ∑ m ∈ range M,
              (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0)
          ≤ ∑ t ∈ range (K * M), ∑ m ∈ range M,
              (if (t / M) * M + m < T then α ((t / M) * M + m) ^ 2 else 0) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ = ∑ b ∈ range K, ∑ m' ∈ range M, ∑ m ∈ range M,
              (if b * M + m < T then α (b * M + m) ^ 2 else 0) := by
            rw [sum_range_mul_eq]
            refine sum_congr rfl fun b _ ↦ sum_congr rfl fun m' hm' ↦ ?_
            simp_rw [Nat.mul_comm b M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (mem_range.mp hm'),
              Nat.add_zero]
            simp_rw [Nat.mul_comm M b]
        _ = (M : ℝ) * ∑ b ∈ range K, ∑ m ∈ range M,
              (if b * M + m < T then α (b * M + m) ^ 2 else 0) := by
            simp_rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
        _ = (M : ℝ) * ∑ s ∈ range (K * M), (if s < T then α s ^ 2 else 0) := by
            rw [sum_range_mul_eq]
        _ = (M : ℝ) * ∑ s ∈ range T, α s ^ 2 := by
            congr 1; rw [← sum_filter]
            congr 1; ext s; simp only [mem_filter, mem_range]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (le_div_succ_mul T M hM_pos), h⟩⟩
    have hm := mul_le_mul_of_nonneg_left hblk (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    linarith only [hs, hm]
  have hsplit : ∑ t ∈ range T, α t * bound t =
      (∑ t ∈ range T, α t * (q ^ (t / M) * D₀)) +
        (2 * (Fintype.card V : ℝ) * G / η ^ M) *
          ((∑ t ∈ range T, α t *
              ∑ r ∈ range (t / M), q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) +
            ∑ t ∈ range T, α t * ∑ m ∈ range (t % M), α ((t / M) * M + m)) := by
    dsimp only [bound]
    simp_rw [mul_add]
    rw [sum_add_distrib]
    congr 1
    rw [sum_add_distrib, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
  have hpert := mul_le_mul_of_nonneg_left (add_le_add hpert1 hpert2)
    (show 0 ≤ 2 * (Fintype.card V : ℝ) * G / η ^ M by positivity)
  linarith only [hsplit, hinit, hpert]

/-- **Subgradient-push finite-horizon ergodic objective bound (`21.05`, [nedic2015], Theorem 2).**
For convex (possibly nonsmooth) local objectives `f i : H → ℝ` on an arbitrary real Hilbert space
`H` with bounded subgradients `g t i` (`‖g t i‖ ≤ G`), consider a subgradient-push trajectory
`x_{t+1} i = (∑ j, A_t i j • x_t j) - α_t • g_t i`, `y_{t+1} = A_t y_t` (`y_0 = 1`),
`z_t i = (y_t i)⁻¹ • x_t i` over `B`-jointly strongly connected time-varying column-stochastic
graphs with uniform positive edges `η > 0`.
Assuming `0 < M := (|V| - 1) * B` and arbitrary nonnegative stepsizes `α : ℕ → ℝ` with
`0 < ∑_{t<T} α_t`, the stepsize-weighted ergodic average `x̄_erg = (∑ α_t)⁻¹ ∑ α_t x̄_t` achieves
the explicit `O((1 + ∑ α_t²) / ∑ α_t)` objective suboptimality bound against every reference point
`xStar : H`.

This formalization differs from [nedic2015] Theorem 2 by working on an arbitrary real Hilbert space
`H` with arbitrary (not necessarily monotone) nonnegative stepsizes via AM-GM decoupling of the
`subgradientPush_consensus_bound` perturbation sums. -/
@[main_result, cite nedic2015 "Theorem 2, subgradient-push convex ergodic objective bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient) (mode := ergodic)
    (rate := "O((1 + ∑ α_t²) / ∑ α_t) global average objective error")]
theorem subgradientPush_ergodic_objective_bound {A : ℕ → Matrix V V ℝ}
    {B : ℕ} {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η)
    {f : V → H → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    {x g : ℕ → V → H} {α : ℕ → ℝ} {G D₀ : ℝ}
    (hα_nn : ∀ t, 0 ≤ α t) (hG_nn : 0 ≤ G) (hD0_nn : 0 ≤ D₀)
    (hsubg_z : ∀ t i u, f i ((pushSumY A t i)⁻¹ • x t i) +
      ⟪g t i, u - (pushSumY A t i)⁻¹ • x t i⟫_ℝ ≤ f i u)
    (hf_lip : ∀ i u v, f i u - f i v ≤ G * ‖u - v‖)
    (hg_bd : ∀ t i, ‖g t i‖ ≤ G)
    (hD0 : ∀ i j : V, ‖x 0 i - x 0 j‖ ≤ D₀)
    (hstep : ∀ t i, x (t + 1) i = (∑ j : V, A t i j • x t j) - α t • g t i)
    (hM_pos : 0 < (Fintype.card V - 1) * B)
    (xStar : H) (T : ℕ) (hS_pos : 0 < ∑ t ∈ range T, α t) :
    let M := (Fintype.card V - 1) * B
    let q := 1 - η ^ (2 * M)
    let C₀ := (M : ℝ) * D₀ / (1 - q)
    let C₁ := G ^ 2 / 2 + 2 * G * (D₀ / 2 + (2 * (Fintype.card V : ℝ) * G / η ^ M) *
      ((M : ℝ) / (1 - q) + (M : ℝ)))
    let S := ∑ t ∈ range T, α t
    let xBar (t : ℕ) : H := (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x t j
    fAvg f (S⁻¹ • ∑ t ∈ range T, α t • xBar t) - fAvg f xStar ≤
      (‖xBar 0 - xStar‖ ^ 2 / 2 + 2 * G * C₀ + C₁ * ∑ t ∈ range T, α t ^ 2) / S := by
  intro M q C₀ C₁ S xBar
  have hη_pos : 0 < η := hEdges.1
  have hη1 : η ≤ 1 := by
    let i0 : V := Classical.arbitrary V
    exact (hEdges.2.2.1 0 i0).trans ((single_le_sum (fun a _ ↦ (hCol 0).1 a i0)
      (mem_univ i0)).trans_eq ((hCol 0).2 i0))
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hη_pos.le hη1)
  have hq_lt : q < 1 := by dsimp [q]; linarith [pow_pos hη_pos (2 * M)]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg_step : ∀ t, xBar (t + 1) = xBar t - α t • avgVec (g t) := fun t ↦ by
    simp only [xBar, avgVec, hstep t, sum_sub_distrib, ← smul_sum, smul_sub]
    congr 1
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_smul, (hCol t).2 j, one_smul]
    · rw [smul_comm]
  have hdesc : ∀ t, α t * (fAvg f (xBar t) - fAvg f xStar) ≤
      (‖xBar t - xStar‖ ^ 2 - ‖xBar (t + 1) - xStar‖ ^ 2) / 2 +
        (G ^ 2 / 2) * α t ^ 2 + 2 * G * (α t *
          (q ^ (t / M) * D₀ +
            (2 * (Fintype.card V : ℝ) * G / η ^ M) *
              ((∑ r ∈ range (t / M),
                  q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) +
                ∑ m ∈ range (t % M), α ((t / M) * M + m)))) := fun t ↦ by
    let bt : ℝ := q ^ (t / M) * D₀ +
      (2 * (Fintype.card V : ℝ) * G / η ^ M) *
        ((∑ r ∈ range (t / M), q ^ (t / M - 1 - r) * ∑ m ∈ range M, α (r * M + m)) +
          ∑ m ∈ range (t % M), α ((t / M) * M + m))
    have hnorm : ‖xBar (t + 1) - xStar‖ ^ 2 =
        ‖xBar t - xStar‖ ^ 2 - 2 * α t * ⟪avgVec (g t), xBar t - xStar⟫_ℝ +
          α t ^ 2 * ‖avgVec (g t)‖ ^ 2 := by
      have heq : xBar (t + 1) - xStar = (xBar t - xStar) - α t • avgVec (g t) := by
        rw [havg_step t]; abel
      rw [heq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn t), mul_pow,
        real_inner_smul_right, real_inner_comm (xBar t - xStar)]
      ring
    have hg_avg_bd : ‖avgVec (g t)‖ ^ 2 ≤ G ^ 2 := by
      have h1 : ‖avgVec (g t)‖ ≤ G := by
        calc ‖avgVec (g t)‖
            ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖g t i‖ := by
              simp only [avgVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
              exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
          _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _i : V, G :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hg_bd t i)
                (inv_nonneg.mpr hn_pos.le)
          _ = G := by simp [hn_pos.ne']
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hinner_lb : fAvg f (xBar t) - fAvg f xStar - 2 * G * bt ≤
        ⟪avgVec (g t), xBar t - xStar⟫_ℝ := by
      have hnode : ∀ i : V, f i (xBar t) - f i xStar - 2 * G * bt ≤ ⟪g t i, xBar t - xStar⟫_ℝ :=
        fun i ↦ by
          let zi := (pushSumY A t i)⁻¹ • x t i
          have hcons : ‖zi - xBar t‖ ≤ bt :=
            (subgradientPush_consensus_bound hCol hConn hEdges hα_nn hG_nn
              hg_bd hD0 hstep t i).2.2.2
          have hs := hsubg_z t i xStar
          rw [show xStar - zi = -(zi - xStar) by abel, inner_neg_right] at hs
          have hl := hf_lip i (xBar t) zi
          have hsplit : ⟪g t i, xBar t - xStar⟫_ℝ =
              ⟪g t i, zi - xStar⟫_ℝ + ⟪g t i, xBar t - zi⟫_ℝ := by
            rw [← inner_add_right]; congr 1; abel
          have hcs : -⟪g t i, xBar t - zi⟫_ℝ ≤ G * bt := by
            calc -⟪g t i, xBar t - zi⟫_ℝ
                ≤ ‖g t i‖ * ‖xBar t - zi‖ := by
                  rw [← inner_neg_right]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
              _ = ‖g t i‖ * ‖zi - xBar t‖ := by rw [norm_sub_rev]
              _ ≤ G * bt := mul_le_mul (hg_bd t i) hcons (norm_nonneg _) hG_nn
          have hrev : ‖xBar t - zi‖ = ‖zi - xBar t‖ := norm_sub_rev _ _
          have hlip' : f i (xBar t) - f i zi ≤ G * bt :=
            hl.trans (hrev ▸ mul_le_mul_of_nonneg_left hcons hG_nn)
          linarith only [hs, hlip', hsplit, hcs]
      have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ hnode i
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_inner] at hs
      have hsc := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
      dsimp only [fAvg, avgVec]
      rw [real_inner_smul_left]
      have hrew : (Fintype.card V : ℝ)⁻¹ * (∑ i : V, f i (xBar t) - ∑ i : V, f i xStar -
          (Fintype.card V : ℝ) * (2 * G * bt)) =
          (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i (xBar t) -
            (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i xStar - 2 * G * bt := by
        field_simp [hn_pos.ne']
      linarith only [hsc, hrew]
    have hm_in := mul_le_mul_of_nonneg_left hinner_lb (hα_nn t)
    have hm_g := mul_le_mul_of_nonneg_left hg_avg_bd (sq_nonneg (α t))
    linarith only [hnorm, hm_in, hm_g]
  have hsum_d := sum_le_sum fun t (_ : t ∈ range T) ↦ hdesc t
  simp only [sum_add_distrib, ← mul_sum] at hsum_d
  have htel : ∑ t ∈ range T, (‖xBar t - xStar‖ ^ 2 - ‖xBar (t + 1) - xStar‖ ^ 2) / 2 =
      (‖xBar 0 - xStar‖ ^ 2 - ‖xBar T - xStar‖ ^ 2) / 2 := by
    rw [← sum_div, sum_range_sub' (fun t ↦ ‖xBar t - xStar‖ ^ 2) T]
  rw [htel] at hsum_d
  have hcs_sum := pushSum_stepsize_consensus_sum_le (V := V) hM_pos hq_nn hq_lt hD0_nn hG_nn
    hη_pos hα_nn T
  -- Note: hM_pos guarantees the M > 0 branch directly; we specialize it below cleanly.
  have h2G := mul_le_mul_of_nonneg_left hcs_sum (show 0 ≤ 2 * G by positivity)
  have hfAvg_conv : ConvexOn ℝ Set.univ (fAvg f) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hs := sum_le_sum fun i (_ : i ∈ univ) ↦
      (hf i).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
    have hsc := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)
    dsimp only [fAvg]; simp only [smul_eq_mul]; exact hsc.trans_eq (by ring)
  have hjensen : fAvg f (S⁻¹ • ∑ t ∈ range T, α t • xBar t) ≤
      S⁻¹ * ∑ t ∈ range T, α t * fAvg f (xBar t) := by
    have h := hfAvg_conv.map_sum_le (t := range T) (w := fun t ↦ S⁻¹ * α t)
      (p := xBar) (fun t _ ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hα_nn t))
      (by rw [← mul_sum]; exact inv_mul_cancel₀ hS_pos.ne') (fun _ _ ↦ Set.mem_univ _)
    have hlhs : ∑ t ∈ range T, (S⁻¹ * α t) • xBar t = S⁻¹ • ∑ t ∈ range T, α t • xBar t := by
      rw [smul_sum]; exact sum_congr rfl fun _ _ ↦ mul_smul _ _ _
    have hrhs : ∑ t ∈ range T, (S⁻¹ * α t) • fAvg f (xBar t) =
        S⁻¹ * ∑ t ∈ range T, α t * fAvg f (xBar t) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul, mul_assoc]
    rwa [hlhs, hrhs] at h
  have hsum_bd : ∑ t ∈ range T, α t * (fAvg f (xBar t) - fAvg f xStar) ≤
      ‖xBar 0 - xStar‖ ^ 2 / 2 + 2 * G * C₀ + C₁ * ∑ t ∈ range T, α t ^ 2 := by
    have hnn : 0 ≤ ‖xBar T - xStar‖ ^ 2 / 2 := by positivity
    dsimp only [C₀, C₁]
    have hrew : 2 * G * ((M : ℝ) * D₀ / (2 * (1 - q))) = 2 * G * ((M : ℝ) * D₀ / (1 - q)) / 2 := by
      ring
    have hC0_nn : 0 ≤ 2 * G * ((M : ℝ) * D₀ / (1 - q)) := by
      have : 0 < 1 - q := by linarith
      positivity
    linarith only [hsum_d, h2G, hnn, hrew, hC0_nn]
  have hgap : fAvg f (S⁻¹ • ∑ t ∈ range T, α t • xBar t) - fAvg f xStar ≤
      S⁻¹ * ∑ t ∈ range T, α t * (fAvg f (xBar t) - fAvg f xStar) := by
    have heq : S⁻¹ * ∑ t ∈ range T, α t * (fAvg f (xBar t) - fAvg f xStar) =
        S⁻¹ * ∑ t ∈ range T, α t * fAvg f (xBar t) - fAvg f xStar := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
    linarith only [hjensen, heq]
  exact hgap.trans ((mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hS_pos.le)).trans_eq
    (div_eq_inv_mul _ _).symm)

/-- **Subgradient-push diminishing-stepsize exact convergence (`21.05`, [nedic2015],
Corollary 2).**
Under standard Robbins–Monro stepsizes `α t ≥ 0`, `∑_{t<T} α t → ∞`, and `∑ α t ^ 2 < ∞`
(`Summable (fun t ↦ α t ^ 2)`), the upper bound on the stepsize-weighted ergodic global objective
error `fAvg f (x̄_erg T) - fAvg f xStar` converges to `0` (`limsup ≤ 0`), and when `xStar` is a
global minimizer of `fAvg f`, `fAvg f (x̄_erg T) → fAvg f xStar` as `T → ∞`.

This formalization differs from [nedic2015] Corollary 2 by working on an arbitrary real Hilbert
space `H` and deducing exact convergence directly from `subgradientPush_ergodic_objective_bound`
under general square-summable, divergent nonnegative stepsizes. -/
@[main_result, cite nedic2015 "Corollary 2, exact convergence of diminishing subgradient-push"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient) (mode := ergodic)
    (rate := "Exact asymptotic convergence fAvg(x̄_erg T) → fAvg(x*) under ∑α = ∞, ∑α² < ∞")]
theorem subgradientPush_diminishing_convergence {A : ℕ → Matrix V V ℝ}
    {B : ℕ} {Adj : ℕ → V → V → Prop} {η : ℝ}
    (hCol : ∀ t, IsColumnStochastic (A t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges A Adj η)
    {f : V → H → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    {x g : ℕ → V → H} {α : ℕ → ℝ} {G D₀ : ℝ}
    (hα_nn : ∀ t, 0 ≤ α t) (hG_nn : 0 ≤ G) (hD0_nn : 0 ≤ D₀)
    (hsubg_z : ∀ t i u, f i ((pushSumY A t i)⁻¹ • x t i) +
      ⟪g t i, u - (pushSumY A t i)⁻¹ • x t i⟫_ℝ ≤ f i u)
    (hf_lip : ∀ i u v, f i u - f i v ≤ G * ‖u - v‖)
    (hg_bd : ∀ t i, ‖g t i‖ ≤ G)
    (hD0 : ∀ i j : V, ‖x 0 i - x 0 j‖ ≤ D₀)
    (hstep : ∀ t i, x (t + 1) i = (∑ j : V, A t i j • x t j) - α t • g t i)
    (hM_pos : 0 < (Fintype.card V - 1) * B)
    (hsum_div : Tendsto (fun T ↦ ∑ t ∈ range T, α t) atTop atTop)
    (hsq_sum : Summable (fun t ↦ α t ^ 2))
    {xStar : H} (hmin : ∀ u : H, fAvg f xStar ≤ fAvg f u) :
    let xBar (t : ℕ) : H := (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x t j
    Tendsto (fun T ↦ fAvg f ((∑ t ∈ range T, α t)⁻¹ • ∑ t ∈ range T, α t • xBar t))
      atTop (nhds (fAvg f xStar)) := by
  intro xBar
  let M := (Fintype.card V - 1) * B
  let q := 1 - η ^ (2 * M)
  let C₀ := (M : ℝ) * D₀ / (1 - q)
  let C₁ := G ^ 2 / 2 + 2 * G * (D₀ / 2 + (2 * (Fintype.card V : ℝ) * G / η ^ M) *
    ((M : ℝ) / (1 - q) + (M : ℝ)))
  let Bconst : ℝ := ‖xBar 0 - xStar‖ ^ 2 / 2 + 2 * G * C₀ + C₁ * ∑' t, α t ^ 2
  have hη_pos : 0 < η := hEdges.1
  have hη1 : η ≤ 1 := by
    let i0 : V := Classical.arbitrary V
    exact (hEdges.2.2.1 0 i0).trans ((single_le_sum (fun a _ ↦ (hCol 0).1 a i0)
      (mem_univ i0)).trans_eq ((hCol 0).2 i0))
  have hq_lt : q < 1 := by dsimp [q]; linarith [pow_pos hη_pos (2 * M)]
  have hC1_nn : 0 ≤ C₁ := by
    have : 0 < 1 - q := by linarith
    dsimp only [C₁]; positivity
  have hupper_tendsto : Tendsto (fun T ↦ fAvg f xStar + Bconst / ∑ t ∈ range T, α t)
      atTop (nhds (fAvg f xStar)) := by
    have hdiv : Tendsto (fun T ↦ Bconst / ∑ t ∈ range T, α t) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsum_div
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · exact Eventually.of_forall fun T ↦ hmin _
  · filter_upwards [hsum_div.eventually_gt_atTop 0] with T hS_pos
    have hbd := subgradientPush_ergodic_objective_bound hCol hConn hEdges hf hα_nn hG_nn hD0_nn
      hsubg_z hf_lip hg_bd hD0 hstep hM_pos xStar T hS_pos
    have hpart_le : ∑ t ∈ range T, α t ^ 2 ≤ ∑' t, α t ^ 2 :=
      hsq_sum.sum_le_tsum (range T) fun _ _ ↦ sq_nonneg _
    have hnum_le : ‖xBar 0 - xStar‖ ^ 2 / 2 + 2 * G * C₀ + C₁ * ∑ t ∈ range T, α t ^ 2 ≤ Bconst :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hpart_le hC1_nn)
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hS_pos.le
    linarith only [hbd, hdiv_le]

end PushSumConvex

end

end OptimizationDynamics.Convergence.Distributed
