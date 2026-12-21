/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
public import OptimizationDynamics.Distributed.NetworkGameFoundations
import OptimizationDynamics.Distributed.GradientHelpers
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Network Games and Distributed Nash Equilibrium Seeking (`21.20`–`21.21`)

This module formalizes noncooperative multi-agent games over communication networks over an
arbitrary real Hilbert space `H`:
- `IsStronglyMonotoneGameOp`, `networkGame_isNashEquilibrium_iff_pseudoGrad_zero`, and
  `networkGame_nash_unique` (`[pavel2020]`): links multiplayer network games with
  `OptimizationDynamics.Game`, proves characterization of unconstrained Nash equilibria by vanishing
  pseudo-gradient `∀ i, F i xStar = 0`, and establishes uniqueness of Nash equilibria for arbitrary
  convex strategy sets under `μ`-strong monotonicity of the pseudo-gradient.
- `IsDistributedNashSeeking` and `distributed_nash_seeking_linear_convergence` (`[tatarenko2021]`):
  formalizes partial-decision information distributed Nash equilibrium seeking over an undirected
  connected network (`HasSpectralMixingGap W ρ`), where each agent `i : V` maintains estimates
  `y k i : V → H` of all players' strategies, averages neighbor estimates via `W`, and descends
  along its own gradient `F i (y k i)`. Under `μ`-strong monotonicity and `L`-Lipschitzness, proves
  geometric convergence `(1 - α μ / (2 |V|))^K` of both the consensus-estimate Lyapunov function and
  the actual strategy-profile error `∑ j, ‖y K j j - xStar j‖²`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed
open scoped InnerProductSpace

section DistributedNashSeeking

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory predicate for distributed Nash equilibrium seeking under partial-decision
information (`[tatarenko2021]`): each agent `i : V` maintains an estimate `y k i : V → H` of all
players' strategies (with `y k i i` being player `i`'s own action), mixes neighbor estimates via
the communication matrix `W`, and applies a local gradient step `- α • F i (y k i)` to its own
action coordinate `j = i`. -/
def IsDistributedNashSeeking (α : ℝ) (W : Matrix V V ℝ) (F : V → (V → H) → H)
    (y : ℕ → V → V → H) : Prop :=
  ∀ k i j, y (k + 1) i j =
    (∑ l : V, W i l • y k l j) - (if i = j then α • F i (y k i) else 0)

omit [DecidableEq V] in
private lemma nash_sum_sub_avgVec_sq_le (z : V → H) :
    ∑ i : V, ‖z i - avgVec z‖ ^ 2 ≤ ∑ i : V, ‖z i‖ ^ 2 := by
  have h1 := sum_norm_sub_eq_add z (0 : H)
  simp only [sub_zero, consensusEnergy] at h1
  have hnn : 0 ≤ (Fintype.card V : ℝ) * ‖avgVec z‖ ^ 2 := by positivity
  linarith

omit [DecidableEq V] in
private lemma nash_D_step
    {F : V → (V → H) → H} {μ : ℝ} {L : NNReal}
    (hmono : IsStronglyMonotoneGameOp F μ)
    (hL : ∀ i (u v : V → H), ‖F i u - F i v‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ l : V, ‖u l - v l‖ ^ 2)
    (hμ : 0 < μ) {xStar : V → H} (hxStar : ∀ i, F i xStar = 0)
    {α ρ : ℝ} (hα_pos : 0 < α) (h1ρ2_le : 1 - ρ ^ 2 ≤ 1)
    (hαL2_bound : α * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / 20)
    (hα_μ : α * μ ≤ (Fintype.card V : ℝ) * (1 - ρ ^ 2) / 4)
    {y : V → V → H} {zNext : V → H}
    (hzBar_step : ∀ j : V, zNext j = avgVec (fun i ↦ y i j) -
      (α / (Fintype.card V : ℝ)) • F j (y j)) :
    let n : ℝ := Fintype.card V
    let η : ℝ := α / n
    let zBar : V → H := fun j ↦ avgVec (fun i ↦ y i j)
    let D_k : ℝ := ∑ j : V, ‖zBar j - xStar j‖ ^ 2
    let E_k : ℝ := ∑ i : V, ∑ j : V, ‖y i j - zBar j‖ ^ 2
    ∑ j : V, ‖zNext j - xStar j‖ ^ 2 ≤ (1 - η * μ) * D_k + (3 * η * (L : ℝ) ^ 2 / μ) * E_k := by
  intro n η zBar D_k E_k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hη_pos : 0 < η := div_pos hα_pos hn_pos
  have hημ_le : η * μ ≤ (1 - ρ ^ 2) / 4 := by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hημ_le1 : η * μ ≤ 1 := by linarith
  have hD_nn : 0 ≤ D_k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : 0 ≤ E_k := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let u : V → H := fun j ↦ zBar j - xStar j - η • F j zBar
  let e : V → H := fun j ↦ η • (F j zBar - F j (y j))
  have hsplit : ∀ j, zNext j - xStar j = u j + e j := fun j ↦ by
    rw [hzBar_step j]; dsimp only [u, e]; rw [smul_sub]; abel
  have hu_sq : ∑ j : V, ‖u j‖ ^ 2 ≤ (1 - 3 / 2 * (η * μ)) * D_k := by
    have hterm : ∀ j : V, ‖u j‖ ^ 2 = ‖zBar j - xStar j‖ ^ 2 -
        2 * η * ⟪F j zBar - F j xStar, zBar j - xStar j⟫_ℝ +
        η ^ 2 * ‖F j zBar - F j xStar‖ ^ 2 := fun j ↦ by
      dsimp only [u]
      rw [hxStar j, sub_zero, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
        norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]; ring
    have hsum_u : ∑ j : V, ‖u j‖ ^ 2 = D_k -
        2 * η * (∑ j : V, ⟪F j zBar - F j xStar, zBar j - xStar j⟫_ℝ) +
        η ^ 2 * ∑ j : V, ‖F j zBar - F j xStar‖ ^ 2 := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    have hm := mul_le_mul_of_nonneg_left (hmono zBar xStar) (by positivity : 0 ≤ 2 * η)
    have hlip : ∑ j : V, ‖F j zBar - F j xStar‖ ^ 2 ≤ n * (L : ℝ) ^ 2 * D_k := by
      calc
        ∑ j : V, ‖F j zBar - F j xStar‖ ^ 2
          ≤ ∑ _j : V, (L : ℝ) ^ 2 * D_k := Finset.sum_le_sum fun j _ ↦ hL j zBar xStar
        _ = n * ((L : ℝ) ^ 2 * D_k) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
        _ = n * (L : ℝ) ^ 2 * D_k := by ring
    have hlip_mul := mul_le_mul_of_nonneg_left hlip (sq_nonneg η)
    have hcoeff : η ^ 2 * (n * (L : ℝ) ^ 2) ≤ η * μ / 2 := by
      have heq : η ^ 2 * (n * (L : ℝ) ^ 2) = η * (α * (L : ℝ) ^ 2) := by
        dsimp only [η]; field_simp [hn_pos.ne']
      rw [heq]
      have hle : (1 - ρ ^ 2) * μ / 20 ≤ μ / 2 := by nlinarith [h1ρ2_le, hμ]
      exact (mul_le_mul_of_nonneg_left (hαL2_bound.trans hle) hη_pos.le).trans_eq (by ring)
    have hcoeff_m := mul_le_mul_of_nonneg_right hcoeff hD_nn
    linarith only [hsum_u, hm, hlip_mul, hcoeff_m,
      show η ^ 2 * (n * (L : ℝ) ^ 2 * D_k) = (η ^ 2 * (n * (L : ℝ) ^ 2)) * D_k from by ring,
      show 2 * η * (μ * D_k) = 2 * (η * μ) * D_k from by ring,
      show (1 - 3 / 2 * (η * μ)) * D_k = D_k - 2 * (η * μ) * D_k + (η * μ / 2) * D_k from by ring]
  have he_sq : ∑ j : V, ‖e j‖ ^ 2 ≤ η ^ 2 * (L : ℝ) ^ 2 * E_k := by
    have hterm : ∀ j : V, ‖e j‖ ^ 2 ≤
        η ^ 2 * ((L : ℝ) ^ 2 * ∑ i : V, ‖y j i - zBar i‖ ^ 2) := fun j ↦ by
      dsimp only [e]
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow, norm_sub_rev (F j zBar) (F j (y j))]
      exact mul_le_mul_of_nonneg_left (hL j (y j) zBar) (sq_nonneg η)
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    have hrhs : ∑ j : V, η ^ 2 * ((L : ℝ) ^ 2 * ∑ i : V, ‖y j i - zBar i‖ ^ 2) =
        η ^ 2 * (L : ℝ) ^ 2 * E_k := by
      dsimp only [E_k]; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; ring
    exact hs.trans_eq hrhs
  have hy_sum : ∑ j : V, ‖zNext j - xStar j‖ ^ 2 ≤ (1 + η * μ / 2) * (∑ j : V, ‖u j‖ ^ 2) +
      (1 + (η * μ / 2)⁻¹) * ∑ j : V, ‖e j‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      hsplit j ▸ young_add_sq (u j) (e j) (by positivity : 0 < η * μ / 2)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
  have hm_u := mul_le_mul_of_nonneg_left hu_sq (by positivity : 0 ≤ 1 + η * μ / 2)
  have hm_e := mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ 1 + (η * μ / 2)⁻¹)
  have hc1_m := mul_le_mul_of_nonneg_right
    (show (1 + η * μ / 2) * (1 - 3 / 2 * (η * μ)) ≤ 1 - η * μ by nlinarith [sq_nonneg (η * μ)])
    hD_nn
  have hc2 : (1 + (η * μ / 2)⁻¹) * (η ^ 2 * (L : ℝ) ^ 2) ≤ 3 * η * (L : ℝ) ^ 2 / μ := by
    have heq1 : (1 + (η * μ / 2)⁻¹) * (η ^ 2 * (L : ℝ) ^ 2) =
        (2 + η * μ) * η * (L : ℝ) ^ 2 / μ := by
      field_simp [hη_pos.ne', hμ.ne']; ring
    rw [heq1]; refine div_le_div_of_nonneg_right ?_ hμ.le
    nlinarith [mul_nonneg hη_pos.le (sq_nonneg (L : ℝ))]
  have hc2_m := mul_le_mul_of_nonneg_right hc2 hE_nn
  linarith only [hy_sum, hm_u, hm_e, hc1_m, hc2_m,
    show (1 + η * μ / 2) * ((1 - 3 / 2 * (η * μ)) * D_k) =
      (1 + η * μ / 2) * (1 - 3 / 2 * (η * μ)) * D_k from by ring,
    show (1 + (η * μ / 2)⁻¹) * (η ^ 2 * (L : ℝ) ^ 2 * E_k) =
      (1 + (η * μ / 2)⁻¹) * (η ^ 2 * (L : ℝ) ^ 2) * E_k from by ring]

private lemma nash_E_step
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {F : V → (V → H) → H} {L : NNReal}
    (hL : ∀ i (u v : V → H), ‖F i u - F i v‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ l : V, ‖u l - v l‖ ^ 2)
    {xStar : V → H} (hxStar : ∀ i, F i xStar = 0)
    {α : ℝ} (hα_pos : 0 < α)
    {y yNext : V → V → H}
    (hstep : ∀ i j, yNext i j = (∑ l : V, W i l • y l j) - (if i = j then α • F i (y i) else 0)) :
    let n : ℝ := Fintype.card V
    let zBar : V → H := fun j ↦ avgVec (fun i ↦ y i j)
    let zNext : V → H := fun j ↦ avgVec (fun i ↦ yNext i j)
    let D_k : ℝ := ∑ j : V, ‖zBar j - xStar j‖ ^ 2
    let E_k : ℝ := ∑ i : V, ∑ j : V, ‖y i j - zBar j‖ ^ 2
    ∑ i : V, ∑ j : V, ‖yNext i j - zNext j‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2 + 10 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * E_k +
        (10 * n * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * D_k := by
  intro n zBar zNext D_k E_k
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr (by nlinarith)
  let δ₀ : ℝ := (1 - ρ ^ 2) / (2 * (ρ ^ 2 + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hj_step : ∀ j : V, ∑ i : V, ‖yNext i j - zNext j‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * (∑ i : V, ‖y i j - zBar j‖ ^ 2) +
        (5 / (1 - ρ ^ 2)) * (α ^ 2 * ‖F j (y j)‖ ^ 2) := fun j ↦ by
    let z_j : V → H := fun i ↦ y i j
    let g_j : V → H := fun i ↦ if i = j then α • F i (y i) else 0
    let a_j : V → H := fun i ↦ mixVec W z_j i - zBar j
    let b_j : V → H := fun i ↦ g_j i - avgVec g_j
    have hdiff_eq : ∀ i, yNext i j - zNext j = a_j i - b_j i := fun i ↦ by
      have h1 : yNext i j = mixVec W z_j i - g_j i := hstep i j
      have h2 : zNext j = zBar j - avgVec g_j := by
        have hupd : (fun l ↦ yNext l j) = mixVec W z_j - g_j := by ext l; exact hstep l j
        have havg_mix : avgVec (mixVec W z_j) = zBar j := avgVec_mixVec hW.col_sum z_j
        have havg_sub : avgVec (mixVec W z_j - g_j) = avgVec (mixVec W z_j) - avgVec g_j := by
          simp only [avgVec, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]
        change avgVec (fun l ↦ yNext l j) = _
        rw [hupd, havg_sub, havg_mix]
      rw [h1, h2]; dsimp only [a_j, b_j]; abel
    have hy_sum : ∑ i : V, ‖yNext i j - zNext j‖ ^ 2 ≤
        (1 + δ₀) * (∑ i : V, ‖a_j i‖ ^ 2) + (1 + δ₀⁻¹) * (∑ i : V, ‖b_j i‖ ^ 2) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        hdiff_eq i ▸ young_sub_sq (a_j i) (b_j i) hδ₀_pos
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
    have ha_contr : ∑ i : V, ‖a_j i‖ ^ 2 ≤ ρ ^ 2 * ∑ i : V, ‖z_j i - zBar j‖ ^ 2 := by
      let z0 : V → H := fun i ↦ z_j i - zBar j
      have hmix_eq : ∀ i, a_j i = mixVec W z0 i := fun i ↦ by
        dsimp only [a_j, z0]
        have hc := mixVec_const (H := H) hW.2.1 (zBar j)
        have hsub : mixVec W (fun l ↦ z_j l - zBar j) =
            mixVec W z_j - mixVec W (fun _ ↦ zBar j) := mixVec_sub W z_j (fun _ ↦ zBar j)
        have h1 := congrFun hsub i
        have h2 := congrFun hc i
        simp only [Pi.sub_apply, h2] at h1
        exact h1.symm
      simp_rw [hmix_eq]; exact hW.hilbert_contraction (sum_sub_avgVec z_j)
    have hb_le : ∑ i : V, ‖b_j i‖ ^ 2 ≤ α ^ 2 * ‖F j (y j)‖ ^ 2 := by
      have h2 : ∑ i : V, ‖g_j i‖ ^ 2 = α ^ 2 * ‖F j (y j)‖ ^ 2 := by
        simp only [g_j, apply_ite norm, norm_zero]
        simp [Finset.mem_univ, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
      exact (nash_sum_sub_avgVec_sq_le g_j).trans_eq h2
    have hcA : (1 + δ₀) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
      have hr : (1 + δ₀) * ρ ^ 2 = ρ ^ 2 + ((1 - ρ ^ 2) / 2) * (ρ ^ 2 / (ρ ^ 2 + 1)) := by
        dsimp only [δ₀]; field_simp
      have hfrac : ρ ^ 2 / (ρ ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith only [hr, mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ (1 - ρ ^ 2) / 2)]
    have hcB : 1 + δ₀⁻¹ ≤ 5 / (1 - ρ ^ 2) := by
      have heq : 1 + δ₀⁻¹ = (1 - ρ ^ 2 + 2 * (ρ ^ 2 + 1)) / (1 - ρ ^ 2) := by
        dsimp only [δ₀]; field_simp [h1ρ2_pos.ne']
      rw [heq]; refine div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ρ]) h1ρ2_pos.le
    have ha_nn : 0 ≤ ∑ i : V, ‖z_j i - zBar j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm1 := mul_le_mul_of_nonneg_left ha_contr (by positivity : 0 ≤ 1 + δ₀)
    have hm2 := mul_le_mul_of_nonneg_left hb_le (by positivity : 0 ≤ 1 + δ₀⁻¹)
    have hm3 := mul_le_mul_of_nonneg_right hcA ha_nn
    have hm4 := mul_le_mul_of_nonneg_right hcB (by positivity : 0 ≤ α ^ 2 * ‖F j (y j)‖ ^ 2)
    linarith only [hy_sum, hm1, hm2, hm3, hm4,
      show (1 + δ₀) * (ρ ^ 2 * ∑ i : V, ‖z_j i - zBar j‖ ^ 2) =
        (1 + δ₀) * ρ ^ 2 * ∑ i : V, ‖z_j i - zBar j‖ ^ 2 from by ring]
  have hF_sum : ∑ j : V, α ^ 2 * ‖F j (y j)‖ ^ 2 ≤
      2 * α ^ 2 * (L : ℝ) ^ 2 * E_k + 2 * n * α ^ 2 * (L : ℝ) ^ 2 * D_k := by
    have hj_bd : ∀ j : V, α ^ 2 * ‖F j (y j)‖ ^ 2 ≤
        2 * α ^ 2 * (L : ℝ) ^ 2 * (∑ i : V, ‖y j i - zBar i‖ ^ 2) +
          2 * α ^ 2 * (L : ℝ) ^ 2 * D_k := fun j ↦ by
      have heq : F j (y j) = (F j (y j) - F j zBar) + (F j zBar - F j xStar) := by
        rw [hxStar j, sub_zero]; abel
      have htri : ‖F j (y j)‖ ^ 2 ≤
          2 * ‖F j (y j) - F j zBar‖ ^ 2 + 2 * ‖F j zBar - F j xStar‖ ^ 2 := by
        have h1 := norm_add_le (F j (y j) - F j zBar) (F j zBar - F j xStar)
        rw [← heq] at h1
        nlinarith [norm_nonneg (F j (y j)), norm_nonneg (F j (y j) - F j zBar),
          norm_nonneg (F j zBar - F j xStar),
          sq_nonneg (‖F j (y j) - F j zBar‖ - ‖F j zBar - F j xStar‖)]
      have hl1 := hL j (y j) zBar
      have hl2 := hL j zBar xStar
      nlinarith [sq_nonneg α]
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_bd j
    have hrhs : ∑ j : V, (2 * α ^ 2 * (L : ℝ) ^ 2 * (∑ i : V, ‖y j i - zBar i‖ ^ 2) +
          2 * α ^ 2 * (L : ℝ) ^ 2 * D_k) =
        2 * α ^ 2 * (L : ℝ) ^ 2 * E_k + 2 * n * α ^ 2 * (L : ℝ) ^ 2 * D_k := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, n]
      have hcomm : ∑ j : V, ∑ i : V, ‖y j i - zBar i‖ ^ 2 = E_k := rfl
      rw [hcomm]; ring
    exact hs.trans_eq hrhs
  have hE_swap : ∑ j : V, ∑ i : V, ‖yNext i j - zNext j‖ ^ 2 =
      ∑ i : V, ∑ j : V, ‖yNext i j - zNext j‖ ^ 2 := Finset.sum_comm
  have hE_k_swap : ∑ j : V, ∑ i : V, ‖y i j - zBar j‖ ^ 2 = E_k := by
    dsimp only [E_k]; exact Finset.sum_comm
  have h_rhs : ∑ j : V, (((1 + ρ ^ 2) / 2) * (∑ i : V, ‖y i j - zBar j‖ ^ 2) +
        (5 / (1 - ρ ^ 2)) * (α ^ 2 * ‖F j (y j)‖ ^ 2)) =
      ((1 + ρ ^ 2) / 2) * E_k + (5 / (1 - ρ ^ 2)) * ∑ j : V, α ^ 2 * ‖F j (y j)‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hE_k_swap]
  have hsum_j : ∑ i : V, ∑ j : V, ‖yNext i j - zNext j‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * E_k + (5 / (1 - ρ ^ 2)) * ∑ j : V, α ^ 2 * ‖F j (y j)‖ ^ 2 := by
    rw [← hE_swap, ← h_rhs]
    exact Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_step j
  have hmF := mul_le_mul_of_nonneg_left hF_sum (by positivity : 0 ≤ 5 / (1 - ρ ^ 2))
  have hexp : (5 / (1 - ρ ^ 2)) * (2 * α ^ 2 * (L : ℝ) ^ 2 * E_k +
        2 * n * α ^ 2 * (L : ℝ) ^ 2 * D_k) =
      (10 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * E_k +
        (10 * n * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * D_k := by ring
  linarith only [hsum_j, hmF, hexp]

/-- **Linear convergence of distributed Nash equilibrium seeking (`[tatarenko2021]`, Theorem 2)**
under partial-decision information over an undirected connected network (`HasSpectralMixingGap W ρ`)
and an arbitrary real Hilbert space `H`.
For a `μ`-strongly monotone game pseudo-gradient `F` with `L`-Lipschitz components and Nash
equilibrium `xStar` (`∀ i, F i xStar = 0`), choosing constant stepsize
`0 < α ≤ min ((1 - ρ²) μ / (20 |V|² L²)) (|V| (1 - ρ²) / (4 μ))` yields geometric convergence at
rate `(1 - α μ / (2 |V|))^K` of both the consensus-estimate Lyapunov energy and the actual
strategy-profile error `∑ j, ‖y K j j - xStar j‖²`.
This theorem differs from `[tatarenko2021]` Theorem 2 by treating unconstrained Hilbert-space
strategies directly with an explicit step-size threshold and exact Lyapunov contraction factor. -/
@[main_result, cite tatarenko2021 "Theorem 2, Linear convergence of distributed Nash seeking"
    (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Linear contraction (1 − α μ / (2 |V|))^K")]
theorem distributed_nash_seeking_linear_convergence
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {F : V → (V → H) → H} {μ : ℝ} {L : NNReal}
    (hmono : IsStronglyMonotoneGameOp F μ)
    (hL : ∀ i (u v : V → H), ‖F i u - F i v‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ l : V, ‖u l - v l‖ ^ 2)
    (hμ : 0 < μ)
    {xStar : V → H} (hxStar : ∀ i, F i xStar = 0)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_L2 : α * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / (20 * (Fintype.card V : ℝ) ^ 2))
    (hα_μ : α * μ ≤ (Fintype.card V : ℝ) * (1 - ρ ^ 2) / 4)
    {y : ℕ → V → V → H} (hns : IsDistributedNashSeeking α W F y) (K : ℕ) :
    let n : ℝ := Fintype.card V
    let zBar (k : ℕ) (j : V) : H := avgVec (fun i ↦ y k i j)
    let Φ (k : ℕ) : ℝ :=
      (∑ j : V, ‖zBar k j - xStar j‖ ^ 2) + ∑ i : V, ∑ j : V, ‖y k i j - zBar k j‖ ^ 2
    Φ K ≤ (1 - α * μ / (2 * n)) ^ K * Φ 0 ∧
      ∑ j : V, ‖y K j j - xStar j‖ ^ 2 ≤ 2 * (1 - α * μ / (2 * n)) ^ K * Φ 0 := by
  intro n zBar Φ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2_lt
  have h1ρ2_le : 1 - ρ ^ 2 ≤ 1 := by linarith [sq_nonneg ρ]
  let η : ℝ := α / n
  have hη_pos : 0 < η := div_pos hα_pos hn_pos
  have hαL2_bound : α * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / 20 := by
    have hn2 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
    have hdiv : (1 - ρ ^ 2) * μ / (20 * n ^ 2) ≤ (1 - ρ ^ 2) * μ / 20 :=
      div_le_div_of_nonneg_left (mul_nonneg h1ρ2_pos.le hμ.le) (by norm_num) (by nlinarith)
    exact hα_L2.trans hdiv
  have hstep : ∀ k : ℕ, Φ (k + 1) ≤ (1 - α * μ / (2 * n)) * Φ k := fun k ↦ by
    let D_k : ℝ := ∑ j : V, ‖zBar k j - xStar j‖ ^ 2
    let E_k : ℝ := ∑ i : V, ∑ j : V, ‖y k i j - zBar k j‖ ^ 2
    let D_next : ℝ := ∑ j : V, ‖zBar (k + 1) j - xStar j‖ ^ 2
    let E_next : ℝ := ∑ i : V, ∑ j : V, ‖y (k + 1) i j - zBar (k + 1) j‖ ^ 2
    have hD_nn : 0 ≤ D_k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hE_nn : 0 ≤ E_k :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hzBar_step : ∀ j : V,
        zBar (k + 1) j = zBar k j - η • F j (y k j) := fun j ↦ by
      let z_j : V → H := fun i ↦ y k i j
      let g_j : V → H := fun i ↦ if i = j then α • F i (y k i) else 0
      have hupd : (fun i ↦ y (k + 1) i j) = mixVec W z_j - g_j := by
        ext i; exact hns k i j
      have havg_mix : avgVec (mixVec W z_j) = zBar k j := avgVec_mixVec hW.col_sum z_j
      have havg_g : avgVec g_j = η • F j (y k j) := by
        simp only [avgVec, g_j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, η]
        rw [smul_smul, div_eq_mul_inv, mul_comm]
      have havg_sub : avgVec (mixVec W z_j - g_j) = avgVec (mixVec W z_j) - avgVec g_j := by
        simp only [avgVec, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]
      change avgVec (fun i ↦ y (k + 1) i j) = _
      rw [hupd, havg_sub, havg_mix, havg_g]
    have hD_step : D_next ≤ (1 - η * μ) * D_k + (3 * η * (L : ℝ) ^ 2 / μ) * E_k :=
      nash_D_step hmono hL hμ hxStar hα_pos h1ρ2_le hαL2_bound hα_μ hzBar_step
    have hE_step : E_next ≤
        ((1 + ρ ^ 2) / 2 + 10 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * E_k +
          (10 * n * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * D_k :=
      nash_E_step hW hL hxStar hα_pos (hns k)
    have hcoeff_D : (1 - η * μ) + 10 * n * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2) ≤
        1 - α * μ / (2 * n) := by
      have h1 : 10 * n * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2) ≤ α * μ / (2 * n) := by
        rw [div_le_div_iff₀ h1ρ2_pos (by positivity : 0 < 2 * n)]
        have hn2 : 20 * n ^ 2 * (α * (L : ℝ) ^ 2) ≤ (1 - ρ ^ 2) * μ := by
          have hL2 : α * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / (20 * n ^ 2) := hα_L2
          rw [le_div_iff₀ (by positivity : 0 < 20 * n ^ 2)] at hL2; linarith only [hL2]
        have hmul := mul_le_mul_of_nonneg_left hn2 hα_pos.le
        linarith only [hmul,
          show α * (20 * n ^ 2 * (α * (L : ℝ) ^ 2)) = 10 * n * α ^ 2 * (L : ℝ) ^ 2 * (2 * n)
            from by ring,
          show α * ((1 - ρ ^ 2) * μ) = α * μ * (1 - ρ ^ 2) from by ring]
      have hη_eq : η * μ = α * μ / n := by dsimp only [η]; ring
      linarith only [h1, hη_eq, show α * μ / n = 2 * (α * μ / (2 * n)) from by ring]
    have hcoeff_E : 3 * η * (L : ℝ) ^ 2 / μ +
        ((1 + ρ ^ 2) / 2 + 10 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) ≤ 1 - α * μ / (2 * n) := by
      have ht1 : 3 * η * (L : ℝ) ^ 2 / μ ≤ (3 / 20 : ℝ) * (1 - ρ ^ 2) := by
        have h1 : η * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / (20 * n) := by
          dsimp only [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos (by positivity)]
          have h2 : α * (L : ℝ) ^ 2 * (20 * n ^ 2) ≤ (1 - ρ ^ 2) * μ := by
            have hL2 : α * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / (20 * n ^ 2) := hα_L2
            rw [le_div_iff₀ (by positivity : 0 < 20 * n ^ 2)] at hL2; exact hL2
          nlinarith [hn_pos]
        have h2 : 3 * (η * (L : ℝ) ^ 2) ≤ 3 * ((1 - ρ ^ 2) * μ / 20) := by
          have hdiv : (1 - ρ ^ 2) * μ / (20 * n) ≤ (1 - ρ ^ 2) * μ / 20 :=
            div_le_div_of_nonneg_left (mul_nonneg h1ρ2_pos.le hμ.le) (by norm_num) (by nlinarith)
          linarith only [h1, hdiv]
        rw [div_le_iff₀ hμ]
        have heq : 3 * η * (L : ℝ) ^ 2 = 3 * (η * (L : ℝ) ^ 2) := by ring
        linarith only [h2, heq,
          show 3 * ((1 - ρ ^ 2) * μ / 20) = (3 / 20 : ℝ) * (1 - ρ ^ 2) * μ from by ring]
      have ht2 : 10 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2) ≤ (1 / 8 : ℝ) * (1 - ρ ^ 2) := by
        have h1 : 10 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2) ≤ α * μ / (2 * n ^ 2) := by
          rw [div_le_div_iff₀ h1ρ2_pos (by positivity : 0 < 2 * n ^ 2)]
          have hn2 : 20 * n ^ 2 * (α * (L : ℝ) ^ 2) ≤ (1 - ρ ^ 2) * μ := by
            have hL2 : α * (L : ℝ) ^ 2 ≤ (1 - ρ ^ 2) * μ / (20 * n ^ 2) := hα_L2
            rw [le_div_iff₀ (by positivity : 0 < 20 * n ^ 2)] at hL2; linarith only [hL2]
          have hmul := mul_le_mul_of_nonneg_left hn2 hα_pos.le
          linarith only [hmul,
            show α * (20 * n ^ 2 * (α * (L : ℝ) ^ 2)) =
              10 * α ^ 2 * (L : ℝ) ^ 2 * (2 * n ^ 2) from by ring,
            show α * ((1 - ρ ^ 2) * μ) = α * μ * (1 - ρ ^ 2) from by ring]
        have h2 : α * μ / (2 * n ^ 2) ≤ α * μ / (2 * n) :=
          div_le_div_of_nonneg_left (mul_nonneg hα_pos.le hμ.le) (by positivity) (by nlinarith)
        have h3 : α * μ / (2 * n) ≤ (1 - ρ ^ 2) / 8 := by
          rw [div_le_div_iff₀ (by positivity : 0 < 2 * n) (by norm_num : (0 : ℝ) < 8)]
          nlinarith [hn_pos]
        linarith only [h1, h2, h3]
      have ht3 : α * μ / (2 * n) ≤ (1 / 8 : ℝ) * (1 - ρ ^ 2) := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * n)]; nlinarith [hn_pos]
      linarith only [ht1, ht2, ht3, h1ρ2_pos]
    have hcomb := add_le_add hD_step hE_step
    have hcD_m := mul_le_mul_of_nonneg_right hcoeff_D hD_nn
    have hcE_m := mul_le_mul_of_nonneg_right hcoeff_E hE_nn
    linarith only [hcomb, hcD_m, hcE_m,
      show Φ k = D_k + E_k from rfl, show Φ (k + 1) = D_next + E_next from rfl,
      show (1 - α * μ / (2 * n)) * (D_k + E_k) =
        (1 - α * μ / (2 * n)) * D_k + (1 - α * μ / (2 * n)) * E_k from by ring]
  have hq_nn : 0 ≤ 1 - α * μ / (2 * n) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 2 * n)]
    nlinarith [hα_μ, h1ρ2_le, hn_pos]
  have hbound := le_pow_mul_of_le_mul hq_nn hstep K
  refine ⟨hbound, ?_⟩
  have hsplit_diag : ∑ j : V, ‖y K j j - xStar j‖ ^ 2 ≤ 2 * Φ K := by
    have hj_bd : ∀ j : V, ‖y K j j - xStar j‖ ^ 2 ≤
        2 * ‖zBar K j - xStar j‖ ^ 2 + 2 * ‖y K j j - zBar K j‖ ^ 2 := fun j ↦ by
      have heq : y K j j - xStar j = (y K j j - zBar K j) + (zBar K j - xStar j) := by abel
      have h1 := norm_add_le (y K j j - zBar K j) (zBar K j - xStar j)
      rw [← heq] at h1
      nlinarith [norm_nonneg (y K j j - xStar j), norm_nonneg (y K j j - zBar K j),
        norm_nonneg (zBar K j - xStar j),
        sq_nonneg (‖y K j j - zBar K j‖ - ‖zBar K j - xStar j‖)]
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj_bd j
    have hdiag_le : ∑ j : V, ‖y K j j - zBar K j‖ ^ 2 ≤
        ∑ i : V, ∑ j : V, ‖y K i j - zBar K j‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ ↦
        Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖y K i j - zBar K j‖) (Finset.mem_univ j)
    have hsum_bd : ∑ j : V, (2 * ‖zBar K j - xStar j‖ ^ 2 + 2 * ‖y K j j - zBar K j‖ ^ 2) ≤
        2 * Φ K := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [Φ]; linarith only [hdiag_le]
    exact hs.trans hsum_bd
  linarith only [hsplit_diag, hbound]

end DistributedNashSeeking

end

end OptimizationDynamics.Convergence.Distributed
