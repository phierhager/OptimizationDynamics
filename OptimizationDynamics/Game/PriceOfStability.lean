/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.CongestionAndEfficiency
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Price of stability, Shapley cost sharing, and weighted congestion games

This module upgrades Section 10.22 (`CongestionAndEfficiency.lean`) with sharp upper bounds,
tight lower-bound constructions, weighted congestion games, and tight nonatomic routing bounds:

1. **Shapley fair cost-sharing games (`[anshelevich2008]`)**:
   - `shapley_cost_sharing_pos_le_harmonic`: For every finite congestion / network-design game
     with Shapley cost sharing `cost r k = w r / k` (`w r ≥ 0`), Rosenthal's potential satisfies
     `socialCost x ≤ Φ x ≤ H(|ι|) * socialCost x`, yielding a pure Nash equilibrium with
     `socialCost x ≤ H(|ι|) * socialCost xOpt`.
   - `exists_shapley_cost_sharing_pos_ge_harmonic`: Tight lower bound — for every `n ≥ 1` and
     every `ε > 0`, an `n`-player parallel cost-sharing game whose unique pure Nash equilibrium
     has social cost `H(n)` while the optimum has social cost `1 + ε`.
2. **Sharp unweighted affine atomic congestion game PoS (`[christodoulou2005]`)**:
   - `affine_congestion_pos_le_one_add_inv_sqrt_three`: Improves the existing `PoS ≤ 2` bound to
     the optimal `PoS ≤ 1 + 1 / √3` (`≈ 1.577`) for all finite unweighted congestion games with
     nonnegative nondecreasing affine latencies `cost r k = a r * k + b r`.
   - `discrete_braess_affine_pos_ge_four_thirds`: A 2-player, 4-resource discrete Braess affine
     congestion game whose dominant-strategy unique pure Nash equilibrium yields
     `PoS = 4 / (3 + ε)` for every `ε > 0`.
3. **Weighted atomic congestion games (`[fotakis2005]`)**:
   - `WeightedDemandCongestionGame`, `is_potential_weighted_affine`: Every finite weighted
     atomic congestion game with affine latencies `cost r t = a r * t + b r` admits an exact
     weighted potential, hence pure Nash existence (`exists_pure_nash_weighted_affine_congestion`)
     and the finite improvement property (`weighted_affine_fip`).
   - `weighted_affine_congestion_pos_le_two`: For nonnegative player weights and nonnegative
     nondecreasing affine latencies, the exact weighted potential satisfies
     `(1 / 2) * socialCost ≤ Φ ≤ socialCost`, yielding `PoS ≤ 2`.
4. **Tight affine Wardrop PoS (`[roughgarden2015]`)**:
   - `pigou_wardrop_pos_eq_four_thirds`: Pigou's 2-edge affine Wardrop model has a unique Wardrop
     equilibrium with social latency `1` and optimal feasible flow with social latency `3 / 4`,
     proving `PoS = PoA = 4 / 3` is tight.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.Game

section HarmonicHelpers

/-- The `n`-th harmonic number `H(n) = ∑_{k=0}^{n-1} 1 / (k + 1)` as a real number. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)

@[simp]
lemma harmonicReal_zero : harmonicReal 0 = 0 := by simp [harmonicReal]

lemma harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicReal, Finset.sum_range_succ]

lemma harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n :=
  Finset.sum_nonneg fun k _ ↦ by positivity

lemma harmonicReal_mono {m n : ℕ} (h : m ≤ n) : harmonicReal m ≤ harmonicReal n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ by positivity

lemma one_le_harmonicReal {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonicReal n := by
  calc
    (1 : ℝ) = harmonicReal 1 := by simp [harmonicReal]
    _ ≤ harmonicReal n := harmonicReal_mono hn

lemma harmonicReal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicReal n :=
  lt_of_lt_of_le zero_lt_one (one_le_harmonicReal hn)

end HarmonicHelpers

section ShapleyCostSharing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **Anshelevich et al. `H(n)` Price of Stability for Shapley cost-sharing games (`10.22`).**
In any finite congestion (or network-design) game with Shapley fair cost sharing
`cost r k = w r / k` (`w r ≥ 0`), Rosenthal's potential satisfies
`socialCost x ≤ Φ x ≤ H(|ι|) * socialCost x`, so there exists a pure Nash equilibrium `x` with
`socialCost x ≤ H(|ι|) * socialCost xOpt` against every feasible profile `xOpt`.

Adapted from [anshelevich2008]; differs from the directed multicast graph statement by applying to
arbitrary finite congestion games with Shapley resource sharing. -/
@[main_result, cite anshelevich2008 "Theorem 2.1, harmonic PoS bound" (relation := adapted)]
theorem shapley_cost_sharing_pos_le_harmonic (C : CongestionGame ι R) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hcost : ∀ r k, C.cost r k = w r / (k : ℝ))
    {xOpt : ι → Finset R} (hxOpt : xOpt ∈ C.toGame.profiles) :
    ∃ x, C.toGame.IsNashEquilibrium x ∧
      C.toGame.socialCost x ≤ harmonicReal (Fintype.card ι) * C.toGame.socialCost xOpt := by
  have hsc_eq : ∀ x ∈ C.toGame.profiles,
      C.toGame.socialCost x =
        ∑ r ∈ C.resources, if C.congestion x r = 0 then 0 else w r := by
    intro x hx
    change (∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r)) = _
    have hsub : ∀ i : ι, x i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (x i) ((C.toGame.mem_profiles.mp hx) i)
    calc
      ∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r)
          = ∑ i : ι, ∑ r ∈ C.resources,
              if r ∈ x i then C.cost r (C.congestion x r) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ x i) = x i := by
              ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ x i then C.cost r (C.congestion x r) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
      _ = ∑ r ∈ C.resources, if C.congestion x r = 0 then 0 else w r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hk : C.congestion x r = 0
            · simp [hk]
            · simp only [hk, ↓reduceIte]
              have hk' : (C.congestion x r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
              rw [hcost]
              field_simp [hk']
  have hpot_eq : ∀ x, C.rosenthalPotential x =
      ∑ r ∈ C.resources, w r * harmonicReal (C.congestion x r) := by
    intro x
    simp only [CongestionGame.rosenthalPotential, harmonicReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcost]
    push_cast
    ring
  have hlow : ∀ x ∈ C.toGame.profiles, 1 * C.toGame.socialCost x ≤ C.rosenthalPotential x := by
    intro x hx
    rw [one_mul, hsc_eq x hx, hpot_eq x]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hk : C.congestion x r = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hk1 : 1 ≤ C.congestion x r := Nat.one_le_iff_ne_zero.mpr hk
      nlinarith [hw r, one_le_harmonicReal hk1]
  have hhigh : ∀ x ∈ C.toGame.profiles,
      C.rosenthalPotential x ≤ harmonicReal (Fintype.card ι) * C.toGame.socialCost x := by
    intro x hx
    rw [hsc_eq x hx, hpot_eq x, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hk : C.congestion x r = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hcard : C.congestion x r ≤ Fintype.card ι := by
        simpa [CongestionGame.congestion] using
          Finset.card_le_univ (Finset.univ.filter fun i : ι ↦ r ∈ x i)
      nlinarith [hw r, harmonicReal_mono hcard]
  obtain ⟨x, hx_ne, hx_bound⟩ := exists_pureNash_pos_bound_of_potential_sandwich
    C.isPotential_rosenthalPotential.isOrdinalPotential
    C.toGame_profiles_finite C.toGame_profiles_nonempty hlow hhigh hxOpt
  exact ⟨x, hx_ne, by linarith⟩

/-- **Tight `H(n)` Price of Stability lower bound for Shapley cost-sharing games (`10.22`).**
For every `n ≥ 1` and every `ε > 0`, there exists an `n`-player Shapley cost-sharing congestion
game with `n + 1` resources whose **unique** pure Nash equilibrium has social cost `H(n)`, while
the socially optimal profile has social cost `1 + ε` (so `PoS ≥ H(n) / (1 + ε)`).

Adapted from [anshelevich2008]; differs from the network-design phrasing by instantiating the
tight parallel-link family directly as a `CongestionGame`. -/
@[main_result, cite anshelevich2008 "Theorem 2.2, tight harmonic PoS lower bound"
  (relation := adapted)]
theorem exists_shapley_cost_sharing_pos_ge_harmonic {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : CongestionGame (Fin n) (Fin (n + 1))) (w : Fin (n + 1) → ℝ)
      (xNE xOpt : Fin n → Finset (Fin (n + 1))),
      (∀ r, 0 ≤ w r) ∧
      (∀ r k, C.cost r k = w r / (k : ℝ)) ∧
      xOpt ∈ C.toGame.profiles ∧
      C.toGame.IsNashEquilibrium xNE ∧
      (∀ x, C.toGame.IsNashEquilibrium x → x = xNE) ∧
      C.toGame.socialCost xNE = harmonicReal n ∧
      C.toGame.socialCost xOpt = 1 + ε ∧
      harmonicReal n ≤ (1 + ε) * (C.toGame.socialCost xNE / C.toGame.socialCost xOpt) := by
  let w : Fin (n + 1) → ℝ := fun r ↦
    if r.val = 0 then 1 + ε else 1 / (r.val : ℝ)
  have hw : ∀ r, 0 ≤ w r := by
    intro r
    dsimp only [w]
    split_ifs <;> positivity
  let shared : Finset (Fin (n + 1)) := {⟨0, Nat.succ_pos n⟩}
  let priv : Fin n → Finset (Fin (n + 1)) := fun i ↦ {⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩}
  let C : CongestionGame (Fin n) (Fin (n + 1)) := {
    resources := Finset.univ
    strategies := fun i ↦ {shared, priv i}
    subset_resources := fun _ _ _ ↦ Finset.subset_univ _
    strategies_nonempty := fun i ↦ ⟨shared, by simp⟩
    cost := fun r k ↦ w r / (k : ℝ) }
  let xNE : Fin n → Finset (Fin (n + 1)) := priv
  let xOpt : Fin n → Finset (Fin (n + 1)) := fun _ ↦ shared
  have hxOpt_mem : xOpt ∈ C.toGame.profiles :=
    C.toGame.mem_profiles.mpr fun i ↦ by
      simp only [CongestionGame.toGame, C, xOpt, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, true_or]
  have hxNE_mem : xNE ∈ C.toGame.profiles :=
    C.toGame.mem_profiles.mpr fun i ↦ by
      simp only [CongestionGame.toGame, C, xNE, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, or_true]
  have hcong_priv_xNE : ∀ i : Fin n,
      C.congestion xNE ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = 1 := by
    intro i
    have hfilt : (Finset.univ.filter fun j : Fin n ↦
        (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ∈ xNE j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, xNE, priv,
        Fin.ext_iff]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    simp [CongestionGame.congestion, hfilt]
  have hcong_shared_xNE : C.congestion xNE ⟨0, Nat.succ_pos n⟩ = 0 := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦
        (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ xNE j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        xNE, priv, Finset.mem_singleton, Fin.ext_iff]
      omega
    change (Finset.univ.filter fun j : Fin n ↦
        (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ xNE j).card = 0
    rw [hfilt, Finset.card_empty]
  have hloss_priv_xNE : ∀ i : Fin n, C.toGame.loss i xNE = 1 / ((i.val : ℝ) + 1) := by
    intro i
    change (∑ r ∈ priv i, w r / (C.congestion xNE r : ℝ)) = _
    simp only [priv, Finset.sum_singleton, hcong_priv_xNE i, Nat.cast_one, div_one, w,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add]
  have hxNE_ne : C.toGame.IsNashEquilibrium xNE := by
    refine ⟨hxNE_mem, fun i s hs ↦ ?_⟩
    have hs' : s ∈ ({shared, priv i} : Finset _) := hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl
    · have hdev_cong : C.congestion (deviate xNE i shared) ⟨0, Nat.succ_pos n⟩ = 1 := by
        have hleave := C.congestion_eq_leaveOut_add xNE i shared ⟨0, Nat.succ_pos n⟩
        have hzero : (Finset.univ.filter fun j : Fin n ↦
            j ≠ i ∧ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ xNE j).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          simp only [xNE, priv, Finset.mem_singleton, Fin.ext_iff, not_and]
          intro _; omega
        rw [hleave, hzero]
        simp [shared]
      have hdev_loss : C.toGame.loss i (deviate xNE i shared) = 1 + ε := by
        change (∑ r ∈ deviate xNE i shared i, w r / (C.congestion (deviate xNE i shared) r : ℝ)) = _
        rw [deviate_same]
        simp only [shared, Finset.sum_singleton, hdev_cong, Nat.cast_one, div_one, w, ↓reduceIte]
      rw [hloss_priv_xNE i, hdev_loss]
      have hi1 : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
      have hfrac : 1 / ((i.val : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hi1
      linarith
    · have : deviate xNE i (priv i) = xNE := by
        funext j; by_cases hj : j = i <;> simp [hj, deviate, xNE]
      rw [this]
  -- Uniqueness: backwards induction on number of players choosing `shared`.
  have huniq : ∀ x, C.toGame.IsNashEquilibrium x → x = xNE := by
    intro x hx
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = shared
    have hS_empty : S = ∅ := by
      by_contra hne
      have hcard_pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      -- Let `k ∈ S` be the player in `S` with the largest index `k.val`.
      obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun i : Fin n ↦ i.val)
        (Finset.nonempty_iff_ne_empty.mpr hne)
      have hk_shared : x k = shared := (Finset.mem_filter.mp hkS).2
      have hcard_le : C.congestion x ⟨0, Nat.succ_pos n⟩ ≤ k.val + 1 := by
        have hsub : (Finset.univ.filter fun j : Fin n ↦
            (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ x j) ⊆
            Finset.univ.filter fun j : Fin n ↦ j.val ≤ k.val := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmem_strat := (C.toGame.mem_profiles.mp hx.1) j
          change x j ∈ ({shared, priv j} : Finset _) at hmem_strat
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem_strat
          rcases hmem_strat with hj_s | hj_p
          · exact hkmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_s⟩)
          · exfalso
            rw [hj_p] at hj
            simp only [priv, Finset.mem_singleton, Fin.ext_iff] at hj
            omega
        calc
          C.congestion x ⟨0, Nat.succ_pos n⟩
              ≤ (Finset.univ.filter fun j : Fin n ↦ j.val ≤ k.val).card :=
                Finset.card_le_card hsub
          _ ≤ (Finset.range (k.val + 1)).card := by
                refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val) ?_ ?_
                · intro j hj
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_range] at hj ⊢
                  omega
                · intro a _ b _ hab
                  exact Fin.ext hab
          _ = k.val + 1 := Finset.card_range _
      have hcard_pos_0 : 1 ≤ C.congestion x ⟨0, Nat.succ_pos n⟩ := by
        refine Finset.card_pos.mpr ⟨k, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hk_shared]; simp [shared]⟩
      have hk_loss : (1 + ε) / ((k.val : ℝ) + 1) ≤ C.toGame.loss k x := by
        change (1 + ε) / ((k.val : ℝ) + 1) ≤
          ∑ r ∈ x k, w r / (C.congestion x r : ℝ)
        rw [hk_shared]
        simp only [shared, Finset.sum_singleton, w, ↓reduceIte]
        have hpos_c : (0 : ℝ) < (C.congestion x ⟨0, Nat.succ_pos n⟩ : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard_pos_0)
        have hle_c : (C.congestion x ⟨0, Nat.succ_pos n⟩ : ℝ) ≤ (k.val : ℝ) + 1 := by
          exact_mod_cast hcard_le
        exact div_le_div_of_nonneg_left (by linarith) hpos_c hle_c
      have hdev_cong : C.congestion (deviate x k (priv k))
          ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ = 1 := by
        have hleave := C.congestion_eq_leaveOut_add x k (priv k)
          ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        have hzero : (Finset.univ.filter fun j : Fin n ↦
            j ≠ k ∧ (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (n + 1)) ∈ x j).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hjk, hmem_j⟩
          have hmem_strat := (C.toGame.mem_profiles.mp hx.1) j
          change x j ∈ ({shared, priv j} : Finset _) at hmem_strat
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem_strat
          rcases hmem_strat with hj_s | hj_p
          · rw [hj_s] at hmem_j
            simp only [shared, Finset.mem_singleton, Fin.ext_iff] at hmem_j
            omega
          · rw [hj_p] at hmem_j
            simp only [priv, Finset.mem_singleton, Fin.ext_iff] at hmem_j
            exact hjk (Fin.ext (by omega))
        simp [hleave, hzero, priv]
      have hdev_loss : C.toGame.loss k (deviate x k (priv k)) = 1 / ((k.val : ℝ) + 1) := by
        change (∑ r ∈ deviate x k (priv k) k,
          w r / (C.congestion (deviate x k (priv k)) r : ℝ)) = _
        rw [deviate_same]
        simp [priv, hdev_cong, w]
      have hne_ineq := hx.2 k (y := priv k) (by
        simp only [CongestionGame.toGame, C, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, or_true])
      rw [hdev_loss] at hne_ineq
      have hlt : 1 / ((k.val : ℝ) + 1) < (1 + ε) / ((k.val : ℝ) + 1) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      linarith
    funext i
    have hmem_strat : x i ∈ ({shared, priv i} : Finset _) := (C.toGame.mem_profiles.mp hx.1) i
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem_strat
    rcases hmem_strat with hi_s | hi_p
    · exfalso
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_s⟩
      rw [hS_empty] at this
      simp at this
    · exact hi_p
  have hcost_xNE : C.toGame.socialCost xNE = harmonicReal n := by
    change (∑ i : Fin n, C.toGame.loss i xNE) = harmonicReal n
    simp_rw [hloss_priv_xNE]
    rw [harmonicReal, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))]
  have hcost_xOpt : C.toGame.socialCost xOpt = 1 + ε := by
    have hcong0 : C.congestion xOpt ⟨0, Nat.succ_pos n⟩ = n := by
      have hfilt : (Finset.univ.filter fun j : Fin n ↦
          (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ xOpt j) = Finset.univ := by
        ext j; simp [xOpt, shared]
      change (Finset.univ.filter fun j : Fin n ↦
          (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ xOpt j).card = n
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    change (∑ i : Fin n, ∑ r ∈ xOpt i, w r / (C.congestion xOpt r : ℝ)) = 1 + ε
    simp only [xOpt, shared, Finset.sum_singleton, hcong0, w, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  refine ⟨C, w, xNE, xOpt, hw, fun _ _ ↦ rfl, hxOpt_mem, hxNE_ne, huniq, hcost_xNE, hcost_xOpt, ?_⟩
  rw [hcost_xNE, hcost_xOpt]
  have hpos : (1 + ε) ≠ 0 := by linarith
  field_simp [hpos]
  exact le_rfl

end ShapleyCostSharing

section SharpAffinePoS

private lemma pos_quadratic_nonneg (k m : ℕ) :
    0 ≤ (2 - Real.sqrt 3) * (k : ℝ) ^ 2 - 2 * (k : ℝ) * (m : ℝ) +
      (2 + Real.sqrt 3) * (m : ℝ) ^ 2 + Real.sqrt 3 * (k : ℝ) -
      (2 + Real.sqrt 3) * (m : ℝ) := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2ms3 : 0 < 2 - Real.sqrt 3 := by nlinarith
  rcases m with _ | m'
  · push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [sq_nonneg (k : ℝ)]
  · rcases m' with _ | m''
    · push_cast
      have hfac : (2 - Real.sqrt 3) * (k : ℝ) ^ 2 - 2 * (k : ℝ) * 1 +
          (2 + Real.sqrt 3) * 1 ^ 2 + Real.sqrt 3 * (k : ℝ) - (2 + Real.sqrt 3) * 1 =
          (2 - Real.sqrt 3) * ((k : ℝ) * ((k : ℝ) - 1)) := by ring
      rw [hfac]
      have hk_nat : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        rcases k with _ | k'
        · simp
        · push_cast
          have : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
          nlinarith
      exact mul_nonneg h2ms3.le hk_nat
    · -- For m ≥ 2, the discriminant in k is strictly negative: 4(√3 - 1)m - 3 > 0.
      let mr : ℝ := (m'' + 2 : ℕ)
      have hmr : 2 ≤ mr := by
        dsimp only [mr]
        exact_mod_cast (show 2 ≤ m'' + 2 by omega)
      have hdisc_pos : 0 < 4 * (Real.sqrt 3 - 1) * mr - 3 := by
        have h8s3 : 11 < 8 * Real.sqrt 3 := by nlinarith
        nlinarith
      have hcomp :
          4 * (2 - Real.sqrt 3) *
            ((2 - Real.sqrt 3) * (k : ℝ) ^ 2 - 2 * (k : ℝ) * mr +
              (2 + Real.sqrt 3) * mr ^ 2 + Real.sqrt 3 * (k : ℝ) -
              (2 + Real.sqrt 3) * mr) =
          (2 * (2 - Real.sqrt 3) * (k : ℝ) + (Real.sqrt 3 - 2 * mr)) ^ 2 +
            (4 * (Real.sqrt 3 - 1) * mr - 3) := by
        nlinarith [hs3_sq]
      have hprod_nonneg : 0 ≤ 4 * (2 - Real.sqrt 3) *
          ((2 - Real.sqrt 3) * (k : ℝ) ^ 2 - 2 * (k : ℝ) * mr +
            (2 + Real.sqrt 3) * mr ^ 2 + Real.sqrt 3 * (k : ℝ) -
            (2 + Real.sqrt 3) * mr) := by
        rw [hcomp]
        linarith [sq_nonneg (2 * (2 - Real.sqrt 3) * (k : ℝ) + (Real.sqrt 3 - 2 * mr))]
      exact nonneg_of_mul_nonneg_right hprod_nonneg (by positivity)

/-- **Sharp `1 + 1 / √3` Price of Stability for unweighted affine congestion games (`10.22`).**
In any finite atomic congestion game with nonnegative nondecreasing affine latencies
`cost r k = a r * k + b r`, minimizing Rosenthal's potential yields a pure Nash equilibrium `x`
with `socialCost x ≤ (1 + 1 / √3) * socialCost xOpt` against every feasible profile `xOpt`
(strictly improving the `PoS ≤ 2` bound in `affine_congestion_poa_and_pos`).

Adapted from [christodoulou2005]; differs from the paper's `1.6` bound by proving the exact
`1 + 1 / √3` bound (from weighted Nash and Rosenthal-potential inequalities) for arbitrary finite
congestion games. -/
@[main_result, cite christodoulou2005 "Section 4, linear congestion PoS" (relation := adapted)]
theorem affine_congestion_pos_le_one_add_inv_sqrt_three
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (C : CongestionGame ι R) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hcost : ∀ r k, C.cost r k = a r * (k : ℝ) + b r)
    {xOpt : ι → Finset R} (hxOpt : xOpt ∈ C.toGame.profiles) :
    ∃ x, C.toGame.IsNashEquilibrium x ∧
      C.toGame.socialCost x ≤ (1 + 1 / Real.sqrt 3) * C.toGame.socialCost xOpt := by
  obtain ⟨x, hx_mem, hx_min⟩ := C.toGame_profiles_finite.exists_minimalFor
    C.rosenthalPotential _ C.toGame_profiles_nonempty
  have hpot_le : ∀ y ∈ C.toGame.profiles, C.rosenthalPotential x ≤ C.rosenthalPotential y := by
    intro y hy
    by_contra hlt
    exact (not_lt.mpr (hx_min hy (le_of_lt (not_le.mp hlt)))) (not_le.mp hlt)
  have hx_ne : C.toGame.IsNashEquilibrium x :=
    C.isPotential_rosenthalPotential.isOrdinalPotential.isNashEquilibrium_of_isMinOn hx_mem hpot_le
  have hsc_eq : ∀ y ∈ C.toGame.profiles,
      C.toGame.socialCost y =
        ∑ r ∈ C.resources, (C.congestion y r : ℝ) * C.cost r (C.congestion y r) := by
    intro y hy
    change (∑ i : ι, ∑ r ∈ y i, C.cost r (C.congestion y r)) = _
    have hsub : ∀ i : ι, y i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (y i) ((C.toGame.mem_profiles.mp hy) i)
    calc
      ∑ i : ι, ∑ r ∈ y i, C.cost r (C.congestion y r)
          = ∑ i : ι, ∑ r ∈ C.resources,
              if r ∈ y i then C.cost r (C.congestion y r) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ y i) = y i := by
              ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ y i then C.cost r (C.congestion y r) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, (C.congestion y r : ℝ) * C.cost r (C.congestion y r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
  have hpot_eq : ∀ y, C.rosenthalPotential y =
      ∑ r ∈ C.resources,
        ((1 / 2 : ℝ) * a r * ((C.congestion y r : ℝ) * ((C.congestion y r : ℝ) + 1)) +
          b r * (C.congestion y r : ℝ)) := by
    intro y
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hind : ∀ n : ℕ, ∑ k ∈ Finset.range n, C.cost r (k + 1) =
        (1 / 2 : ℝ) * a r * ((n : ℝ) * ((n : ℝ) + 1)) + b r * (n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hcost r (n + 1)]
        push_cast
        ring
    exact hind (C.congestion y r)
  -- Nash inequality: C(x) ≤ ∑_r m_r * c_r(k_r + 1).
  have hnash_sum : C.toGame.socialCost x ≤
      ∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := by
    have hsub_opt : ∀ i : ι, xOpt i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (xOpt i) ((C.toGame.mem_profiles.mp hxOpt) i)
    calc
      C.toGame.socialCost x
          ≤ ∑ i : ι, C.toGame.loss i (deviate x i (xOpt i)) :=
            Finset.sum_le_sum fun i _ ↦ hx_ne.2 i (y := xOpt i) ((C.toGame.mem_profiles.mp hxOpt) i)
      _ = ∑ i : ι, ∑ r ∈ xOpt i, C.cost r (C.congestion (deviate x i (xOpt i)) r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (∑ r ∈ deviate x i (xOpt i) i, C.cost r _) = _
            rw [deviate_same]
      _ ≤ ∑ i : ι, ∑ r ∈ xOpt i, C.cost r (C.congestion x r + 1) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r hr ↦ ?_
            rw [hcost, hcost]
            have hcard : C.congestion (deviate x i (xOpt i)) r ≤ C.congestion x r + 1 := by
              have hleave := C.congestion_eq_leaveOut_add x i (xOpt i) r
              simp only [hr, ite_true] at hleave
              rw [hleave]
              have hc_le : (Finset.univ.filter fun j ↦ j ≠ i ∧ r ∈ x j).card ≤
                  C.congestion x r :=
                Finset.card_le_card fun j hj ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  exact hj.2
              omega
            have hc_real : (C.congestion (deviate x i (xOpt i)) r : ℝ) ≤
                (C.congestion x r : ℝ) + 1 := by exact_mod_cast hcard
            push_cast
            nlinarith [ha r]
      _ = ∑ i : ι, ∑ r ∈ C.resources,
            if r ∈ xOpt i then C.cost r (C.congestion x r + 1) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ xOpt i) = xOpt i := by
              ext r; simp only [Finset.mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub_opt i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ xOpt i then C.cost r (C.congestion x r + 1) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rfl
  let s : ℝ := 1 / Real.sqrt 3
  have hs_pos : 0 < s := by positivity
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcomb : C.toGame.socialCost x ≤
      (1 + s) * C.toGame.socialCost xOpt := by
    have h1 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hnash_sum) hs_pos.le
    have h2 : 0 ≤ C.rosenthalPotential xOpt - C.rosenthalPotential x :=
      sub_nonneg.mpr (hpot_le xOpt hxOpt)
    have hpt : ∀ r ∈ C.resources,
        (C.congestion x r : ℝ) * C.cost r (C.congestion x r) +
          s * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) -
            (C.congestion x r : ℝ) * C.cost r (C.congestion x r)) +
          (((1 / 2 : ℝ) * a r * ((C.congestion xOpt r : ℝ) * ((C.congestion xOpt r : ℝ) + 1)) +
              b r * (C.congestion xOpt r : ℝ)) -
            ((1 / 2 : ℝ) * a r * ((C.congestion x r : ℝ) * ((C.congestion x r : ℝ) + 1)) +
              b r * (C.congestion x r : ℝ))) ≤
          (1 + s) * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion xOpt r)) := by
      intro r _
      let k := C.congestion x r
      let m := C.congestion xOpt r
      rw [hcost, hcost, hcost]
      push_cast
      have hPQ := pos_quadratic_nonneg k m
      have ha_ineq :
          (k : ℝ) ^ 2 + s * ((m : ℝ) * ((k : ℝ) + 1) - (k : ℝ) ^ 2) +
            ((1 / 2 : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) -
              (1 / 2 : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))) ≤
            (1 + s) * (m : ℝ) ^ 2 := by
        have hmul : 2 * Real.sqrt 3 *
            ((1 + s) * (m : ℝ) ^ 2 -
              ((k : ℝ) ^ 2 + s * ((m : ℝ) * ((k : ℝ) + 1) - (k : ℝ) ^ 2) +
                ((1 / 2 : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) -
                  (1 / 2 : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))))) =
            (2 - Real.sqrt 3) * (k : ℝ) ^ 2 - 2 * (k : ℝ) * (m : ℝ) +
              (2 + Real.sqrt 3) * (m : ℝ) ^ 2 + Real.sqrt 3 * (k : ℝ) -
              (2 + Real.sqrt 3) * (m : ℝ) := by
          dsimp only [s]
          field_simp [hs3_pos.ne']
          nlinarith [hs3_sq]
        have hnn : 0 ≤ 2 * Real.sqrt 3 *
            ((1 + s) * (m : ℝ) ^ 2 -
              ((k : ℝ) ^ 2 + s * ((m : ℝ) * ((k : ℝ) + 1) - (k : ℝ) ^ 2) +
                ((1 / 2 : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) -
                  (1 / 2 : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))))) := hmul ▸ hPQ
        linarith [nonneg_of_mul_nonneg_right hnn (by positivity)]
      have hb_ineq : (k : ℝ) + s * ((m : ℝ) - (k : ℝ)) + ((m : ℝ) - (k : ℝ)) ≤
          (1 + s) * (m : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [ha r, hb r]
    have hsum := Finset.sum_le_sum hpt
    have hL_sum :
        ∑ r ∈ C.resources,
          ((C.congestion x r : ℝ) * C.cost r (C.congestion x r) +
            s * ((C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1) -
              (C.congestion x r : ℝ) * C.cost r (C.congestion x r)) +
            (((1 / 2 : ℝ) * a r * ((C.congestion xOpt r : ℝ) * ((C.congestion xOpt r : ℝ) + 1)) +
                b r * (C.congestion xOpt r : ℝ)) -
              ((1 / 2 : ℝ) * a r * ((C.congestion x r : ℝ) * ((C.congestion x r : ℝ) + 1)) +
                b r * (C.congestion x r : ℝ)))) =
        C.toGame.socialCost x +
          s * ((∑ r ∈ C.resources, (C.congestion xOpt r : ℝ) * C.cost r (C.congestion x r + 1)) -
            C.toGame.socialCost x) +
          (C.rosenthalPotential xOpt - C.rosenthalPotential x) := by
      rw [hsc_eq x hx_mem, hpot_eq xOpt, hpot_eq x]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hL_sum, ← Finset.mul_sum, ← hsc_eq xOpt hxOpt] at hsum
    linarith
  exact ⟨x, hx_ne, hcomb⟩

/-- **Discrete Braess affine congestion game `PoS ≥ 4 / (3 + ε)` lower bound (`10.22`).**
For every `ε > 0`, there exists a 2-player, 4-resource unweighted affine congestion game whose
dominant-strategy unique pure Nash equilibrium has social cost `8` while the optimal profile has
social cost `6 + 2 ε` (so `PoS = 4 / (3 + ε)`). -/
@[main_result, folklore]
theorem discrete_braess_affine_pos_ge_four_thirds {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : CongestionGame (Fin 2) (Fin 4)) (a b : Fin 4 → ℝ)
      (xNE xOpt : Fin 2 → Finset (Fin 4)),
      (∀ r, 0 ≤ a r) ∧ (∀ r, 0 ≤ b r) ∧
      (∀ r k, C.cost r k = a r * (k : ℝ) + b r) ∧
      xOpt ∈ C.toGame.profiles ∧
      C.toGame.IsNashEquilibrium xNE ∧
      (∀ x, C.toGame.IsNashEquilibrium x → x = xNE) ∧
      C.toGame.socialCost xNE = 8 ∧
      C.toGame.socialCost xOpt = 6 + 2 * ε ∧
      C.toGame.socialCost xNE / C.toGame.socialCost xOpt = 4 / (3 + ε) := by
  let a : Fin 4 → ℝ := fun r ↦ if r.val < 2 then 1 else 0
  let b : Fin 4 → ℝ := fun r ↦ if r.val < 2 then 0 else 2 + ε
  have ha : ∀ r, 0 ≤ a r := fun r ↦ by dsimp [a]; split_ifs <;> norm_num
  have hb : ∀ r, 0 ≤ b r := fun r ↦ by dsimp [b]; split_ifs <;> linarith
  let sTop : Finset (Fin 4) := {0, 2}
  let sBot : Finset (Fin 4) := {1, 3}
  let sZig : Finset (Fin 4) := {0, 1}
  let C : CongestionGame (Fin 2) (Fin 4) := {
    resources := Finset.univ
    strategies := fun _ ↦ {sTop, sBot, sZig}
    subset_resources := fun _ _ _ ↦ Finset.subset_univ _
    strategies_nonempty := fun _ ↦ ⟨sZig, by simp⟩
    cost := fun r k ↦ a r * (k : ℝ) + b r }
  let xNE : Fin 2 → Finset (Fin 4) := fun _ ↦ sZig
  let xOpt : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then sTop else sBot
  have hxNE_mem : xNE ∈ C.toGame.profiles := C.toGame.mem_profiles.mpr fun _ ↦ by
    simp only [CongestionGame.toGame, C, xNE, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, or_true]
  have hxOpt_mem : xOpt ∈ C.toGame.profiles :=
    C.toGame.mem_profiles.mpr fun i ↦ by
      fin_cases i
      · simp only [CongestionGame.toGame, C, xOpt, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        left; rfl
      · simp only [CongestionGame.toGame, C, xOpt, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        right; left; decide
  have hdom_top : ∀ x (i : Fin 2), x i = sTop →
      C.toGame.loss i (deviate x i sZig) < C.toGame.loss i x := by
    intro x i hi
    have hloss_x : C.toGame.loss i x = (C.congestion x 0 : ℝ) + (2 + ε) := by
      change (∑ r ∈ x i, (a r * (C.congestion x r : ℝ) + b r)) = _
      rw [hi]
      simp [sTop, a, b]
    have hcong0 : C.congestion (deviate x i sZig) 0 = C.congestion x 0 := by
      have h1 := C.congestion_eq_leaveOut_add x i sZig 0
      have h2 := C.congestion_eq_leaveOut_add x i sTop 0
      have hxx : deviate x i (x i) = x := by
        funext j; by_cases hj : j = i <;> simp [hj, deviate]
      rw [← hi, hxx] at h2
      have hz0 : (0 : Fin 4) ∈ sZig := by decide
      have ht0 : (0 : Fin 4) ∈ sTop := by decide
      rw [hi] at h2
      simp only [hz0, ht0, ↓reduceIte] at h1 h2
      rw [h1, h2]
    have hcong1_le : C.congestion (deviate x i sZig) 1 ≤ 2 := by
      simpa [CongestionGame.congestion] using
        Finset.card_le_univ (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 4) ∈ deviate x i sZig j)
    have hloss_z : C.toGame.loss i (deviate x i sZig) =
        (C.congestion x 0 : ℝ) + (C.congestion (deviate x i sZig) 1 : ℝ) := by
      change (∑ r ∈ deviate x i sZig i, (a r * _ + b r)) = _
      rw [deviate_same]
      simp [sZig, a, b, hcong0]
    have h1r : (C.congestion (deviate x i sZig) 1 : ℝ) ≤ 2 := by exact_mod_cast hcong1_le
    linarith
  have hdom_bot : ∀ x (i : Fin 2), x i = sBot →
      C.toGame.loss i (deviate x i sZig) < C.toGame.loss i x := by
    intro x i hi
    have hloss_x : C.toGame.loss i x = (C.congestion x 1 : ℝ) + (2 + ε) := by
      change (∑ r ∈ x i, (a r * (C.congestion x r : ℝ) + b r)) = _
      rw [hi]
      simp [sBot, a, b]
    have hcong1 : C.congestion (deviate x i sZig) 1 = C.congestion x 1 := by
      have h1 := C.congestion_eq_leaveOut_add x i sZig 1
      have h2 := C.congestion_eq_leaveOut_add x i sBot 1
      have hxx : deviate x i (x i) = x := by
        funext j; by_cases hj : j = i <;> simp [hj, deviate]
      rw [← hi, hxx] at h2
      have hz1 : (1 : Fin 4) ∈ sZig := by decide
      have hb1 : (1 : Fin 4) ∈ sBot := by decide
      rw [hi] at h2
      simp only [hz1, hb1, ↓reduceIte] at h1 h2
      rw [h1, h2]
    have hcong0_le : C.congestion (deviate x i sZig) 0 ≤ 2 := by
      simpa [CongestionGame.congestion] using
        Finset.card_le_univ (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 4) ∈ deviate x i sZig j)
    have hloss_z : C.toGame.loss i (deviate x i sZig) =
        (C.congestion (deviate x i sZig) 0 : ℝ) + (C.congestion x 1 : ℝ) := by
      change (∑ r ∈ deviate x i sZig i, (a r * _ + b r)) = _
      rw [deviate_same]
      simp [sZig, a, b, hcong1]
    have h0r : (C.congestion (deviate x i sZig) 0 : ℝ) ≤ 2 := by exact_mod_cast hcong0_le
    linarith
  have hxNE_ne : C.toGame.IsNashEquilibrium xNE := by
    refine ⟨hxNE_mem, fun i s hs ↦ ?_⟩
    have hxx : deviate xNE i sZig = xNE := by
      funext j; by_cases hj : j = i <;> simp [hj, deviate, xNE]
    have hs' : s ∈ ({sTop, sBot, sZig} : Finset _) := hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    have hdev_zig : deviate (deviate xNE i s) i sZig = xNE := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [deviate, xNE]
      · simp [deviate, hj]
    rcases hs' with rfl | rfl | rfl
    · have := hdom_top (deviate xNE i sTop) i (by simp [deviate])
      rw [hdev_zig] at this
      exact this.le
    · have := hdom_bot (deviate xNE i sBot) i (by simp [deviate])
      rw [hdev_zig] at this
      exact this.le
    · rw [hxx]
  have huniq : ∀ x, C.toGame.IsNashEquilibrium x → x = xNE := by
    intro x hx
    funext i
    have hmem : x i ∈ ({sTop, sBot, sZig} : Finset _) := (C.toGame.mem_profiles.mp hx.1) i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hzig_mem : sZig ∈ C.toGame.strategies i := by
      simp only [CongestionGame.toGame, C, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, or_true]
    rcases hmem with hi | hi | hi
    · exfalso
      linarith [hdom_top x i hi, hx.2 i (y := sZig) hzig_mem]
    · exfalso
      linarith [hdom_bot x i hi, hx.2 i (y := sZig) hzig_mem]
    · exact hi
  have hcost_xNE : C.toGame.socialCost xNE = 8 := by
    have hc0 : C.congestion xNE 0 = 2 := by
      change (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 4) ∈ sZig).card = 2; decide
    have hc1 : C.congestion xNE 1 = 2 := by
      change (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 4) ∈ sZig).card = 2; decide
    change (∑ i : Fin 2, ∑ r ∈ xNE i, (a r * (C.congestion xNE r : ℝ) + b r)) = 8
    rw [Fin.sum_univ_two]
    simp [xNE, sZig, a, b, hc0, hc1]
    norm_num
  have hcost_xOpt : C.toGame.socialCost xOpt = 6 + 2 * ε := by
    have hc0 : C.congestion xOpt 0 = 1 := by
      change (Finset.univ.filter fun j : Fin 2 ↦
        (0 : Fin 4) ∈ if j = 0 then sTop else sBot).card = 1; decide
    have hc1 : C.congestion xOpt 1 = 1 := by
      change (Finset.univ.filter fun j : Fin 2 ↦
        (1 : Fin 4) ∈ if j = 0 then sTop else sBot).card = 1; decide
    change (∑ i : Fin 2, ∑ r ∈ xOpt i, (a r * (C.congestion xOpt r : ℝ) + b r)) = 6 + 2 * ε
    rw [Fin.sum_univ_two]
    simp [xOpt, sTop, sBot, a, b, hc0, hc1]
    ring
  refine ⟨C, a, b, xNE, xOpt, ha, hb, fun _ _ ↦ rfl, hxOpt_mem, hxNE_ne, huniq, hcost_xNE,
    hcost_xOpt, ?_⟩
  rw [hcost_xNE, hcost_xOpt]
  have hd1 : (6 + 2 * ε : ℝ) ≠ 0 := by linarith
  have hd2 : (3 + ε : ℝ) ≠ 0 := by linarith
  field_simp [hd1, hd2]
  ring

end SharpAffinePoS

section WeightedDemandCongestionGames

/-- A finite weighted atomic congestion game where player `i` has demand weight `weight i` and
chooses a resource subset `s ∈ strategies i`, paying `weight i * ∑ r ∈ s, cost r (load x r)`. -/
structure WeightedDemandCongestionGame (ι R : Type*) [DecidableEq ι] [DecidableEq R] where
  /-- Ground set of shared resources. -/
  resources : Finset R
  /-- Finite set of admissible resource subsets for each player. -/
  strategies : ι → Finset (Finset R)
  subset_resources : ∀ i, ∀ s ∈ strategies i, s ⊆ resources
  strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Player demand weight. -/
  weight : ι → ℝ
  /-- Per-resource latency function evaluated at total load. -/
  cost : R → ℝ → ℝ

namespace WeightedDemandCongestionGame

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- Total demand load traversing resource `r` under strategy profile `x`. -/
def load (C : WeightedDemandCongestionGame ι R) (x : ι → Finset R) (r : R) : ℝ :=
  ∑ i : ι, if r ∈ x i then C.weight i else 0

/-- Player `i`'s total cost in the weighted congestion game `C` at profile `x`. -/
def loss (C : WeightedDemandCongestionGame ι R) (i : ι) (x : ι → Finset R) : ℝ :=
  C.weight i * ∑ r ∈ x i, C.cost r (C.load x r)

/-- View a weighted congestion game `C` as a normal-form `Game`. -/
def toGame (C : WeightedDemandCongestionGame ι R) : Game ι (fun _ ↦ Finset R) where
  strategies i := ↑(C.strategies i)
  loss := C.loss

/-- Exact Fotakis–Kontogiannis–Spirakis potential for weighted affine congestion games. -/
noncomputable def weightedAffinePotential (C : WeightedDemandCongestionGame ι R) (a b : R → ℝ)
    (x : ι → Finset R) : ℝ :=
  ∑ r ∈ C.resources,
    ((a r / 2) * ((C.load x r) ^ 2 + ∑ i : ι, if r ∈ x i then (C.weight i) ^ 2 else 0) +
      b r * C.load x r)

lemma load_eq_leaveOut_add (C : WeightedDemandCongestionGame ι R) (x : ι → Finset R) (i : ι)
    (s : Finset R) (r : R) :
    C.load (deviate x i s) r =
      (∑ j : ι, if j ≠ i ∧ r ∈ x j then C.weight j else 0) +
        if r ∈ s then C.weight i else 0 := by
  have hsplit : (∑ j : ι, if r ∈ deviate x i s j then C.weight j else 0) =
      (∑ j : ι, if j ≠ i ∧ r ∈ x j then C.weight j else 0) +
        ∑ j : ι, if j = i ∧ r ∈ s then C.weight j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [deviate]
    · simp [deviate, hj]
  have hsingle : (∑ j : ι, if j = i ∧ r ∈ s then C.weight j else 0) =
      if r ∈ s then C.weight i else 0 := by
    by_cases hr : r ∈ s
    · simp [hr]
    · simp [hr]
  exact hsplit.trans (by rw [hsingle])

lemma sum_sq_eq_leaveOut_add (C : WeightedDemandCongestionGame ι R) (x : ι → Finset R) (i : ι)
    (s : Finset R) (r : R) :
    (∑ j : ι, if r ∈ deviate x i s j then (C.weight j) ^ 2 else 0) =
      (∑ j : ι, if j ≠ i ∧ r ∈ x j then (C.weight j) ^ 2 else 0) +
        if r ∈ s then (C.weight i) ^ 2 else 0 := by
  have hsplit : (∑ j : ι, if r ∈ deviate x i s j then (C.weight j) ^ 2 else 0) =
      (∑ j : ι, if j ≠ i ∧ r ∈ x j then (C.weight j) ^ 2 else 0) +
        ∑ j : ι, if j = i ∧ r ∈ s then (C.weight j) ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [deviate]
    · simp [deviate, hj]
  have hsingle : (∑ j : ι, if j = i ∧ r ∈ s then (C.weight j) ^ 2 else 0) =
      if r ∈ s then (C.weight i) ^ 2 else 0 := by
    by_cases hr : r ∈ s
    · simp [hr]
    · simp [hr]
  exact hsplit.trans (by rw [hsingle])

/-- **Fotakis–Kontogiannis–Spirakis exact potential for weighted affine congestion games
(`10.22`).** Every finite weighted atomic congestion game with affine resource latencies
`cost r t = a r * t + b r` admits `weightedAffinePotential a b` as an exact potential (for
arbitrary real weights `w i`).

Adapted from [fotakis2005]; differs from the network-flow statement by covering arbitrary finite
weighted congestion games. -/
@[main_result, cite fotakis2005 "Theorem 1, exact potential for weighted linear games"
  (relation := adapted)]
theorem is_potential_weighted_affine (C : WeightedDemandCongestionGame ι R) (a b : R → ℝ)
    (hcost : ∀ r t, C.cost r t = a r * t + b r) :
    C.toGame.IsPotential (C.weightedAffinePotential a b) := by
  intro x hx i s' hs'
  have hx_sub : x i ⊆ C.resources := C.subset_resources i (x i) ((C.toGame.mem_profiles.mp hx) i)
  have hs'_sub : s' ⊆ C.resources := C.subset_resources i s' hs'
  let L0 : R → ℝ := fun r ↦ ∑ j : ι, if j ≠ i ∧ r ∈ x j then C.weight j else 0
  let Q0 : R → ℝ := fun r ↦ ∑ j : ι, if j ≠ i ∧ r ∈ x j then (C.weight j) ^ 2 else 0
  have hpot_dev : ∀ s : Finset R,
      C.weightedAffinePotential a b (deviate x i s) =
        (∑ r ∈ C.resources, ((a r / 2) * ((L0 r) ^ 2 + Q0 r) + b r * L0 r)) +
          ∑ r ∈ C.resources,
            if r ∈ s then C.weight i * (a r * (L0 r + C.weight i) + b r) else 0 := by
    intro s
    rw [weightedAffinePotential, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [C.load_eq_leaveOut_add x i s r, C.sum_sq_eq_leaveOut_add x i s r]
    split_ifs <;> ring
  have hxx : deviate x i (x i) = x := by
    funext j; by_cases hj : j = i
    · rw [hj, deviate_same]
    · rw [deviate_of_ne _ hj]
  have hloss_dev : ∀ s : Finset R, s ⊆ C.resources →
      C.toGame.loss i (deviate x i s) =
        ∑ r ∈ C.resources,
          if r ∈ s then C.weight i * (a r * (L0 r + C.weight i) + b r) else 0 := by
    intro s hs_sub
    change C.weight i * (∑ r ∈ deviate x i s i, C.cost r (C.load (deviate x i s) r)) = _
    rw [deviate_same, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : C.resources.filter (fun r ↦ r ∈ s) = s := by
      ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs_sub h, h⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hcost, C.load_eq_leaveOut_add x i s r]
    simp only [hr, ↓reduceIte, L0]
  have h1 := hpot_dev s'
  have h0 := hpot_dev (x i)
  rw [hxx] at h0
  rw [hloss_dev s' hs'_sub, show C.toGame.loss i x =
      ∑ r ∈ C.resources,
        if r ∈ x i then C.weight i * (a r * (L0 r + C.weight i) + b r) else 0 from by
    simpa [hxx] using hloss_dev (x i) hx_sub, h1, h0]
  ring

lemma toGame_profiles_finite (C : WeightedDemandCongestionGame ι R) : C.toGame.profiles.Finite :=
  Set.Finite.pi fun i ↦ (C.strategies i).finite_toSet

lemma toGame_profiles_nonempty (C : WeightedDemandCongestionGame ι R) :
    C.toGame.profiles.Nonempty := by
  classical
  refine ⟨fun i ↦ Classical.choose (C.strategies_nonempty i),
    C.toGame.mem_profiles.mpr fun i ↦ ?_⟩
  exact Classical.choose_spec (C.strategies_nonempty i)

/-- **Pure Nash existence in weighted affine congestion games (`10.22`).**

Adapted from [fotakis2005]; differs from the network-flow statement by covering arbitrary finite
weighted congestion games via `is_potential_weighted_affine`. -/
@[main_result, cite fotakis2005 "Theorem 1, existence of pure Nash equilibrium"
  (relation := adapted)]
theorem exists_pure_nash_weighted_affine_congestion (C : WeightedDemandCongestionGame ι R)
    (a b : R → ℝ) (hcost : ∀ r t, C.cost r t = a r * t + b r) :
    ∃ x, C.toGame.IsNashEquilibrium x :=
  (C.is_potential_weighted_affine a b hcost).isOrdinalPotential.exists_pureNashEquilibrium
    C.toGame_profiles_finite C.toGame_profiles_nonempty

/-- **Finite improvement property in weighted affine congestion games (`10.22`).**

Adapted from [fotakis2005]; differs from the network-flow statement by covering arbitrary finite
weighted congestion games via `is_potential_weighted_affine`. -/
@[main_result, cite fotakis2005 "Theorem 1, finite improvement property" (relation := adapted)]
theorem weighted_affine_fip (C : WeightedDemandCongestionGame ι R) (a b : R → ℝ)
    (hcost : ∀ r t, C.cost r t = a r * t + b r) :
    ¬ ∃ f : ℕ → (ι → Finset R), f 0 ∈ C.toGame.profiles ∧
      ∀ n, C.toGame.IsImprovementStep (f n) (f (n + 1)) :=
  (C.is_potential_weighted_affine a b hcost).isOrdinalPotential
    |>.not_exists_forall_isImprovementStep C.toGame_profiles_finite

/-- **`PoS ≤ 2` for weighted affine atomic congestion games (`10.22`).** For arbitrary nonnegative
player weights `weight i ≥ 0` and nonnegative nondecreasing affine latencies `a r * t + b r`, the
exact weighted potential satisfies `(1 / 2) * socialCost ≤ Φ ≤ socialCost`, hence there exists a
pure Nash equilibrium `x` with `socialCost x ≤ 2 * socialCost xOpt` for every feasible profile
`xOpt`.

Adapted from [fotakis2005]; differs from the network-flow statement by deriving the exact
factor-2 potential-sandwich Price of Stability bound directly from `weightedAffinePotential`. -/
@[main_result, cite fotakis2005 "Theorem 1, weighted affine potential sandwich"
  (relation := adapted)]
theorem weighted_affine_congestion_pos_le_two (C : WeightedDemandCongestionGame ι R) (a b : R → ℝ)
    (hw : ∀ i, 0 ≤ C.weight i) (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hcost : ∀ r t, C.cost r t = a r * t + b r)
    {xOpt : ι → Finset R} (hxOpt : xOpt ∈ C.toGame.profiles) :
    ∃ x, C.toGame.IsNashEquilibrium x ∧
      C.toGame.socialCost x ≤ 2 * C.toGame.socialCost xOpt := by
  have hsc_eq : ∀ x ∈ C.toGame.profiles,
      C.toGame.socialCost x =
        ∑ r ∈ C.resources, (a r * (C.load x r) ^ 2 + b r * C.load x r) := by
    intro x hx
    change (∑ i : ι, C.weight i * ∑ r ∈ x i, C.cost r (C.load x r)) = _
    have hsub : ∀ i : ι, x i ⊆ C.resources :=
      fun i ↦ C.subset_resources i (x i) ((C.toGame.mem_profiles.mp hx) i)
    calc
      ∑ i : ι, C.weight i * ∑ r ∈ x i, C.cost r (C.load x r)
          = ∑ i : ι, ∑ r ∈ C.resources,
              if r ∈ x i then C.weight i * C.cost r (C.load x r) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hfilt : C.resources.filter (fun r ↦ r ∈ x i) = x i := by
              ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub i h, h⟩⟩
            rw [hfilt]
      _ = ∑ r ∈ C.resources, ∑ i : ι,
            if r ∈ x i then C.weight i * C.cost r (C.load x r) else 0 := Finset.sum_comm
      _ = ∑ r ∈ C.resources, C.load x r * C.cost r (C.load x r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [load, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      _ = ∑ r ∈ C.resources, (a r * (C.load x r) ^ 2 + b r * C.load x r) := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [hcost]; ring
  have hsq_le : ∀ x r, (∑ i : ι, if r ∈ x i then (C.weight i) ^ 2 else 0) ≤ (C.load x r) ^ 2 := by
    intro x r
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ (if r ∈ x i then C.weight i else 0) := fun i _ ↦ by
      split_ifs
      · exact hw i
      · exact le_rfl
    have heq_sq : (∑ i : ι, if r ∈ x i then (C.weight i) ^ 2 else 0) =
        ∑ i : ι, (if r ∈ x i then C.weight i else 0) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [heq_sq, load]
    exact Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
  have hlow : ∀ x ∈ C.toGame.profiles,
      (1 / 2 : ℝ) * C.toGame.socialCost x ≤ C.weightedAffinePotential a b x := by
    intro x hx
    rw [hsc_eq x hx, weightedAffinePotential, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hq_nn : 0 ≤ ∑ i : ι, if r ∈ x i then (C.weight i) ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
    have hL_nn : 0 ≤ C.load x r :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw i; exact le_rfl]
    nlinarith [ha r, hb r]
  have hhigh : ∀ x ∈ C.toGame.profiles,
      C.weightedAffinePotential a b x ≤ 1 * C.toGame.socialCost x := by
    intro x hx
    rw [one_mul, hsc_eq x hx, weightedAffinePotential]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    nlinarith [ha r, hsq_le x r]
  obtain ⟨x, hx_ne, hx_bound⟩ := exists_pureNash_pos_bound_of_potential_sandwich
    (C.is_potential_weighted_affine a b hcost).isOrdinalPotential
    C.toGame_profiles_finite C.toGame_profiles_nonempty hlow hhigh hxOpt
  exact ⟨x, hx_ne, by linarith⟩

end WeightedDemandCongestionGame

end WeightedDemandCongestionGames

section TightWardropPoS

/-- **Pigou's tight `4 / 3` Price of Stability for affine Wardrop routing (`10.22`).**
On the 2-edge Pigou network (`lat(0, t) = t`, `lat(1, t) = 1`, demand `1`), the unique Wardrop
equilibrium sends all flow onto edge `0` with social latency `1`, while the optimal feasible flow
splits evenly with social latency `3 / 4`, proving `PoS = PoA = 4 / 3` matches
`wardrop_affine_poa_4_3`.

Adapted from [roughgarden2015]; differs from the textbook presentation by proving uniqueness of
the equilibrium and the exact `4 / 3` ratio directly on `WardropModel`. -/
@[main_result, cite roughgarden2015 "Pigou's example, tight 4/3 bound" (relation := adapted)]
theorem pigou_wardrop_pos_eq_four_thirds :
    ∃ (W : WardropModel Unit (Fin 2) (Fin 2)) (fNE fOpt : Fin 2 → ℝ),
      (∀ e t, W.latency e t = (if e = 0 then (1 : ℝ) else 0) * t +
        (if e = 0 then 0 else 1)) ∧
      fOpt ∈ W.feasibleFlows ∧
      W.IsWardropEquilibrium fNE ∧
      (∀ f, W.IsWardropEquilibrium f → f = fNE) ∧
      W.socialLatency fNE = 1 ∧
      W.socialLatency fOpt = 3 / 4 ∧
      (∀ f ∈ W.feasibleFlows, 3 / 4 ≤ W.socialLatency f) ∧
      W.socialLatency fNE / W.socialLatency fOpt = 4 / 3 := by
  let W : WardropModel Unit (Fin 2) (Fin 2) := {
    od := fun _ ↦ ()
    demand := fun _ ↦ 1
    demand_nonneg := fun _ ↦ by norm_num
    hasPath := fun _ ↦ ⟨0, rfl⟩
    edges := fun p ↦ {p}
    latency := fun e t ↦ if e = 0 then t else 1 }
  let fNE : Fin 2 → ℝ := fun p ↦ if p = 0 then 1 else 0
  let fOpt : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hload : ∀ f (e : Fin 2), W.edgeLoad f e = f e := by
    intro f e
    simp [WardropModel.edgeLoad, W]
  have hplat : ∀ f (p : Fin 2), W.pathLatency f p = if p = 0 then f 0 else 1 := by
    intro f p
    fin_cases p <;> simp [WardropModel.pathLatency, W, hload]
  have hfeas_iff : ∀ f, f ∈ W.feasibleFlows ↔ 0 ≤ f 0 ∧ 0 ≤ f 1 ∧ f 0 + f 1 = 1 := by
    intro f
    simp only [WardropModel.feasibleFlows, mem_ofPred_eq, Fin.forall_fin_two, W, forall_const]
    have hfilt : (Finset.univ.filter fun _ : Fin 2 ↦ True) = Finset.univ := by ext p; simp
    rw [hfilt, Fin.sum_univ_two]
    tauto
  have hfOpt_mem : fOpt ∈ W.feasibleFlows := (hfeas_iff fOpt).mpr (by dsimp [fOpt]; norm_num)
  have hfNE_mem : fNE ∈ W.feasibleFlows := (hfeas_iff fNE).mpr (by dsimp [fNE]; norm_num)
  have hfNE_we : W.IsWardropEquilibrium fNE := by
    refine ⟨hfNE_mem, fun _ p q _ _ hpos ↦ ?_⟩
    fin_cases p <;> fin_cases q <;> simp [hplat, fNE] at hpos ⊢
  have huniq : ∀ f, W.IsWardropEquilibrium f → f = fNE := by
    intro f ⟨hf, hward⟩
    obtain ⟨hf0, hf1, hsum⟩ := (hfeas_iff f).mp hf
    have hf1_zero : f 1 = 0 := by
      by_contra hne
      have hpos : 0 < f 1 := lt_of_le_of_ne hf1 (Ne.symm hne)
      have hle := hward (k := ()) (p := 1) (q := 0) rfl rfl hpos
      simp [hplat] at hle
      linarith
    have hf0_one : f 0 = 1 := by linarith
    funext p
    fin_cases p <;> simp [fNE, hf0_one, hf1_zero]
  have hsoc_eq : ∀ f, W.socialLatency f = (f 0) ^ 2 + f 1 := by
    intro f
    simp only [WardropModel.socialLatency, Fin.sum_univ_two, hplat]
    norm_num
    ring
  have hsoc_min : ∀ f ∈ W.feasibleFlows, 3 / 4 ≤ W.socialLatency f := by
    intro f hf
    obtain ⟨_, _, hsum⟩ := (hfeas_iff f).mp hf
    rw [hsoc_eq f]
    nlinarith [sq_nonneg (f 0 - 1 / 2)]
  refine ⟨W, fNE, fOpt, ?_, hfOpt_mem, hfNE_we, huniq, ?_, ?_, hsoc_min, ?_⟩
  · intro e t; fin_cases e <;> simp [W]
  · rw [hsoc_eq fNE]; dsimp [fNE]; norm_num
  · rw [hsoc_eq fOpt]; dsimp [fOpt]; norm_num
  · rw [hsoc_eq fNE, hsoc_eq fOpt]; dsimp [fNE, fOpt]; norm_num

end TightWardropPoS

end OptimizationDynamics.Game
