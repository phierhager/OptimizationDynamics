/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.TimeVaryingGraph
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Asynchronous bounded-delay consensus

Under bounded communication delays `0 ≤ τ t i j ≤ D` (with zero self-delay `τ t i i = 0`),
row-stochastic updates over `B`-jointly strongly connected directed graphs with uniform edge weight
`η > 0` contract the delayed oscillation range geometrically over blocks of length
`H = (|V| - 1) * (B + D) + D`.
-/

@[expose] public section

open Finset
open OptimizationDynamics.Distributed

namespace OptimizationDynamics

section AsyncConsensus

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Delayed asynchronous consensus predicate: at each round `t`, agent `i` averages delayed
neighbor states `x (t - τ t i j) j` with bounded delays `τ t i j ≤ D` and `τ t i i = 0`. -/
def IsAsyncConsensusTrajectory (W : ℕ → Matrix V V ℝ) (τ : ℕ → V → V → ℕ)
    (D : ℕ) (x : ℕ → V → ℝ) : Prop :=
  (∀ t i j, τ t i j ≤ D) ∧
  (∀ t i, τ t i i = 0) ∧
  (∀ t i, x (t + 1) i = ∑ j : V, W t i j * x (t - τ t i j) j)

/-- Maximum agent state over the delay window `[t - D, t]`. -/
noncomputable def delayMax (D : ℕ) (x : ℕ → V → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.sup' univ_nonempty (fun p : V × Fin (D + 1) ↦ x (t - p.2.1) p.1)

/-- Minimum agent state over the delay window `[t - D, t]`. -/
noncomputable def delayMin (D : ℕ) (x : ℕ → V → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.inf' univ_nonempty (fun p : V × Fin (D + 1) ↦ x (t - p.2.1) p.1)

/-- Oscillation range over the delay window `[t - D, t]`. -/
noncomputable def delayRange (D : ℕ) (x : ℕ → V → ℝ) (t : ℕ) : ℝ :=
  delayMax D x t - delayMin D x t

private theorem le_delayMax_of_mem {D : ℕ} {x : ℕ → V → ℝ} {t d : ℕ} (hd : d ≤ D) (i : V) :
    x (t - d) i ≤ delayMax D x t :=
  le_sup' (fun p : V × Fin (D + 1) ↦ x (t - p.2.1) p.1)
    (mem_univ (i, (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (D + 1))))

private theorem delayMin_le_of_mem {D : ℕ} {x : ℕ → V → ℝ} {t d : ℕ} (hd : d ≤ D) (i : V) :
    delayMin D x t ≤ x (t - d) i :=
  inf'_le (fun p : V × Fin (D + 1) ↦ x (t - p.2.1) p.1)
    (mem_univ (i, (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (D + 1))))

private theorem async_future_mem_delayBounds {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {D : ℕ} {x : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hAsync : IsAsyncConsensusTrajectory W τ D x) (t₀ : ℕ) :
    ∀ k i, delayMin D x t₀ ≤ x (t₀ + k) i ∧ x (t₀ + k) i ≤ delayMax D x t₀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i
    cases k with
    | zero =>
      simpa using ⟨delayMin_le_of_mem (x := x) (t := t₀) (Nat.zero_le D) i,
        le_delayMax_of_mem (x := x) (t := t₀) (Nat.zero_le D) i⟩
    | succ k =>
      have hupd := hAsync.2.2 (t₀ + k) i
      have hbound : ∀ j : V,
          delayMin D x t₀ ≤ x (t₀ + k - τ (t₀ + k) i j) j ∧
          x (t₀ + k - τ (t₀ + k) i j) j ≤ delayMax D x t₀ := by
        intro j
        by_cases hle : t₀ ≤ t₀ + k - τ (t₀ + k) i j
        · let m := (t₀ + k - τ (t₀ + k) i j) - t₀
          have hm_lt : m < k + 1 := by omega
          have hm_eq : t₀ + m = t₀ + k - τ (t₀ + k) i j := by omega
          rw [← hm_eq]
          exact ih m hm_lt j
        · let d := t₀ - (t₀ + k - τ (t₀ + k) i j)
          have hd_le : d ≤ D := by
            have hτ := hAsync.1 (t₀ + k) i j
            omega
          have hd_eq : t₀ - d = t₀ + k - τ (t₀ + k) i j := by omega
          rw [← hd_eq]
          exact ⟨delayMin_le_of_mem hd_le j, le_delayMax_of_mem hd_le j⟩
      have hM : x (t₀ + k + 1) i ≤ delayMax D x t₀ := by
        rw [hupd]
        calc
          ∑ j : V, W (t₀ + k) i j * x (t₀ + k - τ (t₀ + k) i j) j
            ≤ ∑ j : V, W (t₀ + k) i j * delayMax D x t₀ :=
                sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j).2
                  ((hRow (t₀ + k)).1 i j)
          _ = delayMax D x t₀ := by rw [← sum_mul, (hRow (t₀ + k)).2 i, one_mul]
      have hm : delayMin D x t₀ ≤ x (t₀ + k + 1) i := by
        rw [hupd]
        calc
          delayMin D x t₀
            = ∑ j : V, W (t₀ + k) i j * delayMin D x t₀ := by
                rw [← sum_mul, (hRow (t₀ + k)).2 i, one_mul]
          _ ≤ ∑ j : V, W (t₀ + k) i j * x (t₀ + k - τ (t₀ + k) i j) j :=
                sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbound j).1
                  ((hRow (t₀ + k)).1 i j)
      exact ⟨hm, hM⟩

private theorem async_delayMax_antitone {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {D : ℕ} {x : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hAsync : IsAsyncConsensusTrajectory W τ D x) :
    Antitone (delayMax D x) := by
  intro s t hst
  apply sup'_le
  rintro ⟨i, d⟩ _
  by_cases hle : s ≤ t - d.1
  · have := (async_future_mem_delayBounds hRow hAsync s (t - d.1 - s) i).2
    rwa [show s + (t - d.1 - s) = t - d.1 by omega] at this
  · have hd : s - (t - d.1) ≤ D := by
      have := d.2
      omega
    have := le_delayMax_of_mem (x := x) (t := s) hd i
    rwa [show s - (s - (t - d.1)) = t - d.1 by omega] at this

private theorem async_delayMin_monotone {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {D : ℕ} {x : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hAsync : IsAsyncConsensusTrajectory W τ D x) :
    Monotone (delayMin D x) := by
  intro s t hst
  apply le_inf'
  rintro ⟨i, d⟩ _
  by_cases hle : s ≤ t - d.1
  · have := (async_future_mem_delayBounds hRow hAsync s (t - d.1 - s) i).1
    rwa [show s + (t - d.1 - s) = t - d.1 by omega] at this
  · have hd : s - (t - d.1) ≤ D := by
      have := d.2
      omega
    have := delayMin_le_of_mem (x := x) (t := s) hd i
    rwa [show s - (s - (t - d.1)) = t - d.1 by omega] at this

private theorem async_delayRange_antitone {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {D : ℕ} {x : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hAsync : IsAsyncConsensusTrajectory W τ D x) :
    Antitone (delayRange D x) := fun _ _ hst ↦
  sub_le_sub (async_delayMax_antitone hRow hAsync hst)
    (async_delayMin_monotone hRow hAsync hst)

private theorem async_half_upper_contraction {W : ℕ → Matrix V V ℝ} {τ : ℕ → V → V → ℕ}
    {Adj : ℕ → V → V → Prop} {B D : ℕ} {η : ℝ} {x : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hAsync : IsAsyncConsensusTrajectory W τ D x)
    (t₀ : ℕ) (i₀ : V)
    (hmid : x t₀ i₀ ≤ (delayMax D x t₀ + delayMin D x t₀) / 2) :
    let H := (Fintype.card V - 1) * (B + D) + D
    delayMax D x (t₀ + H) ≤
      delayMax D x t₀ - (1 / 2 : ℝ) * η ^ H * delayRange D x t₀ := by
  classical
  intro H
  let M₀ := delayMax D x t₀
  let m₀ := delayMin D x t₀
  let Δ₀ := delayRange D x t₀
  have hΔ_nn : 0 ≤ Δ₀ := by
    have h0 := async_future_mem_delayBounds hRow hAsync t₀ 0 i₀
    dsimp [Δ₀, delayRange, M₀, m₀]
    linarith [h0.1, h0.2]
  have hη_le : η ≤ 1 := by
    calc
      η ≤ W 0 i₀ i₀ := hEdges.2.2.1 0 i₀
      _ ≤ ∑ j : V, W 0 i₀ j :=
            Finset.single_le_sum (fun j _ ↦ (hRow 0).1 i₀ j) (mem_univ i₀)
      _ = 1 := (hRow 0).2 i₀
  have hfuture (s : ℕ) (hs : t₀ ≤ s) (j : V) : x s j ≤ M₀ := by
    have h := (async_future_mem_delayBounds hRow hAsync t₀ (s - t₀) j).2
    rwa [Nat.add_sub_of_le hs] at h
  -- Self-propagation: once agent `v` satisfies the bound at `s₀ ≥ t₀`, it preserves it for all
  -- `s ≥ s₀`.
  have hpersist : ∀ (s₀ : ℕ) (hs₀ : t₀ ≤ s₀) (v : V),
      x s₀ v ≤ M₀ - (1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀ →
      ∀ s, s₀ ≤ s → x s v ≤ M₀ - (1 / 2 : ℝ) * η ^ (s - t₀) * Δ₀ := by
    intro s₀ hs₀ v hv₀ s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction m with
    | zero => simpa using hv₀
    | succ m ih =>
      have hm_le : s₀ ≤ s₀ + m := Nat.le_add_right s₀ m
      have ihm := ih hm_le
      have hupd := hAsync.2.2 (s₀ + m) v
      have hself : τ (s₀ + m) v v = 0 := hAsync.2.1 (s₀ + m) v
      have hterm_other (j : V) (hj : j ≠ v) :
          W (s₀ + m) v j * x (s₀ + m - τ (s₀ + m) v j) j ≤ W (s₀ + m) v j * M₀ := by
        refine mul_le_mul_of_nonneg_left ?_ ((hRow (s₀ + m)).1 v j)
        by_cases hge : t₀ ≤ s₀ + m - τ (s₀ + m) v j
        · exact hfuture _ hge j
        · have hd : t₀ - (s₀ + m - τ (s₀ + m) v j) ≤ D := by
            have := hAsync.1 (s₀ + m) v j
            omega
          have := le_delayMax_of_mem (x := x) (t := t₀) hd j
          rwa [show t₀ - (t₀ - (s₀ + m - τ (s₀ + m) v j)) = s₀ + m - τ (s₀ + m) v j by omega]
            at this
      have hsum_other :
          ∑ j ∈ univ.erase v, W (s₀ + m) v j * x (s₀ + m - τ (s₀ + m) v j) j ≤
            (1 - W (s₀ + m) v v) * M₀ := by
        calc
          ∑ j ∈ univ.erase v, W (s₀ + m) v j * x (s₀ + m - τ (s₀ + m) v j) j
            ≤ ∑ j ∈ univ.erase v, W (s₀ + m) v j * M₀ :=
                sum_le_sum fun j hj ↦ hterm_other j (mem_erase.mp hj).1
          _ = (∑ j ∈ univ.erase v, W (s₀ + m) v j) * M₀ := (sum_mul ..).symm
          _ = (1 - W (s₀ + m) v v) * M₀ := by
                have hrow := (hRow (s₀ + m)).2 v
                rw [← add_sum_erase univ (fun j ↦ W (s₀ + m) v j) (mem_univ v)] at hrow
                rw [show ∑ j ∈ univ.erase v, W (s₀ + m) v j = 1 - W (s₀ + m) v v by linarith]
      have hdiag_term :
          W (s₀ + m) v v * x (s₀ + m) v ≤
            W (s₀ + m) v v * M₀ - (1 / 2 : ℝ) * η ^ (s₀ + m + 1 - t₀) * Δ₀ := by
        have h1 : W (s₀ + m) v v * x (s₀ + m) v ≤
            W (s₀ + m) v v * (M₀ - (1 / 2 : ℝ) * η ^ (s₀ + m - t₀) * Δ₀) :=
          mul_le_mul_of_nonneg_left ihm ((hRow (s₀ + m)).1 v v)
        have h2 : η * ((1 / 2 : ℝ) * η ^ (s₀ + m - t₀) * Δ₀) ≤
            W (s₀ + m) v v * ((1 / 2 : ℝ) * η ^ (s₀ + m - t₀) * Δ₀) :=
          mul_le_mul_of_nonneg_right (hEdges.2.2.1 (s₀ + m) v)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hEdges.1.le _)) hΔ_nn)
        have hpow : s₀ + m + 1 - t₀ = (s₀ + m - t₀) + 1 := by omega
        rw [hpow, pow_succ]
        nlinarith [h1, h2]
      rw [← Nat.add_assoc, hupd, ← add_sum_erase univ _ (mem_univ v), hself, Nat.sub_zero]
      linarith [hdiag_term, hsum_other]
  -- Reachable set `R k`: agents satisfying the decay bound for all `s ≥ t₀ + k * (B + D)`.
  let R : ℕ → Finset V := fun k ↦
    Finset.univ.filter fun v ↦
      ∀ s, t₀ + k * (B + D) ≤ s → x s v ≤ M₀ - (1 / 2 : ℝ) * η ^ (s - t₀) * Δ₀
  have hi₀ : i₀ ∈ R 0 := by
    rw [mem_filter]
    refine ⟨mem_univ i₀, ?_⟩
    simp only [Nat.zero_mul, Nat.add_zero]
    exact hpersist t₀ le_rfl i₀ (by simp [M₀, Δ₀, delayRange]; linarith)
  have hR_step : ∀ k, R k ⊆ R (k + 1) := by
    intro k v hv
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ v, fun s hs ↦
      hv.2 s (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) t₀) hs)⟩
  have hR_mem : ∀ k, i₀ ∈ R k := by
    intro k
    induction k with
    | zero => exact hi₀
    | succ k ih => exact hR_step k ih
  have hR_grow : ∀ k, R k ≠ univ → (R k).card + 1 ≤ (R (k + 1)).card := by
    intro k hne
    have hex_out : ∃ v0, v0 ∉ R k := by
      by_contra h
      push Not at h
      exact hne (eq_univ_iff_forall.mpr h)
    obtain ⟨v0, hv0⟩ := hex_out
    have hreach : Relation.ReflTransGen (UnionAdj Adj (t₀ + k * (B + D) + D) B) i₀ v0 :=
      hConn.2 (t₀ + k * (B + D) + D) i₀ v0
    have hex_edge : ∃ u' ∈ R k, ∃ v' ∉ R k,
        UnionAdj Adj (t₀ + k * (B + D) + D) B u' v' := by
      clear hne hR_step
      have hik := hR_mem k
      induction hreach with
      | refl => exact absurd hik hv0
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ R k
        · exact ⟨b, hb, c, hv0, hbc⟩
        · exact ih hb
    obtain ⟨u', hu', v', hv', ⟨s₀, hs₀_mem, hadj⟩⟩ := hex_edge
    rw [mem_filter] at hu'
    rw [Finset.mem_Ico] at hs₀_mem
    have hs₀_ge : t₀ ≤ s₀ := by omega
    have hr_ge : t₀ + k * (B + D) ≤ s₀ - τ s₀ v' u' := by
      have := hAsync.1 s₀ v' u'
      omega
    have hu'_bound : x (s₀ - τ s₀ v' u') u' ≤ M₀ - (1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀ := by
      have h1 := hu'.2 (s₀ - τ s₀ v' u') hr_ge
      have hpow : η ^ (s₀ - t₀) ≤ η ^ (s₀ - τ s₀ v' u' - t₀) :=
        pow_le_pow_of_le_one hEdges.1.le hη_le (by omega)
      nlinarith [h1, hpow, hΔ_nn]
    have hv'_step : x (s₀ + 1) v' ≤ M₀ - (1 / 2 : ℝ) * η ^ (s₀ + 1 - t₀) * Δ₀ := by
      have hupd := hAsync.2.2 s₀ v'
      have hterm_other (j : V) :
          W s₀ v' j * x (s₀ - τ s₀ v' j) j ≤ W s₀ v' j * M₀ := by
        refine mul_le_mul_of_nonneg_left ?_ ((hRow s₀).1 v' j)
        by_cases hge : t₀ ≤ s₀ - τ s₀ v' j
        · exact hfuture _ hge j
        · have hd : t₀ - (s₀ - τ s₀ v' j) ≤ D := by
            have := hAsync.1 s₀ v' j
            omega
          have := le_delayMax_of_mem (x := x) (t := t₀) hd j
          rwa [show t₀ - (t₀ - (s₀ - τ s₀ v' j)) = s₀ - τ s₀ v' j by omega] at this
      have hsum_other :
          ∑ j ∈ univ.erase u', W s₀ v' j * x (s₀ - τ s₀ v' j) j ≤
            (1 - W s₀ v' u') * M₀ := by
        calc
          ∑ j ∈ univ.erase u', W s₀ v' j * x (s₀ - τ s₀ v' j) j
            ≤ ∑ j ∈ univ.erase u', W s₀ v' j * M₀ :=
                sum_le_sum fun j _ ↦ hterm_other j
          _ = (∑ j ∈ univ.erase u', W s₀ v' j) * M₀ := (sum_mul ..).symm
          _ = (1 - W s₀ v' u') * M₀ := by
                have hrow := (hRow s₀).2 v'
                rw [← add_sum_erase univ (fun j ↦ W s₀ v' j) (mem_univ u')] at hrow
                rw [show ∑ j ∈ univ.erase u', W s₀ v' j = 1 - W s₀ v' u' by linarith]
      have hedge_term :
          W s₀ v' u' * x (s₀ - τ s₀ v' u') u' ≤
            W s₀ v' u' * M₀ - (1 / 2 : ℝ) * η ^ (s₀ + 1 - t₀) * Δ₀ := by
        have h1 : W s₀ v' u' * x (s₀ - τ s₀ v' u') u' ≤
            W s₀ v' u' * (M₀ - (1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀) :=
          mul_le_mul_of_nonneg_left hu'_bound ((hRow s₀).1 v' u')
        have h2 : η * ((1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀) ≤
            W s₀ v' u' * ((1 / 2 : ℝ) * η ^ (s₀ - t₀) * Δ₀) :=
          mul_le_mul_of_nonneg_right (hEdges.2.2.2 s₀ u' v' hadj)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hEdges.1.le _)) hΔ_nn)
        have hpow : s₀ + 1 - t₀ = (s₀ - t₀) + 1 := by omega
        rw [hpow, pow_succ]
        nlinarith [h1, h2]
      rw [hupd, ← add_sum_erase univ _ (mem_univ u')]
      linarith [hedge_term, hsum_other]
    have hv'_new : v' ∈ R (k + 1) := by
      rw [mem_filter]
      refine ⟨mem_univ v', fun s hs ↦ ?_⟩
      have hs_ge : s₀ + 1 ≤ s := by
        have : s₀ + 1 ≤ t₀ + k * (B + D) + D + B := hs₀_mem.2
        have hmul : (k + 1) * (B + D) = k * (B + D) + (B + D) := by ring
        omega
      exact hpersist (s₀ + 1) (by omega) v' hv'_step s hs_ge
    have hsub : insert v' (R k) ⊆ R (k + 1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hv'_new
      · exact hR_step k hx'
    calc
      (R k).card + 1 = (insert v' (R k)).card := (card_insert_of_notMem hv').symm
      _ ≤ (R (k + 1)).card := card_le_card hsub
  have hcard : ∀ k, min (k + 1) (Fintype.card V) ≤ (R k).card := by
    intro k
    induction k with
    | zero =>
      exact le_trans (min_le_left 1 (Fintype.card V)) (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    | succ k ih =>
      by_cases hfull : R k = univ
      · have hfull' : R (k + 1) = univ :=
          eq_univ_iff_forall.mpr fun v ↦ hR_step k (hfull ▸ mem_univ v)
        rw [hfull', card_univ]
        exact min_le_right _ _
      · have hg := hR_grow k hfull
        have hlt : (R k).card < Fintype.card V := by
          by_contra hge
          have heq : (R k).card = Fintype.card V :=
            le_antisymm (card_le_univ (R k)) (by omega)
          exact hfull (Finset.eq_univ_of_card (R k) heq)
        have hmin : min (k + 1) (Fintype.card V) = k + 1 := min_eq_left (by omega)
        rw [hmin] at ih
        omega
  have huniv : R (Fintype.card V - 1) = univ := by
    have hk := hcard (Fintype.card V - 1)
    have hmin : min (Fintype.card V - 1 + 1) (Fintype.card V) = Fintype.card V := by
      have := Fintype.card_pos (α := V)
      omega
    rw [hmin] at hk
    exact Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) hk)
  apply sup'_le
  rintro ⟨v, d⟩ _
  have hv_mem := (mem_filter.mp (huniv ▸ mem_univ v)).2
  have hs_ge : t₀ + (Fintype.card V - 1) * (B + D) ≤ t₀ + H - d.1 := by
    have hd := d.2
    dsimp [H]
    omega
  have hbd := hv_mem (t₀ + H - d.1) hs_ge
  have hpow : η ^ H ≤ η ^ (t₀ + H - d.1 - t₀) :=
    pow_le_pow_of_le_one hEdges.1.le hη_le (by omega)
  nlinarith [hbd, hpow, hΔ_nn]

/-- **Asynchronous bounded-delay consensus (`[tsitsiklis1986]`).** Under bounded delays
`τ t i j ≤ D` (with `τ t i i = 0`), `B`-joint strong connectivity, and uniform positive edge
weights `η > 0`, the delayed oscillation range contracts geometrically over blocks of length
`H = (|V| - 1) * (B + D) + D`. This differs from Section III in `[tsitsiklis1986]` by quantifying
explicit geometric contraction of `delayRange` over blocks of length `(|V| - 1)(B + D) + D`. -/
@[main_result, cite tsitsiklis1986 "Section III, asynchronous consensus with bounded delays"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Delayed range factor (1 − η^H / 2)^⌊t/H⌋")]
theorem async_bounded_delay_consensus_contraction {W : ℕ → Matrix V V ℝ}
    {τ : ℕ → V → V → ℕ} {Adj : ℕ → V → V → Prop} {B D : ℕ} {η : ℝ} {x : ℕ → V → ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (hAsync : IsAsyncConsensusTrajectory W τ D x) (t : ℕ) :
    let H := (Fintype.card V - 1) * (B + D) + D
    delayRange D x t ≤ (1 - (1 / 2 : ℝ) * η ^ H) ^ (t / H) * delayRange D x 0 := by
  intro H
  have hη_le : η ≤ 1 := by
    let i₀ : V := Classical.arbitrary V
    calc
      η ≤ W 0 i₀ i₀ := hEdges.2.2.1 0 i₀
      _ ≤ ∑ j : V, W 0 i₀ j :=
            Finset.single_le_sum (fun j _ ↦ (hRow 0).1 i₀ j) (mem_univ i₀)
      _ = 1 := (hRow 0).2 i₀
  have hq_nn : 0 ≤ 1 - (1 / 2 : ℝ) * η ^ H := by
    have hpow : η ^ H ≤ 1 := pow_le_one₀ hEdges.1.le hη_le
    linarith
  by_cases hH : H = 0
  · simp only [hH, Nat.div_zero, pow_zero, one_mul]
    exact async_delayRange_antitone hRow hAsync (Nat.zero_le t)
  · have hblock : ∀ k, delayRange D x (k * H) ≤
        (1 - (1 / 2 : ℝ) * η ^ H) ^ k * delayRange D x 0 := by
      have hrec := le_pow_mul_of_le_mul (u := fun k ↦ delayRange D x (k * H)) hq_nn (fun k ↦ by
        rw [Nat.add_mul, Nat.one_mul]
        let i₀ : V := Classical.arbitrary V
        let t₀ := k * H
        by_cases hmid : x t₀ i₀ ≤ (delayMax D x t₀ + delayMin D x t₀) / 2
        · have hmax := async_half_upper_contraction hRow hConn hEdges hAsync t₀ i₀ hmid
          have hmin := async_delayMin_monotone hRow hAsync (Nat.le_add_right t₀ H)
          dsimp only at hmax
          change delayMax D x (t₀ + H) - delayMin D x (t₀ + H) ≤
            (1 - (1 / 2 : ℝ) * η ^ H) * (delayMax D x t₀ - delayMin D x t₀)
          dsimp only [delayRange] at hmax
          linarith
        · let y : ℕ → V → ℝ := fun s i ↦ -x s i
          have hAsync_y : IsAsyncConsensusTrajectory W τ D y := by
            refine ⟨hAsync.1, hAsync.2.1, fun s i ↦ ?_⟩
            simp only [y, hAsync.2.2 s i, mul_neg, sum_neg_distrib]
          have hmax_y (s : ℕ) : delayMax D y s = -delayMin D x s := by
            apply le_antisymm
            · apply sup'_le; rintro ⟨j, d⟩ _
              exact neg_le_neg (delayMin_le_of_mem (x := x) (t := s) (Nat.lt_succ_iff.mp d.2) j)
            · rw [neg_le]
              apply le_inf'; rintro ⟨j, d⟩ _
              exact neg_le.mp (le_delayMax_of_mem (x := y) (t := s) (Nat.lt_succ_iff.mp d.2) j)
          have hmin_y (s : ℕ) : delayMin D y s = -delayMax D x s := by
            apply le_antisymm
            · rw [le_neg]
              apply sup'_le; rintro ⟨j, d⟩ _
              exact le_neg.mp (delayMin_le_of_mem (x := y) (t := s) (Nat.lt_succ_iff.mp d.2) j)
            · apply le_inf'; rintro ⟨j, d⟩ _
              exact neg_le_neg (le_delayMax_of_mem (x := x) (t := s) (Nat.lt_succ_iff.mp d.2) j)
          have hrange_y (s : ℕ) : delayRange D y s = delayRange D x s := by
            simp [delayRange, hmax_y, hmin_y]; ring
          have hmid_y : y t₀ i₀ ≤ (delayMax D y t₀ + delayMin D y t₀) / 2 := by
            simp only [y, hmax_y, hmin_y]
            linarith
          have hy_contr := async_half_upper_contraction hRow hConn hEdges hAsync_y t₀ i₀ hmid_y
          dsimp only at hy_contr
          rw [hmax_y, hmax_y, hrange_y] at hy_contr
          have hmax_mono := async_delayMax_antitone hRow hAsync (Nat.le_add_right t₀ H)
          change delayMax D x (t₀ + H) - delayMin D x (t₀ + H) ≤
            (1 - (1 / 2 : ℝ) * η ^ H) * (delayMax D x t₀ - delayMin D x t₀)
          dsimp only [delayRange] at hy_contr
          linarith)
      simpa [Nat.zero_mul] using hrec
    exact (async_delayRange_antitone hRow hAsync (Nat.div_mul_le_self t H)).trans
      (hblock (t / H))

end AsyncConsensus

end OptimizationDynamics
