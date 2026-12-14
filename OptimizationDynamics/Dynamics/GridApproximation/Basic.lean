/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.Strip
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar

/-!
# Refining time–space grids on a compact strip

A sequence of grids has vanishing time steps and spatial mesh. Grid points
are asymptotically dense in the strip, even when its spatial interval is a singleton.
-/

@[expose] public section

namespace OptimizationDynamics.GridApproximation

open Set Filter Topology

open PDE.Viscosity

section Grids

/-- A refining sequence of spatial grids with time steps.  Level `j` is the grid
`a = q j 0 < q j 1 < ⋯ < q j (N j) = b` with time step `h j > 0`; the steps and the meshes tend
to `0`. -/
structure IsRefiningGrid (a b : ℝ) (N : ℕ → ℕ) (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ) : Prop where
  zero : ∀ j, q j 0 = a
  top : ∀ j, q j (N j) = b
  lt_succ : ∀ j, ∀ k < N j, q j k < q j (k + 1)
  step_pos : ∀ j, 0 < h j
  step_tendsto : Tendsto h atTop (𝓝 0)
  mesh : ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ j, ∀ k < N j, q j (k + 1) - q j k ≤ η j

variable {a b : ℝ} {N : ℕ → ℕ} {q : ℕ → ℕ → ℝ} {h : ℕ → ℝ}

/-- Grid values are non-decreasing in the index. -/
theorem IsRefiningGrid.mono (hg : IsRefiningGrid a b N q h) (j : ℕ) {k' k : ℕ} (hk' : k' ≤ k)
    (hk : k ≤ N j) : q j k' ≤ q j k := by
  induction k, hk' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hle ih =>
    exact (ih (Nat.le_of_succ_le hk)).trans (hg.lt_succ j k (Nat.lt_of_succ_le hk)).le

/-- Grid values lie in `[a,b]`. -/
theorem IsRefiningGrid.mem_Icc (hg : IsRefiningGrid a b N q h) {j k : ℕ} (hk : k ≤ N j) :
    q j k ∈ Icc a b := by
  have h0 := hg.mono j (Nat.zero_le k) hk
  have h1 := hg.mono j hk le_rfl
  rw [hg.zero] at h0
  rw [hg.top] at h1
  exact ⟨h0, h1⟩

/-- Grid points with `n h_j ≤ T` lie in the box. -/
theorem IsRefiningGrid.mem_box (hg : IsRefiningGrid a b N q h) {T : ℝ} {j n k : ℕ}
    (hn : (n : ℝ) * h j ≤ T) (hk : k ≤ N j) :
    ((n : ℝ) * h j, q j k) ∈ strip T a b :=
  ⟨⟨mul_nonneg n.cast_nonneg (hg.step_pos j).le, hn⟩, hg.mem_Icc hk⟩

/-- Every spatial coordinate in `[a,b]` is within one mesh of a grid value. -/
theorem exists_grid_index_near {M : ℕ} {r : ℕ → ℝ} {η : ℝ} (h0 : r 0 = a) (hM : r M = b)
    (hη₀ : 0 ≤ η) (hη : ∀ k < M, r (k + 1) - r k ≤ η) {c : ℝ}
    (hc : c ∈ Icc a b) : ∃ k ≤ M, |r k - c| ≤ η := by
  classical
  set k₀ := Nat.findGreatest (fun k ↦ r k ≤ c) M with hk₀
  have hspec : r k₀ ≤ c := Nat.findGreatest_spec (P := fun k ↦ r k ≤ c) (Nat.zero_le M)
    (by rw [h0]; exact hc.1)
  have hle : k₀ ≤ M := Nat.findGreatest_le M
  refine ⟨k₀, hle, ?_⟩
  rcases lt_or_eq_of_le hle with hlt' | heq
  · have hnot : ¬ r (k₀ + 1) ≤ c :=
      Nat.findGreatest_is_greatest (P := fun k ↦ r k ≤ c) (Nat.lt_succ_self k₀) hlt'
    have h1 := hη k₀ hlt'
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · rw [heq, hM] at hspec ⊢
    rw [show c = b by linarith [hc.2], sub_self, abs_zero]
    exact hη₀

/-- **Grid points are dense in the box along the sequence**: every point of
`[0,T] × [a,b]` is approximated by grid points `(n h_j, q j k)` with `n h_j ≤ T` of arbitrarily
large level. -/
theorem IsRefiningGrid.exists_near (hg : IsRefiningGrid a b N q h) {T t c : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc a b) (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j n k : ℕ, J ≤ j ∧ (n : ℝ) * h j ≤ T ∧ k ≤ N j ∧ |(n : ℝ) * h j - t| < δ ∧
      |q j k - c| < δ := by
  obtain ⟨η, hη, hmesh⟩ := hg.mesh
  have hη' : Tendsto (fun j ↦ max (η j) 0) atTop (𝓝 0) := by
    simpa using hη.max (tendsto_const_nhds (x := (0 : ℝ)))
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    ((hg.step_tendsto.eventually (gt_mem_nhds hδ)).and (hη'.eventually (gt_mem_nhds hδ)))
  set j := max J J₀
  obtain ⟨hhj, hηj⟩ := hJ₀ j (le_max_right _ _)
  have hpos := hg.step_pos j
  obtain ⟨k, hk, hkc⟩ := exists_grid_index_near (hg.zero j) (hg.top j) (le_max_right (η j) 0)
    (fun k hk ↦ (hmesh j k hk).trans (le_max_left _ _)) hc
  set n := ⌊t / h j⌋₊
  have hn1 : (n : ℝ) ≤ t / h j := Nat.floor_le (div_nonneg ht.1 hpos.le)
  have hn2 : t / h j < n + 1 := Nat.lt_floor_add_one _
  have hn1' : (n : ℝ) * h j ≤ t := (le_div_iff₀ hpos).1 hn1
  have hn2' : t < ((n : ℝ) + 1) * h j := (div_lt_iff₀ hpos).1 hn2
  refine ⟨j, n, k, le_max_left _ _, hn1'.trans ht.2, hk, ?_, hkc.trans_lt hηj⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- A finite discrete box has a maximiser of any function. -/
theorem exists_grid_argmax {M : ℕ} {τ T : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) (g : ℕ → ℕ → ℝ) :
    ∃ n k : ℕ, (n : ℝ) * τ ≤ T ∧ k ≤ M ∧
      ∀ n' k' : ℕ, (n' : ℝ) * τ ≤ T → k' ≤ M → g n' k' ≤ g n k := by
  classical
  set s : Finset (ℕ × ℕ) := ((Finset.range (⌊T / τ⌋₊ + 1)) ×ˢ (Finset.range (M + 1))).filter
    (fun z ↦ (z.1 : ℝ) * τ ≤ T) with hs
  have hmem : ∀ n k : ℕ, (n : ℝ) * τ ≤ T → k ≤ M → (n, k) ∈ s := by
    intro n k hn hk
    rw [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hτ).2 hn)), Nat.lt_succ_of_le hk⟩, hn⟩
  have hne : s.Nonempty := ⟨(0, 0), hmem 0 0 (by simpa using hT) (Nat.zero_le _)⟩
  obtain ⟨⟨n, k⟩, hnk, hmax⟩ := s.exists_max_image (fun z ↦ g z.1 z.2) hne
  rw [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnk
  exact ⟨n, k, hnk.2, Nat.lt_succ_iff.1 hnk.1.2,
    fun n' k' hn' hk' ↦ hmax (n', k') (hmem n' k' hn' hk')⟩

end Grids

/-! ### Half-relaxed limits -/

/-- `dist` on `ℝ × ℝ` is the maximum of the coordinate distances. -/
theorem dist_pair_lt {a b t c δ : ℝ} (h1 : |a - t| < δ) (h2 : |b - c| < δ) :
    dist (a, b) (t, c) < δ := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

/-- Coordinates of a pair close in `ℝ × ℝ` are close. -/
theorem abs_lt_of_dist_pair_lt {a b t c δ : ℝ} (h : dist (a, b) (t, c) < δ) :
    |a - t| < δ ∧ |b - c| < δ := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  exact max_lt_iff.1 h

end OptimizationDynamics.GridApproximation
