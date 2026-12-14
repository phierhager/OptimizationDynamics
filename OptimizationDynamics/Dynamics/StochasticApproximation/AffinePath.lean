/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation.DifferentialInclusion

/-!
# Affine interpolation on the stochastic-approximation grid

A recursion with strictly positive steps and unbounded elapsed time has a
piecewise affine interpolation. Convex constraints verified at the nodes
hold between nodes as well.
-/

@[expose] public section

open Set Filter Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {η : ℕ → ℝ} {a ξ u : ℕ → E} {x w : ℝ → E}

private theorem exists_affine_on_timeCells (hη : ∀ n, 0 < η n)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (u v : ℕ → E) (hu : ∀ n, u (n + 1) = u n + η n • v n) :
    ∃ x : ℝ → E, ∀ n t, t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) →
      x t = u n + (t - stochasticApproximationTime η n) • v n := by
  classical
  let θ := stochasticApproximationTime η
  have hθ : StrictMono θ := strictMono_nat_of_lt_succ fun n ↦ by
    rw [show θ (n + 1) = θ n + η n from stochasticApproximationTime_succ η n]
    exact lt_add_of_pos_right _ (hη n)
  have hθ₀ : θ 0 = 0 := by simp [θ, stochasticApproximationTime]
  have hc : ∀ t ≥ 0, ∃ n, t ∈ Ico (θ n) (θ (n + 1)) :=
    fun _ ht ↦ IsStochasticApproximationInterpolation.exists_mem_timeCell hinf ht
  let z (t : ℝ) : E := if ht : 0 ≤ t then
    u (hc t ht).choose + (t - θ (hc t ht).choose) • v (hc t ht).choose else u 0
  refine ⟨z, fun n t ht ↦ ?_⟩
  have ht₀ := hθ₀.symm.le.trans ((hθ.monotone (Nat.zero_le n)).trans ht.1)
  let k := (hc t ht₀).choose
  have hk : t ∈ Ico (θ k) (θ (k + 1)) := (hc t ht₀).choose_spec
  have hn : n ≤ k := by
    by_contra! h
    exact (not_lt_of_ge ((hθ.monotone (Nat.succ_le_of_lt h)).trans ht.1)) hk.2
  have hkn : k ≤ n + 1 := hθ.le_iff_le.mp (hk.1.trans ht.2)
  change z t = u n + (t - θ n) • v n
  have hz : z t = u k + (t - θ k) • v k := dite_eq_left ht₀
  rcases Nat.eq_or_lt_of_le hn with h | h
  · rw [hz, h]
  · have heq : k = n + 1 := le_antisymm hkn (Nat.succ_le_of_lt h)
    have ht' : t = θ (n + 1) := by
      rw [heq] at hk
      exact le_antisymm ht.2 hk.1
    rw [hz, heq, ht', sub_self, zero_smul, add_zero, hu]
    rw [show θ (n + 1) = θ n + η n from stochasticApproximationTime_succ η n]
    congr 2
    ring

/-- Construct the affine position path and noise primitive from the selected
drift recursion. The closed-cell formulas agree at the grid nodes. -/
theorem exists_isSelectedDriftInterpolation
    (hη : ∀ n, 0 < η n) (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (hu : ∀ n, u (n + 1) = u n - η n • (a n + ξ n)) :
    ∃ x w : ℝ → E, IsSelectedDriftInterpolation η a ξ u x w := by
  obtain ⟨x, hx⟩ := exists_affine_on_timeCells hη hinf u (fun n ↦ -(a n + ξ n))
    (fun n ↦ by simpa only [smul_neg, ← sub_eq_add_neg] using hu n)
  obtain ⟨w, hw⟩ := exists_affine_on_timeCells hη hinf
    (fun n ↦ ∑ j ∈ range n, η j • ξ j) ξ (fun n ↦ sum_range_succ _ _)
  exact ⟨x, w, ⟨fun n t ht ↦ by simpa only [smul_neg, ← sub_eq_add_neg] using hx n t ht, hw⟩⟩

private theorem timeCell_nondegenerate (hη : ∀ n, 0 ≤ η n) (n : ℕ) :
    stochasticApproximationTime η n ≤ stochasticApproximationTime η (n + 1) := by
  rw [stochasticApproximationTime_succ]
  exact le_add_of_nonneg_right (hη n)

/-- At the grid nodes the position is exactly the recursion's iterate. -/
theorem IsSelectedDriftInterpolation.position_at_node
    (h : IsSelectedDriftInterpolation η a ξ u x w) (hη : ∀ n, 0 ≤ η n) (n : ℕ) :
    x (stochasticApproximationTime η n) = u n := by
  simpa only [sub_self, zero_smul, sub_zero] using
    h.position n _ ⟨le_rfl, timeCell_nondegenerate hη n⟩

/-- A convex constraint on the iterates holds along every interpolated segment. -/
theorem IsSelectedDriftInterpolation.mapsTo_Ici
    (h : IsSelectedDriftInterpolation η a ξ u x w) (hη : ∀ n, 0 < η n)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    {K : Set E} (hK : Convex ℝ K) (hu : ∀ n, u n ∈ K) : MapsTo x (Ici 0) K := by
  intro t ht
  let θ := stochasticApproximationTime η
  obtain ⟨n, hn⟩ := IsStochasticApproximationInterpolation.exists_mem_timeCell hinf ht
  have hnt : t ∈ Icc (θ n) (θ (n + 1)) := Ico_subset_Icc_self hn
  let r := (t - θ n) / η n
  have hθ : θ (n + 1) = θ n + η n := stochasticApproximationTime_succ η n
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hnt.1) (hη n).le
  have hr1 : r ≤ 1 := (div_le_one (hη n)).mpr (by have := hnt.2; linarith only [this, hθ])
  have hrec : u (n + 1) = u n - η n • (a n + ξ n) := by
    have hh := h.position n (θ (n + 1))
      ⟨timeCell_nondegenerate (fun k ↦ (hη k).le) n, le_rfl⟩
    rw [h.position_at_node (fun k ↦ (hη k).le), hθ, add_sub_cancel_left] at hh
    exact hh
  have heq : x t = (1 - r) • u n + r • u (n + 1) := by
    have hrη : r * η n = t - θ n := div_mul_cancel₀ _ (hη n).ne'
    rw [h.position n _ hnt, hrec, smul_sub, smul_smul, hrη, ← add_sub_assoc,
      ← add_smul, sub_add_cancel, one_smul]
  rw [heq]
  exact hK (hu n) (hu (n + 1)) (sub_nonneg.mpr hr1) hr (sub_add_cancel _ _)

end OptimizationDynamics
