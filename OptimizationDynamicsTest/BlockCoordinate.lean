/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.Cluster
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Constructed coordinate minima and an oscillating tie path

The coupled quadratic constructs its own path and critical limit. Its first update is
identified from the actual slice minima. A smooth two-well objective with a compact
initial sublevel admits an actual oscillating path with constant energy and no limit.
-/

noncomputable section

open Filter Set Topology
open OptimizationDynamics

namespace OptimizationDynamicsTest.BlockCoordinate

private def Q (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2
private def D (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2 * p.1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * p.2 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma Q_derivative (p : ℝ × ℝ) : HasFDerivAt Q (D p) p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  convert! ((hx.pow 2).sub (hx.mul hy)).add (hy.pow 2) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [D]
  ring

private lemma Q_diff : Differentiable ℝ Q := fun p ↦ (Q_derivative p).differentiableAt

private lemma fst_min_eq {y u : ℝ} (hu : IsMinOn (fun r ↦ Q (r, y)) univ u) : u = y / 2 := by
  have hh := hu (mem_univ (y / 2))
  change Q (u, y) ≤ Q (y / 2, y) at hh
  have hsq : (u - y / 2) ^ 2 ≤ 0 := by dsimp only [Q] at hh; nlinarith only [hh]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma snd_min_eq {x v : ℝ} (hv : IsMinOn (fun r ↦ Q (x, r)) univ v) : v = x / 2 := by
  apply fst_min_eq
  have heq : (fun r ↦ Q (r, x)) = (fun r ↦ Q (x, r)) := by funext r; dsimp [Q]; ring
  rw [heq]
  exact hv

private lemma unique_first (y u v : ℝ)
    (hu : IsMinOn (fun r ↦ Q (r, y)) univ u) (hv : IsMinOn (fun r ↦ Q (r, y)) univ v) :
    u = v := (fst_min_eq hu).trans (fst_min_eq hv).symm

private lemma critical_zero {p : ℝ × ℝ} (hp : fderiv ℝ Q p = 0) : p = 0 := by
  rw [(Q_derivative p).fderiv] at hp
  have hx := congrArg (fun ξ : (ℝ × ℝ) →L[ℝ] ℝ ↦ ξ (1, 0)) hp
  have hy := congrArg (fun ξ : (ℝ × ℝ) →L[ℝ] ℝ ↦ ξ (0, 1)) hp
  simp [D] at hx hy
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

private lemma compact_initial : IsCompact {p | Q p ≤ Q (0, 2)} := by
  have hK : IsCompact {p : ℝ × ℝ | Q p ≤ 4} := by
    apply (isCompact_closedBall (0 : ℝ × ℝ) 3).of_isClosed_subset
      (isClosed_le Q_diff.continuous continuous_const)
    intro p hp
    change Q p ≤ 4 at hp
    have hx : |p.1| ≤ 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
      rw [sq_abs]
      dsimp only [Q] at hp
      nlinarith only [hp, sq_nonneg (p.1 - p.2), sq_nonneg p.2])
    have hy : |p.2| ≤ 3 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
      rw [sq_abs]
      dsimp only [Q] at hp
      nlinarith only [hp, sq_nonneg (p.1 - p.2), sq_nonneg p.1])
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hx hy
  simpa only [Q, zero_pow two_ne_zero, zero_mul, zero_sub, neg_zero, zero_add, add_zero,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using hK

-- No block minima or path are supplied; the constructed first pair uses the new first block.
example : ∃ x : ℕ → ℝ × ℝ, x 0 = (0, 2) ∧ x 1 = (1, 1 / 2) ∧
    ∀ n, IsBlockCoordinateUpdate Q (x n) (x (n + 1)) := by
  obtain ⟨x, hx, hd⟩ := blockCoordinate_trajectory_exists (0, 2)
    Q_diff.continuous.lowerSemicontinuous compact_initial
  have hu := (hd 0).1
  rw [hx] at hu
  have h₁ : (x 1).1 = 1 := by simpa using fst_min_eq hu.1
  have h₂ : (x 1).2 = 1 / 2 := by simpa only [h₁] using snd_min_eq hu.2
  exact ⟨x, hx, Prod.ext h₁ h₂, fun n ↦ (hd n).1⟩

-- The critical point and convergent path are constructed before identifying the point as zero.
example : ∃ x : ℕ → ℝ × ℝ, x 0 = (0, 2) ∧
    (∀ n, IsBlockCoordinateUpdate Q (x n) (x (n + 1))) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨x, hx, hu, p, _, hlim, hp⟩ := blockCoordinate_trajectory_tendsto_of_unique_critical
    (0, 2) Q_diff compact_initial unique_first
    (fun p _ q _ hp hq ↦ (critical_zero hp).trans (critical_zero hq).symm)
  exact ⟨x, hx, hu, critical_zero hp ▸ hlim⟩

private def W (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2
private def oscillating (n : ℕ) : ℝ × ℝ := ((-1) ^ n, 0)

private lemma oscillating_sq (n : ℕ) : (oscillating n).1 ^ 2 = 1 := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [oscillating, h]

private lemma W_zero (n : ℕ) : W (oscillating n) = 0 := by
  dsimp only [W]
  rw [oscillating_sq]
  norm_num [oscillating]

private lemma W_nonneg (p : ℝ × ℝ) : 0 ≤ W p := add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma oscillating_update (n : ℕ) :
    IsBlockCoordinateUpdate W (oscillating n) (oscillating (n + 1)) := by
  constructor
  · intro u _
    change W (oscillating (n + 1)) ≤ W (u, 0)
    rw [W_zero]
    exact W_nonneg _
  · intro v _
    change W (oscillating (n + 1)) ≤ W ((oscillating (n + 1)).1, v)
    rw [W_zero]
    exact W_nonneg _

private lemma compact_W_zero : IsCompact {p : ℝ × ℝ | W p ≤ 0} := by
  have heq : {p : ℝ × ℝ | W p ≤ 0} = ({(-1, 0), (1, 0)} : Set (ℝ × ℝ)) := by
    ext p
    constructor
    · intro hp
      change (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2 ≤ 0 at hp
      have hy : p.2 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hp, sq_nonneg (p.1 ^ 2 - 1)])
      have hxx : p.1 ^ 2 - 1 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hp, sq_nonneg p.2])
      have hf : (p.1 + 1) * (p.1 - 1) = 0 := by nlinarith only [hxx]
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases mul_eq_zero.mp hf with hn | hp
      · exact Or.inl (Prod.ext (by dsimp; linarith only [hn]) hy)
      · exact Or.inr (Prod.ext (by dsimp; linarith only [hp]) hy)
    · intro hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> norm_num [W]
  rw [heq]
  exact isCompact_singleton.insert (-1, 0)

-- Compact initial sublevels and constant, hence monotone, energy do not force path convergence.
example : IsCompact {p | W p ≤ W (oscillating 0)} ∧
    (∀ n, IsBlockCoordinateUpdate W (oscillating n) (oscillating (n + 1))) ∧
    (∀ n, W (oscillating n) = 0) ∧ ¬ ∃ p, Tendsto oscillating atTop (𝓝 p) := by
  refine ⟨by rw [W_zero]; exact compact_W_zero, oscillating_update, W_zero, ?_⟩
  rintro ⟨p, hp⟩
  have he : StrictMono (fun n : ℕ ↦ 2 * n) := by
    intro a b hab
    change 2 * a < 2 * b
    omega
  have ho : StrictMono (fun n : ℕ ↦ 2 * n + 1) := by
    intro a b hab
    change 2 * a + 1 < 2 * b + 1
    omega
  have hE : Tendsto (fun n ↦ oscillating (2 * n)) atTop (𝓝 p) := hp.comp he.tendsto_atTop
  have hO : Tendsto (fun n ↦ oscillating (2 * n + 1)) atTop (𝓝 p) := hp.comp ho.tendsto_atTop
  have heq : (fun n : ℕ ↦ oscillating (2 * n)) = (fun _ ↦ ((1, 0) : ℝ × ℝ)) := by
    funext n
    simp [oscillating, pow_mul]
  have hoq : (fun n : ℕ ↦ oscillating (2 * n + 1)) = (fun _ ↦ ((-1, 0) : ℝ × ℝ)) := by
    funext n
    simp [oscillating, pow_mul, pow_add]
  rw [heq] at hE
  rw [hoq] at hO
  have hp₁ : p = (1, 0) := tendsto_nhds_unique hE tendsto_const_nhds
  have hp₂ : p = (-1, 0) := tendsto_nhds_unique hO tendsto_const_nhds
  have hh := congrArg Prod.fst (hp₁.symm.trans hp₂)
  norm_num at hh

end OptimizationDynamicsTest.BlockCoordinate
