/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The three-block tie-cycle witness is adapted from
PaperLib/Optimization/FirstOrder/BlockGaussSeidel/MultiBlock.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: shared cyclic dynamics and canonical trajectory limit set.
-/

import OptimizationDynamics.Convergence.BlockCoordinate.CyclicCluster
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Constructed finite cyclic updates, nonsmooth stationarity, and a sharp tie cycle -/

noncomputable section

open Filter Set Topology OptimizationDynamics

namespace OptimizationDynamicsTest.CyclicBlockCoordinate

private def Q (p : Fin 3 → ℝ) : ℝ :=
  (p 0 - p 1 / 2) ^ 2 + (p 1 - p 2 / 2) ^ 2 + (p 2 - 1 / 2) ^ 2

private def M (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 1 / 2, (2 / 5) * (p 0 + p 2), (2 / 5) * (p 1 + 1)]

private lemma Q_cont : Continuous Q := by unfold Q; fun_prop

private lemma compact_Q :
    IsCompact {p : Fin 3 → ℝ | Q p ≤ Q (fun _ ↦ 1)} := by
  apply (isCompact_closedBall (0 : Fin 3 → ℝ) 3).of_isClosed_subset
    (isClosed_le Q_cont continuous_const)
  intro p hp
  change Q p ≤ Q (fun _ ↦ 1) at hp
  norm_num [Q] at hp
  have h₀ : |p 0 - p 1 / 2| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 1 - p 2 / 2), sq_nonneg (p 2 - 1 / 2)])
  have h₁ : |p 1 - p 2 / 2| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 0 - p 1 / 2), sq_nonneg (p 2 - 1 / 2)])
  have h₂ : |p 2 - 1 / 2| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 0 - p 1 / 2), sq_nonneg (p 1 - p 2 / 2)])
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · change -3 ≤ p 0 ∧ p 0 ≤ 3
    constructor <;> linarith [(abs_le.mp h₀).1, (abs_le.mp h₀).2, (abs_le.mp h₁).1,
      (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]
  · change -3 ≤ p 1 ∧ p 1 ≤ 3
    constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2]
  · change -3 ≤ p 2 ∧ p 2 ≤ 3
    constructor <;> linarith [(abs_le.mp h₂).1, (abs_le.mp h₂).2]

private lemma Q_min_eq {p : Fin 3 → ℝ} {i : Fin 3} {u : ℝ}
    (hu : IsMinOn (fun y ↦ (Q (Function.update p i y) : EReal)) univ u) :
    u = M p i := by
  have hh := hu (mem_univ (M p i))
  change (Q (Function.update p i u) : EReal) ≤ Q (Function.update p i (M p i)) at hh
  rw [EReal.coe_le_coe_iff] at hh
  have hsq : (u - M p i) ^ 2 ≤ 0 := by
    fin_cases i <;> simp [Q, M, Function.update] at hh ⊢ <;> nlinarith only [hh]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

-- The full path is constructed. The first sweep uses each newly updated earlier coordinate.
example :
    ∃ x : ℕ → Fin 3 → ℝ, x 0 = (fun _ ↦ 1) ∧
      IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun p ↦ (Q p : EReal)) x ∧
      x 1 = ![1 / 2, 3 / 5, 16 / 25] := by
  obtain ⟨x, hx, hseq, _⟩ := cyclicBlockCoordinate_trajectory_exists
    (X := fun _ : Fin 3 ↦ univ) (Φ := fun p ↦ (Q p : EReal)) (fun _ ↦ 1)
    (by simp) (continuous_coe_real_ereal.comp Q_cont).lowerSemicontinuous
    (by simpa using compact_Q)
  have h₀ := Q_min_eq (hseq.isMinOn_step 0 0)
  have h₁ := Q_min_eq (hseq.isMinOn_step 0 1)
  have h₂ := Q_min_eq (hseq.isMinOn_step 0 2)
  norm_num [cyclicBlockPrefix, M, hx] at h₀
  norm_num [cyclicBlockPrefix, M, hx, h₀] at h₁
  norm_num [cyclicBlockPrefix, M, hx, h₁] at h₂
  refine ⟨x, hx, hseq, ?_⟩
  ext i
  fin_cases i <;> simp [h₀, h₁, h₂]

private def H (p : Fin 3 → ℝ) : ℝ := -p 0 * p 1 * (1 - p 2)
private def A : Fin 3 → ℝ := ![1, 0, 0]
private def B : Fin 3 → ℝ := ![0, 0, 1]
private def box : Fin 3 → Set ℝ := fun _ ↦ Icc (-1) 1
private def cycle (n : ℕ) : Fin 3 → ℝ := if n % 2 = 0 then A else B

private lemma cycle_seq :
    IsCyclicBlockCoordinateSequence box (fun p ↦ (H p : EReal)) cycle := by
  have hA : A ∈ pi univ box := by
    intro i _
    fin_cases i <;> norm_num [A, box]
  have hB : B ∈ pi univ box := by
    intro i _
    fin_cases i <;> norm_num [B, box]
  refine ⟨by simpa [cycle] using hA, fun n ↦ ?_, fun n i ↦ ?_⟩
  · unfold cycle
    split <;> assumption
  · rw [isMinOn_iff]
    intro v _
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      fin_cases i <;> simp [H, cycle, hn, hn1, A, B, cyclicBlockPrefix, Function.update]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      fin_cases i <;> simp [H, cycle, hn, hn1, A, B, cyclicBlockPrefix, Function.update]

-- Compact containment and exact cyclic minimization do not force coordinatewise optimal limits.
example :
    IsCyclicBlockCoordinateSequence box (fun p ↦ (H p : EReal)) cycle ∧
      (∀ n, cycle n ∈ ({A, B} : Set (Fin 3 → ℝ))) ∧
      IsCompact ({A, B} : Set (Fin 3 → ℝ)) ∧
      A ∈ trajectoryLimitSet atTop cycle ∧
      ¬ IsMinOn (fun u ↦ (H (Function.update A 1 u) : EReal)) (box 1) (A 1) := by
  refine ⟨cycle_seq, fun n ↦ ?_, isCompact_singleton.insert A, ?_, ?_⟩
  · unfold cycle
    split <;> simp
  · rw [mem_trajectoryLimitSet, mapClusterPt_iff_frequently]
    intro s hs
    exact frequently_atTop.mpr fun N ↦
      ⟨2 * N, by omega, by simpa [cycle] using mem_of_mem_nhds hs⟩
  · intro hmin
    have hle := hmin (show (1 : ℝ) ∈ box 1 from ⟨by norm_num, by norm_num⟩)
    norm_num [H, A, Function.update] at hle


private def S : Set ℝ := {0, 1}
private def penalty : ℝ → EReal := Sᶜ.indicator (fun _ ↦ ⊤)
private def F (p : Fin 2 → ℝ) : ℝ := (p 0 - p 1) ^ 2
private def Φ (p : Fin 2 → ℝ) : EReal := (F p : EReal) + ∑ i, penalty (p i)

private lemma penalty_bot (r : ℝ) : penalty r ≠ ⊥ := by
  classical
  by_cases hr : r ∈ S <;> simp [penalty, hr]

private lemma penalty_lsc : LowerSemicontinuous penalty :=
  (show IsCompact S from isCompact_singleton.insert (0 : ℝ)).isClosed.isOpen_compl
    |>.lowerSemicontinuous_indicator (le_top : (0 : EReal) ≤ ⊤)

private lemma compact_discrete :
    IsCompact {p : Fin 2 → ℝ | p ∈ pi univ (fun _ ↦ S) ∧ Φ p ≤ Φ ![0, 1]} := by
  have heq : {p : Fin 2 → ℝ | p ∈ pi univ (fun _ ↦ S) ∧ Φ p ≤ Φ ![0, 1]} =
      pi univ (fun _ ↦ S) := by
    ext p
    constructor
    · exact fun hp ↦ hp.1
    · intro hp
      refine ⟨hp, ?_⟩
      have h₀ := hp 0 (mem_univ _)
      have h₁ := hp 1 (mem_univ _)
      simp only [S, mem_insert_iff, mem_singleton_iff] at h₀ h₁
      rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
        norm_num [Φ, F, penalty, S, Fin.sum_univ_two, h₀, h₁]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_singleton.insert (0 : ℝ)

-- The actual effective domain is disconnected and the penalties are not continuous.
example : Φ ![1 / 2, 1 / 2] = ⊤ ∧ Φ ![0, 0] = 0 ∧ Φ ![1, 1] = 0 := by
  norm_num [Φ, F, penalty, S, Fin.sum_univ_two]

-- No block uniqueness, path, subgradient or cluster is supplied.
example :
    ∃ x : ℕ → Fin 2 → ℝ, x 0 = ![0, 1] ∧
      IsCyclicBlockCoordinateSequence (fun _ ↦ S) Φ x ∧
      x 1 = ![1, 1] ∧ (trajectoryLimitSet atTop x).Nonempty ∧
      ∀ p ∈ trajectoryLimitSet atTop x,
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff
          (fun z ↦ Φ z + (pi univ (fun _ : Fin 2 ↦ S))ᶜ.indicator
            (fun _ ↦ (⊤ : EReal)) z) p := by
  obtain ⟨x, hx, hseq, _, hne, _, hstat⟩ :=
    twoBlockCoordinate_stationary_trajectory_exists
      (X := fun _ : Fin 2 ↦ S)
      (fun _ ↦ (show IsCompact S from isCompact_singleton.insert (0 : ℝ)).isClosed)
      (f := F) (by unfold F; fun_prop) (g := fun _ ↦ penalty)
      (fun _ ↦ penalty_bot) (fun _ ↦ penalty_lsc) ![0, 1]
      (by intro i _; fin_cases i <;> simp [S])
      (by simpa [F, penalty, S, Fin.sum_univ_two] using EReal.coe_lt_top 1) compact_discrete
  have hS₀ := hseq.mem_coord 1 0
  have hS₁ := hseq.mem_coord 1 1
  simp only [S, mem_insert_iff, mem_singleton_iff] at hS₀ hS₁
  have hh₀ := hseq.isMinOn_step 0 0 (show (1 : ℝ) ∈ S from by simp [S])
  change Φ (Function.update (cyclicBlockPrefix (x 0) (x 1) 0) 0 (x 1 0)) ≤
    Φ (Function.update (cyclicBlockPrefix (x 0) (x 1) 0) 0 1) at hh₀
  have h₀ : x 1 0 = 1 := by
    rcases hS₀ with h | h
    · norm_num [Φ, F, penalty, S, Fin.sum_univ_two, Function.update,
        cyclicBlockPrefix, hx, h] at hh₀
      have hh : (1 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp hh₀
      linarith
    · exact h
  have hh₁ := hseq.isMinOn_step 0 1 (show (1 : ℝ) ∈ S from by simp [S])
  change Φ (Function.update (cyclicBlockPrefix (x 0) (x 1) 1) 1 (x 1 1)) ≤
    Φ (Function.update (cyclicBlockPrefix (x 0) (x 1) 1) 1 1) at hh₁
  have h₁ : x 1 1 = 1 := by
    rcases hS₁ with h | h
    · norm_num [Φ, F, penalty, S, Fin.sum_univ_two, Function.update,
        cyclicBlockPrefix, hx, h₀, h] at hh₁
      have hh : (1 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp hh₁
      linarith
    · exact h
  refine ⟨x, hx, hseq, ?_, hne, fun p hp ↦ (hstat p hp).2.1⟩
  ext i
  fin_cases i <;> simp [h₀, h₁]


end OptimizationDynamicsTest.CyclicBlockCoordinate
