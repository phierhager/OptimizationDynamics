/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.CyclicConvex
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Convex cycles with tied slices and a constructed unique-minimum limit -/

noncomputable section

open Filter Set Topology OptimizationDynamics

namespace OptimizationDynamicsTest.CyclicConvex

private lemma sq_convex : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) :=
  ((by decide : Even (2 : ℕ)).strictConvexOn_pow (by decide)).convexOn

private def Q (p : Fin 4 → ℝ) : ℝ := (p 1 + p 2) ^ 2 + (p 3) ^ 2
private def box : Fin 4 → Set ℝ := fun _ ↦ Icc (-1) 1
private def L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2

private lemma Q_convex : ConvexOn ℝ univ Q := by
  have h₁ := sq_convex.comp_linearMap L.toLinearMap
  have h₂ := sq_convex.comp_linearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).toLinearMap
  simpa [Q, L, Function.comp_def] using! h₁.add h₂

private lemma Q_diff : Differentiable ℝ Q := by unfold Q; fun_prop

private lemma compact_Q :
    IsCompact {z | z ∈ pi univ box ∧ Q z ≤ Q (fun _ ↦ 1)} := by
  change IsCompact ((pi univ box) ∩ {z | Q z ≤ Q (fun _ ↦ 1)})
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le Q_diff.continuous continuous_const)

-- The first slice has distinct minima, so slice uniqueness cannot be supplied.
example :
    IsMinOn (fun u ↦ Q (Function.update (fun _ ↦ 1) 0 u)) (box 0) 0 ∧
      IsMinOn (fun u ↦ Q (Function.update (fun _ ↦ 1) 0 u)) (box 0) 1 ∧
      (0 : ℝ) ≠ 1 := by
  refine ⟨fun u _ ↦ ?_, fun u _ ↦ ?_, by norm_num⟩ <;> simp [Q, Function.update]

-- The path, nonempty global-minimum cluster set, and optimal objective limit are constructed.
example :
    ∃ x : ℕ → Fin 4 → ℝ, x 0 = (fun _ ↦ 1) ∧
      IsCyclicBlockCoordinateSequence box (fun z ↦ (Q z : EReal)) x ∧
      (trajectoryLimitSet atTop x).Nonempty ∧
      ∀ p ∈ trajectoryLimitSet atTop x, p 1 + p 2 = 0 ∧ p 3 = 0 ∧
        Tendsto (fun n ↦ Q (x n)) atTop (𝓝 0) := by
  obtain ⟨x, hx, hseq, _, hne, _, hstat⟩ :=
    cyclicBlockCoordinate_minimizing_trajectory_exists
      (X := box) (fun _ ↦ convex_Icc _ _) Q_convex Q_diff (fun _ ↦ 1)
      (by intro i _; norm_num [box]) compact_Q
  refine ⟨x, hx, hseq, hne, fun p hp ↦ ?_⟩
  obtain ⟨_, hmin, hcost⟩ := hstat p hp
  have hle := hmin (show (0 : Fin 4 → ℝ) ∈ pi univ box from by
    intro i _; norm_num [box])
  change Q p ≤ Q 0 at hle
  norm_num [Q] at hle
  have hsum : p 1 + p 2 = 0 := by nlinarith only [hle, sq_nonneg (p 3)]
  have hlast : p 3 = 0 := by nlinarith only [hle, sq_nonneg (p 1 + p 2)]
  refine ⟨hsum, hlast, ?_⟩
  simpa only [Q, hsum, hlast, zero_pow (by decide : 2 ≠ 0), add_zero] using hcost

private def P (p : Fin 1 → ℝ) : ℝ := (p 0) ^ 2
private lemma P_diff : Differentiable ℝ P := by unfold P; fun_prop

private lemma P_convex : ConvexOn ℝ univ P := by
  simpa [P, Function.comp_def] using! sq_convex.comp_linearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).toLinearMap

private lemma compact_P : IsCompact
    {z : Fin 1 → ℝ | z ∈ pi univ (fun _ ↦ univ) ∧ P z ≤ P (fun _ ↦ 1)} := by
  have hc : IsCompact {z : Fin 1 → ℝ | P z ≤ 1} := by
    apply (isCompact_closedBall (0 : Fin 1 → ℝ) 1).of_isClosed_subset
      (isClosed_le P_diff.continuous continuous_const)
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    change P z ≤ 1 at hz
    simpa only [P, one_pow] using hz
  simpa [P] using hc

private lemma P_min_zero {p : Fin 1 → ℝ} (hp : IsMinOn P (pi univ (fun _ ↦ univ)) p) :
    p = 0 := by
  have hh := hp (show (0 : Fin 1 → ℝ) ∈ pi univ (fun _ ↦ univ) from by simp)
  change P p ≤ P 0 at hh
  norm_num [P] at hh
  have h₀ : p 0 = 0 := by nlinarith only [hh]
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  exact h₀

-- The coordinate constraint is the whole unbounded real line; only the initial level is compact.
example :
    ∃ x : ℕ → Fin 1 → ℝ, x 0 = (fun _ ↦ 1) ∧
      IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun z ↦ (P z : EReal)) x ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto (fun n ↦ P (x n)) atTop (𝓝 0) := by
  obtain ⟨x, hx, hseq, p, _, hmin, hlim, hcost⟩ :=
    cyclicBlockCoordinate_trajectory_tendsto_of_unique_minimizer
      (X := fun _ : Fin 1 ↦ univ) (fun _ ↦ convex_univ) P_convex P_diff
      (fun _ ↦ 1) (by simp) compact_P
      (fun p _ q _ hp hq ↦ (P_min_zero hp).trans (P_min_zero hq).symm)
  have hp := P_min_zero hmin
  refine ⟨x, hx, hseq, ?_, ?_⟩
  · simpa only [hp] using hlim
  · simpa only [hp, P, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)] using hcost

end OptimizationDynamicsTest.CyclicConvex
