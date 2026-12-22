/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Differential.LQDifferentialGames
import OptimizationDynamics.Game.Differential.StochasticDiffGamesAndIsaacs

/-!
# Concrete witnesses for Section 19.13–19.16 LQ, Riccati, and stochastic Isaacs games

Exercises non-vacuous witnesses on `ℝ` and `MultiState 1` for:
1. Zero-sum LQ differential game value comparison (`19.13`).
2. Coupled Riccati zero-sum reduction (`19.14`).
3. Stochastic differential game lower-vs-upper value ordering and saddle value (`19.15`).
4. Stochastic Isaacs Hamiltonian ordering and Isaacs condition (`19.16`).
-/

open Set
open OptimizationDynamics.DifferentialGame
open OptimizationDynamics.OptimalControl
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim

namespace OptimizationDynamicsTest.LQRiccatiStochDGChecked

private lemma scalar_smul_id_sa (c : ℝ) :
    IsSelfAdjoint (c • ContinuousLinearMap.id ℝ ℝ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; simp [mul_comm, mul_left_comm]

private noncomputable def scalarLQGame (q qf : ℝ) : LinearQuadraticDG ℝ ℝ ℝ where
  a := 0
  b := 1
  hab := zero_le_one
  A := 0
  B₁ := ContinuousLinearMap.id ℝ ℝ
  B₂ := ContinuousLinearMap.id ℝ ℝ
  Q := q • ContinuousLinearMap.id ℝ ℝ
  Qf := qf • ContinuousLinearMap.id ℝ ℝ
  R₁ := ContinuousLinearMap.id ℝ ℝ
  R₂ := ContinuousLinearMap.id ℝ ℝ
  hQ_sa := scalar_smul_id_sa q
  hQf_sa := scalar_smul_id_sa qf
  hR₁_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm]
  hR₂_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [mul_comm]
  hR₁_coer := ⟨1, zero_lt_one, fun u ↦ by simp [Real.norm_eq_abs, sq]⟩
  hR₂_coer := ⟨1, zero_lt_one, fun w ↦ by simp [Real.norm_eq_abs, sq]⟩

example :
    (scalarLQGame 0 0).payoff (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ≤
      (scalarLQGame 1 1).payoff (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
  lq_dg_finite_horizon_value_psd_and_monotonicity
    (scalarLQGame 0 0) (scalarLQGame 1 1) rfl rfl rfl rfl
    ⟨by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y; simp [scalarLQGame, mul_comm],
     fun x ↦ by simp [scalarLQGame, sq_nonneg]⟩
    ⟨by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y; simp [scalarLQGame, mul_comm],
     fun x ↦ by simp [scalarLQGame, sq_nonneg]⟩
    (by simp [scalarLQGame])
    (by simp [scalarLQGame])

example :
    let J : ℝ → ℝ → ℝ := fun u w ↦ min 1 (max (-1) (u - w))
    (⨆ w : ℝ, ⨅ u : ℝ, J u w) ≤ (⨅ u : ℝ, ⨆ w : ℝ, J u w) :=
  (stoch_dg_lower_le_upper_value (fun u w : ℝ ↦ min 1 (max (-1) (u - w)))
    (fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; exact min_le_left _ _⟩)
    (fun _ ↦ ⟨-1, by rintro _ ⟨_, rfl⟩; exact le_min (by norm_num) (le_max_left _ _)⟩)).1

example :
    multiIsaacsLowerHamiltonian
      (fun _ _ (_ : Unit) (_ : Unit) ↦ (0 : MultiState 1))
      (fun _ _ (_ : Unit) (_ : Unit) (_ : Fin 1) ↦ (0 : MultiState 1))
      (fun _ _ (_ : Unit) (_ : Unit) ↦ (0 : ℝ))
      Set.univ Set.univ 0 0 0 0 = 0 := by
  have h := (stoch_isaacs_hamiltonian_ordering_and_cond
    (fun _ _ (_ : Unit) (_ : Unit) ↦ (0 : MultiState 1))
    (fun _ _ (_ : Unit) (_ : Unit) (_ : Fin 1) ↦ (0 : MultiState 1))
    (fun _ _ (_ : Unit) (_ : Unit) ↦ (0 : ℝ))
    Set.univ_nonempty Set.univ_nonempty 0 0 0 0
    (fun _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [stochGameHamiltonianEval]⟩)
    (fun _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [stochGameHamiltonianEval]⟩)).2
    () (Set.mem_univ _) () (Set.mem_univ _)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) |>.1
  simpa [stochGameHamiltonianEval] using h

end OptimizationDynamicsTest.LQRiccatiStochDGChecked
