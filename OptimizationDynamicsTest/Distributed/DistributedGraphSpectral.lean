/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Distributed.CommunicationGraph

/-!
# Tests for Distributed Communication Graph Spectral Theory (`21.01`, `21.02`)

Concrete checks instantiating Metropolis weights, Laplacian mixing matrices, algebraic
connectivity, Rayleigh quotient bounds, and spectral mixing gaps on `K_2` and `K_3`.
-/

namespace OptimizationDynamicsTest.DistributedGraphSpectral

open OptimizationDynamics OptimizationDynamics.Distributed Matrix

noncomputable section

/-- Complete graph `K_2` is connected. -/
example : (⊤ : SimpleGraph (Fin 2)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (by simp [huv])

/-- Complete graph `K_3` is connected. -/
example : (⊤ : SimpleGraph (Fin 3)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (by simp [huv])

/-- Metropolis weights on `K_2` are doubly stochastic and equal to `1 / 2` everywhere. -/
example : IsDoublyStochastic (metropolisWeights (⊤ : SimpleGraph (Fin 2))) :=
  metropolisWeights_isDoublyStochastic (⊤ : SimpleGraph (Fin 2))

example (i j : Fin 2) : metropolisWeights (⊤ : SimpleGraph (Fin 2)) i j = 1 / 2 := by
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  have h0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have h1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  fin_cases i <;> fin_cases j <;>
    simp [metropolisWeights, hdeg, h0, h1] <;>
    norm_num

/-- Laplacian mixing matrix on `K_2` with `α = 1 / 2` is doubly stochastic. -/
example : IsDoublyStochastic (laplacianMixingMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2)) := by
  refine laplacianMixingMatrix_isDoublyStochastic (⊤ : SimpleGraph (Fin 2)) (by norm_num) ?_
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  intro v
  simp [hdeg]
  norm_num

/-- Algebraic connectivity of `K_2` is strictly positive, and Laplacian Rayleigh quotient bound
holds on zero-sum vectors. -/
example : 0 < algebraicConnectivity (⊤ : SimpleGraph (Fin 2)) := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  exact (algebraic_connectivity_pos_iff_connected (⊤ : SimpleGraph (Fin 2)) (by decide)).mpr hconn

example (y : Fin 2 → ℝ) (hy : ∑ i : Fin 2, y i = 0) :
    algebraicConnectivity (⊤ : SimpleGraph (Fin 2)) * ∑ i : Fin 2, y i ^ 2 ≤
      y ⬝ᵥ ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ y) :=
  laplacian_rayleigh_quotient_lower_bound (⊤ : SimpleGraph (Fin 2)) hy

/-- Lazy Metropolis matrix `W_lazy = (3/4, 1/4; 1/4, 3/4)` has spectral mixing gap `ρ = 1 / 2`. -/
example :
    HasSpectralMixingGap !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4] (1 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, fun y hy ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  · have hy1 : y 1 = -y 0 := by
      have hsum : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
      linarith
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy1]
    ring_nf
    linarith

end

end OptimizationDynamicsTest.DistributedGraphSpectral
