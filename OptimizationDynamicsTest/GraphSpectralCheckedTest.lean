/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Distributed.DirectedWeightBalanced
import OptimizationDynamics.Distributed.LaplacianCheeger
import OptimizationDynamics.Distributed.SignedHypergraphLaplacian
import OptimizationDynamics.Convergence.Distributed.RandomMarkovConsensus
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Verification tests for Section 21 (`21.01`, `21.02`, `21.03`)

Concrete non-vacuous instantiations of directed weight-balanced graphs, dynamic topology
reconfiguration, Cheeger inequalities, signed and hypergraph Laplacians, and random Markovian
switching consensus over real Hilbert spaces, plus `#print axioms` checks on all new
`@[main_result]` declarations.
-/

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamicsTest.GraphSpectralChecked

open OptimizationDynamics
open OptimizationDynamics.Distributed
open OptimizationDynamics.Convergence.Distributed

/-- Directed 3-cycle weight matrix (non-symmetric, weight-balanced: out-degree = in-degree = 1). -/
def dirCycle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if j = i + 1 then 1 else 0

theorem dirCycle3_not_symm : ¬ dirCycle3.IsSymm := by
  intro h
  have := h.apply 0 1
  simp [dirCycle3] at this

theorem dirCycle3_isWeightBalanced : IsWeightBalanced dirCycle3 := by
  refine ⟨fun i j ↦ by dsimp [dirCycle3]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  fin_cases i <;> (simp only [dirCycle3, Fin.sum_univ_three]; norm_num)

theorem dirCycle3_mirror_connected : (mirrorSymGraph dirCycle3).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by simp [mirrorSymGraph, dirCycle3])
  · exact SimpleGraph.Adj.reachable (by simp [mirrorSymGraph, dirCycle3])
  · exact SimpleGraph.Adj.reachable (by simp [mirrorSymGraph, dirCycle3])
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by simp [mirrorSymGraph, dirCycle3])
  · exact SimpleGraph.Adj.reachable (by simp [mirrorSymGraph, dirCycle3])
  · exact SimpleGraph.Adj.reachable (by simp [mirrorSymGraph, dirCycle3])
  · exact SimpleGraph.Reachable.refl 2

/-- Concrete signed unbalanced triangle (all edges weight `-1`): `signedLapMatrix` is strictly
positive definite. -/
def negTriangle : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = j then 0 else -1

theorem negTriangle_isSymm : negTriangle.IsSymm := by
  ext i j; simp [negTriangle, eq_comm]

theorem negTriangle_connected : (signedSupportGraph negTriangle negTriangle_isSymm).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by simp [signedSupportGraph, negTriangle])
  · exact SimpleGraph.Adj.reachable (by simp [signedSupportGraph, negTriangle])
  · exact SimpleGraph.Adj.reachable (by simp [signedSupportGraph, negTriangle])
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by simp [signedSupportGraph, negTriangle])
  · exact SimpleGraph.Adj.reachable (by simp [signedSupportGraph, negTriangle])
  · exact SimpleGraph.Adj.reachable (by simp [signedSupportGraph, negTriangle])
  · exact SimpleGraph.Reachable.refl 2

theorem negTriangle_not_balanced : ¬ IsStructurallyBalanced negTriangle := by
  rintro ⟨s, hs, hbal⟩
  have h01 := hbal 0 1 (by simp [negTriangle])
  have h12 := hbal 1 2 (by simp [negTriangle])
  have h02 := hbal 0 2 (by simp [negTriangle])
  simp only [negTriangle, (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (0 : Fin 3) ≠ 2), ↓reduceIte] at h01 h12 h02
  norm_num at h01 h12 h02
  have hprod : (s 0 * s 1) * (s 1 * s 2) * (s 0 * s 2) = -1 := by
    rw [h01, h12, h02]; norm_num
  have hsq (i : Fin 3) : s i ^ 2 = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hpos : (s 0 * s 1) * (s 1 * s 2) * (s 0 * s 2) = 1 := by
    calc
      (s 0 * s 1) * (s 1 * s 2) * (s 0 * s 2) = s 0 ^ 2 * s 1 ^ 2 * s 2 ^ 2 := by ring
      _ = 1 := by rw [hsq 0, hsq 1, hsq 2]; norm_num
  linarith

theorem negTriangle_posDef : (signedLapMatrix negTriangle).PosDef :=
  (signed_lap_matrix_pos_def_iff_not_balanced negTriangle_isSymm negTriangle_connected).mpr
    negTriangle_not_balanced

/-- Concrete 3-vertex connected hypergraph with a single 3-edge of weight `1`. -/
def singleHyperedge : Unit → Finset (Fin 3) := fun _ ↦ univ

theorem singleHyperedge_algConn_pos :
    0 < hypergraphAlgebraicConnectivity singleHyperedge (fun _ ↦ (1 : ℝ)) := by
  rw [hypergraph_algebraic_connectivity_pos_iff_connected singleHyperedge
    (fun _ ↦ by norm_num) (by decide : 1 < Fintype.card (Fin 3))]
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable ⟨huv, (), by norm_num, mem_univ u, mem_univ v⟩

/-- Complete graph `K_3` satisfies both Cheeger bounds `h(K_3)² / 2 ≤ λ₂(L_norm) ≤ 2 h(K_3)`. -/
theorem complete3_cheeger_sandwich :
    let G : SimpleGraph (Fin 3) := ⊤
    cheegerConstant G ^ 2 / 2 ≤ normAlgebraicConnectivity G ∧
      normAlgebraicConnectivity G ≤ 2 * cheegerConstant G := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hconn : G.Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ SimpleGraph.Reachable.refl u
      else SimpleGraph.Adj.reachable (show u ≠ v from h)⟩
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  exact ⟨cheeger_lower_bound G hconn hcard, cheeger_upper_bound G hconn hcard⟩

/-- Concrete 2-state Markov chain switching between the 2-agent identity matrix and the 2-agent
averaging matrix, acting on `EuclideanSpace ℝ (Fin 2)` (non-scalar Hilbert space). -/
noncomputable def avgMat2 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2

noncomputable def switchMat2 : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | false => 1
  | true => avgMat2

theorem switchMat2_doublyStochastic (b : Bool) : IsDoublyStochastic (switchMat2 b) := by
  cases b
  · refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [switchMat2]
    · fin_cases i <;> simp [switchMat2, one_apply]
    · fin_cases j <;> simp [switchMat2, one_apply]
  · refine ⟨⟨fun i j ↦ by simp [switchMat2, avgMat2],
      fun i ↦ by fin_cases i <;> simp [switchMat2, avgMat2]⟩,
      fun j ↦ by fin_cases j <;> simp [switchMat2, avgMat2]⟩

/-- Non-vacuous 2-state Markov switching consensus on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def markovKernel2 : Bool → PMF Bool :=
  fun _ ↦ ⟨fun _ ↦ (2 : ENNReal)⁻¹, by
    have hsum : ∑ _b : Bool, (2 : ENNReal)⁻¹ = 1 := by
      rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
    exact hsum ▸ hasSum_fintype (fun _ : Bool ↦ (2 : ENNReal)⁻¹)⟩

theorem markov2_almost_sure_consensus (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂markovChainMeasure (PMF.pure false) markovKernel2,
      Filter.Tendsto (fun n ↦ markovConsensusTrajectory switchMat2 x₀ ω n) Filter.atTop
        (nhds (fun _ ↦ avgVec x₀)) := by
  refine markov_switching_almost_sure_consensus (PMF.pure false) markovKernel2
    switchMat2_doublyStochastic (ρ := 1 / 2) (by norm_num) (by norm_num) ?_ x₀
  intro s y hy
  have hsum_y : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
  have havg_zero : ∀ i : Fin 2, (avgMat2 *ᵥ y) i = 0 := fun i ↦ by
    simp [avgMat2, mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  have hsq_avg : ∑ i : Fin 2, (avgMat2 *ᵥ y) i ^ 2 = 0 := by simp [havg_zero]
  have hsq_id : ∑ i : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) i ^ 2 =
      ∑ i : Fin 2, y i ^ 2 := by simp
  simp only [Fintype.sum_bool, switchMat2, hsq_avg, hsq_id, mul_zero, zero_add]
  have hval : (markovKernel2 s false).toReal = 1 / 2 := by
    change ((2 : ENNReal)⁻¹).toReal = 1 / 2
    simp
  rw [hval]

-- Axiom checks for every new `@[main_result]` declaration.
#print axioms OptimizationDynamics.Distributed.IsWeightBalanced.directed_laplacian_quad_form
#print axioms OptimizationDynamics.Distributed.directed_laplacian_mixing_spectral_gap
#print axioms OptimizationDynamics.Distributed.dynamic_reconfig_epoch_contraction
#print axioms OptimizationDynamics.Distributed.cheeger_upper_bound
#print axioms OptimizationDynamics.Distributed.cheeger_lower_bound
#print axioms OptimizationDynamics.Distributed.signed_lap_matrix_pos_def_iff_not_balanced
#print axioms OptimizationDynamics.Distributed.hypergraph_algebraic_connectivity_pos_iff_connected
#print axioms OptimizationDynamics.Convergence.Distributed.markov_switching_expected_contraction
#print axioms OptimizationDynamics.Convergence.Distributed.markov_switching_almost_sure_consensus
#print axioms
  OptimizationDynamics.Convergence.Distributed.markov_switching_block_expected_contraction
#print axioms OptimizationDynamics.Convergence.Distributed.iid_switching_almost_sure_consensus

end OptimizationDynamicsTest.GraphSpectralChecked
