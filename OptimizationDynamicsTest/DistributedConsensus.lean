/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.TimeVaryingConsensus
import OptimizationDynamics.Convergence.Distributed.PushSum
import OptimizationDynamics.Convergence.Distributed.Gossip
import OptimizationDynamics.Convergence.Distributed.AsyncConsensus

/-!
# Tests for Distributed Consensus Protocols (`21.03`–`21.07`)

Concrete tests instantiating time-varying B-connected consensus, push-sum ratio consensus,
randomized gossip contraction, and bounded-delay asynchronous consensus on a 2-agent network.
-/

namespace OptimizationDynamicsTest.DistributedConsensus

open OptimizationDynamics OptimizationDynamics.Distributed Matrix MeasureTheory

noncomputable section

private def lazyK2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]

private lemma lazyK2_doublyStochastic : IsDoublyStochastic lazyK2 := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [lazyK2] <;> norm_num
  · fin_cases i <;> simp [lazyK2, Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [lazyK2, Fin.sum_univ_two] <;> norm_num

private lemma lazyK2_colStochastic : IsColumnStochastic lazyK2 :=
  ⟨lazyK2_doublyStochastic.1.1, lazyK2_doublyStochastic.2⟩

private lemma lazyK2_spectralGap : HasSpectralMixingGap lazyK2 (1 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, fun y hy ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [lazyK2]
  · ext i; fin_cases i <;> simp [lazyK2, Matrix.mulVec, dotProduct] <;> norm_num
  · have hy1 : y 1 = -y 0 := by
      have hsum : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
      linarith
    simp only [lazyK2, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy1]
    ring_nf
    linarith

private lemma completeK2_jointConn :
    IsJointlyStronglyConnected (V := Fin 2) 1 (fun _ _ _ ↦ True) := by
  refine ⟨zero_lt_one, fun s u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨s, ?_, trivial⟩
    simp

private lemma lazyK2_uniformEdges :
    HasUniformPositiveEdges (fun _ ↦ lazyK2) (fun _ _ _ ↦ True) (1 / 4) := by
  refine ⟨by norm_num, fun _ i j ↦ lazyK2_doublyStochastic.1.1 i j, fun _ i ↦ ?_, fun _ i j _ ↦ ?_⟩
  · fin_cases i <;> simp [lazyK2] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [lazyK2] <;> norm_num

/-- Time-varying consensus distance-to-average bound on 2 agents with `B = 1`, `η = 1 / 4`. -/
example (x₀ : Fin 2 → ℝ) (t : ℕ) :
    ‖timeVaryingConsensus (fun _ ↦ lazyK2) x₀ t -
        (fun _ ↦ (∑ i, x₀ i) / Fintype.card (Fin 2))‖ ≤
      (1 - (Fintype.card (Fin 2) : ℝ) * (1 / 4 : ℝ) ^ ((Fintype.card (Fin 2) - 1) * 1)) ^
        (t / ((Fintype.card (Fin 2) - 1) * 1)) * coordinateRange x₀ :=
  time_varying_consensus_distance_to_average_geometric (fun _ ↦ lazyK2_doublyStochastic)
    completeK2_jointConn lazyK2_uniformEdges x₀ t

/-- Push-sum ratio consensus geometric convergence on `Fin 2`. -/
example (x₀ : Fin 2 → ℝ) (t : ℕ) :
    ‖pushSumRatio (fun _ ↦ lazyK2) x₀ t -
        (fun _ ↦ (∑ i, x₀ i) / Fintype.card (Fin 2))‖ ≤
      (1 - (1 / 4 : ℝ) ^ (2 * ((Fintype.card (Fin 2) - 1) * 1))) ^
        (t / ((Fintype.card (Fin 2) - 1) * 1)) * coordinateRange x₀ :=
  push_sum_ratio_geometric_convergence (fun _ ↦ lazyK2_colStochastic)
    completeK2_jointConn lazyK2_uniformEdges x₀ t

/-- Uniform randomized gossip on `K_2` contracts expected squared consensus energy. -/
example (x₀ : Fin 2 → ℝ) (n : ℕ) :
    let G := (⊤ : SimpleGraph (Fin 2))
    let E_ord := {p : Fin 2 × Fin 2 // G.Adj p.1 p.2}
    let p := uniformDirectedEdgePMF G ⟨⟨(0, 1), by decide⟩⟩
    let m := (Fintype.card E_ord : ℝ)
    ∫ ω, consensusEnergy (gossipTrajectory (fun a : E_ord ↦ a.1) x₀ ω n)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤
      (1 - algebraicConnectivity G / m) ^ n * consensusEnergy x₀ := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  exact randomized_gossip_graph_rate (⊤ : SimpleGraph (Fin 2)) (by decide) hconn
    ⟨⟨(0, 1), by decide⟩⟩ x₀ n

/-- Single-edge randomized gossip with constant `W = gossipMatrix 0 1` on `Fin 2`. -/
example (x₀ : Fin 2 → ℝ) (n : ℕ) :
    let p : PMF (Fin 1) := PMF.pure 0
    let e : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
    ∫ ω, consensusEnergy (gossipTrajectory e x₀ ω n)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤
      (0 : ℝ) ^ n * consensusEnergy x₀ := by
  let p : PMF (Fin 1) := PMF.pure 0
  let e : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
  have hgap : HasSpectralMixingGap (expectedGossipMatrix p e) 0 := by
    refine ⟨?_, ?_, le_rfl, zero_lt_one, fun y hy ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [expectedGossipMatrix, gossipMatrix, p, e]
    · ext i
      fin_cases i <;>
        simp [expectedGossipMatrix, gossipMatrix, p, e, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;>
        norm_num
    · have hy1 : y 1 = -y 0 := by
        have hsum : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
        linarith
      simp only [expectedGossipMatrix, gossipMatrix, p, e, Fin.sum_univ_one, Fin.sum_univ_two,
        PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_smul, Matrix.mulVec, dotProduct, hy1]
      norm_num
  exact randomized_gossip_expected_contraction p e hgap x₀ n

/-- Bounded-delay asynchronous consensus contraction (`D = 0`, `B = 1`) on `Fin 2`. -/
example (x₀ : Fin 2 → ℝ) (t : ℕ) :
    let x := timeVaryingConsensus (fun _ ↦ lazyK2) x₀
    let H := (Fintype.card (Fin 2) - 1) * (1 + 0) + 0
    delayRange 0 x t ≤ (1 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ H) ^ (t / H) * delayRange 0 x 0 := by
  intro x H
  have hAsync : IsAsyncConsensusTrajectory (fun _ ↦ lazyK2) (fun _ _ _ ↦ 0) 0 x := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun s i ↦ ?_⟩
    simp only [Nat.sub_zero, x, timeVaryingConsensus]
    rfl
  exact async_bounded_delay_consensus_contraction (fun _ ↦ lazyK2_doublyStochastic.1)
    completeK2_jointConn lazyK2_uniformEdges hAsync t

end

end OptimizationDynamicsTest.DistributedConsensus
