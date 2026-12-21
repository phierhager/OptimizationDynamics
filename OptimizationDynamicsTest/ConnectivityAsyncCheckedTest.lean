/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.EventualConnectivity
import OptimizationDynamics.Convergence.Distributed.AsyncUnboundedAndOpt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Verification tests for Section 21 (`21.04`, `21.07`)

Concrete non-vacuous instantiations of unbounded eventual joint connectivity on a 2-agent network
over `EuclideanSpace ℝ (Fin 2)` (with sparse doubling silent gaps), plus `#print axioms` checks on
all 8 `@[main_result]` declarations.
-/

open Finset Matrix Filter
open scoped BigOperators InnerProductSpace Topology

namespace OptimizationDynamicsTest.ConnectivityAsyncChecked

open OptimizationDynamics
open OptimizationDynamics.Distributed
open OptimizationDynamics.Convergence.Distributed

/-- Active 2-agent averaging matrix `[[1/2, 1/2], [1/2, 1/2]]`. -/
noncomputable def avgMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ _ ↦ 1 / 2

open scoped Classical in
/-- Sporadic time-varying matrix sequence: active only at powers of two `t = 2 ^ k` (so the gap
between consecutive active rounds doubles unboundedly — NOT `B`-jointly connected for any `B`!). -/
noncomputable def sporadicMat2 (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ∃ k : ℕ, t = 2 ^ k then avgMat2 else 1

/-- Corresponding directed adjacency: complete graph when `t = 2 ^ k`, empty otherwise. -/
def sporadicAdj2 (t : ℕ) (u v : Fin 2) : Prop :=
  u ≠ v ∧ ∃ k : ℕ, t = 2 ^ k

theorem sporadicMat2_doublyStochastic (t : ℕ) : IsDoublyStochastic (sporadicMat2 t) := by
  dsimp [sporadicMat2]
  split_ifs
  · refine ⟨⟨fun _ _ ↦ by dsimp [avgMat2]; norm_num, fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · simp [avgMat2]
    · simp [avgMat2]
  · exact isDoublyStochastic_one

theorem sporadicMat2_edges : HasUniformPositiveEdges sporadicMat2 sporadicAdj2 (1 / 2) := by
  refine ⟨by norm_num, fun t i j ↦ (sporadicMat2_doublyStochastic t).1.1 i j,
    fun t i ↦ ?_, fun t j i h ↦ ?_⟩
  · dsimp [sporadicMat2]
    split_ifs
    · dsimp [avgMat2]; norm_num
    · simp; norm_num
  · dsimp [sporadicMat2]
    rw [ite_eq_left h.2]
    dsimp [avgMat2]; norm_num

theorem sporadicMat2_respects : RespectsGraph sporadicMat2 sporadicAdj2 := by
  intro t i j hne hna
  dsimp [sporadicMat2]
  split_ifs with h
  · exfalso; exact hna ⟨hne.symm, h⟩
  · simp [hne]

theorem sporadicAdj2_eventually_strong : IsEventuallyJointlyConnected sporadicAdj2 := by
  intro s
  refine ⟨2 ^ (s + 1) + 1, ?_, fun u v ↦ ?_⟩
  · have hlt : s < 2 ^ (s + 1) := lt_trans (Nat.lt_succ_self s) (Nat.lt_two_pow_self)
    omega
  · by_cases hEq : u = v
    · exact hEq ▸ Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨2 ^ (s + 1), ?_, ⟨hEq, s + 1, rfl⟩⟩
      rw [Finset.mem_Ico]
      have h1 : s ≤ 2 ^ (s + 1) :=
        le_of_lt (lt_trans (Nat.lt_succ_self s) (Nat.lt_two_pow_self))
      omega

/-- Non-vacuous test: even with exponentially growing silent gaps (`t = 2 ^ k`), `sporadicMat2`
drives arbitrary `EuclideanSpace ℝ (Fin 2)` states to consensus! -/
theorem sporadic2_hilbert_consensus (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 2,
      Tendsto (fun t : ℕ ↦ tvMixTrajectory sporadicMat2 x₀ t i) atTop (nhds (avgVec x₀))) ∧
      Tendsto (fun t : ℕ ↦ consensusEnergy (tvMixTrajectory sporadicMat2 x₀ t)) atTop (nhds 0) :=
  unbounded_joint_connectivity_hilbert_consensus
    sporadicMat2_doublyStochastic sporadicMat2_edges sporadicMat2_respects
    sporadicAdj2_eventually_strong x₀

#print axioms transitionMatrix_pos_of_eventual_blocks
#print axioms eventual_block_banach_consensus
#print axioms moreau_unbounded_eventual_consensus
#print axioms unbounded_joint_connectivity_hilbert_consensus
#print axioms async_bounded_delay_banach_consensus
#print axioms totally_async_unbounded_delay_consensus
#print axioms partially_async_delayed_comm_perturbation_bound
#print axioms partially_async_dgd_ergodic_le

end OptimizationDynamicsTest.ConnectivityAsyncChecked
