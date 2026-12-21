/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.TimeVaryingGraph
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Geometric consensus over time-varying B-connected graphs

Under uniform `B`-joint strong connectivity and a uniform positive lower bound `η` on active
edges and self-loops, every block of `M = (|V| - 1) * B` rounds produces a uniformly positive
transition matrix, yielding geometric consensus of `coordinateRange` and (for doubly stochastic
weights) geometric convergence to the arithmetic average.
-/

@[expose] public section

open Finset
open OptimizationDynamics.Distributed

namespace OptimizationDynamics

section TimeVaryingConsensus

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Oscillation range of time-varying consensus is nonincreasing at every step. -/
private theorem timeVaryingConsensus_coordinateRange_antitone {W : ℕ → Matrix V V ℝ}
    (hW : ∀ t, IsRowStochastic (W t)) (x₀ : V → ℝ) :
    Antitone (fun t ↦ coordinateRange (timeVaryingConsensus W x₀ t)) := by
  intro s t hst
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := consensusStep_oscillation_bound (hW (s + k))
      (fun i j ↦ (hW (s + k)).1 i j) (timeVaryingConsensus W x₀ (s + k))
    simp only [mul_zero, sub_zero, one_mul] at hstep
    exact hstep.trans (ih (Nat.le_add_right s k))

/-- **Time-varying consensus under B-connectivity (`[nedic2009]`).** Under uniform `B`-joint
strong connectivity and uniform positive edge weights `η > 0`, the coordinate range of time-varying
consensus decays geometrically over blocks of length `M = (|V| - 1) * B`. This differs from
Proposition 1 in `[nedic2009]` by deriving an explicit `(|V| - 1) * B`-block contraction rate. -/
@[main_result, cite nedic2009 "Proposition 1, geometric convergence under B-connectivity"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Coordinate range factor (1 − |V|η^((|V|−1)B))^⌊t/M⌋")]
theorem time_varying_consensus_range_geometric_decay {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hRow : ∀ t, IsRowStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (x₀ : V → ℝ) (t : ℕ) :
    let M := (Fintype.card V - 1) * B
    coordinateRange (timeVaryingConsensus W x₀ t) ≤
      (1 - (Fintype.card V : ℝ) * η ^ M) ^ (t / M) * coordinateRange x₀ := by
  classical
  intro M
  by_cases hM : M = 0
  · simp only [hM, Nat.div_zero, pow_zero, one_mul]
    exact timeVaryingConsensus_coordinateRange_antitone hRow x₀ (Nat.zero_le t)
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    let δ := η ^ M
    let q := 1 - (Fintype.card V : ℝ) * δ
    have hδ_pos : ∀ s i j, δ ≤ transitionMatrix W s M i j :=
      fun s i j ↦ transitionMatrix_pos_of_joint_connectivity hConn hEdges s i j
    have hblock_row (s : ℕ) : IsRowStochastic (transitionMatrix W s M) :=
      transitionMatrix_isRowStochastic hRow s M
    have hq_nn : 0 ≤ q :=
      sub_nonneg.mpr (card_mul_le_one_of_isRowStochastic (hblock_row 0) (hδ_pos 0))
    have hblock : ∀ k, coordinateRange (timeVaryingConsensus W x₀ (k * M)) ≤
        q ^ k * coordinateRange x₀ := by
      have hrec := le_pow_mul_of_le_mul
        (u := fun k ↦ coordinateRange (timeVaryingConsensus W x₀ (k * M))) hq_nn (fun k ↦ by
          rw [Nat.add_mul, Nat.one_mul, timeVaryingConsensus_add, ← consensusStep_eq_mulVec]
          exact consensusStep_oscillation_bound (hblock_row (k * M)) (hδ_pos (k * M)) _)
      simpa [Nat.zero_mul, timeVaryingConsensus] using hrec
    have hle_t : (t / M) * M ≤ t := Nat.div_mul_le_self t M
    exact (timeVaryingConsensus_coordinateRange_antitone hRow x₀ hle_t).trans (hblock (t / M))

/-- **Time-varying doubly stochastic consensus (`[nedic2009]`).** When each time-varying
matrix `W t` is doubly stochastic, iterates converge geometrically to the initial average. This
differs from Theorem 1 in `[nedic2009]` by giving a direct supremum-norm block-contraction rate. -/
@[main_result, cite nedic2009 "Theorem 1, time-varying doubly stochastic consensus"
  (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Supremum norm factor (1 − |V|η^((|V|−1)B))^⌊t/M⌋")]
theorem time_varying_consensus_distance_to_average_geometric {W : ℕ → Matrix V V ℝ}
    {Adj : ℕ → V → V → Prop} {B : ℕ} {η : ℝ}
    (hW : ∀ t, IsDoublyStochastic (W t))
    (hConn : IsJointlyStronglyConnected B Adj)
    (hEdges : HasUniformPositiveEdges W Adj η)
    (x₀ : V → ℝ) (t : ℕ) :
    let M := (Fintype.card V - 1) * B
    ‖timeVaryingConsensus W x₀ t - (fun _ ↦ (∑ i, x₀ i) / Fintype.card V)‖ ≤
      (1 - (Fintype.card V : ℝ) * η ^ M) ^ (t / M) * coordinateRange x₀ := by
  intro M
  have hdecay := time_varying_consensus_range_geometric_decay (fun s ↦ (hW s).1) hConn hEdges x₀ t
  refine le_trans ?_ hdecay
  have hsum : ∀ s, ∑ i : V, timeVaryingConsensus W x₀ s i = ∑ i : V, x₀ i := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => exact ((hW s).sum_consensusStep (timeVaryingConsensus W x₀ s)).trans ih
  let u := timeVaryingConsensus W x₀ t
  let Umax := univ.sup' univ_nonempty u
  let umin := univ.inf' univ_nonempty u
  let c := (∑ i : V, u i) / Fintype.card V
  have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hU : c ≤ Umax := (div_le_iff₀ hc).mpr <| by
    have hbd : ∑ i : V, u i ≤ ∑ _i : V, Umax := sum_le_sum fun i _ ↦ le_sup' u (mem_univ i)
    simpa [sum_const, card_univ, nsmul_eq_mul, mul_comm Umax] using hbd
  have hu : umin ≤ c := (le_div_iff₀ hc).mpr <| by
    have hbd : ∑ _i : V, umin ≤ ∑ i : V, u i := sum_le_sum fun i _ ↦ inf'_le u (mem_univ i)
    simpa [sum_const, card_univ, nsmul_eq_mul, mul_comm umin] using hbd
  change ‖u - (fun _ ↦ (∑ i : V, x₀ i) / Fintype.card V)‖ ≤ Umax - umin
  rw [← hsum t]
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hu.trans hU))).mpr fun i ↦ ?_
  change |u i - c| ≤ Umax - umin
  have hui : u i ≤ Umax := le_sup' u (mem_univ i)
  have hli : umin ≤ u i := inf'_le u (mem_univ i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TimeVaryingConsensus

end OptimizationDynamics
