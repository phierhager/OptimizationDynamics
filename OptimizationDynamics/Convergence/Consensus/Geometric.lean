/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Consensus
public import Mathlib.Analysis.Normed.Group.Constructions
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Geometric consensus with a uniformly positive mixing matrix

The diameter contracts at each round, and double stochasticity fixes the mean.
Consequently every agent converges to the same arithmetic average.
-/

public section

open Finset Filter Topology

namespace OptimizationDynamics

variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Consensus rate to the arithmetic average.** This differs from [degroot1974] by using
    a uniform entry lower bound to give an explicit rate for a doubly stochastic matrix. -/
@[main_result, cite degroot1974 "Linear consensus and stochastic matrices" (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := lastIterate)
    (rate := "Supremum norm factor (1 − |I|δ)ⁿ")]
theorem consensus_distance_to_average_le_geometric {W : Matrix I I ℝ} (hW : IsDoublyStochastic W)
    {δ : ℝ} (hδ : ∀ i j, δ ≤ W i j) (x : I → ℝ) (n : ℕ) :
    ‖(consensusStep W)^[n] x - (fun _ ↦ (∑ i, x i) / Fintype.card I)‖ ≤
      (1 - (Fintype.card I : ℝ) * δ) ^ n * coordinateRange x := by
  let u := fun k ↦ (consensusStep W)^[k] x
  have hsum (k : ℕ) : ∑ j, u k j = ∑ j, x j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show u (k + 1) = consensusStep W (u k) from Function.iterate_succ_apply' ..]
      exact (hW.sum_consensusStep (u k)).trans ih
  have hdiam := le_pow_mul_of_le_mul (u := fun k ↦ coordinateRange (u k))
    (sub_nonneg.mpr (card_mul_le_one_of_isRowStochastic hW.1 hδ)) (fun k ↦ by
      rw [show u (k + 1) = consensusStep W (u k) from Function.iterate_succ_apply' ..]
      exact consensusStep_oscillation_bound hW.1 hδ (u k)) n
  refine le_trans ?_ hdiam
  let M := univ.sup' univ_nonempty (u n)
  let m := univ.inf' univ_nonempty (u n)
  let c := (∑ j, u n j) / Fintype.card I
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : c ≤ M := by
    apply (div_le_iff₀ hc).mpr
    have hbound : ∑ j, u n j ≤ ∑ _j : I, M :=
      sum_le_sum fun j _ ↦ le_sup' (u n) (mem_univ j)
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm M] using
      hbound
  have hm : m ≤ c := by
    apply (le_div_iff₀ hc).mpr
    have hbound : ∑ _j : I, m ≤ ∑ j, u n j :=
      sum_le_sum fun j _ ↦ inf'_le (u n) (mem_univ j)
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm m] using
      hbound
  change ‖u n - (fun _ ↦ (∑ j, x j) / Fintype.card I)‖ ≤ M - m
  rw [← hsum n]
  refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hm.trans hM))).mpr fun i ↦ ?_
  change |u n i - c| ≤ M - m
  have hui : u n i ≤ M := le_sup' (u n) (mem_univ i)
  have hli : m ≤ u n i := inf'_le (u n) (mem_univ i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

@[deprecated (since := "2026-12-13")]
alias norm_consensusStep_iterate_sub_average_le := consensus_distance_to_average_le_geometric

alias deGroot_geometricConsensus := OptimizationDynamics.consensus_distance_to_average_le_geometric

end OptimizationDynamics
