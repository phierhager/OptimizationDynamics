/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Hodge.HarmonicFlow
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Separation from the harmonic reference profile

Conserved weighted relative entropy prevents a nonconstant entropic
trajectory from approaching the fully mixed harmonic reference profile.
-/

public section

open Set Finset Filter Topology

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {ℓ : ι → (∀ j, A j) → ℝ} {m : ι → ℝ} {q : ∀ i, A i → ℝ}

/-- Conservation from [legacci2024] excludes the fully mixed harmonic
reference profile from the cluster set of a trajectory starting elsewhere.
This differs from [legacci2024] by extracting a metric separation bound
for entropic reinforcement from Fenchel-coupling conservation. -/
@[main_result, cite legacci2024 "Conserved quantity for continuous-time FTRL in harmonic games"
    (relation := adapted),
  convergence (problem := harmonic) (algorithm := followTheRegularizedLeader)
    (mode := nonConvergence) (rate := "Uniform positive distance from the fully mixed reference")]
theorem IsHarmonicFor.entropicFlow_stays_away_from_reference (h : IsHarmonicFor ℓ m q)
    (hm : ∀ i, 0 < m i) (hq : ∀ i, q i ∈ positiveSimplex (A i))
    {y : (i : ι) → ℝ → StrongDual ℝ (A i → ℝ)}
    (hy : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i)
      (-simplexPairing (lossVector ℓ i (entropicProfile y t))) (Ici 0) t)
    (hinit : entropicProfile y 0 ≠ q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 ≤ t → ε ≤ dist (entropicProfile y t) q := by
  let E (v : ∀ i, A i → ℝ) := ∑ i, m i * relativeEntropy (q i) (v i)
  have hpos (i : ι) : entropicProfile y 0 i ∈ positiveSimplex (A i) :=
    softmax_mem_positiveSimplex _
  have hn (i : ι) : 0 ≤ m i * relativeEntropy (q i) (entropicProfile y 0 i) :=
    mul_nonneg (hm i).le (relativeEntropy_nonneg_of_mem (positiveSimplex_subset_simplex (hq i))
      (hpos i))
  have hE : 0 < E (entropicProfile y 0) := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ ↦ hn i) fun hz ↦ hinit ?_
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hn i)).mp hz.symm i (Finset.mem_univ i)
    have hrel := (mul_eq_zero.mp hi).resolve_left (hm i).ne'
    exact ((relativeEntropy_eq_zero_iff (fun j ↦ ((hq i).1 j).le) (hpos i).1
      ((hq i).2.trans (hpos i).2.symm)).mp hrel).symm
  have hc : ContinuousAt E q := by
    have hc' (i : ι) : ContinuousAt (fun v : (∀ j, A j → ℝ) ↦ relativeEntropy (q i) (v i)) q := by
      apply ContinuousAt.comp' (f := fun v : (∀ j, A j → ℝ) ↦ v i) (g := relativeEntropy (q i))
      · exact continuousAt_relativeEntropy_self (positiveSimplex_subset_simplex (hq i))
      · exact (continuous_apply i).continuousAt
    exact tendsto_finsetSum Finset.univ fun i _ ↦ continuousAt_const.mul (hc' i)
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp hc _ hE
  refine ⟨ε, hε, fun t ht ↦ le_of_not_gt fun hnear ↦ ?_⟩
  have he := hb hnear
  have hq0 : E q = 0 := by simp [E]
  have hs : E (entropicProfile y t) = E (entropicProfile y 0) :=
    h.relativeEntropy_conserved (fun i ↦ positiveSimplex_subset_simplex (hq i)) hy ht
  rw [hs, hq0, Real.dist_eq, sub_zero, abs_of_nonneg hE.le] at he
  exact (lt_irrefl _ he)

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.IsHarmonicFor.exists_dist_entropicProfile_ge :=
  OptimizationDynamics.Game.IsHarmonicFor.entropicFlow_stays_away_from_reference

@[deprecated (since := "2026-12-13")]
alias Game.IsHarmonicFor.entropicFlow_staysAwayFromReference :=
  OptimizationDynamics.Game.IsHarmonicFor.entropicFlow_stays_away_from_reference

end OptimizationDynamics
