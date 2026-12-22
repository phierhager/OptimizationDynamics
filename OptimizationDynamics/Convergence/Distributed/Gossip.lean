/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Foundations.Probability.FinitePrefix

/-!
# Randomized gossip consensus

Pairwise gossip updates average two agents' states `(x u + x v) / 2` along a randomly sampled
edge. Each pairwise gossip matrix is symmetric, doubly stochastic, and an orthogonal projection,
so the expected squared consensus energy contracts geometrically at rate controlled by the second
largest eigenvalue of the expected gossip matrix (and explicitly `1 - λ₂(L) / |E_ord|` for
uniform gossip on a connected graph).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators InnerProductSpace
open OptimizationDynamics.Distributed

namespace OptimizationDynamics

section GossipMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairwise gossip averaging matrix between vertices `u` and `v`.
When `u = v`, this is the identity matrix; when `u ≠ v`, rows/columns `u` and `v` take weight
`1 / 2` on `{u, v}` and all other coordinates remain unchanged. -/
noncomputable def gossipMatrix (u v : V) : Matrix V V ℝ :=
  fun i j ↦
    if u = v then (if i = j then 1 else 0)
    else if (i = u ∨ i = v) ∧ (j = u ∨ j = v) then (1 / 2 : ℝ)
    else if i = j then 1
    else 0

omit [Fintype V] in
private theorem gossipMatrix_symm (u v : V) : (gossipMatrix u v).IsSymm := by
  ext i j
  dsimp [gossipMatrix]
  split_ifs <;> tauto

omit [Fintype V] in
private theorem gossipMatrix_isHermitian (u v : V) : (gossipMatrix u v).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact gossipMatrix_symm u v

private theorem mixVec_gossipMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : V) (x : V → H) (i : V) :
    mixVec (gossipMatrix u v) x i =
      if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i := by
  dsimp [mixVec, gossipMatrix]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, or_self, ite_smul, zero_smul, sum_ite_eq, mem_univ]
    split_ifs with hiu
    · subst hiu; rw [← two_smul ℝ (x i), smul_smul]; norm_num
    · rw [one_smul]
  · by_cases hi : i = u ∨ i = v
    · have hsub : ({u, v} : Finset V) ⊆ univ := subset_univ _
      have hzero : ∀ j : V, j ∉ ({u, v} : Finset V) →
          (if u = v then (if i = j then (1 : ℝ) else 0)
            else if (i = u ∨ i = v) ∧ (j = u ∨ j = v) then (1 / 2 : ℝ)
            else if i = j then 1 else 0) • x j = 0 := by
        intro j hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        have hij : i ≠ j := by rcases hi with rfl | rfl <;> tauto
        simp [huv, hi, hj.1, hj.2, hij]
      rw [← sum_subset hsub (fun j _ hj ↦ hzero j hj), sum_pair huv]
      simp [huv, hi, smul_add]
    · have hterm (j : V) :
          (if u = v then (if i = j then (1 : ℝ) else 0)
            else if (i = u ∨ i = v) ∧ (j = u ∨ j = v) then (1 / 2 : ℝ)
            else if i = j then 1 else 0) • x j = if i = j then x i else 0 := by
        by_cases hij : i = j
        · subst hij; simp [huv, hi]
        · simp [huv, hi, hij]
      simp_rw [hterm]
      simp [hi]

private theorem gossipMatrix_isDoublyStochastic (u v : V) :
    IsDoublyStochastic (gossipMatrix u v) := by
  have hnn : ∀ i j, 0 ≤ gossipMatrix u v i j := fun i j ↦ by
    dsimp [gossipMatrix]
    split_ifs <;> norm_num
  have hrow : ∀ i, ∑ j : V, gossipMatrix u v i j = 1 := fun i ↦ by
    have h := mixVec_gossipMatrix (H := ℝ) u v (fun _ ↦ (1 : ℝ)) i
    dsimp [mixVec] at h
    simp only [mul_one] at h
    rw [h]
    split_ifs <;> norm_num
  refine ⟨⟨hnn, hrow⟩, fun j ↦ ?_⟩
  have hsym' : ∀ i, gossipMatrix u v i j = gossipMatrix u v j i :=
    fun i ↦ (gossipMatrix_symm u v).apply j i
  simp_rw [hsym']
  exact hrow j

private theorem gossipMatrix_consensusEnergy_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : V) (x : V → H) :
    consensusEnergy (mixVec (gossipMatrix u v) x) =
      consensusEnergy x - (1 / 2 : ℝ) * ‖x u - x v‖ ^ 2 := by
  have havg : avgVec (mixVec (gossipMatrix u v) x) = avgVec x :=
    avgVec_mixVec (gossipMatrix_isDoublyStochastic u v).2 x
  simp only [consensusEnergy, havg, mixVec_gossipMatrix]
  by_cases huv : u = v
  · subst huv
    simp only [or_self, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hiu
    · subst hiu
      rw [← two_smul ℝ (x i), smul_smul]
      norm_num
    · rfl
  · have hpair (a b : H) :
        ‖(1 / 2 : ℝ) • (a + b) - avgVec x‖ ^ 2 + ‖(1 / 2 : ℝ) • (a + b) - avgVec x‖ ^ 2 =
          ‖a - avgVec x‖ ^ 2 + ‖b - avgVec x‖ ^ 2 - (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
      have h1 : (1 / 2 : ℝ) • (a + b) - avgVec x =
          (1 / 2 : ℝ) • ((a - avgVec x) + (b - avgVec x)) := by
        module
      have h2 : a - b = (a - avgVec x) - (b - avgVec x) := by abel
      rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      have hpar := parallelogram_law_with_norm ℝ (a - avgVec x) (b - avgVec x)
      linarith
    have hsum_diff :
        ∑ i : V, (‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2 -
            ‖x i - avgVec x‖ ^ 2) =
          -(1 / 2 : ℝ) * ‖x u - x v‖ ^ 2 := by
      have hzero : ∀ i : V, i ∉ ({u, v} : Finset V) →
          ‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2 -
              ‖x i - avgVec x‖ ^ 2 = 0 := by
        intro i hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp only [not_or.mpr hi, ↓reduceIte, sub_self]
      rw [← sum_subset (subset_univ ({u, v} : Finset V)) (fun i _ hi ↦ hzero i hi)]
      rw [sum_pair huv]
      simp only [true_or, or_true, ↓reduceIte]
      have hp := hpair (x u) (x v)
      linarith
    calc
      ∑ i : V, ‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2
        = ∑ i : V, ‖x i - avgVec x‖ ^ 2 +
            ∑ i : V, (‖(if i = u ∨ i = v then (1 / 2 : ℝ) • (x u + x v) else x i) - avgVec x‖ ^ 2 -
              ‖x i - avgVec x‖ ^ 2) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : V, ‖x i - avgVec x‖ ^ 2 - (1 / 2 : ℝ) * ‖x u - x v‖ ^ 2 := by
            rw [hsum_diff]; ring

end GossipMatrix

section RandomizedGossip

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Expected gossip matrix `E[W_e]` for edge sampler `p : PMF ι` and edge map `e : ι → V × V`. -/
noncomputable def expectedGossipMatrix {ι : Type*} [Fintype ι] (p : PMF ι) (e : ι → V × V) :
    Matrix V V ℝ :=
  ∑ a : ι, (p a).toReal • gossipMatrix (e a).1 (e a).2

/-- Random gossip trajectory driven by an i.i.d. edge sequence `ω : ℕ → ι`. -/
noncomputable def gossipTrajectory {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → V × V) (x₀ : V → H) (ω : ℕ → ι) : ℕ → V → H :=
  Nat.rec x₀ (fun n prev ↦ mixVec (gossipMatrix (e (ω n)).1 (e (ω n)).2) prev)

private noncomputable def gossipPrefix {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → V × V) (x₀ : V → H) : (n : ℕ) → (Fin n → ι) → V → H
  | 0, _ => x₀
  | n + 1, u => mixVec (gossipMatrix (e (u (Fin.last n))).1 (e (u (Fin.last n))).2)
      (gossipPrefix e x₀ n (Fin.init u))

omit [Nonempty V] in
private lemma gossipTrajectory_eq_prefix {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ι → V × V) (x₀ : V → H) (ω : ℕ → ι) (n : ℕ) :
    gossipTrajectory e x₀ ω n = gossipPrefix e x₀ n (ω ∘ Fin.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg : gossipTrajectory e x₀ ω (n + 1) =
        mixVec (gossipMatrix (e (ω n)).1 (e (ω n)).2) (gossipTrajectory e x₀ ω n) := rfl
    rw [hg, gossipPrefix, ih]
    rfl

private theorem pmf_sum_toReal {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ a : ι, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
  have h1 : ∑ a : ι, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  rw [h1, ENNReal.toReal_one]

private theorem expectedGossipMatrix_consensus_decrease {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : PMF ι) (e : ι → V × V) {ρ : ℝ}
    (hGap : HasSpectralMixingGap (expectedGossipMatrix p e) ρ) (x : V → H) :
    ∑ a : ι, (p a).toReal * consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2) x) ≤
      ρ * consensusEnergy x := by
  have hp_sum : ∑ a : ι, (p a).toReal = 1 := pmf_sum_toReal p
  have hLHS : ∑ a : ι, (p a).toReal * consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2) x) =
      consensusEnergy x - (1 / 2 : ℝ) * ∑ a : ι, (p a).toReal * ‖x (e a).1 - x (e a).2‖ ^ 2 := by
    simp_rw [gossipMatrix_consensusEnergy_eq, mul_sub, sum_sub_distrib, ← sum_mul, hp_sum,
      one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ ↦ by ring
  let z : V → H := fun i ↦ x i - avgVec x
  have hz_sum : ∑ i : V, z i = 0 := sum_sub_avgVec x
  have hinner_Wbar :
      ∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ =
        consensusEnergy x - (1 / 2 : ℝ) * ∑ a : ι, (p a).toReal * ‖x (e a).1 - x (e a).2‖ ^ 2 := by
    have hexp_mix (i : V) :
        mixVec (expectedGossipMatrix p e) z i =
          ∑ a : ι, (p a).toReal • mixVec (gossipMatrix (e a).1 (e a).2) z i := by
      simp only [mixVec, expectedGossipMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [smul_sum]
      refine sum_congr rfl fun j _ ↦ by rw [smul_smul]
    simp_rw [hexp_mix, inner_sum, real_inner_smul_right]
    rw [sum_comm]
    have hterm (a : ι) :
        ∑ i : V, (p a).toReal * ⟪z i, mixVec (gossipMatrix (e a).1 (e a).2) z i⟫_ℝ =
          (p a).toReal * (consensusEnergy x - (1 / 2 : ℝ) * ‖x (e a).1 - x (e a).2‖ ^ 2) := by
      rw [← mul_sum]
      congr 1
      have hquad : ∑ i : V, ⟪z i, mixVec (gossipMatrix (e a).1 (e a).2) z i⟫_ℝ =
          ∑ i : V, ‖mixVec (gossipMatrix (e a).1 (e a).2) z i‖ ^ 2 := by
        set u := (e a).1
        set v := (e a).2
        simp_rw [mixVec_gossipMatrix]
        by_cases huv : u = v
        · rw [huv]
          simp only [or_self]
          refine sum_congr rfl fun i _ ↦ ?_
          split_ifs with hiu
          · subst hiu
            rw [← two_smul ℝ (z v), smul_smul]
            norm_num
          · rw [real_inner_self_eq_norm_sq]
        · have hzero_out : ∀ i : V, i ∉ ({u, v} : Finset V) →
              ⟪z i, (if i = u ∨ i = v then (1 / 2 : ℝ) • (z u + z v) else z i)⟫_ℝ =
                ‖if i = u ∨ i = v then (1 / 2 : ℝ) • (z u + z v) else z i‖ ^ 2 := by
            intro i hi
            simp only [mem_insert, mem_singleton, not_or] at hi
            simp only [not_or.mpr hi, ↓reduceIte, real_inner_self_eq_norm_sq]
          have hsub_eq :
              ∑ i : V, (⟪z i, if i = u ∨ i = v then (1 / 2 : ℝ) • (z u + z v) else z i⟫_ℝ -
                  ‖if i = u ∨ i = v then (1 / 2 : ℝ) • (z u + z v) else z i‖ ^ 2) = 0 := by
            rw [← sum_subset (subset_univ ({u, v} : Finset V))
              (fun i _ hi ↦ by rw [hzero_out i hi, sub_self])]
            rw [sum_pair huv]
            simp only [true_or, or_true, ↓reduceIte, real_inner_smul_right, inner_add_right,
              norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
              ← real_inner_self_eq_norm_sq, inner_add_left, real_inner_comm (z v) (z u)]
            ring
          exact sub_eq_zero.mp (by rw [← sum_sub_distrib]; exact hsub_eq)
      rw [hquad]
      have hce := gossipMatrix_consensusEnergy_eq (e a).1 (e a).2 x
      have havg_x : avgVec (mixVec (gossipMatrix (e a).1 (e a).2) x) = avgVec x :=
        avgVec_mixVec (gossipMatrix_isDoublyStochastic (e a).1 (e a).2).2 x
      have hrow_one : gossipMatrix (e a).1 (e a).2 *ᵥ (1 : V → ℝ) = 1 :=
        funext fun i ↦ by
          simpa [mulVec, dotProduct] using (gossipMatrix_isDoublyStochastic (e a).1 (e a).2).1.2 i
      have heq_z : ∑ i : V, ‖mixVec (gossipMatrix (e a).1 (e a).2) z i‖ ^ 2 =
          consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2) x) := by
        simp only [consensusEnergy, havg_x]
        refine sum_congr rfl fun i _ ↦ ?_
        congr 2
        have hconst := congrFun (mixVec_const hrow_one (avgVec x)) i
        simp only [z, mixVec] at hconst ⊢
        calc
          ∑ j : V, gossipMatrix (e a).1 (e a).2 i j • (x j - avgVec x)
            = ∑ j : V, gossipMatrix (e a).1 (e a).2 i j • x j -
                ∑ j : V, gossipMatrix (e a).1 (e a).2 i j • avgVec x := by
                  rw [← sum_sub_distrib]
                  exact sum_congr rfl fun j _ ↦ smul_sub _ _ _
          _ = mixVec (gossipMatrix (e a).1 (e a).2) x i - avgVec x := by
                rw [hconst]; rfl
      rw [heq_z, hce]
    simp_rw [hterm, mul_sub, sum_sub_distrib, ← sum_mul, hp_sum, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ ↦ by ring
  rw [hLHS, ← hinner_Wbar]
  have hCS : (∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ) ^ 2 ≤
      (∑ i : V, ‖z i‖ ^ 2) * (∑ i : V, ‖mixVec (expectedGossipMatrix p e) z i‖ ^ 2) := by
    have h1 : ∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ ≤
        ∑ i : V, ‖z i‖ * ‖mixVec (expectedGossipMatrix p e) z i‖ :=
      sum_le_sum fun i _ ↦ real_inner_le_norm (z i) (mixVec (expectedGossipMatrix p e) z i)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖z i‖)
      (fun i ↦ ‖mixVec (expectedGossipMatrix p e) z i‖)
    calc
      (∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ) ^ 2
        ≤ (∑ i : V, ‖z i‖ * ‖mixVec (expectedGossipMatrix p e) z i‖) ^ 2 := by
            by_cases hnn : 0 ≤ ∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ
            · exact pow_le_pow_left₀ hnn h1 2
            · exfalso
              apply hnn
              have hnonneg : 0 ≤ consensusEnergy x -
                  (1 / 2 : ℝ) * ∑ a : ι, (p a).toReal * ‖x (e a).1 - x (e a).2‖ ^ 2 := by
                have hce_nn : ∀ a : ι, 0 ≤ (p a).toReal *
                    consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2) x) :=
                  fun a ↦ mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun i _ ↦ sq_nonneg _)
                rw [← hLHS]
                exact sum_nonneg fun a _ ↦ hce_nn a
              linarith [hinner_Wbar]
      _ ≤ (∑ i : V, ‖z i‖ ^ 2) * (∑ i : V, ‖mixVec (expectedGossipMatrix p e) z i‖ ^ 2) := h2
  have hspec := hGap.hilbert_contraction hz_sum
  have hsq : (∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ) ^ 2 ≤
      (ρ * consensusEnergy x) ^ 2 := by
    calc
      (∑ i : V, ⟪z i, mixVec (expectedGossipMatrix p e) z i⟫_ℝ) ^ 2
        ≤ consensusEnergy x * ∑ i : V, ‖mixVec (expectedGossipMatrix p e) z i‖ ^ 2 := hCS
      _ ≤ consensusEnergy x * (ρ ^ 2 * consensusEnergy x) :=
            mul_le_mul_of_nonneg_left hspec (sum_nonneg fun i _ ↦ sq_nonneg _)
      _ = (ρ * consensusEnergy x) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hGap.2.2.1 (sum_nonneg fun i _ ↦ sq_nonneg _))

/-- **Randomized gossip expected contraction (`[boyd2006]`).** Under i.i.d. edge selection with
distribution `p : PMF ι`, if the expected gossip matrix `E[W_e]` has spectral mixing factor
`ρ ∈ [0, 1)`, then the expected squared consensus energy decays geometrically as
`ρ ^ n * consensusEnergy x₀`. This differs from Theorem 3 in `[boyd2006]` by formulating expected
`consensusEnergy` contraction in an arbitrary real Hilbert space over `Measure.infinitePi`. -/
@[main_result, cite boyd2006 "Theorem 3, expected rate of randomized gossip" (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := inExpectation)
    (rate := "Expected squared consensus factor ρⁿ")]
theorem randomized_gossip_expected_contraction {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : PMF ι) (e : ι → V × V) {ρ : ℝ}
    (hGap : HasSpectralMixingGap (expectedGossipMatrix p e) ρ)
    (x₀ : V → H) (n : ℕ) :
    ∫ ω, consensusEnergy (gossipTrajectory e x₀ ω n)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤
      ρ ^ n * consensusEnergy x₀ := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
  have hrec := le_pow_mul_of_le_mul
    (u := fun k ↦ ∫ ω, consensusEnergy (gossipTrajectory e x₀ ω k) ∂μ) hGap.2.2.1 (fun k ↦ by
      have hstep : ∫ ω, consensusEnergy (gossipTrajectory e x₀ ω (k + 1)) ∂μ =
          ∫ ω, ∑ a : ι, (p a).toReal *
            consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2)
              (gossipTrajectory e x₀ ω k)) ∂μ := by
        have hh := integral_infinitePi_finPrefix_step (fun _ ↦ p) k
          (fun u a ↦
            consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2) (gossipPrefix e x₀ k u)))
        have hg : ∀ v, gossipTrajectory e x₀ v (k + 1) =
            mixVec (gossipMatrix (e (v k)).1 (e (v k)).2) (gossipTrajectory e x₀ v k) :=
          fun _ ↦ rfl
        simpa only [smul_eq_mul, hg, gossipTrajectory_eq_prefix] using hh
      rw [hstep]
      have hint1 : Integrable (fun ω ↦ ∑ a : ι, (p a).toReal *
            consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2)
              (gossipTrajectory e x₀ ω k))) μ := by
        simp_rw [gossipTrajectory_eq_prefix]
        exact integrable_infinitePi_finPrefix (fun _ ↦ p) k
          (fun u ↦ ∑ a : ι, (p a).toReal *
            consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2)
              (gossipPrefix e x₀ k u)))
      have hint2 : Integrable (fun ω ↦ ρ * consensusEnergy (gossipTrajectory e x₀ ω k)) μ := by
        simp_rw [gossipTrajectory_eq_prefix]
        exact integrable_infinitePi_finPrefix (fun _ ↦ p) k
          (fun u ↦ ρ * consensusEnergy (gossipPrefix e x₀ k u))
      calc
        ∫ ω, ∑ a : ι, (p a).toReal *
            consensusEnergy (mixVec (gossipMatrix (e a).1 (e a).2)
              (gossipTrajectory e x₀ ω k)) ∂μ
          ≤ ∫ ω, ρ * consensusEnergy (gossipTrajectory e x₀ ω k) ∂μ :=
              integral_mono hint1 hint2 fun ω ↦
                expectedGossipMatrix_consensus_decrease p e hGap (gossipTrajectory e x₀ ω k)
        _ = ρ * ∫ ω, consensusEnergy (gossipTrajectory e x₀ ω k) ∂μ := integral_const_mul _ _) n
  have h0 : ∫ ω, consensusEnergy (gossipTrajectory e x₀ ω 0) ∂μ = consensusEnergy x₀ := by
    have hg0 : ∀ v, gossipTrajectory e x₀ v 0 = x₀ := fun _ ↦ rfl
    simp [hg0, integral_const]
  simpa only [h0] using hrec

/-- Uniform distribution over all ordered adjacent pairs of a simple graph with at least one
edge. -/
noncomputable def uniformDirectedEdgePMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : Nonempty {p : V × V // G.Adj p.1 p.2}) : PMF {p : V × V // G.Adj p.1 p.2} :=
  PMF.ofFintype (fun _ ↦ (Fintype.card {p : V × V // G.Adj p.1 p.2} : ENNReal)⁻¹) (by
    have hpos : 0 < Fintype.card {p : V × V // G.Adj p.1 p.2} := Fintype.card_pos_iff.mpr hE
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _))

/-- Uniform randomized gossip over all ordered adjacent pairs of a connected graph `G`
contracts expected squared consensus energy at explicit rate `(1 - λ₂(G) / |E_ord|) ^ n`
(`[boyd2006]`). -/
@[main_result, cite boyd2006 "Section III, uniform gossip and Laplacian spectral gap"
  (relation := specializes),
  convergence (problem := general) (algorithm := consensus) (mode := inExpectation)
    (rate := "Expected squared consensus factor (1 − λ₂(G)/|E_ord|)ⁿ")]
theorem randomized_gossip_graph_rate (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace {p : V × V // G.Adj p.1 p.2}]
    [MeasurableSingletonClass {p : V × V // G.Adj p.1 p.2}]
    (hE : Nonempty {p : V × V // G.Adj p.1 p.2})
    (x₀ : V → H) (n : ℕ) :
    let E_ord := {p : V × V // G.Adj p.1 p.2}
    let p := uniformDirectedEdgePMF G hE
    let m := (Fintype.card E_ord : ℝ)
    ∫ ω, consensusEnergy (gossipTrajectory (fun a : E_ord ↦ a.1) x₀ ω n)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤
      (1 - algebraicConnectivity G / m) ^ n * consensusEnergy x₀ := by
  intro E_ord p m
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hE)
  have hWbar : expectedGossipMatrix p (fun a : E_ord ↦ a.1) =
      laplacianMixingMatrix G (1 / m) := by
    ext i j
    simp only [expectedGossipMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hp_val (a : E_ord) : (p a).toReal = m⁻¹ := by
      dsimp [p, uniformDirectedEdgePMF, m, E_ord]
      simp [ENNReal.toReal_inv]
    simp_rw [hp_val, ← mul_sum, one_div]
    by_cases hij : i = j
    · subst hij
      have hterm (a : E_ord) : gossipMatrix a.1.1 a.1.2 i i =
          1 - if a.1.1 = i ∨ a.1.2 = i then (1 / 2 : ℝ) else 0 := by
        have hne : a.1.1 ≠ a.1.2 := a.2.ne
        dsimp [gossipMatrix]
        simp only [hne, ↓reduceIte]
        by_cases hmem : a.1.1 = i ∨ a.1.2 = i
        · have hmem' : i = a.1.1 ∨ i = a.1.2 := by tauto
          simp [hmem, hmem']; norm_num
        · have hmem' : ¬(i = a.1.1 ∨ i = a.1.2) := by tauto
          simp [hmem, hmem']
      simp_rw [hterm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      have hcnt : ∑ a : E_ord, (if a.1.1 = i ∨ a.1.2 = i then (1 / 2 : ℝ) else 0) =
          (G.degree i : ℝ) := by
        have hdisj (a : E_ord) : (if a.1.1 = i ∨ a.1.2 = i then (1 / 2 : ℝ) else 0) =
            (if a.1.1 = i then (1 / 2 : ℝ) else 0) + (if a.1.2 = i then (1 / 2 : ℝ) else 0) := by
          by_cases h1 : a.1.1 = i <;> by_cases h2 : a.1.2 = i
          · exact absurd (h1.trans h2.symm) a.2.ne
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp_rw [hdisj, sum_add_distrib]
        have hleft : ∑ a : E_ord, (if a.1.1 = i then (1 / 2 : ℝ) else 0) =
            (G.degree i : ℝ) / 2 := by
          have heq : Finset.card (Finset.univ.filter fun a : E_ord ↦ a.1.1 = i) =
              G.degree i := by
            rw [← G.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun a _ ↦ a.1.2) ?_ ?_ ?_
            · intro a ha
              rw [mem_filter] at ha
              exact (G.mem_neighborFinset i a.1.2).mpr (ha.2 ▸ a.2)
            · intro a1 ha1 a2 ha2 h12
              rw [mem_filter] at ha1 ha2
              exact Subtype.ext (Prod.ext (ha1.2.trans ha2.2.symm) h12)
            · intro v hv
              have hadj : G.Adj i v := (G.mem_neighborFinset i v).mp hv
              exact ⟨⟨(i, v), hadj⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          simp [sum_ite, heq, div_eq_mul_inv, mul_comm]
        have hright : ∑ a : E_ord, (if a.1.2 = i then (1 / 2 : ℝ) else 0) =
            (G.degree i : ℝ) / 2 := by
          have heq : Finset.card (Finset.univ.filter fun a : E_ord ↦ a.1.2 = i) =
              G.degree i := by
            rw [← G.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun a _ ↦ a.1.1) ?_ ?_ ?_
            · intro a ha
              rw [mem_filter] at ha
              exact (G.mem_neighborFinset i a.1.1).mpr ((ha.2 ▸ a.2).symm)
            · intro a1 ha1 a2 ha2 h12
              rw [mem_filter] at ha1 ha2
              exact Subtype.ext (Prod.ext h12 (ha1.2.trans ha2.2.symm))
            · intro v hv
              have hadj : G.Adj v i := ((G.mem_neighborFinset i v).mp hv).symm
              exact ⟨⟨(v, i), hadj⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
          simp [sum_ite, heq, div_eq_mul_inv, mul_comm]
        rw [hleft, hright]
        ring
      rw [hcnt]
      have hcard : (m : ℝ)⁻¹ * (Fintype.card {p : V × V // G.Adj p.1 p.2} : ℝ) = 1 := by
        dsimp [m, E_ord]
        exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos_iff.mpr hE).ne')
      rw [mul_sub, hcard]
      simp [laplacianMixingMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, m]
    · have hterm (a : E_ord) : gossipMatrix a.1.1 a.1.2 i j =
          if (a.1 = (i, j) ∨ a.1 = (j, i)) then (1 / 2 : ℝ) else 0 := by
        have hne : a.1.1 ≠ a.1.2 := a.2.ne
        dsimp [gossipMatrix]
        simp only [hne, ↓reduceIte]
        by_cases hp : a.1 = (i, j) ∨ a.1 = (j, i)
        · have h1 : (i = a.1.1 ∨ i = a.1.2) ∧ (j = a.1.1 ∨ j = a.1.2) := by
            rcases hp with h | h <;> simp [h]
          simp [hp, h1]
        · have h1 : ¬((i = a.1.1 ∨ i = a.1.2) ∧ (j = a.1.1 ∨ j = a.1.2)) := by
            rintro ⟨hi, hj⟩
            apply hp
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
            · exact absurd rfl hij
            · exact Or.inl (Prod.ext rfl rfl)
            · exact Or.inr (Prod.ext rfl rfl)
            · exact absurd rfl hij
          simp [hp, h1, hij]
      simp_rw [hterm]
      by_cases hadj : G.Adj i j
      · have hpair : ∑ a : E_ord, (if a.1 = (i, j) ∨ a.1 = (j, i) then (1 / 2 : ℝ) else 0) = 1 := by
          let a1 : E_ord := ⟨(i, j), hadj⟩
          let a2 : E_ord := ⟨(j, i), hadj.symm⟩
          have ha12 : a1 ≠ a2 := fun h ↦ hij (congrArg (fun x : E_ord ↦ x.1.1) h)
          have hsub : ({a1, a2} : Finset E_ord) ⊆ univ := subset_univ _
          rw [← sum_subset hsub]
          · rw [sum_pair ha12]
            simp [a1, a2]
            norm_num
          · intro a _ ha_mem
            simp only [mem_insert, mem_singleton, not_or] at ha_mem
            have h1 : a.1 ≠ (i, j) := fun h ↦ ha_mem.1 (Subtype.ext h)
            have h2 : a.1 ≠ (j, i) := fun h ↦ ha_mem.2 (Subtype.ext h)
            simp [h1, h2]
        rw [hpair]
        simp [laplacianMixingMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, hij, hadj]
      · have hzero : ∑ a : E_ord, (if a.1 = (i, j) ∨ a.1 = (j, i) then (1 / 2 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun a _ ↦ ?_
          split_ifs with h
          · rcases h with h1 | h2
            · exact absurd (by simpa [h1] using a.2) hadj
            · exact absurd (by simpa [h2] using a.2.symm) hadj
          · rfl
        rw [hzero]
        simp [laplacianMixingMatrix, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix, hij, hadj]
  have hlamMax_le : (1 / m) * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ ≤ 1 := by
    let hL := G.isHermitian_lapMatrix (R := ℝ)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let imax : V := e ⟨0, by omega⟩
    let v := (hL.eigenvectorBasis imax).ofLp
    have hv_norm : ∑ i : V, v i ^ 2 = 1 := by
      have hn := hL.eigenvectorBasis.orthonormal.1 imax
      rw [EuclideanSpace.norm_eq] at hn
      have hsq := congrArg (· ^ 2) hn
      simpa [Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _), Real.norm_eq_abs, sq_abs] using hsq
    have hquad_nn : 0 ≤ dotProduct v (expectedGossipMatrix p (fun a : E_ord ↦ a.1) *ᵥ v) := by
      simp only [expectedGossipMatrix, dotProduct, mulVec]
      simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul, mul_sum]
      have hterm (a : E_ord) :
          ∑ i : V, ∑ j : V, v i * ((p a).toReal * gossipMatrix a.1.1 a.1.2 i j * v j) =
            (p a).toReal * (∑ i : V, (mixVec (gossipMatrix a.1.1 a.1.2) v i) ^ 2) := by
        have hquad_a : ∑ i : V, v i * (gossipMatrix a.1.1 a.1.2 *ᵥ v) i =
            ∑ i : V, (mixVec (gossipMatrix a.1.1 a.1.2) v i) ^ 2 := by
          have hsub : ∑ i : V, (v i * (gossipMatrix a.1.1 a.1.2 *ᵥ v) i -
              (mixVec (gossipMatrix a.1.1 a.1.2) v i) ^ 2) = 0 := by
            set u := a.1.1
            set w := a.1.2
            have huv : u ≠ w := a.2.ne
            have hchange (i : V) : (gossipMatrix u w *ᵥ v) i = mixVec (gossipMatrix u w) v i := rfl
            simp_rw [hchange, mixVec_gossipMatrix]
            rw [← sum_subset (subset_univ ({u, w} : Finset V)) (fun i _ hi ↦ by
              simp only [mem_insert, mem_singleton, not_or] at hi
              simp only [not_or.mpr hi, ↓reduceIte]; ring)]
            rw [sum_pair huv]
            simp only [true_or, or_true, ↓reduceIte, smul_eq_mul]
            ring
          exact sub_eq_zero.mp (by rw [← sum_sub_distrib]; exact hsub)
        rw [← hquad_a, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [mulVec, dotProduct, mul_sum]
        refine sum_congr rfl fun j _ ↦ by ring
      have hterm' : ∑ a : E_ord, ∑ i : V, ∑ j : V,
            v i * ((p a).toReal * gossipMatrix a.1.1 a.1.2 i j * v j) =
          ∑ a : E_ord, (p a).toReal * ∑ i : V, (mixVec (gossipMatrix a.1.1 a.1.2) v i) ^ 2 :=
        sum_congr rfl fun a _ ↦ hterm a
      calc
        0 ≤ ∑ a : E_ord, (p a).toReal * ∑ i : V, (mixVec (gossipMatrix a.1.1 a.1.2) v i) ^ 2 :=
            sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun i _ ↦ sq_nonneg _)
        _ = ∑ a : E_ord, ∑ i : V, ∑ j : V,
              v i * ((p a).toReal * gossipMatrix a.1.1 a.1.2 i j * v j) := hterm'.symm
        _ = ∑ i : V, ∑ a : E_ord, ∑ j : V,
              v i * ((p a).toReal * gossipMatrix a.1.1 a.1.2 i j * v j) := sum_comm
        _ = ∑ i : V, ∑ j : V, ∑ a : E_ord,
              v i * ((p a).toReal * gossipMatrix a.1.1 a.1.2 i j * v j) := by
            refine sum_congr rfl fun i _ ↦ sum_comm
    rw [hWbar] at hquad_nn
    have hlam_eq :
        laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ = hL.eigenvalues imax := by
      simp only [laplacianEigenvaluesAsc, IsHermitian.eigenvalues, imax, e]
      rw [Equiv.symm_apply_apply]
      exact congrArg hL.eigenvalues₀ (Fin.ext (by dsimp; omega))
    have hquad_val : dotProduct v (laplacianMixingMatrix G (1 / m) *ᵥ v) =
        1 - (1 / m) * hL.eigenvalues imax := by
      have hLv : G.lapMatrix ℝ *ᵥ v = hL.eigenvalues imax • v := hL.mulVec_eigenvectorBasis imax
      have hWv : laplacianMixingMatrix G (1 / m) *ᵥ v =
          (1 - (1 / m) * hL.eigenvalues imax) • v := by
        ext i
        simp [laplacianMixingMatrix, sub_mulVec, one_mulVec, Matrix.smul_mulVec, hLv]
        ring
      rw [hWv, dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = 1 := by
        simpa [dotProduct, sq] using hv_norm
      rw [hvv, mul_one]
    rw [hquad_val] at hquad_nn
    rw [hlam_eq]
    linarith
  have hlamMax_lt : (1 / m) * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ < 2 := by
    linarith
  have hGap := laplacian_mixing_spectral_gap G hV hconn (div_pos one_pos hm_pos) hlamMax_lt
  rw [← hWbar] at hGap
  have hρ_eq : max (1 - (1 / m) * algebraicConnectivity G)
      ((1 / m) * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ - 1) =
      1 - algebraicConnectivity G / m := by
    have hlam2_nn : 0 ≤ algebraicConnectivity G := algebraicConnectivity_nonneg G
    have h1 :
        (1 / m) * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ - 1 ≤ 0 := by linarith
    have h2 : 0 ≤ 1 - (1 / m) * algebraicConnectivity G := by
      have : (1 / m) * algebraicConnectivity G ≤
          (1 / m) * laplacianEigenvaluesAsc G ⟨Fintype.card V - 1, by omega⟩ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have heq : algebraicConnectivity G = laplacianEigenvaluesAsc G ⟨1, by omega⟩ := by
          simp [algebraicConnectivity, hV]
        rw [heq]
        exact laplacianEigenvaluesAsc_monotone G (by change 1 ≤ Fintype.card V - 1; omega)
      linarith
    rw [max_eq_left (le_trans h1 h2)]
    ring
  rw [← hρ_eq]
  exact randomized_gossip_expected_contraction p (fun a : E_ord ↦ a.1) hGap x₀ n

end RandomizedGossip

end OptimizationDynamics
