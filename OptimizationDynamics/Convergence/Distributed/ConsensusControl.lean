/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
import OptimizationDynamics.Distributed.GradientHelpers
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Multi-Agent Consensus Control (`21.22`)

This module formalizes continuous-time multi-agent consensus control dynamics over an undirected
network `G : SimpleGraph V` and an arbitrary real Hilbert space `H` (`[olfatisaber2004]`):
- `IsContinuousConsensus` and `continuous_consensus_exponential_convergence`: proves exponential
  decay `consensusEnergy (x t) ≤ exp (-2 * algebraicConnectivity G * t) * consensusEnergy (x 0)`
  along `x'_i(t) = -∑_j L_{ij} x_j(t)`, together with `avgVec (x t) = avgVec (x 0)`.
- `IsPinningConsensus` and `leader_follower_pinning_exponential_convergence`: proves exponential
  tracking `∑_i ‖x_i(t) - x_ref‖² ≤ exp (-2 * λ_pin * t) * ∑_i ‖x_i(0) - x_ref‖²` of a static
  leader reference `x_ref : H` under nonnegative pinning gains `c_i ≥ 0` with `c_{i₀} > 0`, with
  explicit spectral decay rate
  `λ_pin = (c i₀ * algebraicConnectivity G) / (|V| * (2 * c i₀ + algebraicConnectivity G))`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed
open scoped InnerProductSpace

section ContinuousConsensus

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous-time Laplacian consensus protocol (`[olfatisaber2004]`): each agent `i : V` evolves
on `[0, ∞)` according to `dx_i/dt = -∑_j L_{ij} x_j(t) = -∑_{j ∼ i} (x_i(t) - x_j(t))`. -/
def IsContinuousConsensus (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ → V → H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V,
    HasDerivAt (fun s ↦ x s i) (-(∑ j : V, G.lapMatrix ℝ i j • x t j)) t

/-- Continuous-time leader-follower pinning consensus protocol (`[olfatisaber2004]`): agents track
a static reference `x_ref : H` with pinning gains `c : V → ℝ` via
`dx_i/dt = -∑_j L_{ij} x_j(t) - c_i (x_i(t) - x_ref)`. -/
def IsPinningConsensus (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) (x_ref : H)
    (x : ℝ → V → H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V,
    HasDerivAt (fun s ↦ x s i)
      (-(∑ j : V, G.lapMatrix ℝ i j • x t j) - c i • (x t i - x_ref)) t

omit [Nonempty V] in
private lemma cc_lapMatrix_sum_smul_eq_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → H) (i : V) :
    ∑ j : V, G.lapMatrix ℝ i j • z j = ∑ j : V, if G.Adj i j then z i - z j else 0 := by
  have h1 : ∀ j : V, G.lapMatrix ℝ i j =
      if i = j then (G.degree i : ℝ) else if G.Adj i j then -1 else 0 := fun j ↦ by
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    · by_cases hadj : G.Adj i j <;>
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, hadj]
  simp_rw [h1]
  have hdiag : (∑ j : V, (if i = j then (G.degree i : ℝ) else if G.Adj i j then (-1 : ℝ) else 0) •
        z j) =
      (G.degree i : ℝ) • z i + ∑ j ∈ Finset.univ.erase i,
        (if G.Adj i j then (-1 : ℝ) else 0) • z j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]
  have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne', Finset.mem_univ j⟩
  have hdeg : (G.degree i : ℝ) • z i = ∑ j ∈ G.neighborFinset i, z i := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      ← Nat.cast_smul_eq_nsmul ℝ (G.degree i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then (-1 : ℝ) else 0) • z j =
      ∑ j ∈ G.neighborFinset i, (-z j) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
      simp [hadj]
    · intro j _ hnot
      have hna : ¬ G.Adj i j := fun ha ↦ hnot ((G.mem_neighborFinset i j).mpr ha)
      simp [hna]
  have hrhs : (∑ j : V, if G.Adj i j then z i - z j else 0) =
      ∑ j ∈ G.neighborFinset i, (z i - z j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(G.mem_neighborFinset i j).mp hj]
    · intro j _ hnot
      have hna : ¬ G.Adj i j := fun ha ↦ hnot ((G.mem_neighborFinset i j).mpr ha)
      simp [hna]
  rw [hdiag, hdeg, hoff, hrhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by abel

omit [Nonempty V] in
private lemma cc_sum_lapMatrix_smul_zero (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → H) :
    ∑ i : V, ∑ j : V, G.lapMatrix ℝ i j • z j = 0 := by
  simp_rw [cc_lapMatrix_sum_smul_eq_adj]
  have hflip : ∑ i : V, ∑ j : V, (if G.Adj i j then z i - z j else 0) =
      ∑ j : V, ∑ i : V, (if G.Adj i j then z i - z j else 0) := Finset.sum_comm
  have hneg : ∑ j : V, ∑ i : V, (if G.Adj i j then z i - z j else 0) =
      -(∑ i : V, ∑ j : V, (if G.Adj i j then z i - z j else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      simp [hadj, hadj']
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have h2 : (∑ i : V, ∑ j : V, (if G.Adj i j then z i - z j else 0)) +
      (∑ i : V, ∑ j : V, (if G.Adj i j then z i - z j else 0)) = 0 := by
    conv_rhs => rw [← add_neg_cancel (∑ i : V, ∑ j : V, (if G.Adj i j then z i - z j else 0))]
    conv_lhs => rhs; rw [hflip, hneg]
  have hhalf := congrArg ((1 / 2 : ℝ) • ·) h2
  rw [smul_add, ← add_smul, smul_zero] at hhalf
  norm_num at hhalf
  exact hhalf

omit [Nonempty V] in
private lemma cc_lapMatrix_smul_shift (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → H)
    (c : H) (i : V) :
    ∑ j : V, G.lapMatrix ℝ i j • (z j - c) = ∑ j : V, G.lapMatrix ℝ i j • z j := by
  rw [cc_lapMatrix_sum_smul_eq_adj, cc_lapMatrix_sum_smul_eq_adj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private lemma cc_hilbert_rayleigh_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V → H} (hz : ∑ i : V, z i = 0) :
    algebraicConnectivity G * ∑ i : V, ‖z i‖ ^ 2 ≤
      ∑ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪z i, z j⟫_ℝ := by
  classical
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range z)
  have : FiniteDimensional ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range z)
  let u := stdOrthonormalBasis ℝ S
  let zS : V → S := fun i ↦ ⟨z i, Submodule.subset_span (Set.mem_range_self i)⟩
  let y (k : Fin (Module.finrank ℝ S)) (i : V) : ℝ := ⟪u k, zS i⟫_ℝ
  have hy_zero : ∀ k, ∑ i : V, y k i = 0 := fun k ↦ by
    have hsum_zS : ∑ i : V, zS i = 0 := Subtype.ext (by simp [zS, hz])
    simp only [y, ← inner_sum, hsum_zS, inner_zero_right]
  have hscalar : ∀ k, algebraicConnectivity G * ∑ i : V, y k i ^ 2 ≤
      dotProduct (y k) (Matrix.mulVec (G.lapMatrix ℝ) (y k)) :=
    fun k ↦ laplacian_rayleigh_quotient_lower_bound G (hy_zero k)
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hscalar k
  have hnorm_parse : ∀ i : V, ∑ k : Fin (Module.finrank ℝ S), y k i ^ 2 = ‖z i‖ ^ 2 := fun i ↦ by
    have hp := u.sum_inner_mul_inner (zS i) (zS i)
    have h1 : ∑ k : Fin (Module.finrank ℝ S), ⟪zS i, u k⟫_ℝ * ⟪u k, zS i⟫_ℝ =
        ∑ k : Fin (Module.finrank ℝ S), y k i ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : ⟪zS i, u k⟫_ℝ = y k i := real_inner_comm _ _
        rw [hk]; dsimp only [y]; ring
    rw [h1] at hp
    simpa [zS, real_inner_self_eq_norm_sq] using hp
  have hinner_parse : ∀ i j : V,
      ∑ k : Fin (Module.finrank ℝ S), y k i * y k j = ⟪z i, z j⟫_ℝ := fun i j ↦ by
    have hp := u.sum_inner_mul_inner (zS i) (zS j)
    have h1 : ∑ k : Fin (Module.finrank ℝ S), ⟪zS i, u k⟫_ℝ * ⟪u k, zS j⟫_ℝ =
        ∑ k : Fin (Module.finrank ℝ S), y k i * y k j :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : ⟪zS i, u k⟫_ℝ = y k i := real_inner_comm _ _
        rw [hk]
    rw [h1] at hp
    simpa [zS] using hp
  have hL_eq : ∑ k : Fin (Module.finrank ℝ S),
        algebraicConnectivity G * ∑ i : V, y k i ^ 2 =
      algebraicConnectivity G * ∑ i : V, ‖z i‖ ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hnorm_parse i
  have hR_eq : ∑ k : Fin (Module.finrank ℝ S),
        dotProduct (y k) (Matrix.mulVec (G.lapMatrix ℝ) (y k)) =
      ∑ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪z i, z j⟫_ℝ := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∑ k : Fin (Module.finrank ℝ S), y k i * (G.lapMatrix ℝ i j * y k j) =
        G.lapMatrix ℝ i j * ∑ k : Fin (Module.finrank ℝ S), y k i * y k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hterm, hinner_parse i j]
  rwa [hL_eq, hR_eq] at hsum

omit [DecidableEq V] in
private lemma cc_gronwall_nonneg {E : ℝ → ℝ} {α : ℝ}
    (hderiv : ∀ t : ℝ, 0 ≤ t → ∃ E', HasDerivAt E E' t ∧ E' ≤ -α * E t)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ Real.exp (-α * t) * E 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * E s
  have hg_deriv : ∀ s : ℝ, 0 ≤ s → ∃ g', HasDerivAt g g' s ∧ g' ≤ 0 := fun s hs ↦ by
    obtain ⟨E', hE', hle⟩ := hderiv s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s := by
      simpa [mul_comm] using (hasDerivAt_id s |>.const_mul α).exp
    have hprod := hexp.mul hE'
    refine ⟨Real.exp (α * s) * (α * E s + E'), ?_, ?_⟩
    · convert hprod using 1; ring
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun s hs ↦ by
    obtain ⟨g', hg', _⟩ := hg_deriv s hs
    exact hg'.continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hg_cont ?_ ?_
    · intro s hs
      obtain ⟨g', hg', _⟩ := hg_deriv s (interior_subset hs)
      exact hg'.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨g', hg', hg'_le⟩ := hg_deriv s (interior_subset hs)
      rw [hg'.deriv]
      exact hg'_le
  have hle0 : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [g] at hle0
  rw [mul_zero, Real.exp_zero, one_mul] at hle0
  have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle0 hexp_pos.le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  simpa [neg_add_cancel, Real.exp_zero, one_mul] using hmul

/-- **Exponential convergence of continuous-time multi-agent consensus (`[olfatisaber2004]`,
Theorem 2)** over an arbitrary undirected connected simple graph `G` and an arbitrary real Hilbert
space `H`: along `dx_i/dt = -∑_j L_{ij} x_j(t)`, the average state `avgVec (x t)` is conserved
(`avgVec (x t) = avgVec (x 0)`) and the consensus energy decays exponentially at rate
`2 * algebraicConnectivity G`:
`consensusEnergy (x t) ≤ Real.exp (-2 * algebraicConnectivity G * t) * consensusEnergy (x 0)`. -/
@[main_result,
  cite olfatisaber2004 "Theorem 2, Exponential consensus at algebraic connectivity rate"
    (relation := exact),
  convergence (problem := general) (algorithm := consensus) (mode := flowTracking)
    (rate := "Exponential decay exp (−2 λ₂(G) t)")]
theorem continuous_consensus_exponential_convergence (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected)
    {x : ℝ → V → H} (hcc : IsContinuousConsensus G x) {t : ℝ} (ht : 0 ≤ t) :
    avgVec (x t) = avgVec (x 0) ∧
      consensusEnergy (x t) ≤
        Real.exp (-2 * algebraicConnectivity G * t) * consensusEnergy (x 0) := by
  have _hpos : 0 < algebraicConnectivity G :=
    (algebraic_connectivity_pos_iff_connected G hV).mpr hconn
  have havg_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r ↦ avgVec (x r)) 0 s := fun s hs ↦ by
    have hsum : HasDerivAt (fun r ↦ ∑ i : V, x r i)
        (∑ i : V, -(∑ j : V, G.lapMatrix ℝ i j • x s j)) s :=
      HasDerivAt.fun_sum fun i _ ↦ hcc s hs i
    have hsm : HasDerivAt (fun r ↦ avgVec (x r))
        ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, -(∑ j : V, G.lapMatrix ℝ i j • x s j)) s :=
      hsum.const_smul (Fintype.card V : ℝ)⁻¹
    have hzero : (Fintype.card V : ℝ)⁻¹ •
        ∑ i : V, -(∑ j : V, G.lapMatrix ℝ i j • x s j) = 0 := by
      rw [Finset.sum_neg_distrib, cc_sum_lapMatrix_smul_zero, neg_zero, smul_zero]
    rwa [hzero] at hsm
  have havg_const : ∀ s : ℝ, 0 ≤ s → avgVec (x s) = avgVec (x 0) := fun s hs ↦ by
    have hderiv_n : ∀ r : ℝ, 0 ≤ r → ∃ E',
        HasDerivAt (fun u ↦ ‖avgVec (x u) - avgVec (x 0)‖ ^ 2) E' r ∧
          E' ≤ -(0 : ℝ) * ‖avgVec (x r) - avgVec (x 0)‖ ^ 2 := fun r hr ↦ by
      have hd1 := (havg_deriv r hr).sub_const (avgVec (x 0))
      have hd2 := hd1.inner ℝ hd1
      have hfn : (fun u ↦ ‖avgVec (x u) - avgVec (x 0)‖ ^ 2) =
          fun u ↦ ⟪avgVec (x u) - avgVec (x 0), avgVec (x u) - avgVec (x 0)⟫_ℝ := by
        ext u; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfn]
      simp only [inner_zero_left, inner_zero_right, add_zero] at hd2
      exact ⟨0, hd2, by simp⟩
    have hle := cc_gronwall_nonneg hderiv_n hs
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (avgVec (x s) - avgVec (x 0))]) (norm_nonneg _)))
  refine ⟨havg_const t ht, ?_⟩
  let xBar : H := avgVec (x 0)
  have hE_eq : ∀ s : ℝ, 0 ≤ s → consensusEnergy (x s) = ∑ i : V, ‖x s i - xBar‖ ^ 2 :=
    fun s hs ↦ by simp only [consensusEnergy, havg_const s hs, xBar]
  rw [hE_eq t ht, hE_eq 0 le_rfl]
  have hderiv : ∀ s : ℝ, 0 ≤ s → ∃ E',
      HasDerivAt (fun r ↦ ∑ i : V, ‖x r i - xBar‖ ^ 2) E' s ∧
        E' ≤ -(2 * algebraicConnectivity G) * ∑ i : V, ‖x s i - xBar‖ ^ 2 := fun s hs ↦ by
    have hi : ∀ i : V, HasDerivAt (fun r ↦ ‖x r i - xBar‖ ^ 2)
        (-2 * ∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - xBar, x s j - xBar⟫_ℝ) s := fun i ↦ by
      have hd1 := (hcc s hs i).sub_const xBar
      have hd2 := hd1.inner ℝ hd1
      have hfn : (fun r ↦ ‖x r i - xBar‖ ^ 2) = fun r ↦ ⟪x r i - xBar, x r i - xBar⟫_ℝ := by
        ext r; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfn]
      have hshift := cc_lapMatrix_smul_shift G (x s) xBar i
      have hsum1 : ⟪x s i - xBar, -(∑ j : V, G.lapMatrix ℝ i j • x s j)⟫_ℝ =
          -(∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - xBar, x s j - xBar⟫_ℝ) := by
        rw [← hshift, inner_neg_right, inner_sum]
        simp_rw [real_inner_smul_right]
      have hsum2 : ⟪-(∑ j : V, G.lapMatrix ℝ i j • x s j), x s i - xBar⟫_ℝ =
          -(∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - xBar, x s j - xBar⟫_ℝ) := by
        rw [real_inner_comm, hsum1]
      have heq_der : ⟪x s i - xBar, -(∑ j : V, G.lapMatrix ℝ i j • x s j)⟫_ℝ +
            ⟪-(∑ j : V, G.lapMatrix ℝ i j • x s j), x s i - xBar⟫_ℝ =
          -2 * ∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - xBar, x s j - xBar⟫_ℝ := by
        rw [hsum1, hsum2]; ring
      rwa [heq_der] at hd2
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
    refine ⟨∑ i : V, (-2 * ∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - xBar, x s j - xBar⟫_ℝ), hsum, ?_⟩
    rw [← Finset.mul_sum]
    have hz_sum : ∑ i : V, (x s i - xBar) = 0 := by
      dsimp only [xBar]; rw [← havg_const s hs]; exact sum_sub_avgVec (x s)
    have hray := cc_hilbert_rayleigh_lower_bound G hz_sum
    linarith
  have hg := cc_gronwall_nonneg hderiv ht
  simpa [neg_mul] using hg

/-- **Exponential tracking in leader-follower pinning consensus (`[olfatisaber2004]`):** for a
connected graph `G` (`|V| ≥ 2`) with nonnegative pinning gains `c i ≥ 0` and at least one
pinned leader agent `c i₀ > 0`, trajectories of `IsPinningConsensus G c x_ref x` converge
exponentially to `x_ref` in an arbitrary real Hilbert space `H` at explicit spectral rate
`λ_pin = (c i₀ * algebraicConnectivity G) / (|V| * (2 * c i₀ + algebraicConnectivity G)) > 0`.
This theorem differs from `[olfatisaber2004]` Theorem 3 by proving an explicit closed-form
Rayleigh lower bound on the pinned graph Laplacian over an arbitrary real Hilbert space `H`. -/
@[main_result, cite olfatisaber2004 "Theorem 3, Leader-follower pinning consensus"
    (relation := adapted),
  convergence (problem := general) (algorithm := consensus) (mode := flowTracking)
    (rate := "Exponential decay exp (−2 λ_pin t)")]
theorem leader_follower_pinning_exponential_convergence (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hconn : G.Connected)
    {c : V → ℝ} (hc_nn : ∀ i, 0 ≤ c i) (i₀ : V) (hc₀ : 0 < c i₀) (x_ref : H)
    {x : ℝ → V → H} (hpin : IsPinningConsensus G c x_ref x) {t : ℝ} (ht : 0 ≤ t) :
    let lam2 := algebraicConnectivity G
    let lamPin := (c i₀ * lam2) / ((Fintype.card V : ℝ) * (2 * c i₀ + lam2))
    ∑ i : V, ‖x t i - x_ref‖ ^ 2 ≤ Real.exp (-2 * lamPin * t) * ∑ i : V, ‖x 0 i - x_ref‖ ^ 2 := by
  intro lam2 lamPin
  have hlam2_pos : 0 < lam2 := (algebraic_connectivity_pos_iff_connected G hV).mpr hconn
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hlamPin_pos : 0 < lamPin := by dsimp only [lamPin]; positivity
  have hpinned_rayleigh : ∀ z : V → H,
      lamPin * ∑ i : V, ‖z i‖ ^ 2 ≤
        (∑ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪z i, z j⟫_ℝ) +
          ∑ i : V, c i * ‖z i‖ ^ 2 := fun z ↦ by
    let zBar : H := avgVec z
    let w : V → H := fun i ↦ z i - zBar
    have hw_sum : ∑ i : V, w i = 0 := sum_sub_avgVec z
    have hpyth : ∑ i : V, ‖z i‖ ^ 2 = (Fintype.card V : ℝ) * ‖zBar‖ ^ 2 + ∑ i : V, ‖w i‖ ^ 2 := by
      have h1 := sum_norm_sub_eq_add z (0 : H)
      simp only [sub_zero, consensusEnergy] at h1
      dsimp only [zBar, w]
      linarith
    have hlap_eq : ∑ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪z i, z j⟫_ℝ =
        ∑ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪w i, w j⟫_ℝ := by
      have h1 : ∀ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪z i, z j⟫_ℝ =
          ⟪z i, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ := fun i ↦ by
        rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
      have h2 : ∀ i : V, ∑ j : V, G.lapMatrix ℝ i j * ⟪w i, w j⟫_ℝ =
          ⟪w i, ∑ j : V, G.lapMatrix ℝ i j • w j⟫_ℝ := fun i ↦ by
        rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
      simp_rw [h1, h2]
      have hs : ∀ i : V, ∑ j : V, G.lapMatrix ℝ i j • w j = ∑ j : V, G.lapMatrix ℝ i j • z j :=
        fun i ↦ cc_lapMatrix_smul_shift G z zBar i
      simp_rw [hs]
      have hsub : ∑ i : V, ⟪z i, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ -
          ∑ i : V, ⟪w i, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ =
          ⟪zBar, ∑ i : V, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i : V, ⟪z i, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ -
            ⟪w i, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ =
            ⟪zBar, ∑ j : V, G.lapMatrix ℝ i j • z j⟫_ℝ := fun i ↦ by
          dsimp only [w]; rw [← inner_sub_left, sub_sub_cancel]
        simp_rw [hterm, ← inner_sum]
      rw [cc_sum_lapMatrix_smul_zero, inner_zero_right] at hsub
      linarith
    have hray := cc_hilbert_rayleigh_lower_bound G hw_sum
    have hpin_ge : c i₀ * ‖z i₀‖ ^ 2 ≤ ∑ i : V, c i * ‖z i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hc_nn i) (sq_nonneg ‖z i‖)) (Finset.mem_univ i₀)
    let θ : ℝ := 1 + lam2 / (2 * c i₀)
    have hθ_gt1 : 1 < θ := by
      dsimp only [θ]; linarith [div_pos hlam2_pos (by positivity : 0 < 2 * c i₀)]
    have hθ_pos : 0 < θ := by linarith
    have hsplit_i₀ : z i₀ = zBar + w i₀ := by dsimp only [w]; abel
    have hlower : (1 - θ⁻¹) * ‖zBar‖ ^ 2 - (θ - 1) * ‖w i₀‖ ^ 2 ≤ ‖z i₀‖ ^ 2 := by
      rw [hsplit_i₀]
      have hsq : 0 ≤ θ⁻¹ * ‖zBar‖ ^ 2 + 2 * ⟪zBar, w i₀⟫_ℝ + θ * ‖w i₀‖ ^ 2 := by
        let s : ℝ := Real.sqrt θ
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hθ_pos
        have hs2 : s ^ 2 = θ := Real.sq_sqrt hθ_pos.le
        have hinv : (s⁻¹) ^ 2 = θ⁻¹ := by rw [inv_pow, hs2]
        have hnonneg : 0 ≤ ‖s⁻¹ • zBar + s • w i₀‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          Real.norm_of_nonneg hs_pos.le, real_inner_smul_left, real_inner_smul_right,
          mul_pow, mul_pow, hinv, hs2] at hnonneg
        have hcancel : s⁻¹ * (s * ⟪zBar, w i₀⟫_ℝ) = ⟪zBar, w i₀⟫_ℝ := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
        linarith
      rw [norm_add_sq_real]; linarith
    have h1θ : c i₀ * (1 - θ⁻¹) = (c i₀ * lam2) / (2 * c i₀ + lam2) := by
      dsimp only [θ]; field_simp [hc₀.ne', hlam2_pos.ne']; ring
    have hθ1 : c i₀ * (θ - 1) = lam2 / 2 := by
      dsimp only [θ]; field_simp [hc₀.ne']; ring
    have hc_lower : ((c i₀ * lam2) / (2 * c i₀ + lam2)) * ‖zBar‖ ^ 2 - (lam2 / 2) * ‖w i₀‖ ^ 2 ≤
        c i₀ * ‖z i₀‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hlower hc₀.le
      rw [mul_sub, ← mul_assoc, ← mul_assoc, h1θ, hθ1] at hm
      exact hm
    have hw_single : ‖w i₀‖ ^ 2 ≤ ∑ i : V, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ i₀)
    have hw_mul := mul_le_mul_of_nonneg_left hw_single (by positivity : 0 ≤ lam2 / 2)
    have hlamPin_w : lamPin ≤ lam2 / 2 := by
      dsimp only [lamPin]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hden : 2 * c i₀ ≤ (Fintype.card V : ℝ) * (2 * c i₀ + lam2) := by
        nlinarith [hn_ge1, hc₀, hlam2_pos]
      nlinarith [hden, hlam2_pos]
    have hmean_term : lamPin * ((Fintype.card V : ℝ) * ‖zBar‖ ^ 2) =
        ((c i₀ * lam2) / (2 * c i₀ + lam2)) * ‖zBar‖ ^ 2 := by
      dsimp only [lamPin]; field_simp [hn_pos.ne']
    have hw_term := mul_le_mul_of_nonneg_right hlamPin_w
      (Finset.sum_nonneg (s := (Finset.univ : Finset V)) fun i _ ↦ sq_nonneg ‖w i‖)
    have h_dist : lamPin * ∑ i : V, ‖z i‖ ^ 2 =
        lamPin * ((Fintype.card V : ℝ) * ‖zBar‖ ^ 2) + lamPin * ∑ i : V, ‖w i‖ ^ 2 := by
      rw [hpyth, mul_add]
    change lam2 * ∑ i : V, ‖w i‖ ^ 2 ≤ _ at hray
    linarith only [h_dist, hmean_term, hw_term, hlap_eq, hray, hpin_ge, hc_lower, hw_mul,
      show lam2 * ∑ i : V, ‖w i‖ ^ 2 - (lam2 / 2) * ∑ i : V, ‖w i‖ ^ 2 =
        (lam2 / 2) * ∑ i : V, ‖w i‖ ^ 2 from by ring]
  have hderiv : ∀ s : ℝ, 0 ≤ s → ∃ E',
      HasDerivAt (fun r ↦ ∑ i : V, ‖x r i - x_ref‖ ^ 2) E' s ∧
        E' ≤ -(2 * lamPin) * ∑ i : V, ‖x s i - x_ref‖ ^ 2 := fun s hs ↦ by
    have hi : ∀ i : V, HasDerivAt (fun r ↦ ‖x r i - x_ref‖ ^ 2)
        (-2 * (∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - x_ref, x s j - x_ref⟫_ℝ) -
          2 * (c i * ‖x s i - x_ref‖ ^ 2)) s := fun i ↦ by
      have hd1 := (hpin s hs i).sub_const x_ref
      have hd2 := hd1.inner ℝ hd1
      have hfn : (fun r ↦ ‖x r i - x_ref‖ ^ 2) = fun r ↦ ⟪x r i - x_ref, x r i - x_ref⟫_ℝ := by
        ext r; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfn]
      have hshift := cc_lapMatrix_smul_shift G (x s) x_ref i
      have hsum1 : ⟪x s i - x_ref,
          -(∑ j : V, G.lapMatrix ℝ i j • x s j) - c i • (x s i - x_ref)⟫_ℝ =
          -(∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - x_ref, x s j - x_ref⟫_ℝ) -
            c i * ‖x s i - x_ref‖ ^ 2 := by
        rw [inner_sub_right, ← hshift, inner_neg_right, inner_sum, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        simp_rw [real_inner_smul_right]
      have hsum2 : ⟪-(∑ j : V, G.lapMatrix ℝ i j • x s j) - c i • (x s i - x_ref),
          x s i - x_ref⟫_ℝ =
          -(∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - x_ref, x s j - x_ref⟫_ℝ) -
            c i * ‖x s i - x_ref‖ ^ 2 := by
        rw [real_inner_comm, hsum1]
      have heq_der : ⟪x s i - x_ref,
              -(∑ j : V, G.lapMatrix ℝ i j • x s j) - c i • (x s i - x_ref)⟫_ℝ +
            ⟪-(∑ j : V, G.lapMatrix ℝ i j • x s j) - c i • (x s i - x_ref), x s i - x_ref⟫_ℝ =
          -2 * (∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - x_ref, x s j - x_ref⟫_ℝ) -
            2 * (c i * ‖x s i - x_ref‖ ^ 2) := by
        rw [hsum1, hsum2]; ring
      rwa [heq_der] at hd2
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
    refine ⟨∑ i : V, (-2 * (∑ j : V, G.lapMatrix ℝ i j * ⟪x s i - x_ref, x s j - x_ref⟫_ℝ) -
      2 * (c i * ‖x s i - x_ref‖ ^ 2)), hsum, ?_⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hray := hpinned_rayleigh (fun i ↦ x s i - x_ref)
    linarith
  have hg := cc_gronwall_nonneg hderiv ht
  simpa [neg_mul] using hg

end ContinuousConsensus

end

end OptimizationDynamics.Convergence.Distributed
