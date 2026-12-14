/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay.Matrix
import OptimizationDynamics.Convergence.Game.ZeroSumBestResponse
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Convergence of discrete zero-sum fictitious play

Fictitious play has an affine interpolation in harmonic time. Its late
windows are shadowed by entire best-response solutions in the product of
the simplices. The exponential gap identity on these windows forces the
matrix duality gap of the empirical marginals to vanish.
-/

public section

open Set Filter Topology Matrix

namespace OptimizationDynamics.Game

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {M : Matrix I J ℝ}

private theorem tendsto_gap_of_perturbed_matrixBestResponse
    {x w : ℝ → (I → ℝ) × (J → ℝ)}
    (h : IsDifferentialInclusionPerturbedSolution (matrixBestResponseDrift M) x w)
    (hx : ∀ t ≥ 0, x t ∈ simplex I ×ˢ simplex J) :
    Tendsto (fun t ↦ dualityGap (simplex I) (simplex J)
      (fun a b ↦ a ⬝ᵥ M *ᵥ b) (x t).1 (x t).2) atTop (𝓝 0) := by
  let K := simplex I ×ˢ simplex J
  let gap (v : (I → ℝ) × (J → ℝ)) :=
    matrixGameUpperValue M v.1 - matrixGameLowerValue M v.2
  have heq : ∀ v : (I → ℝ) × (J → ℝ), gap v =
      dualityGap (simplex I) (simplex J) (fun a b ↦ a ⬝ᵥ M *ᵥ b) v.1 v.2 :=
    fun v ↦ (dualityGap_matrix_eq M v.1 v.2).symm
  have hK : IsCompact K := isCompact_simplex.prod isCompact_simplex
  have hcont : Continuous gap :=
    ((matrixGameUpperValue_lipschitz M).continuous.comp continuous_fst).sub
      ((matrixGameLowerValue_lipschitz M).continuous.comp continuous_snd)
  have hnonneg {v} (hv : v ∈ K) : 0 ≤ gap v :=
    sub_nonneg.mpr ((matrixLowerValue_le_loss M _ hv.1).trans
      (matrixLoss_le_upperValue M _ hv.2))
  have hR (t : ℝ) (ht : 0 ≤ t) : ‖x t‖ ≤ 1 := by
    have := hx t ht
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (this.1.1 i)]
      exact le_one_of_mem_simplex this.1 i
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ((this.2).1 j)]
      exact le_one_of_mem_simplex this.2 j
  have htail : ∀ᶠ t : ℝ in atTop, x t ∈ K :=
    (eventually_ge_atTop (0 : ℝ)).mono hx
  have hlimK := trajectoryLimitSet_subset hK.isClosed htail
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont.continuousOn
  have hC' (v : (I → ℝ) × (J → ℝ)) (hv : v ∈ K) : gap v ≤ C :=
    hC (mem_image_of_mem gap hv)
  simp_rw [← heq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hcont.continuousOn) (ε / 2) (half_pos hε)
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-t) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually_lt_const (half_pos hε))).exists
  have hshift : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  filter_upwards [htail, hshift.eventually (h.eventually_shadow_omegaLimit
    (isMarchaudDrift_matrixBestResponseDrift M) hR T hδ)] with t ht ht'
  obtain ⟨y, hy, hyL, hnear⟩ := ht'
  have hyK (s : ℝ) : y s ∈ K := hlimK (hyL s)
  have hs := isZeroSumBestResponseSolution_of_entire hy (fun s _ ↦ hyK s)
  have hgap := hs.envelope_gap_exponential_decay hT
  change gap (y T) = Real.exp (-T) * gap (y 0) at hgap
  have hbd : gap (y T) < ε / 2 :=
    hgap.le.trans_lt ((mul_le_mul_of_nonneg_left (hC' _ (hyK 0)) (Real.exp_pos _).le).trans_lt
      hsmall)
  have hnear' := hnear T ⟨hT, le_rfl⟩
  rw [sub_add_cancel] at hnear'
  have hclose := hUC (y T) (hyK T) (x t) ht hnear'
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hnonneg ht)]
  rw [Real.dist_eq] at hclose
  linarith only [hbd, (neg_le_abs (gap (y T) - gap (x t))).trans_lt hclose]

variable [DecidableEq I] [DecidableEq J]

/-- Robinson's convergence theorem for simultaneous fictitious play in a
finite zero-sum matrix game. The saddle gap of the two empirical marginals
tends to zero. This differs from [robinson1951] by deriving convergence
through the late-window approximation of [benaim2005]. -/
@[main_result, cite robinson1951 "Convergence of finite zero-sum fictitious play"
  (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Empirical-marginal saddle gap tends to zero")]
theorem IsMatrixFictitiousPlay.robinson_duality_gap_tendsto_zero {a : ℕ → I} {b : ℕ → J}
    (h : IsMatrixFictitiousPlay M a b) :
    Tendsto (fun n ↦ dualityGap (simplex I) (simplex J)
      (fun u v ↦ u ⬝ᵥ M *ᵥ v) (matrixFictitiousBeliefs a b n).1 (matrixFictitiousBeliefs a b n).2)
      atTop (𝓝 0) := by
  obtain ⟨x, hx, hp, η, hη, hnode⟩ := h.exists_interpolation
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Function.comp_def, hnode] using
    (tendsto_gap_of_perturbed_matrixBestResponse hp hx).comp hη

/-- Each cluster point of the empirical marginals is a feasible saddle
point. This is the equilibrium conclusion of [robinson1951]. -/
@[main_result, cite robinson1951 "Limit points of empirical strategies in a matrix game"
  (relation := exact), convergence (problem := bilinear) (algorithm := fictitiousPlay)
    (mode := subsequential)]
theorem IsMatrixFictitiousPlay.robinson_cluster_point_is_saddle_point {a : ℕ → I} {b : ℕ → J}
    (h : IsMatrixFictitiousPlay M a b) {p : (I → ℝ) × (J → ℝ)}
    (hp : MapClusterPt p atTop (matrixFictitiousBeliefs a b)) :
    p ∈ simplex I ×ˢ simplex J ∧
      IsSaddlePointOn (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) p.1 p.2 := by
  refine ⟨(isCompact_simplex.prod isCompact_simplex).isClosed.mem_of_mapClusterPt hp
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ matrixFictitiousBeliefs_mem a b hn), ?_⟩
  obtain ⟨φ, hφ, hlim⟩ := hp.tendsto_subseq
  let gap (q : (I → ℝ) × (J → ℝ)) :=
    dualityGap (simplex I) (simplex J) (fun u v ↦ u ⬝ᵥ M *ᵥ v) q.1 q.2
  have hcont : Continuous gap := by
    dsimp only [gap]
    simp_rw [dualityGap_matrix_eq]
    exact ((matrixGameUpperValue_lipschitz M).continuous.comp continuous_fst).sub
      ((matrixGameLowerValue_lipschitz M).continuous.comp continuous_snd)
  have hzero : gap p = 0 := tendsto_nhds_unique
    (hcont.continuousAt.tendsto.comp hlim)
    (h.robinson_duality_gap_tendsto_zero.comp hφ.tendsto_atTop)
  apply isSaddlePointOn_iff_dualityGapLE_zero.mpr
  rw [← hzero]
  exact dualityGapLE_dualityGap
    ⟨matrixGameUpperValue M p.1, by rintro _ ⟨v, hv, rfl⟩; exact matrixLoss_le_upperValue M _ hv⟩
    ⟨matrixGameLowerValue M p.2, by rintro _ ⟨u, hu, rfl⟩; exact matrixLowerValue_le_loss M _ hu⟩

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.IsMatrixFictitiousPlay.tendsto_dualityGap :=
  Game.IsMatrixFictitiousPlay.robinson_duality_gap_tendsto_zero

@[deprecated (since := "2026-12-13")]
alias Game.IsMatrixFictitiousPlay.isSaddlePointOn_of_mapClusterPt :=
  OptimizationDynamics.Game.IsMatrixFictitiousPlay.robinson_cluster_point_is_saddle_point

@[deprecated (since := "2026-12-13")]
alias Game.IsMatrixFictitiousPlay.robinson_clusterPoint_isSaddlePoint :=
  OptimizationDynamics.Game.IsMatrixFictitiousPlay.robinson_cluster_point_is_saddle_point

@[deprecated (since := "2026-12-13")]
alias Game.IsMatrixFictitiousPlay.robinson_dualityGap_tendsto_zero :=
  OptimizationDynamics.Game.IsMatrixFictitiousPlay.robinson_duality_gap_tendsto_zero

end OptimizationDynamics
