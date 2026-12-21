/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.GradientHelpers
public import OptimizationDynamics.Probability.OracleNoise
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Sequences.Recurrence

/-!
# Decentralized Stochastic Gradient Descent (`D-PSGD`, `21.14`)

This module formalizes Decentralized Stochastic Gradient Descent (`[lian2017]`) over an
undirected network with symmetric doubly stochastic mixing matrix `W` having spectral gap
`ρ ∈ [0, 1)` on an arbitrary real Hilbert space `H`:
- `IsDSGD`: synchronized gossip-averaging plus noisy local gradient step
  `x_{k+1,i} = (W x_k)_i - α (F_i(x_{k,i}) + ξ_{k,i})`.
- `dsgd_expected_convergence`: under `μ`-strong convexity, `L`-smoothness, conditional centering,
  bounded per-agent noise variance `σ²`, and pairwise inter-agent uncorrelated noise
  (`𝔼⟪ξ_{k,i}, ξ_{k,j}⟫ = 0` for `i ≠ j`), constant stepsize `α > 0` yields linear convergence
  of `𝔼[‖x̄_k - xStar‖²]` and `𝔼[consensusEnergy (x_k)]` to a neighborhood whose leading `O(α)`
  variance term `4 α σ² / (μ |V|)` exhibits the `|V|` linear speedup of `[lian2017]`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section DSGD

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Trajectory predicate for Decentralized Stochastic Gradient Descent (`D-PSGD`, `[lian2017]`)
with mixing matrix `W`, constant stepsize `α`, local gradients `F`, and noise `ξ`. -/
def IsDSGD (W : Matrix V V ℝ) (α : ℝ) (F : V → H → H)
    (x : ℕ → Ω → V → H) (ξ : ℕ → V → Ω → H) : Prop :=
  ∀ k ω i, x (k + 1) ω i = mixVec W (x k ω) i - α • (F i (x k ω i) + ξ k i ω)

private lemma sum_norm_sub_avgVec_sq_le (z : V → H) :
    ∑ i : V, ‖z i - avgVec z‖ ^ 2 ≤ ∑ i : V, ‖z i‖ ^ 2 := by
  have h1 := sum_norm_sub_eq_add z (0 : H)
  simp only [sub_zero, consensusEnergy] at h1
  have hnn : 0 ≤ (Fintype.card V : ℝ) * ‖avgVec z‖ ^ 2 := by positivity
  linarith

omit [Nonempty V] in
private lemma avgVec_memLp_two {ℙ : Measure Ω}
    {z : V → Ω → H} (hz : ∀ i, MemLp (z i) 2 ℙ) :
    MemLp (fun ω ↦ avgVec (fun i ↦ z i ω)) 2 ℙ := by
  convert (memLp_finsetSum Finset.univ fun i _ ↦ hz i).const_smul (Fintype.card V : ℝ)⁻¹ using 1
  ext ω; simp [avgVec]

omit [Nonempty V] in
private lemma avgVec_stronglyMeasurable {m : MeasurableSpace Ω}
    {z : V → Ω → H} (hz : ∀ i, StronglyMeasurable[m] (z i)) :
    StronglyMeasurable[m] (fun ω ↦ avgVec (fun i ↦ z i ω)) := by
  convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hz i).const_smul
    (Fintype.card V : ℝ)⁻¹ using 1
  ext ω; simp [avgVec]

private lemma dsgd_avg_noise_variance
    {ℙ : Measure Ω}
    {ξ : V → Ω → H} {σ : ℝ}
    (hL2 : ∀ i, MemLp (ξ i) 2 ℙ)
    (hvar : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ = 0) :
    Integrable (fun ω ↦ ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2) ℙ ∧
      ∫ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 ∂ℙ ≤ σ ^ 2 / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg_mem : MemLp (fun ω ↦ avgVec (fun i ↦ ξ i ω)) 2 ℙ := avgVec_memLp_two hL2
  have hint_avg : Integrable (fun ω ↦ ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2) ℙ :=
    havg_mem.norm.integrable_sq
  have hint_pair : ∀ i j : V, Integrable (fun ω ↦ ⟪ξ i ω, ξ j ω⟫_ℝ) ℙ := fun i j ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪ξ i ω, ξ j ω⟫_ℝ) ℙ :=
      ((hL2 i).aestronglyMeasurable.inner (hL2 j).aestronglyMeasurable)
    have hmul : Integrable (fun ω ↦ ‖ξ i ω‖ * ‖ξ j ω‖) ℙ :=
      (hL2 i).norm.integrable_mul (hL2 j).norm
    exact hmul.mono' hmeas (ae_of_all ℙ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hexpand : ∀ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 =
      (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ i : V, ∑ j : V, ⟪ξ i ω, ξ j ω⟫_ℝ := fun ω ↦ by
    simp only [avgVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hcalc : ∫ ω, ‖avgVec (fun i ↦ ξ i ω)‖ ^ 2 ∂ℙ =
      (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ i : V, ∑ j : V, ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ := by
    simp_rw [hexpand]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_pair i j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum _ fun j _ ↦ hint_pair i j
  have hdiag : ∑ i : V, ∑ j : V, ∫ ω, ⟪ξ i ω, ξ j ω⟫_ℝ ∂ℙ =
      ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ := by
    classical
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_eq_single i (fun j _ hji ↦ huncorr i j hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hcalc, hdiag]
  refine ⟨hint_avg, ?_⟩
  have hsum_le : ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ (Fintype.card V : ℝ) * σ ^ 2 := by
    calc
      ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ ∑ _i : V, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = (Fintype.card V : ℝ) * σ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (Fintype.card V : ℝ)⁻¹ ^ 2 * ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ
      ≤ (Fintype.card V : ℝ)⁻¹ ^ 2 * ((Fintype.card V : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / (Fintype.card V : ℝ) := by field_simp [hn_pos.ne']

private lemma dsgd_total_noise_variance
    {ℙ : Measure Ω}
    {ξ : V → Ω → H} {σ : ℝ}
    (hL2 : ∀ i, MemLp (ξ i) 2 ℙ)
    (hvar : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2) :
    Integrable (fun ω ↦ ∑ i : V, ‖ξ i ω - avgVec (fun j ↦ ξ j ω)‖ ^ 2) ℙ ∧
      ∫ ω, ∑ i : V, ‖ξ i ω - avgVec (fun j ↦ ξ j ω)‖ ^ 2 ∂ℙ ≤
        (Fintype.card V : ℝ) * σ ^ 2 := by
  have havg_mem : MemLp (fun ω ↦ avgVec (fun j ↦ ξ j ω)) 2 ℙ := avgVec_memLp_two hL2
  have hint_sub : Integrable (fun ω ↦ ∑ i : V, ‖ξ i ω - avgVec (fun j ↦ ξ j ω)‖ ^ 2) ℙ :=
    integrable_finsetSum _ fun i _ ↦ ((hL2 i).sub havg_mem).norm.integrable_sq
  have hint_sq : Integrable (fun ω ↦ ∑ i : V, ‖ξ i ω‖ ^ 2) ℙ :=
    integrable_finsetSum _ fun i _ ↦ (hL2 i).norm.integrable_sq
  refine ⟨hint_sub, ?_⟩
  have hpt : ∫ ω, ∑ i : V, ‖ξ i ω - avgVec (fun j ↦ ξ j ω)‖ ^ 2 ∂ℙ ≤
      ∫ ω, ∑ i : V, ‖ξ i ω‖ ^ 2 ∂ℙ :=
    integral_mono hint_sub hint_sq fun ω ↦ sum_norm_sub_avgVec_sq_le (fun i ↦ ξ i ω)
  have hsum_eq : ∫ ω, ∑ i : V, ‖ξ i ω‖ ^ 2 ∂ℙ = ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ :=
    integral_finsetSum _ fun i _ ↦ (hL2 i).norm.integrable_sq
  calc
    ∫ ω, ∑ i : V, ‖ξ i ω - avgVec (fun j ↦ ξ j ω)‖ ^ 2 ∂ℙ
      ≤ ∑ i : V, ∫ ω, ‖ξ i ω‖ ^ 2 ∂ℙ := hpt.trans_eq hsum_eq
    _ ≤ ∑ _i : V, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
    _ = (Fintype.card V : ℝ) * σ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

omit [InnerProductSpace ℝ H] in
private lemma dsgd_lipschitz_memLp_two
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {G : H → H} {L : NNReal} (hL : LipschitzWith L G)
    {y : Ω → H} (hy : MemLp y 2 ℙ) (y₀ : H) :
    MemLp (fun ω ↦ G (y ω)) 2 ℙ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ G (y ω)) ℙ :=
    hL.continuous.comp_aestronglyMeasurable hy.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ ‖G y₀‖ + (L : ℝ) * (‖y ω‖ + ‖y₀‖)) 2 ℙ :=
    (memLp_const ‖G y₀‖).add ((hy.norm.add (memLp_const ‖y₀‖)).const_mul (L : ℝ))
  refine hdom.mono hmeas (ae_of_all ℙ fun ω ↦ ?_)
  have hlip : ‖G (y ω) - G y₀‖ ≤ (L : ℝ) * ‖y ω - y₀‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul (y ω) y₀
  have h1 : ‖G (y ω)‖ ≤ ‖G (y ω) - G y₀‖ + ‖G y₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (G (y ω) - G y₀) (G y₀)
  have h2 : ‖y ω - y₀‖ ≤ ‖y ω‖ + ‖y₀‖ := norm_sub_le _ _
  have hnn : 0 ≤ ‖G (y ω)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖G y₀‖ + (L : ℝ) * (‖y ω‖ + ‖y₀‖) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn2]
  nlinarith [L.coe_nonneg]

private lemma dsgd_det_avg_step
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ (L : ℝ)⁻¹)
    (z : V → H) :
    ‖avgVec z - α • avgVec (fun i ↦ F i (z i)) - xStar‖ ^ 2 ≤
      (1 - α * μ / 2) * ‖avgVec z - xStar‖ ^ 2 +
        (3 * α * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) * consensusEnergy z := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  set zBar := avgVec z
  set gBar := avgVec (fun i ↦ F i (z i))
  set gAvg := FAvg F zBar
  have hgrad_bd : ‖zBar - α • gAvg - xStar‖ ^ 2 ≤ (1 - α * μ) * ‖zBar - xStar‖ ^ 2 := by
    have havg_sc := avg_strongConvexOn hf
    have havg_fderiv : ∀ y, HasFDerivAt (fAvg f) (innerSL ℝ (FAvg F y)) y := avg_hasFDerivAt hF
    have havg_lip := avg_lipschitzWith hL
    have hsec := strongSmooth_sector_bound havg_sc havg_fderiv havg_lip hμ hμL zBar xStar
    rw [hxStar, sub_zero] at hsec
    have hnorm_sq : ‖zBar - α • gAvg - xStar‖ ^ 2 =
        ‖zBar - xStar‖ ^ 2 - 2 * α * ⟪gAvg, zBar - xStar⟫_ℝ + α ^ 2 * ‖gAvg‖ ^ 2 := by
      have heq : zBar - α • gAvg - xStar = (zBar - xStar) - α • gAvg := by abel
      rw [heq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg hα_pos.le, mul_pow]
      ring
    have h_quad : (2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖zBar - xStar‖ ^ 2 +
        (2 * α / ((L : ℝ) + μ)) * ‖gAvg‖ ^ 2 ≤ 2 * α * ⟪gAvg, zBar - xStar⟫_ℝ := by
      have hLpμ : 0 < (L : ℝ) + μ := by linarith
      have h1 := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 2 * α / ((L : ℝ) + μ) by positivity)
      have hlhs : (2 * α / ((L : ℝ) + μ)) *
          (μ * (L : ℝ) * ‖zBar - xStar‖ ^ 2 + ‖gAvg‖ ^ 2) =
          (2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖zBar - xStar‖ ^ 2 +
            (2 * α / ((L : ℝ) + μ)) * ‖gAvg‖ ^ 2 := by ring
      have hrhs : (2 * α / ((L : ℝ) + μ)) * (((L : ℝ) + μ) * ⟪gAvg, zBar - xStar⟫_ℝ) =
          2 * α * ⟪gAvg, zBar - xStar⟫_ℝ := by field_simp [hLpμ.ne']
      rw [hlhs, hrhs] at h1
      exact h1
    have hα_le_g : α ^ 2 * ‖gAvg‖ ^ 2 ≤ (2 * α / ((L : ℝ) + μ)) * ‖gAvg‖ ^ 2 := by
      have h2L : α ≤ 2 / ((L : ℝ) + μ) :=
        hα_ub.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hL_pos (by linarith)]; linarith)
      have hα2 : α ^ 2 ≤ 2 * α / ((L : ℝ) + μ) := by
        rw [le_div_iff₀ (by linarith)]
        have hmul := mul_le_mul_of_nonneg_left h2L hα_pos.le
        have hrhs : α * (2 / ((L : ℝ) + μ)) = 2 * α / ((L : ℝ) + μ) := by ring
        rw [← sq] at hmul
        exact (le_div_iff₀ (by linarith)).mp (hmul.trans_eq hrhs)
      exact mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)
    have hμ_ge : α * μ * ‖zBar - xStar‖ ^ 2 ≤
        (2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖zBar - xStar‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ (by linarith)]
      have hαμ_pos : 0 ≤ α * μ := mul_nonneg hα_pos.le hμ.le
      nlinarith
    linarith
  have herr_bd : ‖gAvg - gBar‖ ^ 2 ≤ (L : ℝ) ^ 2 / (Fintype.card V : ℝ) * consensusEnergy z := by
    have h := norm_avg_grad_sub_sq_le hL z
    rw [norm_sub_rev] at h
    exact h.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hε_pos : 0 < α * μ / 2 := by positivity
  have hyoung := young_add_sq (zBar - α • gAvg - xStar) (α • (gAvg - gBar)) hε_pos
  have hsplit : zBar - α • gBar - xStar = (zBar - α • gAvg - xStar) + α • (gAvg - gBar) := by
    rw [smul_sub]; abel
  have hc1 : (1 + α * μ / 2) * (1 - α * μ) ≤ 1 - α * μ / 2 := by
    nlinarith [sq_nonneg (α * μ)]
  have hc2 : (1 + (α * μ / 2)⁻¹) * α ^ 2 ≤ 3 * α / μ := by
    have hαμ : α * μ ≤ 1 := by
      have h1 : α * μ ≤ (L : ℝ)⁻¹ * (L : ℝ) := mul_le_mul hα_ub hμL hμ.le (by positivity)
      simpa only [inv_mul_cancel₀ hL_pos.ne'] using h1
    have h2 : (1 + (α * μ / 2)⁻¹) * α ^ 2 = α ^ 2 + 2 * α / μ := by
      field_simp [hα_pos.ne', hμ.ne']
    have h3 : α ^ 2 ≤ α / μ := by
      rw [le_div_iff₀ hμ]
      nlinarith
    rw [h2, show 3 * α / μ = α / μ + 2 * α / μ by ring]
    linarith
  have hnorm_e : ‖α • (gAvg - gBar)‖ ^ 2 = α ^ 2 * ‖gAvg - gBar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
  rw [hsplit]
  calc
    ‖(zBar - α • gAvg - xStar) + α • (gAvg - gBar)‖ ^ 2
      ≤ (1 + α * μ / 2) * ‖zBar - α • gAvg - xStar‖ ^ 2 +
          (1 + (α * μ / 2)⁻¹) * ‖α • (gAvg - gBar)‖ ^ 2 := hyoung
    _ ≤ (1 + α * μ / 2) * ((1 - α * μ) * ‖zBar - xStar‖ ^ 2) +
          (1 + (α * μ / 2)⁻¹) * (α ^ 2 * ((L : ℝ) ^ 2 / (Fintype.card V : ℝ) *
            consensusEnergy z)) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left hgrad_bd (by positivity))
            (mul_le_mul_of_nonneg_left (hnorm_e ▸ mul_le_mul_of_nonneg_left herr_bd (sq_nonneg α))
              (by positivity))
    _ = ((1 + α * μ / 2) * (1 - α * μ)) * ‖zBar - xStar‖ ^ 2 +
          ((1 + (α * μ / 2)⁻¹) * α ^ 2) *
            ((L : ℝ) ^ 2 / (Fintype.card V : ℝ) * consensusEnergy z) := by ring
    _ ≤ (1 - α * μ / 2) * ‖zBar - xStar‖ ^ 2 +
          (3 * α / μ) * ((L : ℝ) ^ 2 / (Fintype.card V : ℝ) * consensusEnergy z) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hc2 (by unfold consensusEnergy; positivity))
    _ = (1 - α * μ / 2) * ‖avgVec z - xStar‖ ^ 2 +
          (3 * α * (L : ℝ) ^ 2 / (μ * (Fintype.card V : ℝ))) * consensusEnergy z := by ring

private lemma dsgd_det_consensus_step
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {F : V → H → H} {L : NNReal} (hL : ∀ i, LipschitzWith L (F i))
    (xStar : H) (ζSq α : ℝ)
    (hζ : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2 ≤ ζSq)
    (z : V → H) :
    let gBar := avgVec (fun i ↦ F i (z i))
    ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i - α • (F i (z i) - gBar)‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * consensusEnergy z +
        (9 * α ^ 2 * (L : ℝ) ^ 2 * (Fintype.card V : ℝ) / (1 - ρ ^ 2)) * ‖avgVec z - xStar‖ ^ 2 +
        9 * α ^ 2 * (Fintype.card V : ℝ) * ζSq / (1 - ρ ^ 2) := by
  intro gBar
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1ρ2_ne : 1 - ρ ^ 2 ≠ 0 := h1ρ2_pos.ne'
  set c₁ := (1 - ρ ^ 2) / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hmix_bd : ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 ≤
      ρ ^ 2 * consensusEnergy z := by
    simpa only [consensusEnergy] using hW.hilbert_contraction (sum_sub_avgVec z)
  have hgrad_sum_bd : ∑ i : V, ‖F i (z i) - gBar‖ ^ 2 ≤
      3 * (L : ℝ) ^ 2 * consensusEnergy z +
        3 * (L : ℝ) ^ 2 * (Fintype.card V : ℝ) * ‖avgVec z - xStar‖ ^ 2 +
        3 * (Fintype.card V : ℝ) * ζSq := by
    have hsub := sum_norm_sub_avgVec_sq_le (fun i ↦ F i (z i))
    change ∑ i : V, ‖F i (z i) - gBar‖ ^ 2 ≤ ∑ i : V, ‖F i (z i)‖ ^ 2 at hsub
    have htri3 : ∀ a b c : H, ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
      intro a b c
      have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
        (norm_add_le (a + b) c).trans (by linarith [norm_add_le a b])
      nlinarith [norm_nonneg (a + b + c), norm_nonneg a, norm_nonneg b, norm_nonneg c,
        sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
    have hpt : ∀ i : V, ‖F i (z i)‖ ^ 2 ≤
        3 * (L : ℝ) ^ 2 * ‖z i - avgVec z‖ ^ 2 +
          3 * (L : ℝ) ^ 2 * ‖avgVec z - xStar‖ ^ 2 + 3 * ‖F i xStar‖ ^ 2 := fun i ↦ by
      have heq : F i (z i) =
          (F i (z i) - F i (avgVec z)) + (F i (avgVec z) - F i xStar) + F i xStar := by abel
      have h1 : ‖F i (z i) - F i (avgVec z)‖ ≤ (L : ℝ) * ‖z i - avgVec z‖ := by
        simpa only [dist_eq_norm] using (hL i).dist_le_mul (z i) (avgVec z)
      have h2 : ‖F i (avgVec z) - F i xStar‖ ≤ (L : ℝ) * ‖avgVec z - xStar‖ := by
        simpa only [dist_eq_norm] using (hL i).dist_le_mul (avgVec z) xStar
      have hsq1 : ‖F i (z i) - F i (avgVec z)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖z i - avgVec z‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) h1
        linarith [show (L : ℝ) * ‖z i - avgVec z‖ * ((L : ℝ) * ‖z i - avgVec z‖) =
          (L : ℝ) ^ 2 * ‖z i - avgVec z‖ ^ 2 by ring,
          show ‖F i (z i) - F i (avgVec z)‖ * ‖F i (z i) - F i (avgVec z)‖ =
          ‖F i (z i) - F i (avgVec z)‖ ^ 2 by ring]
      have hsq2 : ‖F i (avgVec z) - F i xStar‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖avgVec z - xStar‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) h2
        linarith [show (L : ℝ) * ‖avgVec z - xStar‖ * ((L : ℝ) * ‖avgVec z - xStar‖) =
          (L : ℝ) ^ 2 * ‖avgVec z - xStar‖ ^ 2 by ring,
          show ‖F i (avgVec z) - F i xStar‖ * ‖F i (avgVec z) - F i xStar‖ =
          ‖F i (avgVec z) - F i xStar‖ ^ 2 by ring]
      calc
        ‖F i (z i)‖ ^ 2 = ‖(F i (z i) - F i (avgVec z)) +
            (F i (avgVec z) - F i xStar) + F i xStar‖ ^ 2 := congrArg (‖·‖ ^ 2) heq
        _ ≤ 3 * ‖F i (z i) - F i (avgVec z)‖ ^ 2 +
              3 * ‖F i (avgVec z) - F i xStar‖ ^ 2 + 3 * ‖F i xStar‖ ^ 2 := htri3 _ _ _
        _ ≤ 3 * (L : ℝ) ^ 2 * ‖z i - avgVec z‖ ^ 2 +
              3 * (L : ℝ) ^ 2 * ‖avgVec z - xStar‖ ^ 2 + 3 * ‖F i xStar‖ ^ 2 := by
            nlinarith
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum_pt
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hF_bd : ∑ i : V, ‖F i xStar‖ ^ 2 ≤ (Fintype.card V : ℝ) * ζSq :=
      (inv_mul_le_iff₀ hn_pos).mp hζ
    have hce : ∑ i : V, ‖z i - avgVec z‖ ^ 2 = consensusEnergy z := rfl
    rw [hce] at hsum_pt
    linarith [mul_le_mul_of_nonneg_left hF_bd (by norm_num : (0 : ℝ) ≤ 3)]
  have hyoung_sum : ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i - α • (F i (z i) - gBar)‖ ^ 2 ≤
      (1 + c₁) * ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 +
        (1 + c₁⁻¹) * α ^ 2 * ∑ i : V, ‖F i (z i) - gBar‖ ^ 2 := by
    calc
      ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i - α • (F i (z i) - gBar)‖ ^ 2
        ≤ ∑ i : V, ((1 + c₁) * ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 +
            (1 + c₁⁻¹) * ‖α • (F i (z i) - gBar)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ young_sub_sq _ _ hc₁_pos
      _ = (1 + c₁) * ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 +
            (1 + c₁⁻¹) * α ^ 2 * ∑ i : V, ‖F i (z i) - gBar‖ ^ 2 := by
            have hs1 : ∑ i : V, (1 + c₁) * ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 =
                (1 + c₁) * ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 := by
              rw [← Finset.mul_sum]
            have hs2 : ∑ i : V, (1 + c₁⁻¹) * ‖α • (F i (z i) - gBar)‖ ^ 2 =
                (1 + c₁⁻¹) * α ^ 2 * ∑ i : V, ‖F i (z i) - gBar‖ ^ 2 := by
              rw [mul_assoc _ (α ^ 2), ← Finset.mul_sum]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            rw [Finset.sum_add_distrib, hs1, hs2]
  have hc1_rho : (1 + c₁) * ρ ^ 2 ≤ (1 + ρ ^ 2) / 2 := by
    dsimp only [c₁]
    nlinarith [sq_nonneg (1 - ρ ^ 2)]
  have hc2_bd : (1 + c₁⁻¹) ≤ 3 / (1 - ρ ^ 2) := by
    dsimp only [c₁]
    have heq : 1 + ((1 - ρ ^ 2) / 2)⁻¹ = (3 - ρ ^ 2) / (1 - ρ ^ 2) := by
      field_simp [h1ρ2_ne]; ring
    rw [heq, div_le_div_iff_of_pos_right h1ρ2_pos]
    nlinarith
  have hc2_α : (1 + c₁⁻¹) * α ^ 2 ≤ 3 * α ^ 2 / (1 - ρ ^ 2) := by
    calc
      (1 + c₁⁻¹) * α ^ 2 ≤ (3 / (1 - ρ ^ 2)) * α ^ 2 :=
          mul_le_mul_of_nonneg_right hc2_bd (sq_nonneg α)
      _ = 3 * α ^ 2 / (1 - ρ ^ 2) := by ring
  have hterm1 : (1 + c₁) * ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2 ≤
      ((1 + ρ ^ 2) / 2) * consensusEnergy z := by
    calc
      (1 + c₁) * ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i‖ ^ 2
        ≤ (1 + c₁) * (ρ ^ 2 * consensusEnergy z) :=
            mul_le_mul_of_nonneg_left hmix_bd (by positivity)
      _ = ((1 + c₁) * ρ ^ 2) * consensusEnergy z := by ring
      _ ≤ ((1 + ρ ^ 2) / 2) * consensusEnergy z :=
            mul_le_mul_of_nonneg_right hc1_rho (by unfold consensusEnergy; positivity)
  have hterm2 : (1 + c₁⁻¹) * α ^ 2 * ∑ i : V, ‖F i (z i) - gBar‖ ^ 2 ≤
      (3 * α ^ 2 / (1 - ρ ^ 2)) * (3 * (L : ℝ) ^ 2 * consensusEnergy z +
        3 * (L : ℝ) ^ 2 * (Fintype.card V : ℝ) * ‖avgVec z - xStar‖ ^ 2 +
        3 * (Fintype.card V : ℝ) * ζSq) := by
    refine mul_le_mul hc2_α hgrad_sum_bd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)
  calc
    ∑ i : V, ‖mixVec W (fun j ↦ z j - avgVec z) i - α • (F i (z i) - gBar)‖ ^ 2
      ≤ ((1 + ρ ^ 2) / 2) * consensusEnergy z +
          (3 * α ^ 2 / (1 - ρ ^ 2)) * (3 * (L : ℝ) ^ 2 * consensusEnergy z +
            3 * (L : ℝ) ^ 2 * (Fintype.card V : ℝ) * ‖avgVec z - xStar‖ ^ 2 +
            3 * (Fintype.card V : ℝ) * ζSq) := hyoung_sum.trans (add_le_add hterm1 hterm2)
    _ = ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * consensusEnergy z +
          (9 * α ^ 2 * (L : ℝ) ^ 2 * (Fintype.card V : ℝ) / (1 - ρ ^ 2)) *
            ‖avgVec z - xStar‖ ^ 2 +
          9 * α ^ 2 * (Fintype.card V : ℝ) * ζSq / (1 - ρ ^ 2) := by ring

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma dsgd_coeff_D {α μ L n ρ : ℝ}
    (hα_pos : 0 < α) (hμ : 0 < μ) (hn_pos : 0 < n) (h1ρ2_pos : 0 < 1 - ρ ^ 2)
    (hα_ub3 : α * L ^ 2 ≤ μ * (1 - ρ ^ 2) / 24) :
    let w := 12 * α * L ^ 2 / (μ * n * (1 - ρ ^ 2))
    (1 - α * μ / 2) + w * (9 * α ^ 2 * L ^ 2 * n / (1 - ρ ^ 2)) ≤ 1 - α * μ / 4 := by
  intro w
  have hprod : w * (9 * α ^ 2 * L ^ 2 * n / (1 - ρ ^ 2)) =
      108 * α ^ 3 * L ^ 4 / (μ * (1 - ρ ^ 2) ^ 2) := by
    dsimp only [w]
    field_simp [hμ.ne', hn_pos.ne', h1ρ2_pos.ne']
    ring
  have hsq : α ^ 2 * L ^ 4 ≤ (μ * (1 - ρ ^ 2) / 24) ^ 2 := by
    have h2 := mul_self_le_mul_self (by positivity) hα_ub3
    nlinarith
  have h4 : 108 * α ^ 3 * L ^ 4 / (μ * (1 - ρ ^ 2) ^ 2) ≤ α * μ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hα_pos]
  linarith

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma dsgd_coeff_E {α μ L n ρ : ℝ}
    (hα_pos : 0 < α) (hμ : 0 < μ) (hL_nn : 0 ≤ L) (hn_pos : 0 < n) (h1ρ2_pos : 0 < 1 - ρ ^ 2)
    (hα_ub2 : α * L ≤ (1 - ρ ^ 2) / 12)
    (hα_ub4 : α * μ ≤ (3 / 4) * (1 - ρ ^ 2)) :
    let w := 12 * α * L ^ 2 / (μ * n * (1 - ρ ^ 2))
    let q := 1 - α * μ / 4
    3 * α * L ^ 2 / (μ * n) + w * ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * L ^ 2 / (1 - ρ ^ 2)) ≤
      q * w := by
  intro w q
  have hw_nn : 0 ≤ w := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) (sq_nonneg L))
    (mul_nonneg (mul_nonneg hμ.le hn_pos.le) h1ρ2_pos.le)
  have hfirst : 3 * α * L ^ 2 / (μ * n) = w * ((1 - ρ ^ 2) / 4) := by
    dsimp only [w]; field_simp [hμ.ne', hn_pos.ne', h1ρ2_pos.ne']; ring
  have h9 : 9 * α ^ 2 * L ^ 2 / (1 - ρ ^ 2) ≤ (1 - ρ ^ 2) / 16 := by
    have hsq := mul_self_le_mul_self (mul_nonneg hα_pos.le hL_nn) hα_ub2
    rw [div_le_div_iff₀ h1ρ2_pos (by norm_num : (0 : ℝ) < 16)]
    nlinarith
  have hrate : (1 - ρ ^ 2) / 4 + ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * L ^ 2 / (1 - ρ ^ 2)) ≤ q := by
    have hq_lb : 1 - (3 / 16 : ℝ) * (1 - ρ ^ 2) ≤ q := by dsimp only [q]; linarith
    linarith
  have hcombine : 3 * α * L ^ 2 / (μ * n) +
      w * ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * L ^ 2 / (1 - ρ ^ 2)) =
      w * ((1 - ρ ^ 2) / 4 + ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * L ^ 2 / (1 - ρ ^ 2))) := by
    rw [hfirst]; ring
  rw [hcombine]
  calc
    w * ((1 - ρ ^ 2) / 4 + ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * L ^ 2 / (1 - ρ ^ 2)))
      ≤ w * q := mul_le_mul_of_nonneg_left hrate hw_nn
    _ = q * w := mul_comm w q

/-- Expected linear-speedup convergence of Decentralized Stochastic Gradient Descent (`D-PSGD`,
`[lian2017]`) for `μ`-strongly convex, `L`-smooth local objectives over a symmetric doubly
stochastic network with spectral gap `ρ ∈ [0, 1)`.
Under conditional centering, per-agent variance bound `σ²`, and pairwise inter-agent uncorrelated
noise, the expected Lyapunov energy converges geometrically to an explicit neighborhood whose
leading `O(α)` variance term `4 α σ² / (μ |V|)` exhibits a `|V|` linear speedup over centralized
SGD. This theorem differs from `[lian2017]` Corollary 1 by establishing a strongly convex constant-
stepsize Lyapunov contraction in an arbitrary real Hilbert space `H` with explicit network-
heterogeneity (`ζ_*²`) and variance (`σ² / |V|`) tradeoffs. -/
@[main_result, cite lian2017 "Theorem 1 / Corollary 1, linear speedup of decentralized PSGD"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Geometric contraction (1 − α μ / 4)ᵏ to O(α σ² / (μ |V|) + α² drift)")]
theorem dsgd_expected_convergence
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {W : Matrix V V ℝ} {ρ : ℝ} (hW : HasSpectralMixingGap W ρ)
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {ζSq σ : ℝ} (hζ : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2 ≤ ζSq)
    {x : ℕ → Ω → V → H} {ξ : ℕ → V → Ω → H}
    (hnoise : ∀ i, IsCenteredOracleNoise ℙ ℱ (fun k ω ↦ x k ω i)
      (fun k ω ↦ innerSL ℝ (ξ k i ω)))
    (hx_L2 : ∀ k i, MemLp (fun ω ↦ x k ω i) 2 ℙ)
    (hξ_L2 : ∀ k i, MemLp (ξ k i) 2 ℙ)
    (hvar : ∀ k i, ∫ ω, ‖ξ k i ω‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (huncorr : ∀ k i j, i ≠ j → ∫ ω, ⟪ξ k i ω, ξ k j ω⟫_ℝ ∂ℙ = 0)
    {α : ℝ} (hα_pos : 0 < α)
    (hα_ub1 : α ≤ (L : ℝ)⁻¹)
    (hα_ub2 : α * (L : ℝ) ≤ (1 - ρ ^ 2) / 12)
    (hα_ub3 : α * (L : ℝ) ^ 2 ≤ μ * (1 - ρ ^ 2) / 24)
    (hα_ub4 : α * μ ≤ (3 / 4) * (1 - ρ ^ 2))
    (hdsgd : IsDSGD W α F x ξ) (k : ℕ) :
    let n : ℝ := Fintype.card V
    let w : ℝ := 12 * α * (L : ℝ) ^ 2 / (μ * n * (1 - ρ ^ 2))
    let q : ℝ := 1 - α * μ / 4
    let Φ (m : ℕ) : ℝ :=
      (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) + w * (∫ ω, consensusEnergy (x m ω) ∂ℙ)
    Φ k ≤ q ^ k * Φ 0 +
      (4 * α * σ ^ 2 / (μ * n) +
        48 * α ^ 2 * (L : ℝ) ^ 2 / (μ ^ 2 * (1 - ρ ^ 2)) *
          (σ ^ 2 + 9 * ζSq / (1 - ρ ^ 2))) := by
  intro n w q Φ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have hρ_nn : 0 ≤ ρ := hW.2.2.1
  have hρ_lt : ρ < 1 := hW.2.2.2.1
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hw_nn : 0 ≤ w := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) (sq_nonneg L))
    (mul_nonneg (mul_nonneg hμ.le hn_pos.le) h1ρ2_pos.le)
  have hζ_nn : 0 ≤ ζSq :=
    le_trans (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hζ
  have havg_x_L2 : ∀ m, MemLp (fun ω ↦ avgVec (x m ω)) 2 ℙ := fun m ↦
    avgVec_memLp_two (hx_L2 m)
  have hcons_int : ∀ m, Integrable (fun ω ↦ consensusEnergy (x m ω)) ℙ := fun m ↦ by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact ((hx_L2 m i).sub (havg_x_L2 m)).norm.integrable_sq
  have hD_int : ∀ m, Integrable (fun ω ↦ ‖avgVec (x m ω) - xStar‖ ^ 2) ℙ := fun m ↦
    ((havg_x_L2 m).sub (memLp_const xStar)).norm.integrable_sq
  have hstep : ∀ m, Φ (m + 1) ≤ q * Φ m +
      (α ^ 2 * σ ^ 2 / n +
        w * (9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2) + α ^ 2 * n * σ ^ 2)) := by
    intro m
    have hcol : ∀ j : V, ∑ i : V, W i j = 1 := hW.col_sum
    have havg_next : ∀ ω, avgVec (x (m + 1) ω) =
        avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) -
          α • avgVec (fun i ↦ ξ m i ω) := fun ω ↦ by
      have hx_pi : x (m + 1) ω = mixVec W (x m ω) - α • (fun i ↦ F i (x m ω i) + ξ m i ω) := by
        ext i; exact hdsgd m ω i
      rw [hx_pi]
      have hlin : avgVec (mixVec W (x m ω) - α • (fun i ↦ F i (x m ω i) + ξ m i ω)) =
          avgVec (mixVec W (x m ω)) - α • avgVec (fun i ↦ F i (x m ω i) + ξ m i ω) := by
        simp only [avgVec, Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
          smul_sub]
        congr 1; rw [smul_comm]
      have hadd : avgVec (fun i ↦ F i (x m ω i) + ξ m i ω) =
          avgVec (fun i ↦ F i (x m ω i)) + avgVec (fun i ↦ ξ m i ω) := by
        simp only [avgVec, Finset.sum_add_distrib, smul_add]
      rw [hlin, avgVec_mixVec hcol, hadd, smul_add]
      abel
    have hF_L2 : ∀ i, MemLp (fun ω ↦ F i (x m ω i)) 2 ℙ := fun i ↦
      dsgd_lipschitz_memLp_two (hL i) (hx_L2 m i) xStar
    have hF_avg_L2 : MemLp (fun ω ↦ avgVec (fun i ↦ F i (x m ω i))) 2 ℙ :=
      avgVec_memLp_two hF_L2
    have hdet_avg_L2 : MemLp (fun ω ↦ avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) -
        xStar) 2 ℙ :=
      ((havg_x_L2 m).sub (hF_avg_L2.const_smul α)).sub (memLp_const xStar)
    have hdet_avg_meas : StronglyMeasurable[ℱ m]
        (fun ω ↦ avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar) := by
      have hx_meas : ∀ i, StronglyMeasurable[ℱ m] (fun ω ↦ x m ω i) :=
        fun i ↦ (hnoise i).query_adapted m
      have havg_meas : StronglyMeasurable[ℱ m] (fun ω ↦ avgVec (x m ω)) :=
        avgVec_stronglyMeasurable hx_meas
      have hF_meas : ∀ i, StronglyMeasurable[ℱ m] (fun ω ↦ F i (x m ω i)) :=
        fun i ↦ (hL i).continuous.comp_stronglyMeasurable (hx_meas i)
      have hFavg_meas : StronglyMeasurable[ℱ m] (fun ω ↦ avgVec (fun i ↦ F i (x m ω i))) :=
        avgVec_stronglyMeasurable hF_meas
      exact (havg_meas.sub (hFavg_meas.const_smul α)).sub stronglyMeasurable_const
    have hcross_avg_zero : ∫ ω, ⟪α • avgVec (fun i ↦ ξ m i ω),
        avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar⟫_ℝ ∂ℙ = 0 := by
      let d := fun ω ↦ avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar
      have hint_i : ∀ i, Integrable (fun ω ↦ ⟪ξ m i ω, d ω⟫_ℝ) ℙ := fun i ↦
        ((hξ_L2 m i).norm.integrable_mul hdet_avg_L2.norm).mono'
          ((hξ_L2 m i).aestronglyMeasurable.inner hdet_avg_L2.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have heq_ω : ∀ ω, ⟪α • avgVec (fun i ↦ ξ m i ω), d ω⟫_ℝ =
          (α * (Fintype.card V : ℝ)⁻¹) * ∑ i : V, ⟪ξ m i ω, d ω⟫_ℝ := fun ω ↦ by
        simp only [avgVec, real_inner_smul_left, sum_inner]
        ring
      change ∫ ω, ⟪α • avgVec (fun i ↦ ξ m i ω), d ω⟫_ℝ ∂ℙ = 0
      simp_rw [heq_ω]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
      have hsum0 : ∑ i : V, ∫ ω, ⟪ξ m i ω, d ω⟫_ℝ ∂ℙ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simpa only [innerSL_apply_apply] using
          integral_apply_eq_zero (ℱ.le m) hdet_avg_meas (hint_i i)
            ((hnoise i).integrable m) ((hnoise i).condExp_eq_zero m)
      rw [hsum0, mul_zero]
    have hD_step : ∫ ω, ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2 ∂ℙ ≤
        (1 - α * μ / 2) * (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
          (3 * α * (L : ℝ) ^ 2 / (μ * n)) * (∫ ω, consensusEnergy (x m ω) ∂ℙ) +
          α ^ 2 * σ ^ 2 / n := by
      let d := fun ω ↦ avgVec (x m ω) - α • avgVec (fun i ↦ F i (x m ω i)) - xStar
      let e := fun ω ↦ α • avgVec (fun i ↦ ξ m i ω)
      have hpt_eq : ∀ ω, ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2 =
          ‖d ω‖ ^ 2 - 2 * ⟪e ω, d ω⟫_ℝ + ‖e ω‖ ^ 2 := fun ω ↦ by
        have h1 := havg_next ω
        have h2 : avgVec (x (m + 1) ω) - xStar = d ω - e ω := by rw [h1]; dsimp only [d, e]; abel
        rw [h2, norm_sub_sq_real, real_inner_comm]
      have hvar_avg := dsgd_avg_noise_variance (hξ_L2 m) (hvar m) (huncorr m)
      have he_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) ℙ := by
        simpa only [e, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
          hvar_avg.1.const_mul (α ^ 2)
      have hd_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) ℙ := hdet_avg_L2.norm.integrable_sq
      have hcross_int : Integrable (fun ω ↦ ⟪e ω, d ω⟫_ℝ) ℙ := by
        have he_mem : MemLp e 2 ℙ := by
          have he1 : e = α • (fun ω ↦ avgVec (fun i ↦ ξ m i ω)) := by
            ext ω; simp [e]
          rw [he1]
          exact (avgVec_memLp_two (hξ_L2 m)).const_smul α
        have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪e ω, d ω⟫_ℝ) ℙ :=
          he_mem.aestronglyMeasurable.inner hdet_avg_L2.aestronglyMeasurable
        exact (he_mem.norm.integrable_mul hdet_avg_L2.norm).mono' hmeas
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have hint_eq : ∫ ω, ‖avgVec (x (m + 1) ω) - xStar‖ ^ 2 ∂ℙ =
          (∫ ω, ‖d ω‖ ^ 2 ∂ℙ) - 2 * (∫ ω, ⟪e ω, d ω⟫_ℝ ∂ℙ) + ∫ ω, ‖e ω‖ ^ 2 ∂ℙ := by
        simp_rw [hpt_eq]
        have hadd := integral_add (f := fun ω ↦ ‖d ω‖ ^ 2 - 2 * ⟪e ω, d ω⟫_ℝ)
          (g := fun ω ↦ ‖e ω‖ ^ 2) (hd_int.sub (hcross_int.const_mul 2)) he_int
        have hsub := integral_sub hd_int (hcross_int.const_mul 2)
        simpa only [Pi.add_apply, Pi.sub_apply, integral_const_mul] using
          hadd.trans (congrArg (· + ∫ ω, ‖e ω‖ ^ 2 ∂ℙ) hsub)
      have hd_bd : ∫ ω, ‖d ω‖ ^ 2 ∂ℙ ≤
          (1 - α * μ / 2) * (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
            (3 * α * (L : ℝ) ^ 2 / (μ * n)) * (∫ ω, consensusEnergy (x m ω) ∂ℙ) := by
        have hrhs_int : Integrable (fun ω ↦ (1 - α * μ / 2) * ‖avgVec (x m ω) - xStar‖ ^ 2 +
            (3 * α * (L : ℝ) ^ 2 / (μ * n)) * consensusEnergy (x m ω)) ℙ :=
          ((hD_int m).const_mul _).add ((hcons_int m).const_mul _)
        have hm := integral_mono hd_int hrhs_int fun ω ↦
          dsgd_det_avg_step hf hF hL hμ hμL hxStar hα_pos hα_ub1 (x m ω)
        rw [integral_add ((hD_int m).const_mul _) ((hcons_int m).const_mul _),
          integral_const_mul, integral_const_mul] at hm
        exact hm
      have he_bd : ∫ ω, ‖e ω‖ ^ 2 ∂ℙ ≤ α ^ 2 * σ ^ 2 / n := by
        have heq : ∫ ω, ‖e ω‖ ^ 2 ∂ℙ = α ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ := by
          simp only [e, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
        rw [heq]
        calc
          α ^ 2 * ∫ ω, ‖avgVec (fun i ↦ ξ m i ω)‖ ^ 2 ∂ℙ
            ≤ α ^ 2 * (σ ^ 2 / n) := mul_le_mul_of_nonneg_left hvar_avg.2 (sq_nonneg α)
          _ = α ^ 2 * σ ^ 2 / n := by ring
      rw [hint_eq, hcross_avg_zero, mul_zero, sub_zero]
      linarith
    have hE_step : ∫ ω, consensusEnergy (x (m + 1) ω) ∂ℙ ≤
        ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) *
            (∫ ω, consensusEnergy (x m ω) ∂ℙ) +
          (9 * α ^ 2 * (L : ℝ) ^ 2 * n / (1 - ρ ^ 2)) *
            (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
          9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2) + α ^ 2 * n * σ ^ 2 := by
      let dᵢ (i : V) (ω : Ω) : H :=
        mixVec W (fun j ↦ x m ω j - avgVec (x m ω)) i -
          α • (F i (x m ω i) - avgVec (fun j ↦ F j (x m ω j)))
      let eᵢ (i : V) (ω : Ω) : H := α • (ξ m i ω - avgVec (fun j ↦ ξ m j ω))
      have hcons_eq : ∀ ω, consensusEnergy (x (m + 1) ω) =
          ∑ i : V, ‖dᵢ i ω‖ ^ 2 - 2 * ∑ i : V, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ + ∑ i : V, ‖eᵢ i ω‖ ^ 2 := by
        intro ω
        have hstep_i : ∀ i, x (m + 1) ω i - avgVec (x (m + 1) ω) = dᵢ i ω - eᵢ i ω := fun i ↦ by
          have hx_pi : x (m + 1) ω =
              mixVec W (x m ω) - α • (fun j ↦ F j (x m ω j) + ξ m j ω) := by
            ext j; exact hdsgd m ω j
          have havg_mix : avgVec (x (m + 1) ω) =
              avgVec (x m ω) - α • avgVec (fun j ↦ F j (x m ω j)) -
                α • avgVec (fun j ↦ ξ m j ω) := havg_next ω
          have hmix_sub : mixVec W (x m ω) i - avgVec (x m ω) =
              mixVec W (fun j ↦ x m ω j - avgVec (x m ω)) i := by
            have h1 : (fun j ↦ x m ω j - avgVec (x m ω)) = x m ω - (fun _ ↦ avgVec (x m ω)) := rfl
            rw [h1, mixVec_sub, mixVec_const hW.2.1 (avgVec (x m ω)), Pi.sub_apply]
          rw [hdsgd m ω i, havg_mix]
          dsimp only [dᵢ, eᵢ]
          rw [← hmix_sub]
          simp only [smul_add, smul_sub]
          abel
        simp only [consensusEnergy]
        calc
          ∑ i : V, ‖x (m + 1) ω i - avgVec (x (m + 1) ω)‖ ^ 2
            = ∑ i : V, (‖dᵢ i ω‖ ^ 2 - 2 * ⟪eᵢ i ω, dᵢ i ω⟫_ℝ + ‖eᵢ i ω‖ ^ 2) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hstep_i i, norm_sub_sq_real, real_inner_comm]
          _ = ∑ i : V, ‖dᵢ i ω‖ ^ 2 - 2 * ∑ i : V, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ +
                ∑ i : V, ‖eᵢ i ω‖ ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hd_L2 : ∀ i, MemLp (dᵢ i) 2 ℙ := fun i ↦ by
        have hm1 : MemLp (fun ω ↦ mixVec W (fun j ↦ x m ω j - avgVec (x m ω)) i) 2 ℙ := by
          convert memLp_finsetSum Finset.univ fun j _ ↦
            ((hx_L2 m j).sub (havg_x_L2 m)).const_smul (W i j) using 1
          ext ω; simp [mixVec]
        have hm2 : MemLp (fun ω ↦ F i (x m ω i) - avgVec (fun j ↦ F j (x m ω j))) 2 ℙ :=
          (hF_L2 i).sub hF_avg_L2
        exact hm1.sub (hm2.const_smul α)
      have hd_meas : ∀ i, StronglyMeasurable[ℱ m] (dᵢ i) := fun i ↦ by
        have hx_meas : ∀ j, StronglyMeasurable[ℱ m] (fun ω ↦ x m ω j) :=
          fun j ↦ (hnoise j).query_adapted m
        have havg_meas : StronglyMeasurable[ℱ m] (fun ω ↦ avgVec (x m ω)) :=
          avgVec_stronglyMeasurable hx_meas
        have hmix_meas : StronglyMeasurable[ℱ m]
            (fun ω ↦ mixVec W (fun j ↦ x m ω j - avgVec (x m ω)) i) := by
          have h1 : (fun ω ↦ mixVec W (fun j ↦ x m ω j - avgVec (x m ω)) i) =
              ∑ j : V, W i j • (fun ω ↦ x m ω j - avgVec (x m ω)) := by
            ext ω; simp [mixVec]
          rw [h1]
          exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
            ((hx_meas j).sub havg_meas).const_smul _
        have hF_meas : ∀ j, StronglyMeasurable[ℱ m] (fun ω ↦ F j (x m ω j)) :=
          fun j ↦ (hL j).continuous.comp_stronglyMeasurable (hx_meas j)
        have hFavg_meas : StronglyMeasurable[ℱ m] (fun ω ↦ avgVec (fun j ↦ F j (x m ω j))) :=
          avgVec_stronglyMeasurable hF_meas
        exact hmix_meas.sub (((hF_meas i).sub hFavg_meas).const_smul α)
      have he_L2 : ∀ i, MemLp (eᵢ i) 2 ℙ := fun i ↦
        ((hξ_L2 m i).sub (avgVec_memLp_two (hξ_L2 m))).const_smul α
      have hcross_cons_zero : ∫ ω, ∑ i : V, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ ∂ℙ = 0 := by
        have hint_sum : ∀ i, Integrable (fun ω ↦ ⟪eᵢ i ω, dᵢ i ω⟫_ℝ) ℙ := fun i ↦
          ((he_L2 i).norm.integrable_mul (hd_L2 i).norm).mono'
            ((he_L2 i).aestronglyMeasurable.inner (hd_L2 i).aestronglyMeasurable)
            (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        rw [integral_finsetSum _ fun i _ ↦ hint_sum i]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have he_expand : ∀ ω, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ =
            α * ⟪ξ m i ω, dᵢ i ω⟫_ℝ -
              (α * (Fintype.card V : ℝ)⁻¹) * ∑ j : V, ⟪ξ m j ω, dᵢ i ω⟫_ℝ := fun ω ↦ by
          simp only [eᵢ, avgVec, real_inner_smul_left, inner_sub_left, sum_inner]
          ring
        have hint_j : ∀ j, Integrable (fun ω ↦ ⟪ξ m j ω, dᵢ i ω⟫_ℝ) ℙ := fun j ↦
          ((hξ_L2 m j).norm.integrable_mul (hd_L2 i).norm).mono'
            ((hξ_L2 m j).aestronglyMeasurable.inner (hd_L2 i).aestronglyMeasurable)
            (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        have h0_j : ∀ j, ∫ ω, ⟪ξ m j ω, dᵢ i ω⟫_ℝ ∂ℙ = 0 := fun j ↦ by
          simpa only [innerSL_apply_apply] using
            integral_apply_eq_zero (ℱ.le m) (hd_meas i) (hint_j j)
              ((hnoise j).integrable m) ((hnoise j).condExp_eq_zero m)
        simp_rw [he_expand]
        rw [integral_sub ((hint_j i).const_mul α)
          ((integrable_finsetSum _ fun j _ ↦ hint_j j).const_mul _),
          integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j,
          h0_j i, Finset.sum_eq_zero (fun j _ ↦ h0_j j), mul_zero, mul_zero, sub_self]
      have hd_sum_int : Integrable (fun ω ↦ ∑ i : V, ‖dᵢ i ω‖ ^ 2) ℙ :=
        integrable_finsetSum _ fun i _ ↦ (hd_L2 i).norm.integrable_sq
      have hcross_sum_int : Integrable (fun ω ↦ ∑ i : V, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ) ℙ :=
        integrable_finsetSum _ fun i _ ↦
          ((he_L2 i).norm.integrable_mul (hd_L2 i).norm).mono'
            ((he_L2 i).aestronglyMeasurable.inner (hd_L2 i).aestronglyMeasurable)
            (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have htot_var := dsgd_total_noise_variance (hξ_L2 m) (hvar m)
      have he_sum_int : Integrable (fun ω ↦ ∑ i : V, ‖eᵢ i ω‖ ^ 2) ℙ := by
        have heq : ∀ ω, ∑ i : V, ‖eᵢ i ω‖ ^ 2 =
            α ^ 2 * ∑ i : V, ‖ξ m i ω - avgVec (fun j ↦ ξ m j ω)‖ ^ 2 := fun ω ↦ by
          simp only [eᵢ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
        simp_rw [heq]
        exact htot_var.1.const_mul (α ^ 2)
      have hint_eq : ∫ ω, consensusEnergy (x (m + 1) ω) ∂ℙ =
          (∫ ω, ∑ i : V, ‖dᵢ i ω‖ ^ 2 ∂ℙ) -
            2 * (∫ ω, ∑ i : V, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ ∂ℙ) +
            ∫ ω, ∑ i : V, ‖eᵢ i ω‖ ^ 2 ∂ℙ := by
        simp_rw [hcons_eq]
        have hadd := integral_add
          (f := fun ω ↦ ∑ i : V, ‖dᵢ i ω‖ ^ 2 - 2 * ∑ i : V, ⟪eᵢ i ω, dᵢ i ω⟫_ℝ)
          (g := fun ω ↦ ∑ i : V, ‖eᵢ i ω‖ ^ 2)
          (hd_sum_int.sub (hcross_sum_int.const_mul 2)) he_sum_int
        have hsub := integral_sub hd_sum_int (hcross_sum_int.const_mul 2)
        simpa only [Pi.add_apply, Pi.sub_apply, integral_const_mul] using
          hadd.trans (congrArg (· + ∫ ω, ∑ i : V, ‖eᵢ i ω‖ ^ 2 ∂ℙ) hsub)
      have hd_bd : ∫ ω, ∑ i : V, ‖dᵢ i ω‖ ^ 2 ∂ℙ ≤
          ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) *
              (∫ ω, consensusEnergy (x m ω) ∂ℙ) +
            (9 * α ^ 2 * (L : ℝ) ^ 2 * n / (1 - ρ ^ 2)) *
              (∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ) +
            9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2) := by
        have hrhs_int : Integrable (fun ω ↦
            ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) * consensusEnergy (x m ω) +
              (9 * α ^ 2 * (L : ℝ) ^ 2 * n / (1 - ρ ^ 2)) * ‖avgVec (x m ω) - xStar‖ ^ 2 +
              9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2)) ℙ :=
          (((hcons_int m).const_mul _).add ((hD_int m).const_mul _)).add (integrable_const _)
        have hm := integral_mono hd_sum_int hrhs_int fun ω ↦
          dsgd_det_consensus_step hW hL xStar ζSq α hζ (x m ω)
        have hadd1 := integral_add
          (f := fun ω ↦ ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) *
              consensusEnergy (x m ω) +
            (9 * α ^ 2 * (L : ℝ) ^ 2 * n / (1 - ρ ^ 2)) * ‖avgVec (x m ω) - xStar‖ ^ 2)
          (g := fun _ ↦ 9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2))
          (((hcons_int m).const_mul _).add ((hD_int m).const_mul _)) (integrable_const _)
        have hadd2 := integral_add
          (f := fun ω ↦ ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) *
              consensusEnergy (x m ω))
          (g := fun ω ↦ (9 * α ^ 2 * (L : ℝ) ^ 2 * n / (1 - ρ ^ 2)) *
              ‖avgVec (x m ω) - xStar‖ ^ 2)
          ((hcons_int m).const_mul _) ((hD_int m).const_mul _)
        simp only [integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
          one_mul] at hadd1 hadd2
        linarith
      have he_bd : ∫ ω, ∑ i : V, ‖eᵢ i ω‖ ^ 2 ∂ℙ ≤ α ^ 2 * n * σ ^ 2 := by
        have heq : ∫ ω, ∑ i : V, ‖eᵢ i ω‖ ^ 2 ∂ℙ =
            α ^ 2 * ∫ ω, ∑ i : V, ‖ξ m i ω - avgVec (fun j ↦ ξ m j ω)‖ ^ 2 ∂ℙ := by
          have h1 : ∀ ω, ∑ i : V, ‖eᵢ i ω‖ ^ 2 =
              α ^ 2 * ∑ i : V, ‖ξ m i ω - avgVec (fun j ↦ ξ m j ω)‖ ^ 2 := fun ω ↦ by
            simp only [eᵢ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
          simp_rw [h1, integral_const_mul]
        rw [heq]
        calc
          α ^ 2 * ∫ ω, ∑ i : V, ‖ξ m i ω - avgVec (fun j ↦ ξ m j ω)‖ ^ 2 ∂ℙ
            ≤ α ^ 2 * (n * σ ^ 2) := mul_le_mul_of_nonneg_left htot_var.2 (sq_nonneg α)
          _ = α ^ 2 * n * σ ^ 2 := by ring
      rw [hint_eq, hcross_cons_zero, mul_zero, sub_zero]
      linarith
    have hcoeff_D : (1 - α * μ / 2) + w * (9 * α ^ 2 * (L : ℝ) ^ 2 * n / (1 - ρ ^ 2)) ≤ q :=
      dsgd_coeff_D hα_pos hμ hn_pos h1ρ2_pos hα_ub3
    have hcoeff_E : 3 * α * (L : ℝ) ^ 2 / (μ * n) +
        w * ((1 + ρ ^ 2) / 2 + 9 * α ^ 2 * (L : ℝ) ^ 2 / (1 - ρ ^ 2)) ≤ q * w :=
      dsgd_coeff_E hα_pos hμ L.coe_nonneg hn_pos h1ρ2_pos hα_ub2 hα_ub4
    have hD_nn : 0 ≤ ∫ ω, ‖avgVec (x m ω) - xStar‖ ^ 2 ∂ℙ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hE_nn : 0 ≤ ∫ ω, consensusEnergy (x m ω) ∂ℙ :=
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [Φ]
    have hcomb := add_le_add hD_step (mul_le_mul_of_nonneg_left hE_step hw_nn)
    have hcomb_D := mul_le_mul_of_nonneg_right hcoeff_D hD_nn
    have hcomb_E := mul_le_mul_of_nonneg_right hcoeff_E hE_nn
    linarith
  have hq_nn : 0 ≤ q := by
    have h1 : α * μ ≤ 1 := hα_ub4.trans (by nlinarith [sq_nonneg ρ])
    dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith [mul_pos hα_pos hμ]
  have hrec := le_pow_mul_add_one_sub_pow_mul_div hq_nn hq_lt1 hstep k
  have h1q : 1 - q = α * μ / 4 := by dsimp only [q]; ring
  have hpow_nn : 0 ≤ 1 - q ^ k := sub_nonneg.mpr (pow_le_one₀ hq_nn hq_lt1.le)
  have hnoise_div :
      (α ^ 2 * σ ^ 2 / n + w * (9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2) + α ^ 2 * n * σ ^ 2)) /
          (1 - q) =
        4 * α * σ ^ 2 / (μ * n) +
          48 * α ^ 2 * (L : ℝ) ^ 2 / (μ ^ 2 * (1 - ρ ^ 2)) *
            (σ ^ 2 + 9 * ζSq / (1 - ρ ^ 2)) := by
    rw [h1q]
    dsimp only [w]
    field_simp [hα_pos.ne', hμ.ne', hn_pos.ne', h1ρ2_pos.ne']
    ring
  have hb_nn : 0 ≤ (α ^ 2 * σ ^ 2 / n +
      w * (9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2) + α ^ 2 * n * σ ^ 2)) / (1 - q) := by
    rw [hnoise_div]
    have h1 : 0 ≤ 4 * α * σ ^ 2 / (μ * n) := by positivity
    have h2 : 0 ≤ 48 * α ^ 2 * (L : ℝ) ^ 2 / (μ ^ 2 * (1 - ρ ^ 2)) *
        (σ ^ 2 + 9 * ζSq / (1 - ρ ^ 2)) := by positivity
    linarith
  have hle_b : (1 - q ^ k) * ((α ^ 2 * σ ^ 2 / n +
      w * (9 * α ^ 2 * n * ζSq / (1 - ρ ^ 2) + α ^ 2 * n * σ ^ 2)) / (1 - q)) ≤
      4 * α * σ ^ 2 / (μ * n) +
        48 * α ^ 2 * (L : ℝ) ^ 2 / (μ ^ 2 * (1 - ρ ^ 2)) *
          (σ ^ 2 + 9 * ζSq / (1 - ρ ^ 2)) := by
    rw [← hnoise_div]
    exact mul_le_of_le_one_left hb_nn (by linarith [pow_nonneg hq_nn k])
  linarith

end DSGD

end

end OptimizationDynamics.Convergence.Distributed
