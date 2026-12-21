/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiItoProduct
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEEnergy

/-! # Multidimensional Lipschitz BSDEs: Pardoux–Peng Existence, Stability, and Comparison (`16.15`)

This module formalizes general `d`-dimensional, `m`-Brownian backward stochastic differential
equations (BSDEs) on an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an
`m`-dimensional orthogonal filtered Brownian system `W` (`IsOrthogonalFilteredBrownian W ℱ μ`)
and an arbitrary finite horizon `T : ℝ≥0`:

`Y_t = ξ + ∫_t^T f(s, ω, Y_s, Z_s) ds - ∫_t^T Z_s dW_s`, `t ∈ [0, T]`.

## Main definitions

* `IsMultiBSDESolution`: strong predictable `L²` solution `(Y, Z, β, Y₀)` of a `d`-dim BSDE.
* `scaleMultiPred`: exponential time-rescaling isomorphism `φ(s, ω) ↦ e^{α s} φ(s, ω)`.
* `multiVecOf`: helper building `MultiState d` from coordinate functions.

## Main results

* `multi_bsde_stability_le`: explicit exponentially weighted `L²` stability estimate in `(Δξ, Δf)`.
* `multi_bsde_uniqueness_of_lipschitz`: global uniqueness on any finite horizon `T : ℝ≥0`.
* `existsUnique_multi_bsde_pardoux_peng`: Pardoux–Peng global existence and uniqueness of
  multidimensional Lipschitz BSDEs under `HasMultiMRT hW T` via weighted Banach contraction.
* `multi_bsde_comparison_cooperative`: coordinatewise comparison theorem for multidimensional
  cooperative `Z`-independent Lipschitz BSDEs via monotone Picard iteration.
* `exists_multi_markovian_bsde_from_pde`: Feynman–Kac BSDE representation of multidimensional
  semilinear parabolic PDE systems via `multi_ito_formula_trace`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Pack a coordinate tuple `Fin d → ℝ` into `MultiState d = EuclideanSpace ℝ (Fin d)`. -/
def multiVecOf {d : ℕ} (v : Fin d → ℝ) : MultiState d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm v

@[simp] lemma multiVecOf_apply {d : ℕ} (v : Fin d → ℝ) (a : Fin d) : multiVecOf v a = v a := rfl

lemma multiVecOf_norm_sq {d : ℕ} (v : Fin d → ℝ) : ‖multiVecOf v‖ ^ 2 = ∑ a : Fin d, (v a) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

lemma predictable_fst_measurable (ℱ : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable inferInstance Prod.fst := by
  apply measurable_of_Ioi
  intro a
  have heq : Prod.fst ⁻¹' Set.Ioi a = (Set.Ioi a ×ˢ (Set.univ : Set Ω)) := by ext z; simp
  rw [heq]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

/-- Exponential time-rescaling operator `φ(s, ω) ↦ exp(α s) * φ(s, ω)` on `PredictableL2 μ ℱ T`. -/
def scaleMultiPred (T : ℝ≥0) (α : ℝ) (φ : PredictableL2 μ ℱ T) : PredictableL2 μ ℱ T :=
  have hexp_sm : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ Real.exp (α * (p.1 : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).stronglyMeasurable
      |>.comp_measurable (predictable_fst_measurable ℱ)
  have hsm : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ Real.exp (α * (p.1 : ℝ)) * ⇑φ p) :=
    hexp_sm.mul (Lp.stronglyMeasurable φ)
  have hmem : MemLp (fun p : ℝ≥0 × Ω ↦ Real.exp (α * (p.1 : ℝ)) * ⇑φ p) 2
      (trimMeasureT (μ := μ) T ℱ) := by
    refine ((Lp.memLp φ).const_mul (Real.exp (|α| * (T : ℝ)))).mono
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) T ℱ] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (α * (p.1 : ℝ)) ≤ Real.exp (|α| * (T : ℝ)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg p.1.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) (abs_nonneg α)))
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  hmem.toLp _

lemma scaleMultiPred_coe_ae (T : ℝ≥0) (α : ℝ) (φ : PredictableL2 μ ℱ T) :
    ⇑(scaleMultiPred T α φ) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun p : ℝ≥0 × Ω ↦ Real.exp (α * (p.1 : ℝ)) * ⇑φ p := by
  dsimp only [scaleMultiPred]
  exact MemLp.coeFn_toLp _

lemma scaleMultiPred_norm_sq_eq (T : ℝ≥0) (α : ℝ) (φ : PredictableL2 μ ℱ T) :
    ‖scaleMultiPred T α φ‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, Real.exp (2 * α * (r : ℝ)) * (∫ ω, (⇑φ (r, ω)) ^ 2 ∂μ) ∂timeMeasure := by
  have hL : ‖scaleMultiPred T α φ‖ ^ 2 =
      ∫ p, (⇑(scaleMultiPred T α φ) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [sq])
  rw [hL, integral_congr_ae ((scaleMultiPred_coe_ae T α φ).mono fun p hp ↦ by rw [hp])]
  have hsm : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (Real.exp (α * (p.1 : ℝ)) * ⇑φ p) ^ 2) :=
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).stronglyMeasurable
      |>.comp_measurable (predictable_fst_measurable ℱ)).mul (Lp.stronglyMeasurable φ)).pow 2
  have htrim_eq : ∫ p, (Real.exp (α * (p.1 : ℝ)) * ⇑φ p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) =
      ∫ p, (Real.exp (α * (p.1 : ℝ)) * ⇑φ p) ^ 2 ∂((timeMeasureT T).prod μ) :=
    (integral_trim ℱ.predictable_le_prod hsm).symm
  rw [htrim_eq]
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ (Real.exp (α * (p.1 : ℝ)) * ⇑φ p) ^ 2)
      ((timeMeasureT T).prod μ) := by
    refine ((predictableL2_memLp_prod φ).integrable_sq.const_mul
      ((Real.exp (|α| * (T : ℝ))) ^ 2)).mono'
      (hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    have hfst : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), p.1 ∈ Set.Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hle : Real.exp (α * (p.1 : ℝ)) ≤ Real.exp (|α| * (T : ℝ)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg p.1.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) (abs_nonneg α)))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le hle 2) (sq_nonneg _)
  rw [integral_prod _ hint]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [hint.prod_right_ae] with r _
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

lemma scaleMultiPred_cancel (T : ℝ≥0) (α : ℝ) (φ : PredictableL2 μ ℱ T) :
    scaleMultiPred T (-α) (scaleMultiPred T α φ) = φ := by
  apply Lp.ext
  filter_upwards [scaleMultiPred_coe_ae T (-α) (scaleMultiPred T α φ),
    scaleMultiPred_coe_ae T α φ] with p h1 h2
  rw [h1, h2, ← mul_assoc, ← Real.exp_add]
  simp

lemma scaleMultiPred_sub (T : ℝ≥0) (α : ℝ) (φ₁ φ₂ : PredictableL2 μ ℱ T) :
    scaleMultiPred T α (φ₁ - φ₂) = scaleMultiPred T α φ₁ - scaleMultiPred T α φ₂ := by
  apply Lp.ext
  filter_upwards [scaleMultiPred_coe_ae T α (φ₁ - φ₂),
    Lp.coeFn_sub (scaleMultiPred T α φ₁) (scaleMultiPred T α φ₂),
    scaleMultiPred_coe_ae T α φ₁, scaleMultiPred_coe_ae T α φ₂,
    Lp.coeFn_sub φ₁ φ₂] with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.sub_apply, mul_sub]

omit [IsProbabilityMeasure μ] in
/-- Carathéodory predictability and `L²` integrability of a predictable uniformly Lipschitz
`d`-dimensional BSDE generator composed with `(Y, Z)`. -/
lemma multiLipComp_memLp {T : ℝ≥0} {Ly Lz : ℝ≥0}
    (f : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d)
    (hf_sm : ∀ y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 y z))
    (hf_lip : ∀ t ω y₁ y₂ z₁ z₂,
      ‖f t ω y₁ z₁ - f t ω y₂ z₂‖ ≤
        (Ly : ℝ) * ‖y₁ - y₂‖ + (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ z₁ a j - z₂ a j)))
    (hf0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0 0 a) 2 (trimMeasureT (μ := μ) T ℱ))
    (Y : Fin d → PredictableL2 μ ℱ T) (Z : Fin d → Fin m → PredictableL2 μ ℱ T)
    (a : Fin d) :
    MemLp (fun p : ℝ≥0 × Ω ↦
      f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) a) 2
      (trimMeasureT (μ := μ) T ℱ) := by
  have hsm_f : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦
        f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) a) := by
    let E := MultiState d × (Fin d → Fin m → ℝ)
    let Φ : ℝ≥0 × Ω → E := fun p ↦ (multiVecOf fun b ↦ ⇑(Y b) p, fun b j ↦ ⇑(Z b j) p)
    have hΦ_m : Measurable[ℱ.predictable] Φ := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Measurable.prodMk ?_ ?_
      · exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
          (Measurable.of_eval fun b ↦ (Lp.stronglyMeasurable (Y b)).measurable)
      · exact Measurable.of_eval fun b ↦
          Measurable.of_eval fun j ↦ (Lp.stronglyMeasurable (Z b j)).measurable
    have hcont : ∀ p : ℝ≥0 × Ω, Continuous (fun q : E ↦ f p.1 p.2 q.1 q.2 a) := by
      intro p
      refine continuous_iff_continuousAt.mpr fun q ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      let C : ℝ := (Ly : ℝ) + (Lz : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ) + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨ε / C, div_pos hε hC_pos, fun r hr ↦ ?_⟩
      rw [Prod.dist_eq] at hr
      have h1 : ‖r.1 - q.1‖ < ε / C := by simpa [dist_eq_norm] using (max_lt_iff.mp hr).1
      have h2 : ∀ b j, |r.2 b j - q.2 b j| ≤ ε / C := fun b j ↦
        ((dist_le_pi_dist (r.2 b) (q.2 b) j).trans (dist_le_pi_dist r.2 q.2 b)).trans
          (max_lt_iff.mp hr).2.le
      have hfr : Real.sqrt (frobNormSq fun b j ↦ r.2 b j - q.2 b j) ≤
          Real.sqrt ((d * m : ℕ) : ℝ) * (ε / C) := by
        rw [frobNormSq_eq_sum_sq]
        have hsum : ∑ b : Fin d, ∑ j : Fin m, (r.2 b j - q.2 b j) ^ 2 ≤
            ((d * m : ℕ) : ℝ) * (ε / C) ^ 2 := by
          calc ∑ b : Fin d, ∑ j : Fin m, (r.2 b j - q.2 b j) ^ 2
              ≤ ∑ _b : Fin d, ∑ _j : Fin m, (ε / C) ^ 2 :=
                Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun j _ ↦ by
                  have h := abs_le.mp (h2 b j)
                  exact sq_le_sq' (by linarith) h.2
            _ = ((d * m : ℕ) : ℝ) * (ε / C) ^ 2 := by simp [Nat.cast_mul]; ring
        calc Real.sqrt _ ≤ Real.sqrt (((d * m : ℕ) : ℝ) * (ε / C) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt ((d * m : ℕ) : ℝ) * (ε / C) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (div_pos hε hC_pos).le]
      rw [Real.dist_eq]
      calc |f p.1 p.2 r.1 r.2 a - f p.1 p.2 q.1 q.2 a|
          ≤ ‖f p.1 p.2 r.1 r.2 - f p.1 p.2 q.1 q.2‖ := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (f p.1 p.2 r.1 r.2 - f p.1 p.2 q.1 q.2) a
        _ ≤ (Ly : ℝ) * ‖r.1 - q.1‖ +
              (Lz : ℝ) * Real.sqrt (frobNormSq fun b j ↦ r.2 b j - q.2 b j) :=
            hf_lip p.1 p.2 r.1 q.1 r.2 q.2
        _ ≤ (Ly : ℝ) * (ε / C) + (Lz : ℝ) * (Real.sqrt ((d * m : ℕ) : ℝ) * (ε / C)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1.le Ly.coe_nonneg)
              (mul_le_mul_of_nonneg_left hfr Lz.coe_nonneg)
        _ < C * (ε / C) := by
            have hlt : (Ly : ℝ) + (Lz : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ) < C := by
              dsimp only [C]; linarith
            calc _ = ((Ly : ℝ) + (Lz : ℝ) * Real.sqrt ((d * m : ℕ) : ℝ)) * (ε / C) := by ring
              _ < C * (ε / C) := mul_lt_mul_of_pos_right hlt (div_pos hε hC_pos)
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    have hsm_pair : ∀ q : E,
        StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 q.1 q.2 a) :=
      fun q ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
        (hf_sm q.1 q.2)
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq E
    have h_meas : Measurable (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (Φ p).1 (Φ p).2 a) := by
      classical
      let idx (n : ℕ) (p : ℝ≥0 × Ω) : ℕ :=
        Nat.find (hu_dense.exists_dist_lt (Φ p) (show (0 : ℝ) < 1 / (n + 1) by positivity))
      let g : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦ f p.1 p.2 (u (idx n p)).1 (u (idx n p)).2 a
      have hg_m : ∀ n, Measurable (g n) := fun n ↦ by
        have hidx_m : Measurable (idx n) := by
          refine measurable_to_countable' fun k ↦ ?_
          have heq : idx n ⁻¹' {k} =
              (Φ ⁻¹' Metric.ball (u k) (1 / (n + 1))) ∩
              ⋂ j < k, (Φ ⁻¹' Metric.ball (u j) (1 / (n + 1)))ᶜ := by
            ext p
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
              Set.mem_compl_iff, Metric.mem_ball, idx, Nat.find_eq_iff, not_lt, dist_comm]
          rw [heq]
          exact (hΦ_m Metric.isOpen_ball.measurableSet).inter
            (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
              (hΦ_m Metric.isOpen_ball.measurableSet).compl)
        refine measurable_of_isOpen fun U hU ↦ ?_
        have hpre : g n ⁻¹' U = ⋃ k : ℕ, (idx n ⁻¹' {k}) ∩
            ((fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (u k).1 (u k).2 a) ⁻¹' U) := by
          ext p; simp [g]
        rw [hpre]
        exact MeasurableSet.iUnion fun k ↦
          (hidx_m (measurableSet_singleton k)).inter ((hsm_pair (u k)).measurable hU.measurableSet)
      have hg_tendsto : ∀ p : ℝ≥0 × Ω, Tendsto (fun n ↦ g n p) atTop
          (𝓝 (f p.1 p.2 (Φ p).1 (Φ p).2 a)) := fun p ↦ by
        refine (hcont p).continuousAt.tendsto.comp ?_
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hd := Nat.find_spec (hu_dense.exists_dist_lt (Φ p)
          (show (0 : ℝ) < 1 / (n + 1) by positivity))
        rw [dist_comm] at hd; exact hd.le
      exact measurable_of_tendsto_metrizable hg_m (tendsto_pi_nhds.mpr hg_tendsto)
    exact h_meas.stronglyMeasurable
  have hdom : MemLp (fun p : ℝ≥0 × Ω ↦
      |f p.1 p.2 0 0 a| + (Ly : ℝ) * (∑ b : Fin d, |⇑(Y b) p|) +
        (Lz : ℝ) * (∑ b : Fin d, ∑ j : Fin m, |⇑(Z b j) p|)) 2
      (trimMeasureT (μ := μ) T ℱ) := by
    have h0 : MemLp (fun p : ℝ≥0 × Ω ↦ |f p.1 p.2 0 0 a|) 2 (trimMeasureT (μ := μ) T ℱ) :=
      (hf0 a).norm
    have hsum_abs : ∀ {ι : Type} [Fintype ι] (g : ι → PredictableL2 μ ℱ T),
        MemLp (fun p : ℝ≥0 × Ω ↦ ∑ i : ι, |⇑(g i) p|) 2 (trimMeasureT (μ := μ) T ℱ) := by
      intro ι _ g
      have := memLp_finsetSum (s := (Finset.univ : Finset ι)) (p := 2)
        (μ := trimMeasureT (μ := μ) T ℱ) (f := fun i p ↦ |⇑(g i) p|)
        (fun i _ ↦ (Lp.memLp (g i)).norm)
      refine this.congr_norm ?_ ?_
      · exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (Lp.stronglyMeasurable (g i)).norm).aestronglyMeasurable
      · exact ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs]
    have hY : MemLp (fun p : ℝ≥0 × Ω ↦ ∑ b : Fin d, |⇑(Y b) p|) 2 (trimMeasureT (μ := μ) T ℱ) :=
      hsum_abs Y
    have hZ : MemLp (fun p : ℝ≥0 × Ω ↦ ∑ b : Fin d, ∑ j : Fin m, |⇑(Z b j) p|) 2
        (trimMeasureT (μ := μ) T ℱ) := by
      have := memLp_finsetSum (s := (Finset.univ : Finset (Fin d))) (p := 2)
        (μ := trimMeasureT (μ := μ) T ℱ) (f := fun b p ↦ ∑ j : Fin m, |⇑(Z b j) p|)
        (fun b _ ↦ hsum_abs (Z b))
      refine this.congr_norm ?_ ?_
      · exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦
          Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (Lp.stronglyMeasurable (Z b j)).norm).aestronglyMeasurable
      · exact ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs]
    exact (h0.add (hY.const_mul (Ly : ℝ))).add (hZ.const_mul (Lz : ℝ))
  refine hdom.mono' hsm_f.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hnorm_Y : ‖multiVecOf fun b ↦ ⇑(Y b) p‖ ≤ ∑ b : Fin d, |⇑(Y b) p| := by
    have hsq : ‖multiVecOf fun b ↦ ⇑(Y b) p‖ ^ 2 ≤ (∑ b : Fin d, |⇑(Y b) p|) ^ 2 := by
      rw [multiVecOf_norm_sq]
      calc ∑ b : Fin d, (⇑(Y b) p) ^ 2
          = ∑ b : Fin d, |⇑(Y b) p| ^ 2 := by simp_rw [sq_abs]
        _ ≤ (∑ b : Fin d, |⇑(Y b) p|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (multiVecOf fun b ↦ ⇑(Y b) p),
      Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ abs_nonneg (⇑(Y b) p)]
  have hnorm_Z : Real.sqrt (frobNormSq fun b j ↦ ⇑(Z b j) p) ≤
      ∑ b : Fin d, ∑ j : Fin m, |⇑(Z b j) p| := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    rw [frobNormSq_eq_sum_sq]
    calc ∑ b : Fin d, ∑ j : Fin m, (⇑(Z b j) p) ^ 2
        = ∑ b : Fin d, ∑ j : Fin m, |⇑(Z b j) p| ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ b : Fin d, (∑ j : Fin m, |⇑(Z b j) p|) ^ 2 :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ ≤ (∑ b : Fin d, ∑ j : Fin m, |⇑(Z b j) p|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have htri : |f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) a| ≤
      |f p.1 p.2 0 0 a| +
        ‖f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) - f p.1 p.2 0 0‖ := by
    have h1 : |f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) a -
          f p.1 p.2 0 0 a| ≤
        ‖f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) - f p.1 p.2 0 0‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) -
          f p.1 p.2 0 0) a
    have := abs_add_le (f p.1 p.2 0 0 a)
      (f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) a - f p.1 p.2 0 0 a)
    simp only [add_sub_cancel] at this; linarith
  have hlip := hf_lip p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) 0 (fun b j ↦ ⇑(Z b j) p) 0
  have hlip' : ‖f p.1 p.2 (multiVecOf fun b ↦ ⇑(Y b) p) (fun b j ↦ ⇑(Z b j) p) -
        f p.1 p.2 0 0‖ ≤
      (Ly : ℝ) * ‖multiVecOf fun b ↦ ⇑(Y b) p‖ +
        (Lz : ℝ) * Real.sqrt (frobNormSq fun b j ↦ ⇑(Z b j) p) := by
    simpa [sub_zero] using hlip
  linarith [mul_le_mul_of_nonneg_left hnorm_Y Ly.coe_nonneg,
    mul_le_mul_of_nonneg_left hnorm_Z Lz.coe_nonneg]

/-- Strong predictable `L²` solution `(Y, Z, β, Y₀)` of the `d`-dimensional, `m`-Brownian BSDE
`Y_t = ξ + ∫_t^T f(s, ω, Y_s, Z_s) ds - ∫_t^T Z_s dW_s`. -/
structure IsMultiBSDESolution (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (f : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d)
    (ξ : Ω → MultiState d)
    (Y : ℝ≥0 → Ω → MultiState d)
    (Z : Fin d → Fin m → PredictableL2 μ ℱ T)
    (β : Fin d → PredictableL2 μ ℱ T)
    (Y₀ : Ω → MultiState d) : Prop where
  Y₀_sm : StronglyMeasurable[ℱ 0] Y₀
  Y₀_mem : MemLp Y₀ 2 μ
  eq_process : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = multiItoProcess hW T Y₀ (fun a ↦ -β a) Z t ω
  terminal : Y T =ᵐ[μ] ξ
  driver_ae : ∀ a : Fin d, ⇑(β a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
    fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (Y p.1 p.2) (fun b j ↦ ⇑(Z b j) p) a
  driver_ae_prod : ∀ a : Fin d, ⇑(β a) =ᵐ[(timeMeasureT T).prod μ]
    fun p : ℝ≥0 × Ω ↦ f p.1 p.2 (Y p.1 p.2) (fun b j ↦ ⇑(Z b j) p) a

omit [IsProbabilityMeasure μ] in
/-- Helper converting a `trimMeasureT`-a.e. equality of predictable functions into a
`(timeMeasureT T).prod μ`-a.e. equality. -/
lemma ae_prod_of_ae_trim {T : ℝ≥0} {g₁ g₂ : ℝ≥0 × Ω → ℝ}
    (h1 : StronglyMeasurable[ℱ.predictable] g₁)
    (h2 : StronglyMeasurable[ℱ.predictable] g₂)
    (h : g₁ =ᵐ[trimMeasureT (μ := μ) T ℱ] g₂) :
    g₁ =ᵐ[(timeMeasureT T).prod μ] g₂ := by
  have hms : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | g₁ p ≠ g₂ p} :=
    (measurableSet_eq_fun h1.measurable h2.measurable).compl
  change ((timeMeasureT T).prod μ) {p | g₁ p ≠ g₂ p} = 0
  rw [← trim_measurableSet_eq ℱ.predictable_le_prod hms]
  exact h

/-- `itoContinuousMod` is a.s. linear on `[0, T]` simultaneously for all `t ≤ T`. -/
lemma itoContinuousMod_sub_all (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (j : Fin m) (γ₁ γ₂ : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      itoContinuousMod T (hW.measurable j) γ₁ t ω -
        itoContinuousMod T (hW.measurable j) γ₂ t ω =
      itoContinuousMod T (hW.measurable j) (γ₁ - γ₂) t ω := by
  let Q : Set ℝ≥0 := {t : ℝ≥0 | t ≤ T ∧ ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = (t : ℝ)} ∪ {T}
  have hQ_count : Q.Countable := by
    refine Set.Countable.union ?_ (Set.countable_singleton T)
    refine (Set.countable_range (fun q : ℚ ↦ Real.toNNReal (q : ℝ))).mono fun t ht ↦ ?_
    obtain ⟨_, q, hq0, hqt⟩ := ht
    exact ⟨q, Subtype.ext (by simp [hqt])⟩
  have h_pt : ∀ t ∈ Q, ∀ᵐ ω ∂μ,
      itoContinuousMod T (hW.measurable j) γ₁ t ω -
        itoContinuousMod T (hW.measurable j) γ₂ t ω =
      itoContinuousMod T (hW.measurable j) (γ₁ - γ₂) t ω := by
    intro t ht
    have htT : t ≤ T := ht.elim (fun h ↦ h.1) (fun h ↦ h.le)
    filter_upwards [itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) γ₁ htT,
      itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) γ₂ htT,
      itoContinuousMod_modification (hW.brownian j) T (hW.measurable j)
        (hW.continuous_eval j) (γ₁ - γ₂) htT,
      Lp.coeFn_sub (itoProcessCLM (hW.brownian j) T t (hW.measurable j) γ₁)
        (itoProcessCLM (hW.brownian j) T t (hW.measurable j) γ₂)] with ω h1 h2 h3 h4
    rw [h1, h2, h3, map_sub]
    exact (h4.symm)
  have h_all_Q : ∀ᵐ ω ∂μ, ∀ t ∈ Q,
      itoContinuousMod T (hW.measurable j) γ₁ t ω -
        itoContinuousMod T (hW.measurable j) γ₂ t ω =
      itoContinuousMod T (hW.measurable j) (γ₁ - γ₂) t ω :=
    (ae_ball_iff hQ_count).mpr h_pt
  filter_upwards [h_all_Q,
    itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j) (hW.continuous_eval j) γ₁,
    itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j) (hW.continuous_eval j) γ₂,
    itoContinuousMod_continuousOn (hW.brownian j) T (hW.measurable j) (hW.continuous_eval j)
      (γ₁ - γ₂)] with ω hω hc1 hc2 hc3 t htT
  by_cases hT0 : T = 0
  · subst hT0; have ht0 : t = 0 := le_antisymm htT bot_le; subst ht0
    exact hω 0 (Or.inr rfl)
  · have hT_pos : (0 : ℝ≥0) < T := pos_iff_ne_zero.mpr hT0
    have hdense : Set.Icc (0 : ℝ≥0) T ⊆ closure Q := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hxT : x = T
      · exact ⟨T, Or.inr rfl, by simp [hxT, hε]⟩
      · have hx_lt : (x : ℝ) < (T : ℝ) := lt_of_le_of_ne (by exact_mod_cast hx.2) (by
          intro h; exact hxT (Subtype.ext h))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hx_lt (lt_add_of_pos_right (x : ℝ) hε))
        have hq_nn : 0 ≤ q := by exact_mod_cast (x.coe_nonneg.trans hq1.le)
        let qn : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq_nn⟩
        have hqn_le : qn ≤ T := by
          exact_mod_cast (hq2.le.trans (min_le_left _ _))
        have hqn_mem : qn ∈ Q := Or.inl ⟨hqn_le, q, hq_nn, rfl⟩
        refine ⟨qn, hqn_mem, ?_⟩
        rw [NNReal.dist_eq, abs_of_neg (by
          have : (x : ℝ) < (qn : ℝ) := hq1
          linarith)]
        have : (qn : ℝ) < (x : ℝ) + ε := hq2.trans_le (min_le_right _ _)
        linarith
    have hsub : Q ⊆ Set.Icc 0 T := fun u hu ↦
      hu.elim (fun h ↦ ⟨bot_le, h.1⟩) (fun h ↦ ⟨bot_le, h.le⟩)
    let fω : ℝ≥0 → ℝ := fun u ↦
      itoContinuousMod T (hW.measurable j) γ₁ u ω -
      itoContinuousMod T (hW.measurable j) γ₂ u ω
    let gω : ℝ≥0 → ℝ := fun u ↦
      itoContinuousMod T (hW.measurable j) (γ₁ - γ₂) u ω
    have hseq : ∀ n : ℕ, ∃ u ∈ Q, dist u t < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨u, hu, hdt⟩ :=
        Metric.mem_closure_iff.mp (hdense ⟨bot_le, htT⟩) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, hu, by rwa [dist_comm]⟩
    choose u huQ hud using hseq
    have hut : Filter.Tendsto u Filter.atTop (nhds t) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ (hud n).trans_le ?_⟩
        exact (one_div_le_one_div (by positivity) (by positivity)).mpr
          (by exact_mod_cast Nat.succ_le_succ hn) |>.trans hN.le
    have hft : Filter.Tendsto (fun n ↦ fω (u n)) Filter.atTop (nhds (fω t)) :=
      ((hc1.sub hc2).continuousWithinAt ⟨bot_le, htT⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hut
          (Filter.Eventually.of_forall fun n ↦ hsub (huQ n)))
    have hgt : Filter.Tendsto (fun n ↦ gω (u n)) Filter.atTop (nhds (gω t)) :=
      (hc3.continuousWithinAt ⟨bot_le, htT⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hut
          (Filter.Eventually.of_forall fun n ↦ hsub (huQ n)))
    have hfg : (fun n ↦ fω (u n)) = fun n ↦ gω (u n) := funext fun n ↦ hω (u n) (huQ n)
    rw [hfg] at hft
    exact tendsto_nhds_unique hft hgt

end Definitions

/-! ### 2. Exponentially Weighted `L²` Stability and Uniqueness -/

section StabilityAndUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Difference energy identity for two multidimensional backward Itô processes on `[t, T]`. -/
lemma multi_bsde_diff_exp_energy_subinterval
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T t : ℝ≥0} (htT : t ≤ T) (ρ : ℝ)
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hY₁₀_sm : StronglyMeasurable[ℱ 0] Y₁₀) (hY₂₀_sm : StronglyMeasurable[ℱ 0] Y₂₀)
    (hY₁₀_mem : MemLp Y₁₀ 2 μ) (hY₂₀_mem : MemLp Y₂₀ 2 μ)
    (β₁ β₂ : Fin d → PredictableL2 μ ℱ T)
    (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let Y₁ := multiItoProcess hW T Y₁₀ (fun a ↦ -β₁ a) Z₁
    let Y₂ := multiItoProcess hW T Y₂₀ (fun a ↦ -β₂ a) Z₂
    Real.exp (ρ * (t : ℝ)) * (∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
          (ρ * (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
            ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure =
      Real.exp (ρ * (T : ℝ)) * (∫ ω, ‖Y₁ T ω - Y₂ T ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, 2 * ⟪Y₁ r ω - Y₂ r ω, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)⟫ ∂μ)
          ∂timeMeasure := by
  intro Y₁ Y₂
  have hΔ := multi_bsde_exp_energy_subinterval hW htT ρ
    (hY₁₀_sm.sub hY₂₀_sm) (hY₁₀_mem.sub hY₂₀_mem)
    (fun a ↦ β₁ a - β₂ a) (fun a j ↦ Z₁ a j - Z₂ a j)
  dsimp only at hΔ
  let ΔY := multiItoProcess hW T (fun ω ↦ Y₁₀ ω - Y₂₀ ω) (fun a ↦ -(β₁ a - β₂ a))
    (fun a j ↦ Z₁ a j - Z₂ a j)
  have hΔY_eq : ∀ᵐ ω ∂μ, ∀ r ≤ T, Y₁ r ω - Y₂ r ω = ΔY r ω := by
    have hD : ∀ a : Fin d, ∀ᵐ ω ∂μ, ∀ r ≤ T,
        scalarDriftMod T ℱ (-β₁ a) r ω - scalarDriftMod T ℱ (-β₂ a) r ω =
          scalarDriftMod T ℱ (-(β₁ a - β₂ a)) r ω := fun a ↦ by
      have htrim : (fun p : ℝ≥0 × Ω ↦ ⇑(-β₁ a) p - ⇑(-β₂ a) p) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun p ↦ ⇑(-(β₁ a - β₂ a)) p := by
        filter_upwards [Lp.coeFn_neg (β₁ a), Lp.coeFn_neg (β₂ a),
          Lp.coeFn_neg (β₁ a - β₂ a), Lp.coeFn_sub (β₁ a) (β₂ a)] with p hp1 hp2 hp3 hp4
        rw [hp1, hp2, hp3]; simp only [Pi.neg_apply]; rw [hp4, Pi.sub_apply]; ring
      have hprod := ae_prod_of_ae_trim
        ((Lp.stronglyMeasurable (-β₁ a)).sub (Lp.stronglyMeasurable (-β₂ a)))
        (Lp.stronglyMeasurable (-(β₁ a - β₂ a))) htrim
      have hsw : ∀ᵐ ω ∂μ, ∀ᵐ r ∂(timeMeasureT T),
          ⇑(-β₁ a) (r, ω) - ⇑(-β₂ a) (r, ω) = ⇑(-(β₁ a - β₂ a)) (r, ω) :=
        Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
            |>.quasiMeasurePreserving.ae hprod)
      filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (-β₁ a),
        scalarDriftMod_eq_setIntegral_all T ℱ (-β₂ a),
        scalarDriftMod_eq_setIntegral_all T ℱ (-(β₁ a - β₂ a)),
        memLp_time_slice_of_predictableL2 (-β₁ a),
        memLp_time_slice_of_predictableL2 (-β₂ a), hsw] with ω hw1 hw2 hw3 hm1 hm2 hda r hr
      rw [hw1 r hr, hw2 r hr, hw3 r hr,
        ← integral_sub ((hm1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))
          ((hm2.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))]
      exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl) hda))
    have hM : ∀ (a : Fin d) (j : Fin m), ∀ᵐ ω ∂μ, ∀ r ≤ T,
        itoContinuousMod T (hW.measurable j) (Z₁ a j) r ω -
          itoContinuousMod T (hW.measurable j) (Z₂ a j) r ω =
        itoContinuousMod T (hW.measurable j) (Z₁ a j - Z₂ a j) r ω := fun a j ↦
      itoContinuousMod_sub_all hW T j (Z₁ a j) (Z₂ a j)
    filter_upwards [ae_all_iff.mpr hD, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ hM a j]
      with ω hωD hωM r hr
    ext a
    simp only [Y₁, Y₂, ΔY, multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
      PiLp.sub_apply, PiLp.add_apply]
    have hd_a := hωD a r hr
    have hm_a : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₁ a j) r ω) -
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₂ a j) r ω) =
        ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₁ a j - Z₂ a j) r ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hωM a j r hr
    linarith
  have h_sq_eq : ∀ r ≤ T, ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ = ∫ ω, ‖ΔY r ω‖ ^ 2 ∂μ := fun r hr ↦
    integral_congr_ae (hΔY_eq.mono fun ω hω ↦ by dsimp only; rw [hω r hr])
  have h_in_eq : ∀ r ≤ T,
      ∫ ω, 2 * ⟪Y₁ r ω - Y₂ r ω, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)⟫ ∂μ =
      ∫ ω, 2 * ⟪ΔY r ω, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)⟫ ∂μ := fun r hr ↦
    integral_congr_ae (hΔY_eq.mono fun ω hω ↦ by dsimp only; rw [hω r hr])
  rw [h_sq_eq t htT, h_sq_eq T le_rfl]
  convert hΔ using 2
  · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [h_sq_eq r hr.2]; rfl
  · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [h_in_eq r hr.2]; rfl

/-- **Exponentially weighted `L²` stability estimate for multidimensional Lipschitz BSDEs
(`16.15`).** For any two solutions `(Y₁, Z₁, β₁, Y₁₀)` and `(Y₂, Z₂, β₂, Y₂₀)` with generators
`(f₁, f₂)` where `f₁` is `(Ly, Lz)`-Lipschitz, and any weight `ρ ≥ 2 + 2 Ly + 2 Lz²`:
`e^{ρ t} 𝔼‖ΔY_t‖² + ∫_t^T e^{ρ r} (𝔼‖ΔY_r‖² + 𝔼‖ΔZ_r‖_F²/2) dr`
`≤ e^{ρ T} 𝔼‖Δξ‖² + ∫_t^T e^{ρ r} 𝔼‖Δf_r(Y₂, Z₂)‖² dr`.

Adapted from [pardouxpeng1990]: differs from Theorem 3.1 by giving an explicit
exponentially weighted `L²` stability inequality valid on arbitrary finite horizons `T`. -/
@[main_result, cite pardouxpeng1990 "Theorem 3.1, Existence and uniqueness of Lipschitz BSDEs"
  (relation := adapted)]
theorem multi_bsde_stability_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T t : ℝ≥0} (htT : t ≤ T)
    {Ly Lz : ℝ≥0} {ρ : ℝ} (hρ : 2 + 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 ≤ ρ)
    {f₁ f₂ : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {ξ₁ ξ₂ : Ω → MultiState d}
    (hf₁_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖f₁ s ω y₁ z₁ - f₁ s ω y₂ z₂‖ ≤
        (Ly : ℝ) * ‖y₁ - y₂‖ + (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ z₁ a j - z₂ a j)))
    {Y₁ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {β₁ β₂ : Fin d → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiBSDESolution hW T f₁ ξ₁ Y₁ Z₁ β₁ Y₁₀)
    (hS₂ : IsMultiBSDESolution hW T f₂ ξ₂ Y₂ Z₂ β₂ Y₂₀)
    (hδ_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖f₁ p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
        f₂ p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)‖ ^ 2)
      ((timeMeasure.restrict (Set.Ioc t T)).prod μ)) :
    Real.exp (ρ * (t : ℝ)) * (∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
          ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
            (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          ∂timeMeasure ≤
      Real.exp (ρ * (T : ℝ)) * (∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂μ) +
        ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ)
          ∂timeMeasure := by
  let P₁ := multiItoProcess hW T Y₁₀ (fun a ↦ -β₁ a) Z₁
  let P₂ := multiItoProcess hW T Y₂₀ (fun a ↦ -β₂ a) Z₂
  have hE := multi_bsde_diff_exp_energy_subinterval hW htT ρ
    hS₁.Y₀_sm hS₂.Y₀_sm hS₁.Y₀_mem hS₂.Y₀_mem β₁ β₂ Z₁ Z₂
  dsimp only at hE
  have hY_eq : ∀ r ≤ T, ∀ᵐ ω ∂μ, Y₁ r ω - Y₂ r ω = P₁ r ω - P₂ r ω := fun r hr ↦ by
    filter_upwards [hS₁.eq_process, hS₂.eq_process] with ω h1 h2
    rw [h1 r hr, h2 r hr]
  have hterm : ∫ ω, ‖P₁ T ω - P₂ T ω‖ ^ 2 ∂μ = ∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hY_eq T le_rfl, hS₁.terminal, hS₂.terminal] with ω h0 h1 h2
    rw [← h0, h1, h2]
  rw [hterm] at hE
  -- Pointwise Young's inequality:
  -- 2 ⟪ΔY, Δf⟫ ≤ (2 Ly + 2 Lz² + 1) ‖ΔY‖² + ½ ‖ΔZ‖_F² + ‖δf‖²
  have hpt_young : ∀ (ΔY δ : MultiState d) (ΔZ : Fin d → Fin m → ℝ) (Δf : MultiState d),
      ‖Δf‖ ≤ (Ly : ℝ) * ‖ΔY‖ + (Lz : ℝ) * Real.sqrt (frobNormSq ΔZ) + ‖δ‖ →
      2 * ⟪ΔY, Δf⟫ ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * ‖ΔY‖ ^ 2 +
        (1 / 2 : ℝ) * frobNormSq ΔZ + ‖δ‖ ^ 2 := by
    intro ΔY δ ΔZ Δf hle
    have hcs : ⟪ΔY, Δf⟫ ≤ ‖ΔY‖ * ‖Δf‖ := real_inner_le_norm ΔY Δf
    have hy1 : 2 * (Lz : ℝ) * ‖ΔY‖ * Real.sqrt (frobNormSq ΔZ) ≤
        2 * (Lz : ℝ) ^ 2 * ‖ΔY‖ ^ 2 + (1 / 2 : ℝ) * frobNormSq ΔZ := by
      have hfz : Real.sqrt (frobNormSq ΔZ) ^ 2 = frobNormSq ΔZ := Real.sq_sqrt (frobNormSq_nonneg _)
      nlinarith [sq_nonneg (2 * (Lz : ℝ) * ‖ΔY‖ - Real.sqrt (frobNormSq ΔZ)), hfz]
    have hy2 : 2 * ‖ΔY‖ * ‖δ‖ ≤ ‖ΔY‖ ^ 2 + ‖δ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ΔY‖ - ‖δ‖)]
    nlinarith [norm_nonneg ΔY]
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc t T)
  have : IsFiniteMeasure μr :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hβ_ae_prod : ∀ᵐ p : ℝ≥0 × Ω ∂(μr.prod μ),
      ∀ a : Fin d, ⇑(β₁ a - β₂ a) p =
        (f₁ p.1 p.2 (Y₁ p.1 p.2) (fun b j ↦ ⇑(Z₁ b j) p) -
          f₂ p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)) a := by
    have hle_m : μr.prod μ ≤ (timeMeasureT T).prod μ :=
      Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl
    refine ae_all_iff.mpr fun a ↦ ?_
    have hsub : ∀ᵐ p : ℝ≥0 × Ω ∂(μr.prod μ), ⇑(β₁ a - β₂ a) p = ⇑(β₁ a) p - ⇑(β₂ a) p :=
      ae_mono hle_m (ae_prod_of_ae_trim (Lp.stronglyMeasurable (β₁ a - β₂ a))
        ((Lp.stronglyMeasurable (β₁ a)).sub (Lp.stronglyMeasurable (β₂ a)))
        (Lp.coeFn_sub (β₁ a) (β₂ a)))
    filter_upwards [hsub, ae_mono hle_m (hS₁.driver_ae_prod a),
      ae_mono hle_m (hS₂.driver_ae_prod a)] with p hs h1 h2
    rw [hs, h1, h2, PiLp.sub_apply]
  have h_prod_int_bd : ∀ᵐ r ∂μr,
      ∫ ω, 2 * ⟪P₁ r ω - P₂ r ω, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)⟫ ∂μ ≤
        (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) +
        ∫ ω, ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
          f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ := by
    have hβ_r : ∀ᵐ r ∂μr, ∀ᵐ ω ∂μ, ∀ a : Fin d, ⇑(β₁ a - β₂ a) (r, ω) =
        (f₁ r ω (Y₁ r ω) (fun b j ↦ ⇑(Z₁ b j) (r, ω)) -
          f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))) a :=
      Measure.ae_ae_of_ae_prod hβ_ae_prod
    have hZ_r : ∀ᵐ r ∂μr, ∀ᵐ ω ∂μ, ∀ a j, ⇑(Z₁ a j - Z₂ a j) (r, ω) =
        ⇑(Z₁ a j) (r, ω) - ⇑(Z₂ a j) (r, ω) := by
      have hle_m : μr.prod μ ≤ (timeMeasureT T).prod μ :=
        Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl
      refine ae_all_iff.mpr (fun a ↦ ae_all_iff.mpr fun j ↦ ?_) |>.mono fun r hr ↦
        ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ hr a j
      have hsub := ae_mono hle_m (ae_prod_of_ae_trim (Lp.stronglyMeasurable (Z₁ a j - Z₂ a j))
        ((Lp.stronglyMeasurable (Z₁ a j)).sub (Lp.stronglyMeasurable (Z₂ a j)))
        (Lp.coeFn_sub (Z₁ a j) (Z₂ a j)))
      exact Measure.ae_ae_of_ae_prod hsub
    have hΔP_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖P₁ p.1 p.2 - P₂ p.1 p.2‖ ^ 2) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        ((multiItoProcess_memLp_prod hW htT le_rfl hS₁.Y₀_sm hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁ a).sub
         (multiItoProcess_memLp_prod hW htT le_rfl hS₂.Y₀_sm hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂ a))
          |>.integrable_sq).congr (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (P₁ p.1 p.2 a - P₂ p.1 p.2 a) ^ 2 = ‖P₁ p.1 p.2 - P₂ p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq]; rfl)
    have hΔZ_sq : Integrable (fun p : ℝ≥0 × Ω ↦
        frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p)) (μr.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          predictableL2_mul_integrable_Ioc le_rfl (Z₁ a j - Z₂ a j) (Z₁ a j - Z₂ a j)
    have hΔPβ_int : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * ⟪P₁ p.1 p.2 - P₂ p.1 p.2, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) p⟫) (μr.prod μ) := by
      have hsum : Integrable (fun p : ℝ≥0 × Ω ↦
          ∑ a : Fin d, (P₁ p.1 p.2 - P₂ p.1 p.2) a * ⇑(β₁ a - β₂ a) p) (μr.prod μ) :=
        integrable_finsetSum Finset.univ fun a _ ↦
          memLp_int_mul
            ((multiItoProcess_memLp_prod hW htT le_rfl
                hS₁.Y₀_sm hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁ a).sub
             (multiItoProcess_memLp_prod hW htT le_rfl
                hS₂.Y₀_sm hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂ a))
            ((predictableL2_memLp_prod (β₁ a - β₂ a)).mono_measure
              (Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl))
      exact (hsum.const_mul 2).congr (ae_of_all _ fun p ↦ by
        dsimp only
        rw [PiLp.inner_apply]; congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [multiVecOf_apply, mul_comm])
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hβ_r, hZ_r, hΔPβ_int.prod_right_ae,
      hΔP_sq.prod_right_ae, hΔZ_sq.prod_right_ae, hδ_int.prod_right_ae]
      with r hr hβω hZω hi1 hi2 hi3 hi4
    have hmono := integral_mono_ae hi1
      (integrable_add_pt (integrable_add_pt
        (hi2.const_mul (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1)) (hi3.const_mul (1 / 2))) hi4)
      (by
        filter_upwards [hY_eq r hr.2, hβω, hZω] with ω hYω hbω hzω
        have hfb_eq : (multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)) =
            f₁ r ω (Y₁ r ω) (fun b j ↦ ⇑(Z₁ b j) (r, ω)) -
            f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) := by
          ext a; exact hbω a
        rw [hfb_eq, ← hYω]
        have htri : ‖f₁ r ω (Y₁ r ω) (fun b j ↦ ⇑(Z₁ b j) (r, ω)) -
              f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ≤
            (Ly : ℝ) * ‖Y₁ r ω - Y₂ r ω‖ +
            (Lz : ℝ) * Real.sqrt (frobNormSq fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) +
            ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
              f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ := by
          have h1 := norm_add_le
            (f₁ r ω (Y₁ r ω) (fun b j ↦ ⇑(Z₁ b j) (r, ω)) -
              f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)))
            (f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
              f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)))
          rw [sub_add_sub_cancel] at h1
          have h2 := hf₁_lip r ω (Y₁ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₁ b j) (r, ω))
            (fun b j ↦ ⇑(Z₂ b j) (r, ω))
          have hfz : (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) =
              fun a j ↦ ⇑(Z₁ a j) (r, ω) - ⇑(Z₂ a j) (r, ω) := by
            ext a j; exact hzω a j
          rw [hfz]; linarith
        have hy := hpt_young (Y₁ r ω - Y₂ r ω)
          (f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)))
          (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) _ htri
        exact hy)
    rw [int_add_pt (integrable_add_pt (hi2.const_mul _) (hi3.const_mul _)) hi4] at hmono
    rw [int_add_pt (hi2.const_mul _) (hi3.const_mul _)] at hmono
    rw [integral_const_mul (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1),
      integral_const_mul (1 / 2 : ℝ)] at hmono
    exact hmono
  have hexp_bdd : ∀ r ∈ Set.Ioc t T, |Real.exp (ρ * (r : ℝ))| ≤ Real.exp (|ρ| * (T : ℝ)) :=
    fun r hr ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg r.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ)))
  have hP_sq_r : Integrable (fun r ↦ ∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) μr :=
    ((integrable_finsetSum Finset.univ fun a _ ↦
      ((multiItoProcess_memLp_prod hW htT le_rfl hS₁.Y₀_sm hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁ a).sub
       (multiItoProcess_memLp_prod hW htT le_rfl hS₂.Y₀_sm hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂ a))
        |>.integrable_sq).congr (ae_of_all _ fun p ↦ by
          change ∑ i, (P₁ p.1 p.2 i - P₂ p.1 p.2 i) ^ 2 = ‖P₁ p.1 p.2 - P₂ p.1 p.2‖ ^ 2
          rw [EuclideanSpace.real_norm_sq_eq]; rfl)).integral_prod_left
  have hZ_sq_r : Integrable (fun r ↦ ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
      μr :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        predictableL2_mul_integrable_Ioc le_rfl (Z₁ a j - Z₂ a j) (Z₁ a j - Z₂ a j))
      |>.integral_prod_left
  have hδ_r : Integrable (fun r ↦ ∫ ω, ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
      f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) μr := hδ_int.integral_prod_left
  have hPβ_r : Integrable (fun r ↦ ∫ ω, 2 * ⟪P₁ r ω - P₂ r ω,
      multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)⟫ ∂μ) μr :=
    ((integrable_finsetSum Finset.univ fun a _ ↦
      ((multiItoProcess_memLp_prod hW htT le_rfl hS₁.Y₀_sm hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁ a).sub
       (multiItoProcess_memLp_prod hW htT le_rfl hS₂.Y₀_sm hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂ a))
        |>.integrable_mul ((predictableL2_memLp_prod (β₁ a - β₂ a)).mono_measure
          (Measure.prod_mono (restrict_Ioc_le_timeMeasureT le_rfl) le_rfl))).const_mul 2
      |>.congr (ae_of_all _ fun p ↦ by
        change 2 * ∑ a : Fin d, (P₁ p.1 p.2 a - P₂ p.1 p.2 a) * ⇑(β₁ a - β₂ a) p =
          2 * ⟪P₁ p.1 p.2 - P₂ p.1 p.2, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) p⟫
        rw [PiLp.inner_apply]; simp [mul_comm])).integral_prod_left
  have hmul_int : ∀ {g : ℝ≥0 → ℝ}, Integrable g μr →
      Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) * g r) μr := fun hg ↦
    (hg.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hexp_bdd r hr) (norm_nonneg _))
  have hbd_int : ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, 2 * ⟪P₁ r ω - P₂ r ω, multiVecOf fun a ↦ ⇑(β₁ a - β₂ a) (r, ω)⟫ ∂μ) ∂timeMeasure ≤
      ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * (∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) +
          ∫ ω, ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure :=
    integral_mono_ae (hmul_int hPβ_r)
      (hmul_int (((hP_sq_r.const_mul _).add (hZ_sq_r.const_mul _)).add hδ_r))
      (h_prod_int_bd.mono fun r hr ↦ mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
  have hcombine : (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        (ρ * (∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure) -
      (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) * (∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * (∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) +
          ∫ ω, ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure) =
      (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((ρ - (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1)) * (∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * (∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)) ∂timeMeasure) -
      (∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, ‖f₁ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
          f₂ r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure) := by
    rw [← integral_sub (hmul_int (integrable_add_pt (hP_sq_r.const_mul ρ) hZ_sq_r))
        (hmul_int (integrable_add_pt
          (integrable_add_pt (hP_sq_r.const_mul _) (hZ_sq_r.const_mul _)) hδ_r)),
      ← integral_sub (hmul_int (integrable_add_pt (hP_sq_r.const_mul _) (hZ_sq_r.const_mul _)))
        (hmul_int hδ_r)]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)
  have hY_t_eq : ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ = ∫ ω, ‖P₁ t ω - P₂ t ω‖ ^ 2 ∂μ :=
    integral_congr_ae ((hY_eq t htT).mono fun ω h ↦ by dsimp only; rw [h])
  have hY_int_eq : ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure =
      ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      congr 1; congr 1
      exact integral_congr_ae ((hY_eq r hr.2).mono fun ω h ↦ by dsimp only; rw [h])
  rw [hY_t_eq, hY_int_eq]
  have hnn : ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure ≤
      ∫ r in Set.Ioc t T, Real.exp (ρ * (r : ℝ)) *
        ((ρ - (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1)) * (∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure :=
    integral_mono_ae (hmul_int (integrable_add_pt hP_sq_r (hZ_sq_r.const_mul _)))
      (hmul_int (integrable_add_pt (hP_sq_r.const_mul _) (hZ_sq_r.const_mul _)))
      (ae_of_all _ fun r ↦ mul_le_mul_of_nonneg_left
        (by
          have h1 : 1 ≤ ρ - (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1) := by linarith
          have h2 : ∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ ≤
              (ρ - (2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2 + 1)) * ∫ ω, ‖P₁ r ω - P₂ r ω‖ ^ 2 ∂μ := by
            simpa using mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ ↦ sq_nonneg _)
          linarith) (Real.exp_pos _).le)
  linarith

/-- **Global uniqueness for multidimensional Lipschitz BSDEs on any finite horizon `T : ℝ≥0`.** -/
theorem multi_bsde_uniqueness_of_lipschitz
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} {Ly Lz : ℝ≥0}
    {f : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {ξ : Ω → MultiState d}
    (hf_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖f s ω y₁ z₁ - f s ω y₂ z₂‖ ≤
        (Ly : ℝ) * ‖y₁ - y₂‖ + (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ z₁ a j - z₂ a j)))
    {Y₁ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {β₁ β₂ : Fin d → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiBSDESolution hW T f ξ Y₁ Z₁ β₁ Y₁₀)
    (hS₂ : IsMultiBSDESolution hW T f ξ Y₂ Z₂ β₂ Y₂₀) :
    (Y₁₀ =ᵐ[μ] Y₂₀) ∧ (∀ a j, Z₁ a j = Z₂ a j) ∧ (∀ a, β₁ a = β₂ a) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  let ρ : ℝ := 2 + 2 * (Ly : ℝ) + 2 * (Lz : ℝ) ^ 2
  have hst := multi_bsde_stability_le hW (zero_le : (0 : ℝ≥0) ≤ T) (ρ := ρ) (by dsimp [ρ]; linarith)
    hf_lip hS₁ hS₂ (by simp)
  simp only [sub_self, norm_zero, sq, mul_zero, integral_zero, add_zero, NNReal.coe_zero,
    Real.exp_zero, one_mul] at hst
  simp_rw [← sq] at hst
  have hY_sq_p : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2)
      ((timeMeasureT T).prod μ) :=
    ((integrable_finsetSum Finset.univ fun a _ ↦
      ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
          hS₁.Y₀_sm hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁ a).sub
       (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
          hS₂.Y₀_sm hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂ a)).integrable_sq)).congr (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS₁.eq_process,
        Measure.quasiMeasurePreserving_snd.ae hS₂.eq_process,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p h1 h2 hp
      change ∑ i, (multiItoProcess hW T Y₁₀ (fun a ↦ -β₁ a) Z₁ p.1 p.2 i -
          multiItoProcess hW T Y₂₀ (fun a ↦ -β₂ a) Z₂ p.1 p.2 i) ^ 2 =
        ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2
      rw [← h1 p.1 hp.2, ← h2 p.1 hp.2, EuclideanSpace.real_norm_sq_eq]; rfl)
  have hZ_frob_p : Integrable (fun p : ℝ≥0 × Ω ↦
      frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') p)) ((timeMeasureT T).prod μ) :=
    integrable_finsetSum Finset.univ fun a' _ ↦
      integrable_finsetSum Finset.univ fun j' _ ↦
        predictableL2_mul_integrable_Ioc (s := 0) le_rfl (Z₁ a' j' - Z₂ a' j') (Z₁ a' j' - Z₂ a' j')
  have h_eY_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
      ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) (timeMeasureT T) :=
    (hY_sq_p.integral_prod_left.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hY_sq_p.integral_prod_left.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg r.coe_nonneg]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ))))
          (norm_nonneg _))
  have h_eZ_int : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
      ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ))
      (timeMeasureT T) := by
    have hi := hZ_frob_p.integral_prod_left.const_mul (1 / 2 : ℝ)
    exact (hi.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
      ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
        |>.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg r.coe_nonneg]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ))))
          (norm_nonneg _))
  have hst_split : (∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ) +
      (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) * (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) +
      (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ)
        ∂timeMeasure) ≤ 0 := by
    have hsp : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
            (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ)
          ∂timeMeasure =
        (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) * (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ)
          ∂timeMeasure) +
        (∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ)
          ∂timeMeasure) := by
      rw [show timeMeasure.restrict (Set.Ioc 0 T) = timeMeasureT T from rfl]
      rw [← int_add_pt h_eY_int h_eZ_int]
      exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)
    linarith
  have hZ_zero : ∀ a j, Z₁ a j = Z₂ a j := fun a j ↦ by
    have hZ_nn : 0 ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure :=
      integral_nonneg fun r ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ frobNormSq_nonneg _))
    have hY_nn : 0 ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure :=
      integral_nonneg fun r ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hZ_int_eq : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, (⇑(Z₁ a j - Z₂ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure = 0 := by
      have hle : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            (∫ ω, (⇑(Z₁ a j - Z₂ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure ≤
          2 * ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
            ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ)
            ∂timeMeasure := by
        rw [← integral_const_mul]
        refine integral_mono_ae ?_ ?_ (hZ_frob_p.prod_right_ae.mono fun r hi ↦ ?_)
        · have hi := (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (Z₁ a j - Z₂ a j)
            (Z₁ a j - Z₂ a j)).integral_prod_left
          simp_rw [← sq] at hi
          exact (hi.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
            ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
              |>.aestronglyMeasurable.mul hi.aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
              rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
                rw [abs_mul, abs_of_nonneg r.coe_nonneg]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ))))
                (norm_nonneg _))
        · exact h_eZ_int.const_mul 2
        · have hle_pt : ∫ ω, (⇑(Z₁ a j - Z₂ a j) (r, ω)) ^ 2 ∂μ ≤
              ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ := by
            have hpt_le : ∀ ω, (⇑(Z₁ a j - Z₂ a j) (r, ω)) ^ 2 ≤
                frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) := fun ω ↦ by
              rw [frobNormSq_eq_sum_sq]
              exact (Finset.single_le_sum (f := fun j' ↦ (⇑(Z₁ a j' - Z₂ a j') (r, ω)) ^ 2)
                (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (f := fun a' ↦ ∑ j', (⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ^ 2)
                  (fun a' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
            have hi_aj : Integrable (fun ω ↦ (⇑(Z₁ a j - Z₂ a j) (r, ω)) ^ 2) μ :=
              hi.mono' (((multi_predictableL2_slice_stronglyMeasurable (Z₁ a j - Z₂ a j) r).mono
                (ℱ.le r)).pow 2 |>.aestronglyMeasurable)
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le ω)
            exact integral_mono hi_aj hi hpt_le
          have hnn_exp : 0 ≤ Real.exp (ρ * (r : ℝ)) := (Real.exp_pos _).le
          nlinarith
      have hsc_nn : 0 ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, (⇑(Z₁ a j - Z₂ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure :=
        integral_nonneg fun r ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
      have h_zero : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a' j' ↦ ⇑(Z₁ a' j' - Z₂ a' j') (r, ω)) ∂μ)
          ∂timeMeasure = 0 := by
        linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Y₁ 0 ω - Y₂ 0 ω‖, hst_split]
      linarith
    have hnorm := scaleMultiPred_norm_sq_eq T (ρ / 2) (Z₁ a j - Z₂ a j)
    have h2ρ : 2 * (ρ / 2) = ρ := by ring
    rw [h2ρ, hZ_int_eq] at hnorm
    have hs0 : scaleMultiPred T (ρ / 2) (Z₁ a j - Z₂ a j) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hsub0 : Z₁ a j - Z₂ a j = 0 := by
      have := congrArg (scaleMultiPred T (-(ρ / 2))) hs0
      rw [scaleMultiPred_cancel] at this
      rw [this]
      apply Lp.ext
      filter_upwards [scaleMultiPred_coe_ae T (-(ρ / 2)) (0 : PredictableL2 μ ℱ T),
        Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := μ) T ℱ)] with p h1 h2
      rw [h1, h2]; simp
    exact sub_eq_zero.mp hsub0
  have hY0_ae : Y₁₀ =ᵐ[μ] Y₂₀ := by
    have h0_nn : ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ = 0 := by
      have hnn1 : 0 ≤ ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
            (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          ∂timeMeasure :=
        integral_nonneg fun r ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
            (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ frobNormSq_nonneg _)))
      linarith
    have hsq_int : Integrable (fun ω ↦ ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2) μ := by
      have h1 : MemLp (Y₁ 0) 2 μ := (multiItoProcess_memLp hW T hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁
        (zero_le : (0 : ℝ≥0) ≤ T)).ae_eq (hS₁.eq_process.mono fun ω h ↦ (h 0 zero_le).symm)
      have h2 : MemLp (Y₂ 0) 2 μ := (multiItoProcess_memLp hW T hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂
        (zero_le : (0 : ℝ≥0) ≤ T)).ae_eq (hS₂.eq_process.mono fun ω h ↦ (h 0 zero_le).symm)
      exact (h1.sub h2).norm.integrable_sq
    have hzero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp h0_nn
    filter_upwards [hzero, hS₁.eq_process, hS₂.eq_process] with ω hω h1 h2
    have := norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hsub := sub_eq_zero.mp this
    rw [h1 0 zero_le, h2 0 zero_le, multiItoProcess_zero, multiItoProcess_zero] at hsub
    exact hsub
  -- For `Y_t =ᵐ Y'_t` and `β_a = β'_a`, use the weighted energy bound at `ρ = 2 + 2 Ly + 2 Lz²`
  -- which already implies `∫ e^{ρ r} 𝔼‖Y₁ r - Y₂ r‖² dr = 0`, hence `Y₁ = Y₂` a.e. on `[0, T] × Ω`!
  have hY_prod_eq : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), Y₁ p.1 p.2 = Y₂ p.1 p.2 := by
    have hY_int0 : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure = 0 := by
      have hnn0 : 0 ≤ ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hnn1 : 0 ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure :=
        integral_nonneg fun r ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
      have hnn2 : 0 ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          ∂timeMeasure :=
        integral_nonneg fun r ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ frobNormSq_nonneg _))
      linarith [hst_split]
    have hsq_p : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2)
        ((timeMeasureT T).prod μ) :=
      ((integrable_finsetSum Finset.univ fun a _ ↦
        ((multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            hS₁.Y₀_sm hS₁.Y₀_mem (fun a ↦ -β₁ a) Z₁ a).sub
         (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            hS₂.Y₀_sm hS₂.Y₀_mem (fun a ↦ -β₂ a) Z₂ a)).integrable_sq)).congr (by
        have hae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
            ∀ r ≤ T, True := ae_of_all _ fun _ _ _ ↦ trivial
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS₁.eq_process,
          Measure.quasiMeasurePreserving_snd.ae hS₂.eq_process,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p h1 h2 hp
        change ∑ i, (multiItoProcess hW T Y₁₀ (fun a ↦ -β₁ a) Z₁ p.1 p.2 i -
            multiItoProcess hW T Y₂₀ (fun a ↦ -β₂ a) Z₂ p.1 p.2 i) ^ 2 =
          ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2
        rw [← h1 p.1 hp.2, ← h2 p.1 hp.2, EuclideanSpace.real_norm_sq_eq]; rfl)
    have h_ae_r : ∀ᵐ r ∂(timeMeasureT T), ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ = 0 := by
      have hi : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
          ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) (timeMeasureT T) :=
        (hsq_p.integral_prod_left.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
          ((show Continuous (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ))) by fun_prop)
            |>.aestronglyMeasurable.mul hsq_p.integral_prod_left.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul, abs_of_nonneg r.coe_nonneg]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ))))
              (norm_nonneg _))
      filter_upwards [(integral_eq_zero_iff_of_nonneg
        (fun r ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)) hi).mp
        hY_int0] with r hr
      exact (mul_eq_zero.mp hr).resolve_left (Real.exp_pos _).ne'
    have htot0 : ∫ p : ℝ≥0 × Ω, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasureT T).prod μ) = 0 := by
      rw [integral_prod _ hsq_p]
      exact integral_eq_zero_of_ae h_ae_r
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_p).mp htot0]
      with p hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  have hβ_eq : ∀ a : Fin d, β₁ a = β₂ a := fun a ↦ by
    apply Lp.ext
    have h1 := hS₁.driver_ae_prod a
    have h2 := hS₂.driver_ae_prod a
    have hZ_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
        (fun b j ↦ ⇑(Z₁ b j) p) = fun b j ↦ ⇑(Z₂ b j) p :=
      ae_of_all _ fun p ↦ funext fun b ↦ funext fun j ↦ by rw [hZ_zero b j]
    have hprod : ⇑(β₁ a) =ᵐ[(timeMeasureT T).prod μ] ⇑(β₂ a) := by
      filter_upwards [h1, h2, hY_prod_eq, hZ_ae] with p hp1 hp2 hpY hpZ
      rw [hp1, hp2, hpY, hpZ]
    have hms : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | ⇑(β₁ a) p ≠ ⇑(β₂ a) p} :=
      (measurableSet_eq_fun (Lp.stronglyMeasurable (β₁ a)).measurable
        (Lp.stronglyMeasurable (β₂ a)).measurable).compl
    change trimMeasureT (μ := μ) T ℱ {p | ⇑(β₁ a) p ≠ ⇑(β₂ a) p} = 0
    exact (trim_measurableSet_eq ℱ.predictable_le_prod hms).trans hprod
  refine ⟨hY0_ae, hZ_zero, hβ_eq, ?_⟩
  filter_upwards [hS₁.eq_process, hS₂.eq_process, hY0_ae] with ω h1 h2 h0 t htT
  rw [h1 t htT, h2 t htT]
  simp only [multiItoProcess, h0]
  have hD : multiDriftProcess T ℱ (fun a ↦ -β₁ a) t ω =
      multiDriftProcess T ℱ (fun a ↦ -β₂ a) t ω := by
    ext a; simp [multiDriftProcess, hβ_eq a]
  have hM : multiItoIntegralAt hW T Z₁ t ω = multiItoIntegralAt hW T Z₂ t ω := by
    ext a; simp [multiItoIntegralAt_apply, hZ_zero]
  rw [hD, hM]

end StabilityAndUniqueness

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
