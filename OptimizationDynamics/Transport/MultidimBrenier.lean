/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Barycenter
import OptimizationDynamics.Dynamics.OptimalTransport.GeneralBarycenters

/-!
# Multidimensional Brenier–McCann Theorem and Gaussian Matrix Optimal Transport

This module upgrades `23.05` to multidimensional Euclidean spaces `E := EuclideanSpace ℝ (Fin d)`
and extends `23.10` with the absolutely continuous barycenter uniqueness corollary:

1. **General Multidimensional Brenier–McCann Theorem (`brenier_mccann_existence`)**:
   For any `μ, ν ∈ secondMomentProbabilities (0 : E)` with `μ ≪ volume`:
   - Every `W₂`-optimal coupling has cyclically monotone support `Γ := π.support`.
   - Rockafellar's cyclic-chain potential `φ` is convex on its effective domain `D` (`μ(D) = 1`),
     its convex frontier has Lebesgue measure zero (`Convex.addHaar_frontier`), so
     `μ(interior D) = 1`, and `φ` is locally Lipschitz on `interior D` and differentiable
     `μ`-a.e. by Rademacher's theorem (`[brenier1991]`, `[mccann1995]`).
   - Setting `T := gradient φ`, `(id, T)_# μ` is the UNIQUE `W₂`-optimal coupling of `(μ, ν)`,
     attains the Monge pushforward `μ.map T = ν`, and every optimal Monge map agrees `μ`-a.e.
     with `T`.
2. **Multidimensional Gaussian Matrix Brenier Transport (`gaussian_matrix_brenier_transport`)**:
   For positive-definite covariances `Sigma₁, Sigma₂ : Matrix (Fin d) (Fin d) ℝ`, constructs the
   symmetric positive-definite transport matrix `A := S₁⁻¹ * CFC.sqrt (S₁ * Sigma₂ * S₁) * S₁⁻¹`
   (`S₁ := CFC.sqrt Sigma₁`), proves `A * Sigma₁ * A = Sigma₂`, shows `x ↦ m₂ + A(x - m₁)` pushes
   `multivariateGaussian m₁ Sigma₁` to `multivariateGaussian m₂ Sigma₂` as the unique
   `W₂`-optimal coupling, and derives the exact Bures–Wasserstein trace formula (`[dowson1982]`).
3. **Euclidean Barycenter Uniqueness Corollary
   (`wasserstein_barycenter_unique_of_abs_continuous`)**:
   Combines `brenier_mccann_existence` with `wasserstein_barycenter_unique_of_unique_map` to prove
   uniqueness of `W₂` barycenters whenever at least one positive-weight marginal satisfies
   `μ i₀ ≪ volume` (`[agueh2011]`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder

namespace OptimizationDynamics

section MultidimBrenier

private def brenierChainVals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ : Set (E × E)) (p₀ : E × E) (z : E) : Set ℝ :=
  {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → E × E), p 0 = p₀ ∧ (∀ i, p i ∈ Γ) ∧
    r = (∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1)) +
      inner ℝ (p (Fin.last m)).2 (z - (p (Fin.last m)).1)}

private lemma isCyclicallyMonotone_of_optimal {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_mom : μ ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hν_mom : ν ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π μ ν)
    (hopt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ ν) :
    ∀ (k : ℕ) (x y : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, (x i, y i) ∈ π.support) →
      (∑ i : Fin (k + 1), ‖x i - y i‖ ^ 2) ≤ ∑ i : Fin (k + 1), ‖x i - y (i + 1)‖ ^ 2 := by
  classical
  intro k x y hxy
  by_contra hlt
  push Not at hlt
  let Δ : ℝ := (∑ i : Fin (k + 1), ‖x i - y i‖ ^ 2) - ∑ i : Fin (k + 1), ‖x i - y (i + 1)‖ ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  let η : ℝ := Δ / (4 * ((k : ℝ) + 1))
  have hη : 0 < η := div_pos hΔ (by positivity)
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - p.2‖ ^ 2) := (continuous_fst.sub continuous_snd).norm.pow 2
  have h_r1 : ∀ i : Fin (k + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : EuclideanSpace ℝ (Fin d), dist u (x i) < δ → dist v (y i) < δ →
        ‖x i - y i‖ ^ 2 - η < ‖u - v‖ ^ 2 := by
    intro i
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
    refine ⟨δ, hδ_pos, fun u v hu hv ↦ ?_⟩
    have hdist : dist (u, v) (x i, y i) < δ := max_lt hu hv
    have hlt_abs := (Real.dist_eq _ _ ▸ hδ hdist)
    linarith [(abs_lt.mp hlt_abs).1]
  have h_r2 : ∀ i : Fin (k + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : EuclideanSpace ℝ (Fin d), dist u (x i) < δ → dist v (y (i + 1)) < δ →
        ‖u - v‖ ^ 2 < ‖x i - y (i + 1)‖ ^ 2 + η := by
    intro i
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
    refine ⟨δ, hδ_pos, fun u v hu hv ↦ ?_⟩
    have hdist : dist (u, v) (x i, y (i + 1)) < δ := max_lt hu hv
    have hlt_abs := (Real.dist_eq _ _ ▸ hδ hdist)
    linarith [(abs_lt.mp hlt_abs).2]
  choose r₁ hr₁_pos hr₁ using h_r1
  choose r₂ hr₂_pos hr₂ using h_r2
  let δU : Fin (k + 1) → ℝ := fun i ↦ min (r₁ i) (r₂ i)
  let δV : Fin (k + 1) → ℝ := fun i ↦ min (r₁ i) (r₂ (i - 1))
  have hδU_pos (i : Fin (k + 1)) : 0 < δU i := lt_min (hr₁_pos i) (hr₂_pos i)
  have hδV_pos (i : Fin (k + 1)) : 0 < δV i := lt_min (hr₁_pos i) (hr₂_pos (i - 1))
  let U : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ Metric.ball (x i) (δU i)
  let V : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ Metric.ball (y i) (δV i)
  let W : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ U i ×ˢ V i
  have hU_open (i : Fin (k + 1)) : IsOpen (U i) := Metric.isOpen_ball
  have hV_open (i : Fin (k + 1)) : IsOpen (V i) := Metric.isOpen_ball
  have hW_open (i : Fin (k + 1)) : IsOpen (W i) := (hU_open i).prod (hV_open i)
  have hxyW (i : Fin (k + 1)) : (x i, y i) ∈ W i :=
    ⟨Metric.mem_ball_self (hδU_pos i), Metric.mem_ball_self (hδV_pos i)⟩
  have hm_pos : ∀ i : Fin (k + 1), 0 < π (W i) := fun i ↦ by
    by_contra hle
    have h0 : π (W i) = 0 := le_antisymm (not_lt.mp hle) bot_le
    have h_ev : ∀ᶠ u in (𝓝 (x i, y i)).smallSets, ¬(0 < π u) :=
      Filter.eventually_smallSets.mpr ⟨W i, (hW_open i).mem_nhds (hxyW i), fun u hu ↦
        not_lt.mpr (le_trans (measure_mono hu) h0.le)⟩
    exact (Measure.mem_support_iff.mp (hxy i)) h_ev
  have : IsProbabilityMeasure μ := hμ_mom.1
  have : IsProbabilityMeasure ν := hν_mom.1
  have hπ_prob : IsProbabilityMeasure π := by
    constructor
    rw [← measure_univ (μ := μ), ← hπ.map_fst,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hm_lt : ∀ i : Fin (k + 1), π (W i) < ∞ := fun i ↦ measure_lt_top π (W i)
  let m : Fin (k + 1) → ℝ≥0∞ := fun i ↦ π (W i)
  let invSum : ℝ≥0∞ := ∑ i : Fin (k + 1), (m i)⁻¹
  have hinv_pos : 0 < invSum :=
    lt_of_lt_of_le (ENNReal.inv_pos.mpr (hm_lt 0).ne)
      (Finset.single_le_sum (f := fun i ↦ (m i)⁻¹) (fun _ _ ↦ bot_le)
        (Finset.mem_univ (0 : Fin (k + 1))))
  have hinv_ne_top : invSum ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.inv_lt_top.mpr (hm_pos i)).ne
  let c : ℝ≥0∞ := invSum⁻¹
  have hc_pos : 0 < c := ENNReal.inv_pos.mpr hinv_ne_top
  have hc_ne_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr hinv_pos.ne'
  have hc_sum : (∑ i : Fin (k + 1), c / m i) = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    exact ENNReal.inv_mul_cancel hinv_pos.ne' hinv_ne_top
  let p : Fin (k + 1) → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ (m i)⁻¹ • π.restrict (W i)
  have hp_prob (i : Fin (k + 1)) : IsProbabilityMeasure (p i) := by
    constructor
    simp only [p, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hm_pos i).ne' (hm_lt i).ne
  let a : Fin (k + 1) → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ (p i).map Prod.fst
  let b : Fin (k + 1) → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ (p i).map Prod.snd
  have ha_prob (i : Fin (k + 1)) : IsProbabilityMeasure (a i) :=
    ⟨by rw [Measure.map_apply measurable_fst .univ, preimage_univ, measure_univ]⟩
  have hb_prob (i : Fin (k + 1)) : IsProbabilityMeasure (b i) :=
    ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩
  let σ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ∑ i : Fin (k + 1), (c / m i) • π.restrict (W i)
  have hσ_eq : σ = c • ∑ i : Fin (k + 1), p i := by
    ext s _
    simp only [σ, p, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, div_eq_mul_inv, mul_assoc]
  have hσ_le : σ ≤ π := by
    intro s
    calc
      σ s = ∑ i : Fin (k + 1), (c / m i) * π.restrict (W i) s := by
          simp [σ]
      _ ≤ ∑ i : Fin (k + 1), (c / m i) * π s := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) zero_le
      _ = (∑ i : Fin (k + 1), c / m i) * π s := (Finset.sum_mul _ _ _).symm
      _ = π s := by rw [hc_sum, one_mul]
  let ρ₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := π - σ
  have hσ_fin : IsFiniteMeasure σ := isFiniteMeasure_of_le π hσ_le
  have hρ₀_add : ρ₀ + σ = π := Measure.sub_add_cancel_of_le hσ_le
  let σ' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    c • ∑ i : Fin (k + 1), (a i).prod (b (i + 1))
  let π' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := ρ₀ + σ'
  have hπ'_coup : IsCoupling π' μ ν := by
    constructor
    · ext s hs
      have h_add : ρ₀ (Prod.fst ⁻¹' s) + σ (Prod.fst ⁻¹' s) = π (Prod.fst ⁻¹' s) := by
        have h_eq := congrArg
          (fun M : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            M (Prod.fst ⁻¹' s)) hρ₀_add
        simpa only [Measure.add_apply] using h_eq
      have h1 : (π'.map Prod.fst) s + (σ.map Prod.fst) s =
          (π.map Prod.fst) s + (σ'.map Prod.fst) s := by
        rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
          Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs]
        simp only [π', Measure.add_apply]
        calc
          ρ₀ (Prod.fst ⁻¹' s) + σ' (Prod.fst ⁻¹' s) + σ (Prod.fst ⁻¹' s)
              = (ρ₀ (Prod.fst ⁻¹' s) + σ (Prod.fst ⁻¹' s)) + σ' (Prod.fst ⁻¹' s) := by ac_rfl
          _ = π (Prod.fst ⁻¹' s) + σ' (Prod.fst ⁻¹' s) := by rw [h_add]
      have hσ_fst : σ.map Prod.fst = c • ∑ i : Fin (k + 1), a i := by
        ext t ht
        rw [hσ_eq, Measure.map_apply measurable_fst ht]
        simp [a, Measure.map_apply measurable_fst ht, Finset.mul_sum]
      have hσ'_fst : σ'.map Prod.fst = c • ∑ i : Fin (k + 1), a i := by
        ext t ht
        rw [Measure.map_apply measurable_fst ht]
        have hm (i : Fin (k + 1)) : ((a i).prod (b (i + 1))).map Prod.fst = a i := by
          simp [Measure.map_fst_prod]
        simp only [σ', Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
        refine congrArg (c * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [← Measure.map_apply measurable_fst ht, hm i]
      have hf_ne : (σ.map Prod.fst) s ≠ ∞ := by
        rw [Measure.map_apply measurable_fst hs]
        exact ((hσ_le _).trans_lt (measure_lt_top π _)).ne
      rw [hσ_fst] at hf_ne
      rw [hσ_fst, hσ'_fst] at h1
      have h2 := (ENNReal.add_left_inj hf_ne).mp h1
      rw [h2, hπ.map_fst]
    · ext s hs
      have h_add : ρ₀ (Prod.snd ⁻¹' s) + σ (Prod.snd ⁻¹' s) = π (Prod.snd ⁻¹' s) := by
        have h_eq := congrArg
          (fun M : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            M (Prod.snd ⁻¹' s)) hρ₀_add
        simpa only [Measure.add_apply] using h_eq
      have h1 : (π'.map Prod.snd) s + (σ.map Prod.snd) s =
          (π.map Prod.snd) s + (σ'.map Prod.snd) s := by
        rw [Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs,
          Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs]
        simp only [π', Measure.add_apply]
        calc
          ρ₀ (Prod.snd ⁻¹' s) + σ' (Prod.snd ⁻¹' s) + σ (Prod.snd ⁻¹' s)
              = (ρ₀ (Prod.snd ⁻¹' s) + σ (Prod.snd ⁻¹' s)) + σ' (Prod.snd ⁻¹' s) := by ac_rfl
          _ = π (Prod.snd ⁻¹' s) + σ' (Prod.snd ⁻¹' s) := by rw [h_add]
      have hσ_snd : σ.map Prod.snd = c • ∑ i : Fin (k + 1), b i := by
        ext t ht
        rw [hσ_eq, Measure.map_apply measurable_snd ht]
        simp [b, Measure.map_apply measurable_snd ht, Finset.mul_sum]
      have hσ'_snd : σ'.map Prod.snd = c • ∑ i : Fin (k + 1), b i := by
        ext t ht
        rw [Measure.map_apply measurable_snd ht]
        have hm (i : Fin (k + 1)) : ((a i).prod (b (i + 1))).map Prod.snd = b (i + 1) := by
          simp [Measure.map_snd_prod]
        simp only [σ', Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
        refine congrArg (c * ·) ?_
        have h_eq_sum : (∑ i : Fin (k + 1), ((a i).prod (b (i + 1))) (Prod.snd ⁻¹' t)) =
            ∑ i : Fin (k + 1), b (i + 1) t := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Measure.map_apply measurable_snd ht, hm i]
        rw [h_eq_sum]
        exact Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 1))) (fun i ↦ b i t)
      have hf_ne : (σ.map Prod.snd) s ≠ ∞ := by
        rw [Measure.map_apply measurable_snd hs]
        exact ((hσ_le _).trans_lt (measure_lt_top π _)).ne
      rw [hσ_snd] at hf_ne
      rw [hσ_snd, hσ'_snd] at h1
      have h2 := (ENNReal.add_left_inj hf_ne).mp h1
      rw [h2, hπ.map_snd]
  have hcost_lt_top : (∫⁻ q, edist q.1 q.2 ^ 2 ∂π) < ∞ := by
    rw [hopt]
    exact wassersteinTwoCost_lt_top 0 hμ_mom.2 hν_mom.2
  have h_ae_W : ∀ i : Fin (k + 1), ∀ᵐ q ∂(p i), q ∈ W i := fun i ↦ by
    rw [ae_iff]
    simp only [p, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
    right
    change (π.restrict (W i)) (W i)ᶜ = 0
    rw [Measure.restrict_apply (hW_open i).measurableSet.compl]
    simp
  have h_ae_a : ∀ i : Fin (k + 1), ∀ᵐ u ∂(a i), u ∈ U i := fun i ↦ by
    rw [ae_iff]
    change (p i).map Prod.fst (U i)ᶜ = 0
    rw [Measure.map_apply measurable_fst (hU_open i).measurableSet.compl]
    exact measure_mono_null (fun q (hq : q.1 ∉ U i) (hmem : q ∈ W i) ↦ hq hmem.1)
      (ae_iff.mp (h_ae_W i))
  have h_ae_b : ∀ i : Fin (k + 1), ∀ᵐ v ∂(b i), v ∈ V i := fun i ↦ by
    rw [ae_iff]
    change (p i).map Prod.snd (V i)ᶜ = 0
    rw [Measure.map_apply measurable_snd (hV_open i).measurableSet.compl]
    exact measure_mono_null (fun q (hq : q.2 ∉ V i) (hmem : q ∈ W i) ↦ hq hmem.2)
      (ae_iff.mp (h_ae_W i))
  have h_ae_prod : ∀ i : Fin (k + 1), ∀ᵐ q ∂((a i).prod (b (i + 1))),
      q.1 ∈ U i ∧ q.2 ∈ V (i + 1) := fun i ↦ by
    have h1 : ∀ᵐ q ∂((a i).prod (b (i + 1))), q.1 ∈ U i := by
      have ha_map : (((a i).prod (b (i + 1))).map Prod.fst) = a i := by simp [Measure.map_fst_prod]
      have h' := ha_map.symm ▸ h_ae_a i
      exact ae_of_ae_map measurable_fst.aemeasurable h'
    have h2 : ∀ᵐ q ∂((a i).prod (b (i + 1))), q.2 ∈ V (i + 1) := by
      have hb_map : (((a i).prod (b (i + 1))).map Prod.snd) = b (i + 1) := by
        simp [Measure.map_snd_prod]
      have h' := hb_map.symm ▸ h_ae_b (i + 1)
      exact ae_of_ae_map measurable_snd.aemeasurable h'
    exact h1.and h2
  have h_p_lb (i : Fin (k + 1)) :
      ENNReal.ofReal (‖x i - y i‖ ^ 2 - η) ≤ ∫⁻ q, edist q.1 q.2 ^ 2 ∂(p i) := by
    calc
      ENNReal.ofReal (‖x i - y i‖ ^ 2 - η) = ∫⁻ _, ENNReal.ofReal (‖x i - y i‖ ^ 2 - η) ∂(p i) := by
        simp
      _ ≤ ∫⁻ q, edist q.1 q.2 ^ 2 ∂(p i) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h_ae_W i] with q hq
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (hr₁ i q.1 q.2 ?_ ?_).le
        · exact lt_of_lt_of_le hq.1 (min_le_left _ _)
        · exact lt_of_lt_of_le hq.2 (min_le_left _ _)
  have h_prod_ub (i : Fin (k + 1)) :
      (∫⁻ q, edist q.1 q.2 ^ 2 ∂((a i).prod (b (i + 1)))) ≤
        ENNReal.ofReal (‖x i - y (i + 1)‖ ^ 2 + η) := by
    calc
      (∫⁻ q, edist q.1 q.2 ^ 2 ∂((a i).prod (b (i + 1)))) ≤
          ∫⁻ _, ENNReal.ofReal (‖x i - y (i + 1)‖ ^ 2 + η) ∂((a i).prod (b (i + 1))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h_ae_prod i] with q hq
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (hr₂ i q.1 q.2 ?_ ?_).le
        · exact lt_of_lt_of_le hq.1 (min_le_right _ _)
        · have hv : dist q.2 (y (i + 1)) < min (r₁ (i + 1)) (r₂ ((i + 1) - 1)) := hq.2
          simpa only [add_sub_cancel_right] using lt_of_lt_of_le hv (min_le_right _ _)
      _ = ENNReal.ofReal (‖x i - y (i + 1)‖ ^ 2 + η) := by simp
  have h_sum_strict : (∫⁻ q, edist q.1 q.2 ^ 2 ∂σ') < ∫⁻ q, edist q.1 q.2 ^ 2 ∂σ := by
    have hL : (∫⁻ q, edist q.1 q.2 ^ 2 ∂σ') =
        c * ∑ i : Fin (k + 1), ∫⁻ q, edist q.1 q.2 ^ 2 ∂((a i).prod (b (i + 1))) := by
      simp [σ', lintegral_smul_measure]
    have hR : (∫⁻ q, edist q.1 q.2 ^ 2 ∂σ) =
        c * ∑ i : Fin (k + 1), ∫⁻ q, edist q.1 q.2 ^ 2 ∂(p i) := by
      simp [hσ_eq, lintegral_smul_measure]
    rw [hL, hR]
    refine ENNReal.mul_lt_mul_right hc_pos.ne' hc_ne_top ?_
    have h_ub_sum : (∑ i : Fin (k + 1), ∫⁻ q, edist q.1 q.2 ^ 2 ∂((a i).prod (b (i + 1)))) ≤
        ENNReal.ofReal (∑ i : Fin (k + 1), (‖x i - y (i + 1)‖ ^ 2 + η)) := by
      refine (Finset.sum_le_sum fun i _ ↦ h_prod_ub i).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
    have h_lb_sum : ENNReal.ofReal (∑ i : Fin (k + 1), max 0 (‖x i - y i‖ ^ 2 - η)) ≤
        ∑ i : Fin (k + 1), ∫⁻ q, edist q.1 q.2 ^ 2 ∂(p i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_left _ _)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h0 : 0 ≤ ‖x i - y i‖ ^ 2 - η
      · simpa [max_eq_right h0] using h_p_lb i
      · simp [max_eq_left (not_le.mp h0).le]
    have h_real_gap : (∑ i : Fin (k + 1), (‖x i - y (i + 1)‖ ^ 2 + η)) <
        ∑ i : Fin (k + 1), max 0 (‖x i - y i‖ ^ 2 - η) := by
      have h_le : (∑ i : Fin (k + 1), (‖x i - y i‖ ^ 2 - η)) ≤
          ∑ i : Fin (k + 1), max 0 (‖x i - y i‖ ^ 2 - η) :=
        Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
      have h1 : (∑ i : Fin (k + 1), (‖x i - y i‖ ^ 2 - η)) =
          (∑ i : Fin (k + 1), ‖x i - y i‖ ^ 2) - ((k : ℝ) + 1) * η := by
        simp [Finset.sum_sub_distrib]
      have h2 : (∑ i : Fin (k + 1), (‖x i - y (i + 1)‖ ^ 2 + η)) =
          (∑ i : Fin (k + 1), ‖x i - y (i + 1)‖ ^ 2) + ((k : ℝ) + 1) * η := by
        simp [Finset.sum_add_distrib]
      have h_diff : ((∑ i : Fin (k + 1), ‖x i - y (i + 1)‖ ^ 2) + ((k : ℝ) + 1) * η) <
          (∑ i : Fin (k + 1), ‖x i - y i‖ ^ 2) - ((k : ℝ) + 1) * η := by
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        dsimp [η, Δ]
        field_simp [hk0]
        linarith
      linarith
    have hpos_rhs : 0 < ∑ i : Fin (k + 1), max 0 (‖x i - y i‖ ^ 2 - η) :=
      lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ by positivity) h_real_gap
    exact h_ub_sum.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr h_real_gap |>.trans_le
      h_lb_sum)
  have hpi'_lt : (∫⁻ q, edist q.1 q.2 ^ 2 ∂π') < wassersteinTwoCost μ ν := by
    have hL : (∫⁻ q, edist q.1 q.2 ^ 2 ∂π') =
        (∫⁻ q, edist q.1 q.2 ^ 2 ∂ρ₀) + ∫⁻ q, edist q.1 q.2 ^ 2 ∂σ' := by
      simp [π', lintegral_add_measure]
    have hR : (∫⁻ q, edist q.1 q.2 ^ 2 ∂π) =
        (∫⁻ q, edist q.1 q.2 ^ 2 ∂ρ₀) + ∫⁻ q, edist q.1 q.2 ^ 2 ∂σ := by
      rw [← hρ₀_add, lintegral_add_measure]
    have hρ₀_lt : (∫⁻ q, edist q.1 q.2 ^ 2 ∂ρ₀) < ∞ := by
      have : ρ₀ ≤ π := by rw [← hρ₀_add]; exact Measure.le_add_right le_rfl
      exact (lintegral_mono' this le_rfl).trans_lt hcost_lt_top
    rw [← hopt, hL, hR]
    exact ENNReal.add_lt_add_left hρ₀_lt.ne h_sum_strict
  exact not_le_of_gt hpi'_lt (wassersteinTwoCost_le_lintegral hπ'_coup)

private lemma inner_cyclic_le_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set (E × E)}
    (hcyc : ∀ (k : ℕ) (x y : Fin (k + 1) → E), (∀ i, (x i, y i) ∈ Γ) →
      (∑ i : Fin (k + 1), ‖x i - y i‖ ^ 2) ≤ ∑ i : Fin (k + 1), ‖x i - y (i + 1)‖ ^ 2)
    {k : ℕ} {p : Fin (k + 1) → E × E} (hp : ∀ i, p i ∈ Γ) :
    (∑ i : Fin (k + 1), inner ℝ (p i).2 ((p (i + 1)).1 - (p i).1)) ≤ 0 := by
  have hrev := hcyc k (fun i ↦ (p (-i)).1) (fun i ↦ (p (-i)).2) (fun i ↦ hp (-i))
  have hsum_eq1 : (∑ i : Fin (k + 1), ‖(p (-i)).1 - (p (-i)).2‖ ^ 2) =
      ∑ i : Fin (k + 1), (‖(p i).1‖ ^ 2 + ‖(p i).2‖ ^ 2 - 2 * inner ℝ (p i).1 (p i).2) := by
    have he := Equiv.sum_comp (Equiv.neg (Fin (k + 1))) (fun i ↦ ‖(p i).1 - (p i).2‖ ^ 2)
    change (∑ i : Fin (k + 1), ‖(p (-i)).1 - (p (-i)).2‖ ^ 2) =
      ∑ i : Fin (k + 1), ‖(p i).1 - (p i).2‖ ^ 2 at he
    rw [he]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real]
    ring
  have hsum_eq2 : (∑ i : Fin (k + 1), ‖(p (-i)).1 - (p (-(i + 1))).2‖ ^ 2) =
      ∑ i : Fin (k + 1), (‖(p (i + 1)).1‖ ^ 2 + ‖(p i).2‖ ^ 2 -
        2 * inner ℝ (p (i + 1)).1 (p i).2) := by
    let e : Fin (k + 1) ≃ Fin (k + 1) := (Equiv.addRight (1 : Fin (k + 1))).trans (Equiv.neg _)
    have he := Equiv.sum_comp e (fun j ↦ ‖(p (j + 1)).1 - (p j).2‖ ^ 2)
    have h_lhs : (∑ i : Fin (k + 1), ‖(p (e i + 1)).1 - (p (e i)).2‖ ^ 2) =
        ∑ i : Fin (k + 1), ‖(p (-i)).1 - (p (-(i + 1))).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he1 : e i + 1 = -i := by simp [e]
      have he2 : e i = -(i + 1) := by simp [e]
      rw [he1, he2]
    rw [← h_lhs, he]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real]
    ring
  have hshift_x : (∑ i : Fin (k + 1), ‖(p (i + 1)).1‖ ^ 2) =
      ∑ i : Fin (k + 1), ‖(p i).1‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 1))) (fun i ↦ ‖(p i).1‖ ^ 2)
  have h_all : (∑ i : Fin (k + 1), (‖(p i).1‖ ^ 2 + ‖(p i).2‖ ^ 2 - 2 * inner ℝ (p i).1 (p i).2)) ≤
      ∑ i : Fin (k + 1),
        (‖(p (i + 1)).1‖ ^ 2 + ‖(p i).2‖ ^ 2 - 2 * inner ℝ (p (i + 1)).1 (p i).2) := by
    rw [← hsum_eq1, ← hsum_eq2]
    exact hrev
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_x] at h_all
  have h_inner : (∑ i : Fin (k + 1), inner ℝ (p i).2 ((p (i + 1)).1 - (p i).1)) =
      (∑ i : Fin (k + 1), inner ℝ (p (i + 1)).1 (p i).2) -
        ∑ i : Fin (k + 1), inner ℝ (p i).1 (p i).2 := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib, real_inner_comm (p _).2]
  linarith [h_all, h_inner]

private lemma ae_differentiableAt_convex_interior {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : ConvexOn ℝ D φ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ interior D → DifferentiableAt ℝ φ x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hloc_int : LocallyLipschitzOn (interior D) φ := hconv.locallyLipschitzOn_interior
  let c : ℕ → E := TopologicalSpace.denseSeq E
  let B : ℕ → ℕ → Set E := fun n k ↦ Metric.ball (c n) (1 / ((k : ℝ) + 1))
  let good : ℕ → ℕ → Prop := fun n k ↦
    B n k ⊆ interior D ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ (B n k)
  have hae_nk : ∀ (nk : ℕ × ℕ), ∀ᵐ x ∂(volume : Measure E),
      good nk.1 nk.2 → x ∈ B nk.1 nk.2 → DifferentiableWithinAt ℝ φ (B nk.1 nk.2) x := by
    rintro ⟨n, k⟩
    by_cases hg : good n k
    · obtain ⟨_, K, hLip⟩ := hg
      filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx _ hmem
      exact hx hmem
    · exact .of_forall fun _ hbad ↦ absurd hbad hg
  filter_upwards [ae_all_iff.mpr hae_nk] with x hx hx_int
  rcases hloc_int hx_int with ⟨K, s, hs_nhds, hLip_s⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hx_int)] at hs_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs_nhds
    (isOpen_interior.mem_nhds hx_int))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  have hd : DenseRange c := TopologicalSpace.denseRange_denseSeq E
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hd.closure_range ▸ mem_univ x)
    (1 / ((k : ℝ) + 1)) (by positivity)
  have hxB : x ∈ B n k := by
    simpa only [B, Metric.mem_ball, dist_comm] using hn
  have hB_sub : B n k ⊆ Metric.ball x r := fun y hy ↦ by
    have hd1 : dist y (c n) < 1 / ((k : ℝ) + 1) := hy
    have hd2 : dist (c n) x < 1 / ((k : ℝ) + 1) := (dist_comm x (c n)).symm ▸ hn
    have hlt : dist y x < r := by
      calc dist y x ≤ dist y (c n) + dist (c n) x := dist_triangle _ _ _
        _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add hd1 hd2
        _ < r / 2 + r / 2 := add_lt_add hk hk
        _ = r := add_halves r
    exact hlt
  have hg : good n k :=
    ⟨hB_sub.trans (hr_sub.trans Set.inter_subset_right),
      K, hLip_s.mono (hB_sub.trans (hr_sub.trans Set.inter_subset_left))⟩
  exact ((hx ⟨n, k⟩ hg hxB).differentiableAt (Metric.isOpen_ball.mem_nhds hxB))

private lemma optimal_coupling_ae_graph_of_ac {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_mom : μ ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hν_mom : ν ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hμ_ac : μ ≪ volume)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsCoupling π μ ν)
    (hopt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ ν) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      Convex ℝ D ∧ ConvexOn ℝ D φ ∧ μ (interior D) = 1 ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ φ x) ∧
      (∀ᵐ p ∂π, p.2 = gradient φ p.1) ∧
      π = μ.map (fun x ↦ (x, gradient φ x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsProbabilityMeasure μ := hμ_mom.1
  have : IsProbabilityMeasure ν := hν_mom.1
  have hπ_prob : IsProbabilityMeasure π := by
    constructor
    rw [← measure_univ (μ := μ), ← hπ.map_fst,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  let Γ : Set (E × E) := π.support
  have hΓ_ne : Γ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : π univ = π Γᶜ := by simp [h]
    rw [Measure.measure_compl_support, measure_univ] at h1
    exact one_ne_zero h1
  obtain ⟨p₀, hp₀⟩ := hΓ_ne
  have hcyc := isCyclicallyMonotone_of_optimal hμ_mom hν_mom hπ hopt
  let D : Set E := {z : E | BddAbove (brenierChainVals Γ p₀ z)}
  let φ : E → ℝ := fun z ↦ sSup (brenierChainVals Γ p₀ z)
  have hp₀_ub : ∀ r ∈ brenierChainVals Γ p₀ p₀.1, r ≤ 0 := fun r hr ↦ by
    rcases hr with ⟨m, p, hp0, hpΓ, rfl⟩
    have hle := inner_cyclic_le_zero hcyc hpΓ
    have h_eq : (∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1)) +
        inner ℝ (p (Fin.last m)).2 (p₀.1 - (p (Fin.last m)).1) =
        ∑ i : Fin (m + 1), inner ℝ (p i).2 ((p (i + 1)).1 - (p i).1) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsuc : i.castSucc + 1 = i.succ := Fin.ext (by simp)
        rw [hsuc]
      · have hlast : Fin.last m + 1 = (0 : Fin (m + 1)) :=
          Fin.ext (by simp)
        rw [hlast, hp0]
    exact h_eq ▸ hle
  have hp₀_bdd : BddAbove (brenierChainVals Γ p₀ p₀.1) := ⟨0, hp₀_ub⟩
  have hΓ_sub_D : ∀ q ∈ Γ, q.1 ∈ D ∧ ∀ z ∈ D, φ q.1 + inner ℝ q.2 (z - q.1) ≤ φ z := by
    intro q hq
    have hq_bdd : q.1 ∈ D := by
      refine ⟨inner ℝ q.2 (q.1 - p₀.1), fun r hr ↦ ?_⟩
      rcases hr with ⟨m, p, hp0, hpΓ, rfl⟩
      let p' : Fin (m + 2) → E × E := Fin.snoc p q
      have hp'0 : p' 0 = p₀ := by simpa [p'] using hp0
      have hp'Γ : ∀ i : Fin (m + 2), p' i ∈ Γ := Fin.lastCases (by simpa [p'])
        (fun j ↦ by simpa [p'] using hpΓ j)
      have h_mem : (∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1)) +
          inner ℝ (p (Fin.last m)).2 (q.1 - (p (Fin.last m)).1) +
          inner ℝ q.2 (p₀.1 - q.1) ∈ brenierChainVals Γ p₀ p₀.1 := by
        refine ⟨m + 1, p', hp'0, hp'Γ, ?_⟩
        rw [Fin.sum_univ_castSucc]
        have h_init : (∑ i : Fin m,
            inner ℝ (p' i.castSucc.castSucc).2
              ((p' i.castSucc.succ).1 - (p' i.castSucc.castSucc).1)) =
            ∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h_mid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
          rw [h_mid]
          simp only [p', Fin.snoc_castSucc]
        have h_last0 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
        rw [h_init, h_last0]
        simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
      have h_neg := hp₀_ub _ h_mem
      have h_rev : inner ℝ q.2 (p₀.1 - q.1) = -inner ℝ q.2 (q.1 - p₀.1) := by
        rw [← neg_sub q.1 p₀.1, inner_neg_right]
      linarith
    refine ⟨hq_bdd, fun z hz ↦ ?_⟩
    have hq_ne : (brenierChainVals Γ p₀ q.1).Nonempty := by
      refine ⟨inner ℝ p₀.2 (q.1 - p₀.1), 0, fun _ ↦ p₀, rfl, fun _ ↦ hp₀, by simp⟩
    have h_ub : ∀ r ∈ brenierChainVals Γ p₀ q.1, r + inner ℝ q.2 (z - q.1) ≤ φ z := by
      intro r hr
      rcases hr with ⟨m, p, hp0, hpΓ, rfl⟩
      let p' : Fin (m + 2) → E × E := Fin.snoc p q
      have hp'0 : p' 0 = p₀ := by simpa [p'] using hp0
      have hp'Γ : ∀ i : Fin (m + 2), p' i ∈ Γ := Fin.lastCases (by simpa [p'])
        (fun j ↦ by simpa [p'] using hpΓ j)
      have h_mem : (∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1)) +
          inner ℝ (p (Fin.last m)).2 (q.1 - (p (Fin.last m)).1) +
          inner ℝ q.2 (z - q.1) ∈ brenierChainVals Γ p₀ z := by
        refine ⟨m + 1, p', hp'0, hp'Γ, ?_⟩
        rw [Fin.sum_univ_castSucc]
        have h_init : (∑ i : Fin m,
            inner ℝ (p' i.castSucc.castSucc).2
              ((p' i.castSucc.succ).1 - (p' i.castSucc.castSucc).1)) =
            ∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h_mid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
          rw [h_mid]
          simp only [p', Fin.snoc_castSucc]
        have h_last0 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
        rw [h_init, h_last0]
        simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
      exact le_csSup hz h_mem
    have h_le : ∀ r ∈ brenierChainVals Γ p₀ q.1, r ≤ φ z - inner ℝ q.2 (z - q.1) :=
      fun r hr ↦ by linarith [h_ub r hr]
    linarith [csSup_le hq_ne h_le]
  have hD_conv_on : Convex ℝ D ∧ ConvexOn ℝ D φ := by
    have h_split : ∀ (z₁ z₂ : E) (a b : ℝ), a + b = 1 →
        ∀ r ∈ brenierChainVals Γ p₀ (a • z₁ + b • z₂),
          ∃ r₁ ∈ brenierChainVals Γ p₀ z₁, ∃ r₂ ∈ brenierChainVals Γ p₀ z₂,
            r = a * r₁ + b * r₂ := by
      intro z₁ z₂ a b hab r ⟨m, p, hp0, hpΓ, hr⟩
      let S := ∑ i : Fin m, inner ℝ (p i.castSucc).2 ((p i.succ).1 - (p i.castSucc).1)
      refine ⟨S + inner ℝ (p (Fin.last m)).2 (z₁ - (p (Fin.last m)).1),
        ⟨m, p, hp0, hpΓ, rfl⟩,
        S + inner ℝ (p (Fin.last m)).2 (z₂ - (p (Fin.last m)).1),
        ⟨m, p, hp0, hpΓ, rfl⟩, ?_⟩
      have hvec : (a • z₁ + b • z₂) - (p (Fin.last m)).1 =
          a • (z₁ - (p (Fin.last m)).1) + b • (z₂ - (p (Fin.last m)).1) := by
        have h1 : (p (Fin.last m)).1 = (a + b) • (p (Fin.last m)).1 := by rw [hab, one_smul]
        nth_rw 1 [h1]
        rw [add_smul, smul_sub, smul_sub]
        abel
      rw [hr, hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have : S = a * S + b * S := by linear_combination S * hab.symm
      linarith
    have hD_conv : Convex ℝ D := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      obtain ⟨M₁, hM₁⟩ := hz₁
      obtain ⟨M₂, hM₂⟩ := hz₂
      refine ⟨a * M₁ + b * M₂, fun r hr ↦ ?_⟩
      obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := h_split z₁ z₂ a b hab r hr
      exact add_le_add (mul_le_mul_of_nonneg_left (hM₁ hr₁) ha)
        (mul_le_mul_of_nonneg_left (hM₂ hr₂) hb)
    refine ⟨hD_conv, hD_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hne : (brenierChainVals Γ p₀ (a • z₁ + b • z₂)).Nonempty :=
      ⟨inner ℝ p₀.2 ((a • z₁ + b • z₂) - p₀.1), 0, fun _ ↦ p₀, rfl, fun _ ↦ hp₀, by simp⟩
    refine csSup_le hne fun r hr ↦ ?_
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := h_split z₁ z₂ a b hab r hr
    exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup hz₁ hr₁) ha)
      (mul_le_mul_of_nonneg_left (le_csSup hz₂ hr₂) hb)
  have hμ_D_compl : μ (closure D)ᶜ = 0 := by
    rw [← hπ.map_fst, Measure.map_apply measurable_fst isClosed_closure.isOpen_compl.measurableSet]
    have hsub : Prod.fst ⁻¹' (closure D)ᶜ ⊆ Γᶜ := fun q hq hqΓ ↦
      hq (subset_closure (hΓ_sub_D q hqΓ).1)
    exact measure_mono_null hsub Measure.measure_compl_support
  have h_vol_frontier : (volume : Measure E) (frontier D) = 0 :=
    hD_conv_on.1.addHaar_frontier volume
  have h_μ_frontier : μ (frontier D) = 0 := hμ_ac h_vol_frontier
  have h_μ_int_compl : μ (interior D)ᶜ = 0 := by
    have hsub : (interior D)ᶜ ⊆ (closure D)ᶜ ∪ frontier D := fun x hx ↦ by
      by_cases hxC : x ∈ closure D
      · right; exact ⟨hxC, hx⟩
      · left; exact hxC
    exact measure_mono_null hsub (measure_union_null hμ_D_compl h_μ_frontier)
  have h_μ_int : μ (interior D) = 1 := by
    have huniv : μ (interior D) + μ (interior D)ᶜ = 1 := by
      rw [measure_add_measure_compl isOpen_interior.measurableSet, measure_univ]
    rw [h_μ_int_compl, add_zero] at huniv
    exact huniv
  have h_ae_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x := by
    have h1 := hμ_ac.ae_le (ae_differentiableAt_convex_interior hD_conv_on.2)
    have h2 : ∀ᵐ x ∂μ, x ∈ interior D := ae_iff.mpr h_μ_int_compl
    filter_upwards [h1, h2] with x hx hx_int
    exact hx hx_int
  have h_π_int : ∀ᵐ p ∂π, p ∈ Γ ∧ p.1 ∈ interior D ∧ DifferentiableAt ℝ φ p.1 := by
    have h1 : ∀ᵐ p ∂π, p ∈ Γ := ae_iff.mpr Measure.measure_compl_support
    have h2 : ∀ᵐ p ∂π, p.1 ∈ interior D := by
      rw [ae_iff]
      have : {p : E × E | ¬p.1 ∈ interior D} = Prod.fst ⁻¹' (interior D)ᶜ := rfl
      rw [this, ← Measure.map_apply measurable_fst isOpen_interior.measurableSet.compl, hπ.map_fst]
      exact h_μ_int_compl
    have h3 : ∀ᵐ p ∂π, DifferentiableAt ℝ φ p.1 := by
      rw [← hπ.map_fst] at h_ae_diff
      exact ae_of_ae_map measurable_fst.aemeasurable h_ae_diff
    exact h1.and (h2.and h3)
  have hae_grad : ∀ᵐ p ∂π, p.2 = gradient φ p.1 := by
    filter_upwards [h_π_int] with p ⟨hpΓ, hp_int, hp_diff⟩
    have hsub := (hΓ_sub_D p hpΓ).2
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p.1 hp_int
    have hperp : ∀ w : E, inner ℝ (gradient φ p.1 - p.2) w = 0 := by
      intro w
      let g : ℝ → ℝ := fun t ↦ φ (p.1 + t • w) - t * inner ℝ p.2 w
      have hg_min : IsLocalMin g 0 := by
        have hnh : Metric.ball (0 : ℝ) (δ / (‖w‖ + 1)) ∈ 𝓝 (0 : ℝ) :=
          Metric.ball_mem_nhds 0 (div_pos hδ_pos (by positivity))
        filter_upwards [hnh] with t ht
        change g 0 ≤ g t
        have hball : p.1 + t • w ∈ Metric.ball p.1 δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hlt : |t| < δ / (‖w‖ + 1) := by simpa using ht
          calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (δ / (‖w‖ + 1)) * (‖w‖ + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
            _ = δ := div_mul_cancel₀ _ (by positivity)
        have hmemD : p.1 + t • w ∈ D := interior_subset (hδ_ball hball)
        have hs := hsub (p.1 + t • w) hmemD
        simp only [add_sub_cancel_left, real_inner_smul_right] at hs
        simp only [g, zero_smul, add_zero, zero_mul, sub_zero]
        linarith
      have h_line_diff : HasDerivAt (fun t : ℝ ↦ p.1 + t • w) w 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
        simpa using h1.const_add p.1
      have h_comp : HasDerivAt (fun t : ℝ ↦ φ (p.1 + t • w)) (inner ℝ (gradient φ p.1) w) 0 := by
        have hp_diff' : HasFDerivAt φ (fderiv ℝ φ p.1) (p.1 + (0 : ℝ) • w) := by
          rw [zero_smul, add_zero]
          exact hp_diff.hasFDerivAt
        have hfd := hp_diff'.comp_hasDerivAt 0 h_line_diff
        rwa [← inner_gradient_left] at hfd
      have h_sub_deriv : HasDerivAt g (inner ℝ (gradient φ p.1 - p.2) w) 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t * inner ℝ p.2 w) (inner ℝ p.2 w) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ p.2 w)
        rw [inner_sub_left]
        exact h_comp.sub h2
      exact hg_min.hasDerivAt_eq_zero h_sub_deriv
    have hnorm0 : ‖gradient φ p.1 - p.2‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hperp _
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
  let T : E → E := gradient φ
  have hT_meas : Measurable T :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)
  have hπ_eq : π = μ.map (fun x ↦ (x, T x)) := by
    calc
      π = π.map (fun p : E × E ↦ p) := Measure.map_id.symm
      _ = π.map (fun p : E × E ↦ (p.1, T p.1)) := by
        refine Measure.map_congr ?_
        filter_upwards [hae_grad] with p hp
        exact Prod.ext rfl hp
      _ = (π.map Prod.fst).map (fun x ↦ (x, T x)) :=
        (Measure.map_map (measurable_id.prodMk hT_meas) measurable_fst).symm
      _ = μ.map (fun x ↦ (x, T x)) := by rw [hπ.map_fst]
  exact ⟨D, φ, hD_conv_on.1, hD_conv_on.2, h_μ_int, h_ae_diff, hae_grad, hπ_eq⟩

/-- **General multidimensional Brenier–McCann theorem (`23.05`).**
In `E := EuclideanSpace ℝ (Fin d)`, for any `μ, ν ∈ secondMomentProbabilities (0 : E)` with
`μ ≪ volume`:
1. There exist a convex set `D ⊆ E` with `μ (interior D) = 1` and a convex potential `φ : E → ℝ`
   differentiable `μ`-a.e., setting `T := gradient φ` (measurable);
2. `T` realizes the Monge pushforward `μ.map T = ν`;
3. Every `W₂`-optimal coupling `π` of `(μ, ν)` is deterministic (`∀ᵐ p ∂π, p.2 = T p.1`) and equals
   `μ.map (fun x ↦ (x, T x))`, so the `W₂`-optimal coupling is unique;
4. Any `W₂`-optimal Monge map `S` pushing `μ` to `ν` agrees `μ`-a.e. with `T`.
This generalizes the 1D monotone transport of `[brenier1991]` and `[mccann1995]` to arbitrary
finite Euclidean dimension `d`. -/
@[main_result, cite brenier1991 "Multidimensional Brenier-McCann polar factorization in W2"
  (relation := exact)]
theorem brenier_mccann_existence {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hν : ν ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)))
    (hμ_ac : μ ≪ volume) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := gradient φ
      Convex ℝ D ∧ ConvexOn ℝ D φ ∧ μ (interior D) = 1 ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ φ x) ∧ Measurable T ∧
      μ.map T = ν ∧
      (∃! π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        IsCoupling π μ ν ∧ (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ ν) ∧
      (∀ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        IsCoupling π μ ν → (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ ν →
        (∀ᵐ p ∂π, p.2 = T p.1) ∧ π = μ.map (fun x ↦ (x, T x))) ∧
      (∀ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        Measurable S → μ.map S = ν →
        (∫⁻ x, edist x (S x) ^ 2 ∂μ) = wassersteinTwoCost μ ν →
        ∀ᵐ x ∂μ, S x = T x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hμ_prob : IsProbabilityMeasure μ := hμ.1
  have hν_prob : IsProbabilityMeasure ν := hν.1
  let C := fun p : E × E ↦ edist p.1 p.2 ^ 2
  have hC : LowerSemicontinuous C := (by fun_prop : Continuous C).lowerSemicontinuous
  let π₀ : Measure (E × E) :=
    (optimalProbabilityCoupling ⟨μ, hμ_prob⟩ ⟨ν, hν_prob⟩ C hC : Measure (E × E))
  have hπ₀ : IsCoupling π₀ μ ν :=
    isCoupling_optimalProbabilityCoupling ⟨μ, hμ_prob⟩ ⟨ν, hν_prob⟩ C hC
  have hπ₀_opt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π₀) = wassersteinTwoCost μ ν := by
    have h_eq := optimalProbabilityCoupling_cost_eq_iInf ⟨μ, hμ_prob⟩ ⟨ν, hν_prob⟩ C hC
    exact h_eq
  obtain ⟨D, φ, hD_conv, hφ_conv, hD_int, hae_diff, _, hπ₀_eq⟩ :=
    optimal_coupling_ae_graph_of_ac hμ hν hμ_ac hπ₀ hπ₀_opt
  let T : E → E := gradient φ
  have hT_meas : Measurable T :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)
  have hpush : μ.map T = ν := by
    calc
      μ.map T = (μ.map (fun x ↦ (x, T x))).map Prod.snd :=
        (Measure.map_map measurable_snd (measurable_id.prodMk hT_meas)).symm
      _ = π₀.map Prod.snd := by rw [← hπ₀_eq]
      _ = ν := hπ₀.map_snd
  have h_all_opt : ∀ π : Measure (E × E), IsCoupling π μ ν →
      (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ ν →
      (∀ᵐ p ∂π, p.2 = T p.1) ∧ π = μ.map (fun x ↦ (x, T x)) := by
    intro π hπ hopt
    let π_half : Measure (E × E) := (1 / 2 : ℝ≥0∞) • π₀ + (1 / 2 : ℝ≥0∞) • π
    have hπ_half_coup : IsCoupling π_half μ ν := by
      constructor
      · ext s hs
        rw [Measure.map_apply measurable_fst hs]
        dsimp only [π_half]
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
          ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_fst hs,
          hπ₀.map_fst, hπ.map_fst, ← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
      · ext s hs
        rw [Measure.map_apply measurable_snd hs]
        dsimp only [π_half]
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
          ← Measure.map_apply measurable_snd hs, ← Measure.map_apply measurable_snd hs,
          hπ₀.map_snd, hπ.map_snd, ← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
    have hπ_half_opt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π_half) = wassersteinTwoCost μ ν := by
      dsimp only [π_half]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        hπ₀_opt, hopt]
      simp only [smul_eq_mul]
      rw [← mul_add, ← two_mul, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    obtain ⟨_, φ', _, _, _, _, hae_half, _⟩ :=
      optimal_coupling_ae_graph_of_ac hμ hν hμ_ac hπ_half_coup hπ_half_opt
    have hnull_half : π_half {p | p.2 ≠ gradient φ' p.1} = 0 := ae_iff.mp hae_half
    have hnull₀ : π₀ {p | p.2 ≠ gradient φ' p.1} = 0 := by
      refine le_antisymm ?_ zero_le
      have h1 : (1 / 2 : ℝ≥0∞) * π₀ {p | p.2 ≠ gradient φ' p.1} ≤
          π_half {p | p.2 ≠ gradient φ' p.1} := by
        simp [π_half]
      rw [hnull_half, nonpos_iff_eq_zero, mul_eq_zero] at h1
      rcases h1 with h | h
      · exfalso; revert h; norm_num
      · exact h.le
    have hnull₁ : π {p | p.2 ≠ gradient φ' p.1} = 0 := by
      refine le_antisymm ?_ zero_le
      have h1 : (1 / 2 : ℝ≥0∞) * π {p | p.2 ≠ gradient φ' p.1} ≤
          π_half {p | p.2 ≠ gradient φ' p.1} := by
        simp [π_half]
      rw [hnull_half, nonpos_iff_eq_zero, mul_eq_zero] at h1
      rcases h1 with h | h
      · exfalso; revert h; norm_num
      · exact h.le
    have hae_T_eq : ∀ᵐ x ∂μ, T x = gradient φ' x := by
      have hae0 : ∀ᵐ p ∂π₀, p.2 = gradient φ' p.1 := ae_iff.mpr hnull₀
      rw [hπ₀_eq] at hae0
      exact ae_of_ae_map (measurable_id.prodMk hT_meas).aemeasurable hae0
    have hae_π : ∀ᵐ p ∂π, p.2 = T p.1 := by
      have h1 : ∀ᵐ p ∂π, p.2 = gradient φ' p.1 := ae_iff.mpr hnull₁
      have h2 : ∀ᵐ p ∂π, T p.1 = gradient φ' p.1 := by
        rw [← hπ.map_fst] at hae_T_eq
        exact ae_of_ae_map measurable_fst.aemeasurable hae_T_eq
      filter_upwards [h1, h2] with p hp1 hp2
      exact hp1.trans hp2.symm
    refine ⟨hae_π, ?_⟩
    calc
      π = π.map (fun p : E × E ↦ p) := Measure.map_id.symm
      _ = π.map (fun p : E × E ↦ (p.1, T p.1)) := by
        refine Measure.map_congr ?_
        filter_upwards [hae_π] with p hp
        exact Prod.ext rfl hp
      _ = (π.map Prod.fst).map (fun x ↦ (x, T x)) :=
        (Measure.map_map (measurable_id.prodMk hT_meas) measurable_fst).symm
      _ = μ.map (fun x ↦ (x, T x)) := by rw [hπ.map_fst]
  refine ⟨D, φ, hD_conv, hφ_conv, hD_int, hae_diff, hT_meas, hpush,
    ⟨π₀, ⟨hπ₀, hπ₀_opt⟩, fun π hπ ↦ (h_all_opt π hπ.1 hπ.2).2.trans hπ₀_eq.symm⟩,
    h_all_opt, ?_⟩
  intro S hSm hS_push hS_opt
  let πS : Measure (E × E) := μ.map (fun x ↦ (x, S x))
  have hmS : Measurable (fun x : E ↦ (x, S x)) := measurable_id.prodMk hSm
  have hπS : IsCoupling πS μ ν := by
    constructor
    · rw [Measure.map_map measurable_fst hmS]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hmS]; exact hS_push
  have hπS_opt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂πS) = wassersteinTwoCost μ ν := by
    rw [← hS_opt]
    exact lintegral_map (by fun_prop) hmS
  have haeS := (h_all_opt πS hπS hπS_opt).1
  exact ae_of_ae_map hmS.aemeasurable haeS

end MultidimBrenier

section BarycenterCorollary

/-- **Uniqueness of `W₂` barycenters with an absolutely continuous marginal (`23.10`, `23.05`).**
In `EuclideanSpace ℝ (Fin d)`, if any positive-weight marginal `μ i₀` (`w i₀ > 0`) is absolutely
continuous with respect to Lebesgue measure `volume`, then the `W₂` barycenter is unique
(`[agueh2011]`). -/
@[main_result, cite agueh2011
  "Uniqueness of Euclidean W2 barycenters for absolutely continuous marginals" (relation := exact)]
theorem wasserstein_barycenter_unique_of_abs_continuous {d : ℕ} {I : Type*} [Fintype I]
    (w : I → ℝ≥0) (μ : I → Measure (EuclideanSpace ℝ (Fin d)))
    {i₀ : I} (hi₀ : 0 < w i₀) (hμ_ac : μ i₀ ≪ volume)
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsWassersteinBarycenter (0 : EuclideanSpace ℝ (Fin d)) w μ ν₁)
    (h₂ : IsWassersteinBarycenter (0 : EuclideanSpace ℝ (Fin d)) w μ ν₂) :
    ν₁ = ν₂ := by
  refine wasserstein_barycenter_unique_of_unique_map (0 : EuclideanSpace ℝ (Fin d)) w μ hi₀ ?_ h₁ h₂
  intro ρ hρ π hπ hopt
  obtain ⟨_, φ, _, _, _, _, hTm, _, _, h_all, _⟩ := brenier_mccann_existence (h₁.1 i₀) hρ hμ_ac
  exact ⟨gradient φ, hTm, (h_all π hπ hopt).1⟩

end BarycenterCorollary

section GaussianMatrixBrenier

private lemma ac_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} {e : α → β}
    (he₁ : MeasurePreserving e μ₁ μ₂) (he₂ : MeasurePreserving e ν₁ ν₂) (h : μ₁ ≪ ν₁) :
    μ₂ ≪ ν₂ := fun s hs ↦ by
  rcases exists_measurable_superset_of_null hs with ⟨t, hst, htm, htv⟩
  refine measure_mono_null hst ?_
  rw [← he₁.map_eq, Measure.map_apply he₁.measurable htm]
  refine h ?_
  rw [← he₂.map_eq, Measure.map_apply he₂.measurable htm] at htv
  exact htv

private lemma pi_gaussianReal_absolutelyContinuous (d : ℕ) :
    Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) ≪ volume := by
  induction d with
  | zero =>
    rw [Measure.pi_of_empty _ finZeroElim, Measure.volume_pi_eq_dirac finZeroElim]
  | succ d ih =>
    have hmp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ gaussianReal 0 1) 0).symm
    have hmp2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have hg : gaussianReal (0 : ℝ) 1 ≪ volume :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero
    exact ac_of_measurePreserving hmp1 hmp2 (hg.prod ih)

private lemma stdGaussian_absolutelyContinuous (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ≪ volume := by
  have hmp1 : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hmp2 : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  exact ac_of_measurePreserving hmp1 hmp2 (pi_gaussianReal_absolutelyContinuous d)

private lemma posDef_of_posSemidef_injective {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hMs : M.PosSemidef) (hinj : ∀ v : Fin d → ℝ, M *ᵥ v = 0 → v = 0) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hMs.1, fun v hv ↦ ?_⟩
  have hnn : 0 ≤ star v ⬝ᵥ M *ᵥ v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMs).2 v
  refine lt_of_le_of_ne hnn fun h0 ↦ hv (hinj v ?_)
  exact (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hMs).mp h0.symm

private lemma posDef_cfc_sqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  have hS : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  refine posDef_of_posSemidef_injective hS fun v hv ↦ ?_
  have hM0 : M *ᵥ v = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef),
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  by_contra hv0
  have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv0
  rw [hM0, dotProduct_zero] at hp
  exact lt_irrefl 0 hp

private lemma gaussian_quad_convex_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m₁ m₂ : E) (L : E →L[ℝ] E)
    (hL_sym : ∀ u v : E, inner ℝ (L u) v = inner ℝ u (L v))
    (hL_pos : ∀ u : E, 0 ≤ inner ℝ (L u) u) :
    let φ : E → ℝ := fun x ↦ inner ℝ m₂ x + (1 / 2 : ℝ) * inner ℝ (L (x - m₁)) (x - m₁)
    ConvexOn ℝ univ φ ∧ ∀ x : E, gradient φ x = m₂ + L (x - m₁) := by
  intro φ
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x ↦ ?_⟩
  · have h_lin : (a • x + b • y) - m₁ = a • (x - m₁) + b • (y - m₁) := by
      have h1 : m₁ = (a + b) • m₁ := by rw [hab, one_smul]
      nth_rw 1 [h1]
      rw [add_smul, smul_sub, smul_sub]
      abel
    let u := x - m₁
    let v := y - m₁
    have h_ab : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have h_ba : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    have huv : inner ℝ (L v) u = inner ℝ (L u) v := by rw [hL_sym, real_inner_comm]
    have h_diff_quad : a * inner ℝ (L u) u + b * inner ℝ (L v) v -
        inner ℝ (L (a • u + b • v)) (a • u + b • v) =
        a * b * inner ℝ (L (u - v)) (u - v) := by
      have h_lhs : inner ℝ (L (a • u + b • v)) (a • u + b • v) =
          a ^ 2 * inner ℝ (L u) u + 2 * a * b * inner ℝ (L u) v +
            b ^ 2 * inner ℝ (L v) v := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, huv]
        ring
      have h_rhs : inner ℝ (L (u - v)) (u - v) =
          inner ℝ (L u) u - 2 * inner ℝ (L u) v + inner ℝ (L v) v := by
        simp only [map_sub, inner_sub_left, inner_sub_right, huv]
        ring
      rw [h_lhs, h_rhs]
      have h1 : a * inner ℝ (L u) u + b * inner ℝ (L v) v -
          (a ^ 2 * inner ℝ (L u) u + 2 * a * b * inner ℝ (L u) v + b ^ 2 * inner ℝ (L v) v) =
          (a - a ^ 2) * inner ℝ (L u) u - 2 * (a * b) * inner ℝ (L u) v +
            (b - b ^ 2) * inner ℝ (L v) v := by ring
      rw [h1, h_ab, h_ba]
      ring
    have hq_le : inner ℝ (L (a • u + b • v)) (a • u + b • v) ≤
        a * inner ℝ (L u) u + b * inner ℝ (L v) v := by
      have hnn : 0 ≤ a * b * inner ℝ (L (u - v)) (u - v) :=
        mul_nonneg (mul_nonneg ha hb) (hL_pos _)
      linarith [h_diff_quad, hnn]
    dsimp only [φ]
    rw [h_lin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]
    linarith [hq_le]
  · have h1 : HasGradientAt (fun z : E ↦ inner ℝ m₂ z) m₂ x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ m₂).hasFDerivAt
    have h2 : HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * inner ℝ (L (z - m₁)) (z - m₁))
        (L (x - m₁)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd_sub : HasFDerivAt (fun z : E ↦ z - m₁) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const m₁
      have hd_lin : HasFDerivAt (fun z : E ↦ L (z - m₁)) L x :=
        L.hasFDerivAt.comp x hd_sub
      have h_bilin := hd_lin.inner ℝ hd_sub
      have h_eq_deriv : fderivInnerCLM ℝ (L (x - m₁), x - m₁) ∘SL L.prod
          (ContinuousLinearMap.id ℝ E) = (2 : ℝ) • innerSL ℝ (L (x - m₁)) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [hL_sym v (x - m₁), real_inner_comm v (L (x - m₁))]
        ring
      rw [h_eq_deriv] at h_bilin
      have h_half : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * inner ℝ (L (z - m₁)) (z - m₁))
          (innerSL ℝ (L (x - m₁))) x := by
        convert h_bilin.const_mul (1 / 2 : ℝ) using 1
        rw [smul_smul]; norm_num
      exact h_half
    have h_sum : HasGradientAt φ (m₂ + L (x - m₁)) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact h1.hasFDerivAt.add h2.hasFDerivAt
    exact h_sum.gradient

private lemma gaussian_riccati_posDef {d : ℕ}
    {Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₁ : Sigma₁.PosDef) (hSigma₂ : Sigma₂.PosDef) :
    let S₁ := CFC.sqrt Sigma₁
    let R := CFC.sqrt (S₁ * Sigma₂ * S₁)
    let A := S₁⁻¹ * R * S₁⁻¹
    S₁.PosDef ∧ S₁ * S₁ = Sigma₁ ∧ S₁⁻¹ * S₁ = 1 ∧ S₁ * S₁⁻¹ = 1 ∧
      R.PosDef ∧ A.PosDef ∧ A * Sigma₁ * A = Sigma₂ := by
  intro S₁ R A
  have hS₁ : S₁.PosDef := posDef_cfc_sqrt hSigma₁
  have hS₁_sq : S₁ * S₁ = Sigma₁ :=
    CFC.sqrt_mul_sqrt_self Sigma₁ (Matrix.nonneg_iff_posSemidef.mpr hSigma₁.posSemidef)
  have hS₁_inv : S₁⁻¹.PosDef := hS₁.inv
  have hS₁_det : IsUnit S₁.det := isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'
  have hS₁_inv_mul : S₁⁻¹ * S₁ = 1 := Matrix.nonsing_inv_mul S₁ hS₁_det
  have hS₁_mul_inv : S₁ * S₁⁻¹ = 1 := Matrix.mul_nonsing_inv S₁ hS₁_det
  have hS₁t : S₁ᵀ = S₁ := by simpa using hS₁.1.eq
  have hS₂t : Sigma₂ᵀ = Sigma₂ := by simpa using hSigma₂.1.eq
  have h_congr : (S₁ * Sigma₂ * S₁).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · change (S₁ * Sigma₂ * S₁)ᴴ = S₁ * Sigma₂ * S₁
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS₁t, hS₂t,
        Matrix.mul_assoc]
    · have hSv : S₁ *ᵥ v ≠ 0 := fun h0 ↦ by
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hS₁).2 hv
        rw [h0, dotProduct_zero] at hp
        exact lt_irrefl 0 hp
      have h_eq : star v ⬝ᵥ (S₁ * Sigma₂ * S₁) *ᵥ v =
          star (S₁ *ᵥ v) ⬝ᵥ Sigma₂ *ᵥ (S₁ *ᵥ v) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← hS₁t]
        rw [Matrix.vecMul_transpose]
        rfl
      rw [h_eq]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hSigma₂).2 hSv
  have hR : R.PosDef := posDef_cfc_sqrt h_congr
  have hR_sq : R * R = S₁ * Sigma₂ * S₁ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr h_congr.posSemidef)
  have hS₁_invt : (S₁⁻¹)ᵀ = S₁⁻¹ := by simpa using hS₁_inv.1.eq
  have hRt : Rᵀ = R := by simpa using hR.1.eq
  have hA : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · change (S₁⁻¹ * R * S₁⁻¹)ᴴ = S₁⁻¹ * R * S₁⁻¹
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hS₁_invt,
        hRt, Matrix.mul_assoc]
    · have hSv : S₁⁻¹ *ᵥ v ≠ 0 := fun h0 ↦ by
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hS₁_inv).2 hv
        rw [h0, dotProduct_zero] at hp
        exact lt_irrefl 0 hp
      have h_eq : star v ⬝ᵥ (S₁⁻¹ * R * S₁⁻¹) *ᵥ v =
          star (S₁⁻¹ *ᵥ v) ⬝ᵥ R *ᵥ (S₁⁻¹ *ᵥ v) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← hS₁_invt]
        rw [Matrix.vecMul_transpose]
        rfl
      rw [h_eq]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hSv
  have h_riccati : A * Sigma₁ * A = Sigma₂ := by
    dsimp only [A]
    calc
      (S₁⁻¹ * R * S₁⁻¹) * Sigma₁ * (S₁⁻¹ * R * S₁⁻¹)
          = (S₁⁻¹ * R * S₁⁻¹) * (S₁ * S₁) * (S₁⁻¹ * R * S₁⁻¹) := by rw [hS₁_sq]
      _ = S₁⁻¹ * R * (S₁⁻¹ * S₁) * (S₁ * S₁⁻¹) * R * S₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S₁⁻¹ * (R * R) * S₁⁻¹ := by
          rw [hS₁_inv_mul, hS₁_mul_inv, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = S₁⁻¹ * (S₁ * Sigma₂ * S₁) * S₁⁻¹ := by rw [hR_sq]
      _ = (S₁⁻¹ * S₁) * Sigma₂ * (S₁ * S₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Sigma₂ := by rw [hS₁_inv_mul, hS₁_mul_inv, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hS₁, hS₁_sq, hS₁_inv_mul, hS₁_mul_inv, hR, hA, h_riccati⟩

private lemma integrable_comp_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} {q : β → ℝ}
    (hg : Measurable g) (hmap : μ.map g = ν) (hq : Integrable q ν) :
    Integrable (fun x ↦ q (g x)) μ := by
  subst hmap; exact hq.comp_measurable hg

private lemma integral_comp_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hg : Measurable g) (hmap : μ.map g = ν)
    {q : β → ℝ} (hq : Integrable q ν) : (∫ x, q (g x) ∂μ) = ∫ y, q y ∂ν := by
  rw [← hmap, integral_map hg.aemeasurable (by rw [hmap]; exact hq.aestronglyMeasurable)]

private lemma lintegral_edist_sq_eq_ofReal {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (f g : α → E)
    (hint : Integrable (fun x : α ↦ ‖f x - g x‖ ^ 2) μ) :
    (∫⁻ x, edist (f x) (g x) ^ 2 ∂μ) = ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  have h_pt : (fun x : α ↦ edist (f x) (g x) ^ 2) = fun x ↦ ENNReal.ofReal (‖f x - g x‖ ^ 2) := by
    ext x; rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h_pt]
  exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm

private lemma gaussian_quad_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] (L : E →L[ℝ] E) (a b : E) (c : ℝ) :
    Integrable (fun x : E ↦ (1 / 2 : ℝ) * inner ℝ (L (x - a)) (x - a) + inner ℝ b (x - a) + c)
      μ := by
  have h_norm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (IsGaussian.memLp_id μ 2 (by norm_num)).norm.integrable_sq
  have h_bound : ∀ x : E,
      ‖(1 / 2 : ℝ) * inner ℝ (L (x - a)) (x - a) + inner ℝ b (x - a) + c‖ ≤
        (‖L‖ + 1) * ‖x‖ ^ 2 + ((‖L‖ + 1) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 + |c|) := fun x ↦ by
    have h1 : ‖inner ℝ (L (x - a)) (x - a)‖ ≤ ‖L‖ * ‖x - a‖ ^ 2 := by
      have hL := abs_real_inner_le_norm (L (x - a)) (x - a)
      calc ‖inner ℝ (L (x - a)) (x - a)‖ ≤ ‖L (x - a)‖ * ‖x - a‖ := hL
        _ ≤ (‖L‖ * ‖x - a‖) * ‖x - a‖ := mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
        _ = ‖L‖ * ‖x - a‖ ^ 2 := by ring
    have h2 : ‖inner ℝ b (x - a)‖ ≤ (1 / 2 : ℝ) * ‖b‖ ^ 2 + (1 / 2 : ℝ) * ‖x - a‖ ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_real_inner_le_norm b (x - a), sq_nonneg (‖b‖ - ‖x - a‖)]
    have h4 : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      nlinarith [norm_sub_le x a, sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg a,
        norm_nonneg (x - a)]
    have h_norm : ‖(1 / 2 : ℝ) * inner ℝ (L (x - a)) (x - a)‖ =
        (1 / 2 : ℝ) * ‖inner ℝ (L (x - a)) (x - a)‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    have h_tri : ‖(1 / 2 : ℝ) * inner ℝ (L (x - a)) (x - a) + inner ℝ b (x - a) + c‖ ≤
        (1 / 2 : ℝ) * ‖inner ℝ (L (x - a)) (x - a)‖ + ‖inner ℝ b (x - a)‖ + |c| := by
      have ht1 := norm_add_le ((1 / 2 : ℝ) * inner ℝ (L (x - a)) (x - a) + inner ℝ b (x - a)) c
      have ht2 := norm_add_le ((1 / 2 : ℝ) * inner ℝ (L (x - a)) (x - a)) (inner ℝ b (x - a))
      rw [Real.norm_eq_abs c] at ht1; linarith [ht1, ht2, h_norm]
    have h_mul : ‖L‖ * ‖x - a‖ ^ 2 ≤ ‖L‖ * (2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    linarith [h_tri, h1, h2, h4, h_mul]
  exact ((h_norm_sq.const_mul _).add (integrable_const _)).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall h_bound)

private lemma gaussian_inner_sq_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] (w a : E) :
    Integrable (fun x : E ↦ (inner ℝ w (x - a)) ^ 2) μ := by
  have h_norm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (IsGaussian.memLp_id μ 2 (by norm_num)).norm.integrable_sq
  refine (((h_norm_sq.const_mul (2 * ‖w‖ ^ 2)).add
    (integrable_const (2 * ‖w‖ ^ 2 * ‖a‖ ^ 2))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  have h1 : ‖inner ℝ w (x - a)‖ ≤ ‖w‖ * ‖x - a‖ := abs_real_inner_le_norm _ _
  have h2 : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    nlinarith [norm_sub_le x a, sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg a,
      norm_nonneg (x - a)]
  have h3 : (inner ℝ w (x - a)) ^ 2 ≤ ‖w‖ ^ 2 * ‖x - a‖ ^ 2 := by
    rw [Real.norm_eq_abs] at h1
    nlinarith [abs_nonneg (inner ℝ w (x - a)), norm_nonneg w, norm_nonneg (x - a),
      sq_abs (inner ℝ w (x - a))]
  have h4 : (inner ℝ w (x - a)) ^ 2 ≤ 2 * ‖w‖ ^ 2 * ‖x‖ ^ 2 + 2 * ‖w‖ ^ 2 * ‖a‖ ^ 2 :=
    (h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))).trans_eq (by ring)
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using h4

/-- **Multidimensional Gaussian matrix Brenier transport and Bures–Wasserstein value (`23.05`).**
For any `d : ℕ`, means `m₁ m₂ : EuclideanSpace ℝ (Fin d)`, and positive-definite covariance
matrices `Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ`:
Let `S₁ := CFC.sqrt Sigma₁`, `R := CFC.sqrt (S₁ * Sigma₂ * S₁)`, and `A := S₁⁻¹ * R * S₁⁻¹`. Then:
1. `A` is symmetric positive definite (`A.PosDef`) and solves `A * Sigma₁ * A = Sigma₂`;
2. `T(x) := m₂ + toEuclideanCLM ℝ A (x - m₁)` is the gradient of the convex quadratic potential
   `φ(x) := inner ℝ m₂ x + (1/2) * inner ℝ (toEuclideanCLM ℝ A (x - m₁)) (x - m₁)`;
3. `multivariateGaussian m₁ Sigma₁` and `multivariateGaussian m₂ Sigma₂` lie in
   `secondMomentProbabilities 0` with `multivariateGaussian m₁ Sigma₁ ≪ volume`,
   `(multivariateGaussian m₁ Sigma₁).map T = multivariateGaussian m₂ Sigma₂`, and `(id, T)_# μ₁` is
   the UNIQUE `W₂`-optimal coupling;
4. `W₂²` equals `‖m₁ - m₂‖² + (Sigma₁ + Sigma₂ - 2 • R).trace` (`[dowson1982]`). -/
@[main_result, cite dowson1982 "Multidimensional Gaussian W2 Brenier map and Bures-Wasserstein"
  (relation := generalizes)]
theorem gaussian_matrix_brenier_transport {d : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ} (hSigma₁ : Sigma₁.PosDef) (hSigma₂ : Sigma₂.PosDef) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ₁ := multivariateGaussian m₁ Sigma₁
    let μ₂ := multivariateGaussian m₂ Sigma₂
    let S₁ := CFC.sqrt Sigma₁
    let R := CFC.sqrt (S₁ * Sigma₂ * S₁)
    let A := S₁⁻¹ * R * S₁⁻¹
    let T : E → E := fun x ↦ m₂ + Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - m₁)
    let φ : E → ℝ := fun x ↦
      inner ℝ m₂ x +
        (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - m₁)) (x - m₁)
    A.PosDef ∧ A * Sigma₁ * A = Sigma₂ ∧
      ConvexOn ℝ univ φ ∧ (∀ x : E, gradient φ x = T x) ∧
      μ₁ ∈ secondMomentProbabilities (0 : E) ∧ μ₂ ∈ secondMomentProbabilities (0 : E) ∧
      μ₁ ≪ volume ∧
      μ₁.map T = μ₂ ∧
      (∃! π : Measure (E × E),
        IsCoupling π μ₁ μ₂ ∧ (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ₁ μ₂) ∧
      (wassersteinTwoCost μ₁ μ₂).toReal =
        ‖m₁ - m₂‖ ^ 2 + (Sigma₁ + Sigma₂ - (2 : ℝ) • R).trace := by
  intro E μ₁ μ₂ S₁ R A T φ
  obtain ⟨hS₁, hS₁_sq, hS₁_inv_mul, hS₁_mul_inv, hR, hA, h_riccati⟩ :=
    gaussian_riccati_posDef hSigma₁ hSigma₂
  let LA := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hLA_adj : LA.adjoint = LA :=
    (map_star (Matrix.toEuclideanCLM (𝕜 := ℝ)) A).symm.trans (congrArg _ hA.1.eq)
  have hLA_sym : ∀ u v : E, inner ℝ (LA u) v = inner ℝ u (LA v) := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hLA_adj]
  have hLA_pos : ∀ u : E, 0 ≤ inner ℝ (LA u) u := fun u ↦
    (Matrix.isPositive_toEuclideanLin_iff.mpr hA.posSemidef).inner_nonneg_left u
  obtain ⟨hφ_conv, hφ_grad⟩ := gaussian_quad_convex_grad m₁ m₂ LA hLA_sym hLA_pos
  have h_norm_sq : ∀ μ : Measure E, IsGaussian μ → Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    fun μ _ ↦ (IsGaussian.memLp_id μ 2 (by norm_num)).norm.integrable_sq
  have h_sub_sq : ∀ x a : E, ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := fun x a ↦ by
    have ht := norm_sub_le x a
    nlinarith [sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg a, norm_nonneg (x - a)]
  have h_mem_mom : ∀ (m : E) (S : Matrix (Fin d) (Fin d) ℝ),
      multivariateGaussian m S ∈ secondMomentProbabilities (0 : E) := fun m S ↦ by
    refine ⟨inferInstance, ?_⟩
    have hint : Integrable (fun x : E ↦ dist x 0 ^ 2) (multivariateGaussian m S) := by
      simpa only [dist_zero_right] using h_norm_sq _ inferInstance
    have h_eq : (fun x : E ↦ ENNReal.ofReal (dist x 0 ^ 2)) = fun x ↦ edist x 0 ^ 2 := by
      funext x; rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
    change (∫⁻ x : E, edist x 0 ^ 2 ∂multivariateGaussian m S) < ∞
    rw [← h_eq]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun x : E ↦
      sq_nonneg (dist x 0))).mp hint.hasFiniteIntegral
  have hμ₁_mom := h_mem_mom m₁ Sigma₁
  have hμ₂_mom := h_mem_mom m₂ Sigma₂
  have hμ₁_ac : μ₁ ≪ volume := by
    let LS := Matrix.toEuclideanCLM (𝕜 := ℝ) S₁
    have hdet : LinearMap.det LS.toLinearMap ≠ 0 := by
      have h1 : LinearMap.det LS.toLinearMap = S₁.det := by
        change LinearMap.det (Matrix.toEuclideanLin S₁) = S₁.det
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
        exact LinearMap.det_toLin _ S₁
      rw [h1]
      exact hS₁.det_pos.ne'
    have hadd : μ₁ = (stdGaussian E).map (fun x ↦ m₁ + LS x) := rfl
    intro s hs_vol
    rcases exists_measurable_superset_of_null hs_vol with ⟨t, hst, htm, htv⟩
    refine measure_mono_null hst ?_
    rw [hadd, Measure.map_apply (by fun_prop) htm]
    refine stdGaussian_absolutelyContinuous d ?_
    have hpre : (fun x : E ↦ m₁ + LS x) ⁻¹' t =
        LS.toLinearMap ⁻¹' ((fun x ↦ m₁ + x) ⁻¹' t) := rfl
    rw [hpre, Measure.addHaar_preimage_linearMap volume hdet]
    have h_trans : (volume : Measure E) ((fun x : E ↦ m₁ + x) ⁻¹' t) = 0 := by
      simpa [measure_preimage_add] using htv
    rw [h_trans, mul_zero]
  have hpush : μ₁.map T = μ₂ := by
    have hT_eq : T = (fun x : E ↦ m₂ - LA m₁ + x) ∘ LA := by
      funext x; dsimp only [T, LA, Function.comp_apply]; rw [map_sub]; abel
    have h_map_eq : μ₁.map T = (μ₁.map LA).map (fun x ↦ m₂ - LA m₁ + x) := by
      rw [hT_eq, ← Measure.map_map (measurable_const_add _) LA.continuous.measurable]
    rw [h_map_eq]
    refine IsGaussian.ext ?_ ?_
    · dsimp only [id_eq]
      rw [← h_map_eq, integral_map (by fun_prop) (by fun_prop)]
      have h_eq : (fun x : E ↦ T x) = fun x ↦ (m₂ - LA m₁) + LA x := funext fun x ↦ by
        simp only [T, LA, map_sub]; abel
      rw [h_eq, integral_add (integrable_const _) (LA.integrable_comp IsGaussian.integrable_fun_id),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        LA.integral_comp_comm IsGaussian.integrable_fun_id, integral_id_multivariateGaussian,
        integral_id_multivariateGaussian]
      abel
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        fun i j ↦ ?_
      have hi : ∀ u v : E,
          covarianceBilin ((μ₁.map LA).map (fun x ↦ m₂ - LA m₁ + x)) u v =
            u.ofLp ⬝ᵥ Sigma₂ *ᵥ v.ofLp := fun u v ↦ by
        rw [covarianceBilin_map_const_add,
          covarianceBilin_map (IsGaussian.memLp_id μ₁ 2 (by norm_num)),
          covarianceBilin_multivariateGaussian hSigma₁.posSemidef, hLA_adj]
        have hLA_ofLp : ∀ w : E, (LA w).ofLp = A *ᵥ w.ofLp := fun w ↦ by simp [LA]
        rw [hLA_ofLp u, hLA_ofLp v]
        have hAt : Aᵀ = A := Matrix.IsHermitian.eq hA.1
        calc (A *ᵥ u.ofLp) ⬝ᵥ Sigma₁ *ᵥ (A *ᵥ v.ofLp)
            = (u.ofLp ᵥ* Aᵀ) ⬝ᵥ (Sigma₁ * A) *ᵥ v.ofLp := by
                rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
          _ = u.ofLp ⬝ᵥ Sigma₂ *ᵥ v.ofLp := by
                rw [hAt, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
                  ← Matrix.dotProduct_mulVec, h_riccati]
      let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      change covarianceBilin ((μ₁.map LA).map (fun x ↦ m₂ - LA m₁ + x)) (b i) (b j) =
        covarianceBilin μ₂ (b i) (b j)
      rw [hi, covarianceBilin_multivariateGaussian hSigma₂.posSemidef]
  let πT : Measure (E × E) := μ₁.map (fun x ↦ (x, T x))
  have hmT : Measurable (fun x : E ↦ (x, T x)) := by fun_prop
  have hπT : IsCoupling πT μ₁ μ₂ :=
    ⟨by rw [Measure.map_map measurable_fst hmT]; exact Measure.map_id,
     by rw [Measure.map_map measurable_snd hmT]; exact hpush⟩
  have h_norm1_int : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₁ := h_norm_sq μ₁ inferInstance
  have h_norm2_int : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ₂ := h_norm_sq μ₂ inferInstance
  have h_T_sq_int : Integrable (fun x : E ↦ ‖T x‖ ^ 2) μ₁ :=
    integrable_comp_of_map (by fun_prop) hpush h_norm2_int
  have h_int_T : Integrable (fun x : E ↦ ‖x - T x‖ ^ 2) μ₁ :=
    (((h_norm1_int.const_mul 2).add (h_T_sq_int.const_mul 2)).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x ↦ by
        simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using h_sub_sq x (T x)))
  have hπT_opt : (∫⁻ p, edist p.1 p.2 ^ 2 ∂πT) = wassersteinTwoCost μ₁ μ₂ := by
    let LA_inv := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
    have hA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    have hLA_mul_inv : ∀ v : E, LA (LA_inv v) = v := fun v ↦ by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) v = v
      rw [← map_mul, Matrix.mul_nonsing_inv A hA_det, map_one, one_apply_eq_self]
    have h_inv_mul_LA : ∀ u : E, LA_inv (LA u) = u := fun u ↦ by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A) u = u
      rw [← map_mul, Matrix.nonsing_inv_mul A hA_det, map_one, one_apply_eq_self]
    let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * inner ℝ (LA (x - m₁)) (x - m₁) +
      inner ℝ m₂ (x - m₁) + (1 / 2 : ℝ) * inner ℝ m₁ m₂
    let g : E → ℝ := fun y ↦ (1 / 2 : ℝ) * inner ℝ (LA_inv (y - m₂)) (y - m₂) +
      inner ℝ m₁ (y - m₂) + (1 / 2 : ℝ) * inner ℝ m₁ m₂
    have h_inner_quad : ∀ u v : E, inner ℝ (LA (u - LA_inv v)) (u - LA_inv v) =
        inner ℝ (LA u) u - 2 * inner ℝ u v + inner ℝ (LA_inv v) v := fun u v ↦ by
      have h_cross : inner ℝ (LA u) (LA_inv v) = inner ℝ u v := by rw [hLA_sym, hLA_mul_inv]
      rw [map_sub, hLA_mul_inv, inner_sub_left, inner_sub_right, inner_sub_right]
      linarith [real_inner_comm v u, real_inner_comm v (LA_inv v), h_cross]
    have h_young : ∀ x y : E, inner ℝ x y ≤ f x + g y := fun x y ↦ by
      have h_xy : inner ℝ x y = inner ℝ (x - m₁) (y - m₂) + inner ℝ m₂ (x - m₁) +
          inner ℝ m₁ (y - m₂) + inner ℝ m₁ m₂ := by
        nth_rw 1 [show x = (x - m₁) + m₁ from (sub_add_cancel x m₁).symm,
          show y = (y - m₂) + m₂ from (sub_add_cancel y m₂).symm]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (x - m₁) m₂]; ring
      have h_diff : f x + g y - inner ℝ x y = (1 / 2 : ℝ) *
          inner ℝ (LA ((x - m₁) - LA_inv (y - m₂))) ((x - m₁) - LA_inv (y - m₂)) := by
        dsimp only [f, g]; rw [h_inner_quad (x - m₁) (y - m₂), h_xy]; ring
      linarith [hLA_pos ((x - m₁) - LA_inv (y - m₂))]
    have h_eq_T : ∀ x : E, inner ℝ x (T x) = f x + g (T x) := fun x ↦ by
      have hT_sub : T x - m₂ = LA (x - m₁) := by dsimp only [T]; rw [add_sub_cancel_left]
      have hTx : T x = LA (x - m₁) + m₂ := by dsimp only [T]; rw [add_comm]
      have h_eq1 : inner ℝ x (T x) = inner ℝ (x - m₁) (LA (x - m₁)) + inner ℝ m₂ (x - m₁) +
          inner ℝ m₁ (LA (x - m₁)) + inner ℝ m₁ m₂ := by
        nth_rw 1 [show x = (x - m₁) + m₁ from (sub_add_cancel x m₁).symm, hTx]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (x - m₁) m₂]; ring
      dsimp only [f, g]
      rw [hT_sub, h_inv_mul_LA (x - m₁), h_eq1, real_inner_comm (LA (x - m₁)) (x - m₁)]; ring
    have hf_int : Integrable f μ₁ :=
      gaussian_quad_integrable μ₁ LA m₁ m₂ ((1 / 2 : ℝ) * inner ℝ m₁ m₂)
    have hg_int : Integrable g μ₂ :=
      gaussian_quad_integrable μ₂ LA_inv m₂ m₁ ((1 / 2 : ℝ) * inner ℝ m₁ m₂)
    have h_real_opt : ∀ π : Measure (E × E), IsCoupling π μ₁ μ₂ →
        (∫ x, ‖x - T x‖ ^ 2 ∂μ₁) ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π := by
      intro π hπ
      have hπ1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) π :=
        integrable_comp_of_map measurable_fst hπ.map_fst h_norm1_int
      have hπ2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) π :=
        integrable_comp_of_map measurable_snd hπ.map_snd h_norm2_int
      have hπ_in : Integrable (fun p : E × E ↦ inner ℝ p.1 p.2) π := by
        refine (((hπ1.const_mul (1 / 2 : ℝ)).add (hπ2.const_mul (1 / 2 : ℝ))).mono'
          (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun p ↦ ?_))
        rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
        nlinarith [abs_real_inner_le_norm p.1 p.2, sq_nonneg (‖p.1‖ - ‖p.2‖)]
      have hπ_f := integrable_comp_of_map measurable_fst hπ.map_fst hf_int
      have hπ_g := integrable_comp_of_map measurable_snd hπ.map_snd hg_int
      have h_in_le : (∫ p, inner ℝ p.1 p.2 ∂π) ≤ (∫ x, f x ∂μ₁) + ∫ y, g y ∂μ₂ := by
        have h1 : (∫ p, inner ℝ p.1 p.2 ∂π) ≤ ∫ p, (f p.1 + g p.2) ∂π :=
          integral_mono hπ_in (hπ_f.add hπ_g) fun p ↦ h_young p.1 p.2
        rw [integral_add hπ_f hπ_g,
          integral_comp_of_map measurable_fst hπ.map_fst hf_int,
          integral_comp_of_map measurable_snd hπ.map_snd hg_int] at h1
        exact h1
      have h_pi_eq : (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π) =
          (∫ x, ‖x‖ ^ 2 ∂μ₁) + (∫ y, ‖y‖ ^ 2 ∂μ₂) - 2 * ∫ p, inner ℝ p.1 p.2 ∂π := by
        have h_pt : (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) =
            fun p ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) - 2 * inner ℝ p.1 p.2 := by
          ext p; rw [norm_sub_sq_real]; ring
        have h_s12 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) π := hπ1.add hπ2
        rw [h_pt, integral_sub h_s12 (hπ_in.const_mul 2), integral_add hπ1 hπ2,
          integral_const_mul, integral_comp_of_map measurable_fst hπ.map_fst h_norm1_int,
          integral_comp_of_map measurable_snd hπ.map_snd h_norm2_int]
      have h_T_meas : Measurable T := by fun_prop
      have h_T_eq : (∫ x, ‖x - T x‖ ^ 2 ∂μ₁) =
          (∫ x, ‖x‖ ^ 2 ∂μ₁) + (∫ y, ‖y‖ ^ 2 ∂μ₂) - 2 * ((∫ x, f x ∂μ₁) + ∫ y, g y ∂μ₂) := by
        have h_pt : (fun x : E ↦ ‖x - T x‖ ^ 2) =
            fun x ↦ (‖x‖ ^ 2 + ‖T x‖ ^ 2) - 2 * (f x + g (T x)) := by
          ext x; rw [norm_sub_sq_real, h_eq_T x]; ring
        have h_gT := integrable_comp_of_map h_T_meas hpush hg_int
        have h_s1 : Integrable (fun x : E ↦ ‖x‖ ^ 2 + ‖T x‖ ^ 2) μ₁ := h_norm1_int.add h_T_sq_int
        have h_s2 : Integrable (fun x : E ↦ f x + g (T x)) μ₁ := hf_int.add h_gT
        rw [h_pt, integral_sub h_s1 (h_s2.const_mul 2), integral_add h_norm1_int h_T_sq_int,
          integral_const_mul, integral_add hf_int h_gT,
          integral_comp_of_map h_T_meas hpush h_norm2_int,
          integral_comp_of_map h_T_meas hpush hg_int]
      linarith
    have h_πT_eq : (∫⁻ p, edist p.1 p.2 ^ 2 ∂πT) = ENNReal.ofReal (∫ x, ‖x - T x‖ ^ 2 ∂μ₁) := by
      rw [lintegral_map (by fun_prop) hmT]; dsimp only
      exact lintegral_edist_sq_eq_ofReal μ₁ id T h_int_T
    refine le_antisymm ?_ (wassersteinTwoCost_le_lintegral hπT)
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    have h_int_π : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) π := by
      have hπ1 := integrable_comp_of_map measurable_fst hπ.map_fst h_norm1_int
      have hπ2 := integrable_comp_of_map measurable_snd hπ.map_snd h_norm2_int
      exact (((hπ1.const_mul 2).add (hπ2.const_mul 2)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun p ↦ by
          simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using h_sub_sq p.1 p.2))
    rw [h_πT_eq, lintegral_edist_sq_eq_ofReal π Prod.fst Prod.snd h_int_π]
    exact ENNReal.ofReal_le_ofReal (h_real_opt π hπ)
  have h_uniq : ∃! π : Measure (E × E),
      IsCoupling π μ₁ μ₂ ∧ (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ₁ μ₂ := by
    obtain ⟨_, _, _, _, _, _, _, _, h_u, _, _⟩ := brenier_mccann_existence hμ₁_mom hμ₂_mom hμ₁_ac
    exact h_u
  have h_trace : (wassersteinTwoCost μ₁ μ₂).toReal =
      ‖m₁ - m₂‖ ^ 2 + (Sigma₁ + Sigma₂ - (2 : ℝ) • R).trace := by
    have h_W2_real : (wassersteinTwoCost μ₁ μ₂).toReal = ∫ x, ‖x - T x‖ ^ 2 ∂μ₁ := by
      rw [← hπT_opt, lintegral_map (by fun_prop) hmT]; dsimp only
      rw [lintegral_edist_sq_eq_ofReal μ₁ (fun x ↦ x) T h_int_T,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    let B : Matrix (Fin d) (Fin d) ℝ := 1 - A
    let LB : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - LA
    have hLB_eq : LB = Matrix.toEuclideanCLM (𝕜 := ℝ) B := by
      change ContinuousLinearMap.id ℝ E - LA = Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - A)
      rw [map_sub, map_one]; rfl
    have hLB_adj : LB.adjoint = LB := by
      simp only [LB, map_sub, ContinuousLinearMap.adjoint_id, hLA_adj]
    have h_decomp : ∀ x : E, x - T x = (m₁ - m₂) + LB (x - m₁) := fun x ↦ by
      simp only [T, LB, sub_apply, ContinuousLinearMap.id_apply]; abel
    have h_xm_int : Integrable (fun x : E ↦ x - m₁) μ₁ :=
      IsGaussian.integrable_fun_id.sub (integrable_const m₁)
    have h_quad_int : Integrable (fun x : E ↦ ‖LB (x - m₁)‖ ^ 2) μ₁ := by
      refine (((h_norm1_int.const_mul (2 * ‖LB‖ ^ 2)).add
        (integrable_const (2 * ‖LB‖ ^ 2 * ‖m₁‖ ^ 2))).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x ↦ ?_))
      have h1 : ‖LB (x - m₁)‖ ^ 2 ≤ ‖LB‖ ^ 2 * ‖x - m₁‖ ^ 2 := by
        have := LB.le_opNorm (x - m₁)
        nlinarith [norm_nonneg (LB (x - m₁)), norm_nonneg LB, norm_nonneg (x - m₁)]
      have h2 := mul_le_mul_of_nonneg_left (h_sub_sq x m₁) (sq_nonneg ‖LB‖)
      simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using (by linarith :
        ‖LB (x - m₁)‖ ^ 2 ≤ 2 * ‖LB‖ ^ 2 * ‖x‖ ^ 2 + 2 * ‖LB‖ ^ 2 * ‖m₁‖ ^ 2)
    have h_cross_int : Integrable (fun x : E ↦ 2 * inner ℝ (m₁ - m₂) (LB (x - m₁))) μ₁ := by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        (((innerSL ℝ (m₁ - m₂)).comp LB).integrable_comp h_xm_int).const_mul 2
    have h_cross_zero : (∫ x, 2 * inner ℝ (m₁ - m₂) (LB (x - m₁)) ∂μ₁) = 0 := by
      have h2 : (∫ x, x - m₁ ∂μ₁) = 0 := by
        rw [integral_sub IsGaussian.integrable_fun_id (integrable_const m₁),
          integral_id_multivariateGaussian, integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul, sub_self]
      have h1 := ((innerSL ℝ (m₁ - m₂)).comp LB).integral_comp_comm h_xm_int
      rw [h2, map_zero] at h1
      have h1' : (∫ x, inner ℝ (m₁ - m₂) (LB (x - m₁)) ∂μ₁) = 0 := by
        simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h1
      rw [integral_const_mul, h1', mul_zero]
    have h_quad_trace : (∫ x, ‖LB (x - m₁)‖ ^ 2 ∂μ₁) = (B * Sigma₁ * B).trace := by
      let e := EuclideanSpace.basisFun (Fin d) ℝ
      have h_coord : ∀ x : E, ‖LB (x - m₁)‖ ^ 2 =
          ∑ i : Fin d, (inner ℝ (LB (e i)) (x - m₁)) ^ 2 := fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_inner_ei : inner ℝ (e i) (LB (x - m₁)) = (LB (x - m₁)).ofLp i := by
          simp [e, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
        have h_adj_ei : inner ℝ (e i) (LB (x - m₁)) = inner ℝ (LB (e i)) (x - m₁) := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hLB_adj]
        rw [← h_adj_ei, h_inner_ei, Real.norm_eq_abs, sq_abs]
      simp_rw [h_coord]
      rw [integral_finsetSum _ fun i _ ↦ gaussian_inner_sq_integrable μ₁ (LB (e i)) m₁]
      have h_term (i : Fin d) : (∫ x, (inner ℝ (LB (e i)) (x - m₁)) ^ 2 ∂μ₁) =
          (B * Sigma₁ * B) i i := by
        have hcov := covarianceBilin_apply (μ := μ₁)
          (IsGaussian.memLp_id μ₁ 2 (by norm_num)) (LB (e i)) (LB (e i))
        have hid : (∫ x : E, id x ∂μ₁) = m₁ :=
          integral_id_multivariateGaussian (μ := m₁) (S := Sigma₁)
        rw [hid] at hcov
        have h_sq : (∫ x, (inner ℝ (LB (e i)) (x - m₁)) ^ 2 ∂μ₁) =
            covarianceBilin μ₁ (LB (e i)) (LB (e i)) := by
          rw [hcov]; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
        rw [h_sq, covarianceBilin_multivariateGaussian hSigma₁.posSemidef]
        have hLB_ofLp : (LB (e i)).ofLp = B *ᵥ (e i).ofLp := by
          rw [hLB_eq]; change (Matrix.toEuclideanCLM (𝕜 := ℝ) B (e i)).ofLp = B *ᵥ (e i).ofLp; simp
        have hBt : Bᵀ = B := by have hAt : Aᵀ = A := Matrix.IsHermitian.eq hA.1; simp [B, hAt]
        have hei : (e i).ofLp = Pi.single i (1 : ℝ) := by
          ext j; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
        rw [hLB_ofLp]
        calc (B *ᵥ (e i).ofLp) ⬝ᵥ Sigma₁ *ᵥ (B *ᵥ (e i).ofLp)
            = ((e i).ofLp ᵥ* Bᵀ) ⬝ᵥ (Sigma₁ * B) *ᵥ (e i).ofLp := by
                rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
          _ = (B * Sigma₁ * B) i i := by
                rw [hBt, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
                  ← Matrix.dotProduct_mulVec, hei]; simp
      simp_rw [h_term]; rfl
    have h_trace_eq : (B * Sigma₁ * B).trace = (Sigma₁ + Sigma₂ - (2 : ℝ) • R).trace := by
      have h_mat : B * Sigma₁ * B = Sigma₁ - A * Sigma₁ - Sigma₁ * A + Sigma₂ := by
        calc (1 - A) * Sigma₁ * (1 - A)
            = (Sigma₁ - A * Sigma₁) - (Sigma₁ - A * Sigma₁) * A := by
                rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
          _ = Sigma₁ - A * Sigma₁ - Sigma₁ * A + A * Sigma₁ * A := by rw [Matrix.sub_mul]; abel
          _ = Sigma₁ - A * Sigma₁ - Sigma₁ * A + Sigma₂ := by rw [h_riccati]
      have htr1 : (A * Sigma₁).trace = R.trace := by
        calc (A * Sigma₁).trace = ((S₁⁻¹ * R * S₁⁻¹) * (S₁ * S₁)).trace := by rw [← hS₁_sq]
          _ = (S₁⁻¹ * (R * (S₁⁻¹ * S₁ * S₁))).trace := by
                rw [Matrix.mul_assoc (S₁⁻¹ * R) S₁⁻¹ (S₁ * S₁), ← Matrix.mul_assoc S₁⁻¹ S₁ S₁,
                  Matrix.mul_assoc S₁⁻¹ R _]
          _ = (S₁⁻¹ * (R * S₁)).trace := by rw [hS₁_inv_mul, Matrix.one_mul]
          _ = ((R * S₁) * S₁⁻¹).trace := Matrix.trace_mul_comm _ _
          _ = R.trace := by rw [Matrix.mul_assoc R S₁ S₁⁻¹, hS₁_mul_inv, Matrix.mul_one]
      have htr2 : (Sigma₁ * A).trace = R.trace := by rw [Matrix.trace_mul_comm, htr1]
      rw [h_mat]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, htr1, htr2, smul_eq_mul]
      ring
    rw [h_W2_real]
    have h_pt : (fun x : E ↦ ‖x - T x‖ ^ 2) = fun x ↦
        (‖m₁ - m₂‖ ^ 2 + 2 * inner ℝ (m₁ - m₂) (LB (x - m₁))) + ‖LB (x - m₁)‖ ^ 2 := by
      ext x; rw [h_decomp x, norm_add_sq_real]
    have h_sum_cc :
        Integrable (fun x : E ↦ ‖m₁ - m₂‖ ^ 2 + 2 * inner ℝ (m₁ - m₂) (LB (x - m₁))) μ₁ :=
      (integrable_const _).add h_cross_int
    rw [h_pt, integral_add h_sum_cc h_quad_int, integral_add (integrable_const _) h_cross_int,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      h_cross_zero, add_zero, h_quad_trace, h_trace_eq]
  exact ⟨hA, h_riccati, hφ_conv, hφ_grad, hμ₁_mom, hμ₂_mom, hμ₁_ac, hpush, h_uniq, h_trace⟩

end GaussianMatrixBrenier

end OptimizationDynamics
