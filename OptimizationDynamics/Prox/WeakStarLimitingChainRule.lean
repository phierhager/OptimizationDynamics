/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.WeakStarLimitingCalculus
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.GDelta.MetrizableSpace
import OptimizationDynamics.Foundations.Analysis.Calculus.BorweinPreiss
import OptimizationDynamics.Prox.RobinsonUrsescu

/-!
# Weak-star limiting chain rule via Robinson–Ursescu metric regularity

This companion file proves the infinite-dimensional Hilbert-space chain rule for
`weakStarLimitingSubdiff` (`weakStarLimitingSubdiff_comp_subset`, `mordukhovich2006`
Theorem 3.41) using the Robinson–Ursescu generalized equation stability theorem
(`robinson_generalized_equation_stability`), the Borwein–Preiss fuzzy Fréchet sum rule
(`frechetSubdiff_fuzzy_sum_hilbert`), and sequential weak-star compactness.
-/

@[expose] public section

namespace OptimizationDynamics.VariationalAnalysis

open Filter Topology

section ChainRuleHelpers

private lemma isLocallyLipschitzWithAt_of_hasStrictFDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {Dg : E →L[ℝ] F}
    {x₀ : E} (hg : HasStrictFDerivAt g Dg x₀) :
    ∃ r > 0, ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖g y - g x‖ ≤ (‖Dg‖ + 1) * ‖y - x‖ := by
  have ho : (fun p : E × E ↦ g p.1 - g p.2 - Dg (p.1 - p.2)) =o[𝓝 (x₀, x₀)]
      (fun p : E × E ↦ p.1 - p.2) :=
    hasStrictFDerivAt_iff_isLittleO.mp hg
  have h1 := ho.bound (by positivity : (0 : ℝ) < 1)
  rw [nhds_prod_eq] at h1
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp h1
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx y hy ↦ ?_⟩
  have hbound : ‖g y - g x - Dg (y - x)‖ ≤ 1 * ‖y - x‖ :=
    hU_sub (Set.mk_mem_prod
      (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy))
      (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hx)))
  calc
    ‖g y - g x‖ = ‖(g y - g x - Dg (y - x)) + Dg (y - x)‖ := by abel_nf
    _ ≤ ‖g y - g x - Dg (y - x)‖ + ‖Dg (y - x)‖ := norm_add_le _ _
    _ ≤ 1 * ‖y - x‖ + ‖Dg‖ * ‖y - x‖ := add_le_add hbound (Dg.le_opNorm _)
    _ = (‖Dg‖ + 1) * ‖y - x‖ := by ring

private lemma metric_regularity_of_hasStrictFDerivAt_surjective {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {x₀ : H₁}
    (hg : HasStrictFDerivAt g Dg x₀) (hsurj : Function.Surjective Dg) :
    ∃ r > 0, ∃ κ > 0, ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball (g x₀) r,
      ∃ xStar, g xStar = y ∧ ‖xStar - x‖ ≤ κ * ‖g x - y‖ := by
  let f : H₁ → H₂ := fun x ↦ -g x
  let Df : H₁ →L[ℝ] H₂ := -Dg
  let G : H₁ → Set H₂ := fun _ ↦ {g x₀}
  have hGclosed : IsClosed {p : H₁ × H₂ | p.2 ∈ G p.1} := by
    change IsClosed (Prod.snd ⁻¹' ({g x₀} : Set H₂))
    exact isClosed_singleton.preimage continuous_snd
  have hGconv : Convex ℝ {p : H₁ × H₂ | p.2 ∈ G p.1} := by
    change Convex ℝ (Prod.snd ⁻¹' ({g x₀} : Set H₂))
    exact (convex_singleton (g x₀)).linear_preimage (LinearMap.snd ℝ H₁ H₂)
  have h0G : -f x₀ ∈ G x₀ := by simp [f, G]
  have hf : HasStrictFDerivAt f Df x₀ := hg.neg
  have huniv : (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x}) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, f, Df, G,
      Set.mem_singleton_iff, neg_apply]
    obtain ⟨v, hv⟩ := hsurj (-y)
    refine ⟨x₀ + v, ?_⟩
    rw [add_sub_cancel_left, hv]
    abel
  have hcore : OptimizationDynamics.ConvexAnalysis.IsAlgebraicInterior
      (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x}) 0 := by
    rw [huniv]
    exact ⟨Set.mem_univ _, fun _ ↦ ⟨1, zero_lt_one, Set.mem_univ _⟩⟩
  obtain ⟨ρ, hρ, κ, hκ, hrob⟩ :=
    OptimizationDynamics.ConvexAnalysis.robinson_generalized_equation_stability
      hGclosed hGconv h0G hf hcore
  obtain ⟨r₁, hr₁, hcont⟩ := Metric.continuousAt_iff.mp hg.continuousAt ρ hρ
  refine ⟨min ρ r₁, lt_min hρ hr₁, κ, hκ, fun x hx y hy ↦ ?_⟩
  have hx_ρ : x ∈ Metric.closedBall x₀ ρ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hq0_ρ : g x₀ - g x ∈ Metric.closedBall (0 : H₂) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev, ← dist_eq_norm]
    exact (hcont (Metric.ball_subset_ball (min_le_right _ _) hx)).le
  have hp_ρ : g x₀ - y ∈ Metric.closedBall (0 : H₂) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev, ← dist_eq_norm]
    exact (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)).le
  have hq0G : (g x₀ - g x) - f x ∈ G x := by simp [f, G]
  obtain ⟨xStar, hxStar_G, hxStar_bound⟩ := hrob x (g x₀ - g x) (g x₀ - y) hx_ρ hq0G hq0_ρ hp_ρ
  have hgxStar : g xStar = y := by
    simp only [G, Set.mem_singleton_iff, f] at hxStar_G
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hxStar_G; convert hxStar_G using 1; abel)
  refine ⟨xStar, hgxStar, ?_⟩
  have hsub : (g x₀ - y) - (g x₀ - g x) = g x - y := by abel
  simpa [hsub] using hxStar_bound

private lemma norm_prodL2_fst_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : WithLp 2 (H₁ × H₂)) :
    ‖p.ofLp.1‖ ≤ ‖p‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  calc
    ‖p.ofLp.1‖ = √(‖p.ofLp.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_prodL2_snd_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (p : WithLp 2 (H₁ × H₂)) :
    ‖p.ofLp.2‖ ≤ ‖p‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  calc
    ‖p.ofLp.2‖ = √(‖p.ofLp.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma norm_prodL2_inl_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (w : H₁) :
    ‖(WithLp.equiv 2 (H₁ × H₂)).symm (w, (0 : H₂))‖ ≤ ‖w‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg _)]

private lemma norm_prodL2_inr_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] (z : H₂) :
    ‖(WithLp.equiv 2 (H₁ × H₂)).symm ((0 : H₁), z)‖ ≤ ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg _)]

private lemma frechetSubdiff_snd_inl_eq_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {φ : H₂ → EReal} {p : WithLp 2 (H₁ × H₂)} {g₂ : StrongDual ℝ (WithLp 2 (H₁ × H₂))}
    (hg₂ : g₂ ∈ frechetSubdiff (fun q : WithLp 2 (H₁ × H₂) ↦ φ q.ofLp.2) p) :
    g₂.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂)) = 0 := by
  let inl : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂)
  have hle : ∀ w : H₁, ∀ ε > 0, g₂ (inl w) ≤ ε * ‖w‖ := by
    intro w ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp (hg₂.2.2 ε hε)
    by_cases hw : w = 0
    · subst hw; simp
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let t : ℝ := δ / (2 * ‖w‖)
    have ht : 0 < t := by positivity
    have hinl : ∀ v : H₁, ‖inl v‖ ≤ ‖v‖ := fun v ↦ norm_prodL2_inl_le v
    have hball : dist (p + inl (t • w)) p < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
      calc
        t * ‖inl w‖ ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left (hinl w) ht.le
        _ = δ / 2 := by simp [t]; field_simp [hwpos.ne']
        _ < δ := by linarith
    have h1 := hδ_spec hball
    dsimp only at h1
    have hsnd : (p + inl (t • w)).ofLp.2 = p.ofLp.2 := by
      change p.ofLp.2 + (0 : H₂) = p.ofLp.2
      rw [add_zero]
    rw [hsnd] at h1
    have hφ_coe : φ p.ofLp.2 = ↑(φ p.ofLp.2).toReal := (EReal.coe_toReal hg₂.2.1 hg₂.1).symm
    conv_rhs at h1 => rw [hφ_coe]
    rw [EReal.coe_le_coe_iff] at h1
    have hsub : p + inl (t • w) - p = inl (t • w) := add_sub_cancel_left _ _
    rw [hsub, map_smul, map_smul, smul_eq_mul] at h1
    have hnorm_in : ‖t • inl w‖ ≤ t * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hinl w) ht.le
    have h2 : t * g₂ (inl w) ≤ ε * (t * ‖w‖) := by nlinarith
    exact le_of_mul_le_mul_left (by nlinarith) ht
  have hnonpos : ∀ w : H₁, g₂ (inl w) ≤ 0 := fun w ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      by_cases hw : w = 0
      · subst hw; simp [hε.le]
      have hpos := hle w (ε / ‖w‖) (div_pos hε (norm_pos_iff.mpr hw))
      have heq : (ε / ‖w‖) * ‖w‖ = ε := div_mul_cancel₀ ε (norm_ne_zero_iff.mpr hw)
      rw [heq] at hpos
      linarith
  have hge : ∀ w : H₁, 0 ≤ g₂ (inl w) := fun w ↦ by
    have hneg := hnonpos (-w)
    rw [map_neg, map_neg] at hneg
    linarith
  exact ContinuousLinearMap.ext fun w ↦ le_antisymm (hnonpos w) (hge w)

private lemma frechetSubdiff_snd_inr {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {φ : H₂ → EReal} {p : WithLp 2 (H₁ × H₂)} {g₂ : StrongDual ℝ (WithLp 2 (H₁ × H₂))}
    (hg₂ : g₂ ∈ frechetSubdiff (fun q : WithLp 2 (H₁ × H₂) ↦ φ q.ofLp.2) p) :
    g₂.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂)) ∈ frechetSubdiff φ p.ofLp.2 := by
  let inr : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂)
  refine ⟨hg₂.1, hg₂.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp (hg₂.2.2 ε hε)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  let q : WithLp 2 (H₁ × H₂) := p + inr (y - p.ofLp.2)
  have hq_dist : dist q p < δ := by
    dsimp [q]
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (norm_prodL2_inr_le (y - p.ofLp.2)).trans_lt (by
      change ‖y - p.ofLp.2‖ < δ
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hy)
  have hq_spec := hδ_spec hq_dist
  dsimp only at hq_spec
  have hq_snd : q.ofLp.2 = y := by
    change p.ofLp.2 + (y - p.ofLp.2) = y
    exact add_sub_cancel p.ofLp.2 y
  have hq_sub : q - p = inr (y - p.ofLp.2) := add_sub_cancel_left _ _
  rw [hq_sub, hq_snd] at hq_spec
  have hle : (↑((φ p.ofLp.2).toReal + (g₂.comp inr) (y - p.ofLp.2) -
      ε * ‖y - p.ofLp.2‖) : EReal) ≤
      ↑((φ p.ofLp.2).toReal + g₂ (inr (y - p.ofLp.2)) -
      ε * ‖inr (y - p.ofLp.2)‖) := by
    rw [EReal.coe_le_coe_iff]
    dsimp [ContinuousLinearMap.comp_apply]
    gcongr
    exact norm_prodL2_inr_le _
  exact hle.trans hq_spec

private lemma strict_chain_defect_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {x₀ : H₁}
    {M K_F r_lip r_s δ_s : ℝ} (hr_lip : 0 < r_lip) (hr_s : 0 < r_s) (hδ_s : 0 < δ_s)
    (hLip : ∀ x ∈ Metric.ball x₀ r_lip, ∀ y ∈ Metric.ball x₀ r_lip,
      ‖g y - g x‖ ≤ (‖Dg‖ + 1) * ‖y - x‖)
    (hStrict : ∀ x ∈ Metric.ball x₀ r_s, ∀ y ∈ Metric.ball x₀ r_s,
      ‖g y - g x - Dg (y - x)‖ ≤ δ_s * ‖y - x‖)
    {p₁ : WithLp 2 (H₁ × H₂)} (hp₁_lip : p₁.ofLp.1 ∈ Metric.ball x₀ (3 * r_lip / 4))
    (hp₁_s : p₁.ofLp.1 ∈ Metric.ball x₀ (r_s / 2))
    {g₁ : StrongDual ℝ (WithLp 2 (H₁ × H₂))}
    (hg₁ : g₁ ∈ frechetSubdiff (fun p : WithLp 2 (H₁ × H₂) ↦
      ↑(M * ‖g p.ofLp.1 - p.ofLp.2‖)) p₁)
    (hg₁_bdd : ‖g₁‖ ≤ K_F) :
    ‖g₁.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ H₁ H₂)) +
      (g₁.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ H₁ H₂))).comp Dg‖ ≤
      (K_F + ‖Dg‖ + 2) * δ_s := by
  let inl : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H₁ H₂)
  let inr : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ H₁ H₂)
  let α₁ : StrongDual ℝ H₁ := g₁.comp inl
  let β₁ : StrongDual ℝ H₂ := g₁.comp inr
  have hK_nonneg : 0 ≤ (K_F + ‖Dg‖ + 2) * δ_s :=
    mul_nonneg (by linarith [norm_nonneg g₁, hg₁_bdd, norm_nonneg Dg]) hδ_s.le
  refine ContinuousLinearMap.opNorm_le_bound _ hK_nonneg fun w ↦ ?_
  have hdir : ∀ v : H₁, ‖v‖ = ‖w‖ → (α₁ + β₁.comp Dg) v ≤ (K_F + ‖Dg‖ + 2) * δ_s * ‖w‖ := by
    intro v hv_norm
    by_cases hv : v = 0
    · subst hv; simp [mul_nonneg hK_nonneg (norm_nonneg w)]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨δ_F, hδ_F, hF_spec⟩ := Metric.eventually_nhds_iff.mp (hg₁.2.2 δ_s hδ_s)
    let r_min : ℝ := min (r_s / 2) (δ_F / (‖Dg‖ + 2))
    have hr_min : 0 < r_min := by positivity
    let t : ℝ := min (r_min / (2 * ‖v‖)) ((r_lip / 4) / ‖v‖)
    have ht : 0 < t := by positivity
    let x₁ : H₁ := p₁.ofLp.1
    have hx₁_t_s : x₁ + t • v ∈ Metric.ball x₀ r_s := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖x₁ - x₀‖ < r_s / 2 := by
        change ‖p₁.ofLp.1 - x₀‖ < r_s / 2
        rw [Metric.mem_ball, dist_eq_norm] at hp₁_s
        exact hp₁_s
      have h2 : t * ‖v‖ ≤ r_s / 4 := by
        calc
          t * ‖v‖ ≤ (r_min / (2 * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hvpos.le
          _ = r_min / 2 := by field_simp [hvpos.ne']
          _ ≤ (r_s / 2) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          _ = r_s / 4 := by ring
      calc
        ‖x₁ + t • v - x₀‖ = ‖(x₁ - x₀) + t • v‖ := by abel_nf
        _ ≤ ‖x₁ - x₀‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖x₁ - x₀‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ < r_s / 2 + r_s / 4 := add_lt_add_of_lt_of_le h1 h2
        _ < r_s := by linarith
    have hx₁_lip : x₁ ∈ Metric.ball x₀ r_lip :=
      Metric.ball_subset_ball (by linarith) hp₁_lip
    have hx₁_t_lip : x₁ + t • v ∈ Metric.ball x₀ r_lip := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖x₁ - x₀‖ < 3 * r_lip / 4 := by
        change ‖p₁.ofLp.1 - x₀‖ < 3 * r_lip / 4
        rw [Metric.mem_ball, dist_eq_norm] at hp₁_lip
        exact hp₁_lip
      have h2 : t * ‖v‖ ≤ r_lip / 4 := by
        calc
          t * ‖v‖ ≤ ((r_lip / 4) / ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hvpos.le
          _ = r_lip / 4 := by field_simp [hvpos.ne']
      calc
        ‖x₁ + t • v - x₀‖ = ‖(x₁ - x₀) + t • v‖ := by abel_nf
        _ ≤ ‖x₁ - x₀‖ + t * ‖v‖ := by
          calc
            ‖(x₁ - x₀) + t • v‖ ≤ ‖x₁ - x₀‖ + ‖t • v‖ := norm_add_le _ _
            _ = ‖x₁ - x₀‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ < 3 * r_lip / 4 + r_lip / 4 := add_lt_add_of_lt_of_le h1 h2
        _ = r_lip := by ring
    have hlip_tv : ‖g (x₁ + t • v) - g x₁‖ ≤ (‖Dg‖ + 1) * (t * ‖v‖) := by
      have hbd := hLip x₁ hx₁_lip (x₁ + t • v) hx₁_t_lip
      simpa [norm_smul, Real.norm_of_nonneg ht.le] using hbd
    let q : WithLp 2 (H₁ × H₂) := p₁ + inl (t • v) + inr (g (x₁ + t • v) - g x₁)
    have hq_sub : q - p₁ = inl (t • v) + inr (g (x₁ + t • v) - g x₁) := by dsimp [q]; abel
    have hq_norm : ‖q - p₁‖ ≤ (‖Dg‖ + 2) * (t * ‖v‖) := by
      rw [hq_sub]
      calc
        ‖inl (t • v) + inr (g (x₁ + t • v) - g x₁)‖
            ≤ ‖inl (t • v)‖ + ‖inr (g (x₁ + t • v) - g x₁)‖ := norm_add_le _ _
        _ ≤ ‖t • v‖ + ‖g (x₁ + t • v) - g x₁‖ :=
          add_le_add (norm_prodL2_inl_le _) (norm_prodL2_inr_le _)
        _ ≤ t * ‖v‖ + (‖Dg‖ + 1) * (t * ‖v‖) := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          gcongr
        _ = (‖Dg‖ + 2) * (t * ‖v‖) := by ring
    have hq_ball : dist q p₁ < δ_F := by
      rw [dist_eq_norm]
      have htv : t * ‖v‖ ≤ r_min / 2 := by
        calc
          t * ‖v‖ ≤ (r_min / (2 * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hvpos.le
          _ = r_min / 2 := by field_simp [hvpos.ne']
      have hr_div : r_min ≤ δ_F / (‖Dg‖ + 2) := min_le_right _ _
      calc
        ‖q - p₁‖ ≤ (‖Dg‖ + 2) * (t * ‖v‖) := hq_norm
        _ ≤ (‖Dg‖ + 2) * ((δ_F / (‖Dg‖ + 2)) / 2) :=
          mul_le_mul_of_nonneg_left (htv.trans (div_le_div_of_nonneg_right hr_div (by norm_num)))
            (by positivity)
        _ = δ_F / 2 := by field_simp
        _ < δ_F := by linarith
    have hF_spec_q := hF_spec hq_ball
    dsimp only at hF_spec_q
    have hq_fst : q.ofLp.1 = x₁ + t • v := by simp [q, inl, inr, x₁]
    have hq_snd : q.ofLp.2 = p₁.ofLp.2 + (g (x₁ + t • v) - g x₁) := by simp [q, inl, inr]
    have hFq : M * ‖g q.ofLp.1 - q.ofLp.2‖ = M * ‖g p₁.ofLp.1 - p₁.ofLp.2‖ := by
      rw [hq_fst, hq_snd]
      congr 2
      change g (x₁ + t • v) - (p₁.ofLp.2 + (g (x₁ + t • v) - g x₁)) = g x₁ - p₁.ofLp.2
      abel
    rw [hFq, EReal.toReal_coe, EReal.coe_le_coe_iff] at hF_spec_q
    have ho_tv : ‖g (x₁ + t • v) - g x₁ - Dg (t • v)‖ ≤ δ_s * (t * ‖v‖) := by
      have h1 := hStrict x₁ (Metric.ball_subset_ball (by linarith) hp₁_s) (x₁ + t • v) hx₁_t_s
      simpa [norm_smul, Real.norm_of_nonneg ht.le] using h1
    have hinr_op : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]
      exact norm_prodL2_inr_le z
    have hβ₁_norm : ‖β₁‖ ≤ K_F :=
      (ContinuousLinearMap.opNorm_comp_le g₁ inr).trans
        ((mul_le_mul hg₁_bdd hinr_op (norm_nonneg _)
          ((norm_nonneg g₁).trans hg₁_bdd)).trans_eq (mul_one K_F))
    have hβ₁_err : |β₁ (g (x₁ + t • v) - g x₁ - Dg (t • v))| ≤ K_F * δ_s * (t * ‖v‖) := by
      calc
        |β₁ (g (x₁ + t • v) - g x₁ - Dg (t • v))|
            = ‖β₁ (g (x₁ + t • v) - g x₁ - Dg (t • v))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖β₁‖ * ‖g (x₁ + t • v) - g x₁ - Dg (t • v)‖ := β₁.le_opNorm _
        _ ≤ K_F * (δ_s * (t * ‖v‖)) :=
          mul_le_mul hβ₁_norm ho_tv (norm_nonneg _) ((norm_nonneg g₁).trans hg₁_bdd)
        _ = K_F * δ_s * (t * ‖v‖) := by ring
    have hg₁_expand : g₁ (q - p₁) =
        t * (α₁ + β₁.comp Dg) v + β₁ (g (x₁ + t • v) - g x₁ - Dg (t • v)) := by
      rw [hq_sub, map_add]
      simp only [α₁, β₁, add_apply, ContinuousLinearMap.comp_apply,
        map_smul, smul_eq_mul, map_sub]
      ring
    rw [hg₁_expand] at hF_spec_q
    have hmul : t * (α₁ + β₁.comp Dg) v ≤ (K_F * δ_s + δ_s * (‖Dg‖ + 2)) * (t * ‖v‖) := by
      have h1 := (abs_le.mp hβ₁_err).1
      nlinarith
    have hlin : (α₁ + β₁.comp Dg) v ≤ (K_F + ‖Dg‖ + 2) * δ_s * ‖v‖ := by nlinarith
    rwa [hv_norm] at hlin
  have h1 := hdir w rfl
  have h2 := hdir (-w) (norm_neg w)
  rw [Real.norm_eq_abs, abs_le]
  have hneg : (α₁ + β₁.comp Dg) (-w) = -(α₁ + β₁.comp Dg) w := map_neg _ w
  exact ⟨by linarith, h1⟩

end ChainRuleHelpers

section ChainRule

/-- Weak-star limiting subdifferential chain rule ([mordukhovich2006]):
if `g : H₁ → H₂` is strictly differentiable at `x₀` with surjective derivative `Dg`,
and `φ : H₂ → EReal` is lower semicontinuous with `∀ y, φ y ≠ ⊥`, then
`∂(φ ∘ g)(x₀) ⊆ Dg^* ∂φ(g(x₀))`. -/
@[main_result, cite mordukhovich2006
  "Theorem 3.41, Weak-star limiting chain rule under strict differentiability and surjectivity"]
theorem weakStarLimitingSubdiff_comp_subset {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₂]
    {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂} {x₀ : H₁}
    (hg : HasStrictFDerivAt g Dg x₀) (hsurj : Function.Surjective Dg)
    {φ : H₂ → EReal} (hφ_lsc : LowerSemicontinuous φ) (hφ_bot : ∀ y, φ y ≠ ⊥) :
    weakStarLimitingSubdiff (fun x ↦ φ (g x)) x₀ ⊆
      (fun η : StrongDual ℝ H₂ ↦ η.comp Dg) '' weakStarLimitingSubdiff φ (g x₀) := by
  rintro ζ ⟨_, htop_comp, u, ξ, hξ, hu, hval, hlim⟩
  have hx₀_bot : φ (g x₀) ≠ ⊥ := hφ_bot (g x₀)
  have hx₀_top : φ (g x₀) ≠ ⊤ := htop_comp
  obtain ⟨C, hC_nonneg, hC⟩ := opNorm_le_of_tendsto_apply hlim
  obtain ⟨r_lip, hr_lip, hLip_bound⟩ := isLocallyLipschitzWithAt_of_hasStrictFDerivAt hg
  obtain ⟨r_reg, hr_reg, κ, hκ, hreg⟩ := metric_regularity_of_hasStrictFDerivAt_surjective hg hsurj
  obtain ⟨r_cont, hr_cont, hcont⟩ :=
    Metric.continuousAt_iff.mp hg.continuousAt (r_reg / 2) (by positivity)
  let r₀ : ℝ := min (r_lip / 2) (min (r_reg / 2) r_cont)
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu r₀ hr₀
  let u' : ℕ → H₁ := fun n ↦ u (n + N₀)
  let ξ' : ℕ → StrongDual ℝ H₁ := fun n ↦ ξ (n + N₀)
  have hu'_ball : ∀ n, u' n ∈ Metric.ball x₀ r₀ :=
    fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hu'_lim : Tendsto u' atTop (𝓝 x₀) := hu.comp (tendsto_add_atTop_nat N₀)
  have hval' : Tendsto (fun n ↦ (φ (g (u' n))).toReal) atTop (𝓝 (φ (g x₀)).toReal) :=
    hval.comp (tendsto_add_atTop_nat N₀)
  have hξ'_lim : ∀ v, Tendsto (fun n ↦ ξ' n v) atTop (𝓝 (ζ v)) :=
    fun v ↦ (hlim v).comp (tendsto_add_atTop_nat N₀)
  let P := WithLp 2 (H₁ × H₂)
  let e : P ≃L[ℝ] H₁ × H₂ := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  let inl : H₁ →L[ℝ] P := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ H₁ H₂)
  let inr : H₂ →L[ℝ] P := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ H₁ H₂)
  let fstL : P →L[ℝ] H₁ := (ContinuousLinearMap.fst ℝ H₁ H₂).comp e.toContinuousLinearMap
  have he_inl : ∀ w : H₁, e (inl w) = (w, 0) := fun w ↦ by simp [inl, e]
  have he_inr : ∀ z : H₂, e (inr z) = (0, z) := fun z ↦ by simp [inr, e]
  have hinl_norm : ∀ w : H₁, ‖inl w‖ ≤ ‖w‖ := fun w ↦ norm_prodL2_inl_le w
  have hinr_norm : ∀ z : H₂, ‖inr z‖ ≤ ‖z‖ := fun z ↦ norm_prodL2_inr_le z
  have he1_norm : ∀ p : P, ‖p.ofLp.1‖ ≤ ‖p‖ := fun p ↦ norm_prodL2_fst_le p
  have he2_norm : ∀ p : P, ‖p.ofLp.2‖ ≤ ‖p‖ := fun p ↦ norm_prodL2_snd_le p
  let M : ℝ := κ * (C + 1)
  have hM : 0 < M := by positivity
  let F : P → ℝ := fun p ↦ M * ‖g p.ofLp.1 - p.ofLp.2‖
  let Ψ : P → EReal := fun p ↦ φ p.ofLp.2
  have hΨ_lsc : LowerSemicontinuous Ψ := hφ_lsc.comp (continuous_snd.comp e.continuous)
  have hΨ_bot : ∀ p : P, Ψ p ≠ ⊥ := fun p ↦ hφ_bot p.ofLp.2
  let K_F : ℝ := M * (‖Dg‖ + 2)
  have hK_F_nonneg : 0 ≤ K_F := by positivity
  have hF_lip : ∀ p : P, p.ofLp.1 ∈ Metric.ball x₀ r_lip → IsLocallyLipschitzWithAt K_F F p := by
    intro p hp_ball
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hp_ball)
    refine ⟨hK_F_nonneg, Metric.ball p δ,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ), fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hq₁_norm : ‖q₁ - p‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hq₁
    have hq₂_norm : ‖q₂ - p‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hq₂
    have hq₁_ball : q₁.ofLp.1 ∈ Metric.ball x₀ r_lip := hδ_sub <| by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (he1_norm (q₁ - p)).trans_lt hq₁_norm
    have hq₂_ball : q₂.ofLp.1 ∈ Metric.ball x₀ r_lip := hδ_sub <| by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (he1_norm (q₂ - p)).trans_lt hq₂_norm
    have htri : |F q₁ - F q₂| ≤ M * (‖g q₁.ofLp.1 - g q₂.ofLp.1‖ + ‖q₁.ofLp.2 - q₂.ofLp.2‖) := by
      rw [show F q₁ - F q₂ = M * (‖g q₁.ofLp.1 - q₁.ofLp.2‖ - ‖g q₂.ofLp.1 - q₂.ofLp.2‖) by
        simp [F]; ring]
      rw [abs_mul, abs_of_pos hM]
      refine mul_le_mul_of_nonneg_left ?_ hM.le
      calc
        |‖g q₁.ofLp.1 - q₁.ofLp.2‖ - ‖g q₂.ofLp.1 - q₂.ofLp.2‖|
            ≤ ‖(g q₁.ofLp.1 - q₁.ofLp.2) - (g q₂.ofLp.1 - q₂.ofLp.2)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(g q₁.ofLp.1 - g q₂.ofLp.1) - (q₁.ofLp.2 - q₂.ofLp.2)‖ := by abel_nf
        _ ≤ ‖g q₁.ofLp.1 - g q₂.ofLp.1‖ + ‖q₁.ofLp.2 - q₂.ofLp.2‖ := norm_sub_le _ _
    have hg12 : ‖g q₁.ofLp.1 - g q₂.ofLp.1‖ ≤ (‖Dg‖ + 1) * ‖q₁.ofLp.1 - q₂.ofLp.1‖ := by
      rw [norm_sub_rev q₁.ofLp.1 q₂.ofLp.1]
      simpa [norm_sub_rev] using hLip_bound q₂.ofLp.1 hq₂_ball q₁.ofLp.1 hq₁_ball
    calc
      |F q₁ - F q₂| ≤ M * ((‖Dg‖ + 1) * ‖q₁ - q₂‖ + ‖q₁ - q₂‖) := by
        refine htri.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
        exact add_le_add (hg12.trans (mul_le_mul_of_nonneg_left (he1_norm (q₁ - q₂))
          (by positivity))) (he2_norm (q₁ - q₂))
      _ = K_F * ‖q₁ - q₂‖ := by simp [K_F]; ring
  let pu : ℕ → P := fun n ↦ e.symm (u' n, g (u' n))
  have hsum_fre : ∀ n, (ξ' n).comp fstL ∈ frechetSubdiff (fun p ↦ ↑(F p) + Ψ p) (pu n) := by
    intro n
    have hξn := hξ (n + N₀)
    have hFpu : F (pu n) = 0 := by
      change M * ‖g (u' n) - g (u' n)‖ = 0
      rw [sub_self, norm_zero, mul_zero]
    have hΨ_top : Ψ (pu n) ≠ ⊤ := by
      intro htop
      apply hξn.2.1
      change φ (g (u (n + N₀))) = ⊤ at htop
      exact htop
    have hΨ_bot : Ψ (pu n) ≠ ⊥ := hφ_bot _
    have hsum_top : (↑(F (pu n)) + Ψ (pu n) : EReal) ≠ ⊤ := by
      rw [hFpu, EReal.coe_zero, zero_add]; exact hΨ_top
    have hsum_bot : (↑(F (pu n)) + Ψ (pu n) : EReal) ≠ ⊥ := by
      rw [hFpu, EReal.coe_zero, zero_add]; exact hΨ_bot
    refine ⟨hsum_bot, hsum_top, fun ε hε ↦ ?_⟩
    let η : ℝ := min 1 (ε / (κ * (‖Dg‖ + 2) + 2))
    have hη : 0 < η := by positivity
    obtain ⟨δ_sub, hδ_sub, hsub_spec⟩ := Metric.eventually_nhds_iff.mp (hξn.2.2 η hη)
    have hu_reg : u' n ∈ Metric.ball x₀ (r_reg / 2) :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hu'_ball n)
    have hu_lip : u' n ∈ Metric.ball x₀ r_lip :=
      Metric.ball_subset_ball (by linarith [min_le_left (r_lip / 2) (min (r_reg / 2) r_cont)])
        (hu'_ball n)
    have hu_cont : u' n ∈ Metric.ball x₀ r_cont :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hu'_ball n)
    let δ_P : ℝ := min (r_lip / 4) (min (r_reg / 4) (δ_sub / (κ * (‖Dg‖ + 2) + 2)))
    have hδ_P : 0 < δ_P := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨δ_P, hδ_P, fun p hp ↦ ?_⟩
    have hp_norm : ‖p - pu n‖ < δ_P := by rw [← dist_eq_norm]; exact hp
    have hx_sub : ‖p.ofLp.1 - u' n‖ ≤ ‖p - pu n‖ := he1_norm (p - pu n)
    have hy_sub : ‖p.ofLp.2 - g (u' n)‖ ≤ ‖p - pu n‖ := he2_norm (p - pu n)
    have hx_lip : p.ofLp.1 ∈ Metric.ball x₀ r_lip := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖p.ofLp.1 - u' n‖ < r_lip / 4 :=
        hx_sub.trans_lt (hp_norm.trans_le (min_le_left _ _))
      have h2 : ‖u' n - x₀‖ < r_lip / 2 := by
        have : u' n ∈ Metric.ball x₀ (r_lip / 2) :=
          Metric.ball_subset_ball (min_le_left _ _) (hu'_ball n)
        simpa [Metric.mem_ball, dist_eq_norm] using this
      calc
        ‖p.ofLp.1 - x₀‖ = ‖(p.ofLp.1 - u' n) + (u' n - x₀)‖ := by abel_nf
        _ ≤ ‖p.ofLp.1 - u' n‖ + ‖u' n - x₀‖ := norm_add_le _ _
        _ < r_lip / 4 + r_lip / 2 := add_lt_add h1 h2
        _ < r_lip := by linarith
    have hx_reg : p.ofLp.1 ∈ Metric.ball x₀ r_reg := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖p.ofLp.1 - u' n‖ < r_reg / 4 :=
        hx_sub.trans_lt (hp_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : ‖u' n - x₀‖ < r_reg / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu_reg
      calc
        ‖p.ofLp.1 - x₀‖ = ‖(p.ofLp.1 - u' n) + (u' n - x₀)‖ := by abel_nf
        _ ≤ ‖p.ofLp.1 - u' n‖ + ‖u' n - x₀‖ := norm_add_le _ _
        _ < r_reg / 4 + r_reg / 2 := add_lt_add h1 h2
        _ < r_reg := by linarith
    have hy_reg : p.ofLp.2 ∈ Metric.ball (g x₀) r_reg := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖p.ofLp.2 - g (u' n)‖ < r_reg / 4 :=
        hy_sub.trans_lt (hp_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : ‖g (u' n) - g x₀‖ < r_reg / 2 := by simpa [dist_eq_norm] using hcont hu_cont
      calc
        ‖p.ofLp.2 - g x₀‖ = ‖(p.ofLp.2 - g (u' n)) + (g (u' n) - g x₀)‖ := by abel_nf
        _ ≤ ‖p.ofLp.2 - g (u' n)‖ + ‖g (u' n) - g x₀‖ := norm_add_le _ _
        _ < r_reg / 4 + r_reg / 2 := add_lt_add h1 h2
        _ < r_reg := by linarith
    obtain ⟨xStar, hxStar_eq, hxStar_dist⟩ := hreg p.ofLp.1 hx_reg p.ofLp.2 hy_reg
    have hgx_gy : ‖g p.ofLp.1 - p.ofLp.2‖ ≤ (‖Dg‖ + 2) * ‖p - pu n‖ := by
      have h1 : ‖g p.ofLp.1 - g (u' n)‖ ≤ (‖Dg‖ + 1) * ‖p.ofLp.1 - u' n‖ := by
        rw [norm_sub_rev p.ofLp.1 (u' n)]
        simpa [norm_sub_rev] using hLip_bound (u' n) hu_lip p.ofLp.1 hx_lip
      calc
        ‖g p.ofLp.1 - p.ofLp.2‖
            = ‖(g p.ofLp.1 - g (u' n)) + (g (u' n) - p.ofLp.2)‖ := by abel_nf
        _ ≤ ‖g p.ofLp.1 - g (u' n)‖ + ‖g (u' n) - p.ofLp.2‖ := norm_add_le _ _
        _ ≤ (‖Dg‖ + 1) * ‖p.ofLp.1 - u' n‖ + ‖p.ofLp.2 - g (u' n)‖ := by
          rw [norm_sub_rev (g (u' n)) p.ofLp.2]
          exact add_le_add h1 (le_refl _)
        _ ≤ (‖Dg‖ + 1) * ‖p - pu n‖ + ‖p - pu n‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx_sub (by positivity)) hy_sub
        _ = (‖Dg‖ + 2) * ‖p - pu n‖ := by ring
    have hxStar_u : ‖xStar - u' n‖ < δ_sub := by
      have hle : ‖xStar - u' n‖ ≤ (κ * (‖Dg‖ + 2) + 1) * ‖p - pu n‖ := by
        calc
          ‖xStar - u' n‖ = ‖(xStar - p.ofLp.1) + (p.ofLp.1 - u' n)‖ := by abel_nf
          _ ≤ ‖xStar - p.ofLp.1‖ + ‖p.ofLp.1 - u' n‖ := norm_add_le _ _
          _ ≤ κ * ‖g p.ofLp.1 - p.ofLp.2‖ + ‖p - pu n‖ := add_le_add hxStar_dist hx_sub
          _ ≤ κ * ((‖Dg‖ + 2) * ‖p - pu n‖) + ‖p - pu n‖ := by
            have := mul_le_mul_of_nonneg_left hgx_gy hκ.le; gcongr
          _ = (κ * (‖Dg‖ + 2) + 1) * ‖p - pu n‖ := by ring
      have hδ_lt : ‖p - pu n‖ < δ_sub / (κ * (‖Dg‖ + 2) + 2) :=
        hp_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc
        ‖xStar - u' n‖ ≤ (κ * (‖Dg‖ + 2) + 1) * ‖p - pu n‖ := hle
        _ < (κ * (‖Dg‖ + 2) + 2) * (δ_sub / (κ * (‖Dg‖ + 2) + 2)) := by
          nlinarith [show 0 < κ * (‖Dg‖ + 2) + 2 by positivity, norm_nonneg (p - pu n)]
        _ = δ_sub := by field_simp
    have hfre_xStar := hsub_spec (by simpa [dist_eq_norm] using hxStar_u)
    dsimp only at hfre_xStar
    rw [hxStar_eq] at hfre_xStar
    have hξ_step : ξ' n (xStar - u' n) - η * ‖xStar - u' n‖ ≥
        ((ξ' n).comp fstL) (p - pu n) - M * ‖g p.ofLp.1 - p.ofLp.2‖ - ε * ‖p - pu n‖ := by
      have hfst_eq : ((ξ' n).comp fstL) (p - pu n) = ξ' n (p.ofLp.1 - u' n) := by
        change ξ' n ((e (p - pu n)).1) = ξ' n (p.ofLp.1 - u' n)
        rw [map_sub]
        dsimp only [pu]
        rw [e.apply_symm_apply]
        rfl
      have hξ_split : ξ' n (xStar - u' n) = ξ' n (p.ofLp.1 - u' n) + ξ' n (xStar - p.ofLp.1) := by
        rw [← map_add]; congr 1; abel
      have hξ_err : -(C * κ * ‖g p.ofLp.1 - p.ofLp.2‖) ≤ ξ' n (xStar - p.ofLp.1) := by
        have habs : |ξ' n (xStar - p.ofLp.1)| ≤ C * κ * ‖g p.ofLp.1 - p.ofLp.2‖ := by
          calc
            |ξ' n (xStar - p.ofLp.1)| = ‖ξ' n (xStar - p.ofLp.1)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖ξ' n‖ * ‖xStar - p.ofLp.1‖ := (ξ' n).le_opNorm _
            _ ≤ C * (κ * ‖g p.ofLp.1 - p.ofLp.2‖) :=
              mul_le_mul (hC (n + N₀)) hxStar_dist (norm_nonneg _) hC_nonneg
            _ = C * κ * ‖g p.ofLp.1 - p.ofLp.2‖ := by ring
        linarith [(abs_le.mp habs).1]
      have hη_bound : η * ‖xStar - u' n‖ ≤ η * κ * ‖g p.ofLp.1 - p.ofLp.2‖ + η * ‖p - pu n‖ := by
        calc
          η * ‖xStar - u' n‖ ≤ η * (κ * ‖g p.ofLp.1 - p.ofLp.2‖ + ‖p - pu n‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            calc
              ‖xStar - u' n‖ = ‖(xStar - p.ofLp.1) + (p.ofLp.1 - u' n)‖ := by abel_nf
              _ ≤ ‖xStar - p.ofLp.1‖ + ‖p.ofLp.1 - u' n‖ := norm_add_le _ _
              _ ≤ κ * ‖g p.ofLp.1 - p.ofLp.2‖ + ‖p - pu n‖ := add_le_add hxStar_dist hx_sub
          _ = η * κ * ‖g p.ofLp.1 - p.ofLp.2‖ + η * ‖p - pu n‖ := by ring
      have hη1 : η ≤ 1 := min_le_left _ _
      have hηε : η ≤ ε := (min_le_right _ _).trans (by
        have h1 : (1 : ℝ) ≤ κ * (‖Dg‖ + 2) + 2 := by nlinarith [hκ, norm_nonneg Dg]
        exact div_le_self hε.le h1)
      have hM_eq : (C + η) * κ * ‖g p.ofLp.1 - p.ofLp.2‖ ≤ M * ‖g p.ofLp.1 - p.ofLp.2‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        nlinarith [hκ, hη1]
      rw [hfst_eq, hξ_split]
      nlinarith [mul_le_mul_of_nonneg_right hηε (norm_nonneg (p - pu n))]
    have htoReal_eq : (↑(F (pu n)) + Ψ (pu n)).toReal = (φ (g (u' n))).toReal := by
      rw [hFpu, EReal.coe_zero, zero_add]
      rfl
    rw [htoReal_eq]
    have hcoe_le : (↑((φ (g (u' n))).toReal + ((ξ' n).comp fstL) (p - pu n) -
        ε * ‖p - pu n‖) : EReal) ≤
        ↑(F p) + (↑((φ (g (u' n))).toReal + ξ' n (xStar - u' n) - η * ‖xStar - u' n‖) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [F, ContinuousLinearMap.comp_apply] at hξ_step ⊢
      linarith
    exact hcoe_le.trans (add_le_add (le_refl _) hfre_xStar)
  have hfuzzy : ∀ n, ∃ p₁ p₂, ∃ g₁ ∈ frechetSubdiff (fun p ↦ ↑(F p)) p₁,
      ∃ g₂ ∈ frechetSubdiff Ψ p₂,
        ‖p₁ - pu n‖ < min (r_lip / 4) (1 / (n + 1 : ℝ)) ∧
        ‖p₂ - pu n‖ < min (r_lip / 4) (1 / (n + 1 : ℝ)) ∧
        |(Ψ p₂).toReal - (Ψ (pu n)).toReal| < 1 / (n + 1 : ℝ) ∧
        ‖(ξ' n).comp fstL - (g₁ + g₂)‖ < 1 / (n + 1 : ℝ) := by
    intro n
    have hF_u : IsLocallyLipschitzAt F (pu n) := ⟨K_F, hF_lip (pu n) (by
      have hu_lip : u' n ∈ Metric.ball x₀ (r_lip / 2) :=
        Metric.ball_subset_ball (min_le_left _ _) (hu'_ball n)
      exact Metric.ball_subset_ball (by linarith) hu_lip)⟩
    have hε : 0 < min (r_lip / 4) (1 / (n + 1 : ℝ)) := by positivity
    obtain ⟨p₁, p₂, g₁, hg₁, g₂, hg₂, hp₁, hp₂, _, hΨp₂, hdiff⟩ :=
      frechetSubdiff_fuzzy_sum_hilbert hF_u hΨ_lsc hΨ_bot (hsum_fre n) _ hε
    exact ⟨p₁, p₂, g₁, hg₁, g₂, hg₂, hp₁, hp₂,
      hΨp₂.trans_le (min_le_right _ _), hdiff.trans_le (min_le_right _ _)⟩
  choose p₁ p₂ g₁ hg₁ g₂ hg₂ hp₁ hp₂ hΨp₂ hdiff using hfuzzy
  let α₁ : ℕ → StrongDual ℝ H₁ := fun n ↦ (g₁ n).comp inl
  let β₁ : ℕ → StrongDual ℝ H₂ := fun n ↦ (g₁ n).comp inr
  let β₂ : ℕ → StrongDual ℝ H₂ := fun n ↦ (g₂ n).comp inr
  have hg₂_inl : ∀ n, (g₂ n).comp inl = 0 := fun n ↦ frechetSubdiff_snd_inl_eq_zero (hg₂ n)
  have hβ₂_fre : ∀ n, β₂ n ∈ frechetSubdiff φ (p₂ n).ofLp.2 :=
    fun n ↦ frechetSubdiff_snd_inr (hg₂ n)
  have hp₁_ball_34 : ∀ n, (p₁ n).ofLp.1 ∈ Metric.ball x₀ (3 * r_lip / 4) := by
    intro n
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖(p₁ n).ofLp.1 - u' n‖ < r_lip / 4 :=
      (he1_norm (p₁ n - pu n)).trans_lt ((hp₁ n).trans_le (min_le_left _ _))
    have h2 : ‖u' n - x₀‖ < r_lip / 2 := by
      have : u' n ∈ Metric.ball x₀ (r_lip / 2) :=
        Metric.ball_subset_ball (min_le_left _ _) (hu'_ball n)
      simpa [Metric.mem_ball, dist_eq_norm] using this
    calc
      ‖(p₁ n).ofLp.1 - x₀‖ = ‖((p₁ n).ofLp.1 - u' n) + (u' n - x₀)‖ := by abel_nf
      _ ≤ ‖(p₁ n).ofLp.1 - u' n‖ + ‖u' n - x₀‖ := norm_add_le _ _
      _ < r_lip / 4 + r_lip / 2 := add_lt_add h1 h2
      _ = 3 * r_lip / 4 := by ring
  have hg₁_bdd : ∀ n, ‖g₁ n‖ ≤ K_F := fun n ↦
    norm_le_of_mem_frechetSubdiff_isLocallyLipschitzWithAt
      (hF_lip (p₁ n) (Metric.ball_subset_ball (by linarith) (hp₁_ball_34 n))) (hg₁ n)
  have hinl_op : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa using hinl_norm w
  have hinr_op : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using hinr_norm z
  have hfstL_op : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul]
    exact he1_norm p
  have hβ₂_bdd : ∀ n, ‖β₂ n‖ ≤ C + K_F + 1 := by
    intro n
    have hdiff_n : ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ ≤ 1 :=
      (hdiff n).le.trans (by
        have hle : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
        exact div_le_one_of_le₀ hle (by positivity))
    have hg₂_bdd : ‖g₂ n‖ ≤ C + K_F + 1 := by
      have hξ_op : ‖(ξ' n).comp fstL‖ ≤ C :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (hC (n + N₀)) hfstL_op (norm_nonneg fstL) hC_nonneg).trans_eq (mul_one C))
      calc
        ‖g₂ n‖ = ‖(ξ' n).comp fstL - g₁ n - ((ξ' n).comp fstL - (g₁ n + g₂ n))‖ := by abel_nf
        _ ≤ ‖(ξ' n).comp fstL - g₁ n‖ + ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ := norm_sub_le _ _
        _ ≤ ‖(ξ' n).comp fstL‖ + ‖g₁ n‖ + 1 := add_le_add (norm_sub_le _ _) hdiff_n
        _ ≤ C + K_F + 1 := by linarith [hg₁_bdd n]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hg₂_bdd hinr_op (norm_nonneg inr) (by positivity)).trans_eq (mul_one _))
  have hξ_α₁ : ∀ n, ‖ξ' n - α₁ n‖ < 1 / (n + 1 : ℝ) := by
    intro n
    have hcomp_eq : ξ' n - α₁ n = ((ξ' n).comp fstL - (g₁ n + g₂ n)).comp inl := by
      ext w
      have hgw : (g₂ n) (inl w) = 0 := by
        simpa using congr_fun (congr_arg DFunLike.coe (hg₂_inl n)) w
      simp [fstL, α₁, he_inl, hgw]
    rw [hcomp_eq]
    calc
      ‖((ξ' n).comp fstL - (g₁ n + g₂ n)).comp inl‖
          ≤ ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ * ‖inl‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinl_op (norm_nonneg ((ξ' n).comp fstL - (g₁ n + g₂ n)))
      _ = ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ := mul_one _
      _ < 1 / (n + 1 : ℝ) := hdiff n
  have hβ_sum : ∀ n, ‖β₁ n + β₂ n‖ < 1 / (n + 1 : ℝ) := by
    intro n
    have hcomp_eq : -(β₁ n + β₂ n) = ((ξ' n).comp fstL - (g₁ n + g₂ n)).comp inr := by
      ext z
      simp [fstL, β₁, β₂, he_inr]
    rw [← norm_neg, hcomp_eq]
    calc
      ‖((ξ' n).comp fstL - (g₁ n + g₂ n)).comp inr‖
          ≤ ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ * ‖inr‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinr_op (norm_nonneg ((ξ' n).comp fstL - (g₁ n + g₂ n)))
      _ = ‖(ξ' n).comp fstL - (g₁ n + g₂ n)‖ := mul_one _
      _ < 1 / (n + 1 : ℝ) := hdiff n
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (by simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx₁_lim : Tendsto (fun n ↦ (p₁ n).ofLp.1) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun n ↦ (p₁ n).ofLp.1 - u' n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (he1_norm (p₁ n - pu n)).trans ((hp₁ n).le.trans (min_le_right _ _))) hinv
    simpa using hu'_lim.add h0
  have hstrict_zero : Tendsto (fun n ↦ ‖α₁ n + (β₁ n).comp Dg‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K_s : ℝ := K_F + ‖Dg‖ + 2
    have hKs : 0 < K_s := by positivity
    let δ_s : ℝ := ε / (2 * K_s)
    have hδ_s : 0 < δ_s := by positivity
    have ho : (fun p : H₁ × H₁ ↦ g p.1 - g p.2 - Dg (p.1 - p.2)) =o[𝓝 (x₀, x₀)]
        (fun p : H₁ × H₁ ↦ p.1 - p.2) :=
      hasStrictFDerivAt_iff_isLittleO.mp hg
    have ho_bound := ho.bound hδ_s
    rw [nhds_prod_eq] at ho_bound
    obtain ⟨U₁, hU₁, U₂, hU₂, ho_sub⟩ := Filter.mem_prod_iff.mp ho_bound
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
    let r_s : ℝ := min r₁ r₂
    have hr_s : 0 < r_s := lt_min hr₁ hr₂
    have hStrict : ∀ x ∈ Metric.ball x₀ r_s, ∀ y ∈ Metric.ball x₀ r_s,
        ‖g y - g x - Dg (y - x)‖ ≤ δ_s * ‖y - x‖ := fun x hx y hy ↦
      ho_sub (Set.mk_mem_prod
        (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy))
        (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hx)))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx₁_lim (r_s / 2) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle := strict_chain_defect_le hr_lip hr_s hδ_s hLip_bound hStrict
      (hp₁_ball_34 n) (hN₁ n hn) (hg₁ n) (hg₁_bdd n)
    have hK_eq : (K_F + ‖Dg‖ + 2) * δ_s = ε / 2 := by
      simp only [δ_s, K_s]; field_simp [hKs.ne']
    rw [hK_eq] at hle
    exact lt_of_le_of_lt hle (by linarith)
  obtain ⟨ψ, η_lim, hψ, _, hη_lim⟩ := exists_subseq_weakStar_tendsto_of_bdd hβ₂_bdd
  have hψ_tend : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hp₂_lim : Tendsto (fun k ↦ (p₂ (ψ k)).ofLp.2) atTop (𝓝 (g x₀)) := by
    have h0 : Tendsto (fun n ↦ (p₂ n).ofLp.2 - g (u' n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (he2_norm (p₂ n - pu n)).trans ((hp₂ n).le.trans (min_le_right _ _))) hinv
    have hgu : Tendsto (fun n ↦ g (u' n)) atTop (𝓝 (g x₀)) := hg.continuousAt.tendsto.comp hu'_lim
    have hsum : Tendsto (fun n ↦ (p₂ n).ofLp.2) atTop (𝓝 (g x₀)) := by
      simpa using hgu.add h0
    exact hsum.comp hψ_tend
  have hφ_p₂_lim : Tendsto (fun k ↦ (φ (p₂ (ψ k)).ofLp.2).toReal) atTop (𝓝 (φ (g x₀)).toReal) := by
    have h0 : Tendsto (fun n ↦ (Ψ (p₂ n)).toReal - (Ψ (pu n)).toReal) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using (hΨp₂ n).le) hinv
    have hval_u : ∀ n, (Ψ (pu n)).toReal = (φ (g (u' n))).toReal := fun _ ↦ rfl
    have hsum : Tendsto (fun n ↦ (Ψ (p₂ n)).toReal) atTop (𝓝 (φ (g x₀)).toReal) := by
      simpa [hval_u] using hval'.add h0
    exact hsum.comp hψ_tend
  have hη_lim_mem : η_lim ∈ weakStarLimitingSubdiff φ (g x₀) :=
    ⟨hx₀_bot, hx₀_top, fun k ↦ (p₂ (ψ k)).ofLp.2, fun k ↦ β₂ (ψ k),
      fun k ↦ hβ₂_fre (ψ k), hp₂_lim, hφ_p₂_lim, hη_lim⟩
  have hξ_approx : Tendsto (fun n ↦ ‖ξ' n - (β₂ n).comp Dg‖) atTop (𝓝 0) := by
    have hbound : ∀ n, ‖ξ' n - (β₂ n).comp Dg‖ ≤
        ‖ξ' n - α₁ n‖ + ‖α₁ n + (β₁ n).comp Dg‖ + ‖Dg‖ * ‖β₁ n + β₂ n‖ := fun n ↦ by
      have hid : ξ' n - (β₂ n).comp Dg =
          (ξ' n - α₁ n) + (α₁ n + (β₁ n).comp Dg) - (β₁ n + β₂ n).comp Dg := by
        ext v; simp [ContinuousLinearMap.comp_apply]; ring
      rw [hid]
      calc
        ‖(ξ' n - α₁ n) + (α₁ n + (β₁ n).comp Dg) - (β₁ n + β₂ n).comp Dg‖
            ≤ ‖(ξ' n - α₁ n) + (α₁ n + (β₁ n).comp Dg)‖ + ‖(β₁ n + β₂ n).comp Dg‖ := norm_sub_le _ _
        _ ≤ ‖ξ' n - α₁ n‖ + ‖α₁ n + (β₁ n).comp Dg‖ + ‖β₁ n + β₂ n‖ * ‖Dg‖ :=
          add_le_add (norm_add_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
        _ = ‖ξ' n - α₁ n‖ + ‖α₁ n + (β₁ n).comp Dg‖ + ‖Dg‖ * ‖β₁ n + β₂ n‖ := by ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have h1 : Tendsto (fun n ↦ ‖ξ' n - α₁ n‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hξ_α₁ n).le) hinv
    have h2 : Tendsto (fun n ↦ ‖β₁ n + β₂ n‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hβ_sum n).le) hinv
    simpa using (h1.add hstrict_zero).add (h2.const_mul ‖Dg‖)
  have hζ_eq : ζ = η_lim.comp Dg := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 : Tendsto (fun k ↦ (ξ' (ψ k) - (β₂ (ψ k)).comp Dg) v) atTop
        (𝓝 ((ζ - η_lim.comp Dg) v)) := by
      have h_app : Tendsto (fun k ↦ (β₂ (ψ k)).comp Dg v) atTop (𝓝 ((η_lim.comp Dg) v)) := by
        simpa [ContinuousLinearMap.comp_apply] using hη_lim (Dg v)
      simpa [sub_apply] using ((hξ'_lim v).comp hψ_tend).sub h_app
    have h2 : Tendsto (fun k ↦ (ξ' (ψ k) - (β₂ (ψ k)).comp Dg) v) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (ξ' (ψ k) - (β₂ (ψ k)).comp Dg).le_opNorm v) ?_
      simpa using (hξ_approx.comp hψ_tend).mul_const ‖v‖
    have hzero : (ζ - η_lim.comp Dg) v = 0 := tendsto_nhds_unique h1 h2
    simpa [sub_eq_zero] using hzero
  exact ⟨η_lim, hη_lim_mem, hζ_eq.symm⟩

end ChainRule

end OptimizationDynamics.VariationalAnalysis
