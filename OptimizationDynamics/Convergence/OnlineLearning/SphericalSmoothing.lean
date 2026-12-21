/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Bandit Convex Optimization: One-Point and Two-Point Spherical Smoothing (`12.17`)

Formalizes Flaxman–Kalai–McMahan (`[flaxman2005]`) one-point bandit convex optimization and
Agarwal–Dekel–Xiao (`[agarwal2010]`) two-point bandit convex optimization on bounded closed convex
subsets `K ⊆ ℝ^d` (`closedBall 0 r ⊆ K ⊆ closedBall 0 R`, `0 < r ≤ R`):

1. **Constructed uniform ball and sphere probability measures**:
   - `unifBall d`: normalized Lebesgue measure on `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1`.
   - `unifSphere d`: radial pushforward of `unifBall d` under `v ↦ ‖v‖⁻¹ • v`, supported on
     `Metric.sphere 0 1` and invariant under negation (`u ↦ -u`).
2. **Exact spherical smoothing gradient inequality** (no `C¹` assumption, no Rademacher theorem,
   works for every `L`-Lipschitz convex function defined only on `K`):
   - `fkm_smoothed_subgradient_le`:
     `f̂_δ(x) - f̂_δ(y) ≤ ⟪E_{u ~ unifSphere d}[(d / δ) f(x + δ u) u], x - y⟫` for all
     `x, y ∈ (1 - δ/r) • K`, proved via piecewise-linear radial cutoffs, Lebesgue translation
     invariance, dominated convergence, and exact cone-scaling annulus limits.
   - `two_point_mean_eq_one_point_mean`:
     `E_u[(d / (2 δ)) (f(x + δ u) - f(x - δ u)) u] = E_u[(d / δ) f(x + δ u) u]`.
3. **Headline expected regret bounds** on actual sequential filtered probability spaces:
   - `flaxman_bco_one_point_regret_le` (`[flaxman2005]`):
     `E[R_T] ≤ 2 √(2 R C (3 L + L R / r)) d^{1/2} T^{3/4}` (for `δ = √(...) < r`, with exact
     general-`δ` bound `flaxman_bco_one_point_general_regret_le`).
   - `agarwal_bco_two_point_regret_le` (`[agarwal2010]`):
     `E[R_T] ≤ 2 R d L √T + (2 L + L R / r) δ T`, yielding `O(d √T)` for `δ ≤ 1 / √T`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Real Set Metric
open scoped RealInnerProductSpace ENNReal Topology Pointwise

namespace OptimizationDynamics.OnlineLearning

section SphericalSmoothing

variable (d : ℕ)

/-- Standard Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Radial projection onto the unit sphere (`0 ↦ 0`). -/
noncomputable def radialProj {d : ℕ} (v : Euc d) : Euc d := ‖v‖⁻¹ • v

lemma radialProj_neg {d : ℕ} (v : Euc d) : radialProj (-v) = -radialProj v := by
  simp [radialProj]

lemma radialProj_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (v : Euc d) :
    radialProj (c • v) = radialProj v := by
  unfold radialProj
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

lemma norm_radialProj {d : ℕ} {v : Euc d} (hv : v ≠ 0) : ‖radialProj v‖ = 1 := by
  unfold radialProj
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

lemma norm_sub_radialProj {d : ℕ} {v : Euc d} (hv : v ≠ 0) (hv1 : ‖v‖ ≤ 1) :
    ‖v - radialProj v‖ = 1 - ‖v‖ := by
  unfold radialProj
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs]
  have hneg : 1 - ‖v‖⁻¹ ≤ 0 := sub_nonpos.mpr (one_le_inv₀ hn |>.mpr hv1)
  rw [abs_of_nonpos hneg]
  field_simp [hn.ne']
  ring

lemma measurable_radialProj {d : ℕ} : Measurable (radialProj (d := d)) :=
  (continuous_norm.measurable.inv).smul measurable_id

/-- Normalized uniform Lebesgue probability measure on the open unit ball in `ℝ^d`. -/
noncomputable def unifBall (d : ℕ) : Measure (Euc d) :=
  (volume (ball (0 : Euc d) 1))⁻¹ • volume.restrict (ball (0 : Euc d) 1)

/-- Normalized uniform surface probability measure on the unit sphere `S^{d-1}` in `ℝ^d`,
constructed as the radial pushforward of `unifBall d`. -/
noncomputable def unifSphere (d : ℕ) : Measure (Euc d) :=
  (unifBall d).map radialProj

lemma volume_unitBall_pos (d : ℕ) : 0 < volume (ball (0 : Euc d) 1) :=
  Metric.measure_ball_pos volume 0 zero_lt_one

lemma volume_unitBall_lt_top (d : ℕ) : volume (ball (0 : Euc d) 1) < ⊤ :=
  isBounded_ball.measure_lt_top

instance instIsProbabilityMeasureUnifBall (d : ℕ) : IsProbabilityMeasure (unifBall d) where
  measure_univ := by
    simp only [unifBall, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (volume_unitBall_pos d).ne' (volume_unitBall_lt_top d).ne

instance instIsProbabilityMeasureUnifSphere (d : ℕ) : IsProbabilityMeasure (unifSphere d) where
  measure_univ := by
    rw [unifSphere, Measure.map_apply measurable_radialProj .univ, Set.preimage_univ, measure_univ]

lemma volume_singleton_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    volume ({(0 : Euc d)} : Set (Euc d)) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  have : NullSingletonClass (volume : Measure (Euc d)) := inferInstance
  exact measure_singleton 0

lemma ae_norm_eq_one_unifSphere {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ u ∂(unifSphere d), ‖u‖ = 1 := by
  rw [unifSphere, ae_map_iff measurable_radialProj.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  have h0 : (unifBall d) {0} = 0 := by
    simp only [unifBall, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton _)]
    rw [measure_mono_null inter_subset_left (volume_singleton_zero_eq_zero hd), mul_zero]
  have hne : ∀ᵐ v ∂(unifBall d), v ≠ 0 := by
    rw [ae_iff]; simpa using h0
  filter_upwards [hne] with v hv
  exact norm_radialProj hv

lemma unifBall_map_neg (d : ℕ) : (unifBall d).map Neg.neg = unifBall d := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  simp only [unifBall, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
  congr 1
  have hpre : Neg.neg ⁻¹' s ∩ ball (0 : Euc d) 1 = Neg.neg ⁻¹' (s ∩ ball (0 : Euc d) 1) := by
    ext v; simp
  rw [hpre, Measure.measure_preimage_neg]

lemma unifSphere_map_neg (d : ℕ) : (unifSphere d).map Neg.neg = unifSphere d := by
  rw [unifSphere, Measure.map_map measurable_neg measurable_radialProj]
  have hcomm : (Neg.neg ∘ radialProj (d := d)) = radialProj ∘ Neg.neg := by
    ext v; simp [radialProj_neg]
  rw [hcomm, ← Measure.map_map measurable_radialProj measurable_neg, unifBall_map_neg]

/-- Smoothed loss `f̂_δ(x) = E_{v ~ Unif(B_d)}[f(x + δ v)]`. -/
noncomputable def smoothedLoss (d : ℕ) (f : Euc d → ℝ) (δ : ℝ) (x : Euc d) : ℝ :=
  ∫ v, f (x + δ • v) ∂(unifBall d)

/-- Flaxman–Kalai–McMahan one-point gradient estimator `(d / δ) f(x + δ u) u`. -/
noncomputable def onePointEst (d : ℕ) (f : Euc d → ℝ) (δ : ℝ) (x u : Euc d) : Euc d :=
  ((d : ℝ) / δ) • (f (x + δ • u) • u)

/-- Agarwal–Dekel–Xiao two-point gradient estimator `(d / (2 δ)) (f(x + δ u) - f(x - δ u)) u`. -/
noncomputable def twoPointEst (d : ℕ) (f : Euc d → ℝ) (δ : ℝ) (x u : Euc d) : Euc d :=
  ((d : ℝ) / (2 * δ)) • ((f (x + δ • u) - f (x - δ • u)) • u)

/-- Mean one-point gradient estimator `g_δ(x) = E_{u ~ Unif(S^{d-1})}[(d / δ) f(x + δ u) u]`. -/
noncomputable def smoothedGrad (d : ℕ) (f : Euc d → ℝ) (δ : ℝ) (x : Euc d) : Euc d :=
  ∫ u, onePointEst d f δ x u ∂(unifSphere d)

/-- By antipodal symmetry of `unifSphere d`, the two-point estimator has the exact same mean as
the one-point estimator. -/
lemma two_point_mean_eq_one_point_mean {d : ℕ} {f : Euc d → ℝ} {δ : ℝ} {x : Euc d}
    (hint : Integrable (fun u ↦ f (x + δ • u) • u) (unifSphere d)) :
    ∫ u, twoPointEst d f δ x u ∂(unifSphere d) = smoothedGrad d f δ x := by
  have hneg_eq : ∫ u, f (x - δ • u) • u ∂(unifSphere d) =
      -(∫ u, f (x + δ • u) • u ∂(unifSphere d)) := by
    have hmap := integral_map (μ := unifSphere d) (φ := Neg.neg)
      measurable_neg.aemeasurable (f := fun u : Euc d ↦ f (x + δ • u) • u)
      (by rw [unifSphere_map_neg]; exact hint.aestronglyMeasurable)
    rw [unifSphere_map_neg] at hmap
    have heq : (fun u : Euc d ↦ f (x + δ • (-u)) • (-u)) =
        fun u ↦ -(f (x - δ • u) • u) := by
      ext u; simp [sub_eq_add_neg, smul_neg]
    rw [heq, integral_neg] at hmap
    exact neg_eq_iff_eq_neg.mp hmap.symm
  have hint_neg : Integrable (fun u : Euc d ↦ f (x - δ • u) • u) (unifSphere d) := by
    have h := (integrable_map_measure (μ := unifSphere d) (f := Neg.neg)
      (by rw [unifSphere_map_neg]; exact hint.aestronglyMeasurable)
      measurable_neg.aemeasurable).mp (by rwa [unifSphere_map_neg])
    have heq : (fun u : Euc d ↦ -(f (x + δ • (-u)) • (-u))) =
        fun u ↦ f (x - δ • u) • u := by
      ext u; simp [sub_eq_add_neg, smul_neg]
    rw [← heq]; exact h.neg
  unfold twoPointEst smoothedGrad onePointEst
  simp_rw [sub_smul]
  rw [integral_smul, integral_sub hint hint_neg, hneg_eq, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul, integral_smul]
  congr 1; ring

/-- Exact cone-scaling identity for the annulus `ball 0 1 \ ball 0 a`:
`∫ v in ball 0 1 \ ball 0 a, φ (radialProj v) = (1 - a^d) * ∫ v in ball 0 1, φ (radialProj v)`. -/
private lemma setIntegral_annulus_radial {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : Euc d → F) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hint : IntegrableOn (fun v ↦ φ (radialProj v)) (ball (0 : Euc d) 1) volume) :
    ∫ v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, φ (radialProj v) ∂volume =
      (1 - a ^ d) • ∫ v in ball (0 : Euc d) 1, φ (radialProj v) ∂volume := by
  have hsub : ball (0 : Euc d) a ⊆ ball (0 : Euc d) 1 := ball_subset_ball ha1.le
  have hsmall : ∫ v in ball (0 : Euc d) a, φ (radialProj v) ∂volume =
      a ^ d • ∫ v in ball (0 : Euc d) 1, φ (radialProj v) ∂volume := by
    have hcomp' := Measure.integral_comp_smul (μ := (volume : Measure (Euc d)))
      ((ball (0 : Euc d) a).indicator (fun v ↦ φ (radialProj v))) a
    have hfin : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos ha0 d))] at hcomp'
    have h2 : (fun v : Euc d ↦ (ball (0 : Euc d) a).indicator (fun w ↦ φ (radialProj w)) (a • v)) =
        (ball (0 : Euc d) 1).indicator (fun v ↦ φ (radialProj v)) := by
      ext v
      have hmem : a • v ∈ ball (0 : Euc d) a ↔ v ∈ ball (0 : Euc d) 1 := by
        simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha0.le]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      by_cases hv : a • v ∈ ball (0 : Euc d) a
      · rw [indicator_of_mem hv, indicator_of_mem (hmem.mp hv), radialProj_smul_pos ha0]
      · rw [indicator_of_notMem hv, indicator_of_notMem (mt hmem.mpr hv)]
    rw [h2, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at hcomp'
    have ha_pow_ne : a ^ d ≠ 0 := pow_ne_zero d ha0.ne'
    calc ∫ v in ball (0 : Euc d) a, φ (radialProj v) ∂volume
        = a ^ d • ((a ^ d)⁻¹ • ∫ v in ball (0 : Euc d) a, φ (radialProj v) ∂volume) := by
          rw [smul_smul, mul_inv_cancel₀ ha_pow_ne, one_smul]
      _ = a ^ d • ∫ v in ball (0 : Euc d) 1, φ (radialProj v) ∂volume := by
          rw [← hcomp']
  rw [setIntegral_sdiff measurableSet_ball hint hsub, hsmall, sub_smul, one_smul]

/-- **Annulus-to-sphere limit**: for any continuous `φ : Euc d → ℝ` (`d ≥ 1`),
`((1 - a^d) * vol(B_d))⁻¹ ∫_{ball 0 1 \ ball 0 a} φ(v) dv → ∫ u, φ(u) dσ_S(u)` as `a → 1⁻`. -/
private lemma tendsto_annulus_integral_eq_sphere {d : ℕ} (hd : 1 ≤ d)
    {φ : Euc d → ℝ} (hcont : ContinuousOn φ (closedBall 0 1)) :
    Tendsto (fun a : ℝ ↦ ((1 - a ^ d) * (volume (ball (0 : Euc d) 1)).toReal)⁻¹ *
        ∫ v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, φ v ∂volume)
      (𝓝[<] 1) (𝓝 (∫ u, φ u ∂(unifSphere d))) := by
  set V := (volume (ball (0 : Euc d) 1)).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_lt_top d).ne
  have hsphere_eq : ∫ u, φ u ∂(unifSphere d) =
      V⁻¹ * ∫ v in ball (0 : Euc d) 1, φ (radialProj v) ∂volume := by
    have hcont_sph : ContinuousOn φ (sphere (0 : Euc d) 1) :=
      hcont.mono (fun u hu ↦ mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hu).le)
    have hmem_sph : ∀ᵐ u ∂(unifSphere d), u ∈ sphere (0 : Euc d) 1 := by
      filter_upwards [ae_norm_eq_one_unifSphere hd] with u hu
      exact mem_sphere_zero_iff_norm.mpr hu
    have haesm : AEStronglyMeasurable φ (unifSphere d) := by
      have h := hcont_sph.aestronglyMeasurable (μ := unifSphere d) isClosed_sphere.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem hmem_sph] at h
    rw [unifSphere, integral_map measurable_radialProj.aemeasurable haesm]
    simp [unifBall, integral_smul_measure, V, ENNReal.toReal_inv]
  have hunif : UniformContinuousOn φ (closedBall (0 : Euc d) 1) :=
    (isCompact_closedBall (0 : Euc d) 1).uniformContinuousOn_of_continuous hcont
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by linarith)
  refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun a ha_lt ha_dist ↦ ?_⟩
  have ha0 : 0 < a := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt)] at ha_dist
    have : 1 - a < 1 / 2 := lt_of_lt_of_le (by linarith) (min_le_right _ _)
    linarith
  have h1a_lt : 1 - a < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt)] at ha_dist
    exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
  have h1ad_pos : 0 < 1 - a ^ d := sub_pos.mpr (pow_lt_one₀ ha0.le ha_lt (by omega))
  have hrad_int : IntegrableOn (fun v ↦ φ (radialProj v)) (ball (0 : Euc d) 1) volume := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) 1).exists_bound_of_continuousOn hcont
    have h0 : volume ({(0 : Euc d)} : Set (Euc d)) = 0 := volume_singleton_zero_eq_zero hd
    refine (integrableOn_const (C := M) (hs := (volume_unitBall_lt_top d).ne)).mono' ?_ ?_
    · have hcont_rad : ContinuousOn (fun v : Euc d ↦ φ (radialProj v))
          (ball (0 : Euc d) 1 \ {0}) := by
        have hrad : ContinuousOn (radialProj (d := d)) (ball (0 : Euc d) 1 \ {0}) := by
          change ContinuousOn (fun v : Euc d ↦ ‖v‖⁻¹ • v) (ball (0 : Euc d) 1 \ {0})
          exact (continuous_norm.continuousOn.inv₀
            (fun v hv ↦ norm_ne_zero_iff.mpr (by simpa using hv.2))).smul continuousOn_id
        exact hcont.comp hrad fun v hv ↦
          mem_closedBall_zero_iff.mpr (norm_radialProj (by simpa using hv.2)).le
      have haesm := hcont_rad.aestronglyMeasurable (μ := volume)
        (measurableSet_ball.diff (measurableSet_singleton 0))
      have hset_eq : (ball (0 : Euc d) 1 \ {0} : Set (Euc d)) =ᵐ[volume] ball (0 : Euc d) 1 := by
        exact sdiff_ae_eq_self.mpr (by
          rw [Set.inter_comm]
          exact measure_mono_null Set.inter_subset_left h0)
      rwa [Measure.restrict_congr_set hset_eq] at haesm
    · have hne : ∀ᵐ v ∂volume.restrict (ball (0 : Euc d) 1), v ≠ 0 := by
        rw [ae_iff]; simp only [Measure.restrict_apply' measurableSet_ball]
        exact measure_mono_null (fun v hv ↦ by simpa using hv.1) h0
      filter_upwards [hne] with v hv
      exact hM _ (mem_closedBall_zero_iff.mpr (norm_radialProj hv).le)
  have hφ_int : IntegrableOn φ (ball (0 : Euc d) 1) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hscale := setIntegral_annulus_radial φ ha0 ha_lt hrad_int
  have hrew : ((1 - a ^ d) * V)⁻¹ *
      ∫ v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, φ (radialProj v) ∂volume =
      ∫ u, φ u ∂(unifSphere d) := by
    rw [hscale, smul_eq_mul, hsphere_eq]
    field_simp [h1ad_pos.ne', hV_pos.ne']
  rw [Real.dist_eq, ← hrew, ← mul_sub,
    ← integral_sub (hφ_int.mono_set Set.sdiff_subset) (hrad_int.mono_set Set.sdiff_subset)]
  have hvol_ann : (volume (ball (0 : Euc d) 1 \ ball (0 : Euc d) a)).toReal = (1 - a ^ d) * V := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Euc d) := inferInstance
    have hsub : ball (0 : Euc d) a ⊆ ball (0 : Euc d) 1 := ball_subset_ball ha_lt.le
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      (isBounded_ball.measure_lt_top.ne)]
    have hba : volume (ball (0 : Euc d) a) =
        ENNReal.ofReal (a ^ d) * volume (ball (0 : Euc d) 1) := by
      have := Measure.addHaar_ball (volume : Measure (Euc d)) 0 ha0.le
      simp only [finrank_euclideanSpace_fin] at this
      rw [this, Measure.addHaar_ball (volume : Measure (Euc d)) 0 zero_le_one]
    rw [hba, ENNReal.toReal_sub_of_le (by
      calc ENNReal.ofReal (a ^ d) * volume (ball (0 : Euc d) 1)
          ≤ 1 * volume (ball (0 : Euc d) 1) := by
            have h1 : ENNReal.ofReal (a ^ d) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (pow_le_one₀ ha0.le ha_lt.le)
            gcongr
        _ = volume (ball (0 : Euc d) 1) := one_mul _)
      (volume_unitBall_lt_top d).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  calc |((1 - a ^ d) * V)⁻¹ *
          ∫ v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, (φ v - φ (radialProj v)) ∂volume|
      = ((1 - a ^ d) * V)⁻¹ *
          |∫ v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, (φ v - φ (radialProj v)) ∂volume| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos h1ad_pos hV_pos))]
    _ ≤ ((1 - a ^ d) * V)⁻¹ *
          ∫ v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, |φ v - φ (radialProj v)| ∂volume :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity)
    _ ≤ ((1 - a ^ d) * V)⁻¹ *
          ∫ _v in ball (0 : Euc d) 1 \ ball (0 : Euc d) a, (ε / 2) ∂volume := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setIntegral_mono_on
          ((hφ_int.mono_set Set.sdiff_subset).sub (hrad_int.mono_set Set.sdiff_subset)).abs
          (integrableOn_const (C := ε / 2)
            (hs := (measure_mono Set.sdiff_subset |>.trans_lt (volume_unitBall_lt_top d)).ne))
          (measurableSet_ball.diff measurableSet_ball) ?_
        intro v hv
        have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv.1
        have hva : a ≤ ‖v‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hv.2)
        have hv0 : v ≠ 0 := by intro h0; simp [h0] at hva; linarith
        have hdist : dist v (radialProj v) < δ := by
          rw [dist_eq_norm, norm_sub_radialProj hv0 hv1.le]; linarith
        have := hδ v (mem_closedBall_zero_iff.mpr hv1.le) (radialProj v)
          (mem_closedBall_zero_iff.mpr (norm_radialProj hv0).le) hdist
        simpa [Real.dist_eq] using this.le
    _ = ε / 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_ann]
        field_simp [h1ad_pos.ne', hV_pos.ne']
    _ < ε := by linarith

/-- Piecewise-linear radial cutoff: `1` on `[0, a]`, linear on `[a, 1]`, `0` on `[1, ∞)`. -/
noncomputable def radialCutoff (a r : ℝ) : ℝ :=
  max 0 (min 1 ((1 - r) / (1 - a)))

lemma radialCutoff_nonneg (a r : ℝ) : 0 ≤ radialCutoff a r := le_max_left _ _

lemma radialCutoff_le_one (a r : ℝ) : radialCutoff a r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma radialCutoff_eq_zero {a r : ℝ} (ha : a < 1) (hr : 1 ≤ r) : radialCutoff a r = 0 := by
  unfold radialCutoff
  have h1 : (1 - r) / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma radialCutoff_eq_one {a r : ℝ} (ha : a < 1) (hr : r ≤ a) : radialCutoff a r = 1 := by
  unfold radialCutoff
  have h1 : 1 ≤ (1 - r) / (1 - a) := (one_le_div (by linarith)).mpr (by linarith)
  simp [min_eq_left h1]

lemma radialCutoff_lipschitz {a : ℝ} (ha : a < 1) (r₁ r₂ : ℝ) :
    |radialCutoff a r₁ - radialCutoff a r₂| ≤ (1 - a)⁻¹ * |r₁ - r₂| := by
  have hpos : 0 < 1 - a := sub_pos.mpr ha
  unfold radialCutoff
  calc |max 0 (min 1 ((1 - r₁) / (1 - a))) - max 0 (min 1 ((1 - r₂) / (1 - a)))|
      ≤ max |(0 : ℝ) - 0| |min 1 ((1 - r₁) / (1 - a)) - min 1 ((1 - r₂) / (1 - a))| :=
        abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 ((1 - r₁) / (1 - a)) - min 1 ((1 - r₂) / (1 - a))| := by simp
    _ ≤ max |(1 : ℝ) - 1| |(1 - r₁) / (1 - a) - (1 - r₂) / (1 - a)| :=
        abs_min_sub_min_le_max _ _ _ _
    _ = |(1 - r₁) / (1 - a) - (1 - r₂) / (1 - a)| := by simp
    _ = (1 - a)⁻¹ * |r₁ - r₂| := by
        rw [← sub_div, show (1 - r₁) - (1 - r₂) = -(r₁ - r₂) by ring,
          abs_div, abs_neg, abs_of_pos hpos, div_eq_inv_mul]

/-- Directional derivative of `s ↦ radialCutoff a ‖w - s • h‖` at `s = 0` for `‖w‖ ∉ {0, a, 1}`. -/
private lemma hasDerivAt_radialCutoff_norm {d : ℕ} {a : ℝ} (ha : a < 1) {w h : Euc d}
    (hw0 : w ≠ 0) (hwa : ‖w‖ ≠ a) (hw1 : ‖w‖ ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ radialCutoff a ‖w - s • h‖)
      (if a < ‖w‖ ∧ ‖w‖ < 1 then (1 - a)⁻¹ * ⟪radialProj w, h⟫ else 0) 0 := by
  have hnorm_deriv : HasDerivAt (fun s : ℝ ↦ ‖w - s • h‖) (-⟪radialProj w, h⟫) 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ ‖w - s • h‖ ^ 2) (-2 * ⟪w, h⟫) 0 := by
      have heq : (fun s : ℝ ↦ ‖w - s • h‖ ^ 2) =
          fun s ↦ ‖w‖ ^ 2 - 2 * s * ⟪w, h⟫ + s ^ 2 * ‖h‖ ^ 2 := by
        ext s; rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ ↦ ‖w‖ ^ 2 - 2 * s * ⟪w, h⟫) (-2 * ⟪w, h⟫) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪w, h⟫) (2 * 1 * ⟪w, h⟫) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪w, h⟫
        have hsub := (hasDerivAt_const (0 : ℝ) (‖w‖ ^ 2)).sub hlin
        exact hsub.congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖h‖ ^ 2) 0 0 := by
        have hpow := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖h‖ ^ 2)
        exact hpow.congr_deriv (by simp)
      have hadd := h1.add h2
      have hadd' : HasDerivAt (fun s : ℝ ↦ ‖w‖ ^ 2 - 2 * s * ⟪w, h⟫ + s ^ 2 * ‖h‖ ^ 2)
          (-2 * ⟪w, h⟫ + 0) 0 := hadd
      exact hadd'.congr_deriv (by ring)
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖w‖ ^ 2)))
        ((fun s : ℝ ↦ ‖w - s • h‖ ^ 2) 0) := by
      simpa using Real.hasDerivAt_sqrt hpos.ne'
    have hs := hsqrt_d.comp (0 : ℝ) hsq
    have hfeq : (Real.sqrt ∘ fun s : ℝ ↦ ‖w - s • h‖ ^ 2) = fun s ↦ ‖w - s • h‖ := by
      ext s; exact Real.sqrt_sq (norm_nonneg _)
    rw [hfeq] at hs
    convert hs using 1
    rw [Real.sqrt_sq (norm_nonneg w)]
    unfold radialProj
    rw [inner_smul_left, RCLike.conj_to_real]
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    field_simp [hn]
  by_cases hlt : ‖w‖ < a
  · rw [ite_eq_right (fun ⟨h1, _⟩ ↦ by linarith)]
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖w - s • h‖ < a :=
      hnorm_deriv.continuousAt.eventually (Iio_mem_nhds (by simpa using hlt))
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    exact radialCutoff_eq_one ha hs.le
  · by_cases hgt : 1 < ‖w‖
    · rw [ite_eq_right (fun ⟨_, h2⟩ ↦ by linarith)]
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 1 < ‖w - s • h‖ :=
        hnorm_deriv.continuousAt.eventually (Ioi_mem_nhds (by simpa using hgt))
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      exact radialCutoff_eq_zero ha hs.le
    · have hmid : a < ‖w‖ ∧ ‖w‖ < 1 :=
        ⟨lt_of_le_of_ne (not_lt.mp hlt) hwa.symm, lt_of_le_of_ne (not_lt.mp hgt) hw1⟩
      rw [ite_eq_left hmid]
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), a < ‖w - s • h‖ ∧ ‖w - s • h‖ < 1 :=
        (hnorm_deriv.continuousAt.eventually (Ioi_mem_nhds (by simpa using hmid.1))).and
          (hnorm_deriv.continuousAt.eventually (Iio_mem_nhds (by simpa using hmid.2)))
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - ‖w - s • h‖) / (1 - a))
          ((1 - a)⁻¹ * ⟪radialProj w, h⟫) 0 := by
        have := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hnorm_deriv).div_const (1 - a)
        convert this using 1; ring
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [hev] with s ⟨hs1, hs2⟩
      unfold radialCutoff
      have h0 : 0 ≤ (1 - ‖w - s • h‖) / (1 - a) := div_nonneg (by linarith) (by linarith)
      have h1 : (1 - ‖w - s • h‖) / (1 - a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      rw [min_eq_right h1, max_eq_right h0]

/-- Continuity of the affine perturbation map `v ↦ z + δ • v` on any set in `ℝ^d`. -/
private lemma continuousOn_affine_euc {d : ℕ} (z : Euc d) (δ : ℝ) (s : Set (Euc d)) :
    ContinuousOn (fun v : Euc d ↦ z + δ • v) s :=
  continuousOn_const.add (continuousOn_id.const_smul δ)

/-- Radial-cutoff inequality for `fkm_smoothed_subgradient_le` (factored out for fast
elaboration). -/
private lemma fkm_cutoff_ineq {d : ℕ} (hd : 1 ≤ d) {K : Set (Euc d)}
    (hK_conv : Convex ℝ K) {δ : ℝ} (hδ0 : 0 < δ)
    {f : Euc d → ℝ} (hf_conv : ConvexOn ℝ K f) (hf_cont : ContinuousOn f K)
    {x' y' : Euc d} {ε : ℝ} (hε : 0 < ε)
    (hx'_in : closedBall x' (δ + ε) ⊆ K) (hy'_in : closedBall y' δ ⊆ K)
    {M : ℝ} (hM : ∀ p ∈ closedBall x' (δ + ε), |f p| ≤ M) (hM_nn : 0 ≤ M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ v, radialCutoff a ‖v‖ * f (x' + δ • v) ∂volume) -
      (∫ v, radialCutoff a ‖v‖ * f (y' + δ • v) ∂volume) ≤
    -((1 / (δ * (1 - a))) *
      ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
        f (x' + δ • w) * ⟪radialProj w, y' - x'⟫ ∂volume) := by
  let hdir : Euc d := y' - x'
  let Fa (z : Euc d) : ℝ := ∫ v, radialCutoff a ‖v‖ * f (z + δ • v) ∂volume
  have hFa_int (z : Euc d) (hz : closedBall z δ ⊆ K) :
      Integrable (fun v ↦ radialCutoff a ‖v‖ * f (z + δ • v)) volume := by
    obtain ⟨Mz, hMz⟩ := (isCompact_closedBall z δ).exists_bound_of_continuousOn
      (hf_cont.mono hz)
    have hdom : Integrable
        ((closedBall (0 : Euc d) 1).indicator (fun _ ↦ max 0 Mz)) volume :=
      (integrableOn_const (C := max 0 Mz)
        (hs := (isCompact_closedBall (0 : Euc d) 1).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' ?_ ?_
    · have hcm : ContinuousOn (fun v : Euc d ↦ radialCutoff a ‖v‖ * f (z + δ • v))
          (closedBall 0 1) :=
        ((continuous_const.max (continuous_const.min
          ((continuous_const.sub continuous_norm).div_const _))).continuousOn).mul
          (hf_cont.comp (continuousOn_affine_euc z δ (closedBall 0 1))
            fun v hv ↦ hz (mem_closedBall.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
              have := mem_closedBall_zero_iff.mp hv; nlinarith)))
      have hsupp : (fun v ↦ radialCutoff a ‖v‖ * f (z + δ • v)) =
          (closedBall (0 : Euc d) 1).indicator
            (fun v ↦ radialCutoff a ‖v‖ * f (z + δ • v)) := by
        ext v
        by_cases hv : v ∈ closedBall (0 : Euc d) 1
        · rw [indicator_of_mem hv]
        · rw [indicator_of_notMem hv]
          have : 1 < ‖v‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hv)
          simp [radialCutoff_eq_zero ha1 this.le]
      rw [hsupp]
      exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
        (hcm.aestronglyMeasurable isClosed_closedBall.measurableSet)
    · refine Eventually.of_forall fun v ↦ ?_
      by_cases hv : v ∈ closedBall (0 : Euc d) 1
      · rw [indicator_of_mem hv, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (radialCutoff_nonneg a ‖v‖)]
        have hp : z + δ • v ∈ closedBall z δ := mem_closedBall.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
          have := mem_closedBall_zero_iff.mp hv; nlinarith)
        calc radialCutoff a ‖v‖ * |f (z + δ • v)|
            ≤ 1 * Mz := mul_le_mul (radialCutoff_le_one a ‖v‖)
              (by simpa [Real.norm_eq_abs] using hMz _ hp) (abs_nonneg _) zero_le_one
          _ ≤ max 0 Mz := by linarith [le_max_right (0 : ℝ) Mz]
      · have : 1 < ‖v‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hv)
        simp [indicator_of_notMem hv, radialCutoff_eq_zero ha1 this.le]
  have hsecant (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      (Fa (x' + t • hdir) - Fa x') / t ≤ Fa y' - Fa x' := by
    have hz_eq : x' + t • hdir = (1 - t) • x' + t • y' := by
      dsimp [hdir]; rw [sub_smul, one_smul, smul_sub]; abel
    have hz_in : closedBall (x' + t • hdir) δ ⊆ K := by
      intro p hp
      have hdecomp : p = (1 - t) • (p - t • hdir) + t • (p - t • hdir + hdir) := by
        rw [smul_add, ← add_assoc, ← add_smul]; simp
      have h1 : p - t • hdir ∈ closedBall x' δ := by
        rw [mem_closedBall, dist_eq_norm] at hp ⊢
        convert hp using 2; abel
      have h2 : p - t • hdir + hdir ∈ closedBall y' δ := by
        rw [mem_closedBall, dist_eq_norm] at hp ⊢
        convert hp using 2; dsimp [hdir]; abel
      rw [hdecomp]
      exact hK_conv (hx'_in (closedBall_subset_closedBall (by linarith) h1))
        (hy'_in h2) (by linarith) ht0.le (by ring)
    have hle : Fa (x' + t • hdir) ≤ (1 - t) * Fa x' + t * Fa y' := by
      have hintx := hFa_int x' ((closedBall_subset_closedBall (by linarith)).trans hx'_in)
      have hinty := hFa_int y' hy'_in
      have hcomb : (1 - t) * Fa x' + t * Fa y' =
          ∫ v, radialCutoff a ‖v‖ *
            ((1 - t) * f (x' + δ • v) + t * f (y' + δ • v)) ∂volume := by
        dsimp [Fa]
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hintx.const_mul _) (hinty.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
      rw [hcomb]
      refine integral_mono (hFa_int _ hz_in) ?_ fun v ↦ ?_
      · exact ((hintx.const_mul (1 - t)).add (hinty.const_mul t)).congr
          (Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)
      · by_cases hv : v ∈ closedBall (0 : Euc d) 1
        · have hpx : x' + δ • v ∈ K := hx'_in (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := mem_closedBall_zero_iff.mp hv; nlinarith))
          have hpy : y' + δ • v ∈ K := hy'_in (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := mem_closedBall_zero_iff.mp hv; nlinarith))
          have hpt_eq : (x' + t • hdir) + δ • v =
              (1 - t) • (x' + δ • v) + t • (y' + δ • v) := by
            rw [hz_eq, smul_add, smul_add]
            have hδv : δ • v = (1 - t) • (δ • v) + t • (δ • v) := by rw [← add_smul]; simp
            calc (1 - t) • x' + t • y' + δ • v
                = (1 - t) • x' + t • y' + ((1 - t) • (δ • v) + t • (δ • v)) := by rw [← hδv]
              _ = (1 - t) • x' + (1 - t) • (δ • v) + (t • y' + t • (δ • v)) := by abel
          rw [hpt_eq]
          exact mul_le_mul_of_nonneg_left
            (hf_conv.2 hpx hpy (by linarith) ht0.le (by ring))
            (radialCutoff_nonneg a ‖v‖)
        · have : 1 < ‖v‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hv)
          simp [radialCutoff_eq_zero ha1 this.le]
    rw [div_le_iff₀ ht0]; linarith
  have hdir_lim : Tendsto (fun t : ℝ ↦ (Fa (x' + t • hdir) - Fa x') / t)
      (𝓝[>] 0)
      (𝓝 ((1 / (δ * (1 - a))) *
        ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
          f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume)) := by
    let q (t : ℝ) (w : Euc d) : ℝ :=
      f (x' + δ • w) * ((radialCutoff a ‖w - (t / δ) • hdir‖ - radialCutoff a ‖w‖) / t)
    let q0 (w : Euc d) : ℝ :=
      f (x' + δ • w) * (if a < ‖w‖ ∧ ‖w‖ < 1 then
        (1 / (δ * (1 - a))) * ⟪radialProj w, hdir⟫ else 0)
    have hrew : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (Fa (x' + t • hdir) - Fa x') / t = ∫ w, q t w ∂volume := by
      have ht_small : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖hdir‖ < ε := by
        by_cases hh : ‖hdir‖ = 0
        · exact Eventually.of_forall fun _ ↦ by simp [hh, hε]
        · have hp : 0 < ‖hdir‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
          exact Filter.Eventually.mono (Ioo_mem_nhdsGT (div_pos hε hp))
            fun t ⟨_, hlt⟩ ↦ (lt_div_iff₀ hp).mp hlt
      filter_upwards [self_mem_nhdsWithin, ht_small] with t ht0 hts
      have ht_pos : 0 < t := ht0
      have htrans : Fa (x' + t • hdir) =
          ∫ w, radialCutoff a ‖w - (t / δ) • hdir‖ * f (x' + δ • w) ∂volume := by
        dsimp [Fa]
        have h := MeasureTheory.integral_add_right_eq_self
          (μ := (volume : Measure (Euc d)))
          (f := fun v ↦ radialCutoff a ‖v‖ * f (x' + t • hdir + δ • v))
          (-(t / δ) • hdir)
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        have h1 : ‖w - (t / δ) • hdir‖ = ‖w + -(t / δ) • hdir‖ := by rw [sub_eq_add_neg, neg_smul]
        have h2 : x' + δ • w = x' + t • hdir + δ • (w + -(t / δ) • hdir) := by
          rw [smul_add, smul_smul, show δ * -(t / δ) = -t by field_simp [hδ0.ne'], neg_smul]
          abel
        simp only [h1, h2]
      have hz_in : closedBall (x' + t • hdir) δ ⊆ K := by
        intro p hp
        refine hx'_in (mem_closedBall.mpr ?_)
        rw [mem_closedBall, dist_eq_norm] at hp
        rw [dist_eq_norm]
        have : p - x' = (p - (x' + t • hdir)) + t • hdir := by abel
        rw [this]
        calc ‖(p - (x' + t • hdir)) + t • hdir‖
            ≤ ‖p - (x' + t • hdir)‖ + ‖t • hdir‖ := norm_add_le _ _
          _ ≤ δ + t * ‖hdir‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; linarith
          _ ≤ δ + ε := by linarith
      have hint1 : Integrable (fun w ↦ radialCutoff a ‖w - (t / δ) • hdir‖ * f (x' + δ • w))
          volume := by
        have := (hFa_int _ hz_in).comp_add_right (-(t / δ) • hdir)
        exact this.congr (Eventually.of_forall fun w ↦ by
          have h1 : ‖w + -(t / δ) • hdir‖ = ‖w - (t / δ) • hdir‖ := by rw [sub_eq_add_neg, neg_smul]
          have h2 : x' + t • hdir + δ • (w + -(t / δ) • hdir) = x' + δ • w := by
            rw [smul_add, smul_smul, show δ * -(t / δ) = -t by field_simp [hδ0.ne'], neg_smul]
            abel
          simp only [h1, h2])
      have hint2 := hFa_int x' ((closedBall_subset_closedBall (by linarith)).trans hx'_in)
      rw [htrans]
      dsimp [Fa]
      rw [← integral_sub hint1 hint2, ← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp [q]; ring)
    have hbound_fn : Integrable
        ((closedBall (0 : Euc d) 2).indicator
          (fun _ ↦ M * (δ * (1 - a))⁻¹ * ‖hdir‖)) volume :=
      (integrableOn_const (C := M * (δ * (1 - a))⁻¹ * ‖hdir‖)
        (hs := (isCompact_closedBall (0 : Euc d) 2).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hq_lim : Tendsto (fun t : ℝ ↦ ∫ w, q t w ∂volume)
        (𝓝[>] 0) (𝓝 (∫ w, q0 w ∂volume)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        ((closedBall (0 : Euc d) 2).indicator (fun _ ↦ M * (δ * (1 - a))⁻¹ * ‖hdir‖))
        ?_ ?_ hbound_fn ?_
      · have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖hdir‖ ≤ min ε δ := by
          by_cases hh : ‖hdir‖ = 0
          · exact Eventually.of_forall fun _ ↦ by simp [hh, le_min hε.le hδ0.le]
          · have hp : 0 < ‖hdir‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
            exact Filter.Eventually.mono (Ioo_mem_nhdsGT (div_pos (lt_min hε hδ0) hp))
              fun t ⟨_, hlt⟩ ↦ ((lt_div_iff₀ hp).mp hlt).le
        filter_upwards [self_mem_nhdsWithin, ht_ev] with t ht0 hts
        have ht_pos : 0 < t := ht0
        have hcut_cont (c : Euc d) : Continuous (fun w : Euc d ↦ radialCutoff a ‖w - c‖) :=
          continuous_const.max (continuous_const.min
            ((continuous_const.sub (continuous_norm.comp (continuous_id.sub continuous_const)))
              |>.div_const _))
        have hdiff_cont : Continuous (fun w : Euc d ↦
            (radialCutoff a ‖w - (t / δ) • hdir‖ - radialCutoff a ‖w‖) / t) :=
          ((hcut_cont ((t / δ) • hdir)).sub (by simpa using hcut_cont 0)).div_const t
        have htd : t / δ * ‖hdir‖ ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one hδ0]; exact hts.trans (min_le_right _ _)
        have hR_in : ∀ w ∈ closedBall (0 : Euc d) (1 + t / δ * ‖hdir‖),
            x' + δ • w ∈ K := fun w hw ↦
          hx'_in (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := mem_closedBall_zero_iff.mp hw
            have hle := hts.trans (min_le_left _ _)
            calc δ * ‖w‖ ≤ δ * (1 + t / δ * ‖hdir‖) := mul_le_mul_of_nonneg_left this hδ0.le
              _ = δ + t * ‖hdir‖ := by field_simp [hδ0.ne']
              _ ≤ δ + ε := by linarith))
        have hsupp_eq : q t = (closedBall (0 : Euc d) (1 + t / δ * ‖hdir‖)).indicator (q t) := by
          ext w
          by_cases hw : w ∈ closedBall (0 : Euc d) (1 + t / δ * ‖hdir‖)
          · rw [indicator_of_mem hw]
          · rw [indicator_of_notMem hw]
            have hgt : 1 + t / δ * ‖hdir‖ < ‖w‖ :=
              not_le.mp (by simpa [mem_closedBall_zero_iff] using hw)
            have h1 : 1 ≤ ‖w‖ := by linarith [show 0 ≤ t / δ * ‖hdir‖ by positivity]
            have h2 : 1 ≤ ‖w - (t / δ) • hdir‖ := by
              have := norm_sub_norm_le w ((t / δ) • hdir)
              rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this; linarith
            simp [q, radialCutoff_eq_zero ha1 h1, radialCutoff_eq_zero ha1 h2]
        have hcont_t : ContinuousOn (q t) (closedBall 0 (1 + t / δ * ‖hdir‖)) :=
          (hf_cont.comp (continuousOn_affine_euc x' δ (closedBall 0 (1 + t / δ * ‖hdir‖)))
            hR_in).mul hdiff_cont.continuousOn
        rw [hsupp_eq]
        exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
          (hcont_t.aestronglyMeasurable isClosed_closedBall.measurableSet)
      · have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖hdir‖ ≤ min ε δ := by
          by_cases hh : ‖hdir‖ = 0
          · exact Eventually.of_forall fun _ ↦ by simp [hh, le_min hε.le hδ0.le]
          · have hp : 0 < ‖hdir‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
            exact Filter.Eventually.mono (Ioo_mem_nhdsGT (div_pos (lt_min hε hδ0) hp))
              fun t ⟨_, hlt⟩ ↦ ((lt_div_iff₀ hp).mp hlt).le
        filter_upwards [self_mem_nhdsWithin, ht_ev] with t ht0 hts
        have ht_pos : 0 < t := ht0
        refine Eventually.of_forall fun w ↦ ?_
        by_cases hw : w ∈ closedBall (0 : Euc d) 2
        · rw [indicator_of_mem hw, Real.norm_eq_abs]
          dsimp [q]
          have hlip := radialCutoff_lipschitz ha1 ‖w - (t / δ) • hdir‖ ‖w‖
          have hrev : |‖w - (t / δ) • hdir‖ - ‖w‖| ≤ (t / δ) * ‖hdir‖ := by
            calc |‖w - (t / δ) • hdir‖ - ‖w‖|
                ≤ ‖(w - (t / δ) • hdir) - w‖ := abs_norm_sub_norm_le _ _
              _ = (t / δ) * ‖hdir‖ := by
                  rw [sub_sub_cancel_left, norm_neg, norm_smul,
                    Real.norm_of_nonneg (by positivity)]
          have hquot : |(radialCutoff a ‖w - (t / δ) • hdir‖ - radialCutoff a ‖w‖) / t| ≤
              (δ * (1 - a))⁻¹ * ‖hdir‖ := by
            rw [abs_div, abs_of_pos ht_pos]
            calc |radialCutoff a ‖w - (t / δ) • hdir‖ - radialCutoff a ‖w‖| / t
                ≤ ((1 - a)⁻¹ * ((t / δ) * ‖hdir‖)) / t :=
                  div_le_div_of_nonneg_right
                    (hlip.trans (mul_le_mul_of_nonneg_left hrev (by positivity))) ht_pos.le
              _ = (δ * (1 - a))⁻¹ * ‖hdir‖ := by
                  field_simp [ht_pos.ne', hδ0.ne', (sub_pos.mpr ha1).ne']
          by_cases hz : ‖w - (t / δ) • hdir‖ ≥ 1 ∧ ‖w‖ ≥ 1
          · rw [radialCutoff_eq_zero ha1 hz.1, radialCutoff_eq_zero ha1 hz.2]
            simp only [sub_self, zero_div, mul_zero, abs_zero, mul_inv_rev, ge_iff_le]; positivity
          · have hfw : x' + δ • w ∈ closedBall x' (δ + ε) := by
              have hle_r : ‖w‖ ≤ 1 + t / δ * ‖hdir‖ := by
                by_contra hgt; push Not at hgt
                have h1 : 1 < ‖w‖ := by linarith [show 0 ≤ t / δ * ‖hdir‖ by positivity]
                have h2 : 1 ≤ ‖w - (t / δ) • hdir‖ := by
                  have := norm_sub_norm_le w ((t / δ) • hdir)
                  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this; linarith
                exact hz ⟨h2, h1.le⟩
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
                norm_smul, Real.norm_of_nonneg hδ0.le]
              have hle_e := hts.trans (min_le_left _ _)
              calc δ * ‖w‖ ≤ δ * (1 + t / δ * ‖hdir‖) := mul_le_mul_of_nonneg_left hle_r hδ0.le
                _ = δ + t * ‖hdir‖ := by field_simp [hδ0.ne']
                _ ≤ δ + ε := by linarith
            rw [abs_mul]
            exact (mul_le_mul (hM _ hfw) hquot (abs_nonneg _) hM_nn).trans_eq (by ring)
        · have hw2 : 2 < ‖w‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hw)
          have htd : t / δ * ‖hdir‖ ≤ 1 := by
            rw [div_mul_eq_mul_div, div_le_one hδ0]; exact hts.trans (min_le_right _ _)
          have h1 : 1 ≤ ‖w - (t / δ) • hdir‖ := by
            have := norm_sub_norm_le w ((t / δ) • hdir)
            rw [norm_smul, Real.norm_of_nonneg (by positivity)] at this; linarith
          simp [indicator_of_notMem hw, q, radialCutoff_eq_zero ha1 h1,
            radialCutoff_eq_zero ha1 (by linarith : (1 : ℝ) ≤ ‖w‖)]
      · have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        have : Nontrivial (Euc d) := inferInstance
        have hnull : volume
            (({(0 : Euc d)} ∪ sphere (0 : Euc d) a) ∪ sphere (0 : Euc d) 1) = 0 := by
          refine measure_union_null (measure_union_null (volume_singleton_zero_eq_zero hd) ?_) ?_
          · exact Measure.addHaar_sphere volume 0 a
          · exact Measure.addHaar_sphere volume 0 1
        have hae : ∀ᵐ w ∂(volume : Measure (Euc d)), w ≠ 0 ∧ ‖w‖ ≠ a ∧ ‖w‖ ≠ 1 := by
          rw [ae_iff]
          refine measure_mono_null (fun w hw ↦ ?_) hnull
          simp only [Set.mem_ofPred_eq, not_and_or, not_ne_iff] at hw
          rcases hw with rfl | h1 | h2
          · left; left; rfl
          · left; right; exact mem_sphere_zero_iff_norm.mpr h1
          · right; exact mem_sphere_zero_iff_norm.mpr h2
        filter_upwards [hae] with w ⟨hw0, hwa, hw1⟩
        have hd_outer : HasDerivAt (fun s : ℝ ↦ radialCutoff a ‖w - s • hdir‖)
            (if a < ‖w‖ ∧ ‖w‖ < 1 then (1 - a)⁻¹ * ⟪radialProj w, hdir⟫ else 0) (0 / δ) := by
          simpa using hasDerivAt_radialCutoff_norm ha1 hw0 hwa hw1 (h := hdir)
        have hd_comp := hd_outer.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const δ)
        have hlim := (hd_comp.tendsto_slope_zero_right).const_mul (f (x' + δ • w))
        refine hlim.congr' ?_ |> fun hl ↦ hl.trans_eq ?_
        · filter_upwards [self_mem_nhdsWithin] with t _
          simp [q, smul_eq_mul, div_eq_inv_mul]
        · dsimp [q0]; congr 1
          split_ifs
          · field_simp [hδ0.ne', (sub_pos.mpr ha1).ne']
          · ring
    have hq0_eq : ∫ w, q0 w ∂volume = (1 / (δ * (1 - a))) *
        ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
          f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have : Nontrivial (Euc d) := inferInstance
      rw [← integral_const_mul, ← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
      refine integral_congr_ae ?_
      have hnull_a : volume (sphere (0 : Euc d) a) = 0 := Measure.addHaar_sphere volume 0 a
      have hae : ∀ᵐ w ∂(volume : Measure (Euc d)), ‖w‖ ≠ a := by
        rw [ae_iff]
        exact measure_mono_null
          (fun w hw ↦ mem_sphere_zero_iff_norm.mpr (by simpa using hw)) hnull_a
      filter_upwards [hae] with w hwa
      dsimp [q0]
      by_cases hmem : w ∈ ball (0 : Euc d) 1 \ ball (0 : Euc d) a
      · have hlt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hmem.1
        have hgea : a ≤ ‖w‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hmem.2)
        rw [indicator_of_mem hmem, ite_eq_left ⟨lt_of_le_of_ne hgea hwa.symm, hlt1⟩]; ring
      · have hnot : ¬ (a < ‖w‖ ∧ ‖w‖ < 1) := fun ⟨h1, h2⟩ ↦
          hmem ⟨mem_ball_zero_iff.mpr h2, by simp; linarith⟩
        rw [indicator_of_notMem hmem, ite_eq_right hnot]; ring
    rw [← hq0_eq]
    exact hq_lim.congr' (Filter.Eventually.mono hrew fun t ht ↦ ht.symm)
  have hsec_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (Fa (x' + t • hdir) - Fa x') / t ≤ Fa y' - Fa x' :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ⟨ht0, ht1⟩ ↦ hsecant t ht0 ht1.le
  have hlim_le := le_of_tendsto hdir_lim hsec_ev
  linarith

/-- **Flaxman–Kalai–McMahan (2005) spherical smoothing subgradient inequality**:
for any convex function `f` continuous on a closed convex set `K ⊆ ℝ^d` (`d ≥ 1`) with
`closedBall 0 r ⊆ K` (`0 < r`) and any `0 < δ < r`, letting `K_δ = (1 - δ/r) • K`:
`f̂_δ(x) - f̂_δ(y) ≤ ⟪E_{u ~ Unif(S^{d-1})}[(d / δ) f(x + δ u) u], x - y⟫` for all `x, y ∈ K_δ`.
No differentiability or extension of `f` outside `K` is required. -/
theorem fkm_smoothed_subgradient_le {d : ℕ} (hd : 1 ≤ d) {K : Set (Euc d)}
    (hK_conv : Convex ℝ K) {r δ : ℝ} (hK_ball : closedBall (0 : Euc d) r ⊆ K)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r)
    {f : Euc d → ℝ} (hf_conv : ConvexOn ℝ K f) (hf_cont : ContinuousOn f K)
    {x y : Euc d} (hx : x ∈ (1 - δ / r) • K) (hy : y ∈ (1 - δ / r) • K) :
    smoothedLoss d f δ x - smoothedLoss d f δ y ≤ ⟪smoothedGrad d f δ x, x - y⟫ := by
  have hα_pos : 0 < δ / r := div_pos hδ0 hr
  have hα_lt1 : δ / r < 1 := (div_lt_one hr).mpr hδr
  -- Inclusion helper: for any s ∈ (0, 1) and z ∈ (1 - δ/r) • K, closedBall (s•z) (δ + ε) ⊆ K.
  have hball_in_K_strict {z : Euc d} (hz : z ∈ (1 - δ / r) • K) {s : ℝ}
      (hs0 : 0 < s) (hs1 : s < 1) :
      closedBall (s • z) (δ + (1 - s) * (r - δ)) ⊆ K := by
    obtain ⟨k, hk, rfl⟩ := hz
    intro p hp
    have hcoeff : s * (1 - δ / r) = 1 - (δ + (1 - s) * (r - δ)) / r := by
      field_simp [hr.ne']; ring
    set β := (δ + (1 - s) * (r - δ)) / r
    have hβ0 : 0 < β := by positivity
    have hβ1 : β < 1 := by
      rw [div_lt_one hr]; nlinarith
    have hp_eq : p = (1 - β) • k + β • (β⁻¹ • (p - (1 - β) • k)) := by
      rw [smul_smul, mul_inv_cancel₀ hβ0.ne', one_smul]; abel
    have hnorm : ‖β⁻¹ • (p - (1 - β) • k)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ0.le)]
      have hdist : ‖p - s • ((1 - δ / r) • k)‖ ≤ δ + (1 - s) * (r - δ) :=
        mem_closedBall.mp hp |> fun h ↦ by rwa [dist_eq_norm] at h
      rw [smul_smul, hcoeff] at hdist
      calc β⁻¹ * ‖p - (1 - β) • k‖ ≤ β⁻¹ * (δ + (1 - s) * (r - δ)) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hβ0.le)
        _ = r := by dsimp [β]; field_simp [hr.ne', (by positivity : δ + (1 - s) * (r - δ) ≠ 0)]
    rw [hp_eq]
    exact hK_conv hk (hK_ball (mem_closedBall_zero_iff.mpr hnorm)) (by linarith) hβ0.le (by ring)
  have hball_in_K {z : Euc d} (hz : z ∈ (1 - δ / r) • K) : closedBall z δ ⊆ K := by
    obtain ⟨k, hk, rfl⟩ := hz
    intro p hp
    have hdist : ‖p - (1 - δ / r) • k‖ ≤ δ := by
      simpa [mem_closedBall, dist_eq_norm] using hp
    have hp_eq : p = (1 - δ / r) • k + (δ / r) • ((δ / r)⁻¹ • (p - (1 - δ / r) • k)) := by
      rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]; abel
    have hnorm : ‖(δ / r)⁻¹ • (p - (1 - δ / r) • k)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      calc (δ / r)⁻¹ * ‖p - (1 - δ / r) • k‖ ≤ (δ / r)⁻¹ * δ :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hα_pos.le)
        _ = r := by field_simp [hδ0.ne', hr.ne']
    rw [hp_eq]
    exact hK_conv hk (hK_ball (mem_closedBall_zero_iff.mpr hnorm)) (by linarith) hα_pos.le (by ring)
  -- First prove the inequality for strictly interior points x', y' with closedBall x' (δ + ε) ⊆ K.
  have hstrict : ∀ {x' y' : Euc d} {ε : ℝ}, 0 < ε →
      closedBall x' (δ + ε) ⊆ K → closedBall y' δ ⊆ K →
      smoothedLoss d f δ x' - smoothedLoss d f δ y' ≤ ⟪smoothedGrad d f δ x', x' - y'⟫ := by
    intro x' y' ε hε hx'_in hy'_in
    set V := (volume (ball (0 : Euc d) 1)).toReal
    have hV_pos : 0 < V :=
      ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_lt_top d).ne
    have hf_bdd_x : ∃ M : ℝ, ∀ p ∈ closedBall x' (δ + ε), |f p| ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall x' (δ + ε)).exists_bound_of_continuousOn
        (hf_cont.mono hx'_in)
      exact ⟨M, fun p hp ↦ by simpa [Real.norm_eq_abs] using hM p hp⟩
    obtain ⟨M, hM⟩ := hf_bdd_x
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x' (mem_closedBall_self (by linarith)))
    let hdir : Euc d := y' - x'
    -- For each a ∈ (0, 1), invoke the radial-cutoff inequality helper.
    have hcutoff_ineq : ∀ a ∈ Ioo (0 : ℝ) 1,
        (∫ v, radialCutoff a ‖v‖ * f (x' + δ • v) ∂volume) -
          (∫ v, radialCutoff a ‖v‖ * f (y' + δ • v) ∂volume) ≤
        -((1 / (δ * (1 - a))) *
          ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
            f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume) :=
      fun a ⟨ha0, ha1⟩ ↦
        fkm_cutoff_ineq hd hK_conv hδ0 hf_conv hf_cont hε hx'_in hy'_in hM hM_nn ha0 ha1
    -- Now pass to the limit a → 1⁻ on both sides!
    have hcoeff_lim : Tendsto (fun a : ℝ ↦ (1 - a ^ d) / (1 - a)) (𝓝[<] 1) (𝓝 (d : ℝ)) := by
      have heq : ∀ a : ℝ, a ≠ 1 → (1 - a ^ d) / (1 - a) = ∑ k ∈ range d, a ^ k := by
        intro a ha
        have := geom_sum_eq ha d
        rw [this]; field_simp [sub_ne_zero.mpr ha]; ring
      have hlim : Tendsto (fun a : ℝ ↦ ∑ k ∈ range d, a ^ k) (𝓝[<] 1) (𝓝 (d : ℝ)) := by
        have h1 : Tendsto (fun a : ℝ ↦ ∑ k ∈ range d, a ^ k) (𝓝 1)
            (𝓝 (∑ _k ∈ range d, (1 : ℝ) ^ _)) :=
          tendsto_finsetSum _ fun k _ ↦ (continuous_pow k).tendsto 1
        simpa using h1.mono_left nhdsWithin_le_nhds
      exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin
        fun a ha ↦ (heq a (ne_of_lt ha)).symm)
    have hgrad_lim :
        Tendsto (fun a : ℝ ↦ V⁻¹ * ((1 / (δ * (1 - a))) *
            ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
              f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume))
          (𝓝[<] 1) (𝓝 (⟪smoothedGrad d f δ x', hdir⟫)) := by
      have hprod_eq : ∀ᶠ a : ℝ in 𝓝[<] 1,
          V⁻¹ * ((1 / (δ * (1 - a))) *
            ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
              f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume) =
          ((1 - a ^ d) / (1 - a)) * δ⁻¹ *
            (((1 - a ^ d) * V)⁻¹ *
              ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
                f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ⟨ha0, ha1⟩
        have h1ad : 1 - a ^ d ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))).ne'
        have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
        field_simp [hV_pos.ne', hδ0.ne', h1a, h1ad]
      have hlim_rhs : Tendsto (fun a : ℝ ↦ ((1 - a ^ d) / (1 - a)) * δ⁻¹ *
          (((1 - a ^ d) * V)⁻¹ *
            ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
              f (x' + δ • w) * ⟪w, hdir⟫ ∂volume))
          (𝓝[<] 1) (𝓝 ((d : ℝ) * δ⁻¹ * ∫ u, f (x' + δ • u) * ⟪u, hdir⟫ ∂(unifSphere d))) := by
        have hcont_φ : ContinuousOn (fun w : Euc d ↦ f (x' + δ • w) * ⟪w, hdir⟫) (closedBall 0 1) :=
          (hf_cont.comp (continuousOn_affine_euc x' δ (closedBall 0 1))
            fun w hw ↦ hx'_in (mem_closedBall.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
              have := mem_closedBall_zero_iff.mp hw; nlinarith))).mul
            (continuous_id.inner continuous_const).continuousOn
        exact (hcoeff_lim.mul_const δ⁻¹).mul (tendsto_annulus_integral_eq_sphere hd hcont_φ)
      have htarget : (d : ℝ) * δ⁻¹ * ∫ u, f (x' + δ • u) * ⟪u, hdir⟫ ∂(unifSphere d) =
          ⟪smoothedGrad d f δ x', hdir⟫ := by
        have hvec_int : Integrable (fun u : Euc d ↦ onePointEst d f δ x' u) (unifSphere d) := by
          have hae := ae_norm_eq_one_unifSphere hd
          have hcont_v : ContinuousOn (fun u : Euc d ↦ onePointEst d f δ x' u) (sphere 0 1) := by
            unfold onePointEst
            exact ((hf_cont.comp (continuousOn_affine_euc x' δ (sphere 0 1))
              fun u hu ↦ hx'_in (mem_closedBall.mpr (by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le,
                  mem_sphere_zero_iff_norm.mp hu, mul_one]; linarith))).smul
              continuousOn_id).const_smul ((d : ℝ) / δ)
          have hmem_sph : ∀ᵐ u ∂(unifSphere d), u ∈ sphere (0 : Euc d) 1 := by
            filter_upwards [hae] with u hu; exact mem_sphere_zero_iff_norm.mpr hu
          refine (integrable_const (((d : ℝ) / δ) * M)).mono' ?_ ?_
          · have h := hcont_v.aestronglyMeasurable (μ := unifSphere d) isClosed_sphere.measurableSet
            rwa [Measure.restrict_eq_self_of_ae_mem hmem_sph] at h
          · filter_upwards [hae] with u hu
            unfold onePointEst
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ),
              Real.norm_eq_abs, hu, mul_one]
            exact mul_le_mul_of_nonneg_left (hM (x' + δ • u) (mem_closedBall.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ u, Real.norm_of_nonneg hδ0.le,
                hu, mul_one]; linarith))) (by positivity : 0 ≤ (d : ℝ) / δ)
        unfold smoothedGrad
        have hcomm : ⟪∫ u, onePointEst d f δ x' u ∂unifSphere d, hdir⟫ =
            (innerSL ℝ hdir) (∫ u, onePointEst d f δ x' u ∂unifSphere d) :=
          real_inner_comm _ _
        rw [hcomm, ← (innerSL ℝ hdir).integral_comp_comm hvec_int]
        simp_rw [innerSL_apply_apply, onePointEst, real_inner_smul_right]
        rw [integral_const_mul]; congr 1
        exact integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only; rw [real_inner_comm])
      rw [← htarget]
      have hdirect :
          Tendsto (fun a : ℝ ↦ ((1 - a ^ d) * V)⁻¹ *
            ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
              f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume)
            (𝓝[<] 1) (𝓝 (∫ u, f (x' + δ • u) * ⟪u, hdir⟫ ∂(unifSphere d))) := by
        have hcont_φ : ContinuousOn (fun w : Euc d ↦ f (x' + δ • w) * ⟪w, hdir⟫) (closedBall 0 1) :=
          (hf_cont.comp (continuousOn_affine_euc x' δ (closedBall 0 1))
            fun w hw ↦ hx'_in (mem_closedBall.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
              have := mem_closedBall_zero_iff.mp hw; nlinarith))).mul
            (continuous_id.inner continuous_const).continuousOn
        have hlim0 := tendsto_annulus_integral_eq_sphere hd hcont_φ
        -- Difference |⟪radialProj w - w, hdir⟫| = (1 - ‖w‖) * |⟪radialProj w, hdir⟫| → 0.
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim0 ⊢
        intro γ hγ
        obtain ⟨η1, hη1, h1⟩ := hlim0 (γ / 2) (by linarith)
        have hbound_c : 0 < M * ‖hdir‖ + 1 := by positivity
        refine ⟨min η1 (min (1 / 2) ((γ / 2) / (M * ‖hdir‖ + 1))),
          lt_min hη1 (lt_min (by norm_num) (by positivity)), fun a ha_lt ha_dist ↦ ?_⟩
        have ha0 : 0 < a := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt)] at ha_dist
          have := lt_of_lt_of_le (by linarith : 1 - a < min η1 (min (1 / 2) _))
            ((min_le_right _ _).trans (min_le_left _ _))
          linarith
        have h1a_lt : 1 - a < (γ / 2) / (M * ‖hdir‖ + 1) := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt)] at ha_dist
          exact lt_of_lt_of_le (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
        have h1ad_pos : 0 < 1 - a ^ d := sub_pos.mpr (pow_lt_one₀ ha0.le ha_lt (by omega))
        have hdist1 := h1 ha_lt (lt_of_lt_of_le ha_dist (min_le_left _ _))
        have hvol_ann : (volume (ball (0 : Euc d) 1 \ ball (0 : Euc d) a)).toReal =
            (1 - a ^ d) * V := by
          have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
          have : Nontrivial (Euc d) := inferInstance
          have hsub : ball (0 : Euc d) a ⊆ ball (0 : Euc d) 1 := ball_subset_ball ha_lt.le
          rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
            isBounded_ball.measure_lt_top.ne]
          have hba : volume (ball (0 : Euc d) a) =
              ENNReal.ofReal (a ^ d) * volume (ball (0 : Euc d) 1) := by
            have := Measure.addHaar_ball (volume : Measure (Euc d)) 0 ha0.le
            simp only [finrank_euclideanSpace_fin] at this
            rw [this, Measure.addHaar_ball (volume : Measure (Euc d)) 0 zero_le_one]
          rw [hba, ENNReal.toReal_sub_of_le (by
            calc ENNReal.ofReal (a ^ d) * volume (ball (0 : Euc d) 1)
                ≤ 1 * volume (ball (0 : Euc d) 1) := by
                  have h1 : ENNReal.ofReal (a ^ d) ≤ 1 :=
                    ENNReal.ofReal_le_one.mpr (pow_le_one₀ ha0.le ha_lt.le)
                  gcongr
              _ = volume (ball (0 : Euc d) 1) := one_mul _)
            (volume_unitBall_lt_top d).ne,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          ring
        have hdiff_le :
            |((1 - a ^ d) * V)⁻¹ *
                ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
                  f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume -
              ((1 - a ^ d) * V)⁻¹ *
                ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
                  f (x' + δ • w) * ⟪w, hdir⟫ ∂volume| ≤ γ / 2 := by
          have hrad_c : ContinuousOn (radialProj (d := d)) (closedBall 0 1 \ ball 0 a) := by
            change ContinuousOn (fun w : Euc d ↦ ‖w‖⁻¹ • w) (closedBall 0 1 \ ball 0 a)
            exact (continuous_norm.continuousOn.inv₀ fun w hw ↦ by
              have hwa : a ≤ ‖w‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hw.2)
              linarith).smul continuousOn_id
          have hcont_r : ContinuousOn (fun w : Euc d ↦ f (x' + δ • w) * ⟪radialProj w, hdir⟫)
              (closedBall 0 1 \ ball 0 a) :=
            (hf_cont.comp (continuousOn_affine_euc x' δ (closedBall 0 1 \ ball 0 a))
              fun w hw ↦ hx'_in (mem_closedBall.mpr (by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
                have := mem_closedBall_zero_iff.mp hw.1; nlinarith))).mul
              (hrad_c.inner continuousOn_const)
          have hi1 : IntegrableOn (fun w : Euc d ↦ f (x' + δ • w) * ⟪radialProj w, hdir⟫)
              (ball 0 1 \ ball 0 a) volume :=
            (hcont_r.integrableOn_compact ((isCompact_closedBall 0 1).diff isOpen_ball)).mono_set
              (Set.sdiff_subset_sdiff_left ball_subset_closedBall)
          have hi2 : IntegrableOn (fun w : Euc d ↦ f (x' + δ • w) * ⟪w, hdir⟫)
              (ball 0 1 \ ball 0 a) volume :=
            (hcont_φ.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
              (Set.sdiff_subset.trans ball_subset_closedBall)
          rw [← mul_sub, ← integral_sub hi1 hi2, abs_mul,
            abs_of_pos (inv_pos.mpr (mul_pos h1ad_pos hV_pos))]
          calc ((1 - a ^ d) * V)⁻¹ *
                |∫ w in ball 0 1 \ ball 0 a,
                  (f (x' + δ • w) * ⟪radialProj w, hdir⟫ - f (x' + δ • w) * ⟪w, hdir⟫) ∂volume|
              ≤ ((1 - a ^ d) * V)⁻¹ *
                ∫ w in ball 0 1 \ ball 0 a,
                  |f (x' + δ • w) * ⟪radialProj w - w, hdir⟫| ∂volume := by
                refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq ?_)
                  (by positivity)
                exact setIntegral_congr_fun
                  (measurableSet_ball.diff measurableSet_ball) fun w _ ↦ by
                  rw [← mul_sub, ← inner_sub_left]
            _ ≤ ((1 - a ^ d) * V)⁻¹ *
                ∫ (_w : Euc d) in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
                  ((1 - a) * (M * ‖hdir‖)) ∂volume := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine setIntegral_mono_on
                  ((hi1.sub hi2).abs.congr (ae_restrict_of_forall_mem
                    (measurableSet_ball.diff measurableSet_ball)
                    fun w _ ↦ by
                      change |f (x' + δ • w) * ⟪radialProj w, hdir⟫ -
                        f (x' + δ • w) * ⟪w, hdir⟫| = _
                      rw [← mul_sub, ← inner_sub_left]))
                  (integrableOn_const (C := (1 - a) * (M * ‖hdir‖))
                    (hs := (measure_mono (Set.sdiff_subset (s := ball (0 : Euc d) 1))
                      |>.trans_lt (volume_unitBall_lt_top d)).ne))
                  (measurableSet_ball.diff measurableSet_ball) fun w hw ↦ ?_
                have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
                have hwa : a ≤ ‖w‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hw.2)
                have hw0 : w ≠ 0 := by intro h0; simp [h0] at hwa; linarith
                rw [abs_mul]
                have hfm : |f (x' + δ • w)| ≤ M := hM _ (mem_closedBall.mpr (by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
                  nlinarith))
                have him : |⟪radialProj w - w, hdir⟫| ≤ (1 - a) * ‖hdir‖ :=
                  (abs_real_inner_le_norm _ _).trans (by
                    rw [norm_sub_rev, norm_sub_radialProj hw0 hw1.le]
                    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
                calc |f (x' + δ • w)| * |⟪radialProj w - w, hdir⟫|
                    ≤ M * ((1 - a) * ‖hdir‖) := mul_le_mul hfm him (abs_nonneg _) hM_nn
                  _ = (1 - a) * (M * ‖hdir‖) := by ring
            _ = (1 - a) * (M * ‖hdir‖) := by
                rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_ann]
                field_simp [h1ad_pos.ne', hV_pos.ne']
            _ ≤ (1 - a) * (M * ‖hdir‖ + 1) := by nlinarith [sub_pos.mpr ha_lt]
            _ ≤ γ / 2 := ((lt_div_iff₀ hbound_c).mp h1a_lt).le
        rw [Real.dist_eq] at hdist1 ⊢
        calc |((1 - a ^ d) * V)⁻¹ * _ - ∫ u, f (x' + δ • u) * ⟪u, hdir⟫ ∂(unifSphere d)|
            ≤ |((1 - a ^ d) * V)⁻¹ * _ - ((1 - a ^ d) * V)⁻¹ *
                  ∫ w in ball 0 1 \ ball 0 a, f (x' + δ • w) * ⟪w, hdir⟫ ∂volume| +
              |((1 - a ^ d) * V)⁻¹ *
                  ∫ w in ball 0 1 \ ball 0 a, f (x' + δ • w) * ⟪w, hdir⟫ ∂volume -
                ∫ u, f (x' + δ • u) * ⟪u, hdir⟫ ∂(unifSphere d)| := abs_sub_le _ _ _
          _ < γ / 2 + γ / 2 := by linarith
          _ = γ := by ring
      exact ((hcoeff_lim.mul_const δ⁻¹).mul hdirect).congr' (hprod_eq.mono fun a ha ↦ ha.symm)
    have hball_lim (z : Euc d) (hz : closedBall z δ ⊆ K) :
        Tendsto (fun a : ℝ ↦ V⁻¹ * ∫ v, radialCutoff a ‖v‖ * f (z + δ • v) ∂volume)
          (𝓝[<] 1) (𝓝 (smoothedLoss d f δ z)) := by
      obtain ⟨Mz, hMz⟩ := (isCompact_closedBall z δ).exists_bound_of_continuousOn (hf_cont.mono hz)
      have hrew : smoothedLoss d f δ z =
          V⁻¹ * ∫ v in ball (0 : Euc d) 1, f (z + δ • v) ∂volume := by
        simp [smoothedLoss, unifBall, integral_smul_measure, V, ENNReal.toReal_inv]
      rw [hrew]
      refine Tendsto.const_mul V⁻¹ ?_
      rw [← integral_indicator measurableSet_ball]
      refine tendsto_integral_filter_of_dominated_convergence
        ((ball (0 : Euc d) 1).indicator (fun _ ↦ max 0 Mz)) ?_ ?_
        ((integrableOn_const (C := max 0 Mz)
          (hs := (volume_unitBall_lt_top d).ne)).integrable_indicator measurableSet_ball) ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ⟨_, ha1⟩
        have hcut_cont : Continuous (fun v : Euc d ↦ radialCutoff a ‖v‖) :=
          continuous_const.max (continuous_const.min
            ((continuous_const.sub continuous_norm).div_const _))
        have hcf : ContinuousOn (fun v : Euc d ↦ f (z + δ • v)) (closedBall 0 1) :=
          hf_cont.comp (continuousOn_affine_euc z δ (closedBall 0 1))
            fun v hv ↦ hz (mem_closedBall.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
              have := mem_closedBall_zero_iff.mp hv; nlinarith))
        have hsupp : (fun v ↦ radialCutoff a ‖v‖ * f (z + δ • v)) =
            (closedBall (0 : Euc d) 1).indicator (fun v ↦ radialCutoff a ‖v‖ * f (z + δ • v)) := by
          ext v
          by_cases hv : v ∈ closedBall (0 : Euc d) 1
          · rw [indicator_of_mem hv]
          · rw [indicator_of_notMem hv]
            have : 1 < ‖v‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hv)
            simp [radialCutoff_eq_zero ha1 this.le]
        rw [hsupp]
        exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
          ((hcut_cont.continuousOn.mul hcf).aestronglyMeasurable isClosed_closedBall.measurableSet)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ⟨_, ha1⟩
        refine Eventually.of_forall fun v ↦ ?_
        by_cases hv : v ∈ ball (0 : Euc d) 1
        · rw [indicator_of_mem hv, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (radialCutoff_nonneg a ‖v‖)]
          have hp : z + δ • v ∈ closedBall z δ := mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := (mem_ball_zero_iff.mp hv).le; nlinarith)
          exact (mul_le_mul (radialCutoff_le_one a ‖v‖)
            (by simpa [Real.norm_eq_abs] using hMz _ hp) (abs_nonneg _) zero_le_one).trans
            (by linarith [le_max_right (0 : ℝ) Mz])
        · have : 1 ≤ ‖v‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hv)
          simp [indicator_of_notMem hv, radialCutoff_eq_zero ha1 this]
      · refine Eventually.of_forall fun v ↦ ?_
        by_cases hv : v ∈ ball (0 : Euc d) 1
        · rw [indicator_of_mem hv]
          have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hv1] with a ⟨hva, ha1⟩
          rw [radialCutoff_eq_one ha1 hva.le, one_mul]
        · have : 1 ≤ ‖v‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hv)
          rw [indicator_of_notMem hv]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ⟨_, ha1⟩
          rw [radialCutoff_eq_zero ha1 this, zero_mul]
    have hlim_lhs := (hball_lim x' ((closedBall_subset_closedBall (by linarith)).trans hx'_in)).sub
      (hball_lim y' hy'_in)
    have hineq_ev : ∀ᶠ a : ℝ in 𝓝[<] 1,
        (V⁻¹ * ∫ v, radialCutoff a ‖v‖ * f (x' + δ • v) ∂volume) -
          (V⁻¹ * ∫ v, radialCutoff a ‖v‖ * f (y' + δ • v) ∂volume) ≤
        -(V⁻¹ * ((1 / (δ * (1 - a))) *
          ∫ w in ball (0 : Euc d) 1 \ ball (0 : Euc d) a,
            f (x' + δ • w) * ⟪radialProj w, hdir⟫ ∂volume)) :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun a ha ↦ by
        have := mul_le_mul_of_nonneg_left (hcutoff_ineq a ha) (inv_nonneg.mpr hV_pos.le)
        linarith
    have hfin := le_of_tendsto_of_tendsto hlim_lhs hgrad_lim.neg hineq_ev
    have : -⟪smoothedGrad d f δ x', hdir⟫ = ⟪smoothedGrad d f δ x', x' - y'⟫ := by
      dsimp [hdir]; rw [← inner_neg_right, neg_sub]
    linarith
  -- Finally, approximate x, y ∈ (1 - δ/r) • K by s • x, s • y as s → 1⁻!
  have hs_ineq : ∀ s ∈ Ioo (0 : ℝ) 1,
      smoothedLoss d f δ (s • x) - smoothedLoss d f δ (s • y) ≤
        ⟪smoothedGrad d f δ (s • x), s • x - s • y⟫ := fun s ⟨hs0, hs1⟩ ↦
    hstrict (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hδr))
      (hball_in_K_strict hx hs0 hs1)
      ((closedBall_subset_closedBall (by nlinarith : δ ≤ δ + (1 - s) * (r - δ))).trans
        (hball_in_K_strict hy hs0 hs1))
  -- Take s → 1⁻ by continuity of smoothedLoss and smoothedGrad.
  have hloss_cont (z : Euc d) (hz : z ∈ (1 - δ / r) • K) :
      Tendsto (fun s : ℝ ↦ smoothedLoss d f δ (s • z)) (𝓝[<] 1) (𝓝 (smoothedLoss d f δ z)) := by
    have hK0 : 0 ∈ K := hK_ball (mem_closedBall_self hr.le)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, closedBall (s • z) δ ⊆ K := fun s ⟨hs0, hs1⟩ ↦ by
      intro p hp
      have hdecomp : p = (1 - s) • (p - s • z) + s • (z + (p - s • z)) := by
        rw [smul_add, sub_smul, one_smul]; abel
      rw [hdecomp]
      exact hK_conv
        (hK_ball (mem_closedBall_zero_iff.mpr ((by
          simpa [mem_closedBall, dist_eq_norm] using hp : ‖p - s • z‖ ≤ δ).trans hδr.le)))
        (hball_in_K hz (mem_closedBall.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left]
          simpa [mem_closedBall, dist_eq_norm] using hp)))
        (by linarith) hs0 (by ring)
    have hc_img : IsCompact ((fun p : ℝ × Euc d ↦ p.1 • z + δ • p.2) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Euc d) 1)) :=
      (isCompact_Icc.prod (isCompact_closedBall 0 1)).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.const_smul δ))
    have himg_sub : (fun p : ℝ × Euc d ↦ p.1 • z + δ • p.2) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Euc d) 1) ⊆ K := by
      rintro _ ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
      refine hseg s hs (mem_closedBall.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
      have := mem_closedBall_zero_iff.mp hv; nlinarith
    obtain ⟨M, hM⟩ := hc_img.exists_bound_of_continuousOn (hf_cont.mono himg_sub)
    have hball_ae : ∀ᵐ v ∂(unifBall d), v ∈ closedBall (0 : Euc d) 1 := by
      have h1 : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := by
        rw [ae_iff, unifBall]
        simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
        rw [show {a : Euc d | a ∉ ball (0 : Euc d) 1} ∩ ball (0 : Euc d) 1 = ∅ by ext x; simp,
          measure_empty, mul_zero]
      filter_upwards [h1] with v hv; exact ball_subset_closedBall hv
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
      have hcs : ContinuousOn (fun v : Euc d ↦ f (s • z + δ • v)) (closedBall 0 1) :=
        hf_cont.comp (continuousOn_affine_euc (s • z) δ (closedBall 0 1))
          fun v hv ↦ hseg s ⟨hs0.le, hs1.le⟩ (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := mem_closedBall_zero_iff.mp hv; nlinarith))
      have h := hcs.aestronglyMeasurable (μ := unifBall d) isClosed_closedBall.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem hball_ae] at h
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
      filter_upwards [hball_ae] with v hv
      exact hM _ ⟨(s, v), ⟨⟨hs0.le, hs1.le⟩, hv⟩, rfl⟩
    · filter_upwards [hball_ae] with v hv
      have hcw := hf_cont.continuousWithinAt
        (himg_sub ⟨(1, v), ⟨⟨zero_le_one, le_rfl⟩, hv⟩, rfl⟩)
      simp only [one_smul] at hcw
      have hlim_arg : Tendsto (fun s : ℝ ↦ s • z + δ • v) (𝓝[<] 1) (𝓝[K] (z + δ • v)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.smul continuous_const).add continuous_const).tendsto 1
            |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
          (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s ⟨hs0, hs1⟩ ↦
            himg_sub ⟨(s, v), ⟨⟨hs0.le, hs1.le⟩, hv⟩, rfl⟩)
      exact hcw.tendsto.comp hlim_arg
  have hgrad_cont :
      Tendsto (fun s : ℝ ↦ ⟪smoothedGrad d f δ (s • x), s • x - s • y⟫)
        (𝓝[<] 1) (𝓝 ⟪smoothedGrad d f δ x, x - y⟫) := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, closedBall (s • x) δ ⊆ K := fun s ⟨hs0, hs1⟩ ↦ by
      intro p hp
      have hdecomp : p = (1 - s) • (p - s • x) + s • (x + (p - s • x)) := by
        rw [smul_add, sub_smul, one_smul]; abel
      rw [hdecomp]
      exact hK_conv
        (hK_ball (mem_closedBall_zero_iff.mpr ((by
          simpa [mem_closedBall, dist_eq_norm] using hp : ‖p - s • x‖ ≤ δ).trans hδr.le)))
        (hball_in_K hx (mem_closedBall.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left]
          simpa [mem_closedBall, dist_eq_norm] using hp)))
        (by linarith) hs0 (by ring)
    have hc_img : IsCompact ((fun p : ℝ × Euc d ↦ p.1 • x + δ • p.2) ''
        (Icc (0 : ℝ) 1 ×ˢ sphere (0 : Euc d) 1)) :=
      (isCompact_Icc.prod (isCompact_sphere 0 1)).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.const_smul δ))
    have himg_sub : (fun p : ℝ × Euc d ↦ p.1 • x + δ • p.2) ''
        (Icc (0 : ℝ) 1 ×ˢ sphere (0 : Euc d) 1) ⊆ K := by
      rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      refine hseg s hs (mem_closedBall.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le,
        mem_sphere_zero_iff_norm.mp hu, mul_one]
    obtain ⟨M, hM⟩ := hc_img.exists_bound_of_continuousOn (hf_cont.mono himg_sub)
    have hgv : Tendsto (fun s : ℝ ↦ smoothedGrad d f δ (s • x)) (𝓝[<] 1)
        (𝓝 (smoothedGrad d f δ x)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ ((d : ℝ) / δ) * M) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
        have hcs : ContinuousOn (fun u : Euc d ↦ onePointEst d f δ (s • x) u) (sphere 0 1) := by
          unfold onePointEst
          exact ((hf_cont.comp (continuousOn_affine_euc (s • x) δ (sphere 0 1))
            fun u hu ↦ himg_sub ⟨(s, u), ⟨⟨hs0.le, hs1.le⟩, hu⟩, rfl⟩).smul
            continuousOn_id).const_smul ((d : ℝ) / δ)
        have hmem_sph : ∀ᵐ u ∂(unifSphere d), u ∈ sphere (0 : Euc d) 1 := by
          filter_upwards [ae_norm_eq_one_unifSphere hd] with u hu
          exact mem_sphere_zero_iff_norm.mpr hu
        have h := hcs.aestronglyMeasurable (μ := unifSphere d) isClosed_sphere.measurableSet
        rwa [Measure.restrict_eq_self_of_ae_mem hmem_sph] at h
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s ⟨hs0, hs1⟩
        filter_upwards [ae_norm_eq_one_unifSphere hd] with u hu
        unfold onePointEst
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
        exact mul_le_mul_of_nonneg_left
          (hM _ ⟨(s, u), ⟨⟨hs0.le, hs1.le⟩, mem_sphere_zero_iff_norm.mpr hu⟩, rfl⟩)
          (by positivity)
      · filter_upwards [ae_norm_eq_one_unifSphere hd] with u hu
        have hcw := hf_cont.continuousWithinAt
          (himg_sub ⟨(1, u), ⟨⟨zero_le_one, le_rfl⟩, mem_sphere_zero_iff_norm.mpr hu⟩, rfl⟩)
        simp only [one_smul] at hcw
        have hlim_arg : Tendsto (fun s : ℝ ↦ s • x + δ • u) (𝓝[<] 1) (𝓝[K] (x + δ • u)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.smul continuous_const).add continuous_const).tendsto 1
              |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
            (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s ⟨hs0, hs1⟩ ↦
              himg_sub ⟨(s, u), ⟨⟨hs0.le, hs1.le⟩, mem_sphere_zero_iff_norm.mpr hu⟩, rfl⟩)
        exact ((hcw.tendsto.comp hlim_arg).smul_const u).const_smul ((d : ℝ) / δ)
    have hdiff : Tendsto (fun s : ℝ ↦ s • x - s • y) (𝓝[<] 1) (𝓝 (x - y)) :=
      (((continuous_id.smul continuous_const).sub (continuous_id.smul continuous_const)).tendsto 1
        |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
    exact hgv.inner hdiff
  exact le_of_tendsto_of_tendsto ((hloss_cont x hx).sub (hloss_cont y hy)) hgrad_cont
    (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hs_ineq)


end SphericalSmoothing

attribute [nolint provenance taxonomy]
  measurable_radialProj norm_radialProj norm_sub_radialProj radialProj_neg radialProj_smul_pos
  volume_unitBall_pos volume_unitBall_lt_top
  instIsProbabilityMeasureUnifBall instIsProbabilityMeasureUnifSphere
  volume_singleton_zero_eq_zero ae_norm_eq_one_unifSphere unifBall_map_neg unifSphere_map_neg
  two_point_mean_eq_one_point_mean
  radialCutoff_nonneg radialCutoff_le_one radialCutoff_eq_zero radialCutoff_eq_one
  radialCutoff_lipschitz fkm_smoothed_subgradient_le

end OptimizationDynamics.OnlineLearning
