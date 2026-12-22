/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import OptimizationDynamics.Foundations.Analysis.Calculus.HilbertRademacher
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.Analysis.LocallyConvex.WeakDualSeparation
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Group.Measure
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph

/-!
# Clarke generalized Jacobians, nonsmooth vector chains, and inverse functions (`2.12`)

Extends the scalar Clarke generalized gradient (`Clarke`, `ClarkeCalculus`, `ClarkeChain`) to
vector-valued locally Lipschitz maps `G : E → F`:

* **`clarkePlenaryJacobian`**: scalarized plenary generalized Jacobian on arbitrary real normed
  spaces `E`, `F`.
* **`limitingJacobians` and `clarkeJacobian`**: Clarke's Rademacher generalized Jacobian
  `closure (convexHull ℝ (limitingJacobians G x))` in finite dimensions (`[FiniteDimensional ℝ E]`,
  `[FiniteDimensional ℝ F]`), with proved nonemptiness, compactness, convexity, upper
  hemicontinuity (`upperHemicontinuousAt_clarkeJacobian`), and strict Fréchet singleton collapse.
* **`clarkeJacobian_scalarization_eq`** (`[clarke1990]`):
  `clarkeSubdiff (η ∘ G) x = (η.comp ·) '' clarkeJacobian G x` for every `η : StrongDual ℝ F`,
  proved via Rademacher's theorem, Fubini-translation perturbation, and Lipschitz interval
  integration.
* **`clarkeSubdiff_comp_clarkeJacobian`** (`[clarke1990]`): nonsmooth vector-inner Clarke chain
  rule `clarkeSubdiff (f ∘ G) x ⊆ convexHull ℝ {ζ.comp A | ...}`.
* **`clarke_inverse_function`** (`[clarke1990]`): Clarke's inverse function theorem for locally
  Lipschitz maps `G : E → E` whose generalized Jacobian at `x₀` consists of bijective linear
  maps, constructing a local Lipschitz inverse on a neighborhood of `G x₀`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace OptimizationDynamics.VariationalAnalysis

section LocalLipschitzMaps

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Pointwise local `K`-Lipschitz continuity for vector-valued maps `G : E → F`. -/
def IsLocallyLipschitzMapWithAt (K : ℝ) (G : E → F) (x : E) : Prop :=
  0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U, ‖G u - G v‖ ≤ K * ‖u - v‖

/-- Pointwise local Lipschitz continuity for vector-valued maps `G : E → F`. -/
def IsLocallyLipschitzMapAt (G : E → F) (x : E) : Prop :=
  ∃ K : ℝ, IsLocallyLipschitzMapWithAt K G x

theorem IsLocallyLipschitzMapWithAt.isLocallyLipschitzMapAt {K : ℝ} {G : E → F} {x : E}
    (hG : IsLocallyLipschitzMapWithAt K G x) : IsLocallyLipschitzMapAt G x :=
  ⟨K, hG⟩

theorem IsLocallyLipschitzMapWithAt.nonneg {K : ℝ} {G : E → F} {x : E}
    (hG : IsLocallyLipschitzMapWithAt K G x) : 0 ≤ K :=
  hG.1

theorem IsLocallyLipschitzMapWithAt.continuousAt {K : ℝ} {G : E → F} {x : E}
    (hG : IsLocallyLipschitzMapWithAt K G x) : ContinuousAt G x := by
  rcases hG with ⟨hK, U, hU, hlip⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min δ (ε / (K + 1)), lt_min hδ (by positivity), fun {u} hu ↦ ?_⟩
  have huU : u ∈ U := hball (hu.trans_le (min_le_left _ _))
  have hxU : x ∈ U := hball (Metric.mem_ball_self hδ)
  have hle := hlip u huU x hxU
  rw [dist_eq_norm] at hu ⊢
  have hu_lt : ‖u - x‖ < ε / (K + 1) := hu.trans_le (min_le_right _ _)
  by_cases hK0 : K = 0
  · subst hK0
    calc ‖G u - G x‖ ≤ 0 * ‖u - x‖ := hle
      _ = 0 := zero_mul _
      _ < ε := hε
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    calc ‖G u - G x‖ ≤ K * ‖u - x‖ := hle
      _ < K * (ε / (K + 1)) := mul_lt_mul_of_pos_left hu_lt hK_pos
      _ ≤ (K + 1) * (ε / (K + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem IsLocallyLipschitzMapWithAt.comp_continuousLinearMap {K : ℝ} {G : E → F} {x : E}
    (hG : IsLocallyLipschitzMapWithAt K G x) (η : StrongDual ℝ F) :
    IsLocallyLipschitzWithAt (‖η‖ * K) (fun u ↦ η (G u)) x := by
  rcases hG with ⟨hK, U, hU, hlip⟩
  rw [isLocallyLipschitzWithAt_iff]
  refine ⟨mul_nonneg (norm_nonneg η) hK, U, hU, fun u hu v hv ↦ ?_⟩
  calc |η (G u) - η (G v)| = ‖η (G u - G v)‖ := by rw [← map_sub, Real.norm_eq_abs]
    _ ≤ ‖η‖ * ‖G u - G v‖ := η.le_opNorm _
    _ ≤ ‖η‖ * (K * ‖u - v‖) := mul_le_mul_of_nonneg_left (hlip u hu v hv) (norm_nonneg η)
    _ = (‖η‖ * K) * ‖u - v‖ := by ring

/-- Scalarized plenary generalized Jacobian `∂_C^P G(x)` on arbitrary real seminormed spaces:
continuous linear maps `A : E →L[ℝ] F` satisfying `η ∘ A ∈ ∂_C (η ∘ G)(x)` for all
`η ∈ F^*`. -/
def clarkePlenaryJacobian (G : E → F) (x : E) : Set (E →L[ℝ] F) :=
  {A : E →L[ℝ] F | ∀ η : StrongDual ℝ F, η.comp A ∈ clarkeSubdiff (fun u ↦ η (G u)) x}

theorem convex_clarkePlenaryJacobian (G : E → F) (x : E) :
    Convex ℝ (clarkePlenaryJacobian G x) := by
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab η
  have hconv := convex_clarkeSubdiff (fun u ↦ η (G u)) x (hA₁ η) (hA₂ η) ha hb hab
  have heq : η.comp (a • A₁ + b • A₂) = a • (η.comp A₁) + b • (η.comp A₂) := by
    ext v
    simp
  rwa [heq]

theorem isClosed_clarkePlenaryJacobian (G : E → F) (x : E) :
    IsClosed (clarkePlenaryJacobian G x) := by
  have heq : clarkePlenaryJacobian G x =
      ⋂ η : StrongDual ℝ F,
        (fun A : E →L[ℝ] F ↦ η.comp A) ⁻¹' clarkeSubdiff (fun u ↦ η (G u)) x := by
    ext A; simp [clarkePlenaryJacobian]
  rw [heq]
  refine isClosed_iInter fun η ↦ ?_
  have hcl : IsClosed (clarkeSubdiff (fun u ↦ η (G u)) x) := by
    have hsub_eq : clarkeSubdiff (fun u ↦ η (G u)) x =
        ⋂ v : E, {ξ : E →L[ℝ] ℝ | (ξ v : EReal) ≤ clarkeDirDeriv (fun u ↦ η (G u)) x v} := by
      ext ξ
      simp [clarkeSubdiff_def]
    rw [hsub_eq]
    refine isClosed_iInter fun v ↦ ?_
    exact isClosed_le
      (continuous_coe_real_ereal.comp (ContinuousLinearMap.apply ℝ ℝ v).continuous)
      continuous_const
  exact hcl.preimage ((ContinuousLinearMap.compL ℝ E F ℝ) η).continuous

theorem clarkePlenaryJacobian_eq_singleton_of_hasStrictFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {DG : E →L[ℝ] F} {x : E} (hG : HasStrictFDerivAt G DG x) :
    clarkePlenaryJacobian G x = {DG} := by
  apply Subset.antisymm
  · intro A hA
    rw [mem_singleton_iff]
    ext v
    by_contra hne
    have hsub : A v - DG v ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨η, hη⟩ := exists_dual_vector ℝ (A v - DG v) (norm_ne_zero_iff.mpr hsub)
    have hη_comp : HasStrictFDerivAt (fun u ↦ η (G u)) (η.comp DG) x :=
      η.hasStrictFDerivAt.comp x hG
    have hcl_eq := HasStrictFDerivAt.clarkeSubdiff_eq_singleton hη_comp
    have hmem := hA η
    rw [hcl_eq, mem_singleton_iff] at hmem
    have hv := congrArg (fun ξ : StrongDual ℝ E ↦ ξ v) hmem
    change η (A v) = η (DG v) at hv
    have h0 : η (A v - DG v) = 0 := by rw [map_sub, hv, sub_self]
    rw [hη.2] at h0
    exact (norm_ne_zero_iff.mpr hsub) h0
  · intro A hA
    rw [mem_singleton_iff] at hA
    rw [hA]
    intro η
    have hη_comp : HasStrictFDerivAt (fun u ↦ η (G u)) (η.comp DG) x :=
      η.hasStrictFDerivAt.comp x hG
    rw [HasStrictFDerivAt.clarkeSubdiff_eq_singleton hη_comp, mem_singleton_iff]

end LocalLipschitzMaps

section FiniteDimClarkeJacobian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Limiting Jacobians at `x`: limits of `fderiv ℝ G (u n)` along sequences `u n → x` of
differentiability points of `G`. -/
def limitingJacobians (G : E → F) (x : E) : Set (E →L[ℝ] F) :=
  {A : E →L[ℝ] F | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
    (∀ n, DifferentiableAt ℝ G (u n)) ∧ Tendsto (fun n ↦ fderiv ℝ G (u n)) atTop (𝓝 A)}

/-- **Clarke's generalized Jacobian** `∂_C G(x)` in finite dimensions `[clarke1990]`:
`closure (convexHull ℝ (limitingJacobians G x))`. Under local Lipschitz continuity,
`limitingJacobians G x` is nonempty and compact, so the convex hull is already compact. -/
def clarkeJacobian (G : E → F) (x : E) : Set (E →L[ℝ] F) :=
  closure (convexHull ℝ (limitingJacobians G x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma IsLocallyLipschitzMapWithAt.fderiv_norm_le {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, DifferentiableAt ℝ G x → ‖fderiv ℝ G x‖ ≤ K := by
  rcases hG with ⟨hK, U, hU, hlip⟩
  refine ⟨interior U, interior_mem_nhds.mpr hU, fun x hxU hdiff ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hx_mem : x ∈ interior U := hxU
  have hnhds : (fun t : ℝ ↦ x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hx_mem)
  have hhas : HasDerivAt (fun t : ℝ ↦ G (x + t • v)) ((fderiv ℝ G x) v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) ((1 : ℝ) • v) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h1' : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by simpa using h1
    have hdiff0 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff0.comp_hasDerivAt 0 h1'
  have ht_lim : Tendsto (fun t : ℝ ↦ ‖(t⁻¹) • (G (x + t • v) - G x)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖(fderiv ℝ G x) v‖) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hhas
    have h1 : Tendsto (fun t : ℝ ↦ slope (fun s ↦ G (x + s • v)) 0 t) (𝓝[>] (0 : ℝ))
        (𝓝 ((fderiv ℝ G x) v)) :=
      hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hnorm := h1.norm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp [slope_def_module]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖(t⁻¹) • (G (x + t • v) - G x)‖ ≤ K * ‖v‖ := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t htU htpos
    change 0 < t at htpos
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    have hxU' : x ∈ U := interior_subset hx_mem
    have hlip_t := hlip (x + t • v) htU x hxU'
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le] at hlip_t
    calc t⁻¹ * ‖G (x + t • v) - G x‖ ≤ t⁻¹ * (K * (t * ‖v‖)) := by gcongr
      _ = K * ‖v‖ := by field_simp [htpos.ne']
  exact le_of_tendsto ht_lim hbound

private lemma IsLocallyLipschitzMapWithAt.ae_differentiableAt_ball {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) :
    ∃ R > 0, LipschitzOnWith ⟨K, hG.1⟩ G (Metric.ball x₀ R) ∧
      ∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure],
        ∀ᵐ x ∂μ, x ∈ Metric.ball x₀ R → DifferentiableAt ℝ G x := by
  rcases hG with ⟨hK, U, hU, hlip⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hLip : LipschitzOnWith ⟨K, hK⟩ G (Metric.ball x₀ R) := by
    intro u hu v hv
    have hnorm := hlip u (hR_sub hu) v (hR_sub hv)
    simpa only [edist_dist, dist_eq_norm] using
      (ENNReal.ofReal_le_ofReal hnorm).trans_eq
        (by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_eq_coe_nnreal hK]; rfl)
  refine ⟨R, hR_pos, hLip, fun {_} {_} μ _ ↦ ?_⟩
  filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxball
  exact (hx hxball).differentiableAt (Metric.isOpen_ball.mem_nhds hxball)

theorem IsLocallyLipschitzMapWithAt.nonempty_limitingJacobians {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) : (limitingJacobians G x₀).Nonempty := by
  obtain ⟨R, hR_pos, _, hae⟩ := hG.ae_differentiableAt_ball
  obtain ⟨U, hU, hderiv_le⟩ := hG.fderiv_norm_le
  obtain ⟨R', hR'_pos, hR'_sub⟩ := Metric.mem_nhds_iff.mp hU
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  have hdiff_pt : ∀ n : ℕ, ∃ u : E,
      u ∈ Metric.ball x₀ (min R (min R' (1 / ((n : ℝ) + 1)))) ∧ DifferentiableAt ℝ G u := by
    intro n
    let r_n : ℝ := min R (min R' (1 / ((n : ℝ) + 1)))
    have hr_n_pos : 0 < r_n := lt_min hR_pos (lt_min hR'_pos (by positivity))
    have hpos_m : 0 < μ (Metric.ball x₀ r_n) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr_n_pos)
    have h_ae := hae μ
    by_contra hnone
    push Not at hnone
    have hsub : Metric.ball x₀ r_n ⊆ {x | ¬(x ∈ Metric.ball x₀ R → DifferentiableAt ℝ G x)} :=
      fun x hx h ↦ hnone x hx (h ((Metric.ball_subset_ball (min_le_left _ _)) hx))
    have h0 : μ (Metric.ball x₀ r_n) = 0 :=
      measure_mono_null hsub (ae_iff.mp h_ae)
    exact hpos_m.ne' h0
  choose u hu_ball hu_diff using hdiff_pt
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hu_ball n
    rw [Metric.mem_ball] at h1
    calc dist (u n) x₀ < min R (min R' (1 / ((n : ℝ) + 1))) := h1
      _ ≤ 1 / ((n : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hf_bdd : ∀ n : ℕ, fderiv ℝ G (u n) ∈ Metric.closedBall (0 : E →L[ℝ] F) K := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have huR' : u n ∈ Metric.ball x₀ R' :=
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))) (hu_ball n)
    exact hderiv_le (u n) (hR'_sub huR') (hu_diff n)
  have hcpt : IsCompact (Metric.closedBall (0 : E →L[ℝ] F) K) := isCompact_closedBall 0 K
  obtain ⟨A, _, φ, hφ_mono, hφ_lim⟩ := hcpt.tendsto_subseq hf_bdd
  exact ⟨A, fun n ↦ u (φ n), hu_lim.comp hφ_mono.tendsto_atTop, fun n ↦ hu_diff (φ n), hφ_lim⟩

theorem IsLocallyLipschitzMapWithAt.isCompact_limitingJacobians {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) : IsCompact (limitingJacobians G x₀) := by
  obtain ⟨U, hU, hderiv_le⟩ := hG.fderiv_norm_le
  have hsub : limitingJacobians G x₀ ⊆ Metric.closedBall (0 : E →L[ℝ] F) K := by
    rintro A ⟨u, hu_lim, hu_diff, hu_fderiv⟩
    have hev : ∀ᶠ n in atTop, fderiv ℝ G (u n) ∈ Metric.closedBall (0 : E →L[ℝ] F) K := by
      filter_upwards [hu_lim.eventually hU] with n hn
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hderiv_le (u n) hn (hu_diff n)
    exact Metric.isClosed_closedBall.mem_of_tendsto hu_fderiv hev
  refine (isCompact_closedBall (0 : E →L[ℝ] F) K).of_isClosed_subset ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro A_seq A hA_mem hA_lim
  have hdiag : ∀ n : ℕ, ∃ (u : E) (hdiff : DifferentiableAt ℝ G u),
      dist u x₀ < 1 / ((n : ℝ) + 1) ∧ dist (fderiv ℝ G u) A < 1 / ((n : ℝ) + 1) +
        dist (A_seq n) A := by
    intro n
    rcases hA_mem n with ⟨u_n, hu_lim, hu_diff, hu_fderiv⟩
    have hboth := (Metric.tendsto_atTop.mp hu_lim) (1 / ((n : ℝ) + 1)) (by positivity)
    have hf := (Metric.tendsto_atTop.mp hu_fderiv) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hboth
    obtain ⟨N₂, hN₂⟩ := hf
    let N := max N₁ N₂
    refine ⟨u_n N, hu_diff N, hN₁ N (le_max_left _ _), ?_⟩
    have hN2 := hN₂ N (le_max_right N₁ N₂)
    calc dist (fderiv ℝ G (u_n N)) A
        ≤ dist (fderiv ℝ G (u_n N)) (A_seq n) + dist (A_seq n) A := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + dist (A_seq n) A := by linarith
  choose u hu_diff hu_dist hf_dist using hdiag
  refine ⟨u, ?_, hu_diff, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hu_dist n).trans_le ?_⟩
    calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ ≤ ε := hN.le
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hA_lim) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
        have : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
        gcongr
      exact hle.trans_lt hN₁
    have h2 : dist (A_seq n) A < ε / 2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    exact (hf_dist n).trans (by linarith)

theorem IsLocallyLipschitzMapWithAt.clarkeJacobian_eq_convexHull_limitingJacobians {K : ℝ}
    {G : E → F} {x₀ : E} (hG : IsLocallyLipschitzMapWithAt K G x₀) :
    clarkeJacobian G x₀ = convexHull ℝ (limitingJacobians G x₀) := by
  rw [clarkeJacobian, hG.isCompact_limitingJacobians.convexHull_real.isClosed.closure_eq]

theorem IsLocallyLipschitzMapWithAt.isCompact_clarkeJacobian {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) : IsCompact (clarkeJacobian G x₀) := by
  rw [hG.clarkeJacobian_eq_convexHull_limitingJacobians]
  exact hG.isCompact_limitingJacobians.convexHull_real

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem convex_clarkeJacobian (G : E → F) (x₀ : E) : Convex ℝ (clarkeJacobian G x₀) :=
  (convex_convexHull ℝ (limitingJacobians G x₀)).closure

theorem IsLocallyLipschitzMapWithAt.nonempty_clarkeJacobian {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) : (clarkeJacobian G x₀).Nonempty := by
  rw [hG.clarkeJacobian_eq_convexHull_limitingJacobians]
  exact (convexHull_nonempty_iff).mpr hG.nonempty_limitingJacobians

theorem IsLocallyLipschitzMapWithAt.norm_le_of_mem_clarkeJacobian {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) {A : E →L[ℝ] F} (hA : A ∈ clarkeJacobian G x₀) :
    ‖A‖ ≤ K := by
  obtain ⟨U, hU, hderiv_le⟩ := hG.fderiv_norm_le
  have hlim_sub : limitingJacobians G x₀ ⊆ Metric.closedBall (0 : E →L[ℝ] F) K := by
    rintro B ⟨u, hu_lim, hu_diff, hu_fd⟩
    have hev : ∀ᶠ n in atTop, fderiv ℝ G (u n) ∈ Metric.closedBall (0 : E →L[ℝ] F) K := by
      filter_upwards [hu_lim.eventually hU] with n hn
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hderiv_le (u n) hn (hu_diff n)
    exact Metric.isClosed_closedBall.mem_of_tendsto hu_fd hev
  have hconv_sub : clarkeJacobian G x₀ ⊆ Metric.closedBall (0 : E →L[ℝ] F) K := by
    rw [hG.clarkeJacobian_eq_convexHull_limitingJacobians]
    exact convexHull_min hlim_sub (convex_closedBall 0 K)
  simpa [Metric.mem_closedBall, dist_zero_right] using hconv_sub hA

theorem clarkeJacobian_eq_singleton_of_hasStrictFDerivAt {G : E → F} {DG : E →L[ℝ] F} {x₀ : E}
    (hG : HasStrictFDerivAt G DG x₀) : clarkeJacobian G x₀ = {DG} := by
  have hlip : IsLocallyLipschitzMapWithAt (‖DG‖ + 1) G x₀ := by
    have h1 := hG.isLittleO.bound (zero_lt_one' ℝ)
    rw [Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ_pos, hδ⟩ := h1
    refine ⟨by positivity, Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ_pos, fun u hu v hv ↦ ?_⟩
    have hspec := hδ (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hu, hv⟩ : dist (u, v) (x₀, x₀) < δ)
    change ‖G u - G v - DG (u - v)‖ ≤ 1 * ‖u - v‖ at hspec
    calc ‖G u - G v‖ = ‖(G u - G v - DG (u - v)) + DG (u - v)‖ := by abel_nf
      _ ≤ ‖G u - G v - DG (u - v)‖ + ‖DG (u - v)‖ := norm_add_le _ _
      _ ≤ 1 * ‖u - v‖ + ‖DG‖ * ‖u - v‖ := add_le_add hspec (DG.le_opNorm _)
      _ = (‖DG‖ + 1) * ‖u - v‖ := by ring
  have hlim_sub : limitingJacobians G x₀ ⊆ {DG} := by
    rintro A ⟨u, hu_lim, hu_diff, hu_fd⟩
    rw [mem_singleton_iff]
    have hf_lim : Tendsto (fun n ↦ fderiv ℝ G (u n)) atTop (𝓝 DG) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 := hG.isLittleO.bound (half_pos hε)
      rw [Metric.eventually_nhds_iff] at h1
      obtain ⟨δ, hδ_pos, hδ⟩ := h1
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_lim) (δ / 2) (half_pos hδ_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hun_ball : dist (u n) x₀ < δ / 2 := hN n hn
      rw [dist_eq_norm]
      refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_).trans_lt
        (half_lt_self hε)
      by_cases hv : v = 0
      · simp [hv]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hhas : HasDerivAt (fun t : ℝ ↦ G (u n + t • v)) ((fderiv ℝ G (u n)) v) 0 := by
        have h1' : HasDerivAt (fun t : ℝ ↦ u n + t • v) ((1 : ℝ) • v) 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (u n)
        have h1'' : HasDerivAt (fun t : ℝ ↦ u n + t • v) v 0 := by simpa using h1'
        have hdiff0 : HasFDerivAt G (fderiv ℝ G (u n)) (u n + (0 : ℝ) • v) := by
          simpa using (hu_diff n).hasFDerivAt
        exact hdiff0.comp_hasDerivAt 0 h1''
      have hslope : Tendsto (fun t : ℝ ↦ ‖(t⁻¹) • (G (u n + t • v) - G (u n)) - DG v‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖(fderiv ℝ G (u n) - DG) v‖) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
        have hs' := (hs.sub (tendsto_const_nhds (x := DG v))).norm
        refine hs'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        simp [slope_def_module]
      have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ‖(t⁻¹) • (G (u n + t • v) - G (u n)) - DG v‖ ≤ (ε / 2) * ‖v‖ := by
        have ht_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * ‖v‖ < δ / 2 := by
          have hlim : Tendsto (fun t : ℝ ↦ t * ‖v‖) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ‖v‖)) :=
            (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          rw [zero_mul] at hlim
          exact hlim.eventually (Iio_mem_nhds (half_pos hδ_pos))
        filter_upwards [ht_small, self_mem_nhdsWithin] with t htδ htpos
        change 0 < t at htpos
        have hu_t : dist (u n + t • v) x₀ < δ := by
          calc dist (u n + t • v) x₀
              ≤ dist (u n + t • v) (u n) + dist (u n) x₀ := dist_triangle _ _ _
            _ < δ / 2 + δ / 2 := by
                refine add_lt_add (lt_of_le_of_lt ?_ htδ) hun_ball
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
            _ = δ := add_halves δ
        have hspec := hδ (by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hu_t, hun_ball.trans (half_lt_self hδ_pos)⟩ :
          dist (u n + t • v, u n) (x₀, x₀) < δ)
        change ‖G (u n + t • v) - G (u n) - DG (u n + t • v - u n)‖ ≤
          (ε / 2) * ‖u n + t • v - u n‖ at hspec
        rw [add_sub_cancel_left, DG.map_smul, norm_smul, Real.norm_of_nonneg htpos.le] at hspec
        have hrewrite : (t⁻¹) • (G (u n + t • v) - G (u n)) - DG v =
            (t⁻¹) • (G (u n + t • v) - G (u n) - t • DG v) := by
          calc (t⁻¹) • (G (u n + t • v) - G (u n)) - DG v
              = (t⁻¹) • (G (u n + t • v) - G (u n)) - (t⁻¹) • (t • DG v) := by
                  rw [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
            _ = (t⁻¹) • (G (u n + t • v) - G (u n) - t • DG v) := by
                  simp only [smul_sub]
        rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
        calc t⁻¹ * ‖G (u n + t • v) - G (u n) - t • DG v‖
            ≤ t⁻¹ * ((ε / 2) * (t * ‖v‖)) := by gcongr
          _ = (ε / 2) * ‖v‖ := by field_simp [htpos.ne']
      exact le_of_tendsto hslope hbound
    exact tendsto_nhds_unique hu_fd hf_lim
  apply Subset.antisymm
  · rw [hlip.clarkeJacobian_eq_convexHull_limitingJacobians]
    exact convexHull_min hlim_sub (convex_singleton DG)
  · obtain ⟨A, hA⟩ := hlip.nonempty_limitingJacobians
    have heq := hlim_sub hA
    rw [mem_singleton_iff] at heq
    rw [heq] at hA
    exact singleton_subset_iff.mpr (subset_closure (subset_convexHull ℝ _ hA))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Every element `A` of the finite-dimensional Clarke Jacobian `clarkeJacobian G x` belongs to
the plenary Jacobian `clarkePlenaryJacobian G x`, i.e., `η.comp A ∈ clarkeSubdiff (η ∘ G) x` for
all `η : StrongDual ℝ F`. -/
theorem clarkeJacobian_subset_clarkePlenaryJacobian (G : E → F) (x₀ : E) :
    clarkeJacobian G x₀ ⊆ clarkePlenaryJacobian G x₀ := by
  have hlim_sub : limitingJacobians G x₀ ⊆ clarkePlenaryJacobian G x₀ := by
    rintro A ⟨u, hu_lim, hu_diff, hu_fd⟩ η
    rw [clarkeSubdiff_def]
    intro v
    have hdir : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧
        |(η (G (u n + t • v)) - η (G (u n))) / t - η ((fderiv ℝ G (u n)) v)| <
          1 / ((n : ℝ) + 1) := by
      intro n
      have hderiv : HasDerivAt (fun t : ℝ ↦ η (G (u n + t • v))) (η ((fderiv ℝ G (u n)) v)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ u n + t • v) ((1 : ℝ) • v) 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (u n)
        have h1' : HasDerivAt (fun t : ℝ ↦ u n + t • v) v 0 := by simpa using h1
        have hdiff0 : HasFDerivAt G (fderiv ℝ G (u n)) (u n + (0 : ℝ) • v) := by
          simpa using (hu_diff n).hasFDerivAt
        have hGline : HasDerivAt (fun t : ℝ ↦ G (u n + t • v)) ((fderiv ℝ G (u n)) v) 0 :=
          hdiff0.comp_hasDerivAt 0 h1'
        exact η.hasFDerivAt.comp_hasDerivAt 0 hGline
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧
            |(η (G (u n + t • v)) - η (G (u n))) / t - η ((fderiv ℝ G (u n)) v)| <
              1 / ((n : ℝ) + 1) := by
        have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        have ht2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 / ((n : ℝ) + 1) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
        have ht3 := (Metric.tendsto_nhds.mp hslope) (1 / ((n : ℝ) + 1)) (by positivity)
        filter_upwards [ht1, ht2, ht3] with t h1 h2 h3
        refine ⟨h1, h2, ?_⟩
        simpa [slope_def_field, Real.dist_eq] using h3
      exact hev.exists
    choose t ht_pos ht_lt hslope_lt using hdir
    have ht_lim : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall ht_pos⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos n)]
      calc t n < 1 / ((n : ℝ) + 1) := ht_lt n
        _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ < ε := hN
    have hpair_lim : Tendsto (fun n ↦ (u n, t n)) atTop (𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ)) :=
      hu_lim.prodMk ht_lim
    have hval_lim : Tendsto (fun n ↦ (η (G (u n + t n • v)) - η (G (u n))) / t n)
        atTop (𝓝 (η (A v))) := by
      have hfd_v : Tendsto (fun n ↦ η ((fderiv ℝ G (u n)) v)) atTop (𝓝 (η (A v))) :=
        η.continuous.continuousAt.tendsto.comp
          ((ContinuousLinearMap.apply ℝ F v).continuous.continuousAt.tendsto.comp hu_fd)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hfd_v) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 :
          |(η (G (u n + t n • v)) - η (G (u n))) / t n - η ((fderiv ℝ G (u n)) v)| <
            ε / 2 := by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
          have : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
          gcongr
        exact (hslope_lt n).trans_le (hle.trans hN₁.le)
      have h2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
      rw [Real.dist_eq] at h2 ⊢
      calc |(η (G (u n + t n • v)) - η (G (u n))) / t n - η (A v)|
          ≤ |(η (G (u n + t n • v)) - η (G (u n))) / t n - η ((fderiv ℝ G (u n)) v)| +
              |η ((fderiv ℝ G (u n)) v) - η (A v)| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    have hereal_lim : Tendsto (fun n ↦ (((η (G (u n + t n • v)) - η (G (u n))) / t n : ℝ) : EReal))
        atTop (𝓝 ((η (A v) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hval_lim
    have hle : ((η (A v) : ℝ) : EReal) ≤
        Filter.limsup (fun p : E × ℝ ↦ (((η (G (p.1 + p.2 • v)) - η (G p.1)) / p.2 : ℝ) : EReal))
          (𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ)) := by
      rw [← hereal_lim.limsup_eq, Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ hb ↦ hpair_lim.eventually hb
    simpa [clarkeDirDeriv_def] using hle
  exact closure_minimal (convexHull_min hlim_sub (convex_clarkePlenaryJacobian G x₀))
    (isClosed_clarkePlenaryJacobian G x₀)

/-- Linear topological equivalence between a finite-dimensional real normed space `F` and
`EuclideanSpace ℝ (Fin (Module.finrank ℝ F))`. -/
noncomputable def toEuclideanSpaceEquiv (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
  ((Module.finBasis ℝ F).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ F)) ℝ).toLinearEquiv.symm).toContinuousLinearEquiv

/-- Set of classical Fréchet derivatives `fderiv ℝ G z` at differentiability points `z` inside
`Metric.ball x₀ r`. -/
def localFDerivSet (G : E → F) (x₀ : E) (r : ℝ) : Set (E →L[ℝ] F) :=
  {A : E →L[ℝ] F | ∃ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ G z ∧ A = fderiv ℝ G z}

/-- Closed convex hull of `localFDerivSet G x₀ r`. -/
def localClarkeHull (G : E → F) (x₀ : E) (r : ℝ) : Set (E →L[ℝ] F) :=
  closure (convexHull ℝ (localFDerivSet G x₀ r))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma convex_localClarkeHull (G : E → F) (x₀ : E) (r : ℝ) :
    Convex ℝ (localClarkeHull G x₀ r) :=
  (convex_convexHull ℝ _).closure

private lemma ereal_limsup_le {α : Type*} {l : Filter α} [l.NeBot] {u : α → EReal} {b : EReal}
    (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  rw [← Filter.limsup_const (f := l) b, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

lemma isCompact_localClarkeHull {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) :
    ∃ R₀ > 0, LipschitzOnWith ⟨K, hG.1⟩ G (Metric.ball x₀ R₀) ∧
      (∀ z ∈ Metric.ball x₀ R₀, DifferentiableAt ℝ G z → ‖fderiv ℝ G z‖ ≤ K) ∧
      (∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure],
        ∀ᵐ z ∂μ, z ∈ Metric.ball x₀ R₀ → DifferentiableAt ℝ G z) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) R₀,
        IsCompact (localClarkeHull G x₀ r) ∧ (localClarkeHull G x₀ r).Nonempty) := by
  obtain ⟨R₁, hR₁_pos, hLip₁, hae⟩ := hG.ae_differentiableAt_ball
  obtain ⟨U, hU, hderiv_le⟩ := hG.fderiv_norm_le
  obtain ⟨R₂, hR₂_pos, hR₂_sub⟩ := Metric.mem_nhds_iff.mp hU
  let R₀ := min R₁ R₂
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos hR₂_pos
  have hLip₀ : LipschitzOnWith ⟨K, hG.1⟩ G (Metric.ball x₀ R₀) :=
    hLip₁.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hfd₀ : ∀ z ∈ Metric.ball x₀ R₀, DifferentiableAt ℝ G z → ‖fderiv ℝ G z‖ ≤ K :=
    fun z hz hdiff ↦ hderiv_le z (hR₂_sub (Metric.ball_subset_ball (min_le_right _ _) hz)) hdiff
  have hae₀ : ∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure],
      ∀ᵐ z ∂μ, z ∈ Metric.ball x₀ R₀ → DifferentiableAt ℝ G z := by
    intro _ _ μ _
    filter_upwards [hae μ] with z hz hzm
    exact hz (Metric.ball_subset_ball (min_le_left _ _) hzm)
  refine ⟨R₀, hR₀_pos, hLip₀, hfd₀, hae₀, fun r hr ↦ ?_⟩
  have hS_sub : localFDerivSet G x₀ r ⊆ Metric.closedBall (0 : E →L[ℝ] F) K := by
    rintro _ ⟨z, hz, hdiff, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hfd₀ z (Metric.ball_subset_ball hr.2 hz) hdiff
  have hC_sub : localClarkeHull G x₀ r ⊆ Metric.closedBall (0 : E →L[ℝ] F) K :=
    closure_minimal (convexHull_min hS_sub (convex_closedBall 0 K)) Metric.isClosed_closedBall
  have hC_compact : IsCompact (localClarkeHull G x₀ r) :=
    (isCompact_closedBall (0 : E →L[ℝ] F) K).of_isClosed_subset isClosed_closure hC_sub
  have hC_ne : (localClarkeHull G x₀ r).Nonempty := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
    have hpos : 0 < μ (Metric.ball x₀ r) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr.1)
    have hae_r := hae₀ μ
    have hex : ∃ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ G z := by
      by_contra hno
      push Not at hno
      have hzero : μ (Metric.ball x₀ r) = 0 := by
        apply measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae_r)
        exact fun himp ↦ hno z hz (himp (Metric.ball_subset_ball hr.2 hz))
      exact hpos.ne' hzero
    obtain ⟨z, hz, hdiff⟩ := hex
    exact ⟨fderiv ℝ G z, subset_closure (subset_convexHull ℝ _ ⟨z, hz, hdiff, rfl⟩)⟩
  exact ⟨hC_compact, hC_ne⟩

lemma localClarkeHull_subset_thickening {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hfd₀ : ∀ z ∈ Metric.ball x₀ R₀, DifferentiableAt ℝ G z → ‖fderiv ℝ G z‖ ≤ K) :
    ∀ ε > 0, ∃ r ∈ Set.Ioc (0 : ℝ) R₀,
      localClarkeHull G x₀ r ⊆ clarkeJacobian G x₀ + Metric.closedBall (0 : E →L[ℝ] F) ε := by
  intro ε hε
  have hlim_sub : ∃ r ∈ Set.Ioc (0 : ℝ) R₀,
      localFDerivSet G x₀ r ⊆ limitingJacobians G x₀ + Metric.ball (0 : E →L[ℝ] F) (ε / 2) := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ z : E, z ∈ Metric.ball x₀ (min R₀ (1 / ((n : ℝ) + 1))) ∧
        DifferentiableAt ℝ G z ∧
        fderiv ℝ G z ∉ limitingJacobians G x₀ + Metric.ball (0 : E →L[ℝ] F) (ε / 2) := by
      intro n
      let r_n := min R₀ (1 / ((n : ℝ) + 1))
      have hr_n : r_n ∈ Set.Ioc (0 : ℝ) R₀ := ⟨lt_min hR₀ (by positivity), min_le_left _ _⟩
      obtain ⟨A, hA_mem, hA_not⟩ := not_subset.mp (hno r_n hr_n)
      rcases hA_mem with ⟨z, hz, hdiff, rfl⟩
      exact ⟨z, hz, hdiff, hA_not⟩
    choose z hz_ball hz_diff hz_not using hseq
    have hz_bdd : ∀ n : ℕ, fderiv ℝ G (z n) ∈ Metric.closedBall (0 : E →L[ℝ] F) K := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hfd₀ (z n) (Metric.ball_subset_ball (min_le_left _ _) (hz_ball n)) (hz_diff n)
    obtain ⟨A, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : E →L[ℝ] F) K).isSeqCompact hz_bdd
    have hzφ_lim : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : N ≤ φ n := hn.trans (StrictMono.id_le hφ_mono n)
      have hball := hz_ball (φ n)
      rw [Metric.mem_ball] at hball
      calc dist (z (φ n)) x₀ < min R₀ (1 / ((φ n : ℝ) + 1)) := hball
        _ ≤ 1 / ((φ n : ℝ) + 1) := min_le_right _ _
        _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ < δ := hN
    have hA_lim : A ∈ limitingJacobians G x₀ :=
      ⟨fun n ↦ z (φ n), hzφ_lim, fun n ↦ hz_diff (φ n), hφ_lim⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_lim) (ε / 2) (half_pos hε)
    have hmem : fderiv ℝ G (z (φ N)) ∈
        limitingJacobians G x₀ + Metric.ball (0 : E →L[ℝ] F) (ε / 2) := by
      refine ⟨A, hA_lim, fderiv ℝ G (z (φ N)) - A, ?_, by abel_nf⟩
      rw [Metric.mem_ball, dist_zero_right]
      simpa [dist_eq_norm] using hN N le_rfl
    exact hz_not (φ N) hmem
  obtain ⟨r, hr, hr_sub⟩ := hlim_sub
  refine ⟨r, hr, ?_⟩
  have hS_sub : localFDerivSet G x₀ r ⊆
      clarkeJacobian G x₀ + Metric.closedBall (0 : E →L[ℝ] F) ε := by
    intro A hA
    obtain ⟨B, hB, Δ, hΔ, rfl⟩ := hr_sub hA
    refine ⟨B, subset_closure (subset_convexHull ℝ _ hB), Δ, ?_, rfl⟩
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hε.le) hΔ)
  have hconv_sum : Convex ℝ (clarkeJacobian G x₀ + Metric.closedBall (0 : E →L[ℝ] F) ε) :=
    (convex_clarkeJacobian G x₀).add (convex_closedBall 0 ε)
  have hclosed_sum : IsClosed (clarkeJacobian G x₀ + Metric.closedBall (0 : E →L[ℝ] F) ε) :=
    (hG.isCompact_clarkeJacobian.add (isCompact_closedBall 0 ε)).isClosed
  exact closure_minimal (convexHull_min hS_sub hconv_sum) hclosed_sum

end FiniteDimClarkeJacobian

lemma exists_average_fderiv_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀)
    {R₀ r : ℝ} (hLip₀ : LipschitzOnWith ⟨K, hG.1⟩ G (Metric.ball x₀ R₀))
    (hfd₀ : ∀ z ∈ Metric.ball x₀ R₀, DifferentiableAt ℝ G z → ‖fderiv ℝ G z‖ ≤ K)
    (hae₀ : ∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure],
      ∀ᵐ z ∂μ, z ∈ Metric.ball x₀ R₀ → DifferentiableAt ℝ G z)
    (hr : r ∈ Set.Ioc (0 : ℝ) R₀)
    (hC_compact : IsCompact (localClarkeHull G x₀ r))
    {x v : E} {t : ℝ} (ht : 0 < t)
    (hx : x ∈ Metric.ball x₀ r) (hxv : x + t • v ∈ Metric.ball x₀ r) :
    ∃ A ∈ localClarkeHull G x₀ r, G (x + t • v) - G x = t • (A v) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  have hdiff_pt : ∃ z₀ ∈ Metric.ball x₀ r, DifferentiableAt ℝ G z₀ := by
    have hpos : 0 < μ (Metric.ball x₀ r) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr.1)
    by_contra hno
    push Not at hno
    have hzero : μ (Metric.ball x₀ r) = 0 :=
      measure_mono_null (t := {z | ¬ (z ∈ Metric.ball x₀ R₀ → DifferentiableAt ℝ G z)})
        (fun z hz (himp : z ∈ Metric.ball x₀ R₀ → DifferentiableAt ℝ G z) ↦
          hno z hz (himp (Metric.ball_subset_ball hr.2 hz)))
        (ae_iff.mp (hae₀ μ))
    exact hpos.ne' hzero
  obtain ⟨z₀, hz₀_ball, hz₀_diff⟩ := hdiff_pt
  let N_raw : Set E := {z : E | z ∈ Metric.ball x₀ R₀ ∧ ¬ DifferentiableAt ℝ G z}
  have hN_raw_null : μ N_raw = 0 := by
    rw [show N_raw = {z : E | ¬ (z ∈ Metric.ball x₀ R₀ → DifferentiableAt ℝ G z)} by
      ext z; simp [N_raw], ← ae_iff]
    exact hae₀ μ
  obtain ⟨N₀, hN_raw_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null hN_raw_null
  have hball_x_nhds : Metric.ball x₀ r ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have hball_xv_nhds : Metric.ball x₀ r ∈ 𝓝 (x + t • v) := Metric.isOpen_ball.mem_nhds hxv
  obtain ⟨δ₁, hδ₁_pos, hδ₁_x⟩ := Metric.mem_nhds_iff.mp hball_x_nhds
  obtain ⟨δ₂, hδ₂_pos, hδ₂_xv⟩ := Metric.mem_nhds_iff.mp hball_xv_nhds
  let δ₀ := min δ₁ δ₂
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
  have hu_approx : ∀ n : ℕ, ∃ u : E, dist u x < min δ₀ (1 / ((n : ℝ) + 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, u + (s * t) • v ∈ Metric.ball x₀ r) ∧
      ∃ A ∈ localClarkeHull G x₀ r, G (u + t • v) - G u = t • (A v) := by
    intro n
    let δ := min δ₀ (1 / ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    let P : E × ℝ → Prop := fun p ↦
      p.1 ∈ Metric.ball x δ ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.1 + (p.2 * t) • v ∈ N₀
    have hP_meas : MeasurableSet {p : E × ℝ | P p} := by
      have h1 : MeasurableSet {p : E × ℝ | p.1 ∈ Metric.ball x δ} :=
        Metric.isOpen_ball.measurableSet.preimage measurable_fst
      have h2 : MeasurableSet {p : E × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) 1} :=
        measurableSet_Ioc.preimage measurable_snd
      have hcont : Continuous (fun p : E × ℝ ↦ p.1 + (p.2 * t) • v) :=
        continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)
      have h3 : MeasurableSet {p : E × ℝ | p.1 + (p.2 * t) • v ∈ N₀} :=
        hN₀_meas.preimage hcont.measurable
      exact h1.inter (h2.inter h3)
    classical
    let f : E → ℝ → ENNReal := fun u s ↦ if P (u, s) then 1 else 0
    have hf_meas : Measurable (Function.uncurry f) :=
      show Measurable (fun p : E × ℝ ↦ if P p then (1 : ENNReal) else 0) from
        Measurable.ite hP_meas measurable_const measurable_const
    have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := volume)
      hf_meas.aemeasurable
    have hinner_zero : ∀ s : ℝ, ∫⁻ u : E, f u s ∂μ = 0 := by
      intro s
      have hle : ∀ u : E, f u s ≤ N₀.indicator (fun _ ↦ (1 : ENNReal)) (u + (s * t) • v) := by
        intro u
        dsimp [f, P]
        split_ifs with hP
        · simp [Set.indicator_of_mem hP.2.2]
        · exact zero_le
      have hzero : ∫⁻ u : E, N₀.indicator (fun _ ↦ (1 : ENNReal)) (u + (s * t) • v) ∂μ = 0 := by
        rw [MeasureTheory.lintegral_add_right_eq_self
          (fun u ↦ N₀.indicator (fun _ ↦ (1 : ENNReal)) u)]
        rw [lintegral_indicator hN₀_meas, setLIntegral_const, hN₀_null, mul_zero]
      exact le_antisymm ((lintegral_mono hle).trans_eq hzero) zero_le
    have htot_zero : ∫⁻ u : E, (∫⁻ s : ℝ, f u s ∂volume) ∂μ = 0 := by
      rw [hswap]
      simp [hinner_zero]
    have hae_u : ∀ᵐ u ∂μ, ∫⁻ s : ℝ, f u s ∂volume = 0 := by
      have hmeas_int : Measurable (fun u : E ↦ ∫⁻ s : ℝ, f u s ∂volume) :=
        hf_meas.lintegral_prod_right
      exact (lintegral_eq_zero_iff hmeas_int).mp htot_zero
    have hpos_m : 0 < μ (Metric.ball x δ) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hδ_pos)
    have hex_u : ∃ u ∈ Metric.ball x δ, ∫⁻ s : ℝ, f u s ∂volume = 0 := by
      by_contra hno
      push Not at hno
      have hzero : μ (Metric.ball x δ) = 0 := by
        apply measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hae_u)
        exact hno u hu
      exact hpos_m.ne' hzero
    obtain ⟨u, hu_ball, hu_int_zero⟩ := hex_u
    have hu_x_dist : dist u x < δ := Metric.mem_ball.mp hu_ball
    have hu_ball_r : u ∈ Metric.ball x₀ r :=
      hδ₁_x (Metric.mem_ball.mpr (hu_x_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    have huv_ball_r : u + t • v ∈ Metric.ball x₀ r := by
      refine hδ₂_xv (Metric.mem_ball.mpr ?_)
      rw [dist_add_right]
      exact hu_x_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hseg_r : ∀ s ∈ Set.Icc (0 : ℝ) 1, u + (s * t) • v ∈ Metric.ball x₀ r := by
      intro s hs
      have heq : u + (s * t) • v = (1 - s) • u + s • (u + t • v) := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      rw [heq]
      exact (convex_ball x₀ r) hu_ball_r huv_ball_r (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hae_s : ∀ᵐ s ∂volume, f u s = 0 :=
      (lintegral_eq_zero_iff (hf_meas.of_uncurry_left)).mp hu_int_zero
    have hae_s_Ioo : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u + (s * t) • v ∉ N₀ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae_s] with s hs hsIoo
      intro hmem
      have hP : P (u, s) := ⟨hu_ball, ⟨hsIoo.1, hsIoo.2.le⟩, hmem⟩
      have h1 : f u s = 1 := by simp [f, hP]
      rw [hs] at h1
      exact one_ne_zero h1.symm
    let Q : ℝ → Prop := fun s ↦ s ∈ Set.Ioc (0 : ℝ) 1 ∧ u + (s * t) • v ∉ N₀
    have hQ_meas : MeasurableSet {s : ℝ | Q s} := by
      have hcont : Continuous (fun s : ℝ ↦ u + (s * t) • v) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact measurableSet_Ioc.inter (hN₀_meas.compl.preimage hcont.measurable)
    let A_fun : ℝ → (E →L[ℝ] F) := fun s ↦
      if Q s then fderiv ℝ G (u + (s * t) • v) else fderiv ℝ G z₀
    have hA_meas : Measurable A_fun := by
      have hcont : Continuous (fun s : ℝ ↦ u + (s * t) • v) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      exact Measurable.ite hQ_meas ((measurable_fderiv ℝ G).comp hcont.measurable) measurable_const
    have hA_mem : ∀ s ∈ Set.Ioc (0 : ℝ) 1, A_fun s ∈ localClarkeHull G x₀ r := by
      intro s hs
      dsimp [A_fun]
      split_ifs with hQ
      · have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        have hz_r : u + (s * t) • v ∈ Metric.ball x₀ r := hseg_r s hsIcc
        have hz_R₀ : u + (s * t) • v ∈ Metric.ball x₀ R₀ := Metric.ball_subset_ball hr.2 hz_r
        have hz_diff : DifferentiableAt ℝ G (u + (s * t) • v) := by
          by_contra hnd
          exact hQ.2 (hN_raw_sub ⟨hz_R₀, hnd⟩)
        exact subset_closure (subset_convexHull ℝ _ ⟨u + (s * t) • v, hz_r, hz_diff, rfl⟩)
      · exact subset_closure (subset_convexHull ℝ _ ⟨z₀, hz₀_ball, hz₀_diff, rfl⟩)
    have hA_norm : ∀ s : ℝ, ‖A_fun s‖ ≤ K := by
      intro s
      dsimp [A_fun]
      split_ifs with hQ
      · have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hQ.1.1.le, hQ.1.2⟩
        have hz_R₀ : u + (s * t) • v ∈ Metric.ball x₀ R₀ :=
          Metric.ball_subset_ball hr.2 (hseg_r s hsIcc)
        have hz_diff : DifferentiableAt ℝ G (u + (s * t) • v) := by
          by_contra hnd
          exact hQ.2 (hN_raw_sub ⟨hz_R₀, hnd⟩)
        exact hfd₀ _ hz_R₀ hz_diff
      · exact hfd₀ _ (Metric.ball_subset_ball hr.2 hz₀_ball) hz₀_diff
    have hA_int : IntegrableOn A_fun (Set.Ioc (0 : ℝ) 1) volume := by
      refine IntegrableOn.of_bound (by simp) hA_meas.aestronglyMeasurable K ?_
      filter_upwards with s
      exact hA_norm s
    let A : E →L[ℝ] F := ∫ s in Set.Ioc (0 : ℝ) 1, A_fun s ∂volume
    have hA_hull : A ∈ localClarkeHull G x₀ r := by
      have havg : ⨍ s in Set.Ioc (0 : ℝ) 1, A_fun s ∂volume ∈ localClarkeHull G x₀ r :=
        (convex_localClarkeHull G x₀ r).set_average_mem isClosed_closure
          (by simp) (by simp) (ae_restrict_of_forall_mem measurableSet_Ioc hA_mem) hA_int
      simpa [A, setAverage_eq, Real.volume_real_Ioc_of_le zero_le_one] using havg
    let e := toEuclideanSpaceEquiv F
    let γ : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
      fun s ↦ e (G (u + ((Set.projIcc (0 : ℝ) 1 zero_le_one s) * t) • v))
    let K_nn : ℝ≥0 := ⟨K, hG.1⟩
    let t_nn : ℝ≥0 := ⟨t, ht.le⟩
    let L_e : ℝ≥0 := ‖(e : F →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))‖₊
    have hγ_lip : LipschitzWith (L_e * K_nn * (t_nn * ‖v‖₊)) γ := by
      intro s₁ s₂
      have hp₁ : u + ((Set.projIcc (0 : ℝ) 1 zero_le_one s₁ : ℝ) * t) • v ∈ Metric.ball x₀ R₀ :=
        Metric.ball_subset_ball hr.2 (hseg_r _ (Set.projIcc 0 1 zero_le_one s₁).2)
      have hp₂ : u + ((Set.projIcc (0 : ℝ) 1 zero_le_one s₂ : ℝ) * t) • v ∈ Metric.ball x₀ R₀ :=
        Metric.ball_subset_ball hr.2 (hseg_r _ (Set.projIcc 0 1 zero_le_one s₂).2)
      have hproj : dist (Set.projIcc (0 : ℝ) 1 zero_le_one s₁ : ℝ)
          (Set.projIcc (0 : ℝ) 1 zero_le_one s₂ : ℝ) ≤ dist s₁ s₂ := by
        simp only [Set.coe_projIcc, Real.dist_eq, max_def, min_def, abs_sub_le_iff]
        split_ifs <;> constructor <;> linarith [le_abs_self (s₁ - s₂), neg_le_abs (s₁ - s₂)]
      have hG_dist : dist (G (u + ((Set.projIcc 0 1 zero_le_one s₁ : ℝ) * t) • v))
          (G (u + ((Set.projIcc 0 1 zero_le_one s₂ : ℝ) * t) • v)) ≤
          K * (t * ‖v‖ * dist s₁ s₂) := by
        have hd := hLip₀.dist_le_mul _ hp₁ _ hp₂
        have hstep : dist (u + ((Set.projIcc 0 1 zero_le_one s₁ : ℝ) * t) • v)
            (u + ((Set.projIcc 0 1 zero_le_one s₂ : ℝ) * t) • v) ≤ t * ‖v‖ * dist s₁ s₂ := by
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul,
            abs_mul, abs_of_pos ht]
          calc |(Set.projIcc 0 1 zero_le_one s₁ : ℝ) - (Set.projIcc 0 1 zero_le_one s₂ : ℝ)| * t *
                ‖v‖
              = (t * ‖v‖) * dist (Set.projIcc 0 1 zero_le_one s₁ : ℝ)
                  (Set.projIcc 0 1 zero_le_one s₂ : ℝ) := by
                rw [Real.dist_eq]; ring
            _ ≤ (t * ‖v‖) * dist s₁ s₂ := by gcongr
        calc dist (G (u + ((Set.projIcc 0 1 zero_le_one s₁ : ℝ) * t) • v))
              (G (u + ((Set.projIcc 0 1 zero_le_one s₂ : ℝ) * t) • v))
            ≤ (K_nn : ℝ) * dist (u + ((Set.projIcc 0 1 zero_le_one s₁ : ℝ) * t) • v)
                (u + ((Set.projIcc 0 1 zero_le_one s₂ : ℝ) * t) • v) := hd
          _ ≤ K * (t * ‖v‖ * dist s₁ s₂) := mul_le_mul_of_nonneg_left hstep hG.1
      have he_dist : dist (γ s₁) (γ s₂) ≤ (L_e : ℝ) * (K * (t * ‖v‖ * dist s₁ s₂)) := by
        calc dist (γ s₁) (γ s₂)
            ≤ (L_e : ℝ) * dist (G (u + ((Set.projIcc 0 1 zero_le_one s₁ : ℝ) * t) • v))
                (G (u + ((Set.projIcc 0 1 zero_le_one s₂ : ℝ) * t) • v)) := by
              rw [dist_eq_norm, dist_eq_norm]
              dsimp only [γ, L_e]
              rw [coe_nnnorm, ← e.map_sub]
              exact e.toContinuousLinearMap.le_opNorm _
          _ ≤ (L_e : ℝ) * (K * (t * ‖v‖ * dist s₁ s₂)) := by gcongr
      rw [edist_dist, edist_dist]
      refine (ENNReal.ofReal_le_ofReal he_dist).trans_eq ?_
      have he_eq : (L_e : ℝ) * (K * (t * ‖v‖ * dist s₁ s₂)) =
          ((L_e * K_nn * (t_nn * ‖v‖₊) : ℝ≥0) : ℝ) * dist s₁ s₂ := by
        change (L_e : ℝ) * ((K_nn : ℝ) * ((t_nn : ℝ) * (‖v‖₊ : ℝ) * dist s₁ s₂)) = _
        simp only [NNReal.coe_mul]
        ring
      rw [he_eq, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    obtain ⟨w, hw_int, hw_eq⟩ :=
      LipschitzWith.exists_integral_velocity_hilbert hγ_lip zero_le_one
    have hγ_ae_deriv : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        HasDerivAt γ (e (t • (A_fun s v))) s := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_s_Ioo] with s hs_good hsIoo
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2.le⟩
      have hnotN : u + (s * t) • v ∉ N₀ := hs_good hsIoo
      have hz_R₀ : u + (s * t) • v ∈ Metric.ball x₀ R₀ :=
        Metric.ball_subset_ball hr.2 (hseg_r s hsIcc)
      have hz_diff : DifferentiableAt ℝ G (u + (s * t) • v) := by
        by_contra hnd
        exact hnotN (hN_raw_sub ⟨hz_R₀, hnd⟩)
      have hQ_s : Q s := ⟨⟨hsIoo.1, hsIoo.2.le⟩, hnotN⟩
      have hAs : A_fun s = fderiv ℝ G (u + (s * t) • v) := by simp [A_fun, hQ_s]
      have hline : HasDerivAt (fun τ : ℝ ↦ u + (τ * t) • v) (t • v) s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ * t) ((1 : ℝ) * t) s :=
          (hasDerivAt_id s).mul_const t
        have h2 : HasDerivAt (fun τ : ℝ ↦ (τ * t) • v) ((1 * t) • v) s := h1.smul_const v
        simpa [one_mul] using h2.const_add u
      have hG_deriv : HasDerivAt (fun τ : ℝ ↦ G (u + (τ * t) • v))
          ((fderiv ℝ G (u + (s * t) • v)) (t • v)) s :=
        hz_diff.hasFDerivAt.comp_hasDerivAt s hline
      have he_deriv : HasDerivAt (fun τ : ℝ ↦ e (G (u + (τ * t) • v)))
          (e ((fderiv ℝ G (u + (s * t) • v)) (t • v))) s :=
        e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hG_deriv
      have hcongr : (fun τ : ℝ ↦ e (G (u + (τ * t) • v))) =ᶠ[𝓝 s] γ := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hsIoo] with τ hτ
        dsimp [γ]
        rw [Set.projIcc_of_mem zero_le_one ⟨hτ.1.le, hτ.2.le⟩]
      rw [← hAs, (A_fun s).map_smul] at he_deriv
      exact he_deriv.congr_of_eventuallyEq hcongr.symm
    have hw_ae_deriv : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), HasDerivAt γ (w s) s := by
      have hint_ae := IntervalIntegrable.ae_hasDerivAt_integral hw_int
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hint_ae] with s hs hsIoo
      have hsIcc : s ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨hsIoo.1.le, hsIoo.2.le⟩
      have h0Icc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact Set.left_mem_Icc.mpr zero_le_one
      have hder := (hs hsIcc 0 h0Icc).const_add (γ 0)
      have hcongr : (fun τ : ℝ ↦ γ 0 + ∫ y in (0 : ℝ)..τ, w y) =ᶠ[𝓝 s] γ := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hsIoo] with τ hτ
        exact (hw_eq τ ⟨hτ.1.le, hτ.2.le⟩).symm
      exact hder.congr_of_eventuallyEq hcongr.symm
    have hw_eq_ae : w =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun s ↦ e (t • (A_fun s v)) := by
      have hIoo_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          w s = e (t • (A_fun s v)) := by
        filter_upwards [hw_ae_deriv, hγ_ae_deriv] with s hw' hγ'
        exact hw'.unique hγ'
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hIoo_ae
    have he_eq : e (G (u + t • v) - G u) = e (t • (A v)) := by
      have hγ1 : γ 1 = e (G (u + t • v)) := by
        dsimp [γ]
        rw [Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one), one_mul]
      have hγ0 : γ 0 = e (G u) := by
        dsimp [γ]
        rw [Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one), zero_mul, zero_smul,
          add_zero]
      have hdiff_eq : γ 1 - γ 0 = ∫ s in (0 : ℝ)..1, w s := by
        have h1 := hw_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
        rw [← sub_eq_iff_eq_add'] at h1
        exact h1
      rw [map_sub, ← hγ1, ← hγ0, hdiff_eq, intervalIntegral.integral_of_le zero_le_one]
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp hw_eq_ae)]
      have hA_v_int : IntegrableOn (fun s ↦ A_fun s v) (Set.Ioc (0 : ℝ) 1) volume := by
        refine IntegrableOn.of_bound (by simp) ?_ (K * ‖v‖) ?_
        · exact ((ContinuousLinearMap.apply ℝ F v).continuous.measurable.comp
            hA_meas).aestronglyMeasurable
        · filter_upwards with s
          exact ((A_fun s).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hA_norm s) (norm_nonneg v))
      have he_comm : ∫ s in Set.Ioc (0 : ℝ) 1, e (t • (A_fun s v)) ∂volume =
          e (t • ∫ s in Set.Ioc (0 : ℝ) 1, A_fun s v ∂volume) := by
        have hlin : (fun s ↦ e (t • (A_fun s v))) =
            fun s ↦ (t • (e : F →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F))))
              (A_fun s v) := by
          ext s; simp
        rw [hlin, ContinuousLinearMap.integral_comp_comm _ hA_v_int]
        simp
      rw [he_comm, ContinuousLinearMap.integral_apply hA_int v]
    refine ⟨u, hu_x_dist, hseg_r, A, hA_hull, e.injective he_eq⟩
  choose u hu_dist _ A hA_hull hA_eq using hu_approx
  obtain ⟨A_lim, hA_lim_mem, φ, hφ_mono, hφ_lim⟩ := hC_compact.isSeqCompact hA_hull
  have huφ_lim : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : N ≤ φ n := hn.trans (StrictMono.id_le hφ_mono n)
    calc dist (u (φ n)) x < min δ₀ (1 / ((φ n : ℝ) + 1)) := hu_dist (φ n)
      _ ≤ 1 / ((φ n : ℝ) + 1) := min_le_right _ _
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < δ := hN
  have hG_x : ContinuousAt G x :=
    hLip₀.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr.2 hx))
  have hG_xv : ContinuousAt G (x + t • v) :=
    hLip₀.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr.2 hxv))
  have hLHS : Tendsto (fun n ↦ G (u (φ n) + t • v) - G (u (φ n))) atTop
      (𝓝 (G (x + t • v) - G x)) :=
    (hG_xv.tendsto.comp (huφ_lim.add tendsto_const_nhds)).sub (hG_x.tendsto.comp huφ_lim)
  have hRHS : Tendsto (fun n ↦ t • ((A (φ n)) v)) atTop (𝓝 (t • (A_lim v))) := by
    have hv_lim : Tendsto (fun n ↦ (A (φ n)) v) atTop (𝓝 (A_lim v)) :=
      ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto A_lim).comp hφ_lim
    exact tendsto_const_nhds.smul hv_lim
  have hcongr : (fun n ↦ G (u (φ n) + t • v) - G (u (φ n))) = fun n ↦ t • ((A (φ n)) v) := by
    ext n; exact hA_eq (φ n)
  rw [hcongr] at hLHS
  exact ⟨A_lim, hA_lim_mem, tendsto_nhds_unique hLHS hRHS⟩

section FiniteDimClarkeJacobian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Scalarization of Clarke's generalized Jacobian** `[clarke1990]`:
for every continuous linear functional `η : StrongDual ℝ F` and finite-dimensional locally
Lipschitz map `G : E → F`,
`∂_C (η ∘ G)(x) = {η ∘ A | A ∈ ∂_C G(x)}`. -/
@[main_result, cite clarke1990 "Proposition 2.6.2(e), Scalarization of Clarke generalized Jacobian"]
theorem clarkeJacobian_scalarization_eq {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) (η : StrongDual ℝ F) :
    clarkeSubdiff (fun u ↦ η (G u)) x₀ =
      (fun A : E →L[ℝ] F ↦ η.comp A) '' clarkeJacobian G x₀ := by
  refine Subset.antisymm ?_ ?_
  · intro ξ hξ
    let M : Set (E →L[ℝ] ℝ) := (fun A : E →L[ℝ] F ↦ η.comp A) '' clarkeJacobian G x₀
    by_contra hnot
    let toW : (E →L[ℝ] ℝ) → WeakDual ℝ E := StrongDual.toWeakDual
    let MW : Set (WeakDual ℝ E) := toW '' M
    have hM_compact : IsCompact M :=
      hG.isCompact_clarkeJacobian.image (ContinuousLinearMap.compL ℝ E F ℝ η).continuous
    have hMW_compact : IsCompact MW :=
      hM_compact.image
        (WeakDual.continuous_of_continuous_eval fun v ↦
          (ContinuousLinearMap.apply ℝ ℝ v).continuous)
    have hMW_closed : IsClosed MW := hMW_compact.isClosed
    have hMW_convex : Convex ℝ MW := by
      have hM_convex : Convex ℝ M :=
        (convex_clarkeJacobian G x₀).linear_image
          (ContinuousLinearMap.compL ℝ E F ℝ η).toLinearMap
      exact hM_convex.linear_image StrongDual.toWeakDual.toLinearMap
    have hξ_not : toW ξ ∉ MW := by
      rintro ⟨ζ, hζ, heq⟩
      exact hnot (StrongDual.toWeakDual.injective heq ▸ hζ)
    obtain ⟨v, α, hsep_M, hsep_ξ⟩ :=
      WeakDual.exists_eval_strict_sep_of_not_mem hMW_convex hMW_closed hξ_not
    have hsep_A : ∀ A ∈ clarkeJacobian G x₀, η (A v) < α := by
      intro A hA
      have hmem : toW (η.comp A) ∈ MW := ⟨η.comp A, ⟨A, hA, rfl⟩, rfl⟩
      exact hsep_M _ hmem
    have hξv : α < ξ v := hsep_ξ
    obtain ⟨R₀, hR₀_pos, hLip₀, hfd₀, hae₀, hHull⟩ := isCompact_localClarkeHull hG
    let ε : ℝ := (ξ v - α) / (2 * (‖η‖ * ‖v‖ + 1))
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hξv) (by positivity)
    obtain ⟨r, hr, hC_sub⟩ := localClarkeHull_subset_thickening hG hR₀_pos hfd₀ ε hε_pos
    obtain ⟨hC_compact, _⟩ := hHull r hr
    let α' : ℝ := (α + ξ v) / 2
    have hα'_lt : α' < ξ v := by dsimp [α']; linarith
    have hC_bound : ∀ A ∈ localClarkeHull G x₀ r, η (A v) ≤ α' := by
      intro A hA
      obtain ⟨A₀, hA₀, Δ, hΔ, rfl⟩ := hC_sub hA
      have hΔ_norm : ‖Δ‖ ≤ ε := mem_closedBall_zero_iff.mp hΔ
      have hηA₀ : η (A₀ v) < α := hsep_A A₀ hA₀
      have hηΔ : |η (Δ v)| ≤ ‖η‖ * ‖v‖ * ε := by
        calc |η (Δ v)| = ‖η (Δ v)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖η‖ * ‖Δ v‖ := η.le_opNorm _
          _ ≤ ‖η‖ * (‖Δ‖ * ‖v‖) := by gcongr; exact Δ.le_opNorm v
          _ ≤ ‖η‖ * (ε * ‖v‖) := by gcongr
          _ = ‖η‖ * ‖v‖ * ε := by ring
      have hηΔ_bound : ‖η‖ * ‖v‖ * ε ≤ (ξ v - α) / 2 := by
        dsimp [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : ‖η‖ * ‖v‖ ≤ ‖η‖ * ‖v‖ + 1 := le_add_of_nonneg_right zero_le_one
        nlinarith [sub_pos.mpr hξv]
      have hηΔ_le : η (Δ v) ≤ (ξ v - α) / 2 := (le_abs_self _).trans (hηΔ.trans hηΔ_bound)
      rw [add_apply, map_add]
      dsimp [α']
      linarith
    have hdir_le : clarkeDirDeriv (fun u ↦ η (G u)) x₀ v ≤ (α' : EReal) := by
      rw [clarkeDirDeriv_def]
      refine ereal_limsup_le ?_
      have hU_x : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), p.1 ∈ Metric.ball x₀ (r / 2) :=
        tendsto_fst.eventually (Metric.ball_mem_nhds x₀ (half_pos hr.1))
      have hU_t : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
          0 < p.2 ∧ p.2 * ‖v‖ < r / 2 := by
        have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * ‖v‖ < r / 2 := by
          have hlim : Tendsto (fun t : ℝ ↦ t * ‖v‖) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ‖v‖)) :=
            (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          rw [zero_mul] at hlim
          exact hlim.eventually (Iio_mem_nhds (half_pos hr.1))
        exact tendsto_snd.eventually (p := fun t : ℝ ↦ 0 < t ∧ t * ‖v‖ < r / 2) (hpos.and hlt)
      filter_upwards [hU_x, hU_t] with p hp_x hp_t
      have hp_r : p.1 ∈ Metric.ball x₀ r :=
        Metric.ball_subset_ball (half_le_self hr.1.le) hp_x
      have hpv_r : p.1 + p.2 • v ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball] at hp_x ⊢
        calc dist (p.1 + p.2 • v) x₀
            ≤ dist (p.1 + p.2 • v) p.1 + dist p.1 x₀ := dist_triangle _ _ _
          _ = p.2 * ‖v‖ + dist p.1 x₀ := by
              rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hp_t.1.le]
          _ < r / 2 + r / 2 := add_lt_add hp_t.2 hp_x
          _ = r := add_halves r
      obtain ⟨A, hA_mem, hA_eq⟩ := exists_average_fderiv_near hG hLip₀ hfd₀ hae₀ hr hC_compact
        hp_t.1 hp_r hpv_r
      rw [EReal.coe_le_coe_iff]
      have hquot : (η (G (p.1 + p.2 • v)) - η (G p.1)) / p.2 = η (A v) := by
        rw [← map_sub, hA_eq, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hp_t.1.ne']
      rw [hquot]
      exact hC_bound A hA_mem
    have hcontra : (ξ v : EReal) ≤ (α' : EReal) := (hξ v).trans hdir_le
    exact hα'_lt.not_ge (EReal.coe_le_coe_iff.mp hcontra)
  · rintro _ ⟨A, hA, rfl⟩
    exact clarkeJacobian_subset_clarkePlenaryJacobian G x₀ hA η

/-- **Upper hemicontinuity of Clarke's generalized Jacobian** `[clarke1990]`:
for any open neighborhood `W` of `∂_C G(x₀)`, `∂_C G(x) ⊆ W` for `x` near `x₀`. -/
@[main_result,
  cite clarke1990 "Proposition 2.6.2(c), Upper hemicontinuity of Clarke generalized Jacobian"]
theorem upperHemicontinuousAt_clarkeJacobian {K : ℝ} {G : E → F} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀) {W : Set (E →L[ℝ] F)}
    (hW_open : IsOpen W) (hW_sub : clarkeJacobian G x₀ ⊆ W) :
    ∀ᶠ x in 𝓝 x₀, clarkeJacobian G x ⊆ W := by
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    hG.isCompact_clarkeJacobian.exists_thickening_subset_open hW_open hW_sub
  obtain ⟨R₀, hR₀_pos, _, hfd₀, _, _⟩ := isCompact_localClarkeHull hG
  obtain ⟨r, hr, hC_sub⟩ :=
    localClarkeHull_subset_thickening hG hR₀_pos hfd₀ (δ / 2) (half_pos hδ_pos)
  filter_upwards [Metric.ball_mem_nhds x₀ hr.1] with x hx
  have hlim_sub : limitingJacobians G x ⊆ localClarkeHull G x₀ r := by
    rintro A ⟨u, hu_lim, hu_diff, hu_fd⟩
    have hu_r : ∀ᶠ n in atTop, u n ∈ Metric.ball x₀ r :=
      hu_lim.eventually (Metric.isOpen_ball.mem_nhds hx)
    have hmem_ev : ∀ᶠ n in atTop, fderiv ℝ G (u n) ∈ localClarkeHull G x₀ r := by
      filter_upwards [hu_r] with n hn
      exact subset_closure (subset_convexHull ℝ _ ⟨u n, hn, hu_diff n, rfl⟩)
    exact isClosed_closure.mem_of_tendsto hu_fd hmem_ev
  have hJ_sub : clarkeJacobian G x ⊆ localClarkeHull G x₀ r :=
    closure_minimal (convexHull_min hlim_sub (convex_localClarkeHull G x₀ r)) isClosed_closure
  refine hJ_sub.trans (hC_sub.trans fun A hA ↦ hthick ?_)
  obtain ⟨A₀, hA₀, Δ, hΔ, rfl⟩ := hA
  rw [Metric.mem_thickening_iff]
  refine ⟨A₀, hA₀, ?_⟩
  change dist (A₀ + Δ) A₀ < δ
  rw [dist_self_add_left]
  exact (mem_closedBall_zero_iff.mp hΔ).trans_lt (half_lt_self hδ_pos)

/-- **Clarke nonsmooth vector-inner chain rule** `[clarke1990]`:
for locally Lipschitz `G : E → F` at `x₀` and locally Lipschitz `f : F → ℝ` at `G x₀`,
`∂_C (f ∘ G)(x₀) ⊆ conv { ζ ∘ A | ζ ∈ ∂_C f(G x₀), A ∈ ∂_C G(x₀) }`. -/
@[main_result, cite clarke1990 "Theorem 2.6.6, Clarke nonsmooth vector-inner chain rule"]
theorem clarkeSubdiff_comp_clarkeJacobian {K_G K_f : ℝ} {G : E → F} {f : F → ℝ} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K_G G x₀)
    (hf : IsLocallyLipschitzWithAt K_f f (G x₀)) :
    clarkeSubdiff (f ∘ G) x₀ ⊆
      convexHull ℝ {ξ : E →L[ℝ] ℝ |
        ∃ ζ ∈ clarkeSubdiff f (G x₀), ∃ A ∈ clarkeJacobian G x₀, ξ = ζ.comp A} := by
  let P_set : Set (E →L[ℝ] ℝ) :=
    {ξ : E →L[ℝ] ℝ | ∃ ζ ∈ clarkeSubdiff f (G x₀), ∃ A ∈ clarkeJacobian G x₀, ξ = ζ.comp A}
  let M : Set (E →L[ℝ] ℝ) := convexHull ℝ P_set
  have hf_sub_ball : clarkeSubdiff f (G x₀) ⊆ Metric.closedBall (0 : StrongDual ℝ F) K_f :=
    fun ζ hζ ↦ mem_closedBall_zero_iff.mpr (hf.norm_le_of_mem_clarkeSubdiff hζ)
  have hf_closed : IsClosed (clarkeSubdiff f (G x₀)) := by
    have heq : clarkeSubdiff f (G x₀) =
        ⋂ w : F, {ζ : StrongDual ℝ F | (ζ w : EReal) ≤ clarkeDirDeriv f (G x₀) w} := by
      ext ζ; simp [mem_clarkeSubdiff_iff]
    rw [heq]
    exact isClosed_iInter fun w ↦
      isClosed_le (continuous_coe_real_ereal.comp (ContinuousLinearMap.apply ℝ ℝ w).continuous)
        continuous_const
  have hf_compact : IsCompact (clarkeSubdiff f (G x₀)) :=
    (isCompact_closedBall (0 : StrongDual ℝ F) K_f).of_isClosed_subset hf_closed hf_sub_ball
  have hP_eq : P_set =
      (fun p : StrongDual ℝ F × (E →L[ℝ] F) ↦ p.1.comp p.2) ''
        (clarkeSubdiff f (G x₀) ×ˢ clarkeJacobian G x₀) := by
    ext ξ
    simp only [P_set, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨ζ, hζ, A, hA, rfl⟩; exact ⟨ζ, A, ⟨hζ, hA⟩, rfl⟩
    · rintro ⟨ζ, A, ⟨hζ, hA⟩, rfl⟩; exact ⟨ζ, hζ, A, hA, rfl⟩
  have hcomp_cont : Continuous (fun p : StrongDual ℝ F × (E →L[ℝ] F) ↦ p.1.comp p.2) :=
    (ContinuousLinearMap.compL ℝ E F ℝ).continuous₂
  have hP_compact : IsCompact P_set := by
    rw [hP_eq]
    exact (hf_compact.prod hG.isCompact_clarkeJacobian).image hcomp_cont
  have hM_compact : IsCompact M := hP_compact.convexHull_real
  intro ξ hξ
  by_contra hnot
  let toW : (E →L[ℝ] ℝ) → WeakDual ℝ E := StrongDual.toWeakDual
  let MW : Set (WeakDual ℝ E) := toW '' M
  have hMW_compact : IsCompact MW :=
    hM_compact.image
      (WeakDual.continuous_of_continuous_eval fun v ↦
        (ContinuousLinearMap.apply ℝ ℝ v).continuous)
  have hMW_closed : IsClosed MW := hMW_compact.isClosed
  have hMW_convex : Convex ℝ MW :=
    (convex_convexHull ℝ P_set).linear_image StrongDual.toWeakDual.toLinearMap
  have hξ_not : toW ξ ∉ MW := by
    rintro ⟨ζ, hζ, heq⟩
    exact hnot (StrongDual.toWeakDual.injective heq ▸ hζ)
  obtain ⟨v, α, hsep_M, hsep_ξ⟩ :=
    WeakDual.exists_eval_strict_sep_of_not_mem hMW_convex hMW_closed hξ_not
  have hsep_P : ∀ ζ ∈ clarkeSubdiff f (G x₀), ∀ A ∈ clarkeJacobian G x₀, ζ (A v) < α := by
    intro ζ hζ A hA
    have hmem : toW (ζ.comp A) ∈ MW :=
      ⟨ζ.comp A, subset_convexHull ℝ P_set ⟨ζ, hζ, A, hA, rfl⟩, rfl⟩
    exact hsep_M _ hmem
  have hξv : α < ξ v := hsep_ξ
  let α' : ℝ := (α + ξ v) / 2
  have hα'_lt : α' < ξ v := by dsimp [α']; linarith
  have hα_lt' : α < α' := by dsimp [α']; linarith
  obtain ⟨R₀, hR₀_pos, hLip₀, hfd₀, hae₀, hHull⟩ := isCompact_localClarkeHull hG
  rcases (isLocallyLipschitzWithAt_iff).1 hf with ⟨hKf_nn, U_f, hUf, hLip_f⟩
  obtain ⟨δ_f0, hδf0_pos, hδf0_sub⟩ := Metric.mem_nhds_iff.mp hUf
  have hclose : ∃ δ_f ∈ Set.Ioc (0 : ℝ) δ_f0, ∃ r ∈ Set.Ioc (0 : ℝ) R₀,
      ∀ y ∈ Metric.ball (G x₀) δ_f, ∀ ζ ∈ clarkeSubdiff f y,
        ∀ A ∈ localClarkeHull G x₀ r, ζ (A v) < α' := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ y : F, y ∈ Metric.ball (G x₀) (min δ_f0 (1 / ((n : ℝ) + 1))) ∧
        ∃ ζ ∈ clarkeSubdiff f y, ∃ A ∈ localClarkeHull G x₀ (min R₀ (1 / ((n : ℝ) + 1))),
          α' ≤ ζ (A v) := by
      intro n
      have h1 : min δ_f0 (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) δ_f0 :=
        ⟨lt_min hδf0_pos (by positivity), min_le_left _ _⟩
      have h2 : min R₀ (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) R₀ :=
        ⟨lt_min hR₀_pos (by positivity), min_le_left _ _⟩
      exact hno _ h1 _ h2
    choose y hy_ball ζ hζ_mem A hA_mem hge using hseq
    have hζ_bdd : ∀ n : ℕ, ζ n ∈ Metric.closedBall (0 : StrongDual ℝ F) K_f := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_U : U_f ∈ 𝓝 (y n) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_left _ _) (hy_ball n))) hδf0_sub
      have hy_lip : IsLocallyLipschitzWithAt K_f f (y n) :=
        (isLocallyLipschitzWithAt_iff).2 ⟨hKf_nn, U_f, hy_U, hLip_f⟩
      exact hy_lip.norm_le_of_mem_clarkeSubdiff (hζ_mem n)
    obtain ⟨ζ_lim, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : StrongDual ℝ F) K_f).isSeqCompact hζ_bdd
    have hA_sub_hull : ∀ n : ℕ, A (φ n) ∈ localClarkeHull G x₀ R₀ := by
      intro n
      have hmono : localClarkeHull G x₀ (min R₀ (1 / ((φ n : ℝ) + 1))) ⊆
          localClarkeHull G x₀ R₀ := by
        refine closure_minimal (convexHull_min ?_ (convex_localClarkeHull G x₀ R₀)) isClosed_closure
        rintro _ ⟨z, hz, hdiff, rfl⟩
        exact subset_closure (subset_convexHull ℝ _
          ⟨z, Metric.ball_subset_ball (min_le_left _ _) hz, hdiff, rfl⟩)
      exact hmono (hA_mem (φ n))
    obtain ⟨hR₀_comp, _⟩ := hHull R₀ ⟨hR₀_pos, le_rfl⟩
    obtain ⟨A_lim, _, ψ, hψ_mono, hψ_lim⟩ := hR₀_comp.isSeqCompact hA_sub_hull
    let ρ : ℕ → ℕ := φ ∘ ψ
    have hρ_mono : StrictMono ρ := hφ_mono.comp hψ_mono
    have hy_lim : Tendsto (fun n ↦ y (ρ n)) atTop (𝓝 (G x₀)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : N ≤ ρ n := hn.trans (StrictMono.id_le hρ_mono n)
      have hball := hy_ball (ρ n)
      rw [Metric.mem_ball] at hball
      calc dist (y (ρ n)) (G x₀) < min δ_f0 (1 / ((ρ n : ℝ) + 1)) := hball
        _ ≤ 1 / ((ρ n : ℝ) + 1) := min_le_right _ _
        _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ < δ := hN
    have hζ_sub_lim : Tendsto (fun n ↦ ζ (ρ n)) atTop (𝓝 ζ_lim) :=
      hφ_lim.comp hψ_mono.tendsto_atTop
    have hζ_mem_lim : ζ_lim ∈ clarkeSubdiff f (G x₀) :=
      mem_clarkeSubdiff_of_tendsto hy_lim (fun n ↦ hζ_mem (ρ n)) hζ_sub_lim
    have hA_mem_lim : A_lim ∈ clarkeJacobian G x₀ := by
      rw [← hG.isCompact_clarkeJacobian.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨rε, hrε, hCε⟩ := localClarkeHull_subset_thickening hG hR₀_pos hfd₀ (ε / 2)
        (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrε.1
      have h_ev : ∀ n ≥ N, A (ρ n) ∈ clarkeJacobian G x₀ +
          Metric.closedBall (0 : E →L[ℝ] F) (ε / 2) := by
        intro n hn
        have hle : N ≤ ρ n := hn.trans (StrictMono.id_le hρ_mono n)
        have h_rad : min R₀ (1 / ((ρ n : ℝ) + 1)) ≤ rε := by
          refine (min_le_right _ _).trans ?_
          calc 1 / ((ρ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
            _ ≤ rε := hN.le
        have hmono : localClarkeHull G x₀ (min R₀ (1 / ((ρ n : ℝ) + 1))) ⊆
            localClarkeHull G x₀ rε := by
          refine closure_minimal (convexHull_min ?_ (convex_localClarkeHull G x₀ rε))
            isClosed_closure
          rintro _ ⟨z, hz, hdiff, rfl⟩
          exact subset_closure (subset_convexHull ℝ _
            ⟨z, Metric.ball_subset_ball h_rad hz, hdiff, rfl⟩)
        exact hCε (hmono (hA_mem (ρ n)))
      have hclosed_sum : IsClosed (clarkeJacobian G x₀ +
          Metric.closedBall (0 : E →L[ℝ] F) (ε / 2)) :=
        (hG.isCompact_clarkeJacobian.add (isCompact_closedBall 0 (ε / 2))).isClosed
      have hA_in := hclosed_sum.mem_of_tendsto hψ_lim
        (eventually_atTop.mpr ⟨N, h_ev⟩)
      obtain ⟨B, hB, Δ, hΔ, hB_eq⟩ := hA_in
      refine ⟨B, hB, ?_⟩
      rw [← hB_eq, dist_self_add_left]
      exact (mem_closedBall_zero_iff.mp hΔ).trans_lt (half_lt_self hε)
    have heval_lim : Tendsto (fun n ↦ (ζ (ρ n)) ((A (ρ n)) v)) atTop (𝓝 (ζ_lim (A_lim v))) := by
      have hA_sub_lim : Tendsto (fun n ↦ A (ρ n)) atTop (𝓝 A_lim) := hψ_lim
      have hcomp_lim : Tendsto (fun n ↦ (ζ (ρ n)).comp (A (ρ n))) atTop
          (𝓝 (ζ_lim.comp A_lim)) :=
        (hcomp_cont.tendsto (ζ_lim, A_lim)).comp (hζ_sub_lim.prodMk_nhds hA_sub_lim)
      exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hcomp_lim
    have hge_lim : α' ≤ ζ_lim (A_lim v) :=
      ge_of_tendsto heval_lim (Eventually.of_forall fun n ↦ hge (ρ n))
    exact (hsep_P ζ_lim hζ_mem_lim A_lim hA_mem_lim).not_ge (hα_lt'.le.trans hge_lim)
  obtain ⟨δ_f, hδf, r, hr, hbound⟩ := hclose
  obtain ⟨hC_compact, _⟩ := hHull r hr
  have hdir_le : clarkeDirDeriv (f ∘ G) x₀ v ≤ (α' : EReal) := by
    rw [clarkeDirDeriv_def]
    refine ereal_limsup_le ?_
    have hGx_r : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), p.1 ∈ Metric.ball x₀ (r / 2) :=
      tendsto_fst.eventually (Metric.ball_mem_nhds x₀ (half_pos hr.1))
    have ht_small : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
        0 < p.2 ∧ p.2 * ‖v‖ < r / 2 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * ‖v‖ < r / 2 := by
        have hlim : Tendsto (fun t : ℝ ↦ t * ‖v‖) (𝓝[>] (0 : ℝ)) (𝓝 (0 * ‖v‖)) :=
          (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_mul] at hlim
        exact hlim.eventually (Iio_mem_nhds (half_pos hr.1))
      exact tendsto_snd.eventually (p := fun t : ℝ ↦ 0 < t ∧ t * ‖v‖ < r / 2) (hpos.and hlt)
    have hG_ball₁ : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
        G p.1 ∈ Metric.ball (G x₀) δ_f :=
      (tendsto_fst : Tendsto Prod.fst (𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x₀)).eventually
        (hG.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (G x₀) hδf.1))
    have hG_ball₂ : ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
        G (p.1 + p.2 • v) ∈ Metric.ball (G x₀) δ_f := by
      have hmap : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v)
          (𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        have hc : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v)
            (𝓝 (x₀, (0 : ℝ))) (𝓝 (x₀ + (0 : ℝ) • v)) :=
          (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt.tendsto
        rw [zero_smul, add_zero] at hc
        exact hc.mono_left (nhds_prod_eq (x := x₀) (y := (0 : ℝ)) ▸
          Filter.prod_mono_right _ nhdsWithin_le_nhds)
      exact (hG.continuousAt.tendsto.comp hmap).eventually (Metric.ball_mem_nhds (G x₀) hδf.1)
    filter_upwards [hGx_r, ht_small, hG_ball₁, hG_ball₂] with p hp_x hp_t hGp1 hGp2
    have hp_r : p.1 ∈ Metric.ball x₀ r :=
      Metric.ball_subset_ball (half_le_self hr.1.le) hp_x
    have hpv_r : p.1 + p.2 • v ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball] at hp_x ⊢
      calc dist (p.1 + p.2 • v) x₀
          ≤ dist (p.1 + p.2 • v) p.1 + dist p.1 x₀ := dist_triangle _ _ _
        _ = p.2 * ‖v‖ + dist p.1 x₀ := by
            rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hp_t.1.le]
        _ < r / 2 + r / 2 := add_lt_add hp_t.2 hp_x
        _ = r := add_halves r
    obtain ⟨A, hA_mem, hA_eq⟩ := exists_average_fderiv_near hG hLip₀ hfd₀ hae₀ hr hC_compact
      hp_t.1 hp_r hpv_r
    rw [EReal.coe_le_coe_iff]
    by_cases heq : G p.1 = G (p.1 + p.2 • v)
    · have hAv0 : A v = 0 := by
        have hzero : p.2 • (A v) = 0 := by rw [← hA_eq, ← heq, sub_self]
        exact (smul_eq_zero.mp hzero).resolve_left hp_t.1.ne'
      have hGp1_lip : IsLocallyLipschitzWithAt K_f f (G p.1) := by
        have hy_U : U_f ∈ 𝓝 (G p.1) :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball hδf.2 hGp1)) hδf0_sub
        exact (isLocallyLipschitzWithAt_iff).2 ⟨hKf_nn, U_f, hy_U, hLip_f⟩
      obtain ⟨ζ, hζ⟩ := hGp1_lip.nonempty_clarkeSubdiff
      have hbound0 : (0 : ℝ) < α' := by
        have h0 := hbound (G p.1) hGp1 ζ hζ A hA_mem
        simpa [hAv0] using h0
      change ((f (G (p.1 + p.2 • v)) - f (G p.1)) / p.2) ≤ α'
      rw [← heq, sub_self, zero_div]
      exact hbound0.le
    · have hseg_lip : ∀ z ∈ segment ℝ (G p.1) (G (p.1 + p.2 • v)), IsLocallyLipschitzAt f z := by
        intro z hz
        have hz_ball : z ∈ Metric.ball (G x₀) δ_f :=
          (convex_ball (G x₀) δ_f).segment_subset hGp1 hGp2 hz
        have hz_U : U_f ∈ 𝓝 z :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball hδf.2 hz_ball)) hδf0_sub
        exact (isLocallyLipschitzAt_iff).2 ⟨K_f, (isLocallyLipschitzWithAt_iff).2
          ⟨hKf_nn, U_f, hz_U, hLip_f⟩⟩
      obtain ⟨z, hz_open, ζ, hζ_mem, hmv⟩ := exists_mem_openSegment_clarkeSubdiff_eq heq hseg_lip
      have hz_ball : z ∈ Metric.ball (G x₀) δ_f :=
        (convex_ball (G x₀) δ_f).segment_subset hGp1 hGp2 (openSegment_subset_segment _ _ _ hz_open)
      change ((f (G (p.1 + p.2 • v)) - f (G p.1)) / p.2) ≤ α'
      rw [hmv, hA_eq, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hp_t.1.ne']
      exact (hbound z hz_ball ζ hζ_mem A hA_mem).le
  have hcontra : (ξ v : EReal) ≤ (α' : EReal) := (hξ v).trans hdir_le
  exact hα'_lt.not_ge (EReal.coe_le_coe_iff.mp hcontra)

end FiniteDimClarkeJacobian

end OptimizationDynamics.VariationalAnalysis
