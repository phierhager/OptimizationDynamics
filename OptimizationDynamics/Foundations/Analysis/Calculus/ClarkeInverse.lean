/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeJacobian
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance

/-!
# Clarke's inverse function theorem (`2.12`)

Builds on `ClarkeJacobian` (`clarkeSubdiff_comp_clarkeJacobian` and local generalized Jacobian
hull approximations) to prove Clarke's inverse function theorem (`clarke_inverse_function`):
if `G : E → E` on a finite-dimensional real normed space is locally Lipschitz at `x₀` and every
matrix in `clarkeJacobian G x₀` is bijective, then `G` admits a locally Lipschitz local inverse
`H` mapping an open ball around `G x₀` into an open ball around `x₀`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace OptimizationDynamics.VariationalAnalysis

section ClarkeInverse

/-- **Clarke inverse function theorem** `[clarke1990]`:
if `G : E → E` on a finite-dimensional real normed space is locally Lipschitz at `x₀` and
every `A ∈ ∂_C G(x₀)` is bijective, then `G` admits a locally Lipschitz local inverse `H`
mapping an open ball around `G x₀` into a ball around `x₀`. -/
@[main_result, cite clarke1990 "Theorem 7.1.1, Clarke inverse function theorem"]
theorem clarke_inverse_function {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : ℝ} {G : E → E} {x₀ : E}
    (hG : IsLocallyLipschitzMapWithAt K G x₀)
    (hreg : ∀ A ∈ clarkeJacobian G x₀, Function.Bijective A) :
    ∃ δ > 0, ∃ r > 0, ∃ L : ℝ≥0, ∃ H : E → E,
      (∀ x ∈ Metric.ball x₀ δ, G x ∈ Metric.ball (G x₀) r → H (G x) = x) ∧
      (∀ y ∈ Metric.ball (G x₀) r, H y ∈ Metric.ball x₀ δ ∧ G (H y) = y) ∧
      LipschitzOnWith L H (Metric.ball (G x₀) r) := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    have hK_prod : IsCompact (clarkeJacobian G x₀ ×ˢ Metric.sphere (0 : E) 1) :=
      hG.isCompact_clarkeJacobian.prod (isCompact_sphere (0 : E) 1)
    have hne_sph : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨w, hw⟩ := exists_ne (0 : E)
      refine ⟨‖w‖⁻¹ • w, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hne_prod : (clarkeJacobian G x₀ ×ˢ Metric.sphere (0 : E) 1).Nonempty :=
      hG.nonempty_clarkeJacobian.prod hne_sph
    have hcont_eval : Continuous (fun p : (E →L[ℝ] E) × E ↦ ‖p.1 p.2‖) :=
      (continuous_fst.clm_apply continuous_snd).norm
    obtain ⟨⟨A_min, v_min⟩, ⟨hAmin, hvmin⟩, hmin_le⟩ :=
      hK_prod.exists_isMinOn hne_prod hcont_eval.continuousOn
    let c : ℝ := ‖A_min v_min‖
    have hc_pos : 0 < c := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hv0 : v_min = 0 := (hreg A_min hAmin).1 (by simpa using h0)
      have hvnorm : ‖v_min‖ = 1 := mem_sphere_zero_iff_norm.mp hvmin
      simp [hv0] at hvnorm
    have hc_bound : ∀ A ∈ clarkeJacobian G x₀, ∀ v : E, c * ‖v‖ ≤ ‖A v‖ := by
      intro A hA v
      by_cases hv : v = 0
      · simp [hv]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u := ‖v‖⁻¹ • v
      have hu_sph : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hle : c ≤ ‖A u‖ := hmin_le (mk_mem_prod hA hu_sph)
      have hAu : ‖A u‖ = ‖v‖⁻¹ * ‖A v‖ := by
        simp [u, A.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      rw [hAu, le_inv_mul_iff₀ hv_pos] at hle
      simpa [mul_comm] using hle
    obtain ⟨R₀, hR₀_pos, hLip₀, hfd₀, hae₀, hHull⟩ := isCompact_localClarkeHull hG
    obtain ⟨r₀, hr₀, hC_sub⟩ := localClarkeHull_subset_thickening hG hR₀_pos hfd₀ (c / 2)
      (half_pos hc_pos)
    obtain ⟨hC_compact, _⟩ := hHull r₀ hr₀
    have hC_lower : ∀ A ∈ localClarkeHull G x₀ r₀, ∀ v : E, (c / 2) * ‖v‖ ≤ ‖A v‖ := by
      intro A hA v
      obtain ⟨A₀, hA₀, Δ, hΔ, rfl⟩ := hC_sub hA
      have hΔ_norm : ‖Δ‖ ≤ c / 2 := mem_closedBall_zero_iff.mp hΔ
      have hA₀_low := hc_bound A₀ hA₀ v
      have hΔv : ‖Δ v‖ ≤ (c / 2) * ‖v‖ := (Δ.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg v))
      rw [add_apply]
      have htri : ‖A₀ v‖ ≤ ‖A₀ v + Δ v‖ + ‖Δ v‖ := by
        calc ‖A₀ v‖ = ‖(A₀ v + Δ v) - Δ v‖ := by abel_nf
          _ ≤ ‖A₀ v + Δ v‖ + ‖Δ v‖ := norm_sub_le _ _
      linarith
    have hC_bij : ∀ A ∈ localClarkeHull G x₀ r₀, Function.Bijective A := by
      intro A hA
      have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        have hlow := hC_lower A hA v
        have h0 : (c / 2) * ‖v‖ ≤ 0 := by
          calc (c / 2) * ‖v‖ ≤ ‖A v‖ := hlow
            _ = 0 := by rw [show A v = 0 from hv, norm_zero]
        exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 (half_pos hc_pos))
          (norm_nonneg v))
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hG_exp : ∀ x₁ ∈ Metric.ball x₀ r₀, ∀ x₂ ∈ Metric.ball x₀ r₀,
        (c / 2) * ‖x₁ - x₂‖ ≤ ‖G x₁ - G x₂‖ := by
      intro x₁ hx₁ x₂ hx₂
      by_cases hx_eq : x₁ = x₂
      · simp [hx_eq]
      have hx_add : x₂ + (1 : ℝ) • (x₁ - x₂) ∈ Metric.ball x₀ r₀ := by
        simpa [one_smul] using hx₁
      obtain ⟨A, hA_mem, hA_eq⟩ := exists_average_fderiv_near hG hLip₀ hfd₀ hae₀ hr₀ hC_compact
        one_pos hx₂ hx_add
      rw [one_smul, add_sub_cancel] at hA_eq
      rw [hA_eq, one_smul]
      exact hC_lower A hA_mem (x₁ - x₂)
    let δ : ℝ := r₀ / 2
    have hδ_pos : 0 < δ := half_pos hr₀.1
    have hclosed_sub : Metric.closedBall x₀ δ ⊆ Metric.ball x₀ r₀ :=
      Metric.closedBall_subset_ball (half_lt_self hr₀.1)
    have hclosed_sub_R₀ : Metric.closedBall x₀ δ ⊆ Metric.ball x₀ R₀ :=
      hclosed_sub.trans (Metric.ball_subset_ball hr₀.2)
    let e := toEuclideanSpaceEquiv E
    let M₁ : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ + 1
    let M₂ : ℝ := ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ + 1
    have hM₁_ge : 1 ≤ M₁ := le_add_of_nonneg_left (norm_nonneg _)
    have hM₂_ge : 1 ≤ M₂ := le_add_of_nonneg_left (norm_nonneg _)
    have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge
    have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂_ge
    have he_low : ∀ z : E, ‖z‖ ≤ M₁ * ‖e z‖ := by
      intro z
      calc ‖z‖ = ‖e.symm (e z)‖ := by simp
        _ ≤ ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ * ‖e z‖ :=
            e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ M₁ * ‖e z‖ := by gcongr; linarith
    have he_upp : ∀ z : E, ‖e z‖ ≤ M₂ * ‖z‖ := by
      intro z
      calc ‖e z‖ ≤ ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ * ‖z‖ :=
            e.toContinuousLinearMap.le_opNorm z
        _ ≤ M₂ * ‖z‖ := by gcongr; linarith
    let r : ℝ := (c / (4 * M₁ * M₂)) * δ
    have hr_pos : 0 < r := by positivity
    have hsurj : ∀ y ∈ Metric.ball (G x₀) r, ∃ x ∈ Metric.ball x₀ δ, G x = y := by
      intro y hy
      let f_y : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖e (z - y)‖ ^ 2
      have hf_y_strict : ∀ z : E,
          HasStrictFDerivAt f_y ((innerSL ℝ (e (z - y))).comp e.toContinuousLinearMap) z := by
        intro z
        have hlin : HasStrictFDerivAt (fun w : E ↦ e (w - y)) e.toContinuousLinearMap z := by
          have hsub : HasStrictFDerivAt (fun w : E ↦ w - y) (ContinuousLinearMap.id ℝ E) z :=
            (hasStrictFDerivAt_id z).sub_const y
          simpa [ContinuousLinearMap.comp_id] using
            e.toContinuousLinearMap.hasStrictFDerivAt.comp z hsub
        have hsq : HasStrictFDerivAt (fun u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
            (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ (e (z - y))) (e (z - y)) := by
          have hnorm := (hasStrictFDerivAt_norm_sq (e (z - y))).const_smul (1 / 2 : ℝ)
          convert hnorm using 1
          ext w
          simp
        simpa [f_y, Function.comp_def] using hsq.comp z hlin
      let ψ : E → ℝ := f_y ∘ G
      have hψ_cont : ContinuousOn ψ (Metric.closedBall x₀ δ) := by
        refine (Continuous.continuousOn ?_).comp
          (hLip₀.continuousOn.mono hclosed_sub_R₀) (fun _ _ ↦ mem_univ _)
        exact continuous_const.mul
          ((e.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)
      obtain ⟨x_min, hx_min_cb, hx_min_le⟩ :=
        (isCompact_closedBall x₀ δ).exists_isMinOn (Metric.nonempty_closedBall.mpr hδ_pos.le)
          hψ_cont
      have hy_dist : ‖G x₀ - y‖ < r := by
        rw [norm_sub_rev]
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hψ_x₀ : ψ x₀ < (1 / 2 : ℝ) * ((c / (4 * M₁)) * δ) ^ 2 := by
        dsimp [ψ, f_y]
        have h1 : ‖e (G x₀ - y)‖ < (c / (4 * M₁)) * δ := by
          calc ‖e (G x₀ - y)‖ ≤ M₂ * ‖G x₀ - y‖ := he_upp _
            _ < M₂ * r := mul_lt_mul_of_pos_left hy_dist hM₂_pos
            _ = (c / (4 * M₁)) * δ := by dsimp [r]; field_simp
        have h1_sq : ‖e (G x₀ - y)‖ ^ 2 < ((c / (4 * M₁)) * δ) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (e (G x₀ - y))]) h1
        linarith
      have hx_not_sph : x_min ∉ Metric.sphere x₀ δ := by
        intro hx_sph
        have hx_dist : ‖x_min - x₀‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hx_sph
        have hx_b0 : x_min ∈ Metric.ball x₀ r₀ := hclosed_sub hx_min_cb
        have hx₀_b0 : x₀ ∈ Metric.ball x₀ r₀ := Metric.mem_ball_self hr₀.1
        have hG_low : (c / 2) * δ ≤ ‖G x_min - G x₀‖ := by
          have h1 := hG_exp x_min hx_b0 x₀ hx₀_b0
          rwa [hx_dist] at h1
        have hGy_low : (c / 4) * δ ≤ ‖G x_min - y‖ := by
          have h_r_le : r ≤ (c / 4) * δ := by
            dsimp [r]
            have hM12 : (1 : ℝ) ≤ M₁ * M₂ := one_le_mul_of_one_le_of_one_le hM₁_ge hM₂_ge
            have hdiv : (4 : ℝ) ≤ 4 * (M₁ * M₂) := by linarith
            have : c / (4 * M₁ * M₂) ≤ c / 4 := by
              rw [mul_assoc]
              exact div_le_div_of_nonneg_left hc_pos.le (by positivity) hdiv
            exact mul_le_mul_of_nonneg_right this hδ_pos.le
          have htri : ‖G x_min - G x₀‖ ≤ ‖G x_min - y‖ + ‖G x₀ - y‖ := by
            calc ‖G x_min - G x₀‖ = ‖(G x_min - y) - (G x₀ - y)‖ := by abel_nf
              _ ≤ ‖G x_min - y‖ + ‖G x₀ - y‖ := norm_sub_le _ _
          linarith
        have he_min_low : (c / (4 * M₁)) * δ ≤ ‖e (G x_min - y)‖ := by
          have h1 := he_low (G x_min - y)
          have hdiv : ((c / 4) * δ) / M₁ ≤ ‖e (G x_min - y)‖ := by
            rw [div_le_iff₀ hM₁_pos]
            calc (c / 4) * δ ≤ ‖G x_min - y‖ := hGy_low
              _ ≤ M₁ * ‖e (G x_min - y)‖ := h1
              _ = ‖e (G x_min - y)‖ * M₁ := mul_comm _ _
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
        have hψ_sph : (1 / 2 : ℝ) * ((c / (4 * M₁)) * δ) ^ 2 ≤ ψ x_min := by
          dsimp [ψ, f_y]
          have hpos_lhs : 0 ≤ (c / (4 * M₁)) * δ := by positivity
          have hsq : ((c / (4 * M₁)) * δ) ^ 2 ≤ ‖e (G x_min - y)‖ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (e (G x_min - y)), hpos_lhs]) he_min_low
          linarith
        have hle_x₀ : ψ x_min ≤ ψ x₀ := hx_min_le (Metric.mem_closedBall_self hδ_pos.le)
        linarith
      have hx_ball : x_min ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hx_min_cb
        rw [Metric.mem_sphere] at hx_not_sph
        exact lt_of_le_of_ne hx_min_cb hx_not_sph
      have hx_local_min : IsLocalMin ψ x_min :=
        hx_min_le.isLocalMin (Metric.closedBall_mem_nhds_of_mem hx_ball)
      have h0_clarke : (0 : E →L[ℝ] ℝ) ∈ clarkeSubdiff ψ x_min :=
        zero_mem_clarkeSubdiff_of_isLocalMin hx_local_min
      have hG_lip_min : IsLocallyLipschitzMapWithAt K G x_min := by
        refine ⟨hG.1, Metric.ball x₀ R₀, ?_, ?_⟩
        · exact Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr₀.2 (hclosed_sub hx_min_cb))
        · intro u hu v hv
          have hd : dist (G u) (G v) ≤ K * dist u v := hLip₀.dist_le_mul u hu v hv
          simpa only [dist_eq_norm] using hd
      have hf_strict_min := hf_y_strict (G x_min)
      obtain ⟨Kf, hf_with_min⟩ := hf_strict_min.isLocallyLipschitzAt
      have h0_chain := clarkeSubdiff_comp_clarkeJacobian hG_lip_min hf_with_min h0_clarke
      let ζ₀ : StrongDual ℝ E := (innerSL ℝ (e (G x_min - y))).comp e.toContinuousLinearMap
      have hP_eq : {ξ : E →L[ℝ] ℝ |
          ∃ ζ ∈ clarkeSubdiff f_y (G x_min), ∃ A ∈ clarkeJacobian G x_min, ξ = ζ.comp A} =
          (fun A : E →L[ℝ] E ↦ ζ₀.comp A) '' clarkeJacobian G x_min := by
        ext ξ
        rw [hf_strict_min.clarkeSubdiff_eq_singleton]
        simp [ζ₀, eq_comm]
      have hM_conv : Convex ℝ ((fun A : E →L[ℝ] E ↦ ζ₀.comp A) '' clarkeJacobian G x_min) :=
        (convex_clarkeJacobian G x_min).linear_image
          (ContinuousLinearMap.compL ℝ E E ℝ ζ₀).toLinearMap
      rw [hP_eq, hM_conv.convexHull_eq] at h0_chain
      obtain ⟨A, hA_min, hζA0⟩ := h0_chain
      have hA_hull : A ∈ localClarkeHull G x₀ r₀ := by
        have hlim_sub : limitingJacobians G x_min ⊆ localClarkeHull G x₀ r₀ := by
          rintro B ⟨u, hu_lim, hu_diff, hu_fd⟩
          have hu_r₀ : ∀ᶠ n in atTop, u n ∈ Metric.ball x₀ r₀ :=
            hu_lim.eventually (Metric.isOpen_ball.mem_nhds (hclosed_sub hx_min_cb))
          have hmem_ev : ∀ᶠ n in atTop, fderiv ℝ G (u n) ∈ localClarkeHull G x₀ r₀ := by
            filter_upwards [hu_r₀] with n hn
            exact subset_closure (subset_convexHull ℝ _ ⟨u n, hn, hu_diff n, rfl⟩)
          exact isClosed_closure.mem_of_tendsto hu_fd hmem_ev
        exact closure_minimal (convexHull_min hlim_sub (convex_localClarkeHull G x₀ r₀))
          isClosed_closure hA_min
      have hA_surj : Function.Surjective A := (hC_bij A hA_hull).2
      have hζ₀_zero : ζ₀ = 0 := by
        ext w
        obtain ⟨u, rfl⟩ := hA_surj w
        have h := congrArg (fun ξ : StrongDual ℝ E ↦ ξ u) hζA0
        simpa using h
      have he_zero : e (G x_min - y) = 0 := by
        have h := congrArg (fun ξ : StrongDual ℝ E ↦ ξ (G x_min - y)) hζ₀_zero
        change ζ₀ (G x_min - y) = 0 at h
        rw [show ζ₀ (G x_min - y) = ‖e (G x_min - y)‖ ^ 2 by
          simp [ζ₀, ← inner_sub_left]] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      have hGxy : G x_min = y := sub_eq_zero.mp (e.injective (by simpa using he_zero))
      exact ⟨x_min, hx_ball, hGxy⟩
    classical
    let H : E → E := fun y ↦
      if hy : y ∈ Metric.ball (G x₀) r then (hsurj y hy).choose else x₀
    let L : ℝ≥0 := ⟨2 / c, by positivity⟩
    refine ⟨δ, hδ_pos, r, hr_pos, L, H, ?_, ?_, ?_⟩
    · intro x hx hGx
      have hH_spec := (hsurj (G x) hGx).choose_spec
      have hH_eq : H (G x) = (hsurj (G x) hGx).choose := by
        dsimp [H]; split_ifs; rfl
      rw [hH_eq]
      have hlow := hG_exp (hsurj (G x) hGx).choose
        (hclosed_sub (Metric.ball_subset_closedBall hH_spec.1))
        x (hclosed_sub (Metric.ball_subset_closedBall hx))
      rw [hH_spec.2, sub_self, norm_zero] at hlow
      have hnorm0 : ‖(hsurj (G x) hGx).choose - x‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlow (half_pos hc_pos)) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    · intro y hy
      have hH_eq : H y = (hsurj y hy).choose := by
        dsimp [H]; split_ifs; rfl
      rw [hH_eq]
      exact (hsurj y hy).choose_spec
    · intro y₁ hy₁ y₂ hy₂
      have h1 := (hsurj y₁ hy₁).choose_spec
      have h2 := (hsurj y₂ hy₂).choose_spec
      have hH₁ : H y₁ = (hsurj y₁ hy₁).choose := by
        dsimp [H]; split_ifs; rfl
      have hH₂ : H y₂ = (hsurj y₂ hy₂).choose := by
        dsimp [H]; split_ifs; rfl
      rw [hH₁, hH₂, edist_dist, edist_dist]
      have hlow := hG_exp (hsurj y₁ hy₁).choose
        (hclosed_sub (Metric.ball_subset_closedBall h1.1))
        (hsurj y₂ hy₂).choose
        (hclosed_sub (Metric.ball_subset_closedBall h2.1))
      rw [h1.2, h2.2, ← dist_eq_norm, ← dist_eq_norm] at hlow
      have hle_dist : dist (hsurj y₁ hy₁).choose (hsurj y₂ hy₂).choose ≤ (2 / c) * dist y₁ y₂ := by
        calc dist (hsurj y₁ hy₁).choose (hsurj y₂ hy₂).choose
            = (2 / c) * ((c / 2) * dist (hsurj y₁ hy₁).choose (hsurj y₂ hy₂).choose) := by
                field_simp
          _ ≤ (2 / c) * dist y₁ y₂ := by gcongr
      calc ENNReal.ofReal (dist (hsurj y₁ hy₁).choose (hsurj y₂ hy₂).choose)
          ≤ ENNReal.ofReal ((2 / c) * dist y₁ y₂) := ENNReal.ofReal_le_ofReal hle_dist
        _ = (L : ENNReal) * ENNReal.ofReal (dist y₁ y₂) := by
            change ENNReal.ofReal ((L : ℝ) * dist y₁ y₂) = _
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, one_pos, 1, one_pos, 0, fun _ ↦ x₀, fun x _ _ ↦ Subsingleton.elim _ _,
      fun y _ ↦ ⟨Metric.mem_ball_self one_pos, Subsingleton.elim _ _⟩, ?_⟩
    intro y₁ _ y₂ _
    simp

end ClarkeInverse

end OptimizationDynamics.VariationalAnalysis
