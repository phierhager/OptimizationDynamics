/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Transport.MultidimBrenier
import OptimizationDynamics.Dynamics.OptimalTransport.GeneralBarycenters
import OptimizationDynamics.Dynamics.OptimalTransport.WassersteinGradientFlow

/-!
# Verification Suite for Section 23 Checked Entries (`23.05`, `23.10`, `23.14`–`23.16`)

Exercises concrete finite-dimensional and Hilbert-space instantiations of all main results in:
- `OptimizationDynamics.Transport.MultidimBrenier` (`23.05`, `23.10` AC uniqueness),
- `OptimizationDynamics.Dynamics.OptimalTransport.GeneralBarycenters` (`23.10`),
- `OptimizationDynamics.Dynamics.OptimalTransport.WassersteinGradientFlow` (`23.14`–`23.16`).
-/

namespace OptimizationDynamicsTest.WassersteinFlowsChecked

open OptimizationDynamics
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder

private lemma diag_posDef_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  have hdot : star x ⬝ᵥ Matrix.mulVec (Matrix.diagonal ![a, b]) x =
      a * x 0 ^ 2 + b * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hdot]
  rcases hx01 with h0 | h1
  · have hpos : 0 < a * x 0 ^ 2 := mul_pos ha (sq_pos_of_ne_zero h0)
    have hnn : 0 ≤ b * x 1 ^ 2 := mul_nonneg hb.le (sq_nonneg _)
    linarith
  · have hnn : 0 ≤ a * x 0 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have hpos : 0 < b * x 1 ^ 2 := mul_pos hb (sq_pos_of_ne_zero h1)
    linarith

/-- Concrete 2D instantiation of `gaussian_matrix_brenier_transport`, `brenier_mccann_existence`,
and `wasserstein_barycenter_unique_of_abs_continuous` (`23.05` & `23.10`). -/
theorem test_multidim_brenier_and_barycenter_ac :
    let E := EuclideanSpace ℝ (Fin 2)
    let m₁ : E := 0
    let m₂ : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
    let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let μ₁ := multivariateGaussian m₁ Sigma₁
    let μ₂ := multivariateGaussian m₂ Sigma₂
    let S₁ := CFC.sqrt Sigma₁
    let R := CFC.sqrt (S₁ * Sigma₂ * S₁)
    let A := S₁⁻¹ * R * S₁⁻¹
    (A.PosDef ∧ A * Sigma₁ * A = Sigma₂) ∧
      (wassersteinTwoCost μ₁ μ₂).toReal =
        ‖m₁ - m₂‖ ^ 2 + (Sigma₁ + Sigma₂ - (2 : ℝ) • R).trace ∧
      (∃ (D : Set E) (φ : E → ℝ), Convex ℝ D ∧ ConvexOn ℝ D φ ∧
        μ₁ (interior D) = 1 ∧ (∀ᵐ x ∂μ₁, DifferentiableAt ℝ φ x) ∧
        μ₁.map (gradient φ) = μ₂) ∧
      (∀ ν₁ ν₂ : Measure E,
        IsWassersteinBarycenter 0 (fun _ : Fin 2 ↦ (1 : ℝ≥0))
          (fun i ↦ if i = 0 then μ₁ else μ₂) ν₁ →
        IsWassersteinBarycenter 0 (fun _ : Fin 2 ↦ (1 : ℝ≥0))
          (fun i ↦ if i = 0 then μ₁ else μ₂) ν₂ →
        ν₁ = ν₂) := by
  intro E m₁ m₂ Sigma₁ Sigma₂ μ₁ μ₂ S₁ R A
  have hS1 : Sigma₁.PosDef := Matrix.PosDef.one
  have hS2 : Sigma₂.PosDef := diag_posDef_two 4 9 (by norm_num) (by norm_num)
  obtain ⟨hA, hRic, _, _, hμ₁_mom, hμ₂_mom, hμ₁_ac, _, _, hW2⟩ :=
    gaussian_matrix_brenier_transport m₁ m₂ hS1 hS2
  obtain ⟨D, φ, hD, hφ_conv, hD_full, hφ_diff, _, hpush, _, _, _⟩ :=
    brenier_mccann_existence hμ₁_mom hμ₂_mom hμ₁_ac
  refine ⟨⟨hA, hRic⟩, hW2, ⟨D, φ, hD, hφ_conv, hD_full, hφ_diff, hpush⟩,
    fun ν₁ ν₂ h₁ h₂ ↦ ?_⟩
  exact wasserstein_barycenter_unique_of_abs_continuous (d := 2)
    (fun _ : Fin 2 ↦ (1 : ℝ≥0)) (fun i ↦ if i = 0 then μ₁ else μ₂)
    (i₀ := 0) (by norm_num) (by simpa using hμ₁_ac) h₁ h₂

/-- Concrete 2D instantiation of `exists_wasserstein_barycenter_of_proper`,
`agueh_carlier_multimarginal_equivalence`, and `exists_wasserstein_barycenter_hilbert` (`23.10`). -/
theorem test_general_barycenters_2d :
    let E := EuclideanSpace ℝ (Fin 2)
    let Sigma₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Sigma₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let μ₁ := multivariateGaussian (0 : E) Sigma₁
    let μ₂ := multivariateGaussian (0 : E) Sigma₂
    let μ : Fin 2 → Measure E := fun i ↦ if i = 0 then μ₁ else μ₂
    let w : Fin 2 → ℝ≥0 := fun _ ↦ 1
    ∃! ν : Measure E, IsWassersteinBarycenter (0 : E) w μ ν ∧
      wassersteinBarycenterObjective w μ ν < ∞ := by
  intro E Sigma₁ Sigma₂ μ₁ μ₂ μ w
  have hS1 : Sigma₁.PosDef := Matrix.PosDef.one
  have hS2 : Sigma₂.PosDef := diag_posDef_two 4 9 (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, hμ₁_mom, hμ₂_mom, hμ₁_ac, _, _, _⟩ :=
    gaussian_matrix_brenier_transport (0 : E) (0 : E) hS1 hS2
  have hμ : ∀ i : Fin 2, μ i ∈ secondMomentProbabilities (0 : E) := by
    intro i; fin_cases i <;> simpa [μ] using (by first | exact hμ₁_mom | exact hμ₂_mom)
  obtain ⟨ν_prop, hbar_prop, hfin_prop⟩ :=
    exists_wasserstein_barycenter_of_proper (0 : E) w μ hμ
  obtain ⟨γStar, _, _, hJ_lt, hbar_ac, heq⟩ :=
    agueh_carlier_multimarginal_equivalence (0 : E) w (by simp [w]) μ hμ
  obtain ⟨ν_hilb, hbar_hilb, _⟩ := exists_wasserstein_barycenter_hilbert (0 : E) w μ hμ
  have h_eq1 : ((γStar : Measure (Fin 2 → E)).map (hilbertBarycentricMap w)) = ν_prop :=
    wasserstein_barycenter_unique_of_abs_continuous w μ (i₀ := 0) (by norm_num)
      (by simpa [μ] using hμ₁_ac) hbar_ac hbar_prop
  have h_eq2 : ν_hilb = ν_prop :=
    wasserstein_barycenter_unique_of_abs_continuous w μ (i₀ := 0) (by norm_num)
      (by simpa [μ] using hμ₁_ac) hbar_hilb hbar_prop
  refine ⟨ν_prop, ⟨hbar_prop, hfin_prop⟩, fun ν ⟨hbar, _⟩ ↦ ?_⟩
  have _ : wassersteinBarycenterObjective w μ ((γStar : Measure (Fin 2 → E)).map
      (hilbertBarycentricMap w)) < ∞ := heq ▸ hJ_lt
  have _ : ν_hilb = ν_prop := h_eq2
  have _ : ((γStar : Measure (Fin 2 → E)).map (hilbertBarycentricMap w)) = ν_prop := h_eq1
  exact wasserstein_barycenter_unique_of_abs_continuous w μ (i₀ := 0) (by norm_num)
    (by simpa [μ] using hμ₁_ac) hbar hbar_prop

private noncomputable def diracW2 (c : ℝ) : WassersteinTwoProbability (0 : ℝ) where
  toProbabilityMeasure := (Measure.dirac c).toProbabilityMeasure
  finiteMoment := by
    change ∫⁻ x : ℝ, edist x 0 ^ 2 ∂(Measure.dirac c) < ∞
    rw [lintegral_dirac' _ (by fun_prop)]
    exact ENNReal.pow_lt_top (edist_lt_top c 0)

/-- Concrete quadratic potential + interaction Wasserstein gradient flows, McCann negative
curvature, and exponential convergence to equilibrium (`23.14`–`23.16`). -/
theorem test_wasserstein_gradient_flows :
    let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let μ₀ : WassersteinTwoProbability (0 : ℝ) := diracW2 1
    let μStar : WassersteinTwoProbability (0 : ℝ) := diracW2 0
    (∀ μ ν : WassersteinTwoProbability (0 : ℝ), ∀ t : unitInterval,
      (∫ x, V x ∂((WassersteinTwoProbability.couplingInterpolation μ ν
          (WassersteinTwoProbability.optimalPlan μ ν)
          (WassersteinTwoProbability.isCoupling_optimalPlan μ ν) t).toProbabilityMeasure :
            Measure ℝ)) ≤
        (1 - (t : ℝ)) * (∫ x, V x ∂(μ.toProbabilityMeasure : Measure ℝ)) +
          (t : ℝ) * (∫ x, V x ∂(ν.toProbabilityMeasure : Measure ℝ)) -
          (-1 : ℝ) / 2 * (t : ℝ) * (1 - (t : ℝ)) * dist μ ν ^ 2) ∧
    (∃ U : ℝ → WassersteinTwoProbability (0 : ℝ), U 0 = μ₀ ∧
      IsMetricEVI (fun μ ↦ ∫ x, V x ∂(μ.toProbabilityMeasure : Measure ℝ)) univ 1 U ∧
      ∀ t ≥ 0, dist (U t) μStar ^ 2 ≤ Real.exp (-2 * t) * dist μ₀ μStar ^ 2) ∧
    (∃ U : ℝ → WassersteinTwoProbability (0 : ℝ), U 0 = μ₀ ∧
      IsMetricEVI (fun μ ↦ (∫ x, V x ∂(μ.toProbabilityMeasure : Measure ℝ)) +
        interactionEnergy V (0 : ℝ) μ) univ 1 U) := by
  intro V μ₀ μStar
  have hV_cont : Continuous V := by fun_prop
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ by positivity
  have hV_bd : ∀ x, V x ≤ 1 * (1 + dist x 0 ^ 2) := fun x ↦ by
    dsimp only [V]
    rw [Real.dist_eq, sub_zero, sq_abs]
    linarith [sq_nonneg x]
  have hV_cvx_1 : ConvexOn ℝ univ (fun x : ℝ ↦ V x - 1 / 2 * dist x 0 ^ 2) := by
    have h0 : (fun x : ℝ ↦ V x - 1 / 2 * dist x 0 ^ 2) = fun _ ↦ (0 : ℝ) := by
      funext x; dsimp only [V]; rw [Real.dist_eq, sub_zero, sq_abs]; ring
    rw [h0]
    exact convexOn_const 0 convex_univ
  have hV_cvx_neg : ConvexOn ℝ univ (fun x : ℝ ↦ V x - (-1 : ℝ) / 2 * dist x 0 ^ 2) := by
    have hsq : (fun x : ℝ ↦ V x - (-1 : ℝ) / 2 * dist x 0 ^ 2) = fun x : ℝ ↦ x ^ 2 := by
      funext x; dsimp only [V]; rw [Real.dist_eq, sub_zero, sq_abs]; ring
    rw [hsq]
    exact Even.convexOn_pow (by decide : Even 2)
  have hg_sub : ∀ x y : ℝ, V x - V y ≤ inner ℝ x (x - y) := fun x y ↦ by
    dsimp only [V]
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    nlinarith [sq_nonneg (x - y)]
  have hg_m : StronglyMeasurable (fun x : ℝ ↦ x) := continuous_id.stronglyMeasurable
  have hg_lp2 : MemLp (fun x : ℝ ↦ x) 2 (μ₀.toProbabilityMeasure : Measure ℝ) := by
    refine MemLp.of_bound hg_m.aestronglyMeasurable 1 ?_
    change ∀ᵐ x : ℝ ∂(Measure.dirac (1 : ℝ)), ‖x‖ ≤ 1
    rw [ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))]
    norm_num
  have hgW_m : StronglyMeasurable (fun x : ℝ ↦ x) := hg_m
  have hgW_lp2 : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2
      ((μ₀.toProbabilityMeasure : Measure ℝ).prod
        (μ₀.toProbabilityMeasure : Measure ℝ)) := by
    refine MemLp.of_bound
      (continuous_fst.sub continuous_snd).stronglyMeasurable.aestronglyMeasurable 0 ?_
    change ∀ᵐ p : ℝ × ℝ ∂((Measure.dirac (1 : ℝ)).prod (Measure.dirac (1 : ℝ))),
      ‖p.1 - p.2‖ ≤ 0
    rw [Measure.dirac_prod_dirac, ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))]
    simp
  have hmccann : ∀ μ ν : WassersteinTwoProbability (0 : ℝ), ∀ t : unitInterval,
      (∫ x, V x ∂((WassersteinTwoProbability.couplingInterpolation μ ν
          (WassersteinTwoProbability.optimalPlan μ ν)
          (WassersteinTwoProbability.isCoupling_optimalPlan μ ν) t).toProbabilityMeasure :
            Measure ℝ)) ≤
        (1 - (t : ℝ)) * (∫ x, V x ∂(μ.toProbabilityMeasure : Measure ℝ)) +
          (t : ℝ) * (∫ x, V x ∂(ν.toProbabilityMeasure : Measure ℝ)) -
          (-1 : ℝ) / 2 * (t : ℝ) * (1 - (t : ℝ)) * dist μ ν ^ 2 :=
    fun μ ν t ↦ potential_mccann_geodesic_convex_of_lambda_convex 0 hV_cont hV_nn 1 hV_bd
      hV_cvx_neg μ ν t
  obtain ⟨step, _, hU0, hUEVI, _, _⟩ :=
    exists_wasserstein_potential_gradient_flow 0 hV_cont hV_nn 1 hV_bd (κ := 1) (by norm_num)
      hV_cvx_1 hg_sub μ₀ hg_m hg_lp2
  have hS : (wassersteinTwoAnchoredGeodesicSpace (0 : ℝ)).InterpClosed univ :=
    fun _ _ _ _ _ _ _ _ ↦ trivial
  have hφ_cvx := potential_strong_geodesic_convex_of_lambda_convex 0 hV_cont hV_nn 1 hV_bd
    (κ := 1) (by norm_num) hV_cvx_1
  have hmin : ∀ z : WassersteinTwoProbability (0 : ℝ), z ∈ univ →
      (∫ x, V x ∂(μStar.toProbabilityMeasure : Measure ℝ)) ≤
        ∫ x, V x ∂(z.toProbabilityMeasure : Measure ℝ) := fun z _ ↦ by
    have hμS : (∫ x, V x ∂(μStar.toProbabilityMeasure : Measure ℝ)) = 0 := by
      change ∫ x : ℝ, V x ∂(Measure.dirac (0 : ℝ)) = 0
      rw [integral_dirac' V (0 : ℝ) hV_cont.stronglyMeasurable]
      dsimp only [V]; ring
    rw [hμS]
    exact integral_nonneg hV_nn
  obtain ⟨_, _, h_eq⟩ :=
    wasserstein_lambda_convex_evi_contraction_and_equilibrium 0 hUEVI hUEVI
  have h_decay : ∀ t ≥ 0, dist (minimizingMovementLimit step μ₀ t) μStar ^ 2 ≤
      Real.exp (-2 * t) * dist μ₀ μStar ^ 2 := fun t ht ↦ by
    simpa [hU0] using h_eq hS hφ_cvx (mem_univ μStar) hmin t ht
  have hW_bd : ∀ u : ℝ, V u ≤ 1 * (1 + ‖u‖ ^ 2) := fun u ↦ by
    dsimp only [V]; rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg u]
  have hW_cvx : ConvexOn ℝ univ V := by
    have hEq : V = fun u : ℝ ↦ (1 / 2 : ℝ) • (u ^ 2) := by
      funext u; dsimp only [V, smul_eq_mul]; ring
    rw [hEq]
    exact (Even.convexOn_pow (by decide : Even 2)).smul (by norm_num)
  obtain ⟨Uint, hUint0, hUintEVI, _⟩ :=
    exists_wasserstein_interaction_gradient_flow 0 hV_cont hV_nn 1 hV_bd (κ := 1) (by norm_num)
      hV_cvx_1 hV_cont hV_nn 1 hW_bd hW_cvx hg_sub hg_sub μ₀ hg_m hg_lp2 hgW_m hgW_lp2
  exact ⟨hmccann, ⟨minimizingMovementLimit step μ₀, hU0, hUEVI, h_decay⟩,
    ⟨Uint, hUint0, hUintEVI⟩⟩

/-- Concrete extended-metric EVI contraction test (`23.14`). -/
theorem test_extended_metric_evi_contraction
    {Z : Type*} [MetricSpace Z] {φ : Z → ℝ≥0∞} {κ : ℝ} {u v : ℝ → Z}
    (hu : IsExtendedMetricEVI φ κ u) (hv : IsExtendedMetricEVI φ κ v)
    (h0 : u 0 = v 0) : ∀ t ≥ 0, u t = v t :=
  (extended_metric_evi_contraction_and_uniqueness hu hv).2 h0

end OptimizationDynamicsTest.WassersteinFlowsChecked
