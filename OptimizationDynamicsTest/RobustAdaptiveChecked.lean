/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalGradient.AdaptiveGeneral
import OptimizationDynamics.Convex.RobustSDPAndAARC
import OptimizationDynamics.Convex.GeneralWassersteinDRO

/-!
# Regression tests for `5.15`, `5.19`, `5.23`, and `5.24`

Concrete instantiations and `#print axioms` audits for all 15 `@[main_result]` declarations
across `AdaptiveGeneral`, `RobustSDPAndAARC`, and `GeneralWassersteinDRO`.
-/

open MeasureTheory Set Matrix Finset
open scoped InnerProductSpace ENNReal

section AdaptiveTests

open OptimizationDynamics OptimizationDynamics.AdaptiveGeneral

/-- Concrete `5.15` nonconvex adaptive proximal gradient stationary residual test on `ℝ`:
constant stationary sequence at `0` for `f(x) = x^2 / 2`, `g = 0`, `s = univ`. -/
theorem ex_adaptive_prox_grad_nonconvex_stationary :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := fun _ ↦ 0
    let F : ℝ → ℝ := fun x ↦ x
    let x : ℕ → ℝ := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1
    ∃ k < 2, ∃ ξ : ℝ,
      ξ - F (x (k + 1)) ∈ subdifferentialOn g univ (x (k + 1)) ∧
      ‖ξ‖ ^ 2 ≤ 2 * (1 + (1 : ℝ)) ^ 2 * (f (x 0) + g (x 0) - 0) /
        ∑ j ∈ range 2, lam j := by
  have hres : (subdifferentialOn (fun _ : ℝ ↦ (0 : ℝ)) univ).IsResolvent 1 (fun x ↦ x) := by
    intro y
    refine (SetValuedOperator.mem_resolvent_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr ?_
    refine ⟨mem_univ y, fun z _ ↦ ?_⟩
    simp
  have had : IsNonconvexAdaptiveProxSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ 0) (fun x ↦ x)
      univ 1 (fun _ ↦ 0) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨fun x ↦ x, hres, by
      simp [Splitting.forwardBackwardStep]⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
  exact (proximalGradient_adaptive_nonconvex_stationary_le (fLow := 0) (N := 2)
    (by norm_num) (Set.mem_univ 0) had (fun _ ↦ by positivity) (by omega)).2

/-- Concrete `5.15` adaptive proximal-PL geometric decay test on `ℝ` for `f(x) = x^2 / 2`. -/
theorem ex_adaptive_prox_grad_pl_linear :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let g : ℝ → ℝ := fun _ ↦ 0
    let x : ℕ → ℝ := fun _ ↦ 0
    f (x 3) + g (x 3) - 0 ≤
      (1 / (1 + (1 : ℝ) * 1 / (1 + 1) ^ 2)) ^ 3 * (f (x 0) + g (x 0) - 0) := by
  have hres : (subdifferentialOn (fun _ : ℝ ↦ (0 : ℝ)) univ).IsResolvent 1 (fun x ↦ x) := by
    intro y
    refine (SetValuedOperator.mem_resolvent_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr ?_
    refine ⟨mem_univ y, fun z _ ↦ ?_⟩
    simp
  have had : IsNonconvexAdaptiveProxSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ 0) (fun x ↦ x)
      univ 1 (fun _ ↦ 0) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨fun x ↦ x, hres, by
      simp [Splitting.forwardBackwardStep]⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
  exact proximalGradient_adaptive_pl_le (μ := 1) (cLam := 1) (fStar := 0)
    (by norm_num) (by norm_num) (by norm_num) (Set.mem_univ 0) had (fun _ ↦ le_rfl)
    (fun _ ↦ by positivity) (fun _ g _ ↦ by
      simp only [sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg g]) 3

/-- Concrete `5.19` nonlinear adaptive primal–dual ergodic gap test on `ℝ × ℝ`. -/
theorem ex_adaptive_nonlinear_pd_ergodic_gap :
    let G : ℝ → ℝ := fun _ ↦ 0
    let H : ℝ → ℝ := fun _ ↦ 0
    let Tx : ℝ → ℝ → ℝ := fun _ y ↦ y
    let Ty : ℝ → ℝ → ℝ := fun x _ ↦ x
    let x : ℕ → ℝ := fun _ ↦ 0
    let y : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 1
    let W := ∑ k ∈ range 2, τ k
    let xBar := W⁻¹ • ∑ k ∈ range 2, τ k • x (k + 1)
    let yBar := W⁻¹ • ∑ k ∈ range 2, τ k • y (k + 1)
    xBar ∈ (univ : Set ℝ) ∧ yBar ∈ (univ : Set ℝ) ∧
      (G xBar + H yBar - G 0 - H 0) +
        W⁻¹ * ∑ k ∈ range 2, τ k *
          (⟪Tx 0 0, x (k + 1) - 0⟫_ℝ - ⟪Ty 0 0, y (k + 1) - 0⟫_ℝ) ≤
        (‖x 0 - 0‖ ^ 2 / 2 + ‖y 0 - 0‖ ^ 2 / (2 * 1)) / W := by
  exact chambollePock_nonlinear_adaptive_gap_le (G := fun _ ↦ 0) (H := fun _ ↦ 0)
    (s := univ) (t := univ) (Tx := fun _ y ↦ y) (Ty := fun x _ ↦ x)
    (x := fun _ ↦ 0) (y := fun _ ↦ 0) (τ := fun _ ↦ 1) (N := 2) (β := 1) (by norm_num)
    (convexOn_const 0 convex_univ) (convexOn_const 0 convex_univ)
    (fun _ ↦ by norm_num)
    (fun _ ↦ ⟨⟨Set.mem_univ 0, fun z _ ↦ by simp⟩, ⟨Set.mem_univ 0, fun z _ ↦ by simp⟩⟩)
    (fun u _ v _ _ ↦ by simp [mul_comm])
    (Set.mem_univ 0) (Set.mem_univ 0) (by omega)

end AdaptiveTests

section RobustSDPTests

open OptimizationDynamics.RobustSDPAndAARC

/-- Concrete `5.23` homogeneous S-lemma test on `Fin 2 → ℝ`:
`B = -I`, `A = I`, Slater point `x₀ = ![1, 0]`. -/
theorem ex_s_lemma_homogeneous_2d :
    ∃ lam : ℝ, 0 ≤ lam ∧ ((1 : Matrix (Fin 2) (Fin 2) ℝ) + lam • (-1)).PosSemidef := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := Matrix.isSymm_one
  have hm1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_one]
  have hSlater : ∃ x₀ : Fin 2 → ℝ, x₀ ⬝ᵥ ((-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x₀) < 0 :=
    ⟨![1, 0], by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]⟩
  exact (s_lemma_homogeneous h1 hm1 hSlater).mp fun x _ ↦ by
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Concrete `5.23` quadratic ellipsoidal SDP robust counterpart on `Fin 2`:
`∀ u, uᵀ u ≤ 1 → uᵀ u - 2 ≤ 0` yields an explicit PSD LMI multiplier. -/
theorem ex_robust_quadratic_ellipsoid_sdp_2d :
    ∃ lam : ℝ, 0 ≤ lam ∧
      (homogBlock (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) (-0) (-(-2)) +
        lam • homogBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-(1 : ℝ) ^ 2)).PosSemidef := by
  exact (robust_quadratic_ellipsoid_sdp_counterpart Matrix.isSymm_one 0 (-2)
    (by norm_num : (0 : ℝ) < 1)).mp fun u hu ↦ by
    simp only [Matrix.one_mulVec, zero_dotProduct, mul_zero, add_zero]
    linarith

/-- Concrete `5.23` Hilbert-space AARC ellipsoidal SOCP reformulation test on `ℝ`. -/
theorem ex_aarc_ellipsoidal_socp_1d :
    ((∀ ζ : ℝ, ‖ζ‖ ≤ 1 →
        ⟪(1 : ℝ), (0 : ℝ)⟫_ℝ + ⟪(1 : ℝ), (0 : ℝ) + ContinuousLinearMap.id ℝ ℝ ζ⟫_ℝ ≤ 1) ∧
     (∀ ζ : ℝ, ‖ζ‖ ≤ 1 →
        ⟪(0 : ℝ), (0 : ℝ)⟫_ℝ + ⟪(1 : ℝ), (0 : ℝ) + ContinuousLinearMap.id ℝ ℝ ζ⟫_ℝ ≤
          0 + ⟪(1 : ℝ), ζ⟫_ℝ)) := by
  refine (aarc_ellipsoidal_socp_reformulation (1 : ℝ) 1 1 0 1 (by norm_num : (0 : ℝ) ≤ 1)
    0 1 0 0 (ContinuousLinearMap.id ℝ ℝ)).mpr ?_
  have hadj : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.adjoint_id
  simp [hadj]

/-- Concrete `5.23` polyhedral two-stage AARC LP dual reformulation test on `Fin 1`. -/
theorem ex_aarc_polyhedral_dual_1d :
    ∃ u v : Fin 1 → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ u = (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ (fun _ ↦ 1) ∧
      (0 : Fin 1 → ℝ) ⬝ᵥ (0 : Fin 1 → ℝ) + (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (0 : Fin 1 → ℝ) +
        (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ u ≤ 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ v =
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ (fun _ ↦ 1) - (fun _ ↦ 1) ∧
      (0 : Fin 1 → ℝ) ⬝ᵥ (0 : Fin 1 → ℝ) + (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (0 : Fin 1 → ℝ) +
        (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ v ≤ 0 := by
  refine (aarc_polyhedral_dual_reformulation
    (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) 0 1 ⟨fun _ ↦ 0, by simp⟩
    (fun _ ↦ 0) (fun _ ↦ 0) (1 : Matrix (Fin 1) (Fin 1) ℝ)).mp ?_
  constructor
  · intro ζ hζ; simpa [dotProduct, Matrix.mulVec] using hζ 0
  · intro ζ _; simp [dotProduct]

end RobustSDPTests

section WassersteinDROTests

open OptimizationDynamics.GeneralWassersteinDRO

/-- Concrete `5.24` continuous-state Wasserstein-2 strong duality test on non-compact `ℝ`:
`P = δ₀`, `ℓ(y) = y` (unbounded, linear growth `|y| ≤ 1 * (1 + |y|^2)`), `ρ = 1`. -/
theorem ex_wasserstein_two_dro_strong_duality_real :
    sSup (wassersteinPrimalSet 2 (Measure.dirac (0 : ℝ)) id 1) =
      sInf (wassersteinDualSet 2 (Measure.dirac (0 : ℝ)) id 1) := by
  refine wasserstein_p_dro_strong_duality_polish (p := 2) (by norm_num) (x₀ := 0) ?_
    continuous_id (C := 1) (by norm_num) ?_ (by norm_num)
  · simp
  · intro y
    rw [id_eq, Real.dist_eq, zero_sub, abs_neg, Real.rpow_two, sq_abs]
    nlinarith [sq_nonneg (|y| - 1 / 2), sq_abs y]

/-- Concrete `5.24` Hilbert-space `W₂` gradient regularization test on `ℝ` for `ℓ(x) = x^2 / 2`
at `P = Q = δ₀`. -/
theorem ex_wasserstein_two_dro_grad_reg_real :
    ∫ y, (fun x : ℝ ↦ x ^ 2 / 2) y ∂(Measure.dirac 0) ≤
      ∫ x, (fun x : ℝ ↦ x ^ 2 / 2) x ∂(Measure.dirac 0) +
        1 * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂(Measure.dirac (0 : ℝ))) + (1 / 2) * (1 : ℝ) ^ 2 := by
  refine wasserstein_two_dro_lipschitz_regularization (ℓ := fun x : ℝ ↦ x ^ 2 / 2) (g := id)
    (L := 1) (ρ := 1) (by norm_num) (by norm_num) ?_ ?_
    ⟨inferInstance, by rw [wassersteinPCost_self (by norm_num)]; exact zero_le⟩
    (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (integrable_dirac (by simp))
  · intro x
    have h := (hasDerivAt_pow 2 x).div_const 2
    have hfd := h.hasFDerivAt
    convert hfd using 1
    apply ContinuousLinearMap.ext; intro v
    change ⟪x, v⟫_ℝ = v * (2 * x ^ 1 / 2)
    change v * x = v * (2 * x ^ 1 / 2)
    ring
  · intro x y
    change y ^ 2 / 2 ≤ x ^ 2 / 2 + (y - x) * x + (1 / 2) * |y - x| ^ 2
    rw [sq_abs]; linarith

end WassersteinDROTests

-- Axiom audit for ALL 15 `@[main_result]` declarations.
section AxiomAudit
open OptimizationDynamics.AdaptiveGeneral in
#print axioms proximalGradient_adaptive_nonconvex_stationary_le
open OptimizationDynamics.AdaptiveGeneral in
#print axioms proximalGradient_adaptive_ergodic_le
open OptimizationDynamics.AdaptiveGeneral in
#print axioms proximalGradient_adaptive_pl_le
open OptimizationDynamics.AdaptiveGeneral in
#print axioms chambollePock_backtracking_gap_le
open OptimizationDynamics.AdaptiveGeneral in
#print axioms chambollePock_nonlinear_adaptive_gap_le
open OptimizationDynamics.RobustSDPAndAARC in
#print axioms s_lemma_homogeneous
open OptimizationDynamics.RobustSDPAndAARC in
#print axioms s_lemma_inhomogeneous
open OptimizationDynamics.RobustSDPAndAARC in
#print axioms robust_quadratic_ellipsoid_sdp_counterpart
open OptimizationDynamics.RobustSDPAndAARC in
#print axioms aarc_ellipsoidal_socp_reformulation
open OptimizationDynamics.RobustSDPAndAARC in
#print axioms aarc_polyhedral_dual_reformulation
open OptimizationDynamics.GeneralWassersteinDRO in
#print axioms wasserstein_p_dro_weak_duality
open OptimizationDynamics.GeneralWassersteinDRO in
#print axioms wasserstein_p_dro_strong_duality_polish
open OptimizationDynamics.GeneralWassersteinDRO in
#print axioms wasserstein_two_dro_lipschitz_regularization
open OptimizationDynamics.GeneralWassersteinDRO in
#print axioms empirical_dro_hoeffding_out_of_sample
open OptimizationDynamics.GeneralWassersteinDRO in
#print axioms tv_dro_out_of_sample_finite
end AxiomAudit
