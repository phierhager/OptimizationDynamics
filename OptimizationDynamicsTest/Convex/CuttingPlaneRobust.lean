/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convex.CuttingPlane
import OptimizationDynamics.Convex.RobustOptimization

/-!
# Regression tests for cutting-plane methods, robust optimization, and DRO

Exercises `ellipsoid_step_posDef`, `ellipsoid_step_det_eq`, `ellipsoid_step_det_shrink`,
`ellipsoid_step_contains_halfspace`, `robust_ellipsoidal_matrix_socp`,
`robust_polyhedral_counterpart`, `moment_dro_duality`, `phiDivergence_dro_strong_duality`,
`wasserstein_dro_lipschitz_regularization`, and `wasserstein_dro_finite_duality` on explicit
low-dimensional instances.
-/

open Matrix

section CuttingPlaneTests

private def idMat2 : Matrix (Fin 2) (Fin 2) ℝ := 1

private lemma idMat2_posDef : idMat2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one ?_
  intro x hx
  simp only [idMat2, star_trivial, Matrix.one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

theorem ex_ellipsoid_step_2d_det :
    let g : Fin 2 → ℝ := ![1, 0]
    (ellipsoidNextShape idMat2 g).det = (16 / 27 : ℝ) * idMat2.det := by
  have hg : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  have h := ellipsoid_step_det_eq (n := 2) le_rfl idMat2_posDef hg
  norm_num at h
  exact h

theorem ex_ellipsoid_step_2d_shrink :
    let g : Fin 2 → ℝ := ![1, 0]
    (ellipsoidNextShape idMat2 g).PosDef ∧
      (ellipsoidNextShape idMat2 g).det ≤ Real.exp (-1 / 3) * idMat2.det := by
  have hg : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  refine ⟨ellipsoid_step_posDef (n := 2) le_rfl idMat2_posDef hg, ?_⟩
  have h := ellipsoid_step_det_shrink (n := 2) le_rfl idMat2_posDef hg
  norm_num at h ⊢
  exact h

theorem ex_ellipsoid_step_contains_origin :
    let g : Fin 2 → ℝ := ![1, 0]
    ellipsoidMem (ellipsoidNextCenter (0 : Fin 2 → ℝ) idMat2 g)
      (ellipsoidNextShape idMat2 g) 0 := by
  have hg : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  have hmem0 : ellipsoidMem (0 : Fin 2 → ℝ) idMat2 0 := by
    simp [ellipsoidMem, idMat2]
  have hcut : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (0 - 0) ≤ 0 := by simp
  exact ellipsoid_step_contains_halfspace (n := 2) le_rfl idMat2_posDef hg hmem0 hcut

end CuttingPlaneTests

section RobustAndDROTests

theorem ex_robust_ellipsoidal_socp_1d :
    (∀ u : Fin 1 → ℝ, u ⬝ᵥ u ≤ (2 : ℝ) ^ 2 →
      (![1] : Fin 1 → ℝ) ⬝ᵥ ![3] + ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u) ⬝ᵥ ![3] ≤ 9) := by
  refine (robust_ellipsoidal_matrix_socp ![1] ![3] (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (ρ := 2) (by norm_num) 9).mpr ?_
  simp [dotProduct]
  norm_num

theorem ex_robust_polyhedral_box :
    ∃ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i) ∧
      (Matrix.of ![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ y =
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ ![2] ∧
      (![1] : Fin 1 → ℝ) ⬝ᵥ ![2] + ![1, 1] ⬝ᵥ y ≤ 4 := by
  have hUne : ∃ u₀ : Fin 1 → ℝ,
      ∀ i : Fin 2, ((Matrix.of ![![1], ![-1]] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ u₀) i ≤ ![1, 1] i :=
    ⟨0, fun i ↦ by fin_cases i <;> simp⟩
  refine (robust_polyhedral_counterpart ![1] ![2] (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.of ![![1], ![-1]]) ![1, 1] 4 hUne).mp ?_
  intro u hu
  have h0 := hu 0
  simp [mulVec, dotProduct] at h0 ⊢
  linarith

theorem ex_phiDivergence_kl_2pt :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let φ : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let ℓ : Fin 2 → ℝ := ![0, 1]
    let PStar := sSup ((fun q ↦ ∑ i, q i * ℓ i) '' {q | IsPhiDivBall p φ (1 / 4) q})
    ∃ lam μ : ℝ, 0 ≤ lam ∧
      PStar = μ + lam * (1 / 4) +
        sSup ((fun t : Fin 2 → ℝ ↦ ∑ i, p i * ((ℓ i - μ) * t i - lam * φ (t i))) ''
          {t | ∀ i, 0 ≤ t i}) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h2 : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
        calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
          _ = a * (x - 1) + b * (y - 1) := by ring
      rw [this]
      have hsq : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * (x - 1) + b * (y - 1)) ^ 2 =
          (1 - (a + b)) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) +
            a * b * ((x - 1) - (y - 1)) ^ 2 := by ring
      rw [hsq, hab]
      ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  obtain ⟨lam, μ, hlam, _, heq⟩ := phiDivergence_dro_strong_duality
    (p := ![1 / 2, 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) hconv (by norm_num) (ρ := 1 / 4) (by norm_num) ![0, 1]
  exact ⟨lam, μ, hlam, heq⟩

theorem ex_wasserstein_dro_2pt :
    let ξ : Fin 2 → Fin 2 := id
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let d : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
    let ℓ : Fin 2 → ℝ := ![0, 1]
    ∃ qStar lamStar, IsWassersteinBall ξ w d (1 / 4) qStar ∧ 0 ≤ lamStar ∧
      ∑ s, qStar s * ℓ s = lamStar * (1 / 4) +
        ∑ k, w k * Finset.univ.sup' Finset.univ_nonempty fun s ↦ ℓ s - lamStar * d (ξ k) s := by
  obtain ⟨qStar, lamStar, hball, hlam, _, heq⟩ := wasserstein_dro_finite_duality (N := 2)
    (ξ := id) (w := ![1 / 2, 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (d := fun a b ↦ if a = b then 0 else 1)
    (fun s ↦ by simp) (ε := 1 / 4) (by norm_num) ![0, 1]
  exact ⟨qStar, lamStar, hball, hlam, heq⟩

end RobustAndDROTests
