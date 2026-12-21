/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Geometry.Manifold.FisherRaoGradientFlow
import OptimizationDynamics.Geometry.Manifold.HadamardOptimization
import OptimizationDynamics.Geometry.Manifold.InformationGeometry
import OptimizationDynamics.Geometry.Manifold.NaturalGradientInvariance
import OptimizationDynamics.Geometry.Manifold.RiemannianAcceleration
import OptimizationDynamics.Geometry.Manifold.RiemannianVI
import OptimizationDynamics.Geometry.Manifold.StiefelGrassmann

/-!
# Regression tests for advanced Riemannian & information geometry (`22.12`–`22.18`)

Concrete non-vacuous witnesses exercising all 7 roadmap entries:
1. `22.12`: strict speedup of RAGD over RGD under `κ = 1, b = 1, μ = 1, L = 16`.
2. `22.13`: one-step Fejér contraction for Riemannian extragradient.
3. `22.14`: unique Fréchet–Karcher mean of `{0, 2}` on the `CAT(0)` line `ℝ` is `1`.
4. `22.15`: squared Hellinger recovery at `α = 0` for Amari's `α`-divergence on `Fin 2`.
5. `22.16`: steepest-descent Fisher ellipsoid witness on `ℝ`.
6. `22.17`: square-root spherical isometry on `Fin 2` uniform distribution `(1/2, 1/2)`.
7. `22.18`: Stiefel/Grassmann invariant-subspace Rayleigh gradient on `2 × 1` standard basis `e₀`.
8. `#print axioms` checks for all 23 `@[main_result]` declarations.
-/

open Finset Matrix Set
open scoped RealInnerProductSpace

namespace OptimizationDynamicsTest.RiemannianAdvancedChecked

open OptimizationDynamics OptimizationDynamics.RiemannianGeometry

private def realCAT0 : CAT0GeodesicSpace ℝ where
  geod x y t := (1 - t) * x + t * y
  geod_zero x y := by ring
  geod_one x y := by ring
  cn_ineq x y z t _ := by
    simp only [Real.dist_eq, sq_abs]
    have h : (z - ((1 - t) * x + t * y)) ^ 2 =
        (1 - t) * (z - x) ^ 2 + t * (z - y) ^ 2 - t * (1 - t) * (x - y) ^ 2 := by ring
    linarith

/-! ## `22.12` witness -/

example :
    1 - Real.sqrt (1 / (zhangSraZeta 1 1 * 16)) < 1 - 1 / (zhangSraZeta 1 1 * 16) := by
  have hζ : 1 ≤ zhangSraZeta 1 1 :=
    (zhang_sra_cosine_law_comparison (κ := 1) (b := 1) zero_lt_one zero_le_one).1
  exact ((riemannian_ragd_linear_rate (κ := 1) (b := 1) (μ := 1) (L := 16) (fStar := 0)
    (f := fun _ ↦ 0) (dv := fun _ ↦ 0)
    zero_lt_one zero_le_one zero_lt_one (by norm_num) (by norm_num)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp)).2.2 (by nlinarith)).1

/-! ## `22.13` witness -/

example :
    let ζ := zhangSraZeta 1 0
    0 < 1 - ζ * (1 / (2 * Real.sqrt ζ * 1)) ^ 2 * 1 ^ 2 := by
  have hζ_pos : 0 < zhangSraZeta 1 0 :=
    lt_of_lt_of_le zero_lt_one
      (zhang_sra_cosine_law_comparison (κ := 1) (b := 0) zero_lt_one le_rfl).1
  exact (riemannian_extragradient_fejer_step (κ := 1) (b := 0) (L := 1)
    (η := 1 / (2 * Real.sqrt (zhangSraZeta 1 0) * 1))
    (dx_next := 0) (dx_prev := 1) (dxy := 0) (dy_next := 0) (ip_err := 0)
    zero_lt_one le_rfl zero_lt_one (by positivity)
    (by
      have hsq : 0 < Real.sqrt (zhangSraZeta 1 0) := Real.sqrt_pos.mpr hζ_pos
      field_simp [hsq.ne']; norm_num)
    (by norm_num) le_rfl le_rfl (by simp)).1

/-! ## `22.14` witness -/

example (x : ℝ) :
    (1 / 2) * ∑ i : Fin 2, (1 : ℝ) * dist (1 : ℝ) (![(0 : ℝ), 2] i) ^ 2 ≤
      (1 / 2) * ∑ i : Fin 2, (1 : ℝ) * dist x (![(0 : ℝ), 2] i) ^ 2 := by
  have h := (hadamard_karcher_mean_unique realCAT0 ![(0 : ℝ), 2] (fun _ ↦ 1)
    (fun _ ↦ zero_le_one)).2.1
  have hopt : ∀ z : ℝ,
      (1 / 2) * ∑ i : Fin 2, (1 : ℝ) * dist (1 : ℝ) (![(0 : ℝ), 2] i) ^ 2 ≤
        (1 / 2) * ∑ i : Fin 2, (1 : ℝ) * dist z (![(0 : ℝ), 2] i) ^ 2 := by
    intro z
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg (z - 1)]
  have := h 1 hopt x
  linarith [show (0 : ℝ) ≤ (1 / 2) * (∑ _i : Fin 2, (1 : ℝ)) * dist x 1 ^ 2 by positivity]

/-! ## `22.15` witness -/

example :
    let u : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    alphaDivergence 0 u u = 0 := by
  intro u
  have hu : u ∈ positiveSimplex (Fin 2) :=
    ⟨fun _ ↦ by dsimp only [u]; norm_num, by simp [u]⟩
  exact (alpha_divergence_nonneg_and_zero_iff (α := 0) (by norm_num) hu hu).2.1.mpr rfl

/-! ## `22.16` witness -/

example :
    let F : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    (1 / 2) * F (-Real.sqrt (2 * 1 / F 1 1) • (1 : ℝ)) (-Real.sqrt (2 * 1 / F 1 1) • (1 : ℝ)) =
      1 :=
  (natural_gradient_steepest_descent_kl (F := LinearMap.mul ℝ ℝ)
    (df := ContinuousLinearMap.id ℝ ℝ) (gNat := 1) (ε := 1)
    (fun u v ↦ mul_comm u v) (fun v ↦ mul_self_nonneg v)
    (fun u v ↦ by simp; nlinarith)
    (fun v ↦ by simp) (by simp) zero_lt_one).1

/-! ## `22.17` witness -/

example :
    let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ∑ i : Fin 2, (2 * Real.sqrt (p i)) ^ 2 = 4 := by
  intro p
  have hp : p ∈ positiveSimplex (Fin 2) :=
    ⟨fun _ ↦ by dsimp only [p]; norm_num, by simp [p]⟩
  exact (fisher_rao_spherical_isometry hp (fun _ ↦ 0) (fun _ ↦ 0)).1

/-! ## `22.18` witness -/

example :
    let X : Matrix (Fin 2) (Fin 1) ℝ := fun i _ ↦ if i = 0 then 1 else 0
    X ∈ stiefelManifold (Fin 2) (Fin 1) ∧
    grassmannProj X ((1 : Matrix (Fin 2) (Fin 2) ℝ) * X) = 0 := by
  intro X
  have hX : X ∈ stiefelManifold (Fin 2) (Fin 1) := by
    change Xᵀ * X = 1
    ext i j
    fin_cases i; fin_cases j
    change (Xᵀ * X) 0 0 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [Matrix.transpose, X]
    norm_num
  refine ⟨hX, ?_⟩
  exact ((grassmann_horizontal_projection_and_subspace_invariant hX).2.2.2.2 1
    Matrix.transpose_one).2.mpr ⟨1, by simp⟩

/-! ## Axiom audit for all 23 `@[main_result]` declarations -/

#print axioms riemannian_ragd_lyapunov_step
#print axioms riemannian_ragd_linear_rate
#print axioms riemannian_ragd_sublinear_rate
#print axioms riemannian_vi_minty_equivalence
#print axioms riemannian_extragradient_fejer_step
#print axioms riemannian_extragradient_ergodic_rate
#print axioms hadamard_ppa_firmly_nonexpansive_and_descent
#print axioms hadamard_ppa_sublinear_rate
#print axioms hadamard_cyclic_projections_convergence
#print axioms hadamard_karcher_mean_unique
#print axioms alpha_divergence_nonneg_and_zero_iff
#print axioms dually_flat_pythagorean_and_bregman_duality
#print axioms chentsov_fisher_metric_markov_monotonicity
#print axioms natural_gradient_reparam_invariance
#print axioms natural_gradient_steepest_descent_kl
#print axioms natural_gradient_markov_isometry
#print axioms fisher_rao_flow_eq_replicator_and_energy_decay
#print axioms fisher_rao_linear_potential_kl_lyapunov
#print axioms fisher_rao_linear_gap_exponential_decay
#print axioms fisher_rao_spherical_isometry
#print axioms stiefel_tangent_projection_and_gradient
#print axioms stiefel_polar_retraction_and_first_order
#print axioms grassmann_horizontal_projection_and_subspace_invariant

end OptimizationDynamicsTest.RiemannianAdvancedChecked
