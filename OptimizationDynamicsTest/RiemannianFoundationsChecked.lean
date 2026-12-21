/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Geometry.Manifold.CurvatureComparison
import OptimizationDynamics.Geometry.Manifold.ExponentialMap
import OptimizationDynamics.Geometry.Manifold.GeodesicConvexity
import OptimizationDynamics.Geometry.Manifold.MetricCalculus
import OptimizationDynamics.Geometry.Manifold.ParallelTransport

/-!
# Regression tests for Riemannian geometry foundations (`22.01`–`22.05`)

Concrete non-vacuous witnesses exercising:
1. `22.01`: Euclidean Riemannian metric on `ℝ` (`riemannianNorm`), Cauchy–Schwarz / parallelogram
   law, gradient calculus, and path energy Cauchy–Schwarz.
2. `22.02`: Euclidean `RiemannianExpMap` on `ℝ` and unit-sphere `sphereExp` in
   `EuclideanSpace ℝ (Fin 2)`.
3. `22.03`: `GeodesicallyConvexSet` and `IsStronglyGeodesicallyConvexOn` for `x ↦ x² / 2` on `ℝ`
   plus `geodesic_strong_convex_quadratic_growth_and_unique_min`.
4. `22.04`: `CAT0GeodesicSpace` instance on `ℝ`, unique metric projection onto `Ici 0`,
   Zhang–Sra cosine-law distortion bounds, and equatorial `S²` violation witness in
   `EuclideanSpace ℝ (Fin 3)`.
5. `22.05`: `ParallelTransportSystem` on `ℝ` and exact `S²` latitude holonomy witness at
   `θ₀ = π / 3`.
6. `#print axioms` checks for all 20 `@[main_result]` declarations.
-/

open Bundle Manifold MeasureTheory Set
open scoped Manifold RealInnerProductSpace

namespace OptimizationDynamicsTest.RiemannianFoundationsChecked

open OptimizationDynamics OptimizationDynamics.RiemannianGeometry

/-! ## Euclidean metric and exponential map witnesses on `ℝ` -/

private noncomputable def realMetric :
    RiemannianMetric (fun p : ℝ ↦ TangentSpace 𝓘(ℝ) p) where
  inner _ := ContinuousLinearMap.mul ℝ ℝ
  symm _ u v := by
    let ur : ℝ := u; let vr : ℝ := v
    change ur * vr = vr * ur
    exact mul_comm ur vr
  pos _ v hv := mul_self_pos.mpr hv
  continuousAt _ := by
    change ContinuousAt (fun v : ℝ ↦ v * v) 0
    exact (continuous_id.mul continuous_id).continuousAt
  isVonNBounded _ := by
    have hsub : {v : ℝ | (ContinuousLinearMap.mul ℝ ℝ v) v < 1} ⊆ Metric.ball (0 : ℝ) 1 := by
      intro v hv
      have hsq : v ^ 2 < 1 := by
        change v * v < 1 at hv
        linarith
      have habs : |v| < 1 := by
        rw [← sq_lt_one_iff₀ (abs_nonneg v), sq_abs]
        exact hsq
      simpa [Metric.mem_ball, Real.dist_eq] using habs
    exact (NormedSpace.isVonNBounded_ball ℝ ℝ 1).subset hsub

private def realExpMap : RiemannianExpMap 𝓘(ℝ) ℝ where
  exp x v := x + v
  exp_zero x := add_zero x
  hasMFDerivAt_zero x := by
    have hd : HasDerivAt (fun v : ℝ ↦ x + v) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x
    have hf : HasFDerivAt (fun v : ℝ ↦ x + v) (ContinuousLinearMap.id ℝ ℝ) 0 := by
      have h0 : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro t; simp [ContinuousLinearMap.toSpanSingleton_apply]
      exact h0 ▸ hd.hasFDerivAt
    exact hf.hasMFDerivAt
  exp_smul_assoc x s t v := by rw [mul_smul]

private def realLog (x y : ℝ) : ℝ := y - x

/-! ## `22.01` witnesses -/

example (x u v : ℝ) :
    |realMetric.inner x u v| ≤ riemannianNorm realMetric x u * riemannianNorm realMetric x v :=
  (riemannian_metric_cauchy_schwarz_and_triangle realMetric x u v).1

/-! ## `22.02` witnesses -/

example (t : ℝ) :
    ‖sphereExp (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 :=
  (sphere_exp_map_unit_speed
    (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (by simp)
    (by simp [EuclideanSpace.inner_single_left])).1 t

/-! ## `22.03` witnesses -/

private lemma quad_hasRiemannianGradientAt (x : ℝ) :
    HasRiemannianGradientAt realMetric (fun y : ℝ ↦ y ^ 2 / 2) x x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    simpa [mul_div_cancel_left₀ x (by norm_num : (2 : ℝ) ≠ 0)] using h1
  have hmf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ ↦ y ^ 2 / 2) x
      (ContinuousLinearMap.toSpanSingleton ℝ x) := hd.hasFDerivAt.hasMFDerivAt
  refine ⟨hmf.mdifferentiableAt, fun v ↦ ?_⟩
  rw [hmf.mfderiv]
  let vr : ℝ := v
  change x * vr = vr * x
  ring

example :
    (∀ x ∈ (univ : Set ℝ),
      (1 : ℝ) / 2 * riemannianNorm realMetric 0 (realLog 0 x) ^ 2 ≤
        x ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) ∧
    (∀ x ∈ (univ : Set ℝ),
      x ^ 2 / 2 ≤ (0 : ℝ) ^ 2 / 2 → (realLog 0 x = 0 → x = 0) → x = 0) ∧
    (∀ x ∈ (univ : Set ℝ),
      2 * (1 : ℝ) * (x ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) ≤ riemannianNorm realMetric x x ^ 2) := by
  have hsc : IsStronglyGeodesicallyConvexOn realMetric realExpMap realLog univ
      (fun y : ℝ ↦ y ^ 2 / 2) 1 := by
    intro x _ y _ v hv
    let vr : ℝ := v
    have hv_eq : vr = x := by
      have h1 : realMetric.inner x v (1 : ℝ) =
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ ↦ y ^ 2 / 2) x (1 : ℝ) : ℝ) := hv.2 (1 : ℝ)
      have h2 : realMetric.inner x x (1 : ℝ) =
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ ↦ y ^ 2 / 2) x (1 : ℝ) : ℝ) :=
        (quad_hasRiemannianGradientAt x).2 (1 : ℝ)
      have h3 : vr * 1 = x * 1 := by
        change realMetric.inner x v (1 : ℝ) = realMetric.inner x x (1 : ℝ)
        exact h1.trans h2.symm
      linarith
    have hrew : x ^ 2 / 2 + realMetric.inner x v (realLog x y) +
        1 / 2 * realMetric.inner x (realLog x y) (realLog x y) =
        x ^ 2 / 2 + vr * (y - x) + 1 / 2 * ((y - x) * (y - x)) := rfl
    rw [hrew, hv_eq]
    nlinarith [sq_nonneg (y - x)]
  exact geodesic_strong_convex_quadratic_growth_and_unique_min
    (by norm_num : (0 : ℝ) < 1) hsc (fun x _ ↦ quad_hasRiemannianGradientAt x)
    (mem_univ 0) rfl

/-! ## `22.04` witnesses -/

private def realCAT0 : CAT0GeodesicSpace ℝ where
  geod x y t := (1 - t) * x + t * y
  geod_zero x y := by ring
  geod_one x y := by ring
  cn_ineq x y z t _ := by
    simp only [Real.dist_eq, sq_abs]
    linarith [show (z - ((1 - t) * x + t * y)) ^ 2 =
      (1 - t) * (z - x) ^ 2 + t * (z - y) ^ 2 - t * (1 - t) * (x - y) ^ 2 by ring]

example (x : ℝ) :
    ∃! p : ℝ, p ∈ Ici (0 : ℝ) ∧ ∀ y ∈ Ici (0 : ℝ), dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  cat0_projection_exists_unique_nonexpansive realCAT0 nonempty_Ici isClosed_Ici
    (fun a ha b hb t ht ↦ by
      change 0 ≤ (1 - t) * a + t * b
      have ha' : 0 ≤ a := ha
      have hb' : 0 ≤ b := hb
      nlinarith [ht.1, ht.2]) x

example :
    1 ≤ zhangSraZeta 1 1 ∧ zhangSraZeta 1 1 ≤ 2 := by
  have h := zhang_sra_cosine_law_comparison (κ := 1) (b := 1) (by norm_num) (by norm_num)
  exact ⟨h.1, by norm_num at h ⊢; exact h.2.1⟩

example :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let m := Real.cos (Real.pi / 4) • e0 + Real.sin (Real.pi / 4) • e1
    (1 / 2) * Real.arccos ⟪e2, e0⟫ ^ 2 + (1 / 2) * Real.arccos ⟪e2, e1⟫ ^ 2 -
      (1 / 4) * Real.arccos ⟪e0, e1⟫ ^ 2 < Real.arccos ⟪e2, m⟫ ^ 2 :=
  (sphere_and_hyperbolic_curvature_witness
    (x := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (y := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (z := EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (by simp)
    (by simp)
    (by simp)
    (by simp [EuclideanSpace.inner_single_left])
    (by simp [EuclideanSpace.inner_single_left])
    (by simp [EuclideanSpace.inner_single_left])).2.2.2.2.2

/-! ## `22.05` witnesses -/

private noncomputable def realTransport : ParallelTransportSystem realMetric where
  transport _ _ _ := ContinuousLinearMap.id ℝ ℝ
  transport_self _ _ := rfl
  transport_comp _ _ _ _ := rfl
  deriv_inner_eq_zero _ _ v w t := hasDerivAt_const t (v * w)

example (γ : ℝ → ℝ) (s t v w : ℝ) :
    realMetric.inner (γ t) (realTransport.transport γ s t v) (realTransport.transport γ s t w) =
      realMetric.inner (γ s) v w :=
  (parallel_transport_isometry_and_norm realTransport γ s t v w).1

example (α t : ℝ) :
    sphereLatTransport (Real.pi / 3) α (2 * Real.pi) =
      sphereLatTransport (Real.pi / 3) (α - Real.pi) 0 := by
  have h := (sphere_parallel_transport_holonomy_witness (Real.pi / 3) α t).2.2.2.2.2
  rw [Real.cos_pi_div_three] at h
  convert h using 2
  ring

/-! ## Axiom audit for all 20 `@[main_result]` declarations -/

#print axioms riemannian_metric_cauchy_schwarz_and_triangle
#print axioms riemannian_gradient_chain_rule_and_directional
#print axioms riemannian_koszul_identity_and_uniqueness
#print axioms riemannian_path_energy_cauchy_schwarz
#print axioms exp_map_rescaling_and_initial_velocity
#print axioms exp_map_constant_speed_and_energy
#print axioms exp_map_normal_coords_local_equiv
#print axioms sphere_exp_map_unit_speed
#print axioms geodesic_convex_iff_first_order
#print axioms geodesic_strong_convex_quadratic_growth_and_unique_min
#print axioms geodesic_convex_sublevel_and_composition
#print axioms geodesic_smooth_one_step_descent_and_anchored_bridge
#print axioms cat0_cn_inequality_and_geodesic_unique
#print axioms cat0_projection_exists_unique_nonexpansive
#print axioms zhang_sra_cosine_law_comparison
#print axioms sphere_and_hyperbolic_curvature_witness
#print axioms parallel_transport_isometry_and_norm
#print axioms parallel_transport_unique_and_groupoid
#print axioms parallel_transport_smoothness_and_gradient_lipschitz
#print axioms sphere_parallel_transport_holonomy_witness

end OptimizationDynamicsTest.RiemannianFoundationsChecked
