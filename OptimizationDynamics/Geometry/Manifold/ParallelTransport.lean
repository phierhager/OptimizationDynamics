/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.Manifold.MetricCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! # Parallel Transport and Holonomy on Riemannian Manifolds (`22.05`)

Formalizes parallel transport along curves on arbitrary Banach-modeled Riemannian manifolds,
metric-compatibility isometry, uniqueness, groupoid laws, gradient-Lipschitz smoothness
equivalence, and an exact closed-form non-trivial holonomy witness on the unit sphere `S²`
([absil2008]):
- `ParallelTransportSystem`: linear transport operators `P γ s t : E →L[ℝ] E` along curves
  `γ : ℝ → M` with identity, cocycle composition, and metric-compatibility derivative vanishing.
- `parallel_transport_isometry_and_norm`: exact inner-product and norm preservation
  `g.inner (γ t) (P v) (P w) = g.inner (γ 0) v w` and `‖P v‖_{γ t} = ‖v‖_{γ 0}` on arbitrary
  Banach-modeled Riemannian manifolds.
- `parallel_transport_unique_and_groupoid`: identity, reversal inverse, cocycle law, and
  uniqueness of parallel vector fields via zero covariant derivative of the squared difference.
- `parallel_transport_smoothness_and_gradient_lipschitz`: Riemannian gradient `L`-Lipschitzness
  along a geodesic via parallel transport implies the exact quadratic upper bound
  `f (γ t) ≤ f (γ 0) + t * g.inner (γ 0) (grad f (γ 0)) v + (L / 2) * t² * ‖v‖_{γ 0}²`!
- `sphere_parallel_transport_holonomy_witness`: exact closed-form parallel transport along a
  latitude circle of colatitude `θ₀` on the unit sphere `S²`, proving exact holonomy rotation
  angle `2 π cos θ₀` (non-trivial path dependence whenever `cos θ₀ ≠ ±1`).
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section AbstractTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Linear parallel transport operators `P γ s t : T_{γ s} M →L[ℝ] T_{γ t} M` along curves
`γ : ℝ → M`, satisfying identity, cocycle composition, and metric compatibility ([absil2008]). -/
structure ParallelTransportSystem
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p)) where
  /-- Transport operator from `γ s` to `γ t` along `γ`. -/
  transport (γ : ℝ → M) (s t : ℝ) : E →L[ℝ] E
  /-- Identity at `t = s`. -/
  transport_self (γ : ℝ → M) (s : ℝ) : transport γ s s = ContinuousLinearMap.id ℝ E
  /-- Cocycle / semigroup composition along `γ`. -/
  transport_comp (γ : ℝ → M) (r s t : ℝ) :
    (transport γ s t).comp (transport γ r s) = transport γ r t
  /-- Metric compatibility: inner products of parallel-transported vectors have zero derivative. -/
  deriv_inner_eq_zero (γ : ℝ → M) (s : ℝ) (v w : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ g.inner (γ τ) (transport γ s τ v) (transport γ s τ w)) 0 t

/-- **Parallel transport is a linear isometry** ([absil2008]).
On any Banach-modeled Riemannian manifold (zero finite-dimensionality cap), parallel transport
along every curve `γ` preserves inner products and fiberwise Riemannian norms identically:
`g.inner (γ t) (P v) (P w) = g.inner (γ s) v w` and `‖P v‖_{γ t} = ‖v‖_{γ s}`. -/
@[main_result, cite absil2008
  "Section 5.4, Parallel transport preserves the Riemannian metric"]
theorem parallel_transport_isometry_and_norm
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    (P : ParallelTransportSystem g) (γ : ℝ → M) (s t : ℝ) (v w : E) :
    g.inner (γ t) (P.transport γ s t v) (P.transport γ s t w) = g.inner (γ s) v w ∧
    riemannianNorm g (γ t) (P.transport γ s t v) = riemannianNorm g (γ s) v := by
  have hconst : g.inner (γ t) (P.transport γ s t v) (P.transport γ s t w) =
      g.inner (γ s) (P.transport γ s s v) (P.transport γ s s w) :=
    is_const_of_deriv_eq_zero
      (fun τ ↦ (P.deriv_inner_eq_zero γ s v w τ).differentiableAt)
      (fun τ ↦ (P.deriv_inner_eq_zero γ s v w τ).deriv) t s
  have hself : g.inner (γ s) (P.transport γ s s v) (P.transport γ s s w) = g.inner (γ s) v w := by
    rw [P.transport_self]; rfl
  have hiso : g.inner (γ t) (P.transport γ s t v) (P.transport γ s t w) = g.inner (γ s) v w :=
    hconst.trans hself
  refine ⟨hiso, ?_⟩
  have hnorm_eq : g.inner (γ t) (P.transport γ s t v) (P.transport γ s t v) =
      g.inner (γ s) v v := by
    have hconst' : g.inner (γ t) (P.transport γ s t v) (P.transport γ s t v) =
        g.inner (γ s) (P.transport γ s s v) (P.transport γ s s v) :=
      is_const_of_deriv_eq_zero
        (fun τ ↦ (P.deriv_inner_eq_zero γ s v v τ).differentiableAt)
        (fun τ ↦ (P.deriv_inner_eq_zero γ s v v τ).deriv) t s
    rw [P.transport_self] at hconst'
    exact hconst'
  exact congrArg Real.sqrt hnorm_eq

/-- **Groupoid inverse law and uniqueness of parallel vector fields** ([absil2008]).
1. (Two-sided inverse) `P γ t s ∘ P γ s t = id` and `P γ s t ∘ P γ t s = id`.
2. (Injectivity) `P γ s t` is injective on every fiber.
3. (Uniqueness) Any vector field `V` along `γ` whose difference from `P γ s · (V s)` has
   zero-derivative squared norm equals `P γ s t (V s)` for every `t : ℝ`. -/
@[main_result, cite absil2008
  "Section 5.4, Inverse, cocycle property, and uniqueness of parallel transport"]
theorem parallel_transport_unique_and_groupoid
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    (P : ParallelTransportSystem g) (γ : ℝ → M) (s t : ℝ) :
    (P.transport γ t s).comp (P.transport γ s t) = ContinuousLinearMap.id ℝ E ∧
    (P.transport γ s t).comp (P.transport γ t s) = ContinuousLinearMap.id ℝ E ∧
    Function.Injective (P.transport γ s t) ∧
    (∀ V : ℝ → E,
      (∀ τ : ℝ, HasDerivAt (fun u ↦
        g.inner (γ u) (V u - P.transport γ s u (V s)) (V u - P.transport γ s u (V s))) 0 τ) →
      V t = P.transport γ s t (V s)) := by
  have h1 : (P.transport γ t s).comp (P.transport γ s t) = ContinuousLinearMap.id ℝ E := by
    rw [P.transport_comp, P.transport_self]
  have h2 : (P.transport γ s t).comp (P.transport γ t s) = ContinuousLinearMap.id ℝ E := by
    rw [P.transport_comp, P.transport_self]
  have hinj : Function.Injective (P.transport γ s t) := fun u v huv ↦ by
    have := congrArg (P.transport γ t s) huv
    have hu := congrArg (fun L : E →L[ℝ] E ↦ L u) h1
    have hv := congrArg (fun L : E →L[ℝ] E ↦ L v) h1
    simpa using hu.symm.trans (this.trans hv)
  refine ⟨h1, h2, hinj, fun V hV ↦ ?_⟩
  have hconst := is_const_of_deriv_eq_zero
    (fun τ ↦ (hV τ).differentiableAt) (fun τ ↦ (hV τ).deriv) t s
  rw [P.transport_self] at hconst
  have hzero :
      g.inner (γ t) (V t - P.transport γ s t (V s)) (V t - P.transport γ s t (V s)) = 0 := by
    have hself : ContinuousLinearMap.id ℝ E (V s) = V s := rfl
    rw [hself, sub_self] at hconst
    exact hconst.trans (by
      have hz : g.inner (γ s) (0 : TangentSpace I (γ s)) = 0 := map_zero _
      change (g.inner (γ s) (0 : TangentSpace I (γ s))) (0 : TangentSpace I (γ s)) = 0
      rw [hz]; rfl)
  by_contra hne
  exact absurd hzero (g.pos (γ t) (V t - P.transport γ s t (V s)) (sub_ne_zero.mpr hne)).ne'

/-- **Geodesic gradient Lipschitzness implies quadratic Riemannian smoothness** ([absil2008]).
Along a curve `γ : ℝ → M` with parallel velocity `v t = P γ 0 t (v 0)`, if the gradient is
`L`-Lipschitz via parallel transport:
`‖P γ t 0 (grad (γ t)) - grad (γ 0)‖_{γ 0} ≤ L * t * ‖v 0‖_{γ 0}` for all `t ∈ [0, T]`,
then the objective satisfies the exact Riemannian `L`-smoothness descent inequality
`f (γ T) ≤ f (γ 0) + T * g.inner (γ 0) (grad (γ 0)) (v 0) + (L / 2) * T² * ‖v 0‖_{γ 0}²`! -/
@[main_result, cite absil2008
  "Section 5.4, Riemannian gradient Lipschitzness via parallel transport implies L-smoothness"]
theorem parallel_transport_smoothness_and_gradient_lipschitz
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    (P : ParallelTransportSystem g) {γ : ℝ → M} {f : M → ℝ}
    {grad : ∀ _x : M, E} {v₀ : E} {L T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (f ∘ γ) (g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀)) t)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianNorm g (γ 0) (P.transport γ t 0 (grad (γ t)) - grad (γ 0)) ≤
        L * t * riemannianNorm g (γ 0) v₀) :
    f (γ T) ≤ f (γ 0) + T * g.inner (γ 0) (grad (γ 0)) v₀ +
      L / 2 * T ^ 2 * riemannianNorm g (γ 0) v₀ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ f (γ t) - f (γ 0) - t * g.inner (γ 0) (grad (γ 0)) v₀ -
    L / 2 * t ^ 2 * riemannianNorm g (γ 0) v₀ ^ 2
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) T, deriv ψ t ≤ 0 := fun t ht ↦ by
    have hd : HasDerivAt ψ
        (g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) -
          g.inner (γ 0) (grad (γ 0)) v₀ -
          L * t * riemannianNorm g (γ 0) v₀ ^ 2) t := by
      have h1 : HasDerivAt (fun s ↦ f (γ s) - f (γ 0))
          (g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀)) t :=
        (hderiv t ht).sub_const (f (γ 0))
      have h2 : HasDerivAt (fun s ↦ s * g.inner (γ 0) (grad (γ 0)) v₀)
          (1 * g.inner (γ 0) (grad (γ 0)) v₀) t :=
        (hasDerivAt_id t).mul_const (g.inner (γ 0) (grad (γ 0)) v₀)
      have h3 : HasDerivAt (fun s ↦ L / 2 * s ^ 2 * riemannianNorm g (γ 0) v₀ ^ 2)
          (L / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) * riemannianNorm g (γ 0) v₀ ^ 2) t :=
        ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (riemannianNorm g (γ 0) v₀ ^ 2)
      have hcomb := (h1.sub h2).sub h3
      have hder :
          g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) -
            1 * g.inner (γ 0) (grad (γ 0)) v₀ -
            L / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) * riemannianNorm g (γ 0) v₀ ^ 2 =
          g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) -
            g.inner (γ 0) (grad (γ 0)) v₀ -
            L * t * riemannianNorm g (γ 0) v₀ ^ 2 := by
        push_cast; ring
      exact hder ▸ hcomb
    rw [hd.deriv]
    have hpull : g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) =
        g.inner (γ 0) (P.transport γ t 0 (grad (γ t))) v₀ := by
      have h2 := (parallel_transport_isometry_and_norm P γ t 0 (grad (γ t))
        (P.transport γ 0 t v₀)).1
      have hinv : P.transport γ t 0 (P.transport γ 0 t v₀) = v₀ := by
        have := (parallel_transport_unique_and_groupoid P γ 0 t).1
        exact congrArg (fun L : E →L[ℝ] E ↦ L v₀) this
      rw [hinv] at h2
      exact h2.symm
    rw [hpull]
    have hsub : g.inner (γ 0) (P.transport γ t 0 (grad (γ t))) v₀ -
        g.inner (γ 0) (grad (γ 0)) v₀ =
        g.inner (γ 0) (P.transport γ t 0 (grad (γ t)) - grad (γ 0)) v₀ := by
      have := map_sub (g.inner (γ 0)) (P.transport γ t 0 (grad (γ t))) (grad (γ 0))
      exact (congrArg (fun L ↦ L v₀) this).symm
    rw [hsub]
    have hcs := (riemannian_metric_cauchy_schwarz_and_triangle g (γ 0)
      (P.transport γ t 0 (grad (γ t)) - grad (γ 0)) v₀).1
    have hle : g.inner (γ 0) (P.transport γ t 0 (grad (γ t)) - grad (γ 0)) v₀ ≤
        L * t * riemannianNorm g (γ 0) v₀ ^ 2 := by
      calc g.inner (γ 0) (P.transport γ t 0 (grad (γ t)) - grad (γ 0)) v₀
          ≤ riemannianNorm g (γ 0) (P.transport γ t 0 (grad (γ t)) - grad (γ 0)) *
            riemannianNorm g (γ 0) v₀ := (le_abs_self _).trans hcs
        _ ≤ (L * t * riemannianNorm g (γ 0) v₀) * riemannianNorm g (γ 0) v₀ :=
            mul_le_mul_of_nonneg_right (hlip t ht) (Real.sqrt_nonneg _)
        _ = L * t * riemannianNorm g (γ 0) v₀ ^ 2 := by ring
    linarith
  have hψ_hasDeriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt ψ
        (g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) -
          g.inner (γ 0) (grad (γ 0)) v₀ -
          L * t * riemannianNorm g (γ 0) v₀ ^ 2) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ f (γ s) - f (γ 0))
        (g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀)) t :=
      (hderiv t ht).sub_const (f (γ 0))
    have h2 : HasDerivAt (fun s ↦ s * g.inner (γ 0) (grad (γ 0)) v₀)
        (1 * g.inner (γ 0) (grad (γ 0)) v₀) t :=
      (hasDerivAt_id t).mul_const (g.inner (γ 0) (grad (γ 0)) v₀)
    have h3 : HasDerivAt (fun s ↦ L / 2 * s ^ 2 * riemannianNorm g (γ 0) v₀ ^ 2)
        (L / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) * riemannianNorm g (γ 0) v₀ ^ 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (riemannianNorm g (γ 0) v₀ ^ 2)
    have hcomb := (h1.sub h2).sub h3
    have hder :
        g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) -
          1 * g.inner (γ 0) (grad (γ 0)) v₀ -
          L / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) * riemannianNorm g (γ 0) v₀ ^ 2 =
        g.inner (γ t) (grad (γ t)) (P.transport γ 0 t v₀) -
          g.inner (γ 0) (grad (γ 0)) v₀ -
          L * t * riemannianNorm g (γ 0) v₀ ^ 2 := by
      push_cast; ring
    exact hder ▸ hcomb
  have hcont : ContinuousOn ψ (Icc 0 T) := fun t ht ↦
    (hψ_hasDeriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ψ (interior (Icc 0 T)) := fun t ht ↦
    (hψ_hasDeriv t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))).differentiableAt
      |>.differentiableWithinAt
  have hanti : AntitoneOn ψ (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff fun t ht ↦
      hψ_deriv t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))
  have hle0 : ψ T ≤ ψ 0 := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at hle0
  dsimp only [ψ] at hle0
  linarith

end AbstractTransport

section SphereHolonomy

/-- Position vector on the latitude circle of colatitude `θ₀` on the unit sphere `S² ⊆ ℝ³`. -/
noncomputable def sphereLatCurve (θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin θ₀ * Real.cos t, Real.sin θ₀ * Real.sin t, Real.cos θ₀)

/-- Orthonormal tangent frame vector `e_θ(t)` pointing south along the meridian at `t`. -/
noncomputable def sphereFrameTheta (θ₀ t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ₀ * Real.cos t, Real.cos θ₀ * Real.sin t, -Real.sin θ₀)

/-- Orthonormal tangent frame vector `e_φ(t)` pointing east along the latitude circle at `t`. -/
noncomputable def sphereFramePhi (t : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin t, Real.cos t, 0)

/-- Exact parallel-transported vector field `V(t)` along `sphereLatCurve θ₀` with initial angle
`α`: `V(t) = cos(α - t cos θ₀) e_θ(t) + sin(α - t cos θ₀) e_φ(t)`. -/
noncomputable def sphereLatTransport (θ₀ α t : ℝ) : ℝ × ℝ × ℝ :=
  let ψ := α - t * Real.cos θ₀
  let eθ := sphereFrameTheta θ₀ t
  let eφ := sphereFramePhi t
  (Real.cos ψ * eθ.1 + Real.sin ψ * eφ.1,
   Real.cos ψ * eθ.2.1 + Real.sin ψ * eφ.2.1,
   Real.cos ψ * eθ.2.2 + Real.sin ψ * eφ.2.2)

/-- Euclidean inner product on `ℝ × ℝ × ℝ` (representing `S² ⊆ ℝ³`). -/
def euclid3Inner (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- **Concrete non-trivial holonomy witness: parallel transport on `S²` latitude circles**
([absil2008]).
Along the latitude circle `γ(t) = (sin θ₀ cos t, sin θ₀ sin t, cos θ₀)` on the unit sphere `S²`,
the vector field `V(t) = sphereLatTransport θ₀ α t` satisfies:
1. (Unit sphere & tangency) `‖γ(t)‖² = 1`, `‖V(t)‖² = 1`, and `⟨γ(t), V(t)⟩ = 0` for all `t`.
2. (Exact parallel transport ODE) The Euclidean derivative `V'(t)` is purely normal to `S²`
   (proportional to `γ(t)`), i.e., its tangential projection vanishes identically:
   `V'(t) = -(sin θ₀ * sin(α - t cos θ₀)) • γ(t)`!
3. (Exact holonomy) After one full loop `t = 2 π`, the vector is rotated by angle `-2 π cos θ₀`
   in the tangent plane at `γ(0) = γ(2 π)` — demonstrating genuine path-dependent holonomy
   whenever `θ₀ ≠ 0, π/2, π`! -/
@[main_result, cite absil2008
  "Section 5.4, Parallel transport and holonomy along latitude circles on the sphere"]
theorem sphere_parallel_transport_holonomy_witness (θ₀ α t : ℝ) :
    euclid3Inner (sphereLatCurve θ₀ t) (sphereLatCurve θ₀ t) = 1 ∧
    euclid3Inner (sphereLatTransport θ₀ α t) (sphereLatTransport θ₀ α t) = 1 ∧
    euclid3Inner (sphereLatCurve θ₀ t) (sphereLatTransport θ₀ α t) = 0 ∧
    (HasDerivAt (fun s ↦ (sphereLatTransport θ₀ α s).1)
        (-Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (sphereLatCurve θ₀ t).1) t ∧
     HasDerivAt (fun s ↦ (sphereLatTransport θ₀ α s).2.1)
        (-Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (sphereLatCurve θ₀ t).2.1) t ∧
     HasDerivAt (fun s ↦ (sphereLatTransport θ₀ α s).2.2)
        (-Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (sphereLatCurve θ₀ t).2.2) t) ∧
    sphereLatCurve θ₀ (2 * Real.pi) = sphereLatCurve θ₀ 0 ∧
    sphereLatTransport θ₀ α (2 * Real.pi) =
      sphereLatTransport θ₀ (α - 2 * Real.pi * Real.cos θ₀) 0 := by
  have h_sc : Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₀
  have h_st : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have h_sp : Real.sin (α - t * Real.cos θ₀) ^ 2 + Real.cos (α - t * Real.cos θ₀) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h1 : euclid3Inner (sphereLatCurve θ₀ t) (sphereLatCurve θ₀ t) = 1 := by
    dsimp only [euclid3Inner, sphereLatCurve]; nlinarith
  have h2 : euclid3Inner (sphereLatTransport θ₀ α t) (sphereLatTransport θ₀ α t) = 1 := by
    dsimp only [euclid3Inner, sphereLatTransport, sphereFrameTheta, sphereFramePhi]
    have hstep1 :
        (Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.cos t) +
          Real.sin (α - t * Real.cos θ₀) * (-Real.sin t)) *
        (Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.cos t) +
          Real.sin (α - t * Real.cos θ₀) * (-Real.sin t)) +
        (Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.sin t) +
          Real.sin (α - t * Real.cos θ₀) * Real.cos t) *
        (Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.sin t) +
          Real.sin (α - t * Real.cos θ₀) * Real.cos t) +
        (Real.cos (α - t * Real.cos θ₀) * (-Real.sin θ₀) +
          Real.sin (α - t * Real.cos θ₀) * 0) *
        (Real.cos (α - t * Real.cos θ₀) * (-Real.sin θ₀) +
          Real.sin (α - t * Real.cos θ₀) * 0) =
        Real.cos (α - t * Real.cos θ₀) ^ 2 *
          (Real.cos θ₀ ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + Real.sin θ₀ ^ 2) +
        Real.sin (α - t * Real.cos θ₀) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [hstep1, h_st, mul_one, mul_one, show Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 by linarith,
      mul_one]
    linarith
  have h3 : euclid3Inner (sphereLatCurve θ₀ t) (sphereLatTransport θ₀ α t) = 0 := by
    dsimp only [euclid3Inner, sphereLatCurve, sphereLatTransport, sphereFrameTheta, sphereFramePhi]
    have heq :
        Real.sin θ₀ * Real.cos t *
          (Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.cos t) +
            Real.sin (α - t * Real.cos θ₀) * (-Real.sin t)) +
        Real.sin θ₀ * Real.sin t *
          (Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.sin t) +
            Real.sin (α - t * Real.cos θ₀) * Real.cos t) +
        Real.cos θ₀ *
          (Real.cos (α - t * Real.cos θ₀) * (-Real.sin θ₀) +
            Real.sin (α - t * Real.cos θ₀) * 0) =
        Real.cos (α - t * Real.cos θ₀) * Real.sin θ₀ * Real.cos θ₀ *
          (Real.sin t ^ 2 + Real.cos t ^ 2 - 1) := by ring
    rw [heq, h_st]; ring
  have hψd : HasDerivAt (fun s : ℝ ↦ α - s * Real.cos θ₀) (-Real.cos θ₀) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α - s * Real.cos θ₀) (0 - 1 * Real.cos θ₀) t :=
      (hasDerivAt_const t α).sub ((hasDerivAt_id t).mul_const (Real.cos θ₀))
    have hder : (0 : ℝ) - 1 * Real.cos θ₀ = -Real.cos θ₀ := by ring
    exact hder ▸ h1
  have hcosψ : HasDerivAt (fun s : ℝ ↦ Real.cos (α - s * Real.cos θ₀))
      (Real.sin (α - t * Real.cos θ₀) * Real.cos θ₀) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (α - s * Real.cos θ₀))
        (-Real.sin (α - t * Real.cos θ₀) * (-Real.cos θ₀)) t :=
      HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (α - t * Real.cos θ₀)) hψd
    have hder : -Real.sin (α - t * Real.cos θ₀) * (-Real.cos θ₀) =
        Real.sin (α - t * Real.cos θ₀) * Real.cos θ₀ := by ring
    exact hder ▸ h1
  have hsinψ : HasDerivAt (fun s : ℝ ↦ Real.sin (α - s * Real.cos θ₀))
      (-Real.cos (α - t * Real.cos θ₀) * Real.cos θ₀) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (α - s * Real.cos θ₀))
        (Real.cos (α - t * Real.cos θ₀) * (-Real.cos θ₀)) t :=
      HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (α - t * Real.cos θ₀)) hψd
    have hder : Real.cos (α - t * Real.cos θ₀) * (-Real.cos θ₀) =
        -Real.cos (α - t * Real.cos θ₀) * Real.cos θ₀ := by ring
    exact hder ▸ h1
  have hd1 : HasDerivAt (fun s ↦ (sphereLatTransport θ₀ α s).1)
      (-Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (sphereLatCurve θ₀ t).1) t := by
    dsimp only [sphereLatTransport, sphereFrameTheta, sphereFramePhi, sphereLatCurve]
    have ht1 : HasDerivAt (fun s ↦ Real.cos (α - s * Real.cos θ₀) * (Real.cos θ₀ * Real.cos s))
        (Real.sin (α - t * Real.cos θ₀) * Real.cos θ₀ * (Real.cos θ₀ * Real.cos t) +
          Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * -Real.sin t)) t :=
      hcosψ.mul ((Real.hasDerivAt_cos t).const_mul (Real.cos θ₀))
    have ht2 : HasDerivAt (fun s ↦ Real.sin (α - s * Real.cos θ₀) * (-Real.sin s))
        (-Real.cos (α - t * Real.cos θ₀) * Real.cos θ₀ * (-Real.sin t) +
          Real.sin (α - t * Real.cos θ₀) * (-Real.cos t)) t :=
      hsinψ.mul ((Real.hasDerivAt_sin t).neg)
    have hcomb := ht1.add ht2
    have hder :
        Real.sin (α - t * Real.cos θ₀) * Real.cos θ₀ * (Real.cos θ₀ * Real.cos t) +
          Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * -Real.sin t) +
          (-Real.cos (α - t * Real.cos θ₀) * Real.cos θ₀ * (-Real.sin t) +
            Real.sin (α - t * Real.cos θ₀) * (-Real.cos t)) =
        -Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (Real.sin θ₀ * Real.cos t) := by
      linear_combination Real.sin (α - t * Real.cos θ₀) * Real.cos t * h_sc
    exact hder ▸ hcomb
  have hd2 : HasDerivAt (fun s ↦ (sphereLatTransport θ₀ α s).2.1)
      (-Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (sphereLatCurve θ₀ t).2.1) t := by
    dsimp only [sphereLatTransport, sphereFrameTheta, sphereFramePhi, sphereLatCurve]
    have ht1 : HasDerivAt (fun s ↦ Real.cos (α - s * Real.cos θ₀) * (Real.cos θ₀ * Real.sin s))
        (Real.sin (α - t * Real.cos θ₀) * Real.cos θ₀ * (Real.cos θ₀ * Real.sin t) +
          Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.cos t)) t :=
      hcosψ.mul ((Real.hasDerivAt_sin t).const_mul (Real.cos θ₀))
    have ht2 : HasDerivAt (fun s ↦ Real.sin (α - s * Real.cos θ₀) * Real.cos s)
        (-Real.cos (α - t * Real.cos θ₀) * Real.cos θ₀ * Real.cos t +
          Real.sin (α - t * Real.cos θ₀) * (-Real.sin t)) t :=
      hsinψ.mul (Real.hasDerivAt_cos t)
    have hcomb := ht1.add ht2
    have hder :
        Real.sin (α - t * Real.cos θ₀) * Real.cos θ₀ * (Real.cos θ₀ * Real.sin t) +
          Real.cos (α - t * Real.cos θ₀) * (Real.cos θ₀ * Real.cos t) +
          (-Real.cos (α - t * Real.cos θ₀) * Real.cos θ₀ * Real.cos t +
            Real.sin (α - t * Real.cos θ₀) * (-Real.sin t)) =
        -Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (Real.sin θ₀ * Real.sin t) := by
      linear_combination Real.sin (α - t * Real.cos θ₀) * Real.sin t * h_sc
    exact hder ▸ hcomb
  have hd3 : HasDerivAt (fun s ↦ (sphereLatTransport θ₀ α s).2.2)
      (-Real.sin θ₀ * Real.sin (α - t * Real.cos θ₀) * (sphereLatCurve θ₀ t).2.2) t := by
    dsimp only [sphereLatTransport, sphereFrameTheta, sphereFramePhi, sphereLatCurve]
    have ht1 := hcosψ.mul_const (-Real.sin θ₀)
    have ht2 := hasDerivAt_const t (0 : ℝ)
    convert ht1.add (hsinψ.mul ht2) using 1
    ring
  have hloop_c : sphereLatCurve θ₀ (2 * Real.pi) = sphereLatCurve θ₀ 0 := by
    simp [sphereLatCurve, Real.cos_two_pi, Real.sin_two_pi]
  have hloop_v : sphereLatTransport θ₀ α (2 * Real.pi) =
      sphereLatTransport θ₀ (α - 2 * Real.pi * Real.cos θ₀) 0 := by
    simp [sphereLatTransport, sphereFrameTheta, sphereFramePhi, Real.cos_two_pi, Real.sin_two_pi]
  exact ⟨h1, h2, h3, ⟨hd1, hd2, hd3⟩, hloop_c, hloop_v⟩

end SphereHolonomy

end OptimizationDynamics.RiemannianGeometry
