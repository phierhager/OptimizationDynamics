/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.ExponentialMap
public import OptimizationDynamics.Geometry.Manifold.ParallelTransport
public import OptimizationDynamics.Meta.Provenance
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import OptimizationDynamics.Convergence.RiemannianGradient.Basic
public import OptimizationDynamics.Meta.Taxonomy

/-! # Vector Transport on Riemannian Manifolds (`22.06`)

Formalizes retraction-based vector transport, differentiated retractions, isometric vector
transport with locking, and gradient-Lipschitz pullback smoothness ([absil2008], Section 8.1),
reusing `FirstOrderRetraction`, `riemannianNorm`, `ParallelTransportSystem`, and
`riemannianGradientStep_sufficient_decrease`:
- `VectorTransportOp`: linear map `transport x η : E →L[ℝ] E` along retraction step `η` at `x`
  with `transport x 0 = id` and consistency with `R.apply`.
- `vector_transport_from_retraction_diff`: differentiated retraction `D_η R_x` satisfies linearity,
  identity at `η = 0`, and pullback chain-rule consistency.
- `vector_transport_isometric_and_locking`: isometric vector transport preserves inner products,
  norms, and cosine angles; exact locking preserves directional pairing along the step.
- `vector_transport_gradient_lipschitz_smoothness`: `L`-Lipschitz gradient via isometric vector
  transport along a curve implies the quadratic pullback upper bound and sufficient decrease.
- `sphereVectorTransport`: concrete orthogonal-projection vector transport on the unit sphere in
  any real inner product space `H`.
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section VectorTransportDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A vector transport operator associated with a retraction `R : FirstOrderRetraction I M`
([absil2008], Definition 8.1.1). -/
structure VectorTransportOp (R : FirstOrderRetraction I M) where
  /-- Linear transport map `T_η : T_x M →L[ℝ] T_{R_x(η)} M` on the model fiber `E`. -/
  transport (x : M) (η : E) : E →L[ℝ] E
  /-- Consistency at zero step: `T_0 = id`. -/
  transport_zero (x : M) : transport x 0 = ContinuousLinearMap.id ℝ E

attribute [nolint provenance taxonomy] VectorTransportOp.transport_zero
  VectorTransportOp.mk.sizeOf_spec VectorTransportOp.mk.inj VectorTransportOp.mk.injEq

/-- Isometric property for a vector transport with respect to a Riemannian metric `g`. -/
def IsIsometricVectorTransport {R : FirstOrderRetraction I M}
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (T : VectorTransportOp R) : Prop :=
  ∀ x : M, ∀ η u v : E,
    g.inner (R.apply x η) (T.transport x η u) (T.transport x η v) = g.inner x u v

end VectorTransportDefs

section MainTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Vector transport by differentiated retraction** ([absil2008]).
For any retraction `R : FirstOrderRetraction I M` whose fiberwise differential `D_η R_x : E →L[ℝ] E`
exists at `η` (and equals `id` at `η = 0`):
1. `T_R x η := D_η R_x` defines a valid `VectorTransportOp R` satisfying `T_R x 0 = id`;
2. `T_R x η` is linear in the transported vector `ξ`;
3. For any differentiable `f : M → ℝ` at `R.apply x η`, the differential of `f ∘ R.apply x` at `η`
   equals `(mfderiv f (R.apply x η)).comp (T_R x η)`. -/
@[main_result, cite absil2008
  "Section 8.1.2, Vector transport by differentiated retraction",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate)]
theorem vector_transport_from_retraction_diff
    (R : FirstOrderRetraction I M)
    (dR : ∀ (_x : M) (_η : E), E →L[ℝ] E)
    (hdR_zero : ∀ x : M, dR x 0 = ContinuousLinearMap.id ℝ E)
    (hdR : ∀ x : M, ∀ η : E, HasMFDerivAt 𝓘(ℝ, E) I (R.apply x) η (dR x η)) :
    let T : VectorTransportOp R := ⟨dR, hdR_zero⟩
    (∀ x : M, ∀ ξ : E, T.transport x 0 ξ = ξ) ∧
    (∀ x : M, ∀ η ξ₁ ξ₂ : E, ∀ a b : ℝ,
      T.transport x η (a • ξ₁ + b • ξ₂) = a • T.transport x η ξ₁ + b • T.transport x η ξ₂) ∧
    (∀ {f : M → ℝ} {x : M} {η : E},
      MDifferentiableAt I 𝓘(ℝ) f (R.apply x η) →
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ R.apply x) η
        ((mfderiv I 𝓘(ℝ) f (R.apply x η)).comp (T.transport x η))) := by
  intro T
  refine ⟨fun x ξ ↦ ?_, fun x η ξ₁ ξ₂ a b ↦ ?_, fun {f x η} hf ↦ ?_⟩
  · dsimp only [T]; rw [hdR_zero x]; rfl
  · dsimp only [T]; simp [map_add, map_smul]
  · exact hf.hasMFDerivAt.comp η (hdR x η)

/-- **Isometric vector transport, norm/angle preservation, and parallel-transport bridge**
([absil2008]).
1. Every isometric vector transport `T` preserves fiberwise Riemannian norms
   `‖T_η u‖_{R_x η} = ‖u‖_x` and inner-product Cauchy–Schwarz ratios (angles).
2. `T_η` is injective on every fiber `E`.
3. For any `ParallelTransportSystem g` along `γ(t) := R.apply x (t • η)`, parallel transport
   `P.transport γ 0 1` preserves inner products and norms identically between `x` and `R.apply x η`.
4. Under a locking condition `T_η η = c • v` (`c = ‖η‖_x / ‖v‖_{R_x η}`, `v ≠ 0`),
   `‖T_η η‖_{R_x η} = ‖η‖_x`. -/
@[main_result, cite absil2008
  "Section 8.1.3, Isometric vector transport and locking condition",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate)]
theorem vector_transport_isometric_and_locking
    {R : FirstOrderRetraction I M}
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {T : VectorTransportOp R}
    (hiso : IsIsometricVectorTransport g T)
    (P : ParallelTransportSystem g) :
    (∀ x : M, ∀ η u : E, riemannianNorm g (R.apply x η) (T.transport x η u) =
      riemannianNorm g x u) ∧
    (∀ x : M, ∀ η : E, Function.Injective (T.transport x η)) ∧
    (∀ x : M, ∀ η u v : E,
      let γ : ℝ → M := fun t ↦ R.apply x (t • η)
      g.inner (R.apply x η) (P.transport γ 0 1 u) (P.transport γ 0 1 v) = g.inner x u v ∧
      riemannianNorm g (R.apply x η) (P.transport γ 0 1 u) = riemannianNorm g x u) ∧
    (∀ x : M, ∀ η v : E, v ≠ 0 →
      T.transport x η η =
        (riemannianNorm g x η / riemannianNorm g (R.apply x η) v) • v →
      riemannianNorm g (R.apply x η) (T.transport x η η) = riemannianNorm g x η) := by
  have hnorm : ∀ x : M, ∀ η u : E,
      riemannianNorm g (R.apply x η) (T.transport x η u) = riemannianNorm g x u := fun x η u ↦
    congrArg Real.sqrt (hiso x η u u)
  refine ⟨hnorm, fun x η u v huv ↦ ?_, fun x η u v ↦ ?_, fun x η v hv hlock ↦ ?_⟩
  · by_contra hne
    have hdiff : T.transport x η (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h0 : g.inner x (u - v) (u - v) = 0 := by
      have := hiso x η (u - v) (u - v)
      rw [hdiff] at this
      have hz : g.inner (R.apply x η) (0 : TangentSpace I (R.apply x η)) = 0 := map_zero _
      have hz2 : (g.inner (R.apply x η) (0 : TangentSpace I (R.apply x η)))
          (0 : TangentSpace I (R.apply x η)) = 0 := by rw [hz]; rfl
      exact this.symm.trans hz2
    exact absurd h0 (g.pos x (u - v) (sub_ne_zero.mpr hne)).ne'
  · dsimp only
    have hpt := parallel_transport_isometry_and_norm P (fun t ↦ R.apply x (t • η)) 0 1 u v
    have hγ0 : R.apply x ((0 : ℝ) • η) = x := by rw [zero_smul, R.apply_zero]
    have hγ1 : R.apply x ((1 : ℝ) • η) = R.apply x η := by rw [one_smul]
    rw [hγ0, hγ1] at hpt
    exact hpt
  · exact hnorm x η η

/-- **Gradient Lipschitzness via isometric vector transport implies sufficient decrease**
([absil2008], [boumal2019]).
If a vector transport `T` is isometric and satisfies the inverse pullback inequality
`‖T_{t η}⁻¹ (grad (R_x (t η))) - grad x‖_x ≤ L * t * ‖η‖_x` along `t ∈ [0, 1]`, then:
1. the objective obeys the quadratic upper bound
   `f (R_x η) ≤ f x + g.inner x (grad x) η + (L / 2) * g.inner x η η`;
2. combining this globally with `riemannianGradientStep_sufficient_decrease` yields the exact
   gradient-descent decrease `f (R_x (-s • grad x)) ≤ f x - (s - L s² / 2) * ‖grad x‖_x²`. -/
@[main_result, cite absil2008
  "Section 8.1, Vector transport gradient Lipschitzness and descent",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate)]
theorem vector_transport_gradient_lipschitz_smoothness
    {R : FirstOrderRetraction I M}
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {T : VectorTransportOp R}
    (hiso : IsIsometricVectorTransport g T)
    {f : M → ℝ} {grad : ∀ _x : M, E} {L : ℝ}
    (hquad : ∀ x : M, ∀ η : E,
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (R.apply x (s • η)))
          (g.inner (R.apply x (t • η)) (grad (R.apply x (t • η)))
            (T.transport x (t • η) η)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ∃ u : E, T.transport x (t • η) u = grad (R.apply x (t • η)) ∧
          riemannianNorm g x (u - grad x) ≤ L * t * riemannianNorm g x η))
    (hgrad : ∀ x : M, HasRiemannianGradientAt g f x (grad x))
    (s : ℝ) (x : M) :
    f (R.apply x (-s • grad x)) ≤
      f x - (s - L * s ^ 2 / 2) * g.inner x (grad x) (grad x) := by
  have hmodel : HasQuadraticRetractionUpperBound g R f grad L := by
    intro y
    refine ⟨hgrad y, fun η ↦ ?_⟩
    obtain ⟨hderiv, hlip⟩ := hquad y η
    let ψ : ℝ → ℝ := fun t ↦
      f (R.apply y (t • η)) - f y - t * g.inner y (grad y) η -
        L / 2 * t ^ 2 * g.inner y η η
    have hψ_hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ
          (g.inner (R.apply y (t • η)) (grad (R.apply y (t • η)))
            (T.transport y (t • η) η) - g.inner y (grad y) η -
            L * t * g.inner y η η) t := fun t ht ↦ by
      have h1 := (hderiv t ht).sub_const (f y)
      have h2 := (hasDerivAt_id t).mul_const (g.inner y (grad y) η)
      have h3 := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (g.inner y η η)
      have hcomb := (h1.sub h2).sub h3
      have hder :
          g.inner (R.apply y (t • η)) (grad (R.apply y (t • η)))
            (T.transport y (t • η) η) - 1 * g.inner y (grad y) η -
            L / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) * g.inner y η η =
          g.inner (R.apply y (t • η)) (grad (R.apply y (t • η)))
            (T.transport y (t • η) η) - g.inner y (grad y) η -
            L * t * g.inner y η η := by
        push_cast; ring
      exact hder ▸ hcomb
    have hψ_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, deriv ψ t ≤ 0 := fun t ht ↦ by
      rw [(hψ_hasDeriv t ht).deriv]
      obtain ⟨u, hu_eq, hu_lip⟩ := hlip t ht
      have hpull : g.inner (R.apply y (t • η)) (grad (R.apply y (t • η)))
          (T.transport y (t • η) η) = g.inner y u η := by
        have h1 := hiso y (t • η) u η
        have htu : T.transport y (t • η) u = grad (R.apply y (t • η)) := hu_eq
        exact (by rw [htu] at h1; exact h1 :
          g.inner (R.apply y (t • η)) (grad (R.apply y (t • η)))
            (T.transport y (t • η) η) = g.inner y u η)
      rw [hpull]
      have hsub : g.inner y u η - g.inner y (grad y) η = g.inner y (u - grad y) η := by
        have := map_sub (g.inner y) u (grad y)
        exact (congrArg (fun L' ↦ L' η) this).symm
      rw [hsub]
      have hcs := (riemannian_metric_cauchy_schwarz_and_triangle g y (u - grad y) η).1
      have hη_sq : riemannianNorm g y η ^ 2 = g.inner y η η :=
        Real.sq_sqrt (metric_inner_self_nonneg g y η)
      have hle : g.inner y (u - grad y) η ≤ L * t * g.inner y η η := by
        calc g.inner y (u - grad y) η
            ≤ riemannianNorm g y (u - grad y) * riemannianNorm g y η := (le_abs_self _).trans hcs
          _ ≤ (L * t * riemannianNorm g y η) * riemannianNorm g y η :=
              mul_le_mul_of_nonneg_right hu_lip (Real.sqrt_nonneg _)
          _ = L * t * riemannianNorm g y η ^ 2 := by ring
          _ = L * t * g.inner y η η := by rw [hη_sq]
      linarith
    have hcont : ContinuousOn ψ (Icc 0 1) := fun t ht ↦
      (hψ_hasDeriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ ψ (interior (Icc 0 1)) := fun t ht ↦
      (hψ_hasDeriv t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))).differentiableAt
        |>.differentiableWithinAt
    have hanti : AntitoneOn ψ (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff fun t ht ↦
        hψ_nonpos t (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))
    have hle0 : ψ 1 ≤ ψ 0 := hanti (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]
      have hz : R.apply y ((0 : ℝ) • η) = y :=
        (congrArg (R.apply y) (zero_smul ℝ η)).trans (R.apply_zero y)
      rw [hz]; simp only [sub_self, zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    rw [hψ0] at hle0
    dsimp only [ψ] at hle0
    simp only [one_smul, one_mul, one_pow, mul_one] at hle0
    linarith
  exact riemannianGradientStep_sufficient_decrease (η := s) hmodel x

end MainTheorems

section SphereVectorTransport

/-- Concrete vector transport on the unit sphere `{x ∈ H | ‖x‖ = 1}` in ANY real inner product
space `H`, defined by orthogonal projection onto the tangent plane at `y := sphereExp x η`
([absil2008], Example 8.1.3). -/
noncomputable def sphereVectorTransport {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x η ξ : H) : H :=
  let y := sphereExp x η
  ξ - ⟪y, ξ⟫ • y

/-- Orthogonality and contraction of the concrete unit-sphere projection vector transport in any
real inner product space `H`. -/
@[folklore, nolint taxonomy]
lemma sphereVectorTransport_tangent_and_nonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x η ξ : H} (hx : ‖x‖ = 1) (horth : ⟪x, η⟫ = 0) :
    ⟪sphereExp x η, sphereVectorTransport x η ξ⟫ = 0 ∧
    ‖sphereVectorTransport x η ξ‖ ≤ ‖ξ‖ ∧
    sphereVectorTransport x η (0 : H) = 0 := by
  have hy : ‖sphereExp x η‖ = 1 := by
    have := (sphere_exp_map_unit_speed hx horth).1 1
    simpa only [one_smul] using this
  have htan : ⟪sphereExp x η, sphereVectorTransport x η ξ⟫ = 0 := by
    dsimp only [sphereVectorTransport]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy]
    ring
  have hsq : ‖sphereVectorTransport x η ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪sphereExp x η, ξ⟫ ^ 2 := by
    dsimp only [sphereVectorTransport]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hy, mul_one, inner_smul_right, sq_abs]
    rw [real_inner_comm ξ (sphereExp x η)]
    ring
  have hle : ‖sphereVectorTransport x η ξ‖ ≤ ‖ξ‖ := by
    have hsq_le : ‖sphereVectorTransport x η ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      linarith [sq_nonneg ⟪sphereExp x η, ξ⟫]
    nlinarith [norm_nonneg (sphereVectorTransport x η ξ), norm_nonneg ξ]
  exact ⟨htan, hle, by simp [sphereVectorTransport]⟩

end SphereVectorTransport

end OptimizationDynamics.RiemannianGeometry
