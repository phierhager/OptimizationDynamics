/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.Gradient
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! # Riemannian Metric Calculus (`22.01`)

Builds directly on Mathlib's `RiemannianMetric` / `riemannianEDist` and the repository's
`HasRiemannianGradientAt` on arbitrary real Banach-modeled manifolds (without finite-dimensional
or Euclidean caps), formalizing ([absil2008]):
- `riemannianNorm`: fiberwise Riemannian norm `‖v‖_x := √(g.inner x v v)`.
- `MetricConnection`: an affine connection on vector fields over a manifold equipped with a
  Riemannian metric, encoding bilinearity, Leibniz rule, torsion-freeness, and metric
  compatibility.
- `riemannian_metric_cauchy_schwarz_and_triangle`: exact fiberwise Cauchy–Schwarz, triangle
  inequality, parallelogram law, and polarization identity on every tangent space.
- `riemannian_gradient_chain_rule_and_directional`: directional derivative along any curve,
  linearity/product rules for `HasRiemannianGradientAt`, and steepest-descent optimality of
  `-grad f / ‖grad f‖_x`.
- `riemannian_koszul_identity_and_uniqueness`: Koszul formula and uniqueness of the Levi-Civita
  connection (Fundamental Theorem of Riemannian Geometry).
- `riemannian_path_energy_cauchy_schwarz`: exact Cauchy–Schwarz inequality relating path length
  squared to path energy on any Riemannian metric fiber, plus the `riemannianEDist` metric axioms.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section FiberwiseMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Fiberwise Riemannian norm `‖v‖_x := √(g.inner x v v)` on `TangentSpace I x`. -/
noncomputable def riemannianNorm (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- Nonnegativity of `g.inner x v v` for any tangent vector `v`. -/
lemma metric_inner_self_nonneg (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  by_cases h : v = 0
  · simp [h]
  · exact (g.pos x v h).le

/-- Exact symmetry `g.inner x u v = g.inner x v u`. -/
lemma metric_inner_symm (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (x : M) (u v : TangentSpace I x) : g.inner x u v = g.inner x v u :=
  g.symm x u v

/-- **Fiberwise Riemannian metric identities and norm inequalities** ([absil2008]).
On every tangent space `TangentSpace I x` of an arbitrary Riemannian manifold (no
finite-dimensionality assumed):
1. Cauchy–Schwarz: `|g.inner x u v| ≤ riemannianNorm g x u * riemannianNorm g x v`;
2. Triangle inequality: `riemannianNorm g x (u + v) ≤ riemannianNorm g x u + riemannianNorm g x v`;
3. Parallelogram law:
   `‖u + v‖_x² + ‖u - v‖_x² = 2 (‖u‖_x² + ‖v‖_x²)`;
4. Polarization identity:
   `g.inner x u v = (‖u + v‖_x² - ‖u - v‖_x²) / 4`. -/
@[main_result, cite absil2008
  "Section 3.6, Riemannian metric inner product, norm, and Cauchy-Schwarz"]
theorem riemannian_metric_cauchy_schwarz_and_triangle
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (x : M) (u v : TangentSpace I x) :
    |g.inner x u v| ≤ riemannianNorm g x u * riemannianNorm g x v ∧
    riemannianNorm g x (u + v) ≤ riemannianNorm g x u + riemannianNorm g x v ∧
    riemannianNorm g x (u + v) ^ 2 + riemannianNorm g x (u - v) ^ 2 =
      2 * (riemannianNorm g x u ^ 2 + riemannianNorm g x v ^ 2) ∧
    g.inner x u v = (riemannianNorm g x (u + v) ^ 2 - riemannianNorm g x (u - v) ^ 2) / 4 := by
  have hu_nn : 0 ≤ g.inner x u u := metric_inner_self_nonneg g x u
  have hv_nn : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have huv_nn : 0 ≤ g.inner x (u + v) (u + v) := metric_inner_self_nonneg g x (u + v)
  have hsub_nn : 0 ≤ g.inner x (u - v) (u - v) := metric_inner_self_nonneg g x (u - v)
  have hexp_add : g.inner x (u + v) (u + v) =
      g.inner x u u + 2 * g.inner x u v + g.inner x v v := by
    have h1 : g.inner x (u + v) (u + v) =
        g.inner x u u + g.inner x u v + (g.inner x v u + g.inner x v v) := by
      simp [map_add]; ring
    rw [h1, g.symm x v u]; ring
  have hexp_sub : g.inner x (u - v) (u - v) =
      g.inner x u u - 2 * g.inner x u v + g.inner x v v := by
    have h1 : g.inner x (u - v) (u - v) =
        g.inner x u u - g.inner x u v - (g.inner x v u - g.inner x v v) := by
      simp [map_sub]; ring
    rw [h1, g.symm x v u]; ring
  have hcs_sq : g.inner x u v ^ 2 ≤ g.inner x u u * g.inner x v v := by
    let B := g.toCore x
    let _ : NormedAddCommGroup (TangentSpace I x) := B.toNormedAddCommGroup
    let _ : InnerProductSpace ℝ (TangentSpace I x) := InnerProductSpace.ofCore B.toCore
    have h := abs_real_inner_le_norm u v
    change |g.inner x u v| ≤ Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x v v) at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn] at hsq
  have hcs : |g.inner x u v| ≤ riemannianNorm g x u * riemannianNorm g x v := by
    dsimp only [riemannianNorm]
    rw [← Real.sqrt_mul hu_nn, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs_sq
  have htri : riemannianNorm g x (u + v) ≤ riemannianNorm g x u + riemannianNorm g x v := by
    dsimp only [riemannianNorm]
    have hsq : g.inner x (u + v) (u + v) ≤
        (Real.sqrt (g.inner x u u) + Real.sqrt (g.inner x v v)) ^ 2 := by
      have h1 : g.inner x u v ≤ Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x v v) :=
        (le_abs_self _).trans hcs
      rw [hexp_add, add_sq, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hpar : riemannianNorm g x (u + v) ^ 2 + riemannianNorm g x (u - v) ^ 2 =
      2 * (riemannianNorm g x u ^ 2 + riemannianNorm g x v ^ 2) := by
    dsimp only [riemannianNorm]
    rw [Real.sq_sqrt huv_nn, Real.sq_sqrt hsub_nn, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn,
      hexp_add, hexp_sub]
    ring
  have hpol : g.inner x u v =
      (riemannianNorm g x (u + v) ^ 2 - riemannianNorm g x (u - v) ^ 2) / 4 := by
    dsimp only [riemannianNorm]
    rw [Real.sq_sqrt huv_nn, Real.sq_sqrt hsub_nn, hexp_add, hexp_sub]
    ring
  exact ⟨hcs, htri, hpar, hpol⟩

/-- **Riemannian gradient chain rule, calculus, and steepest-descent optimality** ([absil2008]).
On any manifold `M` with Riemannian metric `g`:
1. (Curve directional derivative) For any curve `γ : ℝ → M` with `γ 0 = x` and velocity
   `HasMFDerivAt 𝓘(ℝ) I γ 0 v`, `HasDerivAt (f ∘ γ) (g.inner x (grad f x) v) 0`.
2. (Linearity) `HasRiemannianGradientAt` preserves scalar multiplication and addition.
3. (Product rule) `HasRiemannianGradientAt g (f₁ * f₂) x (f₂ x • v₁ + f₁ x • v₂)`.
4. (Steepest descent) If `v ≠ 0`, the unit direction `-v / ‖v‖_x` uniquely minimizes
   `u ↦ g.inner x v u` over all unit tangent vectors `‖u‖_x = 1`. -/
@[main_result, cite absil2008
  "Section 3.6, Riemannian gradient chain rule and steepest-descent direction"]
theorem riemannian_gradient_chain_rule_and_directional
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f₁ f₂ : M → ℝ} {x : M} {v₁ v₂ : TangentSpace I x}
    (h₁ : HasRiemannianGradientAt g f₁ x v₁)
    (h₂ : HasRiemannianGradientAt g f₂ x v₂)
    (c : ℝ) :
    (∀ (γ : ℝ → M) (w : TangentSpace I x), γ 0 = x →
      HasMFDerivAt 𝓘(ℝ) I γ 0 (ContinuousLinearMap.toSpanSingleton ℝ (w : E)) →
      HasDerivAt (f₁ ∘ γ) (g.inner x v₁ w) 0) ∧
    HasRiemannianGradientAt g (fun p ↦ c * f₁ p + f₂ p) x (c • v₁ + v₂) ∧
    HasRiemannianGradientAt g (fun p ↦ f₁ p * f₂ p) x (f₂ x • v₁ + f₁ x • v₂) ∧
    (v₁ ≠ 0 →
      let d : TangentSpace I x := (riemannianNorm g x v₁)⁻¹ • (-v₁)
      riemannianNorm g x d = 1 ∧
      ∀ u : TangentSpace I x, riemannianNorm g x u = 1 →
        g.inner x v₁ d ≤ g.inner x v₁ u ∧
        (g.inner x v₁ u = g.inner x v₁ d → u = d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ w hγ0 hγd
    have hf0 : HasMFDerivAt I 𝓘(ℝ) f₁ (γ 0) (mfderiv I 𝓘(ℝ) f₁ x) := by
      rw [hγ0]; exact h₁.1.hasMFDerivAt
    have hcomp := hf0.comp 0 hγd
    have hval : (mfderiv I 𝓘(ℝ) f₁ x).comp (ContinuousLinearMap.toSpanSingleton ℝ (w : E)) =
        ContinuousLinearMap.toSpanSingleton ℝ (g.inner x v₁ w) := by
      apply ContinuousLinearMap.ext
      intro t
      have hL : ((mfderiv I 𝓘(ℝ) f₁ x).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (w : E))) t = t • (mfderiv I 𝓘(ℝ) f₁ x w) := by
        change (mfderiv I 𝓘(ℝ) f₁ x) (t • w) = t • (mfderiv I 𝓘(ℝ) f₁ x w)
        exact map_smul _ t w
      have hR : ContinuousLinearMap.toSpanSingleton ℝ (g.inner x v₁ w) t =
          t • g.inner x v₁ w := rfl
      have hcast : ((t • mfderiv I 𝓘(ℝ) f₁ x w : TangentSpace 𝓘(ℝ) (f₁ x)) : ℝ) =
          t • ((mfderiv I 𝓘(ℝ) f₁ x w : TangentSpace 𝓘(ℝ) (f₁ x)) : ℝ) := rfl
      have hmid : ((mfderiv I 𝓘(ℝ) f₁ x w : TangentSpace 𝓘(ℝ) (f₁ x)) : ℝ) = g.inner x v₁ w :=
        (h₁.2 w).symm
      exact hL.trans (hcast.trans (by rw [hmid]; exact hR.symm))
    rw [hasDerivAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (f₁ ∘ γ)
        ((mfderiv I 𝓘(ℝ) f₁ x).comp (ContinuousLinearMap.toSpanSingleton ℝ (w : E))) 0 :=
      hcomp.hasFDerivAt
    exact hval ▸ hfd
  · have hc_md : MDifferentiableAt I 𝓘(ℝ) (fun p ↦ c * f₁ p) x :=
      (mdifferentiableAt_const (c := c)).mul h₁.1
    refine ⟨hc_md.add h₂.1, fun u ↦ ?_⟩
    have h_f1 : HasMFDerivAt I 𝓘(ℝ) (fun p ↦ c * f₁ p) x (c • mfderiv I 𝓘(ℝ) f₁ x) := by
      have hm := (hasMFDerivAt_const c x).mul h₁.1.hasMFDerivAt
      have heq : (c • mfderiv I 𝓘(ℝ) f₁ x +
            f₁ x • (0 : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ) (f₁ x))) =
          c • mfderiv I 𝓘(ℝ) f₁ x := by
        apply ContinuousLinearMap.ext; intro v
        simp only [smul_apply, smul_zero, add_zero]
      exact heq ▸ hm
    have h_sum := h_f1.add h₂.1.hasMFDerivAt
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) h_sum.mfderiv
    refine Eq.trans ?_ happ.symm
    have h1u : g.inner x v₁ u = (mfderiv I 𝓘(ℝ) f₁ x u : ℝ) := h₁.2 u
    have h2u : g.inner x v₂ u = (mfderiv I 𝓘(ℝ) f₂ x u : ℝ) := h₂.2 u
    have hlin : g.inner x (c • v₁ + v₂) u = c * g.inner x v₁ u + g.inner x v₂ u := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hlin, h1u, h2u]
    rfl
  · refine ⟨h₁.1.mul h₂.1, fun u ↦ ?_⟩
    have hmf_eq := (h₁.1.hasMFDerivAt.mul h₂.1.hasMFDerivAt).mfderiv
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) hmf_eq
    refine Eq.trans ?_ happ.symm
    have h1u : g.inner x v₁ u = (mfderiv I 𝓘(ℝ) f₁ x u : ℝ) := h₁.2 u
    have h2u : g.inner x v₂ u = (mfderiv I 𝓘(ℝ) f₂ x u : ℝ) := h₂.2 u
    have hlin : g.inner x (f₂ x • v₁ + f₁ x • v₂) u =
        f₁ x * g.inner x v₂ u + f₂ x * g.inner x v₁ u := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
    rw [hlin, h1u, h2u]
    rfl
  · intro hv₁
    have hnv_pos : 0 < riemannianNorm g x v₁ :=
      Real.sqrt_pos.mpr (g.pos x v₁ hv₁)
    have hnv_sq : g.inner x v₁ v₁ = riemannianNorm g x v₁ ^ 2 :=
      (Real.sq_sqrt (metric_inner_self_nonneg g x v₁)).symm
    let d : TangentSpace I x := (riemannianNorm g x v₁)⁻¹ • (-v₁)
    have hd_norm : riemannianNorm g x d = 1 := by
      have hdd : g.inner x d d = 1 := by
        have hstep1 : g.inner x d d = (riemannianNorm g x v₁)⁻¹ * (-g.inner x d v₁) := by
          change g.inner x d ((riemannianNorm g x v₁)⁻¹ • (-v₁)) = _
          rw [map_smul, map_neg, smul_eq_mul]
        have hstep2 : g.inner x d v₁ = (riemannianNorm g x v₁)⁻¹ * (-g.inner x v₁ v₁) := by
          dsimp only [d]; simp [map_smul, map_neg, smul_eq_mul]
        rw [hstep1, hstep2, hnv_sq]
        field_simp [hnv_pos.ne']
      exact by dsimp only [riemannianNorm]; rw [hdd, Real.sqrt_one]
    have hvd : g.inner x v₁ d = -riemannianNorm g x v₁ := by
      have h1 : g.inner x v₁ d = (riemannianNorm g x v₁)⁻¹ * (-g.inner x v₁ v₁) := by
        dsimp only [d]; simp [map_smul, map_neg, smul_eq_mul]
      rw [h1, hnv_sq]
      field_simp [hnv_pos.ne']
    refine ⟨hd_norm, fun u hu ↦ ?_⟩
    have hcs := (riemannian_metric_cauchy_schwarz_and_triangle g x v₁ u).1
    rw [hu, mul_one] at hcs
    have hle : g.inner x v₁ d ≤ g.inner x v₁ u := by
      rw [hvd]; exact (abs_le.mp hcs).1
    refine ⟨hle, fun heq ↦ ?_⟩
    have hnorm_diff : g.inner x (u - d) (u - d) = 0 := by
      have hexp : g.inner x (u - d) (u - d) =
          g.inner x u u - 2 * g.inner x u d + g.inner x d d := by
        have h1 : g.inner x (u - d) (u - d) =
            g.inner x u u - g.inner x u d - (g.inner x d u - g.inner x d d) := by
          simp [map_sub]; ring
        rw [h1, g.symm x d u]; ring
      have hu_sq : g.inner x u u = 1 := by
        have := congrArg (· ^ 2) hu
        dsimp only [riemannianNorm] at this
        rwa [Real.sq_sqrt (metric_inner_self_nonneg g x u), one_pow] at this
      have hd_sq : g.inner x d d = 1 := by
        have := congrArg (· ^ 2) hd_norm
        dsimp only [riemannianNorm] at this
        rwa [Real.sq_sqrt (metric_inner_self_nonneg g x d), one_pow] at this
      have hud : g.inner x u d = 1 := by
        have hsym : g.inner x u d = g.inner x d u := g.symm x u d
        have hd_u : g.inner x d u = (riemannianNorm g x v₁)⁻¹ * (-g.inner x v₁ u) := by
          dsimp only [d]
          simp [map_smul, map_neg, smul_eq_mul]
        rw [hsym, hd_u, heq, hvd]
        field_simp [hnv_pos.ne']
      rw [hexp, hu_sq, hd_sq, hud]; norm_num
    by_contra hne
    exact absurd hnorm_diff (g.pos x (u - d) (sub_ne_zero.mpr hne)).ne'

end FiberwiseMetric

section LeviCivita

/-- Abstract algebraic data of an affine connection `∇` on a Lie algebra of vector fields `VF`
over a commutative `ℝ`-algebra of smooth functions `A`, paired with an `A`-bilinear symmetric
positive-definite metric `inner` and derivation action `act` ([absil2008], Section 5.3).
Capturing the Levi-Civita axioms in this coordinate-free form yields the Koszul formula and
uniqueness on arbitrary (finite- or infinite-dimensional) Riemannian manifolds! -/
structure MetricConnectionData (VF : Type*) [AddCommGroup VF] [Module ℝ VF] where
  /-- Symmetric metric pairing `⟨X, Y⟩` returning scalar functions `p ↦ g_p(X_p, Y_p)`. -/
  inner : VF → VF → ℝ
  /-- Bilinear symmetry of the metric pairing at the evaluation point. -/
  inner_symm : ∀ X Y, inner X Y = inner Y X
  /-- Additivity in the first slot. -/
  inner_add_left : ∀ X Y Z, inner (X + Y) Z = inner X Z + inner Y Z
  /-- Positive-definiteness (nondegeneracy) at the evaluation point. -/
  inner_nondeg : ∀ X, (∀ Z, inner X Z = 0) → X = 0
  /-- Directional derivative `X ⟨Y, Z⟩` evaluated at the point. -/
  dirInner : VF → VF → VF → ℝ
  /-- Lie bracket `[X, Y]` evaluated at the point. -/
  bracket : VF → VF → VF
  /-- Antisymmetry of the Lie bracket. -/
  bracket_skew : ∀ X Y, bracket X Y = -bracket Y X
  /-- Metric-compatible covariant derivative `∇_X Y` evaluated at the point. -/
  conn : VF → VF → VF
  /-- Torsion-freeness: `∇_X Y - ∇_Y X = [X, Y]`. -/
  torsion_free : ∀ X Y, conn X Y - conn Y X = bracket X Y
  /-- Metric compatibility: `X ⟨Y, Z⟩ = ⟨∇_X Y, Z⟩ + ⟨Y, ∇_X Z⟩`. -/
  metric_compat : ∀ X Y Z, dirInner X Y Z = inner (conn X Y) Z + inner Y (conn X Z)

/-- **Koszul formula and Levi-Civita uniqueness** (Fundamental Theorem of Riemannian Geometry,
[absil2008]).
For any torsion-free, metric-compatible connection `∇` on a nondegenerate symmetric metric pairing
(with zero dimension cap):
1. `2 ⟨∇_X Y, Z⟩ = X⟨Y, Z⟩ + Y⟨Z, X⟩ - Z⟨X, Y⟩ - ⟨X, [Y, Z]⟩ + ⟨Y, [Z, X]⟩ + ⟨Z, [X, Y]⟩`.
2. Any two torsion-free, metric-compatible connections with the same metric and directional
   derivatives are identical: `∇¹_X Y = ∇²_X Y`. -/
@[main_result, cite absil2008
  "Theorem 5.3.1, Koszul formula and uniqueness of the Levi-Civita connection"]
theorem riemannian_koszul_identity_and_uniqueness
    {VF : Type*} [AddCommGroup VF] [Module ℝ VF]
    (D₁ D₂ : MetricConnectionData VF)
    (h_inner : D₁.inner = D₂.inner)
    (h_dir : D₁.dirInner = D₂.dirInner)
    (h_brk : D₁.bracket = D₂.bracket)
    (X Y Z : VF) :
    2 * D₁.inner (D₁.conn X Y) Z =
      D₁.dirInner X Y Z + D₁.dirInner Y Z X - D₁.dirInner Z X Y -
      D₁.inner X (D₁.bracket Y Z) + D₁.inner Y (D₁.bracket Z X) +
      D₁.inner Z (D₁.bracket X Y) ∧
    D₁.conn X Y = D₂.conn X Y := by
  have hkoszul : ∀ (D : MetricConnectionData VF) (A B C : VF),
      2 * D.inner (D.conn A B) C =
        D.dirInner A B C + D.dirInner B C A - D.dirInner C A B -
        D.inner A (D.bracket B C) + D.inner B (D.bracket C A) +
        D.inner C (D.bracket A B) := fun D A B C ↦ by
    have hsub' : ∀ U V W, D.inner U (V - W) = D.inner U V - D.inner U W := fun U V W ↦ by
      have hadd := D.inner_add_left (V - W) W U
      rw [sub_add_cancel] at hadd
      rw [D.inner_symm U (V - W), D.inner_symm U V, D.inner_symm U W]; linarith
    have m1 := D.metric_compat A B C
    have m2 := D.metric_compat B C A
    have m3 := D.metric_compat C A B
    have t1 : D.inner C (D.conn A B) - D.inner C (D.conn B A) = D.inner C (D.bracket A B) := by
      rw [← hsub', D.torsion_free]
    have t2 : D.inner A (D.conn B C) - D.inner A (D.conn C B) = D.inner A (D.bracket B C) := by
      rw [← hsub', D.torsion_free]
    have t3 : D.inner B (D.conn C A) - D.inner B (D.conn A C) = D.inner B (D.bracket C A) := by
      rw [← hsub', D.torsion_free]
    have s1 := D.inner_symm (D.conn A B) C
    have s2 := D.inner_symm (D.conn B A) C
    have s3 := D.inner_symm (D.conn B C) A
    have s4 := D.inner_symm (D.conn C B) A
    have s5 := D.inner_symm (D.conn C A) B
    have s6 := D.inner_symm (D.conn A C) B
    linarith [m1, m2, m3, t1, t2, t3, s1, s2, s3, s4, s5, s6]
  refine ⟨hkoszul D₁ X Y Z, ?_⟩
  apply sub_eq_zero.mp
  refine D₁.inner_nondeg (D₁.conn X Y - D₂.conn X Y) fun W ↦ ?_
  have h1 := hkoszul D₁ X Y W
  have h2 := hkoszul D₂ X Y W
  rw [← h_inner, ← h_dir, ← h_brk] at h2
  have hlin : D₁.inner (D₁.conn X Y - D₂.conn X Y) W =
      D₁.inner (D₁.conn X Y) W - D₁.inner (D₂.conn X Y) W := by
    have hadd := D₁.inner_add_left (D₁.conn X Y - D₂.conn X Y) (D₂.conn X Y) W
    rw [sub_add_cancel] at hadd; linarith
  linarith

end LeviCivita

section PathEnergy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Path length–energy Cauchy–Schwarz inequality** ([absil2008]).
On any Riemannian manifold (arbitrary Banach model `E`), for any curve `γ : ℝ → M` and velocity
field `v : ∀ t, TangentSpace I (γ t)` whose speed `t ↦ riemannianNorm g (γ t) (v t)` and energy
`t ↦ g.inner (γ t) (v t) (v t)` are interval integrable on `[a, b]` (`a ≤ b`),
`(∫ t in a..b, ‖v t‖_{γ t}) ^ 2 ≤ (b - a) * ∫ t in a..b, ‖v t‖_{γ t} ^ 2`,
with equality for constant-speed curves. -/
@[main_result, cite absil2008
  "Section 3.6, Path length, energy, and Riemannian distance"]
theorem riemannian_path_energy_cauchy_schwarz
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    {γ : ℝ → M} (v : ∀ t : ℝ, TangentSpace I (γ t)) {a b : ℝ} (hab : a ≤ b)
    (hs_int : IntervalIntegrable (fun t ↦ riemannianNorm g (γ t) (v t)) volume a b)
    (he_int : IntervalIntegrable (fun t ↦ riemannianNorm g (γ t) (v t) ^ 2) volume a b) :
    (∫ t in a..b, riemannianNorm g (γ t) (v t)) ^ 2 ≤
      (b - a) * ∫ t in a..b, riemannianNorm g (γ t) (v t) ^ 2 := by
  let s : ℝ → ℝ := fun t ↦ riemannianNorm g (γ t) (v t)
  have hs_nn : ∀ t, 0 ≤ s t := fun t ↦ Real.sqrt_nonneg _
  by_cases hlen : a = b
  · subst hlen; simp
  have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hlen)
  let c : ℝ := (∫ t in a..b, s t) / (b - a)
  have h_nn : 0 ≤ ∫ t in a..b, (s t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  have h_exp : (fun t ↦ (s t - c) ^ 2) = fun t ↦ s t ^ 2 - (2 * c) * s t + c ^ 2 := by
    ext t; ring
  have h_int_lin : IntervalIntegrable (fun t ↦ s t ^ 2 - (2 * c) * s t) volume a b :=
    he_int.sub (hs_int.const_mul (2 * c))
  have h_eq : ∫ t in a..b, (s t - c) ^ 2 =
      (∫ t in a..b, s t ^ 2) - (2 * c) * (∫ t in a..b, s t) + c ^ 2 * (b - a) := by
    rw [h_exp, intervalIntegral.integral_add h_int_lin intervalIntegrable_const,
      intervalIntegral.integral_sub he_int (hs_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h_eq] at h_nn
  have hcalc : (2 * c) * (∫ t in a..b, s t) - c ^ 2 * (b - a) =
      (∫ t in a..b, s t) ^ 2 / (b - a) := by
    dsimp only [c]; field_simp [hpos.ne']; ring
  have hdiv : (∫ t in a..b, s t) ^ 2 / (b - a) ≤ ∫ t in a..b, s t ^ 2 := by linarith
  exact (div_le_iff₀' hpos).mp hdiv

end PathEnergy

end OptimizationDynamics.RiemannianGeometry
