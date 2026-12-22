/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv

/-!
# Riemannian gradients and retractions

The gradient represents the manifold differential using the metric on the
actual tangent space. A retraction has the identity differential at each
zero tangent vector, so its pullback preserves the first-order model.
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold

namespace OptimizationDynamics

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- `v` is the Riemannian gradient of `f` at `x` when its metric pairing represents the
    manifold differential of `f`. -/
def HasRiemannianGradientAt (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (f : M → ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  MDifferentiableAt I 𝓘(ℝ) f x ∧ ∀ u, g.inner x v u = mfderiv I 𝓘(ℝ) f x u

omit [IsManifold I 1 M] in
/-- The Riemannian gradient is unique where it exists. -/
theorem HasRiemannianGradientAt.unique
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)} {f : M → ℝ} {x : M}
    {v w : TangentSpace I x} (hv : HasRiemannianGradientAt g f x v)
    (hw : HasRiemannianGradientAt g f x w) : v = w := by
  by_contra h
  have hpos := g.pos x (v - w) (sub_ne_zero.mpr h)
  have heq : g.inner x v = g.inner x w := by
    ext u
    exact (hv.2 u).trans (hw.2 u).symm
  have hzero : g.inner x (v - w) = 0 := by rw [map_sub, heq, sub_self]
  simp [hzero] at hpos

omit [IsManifold I 1 M] in
/-- Zero gradient characterizes first-order criticality on a differentiable manifold. -/
theorem hasRiemannianGradientAt_zero_iff
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)} {f : M → ℝ} {x : M} :
    HasRiemannianGradientAt g f x 0 ↔ MDifferentiableAt I 𝓘(ℝ) f x ∧ mfderiv I 𝓘(ℝ) f x = 0 := by
  constructor
  · intro h
    refine ⟨h.1, ContinuousLinearMap.ext fun u ↦ ?_⟩
    have hu : (0 : ℝ) = mfderiv I 𝓘(ℝ) f x u := by simpa using h.2 u
    exact hu.symm
  · rintro ⟨hf, hm⟩
    refine ⟨hf, fun u ↦ ?_⟩
    rw [hm]
    change g.inner x 0 u = (0 : ℝ)
    simp

/-- A retraction on the tangent bundle in the sense of [absil2008], Definition 4.1.1, with
    the two conditions used for first-order optimization. -/
structure FirstOrderRetraction (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- Retraction on the tangent fiber at the given base point. -/
  apply (x : M) : E → M
  /-- A zero step returns the base point. -/
  apply_zero (x : M) : apply x 0 = x
  /-- The differential at zero is the identity on the tangent fiber. -/
  hasMFDerivAt_zero (x : M) : HasMFDerivAt 𝓘(ℝ, E) I (apply x) 0 (ContinuousLinearMap.id ℝ E)

/-- Retraction-based Riemannian gradient descent, using the given gradient section. -/
noncomputable def riemannianGradientStep (R : FirstOrderRetraction I M) (η : ℝ)
    (grad : ∀ x : M, TangentSpace I x) (x : M) : M := R.apply x (-η • grad x : TangentSpace I x)

omit [IsManifold I 1 M] in
/-- The pullback objective through a retraction has the same differential at zero as the
    objective at the base point. This is the first-order identity of [absil2008], Chapter 4. -/
@[main_result, cite absil2008 "Chapter 4, retractions and pullback objectives" (relation := exact)]
theorem FirstOrderRetraction.pullbackDerivative_at_zero (R : FirstOrderRetraction I M)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ R.apply x) 0 (mfderiv I 𝓘(ℝ) f x) := by
  have hd : HasMFDerivAt I 𝓘(ℝ) f (R.apply x 0) (mfderiv I 𝓘(ℝ) f x) := by
    rw [R.apply_zero]
    exact hf.hasMFDerivAt
  let F : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f x
  have h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ R.apply x) 0 (F.comp (ContinuousLinearMap.id ℝ E)) :=
    hd.comp 0 (R.hasMFDerivAt_zero x)
  exact (congrArg (fun D : E →L[ℝ] ℝ ↦ HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ R.apply x) 0 D)
    (ContinuousLinearMap.comp_id F)).mp h

omit [IsManifold I 1 M] in
/-- Convexity along a retraction segment gives the tangent first-order
inequality evaluated at its originating vector. -/
theorem FirstOrderRetraction.inner_le_sub_of_convex_segment
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)} {R : FirstOrderRetraction I M}
    {f : M → ℝ} {x : M} {v w : TangentSpace I x}
    (hgrad : HasRiemannianGradientAt g f x v)
    (hc : ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ f (R.apply x (t • w)))) :
    g.inner x v w ≤ f (R.apply x w) - f x := by
  let d : E := w
  have hw : HasDerivAt (fun t : ℝ ↦ t • d) d 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const d
  have h := (R.pullbackDerivative_at_zero hgrad.1).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ ↦ f (R.apply x (t • d))) (g.inner x v w) 0 := by
    rw [hgrad.2 w]
    exact h.comp_hasDerivAt_of_eq 0 hw (zero_smul ℝ d).symm
  have hc' : ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ f (R.apply x (t • d))) := hc
  have hl := hc'.fderiv_apply_sub_le (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) hd.hasFDerivAt
  rw [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul, one_smul] at hl
  have hzero : R.apply x (0 : E) = x := R.apply_zero x
  rwa [hzero] at hl

@[deprecated (since := "2026-12-13")]
alias FirstOrderRetraction.hasMFDerivAt_pullback :=
  FirstOrderRetraction.pullbackDerivative_at_zero

end OptimizationDynamics
