/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.MetricCalculus
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Riemannian Gradient Flows (`22.08`)

Formalizes continuous-time Riemannian gradient flows `γ'(t) = -grad f (γ t)` on arbitrary
Banach-modeled manifolds ([zhang2016]), proving:
- `riemannian_gradient_flow_energy_dissipation`: exact energy-dissipation identity
  `f (γ T) + ∫ t in 0..T, ‖grad (γ t)‖_{γ t}² = f (γ 0)`, monotone objective decrease, and
  average squared gradient-norm bound `(1 / T) ∫ ‖grad (γ t)‖² ≤ (f (γ 0) - fmin) / T`.
- `riemannian_gradient_flow_pl_exponential_decay`: under the Riemannian Polyak–Łojasiewicz
  inequality `2 μ (f x - f*) ≤ ‖grad x‖_x²`, exact Grönwall exponential decay
  `f (γ t) - f* ≤ exp (-2 μ t) * (f (γ 0) - f*)` for all `t ≥ 0`.
- `riemannian_gradient_flow_geodesic_convex_rate`: under a geodesic convexity Lyapunov
  dissipation `E'(t) ≤ -(f (γ t) - f*)` (where `E(t) = (1/2) d²(γ t, x*)`), exact `O(1 / t)`
  objective gap `f (γ t) - f* ≤ E 0 / t` for all `t > 0`!
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section GradientFlows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve `γ : ℝ → M` is a *Riemannian gradient flow* for `(f, grad)` with respect to metric `g`
if its objective evolves by exact steepest-descent energy dissipation
`d/dt f(γ(t)) = -‖grad (γ t)‖_{γ t}²` ([zhang2016]). -/
def IsRiemannianGradientFlow
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (f : M → ℝ) (grad : ∀ x : M, TangentSpace I x) (γ : ℝ → M) : Prop :=
  ∀ t : ℝ, HasDerivAt (f ∘ γ) (-(riemannianNorm g (γ t) (grad (γ t)) ^ 2)) t

/-- **Energy dissipation and average stationarity of Riemannian gradient flows** ([zhang2016]).
For any gradient flow `γ` on an arbitrary Banach-modeled Riemannian manifold:
1. (Energy identity) `f (γ T) + ∫ t in 0..T, ‖grad (γ t)‖_{γ t}² = f (γ 0)` for all `T ≥ 0`;
2. (Monotonicity) `t ↦ f (γ t)` is antitone on `ℝ`;
3. (Stationarity rate) if `fmin ≤ f x` for all `x` and `T > 0`,
   `(∫ t in 0..T, ‖grad (γ t)‖_{γ t}²) / T ≤ (f (γ 0) - fmin) / T`. -/
@[main_result, cite zhang2016
  "Section 2, Energy dissipation of continuous-time Riemannian gradient flow"]
theorem riemannian_gradient_flow_energy_dissipation
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {γ : ℝ → M}
    (hflow : IsRiemannianGradientFlow g f grad γ)
    (hcont : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ riemannianNorm g (γ t) (grad (γ t)) ^ 2) volume 0 T) :
    (∀ T : ℝ, 0 ≤ T →
      f (γ T) + ∫ t in (0 : ℝ)..T, riemannianNorm g (γ t) (grad (γ t)) ^ 2 = f (γ 0)) ∧
    Antitone (f ∘ γ) ∧
    (∀ {fmin T : ℝ}, (∀ x : M, fmin ≤ f x) → 0 < T →
      (∫ t in (0 : ℝ)..T, riemannianNorm g (γ t) (grad (γ t)) ^ 2) / T ≤ (f (γ 0) - fmin) / T) := by
  have henergy : ∀ T : ℝ, 0 ≤ T →
      f (γ T) + ∫ t in (0 : ℝ)..T, riemannianNorm g (γ t) (grad (γ t)) ^ 2 = f (γ 0) :=
    fun T hT ↦ by
      have hftc : ∫ t in (0 : ℝ)..T, (-(riemannianNorm g (γ t) (grad (γ t)) ^ 2)) =
          f (γ T) - f (γ 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hflow t) (hcont T hT).neg
      rw [intervalIntegral.integral_neg] at hftc
      linarith
  have hanti : Antitone (f ∘ γ) :=
    antitone_of_deriv_nonpos (fun t ↦ (hflow t).differentiableAt) fun t ↦ by
      rw [(hflow t).deriv]
      exact neg_nonpos.mpr (sq_nonneg _)
  refine ⟨henergy, hanti, fun {fmin T} hfmin hT ↦ ?_⟩
  have he := henergy T hT.le
  have hle : ∫ t in (0 : ℝ)..T, riemannianNorm g (γ t) (grad (γ t)) ^ 2 ≤ f (γ 0) - fmin := by
    linarith [hfmin (γ T)]
  exact div_le_div_of_nonneg_right hle hT.le

/-- **Exponential convergence of Riemannian gradient flow under the PL inequality** ([zhang2016]).
If `γ` is a Riemannian gradient flow and `f` satisfies the Riemannian Polyak–Łojasiewicz inequality
`2 μ (f x - fStar) ≤ ‖grad x‖_x²` (`μ ≥ 0`), then for all `t ≥ 0`:
`f (γ t) - fStar ≤ Real.exp (-2 * μ * t) * (f (γ 0) - fStar)`. -/
@[main_result, cite zhang2016
  "Section 2, Exponential decay of Riemannian gradient flow under PL inequality"]
theorem riemannian_gradient_flow_pl_exponential_decay
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {γ : ℝ → M}
    {fStar μ : ℝ}
    (hflow : IsRiemannianGradientFlow g f grad γ)
    (hpl : ∀ x : M, 2 * μ * (f x - fStar) ≤ riemannianNorm g x (grad x) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    f (γ t) - fStar ≤ Real.exp (-2 * μ * t) * (f (γ 0) - fStar) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * (f (γ s) - fStar)
  have hderiv : ∀ s : ℝ,
      HasDerivAt ψ (Real.exp (2 * μ * s) *
        (2 * μ * (f (γ s) - fStar) - riemannianNorm g (γ s) (grad (γ s)) ^ 2)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * μ * u) (2 * μ) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * μ)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * μ * u))
        (Real.exp (2 * μ * s) * (2 * μ)) s :=
      (Real.hasDerivAt_exp (2 * μ * s)).comp s hlin
    have hgap : HasDerivAt (fun u : ℝ ↦ f (γ u) - fStar)
        (-(riemannianNorm g (γ s) (grad (γ s)) ^ 2)) s := (hflow s).sub_const fStar
    have hprod := hexp.mul hgap
    have hder :
        Real.exp (2 * μ * s) * (2 * μ) * (f (γ s) - fStar) +
          Real.exp (2 * μ * s) * -(riemannianNorm g (γ s) (grad (γ s)) ^ 2) =
        Real.exp (2 * μ * s) *
          (2 * μ * (f (γ s) - fStar) - riemannianNorm g (γ s) (grad (γ s)) ^ 2) := by ring
    exact hder ▸ hprod
  have hanti : Antitone ψ :=
    antitone_of_deriv_nonpos (fun s ↦ (hderiv s).differentiableAt) fun s ↦ by
      rw [(hderiv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hpl (γ s)))
  have hle : ψ t ≤ ψ 0 := hanti ht
  dsimp only [ψ] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * μ * t)).le
  have hexp_cancel : Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * (f (γ t) - fStar)) =
      f (γ t) - fStar := by
    rw [← mul_assoc, ← Real.exp_add, show -2 * μ * t + 2 * μ * t = 0 by ring,
      Real.exp_zero, one_mul]
  rwa [hexp_cancel] at hmul

/-- **`O(1/t)` convergence of Riemannian gradient flow for geodesically convex objectives**
([zhang2016]).
For any gradient flow `γ` minimizing `f` (with `f (γ t) ≥ fStar`) and any nonnegative squared
geodesic distance Lyapunov function `E(t) := (1 / 2) * d(γ t, x*)²` satisfying the geodesic
convexity dissipation `E'(t) ≤ -(f (γ t) - fStar)` for all `t ≥ 0`:
for every `T > 0`, `f (γ T) - fStar ≤ E 0 / T`. -/
@[main_result, cite zhang2016
  "Section 2, O(1/t) rate of geodesically convex Riemannian gradient flow"]
theorem riemannian_gradient_flow_geodesic_convex_rate
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {γ : ℝ → M}
    {fStar : ℝ} {E_dist E'_dist : ℝ → ℝ}
    (hflow : IsRiemannianGradientFlow g f grad γ)
    (hE_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ E_dist t)
    (hE_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt E_dist (E'_dist t) t)
    (hE_diss : ∀ t : ℝ, 0 ≤ t → E'_dist t ≤ -(f (γ t) - fStar))
    {T : ℝ} (hT : 0 < T) :
    f (γ T) - fStar ≤ E_dist 0 / T := by
  let L : ℝ → ℝ := fun t ↦ t * (f (γ t) - fStar) + E_dist t
  have hL_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt L
        ((f (γ t) - fStar) - t * riemannianNorm g (γ t) (grad (γ t)) ^ 2 + E'_dist t) t :=
    fun t ht ↦ by
      have h1 := (hasDerivAt_id t).mul ((hflow t).sub_const fStar)
      have h2 := hE_deriv t ht
      have hcomb := h1.add h2
      have hder : 1 * (f (γ t) - fStar) + t * -(riemannianNorm g (γ t) (grad (γ t)) ^ 2) +
          E'_dist t =
          (f (γ t) - fStar) - t * riemannianNorm g (γ t) (grad (γ t)) ^ 2 + E'_dist t := by ring
      exact hder ▸ hcomb
  have hanti : AntitoneOn L (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hL_deriv t (le_of_lt (by simpa [interior_Ici] using ht))).differentiableAt
        |>.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hL_deriv t ht0).deriv]
        have hsq : 0 ≤ t * riemannianNorm g (γ t) (grad (γ t)) ^ 2 :=
          mul_nonneg ht0 (sq_nonneg _)
        linarith [hE_diss t ht0]
  have hle : L T ≤ L 0 := hanti (Set.mem_Ici.mpr le_rfl) hT.le hT.le
  dsimp only [L] at hle
  simp only [zero_mul, zero_add] at hle
  have hbound : T * (f (γ T) - fStar) ≤ E_dist 0 := by linarith [hE_nn T hT.le]
  exact (le_div_iff₀' hT).mpr hbound

end GradientFlows

end OptimizationDynamics.RiemannianGeometry
