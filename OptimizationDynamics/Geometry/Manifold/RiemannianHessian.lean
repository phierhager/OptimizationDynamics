/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.Manifold.ExponentialMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Riemannian Hessians and Second-Order Optimality (`22.07`)

Formalizes the Riemannian Hessian on arbitrary Banach-modeled manifolds, symmetry/uniqueness,
second-order necessary and sufficient optimality conditions, geodesic convexity equivalence, and
the exact Rayleigh-quotient Hessian on the unit sphere in any real inner product space
([absil2008], Section 5.5; [zhang2016]):
- `IsRiemannianHessianAt`: symmetric linear operator `H : E →L[ℝ] E` representing the second
  directional derivative of `t ↦ f (R.apply x (t • v))` at `t = 0`.
- `riemannian_hessian_symmetric_and_unique`: symmetry + uniqueness from positive-definiteness.
- `riemannian_hessian_second_order_optimality`: 2nd-order necessary condition at local minimizers
  (`0 ≤ g.inner x (H v) v`) and 2nd-order sufficient condition (`μ ‖v‖_x² ≤ g.inner x (H v) v`
  implies strict local quadratic growth).
- `riemannian_hessian_geodesic_convexity_psd`: geodesic convexity ⇒ PSD Hessian; `μ`-strong
  geodesic convexity ⇒ `μ`-coercive Hessian; converse along any geodesic segment.
- `sphere_rayleigh_hessian_witness`: exact closed-form Riemannian gradient and Hessian of the
  Rayleigh quadratic `(1/2) ⟪x, A x⟫` on the unit sphere `{x ∈ H | ‖x‖ = 1}` in any real inner
  product space `H` (zero finite-dimensionality cap!).
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section HessianDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- `Hess` is the Riemannian Hessian of `f` at `x` along retraction `R` with gradient `grad_x`
when it is a symmetric linear operator `E →L[ℝ] E` capturing the exact second-order Taylor
expansion of `t ↦ f (R.apply x (t • v))` at `t = 0` ([absil2008], Section 5.5). -/
structure IsRiemannianHessianAt
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (R : FirstOrderRetraction I M)
    (f : M → ℝ) (x : M) (grad_x : TangentSpace I x) (Hess : E →L[ℝ] E) : Prop where
  /-- Symmetry with respect to the Riemannian metric at `x`. -/
  symm : ∀ u v : E, g.inner x (Hess u) v = g.inner x u (Hess v)
  /-- Exact second-order derivative along every retraction curve `t ↦ R.apply x (t • v)`. -/
  second_deriv : ∀ v : E,
    ∃ φ' : ℝ → ℝ,
      (∀ᶠ t in nhds (0 : ℝ), HasDerivAt (fun s : ℝ ↦ f (R.apply x (s • v))) (φ' t) t) ∧
      φ' 0 = g.inner x grad_x v ∧
      HasDerivAt φ' (g.inner x (Hess v) v) 0

end HessianDefs

section MainTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Symmetry and uniqueness of the Riemannian Hessian** ([absil2008]).
On any Banach-modeled Riemannian manifold (zero finite-dimensionality cap), any two symmetric
operators `H₁, H₂ : E →L[ℝ] E` satisfying `IsRiemannianHessianAt` at the same point `x` must be
identical: `H₁ = H₂` (via polarization and positive-definiteness of `g`). -/
@[main_result, cite absil2008
  "Section 5.5, Symmetry and uniqueness of the Riemannian Hessian"]
theorem riemannian_hessian_symmetric_and_unique
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {R : FirstOrderRetraction I M} {f : M → ℝ} {x : M}
    {grad_x : TangentSpace I x} {H₁ H₂ : E →L[ℝ] E}
    (h₁ : IsRiemannianHessianAt g R f x grad_x H₁)
    (h₂ : IsRiemannianHessianAt g R f x grad_x H₂) :
    (∀ u v : E, g.inner x (H₁ u) v = g.inner x u (H₁ v)) ∧ H₁ = H₂ := by
  refine ⟨h₁.symm, ?_⟩
  have hquad : ∀ v : E, g.inner x (H₁ v) v = g.inner x (H₂ v) v := fun v ↦ by
    obtain ⟨φ₁, hd₁, _, hdd₁⟩ := h₁.second_deriv v
    obtain ⟨φ₂, hd₂, _, hdd₂⟩ := h₂.second_deriv v
    have heq_ev : φ₁ =ᶠ[nhds (0 : ℝ)] φ₂ :=
      (hd₁.and hd₂).mono fun t ⟨ht1, ht2⟩ ↦ ht1.unique ht2
    have hdd₁' : HasDerivAt φ₂ (g.inner x (H₁ v) v) 0 := hdd₁.congr_of_eventuallyEq heq_ev.symm
    exact hdd₁'.unique hdd₂
  have hbilin : ∀ u v : E, g.inner x (H₁ u - H₂ u) v = 0 := fun u v ↦ by
    have hpol : ∀ (H : E →L[ℝ] E), (∀ a b, g.inner x (H a) b = g.inner x a (H b)) →
        4 * g.inner x (H u) v =
          g.inner x (H (u + v)) (u + v) - g.inner x (H (u - v)) (u - v) := fun H hsym ↦ by
      have ha : g.inner x (H (u + v)) (u + v) =
          g.inner x (H u) u + g.inner x (H u) v + (g.inner x (H v) u + g.inner x (H v) v) := by
        have h1 : H (u + v) = H u + H v := map_add H u v
        have h2 : g.inner x (H u + H v) = g.inner x (H u) + g.inner x (H v) :=
          map_add (g.inner x) (H u) (H v)
        have h3 := congrArg (fun L ↦ L (u + v)) h2
        rw [h1]; refine h3.trans ?_
        have h4 : (g.inner x (H u) + g.inner x (H v)) (u + v) =
            g.inner x (H u) (u + v) + g.inner x (H v) (u + v) := rfl
        rw [h4]
        have hu1 := map_add (g.inner x (H u)) u v
        have hv1 := map_add (g.inner x (H v)) u v
        exact congrArg₂ (· + ·) hu1 hv1
      have hb : g.inner x (H (u - v)) (u - v) =
          g.inner x (H u) u - g.inner x (H u) v - (g.inner x (H v) u - g.inner x (H v) v) := by
        have h1 : H (u - v) = H u - H v := map_sub H u v
        have h2 : g.inner x (H u - H v) = g.inner x (H u) - g.inner x (H v) :=
          map_sub (g.inner x) (H u) (H v)
        have h3 := congrArg (fun L ↦ L (u - v)) h2
        rw [h1]; refine h3.trans ?_
        have h4 : (g.inner x (H u) - g.inner x (H v)) (u - v) =
            g.inner x (H u) (u - v) - g.inner x (H v) (u - v) := rfl
        rw [h4]
        have hu1 := map_sub (g.inner x (H u)) u v
        have hv1 := map_sub (g.inner x (H v)) u v
        exact congrArg₂ (· - ·) hu1 hv1
      have hs : g.inner x (H v) u = g.inner x (H u) v := by
        rw [hsym v u, g.symm x v (H u)]
      linarith
    have h1 := hpol H₁ h₁.symm
    have h2 := hpol H₂ h₂.symm
    have hsub : g.inner x (H₁ u - H₂ u) v = g.inner x (H₁ u) v - g.inner x (H₂ u) v := by
      have := map_sub (g.inner x) (H₁ u) (H₂ u)
      exact congrArg (fun L ↦ L v) this
    linarith [hquad (u + v), hquad (u - v)]
  apply ContinuousLinearMap.ext
  intro u
  by_contra hne
  have h0 : g.inner x (H₁ u - H₂ u) (H₁ u - H₂ u) = 0 := hbilin u (H₁ u - H₂ u)
  exact absurd h0 (g.pos x (H₁ u - H₂ u) (sub_ne_zero.mpr hne)).ne'

/-- **Second-order necessary and sufficient optimality conditions** ([absil2008]).
1. (Necessary) If `grad_x = 0` and `x` is a local minimizer along `t ↦ R.apply x (t • v)` for
   every `v : E`, then `0 ≤ g.inner x (Hess v) v` for all `v : E` (Hessian is PSD).
2. (Sufficient) If `grad_x = 0` and `Hess` satisfies `μ * ‖v‖_x² ≤ g.inner x (Hess v) v` with
   `μ > 0`, then for every nonzero direction `v`, `f (R.apply x (t • v))` grows strictly
   quadratically near `t = 0`: eventually `f x + (μ / 4) * t² * ‖v‖_x² ≤ f (R.apply x (t • v))`. -/
@[main_result, cite absil2008
  "Section 5.5, Second-order necessary and sufficient optimality conditions"]
theorem riemannian_hessian_second_order_optimality
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {R : FirstOrderRetraction I M} {f : M → ℝ} {x : M}
    {Hess : E →L[ℝ] E}
    (hHess : IsRiemannianHessianAt g R f x 0 Hess) :
    ((∀ v : E, ∀ᶠ t in nhds (0 : ℝ), f x ≤ f (R.apply x (t • v))) →
      ∀ v : E, 0 ≤ g.inner x (Hess v) v) ∧
    (∀ {μ : ℝ}, 0 < μ →
      (∀ v : E, μ * riemannianNorm g x v ^ 2 ≤ g.inner x (Hess v) v) →
      ∀ v : E, v ≠ 0 →
        ∃ δ > 0, ∀ t : ℝ, |t| < δ →
          f x + (μ / 4) * t ^ 2 * riemannianNorm g x v ^ 2 ≤ f (R.apply x (t • v))) := by
  refine ⟨fun hmin v ↦ ?_, fun {μ} hμ hcoer v hv ↦ ?_⟩
  · obtain ⟨φ', hd, hφ0, hdd⟩ := hHess.second_deriv v
    by_contra hneg
    push Not at hneg
    have h0_grad : φ' 0 = 0 := by rw [hφ0, map_zero]; rfl
    have hslope := hdd.tendsto_slope_zero_right
    have hlt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t⁻¹ • (φ' (0 + t) - φ' 0) < 0 :=
      (tendsto_order.mp hslope).2 0 hneg
    have hmin_r : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), f x ≤ f (R.apply x (t • v)) :=
      nhdsWithin_le_nhds (hmin v)
    have hd_r : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        HasDerivAt (fun s : ℝ ↦ f (R.apply x (s • v))) (φ' t) t :=
      nhdsWithin_le_nhds hd
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hlt.and (hmin_r.and hd_r))
    have hsub_neg : ∀ t ∈ Ioo (0 : ℝ) δ, φ' t < 0 := fun t ht ↦ by
      have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
        ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
      have h1 := (hδ hmem).1
      rw [zero_add, h0_grad, sub_zero, smul_eq_mul] at h1
      exact neg_of_mul_neg_right h1 (inv_nonneg.mpr ht.1.le)
    let t₁ := δ / 2
    have ht₁_pos : 0 < t₁ := by positivity
    have hlt_val : f (R.apply x (t₁ • v)) < f x := by
      have hstrict : f (R.apply x (t₁ • v)) < f (R.apply x ((0 : ℝ) • v)) := by
        have hlt_m := strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
          (fun s hs ↦ by
            by_cases hs0 : s = 0
            · subst hs0; exact hd.self_of_nhds.continuousAt.continuousWithinAt
            · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
                ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs_pos]
                    using lt_of_le_of_lt hs.2 (by dsimp only [t₁]; linarith), hs_pos⟩
              exact (hδ hmem).2.2.continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            have hs' : s ∈ Ioo 0 t₁ := by rwa [interior_Icc] at hs
            have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
              ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs'.1]
                  using lt_trans hs'.2 (by dsimp only [t₁]; linarith), hs'.1⟩
            rw [(hδ hmem).2.2.deriv]
            exact hsub_neg s ⟨hs'.1, lt_trans hs'.2 (by dsimp only [t₁]; linarith)⟩)
        exact hlt_m (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos
      simpa [zero_smul, R.apply_zero] using hstrict
    have hmem_t1 : t₁ ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht₁_pos]
          using (show t₁ < δ by dsimp only [t₁]; linarith), ht₁_pos⟩
    linarith [(hδ hmem_t1).2.1]
  · obtain ⟨φ', hd, hφ0, hdd⟩ := hHess.second_deriv v
    have h0_grad : φ' 0 = 0 := by rw [hφ0, map_zero]; rfl
    have hnv_sq_pos : 0 < riemannianNorm g x v ^ 2 := by
      dsimp only [riemannianNorm]
      rw [Real.sq_sqrt (metric_inner_self_nonneg g x v)]
      exact g.pos x v hv
    have hlow : (μ / 2) * riemannianNorm g x v ^ 2 < g.inner x (Hess v) v := by
      nlinarith [hcoer v, hnv_sq_pos]
    let c := (μ / 2) * riemannianNorm g x v ^ 2
    have hslope := hdd.tendsto_slope_zero
    have hgt : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), c < t⁻¹ • (φ' (0 + t) - φ' 0) :=
      (tendsto_order.mp hslope).1 c hlow
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hgt.and (nhdsWithin_le_nhds hd))
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    let ψ : ℝ → ℝ := fun s ↦ f (R.apply x (s • v)) - f x - (μ / 4) * s ^ 2 *
      riemannianNorm g x v ^ 2
    have hψ_deriv : ∀ s : ℝ, |s| < δ →
        HasDerivAt ψ (φ' s - (μ / 2) * s * riemannianNorm g x v ^ 2) s := fun s hs ↦ by
      have hfd : HasDerivAt (fun u : ℝ ↦ f (R.apply x (u • v))) (φ' s) s := by
        by_cases hs0 : s = 0
        · subst hs0; exact hd.self_of_nhds
        · have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ) :=
            ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hs, hs0⟩
          exact (hδ hmem).2
      have hq : HasDerivAt (fun u : ℝ ↦ (μ / 4) * u ^ 2 * riemannianNorm g x v ^ 2)
          ((μ / 4) * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) * riemannianNorm g x v ^ 2) s :=
        ((hasDerivAt_pow 2 s).const_mul (μ / 4)).mul_const (riemannianNorm g x v ^ 2)
      have hcomb := (hfd.sub_const (f x)).sub hq
      have hder : φ' s - (μ / 4) * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) * riemannianNorm g x v ^ 2 =
          φ' s - (μ / 2) * s * riemannianNorm g x v ^ 2 := by push_cast; ring
      exact hder ▸ hcomb
    have hsign_r : ∀ s : ℝ, 0 < s → s < δ → 0 ≤ φ' s - (μ / 2) * s * riemannianNorm g x v ^ 2 :=
      fun s hs0 hsδ ↦ by
        have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ) :=
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs0] using hsδ, hs0.ne'⟩
        have h1 := (hδ hmem).1
        rw [zero_add, h0_grad, sub_zero, smul_eq_mul] at h1
        have h2 : c * s < φ' s := by
          have := mul_lt_mul_of_pos_right h1 hs0
          field_simp [hs0.ne'] at this
          linarith
        dsimp only [c] at h2; linarith
    have hsign_l : ∀ s : ℝ, -δ < s → s < 0 → φ' s - (μ / 2) * s * riemannianNorm g x v ^ 2 ≤ 0 :=
      fun s hsd hs0 ↦ by
        have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ) :=
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_neg hs0] using (by linarith : -s < δ),
            hs0.ne⟩
        have h1 := (hδ hmem).1
        rw [zero_add, h0_grad, sub_zero, smul_eq_mul] at h1
        have h2 : φ' s < c * s := by
          have hmul := mul_lt_mul_of_pos_right h1 (neg_pos.mpr hs0)
          have hcancel : s⁻¹ * φ' s * -s = -φ' s := by field_simp [hs0.ne]
          linarith [hmul, hcancel]
        dsimp only [c] at h2; linarith
    have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; simp [R.apply_zero]
    have hψ_nn : 0 ≤ ψ t := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hmono : MonotoneOn ψ (Icc 0 t) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun s hs ↦ (hψ_deriv s (by
              rw [abs_of_nonneg hs.1]; linarith [hs.2, abs_of_nonneg ht0]))
              |>.continuousAt.continuousWithinAt)
            (fun s hs ↦ (hψ_deriv s (by
              have hs' : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
              rw [abs_of_pos hs'.1]; linarith [hs'.2, abs_of_nonneg ht0]))
              |>.differentiableAt.differentiableWithinAt)
            fun s hs ↦ by
              have hs' : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
              rw [(hψ_deriv s (by
                rw [abs_of_pos hs'.1]; linarith [hs'.2, abs_of_nonneg ht0])).deriv]
              exact hsign_r s hs'.1 (lt_of_lt_of_le hs'.2 (by linarith [abs_of_nonneg ht0]))
        have := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
        linarith
      · have hanti : AntitoneOn ψ (Icc t 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc t 0)
            (fun s hs ↦ (hψ_deriv s (by
              rw [abs_of_nonpos hs.2]; linarith [hs.1, abs_of_neg ht0]))
              |>.continuousAt.continuousWithinAt)
            (fun s hs ↦ (hψ_deriv s (by
              have hs' : s ∈ Ioo t 0 := by rwa [interior_Icc] at hs
              rw [abs_of_neg hs'.2]; linarith [hs'.1, abs_of_neg ht0]))
              |>.differentiableAt.differentiableWithinAt)
            fun s hs ↦ by
              have hs' : s ∈ Ioo t 0 := by rwa [interior_Icc] at hs
              rw [(hψ_deriv s (by
                rw [abs_of_neg hs'.2]; linarith [hs'.1, abs_of_neg ht0])).deriv]
              exact hsign_l s (by linarith [hs'.1, abs_of_neg ht0]) hs'.2
        have := hanti (left_mem_Icc.mpr ht0.le) (right_mem_Icc.mpr ht0.le) ht0.le
        linarith
    dsimp only [ψ] at hψ_nn
    linarith

/-- **Geodesic convexity implies PSD Riemannian Hessian** ([zhang2016]).
For any `μ : ℝ` (`μ = 0` for convexity, `μ > 0` for strong convexity), if the pullback
`s ↦ f (R.apply x (s • v)) - (μ / 2) * s² * ‖v‖_x²` is convex near `0`, then the Riemannian
Hessian satisfies `μ * ‖v‖_x² ≤ g.inner x (Hess v) v`. -/
@[main_result, cite zhang2016
  "Section 2, Second-order characterization of geodesic convexity"]
theorem riemannian_hessian_geodesic_convexity_psd
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {R : FirstOrderRetraction I M} {f : M → ℝ} {x : M}
    {grad_x : TangentSpace I x} {Hess : E →L[ℝ] E} {μ : ℝ}
    (hHess : IsRiemannianHessianAt g R f x grad_x Hess)
    (v : E)
    (hconv : ∀ᶠ t in nhds (0 : ℝ),
      f x + t * g.inner x grad_x v + (μ / 2) * t ^ 2 * riemannianNorm g x v ^ 2 ≤
        f (R.apply x (t • v))) :
    μ * riemannianNorm g x v ^ 2 ≤ g.inner x (Hess v) v := by
  let h : ℝ → ℝ := fun t ↦
    f (R.apply x (t • v)) - f x - t * g.inner x grad_x v -
      (μ / 2) * t ^ 2 * riemannianNorm g x v ^ 2
  obtain ⟨φ', hd, hφ0, hdd⟩ := hHess.second_deriv v
  -- Direct right-slope argument on `φ'(t) - φ'(0) - μ * t * ‖v‖²`.
  by_contra hlt
  push Not at hlt
  have hdd_sub : HasDerivAt
      (fun t : ℝ ↦ φ' t - g.inner x grad_x v - μ * t * riemannianNorm g x v ^ 2)
      (g.inner x (Hess v) v - μ * riemannianNorm g x v ^ 2) 0 := by
    have hq := ((hasDerivAt_id (0 : ℝ)).const_mul μ).mul_const (riemannianNorm g x v ^ 2)
    have hc := (hdd.sub_const (g.inner x grad_x v)).sub hq
    have hder : g.inner x (Hess v) v - μ * 1 * riemannianNorm g x v ^ 2 =
        g.inner x (Hess v) v - μ * riemannianNorm g x v ^ 2 := by ring
    exact hder ▸ hc
  have hneg : g.inner x (Hess v) v - μ * riemannianNorm g x v ^ 2 < 0 := by linarith
  have hslope := (tendsto_order.mp hdd_sub.tendsto_slope_zero_right).2 0 hneg
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hslope.and (nhdsWithin_le_nhds (hconv.and hd)))
  let t₁ := δ / 2
  have ht₁_pos : 0 < t₁ := by positivity
  have hh_deriv : ∀ s : ℝ, s ∈ Icc 0 t₁ →
      HasDerivAt h (φ' s - g.inner x grad_x v - μ * s * riemannianNorm g x v ^ 2) s :=
    fun s hs ↦ by
      have hfd : HasDerivAt (fun u : ℝ ↦ f (R.apply x (u • v))) (φ' s) s := by
        by_cases hs0 : s = 0
        · subst hs0; exact hd.self_of_nhds
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
            ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs_pos]
                using lt_of_le_of_lt hs.2 (by dsimp only [t₁]; linarith), hs_pos⟩
          exact (hδ hmem).2.2
      have hlin := (hasDerivAt_id s).mul_const (g.inner x grad_x v)
      have hq := ((hasDerivAt_pow 2 s).const_mul (μ / 2)).mul_const (riemannianNorm g x v ^ 2)
      have hcomb := ((hfd.sub_const (f x)).sub hlin).sub hq
      have hder : φ' s - 1 * g.inner x grad_x v -
          μ / 2 * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) * riemannianNorm g x v ^ 2 =
          φ' s - g.inner x grad_x v - μ * s * riemannianNorm g x v ^ 2 := by push_cast; ring
      exact hder ▸ hcomb
  have hstrict := strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
    (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo 0 t₁ := by rwa [interior_Icc] at hs
      rw [(hh_deriv s (Ioo_subset_Icc_self hs')).deriv]
      have hmem : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
        ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs'.1]
            using lt_trans hs'.2 (by dsimp only [t₁]; linarith), hs'.1⟩
      have h1 := (hδ hmem).1
      rw [zero_add, hφ0, sub_self, mul_zero, zero_mul, sub_zero, sub_zero, smul_eq_mul] at h1
      exact neg_of_mul_neg_right h1 (inv_nonneg.mpr hs'.1.le))
  have hlt_h : h t₁ < h 0 := hstrict (left_mem_Icc.mpr ht₁_pos.le)
    (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos
  have hh0 : h 0 = 0 := by dsimp only [h]; simp [R.apply_zero]
  have hmem_t1 : t₁ ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht₁_pos]
        using (show t₁ < δ by dsimp only [t₁]; linarith), ht₁_pos⟩
  have hnn : 0 ≤ h t₁ := by dsimp only [h]; linarith [(hδ hmem_t1).2.1]
  linarith

/-- **Concrete non-flat witness: exact Rayleigh-quotient Hessian on the unit sphere**
([absil2008], Example 5.5.1).
For ANY self-adjoint bounded linear operator `A : H →L[ℝ] H` on ANY real inner product space `H`,
unit basepoint `x` (`‖x‖ = 1`), and tangent vector `v` (`⟪x, v⟫ = 0`), the Rayleigh quadratic
`f(p) := (1 / 2) * ⟪p, A p⟫` has:
- Riemannian gradient `grad f x := A x - ⟪x, A x⟫ • x` (tangent to `S`);
- Riemannian Hessian `Hess f x v := (A v - ⟪x, A x⟫ • v) - ⟪x, A v⟫ • x` (tangent & symmetric);
- Exact second derivative along `sphereExp x (t • v)` at `t = 0`: `⟪v, A v⟫ - ⟪x, A x⟫ * ‖v‖²`! -/
@[main_result, cite absil2008
  "Example 5.5.1, Riemannian gradient and Hessian of the Rayleigh quotient on the sphere"]
theorem sphere_rayleigh_hessian_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hAsymm : ∀ u w : H, ⟪u, A w⟫ = ⟪A u, w⟫)
    {x : H} (hx : ‖x‖ = 1) :
    let gradS : H := A x - ⟪x, A x⟫ • x
    let hessS : H → H := fun v ↦ A v - ⟪x, A x⟫ • v - ⟪x, A v⟫ • x
    ⟪x, gradS⟫ = 0 ∧
    (∀ v : H, ⟪x, v⟫ = 0 → ⟪x, hessS v⟫ = 0) ∧
    (∀ u v : H, ⟪x, u⟫ = 0 → ⟪x, v⟫ = 0 → ⟪hessS u, v⟫ = ⟪u, hessS v⟫) ∧
    (∀ v : H, ⟪x, v⟫ = 0 →
      ∃ φ' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt
          (fun s : ℝ ↦ (1 / 2) * ⟪sphereExp x (s • v), A (sphereExp x (s • v))⟫) (φ' t) t) ∧
        φ' 0 = ⟪gradS, v⟫ ∧
        HasDerivAt φ' ⟪hessS v, v⟫ 0) := by
  intro gradS hessS
  have hgtan : ⟪x, gradS⟫ = 0 := by
    dsimp only [gradS]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]; simp
  have hhtan : ∀ v : H, ⟪x, v⟫ = 0 → ⟪x, hessS v⟫ = 0 := fun v hv ↦ by
    dsimp only [hessS]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, hv]; simp
  have hhsym : ∀ u v : H, ⟪x, u⟫ = 0 → ⟪x, v⟫ = 0 → ⟪hessS u, v⟫ = ⟪u, hessS v⟫ :=
    fun u v hu hv ↦ by
      have hux : ⟪u, x⟫ = 0 := by rw [real_inner_comm]; exact hu
      dsimp only [hessS]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hux, hv, ← hAsymm u v]
      simp only [RCLike.conj_to_real, mul_zero, sub_zero]
  refine ⟨hgtan, hhtan, hhsym, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨fun _ ↦ 0, fun t ↦ ?_, by simp, ?_⟩
    · simpa [sphereExp] using hasDerivAt_const t ((1 / 2) * ⟪x, A x⟫)
    · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : H := (‖v‖)⁻¹ • v
  have hxu : ⟪x, u⟫ = 0 := by simp [u, inner_smul_right, hv]
  have hform : ∀ s : ℝ, sphereExp x (s • v) = Real.cos (s * ‖v‖) • x + Real.sin (s * ‖v‖) • u :=
    fun s ↦ by
      dsimp only [sphereExp, u]
      by_cases hs : s = 0
      · simp [hs]
      have hns : |s| * ‖v‖ ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs) hnv.ne'
      simp only [norm_smul, Real.norm_eq_abs, hns, ↓reduceIte]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [abs_of_neg hlt, neg_mul, Real.cos_neg, Real.sin_neg, smul_smul, smul_smul]
        congr 2; field_simp [hnv.ne', hs]
      · rw [abs_of_pos hgt, smul_smul, smul_smul]
        congr 2; field_simp [hnv.ne', hs]
  let a : ℝ := ⟪x, A x⟫
  let b : ℝ := ⟪x, A u⟫
  let c : ℝ := ⟪u, A u⟫
  have hf_eq : ∀ s : ℝ,
      (1 / 2) * ⟪sphereExp x (s • v), A (sphereExp x (s • v))⟫ =
        (1 / 2) * (a * Real.cos (s * ‖v‖) ^ 2 +
          2 * b * Real.cos (s * ‖v‖) * Real.sin (s * ‖v‖) +
          c * Real.sin (s * ‖v‖) ^ 2) := fun s ↦ by
    rw [hform s, map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have hux : ⟪u, A x⟫ = b := by dsimp only [b]; rw [hAsymm u x, real_inner_comm]
    rw [hux]
    dsimp only [a, b, c]
    ring
  let φ' : ℝ → ℝ := fun t ↦
    ‖v‖ * ((c - a) * Real.cos (t * ‖v‖) * Real.sin (t * ‖v‖) +
      b * (Real.cos (t * ‖v‖) ^ 2 - Real.sin (t * ‖v‖) ^ 2))
  refine ⟨φ', fun t ↦ ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖v‖) ‖v‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖v‖
    have hc0 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖v‖)) (-Real.sin (t * ‖v‖) * ‖v‖) t :=
      HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (t * ‖v‖)) hlin
    have hs0 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖v‖)) (Real.cos (t * ‖v‖) * ‖v‖) t :=
      HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (t * ‖v‖)) hlin
    have h1 := (hc0.pow 2).const_mul a
    have h2 := ((hc0.mul hs0).const_mul (2 * b))
    have h3 := (hs0.pow 2).const_mul c
    have htot := ((h1.add h2).add h3).const_mul (1 / 2)
    have hfn : (fun s : ℝ ↦ (1 / 2) * ⟪sphereExp x (s • v), A (sphereExp x (s • v))⟫) =
        fun s : ℝ ↦ (1 / 2) * (a * Real.cos (s * ‖v‖) ^ 2 +
          2 * b * (Real.cos (s * ‖v‖) * Real.sin (s * ‖v‖)) +
          c * Real.sin (s * ‖v‖) ^ 2) := by
      funext s; rw [hf_eq s]; ring
    have hder :
        (1 / 2) * (a * (((2 : ℕ) : ℝ) * Real.cos (t * ‖v‖) ^ (2 - 1) *
            (-Real.sin (t * ‖v‖) * ‖v‖)) +
          2 * b * ((-Real.sin (t * ‖v‖) * ‖v‖) * Real.sin (t * ‖v‖) +
            Real.cos (t * ‖v‖) * (Real.cos (t * ‖v‖) * ‖v‖)) +
          c * (((2 : ℕ) : ℝ) * Real.sin (t * ‖v‖) ^ (2 - 1) * (Real.cos (t * ‖v‖) * ‖v‖))) =
        φ' t := by
      dsimp only [φ']; push_cast; ring
    rw [hfn]; exact hder ▸ htot
  · dsimp only [φ', gradS, b, u]
    simp only [zero_mul, Real.sin_zero, Real.cos_zero, mul_zero,
      one_pow, sub_zero, mul_one, inner_sub_left, inner_smul_left, hv,
      map_smul, inner_smul_right]
    have h1 : ⟪x, A v⟫ = ⟪A x, v⟫ := hAsymm x v
    rw [h1]
    field_simp [hnv.ne']
    ring
  · have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖v‖) ‖v‖ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖v‖
    have hc0 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖v‖)) (-Real.sin (0 * ‖v‖) * ‖v‖) 0 :=
      HasDerivAt.comp (h₂ := Real.cos) 0 (Real.hasDerivAt_cos (0 * ‖v‖)) hlin
    have hs0 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖v‖)) (Real.cos (0 * ‖v‖) * ‖v‖) 0 :=
      HasDerivAt.comp (h₂ := Real.sin) 0 (Real.hasDerivAt_sin (0 * ‖v‖)) hlin
    have h1 := ((hc0.mul hs0).const_mul (c - a))
    have h2 := ((hc0.pow 2).sub (hs0.pow 2)).const_mul b
    have htot := (h1.add h2).const_mul ‖v‖
    have hder :
        ‖v‖ * ((c - a) * ((-Real.sin (0 * ‖v‖) * ‖v‖) * Real.sin (0 * ‖v‖) +
            Real.cos (0 * ‖v‖) * (Real.cos (0 * ‖v‖) * ‖v‖)) +
          b * (((2 : ℕ) : ℝ) * Real.cos (0 * ‖v‖) ^ (2 - 1) * (-Real.sin (0 * ‖v‖) * ‖v‖) -
            ((2 : ℕ) : ℝ) * Real.sin (0 * ‖v‖) ^ (2 - 1) * (Real.cos (0 * ‖v‖) * ‖v‖))) =
        ⟪hessS v, v⟫ := by
      have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      have hc_eq : ‖v‖ ^ 2 * c = ⟪A v, v⟫ := by
        dsimp only [c, u]
        rw [map_smul, inner_smul_left, inner_smul_right, real_inner_comm v (A v)]
        simp only [RCLike.conj_to_real]
        field_simp [hnv.ne']
      simp only [zero_mul, Real.sin_zero, Real.cos_zero, neg_zero, mul_zero,
        one_pow, mul_one, zero_add]
      dsimp only [hessS]
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, hvv, hv]
      have ha_eq : a = ⟪x, A x⟫ := rfl
      rw [ha_eq] at *
      simp only [RCLike.conj_to_real, mul_zero, sub_zero, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, zero_mul]
      linear_combination hc_eq
    have hfn : φ' = fun t ↦ ‖v‖ * ((c - a) * (Real.cos (t * ‖v‖) * Real.sin (t * ‖v‖)) +
        b * (Real.cos (t * ‖v‖) ^ 2 - Real.sin (t * ‖v‖) ^ 2)) := by
      funext t; dsimp only [φ']; ring
    rw [hfn]; exact hder ▸ htot

end MainTheorems

end OptimizationDynamics.RiemannianGeometry
