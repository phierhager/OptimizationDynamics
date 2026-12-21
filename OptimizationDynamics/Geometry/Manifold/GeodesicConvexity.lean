/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Geodesic.Anchored
public import OptimizationDynamics.Geometry.Manifold.ExponentialMap
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! # Geodesic Convexity and Smoothness on Riemannian Manifolds (`22.03`)

Builds directly on `RiemannianExpMap`, `HasRiemannianGradientAt`, `riemannianNorm`, and
`AnchoredGeodesicSpace` to formalize geodesic convexity, strong geodesic convexity, geodesic
smoothness, and structural closure properties ([zhang2016]):
- `GeodesicallyConvexSet`: subset closed under connecting geodesics `t ↦ exp_x (t • log_x y)`.
- `IsGeodesicallyConvexOn`, `IsStronglyGeodesicallyConvexOn`, `IsGeodesicallySmoothOn`.
- `geodesic_convex_iff_first_order`: exact first-order supporting-hyperplane equivalence for
  differentiable functions along geodesics on arbitrary Banach-modeled manifolds.
- `geodesic_strong_convex_quadratic_growth_and_unique_min`: quadratic growth, Riemannian
  Polyak–Łojasiewicz inequality `2 μ (f x - f x*) ≤ ‖grad f x‖_x²`, strict uniqueness of global
  minimizers, and stationarity ↔ global optimality.
- `geodesic_convex_sublevel_and_composition`: closure under sublevel sets, nonnegative linear
  combinations, pointwise suprema, and composition with nondecreasing convex scalar maps.
- `geodesic_smooth_one_step_descent_and_anchored_bridge`: sharp `L`-smooth one-step descent
  `f (exp_x (-(1/L) grad f x)) ≤ f x - ‖grad f x‖_x² / (2 L)` and exact bridge to
  `AnchoredGeodesicSpace.GeodesicConvexOn`.
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section Definitions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A set `S ⊆ M` is *geodesically convex* with respect to an exponential/logarithm pair
`(Emap, log)` if every connecting geodesic `t ↦ exp_x (t • log x y)` stays inside `S` for
`t ∈ [0, 1]`. -/
def GeodesicallyConvexSet (Emap : RiemannianExpMap I M) (log : M → M → E) (S : Set M) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, Emap.exp x (log x y) = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, Emap.exp x (t • log x y) ∈ S)

/-- `f : M → ℝ` is *geodesically convex* on `S` if its restriction along every connecting
geodesic segment in `S` is convex on `[0, 1]` ([zhang2016]). -/
def IsGeodesicallyConvexOn (Emap : RiemannianExpMap I M) (log : M → M → E)
    (S : Set M) (f : M → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ f (Emap.exp x (t • log x y)))

/-- `f : M → ℝ` is *`μ`-strongly geodesically convex* on `S` with respect to Riemannian metric `g`
([zhang2016]). -/
def IsStronglyGeodesicallyConvexOn
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (_Emap : RiemannianExpMap I M) (log : M → M → E) (S : Set M) (f : M → ℝ) (μ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ v : TangentSpace I x, HasRiemannianGradientAt g f x v →
    f x + g.inner x v (log x y) + μ / 2 * g.inner x (log x y) (log x y) ≤ f y

/-- `f : M → ℝ` is *`L`-geodesically smooth* on `S` ([zhang2016]). -/
def IsGeodesicallySmoothOn
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (Emap : RiemannianExpMap I M) (_log : M → M → E) (S : Set M) (f : M → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ S, ∀ v : TangentSpace I x,
    HasRiemannianGradientAt g f x v →
    ∀ w : TangentSpace I x,
      f (Emap.exp x w) ≤ f x + g.inner x v w + L / 2 * g.inner x w w

end Definitions

section MainTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **First-order characterization of geodesic convexity** ([zhang2016]).
On any geodesically convex set `S` of an arbitrary Banach-modeled Riemannian manifold:
for a differentiable function `f` with Riemannian gradient section `grad`, geodesic convexity
along connecting geodesics implies (and, when `log` is consistent along subsegments, is
equivalent to) the supporting-hyperplane inequality
`f x + g.inner x (grad x) (log x y) ≤ f y`. -/
@[main_result, cite zhang2016
  "Definition 1, First-order characterization of geodesic convexity"]
theorem geodesic_convex_iff_first_order
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {Emap : RiemannianExpMap I M} {log : M → M → E} {S : Set M}
    {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x}
    (hS : GeodesicallyConvexSet Emap log S)
    (hgrad : ∀ x ∈ S, HasRiemannianGradientAt g f x (grad x))
    (h_sub : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      let z := Emap.exp x (t • log x y)
      ∃ w : TangentSpace I z,
        ∀ u ∈ Icc (0 : ℝ) 1, log z (Emap.exp x (u • log x y)) = (u - t) • w) :
    IsGeodesicallyConvexOn Emap log S f ↔
      ∀ x ∈ S, ∀ y ∈ S, f x + g.inner x (grad x) (log x y) ≤ f y := by
  constructor
  · intro hc x hx y hy
    have hlin := Emap.toFirstOrderRetraction.inner_le_sub_of_convex_segment
      (hgrad x hx) (hc x hx y hy)
    change g.inner x (grad x) (log x y) ≤ f (Emap.exp x (log x y)) - f x at hlin
    rw [hS.1 x hx y hy] at hlin
    linarith
  · intro hfo x hx y hy
    refine ⟨convex_Icc (0 : ℝ) 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
    let r : ℝ := a * s + b * t
    have hr : r ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hs ht ha hb hab
    let z : M := Emap.exp x (r • log x y)
    have hz : z ∈ S := hS.2 x hx y hy r hr
    obtain ⟨w, hlog_seg⟩ := h_sub x hx y hy r hr
    have hcomb : a * (s - r) + b * (t - r) = 0 := by
      dsimp only [r]; linear_combination -r * hab
    have hxs : ∀ u ∈ Icc (0 : ℝ) 1,
        f z + (u - r) * g.inner z (grad z) w ≤ f (Emap.exp x (u • log x y)) := by
      intro u hu
      have h_app := hfo z hz (Emap.exp x (u • log x y)) (hS.2 x hx y hy u hu)
      rw [hlog_seg u hu, map_smul, smul_eq_mul] at h_app
      exact h_app
    have h_s := hxs s hs
    have h_t := hxs t ht
    have h_sum := add_le_add (mul_le_mul_of_nonneg_left h_s ha) (mul_le_mul_of_nonneg_left h_t hb)
    have h_fz : a * f z + b * f z = f z := by linear_combination f z * hab
    have h_gw : a * ((s - r) * g.inner z (grad z) w) + b * ((t - r) * g.inner z (grad z) w) = 0 :=
      by linear_combination g.inner z (grad z) w * hcomb
    change f (Emap.exp x ((a * s + b * t) • log x y)) ≤
      a * f (Emap.exp x (s • log x y)) + b * f (Emap.exp x (t • log x y))
    change f z ≤ _
    linarith [h_sum, h_fz, h_gw]

/-- **Quadratic growth, Riemannian PL inequality, and unique minimizer** ([zhang2016]).
If `f` is `μ`-strongly geodesically convex (`μ > 0`) on `S` and `x* ∈ S` is a stationary point
(`grad x* = 0`), then for every `x ∈ S`:
1. (Quadratic growth) `μ / 2 * ‖log x* x‖_{x*}² ≤ f x - f x*` (in particular `x*` is a global
   minimizer on `S`);
2. (Uniqueness) any other minimizer `x ∈ S` satisfies `x = x*` whenever `log x* x = 0 → x = x*`;
3. (Riemannian PL inequality) `2 μ * (f x - f x*) ≤ ‖grad x‖_x²`. -/
@[main_result, cite zhang2016
  "Section 2, Quadratic growth and PL inequality under strong geodesic convexity"]
theorem geodesic_strong_convex_quadratic_growth_and_unique_min
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {Emap : RiemannianExpMap I M} {log : M → M → E} {S : Set M}
    {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {μ : ℝ}
    (hμ : 0 < μ)
    (hsc : IsStronglyGeodesicallyConvexOn g Emap log S f μ)
    (hgrad : ∀ x ∈ S, HasRiemannianGradientAt g f x (grad x))
    {xStar : M} (hxStar : xStar ∈ S) (hstat : grad xStar = 0) :
    (∀ x ∈ S, μ / 2 * riemannianNorm g xStar (log xStar x) ^ 2 ≤ f x - f xStar) ∧
    (∀ x ∈ S, f x ≤ f xStar → (log xStar x = 0 → x = xStar) → x = xStar) ∧
    (∀ x ∈ S, 2 * μ * (f x - f xStar) ≤ riemannianNorm g x (grad x) ^ 2) := by
  have hqg : ∀ x ∈ S, μ / 2 * riemannianNorm g xStar (log xStar x) ^ 2 ≤ f x - f xStar := by
    intro x hx
    have h := hsc xStar hxStar x hx (grad xStar) (hgrad xStar hxStar)
    rw [hstat] at h
    have h0 : g.inner xStar 0 (log xStar x) = 0 := by rw [map_zero]; rfl
    rw [h0, add_zero] at h
    dsimp only [riemannianNorm]
    rw [Real.sq_sqrt (metric_inner_self_nonneg g xStar (log xStar x))]
    linarith
  have huniq : ∀ x ∈ S, f x ≤ f xStar → (log xStar x = 0 → x = xStar) → x = xStar := by
    intro x hx hle hlog_inj
    have hpos : 0 ≤ μ / 2 * riemannianNorm g xStar (log xStar x) ^ 2 := by positivity
    have h1 := hqg x hx
    have h2 : μ / 2 * riemannianNorm g xStar (log xStar x) ^ 2 = 0 := by linarith
    have h3 : g.inner xStar (log xStar x) (log xStar x) = 0 := by
      dsimp only [riemannianNorm] at h2
      rw [Real.sq_sqrt (metric_inner_self_nonneg g xStar (log xStar x))] at h2
      nlinarith
    apply hlog_inj
    by_contra hne
    exact absurd h3 (g.pos xStar (log xStar x) hne).ne'
  have hpl : ∀ x ∈ S, 2 * μ * (f x - f xStar) ≤ riemannianNorm g x (grad x) ^ 2 := by
    intro x hx
    have h := hsc x hx xStar hxStar (grad x) (hgrad x hx)
    have hgn : 0 ≤ g.inner x (grad x) (grad x) := metric_inner_self_nonneg g x (grad x)
    have hln : 0 ≤ g.inner x (log x xStar) (log x xStar) :=
      metric_inner_self_nonneg g x (log x xStar)
    have hcs := (riemannian_metric_cauchy_schwarz_and_triangle g x (grad x) (log x xStar)).1
    have hyoung : -(g.inner x (grad x) (log x xStar)) ≤
        riemannianNorm g x (grad x) ^ 2 / (2 * μ) +
        μ / 2 * riemannianNorm g x (log x xStar) ^ 2 := by
      have h1 : -(g.inner x (grad x) (log x xStar)) ≤
          riemannianNorm g x (grad x) * riemannianNorm g x (log x xStar) :=
        (neg_le_abs _).trans hcs
      have hsq : 0 ≤ (riemannianNorm g x (grad x) - μ * riemannianNorm g x (log x xStar)) ^ 2 :=
        sq_nonneg _
      have h2 : riemannianNorm g x (grad x) * riemannianNorm g x (log x xStar) ≤
          riemannianNorm g x (grad x) ^ 2 / (2 * μ) +
          μ / 2 * riemannianNorm g x (log x xStar) ^ 2 := by
        rw [div_add', le_div_iff₀ (by positivity)]
        · nlinarith
        · positivity
      linarith
    have hln_sq : g.inner x (log x xStar) (log x xStar) =
        riemannianNorm g x (log x xStar) ^ 2 :=
      (Real.sq_sqrt hln).symm
    have hgn_sq : riemannianNorm g x (grad x) ^ 2 = g.inner x (grad x) (grad x) :=
      Real.sq_sqrt hgn
    have hgap : f x - f xStar ≤ riemannianNorm g x (grad x) ^ 2 / (2 * μ) := by
      rw [hln_sq] at h
      linarith
    have := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hgap
    linarith
  exact ⟨hqg, huniq, hpl⟩

/-- **Sublevel sets, nonnegative combinations, and monotone convex compositions** ([zhang2016]).
For any Riemannian exponential/logarithm pair on an arbitrary manifold `M`:
1. Every sublevel set `{x ∈ S | f x ≤ c}` of a geodesically convex function `f` on a geodesically
   convex set `S` is geodesically convex (when `log` agrees on subsegments).
2. Nonnegative linear combinations `a * f₁ + b * f₂` (`a, b ≥ 0`) preserve geodesic convexity.
3. Pointwise maxima `fun x ↦ max (f₁ x) (f₂ x)` preserve geodesic convexity.
4. Composition with any nondecreasing convex `φ : ℝ → ℝ` preserves geodesic convexity. -/
@[main_result, cite zhang2016
  "Section 2, Closure properties of geodesically convex sets and functions"]
theorem geodesic_convex_sublevel_and_composition
    {Emap : RiemannianExpMap I M} {log : M → M → E} {S : Set M}
    {f₁ f₂ : M → ℝ} {φ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf₁ : IsGeodesicallyConvexOn Emap log S f₁)
    (hf₂ : IsGeodesicallyConvexOn Emap log S f₂)
    (hφ_conv : ConvexOn ℝ univ φ) (hφ_mono : Monotone φ) :
    (∀ c : ℝ, ∀ x ∈ S, ∀ y ∈ S, f₁ x ≤ c → f₁ y ≤ c →
      Emap.exp x (log x y) = y →
      ∀ t ∈ Icc (0 : ℝ) 1, f₁ (Emap.exp x (t • log x y)) ≤ c) ∧
    IsGeodesicallyConvexOn Emap log S (fun x ↦ a * f₁ x + b * f₂ x) ∧
    IsGeodesicallyConvexOn Emap log S (fun x ↦ max (f₁ x) (f₂ x)) ∧
    IsGeodesicallyConvexOn Emap log S (fun x ↦ φ (f₁ x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x hx y hy hxc hyc hxy t ht
    have h := (hf₁ x hx y hy).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hpt : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
    change f₁ (Emap.exp x (((1 - t) • (0 : ℝ) + t • (1 : ℝ)) • log x y)) ≤
      (1 - t) • f₁ (Emap.exp x ((0 : ℝ) • log x y)) +
      t • f₁ (Emap.exp x ((1 : ℝ) • log x y)) at h
    rw [hpt, zero_smul, Emap.exp_zero, one_smul, hxy] at h
    simp only [smul_eq_mul] at h
    have : (1 - t) * f₁ x + t * f₁ y ≤ c := by nlinarith [ht.1, ht.2, hxc, hyc]
    linarith
  · intro x hx y hy
    exact ((hf₁ x hx y hy).smul ha).add ((hf₂ x hx y hy).smul hb)
  · intro x hx y hy
    refine ⟨convex_Icc (0 : ℝ) 1, fun s hs t ht u v hu hv huv ↦ ?_⟩
    have h1 := (hf₁ x hx y hy).2 hs ht hu hv huv
    have h2 := (hf₂ x hx y hy).2 hs ht hu hv huv
    simp only [smul_eq_mul] at h1 h2 ⊢
    refine max_le ?_ ?_
    · exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
    · exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))
  · intro x hx y hy
    refine ⟨convex_Icc (0 : ℝ) 1, fun s hs t ht u v hu hv huv ↦ ?_⟩
    have h1 := (hf₁ x hx y hy).2 hs ht hu hv huv
    have h2 := hφ_conv.2 (mem_univ (f₁ (Emap.exp x (s • log x y))))
      (mem_univ (f₁ (Emap.exp x (t • log x y)))) hu hv huv
    simp only [smul_eq_mul] at h1 h2 ⊢
    exact (hφ_mono h1).trans h2

/-- **Geodesically smooth one-step descent and `AnchoredGeodesicSpace` bridge** ([zhang2016]).
1. For any `L`-geodesically smooth objective (`L > 0`) on `S`, taking the Riemannian gradient
   step `x⁺ := exp_x (-(1 / L) • grad x)` guarantees
   `f x⁺ ≤ f x - ‖grad x‖_x² / (2 * L)`.
2. For any `AnchoredGeodesicSpace Z`, convexity along `G.interp b x σ` immediately implies
   the repo's `AnchoredGeodesicSpace.GeodesicConvexOn` interface (connecting Section 22 to
   Wasserstein/anchored proximal theory). -/
@[main_result, cite zhang2016
  "Section 2, One-step Riemannian gradient descent under geodesic smoothness"]
theorem geodesic_smooth_one_step_descent_and_anchored_bridge
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {Emap : RiemannianExpMap I M} {log : M → M → E} {S : Set M}
    {f : M → ℝ} {grad : ∀ x : M, TangentSpace I x} {L : ℝ}
    (hL : 0 < L)
    (hsmooth : IsGeodesicallySmoothOn g Emap log S f L)
    (hgrad : ∀ x ∈ S, HasRiemannianGradientAt g f x (grad x)) :
    (∀ x ∈ S, f (Emap.exp x (-(1 / L) • grad x)) ≤
      f x - riemannianNorm g x (grad x) ^ 2 / (2 * L)) ∧
    (∀ {Z : Type*} (G : AnchoredGeodesicSpace Z) (T : Set Z) (φ : Z → ℝ),
      (∀ b, ∀ ⦃p⦄, p ∈ T → ∀ ⦃q⦄, q ∈ T →
        ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ φ (G.interp b p q t)) ∧
        G.interp b p q 1 = q) →
      G.GeodesicConvexOn T φ) := by
  refine ⟨fun x hx ↦ ?_, fun G T φ hconv b p hp q hq s hs0 hs1 ↦ ?_⟩
  · have h := hsmooth x hx (grad x) (hgrad x hx) (-(1 / L) • grad x)
    have hlin1 : g.inner x (grad x) (-(1 / L) • grad x) =
        -(1 / L) * g.inner x (grad x) (grad x) := by
      rw [map_smul, smul_eq_mul]
    have hlin2 : g.inner x (-(1 / L) • grad x) (-(1 / L) • grad x) =
        (-(1 / L)) * (-(1 / L)) * g.inner x (grad x) (grad x) := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [hlin1, hlin2] at h
    have hgn : g.inner x (grad x) (grad x) = riemannianNorm g x (grad x) ^ 2 :=
      (Real.sq_sqrt (metric_inner_self_nonneg g x (grad x))).symm
    rw [hgn] at h
    have heq : f x + -(1 / L) * riemannianNorm g x (grad x) ^ 2 +
        L / 2 * (-(1 / L) * -(1 / L) * riemannianNorm g x (grad x) ^ 2) =
        f x - riemannianNorm g x (grad x) ^ 2 / (2 * L) := by
      field_simp [hL.ne']; ring
    linarith [h, heq]
  · obtain ⟨hc, h1⟩ := hconv b hp hq
    have h := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hs1) hs0 (by ring)
    have hpt : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp
    change φ (G.interp b p q ((1 - s) • (0 : ℝ) + s • (1 : ℝ))) ≤
      (1 - s) • φ (G.interp b p q 0) + s • φ (G.interp b p q 1) at h
    rw [hpt, G.interp_zero, h1] at h
    simpa only [smul_eq_mul] using h

end MainTheorems

end OptimizationDynamics.RiemannianGeometry
