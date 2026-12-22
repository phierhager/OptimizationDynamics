/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Bregman
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Anchored geodesic spaces and the three-point inequality

An *anchored geodesic space* is a set `Z` with a "squared distance" `dsq` and, for every base point
`b`, a family of curves `s ↦ interp b x σ s` starting at `x` (*generalized geodesics based at `b`*;
in the intended examples they end at `σ`, but this is not required), along which the squared
distance to the base is convex with the `s (1 - s)` defect:
`dsq (interp b x σ s) b ≤ (1 - s) dsq x b + s dsq σ b - s (1 - s) dsq x σ`.

This is the geometric inequality used by the anchored mirror-prox argument. In the Wasserstein
setting, the proof of [salim2020], Lemma 6, uses the corresponding convexity of the squared
distance to a fixed base along generalized geodesics.

## Main definitions

* `AnchoredGeodesicSpace Z`: squared distance, generalized geodesics, and the convexity axiom.
* `AnchoredGeodesicSpace.InterpClosed G S`: `S` is closed under the generalized geodesics.
* `AnchoredGeodesicSpace.GeodesicConvexOn G S φ`: `φ` is convex along the generalized geodesics
  in `S`.
* `hilbertGeodesicSpace H`: the flat instance of a real inner product space, with segments as
  generalized geodesics.

## Main results

* `AnchoredGeodesicSpace.three_point`: the anchored three-point inequality for proximal steps:
  if `x` minimizes `η φ + dsq(·, b) / 2` over `S`, then
  `η (φ x - φ σ) ≤ dsq σ b / 2 - dsq σ x / 2 - dsq x b / 2` for all `σ ∈ S`. No differentiability,
  completeness, curvature bound or linear structure is needed.
* `geodesicConvexOn_hilbertGeodesicSpace_iff`: in the flat case, geodesic convexity is convexity.
* `hilbertGeodesicSpace_dsq_div_two`: half the flat squared distance is the Euclidean Bregman
  divergence.

## Implementation notes

The axioms are deliberately weak: `dsq` need not be a metric (nothing forces `dsq x x = 0`,
and `dsq ≡ 0` is allowed), `interp` need not depend on the base, nothing forces the endpoint
`interp b x σ 1 = σ`, and `interp_zero` is a normalization that no proof uses. Weaker hypotheses
make `three_point` stronger, but they mean the structure captures the inequality the proximal
argument consumes rather than the notion of a generalized geodesic itself.

## References

* [ambrosio2008], for generalized geodesics and the convexity of `W₂²(·, b)` along them.
* [salim2020], Lemma 6, for the Wasserstein proximal inequality and its interpolation proof.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

/-- An *anchored geodesic space*: a squared distance `dsq` on `Z` and, for each base point `b`, a
family of curves `interp b x σ` starting at `x` (generalized geodesics based at `b`, intended to
run from `x` to `σ`; the endpoint is not required) along which the squared distance to `b` is
convex with the `s (1 - s)` defect. -/
@[ext]
structure AnchoredGeodesicSpace (Z : Type*) where
  /-- The squared distance. -/
  dsq : Z → Z → ℝ
  /-- The generalized geodesic from `x` towards `σ` based at `b`, at parameter `s`. -/
  interp : Z → Z → Z → ℝ → Z
  /-- The squared distance is nonnegative. -/
  dsq_nonneg : ∀ x y, 0 ≤ dsq x y
  /-- The squared distance is symmetric. -/
  dsq_comm : ∀ x y, dsq x y = dsq y x
  /-- Generalized geodesics start at their initial point (a normalization). -/
  interp_zero : ∀ b x σ, interp b x σ 0 = x
  /-- Along the generalized geodesic based at `b`, the squared distance to `b` is convex with the
  `s (1 - s)` defect (in Wasserstein space, a weakening of the corresponding inequality of
  [ambrosio2008]). -/
  dsq_interp_base_le : ∀ (b x σ : Z) (s : ℝ), 0 ≤ s → s ≤ 1 →
    dsq (interp b x σ s) b ≤ (1 - s) * dsq x b + s * dsq σ b - s * (1 - s) * dsq x σ

namespace AnchoredGeodesicSpace

variable {Z : Type*} (G : AnchoredGeodesicSpace Z)

/-- `S` is closed under the generalized geodesics of `G`, for every base point. -/
def InterpClosed (S : Set Z) : Prop :=
  ∀ b, ∀ ⦃x⦄, x ∈ S → ∀ ⦃σ⦄, σ ∈ S → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → G.interp b x σ s ∈ S

/-- `φ` is *convex along the generalized geodesics* of `G` in `S`:
`φ (interp b x σ s) ≤ (1 - s) φ x + s φ σ` for all base points `b`, `x σ ∈ S` and `s ∈ [0, 1]`.
For a potential energy `ρ ↦ ∫ ψ dρ` on Wasserstein space this follows from convexity of `ψ`
([ambrosio2008]). -/
def GeodesicConvexOn (S : Set Z) (φ : Z → ℝ) : Prop :=
  ∀ b, ∀ ⦃x⦄, x ∈ S → ∀ ⦃σ⦄, σ ∈ S → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    φ (G.interp b x σ s) ≤ (1 - s) * φ x + s * φ σ

/-- Geodesic convexity with modulus `κ` along the anchored interpolations. The
modulus may be negative. -/
def StrongGeodesicConvexOn (S : Set Z) (κ : ℝ) (φ : Z → ℝ) : Prop :=
  ∀ b, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    φ (G.interp b x y r) ≤ (1 - r) * φ x + r * φ y - (κ / 2) * r * (1 - r) * G.dsq x y

theorem strongGeodesicConvexOn_zero {S : Set Z} {φ : Z → ℝ} :
    G.StrongGeodesicConvexOn S 0 φ ↔ G.GeodesicConvexOn S φ := by
  simp only [StrongGeodesicConvexOn, GeodesicConvexOn, zero_div, zero_mul, sub_zero]

variable {G}

/-- Strong geodesic convexity incorporates its modulus into the proximal
three-point inequality. This is the discrete variational estimate for the
sum of the energy and the squared distance in [ambrosio2008]. -/
@[cite ambrosio2008 "Minimizing movements and the discrete variational inequality"
  (relation := specializes)]
theorem three_point_strong {S : Set Z} (hS : G.InterpClosed S) {φ : Z → ℝ} {κ η : ℝ}
    (hφ : G.StrongGeodesicConvexOn S κ φ) (hη : 0 ≤ η) {b x : Z} (hx : x ∈ S)
    (hmin : IsMinOn (fun y ↦ η * φ y + G.dsq y b / 2) S x) {σ : Z} (hσ : σ ∈ S) :
    η * (φ x - φ σ) ≤ G.dsq σ b / 2 - (1 + η * κ) * G.dsq σ x / 2 - G.dsq x b / 2 := by
  let d := (1 + η * κ) * G.dsq x σ
  have key (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
      η * (φ x - φ σ) ≤ G.dsq σ b / 2 - d / 2 - G.dsq x b / 2 + r * d / 2 := by
    have hm := hmin (hS b hx hσ r hr.le hr₁)
    change η * φ x + G.dsq x b / 2 ≤
      η * φ (G.interp b x σ r) + G.dsq (G.interp b x σ r) b / 2 at hm
    have hf := mul_le_mul_of_nonneg_left (hφ b hx hσ r hr.le hr₁) hη
    have hg := G.dsq_interp_base_le b x σ r hr.le hr₁
    have h : r * (η * φ x + G.dsq x b / 2) ≤
        r * (η * φ σ + G.dsq σ b / 2 - (1 - r) * d / 2) := by
      dsimp [d]
      nlinarith only [hm, hf, hg]
    linarith only [le_of_mul_le_mul_left h hr]
  rw [G.dsq_comm σ x]
  change _ ≤ G.dsq σ b / 2 - d / 2 - G.dsq x b / 2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r := min 1 (ε / (|d| + 1))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have he : r * d / 2 ≤ ε := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (|d| + 1))) (abs_nonneg d)
    have h' : (ε / (|d| + 1)) * |d| ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have habs : r * |d| ≤ ε := h.trans h'
    linarith only [habs, mul_le_mul_of_nonneg_left (le_abs_self d) hr.le, hε]
  linarith only [key r hr (min_le_left _ _), he]

/-- **The anchored three-point inequality.** If `S` is closed under the generalized geodesics of
`G`, `φ` is convex along them, `η ≥ 0`, and `x ∈ S` minimizes the proximal objective
`η φ + dsq(·, b) / 2` over `S`, then for every competitor `σ ∈ S`,
`η (φ x - φ σ) ≤ dsq σ b / 2 - dsq σ x / 2 - dsq x b / 2`.

The proof interpolates from `x` towards `σ` along the generalized geodesic based at the anchor
`b`, uses minimality, geodesic convexity of `φ` and the convexity axiom of `dsq (·, b)`, divides
by `s` and lets `s ↓ 0`.

The interpolation argument is the abstract counterpart of the Wasserstein proximal estimate in
the proof of [salim2020], Lemma 6. The statement differs from that estimate by assuming a
squared-distance inequality on `G` and convexity along its curves. The conclusion uses `G.dsq`
for the separation of the two points. -/
@[main_result, cite salim2020 "Lemma 6, proof, (37) (arXiv)" (relation := adapted)]
theorem three_point {S : Set Z} (hS : G.InterpClosed S) {φ : Z → ℝ} (hφ : G.GeodesicConvexOn S φ)
    {η : ℝ} (hη : 0 ≤ η) {b x : Z} (hx : x ∈ S)
    (hmin : IsMinOn (fun y ↦ η * φ y + G.dsq y b / 2) S x) {σ : Z} (hσ : σ ∈ S) :
    η * (φ x - φ σ) ≤ G.dsq σ b / 2 - G.dsq σ x / 2 - G.dsq x b / 2 := by
  simpa only [mul_zero, add_zero, one_mul] using
    three_point_strong hS ((G.strongGeodesicConvexOn_zero).mpr hφ) hη hx hmin hσ

end AnchoredGeodesicSpace

/-! ### The flat instance -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real inner product space as an anchored geodesic space: `dsq x y = ‖x - y‖²`, and the
generalized geodesics are the segments `(1 - s) • x + s • σ`, independent of the base. The
convexity axiom holds with equality. -/
noncomputable def hilbertGeodesicSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : AnchoredGeodesicSpace H where
  dsq x y := ‖x - y‖ ^ 2
  interp _ x σ s := (1 - s) • x + s • σ
  dsq_nonneg _ _ := sq_nonneg _
  dsq_comm x y := by rw [norm_sub_rev]
  interp_zero _ x _ := by simp
  dsq_interp_base_le b x σ s _ _ := by
    have hsplit : (1 - s) • x + s • σ - b = (1 - s) • (x - b) + s • (σ - b) := by
      simp only [smul_sub]
      module
    have hchord : (x - b) - (σ - b) = x - σ := by abel
    rw [hsplit, norm_sub_smul_add_smul_sq, hchord]

@[simp]
theorem hilbertGeodesicSpace_dsq (x y : H) : (hilbertGeodesicSpace H).dsq x y = ‖x - y‖ ^ 2 :=
  rfl

@[simp]
theorem hilbertGeodesicSpace_interp (b x σ : H) (s : ℝ) :
    (hilbertGeodesicSpace H).interp b x σ s = (1 - s) • x + s • σ := rfl

/-- Half the flat squared distance is the Euclidean Bregman divergence. -/
theorem hilbertGeodesicSpace_dsq_div_two (x y : H) :
    (hilbertGeodesicSpace H).dsq x y / 2 = (BregmanRegularizer.euclidean H).divergence x y := by
  simp

/-- Convex functions are convex along the segments of the flat instance. -/
theorem geodesicConvexOn_hilbertGeodesicSpace_of_convexOn {C : Set H} {φ : H → ℝ}
    (hφ : ConvexOn ℝ C φ) : (hilbertGeodesicSpace H).GeodesicConvexOn C φ := by
  intro _ x hx σ hσ s hs0 hs1
  simpa using hφ.2 hx hσ (by linarith : (0 : ℝ) ≤ 1 - s) hs0 (by ring)

/-- Convex sets are closed under the segments of the flat instance. -/
theorem interpClosed_hilbertGeodesicSpace_of_convex {C : Set H} (hC : Convex ℝ C) :
    (hilbertGeodesicSpace H).InterpClosed C := by
  intro _ x hx σ hσ s hs0 hs1
  exact hC hx hσ (by linarith : (0 : ℝ) ≤ 1 - s) hs0 (by ring)

/-- In the flat case, convexity along generalized geodesics is ordinary convexity. (In
Wasserstein space `P₂(ℝᵈ)` with `d ≥ 2` the two notions differ.) -/
theorem geodesicConvexOn_hilbertGeodesicSpace_iff {C : Set H} (hC : Convex ℝ C) {φ : H → ℝ} :
    (hilbertGeodesicSpace H).GeodesicConvexOn C φ ↔ ConvexOn ℝ C φ := by
  refine ⟨fun h ↦ ⟨hC, fun x hx σ hσ a b ha hb hab ↦ ?_⟩,
    geodesicConvexOn_hilbertGeodesicSpace_of_convexOn⟩
  have := h 0 hx hσ b hb (by linarith)
  simpa [show (1 : ℝ) - b = a by linarith] using this

end Hilbert

end OptimizationDynamics
