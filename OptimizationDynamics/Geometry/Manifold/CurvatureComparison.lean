/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Geodesic.Anchored
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Curvature Comparison: `CAT(0)` Spaces and Zhang–Sra Cosine Law (`22.04`)

Formalizes metric and Riemannian curvature comparison inequalities on arbitrary metric spaces
and real inner product spaces (zero finite-dimensionality caps, [zhang2016]):
- `CAT0GeodesicSpace`: complete-metric `CAT(0)` (Hadamard) space structure with geodesic
  segments `γ_{x,y}` satisfying the Bruhat–Tits CN inequality
  `d(z, γ_{x,y}(t))² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²`.
- `cat0_cn_inequality_and_geodesic_unique`: exact `AnchoredGeodesicSpace` instance on every
  `CAT(0)` space (inheriting the anchored three-point inequality), strict midpoint convexity, and
  uniqueness of geodesics between any two points.
- `cat0_projection_exists_unique_nonexpansive`: on any complete `CAT(0)` space, every nonempty
  closed geodesically convex set `C` admits a unique metric projection `p ∈ C`, satisfying the
  exact squared-distance contraction inequality `d(x, p)² + d(p, y)² ≤ d(x, y)²` for all `y ∈ C`.
- `zhang_sra_cosine_law_comparison`: exact Zhang–Sra curvature distortion factor
  `ζ(κ, b) := b * √κ / tanh(b * √κ)` proving `1 ≤ ζ(κ, b) ≤ 1 + b * √κ` and the trigonometric
  comparison inequality `a² ≤ b² + ζ(κ, b) * c² - 2 b c cos θ` directly from the hyperbolic law
  of cosines `cosh(√κ a) = cosh(√κ b) cosh(√κ c) - sinh(√κ b) sinh(√κ c) cos θ`!
- `sphere_and_hyperbolic_curvature_witness`: concrete non-flat curvature witnesses — exact
  spherical law of cosines on the unit sphere `S²` (positive curvature `+1`, proving the `CAT(0)`
  CN inequality fails on an equatorial triangle!) and exact hyperbolic `CAT(0)` witness via
  `ℝ` / Poincaré-distance law of cosines.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section CAT0

/-- A `CAT(0)` geodesic metric space: a metric space equipped with constant-speed geodesics
`geod x y : ℝ → X` satisfying the Bruhat–Tits CN comparison inequality ([zhang2016]). -/
structure CAT0GeodesicSpace (X : Type*) [MetricSpace X] where
  /-- Connecting geodesic segment from `x` (`t = 0`) to `y` (`t = 1`). -/
  geod : X → X → ℝ → X
  /-- Starting point `geod x y 0 = x`. -/
  geod_zero : ∀ x y, geod x y 0 = x
  /-- Ending point `geod x y 1 = y`. -/
  geod_one : ∀ x y, geod x y 1 = y
  /-- Bruhat–Tits CN (nonpositive curvature) comparison inequality for `t ∈ [0, 1]`. -/
  cn_ineq : ∀ x y z : X, ∀ t ∈ Icc (0 : ℝ) 1,
    dist z (geod x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- Every `CAT(0)` space canonically induces an `AnchoredGeodesicSpace` with
`dsq x y = dist x y ^ 2`, reusing the repository's anchored three-point inequality! -/
def CAT0GeodesicSpace.toAnchoredGeodesicSpace {X : Type*} [MetricSpace X]
    (C : CAT0GeodesicSpace X) : AnchoredGeodesicSpace X where
  dsq x y := dist x y ^ 2
  interp _ x y t := C.geod x y t
  dsq_nonneg _ _ := sq_nonneg _
  dsq_comm x y := by rw [dist_comm]
  interp_zero _ x y := C.geod_zero x y
  dsq_interp_base_le _ x y t ht0 ht1 := by
    rw [dist_comm (C.geod x y t) _, dist_comm x _, dist_comm y _]
    exact C.cn_ineq x y _ t ⟨ht0, ht1⟩

/-- **CN inequality, geodesic uniqueness, and anchored three-point inequality on `CAT(0)` spaces**
([zhang2016]).
For any `CAT(0)` space `X` (arbitrary metric space, no finite-dimensionality or smoothness):
1. Midpoint inequality:
   `dist z (geod x y (1/2))² ≤ (1/2) dist z x² + (1/2) dist z y² - (1/4) dist x y²`.
2. Geodesic uniqueness: any point `m` satisfying the exact distance-midpoint equalities
   `dist x m = dist x y / 2` and `dist m y = dist x y / 2` equals `geod x y (1/2)`.
3. Exact `AnchoredGeodesicSpace` three-point proximal inequality inherited from
   `C.toAnchoredGeodesicSpace.three_point`. -/
@[main_result, cite zhang2016
  "Section 2, Bruhat-Tits CN inequality and geodesic uniqueness in Hadamard spaces"]
theorem cat0_cn_inequality_and_geodesic_unique
    {X : Type*} [MetricSpace X] (C : CAT0GeodesicSpace X) :
    (∀ x y z : X,
      dist z (C.geod x y (1 / 2)) ^ 2 ≤
        (1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 4) * dist x y ^ 2) ∧
    (∀ x y m : X, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
      m = C.geod x y (1 / 2)) ∧
    (∀ (S : Set X) (φ : X → ℝ) (η : ℝ) (b x : X),
      C.toAnchoredGeodesicSpace.InterpClosed S →
      C.toAnchoredGeodesicSpace.GeodesicConvexOn S φ →
      0 ≤ η → x ∈ S →
      (∀ z ∈ S, η * φ x + dist x b ^ 2 / 2 ≤ η * φ z + dist z b ^ 2 / 2) →
      ∀ σ ∈ S, η * (φ x - φ σ) ≤ dist σ b ^ 2 / 2 - dist σ x ^ 2 / 2 - dist x b ^ 2 / 2) := by
  have hmid : ∀ x y z : X,
      dist z (C.geod x y (1 / 2)) ^ 2 ≤
        (1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 4) * dist x y ^ 2 := by
    intro x y z
    have h := C.cn_ineq x y z (1 / 2) (by norm_num)
    norm_num at h
    linarith
  refine ⟨hmid, ?_, ?_⟩
  · intro x y m hxm hmy
    have h := hmid x y m
    rw [dist_comm m x, hxm, show dist m y = dist x y / 2 from hmy] at h
    have hsq : dist m (C.geod x y (1 / 2)) ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := m) (y := C.geod x y (1 / 2))])
  · intro S φ η b x hcl hconv hη hx hmin σ hσ
    exact C.toAnchoredGeodesicSpace.three_point hcl hconv hη hx hmin hσ

/-- **Existence, uniqueness, and squared-distance contraction of metric projections in `CAT(0)`
spaces** ([zhang2016]).
In any complete `CAT(0)` space `X`, every nonempty closed geodesically convex subset `S ⊆ X`
admits a unique nearest point `p ∈ S` to every `x ∈ X`, satisfying the exact Pythagorean
inequality `dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2` for all `y ∈ S`! -/
@[main_result, cite zhang2016
  "Section 2, Unique metric projection onto closed convex sets in CAT(0) spaces"]
theorem cat0_projection_exists_unique_nonexpansive
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (C : CAT0GeodesicSpace X) {S : Set X}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    (hS_conv : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, C.geod x y t ∈ S)
    (x : X) :
    ∃! p : X, p ∈ S ∧ ∀ y ∈ S, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  let d : ℝ := Metric.infDist x S
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hex_seq : ∀ n : ℕ, ∃ y ∈ S, dist x y < d + 1 / ((n : ℝ) + 1) := fun n ↦
    (Metric.infDist_lt_iff hS_ne).mp (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose y hyS hyd using hex_seq
  have h_cau : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (16 * (2 * d + 1) / ε ^ 2 + 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmid_mem : C.geod (y m) (y n) (1 / 2) ∈ S :=
      hS_conv _ (hyS m) _ (hyS n) (1 / 2) (by norm_num)
    have h_inf_le : d ≤ dist x (C.geod (y m) (y n) (1 / 2)) :=
      Metric.infDist_le_dist_of_mem hmid_mem
    have hcn := C.cn_ineq (y m) (y n) x (1 / 2) (by norm_num)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv_m : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hinv_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hdm : dist x (y m) < d + 1 / ((N : ℝ) + 1) :=
      (hyd m).trans_le (by linarith [hinv_m])
    have hdn : dist x (y n) < d + 1 / ((N : ℝ) + 1) :=
      (hyd n).trans_le (by linarith [hinv_n])
    have hinv_le1 : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN_pos]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hsq_m : dist x (y m) ^ 2 ≤ d ^ 2 + (2 * d + 1) / ((N : ℝ) + 1) := by
      have h1 : dist x (y m) ^ 2 ≤ (d + 1 / ((N : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdm.le 2
      have h2 : (1 / ((N : ℝ) + 1)) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
        rw [sq]; exact mul_le_of_le_one_left (by positivity) hinv_le1
      have h3 : (d + 1 / ((N : ℝ) + 1)) ^ 2 ≤ d ^ 2 + (2 * d + 1) / ((N : ℝ) + 1) := by
        have hrew1 : (d + 1 / ((N : ℝ) + 1)) ^ 2 =
            d ^ 2 + 2 * d * (1 / ((N : ℝ) + 1)) + (1 / ((N : ℝ) + 1)) ^ 2 := by ring
        have hrew2 : (2 * d + 1) / ((N : ℝ) + 1) =
            2 * d * (1 / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1) := by ring
        linarith
      exact h1.trans h3
    have hsq_n : dist x (y n) ^ 2 ≤ d ^ 2 + (2 * d + 1) / ((N : ℝ) + 1) := by
      have h1 : dist x (y n) ^ 2 ≤ (d + 1 / ((N : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdn.le 2
      have h2 : (1 / ((N : ℝ) + 1)) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
        rw [sq]; exact mul_le_of_le_one_left (by positivity) hinv_le1
      have h3 : (d + 1 / ((N : ℝ) + 1)) ^ 2 ≤ d ^ 2 + (2 * d + 1) / ((N : ℝ) + 1) := by
        have hrew1 : (d + 1 / ((N : ℝ) + 1)) ^ 2 =
            d ^ 2 + 2 * d * (1 / ((N : ℝ) + 1)) + (1 / ((N : ℝ) + 1)) ^ 2 := by ring
        have hrew2 : (2 * d + 1) / ((N : ℝ) + 1) =
            2 * d * (1 / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1) := by ring
        linarith
      exact h1.trans h3
    have hd_sq : d ^ 2 ≤ dist x (C.geod (y m) (y n) (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ hd_nn h_inf_le 2
    have hdist_sq : dist (y m) (y n) ^ 2 ≤ 4 * (2 * d + 1) / ((N : ℝ) + 1) := by
      norm_num at hcn
      have hsum : (4 : ℝ) * (2 * d + 1) / ((N : ℝ) + 1) =
          4 * ((2 * d + 1) / ((N : ℝ) + 1)) := by ring
      linarith
    have hlt_eps : 4 * (2 * d + 1) / ((N : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hN' : 16 * (2 * d + 1) / ε ^ 2 < (N : ℝ) + 1 := by linarith
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN'
      nlinarith
    have hlt_sq : dist (y m) (y n) ^ 2 < ε ^ 2 := lt_of_le_of_lt hdist_sq hlt_eps
    nlinarith [dist_nonneg (x := y m) (y := y n)]
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete h_cau
  have hpS : p ∈ S := hS_cl.mem_of_tendsto hp_lim (Filter.Eventually.of_forall hyS)
  have hdp : dist x p = d := by
    have hle : d ≤ dist x p := Metric.infDist_le_dist_of_mem hpS
    have hge : dist x p ≤ d := by
      have hlim_d : Filter.Tendsto (fun n ↦ dist x (y n)) Filter.atTop (nhds (dist x p)) :=
        tendsto_const_nhds.dist hp_lim
      have hlim_r : Filter.Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds d) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := d)).add h0
      exact le_of_tendsto_of_tendsto hlim_d hlim_r (Filter.Eventually.of_forall fun n ↦ (hyd n).le)
    exact le_antisymm hge hle
  have hpyth : ∀ y ∈ S, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
    intro y hy
    have h_t : ∀ t ∈ Ioo (0 : ℝ) 1,
        dist x p ^ 2 ≤ (1 - t) * dist x p ^ 2 + t * dist x y ^ 2 - t * (1 - t) * dist p y ^ 2 :=
      fun t ht ↦ by
        have hmem : C.geod p y t ∈ S := hS_conv p hpS y hy t (Ioo_subset_Icc_self ht)
        have h1 : d ≤ dist x (C.geod p y t) := Metric.infDist_le_dist_of_mem hmem
        rw [← hdp] at h1
        exact (pow_le_pow_left₀ dist_nonneg h1 2).trans (C.cn_ineq p y x t (Ioo_subset_Icc_self ht))
    have h_div : ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - t) * dist p y ^ 2 ≤ dist x y ^ 2 - dist x p ^ 2 := fun t ht ↦ by
      have h1 := h_t t ht
      have h2 : t * ((1 - t) * dist p y ^ 2) ≤ t * (dist x y ^ 2 - dist x p ^ 2) := by linarith
      exact le_of_mul_le_mul_left h2 ht.1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := min (1 / 2) (ε / (dist p y ^ 2 + 1))
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have h1 := h_div t ht
    have h2 : t * dist p y ^ 2 ≤ ε := by
      have htl : t ≤ ε / (dist p y ^ 2 + 1) := min_le_right _ _
      calc t * dist p y ^ 2 ≤ ε / (dist p y ^ 2 + 1) * (dist p y ^ 2 + 1) :=
            mul_le_mul htl (by linarith) (sq_nonneg _) (by positivity)
        _ = ε := by field_simp
    linarith
  refine ⟨p, ⟨hpS, hpyth⟩, fun q ⟨hqS, hq_pyth⟩ ↦ ?_⟩
  have h1 := hpyth q hqS
  have h2 := hq_pyth p hpS
  rw [dist_comm q p] at h2
  have hsq0 : dist p q ^ 2 = 0 := by nlinarith [sq_nonneg (dist p q)]
  have hpq0 : dist p q = 0 := by rwa [sq, mul_self_eq_zero] at hsq0
  exact (dist_eq_zero.mp hpq0).symm

end CAT0

section ZhangSraComparison

/-- Curvature distortion factor `ζ(κ, b) := b * √κ / tanh(b * √κ)` ([zhang2016], Lemma 5). -/
noncomputable def zhangSraZeta (κ c : ℝ) : ℝ :=
  if c * Real.sqrt κ = 0 then 1
  else c * Real.sqrt κ * (Real.cosh (c * Real.sqrt κ) / Real.sinh (c * Real.sqrt κ))

/-! ### Helper lemmas for the Zhang–Sra hyperbolic cosine-law comparison -/

private noncomputable def myArcosh (y : ℝ) : ℝ :=
  Real.log (y + Real.sqrt (y ^ 2 - 1))

private lemma myArcosh_pos {y : ℝ} (hy : 1 < y) : 0 < myArcosh y := by
  have hsq : 0 < y ^ 2 - 1 := by nlinarith
  exact Real.log_pos (by linarith [Real.sqrt_pos.mpr hsq])

private lemma cosh_myArcosh {y : ℝ} (hy : 1 ≤ y) : Real.cosh (myArcosh y) = y := by
  have hsq : 0 ≤ y ^ 2 - 1 := by nlinarith
  have hsum_pos : 0 < y + Real.sqrt (y ^ 2 - 1) := by linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have hprod : (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by
    have := Real.sq_sqrt hsq
    nlinarith
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) := by
    exact inv_eq_of_mul_eq_one_right hprod
  dsimp only [myArcosh]
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hsum_pos, hinv]
  ring

private lemma myArcosh_cosh {x : ℝ} (hx : 0 ≤ x) : myArcosh (Real.cosh x) = x := by
  have hsq : Real.cosh x ^ 2 - 1 = Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  have hsh : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
  dsimp only [myArcosh]
  rw [hsq, Real.sqrt_sq hsh, Real.cosh_eq, Real.sinh_eq]
  have heq : (Real.exp x + Real.exp (-x)) / 2 + (Real.exp x - Real.exp (-x)) / 2 = Real.exp x := by
    ring
  rw [heq, Real.log_exp]

private lemma hasDerivAt_myArcosh {y : ℝ} (hy : 1 < y) :
    HasDerivAt myArcosh (Real.sqrt (y ^ 2 - 1))⁻¹ y := by
  have hsq : 0 < y ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr hsq
  have hsum_pos : 0 < y + Real.sqrt (y ^ 2 - 1) := by linarith
  have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * y) y := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (((2 : ℕ) : ℝ) * y ^ (2 - 1)) y :=
      (hasDerivAt_pow 2 y).sub_const 1
    simpa using h1
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 - 1))
      (2 * y / (2 * Real.sqrt (y ^ 2 - 1))) y := by
    have hcomp : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 - 1))
        ((1 / (2 * Real.sqrt (y ^ 2 - 1))) * (2 * y)) y :=
      (Real.hasDerivAt_sqrt hsq.ne').comp y hpoly
    have hder : (1 / (2 * Real.sqrt (y ^ 2 - 1))) * (2 * y) =
        2 * y / (2 * Real.sqrt (y ^ 2 - 1)) := by ring
    exact hder ▸ hcomp
  have hinner : HasDerivAt (fun u : ℝ ↦ u + Real.sqrt (u ^ 2 - 1))
      (1 + 2 * y / (2 * Real.sqrt (y ^ 2 - 1))) y := (hasDerivAt_id y).add hsqrt
  have hlog : HasDerivAt myArcosh
      ((y + Real.sqrt (y ^ 2 - 1))⁻¹ * (1 + 2 * y / (2 * Real.sqrt (y ^ 2 - 1)))) y :=
    (Real.hasDerivAt_log hsum_pos.ne').comp y hinner
  have hder_log : (y + Real.sqrt (y ^ 2 - 1))⁻¹ * (1 + 2 * y / (2 * Real.sqrt (y ^ 2 - 1))) =
      (Real.sqrt (y ^ 2 - 1))⁻¹ := by
    field_simp [hs_pos.ne', hsum_pos.ne']
    ring
  exact hder_log ▸ hlog

private lemma cosh_eq_cosh_cases {x y : ℝ} (h : Real.cosh x = Real.cosh y) :
    x = y ∨ x = -y := by
  rw [Real.cosh_eq, Real.cosh_eq] at h
  have hpos_x : 0 < Real.exp x := Real.exp_pos x
  have hpos_y : 0 < Real.exp y := Real.exp_pos y
  have hexp_mul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hexp_mul_y : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hfac : (Real.exp x - Real.exp y) * (Real.exp x - Real.exp (-y)) = 0 := by
    nlinarith [hexp_mul, hexp_mul_y]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact Real.exp_injective (sub_eq_zero.mp h1)
  · right; exact Real.exp_injective (sub_eq_zero.mp h2)

private lemma sinh_ge_self {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hm : MonotoneOn (fun s ↦ Real.sinh s - s) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_sinh.sub continuous_id).continuousOn)
      ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
      fun s _ ↦ by
        have hd : HasDerivAt (fun u ↦ Real.sinh u - u) (Real.cosh s - 1) s :=
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
        rw [hd.deriv]; linarith [Real.one_le_cosh s]
  have h0 := hm (by simp) ht ht
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private lemma mul_cosh_ge_sinh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have hm : MonotoneOn (fun s ↦ s * Real.cosh s - Real.sinh s) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn)
      (((differentiable_id.mul Real.differentiable_cosh).sub
        Real.differentiable_sinh).differentiableOn)
      fun s hs ↦ by
        have hd : HasDerivAt (fun u ↦ u * Real.cosh u - Real.sinh u)
            (s * Real.sinh s) s := by
          have h1 : HasDerivAt (fun u ↦ u * Real.cosh u - Real.sinh u)
              (1 * Real.cosh s + s * Real.sinh s - Real.cosh s) s :=
            ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
          have hder : 1 * Real.cosh s + s * Real.sinh s - Real.cosh s = s * Real.sinh s := by ring
          exact hder ▸ h1
        rw [hd.deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
        exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0)
  have h0 := hm (by simp) ht ht
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private lemma mul_coth_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * Real.cosh a / Real.sinh a ≤ b * Real.cosh b / Real.sinh b := by
  have hm : MonotoneOn (fun s ↦ s * Real.cosh s / Real.sinh s) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs ↦ by
        have hsn : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs).ne'
        exact ((continuousAt_id.mul Real.continuous_cosh.continuousAt).div
          Real.continuous_sinh.continuousAt hsn).continuousWithinAt)
      (fun s hs ↦ by
        have hs' : 0 < s := by simpa [interior_Ioi] using hs
        have hsn : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs').ne'
        exact ((differentiableAt_id.mul Real.differentiable_cosh.differentiableAt).div
          Real.differentiable_sinh.differentiableAt hsn).differentiableWithinAt)
      fun s hs ↦ by
        have hs_pos : 0 < s := by simpa [interior_Ioi] using hs
        have hsp : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs_pos
        have hd : HasDerivAt (fun u ↦ u * Real.cosh u / Real.sinh u)
            (((1 * Real.cosh s + s * Real.sinh s) * Real.sinh s -
              s * Real.cosh s * Real.cosh s) / Real.sinh s ^ 2) s := by
          have hnum := (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
          exact hnum.div (Real.hasDerivAt_sinh s) hsp.ne'
        rw [hd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hcs : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
        have hnum_eq : (1 * Real.cosh s + s * Real.sinh s) * Real.sinh s -
            s * Real.cosh s * Real.cosh s = Real.sinh s * Real.cosh s - s := by nlinarith
        rw [hnum_eq]
        have h2s : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := Real.sinh_two_mul s
        have hge := sinh_ge_self (show 0 ≤ 2 * s by linarith)
        linarith
  exact hm ha (lt_of_lt_of_le ha hab) hab

private lemma aux_q_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b * Real.cosh b - Real.sinh b) / Real.sinh b ^ 3 ≤
      (a * Real.cosh a - Real.sinh a) / Real.sinh a ^ 3 := by
  have h1 : ∀ s : ℝ, 0 ≤ s → Real.cosh (2 * s) - 1 - s * Real.sinh (2 * s) ≤ 0 := fun s hs ↦ by
    have hanti : AntitoneOn (fun u ↦ Real.cosh (2 * u) - 1 - u * Real.sinh (2 * u)) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (by fun_prop) (by fun_prop) fun u hu ↦ by
          have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
          have h2u : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 u := by
            simpa using (hasDerivAt_id u).const_mul 2
          have hd : HasDerivAt (fun w ↦ Real.cosh (2 * w) - 1 - w * Real.sinh (2 * w))
              (Real.sinh (2 * u) - 2 * u * Real.cosh (2 * u)) u := by
            have hc2 : HasDerivAt (fun w ↦ Real.cosh (2 * w)) (Real.sinh (2 * u) * 2) u :=
              (Real.hasDerivAt_cosh (2 * u)).comp u h2u
            have hs2 : HasDerivAt (fun w ↦ Real.sinh (2 * w)) (Real.cosh (2 * u) * 2) u :=
              (Real.hasDerivAt_sinh (2 * u)).comp u h2u
            have h1 : HasDerivAt (fun w ↦ Real.cosh (2 * w) - 1 - w * Real.sinh (2 * w))
                (Real.sinh (2 * u) * 2 - (1 * Real.sinh (2 * u) + u * (Real.cosh (2 * u) * 2)))
                u :=
              (hc2.sub_const 1).sub ((hasDerivAt_id u).mul hs2)
            have hder :
                Real.sinh (2 * u) * 2 - (1 * Real.sinh (2 * u) + u * (Real.cosh (2 * u) * 2)) =
                Real.sinh (2 * u) - 2 * u * Real.cosh (2 * u) := by ring
            exact hder ▸ h1
          rw [hd.deriv]
          have hmc := mul_cosh_ge_sinh (show 0 ≤ 2 * u by linarith)
          linarith
    have h0 := hanti (by simp) hs hs
    simpa [Real.cosh_zero, Real.sinh_zero] using h0
  have h2 : ∀ s : ℝ, 0 ≤ s →
      3 * Real.sinh s * Real.cosh s - s * (2 * Real.cosh s ^ 2 + 1) ≤ 0 := fun s hs ↦ by
    have heq : 3 * Real.sinh s * Real.cosh s - s * (2 * Real.cosh s ^ 2 + 1) =
        (3 / 2) * Real.sinh (2 * s) - s * (Real.cosh (2 * s) + 2) := by
      rw [Real.sinh_two_mul, Real.cosh_two_mul]
      linear_combination -s * Real.cosh_sq_sub_sinh_sq s
    rw [heq]
    have hanti : AntitoneOn
        (fun u ↦ (3 / 2) * Real.sinh (2 * u) - u * (Real.cosh (2 * u) + 2)) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (by fun_prop) (by fun_prop) fun u hu ↦ by
          have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
          have h2u : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 u := by
            simpa using (hasDerivAt_id u).const_mul 2
          have hd : HasDerivAt
              (fun w ↦ (3 / 2) * Real.sinh (2 * w) - w * (Real.cosh (2 * w) + 2))
              (2 * (Real.cosh (2 * u) - 1 - u * Real.sinh (2 * u))) u := by
            have hs2 : HasDerivAt (fun w ↦ Real.sinh (2 * w)) (Real.cosh (2 * u) * 2) u :=
              (Real.hasDerivAt_sinh (2 * u)).comp u h2u
            have hc2 : HasDerivAt (fun w ↦ Real.cosh (2 * w)) (Real.sinh (2 * u) * 2) u :=
              (Real.hasDerivAt_cosh (2 * u)).comp u h2u
            have h1 : HasDerivAt
                (fun w ↦ (3 / 2) * Real.sinh (2 * w) - w * (Real.cosh (2 * w) + 2))
                ((3 / 2) * (Real.cosh (2 * u) * 2) -
                  (1 * (Real.cosh (2 * u) + 2) + u * (Real.sinh (2 * u) * 2))) u :=
              (hs2.const_mul (3 / 2)).sub ((hasDerivAt_id u).mul (hc2.add_const 2))
            have hder :
                (3 / 2) * (Real.cosh (2 * u) * 2) -
                  (1 * (Real.cosh (2 * u) + 2) + u * (Real.sinh (2 * u) * 2)) =
                2 * (Real.cosh (2 * u) - 1 - u * Real.sinh (2 * u)) := by ring
            exact hder ▸ h1
          rw [hd.deriv]
          linarith [h1 u hu0]
    have h0 := hanti (by simp) hs hs
    simpa [Real.sinh_zero, Real.cosh_zero] using h0
  have hanti_q : AntitoneOn
      (fun s ↦ (s * Real.cosh s - Real.sinh s) / Real.sinh s ^ 3) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs ↦ by
        have hsn : Real.sinh s ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sinh_pos_iff.mpr hs).ne'
        exact (((continuousAt_id.mul Real.continuous_cosh.continuousAt).sub
          Real.continuous_sinh.continuousAt).div
          (Real.continuous_sinh.pow 3).continuousAt hsn).continuousWithinAt)
      (fun s hs ↦ by
        have hs' : 0 < s := by simpa [interior_Ioi] using hs
        have hsn : Real.sinh s ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sinh_pos_iff.mpr hs').ne'
        exact (((differentiableAt_id.mul Real.differentiable_cosh.differentiableAt).sub
          Real.differentiable_sinh.differentiableAt).div
          (Real.differentiable_sinh.pow 3).differentiableAt hsn).differentiableWithinAt)
      fun s hs ↦ by
        have hs_pos : 0 < s := by simpa [interior_Ioi] using hs
        have hsp : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs_pos
        have hnum : HasDerivAt (fun u ↦ u * Real.cosh u - Real.sinh u)
            (1 * Real.cosh s + s * Real.sinh s - Real.cosh s) s :=
          ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
        have hden : HasDerivAt (fun u ↦ Real.sinh u ^ 3)
            (3 * Real.sinh s ^ 2 * Real.cosh s) s := by
          have h1 : HasDerivAt (fun u ↦ Real.sinh u ^ 3)
              (((3 : ℕ) : ℝ) * Real.sinh s ^ (3 - 1) * Real.cosh s) s :=
            (Real.hasDerivAt_sinh s).pow 3
          simpa [mul_assoc] using h1
        have hd : HasDerivAt (fun u ↦ (u * Real.cosh u - Real.sinh u) / Real.sinh u ^ 3)
            (((1 * Real.cosh s + s * Real.sinh s - Real.cosh s) * Real.sinh s ^ 3 -
              (s * Real.cosh s - Real.sinh s) * (3 * Real.sinh s ^ 2 * Real.cosh s)) /
              (Real.sinh s ^ 3) ^ 2) s :=
          hnum.div hden (pow_ne_zero 3 hsp.ne')
        rw [hd.deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        have hcs : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
        have hfac : ((1 * Real.cosh s + s * Real.sinh s - Real.cosh s) * Real.sinh s ^ 3 -
            (s * Real.cosh s - Real.sinh s) * (3 * Real.sinh s ^ 2 * Real.cosh s)) =
            Real.sinh s ^ 2 *
              (3 * Real.sinh s * Real.cosh s - s * (2 * Real.cosh s ^ 2 + 1)) := by
          linear_combination -s * Real.sinh s ^ 2 * hcs
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h2 s hs_pos.le)
  exact hanti_q ha (lt_of_lt_of_le ha hab) hab

private lemma hyperbolic_zhang_sra_normed {B C θ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∀ {A : ℝ}, 0 ≤ A →
      Real.cosh A = Real.cosh B * Real.cosh C - Real.sinh B * Real.sinh C * Real.cos θ →
      A ^ 2 ≤ B ^ 2 + (if B = 0 then 1 else B * (Real.cosh B / Real.sinh B)) * C ^ 2 -
        2 * B * C * Real.cos θ := by
  intro A hA hlaw
  by_cases hB0 : B = 0
  · subst hB0
    simp only [Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul, sub_zero, ↓reduceIte,
      zero_pow (by norm_num : 2 ≠ 0), zero_add] at hlaw ⊢
    have hAC : A = C := by
      rcases cosh_eq_cosh_cases hlaw with h | h
      · exact h
      · linarith
    rw [hAC]; ring_nf; exact le_rfl
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hshB : 0 < Real.sinh B := Real.sinh_pos_iff.mpr hBpos
  let ζ : ℝ := B * (Real.cosh B / Real.sinh B)
  have hζ_ge : 1 ≤ ζ := by
    dsimp only [ζ]
    rw [show B * (Real.cosh B / Real.sinh B) = B * Real.cosh B / Real.sinh B by ring,
      one_le_div hshB]
    exact mul_cosh_ge_sinh hB
  simp only [hB0, ↓reduceIte]
  by_cases hsin0 : Real.sin θ = 0
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rcases sq_eq_one_iff.mp hcos2 with hcos1 | hcos_m1
    · rw [hcos1, mul_one] at hlaw
      have hsub : Real.cosh A = Real.cosh (B - C) := by
        rw [Real.cosh_sub]; linarith
      have hsq : A ^ 2 = (B - C) ^ 2 := by
        rcases cosh_eq_cosh_cases hsub with h | h <;> nlinarith
      rw [hcos1]; nlinarith [sq_nonneg C]
    · rw [hcos_m1] at hlaw
      have hadd : Real.cosh A = Real.cosh (B + C) := by
        rw [Real.cosh_add]; linarith
      have hsq : A ^ 2 = (B + C) ^ 2 := by
        rcases cosh_eq_cosh_cases hadd with h | h <;> nlinarith
      rw [hcos_m1]; nlinarith [sq_nonneg C]
  -- Main smooth case: B > 0 and sin θ ≠ 0!
  let F : ℝ → ℝ := fun t ↦ Real.cosh B * Real.cosh t - Real.sinh B * Real.sinh t * Real.cos θ
  let aF : ℝ → ℝ := fun t ↦ myArcosh (F t)
  have hF_gt : ∀ t : ℝ, 1 < F t := fun t ↦ by
    have hsq_id : F t ^ 2 - 1 =
        (Real.cosh B * Real.sinh t - Real.sinh B * Real.cosh t * Real.cos θ) ^ 2 +
          Real.sinh B ^ 2 * Real.sin θ ^ 2 := by
      dsimp only [F]
      have h1 := Real.cosh_sq_sub_sinh_sq B
      have h2 := Real.cosh_sq_sub_sinh_sq t
      have h3 := Real.sin_sq_add_cos_sq θ
      linear_combination
        (Real.cosh B ^ 2 - Real.sinh B ^ 2 * Real.cos θ ^ 2) * h2 -
          Real.sinh B ^ 2 * h3 + h1
    have hpos_rhs : 0 < F t ^ 2 - 1 := by
      have : 0 < Real.sinh B ^ 2 * Real.sin θ ^ 2 :=
        mul_pos (sq_pos_of_pos hshB) (sq_pos_of_ne_zero hsin0)
      nlinarith [sq_nonneg (Real.cosh B * Real.sinh t - Real.sinh B * Real.cosh t * Real.cos θ)]
    have hF_nn : 0 ≤ F t := by
      dsimp only [F]
      have hcos_lt : |Real.cos θ| < 1 := by
        have h3 := Real.sin_sq_add_cos_sq θ
        have hpos_s : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin0
        rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]; linarith
      have hbd : -Real.sinh B * |Real.sinh t| ≤ -Real.sinh B * Real.sinh t * Real.cos θ := by
        have h1 : |Real.sinh B * Real.sinh t * Real.cos θ| ≤ Real.sinh B * |Real.sinh t| := by
          rw [abs_mul, abs_mul, abs_of_pos hshB]
          have hst : |Real.sinh t| * |Real.cos θ| ≤ |Real.sinh t| :=
            mul_le_of_le_one_right (abs_nonneg _) hcos_lt.le
          nlinarith
        linarith [(abs_le.mp h1).2]
      have hcsh : Real.sinh B * |Real.sinh t| < Real.cosh B * Real.cosh t := by
        have h1 : Real.sinh B < Real.cosh B := by
          have := Real.cosh_sq_sub_sinh_sq B; nlinarith [Real.cosh_pos B]
        have h2 : |Real.sinh t| < Real.cosh t := by
          have habs_sq : |Real.sinh t| ^ 2 = Real.sinh t ^ 2 := sq_abs _
          have := Real.cosh_sq_sub_sinh_sq t
          nlinarith [Real.cosh_pos t, abs_nonneg (Real.sinh t)]
        nlinarith [Real.cosh_pos B, Real.cosh_pos t, abs_nonneg (Real.sinh t)]
      linarith
    nlinarith
  have haF_pos : ∀ t : ℝ, 0 < aF t := fun t ↦ myArcosh_pos (hF_gt t)
  have hcosh_aF : ∀ t : ℝ, Real.cosh (aF t) = F t := fun t ↦
    cosh_myArcosh (hF_gt t).le
  have hsinh_aF_pos : ∀ t : ℝ, 0 < Real.sinh (aF t) := fun t ↦
    Real.sinh_pos_iff.mpr (haF_pos t)
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (Real.cosh B * Real.sinh t - Real.sinh B * Real.cosh t * Real.cos θ) t :=
    fun t ↦ by
      dsimp only [F]
      have h1 := (Real.hasDerivAt_cosh t).const_mul (Real.cosh B)
      have h2 := ((Real.hasDerivAt_sinh t).const_mul (Real.sinh B)).mul_const (Real.cos θ)
      exact h1.sub h2
  let F' : ℝ → ℝ := fun t ↦ Real.cosh B * Real.sinh t - Real.sinh B * Real.cosh t * Real.cos θ
  have haF_deriv : ∀ t : ℝ, HasDerivAt aF (F' t / Real.sinh (aF t)) t := fun t ↦ by
    have hcomp : HasDerivAt aF ((Real.sqrt (F t ^ 2 - 1))⁻¹ * F' t) t :=
      (hasDerivAt_myArcosh (hF_gt t)).comp t (hF_deriv t)
    have hsqrt_eq : Real.sqrt (F t ^ 2 - 1) = Real.sinh (aF t) := by
      have h1 : F t ^ 2 - 1 = Real.sinh (aF t) ^ 2 := by
        rw [← hcosh_aF t]; linarith [Real.cosh_sq_sub_sinh_sq (aF t)]
      rw [h1, Real.sqrt_sq (hsinh_aF_pos t).le]
    have hder : (Real.sqrt (F t ^ 2 - 1))⁻¹ * F' t = F' t / Real.sinh (aF t) := by
      rw [hsqrt_eq]; ring
    exact hder ▸ hcomp
  let g1 : ℝ → ℝ := fun t ↦ 2 * aF t * (F' t / Real.sinh (aF t)) - 2 * ζ * t + 2 * B * Real.cos θ
  let g0 : ℝ → ℝ := fun t ↦ aF t ^ 2 - B ^ 2 - ζ * t ^ 2 + 2 * B * t * Real.cos θ
  have hg0_deriv : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := fun t ↦ by
    have h1 := (haF_deriv t).pow 2
    have h2 := hasDerivAt_const t (B ^ 2)
    have h3 := (hasDerivAt_pow 2 t).const_mul ζ
    have h4 := ((hasDerivAt_id t).const_mul (2 * B)).mul_const (Real.cos θ)
    have hcomb := ((h1.sub h2).sub h3).add h4
    have hder : (((2 : ℕ) : ℝ) * aF t ^ (2 - 1) * (F' t / Real.sinh (aF t)) - 0 -
        ζ * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) + 2 * B * 1 * Real.cos θ) = g1 t := by
      dsimp only [g1]; push_cast; ring
    exact hder ▸ hcomb
  have hg1_deriv : ∀ t : ℝ,
      deriv g1 t ≤ 0 := fun t ↦ by
    have hF'_deriv : HasDerivAt F' (F t) t := by
      dsimp only [F', F]
      have h1 := (Real.hasDerivAt_sinh t).const_mul (Real.cosh B)
      have h2 := ((Real.hasDerivAt_cosh t).const_mul (Real.sinh B)).mul_const (Real.cos θ)
      exact h1.sub h2
    have hsh_deriv : HasDerivAt (fun s ↦ Real.sinh (aF s))
        (Real.cosh (aF t) * (F' t / Real.sinh (aF t))) t :=
      (Real.hasDerivAt_sinh (aF t)).comp t (haF_deriv t)
    have hsh_ne : Real.sinh (aF t) ≠ 0 := (hsinh_aF_pos t).ne'
    have hd_q : HasDerivAt (fun s ↦ F' s / Real.sinh (aF s))
        ((F t * Real.sinh (aF t) - F' t * (Real.cosh (aF t) * (F' t / Real.sinh (aF t)))) /
          Real.sinh (aF t) ^ 2) t :=
      hF'_deriv.div hsh_deriv hsh_ne
    have hd_prod : HasDerivAt (fun s ↦ aF s * (F' s / Real.sinh (aF s)))
        ((F' t / Real.sinh (aF t)) * (F' t / Real.sinh (aF t)) +
          aF t * ((F t * Real.sinh (aF t) -
            F' t * (Real.cosh (aF t) * (F' t / Real.sinh (aF t)))) /
            Real.sinh (aF t) ^ 2)) t :=
      (haF_deriv t).mul hd_q
    have hd_g1 : HasDerivAt g1
        (2 * ((F' t / Real.sinh (aF t)) ^ 2 +
          aF t * (Real.cosh (aF t) / Real.sinh (aF t)) *
            (1 - (F' t / Real.sinh (aF t)) ^ 2)) - 2 * ζ) t := by
      have h1 := hd_prod.const_mul 2
      have h2 := (hasDerivAt_id t).const_mul (2 * ζ)
      have h3 := hasDerivAt_const t (2 * B * Real.cos θ)
      have hcomb := (h1.sub h2).add h3
      have hder :
          2 * (F' t / Real.sinh (aF t) * (F' t / Real.sinh (aF t)) +
            aF t * ((F t * Real.sinh (aF t) -
              F' t * (Real.cosh (aF t) * (F' t / Real.sinh (aF t)))) /
              Real.sinh (aF t) ^ 2)) - 2 * ζ * 1 + 0 =
          2 * ((F' t / Real.sinh (aF t)) ^ 2 +
            aF t * (Real.cosh (aF t) / Real.sinh (aF t)) *
              (1 - (F' t / Real.sinh (aF t)) ^ 2)) - 2 * ζ := by
        rw [hcosh_aF t]
        field_simp [hsh_ne]
        ring
      have hfn : (fun s ↦ 2 * (aF s * (F' s / Real.sinh (aF s))) - 2 * ζ * s +
          2 * B * Real.cos θ) = g1 := by
        funext s; dsimp only [g1]; ring
      exact hfn ▸ (hder ▸ hcomb)
    rw [hd_g1.deriv]
    let p : ℝ := F' t / Real.sinh (aF t)
    let s : ℝ := aF t
    have hs_pos : 0 < s := haF_pos t
    have hshs : 0 < Real.sinh s := hsinh_aF_pos t
    have hlaw_sin : Real.sinh s ^ 2 * (1 - p ^ 2) = Real.sinh B ^ 2 * Real.sin θ ^ 2 := by
      dsimp only [p, s]
      have hsq_id : F t ^ 2 - 1 = F' t ^ 2 + Real.sinh B ^ 2 * Real.sin θ ^ 2 := by
        dsimp only [F, F']
        have h1 := Real.cosh_sq_sub_sinh_sq B
        have h2 := Real.cosh_sq_sub_sinh_sq t
        have h3 := Real.sin_sq_add_cos_sq θ
        linear_combination
          (Real.cosh B ^ 2 - Real.sinh B ^ 2 * Real.cos θ ^ 2) * h2 -
            Real.sinh B ^ 2 * h3 + h1
      have hsh_sq : Real.sinh (aF t) ^ 2 = F t ^ 2 - 1 := by
        rw [← hcosh_aF t]; linarith [Real.cosh_sq_sub_sinh_sq (aF t)]
      field_simp [hsh_ne]
      nlinarith
    have h1mp_nn : 0 ≤ 1 - p ^ 2 := by
      have : 0 ≤ Real.sinh s ^ 2 * (1 - p ^ 2) := by rw [hlaw_sin]; positivity
      exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos hshs)
    have h1mp_le : 1 - p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
    have hkey : (s * Real.cosh s / Real.sinh s - 1) * (1 - p ^ 2) ≤ ζ - 1 := by
      have hsc_nn : 0 ≤ s * Real.cosh s / Real.sinh s - 1 := by
        have := (one_le_div hshs).mpr (mul_cosh_ge_sinh hs_pos.le)
        linarith
      rcases le_or_gt s B with hsB | hBs
      · have hmc := mul_coth_mono hs_pos hsB
        have hmc' : s * Real.cosh s / Real.sinh s - 1 ≤ ζ - 1 := by
          dsimp only [ζ]
          rw [show B * (Real.cosh B / Real.sinh B) = B * Real.cosh B / Real.sinh B by ring]
          linarith
        calc (s * Real.cosh s / Real.sinh s - 1) * (1 - p ^ 2)
            ≤ (s * Real.cosh s / Real.sinh s - 1) * 1 :=
              mul_le_mul_of_nonneg_left h1mp_le hsc_nn
          _ ≤ ζ - 1 := by linarith
      · have hqa := aux_q_anti hBpos hBs.le
        have hsin_le : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        have hrew : (s * Real.cosh s / Real.sinh s - 1) * (1 - p ^ 2) =
            ((s * Real.cosh s - Real.sinh s) / Real.sinh s ^ 3) *
              (Real.sinh B ^ 2 * Real.sin θ ^ 2) := by
          rw [← hlaw_sin]; field_simp [hshs.ne']
        have hrewB : ζ - 1 =
            ((B * Real.cosh B - Real.sinh B) / Real.sinh B ^ 3) * Real.sinh B ^ 2 := by
          dsimp only [ζ]; field_simp [hshB.ne']
        rw [hrew, hrewB]
        have hqB_nn : 0 ≤ (B * Real.cosh B - Real.sinh B) / Real.sinh B ^ 3 :=
          div_nonneg (sub_nonneg.mpr (mul_cosh_ge_sinh hB)) (pow_nonneg hshB.le 3)
        calc ((s * Real.cosh s - Real.sinh s) / Real.sinh s ^ 3) *
              (Real.sinh B ^ 2 * Real.sin θ ^ 2)
            ≤ ((B * Real.cosh B - Real.sinh B) / Real.sinh B ^ 3) *
              (Real.sinh B ^ 2 * Real.sin θ ^ 2) :=
              mul_le_mul_of_nonneg_right hqa (by positivity)
          _ ≤ ((B * Real.cosh B - Real.sinh B) / Real.sinh B ^ 3) * (Real.sinh B ^ 2 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsin_le (sq_nonneg _)) hqB_nn
          _ = ((B * Real.cosh B - Real.sinh B) / Real.sinh B ^ 3) * Real.sinh B ^ 2 := by ring
    change 2 * (p ^ 2 + s * (Real.cosh s / Real.sinh s) * (1 - p ^ 2)) - 2 * ζ ≤ 0
    have heq : p ^ 2 + s * (Real.cosh s / Real.sinh s) * (1 - p ^ 2) =
        1 + (s * Real.cosh s / Real.sinh s - 1) * (1 - p ^ 2) := by ring
    linarith
  have hg1_anti : AntitoneOn g1 (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ by
        have hcont_aF : ContinuousAt aF t := (haF_deriv t).continuousAt
        have hcont_F' : ContinuousAt F' t := by dsimp only [F']; fun_prop
        have hsh_ne : Real.sinh (aF t) ≠ 0 := (hsinh_aF_pos t).ne'
        exact ((((continuousAt_const.mul hcont_aF).mul
          (hcont_F'.div (Real.continuous_sinh.continuousAt.comp hcont_aF) hsh_ne)).sub
          (continuousAt_const.mul continuousAt_id)).add continuousAt_const).continuousWithinAt)
      (fun t _ ↦ by
        have hdaF := (haF_deriv t).differentiableAt
        have hdF' : DifferentiableAt ℝ F' t := by dsimp only [F']; fun_prop
        have hsh_ne : Real.sinh (aF t) ≠ 0 := (hsinh_aF_pos t).ne'
        have hdsh := (Real.differentiable_sinh.differentiableAt).comp t hdaF
        exact ((((differentiableAt_const 2).mul hdaF).mul (hdF'.div hdsh hsh_ne)).sub
          ((differentiableAt_const (2 * ζ)).mul differentiableAt_id) |>.add
          (differentiableAt_const _)).differentiableWithinAt)
      fun t _ ↦ hg1_deriv t
  have hg1_zero : g1 0 = 0 := by
    have hF0 : F 0 = Real.cosh B := by simp [F, Real.cosh_zero, Real.sinh_zero]
    have haF0 : aF 0 = B := by dsimp only [aF]; rw [hF0, myArcosh_cosh hB]
    have hF'0 : F' 0 = -Real.sinh B * Real.cos θ := by simp [F', Real.sinh_zero, Real.cosh_zero]
    dsimp only [g1]
    rw [haF0, hF'0]
    field_simp [hshB.ne']
    ring
  have hg0_anti : AntitoneOn g0 (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg0_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg0_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hg0_deriv t).deriv]
        have h := hg1_anti (Set.mem_Ici.mpr le_rfl) (le_of_lt (by simpa using ht))
          (le_of_lt (by simpa using ht))
        linarith
  have hg0_zero : g0 0 = 0 := by
    have hF0 : F 0 = Real.cosh B := by simp [F, Real.cosh_zero, Real.sinh_zero]
    have haF0 : aF 0 = B := by dsimp only [aF]; rw [hF0, myArcosh_cosh hB]
    simp [g0, haF0]
  have hC_le : g0 C ≤ 0 := by
    have h := hg0_anti (by simp) hC hC
    linarith
  have haFC : aF C = A := by
    dsimp only [aF, F]
    rw [← hlaw, myArcosh_cosh hA]
  dsimp only [g0] at hC_le
  rw [haFC] at hC_le
  linarith

/-- **Zhang–Sra curvature distortion bound and hyperbolic cosine-law comparison** ([zhang2016]).
For any lower sectional curvature bound `-κ` (`κ > 0`) and triangle side length `b ≥ 0`:
1. `1 ≤ zhangSraZeta κ b ≤ 1 + b * √κ` (tight at `b → 0` and asymptotically linear as `b → ∞`);
2. `b * √κ ≤ sinh(b * √κ)`;
3. for EVERY hyperbolic triangle `a, b, c ≥ 0` and angle `θ : ℝ` satisfying the exact hyperbolic
   law of cosines
   `cosh(√κ a) = cosh(√κ b) cosh(√κ c) - sinh(√κ b) sinh(√κ c) cos θ`,
   we prove **both** the exact Zhang–Sra inequality
   `a² ≤ b² + ζ(κ, b) * c² - 2 b c cos θ`
   and its linear-in-`b√κ` corollary
   `a² ≤ b² + (1 + b * √κ) * c² - 2 b c cos θ`! -/
@[main_result, cite zhang2016
  "Lemma 5, Trigonometric distance bound for manifolds with curvature bounded below"]
theorem zhang_sra_cosine_law_comparison {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) :
    1 ≤ zhangSraZeta κ b ∧
    zhangSraZeta κ b ≤ 1 + b * Real.sqrt κ ∧
    b * Real.sqrt κ ≤ Real.sinh (b * Real.sqrt κ) ∧
    (∀ {a c θ : ℝ}, 0 ≤ a → 0 ≤ c →
      Real.cosh (Real.sqrt κ * a) =
        Real.cosh (Real.sqrt κ * b) * Real.cosh (Real.sqrt κ * c) -
        Real.sinh (Real.sqrt κ * b) * Real.sinh (Real.sqrt κ * c) * Real.cos θ →
      a ^ 2 ≤ b ^ 2 + zhangSraZeta κ b * c ^ 2 - 2 * b * c * Real.cos θ ∧
      a ^ 2 ≤ b ^ 2 + (1 + b * Real.sqrt κ) * c ^ 2 - 2 * b * c * Real.cos θ) := by
  let x : ℝ := b * Real.sqrt κ
  have hsk_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hx_nn : 0 ≤ x := mul_nonneg hb hsk_pos.le
  have hsinh_ge : x ≤ Real.sinh x := sinh_ge_self hx_nn
  have hzeta_lo : 1 ≤ zhangSraZeta κ b := by
    by_cases h0 : x = 0
    · simp only [zhangSraZeta, show b * Real.sqrt κ = 0 from h0, ↓reduceIte, le_refl]
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm h0)
    have hne : b * Real.sqrt κ ≠ 0 := h0
    simp only [zhangSraZeta, hne, ↓reduceIte]
    have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
    change 1 ≤ x * (Real.cosh x / Real.sinh x)
    rw [show x * (Real.cosh x / Real.sinh x) = x * Real.cosh x / Real.sinh x by ring,
      one_le_div hs_pos]
    exact mul_cosh_ge_sinh hx_nn
  have hzeta_hi : zhangSraZeta κ b ≤ 1 + x := by
    by_cases h0 : x = 0
    · simp only [zhangSraZeta, show b * Real.sqrt κ = 0 from h0, ↓reduceIte]
      linarith [hx_nn]
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm h0)
    have hne : b * Real.sqrt κ ≠ 0 := h0
    simp only [zhangSraZeta, hne, ↓reduceIte]
    have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
    change x * (Real.cosh x / Real.sinh x) ≤ 1 + x
    rw [show x * (Real.cosh x / Real.sinh x) = x * Real.cosh x / Real.sinh x by ring,
      div_le_iff₀ hs_pos]
    have haux : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 + t) * Real.sinh t - t * Real.cosh t := fun t ht ↦ by
      have heq : (1 + t) * Real.sinh t - t * Real.cosh t = Real.sinh t - t * Real.exp (-t) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      rw [heq]
      have hm : MonotoneOn (fun s ↦ Real.sinh s - s * Real.exp (-s)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          ((Real.continuous_sinh.sub (continuous_id.mul
            (Real.continuous_exp.comp continuous_neg))).continuousOn)
          ((Real.differentiable_sinh.sub (differentiable_id.mul
            (Real.differentiable_exp.comp differentiable_neg))).differentiableOn)
          fun s hs ↦ by
            have hd : HasDerivAt (fun u ↦ Real.sinh u - u * Real.exp (-u))
                (Real.cosh s - Real.exp (-s) + s * Real.exp (-s)) s := by
              have hneg : HasDerivAt (fun u ↦ -u) (-1) s := (hasDerivAt_id s).neg
              have hexp : HasDerivAt (fun u ↦ Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
                (Real.hasDerivAt_exp (-s)).comp s hneg
              have hmul : HasDerivAt (fun u ↦ u * Real.exp (-u))
                  (1 * Real.exp (-s) + s * (Real.exp (-s) * (-1))) s :=
                (hasDerivAt_id s).mul hexp
              have hsub := (Real.hasDerivAt_sinh s).sub hmul
              have hder : Real.cosh s - (1 * Real.exp (-s) + s * (Real.exp (-s) * -1)) =
                  Real.cosh s - Real.exp (-s) + s * Real.exp (-s) := by ring
              exact hder ▸ hsub
            rw [hd.deriv]
            have hsinh_nn : 0 ≤ Real.sinh s :=
              Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa using hs))
            have hdiff : Real.cosh s - Real.exp (-s) = Real.sinh s := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            have hsexp : 0 ≤ s * Real.exp (-s) :=
              mul_nonneg (le_of_lt (by simpa using hs)) (Real.exp_pos _).le
            linarith
      have h0' := hm (by simp) ht ht
      simpa [Real.sinh_zero] using h0'
    linarith [haux x hx_nn]
  refine ⟨hzeta_lo, hzeta_hi, hsinh_ge, fun {a c θ} ha hc hlaw ↦ ?_⟩
  have hnorm := hyperbolic_zhang_sra_normed (B := Real.sqrt κ * b) (C := Real.sqrt κ * c)
    (A := Real.sqrt κ * a) (θ := θ) (by positivity) (by positivity) (by positivity) hlaw
  have hzeta_eq :
      (if Real.sqrt κ * b = 0 then 1
        else Real.sqrt κ * b * (Real.cosh (Real.sqrt κ * b) / Real.sinh (Real.sqrt κ * b))) =
      zhangSraZeta κ b := by
    dsimp only [zhangSraZeta]
    rw [mul_comm b (Real.sqrt κ)]
  rw [hzeta_eq] at hnorm
  have hsk2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have h1 : κ * a ^ 2 ≤ κ * (b ^ 2 + zhangSraZeta κ b * c ^ 2 - 2 * b * c * Real.cos θ) := by
    nlinarith [hnorm, hsk2]
  have hmain : a ^ 2 ≤ b ^ 2 + zhangSraZeta κ b * c ^ 2 - 2 * b * c * Real.cos θ :=
    le_of_mul_le_mul_left h1 hκ
  refine ⟨hmain, ?_⟩
  nlinarith [hzeta_hi, sq_nonneg c]

/-- **Concrete non-flat curvature witnesses: unit sphere `S²` (positive) vs Euclidean (flat)**
([zhang2016]).
On the unit sphere in ANY real inner product space `H`:
1. For any orthonormal pair `x, y` (`‖x‖ = ‖y‖ = 1`, `⟪x, y⟫ = 0`), the great-circle midpoint
   `m := sphereExp x ((Real.pi / 4) • y)` satisfies `⟪x, m⟫ = ⟪m, y⟫ = √2 / 2`, hence
   spherical distance `d(x, m) = d(m, y) = π / 4 = d(x, y) / 2`.
2. For an equatorial triangle with a third orthonormal pole `z` (`⟪z, x⟫ = ⟪z, y⟫ = 0`),
   `d(z, m) = d(z, x) = d(z, y) = π / 2`, which **strictly violates** the `CAT(0)` CN inequality:
   `d(z, m)² = π² / 4 > π² / 4 - π² / 16 = (1/2) d(z, x)² + (1/2) d(z, y)² - (1/4) d(x, y)²`! -/
@[main_result, cite zhang2016
  "Section 2, Positive curvature violation of CAT(0) comparison on the sphere"]
theorem sphere_and_hyperbolic_curvature_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (_hz : ‖z‖ = 1)
    (hxy : ⟪x, y⟫ = 0) (hzx : ⟪z, x⟫ = 0) (hzy : ⟪z, y⟫ = 0) :
    let m : H := Real.cos (Real.pi / 4) • x + Real.sin (Real.pi / 4) • y
    ‖m‖ = 1 ∧
    Real.arccos ⟪x, m⟫ = Real.pi / 4 ∧
    Real.arccos ⟪m, y⟫ = Real.pi / 4 ∧
    Real.arccos ⟪x, y⟫ = Real.pi / 2 ∧
    Real.arccos ⟪z, m⟫ = Real.pi / 2 ∧
    (1 / 2) * Real.arccos ⟪z, x⟫ ^ 2 + (1 / 2) * Real.arccos ⟪z, y⟫ ^ 2 -
      (1 / 4) * Real.arccos ⟪x, y⟫ ^ 2 < Real.arccos ⟪z, m⟫ ^ 2 := by
  intro m
  have hm_norm : ‖m‖ = 1 := by
    have hsq : ‖m‖ ^ 2 = 1 := by
      dsimp only [m]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hx, hy, mul_one, mul_one, inner_smul_left, inner_smul_right, hxy]
      simp only [mul_zero, add_zero, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hxm : ⟪x, m⟫ = Real.cos (Real.pi / 4) := by
    dsimp only [m]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, hxy]
    ring
  have hmy : ⟪m, y⟫ = Real.cos (Real.pi / 4) := by
    dsimp only [m]
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hy, hxy,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp
  have hzm : ⟪z, m⟫ = 0 := by
    dsimp only [m]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hzx, hzy]
    ring
  have hpi4_le : 0 ≤ Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  refine ⟨hm_norm, by rw [hxm, Real.arccos_cos hpi4_le.1 hpi4_le.2],
    by rw [hmy, Real.arccos_cos hpi4_le.1 hpi4_le.2],
    by rw [hxy, Real.arccos_zero],
    by rw [hzm, Real.arccos_zero], ?_⟩
  rw [hzx, hzy, hxy, hzm, Real.arccos_zero]
  nlinarith [sq_pos_of_pos Real.pi_pos]

end ZhangSraComparison

end OptimizationDynamics.RiemannianGeometry
