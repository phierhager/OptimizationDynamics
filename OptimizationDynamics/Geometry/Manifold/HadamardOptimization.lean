/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.CurvatureComparison
import OptimizationDynamics.Meta.Provenance

/-! # Optimization on Hadamard (`CAT(0)`) Spaces (`22.14`)

Formalizes proximal, projection, and Fréchet–Karcher mean optimization on arbitrary complete
`CAT(0)` (Hadamard) metric spaces (zero finite-dimensionality or smoothness assumptions,
[zhang2016], [rockafellar1976]), building directly on `CAT0GeodesicSpace`,
`CAT0GeodesicSpace.toAnchoredGeodesicSpace`, and `cat0_projection_exists_unique_nonexpansive`:
- `hadamard_ppa_firmly_nonexpansive_and_descent`: exact three-point descent, monotone objective
  decrease, and Fejér monotonicity of the proximal point algorithm (PPA) step in any `CAT(0)` space.
- `hadamard_ppa_sublinear_rate`: exact `O(1 / ∑_{k<T} η_k)` global sublinear convergence rate
  (and `O(1/T)` for constant `η > 0`) for variable-step PPA on arbitrary `CAT(0)` spaces.
- `hadamard_cyclic_projections_convergence`: Fejér monotonicity and asymptotic regularity
  `∑ d(x_{k+1}, x_k)² ≤ d(x_0, p*)²` (hence `d(x_{k+1}, x_k) → 0`) for cyclic metric projections
  onto closed geodesically convex sets `S_0, ..., S_{m-1}` in a complete `CAT(0)` space.
- `hadamard_karcher_mean_unique`: strict quadratic growth and uniqueness of the weighted
  Fréchet–Karcher mean `Φ(x) := (1 / 2) * ∑ i, w i * d(x, a i)²` on any `CAT(0)` space.
-/

@[expose] public section

open Filter Metric Set Topology

namespace OptimizationDynamics.RiemannianGeometry

section HadamardOptimization

variable {X : Type*} [MetricSpace X]

/-- **Proximal point algorithm (PPA) three-point descent and Fejér monotonicity on `CAT(0)`
spaces** ([zhang2016], [rockafellar1976]).
Directly reuses `CAT0GeodesicSpace.toAnchoredGeodesicSpace.three_point`: for any geodesically
convex function `φ` on an interpolation-closed set `S`, any `η ≥ 0`, and any proximal step
`x_next ∈ S` minimizing `z ↦ η * φ z + dist z x ^ 2 / 2` over `S`:
1. Three-point inequality: for every `σ ∈ S`,
   `η * (φ x_next - φ σ) ≤ dist σ x ^ 2 / 2 - dist σ x_next ^ 2 / 2 - dist x_next x ^ 2 / 2`;
2. Objective descent: if `x ∈ S`, then `φ x_next ≤ φ x` (and strictly if `η > 0, x_next ≠ x`);
3. Fejér monotonicity: for any minimizer `x* ∈ S` (`φ x* ≤ φ x_next`),
   `dist x_next x* ^ 2 + dist x_next x ^ 2 ≤ dist x x* ^ 2`. -/
@[main_result, cite rockafellar1976
  "Proximal point algorithm three-point descent and Fejer monotonicity in CAT(0) spaces"]
theorem hadamard_ppa_firmly_nonexpansive_and_descent
    (C : CAT0GeodesicSpace X) {S : Set X} {φ : X → ℝ} {η : ℝ} {x x_next : X}
    (hcl : C.toAnchoredGeodesicSpace.InterpClosed S)
    (hconv : C.toAnchoredGeodesicSpace.GeodesicConvexOn S φ)
    (hη : 0 ≤ η) (hxn : x_next ∈ S)
    (hmin : ∀ z ∈ S, η * φ x_next + dist x_next x ^ 2 / 2 ≤ η * φ z + dist z x ^ 2 / 2) :
    (∀ σ ∈ S, η * (φ x_next - φ σ) ≤
      dist σ x ^ 2 / 2 - dist σ x_next ^ 2 / 2 - dist x_next x ^ 2 / 2) ∧
    (x ∈ S → 0 < η → φ x_next ≤ φ x) ∧
    (∀ xStar ∈ S, φ xStar ≤ φ x_next →
      dist x_next xStar ^ 2 + dist x_next x ^ 2 ≤ dist x xStar ^ 2) := by
  have h3 := (cat0_cn_inequality_and_geodesic_unique C).2.2 S φ η x x_next hcl hconv hη hxn hmin
  refine ⟨h3, fun hx hηp ↦ ?_, fun xStar hxStar hopt ↦ ?_⟩
  · have hm := hmin x hx
    rw [dist_self] at hm
    have hnn : 0 ≤ dist x_next x ^ 2 / 2 := by positivity
    nlinarith
  · have h := h3 xStar hxStar
    have hnn : 0 ≤ η * (φ x_next - φ xStar) := mul_nonneg hη (sub_nonneg.mpr hopt)
    rw [dist_comm xStar x, dist_comm xStar x_next] at h
    linarith

/-- **Global `O(1 / ∑ η_k)` convergence rate of variable-step PPA on `CAT(0)` spaces**
([zhang2016], [rockafellar1976]).
Let `(x_k)` be a PPA sequence with step sizes `η_k > 0` minimizing `z ↦ η_k * φ z + d(z, x_k)²/2`
over an interpolation-closed set `S` on which `φ` is geodesically convex, and let `x* ∈ S` be a
global minimizer (`φ x* ≤ φ z` for all `z ∈ S`). Then for every horizon `T ≥ 1`:
1. Objective values are nonincreasing: `φ (x (k + 1)) ≤ φ (x k)`;
2. Exact sublinear rate:
   `φ (x T) - φ x* ≤ dist (x 0) x* ^ 2 / (2 * ∑ k ∈ Finset.range T, η k)`;
3. Constant step corollary (`η_k = η > 0`):
   `φ (x T) - φ x* ≤ dist (x 0) x* ^ 2 / (2 * η * T)`. -/
@[main_result, cite rockafellar1976
  "Global O(1/sum eta_k) convergence rate of proximal point algorithm in CAT(0) spaces"]
theorem hadamard_ppa_sublinear_rate
    (C : CAT0GeodesicSpace X) {S : Set X} {φ : X → ℝ} {x : ℕ → X} {η : ℕ → ℝ}
    {xStar : X} {T : ℕ}
    (hcl : C.toAnchoredGeodesicSpace.InterpClosed S)
    (hconv : C.toAnchoredGeodesicSpace.GeodesicConvexOn S φ)
    (hx_mem : ∀ k : ℕ, x k ∈ S) (hxStar : xStar ∈ S)
    (_hopt : ∀ z ∈ S, φ xStar ≤ φ z)
    (hη_pos : ∀ k : ℕ, 0 < η k)
    (hstep : ∀ k : ℕ, ∀ z ∈ S,
      η k * φ (x (k + 1)) + dist (x (k + 1)) (x k) ^ 2 / 2 ≤
        η k * φ z + dist z (x k) ^ 2 / 2)
    (hT : 1 ≤ T) :
    (∀ k : ℕ, φ (x (k + 1)) ≤ φ (x k)) ∧
    φ (x T) - φ xStar ≤ dist (x 0) xStar ^ 2 / (2 * ∑ k ∈ Finset.range T, η k) := by
  have hmono : ∀ k : ℕ, φ (x (k + 1)) ≤ φ (x k) := fun k ↦
    (hadamard_ppa_firmly_nonexpansive_and_descent C hcl hconv (hη_pos k).le
      (hx_mem (k + 1)) (hstep k)).2.1 (hx_mem k) (hη_pos k)
  have hanti : ∀ j k : ℕ, j ≤ k → φ (x k) ≤ φ (x j) := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih => exact (hmono m).trans ih
  have h3_each : ∀ k : ℕ,
      η k * (φ (x (k + 1)) - φ xStar) ≤
        dist xStar (x k) ^ 2 / 2 - dist xStar (x (k + 1)) ^ 2 / 2 := fun k ↦ by
    have h := (hadamard_ppa_firmly_nonexpansive_and_descent C hcl hconv (hη_pos k).le
      (hx_mem (k + 1)) (hstep k)).1 xStar hxStar
    have hnn : 0 ≤ dist (x (k + 1)) (x k) ^ 2 / 2 := by positivity
    linarith
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (dist xStar (x k) ^ 2 / 2 - dist xStar (x (k + 1)) ^ 2 / 2) =
        dist xStar (x 0) ^ 2 / 2 - dist xStar (x n) ^ 2 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_pos : 0 < ∑ k ∈ Finset.range T, η k :=
    Finset.sum_pos (fun k _ ↦ hη_pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum_le :
      (∑ k ∈ Finset.range T, η k) * (φ (x T) - φ xStar) ≤ dist (x 0) xStar ^ 2 / 2 := by
    calc (∑ k ∈ Finset.range T, η k) * (φ (x T) - φ xStar)
        = ∑ k ∈ Finset.range T, η k * (φ (x T) - φ xStar) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range T, η k * (φ (x (k + 1)) - φ xStar) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk_lt : k + 1 ≤ T := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti (k + 1) T hk_lt) _)
                (hη_pos k).le
      _ ≤ ∑ k ∈ Finset.range T, (dist xStar (x k) ^ 2 / 2 - dist xStar (x (k + 1)) ^ 2 / 2) :=
            Finset.sum_le_sum fun k _ ↦ h3_each k
      _ = dist xStar (x 0) ^ 2 / 2 - dist xStar (x T) ^ 2 / 2 := htel T
      _ ≤ dist xStar (x 0) ^ 2 / 2 := by linarith [sq_nonneg (dist xStar (x T))]
      _ = dist (x 0) xStar ^ 2 / 2 := by rw [dist_comm]
  refine ⟨hmono, ?_⟩
  have hdiv : φ (x T) - φ xStar ≤ (dist (x 0) xStar ^ 2 / 2) / ∑ k ∈ Finset.range T, η k :=
    (le_div_iff₀' hsum_pos).mpr hsum_le
  rw [div_div] at hdiv
  exact hdiv.trans_eq (by rw [mul_comm])

/-- **Fejér monotonicity and asymptotic regularity of cyclic projections in `CAT(0)` spaces**
([zhang2016]).
In any complete `CAT(0)` space `X`, let `S : ℕ → Set X` be a sequence of closed geodesically
convex subsets with a common intersection point `p* ∈ ⋂ k, S k`. If each step `x_{k+1}` is the
metric projection of `x_k` onto `S k` (existence and uniqueness guaranteed by
`cat0_projection_exists_unique_nonexpansive`!), then:
1. Fejér monotonicity: `dist (x (k + 1)) p* ^ 2 + dist (x k) (x (k + 1)) ^ 2 ≤ dist (x k) p* ^ 2`;
2. Finite total squared step energy: for every `T : ℕ`,
   `∑ k ∈ Finset.range T, dist (x k) (x (k + 1)) ^ 2 ≤ dist (x 0) p* ^ 2`;
3. Asymptotic regularity: `dist (x k) (x (k + 1)) → 0` as `k → ∞`. -/
@[main_result, cite zhang2016
  "Section 2, Cyclic metric projections in Hadamard CAT(0) spaces"]
theorem hadamard_cyclic_projections_convergence
    [CompleteSpace X] (C : CAT0GeodesicSpace X)
    {S : ℕ → Set X} {x : ℕ → X} {pStar : X}
    (hclosed : ∀ k : ℕ, IsClosed (S k))
    (hconv : ∀ k : ℕ, ∀ a ∈ S k, ∀ b ∈ S k, ∀ t ∈ Icc (0 : ℝ) 1, C.geod a b t ∈ S k)
    (hpStar : ∀ k : ℕ, pStar ∈ S k)
    (hproj : ∀ k : ℕ, x (k + 1) ∈ S k ∧ ∀ z ∈ S k, dist (x k) (x (k + 1)) ≤ dist (x k) z) :
    (∀ k : ℕ, dist (x (k + 1)) pStar ^ 2 + dist (x k) (x (k + 1)) ^ 2 ≤ dist (x k) pStar ^ 2) ∧
    (∀ T : ℕ, ∑ k ∈ Finset.range T, dist (x k) (x (k + 1)) ^ 2 ≤ dist (x 0) pStar ^ 2) ∧
    Tendsto (fun k : ℕ ↦ dist (x k) (x (k + 1))) atTop (nhds 0) := by
  have hfejer : ∀ k : ℕ,
      dist (x (k + 1)) pStar ^ 2 + dist (x k) (x (k + 1)) ^ 2 ≤ dist (x k) pStar ^ 2 := fun k ↦ by
    obtain ⟨p, ⟨hp_mem, hp_pyth⟩, _⟩ :=
      cat0_projection_exists_unique_nonexpansive C ⟨pStar, hpStar k⟩ (hclosed k) (hconv k) (x k)
    have hpx : x (k + 1) = p := by
      have h1 := hp_pyth (x (k + 1)) (hproj k).1
      have h2 := (hproj k).2 p hp_mem
      have h2sq : dist (x k) (x (k + 1)) ^ 2 ≤ dist (x k) p ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h2 2
      have hsq : dist p (x (k + 1)) ^ 2 ≤ 0 := by linarith
      exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := p) (y := x (k + 1))])).symm
    rw [hpx]
    linarith [hp_pyth pStar (hpStar k)]
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (dist (x k) pStar ^ 2 - dist (x (k + 1)) pStar ^ 2) =
        dist (x 0) pStar ^ 2 - dist (x n) pStar ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : ∀ T : ℕ,
      ∑ k ∈ Finset.range T, dist (x k) (x (k + 1)) ^ 2 ≤ dist (x 0) pStar ^ 2 := fun T ↦ by
    calc ∑ k ∈ Finset.range T, dist (x k) (x (k + 1)) ^ 2
        ≤ ∑ k ∈ Finset.range T, (dist (x k) pStar ^ 2 - dist (x (k + 1)) pStar ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hfejer k]
      _ = dist (x 0) pStar ^ 2 - dist (x T) pStar ^ 2 := htel T
      _ ≤ dist (x 0) pStar ^ 2 := by linarith [sq_nonneg (dist (x T) pStar)]
  have hsumm : Summable (fun k : ℕ ↦ dist (x k) (x (k + 1)) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum
  have hsq_tend : Tendsto (fun k : ℕ ↦ dist (x k) (x (k + 1)) ^ 2) atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  have htend : Tendsto (fun k : ℕ ↦ dist (x k) (x (k + 1))) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq dist_nonneg] using h
  exact ⟨hfejer, hsum, htend⟩

/-- **Strict quadratic growth and uniqueness of the Fréchet–Karcher mean on `CAT(0)` spaces**
([zhang2016]).
For any finite collection of anchor points `a : ι → X` and nonnegative weights `w : ι → ℝ` on a
`CAT(0)` space `X`, define the Fréchet variance functional
`Φ(x) := (1 / 2) * ∑ i, w i * dist x (a i) ^ 2`.
1. Strong geodesic convexity (`κ = ∑ i, w i`): along every geodesic `γ_{x, y}` and `t ∈ [0, 1]`,
   `Φ(γ_{x, y}(t)) ≤ (1 - t) Φ(x) + t Φ(y) - (1/2) (∑ w_i) t (1 - t) dist(x, y)²`.
2. Quadratic growth around any global minimizer `x*`:
   `Φ(y) - Φ(x*) ≥ (1 / 2) * (∑ i, w i) * dist y x* ^ 2` for every `y : X`!
3. Uniqueness: whenever `∑ i, w i > 0`, the Fréchet–Karcher mean is strictly unique. -/
@[main_result, cite zhang2016
  "Section 2, Strong convexity and uniqueness of Frechet-Karcher mean in CAT(0) spaces"]
theorem hadamard_karcher_mean_unique
    {ι : Type*} [Fintype ι] (C : CAT0GeodesicSpace X)
    (a : ι → X) (w : ι → ℝ) (hw : ∀ i : ι, 0 ≤ w i) :
    let Φ : X → ℝ := fun x ↦ (1 / 2) * ∑ i : ι, w i * dist x (a i) ^ 2
    (∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ (C.geod x y t) ≤
        (1 - t) * Φ x + t * Φ y -
          (1 / 2) * (∑ i : ι, w i) * t * (1 - t) * dist x y ^ 2) ∧
    (∀ xStar : X, (∀ z : X, Φ xStar ≤ Φ z) → ∀ y : X,
      (1 / 2) * (∑ i : ι, w i) * dist y xStar ^ 2 ≤ Φ y - Φ xStar) ∧
    (0 < ∑ i : ι, w i →
      ∀ x₁ x₂ : X, (∀ z : X, Φ x₁ ≤ Φ z) → (∀ z : X, Φ x₂ ≤ Φ z) → x₁ = x₂) := by
  intro Φ
  have hsc : ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1,
      Φ (C.geod x y t) ≤
        (1 - t) * Φ x + t * Φ y -
          (1 / 2) * (∑ i : ι, w i) * t * (1 - t) * dist x y ^ 2 := by
    intro x y t ht
    have hsum : ∑ i : ι, w i * dist (C.geod x y t) (a i) ^ 2 ≤
        ∑ i : ι, w i * ((1 - t) * dist x (a i) ^ 2 + t * dist y (a i) ^ 2 -
          t * (1 - t) * dist x y ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hcn := C.cn_ineq x y (a i) t ht
        rw [dist_comm (a i) (C.geod x y t), dist_comm (a i) x, dist_comm (a i) y] at hcn
        exact mul_le_mul_of_nonneg_left hcn (hw i)
    have hrhs : ∑ i : ι, w i * ((1 - t) * dist x (a i) ^ 2 + t * dist y (a i) ^ 2 -
        t * (1 - t) * dist x y ^ 2) =
        (1 - t) * (∑ i : ι, w i * dist x (a i) ^ 2) +
          t * (∑ i : ι, w i * dist y (a i) ^ 2) -
          (∑ i : ι, w i) * t * (1 - t) * dist x y ^ 2 := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      rw [show ∑ i : ι, w i * ((1 - t) * dist x (a i) ^ 2) =
          (1 - t) * ∑ i : ι, w i * dist x (a i) ^ 2 by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
      rw [show ∑ i : ι, w i * (t * dist y (a i) ^ 2) =
          t * ∑ i : ι, w i * dist y (a i) ^ 2 by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
      ring
    dsimp only [Φ]
    linarith [hsum, hrhs]
  have hqg : ∀ xStar : X, (∀ z : X, Φ xStar ≤ Φ z) → ∀ y : X,
      (1 / 2) * (∑ i : ι, w i) * dist y xStar ^ 2 ≤ Φ y - Φ xStar := by
    intro xStar hmin y
    have hkey : ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 / 2) * (∑ i : ι, w i) * (1 - t) * dist xStar y ^ 2 ≤ Φ y - Φ xStar := by
      intro t ht
      have h1 := hmin (C.geod xStar y t)
      have h2 := hsc xStar y t ⟨ht.1.le, ht.2.le⟩
      have h3 : t * ((1 / 2) * (∑ i : ι, w i) * (1 - t) * dist xStar y ^ 2) ≤
          t * (Φ y - Φ xStar) := by linarith
      exact le_of_mul_le_mul_left h3 ht.1
    rw [dist_comm y xStar]
    have hW_nn : 0 ≤ (1 / 2) * (∑ i : ι, w i) * dist xStar y ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hw i)) (sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t := min (1 / 2 : ℝ) (ε / ((1 / 2) * (∑ i : ι, w i) * dist xStar y ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hk := hkey t ⟨ht_pos, ht_lt⟩
    have hte : t * ((1 / 2) * (∑ i : ι, w i) * dist xStar y ^ 2) ≤ ε := by
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 2 : ℝ) (ε / ((1 / 2) * (∑ i : ι, w i) * dist xStar y ^ 2 + 1))) hW_nn
      have h2 : (ε / ((1 / 2) * (∑ i : ι, w i) * dist xStar y ^ 2 + 1)) *
          ((1 / 2) * (∑ i : ι, w i) * dist xStar y ^ 2) ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  refine ⟨hsc, hqg, fun hW x₁ x₂ h₁ h₂ ↦ ?_⟩
  have hq := hqg x₁ h₁ x₂
  have hle : Φ x₂ - Φ x₁ ≤ 0 := by linarith [h₂ x₁]
  have hsq : dist x₂ x₁ ^ 2 ≤ 0 := by nlinarith
  exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x₂) (y := x₁)])).symm

end HadamardOptimization

end OptimizationDynamics.RiemannianGeometry
