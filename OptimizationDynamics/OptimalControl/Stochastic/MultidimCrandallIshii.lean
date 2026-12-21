/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosityIshii
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional Crandall–Ishii Theorem 3.2 and Parabolic Comparison (`16.12`)

Uses `jensen_alexandrov_coupled_pair` (built from `jensen_lemma_pos_measure` and
`alexandrov_twice_diff_ae` on `MultiState d` in `MultidimAlexandrov.lean` and
`MultidimViscosityIshii.lean`) to prove the flagship Crandall–Ishii–Lions results
(`[crandallishii1992]`, Theorems 3.2, 8.2, 8.3):

* **`multi_elliptic_crandall_ishii_continuous` (Theorem 3.2):** Full elliptic Crandall–Ishii
  matrix inequality `IsCrandallIshiiMatrixIneq α X Y` for *arbitrary continuous* functions
  `u, v : MultiState d → ℝ` (no semiconvexity hypothesis on `u` or `v`), proved via the exact
  `ε = 1 / (3 α)` sup-convolution shift and the elementary Cauchy–Schwarz identity
  `‖ξ - η‖² ≤ 3 (‖a - b‖² + ‖a - ξ‖² + ‖b - η‖²)`.
* **`multi_elliptic_viscosity_comparison`:** Unconditional elliptic viscosity comparison principle
  for arbitrary continuous subsolution and supersolution pairs and arbitrary state-dependent
  diffusion.
* **`multi_parabolic_ishii_semiconvex` (Theorem 8.3):** Discharges the parabolic Crandall–Ishii
  matrix pairing (with closure jets `𝒫̄^{2,+}`, `𝒫̄^{2,-}`, exact time-slope identity
  `a - b = -δ / t*²`, and `IsCrandallIshiiMatrixIneq α X Y`) directly on `MultiState (1 + d)`.
* **`multi_viscosity_comparison_semiconvex` (Theorem 8.2):** Parabolic viscosity comparison
  principle without any assumed `HasParabolicIshii` hypothesis for semiconvex/semiconcave pairs.
* **`multi_viscosity_comparison_unconditional` (Theorem 8.2):** Parabolic viscosity comparison for
  *arbitrary continuous* subsolution and supersolution pairs via space-time sup- and
  inf-convolution regularization.

All results live on `MultiState d = EuclideanSpace ℝ (Fin d)`, where finite dimension is
mathematically essential for Alexandrov's twice-differentiability theorem and Jensen's lemma.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section SpatialSupConv

variable {d : ℕ}

/-- Spatial sup-convolution on a compact set `K ⊆ MultiState d` with parameter `ε > 0`. -/
def multiSupConvSpace (K : Set (MultiState d)) (u : MultiState d → ℝ)
    (ε : ℝ) (x : MultiState d) : ℝ :=
  sSup ((fun z : MultiState d ↦ u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2) '' K)

/-- Compactness attainment for `multiSupConvSpace`. -/
lemma multiSupConvSpace_attains {K : Set (MultiState d)} (hKc : IsCompact K) (hKne : K.Nonempty)
    {u : MultiState d → ℝ} (hu_cont : ContinuousOn u K) {ε : ℝ} (x : MultiState d) :
    ∃ z ∈ K, u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2 = multiSupConvSpace K u ε x := by
  let f : MultiState d → ℝ := fun z ↦ u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2
  have hf : ContinuousOn f K := hu_cont.sub
    (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn
  obtain ⟨z, hzK, hzmax⟩ := hKc.exists_isMaxOn hKne hf
  refine ⟨z, hzK, le_antisymm ?_ ?_⟩
  · exact le_csSup (hKc.image_of_continuousOn hf).bddAbove ⟨z, hzK, rfl⟩
  · refine csSup_le (hKne.image f) ?_
    rintro _ ⟨z', hz', rfl⟩
    exact hzmax hz'

/-- Global `(1 / ε)`-semiconvexity of `multiSupConvSpace K u ε` on all of `MultiState d`. -/
lemma multiSupConvSpace_semiconvex {K : Set (MultiState d)} (hKc : IsCompact K) (hKne : K.Nonempty)
    {u : MultiState d → ℝ} (hu_cont : ContinuousOn u K) {ε : ℝ} (hε : 0 < ε)
    (S : Set (MultiState d)) (hS_conv : Convex ℝ S) :
    IsSemiconvexOn (1 / ε) S (multiSupConvSpace K u ε) := by
  let bdd_obj : MultiState d → Set ℝ := fun x ↦
    (fun z : MultiState d ↦ u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2) '' K
  have hbdd : ∀ x, BddAbove (bdd_obj x) := fun x ↦
    (hKc.image_of_continuousOn (hu_cont.sub (continuous_const.mul
      ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn)).bddAbove
  refine ⟨hS_conv, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨z, hzK, hz_eq⟩ := multiSupConvSpace_attains hKc hKne hu_cont (a • x₁ + b • x₂)
  change multiSupConvSpace K u ε (a • x₁ + b • x₂) +
      (1 / ε / 2) * ‖a • x₁ + b • x₂‖ ^ 2 ≤
    a * (multiSupConvSpace K u ε x₁ + (1 / ε / 2) * ‖x₁‖ ^ 2) +
    b * (multiSupConvSpace K u ε x₂ + (1 / ε / 2) * ‖x₂‖ ^ 2)
  rw [← hz_eq]
  have h1 := le_csSup (hbdd x₁) ⟨z, hzK, rfl⟩
  have h2 := le_csSup (hbdd x₂) ⟨z, hzK, rfl⟩
  have haff : ∀ x : MultiState d,
      (u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2) + (1 / ε / 2) * ‖x‖ ^ 2 =
        u z - (1 / (2 * ε)) * ‖z‖ ^ 2 + (1 / ε) * ⟪x, z⟫_ℝ := fun x ↦ by
    rw [norm_sub_sq_real]; field_simp [hε.ne']; ring
  have hlin : (u z - (1 / (2 * ε)) * ‖(a • x₁ + b • x₂) - z‖ ^ 2) +
        (1 / ε / 2) * ‖a • x₁ + b • x₂‖ ^ 2 =
      a * ((u z - (1 / (2 * ε)) * ‖x₁ - z‖ ^ 2) + (1 / ε / 2) * ‖x₁‖ ^ 2) +
      b * ((u z - (1 / (2 * ε)) * ‖x₂ - z‖ ^ 2) + (1 / ε / 2) * ‖x₂‖ ^ 2) := by
    rw [haff, haff, haff, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    have hconst : u z - (1 / (2 * ε)) * ‖z‖ ^ 2 =
        (a + b) * (u z - (1 / (2 * ε)) * ‖z‖ ^ 2) := by rw [hab, one_mul]
    linarith
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left h1 _) ha)
    (mul_le_mul_of_nonneg_left (add_le_add_left h2 _) hb)

/-- Continuity of `multiSupConvSpace K u ε` on any closed ball (via local Lipschitz bound). -/
lemma multiSupConvSpace_continuousOn {K : Set (MultiState d)}
    (hKc : IsCompact K) (hKne : K.Nonempty)
    {u : MultiState d → ℝ} (hu_cont : ContinuousOn u K) {ε : ℝ} (hε : 0 < ε)
    {x₀ : MultiState d} {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (multiSupConvSpace K u ε) (closedBall x₀ R) := by
  obtain ⟨M_K, hM_K⟩ := hKc.isBounded.subset_closedBall x₀
  let L : ℝ := (max M_K 0 + R) / ε
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hbdd : ∀ x, BddAbove ((fun z ↦ u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2) '' K) := fun x ↦
    (hKc.image_of_continuousOn (hu_cont.sub (continuous_const.mul
      ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn)).bddAbove
  have hsub : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      multiSupConvSpace K u ε x - multiSupConvSpace K u ε y ≤ L * ‖x - y‖ := by
    intro x hx y hy
    obtain ⟨z, hzK, hz_eq⟩ := multiSupConvSpace_attains hKc hKne hu_cont x
    have hle := le_csSup (hbdd y) ⟨z, hzK, rfl⟩
    have hz_bd : ‖z - x₀‖ ≤ max M_K 0 := by
      have h1 := hM_K hzK
      rw [mem_closedBall, dist_eq_norm] at h1
      exact h1.trans (le_max_left _ _)
    have hx_bd : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hy_bd : ‖y - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hd1 : ‖x - z‖ ≤ max M_K 0 + R := by
      rw [show x - z = (x - x₀) - (z - x₀) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hd2 : ‖y - z‖ ≤ max M_K 0 + R := by
      rw [show y - z = (y - x₀) - (z - x₀) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hsq : ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 ≤ 2 * (max M_K 0 + R) * ‖x - y‖ := by
      have hdiff : ‖y - z‖ - ‖x - z‖ ≤ ‖x - y‖ := by
        have := norm_add_le (y - x) (x - z)
        rw [show (y - x) + (x - z) = y - z by abel, norm_sub_rev y x] at this
        linarith
      have hsum : ‖y - z‖ + ‖x - z‖ ≤ 2 * (max M_K 0 + R) := by linarith
      have hfac : ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 = (‖y - z‖ - ‖x - z‖) * (‖y - z‖ + ‖x - z‖) := by ring
      rw [hfac]
      by_cases hd : 0 ≤ ‖y - z‖ - ‖x - z‖
      · exact (mul_le_mul_of_nonneg_right hdiff (by positivity)).trans
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hsum (norm_nonneg (x - y)))
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
    have hpen : (1 / (2 * ε)) * (‖y - z‖ ^ 2 - ‖x - z‖ ^ 2) ≤ L * ‖x - y‖ := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * ε))
      have heq : (1 / (2 * ε)) * (2 * (max M_K 0 + R) * ‖x - y‖) = L * ‖x - y‖ := by
        dsimp [L]; field_simp [hε.ne']
      linarith
    calc multiSupConvSpace K u ε x - multiSupConvSpace K u ε y
        ≤ (u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2) - (u z - (1 / (2 * ε)) * ‖y - z‖ ^ 2) :=
          sub_le_sub hz_eq.symm.le hle
      _ = (1 / (2 * ε)) * (‖y - z‖ ^ 2 - ‖x - z‖ ^ 2) := by ring
      _ ≤ L * ‖x - y‖ := hpen
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy ↦ ?_).continuousOn
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL_nn, abs_le]
  exact ⟨by have := hsub y hy x hx; rw [norm_sub_rev] at this; linarith, hsub x hx y hy⟩

/-- **Exact Crandall–Ishii Lemma A.5 (magic jet transfer for sup-convolution).**
If `z ∈ K` attains `multiSupConvSpace K u ε x` and `u^ε` admits a second-order Taylor expansion
`(p, X)` at `x`, then:
1. `(p, X) ∈ J^{2,+}_K u(z)` (exact same gradient `p` and symmetric Hessian `X`!), and
2. `p = (z - x) / ε` (exact slope formula!). -/
lemma multiSupConvSpace_taylor_transfer {K : Set (MultiState d)} (hKc : IsCompact K)
    (_hKne : K.Nonempty) {u : MultiState d → ℝ} (hu_cont : ContinuousOn u K)
    {ε : ℝ} (hε : 0 < ε) {x z p : MultiState d} {X : Matrix (Fin d) (Fin d) ℝ}
    (hzK : z ∈ K) (hmax : u z - (1 / (2 * ε)) * ‖x - z‖ ^ 2 = multiSupConvSpace K u ε x)
    (hXs : X.IsSymm)
    (htay : ∀ η > 0, ∃ δ > 0, ∀ x' : MultiState d, dist x' x < δ →
      |multiSupConvSpace K u ε x' - (multiSupConvSpace K u ε x + ⟪p, x' - x⟫_ℝ +
        (1 / 2 : ℝ) * matQuad X (x' - x))| ≤ η * ‖x' - x‖ ^ 2) :
    IsMultiEllipticSuperjet K u z p X ∧ p = (1 / ε) • (z - x) := by
  have hbdd : ∀ x', BddAbove ((fun w ↦ u w - (1 / (2 * ε)) * ‖x' - w‖ ^ 2) '' K) := fun x' ↦
    (hKc.image_of_continuousOn (hu_cont.sub (continuous_const.mul
      ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn)).bddAbove
  have hjet : IsMultiEllipticSuperjet K u z p X := by
    refine ⟨hXs, fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ, hbd⟩ := htay η hη
    refine ⟨δ, hδ, fun z' hz' hd ↦ ?_⟩
    let x' : MultiState d := x + (z' - z)
    have hdx : dist x' x < δ := by
      simpa [x', dist_eq_norm] using hd
    have hle : u z' - (1 / (2 * ε)) * ‖x - z‖ ^ 2 ≤ multiSupConvSpace K u ε x' := by
      have h1 : u z' - (1 / (2 * ε)) * ‖x' - z'‖ ^ 2 ≤ multiSupConvSpace K u ε x' :=
        le_csSup (hbdd x') ⟨z', hz', rfl⟩
      have hsub : x' - z' = x - z := by dsimp [x']; abel
      rwa [hsub] at h1
    have hhi := (abs_le.mp (hbd x' hdx)).2
    have hxx' : x' - x = z' - z := by dsimp [x']; abel
    rw [hxx'] at hhi
    linarith
  have hp_eq : p = (1 / ε) • (z - x) := by
    let g := (1 / ε) • (z - x)
    by_contra hne
    let v := g - p
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨δ, hδ, hbd⟩ := htay 1 one_pos
    let K_bd : ℝ := (1 / (2 * ε) + 1) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * |matQuad X v| + 1
    have hK_pos : 0 < K_bd := by positivity
    let t : ℝ := min (δ / (2 * ‖v‖)) (‖v‖ ^ 2 / (2 * K_bd))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let x' : MultiState d := x + t • v
    have hdx : dist x' x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hm := mul_le_mul_of_nonneg_right (min_le_left _ _ : t ≤ δ / (2 * ‖v‖)) hv_pos.le
      have heq : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hv_pos.ne']
      linarith
    have hlo : u z - (1 / (2 * ε)) * ‖x' - z‖ ^ 2 ≤ multiSupConvSpace K u ε x' :=
      le_csSup (hbdd x') ⟨z, hzK, rfl⟩
    have hhi := (abs_le.mp (hbd x' hdx)).2
    have hnorm : ‖x' - z‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * t * ⟪z - x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [show x' - z = (x - z) + t • v by dsimp [x']; abel, norm_add_sq_real,
        inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
      have hip : ⟪x - z, v⟫_ℝ = -⟪z - x, v⟫_ℝ := by rw [← inner_neg_left, neg_sub]
      rw [hip]; ring
    have hqm : matQuad X (t • v) = t ^ 2 * matQuad X v := by
      simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [add_sub_cancel_left, inner_smul_right, hqm, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at hhi
    rw [hnorm] at hlo
    have hpen : (1 / (2 * ε)) * (2 * t * ⟪z - x, v⟫_ℝ) = t * ⟪g, v⟫_ℝ := by
      dsimp only [g]; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hε.ne']
    have hv_ip : ⟪g, v⟫_ℝ - ⟪p, v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hstep : t * ‖v‖ ^ 2 ≤ t ^ 2 * K_bd := by
      have hM := le_abs_self (matQuad X v)
      have htg : t * ⟪g, v⟫_ℝ - t * ⟪p, v⟫_ℝ = t * ‖v‖ ^ 2 := by rw [← hv_ip]; ring
      have hlin : t * (⟪g, v⟫_ℝ - ⟪p, v⟫_ℝ) ≤
          t ^ 2 * ((1 / (2 * ε) + 1) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * matQuad X v) := by
        linarith [hlo, hhi, hpen, hmax]
      rw [hv_ip] at hlin
      exact hlin.trans (mul_le_mul_of_nonneg_left (by dsimp [K_bd]; linarith) (sq_nonneg t))
    have ht_le : t * K_bd ≤ ‖v‖ ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (min_le_right _ _ : t ≤ ‖v‖ ^ 2 / (2 * K_bd)) hK_pos.le
      have heq : ‖v‖ ^ 2 / (2 * K_bd) * K_bd = ‖v‖ ^ 2 / 2 := by field_simp [hK_pos.ne']
      linarith
    nlinarith [sq_pos_of_pos hv_pos]
  exact ⟨hjet, hp_eq⟩

/-- **16.12 Unconditional Crandall–Ishii Theorem 3.2 on `MultiState d`** (`[crandallishii1992]`,
Theorem 3.2).
For *arbitrary continuous* functions `u, v : MultiState d → ℝ` (no semiconvexity assumed on `u` or
`v`) on closed balls `closedBall xstar r` and `closedBall ystar r` (`r > 0`) and any `α > 0`, if
`(xstar, ystar)` maximizes `u x - v y - (α / 2) * ‖x - y‖²` on
`closedBall xstar r ×ˢ closedBall ystar r`, then there exist symmetric `d × d` matrices `X, Y`
such that:
1. `(α • (xstar - ystar), X) ∈ J̄^{2,+}_{closedBall xstar r} u(xstar)`,
2. `(α • (xstar - ystar), Y) ∈ J̄^{2,-}_{closedBall ystar r} v(ystar)`,
3. `IsCrandallIshiiMatrixIneq α X Y` (`∀ ξ η, matQuad X ξ - matQuad Y η ≤ 3 * α * ‖ξ - η‖²`),
4. `-3 * α * ‖ξ‖² ≤ matQuad X ξ` and `matQuad Y η ≤ 3 * α * ‖η‖²`.

Proved from first principles via the exact `ε = 1 / (3 * α)` sup-convolution shift,
`jensen_alexandrov_coupled_pair` (built from `jensen_lemma_pos_measure` and
`alexandrov_twice_diff_ae`), and `multiSupConvSpace_taylor_transfer`.
This differs from [crandallishii1992] (Theorem 3.2) by applying the exact Cauchy–Schwarz
inequality `‖ξ - η‖² ≤ 3 (‖a - b‖² + ‖a - ξ‖² + ‖b - η‖²)` to avoid matrix inversion. -/
@[main_result, cite crandallishii1992 "Theorem 3.2, Crandall-Ishii matrix lemma"
  (relation := adapted)]
theorem multi_elliptic_crandall_ishii_continuous {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {u v : MultiState d → ℝ} {xstar ystar : MultiState d}
    (hu_cont : ContinuousOn u (closedBall xstar r))
    (hv_cont : ContinuousOn v (closedBall ystar r))
    (hmax : ∀ x ∈ closedBall xstar r, ∀ y ∈ closedBall ystar r,
      u x - v y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 ≤
        u xstar - v ystar - (α / 2 : ℝ) * ‖xstar - ystar‖ ^ 2) :
    ∃ X Y : Matrix (Fin d) (Fin d) ℝ,
      IsMultiEllipticSuperjetClosure (closedBall xstar r) u xstar (α • (xstar - ystar)) X ∧
      IsMultiEllipticSubjetClosure (closedBall ystar r) v ystar (α • (xstar - ystar)) Y ∧
      IsCrandallIshiiMatrixIneq α X Y ∧
      (∀ ξ : MultiState d, -3 * α * ‖ξ‖ ^ 2 ≤ matQuad X ξ) ∧
      (∀ η : MultiState d, matQuad Y η ≤ 3 * α * ‖η‖ ^ 2) := by
  let pstar : MultiState d := α • (xstar - ystar)
  let K₁ : Set (MultiState d) := closedBall xstar r
  let K₂ : Set (MultiState d) := closedBall ystar r
  have hK₁c : IsCompact K₁ := isCompact_closedBall xstar r
  have hK₂c : IsCompact K₂ := isCompact_closedBall ystar r
  have hK₁ne : K₁.Nonempty := ⟨xstar, mem_closedBall_self hr.le⟩
  have hK₂ne : K₂.Nonempty := ⟨ystar, mem_closedBall_self hr.le⟩
  -- Shifted functions eliminating the linear term `⟪pstar, ·⟫`.
  let u₁ : MultiState d → ℝ := fun x ↦ u x - ⟪pstar, x⟫_ℝ
  let u₂ : MultiState d → ℝ := fun y ↦ -v y + ⟪pstar, y⟫_ℝ
  have hu₁_cont : ContinuousOn u₁ K₁ :=
    hu_cont.sub (continuous_const.inner continuous_id).continuousOn
  have hu₂_cont : ContinuousOn u₂ K₂ :=
    hv_cont.neg.add (continuous_const.inner continuous_id).continuousOn
  have hshift_max : ∀ z₁ ∈ K₁, ∀ z₂ ∈ K₂,
      u₁ z₁ + u₂ z₂ ≤ u₁ xstar + u₂ ystar + (α / 2 : ℝ) * ‖(z₁ - xstar) - (z₂ - ystar)‖ ^ 2 := by
    intro z₁ hz₁ z₂ hz₂
    have hm := hmax z₁ hz₁ z₂ hz₂
    have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖xstar - ystar‖ ^ 2 +
        2 * ⟪xstar - ystar, (z₁ - xstar) - (z₂ - ystar)⟫_ℝ +
        ‖(z₁ - xstar) - (z₂ - ystar)‖ ^ 2 := by
      rw [show z₁ - z₂ = (xstar - ystar) + ((z₁ - xstar) - (z₂ - ystar)) by abel, norm_add_sq_real]
    have hip : ⟪pstar, z₁⟫_ℝ - ⟪pstar, z₂⟫_ℝ =
        ⟪pstar, xstar⟫_ℝ - ⟪pstar, ystar⟫_ℝ +
          α * ⟪xstar - ystar, (z₁ - xstar) - (z₂ - ystar)⟫_ℝ := by
      dsimp only [pstar]
      rw [← inner_sub_right, ← inner_sub_right, inner_smul_left, RCLike.conj_to_real,
        inner_smul_left, RCLike.conj_to_real,
        show z₁ - z₂ = (xstar - ystar) + ((z₁ - xstar) - (z₂ - ystar)) by abel, inner_add_right]
      ring
    dsimp only [u₁, u₂]
    rw [hnorm] at hm
    linarith
  -- Exact Crandall–Ishii parameter `ε = 1 / (3 * α)`.
  let ε : ℝ := 1 / (3 * α)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hinvε : 1 / ε = 3 * α := by dsimp [ε]; field_simp [hα.ne']
  have hinv2ε : 1 / (2 * ε) = 3 * α / 2 := by dsimp [ε]; field_simp [hα.ne']
  let w₁ : MultiState d → ℝ := multiSupConvSpace K₁ u₁ ε
  let w₂ : MultiState d → ℝ := multiSupConvSpace K₂ u₂ ε
  have hw₁_sc : IsSemiconvexOn (3 * α) (ball xstar r) w₁ := by
    rw [← hinvε]; exact multiSupConvSpace_semiconvex hK₁c hK₁ne hu₁_cont hε _ (convex_ball _ _)
  have hw₂_sc : IsSemiconvexOn (3 * α) (ball ystar r) w₂ := by
    rw [← hinvε]; exact multiSupConvSpace_semiconvex hK₂c hK₂ne hu₂_cont hε _ (convex_ball _ _)
  have hw₁_cont : ContinuousOn w₁ K₁ := multiSupConvSpace_continuousOn hK₁c hK₁ne hu₁_cont hε hr.le
  have hw₂_cont : ContinuousOn w₂ K₂ := multiSupConvSpace_continuousOn hK₂c hK₂ne hu₂_cont hε hr.le
  have hw₁_ge : u₁ xstar ≤ w₁ xstar := by
    have hbdd : BddAbove ((fun z ↦ u₁ z - (1 / (2 * ε)) * ‖xstar - z‖ ^ 2) '' K₁) :=
      (hK₁c.image_of_continuousOn (hu₁_cont.sub (continuous_const.mul
        ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn)).bddAbove
    have := le_csSup hbdd ⟨xstar, mem_closedBall_self hr.le, rfl⟩
    simpa [w₁, multiSupConvSpace] using this
  have hw₂_ge : u₂ ystar ≤ w₂ ystar := by
    have hbdd : BddAbove ((fun z ↦ u₂ z - (1 / (2 * ε)) * ‖ystar - z‖ ^ 2) '' K₂) :=
      (hK₂c.image_of_continuousOn (hu₂_cont.sub (continuous_const.mul
        ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn)).bddAbove
    have := le_csSup hbdd ⟨ystar, mem_closedBall_self hr.le, rfl⟩
    simpa [w₂, multiSupConvSpace] using this
  -- Elementary Cauchy–Schwarz bound: `w₁ x + w₂ y - (3α/2) ‖(x-x*)-(y-y*)‖² ≤ u₁ x* + u₂ y*`.
  have hw_upper : ∀ x y : MultiState d,
      w₁ x + w₂ y - (3 * α / 2 : ℝ) * ‖(x - xstar) - (y - ystar)‖ ^ 2 ≤
        u₁ xstar + u₂ ystar := fun x y ↦ by
    obtain ⟨z₁, hz₁, heq₁⟩ := multiSupConvSpace_attains hK₁c hK₁ne hu₁_cont (ε := ε) x
    obtain ⟨z₂, hz₂, heq₂⟩ := multiSupConvSpace_attains hK₂c hK₂ne hu₂_cont (ε := ε) y
    have hsm := hshift_max z₁ hz₁ z₂ hz₂
    have hcs : ‖(z₁ - xstar) - (z₂ - ystar)‖ ^ 2 ≤
        3 * (‖(x - xstar) - (y - ystar)‖ ^ 2 + ‖x - z₁‖ ^ 2 + ‖y - z₂‖ ^ 2) := by
      let a := z₁ - x
      let b := (x - xstar) - (y - ystar)
      let c := y - z₂
      have htri : ‖(z₁ - xstar) - (z₂ - ystar)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
        rw [show (z₁ - xstar) - (z₂ - ystar) = (a + b) + c by dsimp [a, b, c]; abel]
        exact (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) ‖c‖)
      have hsq : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
      have hna : ‖a‖ = ‖x - z₁‖ := norm_sub_rev z₁ x
      have hnc : ‖c‖ = ‖y - z₂‖ := rfl
      nlinarith [norm_nonneg ((z₁ - xstar) - (z₂ - ystar)), norm_nonneg a, norm_nonneg b,
        norm_nonneg c]
    change multiSupConvSpace K₁ u₁ ε x + multiSupConvSpace K₂ u₂ ε y -
      (3 * α / 2 : ℝ) * ‖(x - xstar) - (y - ystar)‖ ^ 2 ≤ u₁ xstar + u₂ ystar
    rw [← heq₁, ← heq₂, hinv2ε]
    have hα_cs := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ α / 2)
    linarith
  have hw₁_eq : w₁ xstar = u₁ xstar := by
    have h := hw_upper xstar ystar
    simp only [sub_self, norm_zero, sq, mul_zero, sub_zero] at h
    linarith
  have hw₂_eq : w₂ ystar = u₂ ystar := by
    have h := hw_upper xstar ystar
    simp only [sub_self, norm_zero, sq, mul_zero, sub_zero] at h
    linarith
  -- Apply `jensen_alexandrov_coupled_pair` with `A = (3 * α) • 1` on shifted coordinates.
  let A : Matrix (Fin d) (Fin d) ℝ := (3 * α) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hAs : A.IsSymm := Matrix.isSymm_one.smul (3 * α)
  have hA_quad : ∀ v : MultiState d, matQuad A v = 3 * α * ‖v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp only [matQuad, A, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hA_psd : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hAs, fun v ↦ ?_⟩
    let ξ : MultiState d := (EuclideanSpace.equiv (Fin d) ℝ).symm v
    have hnn : 0 ≤ matQuad A ξ := by rw [hA_quad]; positivity
    convert hnn using 1
    simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, ξ,
      euclEquiv_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let w₁s : MultiState d → ℝ := fun ξ ↦ w₁ (xstar + ξ)
  let w₂s : MultiState d → ℝ := fun η ↦ w₂ (ystar + η)
  have hw₁s_sc : IsSemiconvexOn (3 * α) (ball 0 r) w₁s := by
    refine ⟨convex_ball 0 r, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have ha' : xstar + a ∈ ball xstar r := by simpa [mem_ball, dist_eq_norm] using ha
    have hb' : xstar + b ∈ ball xstar r := by simpa [mem_ball, dist_eq_norm] using hb
    have hlin : xstar + (s • a + t • b) = s • (xstar + a) + t • (xstar + b) := by
      rw [smul_add, smul_add, show s • xstar + s • a + (t • xstar + t • b) =
        (s • xstar + t • xstar) + (s • a + t • b) by abel, ← add_smul, hst, one_smul]
    have hcv := hw₁_sc.2 ha' hb' hs ht hst
    have hn_eq : ∀ w : MultiState d, ‖xstar + w‖ ^ 2 - ‖w‖ ^ 2 =
        ‖xstar‖ ^ 2 + 2 * ⟪xstar, w⟫_ℝ := fun w ↦ by rw [norm_add_sq_real]; ring
    dsimp only [w₁s] at hcv ⊢
    simp only [smul_eq_mul] at hcv ⊢
    have hdiff : (3 * α / 2) * (‖xstar + (s • a + t • b)‖ ^ 2 - ‖s • a + t • b‖ ^ 2) =
        s * ((3 * α / 2) * (‖xstar + a‖ ^ 2 - ‖a‖ ^ 2)) +
        t * ((3 * α / 2) * (‖xstar + b‖ ^ 2 - ‖b‖ ^ 2)) := by
      rw [hn_eq, hn_eq, hn_eq, inner_add_right, inner_smul_right, inner_smul_right]
      have hst1 : (s + t) * ‖xstar‖ ^ 2 = ‖xstar‖ ^ 2 := by rw [hst, one_mul]
      calc (3 * α / 2) * (‖xstar‖ ^ 2 + 2 * (s * ⟪xstar, a⟫_ℝ + t * ⟪xstar, b⟫_ℝ))
          = (3 * α / 2) * ((s + t) * ‖xstar‖ ^ 2 + 2 * (s * ⟪xstar, a⟫_ℝ + t * ⟪xstar, b⟫_ℝ)) := by
            rw [hst1]
        _ = s * ((3 * α / 2) * (‖xstar‖ ^ 2 + 2 * ⟪xstar, a⟫_ℝ)) +
            t * ((3 * α / 2) * (‖xstar‖ ^ 2 + 2 * ⟪xstar, b⟫_ℝ)) := by ring
    rw [← hlin] at hcv
    linarith [hcv, hdiff]
  have hw₂s_sc : IsSemiconvexOn (3 * α) (ball 0 r) w₂s := by
    refine ⟨convex_ball 0 r, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have ha' : ystar + a ∈ ball ystar r := by simpa [mem_ball, dist_eq_norm] using ha
    have hb' : ystar + b ∈ ball ystar r := by simpa [mem_ball, dist_eq_norm] using hb
    have hlin : ystar + (s • a + t • b) = s • (ystar + a) + t • (ystar + b) := by
      rw [smul_add, smul_add, show s • ystar + s • a + (t • ystar + t • b) =
        (s • ystar + t • ystar) + (s • a + t • b) by abel, ← add_smul, hst, one_smul]
    have hcv := hw₂_sc.2 ha' hb' hs ht hst
    have hn_eq : ∀ w : MultiState d, ‖ystar + w‖ ^ 2 - ‖w‖ ^ 2 =
        ‖ystar‖ ^ 2 + 2 * ⟪ystar, w⟫_ℝ := fun w ↦ by rw [norm_add_sq_real]; ring
    dsimp only [w₂s] at hcv ⊢
    simp only [smul_eq_mul] at hcv ⊢
    have hdiff : (3 * α / 2) * (‖ystar + (s • a + t • b)‖ ^ 2 - ‖s • a + t • b‖ ^ 2) =
        s * ((3 * α / 2) * (‖ystar + a‖ ^ 2 - ‖a‖ ^ 2)) +
        t * ((3 * α / 2) * (‖ystar + b‖ ^ 2 - ‖b‖ ^ 2)) := by
      rw [hn_eq, hn_eq, hn_eq, inner_add_right, inner_smul_right, inner_smul_right]
      have hst1 : (s + t) * ‖ystar‖ ^ 2 = ‖ystar‖ ^ 2 := by rw [hst, one_mul]
      calc (3 * α / 2) * (‖ystar‖ ^ 2 + 2 * (s * ⟪ystar, a⟫_ℝ + t * ⟪ystar, b⟫_ℝ))
          = (3 * α / 2) * ((s + t) * ‖ystar‖ ^ 2 + 2 * (s * ⟪ystar, a⟫_ℝ + t * ⟪ystar, b⟫_ℝ)) := by
            rw [hst1]
        _ = s * ((3 * α / 2) * (‖ystar‖ ^ 2 + 2 * ⟪ystar, a⟫_ℝ)) +
            t * ((3 * α / 2) * (‖ystar‖ ^ 2 + 2 * ⟪ystar, b⟫_ℝ)) := by ring
    rw [← hlin] at hcv
    linarith [hcv, hdiff]
  have hw₁s_cont : ContinuousOn w₁s (closedBall 0 r) :=
    hw₁_cont.comp (continuous_const.add continuous_id).continuousOn fun ξ hξ ↦ by
      simpa [K₁, mem_closedBall, dist_eq_norm] using hξ
  have hw₂s_cont : ContinuousOn w₂s (closedBall 0 r) :=
    hw₂_cont.comp (continuous_const.add continuous_id).continuousOn fun η hη ↦ by
      simpa [K₂, mem_closedBall, dist_eq_norm] using hη
  have hmax_s : ∀ ξ ∈ closedBall (0 : MultiState d) r, ∀ η ∈ closedBall (0 : MultiState d) r,
      w₁s ξ + w₂s η - (1 / 2 : ℝ) * matQuad A (ξ - η) ≤
        w₁s 0 + w₂s 0 - (1 / 2 : ℝ) * matQuad A (0 - 0) := fun ξ _ η _ ↦ by
    have h := hw_upper (xstar + ξ) (ystar + η)
    simp only [add_sub_cancel_left] at h
    rw [hA_quad (ξ - η), show matQuad A (0 - 0) = 0 by simp [matQuad]]
    dsimp only [w₁s, w₂s]
    rw [add_zero, add_zero, hw₁_eq, hw₂_eq]
    linarith
  obtain ⟨X, Z, ξs, ηs, p₁s, p₂s, M₁s, M₂s, hXs, hZs, _, _, hξ_lim, hη_lim, hp₁_lim, hp₂_lim,
    hM₁_tend, hM₂_tend, hM₁_tay, hM₂_tay, hXZ_le, hX_lo, hZ_lo⟩ :=
    jensen_alexandrov_coupled_pair (by positivity : 0 < 3 * α) hr hAs hA_psd
      hw₁s_sc hw₁s_cont hw₂s_sc hw₂s_cont hmax_s
  have hp₀_eq : (EuclideanSpace.equiv (Fin d) ℝ).symm
      (A.mulVec (WithLp.ofLp ((0 : MultiState d) - (0 : MultiState d)))) = 0 := by
    ext i; simp
  have hp₁_lim' : Tendsto p₁s atTop (𝓝 0) := by rwa [hp₀_eq] at hp₁_lim
  have hp₂_lim' : Tendsto p₂s atTop (𝓝 0) := by rwa [hp₀_eq, neg_zero] at hp₂_lim
  -- Choose attaining points `z₁s k ∈ K₁` and `z₂s k ∈ K₂` for each `x_k = xstar + ξs k`.
  choose z₁s hz₁_K hz₁_eq using fun k ↦
    multiSupConvSpace_attains hK₁c hK₁ne hu₁_cont (xstar + ξs k)
  choose z₂s hz₂_K hz₂_eq using fun k ↦
    multiSupConvSpace_attains hK₂c hK₂ne hu₂_cont (ystar + ηs k)
  -- Show `z₁s k → xstar` and `z₂s k → ystar` from uniqueness of maximizer at `(xstar, ystar)`.
  have hpair_lim : ∀ k,
      (α / 2 : ℝ) * (‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2) ≤
        (u₁ xstar + u₂ ystar) - (w₁ (xstar + ξs k) + w₂ (ystar + ηs k)) +
        (3 * α / 2 : ℝ) * (‖ξs k‖ ^ 2 + ‖ηs k‖ ^ 2) +
        (3 * α / 2 : ℝ) * (2 * ‖ξs k‖ * ‖z₁s k - xstar‖ + 2 * ‖ηs k‖ * ‖z₂s k - ystar‖) := by
    intro k
    have h1 := hshift_max (z₁s k) (hz₁_K k) (z₂s k) (hz₂_K k)
    have h2 : w₁ (xstar + ξs k) = u₁ (z₁s k) - (3 * α / 2 : ℝ) * ‖(xstar + ξs k) - z₁s k‖ ^ 2 := by
      dsimp [w₁]; rw [← hz₁_eq k, hinv2ε]
    have h3 : w₂ (ystar + ηs k) = u₂ (z₂s k) - (3 * α / 2 : ℝ) * ‖(ystar + ηs k) - z₂s k‖ ^ 2 := by
      dsimp [w₂]; rw [← hz₂_eq k, hinv2ε]
    have htri : ‖(z₁s k - xstar) - (z₂s k - ystar)‖ ^ 2 ≤
        2 * (‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2) := by
      have hn := norm_sub_le (z₁s k - xstar) (z₂s k - ystar)
      have hsq : (‖z₁s k - xstar‖ + ‖z₂s k - ystar‖) ^ 2 ≤
          2 * (‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2) := by
        nlinarith [sq_nonneg (‖z₁s k - xstar‖ - ‖z₂s k - ystar‖)]
      have h2' := mul_self_le_mul_self (norm_nonneg _) hn
      linarith
    have hsub1 : ‖(xstar + ξs k) - z₁s k‖ ^ 2 ≥
        ‖z₁s k - xstar‖ ^ 2 - 2 * ‖ξs k‖ * ‖z₁s k - xstar‖ + ‖ξs k‖ ^ 2 := by
      have hcs := real_inner_le_norm (z₁s k - xstar) (ξs k)
      have heq : ‖(xstar + ξs k) - z₁s k‖ ^ 2 = ‖z₁s k - xstar‖ ^ 2 - 2 * ⟪z₁s k - xstar, ξs k⟫_ℝ +
          ‖ξs k‖ ^ 2 := by
        rw [show (xstar + ξs k) - z₁s k = -(z₁s k - xstar - ξs k) by abel,
          norm_neg, norm_sub_sq_real]
      linarith
    have hsub2 : ‖(ystar + ηs k) - z₂s k‖ ^ 2 ≥
        ‖z₂s k - ystar‖ ^ 2 - 2 * ‖ηs k‖ * ‖z₂s k - ystar‖ + ‖ηs k‖ ^ 2 := by
      have hcs := real_inner_le_norm (z₂s k - ystar) (ηs k)
      have heq : ‖(ystar + ηs k) - z₂s k‖ ^ 2 = ‖z₂s k - ystar‖ ^ 2 - 2 * ⟪z₂s k - ystar, ηs k⟫_ℝ +
          ‖ηs k‖ ^ 2 := by
        rw [show (ystar + ηs k) - z₂s k = -(z₂s k - ystar - ηs k) by abel,
          norm_neg, norm_sub_sq_real]
      linarith
    rw [h2, h3]
    have hα_htri := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ α / 2)
    have hα_s1 := mul_le_mul_of_nonneg_left hsub1 (by positivity : 0 ≤ 3 * α / 2)
    have hα_s2 := mul_le_mul_of_nonneg_left hsub2 (by positivity : 0 ≤ 3 * α / 2)
    have hξnn : 0 ≤ (3 * α / 2 : ℝ) * (‖ξs k‖ ^ 2 + ‖ηs k‖ ^ 2) := by positivity
    linarith
  have hz_sq_lim : Tendsto (fun k ↦ ‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2) atTop (𝓝 0) := by
    have hw1_c : Tendsto (fun k ↦ w₁ (xstar + ξs k)) atTop (𝓝 (u₁ xstar)) := by
      have h := (hw₁s_cont.continuousAt (closedBall_mem_nhds (0 : MultiState d) hr)).tendsto.comp
        hξ_lim
      rw [show w₁s 0 = u₁ xstar by dsimp [w₁s]; rw [add_zero, hw₁_eq]] at h
      exact h
    have hw2_l : Tendsto (fun k ↦ w₂ (ystar + ηs k)) atTop (𝓝 (u₂ ystar)) := by
      have h := (hw₂s_cont.continuousAt (closedBall_mem_nhds (0 : MultiState d) hr)).tendsto.comp
        hη_lim
      rw [show w₂s 0 = u₂ ystar by dsimp [w₂s]; rw [add_zero, hw₂_eq]] at h
      exact h
    have hbd_r : Tendsto (fun k ↦
        (2 / α) * ((u₁ xstar + u₂ ystar) - (w₁ (xstar + ξs k) + w₂ (ystar + ηs k)) +
          (3 * α / 2 : ℝ) * (‖ξs k‖ ^ 2 + ‖ηs k‖ ^ 2) +
          (3 * α / 2 : ℝ) * (2 * ‖ξs k‖ * (2 * r) + 2 * ‖ηs k‖ * (2 * r)))) atTop (𝓝 0) := by
      have hx0 : Tendsto (fun k ↦ ‖ξs k‖) atTop (𝓝 0) := by simpa using hξ_lim.norm
      have hy0 : Tendsto (fun k ↦ ‖ηs k‖) atTop (𝓝 0) := by simpa using hη_lim.norm
      have hsub := (((tendsto_const_nhds (x := u₁ xstar + u₂ ystar)).sub (hw1_c.add hw2_l)).add
        (((hx0.pow 2).add (hy0.pow 2)).const_mul (3 * α / 2))).add
        ((((hx0.const_mul 2).mul_const (2 * r)).add
          ((hy0.const_mul 2).mul_const (2 * r))).const_mul (3 * α / 2))
      simpa using hsub.const_mul (2 / α)
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hbd_r
    have h1 := hpair_lim k
    have hz1r : ‖z₁s k - xstar‖ ≤ 2 * r := by
      have : ‖z₁s k - xstar‖ ≤ r := by simpa [K₁, mem_closedBall, dist_eq_norm] using hz₁_K k
      linarith
    have hz2r : ‖z₂s k - ystar‖ ≤ 2 * r := by
      have : ‖z₂s k - ystar‖ ≤ r := by simpa [K₂, mem_closedBall, dist_eq_norm] using hz₂_K k
      linarith
    have hmul : (α / 2 : ℝ) * (‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2) ≤
        (u₁ xstar + u₂ ystar) - (w₁ (xstar + ξs k) + w₂ (ystar + ηs k)) +
        (3 * α / 2 : ℝ) * (‖ξs k‖ ^ 2 + ‖ηs k‖ ^ 2) +
        (3 * α / 2 : ℝ) * (2 * ‖ξs k‖ * (2 * r) + 2 * ‖ηs k‖ * (2 * r)) := by
      have hb1 : 2 * ‖ξs k‖ * ‖z₁s k - xstar‖ ≤ 2 * ‖ξs k‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left hz1r (by positivity)
      have hb2 : 2 * ‖ηs k‖ * ‖z₂s k - ystar‖ ≤ 2 * ‖ηs k‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left hz2r (by positivity)
      have hb3 := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity : 0 ≤ 3 * α / 2)
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / α)
    have heq : (2 / α) * ((α / 2) * (‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2)) =
        ‖z₁s k - xstar‖ ^ 2 + ‖z₂s k - ystar‖ ^ 2 := by field_simp [hα.ne']
    linarith
  have hz₁_lim : Tendsto z₁s atTop (𝓝 xstar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      have hsq : Tendsto (fun k ↦ ‖z₁s k - xstar‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖z₂s k - ystar‖])
          hz_sq_lim
      have hsr := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsr
      refine hsr.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hz₂_lim : Tendsto z₂s atTop (𝓝 ystar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      have hsq : Tendsto (fun k ↦ ‖z₂s k - ystar‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖z₁s k - xstar‖])
          hz_sq_lim
      have hsr := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsr
      refine hsr.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  -- Transfer jets from `w₁s, w₂s` to `u, v` via `multiSupConvSpace_taylor_transfer`.
  have hu_jets : ∀ k, IsMultiEllipticSuperjet K₁ u (z₁s k) (pstar + p₁s k) (M₁s k) := fun k ↦ by
    have ht : ∀ η > 0, ∃ δ > 0, ∀ x', dist x' (xstar + ξs k) < δ →
        |w₁ x' - (w₁ (xstar + ξs k) + ⟪p₁s k, x' - (xstar + ξs k)⟫_ℝ +
          (1 / 2 : ℝ) * matQuad (M₁s k) (x' - (xstar + ξs k)))| ≤
          η * ‖x' - (xstar + ξs k)‖ ^ 2 := fun η hη ↦ by
      obtain ⟨δ, hδ, hbd⟩ := (hM₁_tay k).2 η hη
      refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
      have h1 := hbd (x' - xstar) (by rwa [dist_eq_norm, show x' - xstar - ξs k =
        x' - (xstar + ξs k) by abel, ← dist_eq_norm])
      simpa [w₁s, add_sub_cancel, show x' - xstar - ξs k = x' - (xstar + ξs k) by abel] using h1
    have htr := (multiSupConvSpace_taylor_transfer hK₁c hK₁ne hu₁_cont hε (hz₁_K k)
      (hz₁_eq k) (hM₁_tay k).1 ht).1
    refine ⟨htr.1, fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ, hbd⟩ := htr.2 η hη
    refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
    have h := hbd y hy hd
    dsimp only [u₁] at h
    rw [inner_add_left, inner_sub_right]
    linarith
  have hv_jets : ∀ k, IsMultiEllipticSubjet K₂ v (z₂s k) (pstar - p₂s k) (-M₂s k) := fun k ↦ by
    have ht : ∀ η > 0, ∃ δ > 0, ∀ y', dist y' (ystar + ηs k) < δ →
        |w₂ y' - (w₂ (ystar + ηs k) + ⟪p₂s k, y' - (ystar + ηs k)⟫_ℝ +
          (1 / 2 : ℝ) * matQuad (M₂s k) (y' - (ystar + ηs k)))| ≤
          η * ‖y' - (ystar + ηs k)‖ ^ 2 := fun η hη ↦ by
      obtain ⟨δ, hδ, hbd⟩ := (hM₂_tay k).2 η hη
      refine ⟨δ, hδ, fun y' hy' ↦ ?_⟩
      have h1 := hbd (y' - ystar) (by rwa [dist_eq_norm, show y' - ystar - ηs k =
        y' - (ystar + ηs k) by abel, ← dist_eq_norm])
      simpa [w₂s, add_sub_cancel, show y' - ystar - ηs k = y' - (ystar + ηs k) by abel] using h1
    have htr := (multiSupConvSpace_taylor_transfer hK₂c hK₂ne hu₂_cont hε (hz₂_K k)
      (hz₂_eq k) (hM₂_tay k).1 ht).1
    refine ⟨htr.1.neg, fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ, hbd⟩ := htr.2 η hη
    refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
    have h := hbd y hy hd
    have hneg_q : matQuad (-M₂s k) (y - z₂s k) = -matQuad (M₂s k) (y - z₂s k) := by
      simp [matQuad, Finset.sum_neg_distrib]
    dsimp only [u₂] at h
    rw [inner_sub_left, inner_sub_right, hneg_q]
    linarith
  have hu_val_lim : Tendsto (fun k ↦ u (z₁s k)) atTop (𝓝 (u xstar)) :=
    (hu_cont xstar (mem_closedBall_self hr.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz₁_lim
        (Eventually.of_forall hz₁_K))
  have hv_val_lim : Tendsto (fun k ↦ v (z₂s k)) atTop (𝓝 (v ystar)) :=
    (hv_cont ystar (mem_closedBall_self hr.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz₂_lim
        (Eventually.of_forall hz₂_K))
  refine ⟨X, -Z,
    ⟨hXs, z₁s, fun k ↦ pstar + p₁s k, M₁s, hz₁_K, hu_jets, hz₁_lim, hu_val_lim,
      by simpa using tendsto_const_nhds.add hp₁_lim', hM₁_tend⟩,
    ⟨hZs.neg, z₂s, fun k ↦ pstar - p₂s k, fun k ↦ -M₂s k, hz₂_K, hv_jets, hz₂_lim, hv_val_lim,
      by simpa using tendsto_const_nhds.sub hp₂_lim', fun r c ↦ (hM₂_tend r c).neg⟩,
    fun ξ η ↦ ?_, fun ξ ↦ by linarith [hX_lo ξ], fun η ↦ ?_⟩
  · have h := hXZ_le ξ η
    rw [hA_quad (ξ - η)] at h
    have hneg_q : matQuad (-Z) η = -matQuad Z η := by simp [matQuad, Finset.sum_neg_distrib]
    rw [hneg_q]; linarith
  · have h := hZ_lo η
    have hneg_q : matQuad (-Z) η = -matQuad Z η := by simp [matQuad, Finset.sum_neg_distrib]
    rw [hneg_q]; linarith

private lemma lift_elliptic_superjet_closure {K B : Set (MultiState d)}
    {u : MultiState d → ℝ} {x p : MultiState d} {X : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall x r ⊆ B) (hK : K = closedBall x r)
    (hj : IsMultiEllipticSuperjetClosure K u x p X) :
    IsMultiEllipticSuperjetClosure B u x p X := by
  subst hK
  obtain ⟨hXs, xks, pks, Xks, hmk, hjk, hxk_l, huk_l, hpk_l, hXk_l⟩ := hj
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hxk_l.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)))
  refine ⟨hXs, fun j ↦ xks (j + N), fun j ↦ pks (j + N), fun j ↦ Xks (j + N),
    fun j ↦ hsub (hmk (j + N)), fun j ↦ ?_,
    hxk_l.comp (tendsto_add_atTop_nat N), huk_l.comp (tendsto_add_atTop_nat N),
    hpk_l.comp (tendsto_add_atTop_nat N),
    fun i j' ↦ (hXk_l i j').comp (tendsto_add_atTop_nat N)⟩
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (xks (j + N)) (hN (j + N) (by omega))
  refine ⟨(hjk (j + N)).1, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hbd⟩ := (hjk (j + N)).2 η hη
  exact ⟨min δ ρ, lt_min hδ hρ, fun z _ hd ↦
    hbd z (ball_subset_closedBall (hρ_sub (hd.trans_le (min_le_right _ _))))
      (hd.trans_le (min_le_left _ _))⟩

private lemma lift_elliptic_subjet_closure {B : Set (MultiState d)}
    {v : MultiState d → ℝ} {y p : MultiState d} {Y : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall y r ⊆ B)
    (hj : IsMultiEllipticSubjetClosure (closedBall y r) v y p Y) :
    IsMultiEllipticSubjetClosure B v y p Y := by
  obtain ⟨hYs, yks, pks, Yks, hmk, hjk, hyk_l, hvk_l, hpk_l, hYk_l⟩ := hj
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hyk_l.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)))
  refine ⟨hYs, fun j ↦ yks (j + N), fun j ↦ pks (j + N), fun j ↦ Yks (j + N),
    fun j ↦ hsub (hmk (j + N)), fun j ↦ ?_,
    hyk_l.comp (tendsto_add_atTop_nat N), hvk_l.comp (tendsto_add_atTop_nat N),
    hpk_l.comp (tendsto_add_atTop_nat N),
    fun i j' ↦ (hYk_l i j').comp (tendsto_add_atTop_nat N)⟩
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (yks (j + N)) (hN (j + N) (by omega))
  refine ⟨(hjk (j + N)).1, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hbd⟩ := (hjk (j + N)).2 η hη
  exact ⟨min δ ρ, lt_min hδ hρ, fun z _ hd ↦
    hbd z (ball_subset_closedBall (hρ_sub (hd.trans_le (min_le_right _ _))))
      (hd.trans_le (min_le_left _ _))⟩

private lemma elliptic_cmp_step
    {F : MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {γ R M₀ α : ℝ} (hγ : 0 < γ) (hM₀_pos : 0 < M₀) (hα : 0 < α)
    (hProp : ∀ x r s p X, s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    {ω : ℝ → ℝ}
    (hF_struct : ∀ α : ℝ, 0 < α → ∀ x y r (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsCrandallIshiiMatrixIneq α X Y →
      F y r (α • (x - y)) Y - F x r (α • (x - y)) X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖))
    (hF_cont : ∀ (xs : ℕ → MultiState d) (rs : ℕ → ℝ) (ps : ℕ → MultiState d)
      (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ) (x : MultiState d) (r : ℝ)
      (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) → Tendsto ps atTop (𝓝 p) →
      (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F x r p X)))
    {u v : MultiState d → ℝ} {x y : MultiState d}
    (hu_cont : ContinuousOn u (closedBall 0 R))
    (hv_cont : ContinuousOn v (closedBall 0 R))
    (hu_sub : IsMultiEllipticSubsolution F (closedBall 0 R) u)
    (hv_sup : IsMultiEllipticSupersolution F (closedBall 0 R) v)
    (hx : x ∈ ball (0 : MultiState d) R) (hy : y ∈ ball (0 : MultiState d) R)
    (hmax : ∀ x' ∈ closedBall (0 : MultiState d) R, ∀ y' ∈ closedBall (0 : MultiState d) R,
      u x' - v y' - (α / 2 : ℝ) * ‖x' - y'‖ ^ 2 ≤ u x - v y - (α / 2 : ℝ) * ‖x - y‖ ^ 2)
    (hge : M₀ ≤ u x - v y - (α / 2 : ℝ) * ‖x - y‖ ^ 2) :
    γ * M₀ ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by
  let B : Set (MultiState d) := closedBall 0 R
  have hrx : 0 < R - ‖x‖ := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hx)
  have hry : 0 < R - ‖y‖ := sub_pos.mpr (by simpa [mem_ball, dist_zero_right] using hy)
  let r_loc : ℝ := min (R - ‖x‖) (R - ‖y‖)
  have hr_pos : 0 < r_loc := lt_min hrx hry
  have hsub1 : closedBall x r_loc ⊆ B := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by simpa [add_sub_cancel] using norm_add_le x (z - x)
    linarith [min_le_left (R - ‖x‖) (R - ‖y‖)]
  have hsub2 : closedBall y r_loc ⊆ B := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by simpa [add_sub_cancel] using norm_add_le y (z - y)
    linarith [min_le_right (R - ‖x‖) (R - ‖y‖)]
  obtain ⟨X, Y, hXj, hYj, hci, _, _⟩ := multi_elliptic_crandall_ishii_continuous
    hα hr_pos (hu_cont.mono hsub1) (hv_cont.mono hsub2)
    (fun x' hx' y' hy' ↦ hmax x' (hsub1 hx') y' (hsub2 hy'))
  have h1 := multi_elliptic_subsolution_closure hu_sub hF_cont
    (lift_elliptic_superjet_closure hr_pos hsub1 rfl hXj)
  have h2 := multi_elliptic_supersolution_closure hv_sup hF_cont
    (lift_elliptic_subjet_closure hr_pos hsub2 hYj)
  have hpen_nn : 0 ≤ (α / 2 : ℝ) * ‖x - y‖ ^ 2 := by positivity
  have huv_ge : M₀ ≤ u x - v y := by linarith
  have hp := hProp x (u x) (v y) (α • (x - y)) X (by linarith)
  have hst := hF_struct α hα x y (v y) X Y hci
  linarith [mul_le_mul_of_nonneg_left huv_ge hγ.le, h1, h2, hp, hst]

private lemma elliptic_doubling_max {R M₀ α : ℝ} {x₀ : MultiState d}
    {u v : MultiState d → ℝ}
    (hu_cont : ContinuousOn u (closedBall 0 R))
    (hv_cont : ContinuousOn v (closedBall 0 R))
    (hx₀ : x₀ ∈ closedBall (0 : MultiState d) R) (hM₀ : M₀ = u x₀ - v x₀) :
    ∃ x ∈ closedBall (0 : MultiState d) R, ∃ y ∈ closedBall (0 : MultiState d) R,
      (∀ x' ∈ closedBall (0 : MultiState d) R, ∀ y' ∈ closedBall (0 : MultiState d) R,
        u x' - v y' - (α / 2 : ℝ) * ‖x' - y'‖ ^ 2 ≤ u x - v y - (α / 2 : ℝ) * ‖x - y‖ ^ 2) ∧
      M₀ ≤ u x - v y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  let B : Set (MultiState d) := closedBall 0 R
  have hBc : IsCompact B := isCompact_closedBall 0 R
  let Φ : MultiState d × MultiState d → ℝ :=
    fun p ↦ u p.1 - v p.2 - (α / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2
  have h1c : ContinuousOn (fun p : MultiState d × MultiState d ↦ u p.1) (B ×ˢ B) :=
    hu_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1
  have h2c : ContinuousOn (fun p : MultiState d × MultiState d ↦ v p.2) (B ×ˢ B) :=
    hv_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2
  have h3c : ContinuousOn (fun p : MultiState d × MultiState d ↦
      (α / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2) (B ×ˢ B) :=
    (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).continuousOn
  have hΦ_cont : ContinuousOn Φ (B ×ˢ B) := (h1c.sub h2c).sub h3c
  have hne : (B ×ˢ B).Nonempty := ⟨(x₀, x₀), hx₀, hx₀⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmx⟩ := (hBc.prod hBc).exists_isMaxOn hne hΦ_cont
  have hge : M₀ ≤ u x - v y - (α / 2 : ℝ) * ‖x - y‖ ^ 2 := by
    have h := isMaxOn_iff.mp hmx (x₀, x₀) ⟨hx₀, hx₀⟩
    dsimp only [Φ] at h
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, ← hM₀] at h
    exact h
  exact ⟨x, hx, y, hy, fun x' hx' y' hy' ↦ isMaxOn_iff.mp hmx (x', y') ⟨hx', hy'⟩, hge⟩

/-- **16.12 Unconditional elliptic viscosity comparison principle** on `closedBall 0 R`
(`[crandallishii1992]`, Theorem 3.3).
For *arbitrary continuous* viscosity subsolution `u` and supersolution `v` of a proper
degenerate-elliptic PDE `F(x, u, ∇u, D²u) = 0` with strict monotonicity in `u`
(`γ * (r - s) ≤ F x r p X - F x s p X` for `r ≥ s`, `γ > 0`) and structural continuity modulus
`ω`, `u ≤ v` on `sphere 0 R` implies **`u ≤ v` everywhere on `closedBall 0 R`** — with zero
semiconvexity assumptions and zero `HasParabolicIshii` hypothesis!
This differs from [crandallishii1992] (Theorem 3.3) by invoking
`multi_elliptic_crandall_ishii_continuous` directly on `MultiState d`. -/
@[main_result, cite crandallishii1992 "Theorem 3.3, Elliptic viscosity comparison"
  (relation := adapted)]
theorem multi_elliptic_viscosity_comparison
    {F : MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {γ : ℝ} (hγ : 0 < γ)
    (hProp : ∀ x r s p X, s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    {ω : ℝ → ℝ} (hω_lim : Tendsto ω (𝓝 0) (𝓝 0))
    (hF_struct : ∀ α : ℝ, 0 < α → ∀ x y r (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsCrandallIshiiMatrixIneq α X Y →
      F y r (α • (x - y)) Y - F x r (α • (x - y)) X ≤
        ω (α * ‖x - y‖ ^ 2 + ‖x - y‖))
    (hF_cont : ∀ (xs : ℕ → MultiState d) (rs : ℕ → ℝ) (ps : ℕ → MultiState d)
      (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) → Tendsto ps atTop (𝓝 p) →
      (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F x r p X)))
    {R : ℝ} (_hR : 0 < R)
    {u v : MultiState d → ℝ}
    (hu_cont : ContinuousOn u (closedBall 0 R))
    (hv_cont : ContinuousOn v (closedBall 0 R))
    (hu_sub : IsMultiEllipticSubsolution F (closedBall 0 R) u)
    (hv_sup : IsMultiEllipticSupersolution F (closedBall 0 R) v)
    (hbdy : ∀ x ∈ sphere (0 : MultiState d) R, u x ≤ v x) :
    ∀ x ∈ closedBall (0 : MultiState d) R, u x ≤ v x := by
  let B : Set (MultiState d) := closedBall 0 R
  have hBc : IsCompact B := isCompact_closedBall 0 R
  by_contra hcon; push Not at hcon
  obtain ⟨x₀, hx₀, hlt₀⟩ := hcon
  let M₀ : ℝ := u x₀ - v x₀
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith
  -- For each `k : ℕ`, maximize `Φ_k(x, y) = u x - v y - ((k+1)/2) ‖x - y‖²` on `B ×ˢ B`.
  let α_k : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hα_pos : ∀ k, 0 < α_k k := fun k ↦ by dsimp [α_k]; positivity
  choose xs hxs_B ys hys_B hmax_k hge_k using fun k : ℕ ↦
    elliptic_doubling_max (α := α_k k) hu_cont hv_cont hx₀ rfl
  -- Compactness + penalty growth yields `‖xs k - ys k‖ → 0` and `α_k k * ‖xs k - ys k‖² → 0`.
  obtain ⟨M_uv, hM_uv⟩ := ((hBc.prod hBc).image_of_continuousOn
    ((hu_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1).sub
      (hv_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2))).isBounded.subset_closedBall 0
  have hpen_bd : ∀ k, (α_k k / 2 : ℝ) * ‖xs k - ys k‖ ^ 2 ≤ max M_uv 0 - M₀ := fun k ↦ by
    have h1 := hM_uv ⟨(xs k, ys k), ⟨hxs_B k, hys_B k⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : u (xs k) - v (ys k) ≤ max M_uv 0 := (le_abs_self _).trans (h1.trans (le_max_left _ _))
    linarith [hge_k k]
  have hdiff_lim : Tendsto (fun k ↦ ‖xs k - ys k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖xs k - ys k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          have h1 := hpen_bd k
          have h2 : ‖xs k - ys k‖ ^ 2 ≤ 2 * max (max M_uv 0 - M₀) 0 / α_k k := by
            rw [le_div_iff₀ (hα_pos k)]; linarith [le_max_left (max M_uv 0 - M₀) 0]
          exact h2)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hsr := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsr
    exact hsr.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨xbar, hxbar_B, φ, hφ_mono, hx_sub⟩ := hBc.tendsto_subseq hxs_B
  have hy_sub : Tendsto (fun k ↦ ys (φ k)) atTop (𝓝 xbar) := by
    have h1 : Tendsto (fun k ↦ xs (φ k) - ys (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_lim.comp hφ_mono.tendsto_atTop)
    simpa using hx_sub.sub h1
  have hu_lim : Tendsto (fun k ↦ u (xs (φ k))) atTop (𝓝 (u xbar)) :=
    (hu_cont xbar hxbar_B).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub
        (Eventually.of_forall fun k ↦ hxs_B (φ k)))
  have hv_lim : Tendsto (fun k ↦ v (ys (φ k))) atTop (𝓝 (v xbar)) :=
    (hv_cont xbar hxbar_B).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
        (Eventually.of_forall fun k ↦ hys_B (φ k)))
  have hMbar : M₀ ≤ u xbar - v xbar :=
    ge_of_tendsto (hu_lim.sub hv_lim) (Eventually.of_forall fun k ↦ by
      have h1 := hge_k (φ k)
      have h2 : 0 ≤ (α_k (φ k) / 2 : ℝ) * ‖xs (φ k) - ys (φ k)‖ ^ 2 := by positivity
      linarith)
  have hxbar_int : xbar ∈ ball (0 : MultiState d) R := by
    have hne : ‖xbar‖ ≠ R := fun heq ↦ by
      have := hbdy xbar (by simpa [mem_sphere, dist_zero_right] using heq)
      linarith
    have hle : ‖xbar‖ ≤ R := by simpa [B, mem_closedBall, dist_zero_right] using hxbar_B
    simpa [mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
  -- Standard Crandall–Ishii limit: `α_k (φ k) * ‖xs (φ k) - ys (φ k)‖² → 0`.
  have hαd_lim : Tendsto (fun k ↦ α_k (φ k) * ‖xs (φ k) - ys (φ k)‖ ^ 2) atTop (𝓝 0) := by
    have hge_bar : ∀ k, u xbar - v xbar ≤
        u (xs (φ k)) - v (ys (φ k)) - (α_k (φ k) / 2 : ℝ) * ‖xs (φ k) - ys (φ k)‖ ^ 2 :=
      fun k ↦ by
        have h := hmax_k (φ k) xbar hxbar_B xbar hxbar_B
        simpa only [sub_self, norm_zero, sq, mul_zero, sub_zero] using h
    have hbd : Tendsto (fun k ↦ 2 * ((u (xs (φ k)) - v (ys (φ k))) - (u xbar - v xbar)))
        atTop (𝓝 0) := by
      have h := ((hu_lim.sub hv_lim).sub (tendsto_const_nhds (x := u xbar - v xbar))).const_mul 2
      simpa using h
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by linarith [hge_bar k]) hbd
  -- Eventually both `xs (φ k)` and `ys (φ k)` lie in `ball 0 R`; apply Theorem 3.2!
  have hev_x : ∀ᶠ k in atTop, xs (φ k) ∈ ball (0 : MultiState d) R :=
    hx_sub.eventually (isOpen_ball.mem_nhds hxbar_int)
  have hev_y : ∀ᶠ k in atTop, ys (φ k) ∈ ball (0 : MultiState d) R :=
    hy_sub.eventually (isOpen_ball.mem_nhds hxbar_int)
  have hineq_ev : ∀ᶠ k in atTop,
      γ * M₀ ≤ ω (α_k (φ k) * ‖xs (φ k) - ys (φ k)‖ ^ 2 + ‖xs (φ k) - ys (φ k)‖) := by
    filter_upwards [hev_x, hev_y] with k hxk hyk
    exact elliptic_cmp_step hγ hM₀_pos (hα_pos (φ k)) hProp hF_struct hF_cont
      hu_cont hv_cont hu_sub hv_sup hxk hyk (hmax_k (φ k)) (hge_k (φ k))
  have hω_arg : Tendsto (fun k ↦ α_k (φ k) * ‖xs (φ k) - ys (φ k)‖ ^ 2 + ‖xs (φ k) - ys (φ k)‖)
      atTop (𝓝 0) := by
    simpa using hαd_lim.add (hdiff_lim.comp hφ_mono.tendsto_atTop)
  have hfin : γ * M₀ ≤ 0 := ge_of_tendsto (hω_lim.comp hω_arg) hineq_ev
  exact absurd hfin (not_le_of_gt (mul_pos hγ hM₀_pos))

end SpatialSupConv

end OptimizationDynamics.OptimalControl.Stochastic
