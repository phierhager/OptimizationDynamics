/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.BernoulliQuantization
public import OptimizationDynamics.Geometry.OrderedSimplex.LogPartition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sharp `ℓ₁` conditioning of cumulative paired entropy on the ordered simplex

For ordered sites `x₀ < x₁ < … < xₘ` with positive gaps `dᵢ = xᵢ₊₁ - xᵢ`, the
negative cumulative paired Shannon entropy on the probability simplex is
`R(p) = ∑ᵢ dᵢ (Pᵢ log Pᵢ + (1 - Pᵢ) log (1 - Pᵢ))`, where `Pᵢ = ∑_{j ≤ i} pⱼ`
are the cumulative probabilities.

This module proves:

* `two_mul_sq_le_divergence`: the sharp Bernoulli Pinsker inequality
  `2 (u - v)² ≤ KL(Ber(u) ‖ Ber(v))` for all `u ∈ [0, 1]` and `v ∈ (0, 1)`,
  together with a matching local upper curvature bound near `1/2`.
* `cumEntropyBregman_ge_l1_sq` and `cumEntropy_strongConvexOn_l1`:
  `ℓ₁` strong convexity of `R` with constant `μ(d) = (∑ᵢ dᵢ⁻¹)⁻¹`.
* `cumEntropyBregman_sharp_l1`: an explicit alternating perturbation around
  strictly increasing cumulative probabilities near `1/2` proves that no larger
  constant holds, for every `m ≥ 1` and every positive gap vector `d`.
* `sharpL1Constant_uniform`: on a uniform grid of span `S` on `m + 1` sites,
  `μ(d) = S / m²`.

This formalizes roadmap item **O-04** (`docs/research/ordered_prox.md`).
-/

@[expose] public section

open Finset Set
open scoped BigOperators

namespace OptimizationDynamics.OrderedSimplex

/-! ## Binary negative entropy and its sharp curvature -/

/-- Binary negative Shannon entropy `u log u + (1 - u) log (1 - u)`, using the
standard convention `0 log 0 = 0` (which agrees with `Real.log 0 = 0`). -/
noncomputable def binNegEntropy (u : ℝ) : ℝ :=
  u * Real.log u + (1 - u) * Real.log (1 - u)

/-- Binary logit `log u - log (1 - u)`, the derivative of `binNegEntropy` on `(0, 1)`. -/
noncomputable def binLogit (u : ℝ) : ℝ :=
  Real.log u - Real.log (1 - u)

/-- Bregman divergence of `binNegEntropy` at a strictly interior reference point `v`. -/
noncomputable def binBregman (u v : ℝ) : ℝ :=
  binNegEntropy u - binNegEntropy v - binLogit v * (u - v)

/-- `binNegEntropy` is continuous on all of `ℝ`. -/
theorem continuous_binNegEntropy : Continuous binNegEntropy := by
  unfold binNegEntropy
  exact Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

/-- `binNegEntropy` is nonpositive on `[0, 1]`. -/
theorem binNegEntropy_nonpos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binNegEntropy u ≤ 0 := by
  unfold binNegEntropy
  have h1 : u * Real.log u ≤ 0 := by
    rcases hu0.eq_or_lt with rfl | hpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hu0 (Real.log_nonpos hu0 hu1)
  have h2 : (1 - u) * Real.log (1 - u) ≤ 0 := by
    rcases (sub_nonneg.mpr hu1).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1)
        (Real.log_nonpos (sub_nonneg.mpr hu1) (by linarith))
  linarith

/-- Minimum value of `binNegEntropy` on `[0, 1]` is `-log 2`. -/
theorem neg_log_two_le_binNegEntropy {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -Real.log 2 ≤ binNegEntropy u := by
  have h : 0 ≤ OptimizationDynamics.BernoulliQuantization.divergence u (1 / 2) := by
    unfold OptimizationDynamics.BernoulliQuantization.divergence
    exact OptimizationDynamics.relativeEntropy_nonneg
      (fun b ↦ by cases b <;> simp <;> linarith)
      (fun b ↦ by cases b <;> norm_num)
      (by simp)
  have heq : binNegEntropy u + Real.log 2 =
      OptimizationDynamics.BernoulliQuantization.divergence u (1 / 2) := by
    unfold binNegEntropy OptimizationDynamics.BernoulliQuantization.divergence
      OptimizationDynamics.relativeEntropy
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, hlog]
    ring
  linarith

/-- Derivative of `binNegEntropy` on `(0, 1)`. -/
theorem hasDerivAt_binNegEntropy {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt binNegEntropy (binLogit u) u := by
  have h1 : HasDerivAt (fun x ↦ x * Real.log x) (Real.log u + 1) u :=
    Real.hasDerivAt_mul_log hu0.ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    ((hasDerivAt_id u).neg.const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [sub_eq_add_neg])
  have h2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x))
      ((Real.log (1 - u) + 1) * (-1)) u :=
    (Real.hasDerivAt_mul_log (sub_pos.mpr hu1).ne').comp u hsub
  have hsum := h1.add h2
  have hderiv : Real.log u + 1 + (Real.log (1 - u) + 1) * -1 = binLogit u := by
    unfold binLogit; ring
  exact hsum.congr_deriv hderiv

/-- Derivative of `binLogit` on `(0, 1)`. -/
theorem hasDerivAt_binLogit {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt binLogit (u * (1 - u))⁻¹ u := by
  have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    ((hasDerivAt_id u).neg.const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [sub_eq_add_neg])
  have h2 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
    (Real.hasDerivAt_log (sub_pos.mpr hu1).ne').comp u hsub
  have hdiff := h1.sub h2
  have hderiv : u⁻¹ - (1 - u)⁻¹ * -1 = (u * (1 - u))⁻¹ := by
    field_simp [hu0.ne', (sub_pos.mpr hu1).ne']
    ring
  exact hdiff.congr_deriv hderiv

/-- `binBregman` equals the Bernoulli relative entropy `divergence`. -/
theorem binBregman_eq_divergence (u v : ℝ) :
    binBregman u v = OptimizationDynamics.BernoulliQuantization.divergence u v := by
  unfold binBregman binNegEntropy binLogit OptimizationDynamics.BernoulliQuantization.divergence
    OptimizationDynamics.relativeEntropy
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  ring

/-- `binLogit (sigmoid r) = r`. -/
theorem binLogit_sigmoid (r : ℝ) : binLogit (Real.sigmoid r) = r := by
  have h1s : 1 - Real.sigmoid r = (1 + Real.exp r)⁻¹ := by
    rw [sigmoid_eq_exp_div]
    field_simp
    ring
  unfold binLogit
  rw [h1s, sigmoid_eq_exp_div, Real.log_div (Real.exp_ne_zero r) (by positivity),
    Real.log_exp, Real.log_inv]
  ring

/-- Relation between `binBregman` and `logPartition` when the reference is `sigmoid r`. -/
theorem binBregman_sigmoid_eq (u r : ℝ) :
    binBregman u (Real.sigmoid r) =
      binNegEntropy u - r * u + logPartition r := by
  have h1s : 1 - Real.sigmoid r = (1 + Real.exp r)⁻¹ := by
    rw [sigmoid_eq_exp_div]
    field_simp
    ring
  have hlogit : binLogit (Real.sigmoid r) = r := binLogit_sigmoid r
  have hneg : binNegEntropy (Real.sigmoid r) =
      r * Real.sigmoid r - logPartition r := by
    unfold binNegEntropy logPartition
    rw [h1s, sigmoid_eq_exp_div, Real.log_div (Real.exp_ne_zero r) (by positivity),
      Real.log_exp, Real.log_inv]
    field_simp
    ring
  unfold binBregman
  rw [hlogit, hneg]
  ring

/-- General lower curvature bound for `binBregman` on an interval. -/
theorem binBregman_ge_of_inv_quad_ge {u v c : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hc : ∀ t : ℝ, 0 < t → t < 1 → c ≤ (t * (1 - t))⁻¹) :
    c / 2 * (u - v) ^ 2 ≤ binBregman u v := by
  let g : ℝ → ℝ := fun x ↦ binBregman x v - c / 2 * (x - v) ^ 2
  let h : ℝ → ℝ := fun x ↦ binLogit x - binLogit v - c * (x - v)
  have hg_cont : Continuous g := by
    unfold g binBregman
    exact ((continuous_binNegEntropy.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hg_deriv : ∀ x, 0 < x → x < 1 → HasDerivAt g (h x) x := by
    intro x hx0 hx1
    have hid : HasDerivAt (fun y : ℝ ↦ y - v) 1 x := by
      have := (hasDerivAt_id x).sub_const v
      exact this
    have h1 : HasDerivAt (fun y ↦ binBregman y v) (binLogit x - binLogit v) x :=
      (((hasDerivAt_binNegEntropy hx0 hx1).sub_const (binNegEntropy v)).sub
        (hid.const_mul (binLogit v))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ c / 2 * (y - v) ^ 2) (c * (x - v)) x := by
      have := (hid.pow 2).const_mul (c / 2)
      exact this.congr_deriv (by push_cast; ring)
    exact h1.sub h2
  have hh_deriv : ∀ x, 0 < x → x < 1 → HasDerivAt h ((x * (1 - x))⁻¹ - c) x := by
    intro x hx0 hx1
    have hid : HasDerivAt (fun y : ℝ ↦ y - v) 1 x := (hasDerivAt_id x).sub_const v
    have h1 := (hasDerivAt_binLogit hx0 hx1).sub_const (binLogit v)
    have h2 := hid.const_mul c
    exact (h1.sub h2).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx ↦ (hh_deriv x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hh_deriv x hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hh_deriv x hx.1 hx.2).deriv]
      linarith [hc x hx.1 hx.2]
  have hgv : g v = 0 := by simp [g, binBregman]
  have hhv : h v = 0 := by simp [h]
  suffices hge : 0 ≤ g u by dsimp [g] at hge; linarith
  rcases le_total v u with hvu | huv
  · have hmono : MonotoneOn g (Icc v 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc v 1)
        hg_cont.continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg_deriv x (hv0.trans hx.1) hx.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x (hv0.trans hx.1) hx.2).deriv, ← hhv]
        exact hh_mono ⟨hv0, hv1⟩ ⟨hv0.trans hx.1, hx.2⟩ hx.1.le
    rw [← hgv]
    exact hmono (left_mem_Icc.mpr hv1.le) ⟨hvu, hu1⟩ hvu
  · have hanti : AntitoneOn g (Icc 0 v) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 v)
        hg_cont.continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg_deriv x hx.1 (hx.2.trans hv1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x hx.1 (hx.2.trans hv1)).deriv, ← hhv]
        exact hh_mono ⟨hx.1, hx.2.trans hv1⟩ ⟨hv0, hv1⟩ hx.2.le
    rw [← hgv]
    exact hanti ⟨hu0, huv⟩ (right_mem_Icc.mpr hv0.le) huv

/-- Sharp 4-strong convexity of `binNegEntropy`: `2 (u - v)² ≤ binBregman u v`
for all `u ∈ [0, 1]` and `v ∈ (0, 1)`. -/
theorem two_mul_sq_le_binBregman {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v < 1) :
    2 * (u - v) ^ 2 ≤ binBregman u v := by
  have h := binBregman_ge_of_inv_quad_ge (c := 4) hu0 hu1 hv0 hv1 fun t ht0 ht1 ↦ by
    have hprod : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    rw [le_inv_comm₀ (by norm_num) hprod]
    nlinarith [sq_nonneg (t - 1 / 2)]
  linarith

/-- Sharp Bernoulli Pinsker inequality: `2 (u - v)² ≤ KL(Ber(u) ‖ Ber(v))`
for all `u ∈ [0, 1]` and `v ∈ (0, 1)`. -/
theorem two_mul_sq_le_divergence {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v < 1) :
    2 * (u - v) ^ 2 ≤ OptimizationDynamics.BernoulliQuantization.divergence u v := by
  rw [← binBregman_eq_divergence]
  exact two_mul_sq_le_binBregman hu0 hu1 hv0 hv1

/-- Local upper curvature bound for `binBregman` on `[1/2 - δ, 1/2 + δ]`. -/
theorem binBregman_le_of_mem_mid {u v δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (hu : u ∈ Icc (1 / 2 - δ) (1 / 2 + δ)) (hv : v ∈ Icc (1 / 2 - δ) (1 / 2 + δ)) :
    binBregman u v ≤ (1 / 4 - δ ^ 2)⁻¹ / 2 * (u - v) ^ 2 := by
  let c : ℝ := (1 / 4 - δ ^ 2)⁻¹
  have hden_pos : 0 < 1 / 4 - δ ^ 2 := by nlinarith
  have hc_pos : 0 < c := inv_pos.mpr hden_pos
  have hsub : Icc (1 / 2 - δ) (1 / 2 + δ) ⊆ Ioo 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound : ∀ t ∈ Icc (1 / 2 - δ) (1 / 2 + δ), (t * (1 - t))⁻¹ ≤ c := by
    intro t ht
    have ht_pos : 0 < t * (1 - t) := mul_pos (hsub ht).1 (sub_pos.mpr (hsub ht).2)
    refine inv_anti₀ hden_pos ?_
    have habs : |t - 1 / 2| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsq : (t - 1 / 2) ^ 2 ≤ δ ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg (t - 1 / 2)) habs
      nlinarith [sq_abs (t - 1 / 2)]
    nlinarith
  let g : ℝ → ℝ := fun x ↦ c / 2 * (x - v) ^ 2 - binBregman x v
  let h : ℝ → ℝ := fun x ↦ c * (x - v) - (binLogit x - binLogit v)
  have hg_deriv : ∀ x ∈ Icc (1 / 2 - δ) (1 / 2 + δ), HasDerivAt g (h x) x := by
    intro x hx
    have hid : HasDerivAt (fun y : ℝ ↦ y - v) 1 x := (hasDerivAt_id x).sub_const v
    have h1 : HasDerivAt (fun y ↦ c / 2 * (y - v) ^ 2) (c * (x - v)) x :=
      ((hid.pow 2).const_mul (c / 2)).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun y ↦ binBregman y v) (binLogit x - binLogit v) x :=
      (((hasDerivAt_binNegEntropy (hsub hx).1 (hsub hx).2).sub_const
        (binNegEntropy v)).sub (hid.const_mul (binLogit v))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by ring)
    exact h1.sub h2
  have hh_deriv : ∀ x ∈ Icc (1 / 2 - δ) (1 / 2 + δ),
      HasDerivAt h (c - (x * (1 - x))⁻¹) x := by
    intro x hx
    have hid : HasDerivAt (fun y : ℝ ↦ y - v) 1 x := (hasDerivAt_id x).sub_const v
    have h1 := hid.const_mul c
    have h2 := (hasDerivAt_binLogit (hsub hx).1 (hsub hx).2).sub_const (binLogit v)
    exact (h1.sub h2).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Icc (1 / 2 - δ) (1 / 2 + δ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hh_deriv x (interior_subset hx)).deriv]
      linarith [hbound x (interior_subset hx)]
  have hgv : g v = 0 := by simp [g, binBregman]
  have hhv : h v = 0 := by simp [h]
  suffices hge : 0 ≤ g u by dsimp [g, c] at hge; linarith
  rcases le_total v u with hvu | huv
  · have hmono : MonotoneOn g (Icc v u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc v u)
      · exact fun x hx ↦
          (hg_deriv x ⟨hv.1.trans hx.1, hx.2.trans hu.2⟩).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hg_deriv x ⟨hv.1.trans (interior_subset hx).1,
            (interior_subset hx).2.trans hu.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Icc (1 / 2 - δ) (1 / 2 + δ) :=
          ⟨hv.1.trans (interior_subset hx).1, (interior_subset hx).2.trans hu.2⟩
        rw [(hg_deriv x hx').deriv, ← hhv]
        exact hh_mono hv hx' (interior_subset hx).1
    rw [← hgv]
    exact hmono (left_mem_Icc.mpr hvu) (right_mem_Icc.mpr hvu) hvu
  · have hanti : AntitoneOn g (Icc u v) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u v)
      · exact fun x hx ↦
          (hg_deriv x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).continuousAt.continuousWithinAt
      · exact fun x hx ↦
          (hg_deriv x ⟨hu.1.trans (interior_subset hx).1,
            (interior_subset hx).2.trans hv.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Icc (1 / 2 - δ) (1 / 2 + δ) :=
          ⟨hu.1.trans (interior_subset hx).1, (interior_subset hx).2.trans hv.2⟩
        rw [(hg_deriv x hx').deriv, ← hhv]
        exact hh_mono hx' hv (interior_subset hx).2
    rw [← hgv]
    exact hanti (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

/-- `binNegEntropy` is 4-strongly convex on `[0, 1]`. -/
theorem binNegEntropy_convex_strong {u v t : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binNegEntropy ((1 - t) * u + t * v) ≤
      (1 - t) * binNegEntropy u + t * binNegEntropy v -
        2 * t * (1 - t) * (u - v) ^ 2 := by
  let w := (1 - t) * u + t * v
  have hw0 : 0 ≤ w := by dsimp [w]; nlinarith
  have hw1 : w ≤ 1 := by dsimp [w]; nlinarith
  rcases eq_or_lt_of_le hw0 with hwz | hw_pos
  · have h1 : (1 - t) * u = 0 := by dsimp [w] at hwz; nlinarith
    have h2 : t * v = 0 := by dsimp [w] at hwz; nlinarith
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
      · simp
      · have hu_eq : u = 0 := (mul_eq_zero.mp h1).resolve_left (by linarith)
        have hv_eq : v = 0 := (mul_eq_zero.mp h2).resolve_left ht_pos.ne'
        simp [hu_eq, hv_eq]; linarith
  · rcases eq_or_lt_of_le hw1 with hwo | hw_lt
    · have h1 : (1 - t) * (1 - u) = 0 := by dsimp [w] at hwo; nlinarith
      have h2 : t * (1 - v) = 0 := by dsimp [w] at hwo; nlinarith
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · simp
        · have hu_eq : u = 1 := by
            linarith [(mul_eq_zero.mp h1).resolve_left (by linarith : 1 - t ≠ 0)]
          have hv_eq : v = 1 := by
            linarith [(mul_eq_zero.mp h2).resolve_left ht_pos.ne']
          simp [hu_eq, hv_eq]; linarith
    · have hbu := two_mul_sq_le_binBregman hu0 hu1 hw_pos hw_lt
      have hbv := two_mul_sq_le_binBregman hv0 hv1 hw_pos hw_lt
      unfold binBregman at hbu hbv
      have hm1 := mul_le_mul_of_nonneg_left hbu (sub_nonneg.mpr ht1)
      have hm2 := mul_le_mul_of_nonneg_left hbv ht0
      have hlin : (1 - t) * (u - w) + t * (v - w) = 0 := by dsimp [w]; ring
      have hsq : (1 - t) * (u - w) ^ 2 + t * (v - w) ^ 2 =
          t * (1 - t) * (u - v) ^ 2 := by dsimp [w]; ring
      nlinarith

/-! ## Cumulative coordinates and total variation -/

/-- Cumulative probabilities `Pᵢ = ∑_{j ≤ i} pⱼ` for `m + 1` ordered sites. -/
def cumProb {m : ℕ} (p : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin (m + 1), if j.val ≤ i.val then p j else 0

/-- Inverse map recovering zero-sum increments from cumulative coordinates,
with implicit zero endpoints at `0` and `m + 1`. -/
def diffFromCum {m : ℕ} (v : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  (if h : j.val < m then v ⟨j.val, h⟩ else 0) -
    (if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)

/-- `cumProb` is linear in its argument. -/
theorem cumProb_sub {m : ℕ} (p q : Fin (m + 1) → ℝ) (i : Fin m) :
    cumProb (p - q) i = cumProb p i - cumProb q i := by
  simp only [cumProb, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- `cumProb` preserves convex combinations. -/
theorem cumProb_convex {m : ℕ} (p q : Fin (m + 1) → ℝ) (a b : ℝ) (i : Fin m) :
    cumProb (a • p + b • q) i = a * cumProb p i + b * cumProb q i := by
  simp only [cumProb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Cumulative probabilities of a simplex point lie in `[0, 1]`. -/
theorem cumProb_mem_Icc {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ simplex (Fin (m + 1))) (i : Fin m) :
    cumProb p i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hp.1 j; exact le_rfl]
  · calc
      cumProb p i ≤ ∑ j : Fin (m + 1), p j :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hp.1 j]
      _ = 1 := hp.2

/-- Cumulative probabilities of a positive simplex point lie in `(0, 1)`. -/
theorem cumProb_mem_Ioo {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp : p ∈ positiveSimplex (Fin (m + 1))) (i : Fin m) :
    cumProb p i ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have hle : p ⟨0, Nat.succ_pos m⟩ ≤ cumProb p i := by
      unfold cumProb
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin (m + 1) ↦ if j.val ≤ i.val then p j else 0)
        (fun j _ ↦ by split_ifs <;> [exact (hp.1 j).le; exact le_rfl])
        (Finset.mem_univ (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)))
      exact (by simp : p ⟨0, Nat.succ_pos m⟩ =
        if (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val ≤ i.val then
          p ⟨0, Nat.succ_pos m⟩ else 0).trans_le hsingle
    exact (hp.1 ⟨0, Nat.succ_pos m⟩).trans_le hle
  · have hlast : p (Fin.last m) ≤ 1 - cumProb p i := by
      rw [← hp.2]
      have hsub : ∑ j : Fin (m + 1), (if j.val ≤ i.val then (0 : ℝ) else p j) =
          (∑ j : Fin (m + 1), p j) - cumProb p i := by
        simp only [cumProb, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [← hsub]
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin (m + 1) ↦ if j.val ≤ i.val then (0 : ℝ) else p j)
        (fun j _ ↦ by split_ifs <;> [exact le_rfl; exact (hp.1 j).le])
        (Finset.mem_univ (Fin.last m))
      simpa [Fin.last, not_le_of_gt i.isLt] using hsingle
    linarith [hp.1 (Fin.last m)]

/-- Cumulative probabilities are monotone for nonnegative vectors. -/
theorem monotone_cumProb {m : ℕ} {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    Monotone (cumProb p) := by
  intro i₁ i₂ hi
  exact Finset.sum_le_sum fun j _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hi) h2
    · exact hp j
    · exact le_rfl

/-- `cumProb` of a difference `diffFromCum v` recovers `v`. -/
theorem cumProb_diffFromCum {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    cumProb (diffFromCum v) i = v i := by
  let ext : ℕ → ℝ := fun k ↦ if h : k < m then v ⟨k, h⟩ else 0
  have hsum : ∀ n : ℕ, n ≤ m →
      (∑ j : Fin (n + 1), (ext j.val - if 0 < j.val then ext (j.val - 1) else 0)) = ext n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_pos, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih (Nat.le_of_succ_le hn)]
      ring
  have hconv : cumProb (diffFromCum v) i =
      ∑ j : Fin (i.val + 1), (ext j.val - if 0 < j.val then ext (j.val - 1) else 0) := by
    unfold cumProb diffFromCum
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun j : Fin (i.val + 1) ↦ (⟨j.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, by omega⟩, by simp, rfl⟩
    · intro j _
      have he1 : ext j.val = if h : j.val < m then v ⟨j.val, h⟩ else 0 := rfl
      have he2 : (if 0 < j.val then ext (j.val - 1) else 0) =
          if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0 := by
        split_ifs with h
        · simp [ext, show j.val - 1 < m by omega]
        · rfl
      rw [he1, he2]
  rw [hconv, hsum i.val i.isLt.le]
  simp [ext, i.isLt]

/-- The increments of `diffFromCum v` sum to zero. -/
theorem sum_diffFromCum {m : ℕ} (v : Fin m → ℝ) :
    ∑ j : Fin (m + 1), diffFromCum v j = 0 := by
  let ext : ℕ → ℝ := fun k ↦ if h : k < m then v ⟨k, h⟩ else 0
  have hsum : ∀ n : ℕ,
      (∑ j : Fin (n + 1), (ext j.val - if 0 < j.val then ext (j.val - 1) else 0)) = ext n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_pos, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih]
      ring
  have hconv : (∑ j : Fin (m + 1), diffFromCum v j) =
      ∑ j : Fin (m + 1), (ext j.val - if 0 < j.val then ext (j.val - 1) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold diffFromCum
    have he1 : ext j.val = if h : j.val < m then v ⟨j.val, h⟩ else 0 := rfl
    have he2 : (if 0 < j.val then ext (j.val - 1) else 0) =
        if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0 := by
      split_ifs with h
      · simp [ext, show j.val - 1 < m by omega]
      · rfl
    rw [he1, he2]
  rw [hconv, hsum m]
  simp [ext]

/-- Recovering a zero-sum vector from its cumulative coordinates. -/
theorem diffFromCum_cumProb {m : ℕ} {w : Fin (m + 1) → ℝ} (hw : ∑ j, w j = 0) :
    diffFromCum (cumProb w) = w := by
  funext j
  unfold diffFromCum
  by_cases hlt : j.val < m
  · by_cases hpos : 0 < j.val
    · simp only [hlt, hpos, ↓reduceDIte, cumProb, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin (m + 1),
          (if k.val ≤ j.val then w k else 0) -
            (if k.val ≤ j.val - 1 then w k else 0) =
            if k = j then w k else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          have hnle : ¬ k.val ≤ k.val - 1 := by omega
          simp [hnle]
        · have hne : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
          split_ifs with h1 h2 <;> [ring; omega; omega; ring]
      simp_rw [hterm]
      simp
    · have hj0 : j.val = 0 := by omega
      simp only [hlt, hpos, ↓reduceDIte, sub_zero, cumProb]
      have hterm : ∀ k : Fin (m + 1),
          (if k.val ≤ j.val then w k else 0) = if k = j then w k else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
          split_ifs with h1 <;> [omega; rfl]
      simp_rw [hterm]
      simp
  · have hjm : j.val = m := by omega
    by_cases hpos : 0 < j.val
    · simp only [hlt, hpos, ↓reduceDIte, zero_sub, cumProb]
      have hsum_eq : ∑ k : Fin (m + 1), (if k.val ≤ j.val - 1 then w k else 0) =
          (∑ k : Fin (m + 1), w k) - w j := by
        have hterm : ∀ k : Fin (m + 1),
            (if k.val ≤ j.val - 1 then w k else 0) = w k - (if k = j then w k else 0) := by
          intro k
          by_cases hkj : k = j
          · subst hkj
            have hnle : ¬ k.val ≤ k.val - 1 := by omega
            simp [hnle]
          · have hne : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
            split_ifs with h1 <;> [ring; omega]
        simp_rw [hterm]
        simp [Finset.sum_sub_distrib]
      rw [hsum_eq, hw]
      ring
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [hlt, hpos, ↓reduceDIte, sub_zero]
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      simpa using hw.symm

/-- Total-variation bound: `∑ⱼ |diffFromCum v j| ≤ 2 ∑ᵢ |v i|`. -/
theorem sum_abs_diffFromCum_le {m : ℕ} (v : Fin m → ℝ) :
    ∑ j : Fin (m + 1), |diffFromCum v j| ≤ 2 * ∑ i : Fin m, |v i| := by
  have htri : ∀ j : Fin (m + 1),
      |diffFromCum v j| ≤
        (if h : j.val < m then |v ⟨j.val, h⟩| else 0) +
        (if h : 0 < j.val then |v ⟨j.val - 1, by omega⟩| else 0) := by
    intro j
    unfold diffFromCum
    refine (abs_sub _ _).trans ?_
    apply add_le_add <;> (split_ifs <;> simp)
  have h1 : (∑ j : Fin (m + 1), if h : j.val < m then |v ⟨j.val, h⟩| else 0) =
      ∑ i : Fin m, |v i| := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : (∑ j : Fin (m + 1), if h : 0 < j.val then |v ⟨j.val - 1, by omega⟩| else 0) =
      ∑ i : Fin m, |v i| := by
    rw [Fin.sum_univ_succ]
    simp
  calc
    ∑ j : Fin (m + 1), |diffFromCum v j|
      ≤ ∑ j : Fin (m + 1),
          ((if h : j.val < m then |v ⟨j.val, h⟩| else 0) +
           (if h : 0 < j.val then |v ⟨j.val - 1, by omega⟩| else 0)) :=
        Finset.sum_le_sum fun j _ ↦ htri j
    _ = 2 * ∑ i : Fin m, |v i| := by
        rw [Finset.sum_add_distrib, h1, h2]
        ring

/-- Summation by parts on `Fin (m + 1)` using cumulative coordinates. -/
theorem sum_mul_diffFromCum {m : ℕ} (a : Fin (m + 1) → ℝ) (v : Fin m → ℝ) :
    ∑ j : Fin (m + 1), a j * diffFromCum v j =
      ∑ i : Fin m, (a i.castSucc - a i.succ) * v i := by
  unfold diffFromCum
  have h1 : (∑ j : Fin (m + 1), a j * if h : j.val < m then v ⟨j.val, h⟩ else 0) =
      ∑ i : Fin m, a i.castSucc * v i := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : (∑ j : Fin (m + 1),
      a j * if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) =
      ∑ i : Fin m, a i.succ * v i := by
    rw [Fin.sum_univ_succ]
    simp
  simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_mul]

/-- Summation by parts for a simplex pairing `∑ⱼ aⱼ pⱼ = aₘ + ∑ᵢ (aᵢ - aᵢ₊₁) Pᵢ`. -/
theorem sum_mul_eq_last_add_cumProb {m : ℕ} (a p : Fin (m + 1) → ℝ) (hp : ∑ j, p j = 1) :
    ∑ j : Fin (m + 1), a j * p j =
      a (Fin.last m) + ∑ i : Fin m, (a i.castSucc - a i.succ) * cumProb p i := by
  let w : Fin (m + 1) → ℝ := fun j ↦ p j - if j = Fin.last m then 1 else 0
  have hw_sum : ∑ j, w j = 0 := by
    simp [w, Finset.sum_sub_distrib, hp]
  have hw_cum : cumProb w = cumProb p := by
    funext i
    simp only [cumProb, w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2
    · subst h2; exact absurd h1 (not_le_of_gt i.isLt)
    · ring
    · rfl
  have hpw : ∀ j, p j = w j + if j = Fin.last m then 1 else 0 := fun j ↦ by simp [w]
  calc
    ∑ j : Fin (m + 1), a j * p j
      = ∑ j : Fin (m + 1), a j * (w j + if j = Fin.last m then 1 else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← hpw j]
    _ = (∑ j : Fin (m + 1), a j * w j) + a (Fin.last m) := by
        simp [mul_add, Finset.sum_add_distrib]
    _ = a (Fin.last m) + ∑ i : Fin m, (a i.castSucc - a i.succ) * cumProb p i := by
        have hd := diffFromCum_cumProb hw_sum
        rw [hw_cum] at hd
        rw [← hd, sum_mul_diffFromCum]
        ring

/-! ## Cumulative paired entropy and sharp `ℓ₁` conditioning (O-04) -/

/-- Negative cumulative paired Shannon entropy `R(p) = ∑ᵢ dᵢ binNegEntropy(Pᵢ)`. -/
noncomputable def cumEntropy {m : ℕ} (d : Fin m → ℝ) (p : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, d i * binNegEntropy (cumProb p i)

/-- Bregman divergence of `cumEntropy` at a reference point with interior
cumulative probabilities. -/
noncomputable def cumEntropyBregman {m : ℕ} (d : Fin m → ℝ)
    (p q : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, d i * binBregman (cumProb p i) (cumProb q i)

/-- `cumEntropy` is bounded between `-S log 2` and `0` on the simplex. -/
theorem cumEntropy_mem_Icc {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {p : Fin (m + 1) → ℝ} (hp : p ∈ simplex (Fin (m + 1))) :
    cumEntropy d p ∈ Icc (-(∑ i : Fin m, d i) * Real.log 2) 0 := by
  constructor
  · have hbound : ∑ i : Fin m, d i * (-Real.log 2) ≤ cumEntropy d p :=
      Finset.sum_le_sum fun i _ ↦ by
        have hc := cumProb_mem_Icc hp i
        exact mul_le_mul_of_nonneg_left (neg_log_two_le_binNegEntropy hc.1 hc.2) (hd i)
    have hsum : ∑ i : Fin m, d i * (-Real.log 2) = -(∑ i : Fin m, d i) * Real.log 2 := by
      rw [← Finset.sum_mul]; ring
    linarith
  · exact Finset.sum_nonpos fun i _ ↦ by
      have hc := cumProb_mem_Icc hp i
      exact mul_nonpos_of_nonneg_of_nonpos (hd i) (binNegEntropy_nonpos hc.1 hc.2)

/-- Ambient gradient of `cumEntropy` at a point with strictly interior
cumulative probabilities, written as a `Fin (m + 1) → ℝ` covector. -/
noncomputable def cumEntropyGrad {m : ℕ} (d : Fin m → ℝ)
    (q : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if j.val ≤ i.val then d i * binLogit (cumProb q i) else 0

/-- `cumEntropyBregman` equals the exact first-order Bregman remainder
`R(p) - R(q) - ⟨∇R(q), p - q⟩`. -/
theorem cumEntropyBregman_eq_bregman {m : ℕ} (d : Fin m → ℝ)
    (p q : Fin (m + 1) → ℝ) :
    cumEntropyBregman d p q =
      cumEntropy d p - cumEntropy d q -
        ∑ j : Fin (m + 1), cumEntropyGrad d q j * (p j - q j) := by
  have hlin : (∑ j : Fin (m + 1), cumEntropyGrad d q j * (p j - q j)) =
      ∑ i : Fin m, d i * binLogit (cumProb q i) * (cumProb p i - cumProb q i) := by
    simp only [cumEntropyGrad, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← cumProb_sub]
    unfold cumProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hlin]
  unfold cumEntropyBregman cumEntropy binBregman
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]

/-- The sharp `ℓ₁` strong-convexity constant `μ(d) = (∑ᵢ dᵢ⁻¹)⁻¹`. -/
noncomputable def sharpL1Constant {m : ℕ} (d : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, (d i)⁻¹)⁻¹

/-- Weighted Cauchy–Schwarz relating the `ℓ₁` norm to the natural cumulative norm. -/
theorem l1_sq_le_four_mul_sum_inv_mul_cumNormSq {m : ℕ} {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {p q : Fin (m + 1) → ℝ} (hsum : ∑ j, p j = ∑ j, q j) :
    (∑ j : Fin (m + 1), |p j - q j|) ^ 2 ≤
      4 * (∑ i : Fin m, (d i)⁻¹) *
        (∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2) := by
  let v : Fin m → ℝ := fun i ↦ cumProb p i - cumProb q i
  have hzero : ∑ j, (p j - q j) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have htv : (∑ j : Fin (m + 1), |p j - q j|) ≤ 2 * ∑ i : Fin m, |v i| := by
    have heq : diffFromCum v = p - q := by
      have : v = cumProb (p - q) := funext fun i ↦ (cumProb_sub p q i).symm
      rw [this]
      exact diffFromCum_cumProb hzero
    simpa [heq, Pi.sub_apply] using sum_abs_diffFromCum_le v
  have hcs : (∑ i : Fin m, |v i|) ^ 2 ≤
      (∑ i : Fin m, (d i)⁻¹) * (∑ i : Fin m, d i * (v i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun i ↦ (Real.sqrt (d i))⁻¹)
      (g := fun i ↦ Real.sqrt (d i) * |v i|)
    have hfg : ∀ i : Fin m,
        (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i) * |v i|) = |v i| := by
      intro i
      field_simp [(Real.sqrt_pos.mpr (hd i)).ne']
    have hf : ∀ i : Fin m, ((Real.sqrt (d i))⁻¹) ^ 2 = (d i)⁻¹ := by
      intro i
      rw [inv_pow, Real.sq_sqrt (hd i).le]
    have hg : ∀ i : Fin m, (Real.sqrt (d i) * |v i|) ^ 2 = d i * (v i) ^ 2 := by
      intro i
      rw [mul_pow, Real.sq_sqrt (hd i).le, sq_abs]
    simpa only [hfg, hf, hg] using h
  have htv_sq : (∑ j : Fin (m + 1), |p j - q j|) ^ 2 ≤ (2 * ∑ i : Fin m, |v i|) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htv 2
  nlinarith

/-- **O-04 (lower bound, Bregman form).** On the simplex, the cumulative paired
entropy has `ℓ₁` Bregman curvature at least `μ(d) = (∑ᵢ dᵢ⁻¹)⁻¹` at every
reference point with strictly interior cumulative probabilities. -/
theorem cumEntropyBregman_ge_l1_sq {m : ℕ} {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {p q : Fin (m + 1) → ℝ}
    (hp : p ∈ simplex (Fin (m + 1))) (hq : q ∈ simplex (Fin (m + 1)))
    (hq_int : ∀ i, cumProb q i ∈ Ioo (0 : ℝ) 1) :
    sharpL1Constant d / 2 * (∑ j : Fin (m + 1), |p j - q j|) ^ 2 ≤
      cumEntropyBregman d p q := by
  by_cases hm : m = 0
  · subst hm
    have hp0 : p 0 = 1 := by simpa using hp.2
    have hq0 : q 0 = 1 := by simpa using hq.2
    simp [hp0, hq0, cumEntropyBregman]
  · have hpos_inv : 0 < ∑ i : Fin m, (d i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hd i))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩)
    have hsum_pq : ∑ j, p j = ∑ j, q j := hp.2.trans hq.2.symm
    have hcs := l1_sq_le_four_mul_sum_inv_mul_cumNormSq hd hsum_pq
    have hcurv : 2 * (∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2) ≤
        cumEntropyBregman d p q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        have hc := cumProb_mem_Icc hp i
        have h := mul_le_mul_of_nonneg_left
          (two_mul_sq_le_binBregman hc.1 hc.2 (hq_int i).1 (hq_int i).2) (hd i).le
        linarith
    have hmu : sharpL1Constant d / 2 * (∑ j : Fin (m + 1), |p j - q j|) ^ 2 ≤
        2 * (∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2) := by
      unfold sharpL1Constant
      have hmul := mul_le_mul_of_nonneg_left hcs
        (show 0 ≤ (∑ i : Fin m, (d i)⁻¹)⁻¹ / 2 by positivity)
      calc
        _ ≤ (∑ i : Fin m, (d i)⁻¹)⁻¹ / 2 *
            (4 * (∑ i : Fin m, (d i)⁻¹) *
              ∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2) := hmul
        _ = 2 * ∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2 := by
            field_simp [hpos_inv.ne']
            ring
    exact hmu.trans hcurv

/-- **O-04 (lower bound, closed-domain strong convexity).** Holds on the entire
closed simplex, including boundary points. -/
theorem cumEntropy_strongConvex_l1 {m : ℕ} {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {p q : Fin (m + 1) → ℝ}
    (hp : p ∈ simplex (Fin (m + 1))) (hq : q ∈ simplex (Fin (m + 1)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cumEntropy d ((1 - t) • p + t • q) ≤
      (1 - t) * cumEntropy d p + t * cumEntropy d q -
        sharpL1Constant d / 2 * t * (1 - t) *
          (∑ j : Fin (m + 1), |p j - q j|) ^ 2 := by
  have h1 : cumEntropy d ((1 - t) • p + t • q) ≤
      (1 - t) * cumEntropy d p + t * cumEntropy d q -
        2 * t * (1 - t) * ∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2 := by
    simp only [cumEntropy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [cumProb_convex]
    have hpi := cumProb_mem_Icc hp i
    have hqi := cumProb_mem_Icc hq i
    have h := mul_le_mul_of_nonneg_left
      (binNegEntropy_convex_strong hpi.1 hpi.2 hqi.1 hqi.2 ht0 ht1) (hd i).le
    nlinarith
  by_cases hm : m = 0
  · subst hm
    have hp0 : p 0 = 1 := by simpa using hp.2
    have hq0 : q 0 = 1 := by simpa using hq.2
    simp [hp0, hq0, cumEntropy]
  · have hpos_inv : 0 < ∑ i : Fin m, (d i)⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hd i))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩)
    have hsum_pq : ∑ j, p j = ∑ j, q j := hp.2.trans hq.2.symm
    have hcs := l1_sq_le_four_mul_sum_inv_mul_cumNormSq hd hsum_pq
    have hcoeff : 0 ≤ sharpL1Constant d / 2 * t * (1 - t) := by
      unfold sharpL1Constant
      exact mul_nonneg (mul_nonneg (by positivity) ht0) (sub_nonneg.mpr ht1)
    have hterm : sharpL1Constant d / 2 * t * (1 - t) *
        (∑ j : Fin (m + 1), |p j - q j|) ^ 2 ≤
        2 * t * (1 - t) * ∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs hcoeff
      calc
        _ ≤ sharpL1Constant d / 2 * t * (1 - t) *
            (4 * (∑ i : Fin m, (d i)⁻¹) *
              ∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2) := hmul
        _ = 2 * t * (1 - t) * ∑ i : Fin m, d i * (cumProb p i - cumProb q i) ^ 2 := by
            unfold sharpL1Constant
            field_simp [hpos_inv.ne']
            ring
    linarith

/-- **O-04 (sharpness).** For every `m ≥ 1`, every positive spacing vector `d`,
and every `ε > 0`, there exist distinct points `p, q` in the positive simplex
whose Bregman ratio is at most `sharpL1Constant d + ε`. -/
theorem cumEntropyBregman_sharp_l1 {m : ℕ} (hm : 0 < m) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Fin (m + 1) → ℝ,
      p ∈ positiveSimplex (Fin (m + 1)) ∧ q ∈ positiveSimplex (Fin (m + 1)) ∧ p ≠ q ∧
      cumEntropyBregman d p q ≤
        (sharpL1Constant d + ε) / 2 * (∑ j : Fin (m + 1), |p j - q j|) ^ 2 := by
  let Sinv : ℝ := ∑ i : Fin m, (d i)⁻¹
  have hSinv : 0 < Sinv :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hd i))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  let μ : ℝ := Sinv⁻¹
  have hμ : 0 < μ := inv_pos.mpr hSinv
  -- Choose δ ∈ (0, 1/4] so that (1/4 - δ²)⁻¹ ≤ 4 * (1 + ε / μ).
  let δ : ℝ := min (1 / 4) (Real.sqrt (ε / (4 * (μ + ε))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_h : δ < 1 / 2 := by linarith
  have hδ_sq : δ ^ 2 ≤ ε / (4 * (μ + ε)) := by
    have hle : δ ≤ Real.sqrt (ε / (4 * (μ + ε))) := min_le_right _ _
    calc
      δ ^ 2 ≤ (Real.sqrt (ε / (4 * (μ + ε)))) ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
      _ = ε / (4 * (μ + ε)) := Real.sq_sqrt (by positivity)
  have hcurv_cap : (1 / 4 - δ ^ 2)⁻¹ ≤ 4 * (μ + ε) / μ := by
    have hden_pos : 0 < 1 / 4 - δ ^ 2 := by nlinarith
    have hlow : μ / (4 * (μ + ε)) ≤ 1 / 4 - δ ^ 2 := by
      have : 1 / 4 - ε / (4 * (μ + ε)) = μ / (4 * (μ + ε)) := by
        field_simp [(add_pos hμ hε).ne']
        ring
      linarith
    calc
      (1 / 4 - δ ^ 2)⁻¹ ≤ (μ / (4 * (μ + ε)))⁻¹ := inv_anti₀ (by positivity) hlow
      _ = 4 * (μ + ε) / μ := by field_simp [hμ.ne', (add_pos hμ hε).ne']
  -- Strictly increasing cumulative probabilities Qᵢ ∈ (1/2 - δ/2, 1/2 + δ/2).
  let Q : Fin m → ℝ := fun i ↦
    1 / 2 + δ / 2 * (2 * ((i.val : ℝ) + 1) / ((m : ℝ) + 1) - 1)
  have hgap : ∀ i : Fin m, (i.val : ℝ) + 1 < (m : ℝ) + 1 := by
    intro i; exact_mod_cast Nat.add_lt_add_right i.isLt 1
  have hQ_mid : ∀ i : Fin m, Q i ∈ Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2) := by
    intro i
    have hpos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < 2 * ((i.val : ℝ) + 1) / ((m : ℝ) + 1) := by positivity
    have hdiv_lt : 2 * ((i.val : ℝ) + 1) / ((m : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hgap i]
    constructor <;> dsimp [Q] <;> nlinarith
  have hQ_step : ∀ j : Fin (m + 1),
      δ / ((m : ℝ) + 1) ≤
        (if h : j.val < m then Q ⟨j.val, h⟩ else 1) -
          (if h : 0 < j.val then Q ⟨j.val - 1, by omega⟩ else 0) := by
    intro j
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    by_cases hlt : j.val < m
    · by_cases hpos : 0 < j.val
      · simp only [hlt, hpos, ↓reduceDIte, Q]
        have hcast : ((j.val - 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hpos
        rw [hcast]
        have : (δ / 2 * (2 * ((j.val : ℝ) + 1) / ((m : ℝ) + 1) - 1)) -
            (δ / 2 * (2 * (j.val : ℝ) / ((m : ℝ) + 1) - 1)) = δ / ((m : ℝ) + 1) := by
          field_simp [hm1.ne']; ring
        linarith
      · simp only [hlt, hpos, ↓reduceDIte, sub_zero]
        have hlo := (hQ_mid ⟨j.val, hlt⟩).1
        have hdiv : δ / ((m : ℝ) + 1) ≤ δ / 2 :=
          div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hm2
        linarith
    · have hpos : 0 < j.val := by omega
      simp only [hlt, hpos, ↓reduceDIte]
      have hhi := (hQ_mid ⟨j.val - 1, by omega⟩).2
      have hdiv : δ / ((m : ℝ) + 1) ≤ δ / 2 :=
        div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hm2
      linarith
  -- Alternating perturbation v₀ᵢ = (-1)ⁱ / dᵢ achieves equality in TV and CS.
  let v0 : Fin m → ℝ := fun i ↦ ((-1 : ℝ) ^ i.val) / d i
  have hdv0_abs : ∀ j : Fin (m + 1), |diffFromCum v0 j| ≤ 2 * Sinv := by
    intro j
    have hv_le : ∀ i : Fin m, |v0 i| ≤ Sinv := fun i ↦ by
      have : |v0 i| = (d i)⁻¹ := by
        simp [v0, abs_div, abs_of_pos (hd i), one_div]
      rw [this]
      exact Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hd k).le) (Finset.mem_univ i)
    unfold diffFromCum
    refine (abs_sub _ _).trans ?_
    have h1 : |if h : j.val < m then v0 ⟨j.val, h⟩ else 0| ≤ Sinv := by
      split_ifs with h <;> [exact hv_le _; simp [hSinv.le]]
    have h2 : |if h : 0 < j.val then v0 ⟨j.val - 1, by omega⟩ else 0| ≤ Sinv := by
      split_ifs with h <;> [exact hv_le _; simp [hSinv.le]]
    linarith
  have htv_eq : ∑ j : Fin (m + 1), |diffFromCum v0 j| = 2 * Sinv := by
    have hterm : ∀ j : Fin (m + 1), |diffFromCum v0 j| =
        (if h : j.val < m then (d ⟨j.val, h⟩)⁻¹ else 0) +
        (if h : 0 < j.val then (d ⟨j.val - 1, by omega⟩)⁻¹ else 0) := by
      intro j
      unfold diffFromCum v0
      by_cases hlt : j.val < m
      · by_cases hpos : 0 < j.val
        · simp only [hlt, hpos, ↓reduceDIte]
          have hpow : (-1 : ℝ) ^ (j.val - 1) = -((-1 : ℝ) ^ j.val) := by
            have : j.val = (j.val - 1) + 1 := (Nat.sub_add_cancel hpos).symm
            conv_rhs => rw [this, pow_succ]
            ring
          rw [hpow]
          have hfact : (-1 : ℝ) ^ j.val / d ⟨j.val, hlt⟩ -
              -(-1 : ℝ) ^ j.val / d ⟨j.val - 1, by omega⟩ =
              (-1 : ℝ) ^ j.val * ((d ⟨j.val, hlt⟩)⁻¹ + (d ⟨j.val - 1, by omega⟩)⁻¹) := by
            ring
          rw [hfact, abs_mul]
          simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact abs_of_nonneg (add_nonneg (inv_nonneg.mpr (hd _).le) (inv_nonneg.mpr (hd _).le))
        · simp only [hlt, hpos, ↓reduceDIte, sub_zero, add_zero, abs_div, abs_pow,
            abs_neg, abs_one, one_pow, abs_of_pos (hd _), one_div]
      · by_cases hpos : 0 < j.val
        · simp only [hlt, hpos, ↓reduceDIte, zero_sub, abs_neg, zero_add, abs_div, abs_pow,
            abs_one, one_pow, abs_of_pos (hd _), one_div]
        · omega
    have h1 : (∑ j : Fin (m + 1), if h : j.val < m then (d ⟨j.val, h⟩)⁻¹ else 0) = Sinv := by
      rw [Fin.sum_univ_castSucc]
      simp [Sinv]
    have h2 : (∑ j : Fin (m + 1),
        if h : 0 < j.val then (d ⟨j.val - 1, by omega⟩)⁻¹ else 0) = Sinv := by
      rw [Fin.sum_univ_succ]
      simp [Sinv]
    simp only [hterm, Finset.sum_add_distrib, h1, h2]
    ring
  have hnorm_eq : ∑ i : Fin m, d i * (v0 i) ^ 2 = Sinv := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v0, div_pow, ← pow_mul]
    have heven : (-1 : ℝ) ^ (i.val * 2) = 1 := by
      rw [mul_comm, pow_mul]; norm_num
    rw [heven]
    field_simp [(hd i).ne']
  -- Step size t keeps both p, q positive and P, Q in [1/2 - δ, 1/2 + δ].
  let t : ℝ := δ / (4 * ((m : ℝ) + 1) * Sinv)
  have ht_pos : 0 < t := by positivity
  let q : Fin (m + 1) → ℝ := fun j ↦
    (if h : j.val < m then Q ⟨j.val, h⟩ else 1) -
      (if h : 0 < j.val then Q ⟨j.val - 1, by omega⟩ else 0)
  let p : Fin (m + 1) → ℝ := fun j ↦ q j + t * diffFromCum v0 j
  have hq_pos : ∀ j, 0 < q j := fun j ↦
    lt_of_lt_of_le (by positivity : 0 < δ / ((m : ℝ) + 1)) (hQ_step j)
  have hq_sum : ∑ j, q j = 1 := by
    have h1 : (∑ j : Fin (m + 1), if h : j.val < m then Q ⟨j.val, h⟩ else 1) =
        (∑ i : Fin m, Q i) + 1 := by
      rw [Fin.sum_univ_castSucc]
      simp
    have h2 : (∑ j : Fin (m + 1), if h : 0 < j.val then Q ⟨j.val - 1, by omega⟩ else 0) =
        ∑ i : Fin m, Q i := by
      rw [Fin.sum_univ_succ]
      simp
    simp only [q, Finset.sum_sub_distrib, h1, h2]
    ring
  have hq_mem : q ∈ positiveSimplex (Fin (m + 1)) := ⟨hq_pos, hq_sum⟩
  have hq_cum : cumProb q = Q := by
    let w : Fin (m + 1) → ℝ := fun j ↦ q j - if j = Fin.last m then 1 else 0
    have hw_eq : w = diffFromCum Q := by
      funext j
      simp only [w, q, diffFromCum]
      by_cases hlt : j.val < m
      · have hne : j ≠ Fin.last m := fun h ↦ by
          have : j.val = m := by simpa [Fin.last] using congrArg Fin.val h
          omega
        simp [hlt, hne]
      · have heq : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
        simp [heq]
    have hcum_w : cumProb w = Q := by rw [hw_eq]; exact funext (cumProb_diffFromCum Q)
    funext i
    rw [← congrFun hcum_w i]
    simp only [cumProb, w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2
    · subst h2; exact absurd h1 (not_le_of_gt i.isLt)
    · ring
    · rfl
  have hp_pos : ∀ j, 0 < p j := by
    intro j
    have hstep := hQ_step j
    have hpert : |t * diffFromCum v0 j| ≤ δ / (2 * ((m : ℝ) + 1)) := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc
        t * |diffFromCum v0 j| ≤ t * (2 * Sinv) :=
          mul_le_mul_of_nonneg_left (hdv0_abs j) ht_pos.le
        _ = δ / (2 * ((m : ℝ) + 1)) := by
            dsimp [t]; field_simp [hSinv.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
    have hneg := (abs_le.mp hpert).1
    have hhalf : δ / (2 * ((m : ℝ) + 1)) < δ / ((m : ℝ) + 1) := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have heq : δ / (2 * ((m : ℝ) + 1)) = (δ / ((m : ℝ) + 1)) / 2 := by
        field_simp [hm1.ne']
      rw [heq]
      linarith [div_pos hδ_pos hm1]
    dsimp [p, q]
    linarith
  have hp_sum : ∑ j, p j = 1 := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, sum_diffFromCum,
      mul_zero, add_zero]
  have hp_mem : p ∈ positiveSimplex (Fin (m + 1)) := ⟨hp_pos, hp_sum⟩
  have hp_cum : ∀ i : Fin m, cumProb p i = Q i + t * v0 i := by
    intro i
    have hsub : p - q = t • diffFromCum v0 := by
      funext j; simp [p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := cumProb_sub p q i
    have hzero_vec : t • diffFromCum v0 =
        t • diffFromCum v0 + (0 : ℝ) • (0 : Fin (m + 1) → ℝ) := by simp
    rw [hsub, hzero_vec, cumProb_convex, cumProb_diffFromCum] at this
    rw [congrFun hq_cum i] at this
    linarith
  have hQ_in : ∀ i : Fin m, cumProb q i ∈ Icc (1 / 2 - δ) (1 / 2 + δ) := by
    intro i
    rw [congrFun hq_cum i]
    exact ⟨by linarith [(hQ_mid i).1], by linarith [(hQ_mid i).2]⟩
  have hP_in : ∀ i : Fin m, cumProb p i ∈ Icc (1 / 2 - δ) (1 / 2 + δ) := by
    intro i
    rw [hp_cum i]
    have hv_le : |v0 i| ≤ Sinv := by
      simp only [v0, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (hd i), one_div]
      exact Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hd k).le) (Finset.mem_univ i)
    have htv : |t * v0 i| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc
        t * |v0 i| ≤ t * Sinv := mul_le_mul_of_nonneg_left hv_le ht_pos.le
        _ = δ / (4 * ((m : ℝ) + 1)) := by
            dsimp [t]; field_simp [hSinv.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']
        _ ≤ δ / 2 := div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith)
    have ⟨hlo, hhi⟩ := abs_le.mp htv
    exact ⟨by linarith [(hQ_mid i).1], by linarith [(hQ_mid i).2]⟩
  have hl1_eq : ∑ j : Fin (m + 1), |p j - q j| = 2 * t * Sinv := by
    have : ∀ j, |p j - q j| = t * |diffFromCum v0 j| := fun j ↦ by
      simp [p, abs_mul, abs_of_pos ht_pos]
    simp only [this, ← Finset.mul_sum, htv_eq]
    ring
  have hne : p ≠ q := by
    intro heq
    have : ∑ j : Fin (m + 1), |p j - q j| = 0 := by simp [heq]
    rw [hl1_eq] at this
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht_pos) hSinv]
  refine ⟨p, q, hp_mem, hq_mem, hne, ?_⟩
  have hbreg : cumEntropyBregman d p q ≤
      (1 / 4 - δ ^ 2)⁻¹ / 2 * (t ^ 2 * Sinv) := by
    unfold cumEntropyBregman
    calc
      ∑ i : Fin m, d i * binBregman (cumProb p i) (cumProb q i)
        ≤ ∑ i : Fin m, d i * ((1 / 4 - δ ^ 2)⁻¹ / 2 * (cumProb p i - cumProb q i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (binBregman_le_of_mem_mid hδ_pos.le hδ_lt_h (hP_in i) (hQ_in i)) (hd i).le
      _ = (1 / 4 - δ ^ 2)⁻¹ / 2 * ∑ i : Fin m, d i * (t * v0 i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hp_cum i, congrFun hq_cum i]
          ring
      _ = (1 / 4 - δ ^ 2)⁻¹ / 2 * (t ^ 2 * Sinv) := by
          have : ∑ i : Fin m, d i * (t * v0 i) ^ 2 = t ^ 2 * Sinv := by
            rw [← hnorm_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [this]
  calc
    cumEntropyBregman d p q
      ≤ (1 / 4 - δ ^ 2)⁻¹ / 2 * (t ^ 2 * Sinv) := hbreg
    _ ≤ (4 * (μ + ε) / μ) / 2 * (t ^ 2 * Sinv) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (μ + ε) / 2 * (2 * t * Sinv) ^ 2 := by
        dsimp [μ]; field_simp [hSinv.ne']; ring
    _ = (sharpL1Constant d + ε) / 2 * (∑ j : Fin (m + 1), |p j - q j|) ^ 2 := by
        rw [hl1_eq]; rfl

/-- **O-04 (optimality).** No constant strictly larger than `sharpL1Constant d`
can satisfy the `ℓ₁` Bregman lower bound on the positive simplex. -/
theorem le_sharpL1Constant_of_bregman_lb {m : ℕ} (hm : 0 < m) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {μ' : ℝ}
    (h : ∀ p ∈ positiveSimplex (Fin (m + 1)), ∀ q ∈ positiveSimplex (Fin (m + 1)),
      μ' / 2 * (∑ j : Fin (m + 1), |p j - q j|) ^ 2 ≤ cumEntropyBregman d p q) :
    μ' ≤ sharpL1Constant d := by
  by_contra hgt
  have hε : 0 < (μ' - sharpL1Constant d) / 2 := by linarith
  obtain ⟨p, q, hp, hq, hne, hup⟩ := cumEntropyBregman_sharp_l1 hm hd hε
  have hlow := h p hp q hq
  have hl1_pos : 0 < ∑ j : Fin (m + 1), |p j - q j| := by
    have ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hj))
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (p k - q k)) (Finset.mem_univ j))
  have hsq_pos : 0 < (∑ j : Fin (m + 1), |p j - q j|) ^ 2 := sq_pos_of_pos hl1_pos
  nlinarith

/-- On a uniform grid of span `S` with `m + 1` sites (`m ≥ 1`), the sharp `ℓ₁`
strong-convexity constant equals `S / m²`. -/
theorem sharpL1Constant_uniform {m : ℕ} (hm : 0 < m) (S : ℝ) :
    sharpL1Constant (fun _ : Fin m ↦ S / (m : ℝ)) = S / (m : ℝ) ^ 2 := by
  unfold sharpL1Constant
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_div]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hS : S = 0
  · subst hS; simp
  · field_simp [hm_ne, hS]

end OptimizationDynamics.OrderedSimplex
