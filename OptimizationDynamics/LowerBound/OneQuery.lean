/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# An unrestricted first-order oracle bound at one query

Two quadratics can give an identical value and derivative at the first
query while their minimizers differ. The algorithm may use any output
rule for the observed pair, including rules with no span restriction.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

/-- A deterministic rule given the value and derivative at a single query
has a positive worst-case objective gap on the smooth strongly convex class.
This differs from [nesterov2018] by using a two-instance argument in dimension
one at a single query, and allowing arbitrary output after the oracle call. -/
@[main_result, cite nesterov2018 "Oracle lower bounds for smooth strongly convex minimization"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := anyFirstOrder) (mode := lowerBound)
    (rate := "After one query, objective gap ≥ μ R² (1 − √(μ/L))² / 2")]
theorem smoothStronglyConvex_one_query_lower_bound
    (output : ℝ × ℝ → ℝ) (x₀ : ℝ) {L : NNReal} {μ R : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ (L : ℝ)) (hR : 0 < R) :
    ∃ (f g : ℝ → ℝ) (p : ℝ), StrongConvexOn univ μ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧
      IsMinOn f univ p ∧ |p - x₀| ≤ R ∧
      μ * R ^ 2 * (1 - Real.sqrt (μ / (L : ℝ))) ^ 2 / 2 ≤ f (output (f x₀, g x₀)) - f p := by
  let f (c z : ℝ) := c / 2 * (z - x₀) ^ 2 - μ * R * (z - x₀)
  let g (c z : ℝ) := c * (z - x₀) - μ * R
  let p (c : ℝ) := x₀ + μ * R / c
  let z := output (0, -(μ * R))
  let s := Real.sqrt (μ / (L : ℝ))
  have hL : 0 < (L : ℝ) := hμ.trans_le hμL
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hs' : s ^ 2 = μ / (L : ℝ) := Real.sq_sqrt (div_nonneg hμ.le hL.le)
  have hs1 : s ≤ 1 := by
    rw [← sq_le_sq₀ hs.le zero_le_one, hs', one_pow, div_le_one hL]
    exact hμL
  have hGap (c : ℝ) (hc : 0 < c) (u : ℝ) : f c u - f c (p c) = c / 2 * (u - p c) ^ 2 := by
    dsimp only [p, f]
    field_simp [hc.ne']
    ring
  have hInstance (c : ℝ) (hcμ : μ ≤ c) (hcL : c ≤ (L : ℝ))
      (hgap : μ * R ^ 2 * (1 - s) ^ 2 / 2 ≤ c / 2 * (z - p c) ^ 2) :
      ∃ (f g : ℝ → ℝ) (p : ℝ), StrongConvexOn univ μ f ∧
        (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧
        IsMinOn f univ p ∧ |p - x₀| ≤ R ∧
        μ * R ^ 2 * (1 - s) ^ 2 / 2 ≤ f (output (f x₀, g x₀)) - f p := by
    have hc : 0 < c := hμ.trans_le hcμ
    refine ⟨f c, g c, p c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨convex_univ, ?_⟩
      intro u _ v _ a b ha hb hab
      have hb' : b = 1 - a := by linarith only [hab]
      subst b
      simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      nlinarith only [mul_nonneg (mul_nonneg ha hb)
        (mul_nonneg (sub_nonneg.mpr hcμ) (sq_nonneg (u - v)))]
    · intro u
      have h : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 u := (hasDerivAt_id' u).sub_const x₀
      have hh : HasDerivAt (f c) (g c u) u := by
        convert HasDerivAt.sub ((h.pow 2).const_mul (c / 2)) (h.const_mul (μ * R)) using 1
        simp only [g, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        ring
      convert hh.hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro w
      simp
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [Real.dist_eq, Real.dist_eq, show g c u - g c v = c * (u - v) by dsimp [g]; ring,
        abs_mul, abs_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_right hcL (abs_nonneg _)
    · intro u _
      change f c (p c) ≤ f c u
      rw [← sub_nonneg, hGap c hc u]
      positivity
    · dsimp only [p]
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_iff₀ hc]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcμ hR.le
    · have hquery : (f c x₀, g c x₀) = (0, -(μ * R)) := by simp [f, g]
      rw [hquery]
      exact hgap.trans_eq (hGap c hc z).symm
  have hSep : p μ - p (L : ℝ) = R * (1 - s ^ 2) := by
    dsimp only [p]
    rw [hs']
    field_simp [hμ.ne', hL.ne']
    ring
  rcases le_or_gt (μ * R ^ 2 * (1 - s) ^ 2 / 2) (μ / 2 * (z - p μ) ^ 2) with h | h
  · exact hInstance μ le_rfl hμL h
  apply hInstance (L : ℝ) hμL le_rfl
  by_contra! h'
  have hb : |z - p μ| < R * (1 - s) := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
    apply lt_of_mul_lt_mul_left _ hμ.le
    nlinarith only [h]
  have ha : |z - p (L : ℝ)| < s * (R * (1 - s)) := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow]
    apply lt_of_mul_lt_mul_left _ hL.le
    have he : (L : ℝ) * s ^ 2 = μ := by rw [hs']; field_simp
    nlinarith only [h', congrArg (fun q : ℝ ↦ q * (R ^ 2 * (1 - s) ^ 2)) he]
  have htri := abs_add_le (p μ - z) (z - p (L : ℝ))
  rw [sub_add_sub_cancel, abs_sub_comm (p μ) z, hSep] at htri
  have hnonneg : 0 ≤ R * (1 - s ^ 2) := mul_nonneg hR.le (by nlinarith only [hs.le, hs1])
  rw [abs_of_nonneg hnonneg] at htri
  nlinarith only [ha, hb, htri]

@[deprecated (since := "2026-12-13")]
alias exists_stronglyConvex_lowerBound_oneQuery :=
  smoothStronglyConvex_one_query_lower_bound

@[deprecated (since := "2026-12-13")]
alias smoothStronglyConvex_oneQueryLowerBound :=
  OptimizationDynamics.smoothStronglyConvex_one_query_lower_bound

end OptimizationDynamics
