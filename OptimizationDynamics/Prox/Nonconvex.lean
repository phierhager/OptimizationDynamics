/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Selected and adapted from PaperLib/Optimization/Nonconvex/ProximalAlternating/Basic.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026q]).
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: existing effective-domain proximalPoints, proper normed groups for existence,
mathlib lower-semicontinuity and compact minima, shared subgradients, and pinned toolchain.
-/

module

public import OptimizationDynamics.Prox.Convex
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed nonconvex proximal points and their subgradients

The existing `proximalPoints` definition is used with the real values of an extended-real
function on its effective domain. Convexity, uniqueness and closedness of that domain are
not assumed. Positive parameters and a proper lower-semicontinuous, real-bounded-below
objective give actual minimizers on proper normed groups.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Prox

open OptimizationDynamics.VariationalAnalysis

section Existence

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- **Nonconvex proximal minimizer existence.** A proper lower-semicontinuous extended-real
function bounded below by a real constant has an actual proximal point at every center and
positive parameter, in the existing effective-domain representation.
This differs from [paperlib2026q] by using `proximalPoints` on proper normed groups, replacing
the source's finite-dimensional and foreign-resolvent dependencies with existing mathlib
compact-minimum and lower-semicontinuity APIs. The effective domain need not be closed. -/
@[main_result, cite paperlib2026q (relation := adapted)]
theorem nonempty_proximalPoints_toReal_of_lowerSemicontinuous
    {g : E → EReal} {γ : ℝ} (hγ : 0 < γ) (hbot : ∀ z, g z ≠ ⊥)
    (hex : ∃ z, g z ≠ ⊤) (hlsc : LowerSemicontinuous g)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ g z) (x : E) :
    (proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} x).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hex
  obtain ⟨m, hm⟩ := hbdd
  let q : E → ℝ := fun z ↦ dist x z ^ 2 / (2 * γ)
  let Φ : E → EReal := fun z ↦ g z + (q z : EReal)
  have hq : Continuous q := by fun_prop
  have hqE : Continuous (fun z ↦ (q z : EReal)) := continuous_coe_real_ereal.comp hq
  have hΦ : LowerSemicontinuous Φ := hlsc.add'
    hqE.lowerSemicontinuous fun z ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  let c : ℝ := (g z₀).toReal + q z₀
  have hΦz₀ : Φ z₀ = (c : EReal) := by
    rw [show Φ z₀ = g z₀ + (q z₀ : EReal) from rfl,
      ← EReal.coe_toReal hz₀ (hbot z₀), ← EReal.coe_add]
  let R := max (dist x z₀) (Real.sqrt (max 0 (2 * γ * (c - m))) + 1)
  have hz₀ball : z₀ ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_comm]
    exact le_max_left _ _
  obtain ⟨y, _, hmin⟩ := (hΦ.lowerSemicontinuousOn _).exists_isMinOn
    ⟨z₀, hz₀ball⟩ (isCompact_closedBall x R)
  have hglobal : ∀ z, Φ y ≤ Φ z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall x R
    · exact hmin hz
    · have hdist : R < dist x z := by
        simpa only [Metric.mem_closedBall, dist_comm, not_le] using hz
      have hsq : 2 * γ * (c - m) < dist x z ^ 2 := by
        have hs := Real.sq_sqrt (le_max_left (0 : ℝ) (2 * γ * (c - m)))
        have hsnn := Real.sqrt_nonneg (max 0 (2 * γ * (c - m)))
        have hr := le_max_right (dist x z₀) (Real.sqrt (max 0 (2 * γ * (c - m))) + 1)
        have hmax := le_max_right (0 : ℝ) (2 * γ * (c - m))
        dsimp only [R] at hdist
        nlinarith [dist_nonneg (x := x) (y := z)]
      have hqgt : c - m < q z :=
        (lt_div_iff₀ (by positivity : 0 < 2 * γ)).mpr (by nlinarith only [hsq])
      have hcomp : Φ z₀ ≤ Φ z := by
        rw [hΦz₀]
        calc (c : EReal) ≤ ((m + q z : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
          _ = (m : EReal) + (q z : EReal) := EReal.coe_add _ _
          _ ≤ Φ z := add_le_add (hm z) le_rfl
      exact (hmin hz₀ball).trans hcomp
  have hytop : g y ≠ ⊤ := by
    intro htop
    have hh := hglobal z₀
    rw [show Φ y = g y + (q y : EReal) from rfl, htop, EReal.top_add_coe, hΦz₀] at hh
    exact EReal.coe_ne_top c (top_le_iff.mp hh)
  refine ⟨y, hytop, fun z hz ↦ ?_⟩
  change proximalObjective γ (fun z ↦ (g z).toReal) x y ≤
    proximalObjective γ (fun z ↦ (g z).toReal) x z
  have hh := hglobal z
  change g y + (q y : EReal) ≤ g z + (q z : EReal) at hh
  rw [← EReal.coe_toReal hytop (hbot y), ← EReal.coe_toReal hz (hbot z),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  simpa only [proximalObjective, q, dist_eq_norm, norm_sub_rev, div_eq_mul_inv,
    mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using hh

end Existence

section Descent

variable {E : Type*} [NormedAddCommGroup E]

/-- **Proximal minimizer energy decrease.** An actual effective-domain proximal minimizer
gives the extended-real comparison with the center. No convexity or inner product is
needed. An infinite initial value is retained rather than converted to a real value.
This differs from [attouch2010] by using the existing `proximalPoints` on normed groups
and making all finite-value conversions explicit. -/
@[main_result, cite attouch2010 (relation := adapted)]
theorem apply_add_quadratic_le_of_mem_proximalPoints
    {g : E → EReal} {γ : ℝ} {x y : E} (hbot : ∀ z, g z ≠ ⊥)
    (hy : y ∈ proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} x) :
    g y + ((γ⁻¹ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ g x := by
  by_cases hx : g x = ⊤
  · rw [hx]
    exact le_top
  have hh := hy.2 hx
  change proximalObjective γ (fun z ↦ (g z).toReal) x y ≤
    proximalObjective γ (fun z ↦ (g z).toReal) x x at hh
  simp only [proximalObjective, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_div, add_zero] at hh
  rw [← EReal.coe_toReal hy.1 (hbot y), ← EReal.coe_toReal hx (hbot x),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith only [hh]

end Descent

section Optimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_half_norm_sq_sub (c y : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) (innerSL ℝ (y - c)) y := by
  have h := ((hasFDerivAt_id y).sub_const c).norm_sq.const_mul (1 / 2 : ℝ)
  convert! h using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, id_eq, smul_eq_mul]
  ring

/-- **Nonconvex proximal regular optimality.** Every effective-domain proximal point
constructs the usual regular subgradient residual, without convexity or completeness.
This differs from [paperlib2026q] by reusing `proximalPoints` and the shared regular
subdifferential, without a second Moreau resolvent or an unnecessary Riesz isomorphism. -/
@[main_result, cite paperlib2026q (relation := adapted)]
theorem innerSL_mem_frechetSubdiff_of_mem_proximalPoints
    {g : H → EReal} {γ : ℝ} {x y v : H} (hγ : 0 < γ) (hbot : ∀ z, g z ≠ ⊥)
    (hy : y ∈ proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} (x - γ • v)) :
    innerSL ℝ (γ⁻¹ • (x - y) - v) ∈ frechetSubdiff g y := by
  let c := x - γ • v
  let q : H → ℝ := fun z ↦ γ⁻¹ * ((1 / 2 : ℝ) * ‖z - c‖ ^ 2)
  have hmin : IsLocalMin (fun z ↦ g z + (q z : EReal)) y := by
    refine Eventually.of_forall fun z ↦ ?_
    change g y + (q y : EReal) ≤ g z + (q z : EReal)
    by_cases hz : g z = ⊤
    · simp only [hz, EReal.top_add_coe, le_top]
    · rw [← EReal.coe_toReal hy.1 (hbot y), ← EReal.coe_toReal hz (hbot z),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hh := hy.2 hz
      change proximalObjective γ (fun z ↦ (g z).toReal) (x - γ • v) y ≤
        proximalObjective γ (fun z ↦ (g z).toReal) (x - γ • v) z at hh
      dsimp only [proximalObjective] at hh
      dsimp only [q, c]
      nlinarith only [hh]
  have hzero := zero_mem_frechetSubdiff_of_isLocalMin
    (f := fun z : H ↦ g z + (q z : EReal)) (x := y)
    (EReal.add_ne_bot_iff.mpr ⟨hbot y, EReal.coe_ne_bot _⟩)
    (EReal.add_ne_top hy.1 (EReal.coe_ne_top _)) hmin
  have hq := (hasFDerivAt_half_norm_sq_sub c y).const_mul γ⁻¹
  have hsub := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq).mp hzero
  have heq : (0 : H →L[ℝ] ℝ) - γ⁻¹ • innerSL ℝ (y - c) =
      innerSL ℝ (γ⁻¹ • (x - y) - v) := by
    have hv : -(γ⁻¹ • (y - c)) = γ⁻¹ • (x - y) - v := by
      dsimp only [c]
      rw [show y - (x - γ • v) = γ • v - (x - y) by abel,
        smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, neg_sub]
    ext w
    rw [zero_sub]
    change -(γ⁻¹ * ⟪y - c, w⟫_ℝ) = ⟪γ⁻¹ • (x - y) - v, w⟫_ℝ
    rw [← hv, inner_neg_left, real_inner_smul_left]
  rwa [heq] at hsub

/-- The actual regular proximal residual is also a norm-limiting subgradient. -/
theorem innerSL_mem_limitingSubdiff_of_mem_proximalPoints
    {g : H → EReal} {γ : ℝ} {x y v : H} (hγ : 0 < γ) (hbot : ∀ z, g z ≠ ⊥)
    (hy : y ∈ proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} (x - γ • v)) :
    innerSL ℝ (γ⁻¹ • (x - y) - v) ∈ limitingSubdiff g y :=
  frechetSubdiff_subset_limitingSubdiff _ _
    (innerSL_mem_frechetSubdiff_of_mem_proximalPoints hγ hbot hy)

private lemma proximalObjective_shift (γ : ℝ) (hγ : γ ≠ 0) (f : H → ℝ) (x v z : H) :
    proximalObjective γ f (x - γ • v) z =
      f z + γ⁻¹ * ‖z - x‖ ^ 2 / 2 + ⟪v, z - x⟫_ℝ + γ / 2 * ‖v‖ ^ 2 := by
  have hn : ‖z - (x - γ • v)‖ ^ 2 =
      ‖z - x‖ ^ 2 + 2 * γ * ⟪v, z - x⟫_ℝ + γ ^ 2 * ‖v‖ ^ 2 := by
    rw [show z - (x - γ • v) = (z - x) + γ • v by abel,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (z - x) v]
    ring
  dsimp only [proximalObjective]
  rw [hn]
  field_simp [hγ]
  ring

/-- **Proximal comparison with a feasible competitor.** A proximal minimizer has a uniform
real upper model at every feasible competitor when the inverse parameter is bounded above.
The nonnegative proximal penalty at the minimizer can be discarded.
This differs from [paperlib2026q] by exposing the comparison in the existing effective-domain
representation for use with lower-semicontinuous, possibly discontinuous nonsmooth terms. -/
@[main_result, cite paperlib2026q (relation := adapted)]
theorem apply_le_model_of_mem_proximalPoints
    {f : H → ℝ} {s : Set H} {γ κ : ℝ} {x y v z : H} (hγ : 0 < γ) (hinv : γ⁻¹ ≤ κ)
    (hy : y ∈ proximalPoints γ f s (x - γ • v)) (hz : z ∈ s) :
    f y ≤ f z + ⟪v, z - y⟫_ℝ + κ / 2 * ‖z - x‖ ^ 2 := by
  have hh := hy.2 hz
  change proximalObjective γ f (x - γ • v) y ≤ proximalObjective γ f (x - γ • v) z at hh
  rw [proximalObjective_shift γ hγ.ne', proximalObjective_shift γ hγ.ne'] at hh
  have hi : ⟪v, z - x⟫_ℝ - ⟪v, y - x⟫_ℝ = ⟪v, z - y⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hbound := mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖z - x‖)
  have hpos : 0 ≤ γ⁻¹ * ‖y - x‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg _)
  nlinarith only [hh, hi, hbound, hpos]

/-- **Nonconvex proximal-gradient sufficient decrease.** A quadratic upper model of the
smooth term and an actual effective-domain proximal point give the extended-real descent
inequality. The initial nonsmooth value may be positive infinity; it is never converted
to a real value in that case.
This differs from [paperlib2026q] by using the existing `proximalPoints` and explicit finite
effective-domain guards without a foreign Moreau resolvent or convexity assumption. -/
@[main_result, cite paperlib2026q (relation := adapted)]
theorem apply_add_le_sub_of_mem_proximalPoints
    {h : H → ℝ} {g : H → EReal} {γ L : ℝ} {x y v : H}
    (hγ : 0 < γ) (hbot : ∀ z, g z ≠ ⊥)
    (hmodel : h y ≤ h x + ⟪v, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (hy : y ∈ proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} (x - γ • v)) :
    (h y : EReal) + g y + (((γ⁻¹ - L) / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
      (h x : EReal) + g x := by
  by_cases hx : g x = ⊤
  · rw [hx, EReal.coe_add_top]
    exact le_top
  have hmin := hy.2 hx
  change proximalObjective γ (fun z ↦ (g z).toReal) (x - γ • v) y ≤
    proximalObjective γ (fun z ↦ (g z).toReal) (x - γ • v) x at hmin
  rw [proximalObjective_shift γ hγ.ne', proximalObjective_shift γ hγ.ne'] at hmin
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero,
    inner_zero_right] at hmin
  rw [← EReal.coe_toReal hy.1 (hbot y), ← EReal.coe_toReal hx (hbot x),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith only [hmin, hmodel]

/-- A small enough positive parameter guarantees curvilinear Armijo decrease for every
actual proximal point, without convexity. -/
theorem apply_add_le_armijo_of_mem_proximalPoints
    {h : H → ℝ} {g : H → EReal} {γ L δ : ℝ} {x y v : H}
    (hγ : 0 < γ) (hbot : ∀ z, g z ≠ ⊥)
    (hmodel : h y ≤ h x + ⟪v, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)
    (hsmall : γ * L ≤ 1 - δ)
    (hy : y ∈ proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} (x - γ • v)) :
    (h y : EReal) + g y + ((δ / (2 * γ) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
      (h x : EReal) + g x := by
  have hbase := apply_add_le_sub_of_mem_proximalPoints hγ hbot hmodel hy
  have hcoef : δ / (2 * γ) ≤ (γ⁻¹ - L) / 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * γ) zero_lt_two]
    have heq : (γ⁻¹ - L) * (2 * γ) = 2 - 2 * (γ * L) := by
      field_simp [hγ.ne']
    rw [heq]
    linarith only [hsmall]
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))).trans hbase

/-- **Actual composite relative-error subgradient.** A proximal point and a smooth derivative
at the new point construct a norm-limiting subgradient of the composite objective. A gradient
difference bound gives the standard new-iterate error bound.
This differs from [paperlib2026q] by constructing the composite witness with the existing
regular smooth-perturbation rule on an arbitrary real inner product space, without
completeness, convexity, or a supplied composite subgradient. -/
@[main_result, cite paperlib2026q (relation := adapted)]
theorem exists_mem_limitingSubdiff_add_coe_norm_le_of_mem_proximalPoints
    {h : H → ℝ} {F : H → H} {g : H → EReal} {γ L : ℝ} {x y : H}
    (hγ : 0 < γ) (hbot : ∀ z, g z ≠ ⊥)
    (hy : y ∈ proximalPoints γ (fun z ↦ (g z).toReal) {z | g z ≠ ⊤} (x - γ • F x))
    (hF : HasFDerivAt h (innerSL ℝ (F y)) y)
    (hLip : ‖F y - F x‖ ≤ L * ‖y - x‖) :
    ∃ ξ ∈ limitingSubdiff (fun z ↦ g z + (h z : EReal)) y,
      ‖ξ‖ ≤ (γ⁻¹ + L) * ‖y - x‖ := by
  let w := γ⁻¹ • (x - y) + (F y - F x)
  refine ⟨innerSL ℝ w, frechetSubdiff_subset_limitingSubdiff _ _ ?_, ?_⟩
  · apply (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (f := g) hF).mpr
    have heq : innerSL ℝ w - innerSL ℝ (F y) = innerSL ℝ (γ⁻¹ • (x - y) - F x) := by
      ext z
      simp only [sub_apply, innerSL_apply_apply, w, inner_add_left, inner_sub_left,
        real_inner_smul_left]
      ring
    rw [heq]
    exact innerSL_mem_frechetSubdiff_of_mem_proximalPoints hγ hbot hy
  · rw [innerSL_apply_norm]
    calc ‖w‖ ≤ ‖γ⁻¹ • (x - y)‖ + ‖F y - F x‖ := norm_add_le _ _
      _ ≤ (γ⁻¹ + L) * ‖y - x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), norm_sub_rev x y]
        nlinarith only [hLip]

end Optimality

end OptimizationDynamics.Prox
