/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.CoerciveExistence
public import OptimizationDynamics.VI.NormalConeCharacterization
import OptimizationDynamics.Meta.Provenance

/-!
# Strongly monotone VI existence and load sensitivity

A positive strong-monotonicity modulus implies radial pairing coercivity. Hemicontinuity
therefore gives an actual unique VI solution on every nonempty closed convex domain in a
reflexive real normed space. Constant dual loads preserve the hypotheses, and the constructed
solution depends Lipschitz continuously on that load. No global Lipschitz bound on the field
or finite-dimensionality is required.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → StrongDual ℝ E} {s : Set E} {μ : ℝ}

/-- A constant dual load preserves monotonicity. -/
theorem IsMonotoneOn.sub_const (hF : IsMonotoneOn F s) (p : StrongDual ℝ E) :
    IsMonotoneOn (fun x ↦ F x - p) s := by
  intro x hx y hy
  rw [show (F x - p) - (F y - p) = F x - F y by abel]
  exact hF hx hy

/-- A constant dual load preserves the strong-monotonicity modulus. -/
theorem IsStronglyMonotoneOn.sub_const (hF : IsStronglyMonotoneOn μ F s)
    (p : StrongDual ℝ E) : IsStronglyMonotoneOn μ (fun x ↦ F x - p) s := by
  intro x hx y hy
  rw [show (F x - p) - (F y - p) = F x - F y by abel]
  exact hF hx hy

/-- Positive strong monotonicity gives asymptotic radial pairing coercivity around every
feasible anchor. The continuous dual's norm controls the anchor's field value. -/
theorem IsStronglyMonotoneOn.isPairingCoerciveOn (hF : IsStronglyMonotoneOn μ F s)
    (hμ : 0 < μ) {a : E} (ha : a ∈ s) : VI.IsPairingCoerciveOn F s a := by
  intro c
  refine ⟨max 1 ((c + ‖F a‖) / μ), fun x hx hR ↦ ?_⟩
  rw [dist_eq_norm] at hR ⊢
  have hr : 0 < ‖x - a‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have hlarge : c + ‖F a‖ ≤ μ * ‖x - a‖ := by
    have h := (le_max_right 1 ((c + ‖F a‖) / μ)).trans hR
    rw [div_le_iff₀ hμ] at h
    nlinarith
  have hm := hF hx ha
  simp only [sub_apply] at hm
  have hanchor : -(‖F a‖ * ‖x - a‖) ≤ F a (x - a) := by
    have h := (F a).le_opNorm (x - a)
    rw [Real.norm_eq_abs] at h
    exact neg_le_of_abs_le h
  apply (le_div_iff₀ hr).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) hr.le]

namespace VI

/-- A constant dual load preserves hemicontinuity along feasible segments. -/
theorem IsHemicontinuousOn.sub_const (hh : IsHemicontinuousOn F s) (p : StrongDual ℝ E) :
    IsHemicontinuousOn (fun x ↦ F x - p) s := by
  intro x hx y hy
  change ContinuousWithinAt (fun t : ℝ ↦ F (x + t • (y - x)) (y - x) - p (y - x))
    (Ioc 0 1) 0
  convert! (hh hx hy).sub continuousWithinAt_const using 1

/-- Asymptotic pairing coercivity is preserved by a constant dual load. -/
theorem IsPairingCoerciveOn.sub_const {a : E} (hco : IsPairingCoerciveOn F s a)
    (p : StrongDual ℝ E) : IsPairingCoerciveOn (fun x ↦ F x - p) s a := by
  intro c
  obtain ⟨R, hR⟩ := hco (c + ‖p‖)
  refine ⟨max 1 R, fun x hx hdist ↦ ?_⟩
  have hr : 0 < dist x a := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hdist)
  have hbound := hR x hx ((le_max_right 1 R).trans hdist)
  rw [le_div_iff₀ hr] at hbound ⊢
  have hp : p (x - a) ≤ ‖p‖ * dist x a := by
    simpa only [dist_eq_norm] using (le_abs_self _).trans (p.le_opNorm (x - a))
  simp only [sub_apply]
  nlinarith

/-- **Uniqueness of solutions for strongly monotone operators.** If `F` is `μ`-strongly monotone
on `s` with `μ > 0`, the variational inequality has at most one solution. -/
@[main_result, folklore]
theorem IsVISolution.eq_of_isStronglyMonotoneOn {F : E → StrongDual ℝ E} {s : Set E}
    {x z : E} {μ : ℝ} (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F s) (hx : IsVISolution F s x) (hz : IsVISolution F s z) :
    x = z := by
  have h1 := hx.2 hz.1
  have h2 := hz.2 hx.1
  have hm := hF hx.1 hz.1
  rw [← neg_sub, map_neg] at h1
  simp only [sub_apply] at hm
  have hle : μ * ‖x - z‖ ^ 2 ≤ 0 := by linarith
  have : ‖x - z‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [mul_pos hμ hpos]
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm this (sq_nonneg _))))

/-- A hemicontinuous positively strongly monotone field on a nonempty closed convex domain
of a reflexive real normed space has an actual unique VI solution. -/
@[main_result, folklore]
theorem existsUnique_isVISolution_of_isStronglyMonotoneOn [NormedSpace.IsReflexive ℝ E]
    (hv : Convex ℝ s) (hc : IsClosed s) (hne : s.Nonempty) (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F s) (hh : IsHemicontinuousOn F s) :
    ∃! x, IsVISolution F s x := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx⟩ := exists_isVISolution_of_pairingCoercive_reflexive hv hc ha
    (hF.isMonotoneOn hμ.le) hh (hF.isPairingCoerciveOn hμ ha)
  exact ⟨x, hx, fun y hy ↦ hy.eq_of_isStronglyMonotoneOn hμ hF hx⟩

/-- Two solutions with different constant dual loads differ by at most the load difference
divided by the positive strong-monotonicity modulus. Existence is not needed for this estimate. -/
@[main_result, folklore]
theorem IsVISolution.norm_sub_le_load_difference {p q : StrongDual ℝ E} {x y : E}
    (hx : IsVISolution (fun z ↦ F z - p) s x)
    (hy : IsVISolution (fun z ↦ F z - q) s y) (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F s) : ‖x - y‖ ≤ μ⁻¹ * ‖p - q‖ := by
  by_cases heq : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have h1 := hx.2 hy.1
  have h2 := hy.2 hx.1
  rw [← neg_sub x y, map_neg] at h1
  simp only [sub_apply] at h1 h2
  have hm := hF hx.1 hy.1
  simp only [sub_apply] at hm
  have hop : (p - q) (x - y) ≤ ‖p - q‖ * ‖x - y‖ :=
    (le_abs_self _).trans ((p - q).le_opNorm _)
  simp only [sub_apply] at hop
  have hbound : μ * ‖x - y‖ ≤ ‖p - q‖ := by nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hμ]
  nlinarith

/-- A strongly monotone hemicontinuous VI has a constructed globally Lipschitz solution map
for all constant dual loads, on any nonempty closed convex domain in a reflexive real normed
space. No global Lipschitz bound on the field is assumed. -/
@[main_result, folklore]
theorem exists_lipschitz_solutionMap [NormedSpace.IsReflexive ℝ E]
    (hv : Convex ℝ s) (hc : IsClosed s) (hne : s.Nonempty) (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F s) (hh : IsHemicontinuousOn F s) :
    ∃ g : StrongDual ℝ E → E, (∀ p, IsVISolution (fun x ↦ F x - p) s (g p)) ∧
      LipschitzWith (Real.toNNReal μ⁻¹) g := by
  have hex : ∀ p : StrongDual ℝ E, ∃ x, IsVISolution (fun z ↦ F z - p) s x := fun p ↦
    (existsUnique_isVISolution_of_isStronglyMonotoneOn hv hc hne hμ
      (hF.sub_const p) (hh.sub_const p)).exists
  choose g hg using hex
  refine ⟨g, hg, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Real.coe_toNNReal _ (inv_pos.mpr hμ).le]
  simpa only [dist_eq_norm] using (hg p).norm_sub_le_load_difference (hg q) hμ hF

/-- A feasible trial point's dual residual controls its distance to a strongly monotone VI
solution, with constant the reciprocal of the positive monotonicity modulus. -/
@[main_result, folklore]
theorem IsVISolution.norm_sub_le_dualResidual {p : StrongDual ℝ E} {x z : E}
    (hz : IsVISolution (fun y ↦ F y - p) s z) (hx : x ∈ s) (hμ : 0 < μ)
    (hF : IsStronglyMonotoneOn μ F s) : ‖x - z‖ ≤ μ⁻¹ * ‖F x - p‖ := by
  have htrial : IsVISolution (fun y ↦ F y - F x) s x := ⟨hx, fun y _ ↦ by simp⟩
  exact htrial.norm_sub_le_load_difference hz hμ hF

/-- A normal-cone residual at any feasible trial point bounds its distance to a strongly
monotone VI solution. In particular a zero residual forces the trial point to be the solution. -/
@[main_result, folklore]
theorem IsVISolution.norm_sub_le_normalResidual {p n : StrongDual ℝ E} {x z : E}
    (hz : IsVISolution (fun y ↦ F y - p) s z) (hx : x ∈ s) (hn : n ∈ normalCone s x)
    (hμ : 0 < μ) (hF : IsStronglyMonotoneOn μ F s) :
    ‖x - z‖ ≤ μ⁻¹ * ‖F x - p + n‖ := by
  have htrial : IsVISolution (fun y ↦ F y - (F x + n)) s x := by
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hnormal := hn hy
    simp only [sub_apply, add_apply]
    linarith
  simpa only [show F x + n - p = F x - p + n by abel] using
    htrial.norm_sub_le_load_difference hz hμ hF

end VI

end OptimizationDynamics
