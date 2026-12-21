/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.SaddlePoint
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Augmented Lagrangian and Method of Multipliers dynamics

This module defines the ordinary and augmented Lagrangians for linearly constrained convex
programs `min { f x | x ∈ s, A x = b }`, proves the saddle-point equivalence between the ordinary
and augmented Lagrangians (`isSaddlePointOn_augmentedLagrangian_iff`), characterizes each Method of
Multipliers step via the convex subdifferential (`isMethodOfMultipliersStep_iff_subdifferential`),
and proves step and trajectory existence in finite dimensions under quadratic-penalized coercivity.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section AugmentedLagrangianDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Ordinary Lagrangian `f x + ⟪y, A x - b⟫` for `min { f x | x ∈ s, A x = b }`. -/
def lagrangian (f : X → ℝ) (A : X →L[ℝ] Y) (b : Y) (x : X) (y : Y) : ℝ :=
  f x + ⟪y, A x - b⟫_ℝ

/-- Augmented Lagrangian `f x + ⟪y, A x - b⟫ + (ρ / 2) * ‖A x - b‖ ^ 2`. -/
noncomputable def augmentedLagrangian (ρ : ℝ) (f : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (x : X) (y : Y) : ℝ :=
  f x + ⟪y, A x - b⟫_ℝ + (ρ / 2) * ‖A x - b‖ ^ 2

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Completed-square identity for the augmented Lagrangian. -/
theorem augmentedLagrangian_eq_sq {ρ : ℝ} (hρ : ρ ≠ 0) (f : X → ℝ) (A : X →L[ℝ] Y) (b : Y)
    (x : X) (y : Y) :
    augmentedLagrangian ρ f A b x y =
      f x + (ρ / 2) * ‖A x - b + ρ⁻¹ • y‖ ^ 2 - (2 * ρ)⁻¹ * ‖y‖ ^ 2 := by
  simp only [augmentedLagrangian, norm_add_sq_real, inner_smul_right, real_inner_comm (A x - b) y,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hρ]
  ring

/-- **Saddle-point characterization for the ordinary Lagrangian.**
A pair `(x*, y*)` with `x* ∈ s` is a saddle point of `lagrangian f A b` on `s ×ˢ Set.univ` if
and only if `A x* = b` and `-A.adjoint y* ∈ subdifferentialOn f s x*`. -/
@[main_result, folklore]
theorem isSaddlePointOn_lagrangian_iff (f : X → ℝ) (s : Set X) (A : X →L[ℝ] Y) (b : Y)
    {xStar : X} (hxStar : xStar ∈ s) (yStar : Y) :
    IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar ↔
      A xStar = b ∧ -(A.adjoint yStar) ∈ subdifferentialOn f s xStar := by
  constructor
  · intro hsad
    have hfeas : A xStar = b := by
      by_contra hne
      let r : Y := A xStar - b
      have hr0 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have h := hsad xStar hxStar (yStar + r) (Set.mem_univ _)
      simp only [lagrangian, inner_add_left] at h
      have hrr : ⟪r, A xStar - b⟫_ℝ = ‖r‖ ^ 2 := real_inner_self_eq_norm_sq r
      linarith
    refine ⟨hfeas, ⟨hxStar, fun x hx ↦ ?_⟩⟩
    have h := hsad x hx yStar (Set.mem_univ _)
    simp only [lagrangian, hfeas, sub_self, inner_zero_right, add_zero] at h
    have hadj : ⟪-(A.adjoint yStar), x - xStar⟫_ℝ = -⟪yStar, A x - b⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
    linarith
  · rintro ⟨hfeas, hsub⟩ x hx y _
    have h1 := hsub.2 x hx
    have hadj : ⟪-(A.adjoint yStar), x - xStar⟫_ℝ = -⟪yStar, A x - b⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
    simp only [lagrangian, hfeas, sub_self, inner_zero_right, add_zero]
    linarith

/-- **Saddle-point equivalence for the augmented Lagrangian.**
For convex `f` on `s` and `ρ > 0`, `(x*, y*)` is a saddle point of `augmentedLagrangian ρ f A b`
on `s ×ˢ Set.univ` iff it is a saddle point of the ordinary Lagrangian `lagrangian f A b`.

This statement differs from [rockafellar1976] Section 2 by working on a general convex domain
`s ⊆ X` in a real Hilbert space with linear equality constraints `A x = b`. -/
@[main_result, cite rockafellar1976 "Section 2, saddle-point equivalence for augmented Lagrangian"
  (relation := adapted)]
theorem isSaddlePointOn_augmentedLagrangian_iff {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    (A : X →L[ℝ] Y) (b : Y) {xStar : X} (hxStar : xStar ∈ s) (yStar : Y) :
    IsSaddlePointOn s Set.univ (augmentedLagrangian ρ f A b) xStar yStar ↔
      IsSaddlePointOn s Set.univ (lagrangian f A b) xStar yStar := by
  constructor
  · intro hsad
    have hfeas : A xStar = b := by
      by_contra hne
      let r : Y := A xStar - b
      have hr0 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have h := hsad xStar hxStar (yStar + (1 + (ρ / 2)) • r) (Set.mem_univ _)
      simp only [augmentedLagrangian, inner_add_left, inner_smul_left,
        RCLike.conj_to_real] at h
      have hrr : ⟪r, A xStar - b⟫_ℝ = ‖r‖ ^ 2 := real_inner_self_eq_norm_sq r
      nlinarith
    rw [isSaddlePointOn_lagrangian_iff f s A b hxStar yStar]
    refine ⟨hfeas, ⟨hxStar, fun x hx ↦ ?_⟩⟩
    have hadj : ⟪-(A.adjoint yStar), x - xStar⟫_ℝ = -⟪yStar, A x - b⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
    have hdiff : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ f x - f xStar + ⟪yStar, A x - b⟫_ℝ + t * ((ρ / 2) * ‖A x - b‖ ^ 2) := by
      intro t ht0 ht1
      let xt : X := (1 - t) • xStar + t • x
      have hxt_mem : xt ∈ s := hf.1 hxStar hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hmin := hsad xt hxt_mem yStar (Set.mem_univ _)
      simp only [augmentedLagrangian, hfeas, sub_self, inner_zero_right, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero] at hmin
      have hconv : f xt ≤ (1 - t) * f xStar + t * f x := by
        simpa [xt, smul_eq_mul] using hf.2 hxStar hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hAxt : A xt - b = t • (A x - b) := by
        dsimp [xt]
        rw [map_add, map_smul, map_smul, ← sub_add_eq_add_sub,
          show (1 - t) • A xStar = (1 - t) • b from by rw [hfeas]]
        calc (1 - t) • b - b + t • A x
            = t • A x - t • b := by module
          _ = t • (A x - b) := (smul_sub t (A x) b).symm
      rw [hAxt, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hmin
      have hineq : 0 ≤ t * (f x - f xStar + ⟪yStar, A x - b⟫_ℝ +
          t * ((ρ / 2) * ‖A x - b‖ ^ 2)) := by
        linarith
      exact nonneg_of_mul_nonneg_right hineq ht0
    have hcont : Continuous (fun t : ℝ ↦
        f x - f xStar + ⟪yStar, A x - b⟫_ℝ + t * ((ρ / 2) * ‖A x - b‖ ^ 2)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hlim : Tendsto (fun t : ℝ ↦
        f x - f xStar + ⟪yStar, A x - b⟫_ℝ + t * ((ρ / 2) * ‖A x - b‖ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (f x - f xStar + ⟪yStar, A x - b⟫_ℝ)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    have hge : 0 ≤ f x - f xStar + ⟪yStar, A x - b⟫_ℝ :=
      ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr
        (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun t ht htpos ↦
          hdiff t htpos (le_of_lt (by simpa [Real.dist_eq, abs_of_pos htpos] using ht))⟩))
    linarith
  · intro hsad x hx y _
    rw [isSaddlePointOn_lagrangian_iff f s A b hxStar yStar] at hsad
    obtain ⟨hfeas, hsub⟩ := hsad
    have h1 := hsub.2 x hx
    have hadj : ⟪-(A.adjoint yStar), x - xStar⟫_ℝ = -⟪yStar, A x - b⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub, hfeas]
    have hpen : 0 ≤ (ρ / 2) * ‖A x - b‖ ^ 2 := by positivity
    simp only [augmentedLagrangian, hfeas, sub_self, inner_zero_right, norm_zero, sq,
      mul_zero, add_zero]
    linarith

/-- One step of the **Method of Multipliers** (Augmented Lagrangian Method): given current dual
multiplier `y`, `x'` minimizes `x ↦ augmentedLagrangian ρ f A b x y` on `s`, and
`y' = y + ρ • (A x' - b)`. -/
def IsMethodOfMultipliersStep (ρ : ℝ) (f : X → ℝ) (s : Set X) (A : X →L[ℝ] Y) (b : Y)
    (y : Y) (x' : X) (y' : Y) : Prop :=
  x' ∈ s ∧ IsMinOn (fun x ↦ augmentedLagrangian ρ f A b x y) s x' ∧ y' = y + ρ • (A x' - b)

/-- **Subdifferential characterization of the Method of Multipliers update.**
For convex `f` on `s` and `ρ > 0`, `(x', y')` is a Method of Multipliers step from `y` if and only
if `x' ∈ s`, `-A.adjoint y' ∈ subdifferentialOn f s x'`, and `y' = y + ρ • (A x' - b)`.

This statement differs from [rockafellar1976] Section 2 by formulating optimality directly via
`subdifferentialOn f s x'` without extending `f` to `EReal`. -/
@[main_result, cite rockafellar1976 "Section 2, subdifferential optimality of ALM subproblem"
  (relation := adapted)]
theorem isMethodOfMultipliersStep_iff_subdifferential {ρ : ℝ} (hρ : 0 < ρ)
    {f : X → ℝ} {s : Set X} (hf : ConvexOn ℝ s f)
    (A : X →L[ℝ] Y) (b : Y) (y : Y) (x' : X) (y' : Y) :
    IsMethodOfMultipliersStep ρ f s A b y x' y' ↔
      x' ∈ s ∧ -(A.adjoint y') ∈ subdifferentialOn f s x' ∧ y' = y + ρ • (A x' - b) := by
  constructor
  · rintro ⟨hx', hmin, hy'⟩
    refine ⟨hx', ⟨hx', fun x hx ↦ ?_⟩, hy'⟩
    have hadj : ⟪-(A.adjoint y'), x - x'⟫_ℝ = -⟪y', A x - A x'⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hdiff : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ f x - f x' + ⟪y', A x - A x'⟫_ℝ + t * ((ρ / 2) * ‖A x - A x'‖ ^ 2) := by
      intro t ht0 ht1
      let xt : X := (1 - t) • x' + t • x
      have hxt_mem : xt ∈ s := hf.1 hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hle : augmentedLagrangian ρ f A b x' y ≤ augmentedLagrangian ρ f A b xt y :=
        hmin hxt_mem
      have hconv : f xt ≤ (1 - t) * f x' + t * f x := by
        simpa [xt, smul_eq_mul] using hf.2 hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hAxt : A xt - b = (A x' - b) + t • (A x - A x') := by
        dsimp [xt]
        rw [map_add, map_smul, map_smul]
        module
      simp only [augmentedLagrangian, hAxt, inner_add_right, inner_smul_right,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hle
      have hy'_ip : ⟪y', A x - A x'⟫_ℝ =
          ⟪y, A x - A x'⟫_ℝ + ρ * ⟪A x' - b, A x - A x'⟫_ℝ := by
        rw [hy', inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hineq : 0 ≤ t * (f x - f x' + ⟪y', A x - A x'⟫_ℝ +
          t * ((ρ / 2) * ‖A x - A x'‖ ^ 2)) := by
        rw [hy'_ip]
        linarith
      exact nonneg_of_mul_nonneg_right hineq ht0
    have hcont : Continuous (fun t : ℝ ↦
        f x - f x' + ⟪y', A x - A x'⟫_ℝ + t * ((ρ / 2) * ‖A x - A x'‖ ^ 2)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hlim : Tendsto (fun t : ℝ ↦
        f x - f x' + ⟪y', A x - A x'⟫_ℝ + t * ((ρ / 2) * ‖A x - A x'‖ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (f x - f x' + ⟪y', A x - A x'⟫_ℝ)) := by
      simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    have hge : 0 ≤ f x - f x' + ⟪y', A x - A x'⟫_ℝ :=
      ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr
        (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun t ht htpos ↦
          hdiff t htpos (le_of_lt (by simpa [Real.dist_eq, abs_of_pos htpos] using ht))⟩))
    linarith
  · rintro ⟨hx', hsub, hy'⟩
    refine ⟨hx', fun x hx ↦ ?_, hy'⟩
    have h1 := hsub.2 x hx
    have hadj : ⟪-(A.adjoint y'), x - x'⟫_ℝ = -⟪y', A x - A x'⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hy'_ip : ⟪y', A x - A x'⟫_ℝ =
        ⟪y, A x - A x'⟫_ℝ + ρ * ⟪A x' - b, A x - A x'⟫_ℝ := by
      rw [hy', inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hdiff_res : A x - b = (A x' - b) + (A x - A x') := by abel
    have hsq : 0 ≤ (ρ / 2) * ‖A x - A x'‖ ^ 2 := by positivity
    change augmentedLagrangian ρ f A b x' y ≤ augmentedLagrangian ρ f A b x y
    simp only [augmentedLagrangian]
    rw [hdiff_res, norm_add_sq_real, inner_add_right]
    linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Existence of a Method of Multipliers step** in finite dimensions when `s` is closed, `f` is
continuous on `s`, and `x ↦ f x + (ρ / 4) * ‖A x - b‖ ^ 2` is coercive on `s`. -/
@[main_result, folklore]
theorem methodOfMultipliersStep_exists [FiniteDimensional ℝ X]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) (hf_cont : ContinuousOn f s)
    (A : X →L[ℝ] Y) (b : Y)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ s, R ≤ ‖x‖ → M ≤ f x + (ρ / 4) * ‖A x - b‖ ^ 2)
    (y : Y) :
    ∃ (x' : X) (y' : Y), IsMethodOfMultipliersStep ρ f s A b y x' y' := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let c₀ : ℝ := augmentedLagrangian ρ f A b x₀ y
  obtain ⟨R₀, hR₀⟩ := hcoerc (c₀ + ρ⁻¹ * ‖y‖ ^ 2 + 1)
  let R : ℝ := max R₀ ‖x₀‖
  have hx₀_ball : x₀ ∈ s ∩ Metric.closedBall (0 : X) R :=
    ⟨hx₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_right _ _)⟩
  have hcpct : IsCompact (s ∩ Metric.closedBall (0 : X) R) :=
    (isCompact_closedBall (0 : X) R).inter_left hs_closed
  have hcont : ContinuousOn (fun x ↦ augmentedLagrangian ρ f A b x y)
      (s ∩ Metric.closedBall (0 : X) R) := by
    have hcont_s : ContinuousOn (fun x ↦ augmentedLagrangian ρ f A b x y) s := by
      refine hf_cont.add (Continuous.continuousOn ?_) |>.add (Continuous.continuousOn ?_)
      · exact continuous_const.inner (A.continuous.sub continuous_const)
      · exact continuous_const.mul ((A.continuous.sub continuous_const).norm.pow 2)
    exact hcont_s.mono Set.inter_subset_left
  obtain ⟨x', hx'_mem, hx'_min⟩ := hcpct.exists_isMinOn ⟨x₀, hx₀_ball⟩ hcont
  refine ⟨x', y + ρ • (A x' - b), hx'_mem.1, fun x hx ↦ ?_, rfl⟩
  by_cases hball : ‖x‖ ≤ R
  · exact hx'_min ⟨hx, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hball)⟩
  · push Not at hball
    have hx_le := hR₀ x hx ((le_max_left R₀ ‖x₀‖).trans hball.le)
    have hsq_nonneg : 0 ≤ (ρ / 4) * ‖A x - b‖ ^ 2 + ⟪y, A x - b⟫_ℝ + ρ⁻¹ * ‖y‖ ^ 2 := by
      have hcs : -⟪y, A x - b⟫_ℝ ≤ ‖y‖ * ‖A x - b‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-y) (A x - b)
      have ham : ‖y‖ * ‖A x - b‖ ≤ ρ⁻¹ * ‖y‖ ^ 2 + (ρ / 4) * ‖A x - b‖ ^ 2 := by
        have h0 : 0 ≤ (Real.sqrt ρ / 2 * ‖A x - b‖ - (Real.sqrt ρ)⁻¹ * ‖y‖) ^ 2 := sq_nonneg _
        have h1 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
        have h2 : ((Real.sqrt ρ)⁻¹) ^ 2 = ρ⁻¹ := by rw [inv_pow, h1]
        have h3 : 2 * (Real.sqrt ρ / 2) * (Real.sqrt ρ)⁻¹ = 1 := by
          field_simp [(Real.sqrt_pos.mpr hρ).ne']
        rw [sub_sq] at h0
        have h0' : 0 ≤ (Real.sqrt ρ / 2) ^ 2 * ‖A x - b‖ ^ 2 -
            2 * (Real.sqrt ρ / 2) * (Real.sqrt ρ)⁻¹ * (‖y‖ * ‖A x - b‖) +
            ((Real.sqrt ρ)⁻¹) ^ 2 * ‖y‖ ^ 2 := by
          linarith
        rw [div_pow, h1, h2, h3] at h0'
        linarith
      linarith
    have hbig : c₀ < augmentedLagrangian ρ f A b x y := by
      dsimp [augmentedLagrangian]
      linarith
    exact (hx'_min hx₀_ball).trans hbig.le

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Existence of a full Method of Multipliers trajectory** in finite dimensions. -/
theorem methodOfMultipliers_trajectory_exists [FiniteDimensional ℝ X]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {s : Set X}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) (hf_cont : ContinuousOn f s)
    (A : X →L[ℝ] Y) (b : Y)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ s, R ≤ ‖x‖ → M ≤ f x + (ρ / 4) * ‖A x - b‖ ^ 2)
    (y₀ : Y) :
    ∃ (x : ℕ → X) (y : ℕ → Y), y 0 = y₀ ∧
      ∀ n, IsMethodOfMultipliersStep ρ f s A b (y n) (x n) (y (n + 1)) := by
  have hex := methodOfMultipliersStep_exists hρ hs_closed hs_ne hf_cont A b hcoerc
  choose xstep ystep hstep using hex
  let y : ℕ → Y := Nat.rec y₀ (fun _ ycur ↦ ystep ycur)
  let x : ℕ → X := fun n ↦ xstep (y n)
  exact ⟨x, y, rfl, fun n ↦ hstep (y n)⟩

end AugmentedLagrangianDefs

end OptimizationDynamics
