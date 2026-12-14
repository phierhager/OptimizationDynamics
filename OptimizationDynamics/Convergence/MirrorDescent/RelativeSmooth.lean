/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorDescent.On
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.Recurrence

/-!
# Last-iterate convergence of relatively smooth mirror descent

Relative smoothness bounds the error of the linear objective model by the Bregman divergence.
At a step size at most `1/L`, the prox inequality absorbs this error, yielding a monotone
objective and an `O(1/T)` last-iterate objective bound.

## References

* [lu2018], Algorithm 1 and Theorem 3.1.
-/

public section

open Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracleOn E}
  {F : E → StrongDual ℝ E} {f : E → ℝ} {η L μ : ℝ} {x₀ u : E}

/-- The prox inequality controls the next objective value when the linear model has relative
smoothness constant `L`, relative strong convexity parameter `μ`, and `η * L ≤ 1`. -/
private theorem mirrorDescentOn_relativeSmooth_step (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain)
    (hη : 0 ≤ η) (hηL : η * L ≤ 1) (hu : u ∈ P.feasible)
    (hsub : ∀ ⦃x y⦄, x ∈ P.domain → y ∈ P.feasible →
      f x + F x (y - x) + μ * P.regularizer.divergence y x ≤ f y)
    (hsmooth : ∀ ⦃x y⦄, x ∈ P.domain → y ∈ P.domain →
      f y ≤ f x + F x (y - x) + L * P.regularizer.divergence y x) (t : ℕ) :
    let x := mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀ t
    let y := mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀ (t + 1)
    η * (f y - f u) + P.regularizer.divergence u y ≤
      (1 - η * μ) * P.regularizer.divergence u x := by
  dsimp only
  set x := mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀ t
  set y := mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀ (t + 1)
  have hx : x ∈ P.domain := mirrorDescentOn_mem hx₀ t
  have hy : y ∈ P.domain := mirrorDescentOn_mem hx₀ (t + 1)
  have hprox : η * F x (y - u) ≤ P.regularizer.divergence u x - P.regularizer.divergence u y -
      P.regularizer.divergence y x := by
    rw [show y = P.prox x (η • F x) from rfl]
    simpa only [smul_apply, smul_eq_mul] using P.prox_inequality hP hx hu (η • F x)
  have hlin : f y - f u ≤ F x (y - u) + L * P.regularizer.divergence y x -
      μ * P.regularizer.divergence u x := by
    rw [show y - u = (y - x) - (u - x) by abel, map_sub]
    linarith [hsmooth hx hy, hsub hx hu]
  have hcost := mul_le_mul_of_nonneg_left hlin hη
  have habs := mul_le_mul_of_nonneg_right hηL
    (P.regularizer.divergence_nonneg (P.domain_subset hy) hx)
  nlinarith

/-- **Last-iterate objective rate under relative smoothness.** When `0 < η` and `η * L ≤ 1`, the
`T`th mirror descent iterate has objective error against any feasible `u` bounded by
`D(u, x₀) / (η * T)`. This differs from [lu2018], Theorem 3.1 in the convex case, by using a
set-relative oracle and any fixed admissible step. -/
@[main_result, cite lu2018 "Theorem 3.1, convex case" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "O(1/T)")]
theorem mirrorDescent_objective_gap_le_of_relative_smooth (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hη : 0 < η) (hηL : η * L ≤ 1) (hu : u ∈ P.feasible)
    (hsub : ∀ ⦃x y⦄, x ∈ P.domain → y ∈ P.feasible → f x + F x (y - x) ≤ f y)
    (hsmooth : ∀ ⦃x y⦄, x ∈ P.domain → y ∈ P.domain →
      f y ≤ f x + F x (y - x) + L * P.regularizer.divergence y x) {T : ℕ} (hT : 0 < T) :
    f (mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀ T) - f u ≤
      P.regularizer.divergence u x₀ / (η * T) := by
  let x := mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀
  have hx t : x t ∈ P.domain := mirrorDescentOn_mem hx₀ t
  have hstep {v : E} (hv : v ∈ P.feasible) (t : ℕ) :
      η * (f (x (t + 1)) - f v) + P.regularizer.divergence v (x (t + 1)) ≤
        P.regularizer.divergence v (x t) := by
    simpa using mirrorDescentOn_relativeSmooth_step (μ := 0) hP hx₀ hη.le hηL hv
      (fun {_ _} hx hy ↦ by simpa only [zero_mul, add_zero] using hsub hx hy) hsmooth t
  have hanti : Antitone (fun t ↦ f (x t)) := antitone_nat_of_succ_le fun t ↦ by
    have hs := hstep (P.domain_subset (hx t)) t
    rw [BregmanRegularizerOn.divergence_self] at hs
    have h0 := P.regularizer.divergence_nonneg (P.domain_subset (hx t)) (hx (t + 1))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith) hη)
  have hsum : (∑ t ∈ range T, η * (f (x (t + 1)) - f u)) ≤ P.regularizer.divergence u x₀ := by
    simpa only [x, mirrorDescentOn_zero, sum_const_zero, add_zero] using
      sum_range_le_add_sum_of_add_le_add (p := fun _ ↦ 0)
      (V := fun t ↦ P.regularizer.divergence u (x t)) (a := fun t ↦ η * (f (x (t + 1)) - f u))
      (fun t ↦ P.regularizer.divergence_nonneg hu (hx t)) (fun t ↦ by linarith [hstep hu t]) T
  rw [le_div_iff₀ (mul_pos hη (Nat.cast_pos.mpr hT))]
  have hlast : (∑ _t ∈ range T, η * (f (x T) - f u)) ≤
      ∑ t ∈ range T, η * (f (x (t + 1)) - f u) :=
    sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hanti (Nat.succ_le_of_lt (mem_range.mp ht))) _) hη.le
  simp only [sum_const, card_range, nsmul_eq_mul] at hlast
  linear_combination hlast + hsum

/-- **Geometric last-iterate objective bound under relative strong convexity.** With relative
strong convexity parameter `μ` and `0 < η`, `η * L ≤ 1`, `η * μ ≤ 1`, the error against a minimizer
at step `T > 0` is bounded by `(1 - η * μ) ^ T * D(u, x₀) / η`. This bound differs from
[lu2018], Theorem 3.1, by keeping only the geometric factor and allowing a set-relative oracle
with a fixed admissible step. -/
@[main_result, cite lu2018 "Theorem 3.1, relatively strongly convex case" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := lastIterate)
    (rate := "Geometric when 0 < η μ ≤ 1")]
theorem mirrorDescent_linear_convergence_of_relative_strong_convex (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.domain) (hη : 0 < η) (hηL : η * L ≤ 1) (hημ : η * μ ≤ 1) (hu : u ∈ P.feasible)
    (hmin : ∀ v ∈ P.feasible, f u ≤ f v)
    (hsub : ∀ ⦃x y⦄, x ∈ P.domain → y ∈ P.feasible →
      f x + F x (y - x) + μ * P.regularizer.divergence y x ≤ f y)
    (hsmooth : ∀ ⦃x y⦄, x ∈ P.domain → y ∈ P.domain →
      f y ≤ f x + F x (y - x) + L * P.regularizer.divergence y x) {T : ℕ} (hT : 0 < T) :
    f (mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀ T) - f u ≤
      (1 - η * μ) ^ T * P.regularizer.divergence u x₀ / η := by
  let x := mirrorDescentOn P (fun _ ↦ F) (fun _ ↦ η) x₀
  let D := fun n ↦ P.regularizer.divergence u (x n)
  let q := 1 - η * μ
  have hq : 0 ≤ q := sub_nonneg.mpr hημ
  have hx t : x t ∈ P.domain := mirrorDescentOn_mem hx₀ t
  have hstep (t : ℕ) : η * (f (x (t + 1)) - f u) + D (t + 1) ≤ q * D t :=
    mirrorDescentOn_relativeSmooth_step hP hx₀ hη.le hηL hu hsub hsmooth t
  have hbound (t : ℕ) : D t ≤ q ^ t * D 0 := by
    refine le_pow_mul_of_le_mul hq (fun n ↦ ?_) t
    have hgap := sub_nonneg.mpr (hmin _ (P.domain_subset (hx (n + 1))))
    linarith [hstep n, mul_nonneg hη.le hgap]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  change f (x (n + 1)) - f u ≤ q ^ (n + 1) * D 0 / η
  rw [le_div_iff₀ hη]
  calc
    _ ≤ q * D n := by linarith [hstep n, P.regularizer.divergence_nonneg hu (hx (n + 1))]
    _ ≤ q * (q ^ n * D 0) := mul_le_mul_of_nonneg_left (hbound n) hq
    _ = _ := by rw [pow_succ]; ring

@[deprecated (since := "2026-12-13")]
alias sub_le_div_mirrorDescentOn_of_relativeSmooth :=
  mirrorDescent_objective_gap_le_of_relative_smooth

@[deprecated (since := "2026-12-13")]
alias sub_le_pow_mul_div_mirrorDescentOn_of_relativeStrongConvex :=
  mirrorDescent_linear_convergence_of_relative_strong_convex

@[deprecated (since := "2026-12-13")]
alias mirrorDescent_linearConvergence_of_relativeStrongConvex :=
  OptimizationDynamics.mirrorDescent_linear_convergence_of_relative_strong_convex

@[deprecated (since := "2026-12-13")]
alias mirrorDescent_objectiveGap_le_of_relativeSmooth :=
  OptimizationDynamics.mirrorDescent_objective_gap_le_of_relative_smooth

end OptimizationDynamics
