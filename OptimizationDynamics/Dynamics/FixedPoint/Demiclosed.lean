/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace

/-!
# The demiclosedness principle

For a nonexpansive map of a Hilbert space, a weak limit of approximate fixed points with residual
tending strongly to zero is a fixed point.

## References

* [opial1967]
* [bauschke2017], the demiclosedness principle.
-/

public section

open Filter Function Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H → H} {x : ℕ → H} {p : H}

/-- **Demiclosedness at zero of `Id - T`.** If `T` is nonexpansive, `x n` converges weakly to `p`,
and `‖x n - T (x n)‖ → 0`, then `T p = p`.
See the demiclosedness principle in [bauschke2017]. -/
@[main_result, cite bauschke2017 "Demiclosedness principle" (relation := specializes)]
theorem demiclosednessPrinciple (hT : LipschitzWith 1 T)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)))
    (hr : Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0)) : T p = p := by
  obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto_toWeakSpace hx).subset_closedBall p
  have hdist n : ‖x n - p‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hR (mem_range_self n)
  let r := fun n ↦ ‖x n - T (x n)‖
  let d := p - T p
  have hi : Tendsto (fun n ↦ ⟪x n - p, d⟫_ℝ) atTop (𝓝 0) := by
    simpa only [inner_sub_left, sub_self] using
      ((tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hx) d).sub_const ⟪p, d⟫_ℝ
  have hleft : Tendsto (fun n ↦ ‖d‖ ^ 2 + 2 * ⟪x n - p, d⟫_ℝ) atTop (𝓝 (‖d‖ ^ 2)) := by
    simpa using (hi.const_mul 2).const_add (‖d‖ ^ 2)
  have hright : Tendsto (fun n ↦ r n ^ 2 + (2 * R) * r n) atTop (𝓝 0) := by
    simpa using (hr.pow 2).add (hr.const_mul (2 * R))
  have hsq : ‖d‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto hleft hright <| Eventually.of_forall fun n ↦ by
    have hLip : ‖T (x n) - T p‖ ≤ ‖x n - p‖ := by simpa [dist_eq_norm] using hT.dist_le_mul (x n) p
    have hnorm : ‖x n - T p‖ ≤ r n + ‖x n - p‖ := by
      rw [show x n - T p = (x n - T (x n)) + (T (x n) - T p) by abel]
      exact (norm_add_le _ _).trans (add_le_add (le_refl _) hLip)
    have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
    rw [show x n - T p = (x n - p) + d by dsimp [d]; abel, norm_add_sq_real] at h
    change ‖d‖ ^ 2 + 2 * ⟪x n - p, d⟫_ℝ ≤ ‖x n - T (x n)‖ ^ 2 + 2 * R * ‖x n - T (x n)‖
    nlinarith [mul_le_mul_of_nonneg_left (hdist n) (norm_nonneg (x n - T (x n)))]
  have hz : ‖d‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz
  exact hz.symm

omit [CompleteSpace H] in
/-- The fixed-point set of a nonexpansive map is convex. -/
theorem convex_fixedPoints_of_nonexpansive (hT : LipschitzWith 1 T) : Convex ℝ (fixedPoints T) := by
  intro u hu v hv a b ha hb hab
  let r := a • u + b • v
  have hl (w : H) (hw : T w = w) : ‖T r - w‖ ^ 2 ≤ ‖r - w‖ ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    simpa [dist_eq_norm, hw] using hT.dist_le_mul r w
  have he (w : H) : a * ‖w - u‖ ^ 2 + b * ‖w - v‖ ^ 2 =
      ‖w - r‖ ^ 2 + (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖r‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      show ⟪w, r⟫_ℝ = a * ⟪w, u⟫_ℝ + b * ⟪w, v⟫_ℝ by
        simp only [r, inner_add_right, real_inner_smul_right]]
    linear_combination (‖w‖ ^ 2) * hab
  have h := add_le_add (mul_le_mul_of_nonneg_left (hl u (mem_fixedPoints_iff.mp hu)) ha)
    (mul_le_mul_of_nonneg_left (hl v (mem_fixedPoints_iff.mp hv)) hb)
  rw [he, he, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h
  exact mem_fixedPoints_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖T r - r‖] : ‖T r - r‖ ^ 2 = 0))))

alias nonexpansive_demiclosedness := demiclosednessPrinciple

@[deprecated (since := "2026-12-13")]
alias eq_self_of_weak_tendsto_of_norm_sub_tendsto_zero :=
  OptimizationDynamics.demiclosednessPrinciple

end OptimizationDynamics
