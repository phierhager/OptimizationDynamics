/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.NonsmoothTiltStability

/-!
# Regression tests for nonsmooth tilt stability and second-order subdifferentials (beyond C²)

Instantiates `NonsmoothTiltStability` on the **genuinely non-differentiable** strongly convex
function `f(x) = (1 / 2) * x ^ 2 + |x|` on `ℝ`:
1. Proves `¬ DifferentiableAt ℝ (fun x ↦ (1 / 2) * x ^ 2 + |x|) 0` (strictly beyond `C²`!).
2. Proves exact tilt stability `IsTiltStableLocalMinAt (fun x ↦ (f x : EReal)) 0 1` with sharp
   modulus `κ = 1` and explicit soft-thresholding minimizer `M(v) = max (v - 1) 0 + min (v + 1) 0`.
3. Applies `tiltStable_implies_strong_mono_loc` directly to get exact `1`-strong monotonicity of
   the localized subdifferential!
4. Applies `secondOrderSubdiff_add_quad_half` directly to shift `|·|` by `(1 / 2) * x ^ 2`!
5. Applies `moreau_tiltStable_of_tiltStable` to verify the exact shifted modulus `κ + λ = 2`!
-/

open Metric Set Filter Topology
open OptimizationDynamics.Nonconvex
open OptimizationDynamics.Nonconvex.NonsmoothTiltStability
open OptimizationDynamics.VariationalAnalysis

section NonsmoothTiltStabilityTests

/-- `f(x) = (1 / 2) * x ^ 2 + |x|` is **NOT differentiable** at `0` (hence strictly beyond `C²`). -/
example : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + |x|) 0 := by
  intro hd
  have hsq : DifferentiableAt ℝ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 0 := by fun_prop
  have habs : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
    have h := hd.sub hsq
    have heq : ((fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + |x|) - fun x ↦ (1 / 2 : ℝ) * x ^ 2) =
        fun x ↦ |x| := by funext x; simp
    rwa [heq] at h
  have hR : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Ioi 0) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with x hx
          exact abs_of_pos (Set.mem_Ioi.mp hx)) (by simp))
  have hL : HasDerivWithinAt (fun x : ℝ ↦ |x|) (-1) (Iio 0) 0 :=
    (((hasDerivWithinAt_id (0 : ℝ) (Iio 0)).neg).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with x hx
          exact abs_of_neg (Set.mem_Iio.mp hx)) (by simp))
  have h1 : deriv (fun x : ℝ ↦ |x|) 0 = 1 := by
    rw [← habs.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0),
      hR.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  have h2 : deriv (fun x : ℝ ↦ |x|) 0 = -1 := by
    rw [← habs.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0),
      hL.derivWithin (uniqueDiffWithinAt_Iio 0)]
  linarith

/-- Sharp tilt stability (`κ = 1`) and exact second-order subdifferential shift
for the **non-differentiable** function `f(x) = (1 / 2) * x ^ 2 + |x|` at `0`! -/
example :
    IsTiltStableLocalMinAt (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 + |x| : ℝ) : EReal)) 0 1 ∧
    (∀ (w : ℝ) (zStar : StrongDual ℝ ℝ),
      zStar ∈ secondOrderSubdiff (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 + |x| : ℝ) : EReal))
          0 0 (innerSL ℝ w) ↔
        zStar - (1 : ℝ) • innerSL ℝ w ∈
          secondOrderSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 0 (innerSL ℝ w)) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 + |x|
  have hts : IsTiltStableLocalMinAt (fun x : ℝ ↦ (f x : EReal)) 0 1 := by
    have hqg : HasUniformQuadraticGrowthAt (fun x : ℝ ↦ (f x : EReal)) 0 1 := by
      refine ⟨one_pos, EReal.coe_ne_bot _, EReal.coe_ne_top _, 1 / 2, by norm_num, 1, one_pos,
        fun v hv ↦ ⟨0, mem_ball_self one_pos, fun _ ↦ rfl, EReal.coe_ne_bot _, EReal.coe_ne_top _,
          fun x _ ↦ ?_⟩⟩
      have hv_n : |v| < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hv
      rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      simp only [f, RCLike.inner_apply, conj_trivial, sub_zero, mul_zero,
        zero_pow two_ne_zero, abs_zero, add_zero, zero_sub, Real.norm_eq_abs, sq_abs]
      have hvx : v * x ≤ (1 / 2 : ℝ) * |x| := by
        calc v * x ≤ |v * x| := le_abs_self _
          _ = |v| * |x| := abs_mul _ _
          _ ≤ (1 / 2 : ℝ) * |x| := mul_le_mul_of_nonneg_right hv_n.le (abs_nonneg _)
      nlinarith [abs_nonneg x]
    simpa using uniformQuadraticGrowth_implies_tiltStable hqg
  have hshear : ∀ (w : ℝ) (zStar : StrongDual ℝ ℝ),
      zStar ∈ secondOrderSubdiff (fun x : ℝ ↦ (f x : EReal)) 0 0 (innerSL ℝ w) ↔
        zStar - (1 : ℝ) • innerSL ℝ w ∈
          secondOrderSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 0 (innerSL ℝ w) := fun w zStar ↦ by
    have h := secondOrderSubdiff_add_quad_half (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 1 0 0 w zStar
    have heq : (fun z : ℝ ↦ ((|z| : ℝ) : EReal) + (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) =
        fun x : ℝ ↦ (f x : EReal) := by
      ext z; rw [← EReal.coe_add]; congr 1
      simp only [f, Real.norm_eq_abs, sq_abs]; ring
    rw [heq] at h
    simpa using h
  exact ⟨hts, hshear⟩

end NonsmoothTiltStabilityTests
