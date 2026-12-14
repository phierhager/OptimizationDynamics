/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Meta.Provenance

/-!
# The natural residual of a variational inequality

For an operator `T : H → H` on a real inner product space, a metric projection `P` onto a convex
set `s` and a step `γ`, the *natural residual* at `z` is `‖z - P (z - γ T z)‖`. It vanishes exactly
at the solutions of the variational inequality of `T` on `s` (for `γ > 0`), and it is the standard
stationarity measure of projection methods.

The variational inequality is that of the operator `fun x ↦ innerSL ℝ (T x)` in the sense of
`IsVISolution`.

## Main definitions

* `naturalResidual P T γ z`: the natural residual `‖z - P (z - γ • T z)‖`.

## Main results

* `naturalResidual_eq_zero_iff`: for `γ > 0` the natural residual vanishes exactly at the solutions
  of the variational inequality.
* `naturalResidual_le`: it is bounded by `γ ‖T z + n‖` for every normal vector `n` of `s` at
  `z ∈ s`.
* `naturalResidual_le_add`, `continuous_naturalResidual`: it is Lipschitz for Lipschitz `T`, and
  continuous for continuous `T`.

## References

* [facchinei2004], for the natural map of a variational inequality and its residual.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Set H} {P T : H → H}
  {γ : ℝ} {z : H}

/-- The *natural residual* `‖z - P (z - γ • T z)‖` of the operator `T` with step `γ`, for a
projection `P`. -/
noncomputable def naturalResidual (P T : H → H) (γ : ℝ) (z : H) : ℝ :=
  ‖z - P (z - γ • T z)‖

theorem naturalResidual_nonneg : 0 ≤ naturalResidual P T γ z := norm_nonneg _

/-- **The natural residual vanishes exactly at the solutions.** For a metric projection `P` onto
`s` and `γ > 0`, `‖z - P (z - γ T z)‖ = 0` if and only if `z` solves the variational inequality of
`T` on `s`. -/
@[main_result, folklore]
theorem naturalResidual_eq_zero_iff (hP : IsMetricProjection s P) (hγ : 0 < γ) :
    naturalResidual P T γ z = 0 ↔ IsVISolution (fun x ↦ innerSL ℝ (T x)) s z := by
  rw [naturalResidual, norm_eq_zero, sub_eq_zero, eq_comm, hP.apply_eq_iff]
  simp only [IsVISolution, innerSL_apply_apply, sub_sub_cancel_left, inner_neg_left,
    real_inner_smul_left, neg_nonpos]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  constructor
  · exact fun h ↦ nonneg_of_mul_nonneg_right h hγ
  · exact mul_nonneg hγ.le

/-- The natural residual is at most `γ ‖T z + n‖` for every normal vector `n` of `s` at `z ∈ s`.
-/
theorem naturalResidual_le (hP : IsMetricProjection s P) (hγ : 0 ≤ γ) (hz : z ∈ s) {n : H}
    (hn : innerSL ℝ n ∈ normalCone s z) : naturalResidual P T γ z ≤ γ * ‖T z + n‖ := by
  have hfix : P (z + γ • n) = z :=
    hP.apply_add_of_innerSL_mem_normalCone hz (by rw [map_smul]; exact smul_mem_normalCone hn hγ)
  have h := hP.norm_sub_le (z + γ • n) (z - γ • T z)
  rw [hfix] at h
  have e : z + γ • n - (z - γ • T z) = γ • (T z + n) := by rw [smul_add]; abel
  rwa [e, norm_smul, Real.norm_of_nonneg hγ] at h

/-- With `n = 0`: the natural residual at `z ∈ s` is at most `γ ‖T z‖`. -/
theorem naturalResidual_le_mul_norm (hP : IsMetricProjection s P) (hγ : 0 ≤ γ) (hz : z ∈ s) :
    naturalResidual P T γ z ≤ γ * ‖T z‖ := by
  simpa using naturalResidual_le (T := T) hP hγ hz (n := 0) (by simp)

/-- The natural residual is Lipschitz for a `K`-Lipschitz operator:
`r(z) ≤ r(w) + (2 + γ K) ‖z - w‖`. -/
theorem naturalResidual_le_add (hP : IsMetricProjection s P) (hγ : 0 ≤ γ) {K : NNReal}
    (hT : LipschitzWith K T) (z w : H) :
    naturalResidual P T γ z ≤ naturalResidual P T γ w + (2 + γ * K) * ‖z - w‖ := by
  unfold naturalResidual
  have h1 := hP.norm_sub_le (z - γ • T z) (w - γ • T w)
  have e : z - γ • T z - (w - γ • T w) = (z - w) - γ • (T z - T w) := by rw [smul_sub]; abel
  rw [e] at h1
  have hlip : ‖T z - T w‖ ≤ K * ‖z - w‖ := by
    simpa [dist_eq_norm] using hT.dist_le_mul z w
  have h2 : ‖(z - w) - γ • (T z - T w)‖ ≤ ‖z - w‖ + γ * (K * ‖z - w‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hγ]
    gcongr
  have e2 : z - P (z - γ • T z) = (w - P (w - γ • T w)) + (z - w)
      + (P (w - γ • T w) - P (z - γ • T z)) := by abel
  rw [e2]
  have h3 := norm_add₃_le (a := w - P (w - γ • T w)) (b := z - w)
    (c := P (w - γ • T w) - P (z - γ • T z))
  rw [norm_sub_rev (P (w - γ • T w))] at h3
  nlinarith [norm_nonneg (z - w)]

/-- The natural residual is continuous for a continuous operator. -/
theorem continuous_naturalResidual (hP : IsMetricProjection s P) (hT : Continuous T) (γ : ℝ) :
    Continuous (naturalResidual P T γ) := by
  have hPc := hP.continuous
  unfold naturalResidual
  fun_prop

/-- Without constraints the natural residual is `|γ| ‖T z‖`. -/
@[simp]
theorem naturalResidual_id : naturalResidual id T γ z = |γ| * ‖T z‖ := by
  simp [naturalResidual, norm_smul]

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (naturalResidual naturalResidual_nonneg naturalResidual_eq_zero_iff naturalResidual_le
  naturalResidual_le_mul_norm naturalResidual_le_add continuous_naturalResidual
  naturalResidual_id)

end OptimizationDynamics
