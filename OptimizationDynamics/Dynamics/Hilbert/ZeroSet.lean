/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Vanishing residuals and the zero set

For a continuous operator `T` and a sequence `z_t` whose residual `‖T z_t‖` tends to zero, every
cluster point of `z_t` is a zero of `T`; if moreover `z_t` is bounded and closed balls are
compact (e.g. in finite dimension), the distance from `z_t` to the zero set of `T` tends to zero.
These are the last steps of the convergence proofs of the first-order methods of
`OptimizationDynamics.Dynamics.Hilbert`.

## Main results

* `apply_eq_zero_of_mapClusterPt`: cluster points are zeros.
* `tendsto_infDist_setOfPred_apply_eq_zero`: `dist(z_t, zer T) → 0` in a proper space.
* `norm_apply_le_mul_infDist`, `not_tendsto_infDist_of_not_tendsto_norm_apply`: for an
  `L`-Lipschitz operator with a zero, `‖T x‖ ≤ L · dist(x, zer T)`, so a residual that does not
  tend to `0` forces a distance that does not tend to `0`.
-/

public section

open Filter Topology
open scoped NNReal

namespace OptimizationDynamics

/-! ### Residual and distance -/

section Distance

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {L : ℝ≥0}

/-- **The residual bounds the distance to the zero set**: for an `L`-Lipschitz operator with a
zero, `‖T x‖ ≤ L · dist(x, zer T)`. -/
theorem norm_apply_le_mul_infDist (hT : LipschitzWith L T) (hz : ∃ z, T z = 0) (x : E) :
    ‖T x‖ ≤ L * Metric.infDist x {y | T y = 0} := by
  obtain ⟨z, hz⟩ := hz
  have hne : {y | T y = 0}.Nonempty := ⟨z, hz⟩
  have hle : ∀ y, T y = 0 → ‖T x‖ ≤ L * dist x y := fun y hy ↦ by
    have := hT.dist_le_mul x y
    rwa [dist_eq_norm, hy, sub_zero] at this
  rcases (zero_le : (0 : ℝ≥0) ≤ L).lt_or_eq with hL | hL
  · have hL' : (0 : ℝ) < L := hL
    rw [← div_le_iff₀' hL']
    exact (Metric.le_infDist hne).mpr fun y hy ↦ by
      rw [div_le_iff₀' hL']
      exact hle y hy
  · have := hle z hz
    rw [← hL, NNReal.coe_zero, zero_mul] at this ⊢
    exact this

/-- **A residual that does not tend to `0` forces a distance that does not tend to `0`**, for an
`L`-Lipschitz operator with a zero. -/
theorem not_tendsto_infDist_of_not_tendsto_norm_apply (hT : LipschitzWith L T)
    (hz : ∃ z, T z = 0) {x : ℕ → E} (h : ¬ Tendsto (fun t ↦ ‖T (x t)‖) atTop (𝓝 0)) :
    ¬ Tendsto (fun t ↦ Metric.infDist (x t) {y | T y = 0}) atTop (𝓝 0) := fun hd ↦ h <| by
  have h0 := hd.const_mul (L : ℝ)
  rw [mul_zero] at h0
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_apply_le_mul_infDist hT hz (x t)) h0

end Distance

/-! ### Vanishing residuals -/

section Residual

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {T : E → F} {z : ℕ → E}

/-- If `T` is continuous and `‖T z_t‖ → 0`, every cluster point of `z_t` is a zero of `T`. -/
theorem apply_eq_zero_of_mapClusterPt (hT : Continuous T)
    (hres : Tendsto (fun t ↦ ‖T (z t)‖) atTop (𝓝 0)) {x : E} (hx : MapClusterPt x atTop z) :
    T x = 0 := by
  have h1 : MapClusterPt (T x) atTop (fun t ↦ T (z t)) := hx.continuousAt_comp hT.continuousAt
  exact eq_of_nhds_neBot (h1.clusterPt.mono (tendsto_zero_iff_norm_tendsto_zero.mpr hres))

/-- If `T` is continuous on a proper space, `z_t` stays in a closed ball and `‖T z_t‖ → 0`, then
`dist(z_t, zer T) → 0`. -/
theorem tendsto_infDist_setOfPred_apply_eq_zero [ProperSpace E] (hT : Continuous T)
    (hres : Tendsto (fun t ↦ ‖T (z t)‖) atTop (𝓝 0)) {w : E} {R : ℝ}
    (hball : ∀ t, z t ∈ Metric.closedBall w R) :
    Tendsto (fun t ↦ Metric.infDist (z t) {x | T x = 0}) atTop (𝓝 0) := by
  have hres' : Tendsto (fun t ↦ T (z t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hres
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall w R).tendsto_subseq fun n ↦ hball (ns n)
  refine ⟨φ, ?_⟩
  have hx : T x = 0 := tendsto_nhds_unique ((hT.tendsto x).comp hlim)
    (hres'.comp (hns.comp hφ.tendsto_atTop))
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun n ↦ Metric.infDist_le_dist_of_mem (show x ∈ {x | T x = 0} from hx)) ?_
  simpa [Function.comp_def] using tendsto_iff_dist_tendsto_zero.mp hlim

@[deprecated (since := "2026-10-06")] alias tendsto_infDist_setOf_apply_eq_zero :=
  tendsto_infDist_setOfPred_apply_eq_zero

end Residual

end OptimizationDynamics
