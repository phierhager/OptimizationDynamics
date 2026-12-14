/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.VariationalStability
import OptimizationDynamics.Dynamics.Lyapunov.Detectability
import OptimizationDynamics.Dynamics.Lyapunov.Discrete
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Discrete learning dynamics at Minty solutions

Let `x n ∈ s` be the iterates of a discrete learning scheme for an operator `F` (for instance the
game operator of a game with losses) and `z` a Minty solution (variationally stable state). Mirror
descent, dual averaging and their inexact variants admit an energy `E n ≥ 0` (a Bregman divergence
or Fenchel coupling to `z`) satisfying the Lyapunov recursion

`E (n + 1) ≤ E n - w n * F (x n) (x n - z) + r n`

with learning weights `w n ≥ w₀ > 0` and remainders `r n ≥ 0`. This file draws the conclusions:
with summable remainders the dissipation `F (x n) (x n - z)` tends to `0` (and the best iterate
achieves `(V 0 + ∑_{k < N} r k) / (w₀ N)`, which is `O(1 / N)` when the remainders are
summable), every cluster point of the iterates at which the dissipation map is continuous equals
`z` if `z` is a strict Minty solution, and solves the variational inequality
under the weaker assumption that every zero of the dissipation does.

## Main results

* `dissipation_tendsto_zero`
* `best_iterate_dissipation_bound`
* `strictMinty_cluster_point_eq`
* `minty_cluster_point_solves_vi`

## References

* [zhou2020], [mertikopoulos2018]
-/

public section

open Filter Finset Topology

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → StrongDual ℝ E}
  {s : Set E} {z : E} {x : ℕ → E} {V w r : ℕ → ℝ} {w₀ : ℝ}

/-- **Vanishing dissipation.** If `z` is a Minty solution of `F` on `s`, the iterates stay in `s`
and the energy `V ≥ 0` satisfies `V (n + 1) ≤ V n - w n F (x n) (x n - z) + r n` with
`w n ≥ w₀ > 0` and summable remainders `r ≥ 0`, then `F (x n) (x n - z) → 0`. -/
@[convergence (problem := minty) (algorithm := mirrorDescent) (mode := lastIterate),
  folklore]
theorem dissipation_tendsto_zero (hz : IsMintySolution F s z)
    (hx : ∀ n, x n ∈ s) (hV : ∀ n, 0 ≤ V n) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, V (n + 1) ≤ V n - w n * F (x n) (x n - z) + r n) :
    Tendsto (fun n ↦ F (x n) (x n - z)) atTop (𝓝 0) :=
  tendsto_zero_of_le_sub_mul_add hV (fun n ↦ hz.2 (hx n)) hr hrs hw₀ hw hstep

/-- **Best-iterate rate.** Under the Lyapunov recursion at a Minty solution `z` with
`w n ≥ w₀ > 0`, for every `N > 0` some `n < N` has
`F (x n) (x n - z) ≤ (V 0 + ∑_{k < N} r k) / (w₀ N)`; this is `O(1 / N)` when the cumulative
remainders are bounded (e.g. summable). -/
@[convergence (problem := minty) (algorithm := mirrorDescent) (mode := bestIterate)
  (rate := "O((V₀ + ∑_{k<T} r k)/T)"), folklore]
theorem best_iterate_dissipation_bound (hz : IsMintySolution F s z)
    (hx : ∀ n, x n ∈ s) (hV : ∀ n, 0 ≤ V n) (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, V (n + 1) ≤ V n - w n * F (x n) (x n - z) + r n) {N : ℕ} (hN : 0 < N) :
    ∃ n < N, F (x n) (x n - z) ≤ (V 0 + ∑ k ∈ range N, r k) / (w₀ * N) :=
  best_iterate_bound hV (fun n ↦ hz.2 (hx n)) hw₀ hw hstep hN

/-- **Cluster points at a strict Minty solution.** Under the Lyapunov recursion with summable
remainders at a strict Minty solution `z` (a globally variationally stable state in the sense of
[mertikopoulos2018]), every cluster point `x̂ ∈ s` of the iterates at which the dissipation map
`x ↦ F x (x - z)` is continuous equals `z`. No convergence is claimed: the iterates need not have
a cluster point. -/
@[convergence (problem := minty) (algorithm := mirrorDescent) (mode := subsequential),
  folklore]
theorem strictMinty_cluster_point_eq (hz : IsStrictMintySolution F s z)
    (hx : ∀ n, x n ∈ s) (hV : ∀ n, 0 ≤ V n) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, V (n + 1) ≤ V n - w n * F (x n) (x n - z) + r n) {y : E} (hy : y ∈ s)
    (hyc : ContinuousAt (fun x ↦ F x (x - z)) y) (hcl : MapClusterPt y atTop x) : y = z :=
  hz.eq_of_apply_eq_zero hy (weakLasallePrinciple (D := fun x ↦ F x (x - z))
    (dissipation_tendsto_zero hz.isMintySolution hx hV hr hrs hw₀ hw hstep)
    hyc hcl)

/-- **Weak LaSalle principle for discrete learning.** Under the Lyapunov recursion with summable
remainders at a Minty solution `z` such that every zero of the dissipation in `s` solves the
variational inequality, every cluster point `x̂ ∈ s` of the iterates at which the dissipation map
is continuous solves the variational inequality. No convergence is claimed. -/
@[convergence (problem := minty) (algorithm := mirrorDescent) (mode := subsequential),
  folklore]
theorem minty_cluster_point_solves_vi (hz : IsMintySolution F s z)
    (hzero : ∀ ⦃y⦄, y ∈ s → F y (y - z) = 0 → IsVISolution F s y)
    (hx : ∀ n, x n ∈ s) (hV : ∀ n, 0 ≤ V n) (hr : ∀ n, 0 ≤ r n) (hrs : Summable r)
    (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, V (n + 1) ≤ V n - w n * F (x n) (x n - z) + r n) {y : E} (hy : y ∈ s)
    (hyc : ContinuousAt (fun x ↦ F x (x - z)) y) (hcl : MapClusterPt y atTop x) :
    IsVISolution F s y :=
  hzero hy (weakLasallePrinciple (D := fun x ↦ F x (x - z))
    (dissipation_tendsto_zero hz hx hV hr hrs hw₀ hw hstep) hyc hcl)

@[deprecated (since := "2026-12-13")]
alias exists_lt_dissipation_le_div_of_le_sub_mul_add :=
  best_iterate_dissipation_bound

@[deprecated (since := "2026-12-13")]
alias tendsto_dissipation_zero_of_le_sub_mul_add := dissipation_tendsto_zero

alias minty_dissipation_vanishes := dissipation_tendsto_zero

@[deprecated (since := "2026-12-13")]
alias eq_of_mapClusterPt_of_le_sub_mul_add := OptimizationDynamics.strictMinty_cluster_point_eq

@[deprecated (since := "2026-12-13")]
alias isVISolution_of_mapClusterPt_of_le_sub_mul_add :=
  OptimizationDynamics.minty_cluster_point_solves_vi

@[deprecated (since := "2026-12-13")]
alias bestIterateDissipationBound := OptimizationDynamics.best_iterate_dissipation_bound

@[deprecated (since := "2026-12-13")]
alias minty_clusterPoint_solvesVI := OptimizationDynamics.minty_cluster_point_solves_vi

@[deprecated (since := "2026-12-13")]
alias strictMinty_clusterPoint_eq := OptimizationDynamics.strictMinty_cluster_point_eq

end OptimizationDynamics
