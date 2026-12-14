/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.ProjectedGradient

import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Projected gradient for strongly monotone variational inequalities

Strong monotonicity and a Lipschitz bound on the feasible set make the projected
step contractive. The same factor gives a natural-residual error bound.
-/

public section

open Function Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F P : H → H} {s : Set H} {L : NNReal} {μ γ : ℝ} {x y : H}

/-- **Projected-gradient convergence.** A strongly monotone Lipschitz field on
a nonempty closed convex feasible set has a unique VI solution. Starting at a
feasible point, projected steps with `0 < γ` and `γ L² < 2 μ` converge in norm
and have the per-step distance factor `√(1 - 2 γ μ + γ² L²)` on a nonsingleton set.
This is the contractive projection argument in [facchinei2004] on a Hilbert space. -/
@[main_result, cite facchinei2004 "Projection method for strongly monotone VIs"
    (relation := generalizes),
  convergence (problem := stronglyMonotone) (algorithm := projectedGradient) (mode := lastIterate)
    (rate := "Geometric distance bound")]
theorem projectedGradient_linear_convergence_of_strong_monotonicity [CompleteSpace H]
    (hs : IsClosed s) (hconv : Convex ℝ s) (hx : x ∈ s)
    (hF : IsStronglyMonotoneOn μ (fun z ↦ innerSL ℝ (F z)) s)
    (hL : LipschitzOnWith L F s) (hγ : 0 < γ) (hstep : γ * (L : ℝ) ^ 2 < 2 * μ) :
    let iterates := projectedGradientIterate γ F (metricProjection s) x
    ∃ p, IsVISolution (fun z ↦ innerSL ℝ (F z)) s p ∧
      Tendsto iterates atTop (𝓝 p) ∧
      ∀ n : ℕ, ‖iterates n - p‖ ≤ (projectedGradientFactor μ L γ : ℝ) ^ n * ‖x - p‖ := by
  dsimp only
  let T := projectedGradientStep γ F (metricProjection s)
  let q := projectedGradientFactor μ L γ
  have hP := isMetricProjection_metricProjection ⟨x, hx⟩ hs.isComplete hconv
  have hmap : MapsTo T s s := fun z _ ↦ hP.mem (z - γ • F z)
  have hcon : ContractingWith q (hmap.restrict T s s) := by
    refine ⟨projectedGradientFactor_lt_one hγ hstep, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    change dist (T a) (T b) ≤ q * dist (a : H) (b : H)
    simpa only [dist_eq_norm] using norm_projectedGradient_sub_le hP hF hL hγ.le a.2 b.2
  obtain ⟨p, hp, hfix, hlim, _⟩ :=
    ContractingWith.exists_fixedPoint' hs.isComplete hmap hcon hx (edist_ne_top _ _)
  refine ⟨p, (projectedGradientStep_eq_self_iff hP hγ).mp hfix.eq, hlim, ?_⟩
  have hrec (n : ℕ) : ‖T^[n + 1] x - p‖ ≤ (q : ℝ) * ‖T^[n] x - p‖ := by
    rw [Function.iterate_succ_apply']
    have h : ‖T (T^[n] x) - T p‖ ≤ (q : ℝ) * ‖T^[n] x - p‖ :=
      norm_projectedGradient_sub_le hP hF hL hγ.le ((hmap.iterate n) hx) hp
    rwa [hfix.eq] at h
  intro n
  exact le_pow_mul_of_le_mul (u := fun n ↦ ‖T^[n] x - p‖) q.coe_nonneg hrec n

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias projectedGradient_tendsto :=
  Splitting.projectedGradient_linear_convergence_of_strong_monotonicity

@[deprecated (since := "2026-12-13")]
alias Splitting.projectedGradient_iterate_tendsto_of_stronglyMonotone :=
  OptimizationDynamics.Splitting.projectedGradient_linear_convergence_of_strong_monotonicity

@[deprecated (since := "2026-12-13")]
alias Splitting.projectedGradient_linearConvergence_of_strongMonotonicity :=
  OptimizationDynamics.Splitting.projectedGradient_linear_convergence_of_strong_monotonicity

end OptimizationDynamics
