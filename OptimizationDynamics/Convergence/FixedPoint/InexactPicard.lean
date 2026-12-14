/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Nonexpansive
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import OptimizationDynamics.Dynamics.FixedPoint.Demiclosed
import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Dynamics.FixedPoint.KrasnoselskiiMann

/-!
# Inexact Picard iteration of averaged maps

Summable additive errors preserve weak fixed-point convergence and asymptotic
regularity. The proof uses the distance-profile criterion and demiclosedness.
-/

public section

open Filter Function Set Topology

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H → H} {x e : ℕ → H} {a : ℝ}

omit [CompleteSpace H] in
private theorem IsAveraged.norm_sq_add_residual_le (hT : IsAveraged a T) {p : H}
    (hp : T p = p) (z : H) :
    ‖T z - p‖ ^ 2 + ((1 - a) / a) * ‖z - T z‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by
  obtain ⟨ha, ha', R, hRL, hR⟩ := hT
  have hRp : R p = p := by
    have H : a • (R p - p) = (1 - a) • p + a • R p - p := by module
    rw [← hR, hp, sub_self] at H
    exact sub_eq_zero.mp ((smul_eq_zero.mp H).resolve_left ha.ne')
  have hz : z - T z = a • (z - R z) := by rw [hR]; module
  have hstep := norm_mannStep_sub_sq_add_le (x := z) hRL hRp ha.le ha'.le
  change ‖(1 - a) • z + a • R z - p‖ ^ 2 + a * (1 - a) * ‖z - R z‖ ^ 2 ≤
    ‖z - p‖ ^ 2 at hstep
  rw [hz, hR z, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
  have hcoef : (1 - a) / a * a ^ 2 = a * (1 - a) := by field_simp
  simpa only [← mul_assoc, hcoef] using hstep

/-- Picard iteration of an averaged map with summable additive errors converges
weakly to a fixed point, with vanishing residual. This is the unit-relaxation
case of the error-tolerant averaged iteration in [combettes2004]. -/
@[main_result, cite combettes2004 "Perturbed iterations of averaged operators"
  (relation := specializes),
  convergence (problem := general) (algorithm := picard) (mode := lastIterate)
    (rate := "weak convergence with summable additive errors and vanishing residual")]
theorem IsAveraged.inexact_weak_convergence (hT : IsAveraged a T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ n, x (n + 1) = T (x n) + e n)
    (he : Summable fun n ↦ ‖e n‖) :
    (∃ p ∈ fixedPoints T, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop
      (𝓝 (toWeakSpace ℝ H p))) ∧ Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) := by
  have hdist {p : H} (hp : p ∈ fixedPoints T) :
      ∃ l, Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 l) := by
    have hTp := mem_fixedPoints_iff.mp hp
    refine deterministicRobbinsSiegmund_convergence (V := fun n ↦ ‖x n - p‖) (a := 0)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ norm_nonneg _) he ?_
    intro n
    rw [Pi.zero_apply, add_zero, hx n, add_sub_right_comm]
    have hn : ‖T (x n) - p‖ ≤ ‖x n - p‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, hTp] using
        hT.lipschitzWith_one.dist_le_mul (x n) p
    exact (norm_add_le _ _).trans (add_le_add_left hn _)
  obtain ⟨p, hp⟩ := hfix
  obtain ⟨l, hl⟩ := hdist hp
  have hb : Bornology.IsBounded (range x) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hl).subset_closedBall (0 : ℝ)
    apply (Metric.isBounded_closedBall (x := p) (r := R)).subset
    rintro _ ⟨n, rfl⟩
    have h := hR (mem_range_self n)
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, Real.norm_of_nonneg (norm_nonneg _)]
      using h
  have hshift := hl.comp (tendsto_add_atTop_nat 1)
  have he₀ := he.tendsto_atTop_zero
  have hTd : Tendsto (fun n ↦ ‖T (x n) - p‖) atTop (𝓝 l) := by
    refine hshift.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) he₀)
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [hx n]
    simp only [add_sub_right_comm, sub_self, zero_add, le_rfl]
  have hlimit : Tendsto (fun n ↦ ‖x n - p‖ ^ 2 - ‖T (x n) - p‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using (hl.pow 2).sub (hTd.pow 2)
  have ha := hT.1
  have hcoef : 0 < (1 - a) / a := div_pos (sub_pos.mpr hT.2.1) ha
  have hr₂ : Tendsto (fun n ↦ ‖x n - T (x n)‖ ^ 2) atTop (𝓝 0) := by
    have hlim' := hlimit.div_const ((1 - a) / a)
    rw [zero_div] at hlim'
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hlim'
    apply (le_div_iff₀' hcoef).mpr
    linarith only [hT.norm_sq_add_residual_le (mem_fixedPoints_iff.mp hp) (x n)]
  have hr : Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hr₂.sqrt
  refine ⟨exists_tendsto_toWeakSpace_of_tendsto_distances hb (fun _ h ↦ hdist h) ?_, hr⟩
  intro φ hφ q hq
  exact mem_fixedPoints_iff.mpr (demiclosednessPrinciple
    hT.lipschitzWith_one hq (hr.comp hφ.tendsto_atTop))

end OptimizationDynamics
