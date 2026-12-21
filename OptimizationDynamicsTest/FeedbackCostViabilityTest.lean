/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.ConstrainedViability
import OptimizationDynamics.OptimalControl.FeedbackPolicies
import OptimizationDynamics.OptimalControl.FiniteHorizonCost

/-! # Tests and standard-dependency checks for `13.04`, `13.07`, and `13.09`

Concrete examples exercising continuous-time state-constrained invariance and viability
(`13.04`), closed-loop feedback realization and invariance (`13.07`), and finite-horizon Bolza
cost reductions and feedback/open-loop value equality (`13.09`), plus `#print axioms` audits for
every `@[main_result]` declaration.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamicsTest.FeedbackCostViability

open OptimizationDynamics.OptimalControl

/-- Simple 1D controlled Carathéodory system `x' = -x + u` on `[0, 1]` with `u ∈ [-1, 1]`. -/
def scalarControlSystem : ControlledCaratheodorySystem ℝ ℝ where
  f := fun _ x u ↦ -x + u
  a := 0
  b := 1
  k := fun _ ↦ 1
  g := fun _ ↦ 1
  admissible := fun _ ↦ Icc (-1 : ℝ) 1
  hab := zero_le_one
  hk_int := integrableOn_const (by simp)
  hk_nn := Eventually.of_forall fun _ ↦ zero_le_one
  hg_int := integrableOn_const (by simp)
  hf_meas x u hu :=
    (aestronglyMeasurable_const.add hu.1.stronglyMeasurable.aestronglyMeasurable)
  hf_bound := Eventually.of_forall fun _ u₀ hu₀ ↦ by
    rw [neg_zero, zero_add, Real.norm_eq_abs, abs_le]
    exact hu₀
  hf_lip := Eventually.of_forall fun _ u₀ _ x y ↦ by
    have : -x + u₀ - (-y + u₀) = -(x - y) := by ring
    rw [this, norm_neg, one_mul]

/-- Feedback law `π(t, x) = 0` is admissible for `scalarControlSystem`. -/
theorem zero_feedback_admissible :
    IsFeedbackAdmissible scalarControlSystem (fun _ ↦ 1) (fun _ _ ↦ (0 : ℝ)) :=
  isFeedbackAdmissible_const scalarControlSystem
    (Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩)

/-- **13.04 witness (Clarke barrier invariance):** for `x' = -x + 0` on `[0, 1]` with barrier
`h(x) = x` and `x₀ = 0`, the sublevel set `{x | x ≤ 0}` is forward invariant. -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    scalarControlSystem.state 0
      (isOpenLoopAdmissible_const (C := Icc (-1 : ℝ) 1) 0 1 (v := 0)
        ⟨by norm_num, by norm_num⟩) t ≤ 0 := by
  have hh_loc : LocallyLipschitz (id : ℝ → ℝ) := LipschitzWith.id.locallyLipschitz
  have hclarke_id : ∀ x v : ℝ,
      OptimizationDynamics.VariationalAnalysis.clarkeDirDeriv id x v = (v : EReal) := by
    intro x v
    rw [OptimizationDynamics.VariationalAnalysis.clarkeDirDeriv_def]
    have hcongr : (fun p : ℝ × ℝ ↦ (((p.1 + p.2 • v - p.1) / p.2 : ℝ) : EReal))
        =ᶠ[𝓝 x ×ˢ 𝓝[>] (0 : ℝ)] fun _ ↦ (v : EReal) := by
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin] with p hp
      have hp2 : p.2 ≠ 0 := ne_of_gt hp.2
      simp only [smul_eq_mul, add_sub_cancel_left]
      congr 1; field_simp [hp2]
    simpa [Filter.limsup_const] using Filter.limsup_congr hcongr
  have hbar : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ x : ℝ, 0 < x →
      OptimizationDynamics.VariationalAnalysis.clarkeDirDeriv id x (-x + 0) ≤
        ((0 * x : ℝ) : EReal) := by
    refine Eventually.of_forall fun _ x hx ↦ ?_
    rw [hclarke_id x (-x + 0)]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact state_constrained_control_invariance_barrier scalarControlSystem hh_loc
    (m := fun _ ↦ (0 : ℝ)) (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
    (le_rfl : (0 : ℝ) ≤ 0)
    (isOpenLoopAdmissible_const (C := Icc (-1 : ℝ) 1) 0 1 (v := 0)
      ⟨by norm_num, by norm_num⟩) hbar

/-- **13.07 witness (feedback open-loop realization).** -/
example :
    ∃ hu : IsOpenLoopAdmissible scalarControlSystem.admissible 0 1
      (feedbackControlRealization scalarControlSystem zero_feedback_admissible 0),
      EqOn (scalarControlSystem.state 0 hu)
        (feedbackClosedLoopState scalarControlSystem zero_feedback_admissible 0) (Icc 0 1) :=
  feedback_open_loop_realization scalarControlSystem zero_feedback_admissible 0

/-- **13.07 witness (closed-loop Clarke barrier invariance).** -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    feedbackClosedLoopState scalarControlSystem zero_feedback_admissible 0 t ≤ 0 := by
  have hh_loc : LocallyLipschitz (id : ℝ → ℝ) := LipschitzWith.id.locallyLipschitz
  have hclarke_id : ∀ x v : ℝ,
      OptimizationDynamics.VariationalAnalysis.clarkeDirDeriv id x v = (v : EReal) := by
    intro x v
    rw [OptimizationDynamics.VariationalAnalysis.clarkeDirDeriv_def]
    have hcongr : (fun p : ℝ × ℝ ↦ (((p.1 + p.2 • v - p.1) / p.2 : ℝ) : EReal))
        =ᶠ[𝓝 x ×ˢ 𝓝[>] (0 : ℝ)] fun _ ↦ (v : EReal) := by
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin] with p hp
      have hp2 : p.2 ≠ 0 := ne_of_gt hp.2
      simp only [smul_eq_mul, add_sub_cancel_left]
      congr 1; field_simp [hp2]
    simpa [Filter.limsup_const] using Filter.limsup_congr hcongr
  refine feedback_state_constraint_invariance_barrier scalarControlSystem
    zero_feedback_admissible hh_loc (m := fun _ ↦ (0 : ℝ))
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
    (le_rfl : (0 : ℝ) ≤ 0) ?_
  refine Eventually.of_forall fun _ x hx ↦ ?_
  rw [hclarke_id x]
  dsimp only [scalarControlSystem, id_eq] at hx ⊢
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- **13.09 witness (exact feedback = open-loop Bolza optimal value equality).** -/
example (L : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (x₀ : ℝ) :
    bolzaValueFeedback scalarControlSystem L Φ x₀ =
      bolzaValueOpenLoop scalarControlSystem L Φ x₀ :=
  (inf_feedback_cost_eq_inf_open_loop_cost scalarControlSystem L Φ x₀).2

/-- **13.09 witness (Bolza = Mayer reduction for zero running cost).** -/
example (x₀ : ℝ) :
    let hu := isOpenLoopAdmissible_const (C := Icc (-1 : ℝ) 1) 0 1 (v := 0)
      ⟨by norm_num, by norm_num⟩
    reducedBolzaCost scalarControlSystem (fun _ _ _ ↦ (0 : ℝ)) (fun x ↦ x) x₀ hu =
      scalarControlSystem.state x₀ hu 1 := by
  intro hu
  have h := (bolza_eq_mayer_reduction scalarControlSystem (fun _ _ _ ↦ (0 : ℝ)) (fun x ↦ x)
    x₀ hu integrableOn_zero).2.2.2
  simpa [mayerCost, scalarControlSystem] using h

/-- **13.09 witness (Bolza = Lagrange reduction for `Φ(x) = x²`).** -/
example (x₀ : ℝ) :
    let hu := isOpenLoopAdmissible_const (C := Icc (-1 : ℝ) 1) 0 1 (v := 0)
      ⟨by norm_num, by norm_num⟩
    let Φ : ℝ → ℝ := fun x ↦ x ^ 2
    reducedBolzaCost scalarControlSystem (fun _ _ _ ↦ (0 : ℝ)) Φ x₀ hu =
      Φ x₀ + lagrangeCost
        (fun t y v ↦ 0 + fderiv ℝ Φ y (scalarControlSystem.f t y v))
        0 1 (scalarControlSystem.state x₀ hu) (fun _ ↦ 0) := by
  intro hu Φ
  have hΦ : ContDiff ℝ 1 Φ := contDiff_id.pow 2
  exact bolza_eq_lagrange_reduction scalarControlSystem (fun _ _ _ ↦ (0 : ℝ)) hΦ x₀ hu
    integrableOn_zero

end OptimizationDynamicsTest.FeedbackCostViability

/-! ## Axiom audits for all `@[main_result]` declarations (`13.04`, `13.07`, `13.09`) -/

-- 13.04 ConstrainedViability
#print axioms OptimizationDynamics.OptimalControl.state_constrained_control_invariance_hilbert
#print axioms OptimizationDynamics.OptimalControl.state_constrained_control_invariance_barrier
#print axioms OptimizationDynamics.OptimalControl.state_constrained_control_invariance_bony_brezis
#print axioms OptimizationDynamics.OptimalControl.exists_viable_state_constrained_control
#print axioms OptimizationDynamics.OptimalControl.exists_viable_control_iff_tangency

-- 13.07 FeedbackPolicies
#print axioms OptimizationDynamics.OptimalControl.feedback_closed_loop_exists_unique
#print axioms OptimizationDynamics.OptimalControl.feedback_closed_loop_stability
#print axioms OptimizationDynamics.OptimalControl.feedback_open_loop_realization
#print axioms OptimizationDynamics.OptimalControl.feedback_dpp_semigroup
#print axioms OptimizationDynamics.OptimalControl.feedback_state_constraint_invariance_hilbert
#print axioms OptimizationDynamics.OptimalControl.feedback_state_constraint_invariance_barrier

-- 13.09 FiniteHorizonCost
#print axioms OptimizationDynamics.OptimalControl.bolza_eq_mayer_reduction
#print axioms OptimizationDynamics.OptimalControl.bolza_eq_lagrange_reduction
#print axioms OptimizationDynamics.OptimalControl.bolza_cost_mono
#print axioms OptimizationDynamics.OptimalControl.bolza_cost_concat_add
#print axioms OptimizationDynamics.OptimalControl.bolza_cost_lipschitz_stability
#print axioms OptimizationDynamics.OptimalControl.bolza_value_comparison
#print axioms OptimizationDynamics.OptimalControl.bolza_value_lipschitz_in_state
#print axioms OptimizationDynamics.OptimalControl.inf_feedback_cost_eq_inf_open_loop_cost
