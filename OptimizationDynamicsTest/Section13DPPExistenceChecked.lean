/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.InfiniteHorizonCost
import OptimizationDynamics.OptimalControl.HilbertExistence
public import OptimizationDynamics.OptimalControl.InfiniteHorizonDPP
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Regression Tests for Section 13 Continuous-Time Costs, Existence, and DPP

Concrete non-vacuous witnesses and `#print axioms` checks for all 16 `@[main_result]` theorems
introduced for roadmap entries `13.10`, `13.11`, and `13.18`.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open OptimizationDynamics.OptimalControl.InfiniteHorizonCost
open OptimizationDynamics.OptimalControl.HilbertExistence
open OptimizationDynamics.OptimalControl.InfiniteHorizonDPP

namespace OptimizationDynamicsTest.Section13DPPExistenceChecked

/-! ### `13.10` Infinite-horizon cost witnesses -/

example : IntegrableOn
    (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t) * (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) t 0) (Ioi 0) :=
  integrableOn_discounted_of_exp_growth (ρ := 1) (α := 0) (C := 1)
    (L := fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) (x := fun t ↦ t) (u := fun _ ↦ 0) zero_lt_one
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)

example : |discountedCostTrunc (1 : ℝ) (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) id (fun _ ↦ 0) 2 -
    discountedCost (1 : ℝ) (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) id (fun _ ↦ 0)| ≤
    (1 / (1 - 0)) * Real.exp (-(1 - 0) * 2) :=
  discountedCost_trunc_error_le (ρ := 1) (α := 0) (C := 1) (T := 2) zero_lt_one (by norm_num)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)

example : ∀ ε > 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
    ρ * discountedCost ρ (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) id (fun _ ↦ 0) ≤ 1 + ε := by
  refine discounted_limsup_le_of_ergodic_le (B := 1) (M := 1) zero_le_one
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp) ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  simp only [ergodicAvgCost, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ hT_pos.ne']
  linarith

example : volume.real {t ∈ Ioc (0 : ℝ) 1 | (1 : ℝ) ≤ ‖(1 : ℝ) - 0‖} ≤
    ((∫ _ in (0 : ℝ)..1, ((1 : ℝ) ^ 2 - 0)) + 0 - 0) / ((1 : ℝ) ^ 2) := by
  refine dissipative_measure_turnpike
    (L := fun (x : ℝ) (_ : ℝ) ↦ x ^ 2) (S := fun _ ↦ (0 : ℝ)) (α := fun r ↦ r ^ 2)
    (x_star := 0) (L_star := 0) (T := 1) (δ := 1) zero_le_one zero_le_one
    (fun r _ ↦ sq_nonneg r)
    (fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab 2)
    (by norm_num)
    (x := fun _ ↦ (1 : ℝ)) (u := fun _ ↦ (0 : ℝ))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      have heq : {t ∈ Ioc (0 : ℝ) 1 | (1 : ℝ) ≤ ‖(1 : ℝ) - 0‖} = Ioc (0 : ℝ) 1 := by
        ext t; simp
      rw [heq]; exact measurableSet_Ioc)
    (by simp)

/-! ### `13.11` Hilbert `L²` optimal control existence witness -/

example :
    ∃ u_star ∈ (univ : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))),
      (0 : ℝ) + hilbertControlTerminalOp (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
        aestronglyMeasurable_const (integrableOn_const (hs := measure_Icc_lt_top.ne)) u_star ∈
        (univ : Set ℝ) ∧
      ∀ u ∈ (univ : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))),
        (0 : ℝ) + hilbertControlTerminalOp (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
          aestronglyMeasurable_const (integrableOn_const (hs := measure_Icc_lt_top.ne)) u ∈
          (univ : Set ℝ) →
        (0 : ℝ) + (1 * ‖u_star‖ ^ 2 + @inner ℝ _ _ (0 : Lp ℝ 2 _) u_star) ≤
          (0 : ℝ) + (1 * ‖u‖ ^ 2 + @inner ℝ _ _ (0 : Lp ℝ 2 _) u) :=
  exists_optimal_control_hilbert_l2
    (μ := volume.restrict (Icc (0 : ℝ) 1))
    (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ)
    aestronglyMeasurable_const
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    univ isClosed_univ convex_univ
    univ isClosed_univ convex_univ
    (0 : ℝ)
    ⟨0, trivial, trivial⟩
    (fun _ ↦ (0 : ℝ)) (convexOn_const 0 convex_univ)
    (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn univ)
    (mΦ := 0) (fun _ _ ↦ le_rfl)
    one_pos 0

/-! ### `13.18` Infinite-horizon discounted DPP witness (`f = 0`, `L = 1`, `ρ = 1`) -/

/-- Constant unit-cost trivial dynamics witness on `ℝ` for `13.18` DPP. -/
def constOneData : DiscountedControlData ℝ Unit where
  ρ := 1
  hρ := one_pos
  f := fun _ _ ↦ 0
  L := fun _ _ ↦ 1
  controlSet := univ
  lipF := 0
  hlipF := le_rfl
  adm := {fun _ ↦ ()}
  hcar := fun _ hT ↦
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ le_rfl,
      fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ _ _ ↦ by simp⟩
  hshift := by intro u τ _ _; rw [mem_singleton_iff]
  hconcat := by intro u₁ u₂ τ _ _ _; rw [mem_singleton_iff]
  hL_int := fun _ _ ↦ by
    simpa only [mul_one] using integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0

example (x : ℝ) :
    constOneData.valueFunction x =
      sInf { r : ℝ | ∃ (u : ℝ → Unit) (hu : u ∈ constOneData.adm),
        r = (∫ s in (0 : ℝ)..1,
              Real.exp (-constOneData.ρ * s) * constOneData.L (constOneData.stateFrom x hu s)
                (u s)) +
            Real.exp (-constOneData.ρ * 1) *
              constOneData.valueFunction (constOneData.stateFrom x hu 1) } := by
  have hne : ∀ y : ℝ, (constOneData.costSet y).Nonempty := fun y ↦
    ⟨constOneData.discountedCostFrom y (mem_singleton _), fun _ ↦ (), mem_singleton _, rfl⟩
  have hbdd : ∀ y : ℝ, BddBelow (constOneData.costSet y) := fun y ↦ by
    refine ⟨constOneData.discountedCostFrom y (mem_singleton _), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have heq : u = fun _ ↦ () := by ext t
    subst heq; exact le_rfl
  exact discounted_bellman_dpp constOneData zero_le_one x (hbdd x) (hne x) hbdd hne

/-! ### Axiom audit on all 16 `@[main_result]` theorems -/

#print axioms integrableOn_discounted_of_exp_growth
#print axioms discountedCost_trunc_error_le
#print axioms discounted_transversality_zero
#print axioms discounted_limsup_le_of_ergodic_le
#print axioms overtakingOptimal_implies_ergodic_optimal
#print axioms dissipative_measure_turnpike
#print axioms exists_min_of_convex_coercive_reflexive
#print axioms exists_optimal_control_reflexive_affine
#print axioms exists_optimal_control_hilbert_l2
#print axioms exists_optimal_control_infinite_horizon_hilbert
#print axioms discounted_bellman_dpp
#print axioms lipschitz_discounted_value_function
#print axioms semiconcave_discounted_value_function
#print axioms discounted_hjb_verification_classical
#print axioms discounted_value_is_viscosity_subsolution
#print axioms discounted_value_is_viscosity_supersolution

end OptimizationDynamicsTest.Section13DPPExistenceChecked
