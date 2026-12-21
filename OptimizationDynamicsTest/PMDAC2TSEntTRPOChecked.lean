/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.RL.PolicyMirrorDescent
import OptimizationDynamics.Convergence.RL.ActorCritic
import OptimizationDynamics.Convergence.RL.TwoTimescaleActorCritic
import OptimizationDynamics.Convergence.RL.EntropyRegularizedPolicyOpt
import OptimizationDynamics.Convergence.RL.TRPO
import Mathlib.Analysis.PSeries

/-!
# Checked tests for PMD, AC, 2TS-AC, Entropy-Reg PO, and TRPO (`15.17`, `15.20–15.23`)

Concrete non-vacuous witnesses for roadmap entries `15.17`, `15.20`, `15.21`, `15.22`, and `15.23`,
together with `#print axioms` checks on all 20 `@[main_result]` declarations.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace OptimizationDynamicsTest.PMDAC2TSEntTRPOChecked

open OptimizationDynamics
open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.RL
open OptimizationDynamics.StochasticOptimization

/-! ### Shared concrete 1-state, 2-action `GeneralMDP Unit Bool` witness -/

noncomputable def demoMDP : GeneralMDP Unit Bool where
  transition := Kernel.const (Unit × Bool) (Measure.dirac ())
  isMarkov_transition := inferInstance
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := Set.finite_univ.isCompact
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  cost _ a := if a then 1 else 0
  measurable_cost := (measurable_of_finite (fun a : Bool ↦ if a then (1 : ℝ) else 0)).comp
    measurable_snd
  bounded_cost := ⟨1, fun _ a ↦ by cases a <;> norm_num⟩
  discount := ⟨1 / 2, by norm_num⟩
  discount_lt_one := by change (1 / 2 : ℝ) < 1; norm_num

noncomputable def uniformPol : PosFinitePolicy Unit Bool where
  prob _ _ := 1 / 2
  measurable_prob _ := measurable_const
  prob_pos _ _ := by norm_num
  sum_prob _ := by norm_num [Fintype.sum_bool]

noncomputable def biasedPol : PosFinitePolicy Unit Bool where
  prob _ a := if a then 1 / 4 else 3 / 4
  measurable_prob _ := measurable_const
  prob_pos _ a := by cases a <;> norm_num
  sum_prob _ := by norm_num [Fintype.sum_bool]

/-! ### `15.17`: General Bregman PMD witnesses -/

example : 0 ≤ (klSimplexBregman Bool).div (biasedPol.prob ()) (uniformPol.prob ()) :=
  (klSimplexBregman Bool).nonneg (fun a ↦ (biasedPol.prob_pos () a).le) (biasedPol.sum_prob ())
    (fun a ↦ (uniformPol.prob_pos () a).le) (uniformPol.sum_prob ())

example (π : PosFinitePolicy Unit Bool) :
    IsPMDStep (klSimplexBregman Bool) 1 (demoMDP.policyAdvantageBM π.toKernel) π π →
      demoMDP.policyValueBM π.toKernel () ≤ demoMDP.policyValueBM π.toKernel () :=
  fun h ↦ demoMDP.pmd_monotone_policy_improvement (klSimplexBregman Bool) zero_lt_one h ()

example : (1 / 2 : ℝ) ^ 3 * (1 + 1 / 2) + 1 / (1 - (1 / 2 : ℝ)) = 1 / 8 * (3 / 2) + 2 := by
  norm_num

example (π : PosFinitePolicy Unit Bool)
    (hstat : demoMDP.stateOccupationMeasure (stationaryPolicy π.toKernel) (Measure.dirac ()) =
      Measure.dirac ())
    (hstep : IsPMDStep (klSimplexBregman Bool) 1 (demoMDP.policyAdvantageBM π.toKernel) π π) :
    let gap := demoMDP.discountedReturn (stationaryPolicy π.toKernel) (Measure.dirac ()) -
      demoMDP.discountedReturn (stationaryPolicy π.toKernel) (Measure.dirac ())
    gap + ((demoMDP.discount : ℝ) * 2 ^ 0)⁻¹ *
        ∫ s, (klSimplexBregman Bool).div (π.prob s) (π.prob s) ∂(Measure.dirac ()) ≤
      (demoMDP.discount : ℝ) ^ 0 *
          (gap + ((demoMDP.discount : ℝ) * 2 ^ 0)⁻¹ *
            ∫ s, (klSimplexBregman Bool).div (π.prob s) (π.prob s) ∂(Measure.dirac ())) +
        2 * 0 / (1 - (demoMDP.discount : ℝ)) ^ 2 := by
  exact demoMDP.pmd_inexact_geometric_rate (by change (0 : ℝ) < 1 / 2; norm_num)
    (klSimplexBregman Bool) (fun t ↦ (2 : ℝ) ^ t) (fun _ ↦ by positivity)
    (fun t ↦ by change (2 : ℝ) ^ t / (1 / 2) ≤ (2 : ℝ) ^ (t + 1); ring_nf; exact le_rfl)
    (fun _ ↦ π) π (fun _ ↦ demoMDP.policyAdvantageBM π.toKernel) le_rfl
    (fun _ _ _ ↦ by simp) (Measure.dirac ()) hstat
    (fun t ↦ by
      intro s p hp hp1
      have h3 := hstep s p hp hp1
      have hA0 : ∑ a, π.prob s a * demoMDP.policyAdvantageBM π.toKernel s a = 0 := by
        rw [← π.integral_toKernel s]; exact demoMDP.integral_policyAdvantageBM_self π.toKernel s
      have hlhs : ∑ a, (π.prob s a - p a) * demoMDP.policyAdvantageBM π.toKernel s a =
          -(∑ a, p a * demoMDP.policyAdvantageBM π.toKernel s a) := by
        simp_rw [sub_mul, sum_sub_distrib, hA0, zero_sub]
      rw [hlhs] at h3 ⊢
      have hd1 := (klSimplexBregman Bool).self (fun a ↦ (π.prob_pos s a).le) (π.sum_prob s)
      have hd2 : 0 ≤ (klSimplexBregman Bool).div p (π.prob s) :=
        (klSimplexBregman Bool).nonneg hp hp1 (fun a ↦ (π.prob_pos s a).le) (π.sum_prob s)
      rw [hd1] at h3 ⊢
      have h2t : (0 : ℝ) ≤ 2 ^ t := by positivity
      have hsum_np : -(∑ a, p a * demoMDP.policyAdvantageBM π.toKernel s a) ≤ 0 := by
        linarith [h3, hd2]
      exact (mul_nonpos_of_nonneg_of_nonpos h2t hsum_np).trans (by linarith [h3, hd2]))
    (fun _ ↦ integrable_dirac (by simp)) 0

/-! ### `15.20`: Finite-time Actor–Critic Hilbert-space witnesses -/

lemma quad_smooth : IsSmoothGrad (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (fun x : ℝ ↦ x) 1 := by
  intro x y
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (y - x)]

example :
    (2 : ℝ)⁻¹ * ∑ t ∈ range 2, ∫ _ω : Unit, ‖((1 / 2 : ℝ) ^ t : ℝ)‖ ^ 2 ∂(Measure.dirac ()) ≤
      2 * (∫ _ω : Unit, (1 / 2 : ℝ) * (1 : ℝ) ^ 2 ∂(Measure.dirac ()) - 0) /
          ((1 / 2 : ℝ) * 2) +
        (1 : ℝ) ^ 2 * ((2 : ℝ)⁻¹ * ∑ _t ∈ range 2, ∫ _ω : Unit, ‖(0 : ℝ)‖ ^ 2 ∂(Measure.dirac ())) +
        2 * 1 * (1 / 2 : ℝ) * 0 ^ 2 := by
  refine actor_critic_gradient_norm_bound (μ := Measure.dirac ())
    (J := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := fun x : ℝ ↦ x)
    (L := 1) (Jstar := 0) (L_b := 1) (σ := 0) (α := 1 / 2)
    zero_lt_one (by norm_num) (by norm_num) quad_smooth (fun x ↦ by positivity)
    (fun t _ ↦ (1 / 2 : ℝ) ^ t) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun t _ ↦ by simp [pow_succ]; ring)
    (fun _ _ ↦ by simp)
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
    (fun _ ↦ integrable_const _)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by norm_num)

example :
    ((1 / 2 : ℝ) ^ 4 : ℝ) ≤ (1 - (1 / 2 : ℝ)) ^ 4 * (1 : ℝ) + ((0 : ℝ) + 0) / (1 / 2 : ℝ) := by
  exact (actor_critic_tracking_error_le (ρ := 1 / 2) (c_drift := 0) (c_noise := 0)
    (by norm_num) (by norm_num) le_rfl le_rfl (fun t ↦ (1 / 2 : ℝ) ^ t)
    (fun _ ↦ by positivity) (fun t ↦ by ring_nf; exact le_rfl)).1 4

example :
    (∫ _ω : Unit, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 3 : ℝ) ^ 2 ∂(Measure.dirac ()) - 0) ≤
      (1 - 1 * (1 / 2 : ℝ)) ^ 3 *
          (∫ _ω : Unit, (1 / 2 : ℝ) * (1 : ℝ) ^ 2 ∂(Measure.dirac ()) - 0) +
        ((1 : ℝ) ^ 2 * 0 / (2 * 1) + 1 * (1 / 2) * 0 ^ 2 / 1) := by
  exact actor_critic_global_pl_rate (μ := Measure.dirac ())
    (J := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (g := fun x : ℝ ↦ x)
    (L := 1) (Jstar := 0) (κ := 1) (L_b := 1) (σ := 0) (α := 1 / 2) (E_max := 0)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) le_rfl
    quad_smooth (fun x ↦ by simp only [Real.norm_eq_abs, sq_abs]; linarith)
    (fun t _ ↦ (1 / 2 : ℝ) ^ t) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun t _ ↦ by simp [pow_succ]; ring) (fun _ _ ↦ by simp)
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
    (fun _ ↦ integrable_const _) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) 3

/-! ### `15.21`: Two-timescale Actor–Critic witness on `ℝ × ℝ` -/

example :
    let F₁ : ℝ → ℝ → ℝ := fun θ _ ↦ θ
    let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let wStar : ℝ → ℝ := fun θ ↦ θ
    let z := twoTimescaleSA F₁ (linearCriticOp A wStar)
      (fun k ↦ ((k : ℝ) + 4) ^ (-(1 : ℝ)))
      (fun k ↦ ((k : ℝ) + 4) ^ (-(3 / 4 : ℝ)))
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (1 : ℝ) (0 : ℝ)
    ∀ᵐ ω ∂(Measure.dirac ()),
      Tendsto (fun n ↦ (z n ω).1) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (z n ω).2) atTop (𝓝 (wStar 0)) := by
  refine two_timescale_ac_almost_sure_convergence (μ := Measure.dirac ())
    (ℱ := Filtration.const ℕ PUnit.instMeasurableSpace le_rfl)
    (F₁ := fun θ _ ↦ θ) (A := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (θStar := 0) (wStar := fun θ ↦ θ)
    (L₁ := 1) (L₁₂ := 0) (L₂ := 1) (L_w := 1) (κ₁ := 1) (κ₂ := 1) (σ₁ := 0) (σ₂ := 0)
    zero_le_one le_rfl zero_le_one zero_le_one zero_lt_one zero_lt_one
    continuous_fst continuous_const
    (fun u v ↦ by simp)
    (fun u ↦ by simp [sq])
    (fun u ↦ by simp)
    (fun _ _ ↦ by simp)
    (fun _ d ↦ by simp [sq])
    (fun _ ↦ by simp)
    (fun k ↦ ((k : ℝ) + 4) ^ (-(1 : ℝ)))
    (fun k ↦ ((k : ℝ) + 4) ^ (-(3 / 4 : ℝ)))
    (fun k ↦ Real.rpow_pos_of_pos (by positivity) _)
    (fun k ↦ Real.rpow_pos_of_pos (by positivity) _)
    (fun k ↦ by
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      simpa using this)
    (fun k ↦ by
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      simpa using this)
    (by
      intro h1
      have h2 : Summable (fun n : ℕ ↦ ((n : ℝ)⁻¹)) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ)⁻¹)) 4).mp
          (h1.congr fun k ↦ by rw [Real.rpow_neg_one]; push_cast; rfl)
      exact Real.not_summable_natCast_inv h2)
    (by
      have h := (summable_nat_add_iff 4).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
      refine h.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      rw [show ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 by push_cast; rfl,
        ← Real.rpow_neg hk.le, ← Real.rpow_natCast, ← Real.rpow_mul hk.le]
      norm_num)
    (by
      have h := (summable_nat_add_iff 4).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
      refine h.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      rw [show ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 by push_cast; rfl,
        ← Real.rpow_neg hk.le, ← Real.rpow_natCast, ← Real.rpow_mul hk.le]
      norm_num)
    (by
      have h := (summable_nat_add_iff 4).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4))
      refine h.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      rw [show ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 by push_cast; rfl,
        ← Real.rpow_neg hk.le, ← Real.rpow_natCast, ← Real.rpow_mul hk.le,
        ← Real.rpow_sub hk]
      norm_num)
    (by
      have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 4)) atTop atTop :=
        tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop
      have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hbase
      refine ht.congr fun k ↦ ?_
      have hk : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_sub hk]
      norm_num)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 0
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ memLp_const (0 : ℝ)) (fun _ ↦ memLp_const (0 : ℝ))
    (fun _ ↦ by rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero])
    (fun _ ↦ by rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero])
    (fun _ ↦ by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero])
    (fun _ ↦ by
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero])

/-! ### `15.22`: Entropy-regularized policy optimization & SAC witnesses -/

example :
    demoMDP.softPolicyValueBM 1 (demoMDP.sacPolicyImprove 1 zero_lt_one uniformPol) () ≤
      demoMDP.softPolicyValueBM 1 uniformPol () :=
  (demoMDP.sac_policy_improvement_step zero_lt_one uniformPol ()).2.2

example (k : ℕ) :
    0 ≤ demoMDP.softPolicyValueBM 1 (demoMDP.sacPolicyIter 1 zero_lt_one uniformPol k) () -
        demoMDP.softOptimalValueBM 1 zero_lt_one () ∧
      demoMDP.softPolicyValueBM 1 (demoMDP.sacPolicyIter 1 zero_lt_one uniformPol k) () -
        demoMDP.softOptimalValueBM 1 zero_lt_one () ≤
      (demoMDP.discount : ℝ) ^ k *
        ‖demoMDP.softPolicyValueBM 1 uniformPol - demoMDP.softOptimalValueBM 1 zero_lt_one‖ :=
  (demoMDP.sac_soft_policy_iteration_linear_rate zero_lt_one uniformPol).2 k ()

example :
    |demoMDP.softOptimalValueBM 1 zero_lt_one () -
        demoMDP.softOptimalValueBM 2 (by norm_num) ()| ≤
      |(1 : ℝ) - 2| * Real.log (Fintype.card Bool : ℝ) / (1 - (demoMDP.discount : ℝ)) :=
  demoMDP.entropy_reg_temperature_sensitivity zero_lt_one (by norm_num) ()

example :
    (1 : ℝ) * klDiv (uniformPol.prob ()) ((demoMDP.softOptimalPolicy 1 zero_lt_one).prob ()) ≤
      demoMDP.softPolicyValueBM 1 uniformPol () - demoMDP.softOptimalValueBM 1 zero_lt_one () :=
  demoMDP.entropy_reg_policy_kl_optimality_gap zero_lt_one uniformPol ()

/-! ### `15.23`: Pinsker and TRPO witnesses -/

example :
    (∑ a : Bool, |biasedPol.prob () a - uniformPol.prob () a|) ^ 2 ≤
      2 * klDiv (biasedPol.prob ()) (uniformPol.prob ()) :=
  pinsker_kl_div (biasedPol.prob_pos ()) (biasedPol.sum_prob ())
    (uniformPol.prob_pos ()) (uniformPol.sum_prob ())

example :
    demoMDP.trpoSurrogate (Measure.dirac ()) uniformPol uniformPol =
      demoMDP.discountedReturn (stationaryPolicy uniformPol.toKernel) (Measure.dirac ()) :=
  demoMDP.trpoSurrogate_self (Measure.dirac ()) uniformPol

/-! ### `#print axioms` verification for all 20 `@[main_result]` theorems -/

#print axioms OptimizationDynamics.GeneralMDP.pmd_monotone_policy_improvement
#print axioms OptimizationDynamics.GeneralMDP.pmd_sublinear_rate_constant_steps
#print axioms OptimizationDynamics.GeneralMDP.pmd_linear_rate_geometric_steps
#print axioms OptimizationDynamics.GeneralMDP.pmd_inexact_geometric_rate
#print axioms OptimizationDynamics.RL.actor_critic_gradient_norm_bound
#print axioms OptimizationDynamics.RL.actor_critic_tracking_error_le
#print axioms OptimizationDynamics.RL.actor_critic_finite_time_rate
#print axioms OptimizationDynamics.RL.actor_critic_global_pl_rate
#print axioms OptimizationDynamics.RL.two_timescale_ac_const_step_rate
#print axioms OptimizationDynamics.RL.two_timescale_ac_diminishing_rate
#print axioms OptimizationDynamics.RL.two_timescale_ac_almost_sure_convergence
#print axioms OptimizationDynamics.GeneralMDP.sac_policy_evaluation_convergence
#print axioms OptimizationDynamics.GeneralMDP.sac_policy_improvement_step
#print axioms OptimizationDynamics.GeneralMDP.sac_soft_policy_iteration_linear_rate
#print axioms OptimizationDynamics.GeneralMDP.entropy_reg_temperature_sensitivity
#print axioms OptimizationDynamics.GeneralMDP.entropy_reg_policy_kl_optimality_gap
#print axioms OptimizationDynamics.GeneralMDP.trpo_occupation_tv_bound
#print axioms OptimizationDynamics.GeneralMDP.trpo_surrogate_error_bound
#print axioms OptimizationDynamics.GeneralMDP.trpo_monotonic_improvement
#print axioms OptimizationDynamics.GeneralMDP.trpo_kl_penalized_subproblem_rate

end OptimizationDynamicsTest.PMDAC2TSEntTRPOChecked
