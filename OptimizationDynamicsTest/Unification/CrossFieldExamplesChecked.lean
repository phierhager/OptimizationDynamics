/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.DecisionProcess.General.TimeSeparation
import OptimizationDynamics.Game.Stochastic.ExistenceConvergenceSeparation
import OptimizationDynamics.VI.ApproxSolutionSeparation
import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.OptimalControl.OpenLoop
import Mathlib.Tactic.NormNum

/-! # Checked cross-field examples and regression suite (`27.17`)

Concrete non-vacuous examples linking variational inequalities, continuous-time optimal control,
general measurable MDPs, general zero-sum stochastic games, and finite-to-measurable kernel
conversions end-to-end:

1. **Variational inequality separation & stability:** 1D strongly monotone `F(r) = r` on `[0, 1]`
   (strict `ε`-approximate separation and `√(ε / μ)` distance bound).
2. **Monotone VI existence vs divergence:** `skewRotation2D` on `EuclideanSpace ℝ (Fin 2)` unit
   ball has exact solution `0` while explicit forward steps with `η = 1` grow as `2^k`.
3. **General measurable MDP (`ℝ` × `Icc (0 : ℝ) 1`, `γ = 1/2`):** stochastic convex-mixture kernel
   `P(s, a) = (1 - a) δ_s + a δ_{s+1}`, checking `env_time_alg_time_zero_init_unrolling`.
4. **Finite probability to Mathlib measure conversion (`FiniteProbability.integral_toPMF`):**
   exact Bochner integral agreement on `Bool`.
5. **Continuous-time Carathéodory control (`ControlledCaratheodorySystem ℝ ℝ`):**
   linear velocity `ẋ = u` on `[0, 1]` with `u(t) = 1` giving exact state `x(t) = t`.
6. **`#print axioms` audit** on all 12 new `@[main_result]` declarations.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace OptimizationDynamicsTest.CrossFieldExamplesChecked

open OptimizationDynamics OptimizationDynamics.GeneralMDP OptimizationDynamics.Separation
open OptimizationDynamics.FiniteProbability

/-! ### 1. Variational inequality separation and stability -/

example : ∃ y : ℝ,
    VI.IsApproxVISolution (1 / 4) (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) y ∧
    ¬ VI.IsVISolution (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) y :=
  (vi_approx_solution_strict_separation
    (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) 0).2.2 (1 / 4) (by norm_num)

example : ‖(1 / 2 : ℝ) - 0‖ ≤ Real.sqrt ((1 / 4 : ℝ) / 1) := by
  refine vi_approx_to_exact_stability_strongly_monotone (μ := 1) (ε := 1 / 4)
    (F := fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ) (s := Icc (0 : ℝ) 1)
    zero_lt_one ?_ ?_ ?_
  · intro x _ y _
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    linarith
  · refine ⟨by norm_num, fun y _ ↦ ?_⟩
    simp
  · refine ⟨by norm_num, fun y hy ↦ ?_⟩
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [hy.1]

/-! ### 2. Monotone VI existence vs divergent forward gradient steps -/

example (k : ℕ) :
    let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x - (1 : ℝ) • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
        if i = 0 then -x 1 else x 0)
    ‖step^[k] (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 = (2 : ℝ) ^ k := by
  have h := (banach_vi_existence_without_projected_gd_convergence).2.2.1 1
    (EuclideanSpace.single 0 (1 : ℝ)) k
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hnorm] at h
  have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h2, one_pow, mul_one] at h
  exact h

/-! ### 3. Continuous-state stochastic MDP (`ℝ` × `Icc 0 1`, `γ = 1/2`) -/

private def mixKernel : Kernel (ℝ × Icc (0 : ℝ) 1) ℝ where
  toFun p := ENNReal.ofReal (1 - (p.2 : ℝ)) • Measure.dirac p.1 +
    ENNReal.ofReal (p.2 : ℝ) • Measure.dirac (p.1 + 1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hB]
    have h1 : Measurable (fun p : ℝ × Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (1 - (p.2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub
        (measurable_subtype_coe.comp measurable_snd))
    have h2 : Measurable (fun p : ℝ × Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (p.2 : ℝ)) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd)
    have h3 : Measurable (fun p : ℝ × Icc (0 : ℝ) 1 ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
      (measurable_const.indicator hB).comp measurable_fst
    have h4 : Measurable (fun p : ℝ × Icc (0 : ℝ) 1 ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + 1)) :=
      (measurable_const.indicator hB).comp (measurable_fst.add_const 1)
    exact (h1.mul h3).add (h2.mul h4)

private instance : IsMarkovKernel mixKernel := ⟨fun p ↦ ⟨by
  change (ENNReal.ofReal (1 - (p.2 : ℝ)) • Measure.dirac p.1 +
    ENNReal.ofReal (p.2 : ℝ) • Measure.dirac (p.1 + 1)) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2.2) p.2.2.1,
    show (1 - (p.2 : ℝ)) + (p.2 : ℝ) = 1 by ring, ENNReal.ofReal_one]⟩⟩

private def contStateMDP : GeneralMDP ℝ (Icc (0 : ℝ) 1) :=
  GeneralMDP.ofCompactAction
    { transition := mixKernel, isMarkov_transition := inferInstance }
    (fun _ a ↦ (a : ℝ))
    (measurable_subtype_coe.comp measurable_snd)
    ⟨1, fun _ a ↦ by rw [abs_of_nonneg a.2.1]; exact a.2.2⟩
    ⟨1 / 2, by norm_num⟩ (by change (1 / 2 : ℝ) < 1; norm_num)

private lemma contStateMDP_setwise : contStateMDP.SetwiseContinuousInAction := by
  intro v s
  have heq : (fun a : Icc (0 : ℝ) 1 ↦ ∫ s', v s' ∂contStateMDP.transition (s, a)) =
      fun a : Icc (0 : ℝ) 1 ↦ (1 - (a : ℝ)) * v s + (a : ℝ) * v (s + 1) := by
    funext a
    change ∫ s', v s' ∂(ENNReal.ofReal (1 - (a : ℝ)) • Measure.dirac s +
      ENNReal.ofReal (a : ℝ) • Measure.dirac (s + 1)) = _
    have hi1 : Integrable (fun s' ↦ v s') (Measure.dirac s) :=
      integrable_dirac (by exact enorm_lt_top)
    have hi2 : Integrable (fun s' ↦ v s') (Measure.dirac (s + 1)) :=
      integrable_dirac (by exact enorm_lt_top)
    rw [integral_add_measure
      (hi1.smul_measure ENNReal.ofReal_lt_top.ne)
      (hi2.smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ v.stronglyMeasurable,
      integral_dirac' _ _ v.stronglyMeasurable,
      ENNReal.toReal_ofReal (sub_nonneg.mpr a.2.2), ENNReal.toReal_ofReal a.2.1]
    simp [smul_eq_mul]
  rw [heq]
  fun_prop

example (k : ℕ) :
    ‖(contStateMDP.bellmanOperatorBM (fun _ ↦ continuous_subtype_val)
        contStateMDP_setwise)^[k] 0 -
      contStateMDP.optimalValueBM (fun _ ↦ continuous_subtype_val) contStateMDP_setwise‖ ≤
      (1 / 2 : ℝ) ^ k * contStateMDP.costBound / (1 - (1 / 2 : ℝ)) :=
  contStateMDP.env_time_alg_time_zero_init_unrolling _ contStateMDP_setwise k

/-! ### 4. Finite-probability to Mathlib measure conversion -/

example :
    let p : Bool → ℝ := fun b ↦ if b then (1 / 3 : ℝ) else 2 / 3
    have hp : p ∈ simplex Bool := ⟨fun b ↦ by cases b <;> dsimp [p] <;> norm_num, by
      change (∑ b : Bool, if b then (1 / 3 : ℝ) else 2 / 3) = 1
      rw [Fintype.sum_bool]; norm_num⟩
    (∫ b, (if b then (3 : ℝ) else 0) ∂(toPMF hp).toMeasure) = 1 := by
  intro p hp
  rw [integral_toPMF hp]
  simp only [expectation, p, Fintype.sum_bool]
  norm_num

/-! ### 5. Continuous-time Carathéodory optimal control (`ẋ = u` on `[0, 1]`) -/

private def unitVelControl : OptimalControl.ControlledCaratheodorySystem ℝ ℝ where
  a := 0
  b := 1
  hab := zero_le_one
  f _ _ u := u
  admissible _ := Icc (-1 : ℝ) 1
  k _ := 0
  hk_int := integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  hk_nn := Eventually.of_forall fun _ ↦ le_rfl
  g _ := 1
  hg_int := integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  hf_meas _ _ hu := hu.1.aestronglyMeasurable
  hf_bound := Eventually.of_forall fun _ u₀ hu₀ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hu₀
  hf_lip := Eventually.of_forall fun _ _ _ _ _ ↦ by simp

example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let hu : OptimalControl.IsOpenLoopAdmissible unitVelControl.admissible 0 1 (fun _ ↦ (1 : ℝ)) :=
      ⟨measurable_const, Eventually.of_forall fun _ ↦ by norm_num [unitVelControl]⟩
    unitVelControl.state 0 hu t = t := by
  intro hu
  have hac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ r) 0 1 := by
    rw [absolutelyContinuousOnInterval_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun _ _ hlen ↦ hlen⟩
  have heq : EqOn (fun r : ℝ ↦ r) (unitVelControl.state 0 hu) (Icc 0 1) :=
    unitVelControl.eqOn_state_of_ae_hasDerivAt 0 hu hac
      (Eventually.of_forall fun r ↦ (hasDerivAt_id r : HasDerivAt (fun x : ℝ ↦ x) 1 r))
      rfl
  exact (heq ht).symm

/-! ### 6. Axiom audit for all 12 new `@[main_result]` declarations -/

#print axioms OptimizationDynamics.GeneralMDP.env_time_vs_alg_time_vi_bound
#print axioms OptimizationDynamics.GeneralMDP.env_time_alg_time_truncation_bound
#print axioms OptimizationDynamics.GeneralMDP.env_alg_time_policy_iter_independent
#print axioms OptimizationDynamics.GeneralMDP.env_time_alg_time_zero_init_unrolling
#print axioms OptimizationDynamics.Separation.general_mdp_existence_without_alg_convergence
#print axioms OptimizationDynamics.Separation.banach_vi_existence_without_projected_gd_convergence
#print axioms OptimizationDynamics.Separation.zero_sum_stochastic_game_value_exists_vs_shapley_iter
#print axioms OptimizationDynamics.Separation.fink_equilibrium_exists_independent_of_dynamics
#print axioms OptimizationDynamics.Separation.vi_approx_solution_strict_separation
#print axioms OptimizationDynamics.Separation.vi_approx_to_exact_stability_strongly_monotone
#print axioms OptimizationDynamics.Separation.general_mdp_approx_optimal_iff_exact_at_zero
#print axioms OptimizationDynamics.Separation.general_zerosum_approx_saddle_separation

end OptimizationDynamicsTest.CrossFieldExamplesChecked
