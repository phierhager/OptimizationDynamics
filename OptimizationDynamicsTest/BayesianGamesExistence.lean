/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Bayesian.Existence

/-!
# Regression tests for Bayesian Nash equilibrium existence (`10.05`)
-/

open Set MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.BayesianGamesExistence

private noncomputable def twoPointKernel (i : Bool) (t : Bool) :
    Measure (Bool → Bool) :=
  (1 / 2 : ENNReal) • Measure.dirac (fun j ↦ if j = i then t else false) +
    (1 / 2 : ENNReal) • Measure.dirac (fun j ↦ if j = i then t else true)

private theorem isProbabilityMeasure_twoPointKernel (i t : Bool) :
    IsProbabilityMeasure (twoPointKernel i t) where
  measure_univ := by
    simp only [twoPointKernel, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, one_div, ENNReal.inv_two_add_inv_two]

private noncomputable def beliefKernel (i : Bool) : Kernel Bool (Bool → Bool) where
  toFun t := twoPointKernel i t
  measurable' := measurable_of_finite _

private lemma isMarkovKernel_beliefKernel (i : Bool) : IsMarkovKernel (beliefKernel i) :=
  ⟨fun t ↦ isProbabilityMeasure_twoPointKernel i t⟩

/-- Concrete finite-type finite-action Bayesian matching game with uniform opponent beliefs. -/
noncomputable def toyFiniteBayesianGame :
    SubjectiveBayesianGame Bool (fun _ ↦ Bool) (fun _ ↦ Bool) where
  loss i s a := if s i = (a false == a true) then 0 else 1
  belief := beliefKernel
  isMarkovKernel_belief := isMarkovKernel_beliefKernel

example : ∃ σ, toyFiniteBayesianGame.IsMixedBayesNashEquilibrium σ :=
  toyFiniteBayesianGame.exists_isMixedBayesNashEquilibrium

example : ∃ σ, toyFiniteBayesianGame.IsMixedBayesNashEquilibrium σ ∧
    ∀ i t b,
      toyFiniteBayesianGame.mixedBayesianExtension.interimLoss σ i t ≤
        toyFiniteBayesianGame.mixedBayesianExtension.interimLoss
          (Function.update σ i (Function.update (σ i) t (Pi.single b 1))) i t := by
  obtain ⟨σ, hσ⟩ := toyFiniteBayesianGame.exists_isMixedBayesNashEquilibrium
  exact ⟨σ, hσ, fun i t b ↦ hσ.le_pure i t b⟩

/-- Concrete continuous-action Bayesian game on `[0, 1]` with quadratic own loss. -/
noncomputable def toyContinuousBayesianGame :
    SubjectiveBayesianGame Bool (fun _ ↦ Bool) (fun _ ↦ ℝ) where
  loss i s a := (a i - (if s i then 1 / 4 else 3 / 4) - a (!i) / 4) ^ 2
  belief := beliefKernel
  isMarkovKernel_belief := isMarkovKernel_beliefKernel

example : ∃ σ, toyContinuousBayesianGame.IsBayesNashEquilibriumOn (fun _ ↦ Icc 0 1) σ := by
  refine toyContinuousBayesianGame.exists_isBayesNashEquilibriumOn_of_convexOn
    (fun _ ↦ Icc 0 1) (fun _ ↦ convex_Icc 0 1) (fun _ ↦ isCompact_Icc)
    (fun _ ↦ ⟨0, by norm_num⟩) (fun i s ↦ Continuous.continuousOn ?_) (fun i s a _ ↦ ?_)
  · dsimp [toyContinuousBayesianGame]
    fun_prop
  · dsimp [toyContinuousBayesianGame]
    have hfun : (fun z : ℝ ↦
        (Function.update a i z i - (if s i then (1 / 4 : ℝ) else 3 / 4) -
          Function.update a i z (!i) / 4) ^ 2) =
        fun z ↦ (z - ((if s i then (1 / 4 : ℝ) else 3 / 4) + a (!i) / 4)) ^ 2 := by
      funext z
      rw [Function.update_self, Function.update_of_ne (by cases i <;> decide)]
      ring_nf
    rw [hfun]
    refine ⟨convex_Icc 0 1, fun x _ y _ c d hc hd hcd ↦ ?_⟩
    simp only [smul_eq_mul]
    have hd' : d = 1 - c := by linarith
    subst hd'
    have hsq : 0 ≤ c * (1 - c) * (x - y) ^ 2 := mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
    nlinarith

end OptimizationDynamicsTest.BayesianGamesExistence
