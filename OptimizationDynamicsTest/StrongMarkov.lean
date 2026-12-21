/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.StrongMarkov
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.NormNum

/-! # Original two-state kernels conditioned at an actual random stopping time -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set OptimizationDynamics
open scoped Topology

namespace OptimizationDynamicsTest.StrongMarkov

private def probability (b : Bool) : Icc (0 : ℝ) 1 :=
  if b then ⟨3 / 4, by constructor <;> norm_num⟩ else ⟨1 / 4, by constructor <;> norm_num⟩

private def K : Kernel Bool Bool where
  toFun b := bernoulliMeasure true false (probability b)
  measurable' := measurable_of_countable _

private instance : IsMarkovKernel K := ⟨fun b ↦ by
  change IsProbabilityMeasure (bernoulliMeasure true false (probability b))
  infer_instance⟩

private def μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

private def observable (b : Bool) : ℝ := if b then 1 else 0

private lemma observable_measurable : StronglyMeasurable observable :=
  (Measurable.of_discrete : Measurable observable).stronglyMeasurable

private lemma observable_bound (b : Bool) : ‖observable b‖ ≤ 1 := by
  cases b <;> norm_num [observable]

private lemma operator (g : Bool → ℝ) (b : Bool) :
    markovOperator K g b = (probability b : ℝ) * g true + (1 - probability b : ℝ) * g false := by
  change (∫ x, g x ∂bernoulliMeasure true false (probability b)) = _
  simpa only [smul_eq_mul] using integral_bernoulliMeasure true false (probability b) g

private lemma one_step (b : Bool) : markovOperator K observable b = if b then 3 / 4 else 1 / 4 := by
  rw [operator]
  cases b <;> norm_num [probability, observable]

private lemma two_steps (b : Bool) :
    ((markovOperator K)^[2] observable) b = if b then 5 / 8 else 3 / 8 := by
  change markovOperator K (markovOperator K observable) b = _
  rw [operator, one_step true, one_step false]
  cases b <;> norm_num [probability]

-- The stopping rule is a nonconstant function of the sampled path.
private def τ (ω : ℕ → Bool) : WithTop ℕ := if ω 0 then 0 else 1

private lemma stopping : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Bool)) τ := by
  intro n
  have hE : MeasurableSet[Filtration.piLE n] {ω : ℕ → Bool | ω 0 = true} :=
    (Filtration.measurable_eval_piLE (X := fun _ : ℕ ↦ Bool)
      (Nat.zero_le n)) (measurableSet_singleton true)
  have hm : Measurable[Filtration.piLE n] τ := Measurable.ite hE measurable_const measurable_const
  exact measurableSet_le hm measurable_const

private lemma finite : ∀ᵐ ω ∂markovTrajectoryMeasure K μ, τ ω ≠ ⊤ := by
  apply Eventually.of_forall
  intro ω
  cases h : ω 0 <;> simp [τ, h]

example : ¬ ∃ n : WithTop ℕ, ∀ ω : ℕ → Bool, τ ω = n := by
  rintro ⟨n, hn⟩
  have ht := hn (fun _ ↦ true)
  have hf := hn (fun _ ↦ false)
  norm_num [τ] at ht hf
  exact zero_ne_one (ht.trans hf.symm)

-- The one-step law at this random time is derived from the original kernel and actual chain law.
example :
    (markovTrajectoryMeasure K μ)[stoppedValue (fun n ω ↦ observable (ω (n + 1))) τ |
      stopping.measurableSpace] =ᵐ[markovTrajectoryMeasure K μ]
        fun ω ↦ if ω (τ ω).untopA then (3 / 4 : ℝ) else 1 / 4 := by
  refine (markov_chain_strong_markov K μ stopping finite
    observable_measurable observable_bound 1).trans
    (.of_forall fun ω ↦ ?_)
  simpa only [iterate_one] using one_step (ω (τ ω).untopA)

-- A second horizon checks the actual transition iterates, beyond the single next-step identity.
example :
    (markovTrajectoryMeasure K μ)[stoppedValue (fun n ω ↦ observable (ω (n + 2))) τ |
      stopping.measurableSpace] =ᵐ[markovTrajectoryMeasure K μ]
        fun ω ↦ if ω (τ ω).untopA then (5 / 8 : ℝ) else 3 / 8 :=
  (markov_chain_strong_markov K μ stopping finite observable_measurable observable_bound 2).trans
    (.of_forall fun ω ↦ two_steps (ω (τ ω).untopA))

-- The sampled action is the next state, and the state-dependent policy is genuinely randomized.
private def control : ControlledMarkovProcess Bool Bool where
  transition := Kernel.deterministic Prod.snd measurable_snd
  isMarkov_transition := inferInstance

private lemma policy_kernel : control.policyTransition K = K := by
  change Kernel.deterministic Prod.snd measurable_snd ∘ₖ (Kernel.id ×ₖ K) = K
  rw [Kernel.deterministic_comp_eq_map, ← Kernel.snd_eq, Kernel.snd_prod]

example :
    (control.trajectoryMeasure (ControlledMarkovProcess.stationaryHistoryPolicy K) μ)[
      stoppedValue (fun n ω ↦ observable (ω (n + 2))) τ | stopping.measurableSpace]
      =ᵐ[control.trajectoryMeasure (ControlledMarkovProcess.stationaryHistoryPolicy K) μ]
        fun ω ↦ if ω (τ ω).untopA then (5 / 8 : ℝ) else 3 / 8 := by
  have hmodel : markovTrajectoryMeasure (control.policyTransition K) μ =
      markovTrajectoryMeasure K μ := by
    congr 1
    exact policy_kernel
  have hlaw := (control.trajectoryMeasure_stationaryHistoryPolicy K μ).trans hmodel
  have hfin : ∀ᵐ ω ∂control.trajectoryMeasure
      (ControlledMarkovProcess.stationaryHistoryPolicy K) μ, τ ω ≠ ⊤ := by
    rw [hlaw]
    exact finite
  have h := control.stationary_policy_strong_markov K μ stopping hfin
    observable_measurable observable_bound 2
  rw [policy_kernel] at h
  exact h.trans (.of_forall fun ω ↦ two_steps (ω (τ ω).untopA))

-- Looking at the next sample to decide whether to stop now is not a stopping time.
private def anticipating (ω : ℕ → Bool) : WithTop ℕ := if ω 1 then 0 else 1

example : ¬ IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Bool)) anticipating := by
  intro h
  have hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool) 0]
      {ω : ℕ → Bool | ω 1 = true} := by
    convert h.measurableSet_le 0 using 1
    ext ω
    cases he : ω 1 <;> simp [anticipating, he]
  have hsm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) 0]
      ({ω : ℕ → Bool | ω 1 = true}.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hE
  have heq := hsm.dependsOn_of_piLE (x := fun _ ↦ false)
    (y := fun n ↦ if n = 1 then true else false) (fun n hn ↦ by
      have hn0 : n = 0 := by simpa only [mem_Iic, Nat.le_zero] using hn
      subst n
      simp)
  norm_num [Set.indicator] at heq

end OptimizationDynamicsTest.StrongMarkov
