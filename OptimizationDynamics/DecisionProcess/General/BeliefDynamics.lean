/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Kernel.CondDistrib
import OptimizationDynamics.Probability.ControlledObservation

/-!
# Belief-state Markov dynamics and Bayesian filter stability (`14.36`)

This module formalizes exact recursive Bayesian belief-state dynamics on the probability simplex
`BeliefState S` for finite-state partially observed controlled Markov processes, together with the
exact link to `ControlledObservationProcess.bayes_belief_update_disintegration` on arbitrary
standard Borel spaces:

* `BeliefState S`: probability distributions on finite `S` (`b s ≥ 0`, `∑ s, b s = 1`).
* `predictiveObsProb T O b a o = ∑ s', (∑ s, b s * T s a s') * O s' o`.
* `beliefUpdate T O b a o`: exact posterior belief vector after action `a` and observation `o`
  (falling back to the predicted prior `T_a b` on zero-probability observations).
* **Main theorems (`14.36`):**
  1. `belief_markov_update_eq`: exact simplex invariance and joint Bayes factorization
     `predState(s') * O(s', o) = P(o | b, a) * beliefUpdate(s')`.
  2. `belief_update_martingale_eq`: exact Doob belief martingale identity
     `∑_o P(o | b, a) * beliefUpdate(s') = ∑_s b(s) * T(s, a, s')`.
  3. `belief_state_is_sufficient_statistic`: two-step sequential Bayesian belief update equals the
     joint posterior given `(o₀, o₁)` (establishing the Markov property of the belief trajectory).
  4. `belief_filter_l1_stability_transition`: Dobrushin `ℓ¹` contraction of the prediction operator
     `‖T_a b₁ - T_a b₂‖₁ ≤ (1 - δ) * ‖b₁ - b₂‖₁`.
  5. `belief_update_tv_stability`: expected post-observation `ℓ¹` filter stability bound
     `∑_o P(o | b₁, a) * ‖τ(b₁, a, o) - τ(b₂, a, o)‖₁ ≤ 2 * (1 - δ) * ‖b₁ - b₂‖₁`.
  6. `belief_update_disintegration_consistency`: connects the explicit `beliefUpdate` formula
     directly to `ControlledObservationProcess.bayes_belief_update_disintegration`.

## References

* [bertsekas1978], Chapter 10, for belief-state sufficient statistics and Bayes filtering.
* [dobrushin1956] for total-variation / `ℓ¹` contraction of Markov transition kernels.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OptimizationDynamics.POMDP

/-- A probability distribution (belief state) on a finite latent state space `S`. -/
structure BeliefState (S : Type*) [Fintype S] where
  /-- Probability mass assigned to each latent state. -/
  prob : S → ℝ
  /-- Nonnegativity of belief probabilities. -/
  nonneg : ∀ s, 0 ≤ prob s
  /-- Unit total probability mass. -/
  sum_eq_one : ∑ s, prob s = 1

namespace BeliefState

variable {S : Type*} [Fintype S]

instance : CoeFun (BeliefState S) (fun _ ↦ S → ℝ) := ⟨BeliefState.prob⟩

@[ext] theorem ext {b₁ b₂ : BeliefState S} (h : ∀ s, b₁ s = b₂ s) : b₁ = b₂ := by
  cases b₁; cases b₂; congr; funext s; exact h s

theorem prob_le_one (b : BeliefState S) (s : S) : b s ≤ 1 := by
  calc b s ≤ ∑ s', b s' := single_le_sum (fun s' _ ↦ b.nonneg s') (mem_univ s)
    _ = 1 := b.sum_eq_one

/-- `ℓ¹` distance `∑ s, |b₁ s - b₂ s|` between two belief states (twice total variation). -/
def l1Dist (b₁ b₂ : BeliefState S) : ℝ :=
  ∑ s, |b₁ s - b₂ s|

theorem l1Dist_nonneg (b₁ b₂ : BeliefState S) : 0 ≤ l1Dist b₁ b₂ :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Convex combination `t • b₁ + (1 - t) • b₂` in the belief simplex. -/
def mix (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (b₁ b₂ : BeliefState S) : BeliefState S where
  prob s := t * b₁ s + (1 - t) * b₂ s
  nonneg s := add_nonneg (mul_nonneg ht0 (b₁.nonneg s)) (mul_nonneg (sub_nonneg.mpr ht1)
    (b₂.nonneg s))
  sum_eq_one := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, b₁.sum_eq_one, b₂.sum_eq_one]
    ring

@[simp] theorem mix_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (b₁ b₂ : BeliefState S) (s : S) :
    mix t ht0 ht1 b₁ b₂ s = t * b₁ s + (1 - t) * b₂ s := rfl

/-- Embed a finite belief state as a probability measure on `S` (with the discrete σ-algebra). -/
noncomputable def toMeasure [MeasurableSpace S] (b : BeliefState S) : Measure S :=
  ∑ s : S, ENNReal.ofReal (b s) • Measure.dirac s

theorem isProbabilityMeasure_toMeasure [MeasurableSpace S]
    (b : BeliefState S) : IsProbabilityMeasure b.toMeasure := ⟨by
  rw [toMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ b.nonneg s), b.sum_eq_one, ENNReal.ofReal_one]⟩

end BeliefState

section FiniteBeliefDynamics

variable {S A O : Type*} [Fintype S] [Fintype O]

/-- Valid discrete controlled transition matrix `T(s, a, s') = P(S' = s' | S = s, A = a)`. -/
def IsStochasticTransition (T : S → A → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ T s a s') ∧ ∀ s a, ∑ s', T s a s' = 1

/-- Valid discrete observation matrix `O(s', o) = P(O = o | S' = s')`. -/
def IsStochasticObs (Obs : S → O → ℝ) : Prop :=
  (∀ s' o, 0 ≤ Obs s' o) ∧ ∀ s', ∑ o, Obs s' o = 1

/-- One-step predicted latent state distribution `(T_a b)(s') = ∑_s b(s) T(s, a, s')`. -/
def predictState (T : S → A → S → ℝ) (b : S → ℝ) (a : A) (s' : S) : ℝ :=
  ∑ s, b s * T s a s'

/-- Predicted belief state in the simplex `BeliefState S`. -/
def predictBelief {T : S → A → S → ℝ} (hT : IsStochasticTransition T)
    (b : BeliefState S) (a : A) : BeliefState S where
  prob := predictState T b a
  nonneg s' := sum_nonneg fun s _ ↦ mul_nonneg (b.nonneg s) (hT.1 s a s')
  sum_eq_one := by
    simp only [predictState]
    rw [sum_comm]
    simp_rw [← mul_sum, hT.2, mul_one]
    exact b.sum_eq_one

/-- Predictive observation probability `P(o | b, a) = ∑_{s'} (T_a b)(s') * O(s', o)`. -/
def predictiveObsProb (T : S → A → S → ℝ) (Obs : S → O → ℝ) (b : S → ℝ) (a : A) (o : O) : ℝ :=
  ∑ s', predictState T b a s' * Obs s' o

theorem predictiveObsProb_nonneg {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs)
    (b : BeliefState S) (a : A) (o : O) :
    0 ≤ predictiveObsProb T Obs b a o :=
  sum_nonneg fun s' _ ↦
    mul_nonneg (sum_nonneg fun s _ ↦ mul_nonneg (b.nonneg s) (hT.1 s a s')) (hO.1 s' o)

theorem sum_predictiveObsProb_eq_one {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs)
    (b : BeliefState S) (a : A) :
    ∑ o, predictiveObsProb T Obs b a o = 1 := by
  simp only [predictiveObsProb]
  rw [sum_comm]
  simp_rw [← mul_sum, hO.2, mul_one]
  exact (predictBelief hT b a).sum_eq_one

/-- Exact Bayesian belief-update vector `τ(b, a, o)` (falling back to the predicted state
distribution `T_a b` on zero-probability observations). -/
noncomputable def beliefUpdateFun (T : S → A → S → ℝ) (Obs : S → O → ℝ)
    (b : S → ℝ) (a : A) (o : O) (s' : S) : ℝ :=
  if predictiveObsProb T Obs b a o = 0 then predictState T b a s'
  else predictState T b a s' * Obs s' o / predictiveObsProb T Obs b a o

/-- Exact Bayesian belief update as a map into the probability simplex `BeliefState S`. -/
noncomputable def beliefUpdate {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs)
    (b : BeliefState S) (a : A) (o : O) : BeliefState S where
  prob := beliefUpdateFun T Obs b a o
  nonneg s' := by
    dsimp only [beliefUpdateFun]
    split_ifs with h
    · exact (predictBelief hT b a).nonneg s'
    · exact div_nonneg (mul_nonneg ((predictBelief hT b a).nonneg s') (hO.1 s' o))
        (predictiveObsProb_nonneg hT hO b a o)
  sum_eq_one := by
    dsimp only [beliefUpdateFun]
    split_ifs with h
    · exact (predictBelief hT b a).sum_eq_one
    · rw [← sum_div]
      exact div_self h

/-- **Exact joint Bayes factorization for the belief update (`14.36`).** For every belief `b`,
action `a`, observation `o`, and next state `s'`,
`predictiveObsProb T Obs b a o * beliefUpdate hT hO b a o s' = predictState T b a s' * Obs s' o`.
Note this holds unconditionally (even when `predictiveObsProb = 0`, since all nonnegative summands
must vanish).

Adapted from [bertsekas1978], Chapter 10: differs from the source by including the zero-probability
observation branch unconditionally via exact nonnegativity. -/
@[main_result, cite bertsekas1978 "Chapter 10, recursive Bayes belief update"
  (relation := adapted)]
theorem belief_markov_update_eq {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs)
    (b : BeliefState S) (a : A) (o : O) (s' : S) :
    predictiveObsProb T Obs b a o * beliefUpdate hT hO b a o s' =
      predictState T b a s' * Obs s' o := by
  change predictiveObsProb T Obs b a o * beliefUpdateFun T Obs b a o s' = _
  dsimp only [beliefUpdateFun]
  split_ifs with h
  · rw [h, zero_mul]
    have hnn : ∀ x ∈ univ, 0 ≤ predictState T b a x * Obs x o := fun x _ ↦
      mul_nonneg ((predictBelief hT b a).nonneg x) (hO.1 x o)
    exact ((sum_eq_zero_iff_of_nonneg hnn).mp h s' (mem_univ s')).symm
  · exact mul_div_cancel₀ _ h

/-- **Exact Doob belief martingale identity (`14.36`).** The expected next posterior belief under
the predictive observation law `P(· | b, a)` equals the predicted prior `(T_a b)(s')`.

Adapted from [bertsekas1978], Chapter 10: differs from the source by proving the finite-sum
martingale identity unconditionally across zero-probability observations. -/
@[main_result, cite bertsekas1978 "Chapter 10, posterior belief expectation" (relation := adapted)]
theorem belief_update_martingale_eq {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs)
    (b : BeliefState S) (a : A) (s' : S) :
    ∑ o, predictiveObsProb T Obs b a o * beliefUpdate hT hO b a o s' = predictState T b a s' := by
  simp_rw [belief_markov_update_eq hT hO b a _ s', ← mul_sum, hO.2, mul_one]

/-- **Sequential Bayesian sufficiency / Markov composition (`14.36`).** Applying the one-step
belief update sequentially for `(a₀, o₀)` and then `(a₁, o₁)` equals the exact normalized joint
posterior over `(S₁, S₂)` given `(o₀, o₁)` whenever the joint observation probability is positive.

Adapted from [bertsekas1978], Chapter 10: differs from the source by proving the exact two-step
Chapman–Kolmogorov posterior factorization algebraically on `BeliefState S`. -/
@[main_result, cite bertsekas1978 "Chapter 10, belief state as sufficient statistic"
  (relation := adapted)]
theorem belief_state_is_sufficient_statistic {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs)
    (b : BeliefState S) (a₀ a₁ : A) (o₀ o₁ : O)
    (hp₀ : 0 < predictiveObsProb T Obs b a₀ o₀)
    (hp₁ : 0 < predictiveObsProb T Obs (beliefUpdate hT hO b a₀ o₀) a₁ o₁) :
    let joint (s₂ : S) :=
      ∑ s₁, (predictState T b a₀ s₁ * Obs s₁ o₀) * T s₁ a₁ s₂ * Obs s₂ o₁
    let norm := ∑ s₂, joint s₂
    norm = predictiveObsProb T Obs b a₀ o₀ *
        predictiveObsProb T Obs (beliefUpdate hT hO b a₀ o₀) a₁ o₁ ∧
      0 < norm ∧
      ∀ s₂, beliefUpdate hT hO (beliefUpdate hT hO b a₀ o₀) a₁ o₁ s₂ = joint s₂ / norm := by
  intro joint norm
  set b₁ := beliefUpdate hT hO b a₀ o₀
  have hjoint_eq (s₂ : S) :
      joint s₂ = predictiveObsProb T Obs b a₀ o₀ *
        (predictState T b₁ a₁ s₂ * Obs s₂ o₁) := by
    simp only [joint]
    have hfac (s₁ : S) :
        predictState T b a₀ s₁ * Obs s₁ o₀ * T s₁ a₁ s₂ * Obs s₂ o₁ =
          predictiveObsProb T Obs b a₀ o₀ * (b₁ s₁ * T s₁ a₁ s₂ * Obs s₂ o₁) := by
      have hf := belief_markov_update_eq hT hO b a₀ o₀ s₁
      change predictiveObsProb T Obs b a₀ o₀ * b₁ s₁ = predictState T b a₀ s₁ * Obs s₁ o₀ at hf
      rw [← hf]; ring
    simp_rw [hfac, ← mul_sum, predictState, sum_mul]
  have hnorm_eq : norm = predictiveObsProb T Obs b a₀ o₀ *
      predictiveObsProb T Obs b₁ a₁ o₁ := by
    simp only [norm, hjoint_eq, ← mul_sum, predictiveObsProb]
  have hnorm_pos : 0 < norm := by rw [hnorm_eq]; exact mul_pos hp₀ hp₁
  refine ⟨hnorm_eq, hnorm_pos, fun s₂ ↦ ?_⟩
  rw [hjoint_eq s₂, hnorm_eq, mul_div_mul_left _ _ hp₀.ne']
  change beliefUpdateFun T Obs b₁ a₁ o₁ s₂ = _
  simp only [beliefUpdateFun, hp₁.ne', ite_false]

/-- **Dobrushin `ℓ¹` contraction of the belief prediction step (`14.36`).** If the transition
kernel `T(·, a, ·)` has Dobrushin minorization constant `δ` satisfying
`δ ≤ ∑_{s'} min(T(s₁, a, s'), T(s₂, a, s'))` for all `s₁, s₂ ∈ S`, then
`l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) ≤ (1 - δ) * l1Dist b₁ b₂`.

Adapted from [dobrushin1956]: differs from the source by stating the finite-state `ℓ¹` contraction
directly in terms of the pairwise overlap constant `δ`. -/
@[main_result, cite dobrushin1956 "Ergodic coefficient contraction" (relation := adapted)]
theorem belief_filter_l1_stability_transition {T : S → A → S → ℝ}
    (hT : IsStochasticTransition T) (a : A) {δ : ℝ}
    (hδ : ∀ s₁ s₂ : S, δ ≤ ∑ s', min (T s₁ a s') (T s₂ a s'))
    (b₁ b₂ : BeliefState S) :
    BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) ≤
      (1 - δ) * BeliefState.l1Dist b₁ b₂ := by
  -- Use the signed difference `d s = b₁ s - b₂ s`, split into `d⁺ s = max (d s) 0` and
  -- `d⁻ s = max (-d s) 0`, with `∑ d⁺ = ∑ d⁻ = (1/2) * ‖d‖₁`.
  let d : S → ℝ := fun s ↦ b₁ s - b₂ s
  let dp : S → ℝ := fun s ↦ max (d s) 0
  let dm : S → ℝ := fun s ↦ max (-d s) 0
  have hd_split (s : S) : d s = dp s - dm s := by
    dsimp only [dp, dm]; rcases le_total 0 (d s) with h | h <;> simp [h]
  have hd_abs (s : S) : |d s| = dp s + dm s := by
    dsimp only [dp, dm]; rcases le_total 0 (d s) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  have hsum_d : ∑ s, d s = 0 := by
    simp only [d, sum_sub_distrib, b₁.sum_eq_one, b₂.sum_eq_one, sub_self]
  have hsum_eq : ∑ s, dp s = ∑ s, dm s := by
    have : ∑ s, dp s - ∑ s, dm s = ∑ s, d s := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ ↦ (hd_split s).symm
    linarith
  set M : ℝ := ∑ s, dp s
  have hM_nn : 0 ≤ M := sum_nonneg fun s _ ↦ le_max_right _ _
  have hl1_eq : BeliefState.l1Dist b₁ b₂ = 2 * M := by
    calc BeliefState.l1Dist b₁ b₂ = ∑ s, (dp s + dm s) :=
          sum_congr rfl fun s _ ↦ hd_abs s
      _ = ∑ s, dp s + ∑ s, dm s := sum_add_distrib
      _ = 2 * M := by rw [← hsum_eq]; ring
  have hrow_bd (s₁ s₂ : S) : ∑ s', |T s₁ a s' - T s₂ a s'| ≤ 2 * (1 - δ) := by
    have hpt (s' : S) : |T s₁ a s' - T s₂ a s'| =
        T s₁ a s' + T s₂ a s' - 2 * min (T s₁ a s') (T s₂ a s') := by
      rcases le_total (T s₁ a s') (T s₂ a s') with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
    calc ∑ s', |T s₁ a s' - T s₂ a s'|
        = ∑ s', (T s₁ a s' + T s₂ a s' - 2 * min (T s₁ a s') (T s₂ a s')) :=
          sum_congr rfl fun s' _ ↦ hpt s'
      _ = ∑ s', T s₁ a s' + ∑ s', T s₂ a s' - 2 * ∑ s', min (T s₁ a s') (T s₂ a s') := by
          rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
      _ = 2 - 2 * ∑ s', min (T s₁ a s') (T s₂ a s') := by rw [hT.2 s₁ a, hT.2 s₂ a]; ring
      _ ≤ 2 * (1 - δ) := by linarith [hδ s₁ s₂]
  by_cases hM0 : M = 0
  · have hdp0 : ∀ s, dp s = 0 := fun s ↦
      (sum_eq_zero_iff_of_nonneg (fun x _ ↦ le_max_right _ _)).mp hM0 s (mem_univ s)
    have hdm0 : ∀ s, dm s = 0 := fun s ↦
      (sum_eq_zero_iff_of_nonneg (fun x _ ↦ le_max_right _ _)).mp (hsum_eq.symm.trans hM0)
        s (mem_univ s)
    have hbeq : b₁ = b₂ := BeliefState.ext fun s ↦ by
      have := hd_split s; rw [hdp0 s, hdm0 s] at this; dsimp only [d] at this; linarith
    simp [hbeq, BeliefState.l1Dist]
  · have hMp : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hdiff_s' (s' : S) :
        predictState T b₁ a s' - predictState T b₂ a s' =
          M⁻¹ * ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * (T s₁ a s' - T s₂ a s') := by
      have h1 : ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * T s₁ a s' = M * ∑ s₁, dp s₁ * T s₁ a s' := by
        rw [mul_sum]
        refine sum_congr rfl fun s₁ _ ↦ ?_
        calc ∑ s₂, dp s₁ * dm s₂ * T s₁ a s'
            = (∑ s₂, dm s₂) * (dp s₁ * T s₁ a s') := by
              rw [sum_mul]; exact sum_congr rfl fun s₂ _ ↦ by ring
          _ = M * (dp s₁ * T s₁ a s') := by rw [← hsum_eq]
      have h2 : ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * T s₂ a s' = M * ∑ s₂, dm s₂ * T s₂ a s' := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun s₂ _ ↦ ?_
        calc ∑ s₁, dp s₁ * dm s₂ * T s₂ a s'
            = (∑ s₁, dp s₁) * (dm s₂ * T s₂ a s') := by
              rw [sum_mul]; exact sum_congr rfl fun s₁ _ ↦ by ring
          _ = M * (dm s₂ * T s₂ a s') := rfl
      have hrhs : ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * (T s₁ a s' - T s₂ a s') =
          M * (∑ s₁, dp s₁ * T s₁ a s' - ∑ s₂, dm s₂ * T s₂ a s') := by
        simp_rw [mul_sub, sum_sub_distrib]; rw [h1, h2]
      rw [hrhs, inv_mul_cancel_left₀ hMp.ne', ← sum_sub_distrib]
      simp only [predictState, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ ↦ by
        rw [← sub_mul, show b₁ s - b₂ s = dp s - dm s from hd_split s]; ring
    calc BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a)
        = ∑ s', |M⁻¹ * ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * (T s₁ a s' - T s₂ a s')| :=
          sum_congr rfl fun s' _ ↦ congrArg abs (hdiff_s' s')
      _ ≤ ∑ s', M⁻¹ * ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * |T s₁ a s' - T s₂ a s'| := by
          refine sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_pos (inv_pos.mpr hMp)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMp.le)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s₁ _ ↦ ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s₂ _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))]
      _ = M⁻¹ * ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * ∑ s', |T s₁ a s' - T s₂ a s'| := by
          rw [← mul_sum]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun s₁ _ ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun s₂ _ ↦ (mul_sum ..).symm
      _ ≤ M⁻¹ * ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * (2 * (1 - δ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun s₁ _ ↦ sum_le_sum fun s₂ _ ↦ ?_)
            (inv_nonneg.mpr hMp.le)
          exact mul_le_mul_of_nonneg_left (hrow_bd s₁ s₂)
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = (1 - δ) * (2 * M) := by
          have hsum_dm : ∑ s₂, dm s₂ = M := hsum_eq.symm
          have hs : ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * (2 * (1 - δ)) = M * M * (2 * (1 - δ)) := by
            calc ∑ s₁, ∑ s₂, dp s₁ * dm s₂ * (2 * (1 - δ))
                = ∑ s₁, dp s₁ * ((∑ s₂, dm s₂) * (2 * (1 - δ))) :=
                  sum_congr rfl fun s₁ _ ↦ by
                    calc ∑ s₂, dp s₁ * dm s₂ * (2 * (1 - δ))
                        = ∑ s₂, dm s₂ * (dp s₁ * (2 * (1 - δ))) :=
                          sum_congr rfl fun s₂ _ ↦ by ring
                      _ = (∑ s₂, dm s₂) * (dp s₁ * (2 * (1 - δ))) := (sum_mul ..).symm
                      _ = dp s₁ * ((∑ s₂, dm s₂) * (2 * (1 - δ))) := by ring
              _ = (∑ s₁, dp s₁) * (M * (2 * (1 - δ))) := by rw [hsum_dm, ← sum_mul]
              _ = M * M * (2 * (1 - δ)) := by ring
          rw [hs]; field_simp [hMp.ne']
      _ = (1 - δ) * BeliefState.l1Dist b₁ b₂ := by rw [hl1_eq]

/-- **Expected post-observation `ℓ¹` belief-filter stability (`14.36`).** Under Dobrushin
minorization `δ` on `T(·, a, ·)`, the expected posterior `ℓ¹` distance under `P(· | b₁, a)` obeys
`∑_o P(o | b₁, a) * ‖τ(b₁, a, o) - τ(b₂, a, o)‖₁ ≤ 2 * (1 - δ) * ‖b₁ - b₂‖₁`.

Adapted from [dobrushin1956] and [bertsekas1978]: differs from the sources by bounding the
observation-weighted posterior discrepancy via the exact `P₁ τ₁ - P₂ τ₂ = P₁ (τ₁ - τ₂) + (P₁ - P₂)
τ₂` decomposition with zero denominator singularities. -/
@[main_result, cite dobrushin1956 "Filter stability via Dobrushin contraction"
  (relation := adapted)]
theorem belief_update_tv_stability {T : S → A → S → ℝ} {Obs : S → O → ℝ}
    (hT : IsStochasticTransition T) (hO : IsStochasticObs Obs) (a : A) {δ : ℝ}
    (hδ : ∀ s₁ s₂ : S, δ ≤ ∑ s', min (T s₁ a s') (T s₂ a s'))
    (b₁ b₂ : BeliefState S) :
    ∑ o, predictiveObsProb T Obs b₁ a o *
        BeliefState.l1Dist (beliefUpdate hT hO b₁ a o) (beliefUpdate hT hO b₂ a o) ≤
      2 * (1 - δ) * BeliefState.l1Dist b₁ b₂ := by
  have htri (o : O) (s' : S) :
      predictiveObsProb T Obs b₁ a o *
          |beliefUpdate hT hO b₁ a o s' - beliefUpdate hT hO b₂ a o s'| ≤
        |predictState T b₁ a s' - predictState T b₂ a s'| * Obs s' o +
          |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o| *
            beliefUpdate hT hO b₂ a o s' := by
    have h1 := belief_markov_update_eq hT hO b₁ a o s'
    have h2 := belief_markov_update_eq hT hO b₂ a o s'
    have hp1_nn := predictiveObsProb_nonneg hT hO b₁ a o
    have hid : predictiveObsProb T Obs b₁ a o *
        (beliefUpdate hT hO b₁ a o s' - beliefUpdate hT hO b₂ a o s') =
        (predictState T b₁ a s' - predictState T b₂ a s') * Obs s' o -
          (predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o) *
            beliefUpdate hT hO b₂ a o s' := by linarith
    have habs := congrArg abs hid
    rw [abs_mul, abs_of_nonneg hp1_nn] at habs
    calc predictiveObsProb T Obs b₁ a o *
          |beliefUpdate hT hO b₁ a o s' - beliefUpdate hT hO b₂ a o s'|
        = |(predictState T b₁ a s' - predictState T b₂ a s') * Obs s' o -
            (predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o) *
              beliefUpdate hT hO b₂ a o s'| := habs
      _ ≤ |(predictState T b₁ a s' - predictState T b₂ a s') * Obs s' o| +
          |(predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o) *
            beliefUpdate hT hO b₂ a o s'| := abs_sub _ _
      _ = |predictState T b₁ a s' - predictState T b₂ a s'| * Obs s' o +
          |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o| *
            beliefUpdate hT hO b₂ a o s' := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hO.1 s' o),
            abs_of_nonneg ((beliefUpdate hT hO b₂ a o).nonneg s')]
  have hobs_tv :
      ∑ o, |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o| ≤
        BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) := by
    calc ∑ o, |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o|
        = ∑ o, |∑ s', (predictState T b₁ a s' - predictState T b₂ a s') * Obs s' o| :=
          sum_congr rfl fun o _ ↦ congrArg abs (by
            simp only [predictiveObsProb, ← sum_sub_distrib, sub_mul])
      _ ≤ ∑ o, ∑ s', |predictState T b₁ a s' - predictState T b₂ a s'| * Obs s' o :=
          sum_le_sum fun o _ ↦ (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (hO.1 s' o)])
      _ = ∑ s', |predictState T b₁ a s' - predictState T b₂ a s'| * ∑ o, Obs s' o := by
          rw [sum_comm]; exact sum_congr rfl fun s' _ ↦ (mul_sum ..).symm
      _ = BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) := by
          simp_rw [hO.2, mul_one]; rfl
  have hsum_step :
      ∑ o, predictiveObsProb T Obs b₁ a o *
          BeliefState.l1Dist (beliefUpdate hT hO b₁ a o) (beliefUpdate hT hO b₂ a o) ≤
        2 * BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) := by
    calc ∑ o, predictiveObsProb T Obs b₁ a o *
            ∑ s', |beliefUpdate hT hO b₁ a o s' - beliefUpdate hT hO b₂ a o s'|
        = ∑ o, ∑ s', predictiveObsProb T Obs b₁ a o *
            |beliefUpdate hT hO b₁ a o s' - beliefUpdate hT hO b₂ a o s'| :=
          sum_congr rfl fun o _ ↦ mul_sum ..
      _ ≤ ∑ o, ∑ s', (|predictState T b₁ a s' - predictState T b₂ a s'| * Obs s' o +
            |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o| *
              beliefUpdate hT hO b₂ a o s') :=
          sum_le_sum fun o _ ↦ sum_le_sum fun s' _ ↦ htri o s'
      _ = (∑ s', |predictState T b₁ a s' - predictState T b₂ a s'| * ∑ o, Obs s' o) +
          ∑ o, |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o| *
            ∑ s', beliefUpdate hT hO b₂ a o s' := by
          simp_rw [sum_add_distrib]
          congr 1
          · rw [sum_comm]; exact sum_congr rfl fun s' _ ↦ (mul_sum ..).symm
          · exact sum_congr rfl fun o _ ↦ (mul_sum ..).symm
      _ = BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) +
          ∑ o, |predictiveObsProb T Obs b₁ a o - predictiveObsProb T Obs b₂ a o| := by
          simp_rw [hO.2, mul_one, (beliefUpdate hT hO b₂ a _).sum_eq_one, mul_one]; rfl
      _ ≤ 2 * BeliefState.l1Dist (predictBelief hT b₁ a) (predictBelief hT b₂ a) := by
          linarith [hobs_tv]
  have hdob := belief_filter_l1_stability_transition hT a hδ b₁ b₂
  linarith

omit [Fintype O] in
/-- **Consistency of `beliefUpdate` with standard-Borel `bayes_belief_update_disintegration`
(`14.36`).** For any finite prior belief `ν : BeliefState S` and Markov observation kernel
`obs : Kernel S O`, the regular conditional posterior `condDistrib Prod.fst Prod.snd (ν.compProd
obs)` satisfies the exact discrete Bayes equation on every state singleton `{s}` and observation
singleton `{o}`.

Adapted from [bertsekas1978], Chapter 10: differs from the source by linking Mathlib's abstract
`condDistrib` disintegration directly to the explicit discrete belief-state formula. -/
@[main_result, cite bertsekas1978 "Chapter 10, Bayes posterior consistency" (relation := adapted)]
theorem belief_update_disintegration_consistency
    [MeasurableSpace S] [MeasurableSingletonClass S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (ν : BeliefState S) (obs : Kernel S O) [IsMarkovKernel obs] (s : S) (o : O) :
    letI := ν.isProbabilityMeasure_toMeasure
    let post := condDistrib Prod.fst Prod.snd (ν.toMeasure.compProd obs)
    ((obs ∘ₘ ν.toMeasure) {o}) * post o {s} =
      ENNReal.ofReal (ν s) * obs s {o} := by
  let := ν.isProbabilityMeasure_toMeasure
  dsimp only
  have hdis := ControlledObservationProcess.bayes_belief_update_disintegration
    ν.toMeasure obs (measurableSet_singleton s) (measurableSet_singleton o)
  dsimp only at hdis
  have hlhs : ∫⁻ o' in ({o} : Set O),
        (condDistrib Prod.fst Prod.snd (ν.toMeasure.compProd obs)) o' {s}
        ∂(obs ∘ₘ ν.toMeasure) =
      (obs ∘ₘ ν.toMeasure) {o} *
        (condDistrib Prod.fst Prod.snd (ν.toMeasure.compProd obs)) o {s} := by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' _
      ((condDistrib Prod.fst Prod.snd (ν.toMeasure.compProd obs)).measurable_coe
        (measurableSet_singleton s)), smul_eq_mul]
  have hrhs : ∫⁻ s' in ({s} : Set S), obs s' {o} ∂ν.toMeasure =
      ENNReal.ofReal (ν s) * obs s {o} := by
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (obs.measurable_coe (measurableSet_singleton o)), smul_eq_mul]
    congr 1
    rw [BeliefState.toMeasure, Measure.finsetSum_apply]
    rw [Finset.sum_eq_single s]
    · simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton s)]
    · intro x _ hx
      simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton s), hx]
    · intro hs; exact absurd (mem_univ s) hs
  rw [← hlhs, ← hrhs]
  exact hdis

end FiniteBeliefDynamics

end OptimizationDynamics.POMDP
