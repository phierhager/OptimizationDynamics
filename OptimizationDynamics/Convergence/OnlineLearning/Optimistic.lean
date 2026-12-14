/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.FTRL
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Variation-dependent regret for optimistic mirror descent

The two-call prox inequality splits one round into a change of Bregman
divergence, a movement penalty, and the dual prediction error. Telescoping
gives a predictable-sequence regret estimate on a set-relative prox domain.
-/

public section

open Finset

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ProxOracleOn E} {x₀ u : E} {c : ℝ}

/-- The predictable-sequence regret estimate for the actual two-sequence
optimistic mirror descent iterates. This differs from [rakhlin2013] by
retaining the divergence of the prediction step and working with a
set-relative Bregman domain. The loss and prediction sequences include any
stepsize scaling. -/
@[main_result, cite rakhlin2013 "Lemma 2, optimistic mirror descent"
  (relation := adapted),
  convergence (problem := general) (algorithm := optimisticMirrorDescent) (mode := regret)
    (rate := "initial divergence plus the sum of squared dual prediction errors")]
theorem optimisticMirrorDescentOn_prediction_regret_bound
    (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2)
    (g m : ℕ → StrongDual ℝ E) (T : ℕ) :
    let x := mirrorDescentOn P (fun k _ ↦ g k) (fun _ ↦ 1) x₀
    let z := optimisticMirrorDescentOn P x₀ g m
    (∑ n ∈ range T, g n (z n - u)) + ∑ n ∈ range T, P.regularizer.divergence (z n) (x n) ≤
      P.regularizer.divergence u x₀ + ∑ n ∈ range T, ‖g n - m n‖ ^ 2 / (4 * c) := by
  let x := mirrorDescentOn P (fun k _ ↦ g k) (fun _ ↦ 1) x₀
  let z := optimisticMirrorDescentOn P x₀ g m
  have hx (n : ℕ) : x n ∈ P.domain := mirrorDescentOn_mem hx₀ n
  have hz (n : ℕ) : z n ∈ P.domain := P.prox_mem (hx n) _
  have hstep (n : ℕ) : P.regularizer.divergence u (x (n + 1)) +
      (g n (z n - u) + P.regularizer.divergence (z n) (x n)) ≤
      P.regularizer.divergence u (x n) + ‖g n - m n‖ ^ 2 / (4 * c) := by
    have hu' : x (n + 1) = P.prox (x n) (g n) := by simp only [x, mirrorDescentOn_succ, one_smul]
    have h₁ := P.divergence_prox_prox_le hP (hx n) hu (m n) (g n)
    change P.regularizer.divergence u (P.prox (x n) (g n)) ≤
      P.regularizer.divergence u (x n) - P.regularizer.divergence (z n) (x n) -
      P.regularizer.divergence (P.prox (x n) (g n)) (z n) - g n (z n - u) +
        (m n - g n) (P.prox (x n) (g n) - z n) at h₁
    rw [← hu'] at h₁
    have h₂ := P.regularizer.mul_apply_le_of_coercivePowerOn_two hD hc one_pos
      (P.domain_subset (hx (n + 1))) (hz n) 1 (m n - g n)
    simp only [one_mul, one_pow, mul_one, norm_sub_rev (m n) (g n)] at h₂
    linarith
  change _ ≤ _
  rw [← sum_add_distrib]
  exact sum_range_le_add_sum_of_add_le_add
    (V := fun n ↦ P.regularizer.divergence u (x n))
    (fun n ↦ P.regularizer.divergence_nonneg hu (hx n)) hstep T

/-- With the previous loss as the prediction and zero for the first prediction,
constant-step optimistic mirror descent bounds ordinary regret by the sum of
squared changes in the loss covectors. This is the previous-loss specialization
of the predictable-sequence bound in [rakhlin2013]. -/
@[main_result, cite rakhlin2013 "Lemma 2, previous loss as a predictable process"
  (relation := specializes),
  convergence (problem := general) (algorithm := optimisticMirrorDescent) (mode := regret)
    (rate := "controlled by squared first-order variation of the loss sequence")]
theorem optimisticMirrorDescent_variation_regret_bound
    (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) {η : ℝ} (hη : 0 < η)
    (g : ℕ → StrongDual ℝ E) (T : ℕ) :
    let m : ℕ → StrongDual ℝ E := fun n ↦ n.casesOn 0 g
    let z := optimisticMirrorDescentOn P x₀ (fun n ↦ η • g n) (fun n ↦ η • m n)
    (∑ n ∈ range (T + 1), g n (z n - u)) ≤
      P.regularizer.divergence u x₀ / η +
        η / (4 * c) * (‖g 0‖ ^ 2 + ∑ n ∈ range T, ‖g (n + 1) - g n‖ ^ 2) := by
  let m : ℕ → StrongDual ℝ E := fun n ↦ n.casesOn 0 g
  let G := fun n ↦ η • g n
  let z := optimisticMirrorDescentOn P x₀ G (fun n ↦ η • m n)
  let x := mirrorDescentOn P (fun k _ ↦ G k) (fun _ ↦ 1) x₀
  have hx (n : ℕ) : x n ∈ P.domain := mirrorDescentOn_mem hx₀ n
  have hz (n : ℕ) : z n ∈ P.feasible := P.prox_mem_feasible (hx n) _
  have h := optimisticMirrorDescentOn_prediction_regret_bound hP hx₀ hu hc hD
    G (fun n ↦ η • m n) (T + 1)
  change (∑ n ∈ range (T + 1), (G n) (z n - u)) + ∑ n ∈ range (T + 1),
    P.regularizer.divergence (z n) (x n) ≤ P.regularizer.divergence u x₀ +
      ∑ n ∈ range (T + 1), ‖G n - η • m n‖ ^ 2 / (4 * c) at h
  have hdiv := sum_nonneg (fun n (_ : n ∈ range (T + 1)) ↦
    P.regularizer.divergence_nonneg (hz n) (hx n))
  have htail : (∑ n ∈ range (T + 1), ‖g n - m n‖ ^ 2) =
      ‖g 0‖ ^ 2 + ∑ n ∈ range T, ‖g (n + 1) - g n‖ ^ 2 := by
    rw [sum_range_succ']
    simp [m, add_comm]
  have hcost (n : ℕ) : ‖G n - η • m n‖ ^ 2 / (4 * c) =
      η ^ 2 / (4 * c) * ‖g n - m n‖ ^ 2 := by
    rw [show G n = η • g n by rfl, ← smul_sub, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    ring
  have hscale (n : ℕ) : (G n) (z n - u) = η * g n (z n - u) := rfl
  change (∑ n ∈ range (T + 1), g n (z n - u)) ≤ _
  have hh : η * (∑ n ∈ range (T + 1), g n (z n - u)) ≤
      P.regularizer.divergence u x₀ + η ^ 2 / (4 * c) *
        (‖g 0‖ ^ 2 + ∑ n ∈ range T, ‖g (n + 1) - g n‖ ^ 2) := by
    simp only [hscale, hcost, ← mul_sum, htail] at h
    linarith
  calc
    _ ≤ (P.regularizer.divergence u x₀ + η ^ 2 / (4 * c) *
        (‖g 0‖ ^ 2 + ∑ n ∈ range T, ‖g (n + 1) - g n‖ ^ 2)) / η :=
      (le_div_iff₀ hη).mpr (by rwa [mul_comm])
    _ = _ := by field_simp

@[deprecated (since := "2026-12-13")]
alias optimisticMirrorDescentOn_sum_regret_le_loss_variation :=
  optimisticMirrorDescent_variation_regret_bound

@[deprecated (since := "2026-12-13")]
alias optimisticMirrorDescentOn_sum_regret_add_divergence_le :=
  OptimizationDynamics.optimisticMirrorDescentOn_prediction_regret_bound

@[deprecated (since := "2026-12-13")]
alias optimisticMirrorDescentOn_predictionRegretBound :=
  OptimizationDynamics.optimisticMirrorDescentOn_prediction_regret_bound

@[deprecated (since := "2026-12-13")]
alias optimisticMirrorDescent_variationRegretBound :=
  OptimizationDynamics.optimisticMirrorDescent_variation_regret_bound

end OptimizationDynamics
