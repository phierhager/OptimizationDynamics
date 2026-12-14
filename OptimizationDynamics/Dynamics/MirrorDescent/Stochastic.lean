/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorDescent.On
public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Prox.Euclidean
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Meta.Provenance

/-!
# Stochastic mirror descent and its Euclidean form

Each query uses the exact mirror-descent prox with the observed covector.
In unconstrained Euclidean geometry the update becomes the Robbins–Monro recursion
for the Riesz representative of the mean field.
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pathwise mirror descent driven by additive oracle errors. -/
def stochasticMirrorDescentOn (P : ProxOracleOn E) (F : E → StrongDual ℝ E)
    (η : ℕ → ℝ) (ξ : ℕ → Ω → StrongDual ℝ E) (x₀ : E) (n : ℕ) (ω : Ω) : E :=
  mirrorDescentOn P (fun k x ↦ F x + ξ k ω) η x₀ n

/-- Robbins–Monro is stochastic mirror descent with the unconstrained quadratic regularizer.
    For a gradient field this is stochastic gradient descent, as in [nemirovski2009]. -/
@[main_result, cite nemirovski2009 "Section 2, Euclidean specialization of mirror descent SA"
  (relation := exact)]
theorem stochasticMirrorDescentOn_euclidean_eq_robbinsMonro
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H → H) (η : ℕ → ℝ) (ξ : ℕ → Ω → H) (x₀ : H) :
    stochasticMirrorDescentOn
      (ProxOracle.euclidean (univ : Set H) univ_nonempty isClosed_univ convex_univ).toOn
      (fun x ↦ innerSL ℝ (F x)) η (fun n ω ↦ innerSL ℝ (ξ n ω)) x₀ =
        robbinsMonro F η ξ (fun _ ↦ x₀) := by
  ext n ω
  induction n with
  | zero => rfl
  | succ n ih =>
    change stochasticMirrorDescentOn _ _ _ _ _ n ω = _ at ih
    unfold stochasticMirrorDescentOn at ih ⊢
    rw [mirrorDescentOn_succ, robbinsMonro_succ, ih, ProxOracle.toOn_prox,
      ← map_add, ← map_smul, ProxOracle.euclidean_prox_innerSL,
      ← isMetricProjection_univ.eq_metricProjection]
    rfl

section Objective

variable {P : ProxOracleOn E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ}
  {ξ : ℕ → Ω → StrongDual ℝ E} {f : E → ℝ} {x₀ u : E} {c : ℝ}

/-- Pathwise mirror-descent regret gives the objective errors plus the signed oracle pairings.
    This is the deterministic estimate of [beck2003] applied to the observed covectors. -/
theorem stochasticMirrorDescentOn_sum_add_noise_le
    (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.domain) (hu : u ∈ P.feasible)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn c 2) (hη : ∀ t, 0 ≤ η t)
    (hsub : ∀ p ∈ P.domain, f p - f u ≤ F p (p - u)) (T : ℕ) (ω : Ω) :
    let x := stochasticMirrorDescentOn P F η ξ x₀
    (∑ t ∈ range T, η t * (f (x t ω) - f u)) +
        (∑ t ∈ range T, η t * ξ t ω (x t ω - u)) ≤
      P.regularizer.divergence u x₀ +
        ∑ t ∈ range T, η t ^ 2 * ‖F (x t ω) + ξ t ω‖ ^ 2 / (4 * c) := by
  let x := stochasticMirrorDescentOn P F η ξ x₀
  change _ ≤ _
  rw [← sum_add_distrib]
  let V := fun t ↦ P.regularizer.divergence u (x t ω)
  refine le_trans (sum_le_sum fun t _ ↦ ?_) <|
    sum_range_le_add_sum_of_add_le_add (V := V)
      (fun t ↦ P.regularizer.divergence_nonneg hu (mirrorDescentOn_mem hx₀ t))
      (fun t ↦ by
        have h := mirrorDescentOn_step_le (g := fun j p ↦ F p + ξ j ω)
          (η := η) hP hx₀ hu hc hD t
        exact (add_comm _ _).trans_le h) T
  have hmem : x t ω ∈ P.domain := mirrorDescentOn_mem hx₀ t
  change η t * (f (x t ω) - f u) + η t * ξ t ω (x t ω - u) ≤
    η t * (F (x t ω) + ξ t ω) (x t ω - u)
  rw [add_apply, mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hsub _ hmem) (hη t)) _

/-- Jensen's inequality for the weighted average of stochastic mirror descent queries. -/
theorem stochasticMirrorDescentOn_objective_average_mul_le
    (hx₀ : x₀ ∈ P.domain) (hη : ∀ t, 0 ≤ η t) (hf : ConvexOn ℝ P.feasible f)
    {T : ℕ} (hT : 0 < ∑ t ∈ range T, η t) (ω : Ω) :
    let x := stochasticMirrorDescentOn P F η ξ x₀
    (∑ t ∈ range T, η t) * (f ((range T).centerMass η (fun t ↦ x t ω)) - f u) ≤
      ∑ t ∈ range T, η t * (f (x t ω) - f u) := by
  let x := stochasticMirrorDescentOn P F η ξ x₀
  let L := ∑ t ∈ range T, η t
  have hj := hf.map_centerMass_le (p := fun t ↦ x t ω) (fun t _ ↦ hη t) hT
    (fun t _ ↦ P.domain_subset (mirrorDescentOn_mem hx₀ t))
  simp only [centerMass, smul_eq_mul, Function.comp_apply, ← div_eq_inv_mul] at hj
  change f ((range T).centerMass η (fun t ↦ x t ω)) ≤
    (∑ t ∈ range T, η t * f (x t ω)) / L at hj
  have hmul := (le_div_iff₀ hT).mp hj
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith

end Objective

end OptimizationDynamics
