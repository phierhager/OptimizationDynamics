/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Occupancy
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OptimizationDynamics.Meta.Provenance

/-!
# Finite discounted policy gradients

The Bellman transition and running cost are continuous linear functions of real policy
weights. Every randomized policy has an invertible discounted Bellman resolvent: stochastic
transition has norm at most one, and the discount is strictly below one. This constructs a
smooth local extension of the existing policy value to ambient real policy coordinates.

Differentiating this resolvent and using discounted occupancy duality proves the policy-gradient
formula for arbitrary smooth parameterizations of randomized policies. The state occupancy is
unnormalized, so the formula has no additional factor `1/(1-discount)`. Zero policy coordinates
are allowed. Baseline invariance is proved for directions whose row sums vanish. No gradient
estimator or stochastic policy-optimization convergence is assumed or asserted.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- The transition operator induced by arbitrary real action weights, acting on state values. -/
noncomputable def transitionAction (w : (s : S) → A s → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v s ↦ FiniteProbability.expectation
      (FiniteProbability.mix (w s) (M.transition s)) v
    map_add' := fun v z ↦ funext fun s ↦
      FiniteProbability.expectation_add (FiniteProbability.mix (w s) (M.transition s)) v z
    map_smul' := fun c v ↦ funext fun s ↦
      FiniteProbability.expectation_mul (FiniteProbability.mix (w s) (M.transition s)) v c }

theorem transitionAction_apply (w : (s : S) → A s → ℝ) (v : S → ℝ) (s : S) :
    M.transitionAction w v s = ∑ t, (∑ a, w s a * M.transition s a t) * v t := rfl

/-- The controlled transition as a continuous linear function of policy coordinates. -/
noncomputable def transitionActionMap : ((s : S) → A s → ℝ) →L[ℝ] ((S → ℝ) →L[ℝ] (S → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := M.transitionAction
    map_add' := by
      intro w z
      ext v s
      simp [M.transitionAction_apply, Finset.sum_add_distrib, add_mul]
    map_smul' := by
      intro c w
      ext v s
      simp [M.transitionAction_apply, mul_assoc, ← Finset.mul_sum] }

/-- The expected one-step cost as a continuous linear function of policy coordinates. -/
noncomputable def policyCostMap : ((s : S) → A s → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w s ↦ FiniteProbability.expectation (w s) (M.cost s)
    map_add' := by
      intro w z
      ext s
      simp [FiniteProbability.expectation, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c w
      ext s
      simp [FiniteProbability.expectation, mul_assoc, ← Finset.mul_sum] }

/-- The discounted Bellman resolvent argument `I - discount * transition`. -/
noncomputable def policyResolventArgument (w : (s : S) → A s → ℝ) :
    (S → ℝ) →L[ℝ] (S → ℝ) := 1 - (M.discount : ℝ) • M.transitionActionMap w

/-- The resolvent extension of policy value to ambient real policy coordinates. -/
noncomputable def ambientPolicyValue (w : (s : S) → A s → ℝ) : S → ℝ :=
  Ring.inverse (M.policyResolventArgument w) (M.policyCostMap w)

/-- A normalized randomized policy induces an operator of norm at most one. -/
theorem norm_transitionAction_policy_le (π : StationaryPolicy S A) :
    ‖M.transitionAction (fun s ↦ (π s).1)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro s
  change |FiniteProbability.expectation (M.policyTransition π s) v| ≤ ‖v‖
  exact FiniteProbability.abs_expectation_le (M.policyTransition_mem π s)
    (fun t ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v t)

/-- Strict discounting constructs an invertible resolvent at every randomized policy. -/
theorem isUnit_policyResolventArgument (π : StationaryPolicy S A) :
    IsUnit (M.policyResolventArgument (fun s ↦ (π s).1)) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.discount.coe_nonneg]
  change (M.discount : ℝ) * ‖M.transitionAction (fun s ↦ (π s).1)‖ < 1
  exact (mul_le_mul_of_nonneg_left (M.norm_transitionAction_policy_le π)
    M.discount.coe_nonneg).trans_lt (by
      simpa only [mul_one] using (show (M.discount : ℝ) < 1 from M.discount_lt_one))

theorem policyOperator_eq_cost_add_transition (π : StationaryPolicy S A) (v : S → ℝ) (s : S) :
    M.policyOperator π v s = M.policyCostMap (fun t ↦ (π t).1) s +
      M.discount * M.transitionAction (fun t ↦ (π t).1) v s := by
  change FiniteProbability.expectation (π s).1
    (M.cost s + fun a ↦ M.discount * FiniteProbability.expectation (M.transition s a) v) =
      FiniteProbability.expectation (π s).1 (M.cost s) +
        M.discount * FiniteProbability.expectation
          (FiniteProbability.mix (π s).1 (M.transition s)) v
  rw [FiniteProbability.expectation_add, FiniteProbability.expectation_mul,
    FiniteProbability.expectation_mix]

/-- The ambient resolvent extension agrees with the existing constructed policy value. -/
theorem ambientPolicyValue_eq_policyValue (π : StationaryPolicy S A) :
    M.ambientPolicyValue (fun s ↦ (π s).1) = M.policyValue π := by
  let w := fun s ↦ (π s).1
  have hu := M.isUnit_policyResolventArgument π
  have hsolve : M.policyResolventArgument w (M.ambientPolicyValue w) = M.policyCostMap w := by
    change (M.policyResolventArgument w * Ring.inverse (M.policyResolventArgument w))
      (M.policyCostMap w) = _
    rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  apply M.policyValue_unique π
  funext s
  rw [M.policyOperator_eq_cost_add_transition]
  have hs := congrFun hsolve s
  change M.ambientPolicyValue w s - M.discount *
    M.transitionAction w (M.ambientPolicyValue w) s = M.policyCostMap w s at hs
  change M.policyCostMap w s + M.discount *
    M.transitionAction w (M.ambientPolicyValue w) s = M.ambientPolicyValue w s
  linarith

/-- Discounted occupation is the adjoint resolvent of the initial distribution. -/
theorem expectation_policyResolvent (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (g : S → ℝ) :
    FiniteProbability.expectation μ
      (Ring.inverse (M.policyResolventArgument (fun s ↦ (π s).1)) g) =
        ∑ s, M.stateOccupancy π μ s * g s := by
  let w := fun s ↦ (π s).1
  let N : FiniteMDP S A := { M with cost := fun s _ ↦ g s }
  let b := Ring.inverse (M.policyResolventArgument w) g
  have hsolve : M.policyResolventArgument w b = g := by
    change (M.policyResolventArgument w * Ring.inverse (M.policyResolventArgument w)) g = g
    rw [Ring.mul_inverse_cancel _ (M.isUnit_policyResolventArgument π), one_apply_eq_self]
  have hb : b = N.policyValue π := by
    apply N.policyValue_unique π
    funext s
    rw [N.policyOperator_eq_cost_add_transition]
    have hs := congrFun hsolve s
    change b s - M.discount * M.transitionAction w b s = g s at hs
    change FiniteProbability.expectation (π s).1 (fun _ ↦ g s) +
      M.discount * M.transitionAction w b s = b s
    rw [FiniteProbability.expectation_const (π s).2]
    linarith
  change FiniteProbability.expectation μ b = _
  rw [hb, ← N.occupancyCost_eq_policyValue π hμ]
  change (∑ s, ∑ a, (M.stateOccupancy π μ s * (π s).1 a) * g s) = _
  apply sum_congr rfl
  intro s _
  rw [← sum_mul, ← mul_sum, (π s).2.2, mul_one]

/-- Derivative of the policy value, obtained from the resolvent and one-step policy changes. -/
noncomputable def policyValueDerivative (π : StationaryPolicy S A) :
    ((s : S) → A s → ℝ) →L[ℝ] (S → ℝ) :=
  Ring.inverse (M.policyResolventArgument (fun s ↦ (π s).1)) ∘L
    (M.policyCostMap + (M.discount : ℝ) •
      (M.transitionActionMap.flip (M.policyValue π)))

/-- Differentiability of the value extension follows from inversion at the constructed unit. -/
theorem hasFDerivAt_ambientPolicyValue (π : StationaryPolicy S A) :
    HasFDerivAt M.ambientPolicyValue (M.policyValueDerivative π) (fun s ↦ (π s).1) := by
  let w := fun s ↦ (π s).1
  obtain ⟨u, hu⟩ := M.isUnit_policyResolventArgument π
  have hA : HasFDerivAt M.policyResolventArgument
      (-((M.discount : ℝ) • M.transitionActionMap)) w := by
    exact (M.transitionActionMap.hasFDerivAt.const_smul (M.discount : ℝ)).const_sub 1
  have hI : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ ((S → ℝ) →L[ℝ] (S → ℝ))
        (↑u⁻¹) (↑u⁻¹)) (M.policyResolventArgument w) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have hv := (hI.comp w hA).clm_apply M.policyCostMap.hasFDerivAt
  apply hv.congr_fderiv
  have hri : Ring.inverse (M.policyResolventArgument w) = (↑u⁻¹ : (S → ℝ) →L[ℝ] (S → ℝ)) := by
    rw [← hu, Ring.inverse_unit]
  have hval : (↑u⁻¹ : (S → ℝ) →L[ℝ] (S → ℝ)) (M.policyCostMap w) = M.policyValue π := by
    rw [← hri]
    exact M.ambientPolicyValue_eq_policyValue π
  ext h s
  simp [policyValueDerivative, w, hri, hval, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply]

/-- A finite real expectation as a continuous linear functional. -/
noncomputable def expectationMap (μ : S → ℝ) : (S → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := FiniteProbability.expectation μ
    map_add' := FiniteProbability.expectation_add μ
    map_smul' := fun c v ↦ FiniteProbability.expectation_mul μ v c }

/-- Expected policy value in ambient real policy coordinates. -/
noncomputable def ambientPolicyObjective (μ : S → ℝ) (w : (s : S) → A s → ℝ) : ℝ :=
  FiniteProbability.expectation μ (M.ambientPolicyValue w)

/-- The return derivative as a continuous linear functional of policy-coordinate directions. -/
noncomputable def policyGradient (π : StationaryPolicy S A) (μ : S → ℝ) :
    ((s : S) → A s → ℝ) →L[ℝ] ℝ := (expectationMap μ) ∘L M.policyValueDerivative π

theorem hasFDerivAt_ambientPolicyObjective (π : StationaryPolicy S A) (μ : S → ℝ) :
    HasFDerivAt (M.ambientPolicyObjective μ) (M.policyGradient π μ) (fun s ↦ (π s).1) :=
  (expectationMap μ).hasFDerivAt.comp _ (M.hasFDerivAt_ambientPolicyValue π)

/-- The finite discounted policy-gradient formula: occupancy-weighted action values, with
unnormalized discounted state occupancy and arbitrary real policy-coordinate directions. -/
@[main_result, folklore]
theorem policy_gradient_formula (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (h : (s : S) → A s → ℝ) :
    M.policyGradient π μ h = ∑ s, M.stateOccupancy π μ s *
      ∑ a, h s a * M.actionValue (M.policyValue π) s a := by
  change FiniteProbability.expectation μ
    (Ring.inverse (M.policyResolventArgument (fun s ↦ (π s).1))
      (M.policyCostMap h + (M.discount : ℝ) • M.transitionActionMap.flip (M.policyValue π) h)) = _
  rw [M.expectation_policyResolvent π hμ]
  apply sum_congr rfl
  intro s _
  congr 1
  change FiniteProbability.expectation (h s) (M.cost s) +
    M.discount * FiniteProbability.expectation (FiniteProbability.mix (h s) (M.transition s))
      (M.policyValue π) = FiniteProbability.expectation (h s) (M.actionValue (M.policyValue π) s)
  rw [FiniteProbability.expectation_mix]
  symm
  change FiniteProbability.expectation (h s) (M.cost s +
    fun a ↦ M.discount * FiniteProbability.expectation (M.transition s a) (M.policyValue π)) = _
  rw [FiniteProbability.expectation_add, FiniteProbability.expectation_mul]

theorem ambientPolicyObjective_eq_policyValue (π : StationaryPolicy S A) (μ : S → ℝ) :
    M.ambientPolicyObjective μ (fun s ↦ (π s).1) =
      FiniteProbability.expectation μ (M.policyValue π) := by
  rw [ambientPolicyObjective, M.ambientPolicyValue_eq_policyValue π]

/-- Every differentiable parameterization of randomized finite policies has the return
derivative given by composing its policy derivative with the constructed policy gradient. -/
@[main_result, folklore]
theorem policy_return_has_fderiv_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : E → StationaryPolicy S A) (x : E)
    (Dπ : E →L[ℝ] ((s : S) → A s → ℝ))
    (hπ : HasFDerivAt (fun θ s ↦ (π θ s).1) Dπ x) (μ : S → ℝ) :
    HasFDerivAt (fun θ ↦ FiniteProbability.expectation μ (M.policyValue (π θ)))
      ((M.policyGradient (π x) μ).comp Dπ) x := by
  have hobj := (M.hasFDerivAt_ambientPolicyObjective (π x) μ).comp x hπ
  have heq : (fun θ ↦ FiniteProbability.expectation μ (M.policyValue (π θ))) =
      fun θ ↦ M.ambientPolicyObjective μ (fun s ↦ (π θ s).1) := by
    funext θ
    exact (M.ambientPolicyObjective_eq_policyValue (π θ) μ).symm
  rw [heq]
  exact hobj

/-- Subtracting any state-dependent baseline preserves the derivative in every direction
whose action weights sum to zero at each state. -/
@[main_result, folklore]
theorem policy_gradient_baseline_invariance (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (h : (s : S) → A s → ℝ) (hh : ∀ s, ∑ a, h s a = 0)
    (b : S → ℝ) : M.policyGradient π μ h = ∑ s, M.stateOccupancy π μ s *
      ∑ a, h s a * (M.actionValue (M.policyValue π) s a - b s) := by
  rw [M.policy_gradient_formula π hμ h]
  apply sum_congr rfl
  intro s _
  congr 1
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hh s, zero_mul, sub_zero]

end OptimizationDynamics.FiniteMDP
