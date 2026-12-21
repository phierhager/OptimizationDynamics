/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.DeterministicKernelBridge

/-! # Tests and standard-dependency checks for `26.08`

Concrete discrete and continuous-time examples verifying the deterministic-control-to-kernel
bridge (`26.08`), plus `#print axioms` checks for every `@[main_result]` declaration.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace OptimizationDynamicsTest.DeterministicKernelBridge

open OptimizationDynamics OptimizationDynamics.OptimalControl

/-- Discrete deterministic counter `x ↦ x + u` on `ℤ` with `u ∈ {-1, 1}`. -/
def intAddStep (x u : ℤ) : ℤ := x + u

/-- **26.08 witness (discrete kernel expectation = deterministic update).** -/
example (x u : ℤ) (φ : ℤ → ℝ) :
    let P := deterministicControlledProcess intAddStep (measurable_of_countable _)
    (∫ y, φ y ∂P.transition (x, u)) = φ (x + u) :=
  (deterministic_kernel_integral_eq intAddStep (measurable_of_countable _) x u
    (measurable_of_countable _).stronglyMeasurable
    (Kernel.deterministic (fun _ : ℤ ↦ (1 : ℤ)) measurable_const)).1

/-- Concrete `GeneralMDP` on `ℤ` induced by `intAddStep`. -/
noncomputable def intAddMDP : GeneralMDP ℤ ℤ :=
  deterministicGeneralMDP intAddStep (measurable_of_countable _)
    (fun _ ↦ ({(-1 : ℤ), 1} : Set ℤ))
    (fun _ ↦ ⟨1, by simp⟩)
    (fun _ ↦ Set.toFinite _ |>.isCompact)
    (Correspondence.isEffrosMeasurable_const _)
    (fun s _ ↦ if s = 0 then (0 : ℝ) else 1)
    (measurable_of_countable _)
    ⟨1, fun s _ ↦ by by_cases h : s = 0 <;> simp [h]⟩
    (1 / 2 : NNReal) (by norm_num)

/-- **26.08 witness (Ionescu–Tulcea return = deterministic discounted cost sum).** -/
example (x₀ : ℤ) :
    intAddMDP.discountedReturn
        (GeneralMDP.deterministicPolicy (fun _ : ℤ ↦ (1 : ℤ)) measurable_const)
        (Measure.dirac x₀) =
      ∑' n : ℕ, ((1 / 2 : NNReal) : ℝ) ^ n *
        intAddMDP.cost (deterministicOrbit intAddStep (fun _ ↦ 1) x₀ n) 1 :=
  deterministic_discounted_return_eq_tsum intAddMDP intAddStep (measurable_of_countable _) rfl
    measurable_const x₀

/-- **26.08 witness (continuous-time Carathéodory flow Chapman–Kolmogorov kernel identity).** -/
example (s r t x : ℝ) :
    let hf : ODE.IsLocallyCaratheodoryLipschitz (fun (_ : ℝ) (y : ℝ) ↦ -y) (fun _ ↦ (1 : ℝ)) :=
      ⟨locallyIntegrable_const _, Eventually.of_forall fun _ ↦ zero_le_one,
        fun _ ↦ aestronglyMeasurable_const, locallyIntegrable_const _,
        Eventually.of_forall fun _ a b ↦ by
          have : -a - -b = -(a - b) := by ring
          rw [this, norm_neg, one_mul]⟩
    caratheodoryTransitionKernel hf r t ∘ₖ caratheodoryTransitionKernel hf s r =
      caratheodoryTransitionKernel hf s t ∧
      (∫ y, y ∂caratheodoryTransitionKernel hf s t x) = hf.evolution s x t := by
  intro hf
  have h := caratheodory_flow_kernel_chapman_kolmogorov hf s r t x stronglyMeasurable_id
  exact ⟨h.2.1, h.2.2⟩

/-- **26.08 witness (finite deterministic simplex-row kernel compatibility on `Fin 2`).** -/
example :
    let f : Fin 2 → Fin 2 → Fin 2 := fun s a ↦ s + a
    let P : FiniteControlledProcess (Fin 2) (fun _ ↦ Fin 2) :=
      { transition := fun s a ↦ Pi.single (f s a) (1 : ℝ)
        transition_mem := fun s a ↦
          ⟨fun t ↦ by by_cases h : t = f s a <;> simp [h],
            by simp [Pi.single_apply]⟩ }
    P.toControlledMarkovProcess.transition =
      (deterministicControlledProcess f (measurable_of_countable _)).transition :=
  finite_deterministic_process_kernel_eq (fun s a : Fin 2 ↦ s + a)

end OptimizationDynamicsTest.DeterministicKernelBridge

/-! ## Axiom audits for all `@[main_result]` declarations (`26.08`) -/

#print axioms OptimizationDynamics.OptimalControl.deterministic_kernel_integral_eq
#print axioms OptimizationDynamics.OptimalControl.deterministic_policy_transition_eq_dirac
#print axioms OptimizationDynamics.OptimalControl.deterministic_trajectory_law_eq_dirac
#print axioms OptimizationDynamics.OptimalControl.deterministic_discounted_return_eq_tsum
#print axioms OptimizationDynamics.OptimalControl.caratheodory_flow_kernel_chapman_kolmogorov
#print axioms OptimizationDynamics.OptimalControl.controlled_caratheodory_kernel_concat
#print axioms OptimizationDynamics.OptimalControl.finite_deterministic_process_kernel_eq
