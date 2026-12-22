/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledProcess
import OptimizationDynamics.Foundations.Probability.Kernel.Trajectory

/-!
# Measurable state-action trajectories under full-history policies

The recorded coordinate is the sampled pair `(state, action)`. At time zero a policy samples
an action conditional on the initial state. Each later policy samples an action after seeing
all previous state-action pairs and the newly sampled state. Mathlib's kernel composition
product and Ionescu–Tulcea theorem construct the infinite trajectory probability measure.

The conditional law of the next pair is the constructed composition product. Its state
marginal is exactly the original controlled transition at the current pair. No conditional
distribution identity or infinite-path probability is an assumed field of the policy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder

namespace OptimizationDynamics.ControlledMarkovProcess

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Full sampled state-action histories through time `n`. -/
abbrev StateActionHistory (n : ℕ) := Iic n → S × A

/-- A measurable randomized policy observing all past sampled states and actions. The
continuation numbered `n` chooses the action at time `n+1` after the next state is sampled. -/
structure StateActionPolicy where
  /-- Action law at the initial state. -/
  initial : Kernel S A
  /-- Action law given the complete past and the next state. -/
  continuation : (n : ℕ) → Kernel (StateActionHistory (S := S) (A := A) n × S) A

variable (P : ControlledMarkovProcess S A)

/-- Next-state law conditional on the entire sampled state-action history. -/
noncomputable def stateActionStateTransition (n : ℕ) :
    Kernel (StateActionHistory (S := S) (A := A) n) S :=
  P.transition ∘ₖ Kernel.deterministic (fun h ↦ h ⟨n, mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance (n : ℕ) : IsMarkovKernel (P.stateActionStateTransition n) := by
  unfold stateActionStateTransition
  infer_instance

theorem stateActionStateTransition_apply (n : ℕ)
    (h : StateActionHistory (S := S) (A := A) n) :
    P.stateActionStateTransition n h = P.transition (h ⟨n, mem_Iic.mpr le_rfl⟩) := by
  rw [stateActionStateTransition, Kernel.comp_deterministic_eq_comap]
  rfl

/-- Sample the next state and then the next action under the full-history policy. -/
noncomputable def stateActionTransition (π : StateActionPolicy (S := S) (A := A)) (n : ℕ) :
    Kernel (StateActionHistory (S := S) (A := A) n) (S × A) :=
  (P.stateActionStateTransition n).compProd (π.continuation n)

instance (π : StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
    IsMarkovKernel (P.stateActionTransition π n) := by
  unfold stateActionTransition
  infer_instance

/-- The conditional next-pair law first samples a state from the controlled transition,
then an action from the history policy at that state. -/
theorem stateActionTransition_apply_prod (π : StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ)
    (h : StateActionHistory (S := S) (A := A) n) {B : Set S} {C : Set A}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    P.stateActionTransition π n h (B ×ˢ C) =
      ∫⁻ s in B, π.continuation n (h, s) C ∂P.transition (h ⟨n, mem_Iic.mpr le_rfl⟩) := by
  rw [stateActionTransition, Kernel.compProd_apply_prod hB hC,
    P.stateActionStateTransition_apply]

/-- Marginalizing the next action leaves the prescribed controlled next-state kernel. -/
theorem stateActionTransition_preimage_fst (π : StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ)
    (h : StateActionHistory (S := S) (A := A) n) {B : Set S} (hB : MeasurableSet B) :
    P.stateActionTransition π n h (Prod.fst ⁻¹' B) =
      P.transition (h ⟨n, mem_Iic.mpr le_rfl⟩) B := by
  rw [stateActionTransition, Kernel.compProd_preimage_fst hB,
    P.stateActionStateTransition_apply]

/-- Initial joint law includes the sampled initial action. -/
noncomputable def initialStateActionLaw (π : StateActionPolicy (S := S) (A := A))
    (μ : Measure S) : Measure (S × A) := μ.compProd π.initial

instance (π : StateActionPolicy (S := S) (A := A)) [IsMarkovKernel π.initial]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (initialStateActionLaw π μ) := by
  unfold initialStateActionLaw
  infer_instance

omit P in
/-- The initial joint law has exactly the supplied initial state marginal. -/
theorem initialStateActionLaw_apply_prod_univ (π : StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] (μ : Measure S) [IsProbabilityMeasure μ]
    {B : Set S} (hB : MeasurableSet B) :
    initialStateActionLaw π μ (B ×ˢ Set.univ) = μ B := by
  rw [initialStateActionLaw, Measure.compProd_apply_prod hB MeasurableSet.univ]
  simp

/-- Infinite state-action trajectory law, constructed by Ionescu–Tulcea. -/
noncomputable def stateActionTrajectoryMeasure (π : StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) : Measure (ℕ → S × A) :=
  Kernel.trajMeasure (initialStateActionLaw π μ) (P.stateActionTransition π)

instance (π : StateActionPolicy (S := S) (A := A)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (P.stateActionTrajectoryMeasure π μ) := by
  unfold stateActionTrajectoryMeasure
  infer_instance

/-- The first coordinate of the constructed infinite law has the prescribed joint initial law. -/
theorem stateActionTrajectoryMeasure_map_zero
    (π : StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) :
    (P.stateActionTrajectoryMeasure π μ).map (fun x ↦ x 0) = initialStateActionLaw π μ :=
  Kernel.trajMeasure_map_eval_zero _ _

/-- The conditional next-pair law under the constructed measure equals the full-history
transition, almost everywhere under the corresponding history marginal. -/
theorem condDistrib_stateActionTrajectoryMeasure [StandardBorelSpace S] [StandardBorelSpace A]
    [Nonempty S] [Nonempty A] (π : StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    condDistrib (fun x : ℕ → S × A ↦ x (n + 1)) (frestrictLe n)
        (P.stateActionTrajectoryMeasure π μ) =ᵐ[
          (P.stateActionTrajectoryMeasure π μ).map (frestrictLe n)] P.stateActionTransition π n :=
  Kernel.condDistrib_trajMeasure

/-- Conditioning on the full sampled history gives precisely the controlled next-state law,
even though the policy may use all previous actions when choosing its next action. -/
theorem condDistrib_nextState_stateActionTrajectoryMeasure
    [StandardBorelSpace S] [StandardBorelSpace A] [Nonempty S] [Nonempty A]
    (π : StateActionPolicy (S := S) (A := A)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    condDistrib (fun x : ℕ → S × A ↦ (x (n + 1)).1) (frestrictLe n)
        (P.stateActionTrajectoryMeasure π μ) =ᵐ[
          (P.stateActionTrajectoryMeasure π μ).map (frestrictLe n)]
            P.stateActionStateTransition n := by
  have hc := condDistrib_comp (μ := P.stateActionTrajectoryMeasure π μ)
    (X := frestrictLe n) (Y := fun x : ℕ → S × A ↦ x (n + 1))
    (measurable_frestrictLe n).aemeasurable (measurable_pi_apply _).aemeasurable measurable_fst
  filter_upwards [hc, P.condDistrib_stateActionTrajectoryMeasure π μ n] with h hh hj
  simp only [Function.comp_def] at hh
  rw [hh, Kernel.map_apply _ measurable_fst, hj, ← Kernel.fst_apply,
    stateActionTransition, Kernel.fst_compProd]

end OptimizationDynamics.ControlledMarkovProcess
