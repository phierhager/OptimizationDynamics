/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Measurable controlled processes and policy-induced trajectories

The transition is mathlib's Markov kernel on state-action pairs. Randomized policies are also
mathlib kernels. `historyTransition` permits policies depending on the entire observed state
history. Its trajectory law is constructed by mathlib's Ionescu–Tulcea theorem, and the
conditional transition identity follows from that construction on standard Borel state spaces.
Actions are integrated out; this law records states, not the sampled action history.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace OptimizationDynamics

variable (S A : Type*) [MeasurableSpace S] [MeasurableSpace A]

/-- A controlled stochastic transition kernel on a measurable state and action space. -/
structure ControlledMarkovProcess where
  /-- Conditional next-state law given the state and action. -/
  transition : Kernel (S × A) S
  /-- The transition has unit mass for every state-action pair. -/
  isMarkov_transition : IsMarkovKernel transition

namespace ControlledMarkovProcess

variable {S A} (P : ControlledMarkovProcess S A)

instance : IsMarkovKernel P.transition := P.isMarkov_transition

/-- Integrate a stationary randomized policy into the controlled transition. -/
noncomputable def policyTransition (π : Kernel S A) : Kernel S S :=
  P.transition ∘ₖ (Kernel.id ×ₖ π)

instance (π : Kernel S A) [IsMarkovKernel π] : IsMarkovKernel (P.policyTransition π) := by
  unfold policyTransition
  infer_instance

/-- The conditional transition identity for a stationary randomized policy. -/
theorem policyTransition_apply (π : Kernel S A) [IsMarkovKernel π] (s : S)
    {B : Set S} (hB : MeasurableSet B) :
    P.policyTransition π s B = ∫⁻ a, P.transition (s, a) B ∂π s := by
  rw [policyTransition, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_id_prod (P.transition.measurable_coe hB)]

/-- Deterministic feedback is a special case of a randomized policy. -/
theorem policyTransition_deterministic {π : S → A} (hπ : Measurable π) (s : S) :
    P.policyTransition (Kernel.deterministic π hπ) s = P.transition (s, π s) := by
  apply Measure.ext
  intro B hB
  rw [P.policyTransition_apply _ s hB, Kernel.deterministic_apply]
  exact lintegral_dirac' (π s)
    ((P.transition.measurable_coe hB).comp measurable_prodMk_left)

/-- Histories up to and including the present environment time. -/
abbrev History (n : ℕ) := Iic n → S

/-- A possibly time-dependent, history-dependent randomized policy. -/
abbrev HistoryPolicy := (n : ℕ) → Kernel (History (S := S) n) A

/-- Controlled next-state kernel after a full observed state history. -/
noncomputable def historyTransition (π : HistoryPolicy (S := S) (A := A)) (n : ℕ) :
    Kernel (History (S := S) n) S :=
  P.transition ∘ₖ
    (Kernel.deterministic (fun h ↦ h ⟨n, mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _) ×ₖ π n)

instance (π : HistoryPolicy (S := S) (A := A)) [∀ n, IsMarkovKernel (π n)] (n : ℕ) :
    IsMarkovKernel (P.historyTransition π n) := by
  unfold historyTransition
  infer_instance

/-- The conditional next-state law averages the transition at the history's current state. -/
theorem historyTransition_apply (π : HistoryPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π n)] (n : ℕ) (h : History (S := S) n)
    {B : Set S} (hB : MeasurableSet B) :
    P.historyTransition π n h B =
      ∫⁻ a, P.transition (h ⟨n, mem_Iic.mpr le_rfl⟩, a) B ∂π n h := by
  rw [historyTransition, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_deterministic_prod _ _ _ (P.transition.measurable_coe hB)]

/-- State-trajectory law under a history-dependent randomized policy and initial law. -/
noncomputable def trajectoryMeasure (π : HistoryPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π n)] (μ : Measure S) : Measure (ℕ → S) :=
  Kernel.trajMeasure μ (P.historyTransition π)

instance (π : HistoryPolicy (S := S) (A := A)) [∀ n, IsMarkovKernel (π n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (P.trajectoryMeasure π μ) := by
  unfold trajectoryMeasure
  infer_instance

/-- The constructed trajectory law has exactly the prescribed conditional transition kernel. -/
theorem condDistrib_trajectoryMeasure [StandardBorelSpace S] [Nonempty S]
    (π : HistoryPolicy (S := S) (A := A)) [∀ n, IsMarkovKernel (π n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    condDistrib (fun x : ℕ → S ↦ x (n + 1)) (frestrictLe n) (P.trajectoryMeasure π μ)
      =ᵐ[(P.trajectoryMeasure π μ).map (frestrictLe n)] P.historyTransition π n :=
  Kernel.condDistrib_trajMeasure

end ControlledMarkovProcess

end OptimizationDynamics
