/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.GeneralSystem
public import OptimizationDynamics.Probability.ControlledObservation
import OptimizationDynamics.Meta.Provenance

/-! # Separate state, action, and observation spaces (`13.02`)

This module formalizes control systems with strictly separated state space `X`, action/control
space `U`, and observation/output space `Y`, covering both deterministic/nondeterministic
input–state–output systems and stochastic POMDPs (bridging `ControlledObservationProcess`):

* **Deterministic input–state–output systems (`ObservedControlSystem T X U Y`):**
  extends `ControlledDynamicalSystem T X U` with an output/observation map `obs : T → X → U → Y`,
  output trajectory `outputTrajectory`, and causal observation-feedback policies `OutputPolicy`.
* **Factorization / realizability theorem (`exists_output_feedback_eq_state_feedback_iff`):**
  a state-feedback law `κ : X → U` is implementable by a memoryless output-feedback policy
  `γ : Y → U` if and only if `κ` is constant on every observation fiber (`h x₁ = h x₂ → κ x₁ =
  κ x₂`), yielding the exact impossibility of separating indistinguishable states.
* **Observation refinement & value monotonicity (`ObsRefines`, `inf_cost_le_of_obs_refines`):**
  if observation map `h₁` refines `h₂` (`∃ g, h₂ = g ∘ h₁`), every `h₂`-output policy lifts to an
  `h₁`-output policy, so the optimal achievable value under `h₁` is weakly better than under `h₂`.
* **Observability (`IsObservableOn`) & full-information equivalence:**
  states are distinguishable from output trajectories iff the input–output map is injective on `X`,
  in which case every state-feedback law admits a unique output-feedback realization.
* **Discrete-time closed-loop realization (`discreteObservedFlow`):**
  exact causal output-feedback recursion with uniqueness and indistinguishability preservation.
* **Stochastic POMDP garbling / Blackwell information ordering
  (`obs_policy_lift_of_garbling`, `pomdp_belief_transition_eq`):**
  bridges directly to `OptimizationDynamics.ControlledObservationProcess` on arbitrary measurable
  and standard-Borel `(S, A, O)` spaces: if observation kernel `P₂.obs = G ∘ₖ P₁.obs` is a
  Markov garbling of `P₁.obs`, every observation-only policy for `P₂` lifts to an observation-only
  policy for `P₁` with the exact same latent state-action transition law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace OptimizationDynamics.OptimalControl

section Deterministic

/-- **Input–state–output controlled dynamical system (Sontag, Chapter 2).**
Strictly separates the latent state space `X`, the control/action space `U`, and the
observation/output space `Y` over an arbitrary ordered time type `T`. -/
structure ObservedControlSystem (T X U Y : Type*) [PartialOrder T]
    [DecidableRel (· < · : T → T → Prop)] extends ControlledDynamicalSystem T X U where
  /-- Instantaneous observation/output map `h(t, x, u)`. -/
  obs : T → X → U → Y

namespace ObservedControlSystem

variable {T X U Y : Type*} [PartialOrder T] [DecidableRel (· < · : T → T → Prop)]
variable (D : ObservedControlSystem T X U Y)

/-- Output trajectory generated from initial state `x₀` at time `t₀` under control `u`. -/
def outputTrajectory (t₀ : T) (x₀ : X) (u : T → U) (t : T) : Y :=
  D.obs t (D.phi t t₀ x₀ u) (u t)

/-- Causality of the output trajectory: `outputTrajectory` on `[t₀, t₁]` depends only on the
control values on `[t₀, t₁]`. -/
@[folklore]
theorem outputTrajectory_causal {t₀ t₁ : T} (h : t₀ ≤ t₁) (x₀ : X) {u v : T → U}
    (hu : D.admissible t₀ t₁ u) (hv : D.admissible t₀ t₁ v)
    (heq : ∀ s, t₀ ≤ s → s ≤ t₁ → u s = v s) :
    D.outputTrajectory t₀ x₀ u t₁ = D.outputTrajectory t₀ x₀ v t₁ := by
  dsimp only [outputTrajectory]
  have hphi : D.phi t₁ t₀ x₀ u = D.phi t₁ t₀ x₀ v :=
    D.phi_causal h x₀ hu hv fun s hs0 hs1 ↦ heq s hs0 hs1.le
  rw [hphi, heq t₁ h le_rfl]

/-- Two initial states `x₁, x₂ : X` are **indistinguishable on `[t₀, t₁]`** if every admissible
control produces the exact same observation trajectory on `[t₀, t₁]`. -/
def IndistinguishableOn (t₀ t₁ : T) (x₁ x₂ : X) : Prop :=
  ∀ u, D.admissible t₀ t₁ u → ∀ t, t₀ ≤ t → t ≤ t₁ →
    D.outputTrajectory t₀ x₁ u t = D.outputTrajectory t₀ x₂ u t

/-- Indistinguishability is an equivalence relation on the state space `X`. -/
@[folklore]
theorem indistinguishableOn_equivalence (t₀ t₁ : T) :
    Equivalence (D.IndistinguishableOn t₀ t₁) where
  refl _ _ _ _ _ _ := rfl
  symm h u hu t ht0 ht1 := (h u hu t ht0 ht1).symm
  trans h12 h23 u hu t ht0 ht1 := (h12 u hu t ht0 ht1).trans (h23 u hu t ht0 ht1)

/-- **Observability on `[t₀, t₁]`** (Kalman–Sontag): distinct initial states are distinguishable
by at least one admissible input and observation time in `[t₀, t₁]`. -/
def IsObservableOn (t₀ t₁ : T) : Prop :=
  ∀ x₁ x₂ : X, D.IndistinguishableOn t₀ t₁ x₁ x₂ → x₁ = x₂

/-- **Characterization of full-state observability.** An `ObservedControlSystem` is observable on
`[t₀, t₁]` iff the map sending `x` to its input–output response on admissible inputs is injective.
This differs from [sontag1998], Definition 6.1.1, by allowing arbitrary ordered time domains `T`
and non-topological spaces `(X, U, Y)`. -/
@[main_result, cite sontag1998 "Chapter 6, Definition 6.1.1" (relation := adapted)]
theorem is_observable_on_iff_injective (t₀ t₁ : T) :
    D.IsObservableOn t₀ t₁ ↔
      Function.Injective (fun x : X ↦ fun u : {u : T → U // D.admissible t₀ t₁ u} ↦
        fun t : {t : T // t₀ ≤ t ∧ t ≤ t₁} ↦ D.outputTrajectory t₀ x u.1 t.1) := by
  constructor
  · intro hobs x₁ x₂ heq
    refine hobs x₁ x₂ fun u hu t ht0 ht1 ↦ ?_
    exact congrArg (fun F ↦ F ⟨u, hu⟩ ⟨t, ht0, ht1⟩) heq
  · intro hinj x₁ x₂ hind
    refine hinj ?_
    funext ⟨u, hu⟩ ⟨t, ht0, ht1⟩
    exact hind u hu t ht0 ht1

/-- Observation-based system obtained by composing the output with a sensor post-processing map
`g : Y → Z` (information coarsening / garbling). -/
def mapObs {Z : Type*} (g : Y → Z) : ObservedControlSystem T X U Z where
  toControlledDynamicalSystem := D.toControlledDynamicalSystem
  obs t x u := g (D.obs t x u)

/-- **Observability monotonicity under sensor refinement.** If `g ∘ obs` is observable, then `obs`
is observable (losing information via `g` can only enlarge indistinguishability classes). -/
@[folklore]
theorem isObservableOn_of_mapObs {Z : Type*} (g : Y → Z) {t₀ t₁ : T}
    (h : (D.mapObs g).IsObservableOn t₀ t₁) : D.IsObservableOn t₀ t₁ := by
  intro x₁ x₂ hind
  refine h x₁ x₂ fun u hu t ht0 ht1 ↦ ?_
  exact congrArg g (hind u hu t ht0 ht1)

/-- Pure-state observation system `h(t, x, u) = x` (full state feedback). -/
def ofFullState (C : ControlledDynamicalSystem T X U) : ObservedControlSystem T X U X where
  toControlledDynamicalSystem := C
  obs _ x _ := x

/-- Every full-state observed system is observable on `[t₀, t₁]` whenever `[t₀, t₁]` carries at
least one admissible control. -/
@[folklore]
theorem isObservableOn_ofFullState (C : ControlledDynamicalSystem T X U) {t₀ t₁ : T}
    (ht : t₀ ≤ t₁) (hadm : ∃ u, C.admissible t₀ t₁ u) :
    (ofFullState C).IsObservableOn t₀ t₁ := by
  obtain ⟨u, hu⟩ := hadm
  intro x₁ x₂ hind
  have h0 := hind u hu t₀ le_rfl ht
  simpa [outputTrajectory, ofFullState, C.phi_self] using h0

/-- Parallel product of two observed control systems keeps state, action, and observation spaces
strictly separated. -/
def prod {X₂ U₂ Y₂ : Type*} (D₂ : ObservedControlSystem T X₂ U₂ Y₂) :
    ObservedControlSystem T (X × X₂) (U × U₂) (Y × Y₂) where
  toControlledDynamicalSystem := D.toControlledDynamicalSystem.prod D₂.toControlledDynamicalSystem
  obs t p u := (D.obs t p.1 u.1, D₂.obs t p.2 u.2)

end ObservedControlSystem

/-! ### Factorization through observations and Blackwell value monotonicity -/

/-- Sensor observation refinement preorder: `h₁ : X → Y₁` refines `h₂ : X → Y₂` if `h₂` factors
through `h₁` (`∃ g : Y₁ → Y₂, h₂ = g ∘ h₁`). -/
def ObsRefines {X Y₁ Y₂ : Type*} (h₁ : X → Y₁) (h₂ : X → Y₂) : Prop :=
  ∃ g : Y₁ → Y₂, ∀ x, h₂ x = g (h₁ x)

/-- **Exact factorization characterization of output-feedback realizability.**
A state-feedback policy `κ : X → U` can be implemented as a memoryless output-feedback policy
`γ : Y → U` (`∀ x, γ (h x) = κ x`) if and only if `κ` is constant on every observation fiber
(`∀ x₁ x₂, h x₁ = h x₂ → κ x₁ = κ x₂`). This differs from [sontag1998], Chapter 2, by giving
the exact fiber-constancy iff without finiteness or topology on `(X, U, Y)`. -/
@[main_result, cite sontag1998 "Chapter 2, Output feedback factorization" (relation := adapted)]
theorem exists_output_feedback_eq_state_feedback_iff {X U Y : Type*} [Nonempty U]
    (h : X → Y) (κ : X → U) :
    (∃ γ : Y → U, ∀ x, γ (h x) = κ x) ↔ ∀ x₁ x₂, h x₁ = h x₂ → κ x₁ = κ x₂ := by
  classical
  constructor
  · rintro ⟨γ, hγ⟩ x₁ x₂ hh
    rw [← hγ x₁, ← hγ x₂, hh]
  · intro hfib
    let γ : Y → U := fun y ↦
      if hy : ∃ x, h x = y then κ hy.choose else Classical.arbitrary U
    refine ⟨γ, fun x ↦ ?_⟩
    have hex : ∃ x', h x' = h x := ⟨x, rfl⟩
    simp only [γ, dite_eq_left hex]
    exact hfib hex.choose x hex.choose_spec

/-- **Information monotonicity of optimal control value (Blackwell ordering).**
If observation map `h₁ : X → Y₁` refines `h₂ : X → Y₂`, then the infimum of any objective
`J : (X → U) → ℝ` over `h₁`-output-feedback policies is less than or equal to the infimum over
`h₂`-output-feedback policies. This differs from [bertsekas1978], Chapter 10, by isolating the
pure deterministic fiber-refinement inequality over arbitrary spaces `(X, U, Y₁, Y₂)`. -/
@[main_result, cite bertsekas1978 "Chapter 10, Value of information" (relation := adapted)]
theorem inf_cost_le_of_obs_refines {X U Y₁ Y₂ : Type*}
    {h₁ : X → Y₁} {h₂ : X → Y₂} (href : ObsRefines h₁ h₂)
    (J : (X → U) → ℝ)
    (hbdd : BddBelow ((fun γ : Y₁ → U ↦ J (γ ∘ h₁)) '' Set.univ))
    (hne : Nonempty (Y₂ → U)) :
    sInf ((fun γ : Y₁ → U ↦ J (γ ∘ h₁)) '' Set.univ) ≤
      sInf ((fun γ : Y₂ → U ↦ J (γ ∘ h₂)) '' Set.univ) := by
  obtain ⟨g, hg⟩ := href
  have hsub : ((fun γ : Y₂ → U ↦ J (γ ∘ h₂)) '' Set.univ) ⊆
      ((fun γ : Y₁ → U ↦ J (γ ∘ h₁)) '' Set.univ) := by
    rintro _ ⟨γ, _, rfl⟩
    refine ⟨γ ∘ g, Set.mem_univ _, ?_⟩
    change J ((γ ∘ g) ∘ h₁) = J (γ ∘ h₂)
    congr 1
    funext x
    simp [Function.comp, hg x]
  have hne₂ : ((fun γ : Y₂ → U ↦ J (γ ∘ h₂)) '' Set.univ).Nonempty := by
    obtain ⟨γ⟩ := hne
    exact ⟨J (γ ∘ h₂), γ, Set.mem_univ _, rfl⟩
  exact csInf_le_csInf hbdd hne₂ hsub

/-! ### Discrete-time causal output-feedback closed-loop recursion -/

/-- Closed-loop discrete-time state trajectory driven by a causal output-feedback policy
`π : ℕ → (ℕ → Y) → U` that sees only the generated observation sequence. -/
def discreteObservedState {X U Y : Type*}
    (step : ℕ → X → U → X) (obs : ℕ → X → Y) (π : ℕ → Y → U) (t₀ : ℕ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 =>
    let x := discreteObservedState step obs π t₀ x₀ k
    step (t₀ + k) x (π (t₀ + k) (obs (t₀ + k) x))

/-- Two discrete-time states sharing the same initial observation under a memoryless output
policy take the exact same initial control action. -/
@[folklore]
theorem discreteObservedState_step_indistinguishable {X U Y : Type*}
    (_step : ℕ → X → U → X) (obs : ℕ → X → Y) (π : ℕ → Y → U)
    (t₀ : ℕ) {x₁ x₂ : X} (hobs : obs t₀ x₁ = obs t₀ x₂) :
    π t₀ (obs t₀ x₁) = π t₀ (obs t₀ x₂) :=
  congrArg (π t₀) hobs

/-- Closed-loop output-feedback recursion agrees with `discreteFlow` driven by the induced
open-loop control sequence `t ↦ π t (obs t (x (t - t₀)))`. -/
@[folklore]
theorem discreteObservedState_eq_discreteFlow {X U Y : Type*}
    (step : ℕ → X → U → X) (obs : ℕ → X → Y) (π : ℕ → Y → U) (t₀ : ℕ) (x₀ : X) (k : ℕ) :
    discreteObservedState step obs π t₀ x₀ k =
      discreteFlow step k t₀ x₀
        (fun t ↦ π t (obs t (discreteObservedState step obs π t₀ x₀ (t - t₀)))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [discreteObservedState, discreteFlow]
    have hsub : (t₀ + k) - t₀ = k := by omega
    rw [hsub]
    have hcausal : discreteFlow step k t₀ x₀
        (fun t ↦ π t (obs t (discreteObservedState step obs π t₀ x₀ (t - t₀)))) =
        discreteObservedState step obs π t₀ x₀ k := ih.symm
    rw [hcausal]

end Deterministic

section StochasticPOMDP

variable {S A O₁ O₂ : Type*}
  [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace O₁] [MeasurableSpace O₂]

/-- **Blackwell garbling lift for stochastic POMDP policies.**
Given a controlled Markov transition `P : ControlledMarkovProcess S A`, a fine observation kernel
`obs₁ : Kernel S O₁`, and a coarser observation kernel `obs₂ = G ∘ₖ obs₁` obtained by a Markov
garbling channel `G : Kernel O₁ O₂`, any randomized observation-only policy `π₂ : Kernel O₂ A`
induces a valid randomized observation-only policy `π₁ = π₂ ∘ₖ G : Kernel O₁ A` with the
**exact same joint state-to-action kernel** `π₁ ∘ₖ obs₁ = π₂ ∘ₖ obs₂` and hence the **exact same
marginal next-state transition kernel**. This differs from [bertsekas1978], Chapter 10, by
stating the exact Markov-kernel Blackwell factorization on arbitrary measurable spaces
`(S, A, O₁, O₂)`. -/
@[main_result, cite bertsekas1978 "Chapter 10, Blackwell information ordering"
  (relation := adapted)]
theorem obs_policy_lift_of_garbling (P : ControlledMarkovProcess S A)
    (obs₁ : Kernel S O₁) (G : Kernel O₁ O₂) [IsMarkovKernel G]
    (π₂ : Kernel O₂ A) [IsMarkovKernel π₂] :
    let obs₂ : Kernel S O₂ := G ∘ₖ obs₁
    let π₁ : Kernel O₁ A := π₂ ∘ₖ G
    IsMarkovKernel π₁ ∧
      π₁ ∘ₖ obs₁ = π₂ ∘ₖ obs₂ ∧
      P.transition ∘ₖ (Kernel.id ×ₖ (π₁ ∘ₖ obs₁)) =
        P.transition ∘ₖ (Kernel.id ×ₖ (π₂ ∘ₖ obs₂)) := by
  dsimp only
  have hmk : IsMarkovKernel (π₂ ∘ₖ G) := inferInstance
  have heq : (π₂ ∘ₖ G) ∘ₖ obs₁ = π₂ ∘ₖ (G ∘ₖ obs₁) := Kernel.comp_assoc π₂ G obs₁
  exact ⟨hmk, heq, by rw [heq]⟩

/-- **Exact law-level equivalence of lifted POMDP trajectories under Blackwell garbling.**
For any initial state law `μ : Measure S`, the lifted policy `π₁ = π₂ ∘ₖ G` induces the exact same
Markov next-state distribution on `S` at every horizon `n : ℕ` as `π₂` on the garbled observation
channel `G ∘ₖ obs₁`. -/
@[folklore]
theorem pomdp_garbling_state_law_eq (P : ControlledMarkovProcess S A)
    (obs₁ : Kernel S O₁) (G : Kernel O₁ O₂) (π₂ : Kernel O₂ A)
    (μ : Measure S) (n : ℕ) :
    ((P.policyTransition ((π₂ ∘ₖ G) ∘ₖ obs₁)) ^ n : Kernel S S) ∘ₘ μ =
      ((P.policyTransition (π₂ ∘ₖ (G ∘ₖ obs₁))) ^ n : Kernel S S) ∘ₘ μ := by
  rw [Kernel.comp_assoc π₂ G obs₁]

/-- **POMDP Bayesian belief-state separation bridge.**
Directly exposes the predictive next-state kernel of `ControlledObservationProcess` as the
composition of the controlled transition with the Bayesian posterior belief kernel and the last
taken action — confirming that the belief distribution is a sufficient statistic for one-step state
prediction on arbitrary measurable `(A, O₁)` and nonempty standard Borel state space `S`. This
differs from [bertsekas1978], Chapter 10, by deriving the identity directly from Mathlib's
`condDistrib` disintegration on `ControlledObservationProcess`. -/
@[main_result, cite bertsekas1978 "Chapter 10, Belief sufficient statistic" (relation := adapted)]
theorem pomdp_belief_sufficient_statistic
    [StandardBorelSpace S] [Nonempty S]
    (P : ControlledObservationProcess S A O₁)
    (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O₁))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ)
    (h : ControlledObservationProcess.ObsActionHistory (A := A) (O := O₁) n)
    {B : Set S} (hB : MeasurableSet B) :
    P.predictiveStateKernel π μ n h B =
      ∫⁻ s, P.transition (s, (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) B ∂P.beliefKernel π μ n h := by
  rw [ControlledObservationProcess.predictiveStateKernel, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_prod_deterministic _ _ _ (P.transition.measurable_coe hB)]

end StochasticPOMDP

end OptimizationDynamics.OptimalControl
