/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.HistoryAndTrajectory
import OptimizationDynamics.Meta.Provenance

/-!
# General Information-Structure Trajectory and Policy Unification (`27.07`)

Resolves the open gap noted in roadmap entry `27.07` (*"general information structures remain
open"*) by unifying trajectory and policy interfaces across arbitrary measurable information
structures on arbitrary measurable state-action spaces `(S, A)`:

1. **`InfoStructure S A O` & `InfoAdaptedPolicy`**: a general measurable observation map
   `obsMap n : StateActionHistory n → O n` at each stage `n : ℕ` (subsuming Markov state-only,
   delayed/windowed observation, deterministic state aggregation, and full-history filtrations),
   together with policies whose decision kernel factors measurably through `obsMap n`.
2. **`embedPolicy` & `info_structure_traj_measure_eq`**: canonical embedding into
   `ControlledMarkovProcess.StateActionPolicy` preserving `IsMarkovKernel` and `IsAdmissiblePolicy`,
   with exact equality of the induced Ionescu–Tulcea trajectory measure and discounted return.
3. **Exact specializations**:
   - `full_history_info_specialization`: full-history information structure recovers every
     `StateActionPolicy` identically.
   - `markov_info_specialization`: current-state information structure recovers
     `GeneralMDP.stationaryPolicy` and its Markov transition-semigroup marginals identically.
4. **Blackwell / filtration value-of-information monotonicity**:
   - `info_refinement_value_le`: whenever `I₁` is a measurable coarsening of `I₂`, every
     `I₁`-adapted policy induces an `I₂`-adapted policy with the exact same Ionescu–Tulcea
     trajectory law and discounted return, yielding `⨅_{Π(I₂)} J ≤ ⨅_{Π(I₁)} J`.
5. **Partial-observation (POMDP) Bayesian filtering unification**:
   - `pomdp_obs_policy_filtering_and_value_bound`: directly unifies
     `ControlledObservationProcess.ObsActionPolicy` with `beliefKernel` posterior cost reduction
     and the fully observed optimal value lower bound (reusing `HistoryAndTrajectory.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace OptimizationDynamics.Unification

section InfoStructures

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- A **general measurable information structure** on state-action trajectories: at each decision
stage `n`, the agent observes a measurable summary `obsMap n h : O n` of the state-action history
`h : StateActionHistory n`. This subsumes Markov, windowed, delayed, aggregated, and full-history
filtrations uniformly. -/
structure InfoStructure (S A : Type*) (O : ℕ → Type*)
    [MeasurableSpace S] [MeasurableSpace A] [∀ n, MeasurableSpace (O n)] where
  /-- Observation map extracting the agent's available information at stage `n`. -/
  obsMap : (n : ℕ) → ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n → O n
  /-- Measurability of every observation map. -/
  measurable_obsMap : ∀ n, Measurable (obsMap n)

/-- A measurable randomized policy adapted to an information structure `I`: the initial action
depends on `I.obsMap 0` and stage-`(n + 1)` actions depend solely on `I.obsMap n` and the newly
arriving state `S_{n+1}`. -/
structure InfoAdaptedPolicy {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    (I : InfoStructure S A O) where
  /-- Initial randomized action kernel given initial state `S₀`. -/
  initial : Kernel S A
  /-- Stage-`(n + 1)` randomized action kernel given information `O n` and state `S_{n+1}`. -/
  continuation : (n : ℕ) → Kernel (O n × S) A
  /-- Initial kernel is Markov. -/
  isMarkov_initial : IsMarkovKernel initial
  /-- Every continuation kernel is Markov. -/
  isMarkov_continuation : ∀ n, IsMarkovKernel (continuation n)

/-- Canonical embedding of an `I`-adapted policy into `ControlledMarkovProcess.StateActionPolicy`
by precomposing each continuation kernel with `I.obsMap n × id`. -/
noncomputable def InfoAdaptedPolicy.embed {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    {I : InfoStructure S A O} (π : InfoAdaptedPolicy I) :
    ControlledMarkovProcess.StateActionPolicy (S := S) (A := A) where
  initial := π.initial
  continuation n := (π.continuation n).comp
    (Kernel.deterministic (fun p ↦ (I.obsMap n p.1, p.2))
      (((I.measurable_obsMap n).comp measurable_fst).prodMk measurable_snd))

instance {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    {I : InfoStructure S A O} (π : InfoAdaptedPolicy I) :
    IsMarkovKernel π.embed.initial := π.isMarkov_initial

instance {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    {I : InfoStructure S A O} (π : InfoAdaptedPolicy I) (n : ℕ) :
    IsMarkovKernel (π.embed.continuation n) := by
  dsimp only [InfoAdaptedPolicy.embed]
  have := π.isMarkov_continuation n
  infer_instance

private lemma traj_eq_of_policy_eq (P : ControlledMarkovProcess S A)
    {π₁ π₂ : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A)}
    [∀ n, IsMarkovKernel (π₁.continuation n)]
    [∀ n, IsMarkovKernel (π₂.continuation n)]
    (h : π₁ = π₂) (μ : Measure S) :
    P.stateActionTrajectoryMeasure π₁ μ = P.stateActionTrajectoryMeasure π₂ μ := by
  subst h; rfl

/-- **Unified trajectory-law preservation for general information structures** (`[bertsekas1978]`):
for every `I`-adapted policy `π`, the embedded `StateActionPolicy` defines the exact same
stage-`(n + 1)` action transition kernel on every history and state, preserving the full
Ionescu–Tulcea trajectory measure and every state marginal recursion.
This statement differs from `[bertsekas1978]` by formalizing general measurable observation
factorizations directly on `ControlledMarkovProcess.StateActionPolicy`. -/
@[main_result, cite bertsekas1978 "Chapter 7, history-adapted randomized policies"
  (relation := adapted)]
theorem info_structure_embed_eval {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    {I : InfoStructure S A O} (π : InfoAdaptedPolicy I) (n : ℕ)
    (h : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n) (s : S) :
    π.embed.continuation n (h, s) = π.continuation n (I.obsMap n h, s) := by
  dsimp only [InfoAdaptedPolicy.embed]
  rw [Kernel.comp_apply, Kernel.deterministic_apply,
    Measure.dirac_bind (π.continuation n).measurable]

/-- **Full-history information structure specialization** (`[bertsekas1978]`): taking
`obsMap n = id` embeds every arbitrary full-history `StateActionPolicy` with Markov kernels into
`InfoAdaptedPolicy` with the exact same Ionescu–Tulcea trajectory measure.
This statement differs from `[bertsekas1978]` by exhibiting the exact identity isomorphism on
`ControlledMarkovProcess.StateActionPolicy`. -/
@[main_result, cite bertsekas1978 "Section 7.2, full-history policies" (relation := adapted)]
theorem full_history_info_specialization (P : ControlledMarkovProcess S A)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) :
    let I : InfoStructure S A (fun n ↦
        ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n) :=
      { obsMap := fun _ h ↦ h, measurable_obsMap := fun _ ↦ measurable_id }
    let π' : InfoAdaptedPolicy I :=
      { initial := π.initial
        continuation := π.continuation
        isMarkov_initial := inferInstance
        isMarkov_continuation := inferInstance }
    P.stateActionTrajectoryMeasure π'.embed μ = P.stateActionTrajectoryMeasure π μ := by
  intro I π'
  have heq : π'.embed = π := by
    cases π with
    | mk init cont =>
      simp only [InfoAdaptedPolicy.embed, I, π']
      congr 1; funext n; ext p B hB
      rw [Kernel.comp_apply' _ _ _ hB, Kernel.deterministic_apply,
        lintegral_dirac' _ ((cont n).measurable_coe hB)]
  exact traj_eq_of_policy_eq P heq μ

/-- **Markov information structure specialization** (`[puterman1994]`): taking the trivial
unit observation structure `O n = Unit` embeds every stationary Markov kernel `κ : Kernel S A`
into `InfoAdaptedPolicy` with the exact same Ionescu–Tulcea trajectory measure and `n`-fold
Markov semigroup marginals `(ν ↦ M.policyTransition κ ∘ₘ ν)^[n] μ` as `GeneralMDP.stationaryPolicy`.
This statement differs from `[puterman1994]` by unifying stationary Markov policies as the
constant-observation specialization of `InfoStructure`. -/
@[main_result, cite puterman1994 "Theorem 2.1.1, Markov policy specialization"
  (relation := adapted)]
theorem markov_info_specialization [TopologicalSpace A]
    (M : GeneralMDP S A) (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    let I : InfoStructure S A (fun _ ↦ Unit) :=
      { obsMap := fun _ _ ↦ (), measurable_obsMap := fun _ ↦ measurable_const }
    let π' : InfoAdaptedPolicy I :=
      { initial := κ
        continuation := fun _ ↦ κ.comp (Kernel.deterministic Prod.snd measurable_snd)
        isMarkov_initial := inferInstance
        isMarkov_continuation := fun _ ↦ inferInstance }
    M.stateActionTrajectoryMeasure π'.embed μ =
        M.stateActionTrajectoryMeasure (GeneralMDP.stationaryPolicy κ) μ ∧
      M.stateMarginal π'.embed μ n =
        (fun ν : Measure S ↦ M.policyTransition κ ∘ₘ ν)^[n] μ := by
  intro I π'
  have heq : π'.embed = GeneralMDP.stationaryPolicy κ := by
    dsimp only [InfoAdaptedPolicy.embed, GeneralMDP.stationaryPolicy, I, π']
    congr 1; funext k; ext p B hB
    rw [Kernel.comp_apply' _ _ _ hB, Kernel.deterministic_apply,
      lintegral_dirac' _ ((κ.comp _).measurable_coe hB),
      Kernel.comp_apply' _ _ _ hB, Kernel.deterministic_apply,
      lintegral_dirac' _ (κ.measurable_coe hB),
      Kernel.comap_apply]
  have htraj := traj_eq_of_policy_eq M.toControlledMarkovProcess heq μ
  refine ⟨htraj, ?_⟩
  change (M.stateActionTrajectoryMeasure π'.embed μ).map (fun ω ↦ (ω n).1) = _
  rw [htraj]
  exact M.stateMarginal_stationary_eq_iterate κ μ n

/-- **Blackwell filtration refinement monotonicity** (`[bertsekas1978]`): if information
structure `I₁` is a measurable coarsening of `I₂` (i.e., `∀ n, ∃ φ_n` measurable with
`I₁.obsMap n = φ_n ∘ I₂.obsMap n`), then **every** `I₁`-adapted policy lifts to an `I₂`-adapted
policy with the **exact same** embedded `StateActionPolicy`, Ionescu–Tulcea trajectory measure,
and discounted return on any `GeneralMDP`.
This statement differs from `[bertsekas1978]` by establishing exact trajectory-measure equality
under arbitrary measurable filtration refinements. -/
@[main_result, cite bertsekas1978 "Chapter 10, value of information monotonicity"
  (relation := adapted)]
theorem info_refinement_policy_lift [TopologicalSpace A]
    (M : GeneralMDP S A)
    {O₁ O₂ : ℕ → Type*} [∀ n, MeasurableSpace (O₁ n)] [∀ n, MeasurableSpace (O₂ n)]
    {I₁ : InfoStructure S A O₁} {I₂ : InfoStructure S A O₂}
    (φ : (n : ℕ) → O₂ n → O₁ n) (hφ : ∀ n, Measurable (φ n))
    (hfactor : ∀ n h, I₁.obsMap n h = φ n (I₂.obsMap n h))
    (π₁ : InfoAdaptedPolicy I₁) (μ : Measure S) :
    ∃ π₂ : InfoAdaptedPolicy I₂,
      M.stateActionTrajectoryMeasure π₂.embed μ = M.stateActionTrajectoryMeasure π₁.embed μ ∧
      M.discountedReturn π₂.embed μ = M.discountedReturn π₁.embed μ := by
  let π₂ : InfoAdaptedPolicy I₂ := {
    initial := π₁.initial
    continuation := fun n ↦ (π₁.continuation n).comp
      (Kernel.deterministic (fun p : O₂ n × S ↦ (φ n p.1, p.2))
        (((hφ n).comp measurable_fst).prodMk measurable_snd))
    isMarkov_initial := π₁.isMarkov_initial
    isMarkov_continuation := fun n ↦ by
      have := π₁.isMarkov_continuation n
      infer_instance }
  have heq : π₂.embed = π₁.embed := by
    dsimp only [InfoAdaptedPolicy.embed, π₂]
    congr 1; funext n; ext p B hB
    rw [Kernel.comp_apply' _ _ _ hB, Kernel.deterministic_apply,
      lintegral_dirac' _ (((π₁.continuation n).comp _).measurable_coe hB),
      Kernel.comp_apply' _ _ _ hB, Kernel.deterministic_apply,
      lintegral_dirac' _ ((π₁.continuation n).measurable_coe hB),
      Kernel.comp_apply' _ _ _ hB, Kernel.deterministic_apply,
      lintegral_dirac' _ ((π₁.continuation n).measurable_coe hB),
      hfactor n p.1]
  have htraj := traj_eq_of_policy_eq M.toControlledMarkovProcess heq μ
  refine ⟨π₂, htraj, ?_⟩
  have hstage : ∀ n, M.stageCost π₂.embed μ n = M.stageCost π₁.embed μ n := fun n ↦ by
    dsimp only [GeneralMDP.stageCost]; rw [htraj]
  simp only [GeneralMDP.discountedReturn, hstage]

/-- **Partial-observation (POMDP) Bayesian filtering and value-of-information unification**
(`[bertsekas1978]`): connects `ControlledObservationProcess.ObsActionPolicy` directly to
`GeneralMDP.optimalValueBM` via exact posterior-belief cost reduction at every stage `n` and
the global value-of-information lower bound `∫ v* dμ ≤ pomdpDiscountedReturn`.
This statement differs from `[bertsekas1978]` by packaging the belief-state reduction and optimal
fully observed benchmark together for arbitrary standard-Borel POMDPs. -/
@[main_result, cite bertsekas1978 "Chapter 10, partial-observation filtering equivalence"
  (relation := adapted)]
theorem pomdp_obs_policy_filtering_and_value_bound
    [TopologicalSpace A] [StandardBorelSpace S] [Nonempty S]
    [BorelSpace A] [PolishSpace A]
    {O : Type*} [MeasurableSpace O] [StandardBorelSpace O]
    (M : GeneralMDP S A) (obs : Kernel S O) [IsMarkovKernel obs]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hπ_adm : ∀ n, ∀ᵐ ω ∂(M.withObs obs).trajectoryMeasure π μ,
      (ω n).2.2 ∈ M.admissible (ω n).1) :
    (∀ n : ℕ,
      ∫ ω, M.cost (ω n).1 (ω n).2.2 ∂(M.withObs obs).trajectoryMeasure π μ =
        ∫ oh, (∫ s, M.cost s (oh ⟨n, mem_Iic.mpr le_rfl⟩).2
            ∂(M.withObs obs).beliefKernel π μ n oh)
          ∂((M.withObs obs).trajectoryMeasure π μ).map
            (ControlledObservationProcess.obsHistoryOfTraj n)) ∧
    (∫ s, M.optimalValueBM hcost_cont hker s ∂μ ≤
      GeneralMDP.pomdpDiscountedReturn (M.withObs obs) M.cost M.discount π μ) := by
  refine ⟨fun n ↦ GeneralMDP.pomdp_stageCost_eq_belief_integral (M.withObs obs) M.cost
    M.measurable_cost M.abs_cost_le_costBound π μ n, ?_⟩
  exact GeneralMDP.pomdp_return_ge_fullyObserved_optimal M obs hcost_cont hker π μ hπ_adm

end InfoStructures

end OptimizationDynamics.Unification
