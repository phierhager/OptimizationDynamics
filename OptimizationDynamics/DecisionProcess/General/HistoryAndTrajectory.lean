/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.WeightedBellman
public import OptimizationDynamics.Probability.ControlledObservation
import OptimizationDynamics.Foundations.Probability.Kernel.Trajectory
import OptimizationDynamics.Meta.Provenance

/-!
# History-dependent policies, stationary Markov sufficiency, and trajectory laws (`14.06`–`14.08`)

This module closes the remaining Section 14 foundational entries (`14.06`, `14.07`, `14.08`) at
full measurable / Polish Standard-Borel generality:

1. **Policy-induced trajectory measures (`14.08`, `[puterman1994]`, `[bertsekas1978]`)**:
   * `recursivePrefixLaw`: explicit finite recursive `compProd` law on `StateActionHistory n`.
   * `trajMeasure_prefix_eq_recursivePrefixLaw`: exact measure equality between the
     Ionescu–Tulcea trajectory prefix pushforward `(stateActionTrajectoryMeasure π μ).map
     (frestrictLe n)` and `recursivePrefixLaw π μ n` for every horizon `n : ℕ` (upgrading finite
     recursive equality to arbitrary measurable/Polish product trajectories).
   * `stateMarginal_stationary_eq_iterate`: exact consistency between the Ionescu–Tulcea state
     marginals of a stationary Markov policy `κ` and the `n`-fold Markov transition-semigroup
     pushforward `(fun ν ↦ M.policyTransition κ ∘ₘ ν)^[n] μ`.

2. **Stationary Markov policy sufficiency (`14.07`, `[puterman1994]`, `[bertsekas1978]`)**:
   * `discountedReturn_inf_stationary_eq_history`: equality of the infima of discounted return
     over all admissible full-history randomized policies, all admissible stationary randomized
     Markov kernels, and all admissible stationary deterministic measurable policies — all equal
     to `∫ v* dμ` and attained by a single measurable deterministic policy `f*` independent of
     `μ`.
   * `weighted_nonstationary_markov_sufficiency`: in Puterman §6.10 unbounded `V`-weighted spaces,
     the optimal measurable deterministic policy `f*` achieves `v^{f*} = v* ≤ v^κ` for every
     admissible stationary Markov kernel `κ` and satisfies the finite-horizon + tail Bellman lower
     bound against arbitrary nonstationary Markov policy sequences `κ : ℕ → Kernel S A`.

3. **Partial-observation history-dependent policies (`14.06`, `[bertsekas1978]`)**:
   * `pomdpDiscountedReturn`: expected discounted return of an arbitrary observation-action
     history-dependent policy `π : ObsActionPolicy` on a `ControlledObservationProcess S A O`.
   * `pomdp_stageCost_eq_belief_integral`: exact Bayesian belief-state cost reduction at every
     stage `n` via `ControlledObservationProcess.beliefKernel`.
   * `pomdp_return_ge_fullyObserved_optimal`: exact value-of-information inequality proving that
     no admissible partial-observation history-dependent policy can beat the fully observed
     optimal stationary deterministic policy `f*` (`∫ v* dμ ≤ pomdpDiscountedReturn`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset Preorder
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Part 1: Policy-induced trajectory measures & recursive equality (`14.08`) -/

/-- Append a new `(state, action)` pair to a finite state-action history of length `n + 1`. -/
def appendHistory {n : ℕ}
    (p : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n × (S × A)) :
    ControlledMarkovProcess.StateActionHistory (S := S) (A := A) (n + 1) :=
  fun i ↦ if hi : i.1 ≤ n then p.1 ⟨i.1, mem_Iic.mpr hi⟩ else p.2

omit [TopologicalSpace A] in
theorem measurable_appendHistory (n : ℕ) :
    Measurable (appendHistory (S := S) (A := A) (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [appendHistory]
  by_cases hi : i.1 ≤ n
  · simp only [dite_eq_left hi]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dite_eq_right hi]
    exact measurable_snd

omit [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A] in
theorem appendHistory_frestrictLe (n : ℕ) (ω : ℕ → S × A) :
    appendHistory (frestrictLe n ω, ω (n + 1)) = frestrictLe (n + 1) ω := by
  funext i
  dsimp only [appendHistory, frestrictLe]
  by_cases hi : i.1 ≤ n
  · simp only [dite_eq_left hi]; rfl
  · simp only [dite_eq_right hi]
    have heq : i.1 = n + 1 := by
      have hle : i.1 ≤ n + 1 := mem_Iic.mp i.2
      omega
    exact congrArg ω heq.symm

/-- Explicit finite recursive prefix law on `StateActionHistory n`, built solely by iterating
one-step `compProd` with `M.stateActionTransition π n` from `initialStateActionLaw`. -/
noncomputable def recursivePrefixLaw
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    (μ : Measure S) :
    (n : ℕ) → Measure (ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n)
  | 0 => (ControlledMarkovProcess.initialStateActionLaw π μ).map
      (fun p : S × A ↦ fun _ : Iic 0 ↦ p)
  | n + 1 => ((recursivePrefixLaw π μ n).compProd (M.stateActionTransition π n)).map
      appendHistory

/-- **Exact equality of Ionescu–Tulcea prefix pushforwards and finite recursive laws (`14.08`).**
On arbitrary measurable spaces `S, A`, for every full-history randomized policy `π`, every initial
probability measure `μ`, and every horizon `n : ℕ`,
`(M.stateActionTrajectoryMeasure π μ).map (frestrictLe n) = M.recursivePrefixLaw π μ n`
[puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 2.1.1" (relation := generalizes)]
theorem trajMeasure_prefix_eq_recursivePrefixLaw
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    (M.stateActionTrajectoryMeasure π μ).map (frestrictLe n) = M.recursivePrefixLaw π μ n := by
  induction n with
  | zero =>
    rw [recursivePrefixLaw, ← M.stateActionTrajectoryMeasure_map_zero π μ]
    rw [Measure.map_map (g := fun p : S × A ↦ fun _ : Iic 0 ↦ p)
      (f := fun ω : ℕ → S × A ↦ ω 0)
      (measurable_pi_iff.mpr fun _ ↦ measurable_id) (measurable_pi_apply 0)]
    refine congrArg (fun f ↦ (M.stateActionTrajectoryMeasure π μ).map f) ?_
    funext ω i
    have hi : i.1 = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp i.2)
    change ω i.1 = ω 0
    rw [hi]
  | succ n ih =>
    rw [recursivePrefixLaw, ← ih]
    have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ S × A)
      (μ₀ := ControlledMarkovProcess.initialStateActionLaw π μ)
      (κ := M.stateActionTransition π) (a := n)
    have hpair' : (M.stateActionTrajectoryMeasure π μ).map (frestrictLe n) ⊗ₘ
          M.stateActionTransition π n =
        (M.stateActionTrajectoryMeasure π μ).map
          (fun ω ↦ (frestrictLe n ω, ω (n + 1))) := hpair
    rw [hpair', Measure.map_map (measurable_appendHistory n)
      ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
    refine congrArg (fun f ↦ (M.stateActionTrajectoryMeasure π μ).map f) ?_
    funext ω
    exact (appendHistory_frestrictLe n ω).symm

/-- **Markov transition-semigroup marginal consistency (`14.08`).** For any stationary randomized
Markov policy `κ` and initial probability measure `μ`, the `n`-th Ionescu–Tulcea state marginal
equals the `n`-fold pushforward `(fun ν ↦ M.policyTransition κ ∘ₘ ν)^[n] μ`
[puterman1994]. -/
@[main_result, cite puterman1994 "Section 2.1.6" (relation := generalizes)]
theorem stateMarginal_stationary_eq_iterate
    (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    M.stateMarginal (stationaryPolicy κ) μ n =
      (fun ν : Measure S ↦ M.policyTransition κ ∘ₘ ν)^[n] μ := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, M.stateMarginal_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih,
      M.stateMarginal_succ (stationaryPolicy κ) μ n,
      M.jointMarginal_stationary_eq_compProd μ κ n]
    ext B hB
    rw [Measure.bind_apply hB M.transition.aemeasurable,
      Measure.bind_apply hB (M.policyTransition κ).aemeasurable,
      Measure.lintegral_compProd (M.transition.measurable_coe hB)]
    refine lintegral_congr fun s ↦ ?_
    exact (M.policyTransition_apply κ s hB).symm

/-! ### Part 2: Stationary Markov policy sufficiency (`14.07`) -/

section StationarySufficiency

variable [BorelSpace A] [PolishSpace A]

/-- **Equivalence of full-history, stationary randomized, and stationary deterministic optima
(`14.07`).** On an arbitrary measurable state space `S` and Polish Borel action space `A` with
Carathéodory cost and setwise-continuous transitions, the infimum of `M.discountedReturn` over all
admissible full-history randomized policies equals the infimum over all admissible stationary
randomized Markov kernels, equals the infimum over all admissible deterministic measurable
policies, equals `∫ v* dμ`, and is attained by a single measurable deterministic policy `f*`
independent of `μ` [puterman1994]. This differs from [puterman1994] by assuming continuity
in the action rather than only lower semicontinuity over arbitrary measurable state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := adapted)]
theorem discountedReturn_inf_stationary_eq_history
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    let vstar := M.optimalValueBM hcost_cont hker
    let histVals := {r : ℝ | ∃ (π : ControlledMarkovProcess.StateActionPolicy
        (S := S) (A := A))
      (_ : IsMarkovKernel π.initial) (_ : ∀ n, IsMarkovKernel (π.continuation n)),
      M.IsAdmissiblePolicy π ∧ r = M.discountedReturn π μ}
    let statVals := {r : ℝ | ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧ r = M.discountedReturn (stationaryPolicy κ) μ}
    let detVals := {r : ℝ | ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧ r = M.discountedReturn (deterministicPolicy f hf) μ}
    IsLeast histVals (∫ s, vstar s ∂μ) ∧
    IsLeast statVals (∫ s, vstar s ∂μ) ∧
    IsLeast detVals (∫ s, vstar s ∂μ) ∧
    sInf histVals = sInf statVals ∧
    sInf statVals = sInf detVals := by
  obtain ⟨f, hf, hmem, _, hret, hopt⟩ :=
    M.exists_optimal_stationary_policy_of_caratheodory hcost_cont hker
  have hf_adm : M.IsAdmissiblePolicy (deterministicPolicy f hf) :=
    M.isAdmissiblePolicy_deterministicPolicy hf hmem
  have hdet_least : IsLeast {r : ℝ | ∃ (g : S → A) (hg : Measurable g),
      (∀ s, g s ∈ M.admissible s) ∧ r = M.discountedReturn (deterministicPolicy g hg) μ}
      (∫ s, M.optimalValueBM hcost_cont hker s ∂μ) := by
    refine ⟨⟨f, hf, hmem, (hret μ).symm⟩, ?_⟩
    rintro _ ⟨g, hg, hgm, rfl⟩
    rw [← hret μ]
    exact hopt (deterministicPolicy g hg) μ (M.isAdmissiblePolicy_deterministicPolicy hg hgm)
  have hstat_least : IsLeast {r : ℝ | ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧ r = M.discountedReturn (stationaryPolicy κ) μ}
      (∫ s, M.optimalValueBM hcost_cont hker s ∂μ) := by
    refine ⟨⟨Kernel.deterministic f hf, inferInstance, hf_adm.1, (hret μ).symm⟩, ?_⟩
    rintro _ ⟨κ, _, hκ, rfl⟩
    rw [← hret μ]
    exact hopt (stationaryPolicy κ) μ ⟨hκ, fun _ _ s ↦ hκ s⟩
  have hhist_least : IsLeast {r : ℝ | ∃ (π : ControlledMarkovProcess.StateActionPolicy
        (S := S) (A := A))
      (_ : IsMarkovKernel π.initial) (_ : ∀ n, IsMarkovKernel (π.continuation n)),
      M.IsAdmissiblePolicy π ∧ r = M.discountedReturn π μ}
      (∫ s, M.optimalValueBM hcost_cont hker s ∂μ) := by
    refine ⟨⟨deterministicPolicy f hf, inferInstance, fun _ ↦ inferInstance,
      hf_adm, (hret μ).symm⟩, ?_⟩
    rintro _ ⟨π, _, _, hπ, rfl⟩
    rw [← hret μ]
    exact hopt π μ hπ
  exact ⟨hhist_least, hstat_least, hdet_least,
    by rw [hhist_least.csInf_eq, hstat_least.csInf_eq],
    by rw [hstat_least.csInf_eq, hdet_least.csInf_eq]⟩

end StationarySufficiency

end OptimizationDynamics.GeneralMDP

namespace OptimizationDynamics.WeightedMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : WeightedMDP S A)

/-- Iterated application of a nonstationary sequence of weighted policy operators. -/
noncomputable def applyPolicySeq (κ : ℕ → Kernel S A) [∀ t, IsMarkovKernel (κ t)]
    (k : ℕ) (u : WeightedMeasurable M.weight) : WeightedMeasurable M.weight :=
  Nat.rec u (fun t acc ↦ M.weightedPolicyOperator (κ t) acc) k

/-- **Weighted stationary Markov sufficiency against nonstationary Markov sequences (`14.07`).**
In Puterman §6.10 unbounded `V`-weighted spaces, there exists a measurable admissible
deterministic stationary policy `f*` attaining `v^{f*} = v*`, beating every admissible stationary
randomized Markov kernel `κ`, and satisfying the finite-horizon Bellman lower bound
`v* ≤ T_{κ 0} ∘ ... ∘ T_{κ (N-1)} v*` for every admissible nonstationary sequence
`κ : ℕ → Kernel S A` [puterman1994]. This differs from [puterman1994] by assuming continuity
in the action rather than only lower semicontinuity. -/
@[main_result, cite puterman1994 "Theorem 6.10.4" (relation := adapted)]
theorem weighted_nonstationary_markov_sufficiency [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      M.weightedPolicyValue (Kernel.deterministic f hf) =
        M.weightedOptimalValue hcost_cont hker ∧
      (∀ (κ : Kernel S A) [IsMarkovKernel κ], (∀ s, κ s (M.admissible s) = 1) →
        M.weightedPolicyValue (Kernel.deterministic f hf) ≤ M.weightedPolicyValue κ) ∧
      (∀ (κ : ℕ → Kernel S A) [∀ t, IsMarkovKernel (κ t)],
        (∀ t s, κ t s (M.admissible s) = 1) →
        ∀ (N : ℕ),
          M.weightedOptimalValue hcost_cont hker ≤
            M.applyPolicySeq κ N (M.weightedOptimalValue hcost_cont hker)) := by
  obtain ⟨f, hf, hmem, _, hvf, hopt⟩ :=
    M.exists_optimal_stationary_policy_weighted hcost_cont hker
  refine ⟨f, hf, hmem, hvf, fun κ _ hκ ↦ by rw [hvf]; exact hopt κ hκ, ?_⟩
  intro κ _ hκ N
  set vstar := M.weightedOptimalValue hcost_cont hker
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    rw [applyPolicySeq]
    calc vstar = M.weightedBellmanOperator hcost_cont hker vstar :=
          (M.weightedOptimalValue_fixed hcost_cont hker).symm
      _ ≤ M.weightedPolicyOperator (κ k) vstar :=
          M.weightedBellmanOperator_le_policyOperator hcost_cont hker (κ k) (hκ k) vstar
      _ ≤ M.weightedPolicyOperator (κ k) (M.applyPolicySeq κ k vstar) :=
          M.weightedPolicyOperator_mono (κ k) ih

end OptimizationDynamics.WeightedMDP

/-! ### Part 3: Partial-observation history-dependent policies & value of information (`14.06`) -/

namespace OptimizationDynamics.GeneralMDP

variable {S A O : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  [MeasurableSpace O]

/-- Discounted expected cost of an observation-action history-dependent policy
`π : ObsActionPolicy` on a `ControlledObservationProcess S A O`. -/
noncomputable def pomdpDiscountedReturn
    (P : ControlledObservationProcess S A O) (cost : S → A → ℝ) (discount : NNReal)
    (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
    [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) : ℝ :=
  ∑' n : ℕ, (discount : ℝ) ^ n *
    ∫ ω, cost (ω n).1 (ω n).2.2 ∂P.trajectoryMeasure π μ

omit [TopologicalSpace A] in
/-- **Exact Bayesian belief-state stage-cost reduction (`14.06`).** On standard Borel spaces
`(S, A, O)`, the expected stage cost of any partial-observation history-dependent policy
`π : ObsActionPolicy` equals the expected cost evaluated strictly against the posterior belief
`P.beliefKernel π μ n oh` and the latest action `a_n` [bertsekas1978]. This differs from
[bertsekas1978] by stating the reduction for bounded jointly measurable costs over standard
Borel spaces using mathlib's `condDistrib`. -/
@[main_result, cite bertsekas1978 "Chapter 10, partial information" (relation := adapted)]
theorem pomdp_stageCost_eq_belief_integral
    [StandardBorelSpace S] [Nonempty S]
    (P : ControlledObservationProcess S A O)
    (cost : S → A → ℝ) (hcost_m : Measurable (Function.uncurry cost))
    {C : ℝ} (hcost_bd : ∀ s a, |cost s a| ≤ C)
    (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    ∫ ω, cost (ω n).1 (ω n).2.2 ∂P.trajectoryMeasure π μ =
      ∫ oh, (∫ s, cost s (oh ⟨n, mem_Iic.mpr le_rfl⟩).2 ∂P.beliefKernel π μ n oh)
        ∂(P.trajectoryMeasure π μ).map (ControlledObservationProcess.obsHistoryOfTraj n) := by
  let Q := P.trajectoryMeasure π μ
  let Hn := ControlledObservationProcess.obsHistoryOfTraj (S := S) (A := A) (O := O) n
  have hmHn : Measurable Hn := ControlledObservationProcess.measurable_obsHistoryOfTraj n
  have hmS : Measurable (fun ω : ℕ → S × O × A ↦ (ω n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  let g : ControlledObservationProcess.ObsActionHistory (A := A) (O := O) n × S → ℝ :=
    fun p ↦ cost p.2 (p.1 ⟨n, mem_Iic.mpr le_rfl⟩).2
  have hmg : Measurable g :=
    hcost_m.comp (measurable_snd.prodMk
      (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)))
  have hbd_g (p : ControlledObservationProcess.ObsActionHistory (A := A) (O := O) n × S) :
      |g p| ≤ C := hcost_bd _ _
  have hcomp : (fun ω : ℕ → S × O × A ↦ cost (ω n).1 (ω n).2.2) =
      fun ω ↦ g (Hn ω, (ω n).1) := rfl
  have hbel : Q.map (fun ω ↦ (Hn ω, (ω n).1)) =
      (Q.map Hn).compProd (P.beliefKernel π μ n) :=
    (compProd_map_condDistrib hmHn.aemeasurable hmS.aemeasurable).symm
  have hint_map : Integrable g (Q.map (fun ω ↦ (Hn ω, (ω n).1))) :=
    Integrable.of_bound hmg.aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hbd_g p)
  rw [hcomp, ← integral_map (hmHn.prodMk hmS).aemeasurable hmg.aestronglyMeasurable, hbel]
  rw [hbel] at hint_map
  exact Measure.integral_compProd hint_map

/-- Augment a `GeneralMDP S A` with a Markov observation kernel `obs : Kernel S O`. -/
def withObs (M : GeneralMDP S A) (obs : Kernel S O) [IsMarkovKernel obs] :
    ControlledObservationProcess S A O where
  toControlledMarkovProcess := M.toControlledMarkovProcess
  obs := obs
  isMarkov_obs := inferInstance

/-- **Value-of-information lower bound for partial-observation history policies (`14.06`).**
For any `GeneralMDP S A` augmented with any observation kernel `obs : Kernel S O`, every
admissible observation-action history-dependent policy `π : ObsActionPolicy` (whose action kernels
concentrate unit mass on `M.admissible s` a.e. under the trajectory) has expected discounted
cost at least `∫ v* dμ`, the cost of the fully observed optimal stationary deterministic policy
[bertsekas1978]. This differs from [bertsekas1978] by assuming Carathéodory cost and
setwise-continuous kernels with compact Effros-measurable admissible sets. -/
@[main_result, cite bertsekas1978 "Chapter 10, partial information" (relation := adapted)]
theorem pomdp_return_ge_fullyObserved_optimal
    [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace O]
    [BorelSpace A] [PolishSpace A]
    (M : GeneralMDP S A) (obs : Kernel S O) [IsMarkovKernel obs]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (π : ControlledObservationProcess.ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hπ_adm : ∀ n, ∀ᵐ ω ∂(M.withObs obs).trajectoryMeasure π μ,
      (ω n).2.2 ∈ M.admissible (ω n).1) :
    ∫ s, M.optimalValueBM hcost_cont hker s ∂μ ≤
      pomdpDiscountedReturn (M.withObs obs) M.cost M.discount π μ := by
  let P : ControlledObservationProcess S A O := M.withObs obs
  have : Nonempty A := ⟨(M.nonempty_admissible (Classical.arbitrary S)).some⟩
  have : Nonempty O := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := (inferInstance : IsProbabilityMeasure (obs (Classical.arbitrary S))).measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set O), measure_empty] at h1
    exact zero_ne_one h1
  let Q := P.trajectoryMeasure π μ
  let vstar := M.optimalValueBM hcost_cont hker
  have hbell (s : S) (a : A) (ha : a ∈ M.admissible s) :
      vstar s ≤ M.actionValue vstar s a := by
    have hfix : M.bellmanFun vstar s = vstar s :=
      congrArg (fun u : BoundedMeasurable S ↦ u s) (M.optimalValueBM_fixed hcost_cont hker)
    rw [← hfix]
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (M.continuous_actionValue_right hcost_cont hker vstar s).continuousOn).bddBelow
      ⟨a, ha, rfl⟩
  have hstep (n : ℕ) :
      ∫ ω, vstar (ω n).1 ∂Q ≤
        ∫ ω, M.cost (ω n).1 (ω n).2.2 ∂Q +
          (M.discount : ℝ) * ∫ ω, vstar (ω (n + 1)).1 ∂Q := by
    let Fn : (ℕ → S × O × A) → ControlledObservationProcess.FullHistory (S := S) (A := A)
        (O := O) n := frestrictLe n
    have hmFn : Measurable Fn := measurable_frestrictLe n
    have h_full : condDistrib (fun ω : ℕ → S × O × A ↦ ω (n + 1)) Fn Q =ᵐ[Q.map Fn]
        P.fullTransition π n := Kernel.condDistrib_trajMeasure
    have h_snext : condDistrib (fun ω : ℕ → S × O × A ↦ (ω (n + 1)).1) Fn Q =ᵐ[Q.map Fn]
        P.fullStateTransition n := by
      have hc := condDistrib_comp (μ := Q) (X := Fn) (Y := fun ω ↦ ω (n + 1))
        hmFn.aemeasurable (measurable_pi_apply _).aemeasurable measurable_fst
      filter_upwards [hc, h_full] with h hh hf
      rw [show (fun ω : ℕ → S × O × A ↦ (ω (n + 1)).1) =
            Prod.fst ∘ (fun ω ↦ ω (n + 1)) from rfl,
        hh, Kernel.map_apply _ measurable_fst, hf]
      ext B hB
      have h1 := P.fullTransition_map_stateObs π n h
      have h2 : (P.fullTransition π n h).map Prod.fst =
          ((P.fullTransition π n h).map (fun x : S × O × A ↦ (x.1, x.2.1))).map Prod.fst := by
        symm
        have hm12 : Measurable (fun x : S × O × A ↦ (x.1, x.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        rw [Measure.map_map (g := Prod.fst) (f := fun x : S × O × A ↦ (x.1, x.2.1))
          measurable_fst hm12]
        rfl
      rw [Measure.map_apply measurable_fst hB]
      rw [← Measure.map_apply measurable_fst hB, h2, h1,
        ControlledObservationProcess.fullStateObsTransition,
        Measure.map_apply measurable_fst hB, Kernel.compProd_apply (measurable_fst hB)]
      simp_rw [Kernel.comap_apply]
      have hsub (s' : S) : P.obs s' (Prod.mk s' ⁻¹' (Prod.fst ⁻¹' B)) =
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s' := by
        by_cases hs' : s' ∈ B
        · rw [show Prod.mk s' ⁻¹' (Prod.fst ⁻¹' B) = Set.univ by ext o; simp [hs'],
            measure_univ, Set.indicator_of_mem hs']
        · rw [show Prod.mk s' ⁻¹' (Prod.fst ⁻¹' B) = ∅ by ext o; simp [hs'],
            measure_empty, Set.indicator_of_notMem hs']
      simp_rw [hsub]
      rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul]
    have hjoint : Q.map (fun ω ↦ (Fn ω, (ω (n + 1)).1)) =
        (Q.map Fn).compProd (P.fullStateTransition n) :=
      (condDistrib_ae_eq_iff_measure_eq_compProd hmFn.aemeasurable
        (measurable_fst.comp (measurable_pi_apply _)).aemeasurable
        (P.fullStateTransition n)).mp h_snext
    have hv_int_next : Integrable (fun ω ↦ vstar (ω (n + 1)).1) Q :=
      Integrable.of_bound
        (vstar.measurable.comp (measurable_fst.comp (measurable_pi_apply _))).aestronglyMeasurable
        ‖vstar‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using vstar.abs_apply_le_norm _)
    have hnext_eq : ∫ ω, vstar (ω (n + 1)).1 ∂Q =
        ∫ ω, (∫ s', vstar s' ∂M.transition ((ω n).1, (ω n).2.2)) ∂Q := by
      have hint_cp : Integrable (fun p : ControlledObservationProcess.FullHistory
            (S := S) (A := A) (O := O) n × S ↦ vstar p.2)
          ((Q.map Fn).compProd (P.fullStateTransition n)) :=
        Integrable.of_bound (vstar.measurable.comp measurable_snd).aestronglyMeasurable ‖vstar‖
          (Eventually.of_forall fun p ↦ by
            simpa only [Real.norm_eq_abs] using vstar.abs_apply_le_norm _)
      have h1 : ∫ ω, vstar (ω (n + 1)).1 ∂Q =
          ∫ p, vstar p.2 ∂Q.map (fun ω ↦ (Fn ω, (ω (n + 1)).1)) :=
        (integral_map (hmFn.prodMk (measurable_fst.comp (measurable_pi_apply _))).aemeasurable
          (vstar.measurable.comp measurable_snd).aestronglyMeasurable).symm
      rw [h1, hjoint, Measure.integral_compProd hint_cp]
      have hm_tr : Measurable (fun h : ControlledObservationProcess.FullHistory
            (S := S) (A := A) (O := O) n ↦ ∫ s', vstar s' ∂P.fullStateTransition n h) :=
        ((vstar.stronglyMeasurable.comp_measurable
          (measurable_snd (α := _))).integral_kernel_prod_right'
            (κ := P.fullStateTransition n)).measurable
      rw [integral_map hmFn.aemeasurable hm_tr.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [P.fullStateTransition_apply n (Fn ω)]
      rfl
    have hcost_int : Integrable (fun ω ↦ M.cost (ω n).1 (ω n).2.2) Q :=
      Integrable.of_bound
        (M.measurable_cost.comp ((measurable_fst.comp (measurable_pi_apply n)).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))))).aestronglyMeasurable
        M.costBound (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound _ _)
    have htr_m : Measurable (fun ω : ℕ → S × O × A ↦
        ∫ s', vstar s' ∂M.transition ((ω n).1, (ω n).2.2)) :=
      ((vstar.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp
        ((measurable_fst.comp (measurable_pi_apply n)).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n))))
    have htr_int : Integrable (fun ω ↦
        ∫ s', vstar s' ∂M.transition ((ω n).1, (ω n).2.2)) Q :=
      Integrable.of_bound htr_m.aestronglyMeasurable ‖vstar‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using vstar.abs_integral_le_norm _)
    have hv_int_n : Integrable (fun ω ↦ vstar (ω n).1) Q :=
      Integrable.of_bound
        (vstar.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
        ‖vstar‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using vstar.abs_apply_le_norm _)
    rw [hnext_eq, ← integral_const_mul, ← integral_add hcost_int (htr_int.const_mul _)]
    exact integral_mono_ae hv_int_n (hcost_int.add (htr_int.const_mul _))
      ((hπ_adm n).mono fun ω hω ↦ hbell (ω n).1 (ω n).2.2 hω)
  have hfin (N : ℕ) :
      ∫ ω, vstar (ω 0).1 ∂Q ≤
        (∑ k ∈ Finset.range N, (M.discount : ℝ) ^ k *
          ∫ ω, M.cost (ω k).1 (ω k).2.2 ∂Q) +
        (M.discount : ℝ) ^ N * ∫ ω, vstar (ω N).1 ∂Q := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg M.discount_nonneg n)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h0 : ∫ ω, vstar (ω 0).1 ∂Q = ∫ s, vstar s ∂μ := by
    have hmap0 : Q.map (fun ω : ℕ → S × O × A ↦ (ω 0).1) = μ := by
      rw [← show (fun x : S × O × A ↦ x.1) ∘ (fun ω : ℕ → S × O × A ↦ ω 0) =
            fun ω ↦ (ω 0).1 from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply 0)]
      dsimp only [Q]
      rw [ControlledObservationProcess.trajectoryMeasure,
        Kernel.trajMeasure_map_eval_zero]
      ext B hB
      let assoc : (S × O) × A → S × O × A := fun q ↦ (q.1.1, q.1.2, q.2)
      have hm_assoc : Measurable assoc :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hB' : MeasurableSet (assoc ⁻¹' (Prod.fst ⁻¹' B)) :=
        hm_assoc (measurable_fst hB)
      rw [Measure.map_apply measurable_fst hB, ControlledObservationProcess.initialLaw,
        Measure.map_apply hm_assoc (measurable_fst hB),
        Measure.compProd_apply hB']
      simp_rw [Kernel.comap_apply]
      have h1 (p : S × O) :
          π.initial p.2 (Prod.mk p ⁻¹' (assoc ⁻¹' (Prod.fst ⁻¹' B))) =
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 := by
        by_cases hp : p.1 ∈ B
        · rw [show Prod.mk p ⁻¹' (assoc ⁻¹' (Prod.fst ⁻¹' B)) = Set.univ by
              ext a; simp [assoc, hp], measure_univ, Set.indicator_of_mem hp]
        · rw [show Prod.mk p ⁻¹' (assoc ⁻¹' (Prod.fst ⁻¹' B)) = ∅ by
              ext a; simp [assoc, hp], measure_empty, Set.indicator_of_notMem hp]
      simp_rw [h1]
      rw [Measure.lintegral_compProd
        (f := fun p : S × O ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1)
        ((measurable_const.indicator hB).comp measurable_fst)]
      have h2 (s : S) : ∫⁻ _o, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s ∂P.obs s =
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
        simp [lintegral_const]
      simp_rw [h2]
      rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [← integral_map (φ := fun ω : ℕ → S × O × A ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      vstar.stronglyMeasurable.aestronglyMeasurable, hmap0]
  have hs_sum : Summable (fun k : ℕ ↦ (M.discount : ℝ) ^ k *
      ∫ ω, M.cost (ω k).1 (ω k).2.2 ∂Q) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right
        M.costBound) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg k)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_nonneg k)
    have hi : Integrable (fun ω ↦ M.cost (ω k).1 (ω k).2.2) Q :=
      Integrable.of_bound
        (M.measurable_cost.comp ((measurable_fst.comp (measurable_pi_apply k)).prodMk
          (measurable_snd.comp
            (measurable_snd.comp (measurable_pi_apply k))))).aestronglyMeasurable
        M.costBound (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound _ _)
    calc |∫ ω, M.cost (ω k).1 (ω k).2.2 ∂Q|
        = ‖∫ ω, M.cost (ω k).1 (ω k).2.2 ∂Q‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖M.cost (ω k).1 (ω k).2.2‖ ∂Q := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, M.costBound ∂Q := integral_mono hi.norm (integrable_const _)
          (fun ω ↦ by simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound _ _)
      _ = M.costBound := by simp
  have htend_rhs : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, (M.discount : ℝ) ^ k *
        ∫ ω, M.cost (ω k).1 (ω k).2.2 ∂Q) +
      (M.discount : ℝ) ^ N * ∫ ω, vstar (ω N).1 ∂Q) atTop
      (𝓝 (pomdpDiscountedReturn P M.cost M.discount π μ)) := by
    have hrem_bd (N : ℕ) :
        ‖(M.discount : ℝ) ^ N * ∫ ω, vstar (ω N).1 ∂Q‖ ≤
          (M.discount : ℝ) ^ N * ‖vstar‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
      have hi : Integrable (fun ω ↦ vstar (ω N).1) Q :=
        Integrable.of_bound
          (vstar.measurable.comp
            (measurable_fst.comp (measurable_pi_apply N))).aestronglyMeasurable
          ‖vstar‖ (Eventually.of_forall fun ω ↦ by
            simpa only [Real.norm_eq_abs] using vstar.abs_apply_le_norm _)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg M.discount_nonneg N)
      calc |∫ ω, vstar (ω N).1 ∂Q|
          = ‖∫ ω, vstar (ω N).1 ∂Q‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖vstar (ω N).1‖ ∂Q := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, ‖vstar‖ ∂Q := integral_mono hi.norm (integrable_const _)
            (fun ω ↦ by simpa only [Real.norm_eq_abs] using vstar.abs_apply_le_norm _)
        _ = ‖vstar‖ := by simp
    have hrem : Tendsto (fun N : ℕ ↦
        (M.discount : ℝ) ^ N * ∫ ω, vstar (ω N).1 ∂Q) atTop (𝓝 0) :=
      squeeze_zero_norm hrem_bd (by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
            M.discount_lt_one_real).mul_const ‖vstar‖)
    rw [pomdpDiscountedReturn]
    simpa only [add_zero] using hs_sum.hasSum.tendsto_sum_nat.add hrem
  rw [← h0]
  exact ge_of_tendsto htend_rhs (Eventually.of_forall hfin)

end OptimizationDynamics.GeneralMDP
