/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledProcess
import OptimizationDynamics.Meta.Provenance

/-! # Partial-Observation Controlled Processes and Bayesian Filtering (`4.01`, `4.05`)

This module extends `ControlledMarkovProcess` to partially observed Markov decision processes
(POMDPs) on arbitrary measurable state, observation, and action spaces `(S, O, A)`:

* `ControlledObservationProcess S A O`: controlled transition kernel `transition : Kernel (S × A) S`
  together with a Markov observation kernel `obs : Kernel S O`.
* `ObsActionPolicy`: randomized policy depending solely on the observed history
  `(O₀, A₀, …, O_n)` (never on the latent state `S_n`).
* `trajectoryMeasure`: full latent-observed trajectory law on `ℕ → S × O × A` constructed by
  Mathlib's Ionescu–Tulcea theorem (`Kernel.trajMeasure`).
* `beliefKernel`: exact Bayesian posterior state law `condDistrib (S_n) (H_n) P_traj` given the
  observation-action history `H_n` on standard Borel spaces.
* `condDistrib_nextState_given_obsHistory`: exact partial-observation conditional state-transition
  identity averaging `P.transition (·, a_n)` against the posterior belief `beliefKernel n h`.
* `condDistrib_nextObs_given_obsHistory`: exact predictive observation law given `H_n`.
* `bayes_belief_update_disintegration` & `bayes_belief_update_density`: exact recursive Bayesian
  belief-update equation both in general standard-Borel disintegration form and in explicit
  Radon–Nikodym likelihood ratio form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace OptimizationDynamics

variable (S A O : Type*) [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace O]

/-- A partially observed controlled Markov process (POMDP): extends `ControlledMarkovProcess`
with a Markov observation kernel `obs : Kernel S O`. -/
structure ControlledObservationProcess extends ControlledMarkovProcess S A where
  /-- Conditional observation law given the latent state. -/
  obs : Kernel S O
  /-- The observation kernel has unit mass for every latent state. -/
  isMarkov_obs : IsMarkovKernel obs

namespace ControlledObservationProcess

variable {S A O} (P : ControlledObservationProcess S A O)

instance : IsMarkovKernel P.obs := P.isMarkov_obs

/-- Full latent-state, observation, and action history through time `n`. -/
abbrev FullHistory (n : ℕ) := Iic n → S × O × A

/-- Observed history of `(observation, action)` pairs through time `n`. -/
abbrev ObsActionHistory (n : ℕ) := Iic n → O × A

/-- Projection extracting the observed `(O, A)` history from a full `(S, O, A)` history. -/
def projObsHistory (n : ℕ) (h : FullHistory (S := S) (A := A) (O := O) n) :
    ObsActionHistory (A := A) (O := O) n :=
  fun i ↦ ((h i).2.1, (h i).2.2)

@[folklore]
lemma measurable_projObsHistory (n : ℕ) :
    Measurable (projObsHistory (S := S) (A := A) (O := O) n) :=
  measurable_pi_iff.mpr fun i ↦
    ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))))

/-- Projection extracting the observed history through time `n` from an infinite trajectory. -/
def obsHistoryOfTraj (n : ℕ) (ω : ℕ → S × O × A) :
    ObsActionHistory (A := A) (O := O) n :=
  projObsHistory n (frestrictLe n ω)

@[folklore]
lemma measurable_obsHistoryOfTraj (n : ℕ) :
    Measurable (obsHistoryOfTraj (S := S) (A := A) (O := O) n) :=
  (measurable_projObsHistory n).comp (measurable_frestrictLe n)

/-- A measurable randomized policy observing only past `(observation, action)` pairs and the
newly arriving observation (never the latent state). -/
structure ObsActionPolicy where
  /-- Initial action law given the initial observation. -/
  initial : Kernel O A
  /-- Action law at time `n + 1` given observed history through `n` and observation `O_{n+1}`. -/
  continuation : (n : ℕ) → Kernel (ObsActionHistory (A := A) (O := O) n × O) A

/-- Next-state law given the full latent-observed history through time `n`. -/
noncomputable def fullStateTransition (n : ℕ) :
    Kernel (FullHistory (S := S) (A := A) (O := O) n) S :=
  P.transition ∘ₖ Kernel.deterministic
    (fun h ↦ ((h ⟨n, mem_Iic.mpr le_rfl⟩).1, (h ⟨n, mem_Iic.mpr le_rfl⟩).2.2))
    (((measurable_fst.comp (measurable_pi_apply _)).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))))

instance (n : ℕ) : IsMarkovKernel (P.fullStateTransition n) := by
  unfold fullStateTransition; infer_instance

@[folklore]
theorem fullStateTransition_apply (n : ℕ) (h : FullHistory (S := S) (A := A) (O := O) n) :
    P.fullStateTransition n h =
      P.transition ((h ⟨n, mem_Iic.mpr le_rfl⟩).1, (h ⟨n, mem_Iic.mpr le_rfl⟩).2.2) := by
  rw [fullStateTransition, Kernel.comp_deterministic_eq_comap]; rfl

/-- Sample `(S_{n+1}, O_{n+1})` given the full history through time `n`. -/
noncomputable def fullStateObsTransition (n : ℕ) :
    Kernel (FullHistory (S := S) (A := A) (O := O) n) (S × O) :=
  (P.fullStateTransition n).compProd (P.obs.comap Prod.snd measurable_snd)

instance (n : ℕ) : IsMarkovKernel (P.fullStateObsTransition n) := by
  unfold fullStateObsTransition; infer_instance

/-- Sample `(S_{n+1}, O_{n+1}, A_{n+1})` given the full history through time `n` under an
observation-only policy `π`. -/
noncomputable def fullTransition (π : ObsActionPolicy (A := A) (O := O)) (n : ℕ) :
    Kernel (FullHistory (S := S) (A := A) (O := O) n) (S × O × A) :=
  ((P.fullStateObsTransition n).compProd
    ((π.continuation n).comap
      (fun p : FullHistory (S := S) (A := A) (O := O) n × (S × O) ↦
        (projObsHistory n p.1, p.2.2))
      (((measurable_projObsHistory n).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))).map
    (fun q : (S × O) × A ↦ (q.1.1, q.1.2, q.2))

instance (π : ObsActionPolicy (A := A) (O := O))
    [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
    IsMarkovKernel (P.fullTransition π n) := by
  unfold fullTransition
  have hm : Measurable (fun q : (S × O) × A ↦ (q.1.1, q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun h ↦ ?_⟩
  rw [Kernel.map_apply _ hm]
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Initial joint law of `(S₀, O₀, A₀)` given initial state law `μ` and policy `π`. -/
noncomputable def initialLaw (π : ObsActionPolicy (A := A) (O := O)) (μ : Measure S) :
    Measure (S × O × A) :=
  ((μ.compProd P.obs).compProd (π.initial.comap Prod.snd measurable_snd)).map
    (fun q : (S × O) × A ↦ (q.1.1, q.1.2, q.2))

instance (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (P.initialLaw π μ) := by
  unfold initialLaw
  have hm : Measurable (fun q : (S × O) × A ↦ (q.1.1, q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Infinite latent-observed trajectory measure on `ℕ → S × O × A` constructed by
Ionescu–Tulcea. -/
noncomputable def trajectoryMeasure (π : ObsActionPolicy (A := A) (O := O))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : Measure (ℕ → S × O × A) :=
  Kernel.trajMeasure (P.initialLaw π μ) (P.fullTransition π)

instance (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (P.trajectoryMeasure π μ) := by
  unfold trajectoryMeasure; infer_instance

/-- Marginalizing the next action from `P.fullTransition π n` recovers `fullStateObsTransition`. -/
@[folklore]
theorem fullTransition_map_stateObs (π : ObsActionPolicy (A := A) (O := O))
    [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ)
    (h : FullHistory (S := S) (A := A) (O := O) n) :
    (P.fullTransition π n h).map (fun x : S × O × A ↦ (x.1, x.2.1)) =
      P.fullStateObsTransition n h := by
  have hm1 : Measurable (fun q : (S × O) × A ↦ (q.1.1, q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable (fun x : S × O × A ↦ (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [fullTransition, Kernel.map_apply _ hm1, Measure.map_map hm2 hm1]
  have hcomp : ((fun x : S × O × A ↦ (x.1, x.2.1)) ∘
      fun q : (S × O) × A ↦ (q.1.1, q.1.2, q.2)) = Prod.fst := rfl
  rw [hcomp]
  let η : Kernel (FullHistory (S := S) (A := A) (O := O) n × (S × O)) A :=
    (π.continuation n).comap
      (fun p : FullHistory (S := S) (A := A) (O := O) n × (S × O) ↦
        (projObsHistory n p.1, p.2.2))
      (((measurable_projObsHistory n).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  exact congrArg (fun k ↦ k h) (Kernel.fst_compProd (P.fullStateObsTransition n) η)

section Filtering

variable [StandardBorelSpace S] [StandardBorelSpace O] [StandardBorelSpace A]
  [Nonempty S] [Nonempty O] [Nonempty A]

/-- Exact Bayesian posterior state distribution (belief kernel) given the observed
`(O, A)` history through time `n`. -/
noncomputable def beliefKernel (π : ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    Kernel (ObsActionHistory (A := A) (O := O) n) S :=
  condDistrib (fun ω : ℕ → S × O × A ↦ (ω n).1) (obsHistoryOfTraj n) (P.trajectoryMeasure π μ)

instance (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    IsMarkovKernel (P.beliefKernel π μ n) := by
  unfold beliefKernel; infer_instance

/-- Predictive next-state kernel given an observed history `h`, obtained by averaging
`P.transition (·, a_n)` against the posterior belief `beliefKernel π μ n h`. -/
noncomputable def predictiveStateKernel (π : ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    Kernel (ObsActionHistory (A := A) (O := O) n) S :=
  P.transition ∘ₖ (P.beliefKernel π μ n ×ₖ
    Kernel.deterministic (fun h : ObsActionHistory (A := A) (O := O) n ↦
      (h ⟨n, mem_Iic.mpr le_rfl⟩).2)
      (measurable_snd.comp (measurable_pi_apply _)))

instance (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    IsMarkovKernel (P.predictiveStateKernel π μ n) := by
  unfold predictiveStateKernel beliefKernel; infer_instance

/-- Predictive joint law of `(S_{n+1}, O_{n+1})` given the observed history through time `n`. -/
noncomputable def predictiveStateObsKernel (π : ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    Kernel (ObsActionHistory (A := A) (O := O) n) (S × O) :=
  (P.predictiveStateKernel π μ n).compProd (P.obs.comap Prod.snd measurable_snd)

instance (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    IsMarkovKernel (P.predictiveStateObsKernel π μ n) := by
  unfold predictiveStateObsKernel; infer_instance

/-- Predictive next-observation kernel given the observed history through time `n`. -/
noncomputable def predictiveObsKernel (π : ObsActionPolicy (A := A) (O := O))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    Kernel (ObsActionHistory (A := A) (O := O) n) O :=
  P.obs ∘ₖ P.predictiveStateKernel π μ n

instance (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    IsMarkovKernel (P.predictiveObsKernel π μ n) := by
  unfold predictiveObsKernel; infer_instance

/-- Joint conditional distribution of `(S_{n+1}, O_{n+1})` given the observed history `H_n`
equals `P.predictiveStateObsKernel π μ n` almost everywhere. -/
@[folklore]
theorem condDistrib_nextStateObs_given_obsHistory
    (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    condDistrib (fun ω : ℕ → S × O × A ↦ ((ω (n + 1)).1, (ω (n + 1)).2.1))
        (obsHistoryOfTraj n) (P.trajectoryMeasure π μ) =ᵐ[
          (P.trajectoryMeasure π μ).map (obsHistoryOfTraj n)]
      P.predictiveStateObsKernel π μ n := by
  let Q := P.trajectoryMeasure π μ
  let Hn := obsHistoryOfTraj (S := S) (A := A) (O := O) n
  let Fn : (ℕ → S × O × A) → FullHistory (S := S) (A := A) (O := O) n :=
    frestrictLe (π := fun _ ↦ S × O × A) n
  let Y : (ℕ → S × O × A) → S × O := fun ω ↦ ((ω (n + 1)).1, (ω (n + 1)).2.1)
  have hmHn : Measurable Hn := measurable_obsHistoryOfTraj n
  have hmFn : Measurable Fn := measurable_frestrictLe n
  have hmY : Measurable Y :=
    (measurable_fst.comp (measurable_pi_apply _)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hmHn hmY ?_
  ext E hE
  rw [Measure.map_apply (hmHn.prodMk hmY) hE, Measure.compProd_apply hE]
  -- Compute via the full-history tower property `Kernel.condDistrib_trajMeasure`.
  have h_full : condDistrib (fun ω : ℕ → S × O × A ↦ ω (n + 1)) Fn Q =ᵐ[Q.map Fn]
      P.fullTransition π n := Kernel.condDistrib_trajMeasure
  have h_so : condDistrib Y Fn Q =ᵐ[Q.map Fn] P.fullStateObsTransition n := by
    have hm_proj : Measurable (fun x : S × O × A ↦ (x.1, x.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hc := condDistrib_comp (μ := Q) (X := Fn) (Y := fun ω ↦ ω (n + 1))
      hmFn.aemeasurable (measurable_pi_apply _).aemeasurable hm_proj
    filter_upwards [hc, h_full] with h hh hf
    rw [show Y = (fun x : S × O × A ↦ (x.1, x.2.1)) ∘ (fun ω ↦ ω (n + 1)) from rfl,
      hh, Kernel.map_apply _ hm_proj, hf, P.fullTransition_map_stateObs π n h]
  have h_joint_full : Q.map (fun ω ↦ (Fn ω, Y ω)) =
      (Q.map Fn).compProd (P.fullStateObsTransition n) :=
    (condDistrib_ae_eq_iff_measure_eq_compProd hmFn.aemeasurable hmY.aemeasurable
      (P.fullStateObsTransition n)).mp h_so
  have h_lhs : Q ((fun ω ↦ (Hn ω, Y ω)) ⁻¹' E) =
      ∫⁻ h, P.fullStateObsTransition n h (Prod.mk (projObsHistory n h) ⁻¹' E) ∂(Q.map Fn) := by
    have hpre : (fun ω ↦ (Hn ω, Y ω)) ⁻¹' E =
        (fun ω ↦ (Fn ω, Y ω)) ⁻¹'
          ((fun p : FullHistory (S := S) (A := A) (O := O) n × (S × O) ↦
            (projObsHistory n p.1, p.2)) ⁻¹' E) := rfl
    have hEm : MeasurableSet
        ((fun p : FullHistory (S := S) (A := A) (O := O) n × (S × O) ↦
          (projObsHistory n p.1, p.2)) ⁻¹' E) :=
      (((measurable_projObsHistory n).comp measurable_fst).prodMk measurable_snd) hE
    rw [hpre, ← Measure.map_apply (hmFn.prodMk hmY) hEm, h_joint_full, Measure.compProd_apply hEm]
    rfl
  rw [h_lhs]
  -- The integrand `P.fullStateObsTransition n h (Prod.mk (projObsHistory n h) ⁻¹' E)` depends on
  -- `h` only through `(projObsHistory n h, (h n).1)`.
  let G : ObsActionHistory (A := A) (O := O) n × S → ℝ≥0∞ := fun p ↦
    ∫⁻ s', P.obs s' (Prod.mk s' ⁻¹' (Prod.mk p.1 ⁻¹' E))
      ∂P.transition (p.2, (p.1 ⟨n, mem_Iic.mpr le_rfl⟩).2)
  have hm_obs_slice : Measurable (fun p : ObsActionHistory (A := A) (O := O) n × S ↦
      P.obs p.2 (Prod.mk p.2 ⁻¹' (Prod.mk p.1 ⁻¹' E))) := by
    let ψ : (ObsActionHistory (A := A) (O := O) n × S) → O → ℝ≥0∞ :=
      fun p o ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.2, o)
    have hψ : Measurable (Function.uncurry ψ) :=
      (measurable_const.indicator hE).comp
        (((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    let Kobs : Kernel (ObsActionHistory (A := A) (O := O) n × S) O :=
      P.obs.comap Prod.snd measurable_snd
    have h_eq : (fun p : ObsActionHistory (A := A) (O := O) n × S ↦
        P.obs p.2 (Prod.mk p.2 ⁻¹' (Prod.mk p.1 ⁻¹' E))) =
        fun p ↦ ∫⁻ o, ψ p o ∂Kobs p := by
      ext ⟨oh, s'⟩
      have h_app : Kobs (oh, s') = P.obs s' := Kernel.comap_apply _ _ _
      rw [h_app]
      have h_ind : (fun o : O ↦ ψ (oh, s') o) =
          (Prod.mk s' ⁻¹' (Prod.mk oh ⁻¹' E)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext o; by_cases hmem : (oh, s', o) ∈ E <;> simp [ψ, hmem]
      rw [h_ind, lintegral_indicator (measurable_prodMk_left (measurable_prodMk_left hE)),
        lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [h_eq]
    exact hψ.lintegral_kernel_prod_right'
  have hm_G : Measurable G := by
    let Kpair : Kernel (ObsActionHistory (A := A) (O := O) n × S) S :=
      P.transition.comap
        (fun p : ObsActionHistory (A := A) (O := O) n × S ↦
          (p.2, (p.1 ⟨n, mem_Iic.mpr le_rfl⟩).2))
        (measurable_snd.prodMk (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)))
    have h_eq : G = fun p ↦ ∫⁻ s', P.obs s' (Prod.mk s' ⁻¹' (Prod.mk p.1 ⁻¹' E)) ∂Kpair p := by
      ext p; rfl
    rw [h_eq]
    exact (hm_obs_slice.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).lintegral_kernel_prod_right'
  have h_lhs_G : ∫⁻ h, P.fullStateObsTransition n h (Prod.mk (projObsHistory n h) ⁻¹' E) ∂(Q.map Fn)
      = ∫⁻ p, G p ∂(Q.map (fun ω ↦ (Hn ω, (ω n).1))) := by
    have hm_pair : Measurable (fun ω : ℕ → S × O × A ↦ (Hn ω, (ω n).1)) :=
      hmHn.prodMk (measurable_fst.comp (measurable_pi_apply n))
    rw [lintegral_map hm_G hm_pair]
    rw [lintegral_map (by
      have hm_sl : Measurable (fun h : FullHistory (S := S) (A := A) (O := O) n ↦
          P.fullStateObsTransition n h (Prod.mk (projObsHistory n h) ⁻¹' E)) := by
        have h_eq : (fun h : FullHistory (S := S) (A := A) (O := O) n ↦
            P.fullStateObsTransition n h (Prod.mk (projObsHistory n h) ⁻¹' E)) =
            fun h ↦ G (projObsHistory n h, (h ⟨n, mem_Iic.mpr le_rfl⟩).1) := by
          ext h
          have hslice : MeasurableSet (Prod.mk (projObsHistory n h) ⁻¹' E) :=
            measurable_prodMk_left hE
          rw [fullStateObsTransition, Kernel.compProd_apply hslice, P.fullStateTransition_apply]
          rfl
        rw [h_eq]
        exact hm_G.comp ((measurable_projObsHistory n).prodMk
          (measurable_fst.comp (measurable_pi_apply _)))
      exact hm_sl) hmFn]
    refine lintegral_congr fun ω ↦ ?_
    have hslice : MeasurableSet (Prod.mk (Hn ω) ⁻¹' E) := measurable_prodMk_left hE
    change P.fullStateObsTransition n (Fn ω) (Prod.mk (Hn ω) ⁻¹' E) = G (Hn ω, (ω n).1)
    rw [fullStateObsTransition, Kernel.compProd_apply hslice, P.fullStateTransition_apply]
    rfl
  rw [h_lhs_G]
  have h_bel_eq : Q.map (fun ω ↦ (Hn ω, (ω n).1)) =
      (Q.map Hn).compProd (P.beliefKernel π μ n) :=
    (compProd_map_condDistrib hmHn.aemeasurable
      (measurable_fst.comp (measurable_pi_apply n)).aemeasurable).symm
  rw [h_bel_eq, Measure.lintegral_compProd hm_G]
  refine lintegral_congr fun oh ↦ ?_
  have hslice : MeasurableSet (Prod.mk oh ⁻¹' E) := measurable_prodMk_left hE
  have h_inner_m : Measurable (fun s' : S ↦ P.obs s' (Prod.mk s' ⁻¹' (Prod.mk oh ⁻¹' E))) :=
    hm_obs_slice.comp measurable_prodMk_left
  rw [predictiveStateObsKernel, Kernel.compProd_apply hslice]
  have h_pred_eq : P.predictiveStateKernel π μ n oh =
      (P.transition.comap
        (fun s : S ↦ (s, (oh ⟨n, mem_Iic.mpr le_rfl⟩).2))
        (measurable_id.prodMk measurable_const)) ∘ₘ (P.beliefKernel π μ n oh) := by
    ext B hB
    rw [predictiveStateKernel, Kernel.comp_apply' _ _ _ hB,
      Measure.bind_apply hB (Kernel.aemeasurable _),
      Kernel.lintegral_prod_deterministic _ _ _ (P.transition.measurable_coe hB)]
    rfl
  simp_rw [Kernel.comap_apply]
  rw [h_pred_eq, Measure.lintegral_bind (Kernel.aemeasurable _) h_inner_m.aemeasurable]
  rfl

/-- **Partial-observation conditional state-transition identity (`4.05`):**
Given the observation-action history `H_n`, the conditional law of the next latent state `S_{n+1}`
equals the controlled transition `P.transition (·, a_n)` averaged against the Bayesian posterior
belief `beliefKernel π μ n H_n`.

Adapted from [bertsekas1978]: differs from the source filtering equation by proving the exact
almost-everywhere `condDistrib` identity directly on Mathlib's Ionescu–Tulcea trajectory measure
over arbitrary standard Borel spaces `(S, O, A)`. -/
@[main_result, cite bertsekas1978 "Partial-observation conditional state transition"
  (relation := adapted)]
theorem condDistrib_nextState_given_obsHistory
    (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    condDistrib (fun ω : ℕ → S × O × A ↦ (ω (n + 1)).1)
        (obsHistoryOfTraj n) (P.trajectoryMeasure π μ) =ᵐ[
          (P.trajectoryMeasure π μ).map (obsHistoryOfTraj n)]
      P.predictiveStateKernel π μ n := by
  have hmHn : Measurable (obsHistoryOfTraj (S := S) (A := A) (O := O) n) :=
    measurable_obsHistoryOfTraj n
  have hmY : Measurable (fun ω : ℕ → S × O × A ↦ ((ω (n + 1)).1, (ω (n + 1)).2.1)) :=
    (measurable_fst.comp (measurable_pi_apply _)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hc := condDistrib_comp (μ := P.trajectoryMeasure π μ)
    (X := obsHistoryOfTraj n) (Y := fun ω ↦ ((ω (n + 1)).1, (ω (n + 1)).2.1))
    hmHn.aemeasurable hmY.aemeasurable measurable_fst
  filter_upwards [hc, P.condDistrib_nextStateObs_given_obsHistory π μ n] with h hh hj
  simp only [Function.comp_def] at hh
  rw [hh, Kernel.map_apply _ measurable_fst, hj, ← Kernel.fst_apply,
    predictiveStateObsKernel, Kernel.fst_compProd]

/-- **Partial-observation predictive observation law (`4.05`):**
Given the observation-action history `H_n`, the conditional law of the next observation `O_{n+1}`
equals `P.obs ∘ₖ P.predictiveStateKernel π μ n`.

Adapted from [bertsekas1978]: differs from the source predictive law by expressing it via Mathlib's
`condDistrib` and kernel composition on standard Borel spaces. -/
@[main_result, cite bertsekas1978 "Partial-observation predictive observation law"
  (relation := adapted)]
theorem condDistrib_nextObs_given_obsHistory
    (π : ObsActionPolicy (A := A) (O := O)) [IsMarkovKernel π.initial]
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    condDistrib (fun ω : ℕ → S × O × A ↦ (ω (n + 1)).2.1)
        (obsHistoryOfTraj n) (P.trajectoryMeasure π μ) =ᵐ[
          (P.trajectoryMeasure π μ).map (obsHistoryOfTraj n)]
      P.predictiveObsKernel π μ n := by
  have hmHn : Measurable (obsHistoryOfTraj (S := S) (A := A) (O := O) n) :=
    measurable_obsHistoryOfTraj n
  have hmY : Measurable (fun ω : ℕ → S × O × A ↦ ((ω (n + 1)).1, (ω (n + 1)).2.1)) :=
    (measurable_fst.comp (measurable_pi_apply _)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hc := condDistrib_comp (μ := P.trajectoryMeasure π μ)
    (X := obsHistoryOfTraj n) (Y := fun ω ↦ ((ω (n + 1)).1, (ω (n + 1)).2.1))
    hmHn.aemeasurable hmY.aemeasurable measurable_snd
  filter_upwards [hc, P.condDistrib_nextStateObs_given_obsHistory π μ n] with h hh hj
  simp only [Function.comp_def] at hh
  rw [hh, Kernel.map_apply _ measurable_snd, hj]
  ext C hC
  rw [Measure.map_apply measurable_snd hC, predictiveStateObsKernel,
    Kernel.compProd_apply (measurable_snd hC), predictiveObsKernel,
    Kernel.comp_apply' _ _ _ hC]
  refine lintegral_congr fun s' ↦ ?_
  rw [Kernel.comap_apply]
  rfl

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace O] [Nonempty O] in
/-- **Recursive Bayesian belief-update disintegration (`4.05`):**
For any prior state probability law `ν : Measure S` and observation kernel `obs : Kernel S O`,
let `bayesFilter ν obs : Kernel O S := condDistrib Prod.fst Prod.snd (ν.compProd obs)` be the
regular conditional posterior distribution of the state given the observation. Then for every
measurable state set `B : Set S` and observation set `C : Set O`,
`∫⁻ o in C, bayesFilter ν obs o B ∂(obs ∘ₘ ν) = ∫⁻ s in B, obs s C ∂ν`.

Adapted from [bertsekas1978]: differs from the source Bayes update by constructing the regular
conditional posterior via Mathlib's `condDistrib` on arbitrary standard Borel spaces without
requiring observation densities. -/
@[main_result, cite bertsekas1978 "Bayesian belief update disintegration" (relation := adapted)]
theorem bayes_belief_update_disintegration
    (ν : Measure S) [IsProbabilityMeasure ν] (obs : Kernel S O) [IsMarkovKernel obs]
    {B : Set S} {C : Set O} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    let joint := ν.compProd obs
    let post := condDistrib Prod.fst Prod.snd joint
    ∫⁻ o in C, post o B ∂(obs ∘ₘ ν) = ∫⁻ s in B, obs s C ∂ν := by
  intro joint post
  have h_snd : joint.map Prod.snd = obs ∘ₘ ν := by
    change joint.snd = obs ∘ₘ ν
    rw [Measure.snd_compProd]
  have h_eq : joint.map (fun p : S × O ↦ (p.2, p.1)) = (joint.map Prod.snd).compProd post :=
    (compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable).symm
  have h_lhs : ∫⁻ o in C, post o B ∂(obs ∘ₘ ν) =
      ((joint.map Prod.snd).compProd post) (C ×ˢ B) := by
    rw [h_snd, Measure.compProd_apply_prod hC hB]
  rw [h_lhs, ← h_eq, Measure.map_apply (measurable_snd.prodMk measurable_fst) (hC.prod hB)]
  have hpre : (fun p : S × O ↦ (p.2, p.1)) ⁻¹' (C ×ˢ B) = B ×ˢ C := by
    ext ⟨s, o⟩; simp [and_comm]
  rw [hpre, Measure.compProd_apply_prod hB hC]

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace O] [Nonempty O] in
/-- **Explicit likelihood-ratio Bayes update (`4.05`):**
Whenever `obs s = λ.withDensity (ℓ s)` for a σ-finite reference measure `λ` on `O` and a jointly
measurable likelihood `ℓ : S → O → ℝ≥0∞`, the posterior belief kernel `post` satisfies the
classical Bayes formula `post o B = (∫⁻ s in B, ℓ s o ∂ν) / (∫⁻ s, ℓ s o ∂ν)` for
`(obs ∘ₘ ν)`-almost every `o`.

Adapted from [bertsekas1978]: differs from the source density Bayes rule by proving it as an
a.e. `Kernel` uniqueness identity from `bayes_belief_update_disintegration` using `tonelli`. -/
@[main_result, cite bertsekas1978 "Density Bayes belief update rule" (relation := adapted)]
theorem bayes_belief_update_density
    (ν : Measure S) [IsProbabilityMeasure ν] (lam : Measure O) [SigmaFinite lam]
    (ℓ : S → O → ℝ≥0∞) (hℓ : Measurable (Function.uncurry ℓ))
    (obs : Kernel S O) [IsMarkovKernel obs]
    (hobs : ∀ s : S, obs s = lam.withDensity (ℓ s))
    {B : Set S} (hB : MeasurableSet B) :
    let post := condDistrib Prod.fst Prod.snd (ν.compProd obs)
    ∀ᵐ o ∂(obs ∘ₘ ν),
      post o B = (∫⁻ s in B, ℓ s o ∂ν) / (∫⁻ s, ℓ s o ∂ν) := by
  intro post
  let Z : O → ℝ≥0∞ := fun o ↦ ∫⁻ s, ℓ s o ∂ν
  let N : O → ℝ≥0∞ := fun o ↦ ∫⁻ s in B, ℓ s o ∂ν
  have hZ_m : Measurable Z := hℓ.lintegral_prod_left'
  have hN_m : Measurable N := hℓ.lintegral_prod_left'
  have h_marg : obs ∘ₘ ν = lam.withDensity Z := by
    ext C hC
    rw [Measure.bind_apply hC obs.aemeasurable, withDensity_apply Z hC]
    simp_rw [hobs, withDensity_apply _ hC]
    exact lintegral_lintegral_swap hℓ.aemeasurable
  have h_num : ∀ C : Set O, MeasurableSet C →
      ∫⁻ o in C, N o / Z o ∂(obs ∘ₘ ν) = ∫⁻ o in C, post o B ∂(obs ∘ₘ ν) := fun C hC ↦ by
    rw [bayes_belief_update_disintegration ν obs hB hC, h_marg,
      show (fun o ↦ N o / Z o) = N / Z from rfl,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hZ_m (hN_m.div hZ_m) hC]
    have hZ_int_lt : ∫⁻ o, Z o ∂lam < ⊤ := by
      have h1 : ∫⁻ o, Z o ∂lam = (obs ∘ₘ ν) Set.univ := by
        rw [h_marg, withDensity_apply Z MeasurableSet.univ, Measure.restrict_univ]
      rw [h1]
      exact measure_lt_top _ _
    have hZ_ae_fin : ∀ᵐ o ∂lam.restrict C, Z o ≠ ⊤ :=
      ae_restrict_of_ae ((ae_lt_top hZ_m hZ_int_lt.ne).mono fun _ h ↦ h.ne)
    have h_ae_eq : ∀ᵐ o ∂lam.restrict C, (Z o * (N o / Z o)) = N o := by
      filter_upwards [hZ_ae_fin] with o ht
      by_cases hz : Z o = 0
      · have hn : N o = 0 := le_antisymm
          ((setLIntegral_le_lintegral B _).trans_eq hz) bot_le
        simp [hz, hn]
      · exact ENNReal.mul_div_cancel hz ht
    calc ∫⁻ o in C, Z o * (N o / Z o) ∂lam
        = ∫⁻ o in C, N o ∂lam := lintegral_congr_ae h_ae_eq
      _ = ∫⁻ s in B, ∫⁻ o in C, ℓ s o ∂lam ∂ν :=
            lintegral_lintegral_swap (hℓ.comp measurable_swap).aemeasurable
      _ = ∫⁻ s in B, obs s C ∂ν := by
            refine setLIntegral_congr_fun hB fun s _ ↦ ?_
            rw [hobs s, withDensity_apply _ hC]
  have h_fin : SigmaFinite (obs ∘ₘ ν) := inferInstance
  exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (post.measurable_coe hB) (hN_m.div hZ_m)
    fun C hC _ ↦ (h_num C hC).symm

end Filtering

end ControlledObservationProcess

end OptimizationDynamics
