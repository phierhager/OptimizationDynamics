/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StateActionProcess
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Meta.Provenance

/-! # State-Dependent Admissible Controlled Processes (`4.04`)

This module extends `ControlledMarkovProcess` and `StateActionPolicy` to measurable state-dependent
admissibility constraints `admissible : S → Set A` on arbitrary measurable state spaces `S` and
Polish Borel action spaces `A`:

* `exists_admissible_selector`: Kuratowski–Ryll-Nardzewski measurable selection for nonempty
  closed-valued Effros-measurable constraint correspondences via `exists_measurable_forall_mem`.
* `IsAdmissibleStationaryPolicy`, `IsAdmissibleHistoryPolicy`, `IsAdmissibleStateActionPolicy`:
  every conditional action law assigns probability `1` to `admissible s`.
* `exists_admissible_stationary_policy`, `exists_admissible_stateAction_policy`: constructs
  everywhere-admissible deterministic Markov and full-history policies.
* `repair_admissible_policy_of_ae`: repairs a kernel that is admissible only `μ`-almost
  everywhere into an everywhere-admissible kernel without changing `μ.compProd π`.
* `admissible_stateActionTrajectoryMeasure_ae`: under any admissible `StateActionPolicy`, the
  constructed Ionescu–Tulcea trajectory measure places every sampled action `(ω n).2` in
  `admissible (ω n).1` almost surely for all `n : ℕ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder Filter
open scoped ENNReal

namespace OptimizationDynamics.ControlledMarkovProcess

section Admissibility

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- State-dependent admissibility correspondence with nonempty closed Effros-measurable fibers
on a Polish Borel action space. -/
structure AdmissibleActions (S A : Type*) [MeasurableSpace S] [TopologicalSpace A]
    [PolishSpace A] [MeasurableSpace A] [BorelSpace A] where
  /-- Set of admissible actions at state `s`. -/
  set : S → Set A
  /-- Every state has at least one admissible action. -/
  nonempty : ∀ s : S, (set s).Nonempty
  /-- Each admissible action set is closed. -/
  isClosed : ∀ s : S, IsClosed (set s)
  /-- The correspondence `s ↦ set s` is Effros-measurable. -/
  isEffrosMeasurable : Correspondence.IsEffrosMeasurable set

namespace AdmissibleActions

variable [TopologicalSpace A] [PolishSpace A] [BorelSpace A] (𝒜 : AdmissibleActions S A)

/-- Every admissible fiber is Borel measurable. -/
@[folklore]
lemma measurableSet (s : S) : MeasurableSet (𝒜.set s) :=
  (𝒜.isClosed s).measurableSet

/-- **Kuratowski–Ryll-Nardzewski measurable admissible selector (`4.04`).** -/
@[folklore]
theorem exists_measurable_selector : ∃ f : S → A, Measurable f ∧ ∀ s : S, f s ∈ 𝒜.set s :=
  Correspondence.exists_measurable_forall_mem 𝒜.isClosed 𝒜.nonempty 𝒜.isEffrosMeasurable

/-- Canonical measurable admissible selector. -/
noncomputable def selector : S → A := (𝒜.exists_measurable_selector).choose

/-- Measurability of the canonical admissible selector. -/
@[folklore]
lemma measurable_selector : Measurable 𝒜.selector :=
  (𝒜.exists_measurable_selector).choose_spec.1

/-- Pointwise admissibility of the canonical admissible selector. -/
@[folklore]
lemma selector_mem (s : S) : 𝒜.selector s ∈ 𝒜.set s :=
  (𝒜.exists_measurable_selector).choose_spec.2 s

end AdmissibleActions

/-- A stationary randomized policy is admissible for `admissible` if `π s (admissible s) = 1`
at every state `s`. -/
def IsAdmissibleStationaryPolicy (admissible : S → Set A) (π : Kernel S A) : Prop :=
  ∀ s : S, π s (admissible s) = 1

/-- A state-history randomized policy is admissible if every conditional law concentrates on
the admissible set of the current state `h n`. -/
def IsAdmissibleHistoryPolicy (admissible : S → Set A)
    (π : HistoryPolicy (S := S) (A := A)) : Prop :=
  ∀ (n : ℕ) (h : History (S := S) n),
    π n h (admissible (h ⟨n, mem_Iic.mpr le_rfl⟩)) = 1

/-- A full state-action history policy is admissible if its initial law and every continuation
concentrate on the admissible set of the current state. -/
def IsAdmissibleStateActionPolicy (admissible : S → Set A)
    (π : StateActionPolicy (S := S) (A := A)) : Prop :=
  (∀ s : S, π.initial s (admissible s) = 1) ∧
  (∀ (n : ℕ) (h : StateActionHistory (S := S) (A := A) n) (s : S),
    π.continuation n (h, s) (admissible s) = 1)

/-- **Measurable admissible stationary policy existence (`4.04`):**
For any nonempty closed-valued Effros-measurable constraint correspondence on an arbitrary
measurable state space and Polish Borel action space, there exists a measurable Markov policy
`π : Kernel S A` with `π s (𝒜.set s) = 1` everywhere, and its induced transition kernel equals
`P.transition (s, f s)` at every state.

Adapted from [hernandezlerma1996]: differs from the source selection lemma by invoking the repo's
Polish-space Kuratowski–Ryll-Nardzewski theorem `exists_measurable_forall_mem` directly on
`ControlledMarkovProcess.policyTransition`. -/
@[main_result, cite hernandezlerma1996 "Measurable selector and admissible Markov policy"
  (relation := adapted)]
theorem exists_admissible_stationary_policy [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
    (P : ControlledMarkovProcess S A) (𝒜 : AdmissibleActions S A) :
    ∃ (f : S → A) (hf : Measurable f),
      let π := Kernel.deterministic f hf
      IsMarkovKernel π ∧
      IsAdmissibleStationaryPolicy 𝒜.set π ∧
      (∀ s : S, P.policyTransition π s = P.transition (s, f s)) := by
  refine ⟨𝒜.selector, 𝒜.measurable_selector, inferInstance, fun s ↦ ?_,
    fun s ↦ P.policyTransition_deterministic 𝒜.measurable_selector s⟩
  rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (𝒜.measurableSet s)]
  simp [𝒜.selector_mem s]

/-- **Everywhere-admissible repair of a `μ`-a.e. admissible policy kernel (`4.04`):**
Given a measurable state-dependent constraint `𝒜` and any Markov kernel `π : Kernel S A` that
satisfies `π s (𝒜.set s) = 1` for `μ`-almost every `s`, repairing `π` on the exceptional set with
the KRN selector produces an everywhere-admissible Markov kernel `π'` that agrees with `π`
`μ`-almost everywhere and preserves `μ.compProd π` and `μ ∘ₘ P.policyTransition π`.

Adapted from [hernandezlerma1996]: differs from the source null-set modification argument by
constructing the repaired kernel via `Kernel.piecewise` and verifying measurability of the
admissibility event `{s | π s (𝒜.set s) = 1}`. -/
@[main_result, cite hernandezlerma1996 "Everywhere-admissible kernel modification"
  (relation := adapted)]
theorem repair_admissible_policy_of_ae [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
    (P : ControlledMarkovProcess S A) (𝒜 : AdmissibleActions S A)
    {μ : Measure S} [IsProbabilityMeasure μ]
    (π : Kernel S A) [IsMarkovKernel π]
    (h_ae : ∀ᵐ s ∂μ, π s (𝒜.set s) = 1)
    (h_ev_m : MeasurableSet {s : S | π s (𝒜.set s) = 1}) :
    ∃ (π' : Kernel S A),
      IsMarkovKernel π' ∧
      IsAdmissibleStationaryPolicy 𝒜.set π' ∧
      π' =ᵐ[μ] π ∧
      μ.compProd π' = μ.compProd π ∧
      P.policyTransition π' ∘ₘ μ = P.policyTransition π ∘ₘ μ := by
  classical
  let E : Set S := {s : S | π s (𝒜.set s) = 1}
  let π₀ : Kernel S A := Kernel.deterministic 𝒜.selector 𝒜.measurable_selector
  let π' : Kernel S A := Kernel.piecewise h_ev_m π π₀
  have h_markov : IsMarkovKernel π' := by
    refine ⟨fun s ↦ ?_⟩
    have h_app : π' s = if s ∈ E then π s else π₀ s := Kernel.piecewise_apply s
    rw [h_app]
    by_cases hs : s ∈ E
    · simp only [hs, ↓reduceIte]; infer_instance
    · simp only [hs, ↓reduceIte]; infer_instance
  have h_adm : IsAdmissibleStationaryPolicy 𝒜.set π' := fun s ↦ by
    have h_app : π' s = if s ∈ E then π s else π₀ s := Kernel.piecewise_apply s
    rw [h_app]
    by_cases hs : s ∈ E
    · simp only [hs, ↓reduceIte]; exact hs
    · simp only [hs, ↓reduceIte]
      change π₀ s (𝒜.set s) = 1
      rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (𝒜.measurableSet s)]
      simp [𝒜.selector_mem s]
  have h_eq_ae : π' =ᵐ[μ] π := by
    filter_upwards [h_ae] with s hs
    have hmem : s ∈ E := hs
    have h_app : π' s = if s ∈ E then π s else π₀ s := Kernel.piecewise_apply s
    simp only [h_app, hmem, ↓reduceIte]
  have h_compProd : μ.compProd π' = μ.compProd π := by
    ext C hC
    rw [Measure.compProd_apply hC, Measure.compProd_apply hC]
    exact lintegral_congr_ae (h_eq_ae.mono fun s hs ↦ by dsimp only; rw [hs])
  have h_push : P.policyTransition π' ∘ₘ μ = P.policyTransition π ∘ₘ μ := by
    ext B hB
    rw [Measure.bind_apply hB (P.policyTransition π').aemeasurable,
      Measure.bind_apply hB (P.policyTransition π).aemeasurable]
    refine lintegral_congr_ae (h_eq_ae.mono fun s hs ↦ ?_)
    dsimp only
    rw [P.policyTransition_apply π' s hB, P.policyTransition_apply π s hB, hs]
  exact ⟨π', h_markov, h_adm, h_eq_ae, h_compProd, h_push⟩

/-- Existence of an everywhere-admissible full state-action history policy. -/
@[folklore]
theorem exists_admissible_stateAction_policy [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
    (𝒜 : AdmissibleActions S A) :
    ∃ π : StateActionPolicy (S := S) (A := A),
      IsMarkovKernel π.initial ∧
      (∀ n, IsMarkovKernel (π.continuation n)) ∧
      IsAdmissibleStateActionPolicy 𝒜.set π := by
  let π₀ : Kernel S A := Kernel.deterministic 𝒜.selector 𝒜.measurable_selector
  let π : StateActionPolicy (S := S) (A := A) :=
    { initial := π₀
      continuation := fun n ↦ π₀.comap Prod.snd measurable_snd }
  have h_init : IsMarkovKernel π.initial := inferInstanceAs (IsMarkovKernel π₀)
  have h_cont : ∀ n, IsMarkovKernel (π.continuation n) := fun _ ↦ inferInstance
  refine ⟨π, h_init, h_cont, fun s ↦ ?_, fun n h s ↦ ?_⟩
  · change π₀ s (𝒜.set s) = 1
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (𝒜.measurableSet s)]
    simp [𝒜.selector_mem s]
  · change π₀ s (𝒜.set s) = 1
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (𝒜.measurableSet s)]
    simp [𝒜.selector_mem s]

/-- **Almost-sure trajectory admissibility under state-dependent constraints (`4.04`):**
For any admissible `StateActionPolicy` and any measurable graph
`G = {(s, a) | a ∈ admissible s}`, the Ionescu–Tulcea trajectory measure
`P.stateActionTrajectoryMeasure π μ` assigns probability `1` to the event that every sampled
state-action pair `(ω n).1, (ω n).2` lies in `G` for all `n : ℕ`.

Adapted from [hernandezlerma1996]: differs from the source strategic-measure admissibility theorem
by proving `∀ᵐ ω, ∀ n, ω n ∈ G` directly on Mathlib's `Kernel.trajMeasure` using `compProd`
marginalization and `ae_all_iff`. -/
@[main_result, cite hernandezlerma1996 "Strategic measure admissibility for state-dependent sets"
  (relation := adapted)]
theorem admissible_stateActionTrajectoryMeasure_ae
    (P : ControlledMarkovProcess S A)
    {admissible : S → Set A}
    (hG : MeasurableSet {p : S × A | p.2 ∈ admissible p.1})
    (π : StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (h_adm : IsAdmissibleStateActionPolicy admissible π)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂P.stateActionTrajectoryMeasure π μ, ∀ n : ℕ, (ω n).2 ∈ admissible (ω n).1 := by
  let G : Set (S × A) := {p : S × A | p.2 ∈ admissible p.1}
  have hGc : MeasurableSet Gᶜ := hG.compl
  let Q := P.stateActionTrajectoryMeasure π μ
  have h_zero_compl : ∀ n : ℕ, Q {ω : ℕ → S × A | ω n ∈ Gᶜ} = 0 := fun n ↦ by
    cases n with
    | zero =>
      have hm0 : Measurable (fun ω : ℕ → S × A ↦ ω 0) := measurable_pi_apply 0
      rw [show {ω : ℕ → S × A | ω 0 ∈ Gᶜ} = (fun ω ↦ ω 0) ⁻¹' Gᶜ from rfl,
        ← Measure.map_apply hm0 hGc, P.stateActionTrajectoryMeasure_map_zero π μ,
        initialStateActionLaw, Measure.compProd_apply hGc]
      have h_row : ∀ s : S, π.initial s (Prod.mk s ⁻¹' G)ᶜ = 0 := fun s ↦ by
        have hs : MeasurableSet (admissible s) := measurable_prodMk_left hG
        have hslice : (Prod.mk s ⁻¹' G)ᶜ = (admissible s)ᶜ := rfl
        rw [hslice, measure_compl hs (measure_ne_top _ _), measure_univ, h_adm.1 s, tsub_self]
      simp [h_row]
    | succ k =>
      have h_law : Q.map (fun ω : ℕ → S × A ↦ ω (k + 1)) =
          P.stateActionTransition π k ∘ₘ (Q.map (frestrictLe k)) := by
        have h_eq : (Q.map (frestrictLe k)).compProd (P.stateActionTransition π k) =
            Q.map (fun ω : ℕ → S × A ↦ (frestrictLe k ω, ω (k + 1))) :=
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        ext B hB
        rw [Measure.bind_apply hB (P.stateActionTransition π k).aemeasurable,
          Measure.map_apply (measurable_pi_apply (k + 1)) hB]
        have hpre : (fun ω : ℕ → S × A ↦ ω (k + 1)) ⁻¹' B =
            (fun ω : ℕ → S × A ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹' (Prod.snd ⁻¹' B) := rfl
        rw [hpre, ← Measure.map_apply ((measurable_frestrictLe k).prodMk (measurable_pi_apply _))
            (measurable_snd hB), ← h_eq, Measure.compProd_apply (measurable_snd hB)]
        rfl
      have h_step : Q {ω : ℕ → S × A | ω (k + 1) ∈ Gᶜ} =
          ∫⁻ h, P.stateActionTransition π k h Gᶜ ∂(Q.map (frestrictLe k)) := by
        rw [show {ω : ℕ → S × A | ω (k + 1) ∈ Gᶜ} = (fun ω ↦ ω (k + 1)) ⁻¹' Gᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply (k + 1)) hGc, h_law,
          Measure.bind_apply hGc (P.stateActionTransition π k).aemeasurable]
      rw [h_step]
      have h_row : ∀ h : StateActionHistory (S := S) (A := A) k,
          P.stateActionTransition π k h Gᶜ = 0 := fun h ↦ by
        rw [stateActionTransition, Kernel.compProd_apply hGc]
        have h_s : ∀ s : S, π.continuation k (h, s) (Prod.mk s ⁻¹' G)ᶜ = 0 := fun s ↦ by
          have hs : MeasurableSet (admissible s) := measurable_prodMk_left hG
          have hslice : (Prod.mk s ⁻¹' G)ᶜ = (admissible s)ᶜ := rfl
          rw [hslice, measure_compl hs (measure_ne_top _ _), measure_univ, h_adm.2 k h s, tsub_self]
        simp [h_s]
      simp [h_row]
  rw [ae_all_iff]
  intro n
  exact ae_iff.mpr (h_zero_compl n)

/-- Conditional next-state transition identity for admissible full-history policies:
the state-marginal transition only integrates actions supported in `admissible (h n).1`. -/
@[folklore]
theorem admissible_stateActionTransition_apply_prod
    (P : ControlledMarkovProcess S A)
    {admissible : S → Set A}
    (π : StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)]
    (h_adm : IsAdmissibleStateActionPolicy admissible π)
    (n : ℕ) (h : StateActionHistory (S := S) (A := A) n)
    {B : Set S} {C : Set A} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h_adm_m : ∀ s : S, MeasurableSet (admissible s)) :
    P.stateActionTransition π n h (B ×ˢ C) =
      ∫⁻ s in B, π.continuation n (h, s) (C ∩ admissible s)
        ∂P.transition (h ⟨n, mem_Iic.mpr le_rfl⟩) := by
  rw [P.stateActionTransition_apply_prod π n h hB hC]
  refine setLIntegral_congr_fun hB fun s _ ↦ ?_
  have h1 : π.continuation n (h, s) (admissible s)ᶜ = 0 := by
    rw [measure_compl (h_adm_m s) (measure_ne_top _ _), measure_univ, h_adm.2 n h s, tsub_self]
  have hsplit : C = (C ∩ admissible s) ∪ (C \ admissible s) := by
    ext a; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj : Disjoint (C ∩ admissible s) (C \ admissible s) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hsub : C \ admissible s ⊆ (admissible s)ᶜ := fun _ ha ↦ ha.2
  conv_lhs => rw [hsplit]
  rw [measure_union hdisj (hC.diff (h_adm_m s)), measure_mono_null hsub h1, add_zero]

end Admissibility

end OptimizationDynamics.ControlledMarkovProcess
