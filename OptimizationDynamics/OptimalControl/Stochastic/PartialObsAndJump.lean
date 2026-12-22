/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MeasurabilityTheory
public import OptimizationDynamics.OptimalControl.Stochastic.StoppingControls -- shake: keep
public import OptimizationDynamics.Probability.ControlledObservation
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.BrownianMotion.StochasticIntegral.Cadlag

/-! # Partial-observation, càdlàg, and compensated Poisson controlled processes (`16.01`)

This module completes the controlled stochastic process classes for `16.01`:

* **Partial-observation controlled processes (`PartialObsControlledProcess`):** pairs a latent
  `ℱ`-progressive state trajectory with an observation process and a `U_set`-valued control adapted
  to a subfiltration `𝒢 ≤ ℱ`. Supports lifting to `ControlledStochasticProcess ℱ`, widening of
  `𝒢`, switching at `𝒢`-stopping times, and direct piecewise-constant embedding of any
  discrete-time `OptimizationDynamics.ControlledObservationProcess` POMDP trajectory law.
* **Càdlàg controlled processes (`CadlagControlledProcess`):** arbitrary pseudometrizable state
  space with càdlàg adapted paths and predictable `U_set`-valued controls. Automatically yields
  progressive measurability, optional measurability (for `ℝ`), and local finiteness of large jumps
  on every compact `[0, T]`.
* **Compensated Poisson–Lévy drivers and controlled integrals (`CompensatedPoissonDriver`,
  `CompensatedPoissonControlProcess`, `poissonSimpleIntegral`):** general counting martingale
  driver `M_t = N_t - λ t` with predictable quadratic variation `⟨M⟩_t = λ t`, paired with a
  càdlàg controlled state and predictable control. Proves exact zero mean and the exact Itô–Lévy
  isometry `E[(∫ u dM)²] = λ ∑_k (t_{k+1} - t_k) E[H_k²]` for predictable step controls.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### Partial-observation controlled stochastic processes -/

/-- **16.01 Partial-observation controlled stochastic process.**
On a filtered probability space `(Ω, mΩ, ℱ, μ)` with an observation subfiltration `𝒢 ≤ ℱ`, the
latent state is `ℱ`-progressively measurable while both the observation process and the `U_set`-
valued control are measurable with respect to `𝒢`. -/
structure PartialObsControlledProcess {Ω S O U : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace U]
    (ℱ 𝒢 : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (U_set : Set U) where
  /-- The observation filtration carries no more information than the latent filtration. -/
  obs_le : 𝒢 ≤ ℱ
  /-- Ambient probability measure condition. -/
  isProbability : IsProbabilityMeasure μ
  /-- Latent state trajectory `X_t(ω)`. -/
  state : ℝ≥0 → Ω → S
  /-- Observation process `Y_t(ω)`. -/
  observation : ℝ≥0 → Ω → O
  /-- Observation-adapted control process `u_t(ω)`. -/
  control : ℝ≥0 → Ω → U
  /-- Latent state is strongly progressive for `ℱ`. -/
  state_progressive : IsStronglyProgressive ℱ state
  /-- Observation is strongly progressive for `𝒢`. -/
  observation_progressive : IsStronglyProgressive 𝒢 observation
  /-- Control is strongly predictable for `𝒢` (hence `𝒢`- and `ℱ`-progressive). -/
  control_predictable : IsStronglyPredictable 𝒢 control
  /-- Pointwise admissibility of control values. -/
  control_mem : ∀ t ω, control t ω ∈ U_set

namespace PartialObsControlledProcess

variable {Ω S O U : Type*} [mΩ : MeasurableSpace Ω]
  [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace U]
  {ℱ 𝒢 𝒢' : Filtration ℝ≥0 mΩ} {μ : Measure Ω} {U_set : Set U}

/-- Every `𝒢`-predictable process is `ℱ`-predictable whenever `𝒢 ≤ ℱ`. -/
theorem isStronglyPredictable_mono {E : Type*} [TopologicalSpace E] (hle : 𝒢 ≤ ℱ)
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyPredictable 𝒢 X) :
    IsStronglyPredictable ℱ X := by
  have hsig : 𝒢.predictable ≤ ℱ.predictable := by
    refine measurableSpace_le_predictable_of_measurableSet ?_ ?_
    · intro A hA; exact measurableSet_predictable_singleton_bot_prod (hle 0 _ hA)
    · intro i A hA; exact measurableSet_predictable_Ioi_prod (hle i _ hA)
  exact hX.mono hsig

/-- Every `𝒢`-progressive process is `ℱ`-progressive whenever `𝒢 ≤ ℱ`. -/
theorem isStronglyProgressive_mono {E : Type*} [TopologicalSpace E] (hle : 𝒢 ≤ ℱ)
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝒢 X) :
    IsStronglyProgressive ℱ X := by
  intro T
  exact (hX T).mono
    (sup_le_sup (MeasurableSpace.comap_mono le_rfl) (MeasurableSpace.comap_mono (hle T)))

/-- Forget partial observability and view as a full-information `ControlledStochasticProcess`. -/
def toControlledProcess (P : PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢 μ U_set) :
    ControlledStochasticProcess (S := S) ℱ μ U_set where
  isProbability := P.isProbability
  state := P.state
  control := P.control
  state_progressive := P.state_progressive
  control_progressive :=
    (isStronglyPredictable_mono P.obs_le P.control_predictable).isStronglyProgressive
  control_mem := P.control_mem

/-- Widen the observation filtration `𝒢 ≤ 𝒢' ≤ ℱ`. -/
def monoObs (P : PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢 μ U_set)
    (h1 : 𝒢 ≤ 𝒢') (h2 : 𝒢' ≤ ℱ) :
    PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢' μ U_set where
  obs_le := h2
  isProbability := P.isProbability
  state := P.state
  observation := P.observation
  control := P.control
  state_progressive := P.state_progressive
  observation_progressive := isStronglyProgressive_mono h1 P.observation_progressive
  control_predictable := isStronglyPredictable_mono h1 P.control_predictable
  control_mem := P.control_mem

/-- Switch between two controls sharing the same latent/observation processes at a `𝒢`-stopping
time `τ`, preserving partial observability. -/
noncomputable def switchControl (P : PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢 μ U_set)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝒢 τ)
    (u₂ : AdmissibleControl 𝒢 U_set) :
    PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢 μ U_set where
  obs_le := P.obs_le
  isProbability := P.isProbability
  state := P.state
  observation := P.observation
  control := fun (t : ℝ≥0) (ω : Ω) ↦
    if WithTop.some t ≤ τ ω then P.control t ω else u₂.process t ω
  state_progressive := P.state_progressive
  observation_progressive := P.observation_progressive
  control_predictable :=
    isStronglyPredictable_piecewise_stoppingTime hτ P.control_predictable u₂.predictable
  control_mem := fun (t : ℝ≥0) (ω : Ω) ↦ by
    by_cases ht : WithTop.some t ≤ τ ω
    · simp only [ht, ↓reduceIte]; exact P.control_mem t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

/-- Natural discrete-time full-history filtration lifted to `ℝ≥0` via `⌊t⌋`. -/
noncomputable def pomdpFullFiltration (S₀ O₀ A₀ : Type*) [MeasurableSpace S₀] [MeasurableSpace O₀]
    [MeasurableSpace A₀] : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → S₀ × O₀ × A₀)) where
  seq t := MeasurableSpace.comap (Preorder.frestrictLe (Nat.floor (t : ℝ))) inferInstance
  mono' s t hst := by
    let hs := Nat.floor_le_floor (show (s : ℝ) ≤ (t : ℝ) from hst)
    have hcomp : Preorder.frestrictLe (π := fun _ : ℕ ↦ S₀ × O₀ × A₀) (Nat.floor (s : ℝ)) =
        Preorder.frestrictLe₂ hs ∘ Preorder.frestrictLe (Nat.floor (t : ℝ)) := rfl
    change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Preorder.measurable_frestrictLe₂ hs).comap_le
  le' t := (Preorder.measurable_frestrictLe (Nat.floor (t : ℝ))).comap_le

/-- Natural discrete-time observation-history filtration `(O₀, A₀)` lifted to `ℝ≥0` via `⌊t⌋`. -/
noncomputable def pomdpObsFiltration (S₀ O₀ A₀ : Type*) [MeasurableSpace S₀] [MeasurableSpace O₀]
    [MeasurableSpace A₀] : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → S₀ × O₀ × A₀)) where
  seq t := MeasurableSpace.comap
    (ControlledObservationProcess.obsHistoryOfTraj (S := S₀) (A := A₀) (O := O₀)
      (Nat.floor (t : ℝ))) inferInstance
  mono' s t hst := by
    let n := Nat.floor (s : ℝ)
    let m := Nat.floor (t : ℝ)
    have hnm : n ≤ m := Nat.floor_le_floor (show (s : ℝ) ≤ (t : ℝ) from hst)
    let proj : ControlledObservationProcess.ObsActionHistory (A := A₀) (O := O₀) m →
        ControlledObservationProcess.ObsActionHistory (A := A₀) (O := O₀) n :=
      fun h i ↦ h ⟨i.val, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.property) hnm)⟩
    have hproj : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hcomp : ControlledObservationProcess.obsHistoryOfTraj (S := S₀) (A := A₀) (O := O₀) n =
        proj ∘ ControlledObservationProcess.obsHistoryOfTraj (S := S₀) (A := A₀) (O := O₀) m := rfl
    change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' t := (ControlledObservationProcess.measurable_obsHistoryOfTraj (Nat.floor (t : ℝ))).comap_le

/-- The lifted observation filtration of a POMDP is always a subfiltration of its lifted full
history filtration. -/
theorem pomdpObsFiltration_le_full (S₀ O₀ A₀ : Type*) [MeasurableSpace S₀] [MeasurableSpace O₀]
    [MeasurableSpace A₀] :
    pomdpObsFiltration S₀ O₀ A₀ ≤ pomdpFullFiltration S₀ O₀ A₀ := by
  intro t
  have hcomp : ControlledObservationProcess.obsHistoryOfTraj (S := S₀) (A := A₀) (O := O₀)
      (Nat.floor (t : ℝ)) =
      ControlledObservationProcess.projObsHistory (Nat.floor (t : ℝ)) ∘
        Preorder.frestrictLe (Nat.floor (t : ℝ)) := rfl
  change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (ControlledObservationProcess.measurable_projObsHistory _).comap_le

/-- **Continuous-time embedding of a discrete-time POMDP (`ControlledObservationProcess`).**
The state and observation use the càdlàg embedding `t ↦ ω ⌊t⌋`, while the control uses the causal
left-continuous predictable embedding `t ↦ (ω (⌈t⌉ - 1)).2.2` (constant `A_k` on `(k, k + 1]`).
This produces a genuine continuous-time `PartialObsControlledProcess` with
`pomdpObsFiltration ≤ pomdpFullFiltration`. -/
noncomputable def ofDiscretePOMDP {S₀ O₀ A₀ : Type*}
    [MeasurableSpace S₀] [TopologicalSpace S₀] [TopologicalSpace.PseudoMetrizableSpace S₀]
    [SecondCountableTopology S₀]
    [MeasurableSpace O₀] [TopologicalSpace O₀] [TopologicalSpace.PseudoMetrizableSpace O₀]
    [SecondCountableTopology O₀]
    [MeasurableSpace A₀] [TopologicalSpace A₀] [TopologicalSpace.PseudoMetrizableSpace A₀]
    [SecondCountableTopology A₀]
    [BorelSpace S₀] [BorelSpace O₀] [BorelSpace A₀]
    (P : ControlledObservationProcess S₀ A₀ O₀)
    (ν : Measure S₀) [IsProbabilityMeasure ν]
    (π : ControlledObservationProcess.ObsActionPolicy (A := A₀) (O := O₀))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] :
    PartialObsControlledProcess (S := S₀) (O := O₀) (U := A₀)
      (pomdpFullFiltration S₀ O₀ A₀) (pomdpObsFiltration S₀ O₀ A₀)
      (P.trajectoryMeasure π ν) (Set.univ : Set A₀) where
  obs_le := pomdpObsFiltration_le_full S₀ O₀ A₀
  isProbability := inferInstance
  state := fun t ω ↦ (ω (Nat.floor (t : ℝ))).1
  observation := fun t ω ↦ (ω (Nat.floor (t : ℝ))).2.1
  control := fun t ω ↦ (ω (Nat.ceil (t : ℝ) - 1)).2.2
  state_progressive := by
    refine stronglyAdapted_isStronglyProgressive_of_rightContinuous (fun t ↦ ?_) (fun ω t ↦ ?_)
    · let n := Nat.floor (t : ℝ)
      let f : ControlledObservationProcess.FullHistory (S := S₀) (A := A₀) (O := O₀) n → S₀ :=
        fun h ↦ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
      have hf : Measurable f := measurable_fst.comp (measurable_pi_apply _)
      have hproj : Measurable[pomdpFullFiltration S₀ O₀ A₀ t]
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ S₀ × O₀ × A₀) n) :=
        fun _ hs ↦ ⟨_, hs, rfl⟩
      exact (hf.comp hproj).stronglyMeasurable
    · refine (continuousWithinAt_const (b := (ω (Nat.floor (t : ℝ))).1)).congr_of_eventuallyEq
        ?_ rfl
      have hlt : (t : ℝ) < (Nat.floor (t : ℝ) : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
      have hopen : IsOpen {s : ℝ≥0 | (s : ℝ) < (Nat.floor (t : ℝ) : ℝ) + 1} :=
        isOpen_lt NNReal.continuous_coe continuous_const
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt), self_mem_nhdsWithin] with s hs hge
      have hfl : Nat.floor (s : ℝ) = Nat.floor (t : ℝ) :=
        (Nat.floor_eq_iff (NNReal.coe_nonneg s)).mpr
          ⟨le_trans (Nat.floor_le (NNReal.coe_nonneg t)) (NNReal.coe_le_coe.mpr hge), hs⟩
      rw [hfl]
  observation_progressive := by
    refine stronglyAdapted_isStronglyProgressive_of_rightContinuous (fun t ↦ ?_) (fun ω t ↦ ?_)
    · let n := Nat.floor (t : ℝ)
      let f : ControlledObservationProcess.ObsActionHistory (A := A₀) (O := O₀) n → O₀ :=
        fun h ↦ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
      have hf : Measurable f := measurable_fst.comp (measurable_pi_apply _)
      have hproj : Measurable[pomdpObsFiltration S₀ O₀ A₀ t]
          (ControlledObservationProcess.obsHistoryOfTraj (S := S₀) (A := A₀) (O := O₀) n) :=
        fun _ hs ↦ ⟨_, hs, rfl⟩
      exact (hf.comp hproj).stronglyMeasurable
    · refine (continuousWithinAt_const (b := (ω (Nat.floor (t : ℝ))).2.1)).congr_of_eventuallyEq
        ?_ rfl
      have hlt : (t : ℝ) < (Nat.floor (t : ℝ) : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
      have hopen : IsOpen {s : ℝ≥0 | (s : ℝ) < (Nat.floor (t : ℝ) : ℝ) + 1} :=
        isOpen_lt NNReal.continuous_coe continuous_const
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt), self_mem_nhdsWithin] with s hs hge
      have hfl : Nat.floor (s : ℝ) = Nat.floor (t : ℝ) :=
        (Nat.floor_eq_iff (NNReal.coe_nonneg s)).mpr
          ⟨le_trans (Nat.floor_le (NNReal.coe_nonneg t)) (NNReal.coe_le_coe.mpr hge), hs⟩
      rw [hfl]
  control_predictable := by
    refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) (fun ω a ↦ ?_)
    · let n := Nat.ceil (t : ℝ) - 1
      have hn_le : n ≤ Nat.floor (t : ℝ) := by
        by_cases ht0 : (t : ℝ) = 0
        · simp [n, ht0]
        · have hceil : Nat.ceil (t : ℝ) ≤ Nat.floor (t : ℝ) + 1 :=
            Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le)
          omega
      let f : ControlledObservationProcess.ObsActionHistory (A := A₀) (O := O₀)
          (Nat.floor (t : ℝ)) → A₀ := fun h ↦ (h ⟨n, Finset.mem_Iic.mpr hn_le⟩).2
      have hf : Measurable f := measurable_snd.comp (measurable_pi_apply _)
      have hproj : Measurable[pomdpObsFiltration S₀ O₀ A₀ t]
          (ControlledObservationProcess.obsHistoryOfTraj (S := S₀) (A := A₀) (O := O₀)
            (Nat.floor (t : ℝ))) := fun _ hs ↦ ⟨_, hs, rfl⟩
      exact (hf.comp hproj).stronglyMeasurable
    · by_cases ha0 : a = 0
      · subst ha0
        have hempty : (𝓝[<] (0 : ℝ≥0)) = ⊥ :=
          nhdsLT_eq_bot_iff.mpr (Or.inl fun s ↦ (bot_le : (0 : ℝ≥0) ≤ s))
        simp only [ContinuousWithinAt, hempty, tendsto_bot]
      · have hapos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
        let k := Nat.ceil (a : ℝ) - 1
        have hcpos : 1 ≤ Nat.ceil (a : ℝ) :=
          Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ not_le_of_gt hapos (Nat.ceil_eq_zero.mp h0))
        have hk_lt : (k : ℝ) < (a : ℝ) := by
          have hsub : (k : ℝ) = (Nat.ceil (a : ℝ) : ℝ) - 1 := by
            change ((Nat.ceil (a : ℝ) - 1 : ℕ) : ℝ) = (Nat.ceil (a : ℝ) : ℝ) - 1
            rw [Nat.cast_sub hcpos, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hapos.le]
        have ha_le : (a : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have hceq : k + 1 = Nat.ceil (a : ℝ) := by omega
          rw [hceq]
          exact Nat.le_ceil (a : ℝ)
        refine (continuousWithinAt_const (b := (ω k).2.2)).congr_of_eventuallyEq ?_ rfl
        have hopen : IsOpen {s : ℝ≥0 | (k : ℝ) < (s : ℝ)} :=
          isOpen_lt continuous_const NNReal.continuous_coe
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hk_lt), self_mem_nhdsWithin]
          with s hs hlt
        have h1 : k < Nat.ceil (s : ℝ) := Nat.lt_ceil.mpr hs
        have h2 : Nat.ceil (s : ℝ) ≤ k + 1 := Nat.ceil_le.mpr (le_trans hlt.le ha_le)
        have hceq : Nat.ceil (s : ℝ) - 1 = k := by omega
        rw [hceq]
  control_mem := fun _ _ ↦ Set.mem_univ _

/-- **Continuous-time embedding of a discrete-time POMDP preserves partial observability.**
The embedded latent state is `pomdpFullFiltration`-progressive while both the observation and
the causal left-continuous control are measurable in `pomdpObsFiltration ≤ pomdpFullFiltration`.
This differs from Chapter 10 of [kallenberg2021] by directly coupling the discrete Ionescu–Tulcea
POMDP trajectory measure to the continuous-time progressive/predictable filtration framework. -/
@[main_result, cite kallenberg2021 "Chapter 10, Section on filtrations and jump processes"
  (relation := adapted)]
theorem ofDiscretePOMDP_measurable {S₀ O₀ A₀ : Type*}
    [MeasurableSpace S₀] [TopologicalSpace S₀] [TopologicalSpace.PseudoMetrizableSpace S₀]
    [SecondCountableTopology S₀]
    [MeasurableSpace O₀] [TopologicalSpace O₀] [TopologicalSpace.PseudoMetrizableSpace O₀]
    [SecondCountableTopology O₀]
    [MeasurableSpace A₀] [TopologicalSpace A₀] [TopologicalSpace.PseudoMetrizableSpace A₀]
    [SecondCountableTopology A₀]
    [BorelSpace S₀] [BorelSpace O₀] [BorelSpace A₀]
    (P : ControlledObservationProcess S₀ A₀ O₀)
    (ν : Measure S₀) [IsProbabilityMeasure ν]
    (π : ControlledObservationProcess.ObsActionPolicy (A := A₀) (O := O₀))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] :
    let Q := ofDiscretePOMDP P ν π
    pomdpObsFiltration S₀ O₀ A₀ ≤ pomdpFullFiltration S₀ O₀ A₀ ∧
    IsStronglyProgressive (pomdpFullFiltration S₀ O₀ A₀) Q.state ∧
    IsStronglyProgressive (pomdpObsFiltration S₀ O₀ A₀) Q.observation ∧
    IsStronglyPredictable (pomdpObsFiltration S₀ O₀ A₀) Q.control :=
  let Q := ofDiscretePOMDP P ν π
  ⟨Q.obs_le, Q.state_progressive, Q.observation_progressive, Q.control_predictable⟩

end PartialObsControlledProcess

/-! ### Càdlàg controlled stochastic processes -/

/-- **16.01 Càdlàg controlled stochastic process.**
A filtered probability space carrying a càdlàg strongly adapted state trajectory `state` in an
arbitrary pseudometrizable space `S` and a strongly predictable `U_set`-valued control process. -/
structure CadlagControlledProcess {Ω S U : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [TopologicalSpace U]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (U_set : Set U) where
  /-- Ambient probability measure condition. -/
  isProbability : IsProbabilityMeasure μ
  /-- State trajectory `X_t(ω)`. -/
  state : ℝ≥0 → Ω → S
  /-- Control process `u_t(ω)`. -/
  control : ℝ≥0 → Ω → U
  /-- Adaptedness of the state trajectory. -/
  state_adapted : StronglyAdapted ℱ state
  /-- Every path of the state trajectory is càdlàg. -/
  state_cadlag : ∀ ω, IsCadlag (state · ω)
  /-- Predictability of the control process. -/
  control_predictable : IsStronglyPredictable ℱ control
  /-- Pointwise admissibility of the control values. -/
  control_mem : ∀ t ω, control t ω ∈ U_set

namespace CadlagControlledProcess

variable {Ω S U : Type*} [mΩ : MeasurableSpace Ω]
  [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
  [TopologicalSpace U]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} {U_set : Set U}

/-- Every càdlàg strongly adapted state process is automatically strongly progressive (no
completeness assumption required). -/
theorem state_progressive (P : CadlagControlledProcess (S := S) ℱ μ U_set) :
    IsStronglyProgressive ℱ P.state :=
  stronglyAdapted_isStronglyProgressive_of_rightContinuous P.state_adapted
    (fun ω t ↦ continuousWithinAt_Ioi_iff_Ici.mp ((P.state_cadlag ω).isRightContinuous t))

/-- View a càdlàg controlled process as a general `ControlledStochasticProcess`. -/
def toControlledProcess (P : CadlagControlledProcess (S := S) ℱ μ U_set) :
    ControlledStochasticProcess (S := S) ℱ μ U_set where
  isProbability := P.isProbability
  state := P.state
  control := P.control
  state_progressive := P.state_progressive
  control_progressive := P.control_predictable.isStronglyProgressive
  control_mem := P.control_mem

/-- For real-valued states, the càdlàg trajectory is strongly optional. -/
theorem state_optional (P : CadlagControlledProcess (S := ℝ) ℱ μ U_set) :
    IsStronglyOptional ℱ P.state :=
  isStronglyOptional_of_cadlag P.state_adapted P.state_cadlag

/-- **Local finiteness of large jumps on every compact horizon `[0, T]`.**
Every path of a càdlàg controlled process taking values in a uniform space has only finitely many
jumps exceeding any entourage `v ∈ uniformity S` on `[0, T]`. -/
theorem finite_largeJumps_on_Iic {S' : Type*} [UniformSpace S']
    [TopologicalSpace.PseudoMetrizableSpace S']
    (P : CadlagControlledProcess (S := S') ℱ μ U_set)
    (T : ℝ≥0) (ω : Ω) {v : Set (S' × S')} (hv : v ∈ uniformity S') :
    (largeLeftJumpSet (fun t : Set.Iic T ↦ P.state t.val ω) v).Finite := by
  have hc : IsCadlag (fun t : Set.Iic T ↦ P.state t.val ω) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · refine ((P.state_cadlag ω).isRightContinuous t.val).comp
        continuous_subtype_val.continuousWithinAt
        fun s hs ↦ hs
    · obtain ⟨l, hl⟩ := (P.state_cadlag ω).tendsto_nhdsLT t.val
      refine ⟨l, hl.comp ?_⟩
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs
  have : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp
    (by
      have heq : Set.Iic T = Set.Icc (0 : ℝ≥0) T := Set.Icc_bot.symm
      rw [heq]; exact isCompact_Icc)
  exact hc.finite_largeLeftJumpSet hv

end CadlagControlledProcess

/-! ### Compensated Poisson–Lévy drivers and controlled simple stochastic integrals -/

/-- **16.01 Compensated Poisson–Lévy counting martingale driver.**
A nondecreasing càdlàg adapted counting process `count : ℝ≥0 → Ω → ℕ` with intensity `rate : ℝ≥0`
whose compensated process `M_t = count_t - rate * t` is an `L²` martingale with predictable
quadratic variation `⟨M⟩_t = rate * t` (i.e., `M_t² - rate * t` is a martingale). -/
structure CompensatedPoissonDriver {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (rate : ℝ≥0) where
  /-- Ambient probability measure condition. -/
  isProbability : IsProbabilityMeasure μ
  /-- Counting process `N_t(ω)`. -/
  count : ℝ≥0 → Ω → ℕ
  /-- `N_0 = 0`. -/
  count_zero : ∀ ω, count 0 ω = 0
  /-- Nondecreasing paths. -/
  count_mono : ∀ ω, Monotone (count · ω)
  /-- Càdlàg paths. -/
  count_cadlag : ∀ ω, IsCadlag (fun t ↦ (count t ω : ℝ))
  /-- Adaptedness to `ℱ`. -/
  count_adapted : StronglyAdapted ℱ (fun t ω ↦ (count t ω : ℝ))
  /-- Martingale property of the compensated process `M_t = N_t - rate * t`. -/
  isMartingale : Martingale (fun t ω ↦ (count t ω : ℝ) - (rate : ℝ) * (t : ℝ)) ℱ μ
  /-- Square integrability of `M_t` at every time `t`. -/
  integrable_sq : ∀ t : ℝ≥0,
    Integrable (fun ω ↦ ((count t ω : ℝ) - (rate : ℝ) * (t : ℝ)) ^ 2) μ
  /-- Predictable quadratic variation martingale property: `M_t² - rate * t` is a martingale. -/
  isMartingale_quadVar : Martingale
    (fun t ω ↦ ((count t ω : ℝ) - (rate : ℝ) * (t : ℝ)) ^ 2 - (rate : ℝ) * (t : ℝ)) ℱ μ

namespace CompensatedPoissonDriver

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {rate : ℝ≥0} (D : CompensatedPoissonDriver ℱ μ rate)

/-- The compensated Poisson martingale `M_t(ω) = N_t(ω) - rate * t`. -/
def comp (t : ℝ≥0) (ω : Ω) : ℝ := (D.count t ω : ℝ) - (rate : ℝ) * (t : ℝ)

theorem comp_zero (ω : Ω) : D.comp 0 ω = 0 := by simp [comp, D.count_zero]

theorem comp_adapted : StronglyAdapted ℱ D.comp := D.isMartingale.stronglyAdapted

theorem comp_cadlag (ω : Ω) : IsCadlag (D.comp · ω) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ((D.count_cadlag ω).isRightContinuous t).sub
      ((continuous_const.mul NNReal.continuous_coe).continuousAt.continuousWithinAt)
  · obtain ⟨l, hl⟩ := (D.count_cadlag ω).tendsto_nhdsLT t
    exact ⟨l - (rate : ℝ) * (t : ℝ),
      hl.sub (((continuous_const.mul NNReal.continuous_coe).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)⟩

theorem comp_progressive : IsStronglyProgressive ℱ D.comp :=
  stronglyAdapted_isStronglyProgressive_of_rightContinuous D.comp_adapted
    (fun ω t ↦ continuousWithinAt_Ioi_iff_Ici.mp ((D.comp_cadlag ω).isRightContinuous t))

theorem integrable_comp (t : ℝ≥0) : Integrable (D.comp t) μ :=
  D.isMartingale.integrable t

/-- Conditional expectation of any increment `M_t - M_s` (`s ≤ t`) given `ℱ s` is `0` a.e. -/
theorem condExp_comp_sub {s t : ℝ≥0} (hst : s ≤ t) :
    μ[fun ω ↦ D.comp t ω - D.comp s ω | ℱ s] =ᵐ[μ] 0 := by
  have := D.isProbability
  have hsub := condExp_sub (D.integrable_comp t) (D.integrable_comp s) (ℱ s)
  have hm := D.isMartingale.condExp_ae_eq hst
  have hown : μ[D.comp s | ℱ s] = D.comp s :=
    condExp_of_stronglyMeasurable (ℱ.le s) (D.comp_adapted s) (D.integrable_comp s)
  filter_upwards [hsub, hm] with ω h1 h2
  change μ[D.comp t - D.comp s | ℱ s] ω = 0
  have h1' : μ[D.comp t - D.comp s | ℱ s] ω = μ[D.comp t | ℱ s] ω - μ[D.comp s | ℱ s] ω := h1
  have h2' : μ[D.comp t | ℱ s] ω = D.comp s ω := h2
  rw [h1', hown, h2', sub_self]

/-- Conditional variance identity: `E[(M_t - M_s)² | ℱ_s] = rate * (t - s)` a.e. -/
theorem condExp_comp_sub_sq {s t : ℝ≥0} (hst : s ≤ t) :
    μ[fun ω ↦ (D.comp t ω - D.comp s ω) ^ 2 | ℱ s] =ᵐ[μ]
      fun _ ↦ (rate : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  have := D.isProbability
  have hsq_t : Integrable (fun ω ↦ (D.comp t ω) ^ 2) μ := D.integrable_sq t
  have hsq_s : Integrable (fun ω ↦ (D.comp s ω) ^ 2) μ := D.integrable_sq s
  have hinc_sq : Integrable (fun ω ↦ (D.comp t ω - D.comp s ω) ^ 2) μ := by
    refine Integrable.mono' ((hsq_t.const_mul 2).add (hsq_s.const_mul 2))
      (((D.comp_adapted t).sub ((D.comp_adapted s).mono (ℱ.mono hst))).pow 2
        |>.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖(D.comp t ω - D.comp s ω) ^ 2‖ ≤ 2 * (D.comp t ω) ^ 2 + 2 * (D.comp s ω) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (D.comp t ω + D.comp s ω)])
  have hcross : Integrable (fun ω ↦ D.comp s ω * (D.comp t ω - D.comp s ω)) μ :=
    Integrable.mono' (hsq_s.add hinc_sq)
      (((D.comp_adapted s).mono (ℱ.le s)).mul
        (((D.comp_adapted t).sub ((D.comp_adapted s).mono (ℱ.mono hst))).mono
          (ℱ.le t))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖D.comp s ω * (D.comp t ω - D.comp s ω)‖ ≤
          (D.comp s ω) ^ 2 + (D.comp t ω - D.comp s ω) ^ 2
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (D.comp s ω), sq_abs (D.comp t ω - D.comp s ω),
          sq_nonneg (|D.comp s ω| - |D.comp t ω - D.comp s ω|)])
  have hqv := D.isMartingale_quadVar.condExp_ae_eq hst
  have hqv_sub := condExp_sub hsq_t (integrable_const ((rate : ℝ) * (t : ℝ))) (ℱ s)
  have hce_t : μ[fun ω ↦ (D.comp t ω) ^ 2 | ℱ s] =ᵐ[μ]
      fun ω ↦ (D.comp s ω) ^ 2 + (rate : ℝ) * ((t : ℝ) - (s : ℝ)) := by
    filter_upwards [hqv, hqv_sub] with ω h1 h2
    have h2' : μ[fun ω ↦ (D.comp t ω) ^ 2 - (rate : ℝ) * (t : ℝ) | ℱ s] ω =
        μ[fun ω ↦ (D.comp t ω) ^ 2 | ℱ s] ω -
        μ[fun _ : Ω ↦ (rate : ℝ) * (t : ℝ) | ℱ s] ω := h2
    have hc : μ[fun _ : Ω ↦ (rate : ℝ) * (t : ℝ) | ℱ s] ω = (rate : ℝ) * (t : ℝ) := by
      simp [condExp_const (ℱ.le s)]
    have h1' : μ[fun ω ↦ (D.comp t ω) ^ 2 - (rate : ℝ) * (t : ℝ) | ℱ s] ω =
        (D.comp s ω) ^ 2 - (rate : ℝ) * (s : ℝ) := h1
    linarith [h1', h2', hc]
  have hce_cross : μ[fun ω ↦ D.comp s ω * (D.comp t ω - D.comp s ω) | ℱ s] =ᵐ[μ] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (D.comp_adapted s)
      (show Integrable (D.comp s * fun ω ↦ D.comp t ω - D.comp s ω) μ from hcross)
      ((D.integrable_comp t).sub (D.integrable_comp s))
    filter_upwards [hpull, D.condExp_comp_sub hst] with ω h1 h2
    have h1' : μ[fun ω ↦ D.comp s ω * (D.comp t ω - D.comp s ω) | ℱ s] ω =
        D.comp s ω * μ[fun ω ↦ D.comp t ω - D.comp s ω | ℱ s] ω := h1
    have h2' : μ[fun ω ↦ D.comp t ω - D.comp s ω | ℱ s] ω = 0 := h2
    rw [h1', h2', mul_zero]; rfl
  have hexpand : (fun ω ↦ (D.comp t ω - D.comp s ω) ^ 2) =
      fun ω ↦ ((D.comp t ω) ^ 2 - (D.comp s ω) ^ 2) -
        2 * (D.comp s ω * (D.comp t ω - D.comp s ω)) := by
    ext ω; ring
  rw [hexpand]
  have hce1 := condExp_sub (hsq_t.sub hsq_s) (hcross.const_mul 2) (ℱ s)
  have hce2 := condExp_sub hsq_t hsq_s (ℱ s)
  have hce3 :=
    condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ D.comp s ω * (D.comp t ω - D.comp s ω)) (ℱ s)
  have hown_s : μ[fun ω ↦ (D.comp s ω) ^ 2 | ℱ s] = fun ω ↦ (D.comp s ω) ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le s) ((D.comp_adapted s).pow 2) hsq_s
  filter_upwards [hce1, hce2, hce3, hce_t, hce_cross] with ω e1 e2 e3 et ec
  have e1' : μ[fun ω ↦ ((D.comp t ω) ^ 2 - (D.comp s ω) ^ 2) -
      2 * (D.comp s ω * (D.comp t ω - D.comp s ω)) | ℱ s] ω =
      μ[fun ω ↦ (D.comp t ω) ^ 2 - (D.comp s ω) ^ 2 | ℱ s] ω -
      μ[fun ω ↦ 2 * (D.comp s ω * (D.comp t ω - D.comp s ω)) | ℱ s] ω := e1
  have e2' : μ[fun ω ↦ (D.comp t ω) ^ 2 - (D.comp s ω) ^ 2 | ℱ s] ω =
      μ[fun ω ↦ (D.comp t ω) ^ 2 | ℱ s] ω - μ[fun ω ↦ (D.comp s ω) ^ 2 | ℱ s] ω := e2
  have e3' : μ[fun ω ↦ 2 * (D.comp s ω * (D.comp t ω - D.comp s ω)) | ℱ s] ω =
      2 * μ[fun ω ↦ D.comp s ω * (D.comp t ω - D.comp s ω) | ℱ s] ω := e3
  have ec' : μ[fun ω ↦ D.comp s ω * (D.comp t ω - D.comp s ω) | ℱ s] ω = 0 := ec
  rw [e1', e2', e3', hown_s, et, ec']
  ring

/-- **Controlled predictable simple stochastic integral against `M_t = N_t - rate * t`.**
For a monotone time grid `t₀ ≤ t₁ ≤ … ≤ t_n` and predictable coefficients `H_k`
(`ℱ_{t_k}`-measurable),
`poissonSimpleIntegral D t H ω = ∑_{k=0}^{n-1} H_k(ω) * (M_{t_{k+1}}(ω) - M_{t_k}(ω))`. -/
def poissonSimpleIntegral {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (H : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin n, H k ω * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω)

/-- Auxiliary: integrability of a bounded `ℱ_s`-measurable factor times a compensated increment. -/
private lemma integrable_mul_inc {s t : ℝ≥0} (hst : s ≤ t) {h : Ω → ℝ} {C : ℝ}
    (hh : StronglyMeasurable[ℱ s] h) (hbd : ∀ ω, ‖h ω‖ ≤ C) :
    Integrable (fun ω ↦ h ω * (D.comp t ω - D.comp s ω)) μ := by
  have := D.isProbability
  have hinc : Integrable (fun ω ↦ D.comp t ω - D.comp s ω) μ :=
    (D.integrable_comp t).sub (D.integrable_comp s)
  have hm : StronglyMeasurable (fun ω ↦ h ω * (D.comp t ω - D.comp s ω)) :=
    (hh.mono (ℱ.le s)).mul
      (((D.comp_adapted t).sub ((D.comp_adapted s).mono (ℱ.mono hst))).mono (ℱ.le t))
  exact Integrable.mono' (hinc.norm.const_mul (max C 0)) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hbd ω).trans (le_max_left C 0)) (abs_nonneg _))

/-- Auxiliary: integrability of a bounded `ℱ_s`-measurable factor times a squared increment. -/
private lemma integrable_mul_inc_sq {s t : ℝ≥0} (hst : s ≤ t) {h : Ω → ℝ} {C : ℝ}
    (hh : StronglyMeasurable[ℱ s] h) (hbd : ∀ ω, ‖h ω‖ ≤ C) :
    Integrable (fun ω ↦ h ω * (D.comp t ω - D.comp s ω) ^ 2) μ := by
  have := D.isProbability
  have hsq_t : Integrable (fun ω ↦ (D.comp t ω) ^ 2) μ := D.integrable_sq t
  have hsq_s : Integrable (fun ω ↦ (D.comp s ω) ^ 2) μ := D.integrable_sq s
  have hinc_sq : Integrable (fun ω ↦ (D.comp t ω - D.comp s ω) ^ 2) μ := by
    refine Integrable.mono' ((hsq_t.const_mul 2).add (hsq_s.const_mul 2))
      ((((D.comp_adapted t).sub ((D.comp_adapted s).mono (ℱ.mono hst))).pow 2).mono
        (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖(D.comp t ω - D.comp s ω) ^ 2‖ ≤ 2 * (D.comp t ω) ^ 2 + 2 * (D.comp s ω) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (D.comp t ω + D.comp s ω)])
  have hm : StronglyMeasurable (fun ω ↦ h ω * (D.comp t ω - D.comp s ω) ^ 2) :=
    (hh.mono (ℱ.le s)).mul
      ((((D.comp_adapted t).sub ((D.comp_adapted s).mono (ℱ.mono hst))).pow 2).mono (ℱ.le t))
  exact Integrable.mono' (hinc_sq.const_mul (max C 0)) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (D.comp t ω - D.comp s ω))]
      exact mul_le_mul_of_nonneg_right ((hbd ω).trans (le_max_left C 0)) (sq_nonneg _))

/-- **Zero-mean martingale property of the controlled compensated Poisson simple integral.**
For any monotone grid `t` and bounded predictable step control `H` (`H_k` is `ℱ_{t_k}`-measurable),
`∫ ω, poissonSimpleIntegral D t H ω ∂μ = 0`. This differs from Chapter 10 of [kallenberg2021] by
applying directly to the abstract `CompensatedPoissonDriver` interface. -/
@[main_result, cite kallenberg2021 "Chapter 10, compensated Poisson integrals"
  (relation := adapted)]
theorem integral_poissonSimpleIntegral_eq_zero {n : ℕ}
    {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {H : Fin n → Ω → ℝ}
    (hH_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (H k))
    (hH_bd : ∀ k, ∃ C : ℝ, ∀ ω, ‖H k ω‖ ≤ C) :
    ∫ ω, D.poissonSimpleIntegral t H ω ∂μ = 0 := by
  have := D.isProbability
  have hint (k : Fin n) :
      Integrable (fun ω ↦ H k ω * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω)) μ := by
    obtain ⟨C, hC⟩ := hH_bd k
    exact D.integrable_mul_inc (ht (Fin.castSucc_le_succ k)) (hH_meas k) hC
  unfold poissonSimpleIntegral
  rw [integral_finsetSum _ (fun k _ ↦ hint k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hle : t k.castSucc ≤ t k.succ := ht (Fin.castSucc_le_succ k)
  rw [← integral_condExp (ℱ.le (t k.castSucc))]
  have hpull := condExp_mul_of_stronglyMeasurable_left (hH_meas k)
    (show Integrable (H k * fun ω ↦ D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) μ from hint k)
    ((D.integrable_comp (t k.succ)).sub (D.integrable_comp (t k.castSucc)))
  have hzero : μ[fun ω ↦ H k ω * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) |
      ℱ (t k.castSucc)] =ᵐ[μ] 0 := by
    filter_upwards [hpull, D.condExp_comp_sub hle] with ω h1 h2
    have h1' : μ[fun ω ↦ H k ω * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) |
        ℱ (t k.castSucc)] ω =
        H k ω * μ[fun ω ↦ D.comp (t k.succ) ω - D.comp (t k.castSucc) ω |
        ℱ (t k.castSucc)] ω := h1
    have h2' : μ[fun ω ↦ D.comp (t k.succ) ω - D.comp (t k.castSucc) ω |
        ℱ (t k.castSucc)] ω = 0 := h2
    rw [h1', h2', mul_zero]; rfl
  rw [integral_congr_ae hzero]
  simp

/-- **Exact Itô–Lévy isometry for the controlled compensated Poisson simple integral:**
`∫ (∑_k H_k (M_{t_{k+1}} - M_{t_k}))² dμ = rate * ∑_k (t_{k+1} - t_k) ∫ H_k² dμ`.
This differs from Chapter 10 of [kallenberg2021] by applying directly to the abstract
`CompensatedPoissonDriver` interface over any filtered probability space. -/
@[main_result, cite kallenberg2021 "Chapter 10, compensated Poisson isometry"
  (relation := adapted)]
theorem poissonSimpleIntegral_isometry {n : ℕ}
    {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {H : Fin n → Ω → ℝ}
    (hH_meas : ∀ k, StronglyMeasurable[ℱ (t k.castSucc)] (H k))
    (hH_bd : ∀ k, ∃ C : ℝ, ∀ ω, ‖H k ω‖ ≤ C) :
    ∫ ω, (D.poissonSimpleIntegral t H ω) ^ 2 ∂μ =
      (rate : ℝ) * ∑ k : Fin n, ((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
        ∫ ω, (H k ω) ^ 2 ∂μ := by
  have := D.isProbability
  let term (k : Fin n) (ω : Ω) : ℝ := H k ω * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω)
  have hterm_meas (k : Fin n) : StronglyMeasurable[ℱ (t k.succ)] (term k) := by
    have hm1 := (hH_meas k).mono (ℱ.mono (ht (Fin.castSucc_le_succ k)))
    have hm2 := (D.comp_adapted (t k.succ)).sub
      ((D.comp_adapted (t k.castSucc)).mono (ℱ.mono (ht (Fin.castSucc_le_succ k))))
    exact hm1.mul hm2
  have hterm_sq_int (k : Fin n) : Integrable (fun ω ↦ (term k ω) ^ 2) μ := by
    obtain ⟨C, hC⟩ := hH_bd k
    have heq : (fun ω ↦ (term k ω) ^ 2) =
        fun ω ↦ (H k ω) ^ 2 * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 := by
      ext ω; simp [term]; ring
    rw [heq]
    exact D.integrable_mul_inc_sq (ht (Fin.castSucc_le_succ k))
      ((hH_meas k).pow 2) (C := (max C 0) ^ 2) fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |H k ω| ≤ max C 0 := by
        simpa [Real.norm_eq_abs] using (hC ω).trans (le_max_left C 0)
      nlinarith [sq_abs (H k ω), abs_nonneg (H k ω)]
  have hcross_int (j k : Fin n) : Integrable (fun ω ↦ term j ω * term k ω) μ := by
    refine Integrable.mono' ((hterm_sq_int j).add (hterm_sq_int k))
      (((hterm_meas j).mono (ℱ.le _)).mul ((hterm_meas k).mono (ℱ.le _))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        change ‖term j ω * term k ω‖ ≤ (term j ω) ^ 2 + (term k ω) ^ 2
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (term j ω), sq_abs (term k ω), sq_nonneg (|term j ω| - |term k ω|)])
  have horth {j k : Fin n} (hjk : j < k) : ∫ ω, term j ω * term k ω ∂μ = 0 := by
    have hle_jk : t j.succ ≤ t k.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hjk)
    have hle_k : t k.castSucc ≤ t k.succ := ht (Fin.castSucc_le_succ k)
    have hf_meas : StronglyMeasurable[ℱ (t k.castSucc)] (fun ω ↦ term j ω * H k ω) :=
      ((hterm_meas j).mono (ℱ.mono hle_jk)).mul (hH_meas k)
    have heq : (fun ω ↦ term j ω * term k ω) =
        fun ω ↦ (term j ω * H k ω) * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) := by
      ext ω; simp [term]; ring
    rw [heq, ← integral_condExp (ℱ.le (t k.castSucc))]
    have hcross_eq : Integrable
        ((fun ω ↦ term j ω * H k ω) *
          (D.comp (t k.succ) - D.comp (t k.castSucc))) μ := by
      have h := hcross_int j k
      rw [heq] at h
      exact h
    have hpull := condExp_mul_of_stronglyMeasurable_left hf_meas hcross_eq
      ((D.integrable_comp (t k.succ)).sub (D.integrable_comp (t k.castSucc)))
    have hzero : μ[fun ω ↦ (term j ω * H k ω) * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) |
        ℱ (t k.castSucc)] =ᵐ[μ] 0 := by
      filter_upwards [hpull, D.condExp_comp_sub hle_k] with ω h1 h2
      have h1' : μ[fun ω ↦ (term j ω * H k ω) *
          (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) | ℱ (t k.castSucc)] ω =
          (term j ω * H k ω) * μ[fun ω ↦ D.comp (t k.succ) ω - D.comp (t k.castSucc) ω |
          ℱ (t k.castSucc)] ω := h1
      have h2' : μ[fun ω ↦ D.comp (t k.succ) ω - D.comp (t k.castSucc) ω |
          ℱ (t k.castSucc)] ω = 0 := h2
      rw [h1', h2', mul_zero]; rfl
    rw [integral_congr_ae hzero]
    simp
  have hdiag (k : Fin n) : ∫ ω, (term k ω) ^ 2 ∂μ =
      (rate : ℝ) * ((t k.succ : ℝ) - (t k.castSucc : ℝ)) * ∫ ω, (H k ω) ^ 2 ∂μ := by
    have hle_k : t k.castSucc ≤ t k.succ := ht (Fin.castSucc_le_succ k)
    have heq : (fun ω ↦ (term k ω) ^ 2) =
        fun ω ↦ (H k ω) ^ 2 * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 := by
      ext ω; simp [term]; ring
    have hinc_sq : Integrable (fun ω ↦ (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2) μ := by
      refine Integrable.mono' ((D.integrable_sq (t k.succ) |>.const_mul 2).add
          (D.integrable_sq (t k.castSucc) |>.const_mul 2))
        ((((D.comp_adapted (t k.succ)).sub
          ((D.comp_adapted (t k.castSucc)).mono (ℱ.mono hle_k))).pow 2).mono
          (ℱ.le _)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          change ‖(D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2‖ ≤
            2 * (D.comp (t k.succ) ω) ^ 2 + 2 * (D.comp (t k.castSucc) ω) ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (D.comp (t k.succ) ω + D.comp (t k.castSucc) ω)])
    rw [heq, ← integral_condExp (ℱ.le (t k.castSucc))]
    have hpull := condExp_mul_of_stronglyMeasurable_left ((hH_meas k).pow 2)
      (by
        have h := hterm_sq_int k
        rw [heq] at h
        exact h)
      hinc_sq
    have hce : μ[fun ω ↦ (H k ω) ^ 2 * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 |
        ℱ (t k.castSucc)] =ᵐ[μ]
        fun ω ↦ ((rate : ℝ) * ((t k.succ : ℝ) - (t k.castSucc : ℝ))) * (H k ω) ^ 2 := by
      filter_upwards [hpull, D.condExp_comp_sub_sq hle_k] with ω h1 h2
      have h1' : μ[fun ω ↦ (H k ω) ^ 2 * (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 |
          ℱ (t k.castSucc)] ω =
          (H k ω) ^ 2 * μ[fun ω ↦ (D.comp (t k.succ) ω - D.comp (t k.castSucc) ω) ^ 2 |
          ℱ (t k.castSucc)] ω := h1
      rw [h1', h2, mul_comm]
    rw [integral_congr_ae hce, integral_const_mul]
  have hexpand : (fun ω ↦ (D.poissonSimpleIntegral t H ω) ^ 2) =
      fun ω ↦ ∑ j : Fin n, ∑ k : Fin n, term j ω * term k ω := by
    ext ω
    unfold poissonSimpleIntegral
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  rw [hexpand, integral_finsetSum _ (fun j _ ↦
    integrable_finsetSum _ (fun k _ ↦ hcross_int j k))]
  have hsum_eq : ∑ j : Fin n, ∫ ω, ∑ k : Fin n, term j ω * term k ω ∂μ =
      ∑ j : Fin n, ∫ ω, (term j ω) ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ (fun k _ ↦ hcross_int j k)]
    rw [Finset.sum_eq_single j]
    · simp only [sq]
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hcomm : (fun ω ↦ term j ω * term k ω) = fun ω ↦ term k ω * term j ω := by
          ext ω; ring
        rw [hcomm, horth hlt]
      · exact horth hgt
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hdiag k]; ring

end CompensatedPoissonDriver

/-- **16.01 Compensated Poisson–Lévy controlled stochastic process.**
Pairs a `CompensatedPoissonDriver` (`M_t = N_t - rate * t`) with a càdlàg controlled state
trajectory and a strongly predictable `U_set`-valued control process. -/
structure CompensatedPoissonControlProcess {Ω S U : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [TopologicalSpace U]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (rate : ℝ≥0) (U_set : Set U)
    extends CadlagControlledProcess (S := S) ℱ μ U_set where
  /-- Underlying compensated Poisson counting martingale driver. -/
  driver : CompensatedPoissonDriver ℱ μ rate

end OptimizationDynamics.OptimalControl.Stochastic
