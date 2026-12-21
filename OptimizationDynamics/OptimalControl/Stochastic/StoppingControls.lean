/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.AdmissibleControl
import OptimizationDynamics.Meta.Provenance

/-! # Stopping-time concatenation and general `Lᵖ` / locally integrable controls (`16.02`)

This module extends `AdmissibleControl.lean` to cover general adapted admissible control classes
for stochastic optimal control (`16.02`):

* **Stopping-time random concatenation closure:** for any `ℱ`-stopping time `τ : Ω → WithTop ℝ≥0`
  and any two strongly predictable (or strongly progressive) controls `u₁, u₂`, the concatenated
  control `fun t ω ↦ if WithTop.some t ≤ τ ω then u₁ t ω else u₂ t ω` remains strongly
  predictable (respectively strongly progressive) and preserves pointwise admissibility `U_set`
  and `Lᵖ` integrability for every `p : ℝ≥0∞`.
* **General `Lᵖ` predictable admissible controls (`PredictableLpControl ℱ μ T p U_set`):** arbitrary
  exponent `p : ℝ≥0∞` (`1 ≤ p ≤ ∞`, including `L¹`, `L²`, and `L^∞`) and arbitrary normed control
  space `U` over any filtered probability space `(Ω, mΩ, ℱ, μ)`. Closed under constants, convex
  combinations, deterministic and stopping-time concatenation, exponent monotonicity `p₂ ≤ p₁`,
  and bounded-control embedding.
* **Unbounded locally `Lᵖ` predictable admissible controls (`LocallyLpControl ℱ μ p U_set`):**
  predictable `U_set`-valued controls that are `MemLp` on every finite horizon `[0, T]` with no
  global bound or global integrability requirement.
* **Wiener-space lifting:** `WienerAdmissibleControl.concatStoppingTime` closes the existing
  `WienerAdmissibleControl` class under random stopping-time concatenation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.FilteredIto.CommonPredictable (trimMeasureT)

/-- Helper: the closed stochastic interval `{(t, ω) | t ≤ τ ω}` is predictable for any
`ℱ`-stopping time `τ`. -/
private lemma predictable_set_le_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | WithTop.some p.1 ≤ τ p.2} := by
  let f : ℝ≥0 → Ω → ℝ := fun t ↦ {ω | WithTop.some t ≤ τ ω}.indicator fun _ ↦ 1
  have hf : IsStronglyPredictable ℱ f := by
    refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) fun ω a ↦ ?_
    · exact stronglyMeasurable_const.indicator (hτ.measurableSet_ge t)
    · exact continuousWithinAt_indicator_coe_le (τ ω) (1 : ℝ) a
  have heq : {p : ℝ≥0 × Ω | WithTop.some p.1 ≤ τ p.2} = Function.uncurry f ⁻¹' {1} := by
    ext ⟨t, ω⟩
    change WithTop.some t ≤ τ ω ↔ f t ω = 1
    by_cases hp : WithTop.some t ≤ τ ω <;> simp [f]
  rw [heq]
  exact hf.measurable (measurableSet_singleton 1)

/-- Helper: `ω ↦ min (τ ω) (WithTop.some T)` is `ℱ T`-measurable for any `ℱ`-stopping time `τ`. -/
private lemma measurable_min_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    Measurable[ℱ T] (fun ω ↦ min (τ ω) (WithTop.some T)) := by
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha : WithTop.some T ≤ a
  · have heq : (fun ω ↦ min (τ ω) (WithTop.some T)) ⁻¹' Set.Iic a = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ (min_le_right _ _).trans ha
    rw [heq]; exact @MeasurableSet.univ Ω (ℱ T)
  · rcases a with _ | t
    · exact False.elim (ha le_top)
    · have htT : t ≤ T := le_of_not_ge fun h ↦ ha (WithTop.coe_le_coe.mpr h)
      have heq : (fun ω ↦ min (τ ω) (WithTop.some T)) ⁻¹' Set.Iic (WithTop.some t) =
          {ω | τ ω ≤ WithTop.some t} := by
        ext ω
        change min (τ ω) (WithTop.some T) ≤ WithTop.some t ↔ τ ω ≤ WithTop.some t
        constructor
        · intro h
          rcases min_le_iff.mp h with h1 | h2
          · exact h1
          · have hteq : t = T := le_antisymm htT (WithTop.coe_le_coe.mp h2)
            subst hteq
            exact False.elim (ha le_rfl)
        · intro h; exact (min_le_left _ _).trans h
      change MeasurableSet[ℱ T]
        ((fun ω ↦ min (τ ω) (WithTop.some T)) ⁻¹' Set.Iic (WithTop.some t))
      rw [heq]
      exact ℱ.mono htT _ (hτ.measurableSet_le t)

section StoppingTimeSwitching

variable {Ω E U : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Stopping-time random concatenation preserves strong predictability.**
For any `ℱ`-stopping time `τ : Ω → WithTop ℝ≥0` and strongly predictable processes `u₁, u₂`, the
random concatenation `u₁ 𝟙_{t ≤ τ} + u₂ 𝟙_{t > τ}` is strongly predictable without assuming
completeness of `ℱ`. This differs from Chapter IV, Definition 1.1 of [yongzhou1999] by holding
on arbitrary filtered measurable spaces and topological value spaces. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 2 and Chapter 4, Definition 1.1"
  (relation := adapted)]
theorem isStronglyPredictable_piecewise_stoppingTime
    [TopologicalSpace E] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {u₁ u₂ : ℝ≥0 → Ω → E}
    (h₁ : IsStronglyPredictable ℱ u₁) (h₂ : IsStronglyPredictable ℱ u₂) :
    IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (ω : Ω) ↦ if WithTop.some t ≤ τ ω then u₁ t ω else u₂ t ω) := by
  have hset := predictable_set_le_stoppingTime hτ
  have hpw : Function.uncurry
      (fun (t : ℝ≥0) (ω : Ω) ↦ if WithTop.some t ≤ τ ω then u₁ t ω else u₂ t ω) =
      {p : ℝ≥0 × Ω | WithTop.some p.1 ≤ τ p.2}.piecewise
        (Function.uncurry u₁) (Function.uncurry u₂) := by
    ext ⟨t, ω⟩
    simp [Set.piecewise]
  rw [IsStronglyPredictable, hpw]
  exact h₁.piecewise hset h₂

/-- Stopping-time concatenation with `t ≤ τ` preserves strong progressive measurability. -/
theorem isStronglyProgressive_piecewise_stoppingTime
    [TopologicalSpace E] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {u₁ u₂ : ℝ≥0 → Ω → E}
    (h₁ : IsStronglyProgressive ℱ u₁) (h₂ : IsStronglyProgressive ℱ u₂) :
    IsStronglyProgressive ℱ
      (fun (t : ℝ≥0) (ω : Ω) ↦ if WithTop.some t ≤ τ ω then u₁ t ω else u₂ t ω) := by
  intro T
  let : MeasurableSpace Ω := ℱ T
  let : MeasurableSpace (Set.Iic T × Ω) := Prod.instMeasurableSpace
  have hm_τ : Measurable (fun ω ↦ min (τ ω) (WithTop.some T)) := measurable_min_stoppingTime hτ T
  have hset : MeasurableSet {p : Set.Iic T × Ω | WithTop.some p.1.val ≤ τ p.2} := by
    have hge : MeasurableSet {p : Set.Iic T × Ω |
        WithTop.some p.1.val ≤ min (τ p.2) (WithTop.some T)} :=
      measurableSet_le (WithTop.continuous_coe.measurable.comp
        (measurable_subtype_coe.comp measurable_fst)) (hm_τ.comp measurable_snd)
    have heq : {p : Set.Iic T × Ω | WithTop.some p.1.val ≤ τ p.2} =
        {p : Set.Iic T × Ω | WithTop.some p.1.val ≤ min (τ p.2) (WithTop.some T)} := by
      ext ⟨⟨t, ht⟩, ω⟩
      change WithTop.some t ≤ τ ω ↔ WithTop.some t ≤ min (τ ω) (WithTop.some T)
      exact ⟨fun h ↦ le_min h (WithTop.coe_le_coe.mpr ht), fun h ↦ h.trans (min_le_left _ _)⟩
    rw [heq]; exact hge
  exact (h₁ T).piecewise hset (h₂ T)

/-- Stopping-time concatenation with `t < τ` preserves strong progressive measurability. -/
theorem isStronglyProgressive_piecewise_stoppingTime_lt
    [TopologicalSpace E] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {u₁ u₂ : ℝ≥0 → Ω → E}
    (h₁ : IsStronglyProgressive ℱ u₁) (h₂ : IsStronglyProgressive ℱ u₂) :
    IsStronglyProgressive ℱ
      (fun (t : ℝ≥0) (ω : Ω) ↦ if WithTop.some t < τ ω then u₁ t ω else u₂ t ω) := by
  intro T
  let : MeasurableSpace Ω := ℱ T
  let : MeasurableSpace (Set.Iic T × Ω) := Prod.instMeasurableSpace
  have hm_τ : Measurable (fun ω ↦ min (τ ω) (WithTop.some T)) := measurable_min_stoppingTime hτ T
  have hlt : MeasurableSet {p : Set.Iic T × Ω | WithTop.some p.1.val < τ p.2} := by
    have hlt_eq : {p : Set.Iic T × Ω | WithTop.some p.1.val < τ p.2} =
        {p : Set.Iic T × Ω | WithTop.some p.1.val < min (τ p.2) (WithTop.some T)} ∪
          {p : Set.Iic T × Ω | WithTop.some T < τ p.2} := by
      ext ⟨⟨t, ht⟩, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, lt_min_iff]
      constructor
      · intro h
        by_cases hT : WithTop.some T < τ ω
        · exact Or.inr hT
        · left
          refine ⟨h, ?_⟩
          by_contra hnt
          have hle : T ≤ t := WithTop.coe_le_coe.mp (not_lt.mp hnt)
          have hteq : t = T := le_antisymm ht hle
          subst hteq
          exact hT h
      · rintro (⟨h, _⟩ | hT)
        · exact h
        · exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht) hT
    have h1 : MeasurableSet {p : Set.Iic T × Ω |
        WithTop.some p.1.val < min (τ p.2) (WithTop.some T)} :=
      measurableSet_lt (WithTop.continuous_coe.measurable.comp
        (measurable_subtype_coe.comp measurable_fst)) (hm_τ.comp measurable_snd)
    have h2 : MeasurableSet {p : Set.Iic T × Ω | WithTop.some T < τ p.2} :=
      measurable_snd (hτ.measurableSet_gt T)
    rw [hlt_eq]; exact h1.union h2
  exact (h₁ T).piecewise hlt (h₂ T)

/-- Adapted random step perturbation on `(a, b] × A` with `A ∈ ℱ a` preserves strong
predictability. -/
theorem isStronglyPredictable_random_step [TopologicalSpace E]
    (a b : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ a] A)
    {u₀ u₁ : ℝ≥0 → Ω → E}
    (h₀ : IsStronglyPredictable ℱ u₀) (h₁ : IsStronglyPredictable ℱ u₁) :
    IsStronglyPredictable ℱ
      (fun t ω ↦ open Classical in if t ∈ Set.Ioc a b ∧ ω ∈ A then u₁ t ω else u₀ t ω) := by
  classical
  have hset : MeasurableSet[ℱ.predictable] (Set.Ioc a b ×ˢ A) :=
    measurableSet_predictable_Ioc_prod a b hA
  have hpw : Function.uncurry (fun t ω ↦ if t ∈ Set.Ioc a b ∧ ω ∈ A then u₁ t ω else u₀ t ω) =
      (Set.Ioc a b ×ˢ A).piecewise (Function.uncurry u₁) (Function.uncurry u₀) := by
    ext ⟨t, ω⟩; simp [Set.piecewise]
  rw [IsStronglyPredictable, hpw]
  exact h₁.piecewise hset h₀

namespace AdmissibleControl

variable {U_set : Set U} [TopologicalSpace U]

/-- **Random stopping-time concatenation** of two predictable admissible controls. -/
noncomputable def concatStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : AdmissibleControl ℱ U_set) : AdmissibleControl ℱ U_set where
  process := fun (t : ℝ≥0) (ω : Ω) ↦
    if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω
  predictable := isStronglyPredictable_piecewise_stoppingTime hτ u₁.predictable u₂.predictable
  mem_constraint := fun (t : ℝ≥0) (ω : Ω) ↦ by
    by_cases ht : WithTop.some t ≤ τ ω
    · simp only [ht, ↓reduceIte]; exact u₁.mem_constraint t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

theorem concatStoppingTime_of_le {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : AdmissibleControl ℱ U_set) {t : ℝ≥0} {ω : Ω} (ht : WithTop.some t ≤ τ ω) :
    (u₁.concatStoppingTime hτ u₂).process t ω = u₁.process t ω := by
  simp only [concatStoppingTime, ht, ↓reduceIte]

theorem concatStoppingTime_of_gt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : AdmissibleControl ℱ U_set) {t : ℝ≥0} {ω : Ω} (ht : τ ω < WithTop.some t) :
    (u₁.concatStoppingTime hτ u₂).process t ω = u₂.process t ω := by
  simp only [concatStoppingTime, not_le.mpr ht, ↓reduceIte]

/-- Switch an admissible control to a constant fallback value `c ∈ U_set` strictly after `τ`. -/
noncomputable def cutoffAtStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u : AdmissibleControl ℱ U_set) {c : U} (hc : c ∈ U_set) : AdmissibleControl ℱ U_set :=
  u.concatStoppingTime hτ (AdmissibleControl.const hc)

/-- Random event step perturbation of an admissible control on `(a, b] × A` (`A ∈ ℱ a`). -/
noncomputable def randomStepPerturb (a b : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ a] A)
    (u₀ u₁ : AdmissibleControl ℱ U_set) : AdmissibleControl ℱ U_set where
  process := fun t ω ↦
    open Classical in if t ∈ Set.Ioc a b ∧ ω ∈ A then u₁.process t ω else u₀.process t ω
  predictable := isStronglyPredictable_random_step a b hA u₀.predictable u₁.predictable
  mem_constraint := fun t ω ↦ by
    classical
    by_cases h : t ∈ Set.Ioc a b ∧ ω ∈ A
    · simp only [h]; exact u₁.mem_constraint t ω
    · simp only [h, ↓reduceIte]; exact u₀.mem_constraint t ω

/-- Finite multi-stopping-time switching closure by induction over a list of `(τ, u)` pairs. -/
noncomputable def switchList (fallback : AdmissibleControl ℱ U_set) :
    List ({τ : Ω → WithTop ℝ≥0 // IsStoppingTime ℱ τ} × AdmissibleControl ℱ U_set) →
      AdmissibleControl ℱ U_set
  | [] => fallback
  | (⟨_, hτ⟩, u) :: rest => u.concatStoppingTime hτ (switchList fallback rest)

end AdmissibleControl

namespace ProgressiveAdmissibleControl

variable {U_set : Set U} [TopologicalSpace U]

/-- Stopping-time concatenation (`t ≤ τ`) for progressive admissible controls. -/
noncomputable def concatStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : ProgressiveAdmissibleControl ℱ U_set) : ProgressiveAdmissibleControl ℱ U_set where
  process := fun (t : ℝ≥0) (ω : Ω) ↦
    if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω
  progressive := isStronglyProgressive_piecewise_stoppingTime hτ u₁.progressive u₂.progressive
  mem_constraint := fun (t : ℝ≥0) (ω : Ω) ↦ by
    by_cases ht : WithTop.some t ≤ τ ω
    · simp only [ht, ↓reduceIte]; exact u₁.mem_constraint t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

/-- Stopping-time concatenation (`t < τ`) for progressive admissible controls. -/
noncomputable def concatStoppingTimeLt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : ProgressiveAdmissibleControl ℱ U_set) : ProgressiveAdmissibleControl ℱ U_set where
  process := fun (t : ℝ≥0) (ω : Ω) ↦
    if WithTop.some t < τ ω then u₁.process t ω else u₂.process t ω
  progressive := isStronglyProgressive_piecewise_stoppingTime_lt hτ u₁.progressive u₂.progressive
  mem_constraint := fun (t : ℝ≥0) (ω : Ω) ↦ by
    by_cases ht : WithTop.some t < τ ω
    · simp only [ht, ↓reduceIte]; exact u₁.mem_constraint t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

end ProgressiveAdmissibleControl

end StoppingTimeSwitching

section GeneralLpAndLocallyIntegrable

variable {Ω U : Type*} {mΩ : MeasurableSpace Ω}

/-- **16.02 General finite-horizon `Lᵖ` predictable admissible control.**
A strongly predictable, `U_set`-valued control process into an arbitrary normed space `U` whose
uncurried map belongs to `Lᵖ` (`1 ≤ p ≤ ∞`, or any `p : ℝ≥0∞`) under the predictable trim measure
`trimMeasureT T ℱ` on an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)`. -/
structure PredictableLpControl [NormedAddCommGroup U]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) (p : ℝ≥0∞) (U_set : Set U) where
  /-- Control process `u_t(ω)`. -/
  process : ℝ≥0 → Ω → U
  /-- Predictability in the reference filtration `ℱ`. -/
  predictable : IsStronglyPredictable ℱ process
  /-- `Lᵖ` integrability on `(0, T] × Ω` for the predictable trim measure. -/
  memLp : MemLp (Function.uncurry process) p (trimMeasureT (μ := μ) T ℱ)
  /-- Pointwise admissibility in `U_set`. -/
  mem_constraint : ∀ t ω, process t ω ∈ U_set

namespace PredictableLpControl

variable [NormedAddCommGroup U] {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
  {T : ℝ≥0} {p p₁ p₂ : ℝ≥0∞} {U_set : Set U}

/-- Forget integrability and view as a general unbounded `AdmissibleControl`. -/
def toAdmissibleControl (u : PredictableLpControl ℱ μ T p U_set) :
    AdmissibleControl ℱ U_set where
  process := u.process
  predictable := u.predictable
  mem_constraint := u.mem_constraint

theorem progressive (u : PredictableLpControl ℱ μ T p U_set) :
    IsStronglyProgressive ℱ u.process :=
  u.predictable.isStronglyProgressive

theorem adapted (u : PredictableLpControl ℱ μ T p U_set) :
    StronglyAdapted ℱ u.process :=
  u.predictable.stronglyAdapted

/-- Constant admissible control in `Lᵖ` for every `p : ℝ≥0∞` (finite trim measure). -/
noncomputable def const [IsProbabilityMeasure μ] (T : ℝ≥0) (p : ℝ≥0∞) {c : U} (hc : c ∈ U_set) :
    PredictableLpControl ℱ μ T p U_set where
  process := fun _ _ ↦ c
  predictable := IsStronglyPredictable.const
  memLp := memLp_const c
  mem_constraint := fun _ _ ↦ hc

/-- Any uniformly bounded predictable admissible control lies in `Lᵖ` for every `p : ℝ≥0∞`. -/
noncomputable def ofBounded [IsProbabilityMeasure μ] (p : ℝ≥0∞)
    (u : AdmissibleControl ℱ U_set) (C : ℝ) (hC : ∀ t ω, ‖u.process t ω‖ ≤ C) :
    PredictableLpControl ℱ μ T p U_set where
  process := u.process
  predictable := u.predictable
  memLp := MemLp.of_bound u.predictable.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z.1 z.2)
  mem_constraint := u.mem_constraint

/-- Exponent monotonicity on finite horizons: `p₂ ≤ p₁` implies `L^{p₁} ⊆ L^{p₂}`. -/
noncomputable def monoExp [IsProbabilityMeasure μ] (hp : p₂ ≤ p₁)
    (u : PredictableLpControl ℱ μ T p₁ U_set) :
    PredictableLpControl ℱ μ T p₂ U_set where
  process := u.process
  predictable := u.predictable
  memLp := u.memLp.mono_exponent hp
  mem_constraint := u.mem_constraint

/-- Convex combination of two `Lᵖ` predictable admissible controls when `U_set` is convex. -/
noncomputable def convexComb [NormedSpace ℝ U] (hU : Convex ℝ U_set)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u₁ u₂ : PredictableLpControl ℱ μ T p U_set) :
    PredictableLpControl ℱ μ T p U_set where
  process := fun t ω ↦ α • u₁.process t ω + (1 - α) • u₂.process t ω
  predictable := (u₁.predictable.const_smul α).add (u₂.predictable.const_smul (1 - α))
  memLp := (u₁.memLp.const_smul α).add (u₂.memLp.const_smul (1 - α))
  mem_constraint := fun t ω ↦
    hU (u₁.mem_constraint t ω) (u₂.mem_constraint t ω) hα0 (sub_nonneg.mpr hα1) (by ring)

/-- **Stopping-time random concatenation preserves `Lᵖ` predictable admissibility for all `p`.**
This differs from Chapter 4, Definition 1.1 of [yongzhou1999] by covering arbitrary normed spaces
`U`, arbitrary exponents `p : ℝ≥0∞`, and arbitrary filtered spaces without completeness. -/
noncomputable def concatStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : PredictableLpControl ℱ μ T p U_set) :
    PredictableLpControl ℱ μ T p U_set where
  process := fun (t : ℝ≥0) (ω : Ω) ↦
    if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω
  predictable := isStronglyPredictable_piecewise_stoppingTime hτ u₁.predictable u₂.predictable
  memLp := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    let S : Set (ℝ≥0 × Ω) := {z | WithTop.some z.1 ≤ τ z.2}
    have hS : MeasurableSet[ℱ.predictable] S := predictable_set_le_stoppingTime hτ
    have hpw : Function.uncurry (fun (t : ℝ≥0) (ω : Ω) ↦
        if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω) =
        S.piecewise (Function.uncurry u₁.process) (Function.uncurry u₂.process) := by
      ext ⟨t, ω⟩; simp [S, Set.piecewise]
    rw [hpw]
    exact (u₁.memLp.restrict S).piecewise hS (u₂.memLp.restrict Sᶜ)
  mem_constraint := fun (t : ℝ≥0) (ω : Ω) ↦ by
    by_cases ht : WithTop.some t ≤ τ ω
    · simp only [ht, ↓reduceIte]; exact u₁.mem_constraint t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

/-- **Stopping-time random concatenation preserves `Lᵖ` predictability and admissibility.**
For any `ℱ`-stopping time `τ` and `u₁, u₂ : PredictableLpControl ℱ μ T p U_set`, the concatenated
process `u₁.concatStoppingTime hτ u₂` is predictable, `MemLp p` on `trimMeasureT T ℱ`, and
`U_set`-valued. This differs from Chapter 4, Definition 1.1 of [yongzhou1999] by covering arbitrary
normed spaces `U`, arbitrary exponents `p : ℝ≥0∞`, and arbitrary filtered spaces without
completeness. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 2 and Chapter 4, Definition 1.1"
  (relation := adapted)]
theorem concatStoppingTime_admissible {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : PredictableLpControl ℱ μ T p U_set) :
    IsStronglyPredictable ℱ (u₁.concatStoppingTime hτ u₂).process ∧
    MemLp (Function.uncurry (u₁.concatStoppingTime hτ u₂).process) p
      (trimMeasureT (μ := μ) T ℱ) ∧
    (∀ t ω, (u₁.concatStoppingTime hτ u₂).process t ω ∈ U_set) :=
  ⟨(u₁.concatStoppingTime hτ u₂).predictable,
   (u₁.concatStoppingTime hτ u₂).memLp,
   (u₁.concatStoppingTime hτ u₂).mem_constraint⟩

/-- Deterministic-time concatenation preserves `Lᵖ` predictable admissibility. -/
noncomputable def concat (τ : ℝ≥0) (u₁ u₂ : PredictableLpControl ℱ μ T p U_set) :
    PredictableLpControl ℱ μ T p U_set :=
  u₁.concatStoppingTime (isStoppingTime_const ℱ τ) u₂

/-- Random event step perturbation on `(a, b] × A` (`A ∈ ℱ a`) preserves `Lᵖ` admissibility. -/
noncomputable def randomStepPerturb (a b : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ a] A)
    (u₀ u₁ : PredictableLpControl ℱ μ T p U_set) :
    PredictableLpControl ℱ μ T p U_set where
  process := fun t ω ↦ open Classical in
    if t ∈ Set.Ioc a b ∧ ω ∈ A then u₁.process t ω else u₀.process t ω
  predictable := isStronglyPredictable_random_step a b hA u₀.predictable u₁.predictable
  memLp := by
    classical
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hS : MeasurableSet[ℱ.predictable] (Set.Ioc a b ×ˢ A) :=
      measurableSet_predictable_Ioc_prod a b hA
    have hpw : Function.uncurry (fun t ω ↦
        if t ∈ Set.Ioc a b ∧ ω ∈ A then u₁.process t ω else u₀.process t ω) =
        (Set.Ioc a b ×ˢ A).piecewise
          (Function.uncurry u₁.process) (Function.uncurry u₀.process) := by
      ext ⟨t, ω⟩; simp [Set.piecewise]
    rw [hpw]
    exact (u₁.memLp.restrict _).piecewise hS (u₀.memLp.restrict _)
  mem_constraint := fun t ω ↦ by
    classical
    by_cases h : t ∈ Set.Ioc a b ∧ ω ∈ A
    · simp only [h]; exact u₁.mem_constraint t ω
    · simp only [h, ↓reduceIte]; exact u₀.mem_constraint t ω

end PredictableLpControl

/-- **16.02 Locally `Lᵖ` (unbounded) predictable admissible control.**
A predictable `U_set`-valued control process into an arbitrary normed space `U` that lies in `Lᵖ`
on every finite horizon `[0, T]` (requiring no global bound or global integrability). -/
structure LocallyLpControl [NormedAddCommGroup U]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (p : ℝ≥0∞) (U_set : Set U) where
  /-- Control process `u_t(ω)`. -/
  process : ℝ≥0 → Ω → U
  /-- Predictability in the reference filtration `ℱ`. -/
  predictable : IsStronglyPredictable ℱ process
  /-- `Lᵖ` integrability on every finite horizon `[0, T]`. -/
  memLp_horizon : ∀ T : ℝ≥0, MemLp (Function.uncurry process) p (trimMeasureT (μ := μ) T ℱ)
  /-- Pointwise admissibility in `U_set`. -/
  mem_constraint : ∀ t ω, process t ω ∈ U_set

namespace LocallyLpControl

variable [NormedAddCommGroup U] {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
  {p p₁ p₂ : ℝ≥0∞} {U_set : Set U}

/-- Restrict a locally `Lᵖ` control to any finite horizon `[0, T]`. -/
def toHorizon (u : LocallyLpControl ℱ μ p U_set) (T : ℝ≥0) :
    PredictableLpControl ℱ μ T p U_set where
  process := u.process
  predictable := u.predictable
  memLp := u.memLp_horizon T
  mem_constraint := u.mem_constraint

/-- Forget integrability and view as an arbitrary `AdmissibleControl`. -/
def toAdmissibleControl (u : LocallyLpControl ℱ μ p U_set) :
    AdmissibleControl ℱ U_set where
  process := u.process
  predictable := u.predictable
  mem_constraint := u.mem_constraint

/-- Exponent monotonicity: `p₂ ≤ p₁` implies `L^{p₁}_loc ⊆ L^{p₂}_loc`. -/
noncomputable def monoExp [IsProbabilityMeasure μ] (hp : p₂ ≤ p₁)
    (u : LocallyLpControl ℱ μ p₁ U_set) : LocallyLpControl ℱ μ p₂ U_set where
  process := u.process
  predictable := u.predictable
  memLp_horizon := fun T ↦ (u.memLp_horizon T).mono_exponent hp
  mem_constraint := u.mem_constraint

/-- Convex combination of locally `Lᵖ` predictable controls. -/
noncomputable def convexComb [NormedSpace ℝ U] (hU : Convex ℝ U_set)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u₁ u₂ : LocallyLpControl ℱ μ p U_set) : LocallyLpControl ℱ μ p U_set where
  process := fun t ω ↦ α • u₁.process t ω + (1 - α) • u₂.process t ω
  predictable := (u₁.predictable.const_smul α).add (u₂.predictable.const_smul (1 - α))
  memLp_horizon := fun T ↦
    ((u₁.memLp_horizon T).const_smul α).add ((u₂.memLp_horizon T).const_smul (1 - α))
  mem_constraint := fun t ω ↦
    hU (u₁.mem_constraint t ω) (u₂.mem_constraint t ω) hα0 (sub_nonneg.mpr hα1) (by ring)

/-- Stopping-time random concatenation preserves locally `Lᵖ` predictable admissibility. -/
noncomputable def concatStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (u₁ u₂ : LocallyLpControl ℱ μ p U_set) : LocallyLpControl ℱ μ p U_set where
  process := fun (t : ℝ≥0) (ω : Ω) ↦
    if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω
  predictable := isStronglyPredictable_piecewise_stoppingTime hτ u₁.predictable u₂.predictable
  memLp_horizon := fun T ↦ ((u₁.toHorizon T).concatStoppingTime hτ (u₂.toHorizon T)).memLp
  mem_constraint := fun (t : ℝ≥0) (ω : Ω) ↦ by
    by_cases ht : WithTop.some t ≤ τ ω
    · simp only [ht, ↓reduceIte]; exact u₁.mem_constraint t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

end LocallyLpControl

namespace WienerAdmissibleControl

/-- **Stopping-time random concatenation on the continuous-path Wiener space.**
Closes `WienerAdmissibleControl T U_set` under switching at any `wienerFiltration`-stopping
time `τ`. -/
noncomputable def concatStoppingTime {T : ℝ≥0} {U_set : Set ℝ}
    {τ : C(ℝ≥0, ℝ) → WithTop ℝ≥0} (hτ : IsStoppingTime wienerFiltration τ)
    (u₁ u₂ : WienerAdmissibleControl T U_set) : WienerAdmissibleControl T U_set where
  process := fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦
    if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω
  predictable := isStronglyPredictable_piecewise_stoppingTime hτ u₁.predictable u₂.predictable
  memLp := by
    let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    let S : Set (ℝ≥0 × C(ℝ≥0, ℝ)) := {z | WithTop.some z.1 ≤ τ z.2}
    have hS : MeasurableSet[wienerFiltration.predictable] S := predictable_set_le_stoppingTime hτ
    have hpw : Function.uncurry (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦
        if WithTop.some t ≤ τ ω then u₁.process t ω else u₂.process t ω) =
        S.piecewise (Function.uncurry u₁.process) (Function.uncurry u₂.process) := by
      ext ⟨t, ω⟩; simp [S, Set.piecewise]
    rw [hpw]
    exact (u₁.memLp.restrict S).piecewise hS (u₂.memLp.restrict Sᶜ)
  mem_constraint := fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦ by
    by_cases ht : WithTop.some t ≤ τ ω
    · simp only [ht, ↓reduceIte]; exact u₁.mem_constraint t ω
    · simp only [ht, ↓reduceIte]; exact u₂.mem_constraint t ω

end WienerAdmissibleControl

end GeneralLpAndLocallyIntegrable

end OptimizationDynamics.OptimalControl.Stochastic
