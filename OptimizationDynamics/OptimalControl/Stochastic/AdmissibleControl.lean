/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ItoIntegral
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Function.Floor

/-! # Controlled stochastic processes, progressive measurability, and admissible controls

This module lays the measurability and admissibility foundations for stochastic optimal
control (`16.01`–`16.03`):

* `16.01` Controlled stochastic processes (`ControlledStochasticProcess`): paired state and
  control processes adapted/progressively measurable with respect to a common filtration.
* `16.03` Progressive measurability: predictable ⇒ progressive ⇒ adapted hierarchy,
  right-continuous strongly adapted processes are strongly progressive (via dyadic right-step
  approximation), Carathéodory/measurable composition stability, and concatenation at
  deterministic switching times.
* `16.02` Adapted admissible controls (`AdmissibleControl`, `ProgressiveAdmissibleControl`,
  `WienerAdmissibleControl`): constrained predictable/progressive controls closed under
  constants, deterministic open-loop paths, convex combinations, adapted step perturbations,
  and deterministic-time concatenation, with `PredictableL2` realization on finite Wiener
  horizons.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open MathFin.FilteredIto.CommonPredictable (trimMeasureT)

/-! ### 16.03 Progressive measurability and predictability tools -/

section Progressive

variable {Ω S U E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Every strongly predictable process on `ℝ≥0` is strongly progressively measurable. -/
theorem isStronglyPredictable_isStronglyProgressive [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyPredictable ℱ X) :
    IsStronglyProgressive ℱ X :=
  hX.isStronglyProgressive

/-- Every strongly progressive process is strongly adapted. -/
theorem isStronglyProgressive_stronglyAdapted [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X) :
    StronglyAdapted ℱ X :=
  hX.stronglyAdapted

/-- **Right-continuous strongly adapted processes are strongly progressive.**
On every horizon `[0, T]`, dyadic ceiling approximation from the right produces `ℱ T`-measurable
step maps that converge pointwise to `X` by right-continuity. This differs from Proposition 1.1.13
of [karatzasshreve1991] by proving `IsStronglyProgressive` without assuming filtration
completeness. -/
@[main_result, cite karatzasshreve1991 "Chapter 1, Proposition 1.1.13" (relation := adapted)]
theorem stronglyAdapted_isStronglyProgressive_of_rightContinuous
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted ℱ X)
    (hrc : ∀ ω t, ContinuousWithinAt (X · ω) (Set.Ici t) t) :
    IsStronglyProgressive ℱ X := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) := Subtype.instMeasurableSpace.prod (ℱ T)
  let dyadic (n k : ℕ) : ℝ≥0 := min T ⟨(k : ℝ) / (2 : ℝ) ^ n, by positivity⟩
  let idx (n : ℕ) (t : Set.Iic T) : ℕ := Nat.ceil ((2 : ℝ≥0) ^ n * (t : ℝ≥0))
  have hidx_meas (n : ℕ) : Measurable (idx n) :=
    ((measurable_const.mul measurable_subtype_coe).nat_ceil : Measurable (idx n))
  have hstep_sm (n : ℕ) :
      StronglyMeasurable (fun p : Set.Iic T × Ω ↦ X (dyadic n (idx n p.1)) p.2) := by
    let M : ℕ := Nat.ceil ((2 : ℝ≥0) ^ n * T)
    let app (k : ℕ) := (hX.stronglyMeasurable_le (min_le_left _ _ : dyadic n k ≤ T)).approx
    refine ⟨fun m ↦ SimpleFunc.mk
        (fun p : Set.Iic T × Ω ↦ app (idx n p.1) m p.2) ?_ ?_, fun ⟨t, ω⟩ ↦ ?_⟩
    · intro e
      have hsub : ∀ p : Set.Iic T × Ω, idx n p.1 ≤ M := fun p ↦
        Nat.ceil_mono (mul_le_mul_of_nonneg_left p.1.property (by positivity))
      have heq : (fun p : Set.Iic T × Ω ↦ app (idx n p.1) m p.2) ⁻¹' {e} =
          ⋃ k ∈ Finset.range (M + 1),
            ((idx n ⁻¹' {k}) ×ˢ (app k m ⁻¹' {e})) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range,
          Set.mem_prod, exists_prop]
        constructor
        · intro h
          exact ⟨idx n t, Nat.lt_succ_of_le (hsub ⟨t, ω⟩), rfl, h⟩
        · rintro ⟨k, _, hk, h⟩
          rwa [hk]
      rw [heq]
      refine MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ ↦ ?_
      refine @MeasurableSet.prod (Set.Iic T) Ω _ (ℱ T) _ _
        (hidx_meas n (measurableSet_singleton k)) ?_
      exact @SimpleFunc.measurableSet_fiber Ω E (ℱ T) (app k m) e
    · refine (Finset.finite_toSet (Finset.range (M + 1)) |>.biUnion fun k _ ↦
        @SimpleFunc.finite_range Ω E (ℱ T) (app k m)).subset ?_
      rintro e ⟨⟨t, ω⟩, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨idx n t, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.property (by positivity)))),
        ⟨ω, rfl⟩⟩
    · exact (hX.stronglyMeasurable_le (min_le_left _ _ : dyadic n (idx n t) ≤ T)).tendsto_approx ω
  refine stronglyMeasurable_of_tendsto atTop hstep_sm (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  refine (hrc ω t).tendsto.comp ?_
  rw [tendsto_nhdsWithin_iff]
  have h_le (n : ℕ) : (t : ℝ≥0) ≤ dyadic n (idx n t) := by
    refine le_min t.property ?_
    change (t : ℝ) ≤ ((idx n t : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hpow]
    have hceil : ((2 : ℝ≥0) ^ n * (t : ℝ≥0) : ℝ) ≤ (idx n t : ℝ) := by
      dsimp only [idx]
      exact_mod_cast Nat.le_ceil ((2 : ℝ≥0) ^ n * (t : ℝ≥0))
    have hceil' : (t : ℝ) * (2 : ℝ) ^ n ≤ (idx n t : ℝ) := by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, mul_comm] using hceil
    exact hceil'
  refine ⟨?_, Eventually.of_forall h_le⟩
  have h_le_real (n : ℕ) : (t : ℝ) ≤ ((dyadic n (idx n t) : ℝ≥0) : ℝ) := h_le n
  have h_ub (n : ℕ) : ((dyadic n (idx n t) : ℝ≥0) : ℝ) ≤ (t : ℝ) + 1 / (2 : ℝ) ^ n := by
    refine (show (dyadic n (idx n t) : ℝ) ≤ ((idx n t : ℕ) : ℝ) / (2 : ℝ) ^ n from
      min_le_right _ _).trans ?_
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hceil_nn : ((idx n t : ℕ) : ℝ) < (2 : ℝ) ^ n * (t : ℝ) + 1 := by
      have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * (t : ℝ≥0))
      have h2 : ((idx n t : ℕ) : ℝ) < (((2 : ℝ≥0) ^ n * (t : ℝ≥0) + 1 : ℝ≥0) : ℝ) := by
        dsimp only [idx]
        exact_mod_cast h1
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
        NNReal.coe_one] using h2
    rw [div_le_iff₀ hpow]
    nlinarith [mul_div_cancel₀ (1 : ℝ) hpow.ne']
  have htend_coe :
      Tendsto (fun n : ℕ ↦ ((dyadic n (idx n t) : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h_le_real h_ub
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have hcomp := tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
      simpa only [Function.comp_def, one_div] using hcomp
    have hadd : Tendsto (fun n : ℕ ↦ (t : ℝ) + (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 ((t : ℝ) + 0)) :=
      (tendsto_const_nhds (x := (t : ℝ))).add hinv
    rwa [add_zero] at hadd
  exact NNReal.tendsto_coe.mp htend_coe

/-- Left-continuous strongly adapted processes on `ℝ≥0` are strongly predictable, hence
strongly progressive. -/
theorem stronglyAdapted_isStronglyProgressive_of_leftContinuous
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted ℱ X)
    (hlc : ∀ ω a, ContinuousWithinAt (X · ω) (Set.Iio a) a) :
    IsStronglyProgressive ℱ X :=
  (hX.isStronglyPredictable_of_leftContinuous hlc).isStronglyProgressive

/-- Composition with a jointly measurable map preserves strong predictability in separable
metric/Borel targets. -/
theorem isStronglyPredictable_comp [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ≥0 → Ω → S} {u : ℝ≥0 → Ω → U}
    (hX : IsStronglyPredictable ℱ X) (hu : IsStronglyPredictable ℱ u)
    {f : ℝ≥0 → S → U → E}
    (hf : Measurable (fun q : ℝ≥0 × S × U ↦ f q.1 q.2.1 q.2.2)) :
    IsStronglyPredictable ℱ (fun t ω ↦ f t (X t ω) (u t ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hfst : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    apply measurable_of_Ioi
    intro a
    have heq : (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Set.Ioi a = Set.Ioi a ×ˢ Set.univ := by
      ext z; simp
    rw [heq]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have hm : Measurable (fun z : ℝ≥0 × Ω ↦ f z.1 (X z.1 z.2) (u z.1 z.2)) :=
    hf.comp (hfst.prodMk (hX.measurable.prodMk hu.measurable))
  exact hm.stronglyMeasurable

/-- Composition with a jointly measurable map preserves strong progressive measurability. -/
theorem isStronglyProgressive_comp [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ≥0 → Ω → S} {u : ℝ≥0 → Ω → U}
    (hX : IsStronglyProgressive ℱ X) (hu : IsStronglyProgressive ℱ u)
    {f : ℝ≥0 → S → U → E}
    (hf : Measurable (fun q : ℝ≥0 × S × U ↦ f q.1 q.2.1 q.2.2)) :
    IsStronglyProgressive ℱ (fun t ω ↦ f t (X t ω) (u t ω)) := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) := Subtype.instMeasurableSpace.prod (ℱ T)
  have hm : Measurable (fun p : Set.Iic T × Ω ↦ f p.1 (X p.1 p.2) (u p.1 p.2)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((hX T).measurable.prodMk (hu T).measurable))
  exact hm.stronglyMeasurable

/-- Deterministic-time switching between two strongly predictable processes at a threshold `τ`
preserves strong predictability (using `Set.Iic τ` on the left so switching is predictable). -/
theorem isStronglyPredictable_piecewise_Iic [TopologicalSpace E] (τ : ℝ≥0)
    {u₁ u₂ : ℝ≥0 → Ω → E}
    (h₁ : IsStronglyPredictable ℱ u₁) (h₂ : IsStronglyPredictable ℱ u₂) :
    IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ τ then u₁ t ω else u₂ t ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hset : MeasurableSet[ℱ.predictable] (Set.Iic τ ×ˢ (Set.univ : Set Ω)) := by
    have heq : (Set.Iic τ ×ˢ (Set.univ : Set Ω)) =
        ({(0 : ℝ≥0)} ×ˢ Set.univ) ∪ (Set.Ioc 0 τ ×ˢ Set.univ) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro ht
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr ⟨hpos, ht⟩
      · rintro (rfl | ⟨_, ht⟩)
        · exact zero_le
        · exact ht
    rw [heq]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 τ MeasurableSet.univ)
  have hpw : Function.uncurry (fun t ω ↦ if t ≤ τ then u₁ t ω else u₂ t ω) =
      (Set.Iic τ ×ˢ (Set.univ : Set Ω)).piecewise
        (Function.uncurry u₁) (Function.uncurry u₂) := by
    ext ⟨t, ω⟩
    simp [Set.piecewise]
  rw [IsStronglyPredictable, hpw]
  exact h₁.piecewise hset h₂

/-- Deterministic-time switching between two strongly progressive processes preserves strong
progressive measurability. -/
theorem isStronglyProgressive_piecewise_Iic [TopologicalSpace E] (τ : ℝ≥0)
    {u₁ u₂ : ℝ≥0 → Ω → E}
    (h₁ : IsStronglyProgressive ℱ u₁) (h₂ : IsStronglyProgressive ℱ u₂) :
    IsStronglyProgressive ℱ (fun t ω ↦ if t ≤ τ then u₁ t ω else u₂ t ω) := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) := Subtype.instMeasurableSpace.prod (ℱ T)
  have hset : MeasurableSet {p : Set.Iic T × Ω | (p.1 : ℝ≥0) ≤ τ} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  exact (h₁ T).piecewise hset (h₂ T)

/-- An adapted constant-on-`(a, b]` step perturbation of a base value `u₀` is strongly
predictable whenever `Z` is `ℱ a`-measurable. -/
theorem isStronglyPredictable_step [TopologicalSpace E]
    (a b : ℝ≥0) (_hab : a ≤ b) {Z : Ω → E} (hZ : StronglyMeasurable[ℱ a] Z) (u₀ : E) :
    IsStronglyPredictable ℱ (fun t ω ↦ if t ∈ Set.Ioc a b then Z ω else u₀) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hset : MeasurableSet[ℱ.predictable] (Set.Ioc a b ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod a b MeasurableSet.univ
  let stepApp (n : ℕ) (z : ℝ≥0 × Ω) : E :=
    if z.1 ∈ Set.Ioc a b then hZ.approx n z.2 else u₀
  have heq : Function.uncurry (fun t ω ↦ if t ∈ Set.Ioc a b then Z ω else u₀) =
      fun z ↦ if z.1 ∈ Set.Ioc a b then Z z.2 else u₀ := rfl
  rw [IsStronglyPredictable, heq]
  refine ⟨fun n ↦ SimpleFunc.mk (stepApp n) ?_ ?_, fun z ↦ ?_⟩
  · intro e
    have hfib : MeasurableSet[ℱ.predictable] (Set.Ioc a b ×ˢ (hZ.approx n ⁻¹' {e})) :=
      measurableSet_predictable_Ioc_prod a b
        (@SimpleFunc.measurableSet_fiber Ω E (ℱ a) (hZ.approx n) e)
    by_cases he0 : e = u₀
    · subst he0
      have hpre : stepApp n ⁻¹' {e} =
          (Set.Ioc a b ×ˢ (Set.univ : Set Ω))ᶜ ∪
            (Set.Ioc a b ×ˢ (hZ.approx n ⁻¹' {e})) := by
        ext ⟨t, ω⟩
        dsimp [stepApp]
        by_cases ht : a < t ∧ t ≤ b <;> simp [Set.mem_Ioc, ht]
      rw [hpre]
      exact hset.compl.union hfib
    · have hpre : stepApp n ⁻¹' {e} = Set.Ioc a b ×ˢ (hZ.approx n ⁻¹' {e}) := by
        ext ⟨t, ω⟩
        dsimp [stepApp]
        by_cases ht : a < t ∧ t ≤ b
        · simp [Set.mem_Ioc, ht]
        · simp [Set.mem_Ioc, ht, Ne.symm he0]
      rw [hpre]
      exact hfib
  · refine ((@SimpleFunc.finite_range Ω E (ℱ a) (hZ.approx n)).insert u₀).subset ?_
    rintro e ⟨⟨t, ω⟩, rfl⟩
    dsimp [stepApp]
    by_cases ht : t ∈ Set.Ioc a b
    · simp [ht]
    · simp [ht]
  · change Tendsto (fun n ↦ stepApp n z) atTop _
    dsimp only [stepApp]
    by_cases hz : z.1 ∈ Set.Ioc a b
    · simp only [hz, ↓reduceIte]
      exact hZ.tendsto_approx z.2
    · simp only [hz, ↓reduceIte]
      exact tendsto_const_nhds

end Progressive

/-! ### 16.01–16.02 Controlled stochastic processes and adapted admissible controls -/

/-- **16.01 Controlled stochastic process.** A filtered probability space carrying a
progressively measurable state trajectory `state` and an adapted progressively measurable
control process `control` taking values in the admissible set `U_set`. -/
structure ControlledStochasticProcess {Ω S U : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace U]
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (U_set : Set U) where
  /-- Ambient probability measure condition. -/
  isProbability : IsProbabilityMeasure μ
  /-- State trajectory `X_t(ω)`. -/
  state : ℝ≥0 → Ω → S
  /-- Control process `u_t(ω)`. -/
  control : ℝ≥0 → Ω → U
  /-- The state trajectory is strongly progressively measurable. -/
  state_progressive : IsStronglyProgressive ℱ state
  /-- The control process is strongly progressively measurable. -/
  control_progressive : IsStronglyProgressive ℱ control
  /-- Pointwise admissibility of the control values. -/
  control_mem : ∀ t ω, control t ω ∈ U_set

/-- **16.02 Adapted admissible control (general filtered space).** A strongly predictable
(hence progressively measurable and adapted) control process taking values in `U_set`. -/
structure AdmissibleControl {Ω U : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace U]
    (ℱ : Filtration ℝ≥0 mΩ) (U_set : Set U) where
  /-- Control process `u_t(ω)`. -/
  process : ℝ≥0 → Ω → U
  /-- Predictability in the reference filtration. -/
  predictable : IsStronglyPredictable ℱ process
  /-- Pointwise admissibility in `U_set`. -/
  mem_constraint : ∀ t ω, process t ω ∈ U_set

namespace AdmissibleControl

variable {Ω U : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace U]
  {ℱ : Filtration ℝ≥0 mΩ} {U_set : Set U}

theorem progressive (u : AdmissibleControl ℱ U_set) : IsStronglyProgressive ℱ u.process :=
  u.predictable.isStronglyProgressive

theorem adapted (u : AdmissibleControl ℱ U_set) : StronglyAdapted ℱ u.process :=
  u.predictable.stronglyAdapted

/-- Constant admissible control. -/
def const {c : U} (hc : c ∈ U_set) : AdmissibleControl ℱ U_set where
  process := fun _ _ ↦ c
  predictable := IsStronglyPredictable.const
  mem_constraint := fun _ _ ↦ hc

/-- Deterministic-time concatenation of two admissible controls. -/
noncomputable def concat (τ : ℝ≥0) (u₁ u₂ : AdmissibleControl ℱ U_set) :
    AdmissibleControl ℱ U_set where
  process := fun t ω ↦ if t ≤ τ then u₁.process t ω else u₂.process t ω
  predictable := isStronglyPredictable_piecewise_Iic τ u₁.predictable u₂.predictable
  mem_constraint := fun t ω ↦ by
    by_cases ht : t ≤ τ
    · simp [ht, u₁.mem_constraint]
    · simp [ht, u₂.mem_constraint]

end AdmissibleControl

/-- **16.02 Adapted admissible control (progressive class).** Progressively measurable
(hence adapted) controls for formulations that do not require predictability. -/
structure ProgressiveAdmissibleControl {Ω U : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace U] (ℱ : Filtration ℝ≥0 mΩ) (U_set : Set U) where
  /-- Control process `u_t(ω)`. -/
  process : ℝ≥0 → Ω → U
  /-- Progressive measurability in the reference filtration. -/
  progressive : IsStronglyProgressive ℱ process
  /-- Pointwise admissibility in `U_set`. -/
  mem_constraint : ∀ t ω, process t ω ∈ U_set

/-- Every predictable admissible control is a progressive admissible control. -/
def AdmissibleControl.toProgressive {Ω U : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {U_set : Set U} (u : AdmissibleControl ℱ U_set) :
    ProgressiveAdmissibleControl ℱ U_set where
  process := u.process
  progressive := u.progressive
  mem_constraint := u.mem_constraint

/-- **16.02 Finite-horizon square-integrable Wiener admissible control.**
A strongly predictable, predictable-`L²` scalar control process on the original continuous-path
Wiener space `(C(ℝ≥0, ℝ), wienerFiltration, wienerMeasure)` taking values in `U_set`. -/
structure WienerAdmissibleControl (T : ℝ≥0) (U_set : Set ℝ) where
  /-- Control process `u_t(ω)`. -/
  process : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ
  /-- Predictability in `wienerFiltration`. -/
  predictable : IsStronglyPredictable wienerFiltration process
  /-- Square-integrability on `(0, T] × Ω` for the predictable trim measure. -/
  memLp : MemLp (Function.uncurry process) 2
    (trimMeasureT (μ := wienerMeasure) T wienerFiltration)
  /-- Pointwise admissibility in `U_set`. -/
  mem_constraint : ∀ t ω, process t ω ∈ U_set

namespace WienerAdmissibleControl

/-- View a Wiener admissible control as a general `AdmissibleControl`. -/
def toAdmissibleControl {T : ℝ≥0} {U_set : Set ℝ} (u : WienerAdmissibleControl T U_set) :
    AdmissibleControl wienerFiltration U_set where
  process := u.process
  predictable := u.predictable
  mem_constraint := u.mem_constraint

theorem progressive {T : ℝ≥0} {U_set : Set ℝ} (u : WienerAdmissibleControl T U_set) :
    IsStronglyProgressive wienerFiltration u.process :=
  u.predictable.isStronglyProgressive

theorem adapted {T : ℝ≥0} {U_set : Set ℝ} (u : WienerAdmissibleControl T U_set) :
    StronglyAdapted wienerFiltration u.process :=
  u.predictable.stronglyAdapted

/-- Realize a Wiener admissible control as an element of `PredictableL2`. -/
noncomputable def toPredictableL2 {T : ℝ≥0} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  u.memLp.toLp (Function.uncurry u.process)

theorem coeFn_toPredictableL2 {T : ℝ≥0} {U_set : Set ℝ}
    (u : WienerAdmissibleControl T U_set) :
    ⇑u.toPredictableL2 =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      Function.uncurry u.process :=
  u.memLp.coeFn_toLp

/-- Constant admissible control on the Wiener space. -/
noncomputable def const (T : ℝ≥0) {U_set : Set ℝ} {c : ℝ} (hc : c ∈ U_set) :
    WienerAdmissibleControl T U_set where
  process := fun _ _ ↦ c
  predictable := IsStronglyPredictable.const
  memLp := memLp_const c
  mem_constraint := fun _ _ ↦ hc

/-- Convex combination of two Wiener admissible controls when `U_set` is convex. -/
noncomputable def convexComb {T : ℝ≥0} {U_set : Set ℝ} (hU : Convex ℝ U_set)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u₁ u₂ : WienerAdmissibleControl T U_set) :
    WienerAdmissibleControl T U_set where
  process := fun t ω ↦ α * u₁.process t ω + (1 - α) * u₂.process t ω
  predictable := (u₁.predictable.const_smul α).add (u₂.predictable.const_smul (1 - α))
  memLp := (u₁.memLp.const_smul α).add (u₂.memLp.const_smul (1 - α))
  mem_constraint := fun t ω ↦ by
    have h := hU (u₁.mem_constraint t ω) (u₂.mem_constraint t ω) hα0 (sub_nonneg.mpr hα1)
      (by ring)
    simpa only [smul_eq_mul] using h

/-- Deterministic-time concatenation of two Wiener admissible controls. -/
noncomputable def concat {T : ℝ≥0} {U_set : Set ℝ} (τ : ℝ≥0)
    (u₁ u₂ : WienerAdmissibleControl T U_set) :
    WienerAdmissibleControl T U_set where
  process := fun t ω ↦ if t ≤ τ then u₁.process t ω else u₂.process t ω
  predictable := isStronglyPredictable_piecewise_Iic τ u₁.predictable u₂.predictable
  memLp := by
    let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
    have hset : MeasurableSet[wienerFiltration.predictable]
        (Set.Iic τ ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))) := by
      have heq : (Set.Iic τ ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))) =
          ({(0 : ℝ≥0)} ×ˢ Set.univ) ∪ (Set.Ioc 0 τ ×ˢ Set.univ) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · intro ht
          rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
          · exact Or.inl h0.symm
          · exact Or.inr ⟨hpos, ht⟩
        · rintro (rfl | ⟨_, ht⟩)
          · exact zero_le
          · exact ht
      rw [heq]
      exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
        (measurableSet_predictable_Ioc_prod 0 τ MeasurableSet.univ)
    have hpw : Function.uncurry (fun t ω ↦ if t ≤ τ then u₁.process t ω else u₂.process t ω) =
        (Set.Iic τ ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))).piecewise
          (Function.uncurry u₁.process) (Function.uncurry u₂.process) := by
      ext ⟨t, ω⟩
      simp [Set.piecewise]
    rw [hpw]
    exact (u₁.memLp.restrict _).piecewise hset (u₂.memLp.restrict _)
  mem_constraint := fun t ω ↦ by
    by_cases ht : t ≤ τ
    · simp [ht, u₁.mem_constraint]
    · simp [ht, u₂.mem_constraint]

end WienerAdmissibleControl

end OptimizationDynamics.OptimalControl.Stochastic
