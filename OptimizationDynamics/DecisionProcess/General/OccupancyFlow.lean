/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Bellman
public import OptimizationDynamics.DecisionProcess.General.Sufficiency
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Graph
import OptimizationDynamics.Meta.Provenance

/-!
# Discounted occupancy measures, marginal flows, and flow-constraint characterization

For any general discounted MDP `M` on an arbitrary measurable state space `S` and a Polish
Standard-Borel action space `A`, this module generalizes `Finite.MarginalFlow` and
`Finite.OccupancyPolicy` to full measurable-state generality:

* **Normalized and unnormalized occupancy measures (`14.25`)**: `M.occupationMeasure π μ` (total
  mass `1`) and `M.unnormalizedOccupationMeasure π μ` (total mass `(1 - γ)⁻¹`), together with
  general admissible `MarginalFlow` sequences `ν : ℕ → Measure (S × A)` satisfying local
  time-step balances `ν_{n+1}.fst = M.transition ∘ₘ ν_n`, their discounted occupation
  measures, and exact stationary realization.
* **Flow-constraint characterization (`14.26`)**: `M.IsDiscountedFlow μ ν` (and its unnormalized
  counterpart `M.IsUnnormalizedDiscountedFlow μ η`) defines feasible discounted state-action
  occupancy measures via admissibility a.e. and the balance equation
  `ν.fst = (1 - γ) • μ + γ • (M.transition ∘ₘ ν)`. Using disintegration
  (`Measure.condKernel`), Kuratowski–Ryll-Nardzewski null-set repair, and discounted flow
  uniqueness, we prove exact equivalence between flow feasibility, stationary randomized Markov
  policy realization, and full-history admissible policy realization [puterman1994].
* **Potential, advantage, and weak-duality identities**: directly from the flow balance equation
  (even without admissibility), every `v : BoundedMeasurable S` satisfies exact discounted
  potential and advantage identities against `ν`, giving weak LP duality against every Bellman
  subsolution and feeding directly into the general performance difference lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Unnormalized occupancy measures and normalized/unnormalized correspondence -/

/-- Unnormalized discounted state-action occupation measure:
`η = ∑_{n ≥ 0} γ^n Law(S_n, A_n) = (1 - γ)⁻¹ • M.occupationMeasure π μ`. -/
noncomputable def unnormalizedOccupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : Measure (S × A) :=
  Measure.sum (fun n : ℕ ↦ ((M.discount : ℝ≥0∞) ^ n) • M.jointMarginal π μ n)

/-- Unnormalized discounted state occupation measure `η_S = η.fst`. -/
noncomputable def unnormalizedStateOccupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : Measure S :=
  (M.unnormalizedOccupationMeasure π μ).fst

theorem occupationMeasure_eq_smul_unnormalized
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) :
    M.occupationMeasure π μ =
      (1 - (M.discount : ℝ≥0∞)) • M.unnormalizedOccupationMeasure π μ := rfl

theorem unnormalizedOccupationMeasure_eq_smul_normalized
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) :
    M.unnormalizedOccupationMeasure π μ =
      (1 - (M.discount : ℝ≥0∞))⁻¹ • M.occupationMeasure π μ := by
  have hpos : (1 - (M.discount : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_of_lt M.discount_ennreal_lt_one).ne'
  rw [M.occupationMeasure_eq_smul_unnormalized π μ, smul_smul,
    ENNReal.inv_mul_cancel hpos M.one_sub_discount_ennreal_ne_top, one_smul]

theorem unnormalizedOccupationMeasure_apply
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S)
    {E : Set (S × A)} (hE : MeasurableSet E) :
    M.unnormalizedOccupationMeasure π μ E =
      ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n * M.jointMarginal π μ n E := by
  simp [unnormalizedOccupationMeasure, Measure.sum_apply _ hE]

theorem unnormalizedOccupationMeasure_univ
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.unnormalizedOccupationMeasure π μ Set.univ = (1 - (M.discount : ℝ≥0∞))⁻¹ := by
  rw [M.unnormalizedOccupationMeasure_apply π μ MeasurableSet.univ]
  simp_rw [measure_univ, mul_one]
  exact M.tsum_discount_ennreal

instance isFiniteMeasure_unnormalizedOccupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (M.unnormalizedOccupationMeasure π μ) :=
  ⟨by
    rw [M.unnormalizedOccupationMeasure_univ π μ]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt M.discount_ennreal_lt_one)⟩

theorem discountedReturn_eq_integral_unnormalizedOccupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn π μ =
      ∫ p, M.cost p.1 p.2 ∂M.unnormalizedOccupationMeasure π μ := by
  rw [M.discountedReturn_eq_integral_occupationMeasure π μ,
    M.occupationMeasure_eq_smul_unnormalized π μ, integral_smul_measure]
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  rw [hcoef, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ M.one_sub_discount_pos.ne', one_mul]

/-- Disintegration of a stationary policy's normalized occupation measure:
`ν = ν_S ⊗ₘ κ`. -/
theorem occupationMeasure_stationary_disintegrate (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.occupationMeasure (stationaryPolicy κ) μ =
      M.stateOccupationMeasure (stationaryPolicy κ) μ ⊗ₘ κ := by
  ext E hE
  rw [M.occupationMeasure_apply _ μ hE, Measure.compProd_apply hE]
  simp_rw [M.jointMarginal_stationary_eq_compProd μ κ, Measure.compProd_apply hE]
  have hf : M.stateOccupationMeasure (stationaryPolicy κ) μ =
      (1 - (M.discount : ℝ≥0∞)) •
        Measure.sum (fun n : ℕ ↦
          ((M.discount : ℝ≥0∞) ^ n) • M.stateMarginal (stationaryPolicy κ) μ n) := by
    ext B hB
    rw [M.stateOccupationMeasure_apply _ μ hB, Measure.smul_apply, Measure.sum_apply _ hB]
    simp [smul_eq_mul]
  rw [hf, lintegral_smul_measure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul]

/-! ### Feasible discounted flows and exact potential / advantage duality -/

/-- Normalized discounted state-action occupancy flow feasibility: `ν` is a probability measure on
`S × A`, supported a.e. on the admissible graph, satisfying
`ν.fst = (1 - γ) • μ + γ • (M.transition ∘ₘ ν)`. -/
structure IsDiscountedFlow (μ : Measure S) (ν : Measure (S × A)) : Prop where
  /-- Normalization: `ν` is a probability measure on `S × A`. -/
  isProbability : IsProbabilityMeasure ν
  /-- Support constraint: inadmissible state-action pairs have `ν`-measure zero. -/
  admissible_ae : ν {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0
  /-- Discounted flow balance equation. -/
  balance :
    ν.fst = (1 - (M.discount : ℝ≥0∞)) • μ +
      (M.discount : ℝ≥0∞) • (M.transition ∘ₘ ν)

/-- Unnormalized discounted state-action occupancy flow feasibility: `η` is a finite measure on
`S × A`, supported a.e. on the admissible graph, satisfying
`η.fst = μ + γ • (M.transition ∘ₘ η)`. -/
structure IsUnnormalizedDiscountedFlow (μ : Measure S) (η : Measure (S × A)) : Prop where
  /-- Finiteness of the unnormalized occupation measure. -/
  isFinite : IsFiniteMeasure η
  /-- Support constraint: inadmissible state-action pairs have `η`-measure zero. -/
  admissible_ae : η {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0
  /-- Unnormalized discounted flow balance equation. -/
  balance : η.fst = μ + (M.discount : ℝ≥0∞) • (M.transition ∘ₘ η)

theorem IsUnnormalizedDiscountedFlow.total_mass {μ : Measure S} [IsProbabilityMeasure μ]
    {η : Measure (S × A)} (hη : M.IsUnnormalizedDiscountedFlow μ η) :
    η Set.univ = (1 - (M.discount : ℝ≥0∞))⁻¹ := by
  have := hη.isFinite
  have huniv : η Set.univ = 1 + (M.discount : ℝ≥0∞) * η Set.univ := by
    have h := congrArg (fun ρ : Measure S ↦ ρ Set.univ) hη.balance
    simpa only [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul, measure_univ, one_mul,
      Measure.bind_apply MeasurableSet.univ M.transition.aemeasurable, lintegral_const] using h
  have hreal : (η Set.univ).toReal = 1 + (M.discount : ℝ) * (η Set.univ).toReal := by
    have h := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_add ENNReal.one_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top η Set.univ)),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at h
    exact h
  have hval : (η Set.univ).toReal = (1 - (M.discount : ℝ))⁻¹ := by
    have hne : 1 - (M.discount : ℝ) ≠ 0 := M.one_sub_discount_pos.ne'
    field_simp [hne]
    linarith
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top η Set.univ)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt M.discount_ennreal_lt_one).ne')).mp ?_
  rw [hval, ENNReal.toReal_inv, hcoef]

theorem isUnnormalizedDiscountedFlow_iff_isDiscountedFlow
    {μ : Measure S} [IsProbabilityMeasure μ] {η : Measure (S × A)} :
    M.IsUnnormalizedDiscountedFlow μ η ↔
      M.IsDiscountedFlow μ ((1 - (M.discount : ℝ≥0∞)) • η) := by
  have hpos : (1 - (M.discount : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_of_lt M.discount_ennreal_lt_one).ne'
  have htop : (1 - (M.discount : ℝ≥0∞)) ≠ ∞ := M.one_sub_discount_ennreal_ne_top
  constructor
  · intro hη
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · rw [Measure.smul_apply, smul_eq_mul, hη.total_mass, ENNReal.mul_inv_cancel hpos htop]
    · rw [Measure.smul_apply, smul_eq_mul, hη.admissible_ae, mul_zero]
    · ext B hB
      rw [Measure.fst_apply hB, Measure.smul_apply, smul_eq_mul, ← Measure.fst_apply hB,
        hη.balance, Measure.add_apply, Measure.smul_apply, smul_eq_mul, mul_add,
        Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      congr 1
      rw [Measure.bind_apply hB M.transition.aemeasurable,
        Measure.bind_apply hB M.transition.aemeasurable, lintegral_smul_measure, smul_eq_mul]
      ring
  · intro hν
    have := hν.isProbability
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · have huniv : (1 - (M.discount : ℝ≥0∞)) * η Set.univ = 1 := by
        simpa only [Measure.smul_apply, smul_eq_mul] using
          measure_univ (μ := (1 - (M.discount : ℝ≥0∞)) • η)
      have heq : η Set.univ = (1 - (M.discount : ℝ≥0∞))⁻¹ := by
        calc
          η Set.univ = (1 - (M.discount : ℝ≥0∞))⁻¹ *
              ((1 - (M.discount : ℝ≥0∞)) * η Set.univ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
          _ = (1 - (M.discount : ℝ≥0∞))⁻¹ := by rw [huniv, mul_one]
      rw [heq]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt M.discount_ennreal_lt_one)
    · have h0 :
          (1 - (M.discount : ℝ≥0∞)) * η {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
        simpa only [Measure.smul_apply, smul_eq_mul] using hν.admissible_ae
      exact (mul_eq_zero.mp h0).resolve_left hpos
    · ext B hB
      have hbal :=
        congrArg (fun ρ : Measure S ↦ (1 - (M.discount : ℝ≥0∞))⁻¹ * ρ B) hν.balance
      simp only [Measure.fst_apply hB, Measure.smul_apply, Measure.add_apply, smul_eq_mul] at hbal
      have hmul_fst : (1 - (M.discount : ℝ≥0∞))⁻¹ *
          ((1 - (M.discount : ℝ≥0∞)) * η (Prod.fst ⁻¹' B)) = η (Prod.fst ⁻¹' B) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      have hmul_mu :
          (1 - (M.discount : ℝ≥0∞))⁻¹ *
            ((1 - (M.discount : ℝ≥0∞)) * μ B) = μ B := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
      have hmul_bind : (1 - (M.discount : ℝ≥0∞))⁻¹ *
          ((M.discount : ℝ≥0∞) *
            (M.transition ∘ₘ ((1 - (M.discount : ℝ≥0∞)) • η)) B) =
          (M.discount : ℝ≥0∞) * (M.transition ∘ₘ η) B := by
        rw [Measure.bind_apply hB M.transition.aemeasurable,
          Measure.bind_apply hB M.transition.aemeasurable, lintegral_smul_measure, smul_eq_mul]
        calc
          (1 - (M.discount : ℝ≥0∞))⁻¹ *
              ((M.discount : ℝ≥0∞) *
                ((1 - (M.discount : ℝ≥0∞)) * ∫⁻ a, M.transition a B ∂η))
              = ((1 - (M.discount : ℝ≥0∞))⁻¹ * (1 - (M.discount : ℝ≥0∞))) *
                  ((M.discount : ℝ≥0∞) * ∫⁻ a, M.transition a B ∂η) := by ring
          _ = (M.discount : ℝ≥0∞) * ∫⁻ a, M.transition a B ∂η := by
            rw [ENNReal.inv_mul_cancel hpos htop, one_mul]
      rw [Measure.fst_apply hB, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [mul_add, hmul_fst, hmul_mu, hmul_bind] at hbal
      exact hbal

/-- Convexity of the set of feasible normalized discounted flows. -/
theorem isDiscountedFlow_convex {μ : Measure S} {ν₁ ν₂ : Measure (S × A)}
    (h₁ : M.IsDiscountedFlow μ ν₁) (h₂ : M.IsDiscountedFlow μ ν₂)
    {t : ℝ≥0∞} (ht : t ≤ 1) :
    M.IsDiscountedFlow μ (t • ν₁ + (1 - t) • ν₂) := by
  have := h₁.isProbability
  have := h₂.isProbability
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one, add_tsub_cancel_of_le ht]
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      h₁.admissible_ae, h₂.admissible_ae, mul_zero, mul_zero, add_zero]
  · ext B hB
    have hb₁ := congrArg (fun ρ : Measure S ↦ ρ B) h₁.balance
    have hb₂ := congrArg (fun ρ : Measure S ↦ ρ B) h₂.balance
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at hb₁ hb₂ ⊢
    rw [Measure.fst_apply hB, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, ← Measure.fst_apply hB, ← Measure.fst_apply hB, hb₁, hb₂]
    have hbind : (M.transition ∘ₘ (t • ν₁ + (1 - t) • ν₂)) B =
        t * (M.transition ∘ₘ ν₁) B + (1 - t) * (M.transition ∘ₘ ν₂) B := by
      simp_rw [Measure.bind_apply hB M.transition.aemeasurable]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        smul_eq_mul, smul_eq_mul]
    rw [hbind]
    calc
      t * ((1 - (M.discount : ℝ≥0∞)) * μ B +
          (M.discount : ℝ≥0∞) * (M.transition ∘ₘ ν₁) B) +
          (1 - t) * ((1 - (M.discount : ℝ≥0∞)) * μ B +
            (M.discount : ℝ≥0∞) * (M.transition ∘ₘ ν₂) B)
          = (t + (1 - t)) * ((1 - (M.discount : ℝ≥0∞)) * μ B) +
              (M.discount : ℝ≥0∞) *
                (t * (M.transition ∘ₘ ν₁) B +
                  (1 - t) * (M.transition ∘ₘ ν₂) B) := by ring
      _ = (1 - (M.discount : ℝ≥0∞)) * μ B +
            (M.discount : ℝ≥0∞) *
              (t * (M.transition ∘ₘ ν₁) B + (1 - t) * (M.transition ∘ₘ ν₂) B) := by
        rw [add_tsub_cancel_of_le ht, one_mul]

/-- **Discounted potential identity** from the flow balance equation alone (no admissibility
required): for every bounded measurable `v : S → ℝ`,
`∫ (v(s) - γ ∫ v(s') P(ds'|s,a)) dν = (1 - γ) ∫ v dμ`. -/
theorem potential_identity_of_balance {μ : Measure S} [IsProbabilityMeasure μ]
    {ν : Measure (S × A)} [IsProbabilityMeasure ν]
    (hbal : ν.fst = (1 - (M.discount : ℝ≥0∞)) • μ +
      (M.discount : ℝ≥0∞) • (M.transition ∘ₘ ν))
    (v : BoundedMeasurable S) :
    ∫ p, (v p.1 - (M.discount : ℝ) * ∫ s', v s' ∂M.transition p) ∂ν =
      (1 - (M.discount : ℝ)) * ∫ s, v s ∂μ := by
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hv_int : Integrable (fun p : S × A ↦ v p.1) ν :=
    Integrable.of_bound (v.measurable.comp measurable_fst).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm p.1)
  have hPv_int : Integrable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) ν :=
    Integrable.of_bound hm_int.aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition p))
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  have hfst_eq : ∫ p, v p.1 ∂ν = ∫ s, v s ∂ν.fst :=
    (integral_map measurable_fst.aemeasurable v.stronglyMeasurable.aestronglyMeasurable).symm
  have hbal_int : ∫ s, v s ∂ν.fst =
      (1 - (M.discount : ℝ)) * ∫ s, v s ∂μ +
        (M.discount : ℝ) * ∫ p, (∫ s', v s' ∂M.transition p) ∂ν := by
    conv_lhs => rw [hbal]
    rw [integral_add_measure ((v.integrable μ).smul_measure M.one_sub_discount_ennreal_ne_top)
        ((v.integrable (M.transition ∘ₘ ν)).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, hcoef,
      ENNReal.coe_toReal, integral_bind_kernel M.transition ν (v.integrable _)]
  rw [integral_sub hv_int (hPv_int.const_mul _), integral_const_mul, hfst_eq, hbal_int]
  ring

/-- **Discounted advantage identity** from the flow balance equation alone (no admissibility
required): for every bounded measurable `v : S → ℝ`,
`(1 - γ)⁻¹ ∫ (Q_v(s, a) - v(s)) dν = (1 - γ)⁻¹ ∫ c(s, a) dν - ∫ v dμ`. -/
theorem advantage_identity_of_balance {μ : Measure S} [IsProbabilityMeasure μ]
    {ν : Measure (S × A)} [IsProbabilityMeasure ν]
    (hbal : ν.fst = (1 - (M.discount : ℝ≥0∞)) • μ +
      (M.discount : ℝ≥0∞) • (M.transition ∘ₘ ν))
    (v : BoundedMeasurable S) :
    (1 - (M.discount : ℝ))⁻¹ * ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν =
      (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν - ∫ s, v s ∂μ := by
  have hcost_int : Integrable (fun p : S × A ↦ M.cost p.1 p.2) ν :=
    Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound p.1 p.2)
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hv_int : Integrable (fun p : S × A ↦ v p.1) ν :=
    Integrable.of_bound (v.measurable.comp measurable_fst).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm p.1)
  have hPv_int : Integrable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) ν :=
    Integrable.of_bound hm_int.aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition p))
  have hsub_int : Integrable
      (fun p : S × A ↦ v p.1 - (M.discount : ℝ) * ∫ s', v s' ∂M.transition p) ν :=
    hv_int.sub (hPv_int.const_mul _)
  have hsplit : ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν =
      ∫ p, M.cost p.1 p.2 ∂ν -
        ∫ p, (v p.1 - (M.discount : ℝ) * ∫ s', v s' ∂M.transition p) ∂ν := by
    rw [← integral_sub hcost_int hsub_int]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [actionValue]; ring
  rw [hsplit, M.potential_identity_of_balance hbal v, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ M.one_sub_discount_pos.ne', one_mul]

/-- Weak LP duality for feasible discounted flows: every Bellman subsolution `v` (satisfying
`v s ≤ Q_v(s, a)` for all `s` and `a ∈ Γ(s)`) lower-bounds the discounted cost of every
feasible flow `ν`. -/
theorem IsDiscountedFlow.weak_duality {μ : Measure S} [IsProbabilityMeasure μ]
    {ν : Measure (S × A)} (hν : M.IsDiscountedFlow μ ν)
    {v : BoundedMeasurable S} (hv : ∀ s, ∀ a ∈ M.admissible s, v s ≤ M.actionValue v s a) :
    ∫ s, v s ∂μ ≤ (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν := by
  have := hν.isProbability
  have hnonneg : 0 ≤ ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν := by
    refine integral_nonneg_of_ae ?_
    have hae : ∀ᵐ p ∂ν, p.2 ∈ M.admissible p.1 := ae_iff.mpr hν.admissible_ae
    filter_upwards [hae] with p hp
    exact sub_nonneg.mpr (hv p.1 p.2 hp)
  have hmul : 0 ≤ (1 - (M.discount : ℝ))⁻¹ *
      ∫ p, (M.actionValue v p.1 p.2 - v p.1) ∂ν :=
    mul_nonneg (inv_nonneg.mpr M.one_sub_discount_pos.le) hnonneg
  rw [M.advantage_identity_of_balance hν.balance v] at hmul
  linarith

/-! ### General measurable marginal flows (`14.25`) -/

/-- A time-indexed admissible state-action marginal flow starting from `μ` on an arbitrary
measurable state space `S` and action space `A`: each `joint n` is an admissible probability
measure on `S × A`, with `joint 0` having state marginal `μ` and each `joint (n + 1)` having
state marginal `M.transition ∘ₘ joint n`. -/
structure MarginalFlow (μ : Measure S) where
  /-- Joint state-action marginal distribution at step `n`. -/
  joint : ℕ → Measure (S × A)
  /-- Each marginal is a probability measure. -/
  isProbability : ∀ n, IsProbabilityMeasure (joint n)
  /-- Each marginal is supported a.e. on the admissible state-action graph. -/
  admissible_ae : ∀ n, joint n {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0
  /-- Initial state marginal equals `μ`. -/
  initial_eq : (joint 0).fst = μ
  /-- One-step Markov propagation law. -/
  step_eq : ∀ n, (joint (n + 1)).fst = M.transition ∘ₘ joint n

/-- Normalized discounted occupation measure induced by a general `MarginalFlow`. -/
noncomputable def MarginalFlow.occupationMeasure {μ : Measure S} (F : M.MarginalFlow μ) :
    Measure (S × A) :=
  (1 - (M.discount : ℝ≥0∞)) •
    Measure.sum (fun n : ℕ ↦ ((M.discount : ℝ≥0∞) ^ n) • F.joint n)

/-- Every admissible full-history policy induces a `MarginalFlow` whose occupation measure matches
`M.occupationMeasure π μ`. -/
noncomputable def marginalFlowOfPolicy [BorelSpace A] [PolishSpace A]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    M.MarginalFlow μ where
  joint n := M.jointMarginal π μ n
  isProbability n := ⟨by
    rw [jointMarginal, Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ]
    simp⟩
  admissible_ae n := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
      M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
        (fun s ↦ (M.isCompact_admissible s).isClosed)
    have hae := M.ae_admissible_trajectoryMeasure π μ hπ n
    rw [ae_iff] at hae
    rw [jointMarginal, Measure.map_apply (measurable_pi_apply n) hG.compl]
    exact hae
  initial_eq := by
    rw [← M.stateMarginal_eq_fst π μ 0, M.stateMarginal_zero π μ]
  step_eq n := by
    rw [← M.stateMarginal_eq_fst π μ (n + 1), M.stateMarginal_succ π μ n]

theorem marginalFlowOfPolicy_occupationMeasure [BorelSpace A] [PolishSpace A]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    (M.marginalFlowOfPolicy π μ hπ).occupationMeasure = M.occupationMeasure π μ := rfl

/-- Every admissible marginal flow induces a feasible normalized discounted occupancy measure
[puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, discounted occupation measures"
  (relation := generalizes)]
theorem MarginalFlow.isDiscountedFlow [BorelSpace A] [PolishSpace A]
    {μ : Measure S}
    (F : M.MarginalFlow μ) : M.IsDiscountedFlow μ F.occupationMeasure := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have := F.isProbability
  have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
    M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
      (fun s ↦ (M.isCompact_admissible s).isClosed)
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [MarginalFlow.occupationMeasure, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, M.tsum_discount_ennreal]
    exact ENNReal.mul_inv_cancel (tsub_pos_of_lt M.discount_ennreal_lt_one).ne'
      M.one_sub_discount_ennreal_ne_top
  · rw [MarginalFlow.occupationMeasure, Measure.smul_apply, Measure.sum_apply _ hG.compl]
    simp [F.admissible_ae]
  · ext B hB
    have hsplit :
        ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n * (F.joint n).fst B =
          (F.joint 0).fst B +
            ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ (n + 1) * (F.joint (n + 1)).fst B := by
      have h := (tsum_eq_zero_add' (f := fun n : ℕ ↦
        (M.discount : ℝ≥0∞) ^ n * (F.joint n).fst B) ENNReal.summable)
      simpa only [pow_zero, one_mul] using h
    rw [Measure.fst_apply hB, MarginalFlow.occupationMeasure, Measure.smul_apply,
      Measure.sum_apply _ (measurable_fst hB)]
    simp_rw [Measure.smul_apply, smul_eq_mul, ← Measure.fst_apply hB]
    rw [hsplit, F.initial_eq, mul_add, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [Measure.bind_apply hB M.transition.aemeasurable]
    simp_rw [lintegral_smul_measure, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_assoc,
      mul_comm (M.discount : ℝ≥0∞) (1 - (M.discount : ℝ≥0∞)), mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [F.step_eq n, Measure.bind_apply hB M.transition.aemeasurable, pow_succ', mul_assoc]

/-! ### Exact flow-constraint characterization via KRN disintegration (`14.26`) -/

/-- Every admissible full-history policy produces a feasible normalized discounted occupancy
measure. -/
theorem occupationMeasure_isDiscountedFlow [BorelSpace A] [PolishSpace A]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    M.IsDiscountedFlow μ (M.occupationMeasure π μ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
    M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
      (fun s ↦ (M.isCompact_admissible s).isClosed)
  refine ⟨M.isProbabilityMeasure_occupationMeasure π μ, ?_,
    M.stateOccupationMeasure_balance π μ⟩
  rw [M.occupationMeasure_apply π μ hG.compl]
  have hzero (n : ℕ) :
      M.jointMarginal π μ n {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
    have hae := M.ae_admissible_trajectoryMeasure π μ hπ n
    rw [ae_iff] at hae
    rw [jointMarginal, Measure.map_apply (measurable_pi_apply n) hG.compl]
    exact hae
  simp [hzero]

/-- **Converse flow realization (Puterman Theorem 6.2.10 / Altman Theorem 3.1).** On an arbitrary
measurable state space `S` and Polish Standard-Borel action space `A`, every feasible normalized
discounted flow `ν` is realized identically as the occupation measure of an everywhere admissible
stationary randomized Markov kernel `κ : Kernel S A`, obtained by `Measure.condKernel`
disintegration and Kuratowski–Ryll-Nardzewski null-set repair [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := generalizes)]
theorem exists_stationary_of_isDiscountedFlow
    [BorelSpace A] [PolishSpace A] [StandardBorelSpace A] [Nonempty A]
    {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure (S × A)}
    (hν : M.IsDiscountedFlow μ ν) :
    ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧
      M.occupationMeasure (stationaryPolicy κ) μ = ν ∧
      M.discountedReturn (stationaryPolicy κ) μ =
        (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have : IsProbabilityMeasure ν := hν.isProbability
  let κ₀ : Kernel S A := ν.condKernel
  have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
    M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
      (fun s ↦ (M.isCompact_admissible s).isClosed)
  have hdisint : ν.fst ⊗ₘ κ₀ = ν := Measure.IsCondKernel.disintegrate
  have hbad_null : ν.fst {s : S | κ₀ s (M.admissible s) ≠ 1} = 0 := by
    have hlin : ∫⁻ s, κ₀ s (M.admissible s)ᶜ ∂ν.fst = 0 := by
      have h0 : (ν.fst ⊗ₘ κ₀) {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
        rw [hdisint]; exact hν.admissible_ae
      rw [Measure.compProd_apply hG.compl] at h0
      exact h0
    have hmeas_compl : Measurable (fun s : S ↦ κ₀ s (M.admissible s)ᶜ) := by
      have h : (fun s : S ↦ κ₀ s (M.admissible s)ᶜ) =
          fun s : S ↦ ∫⁻ a,
            ({p : S × A | p.2 ∈ M.admissible p.1}ᶜ).indicator
              (1 : S × A → ℝ≥0∞) (s, a) ∂κ₀ s := by
        funext s
        have hind : (fun a : A ↦
            ({p : S × A | p.2 ∈ M.admissible p.1}ᶜ).indicator
              (1 : S × A → ℝ≥0∞) (s, a)) =
            (M.admissible s)ᶜ.indicator (fun _ : A ↦ (1 : ℝ≥0∞)) := by
          funext a; by_cases ha : a ∈ M.admissible s <;> simp [ha]
        rw [hind, lintegral_indicator (M.isCompact_admissible s).isClosed.measurableSet.compl]
        simp
      rw [h]
      exact (measurable_const.indicator hG.compl).lintegral_kernel_prod_right'
    have hae : ∀ᵐ s ∂ν.fst, κ₀ s (M.admissible s)ᶜ = 0 :=
      (lintegral_eq_zero_iff hmeas_compl).mp hlin
    rw [ae_iff] at hae
    have heq_set :
        {s : S | κ₀ s (M.admissible s) ≠ 1} = {s : S | ¬κ₀ s (M.admissible s)ᶜ = 0} := by
      ext s
      simp only [Set.mem_ofPred_eq, not_iff_not]
      rw [measure_compl (M.isCompact_admissible s).isClosed.measurableSet (measure_ne_top _ _),
        measure_univ]
      exact ⟨fun h ↦ by rw [h, tsub_self],
        fun h ↦ le_antisymm
          (by calc κ₀ s (M.admissible s) ≤ κ₀ s Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ)
          (tsub_eq_zero_iff_le.mp h)⟩
    rw [heq_set]
    exact hae
  have hbad_meas : MeasurableSet {s : S | κ₀ s (M.admissible s) ≠ 1} := by
    have hmeas_adm : Measurable (fun s : S ↦ κ₀ s (M.admissible s)) := by
      have h : (fun s : S ↦ κ₀ s (M.admissible s)) =
          fun s : S ↦ ∫⁻ a,
            ({p : S × A | p.2 ∈ M.admissible p.1}).indicator
              (1 : S × A → ℝ≥0∞) (s, a) ∂κ₀ s := by
        funext s
        have hind : (fun a : A ↦
            ({p : S × A | p.2 ∈ M.admissible p.1}).indicator
              (1 : S × A → ℝ≥0∞) (s, a)) =
            (M.admissible s).indicator (fun _ : A ↦ (1 : ℝ≥0∞)) := by
          funext a; by_cases ha : a ∈ M.admissible s <;> simp [ha]
        rw [hind, lintegral_indicator (M.isCompact_admissible s).isClosed.measurableSet]
        simp
      rw [h]
      exact (measurable_const.indicator hG).lintegral_kernel_prod_right'
    exact (measurableSet_eq_fun hmeas_adm measurable_const).compl
  obtain ⟨σ₀, hσ₀_meas, hσ₀_mem⟩ := Correspondence.exists_measurable_forall_mem
    (fun s ↦ (M.isCompact_admissible s).isClosed)
    M.nonempty_admissible M.isEffrosMeasurable_admissible
  let κ : Kernel S A := Kernel.piecewise hbad_meas (Kernel.deterministic σ₀ hσ₀_meas) κ₀
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun s ↦ ?_⟩
    dsimp only [κ]
    rw [Kernel.piecewise_apply]
    split_ifs <;> infer_instance
  have hκ_adm : M.IsAdmissibleStationary κ := by
    intro s
    dsimp only [κ]
    rw [Kernel.piecewise_apply]
    split_ifs with hs
    · rw [Kernel.deterministic_apply,
        Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet]
      exact Set.indicator_of_mem (hσ₀_mem s) 1
    · exact not_not.mp hs
  have hκ_disint : ν.fst ⊗ₘ κ = ν := by
    calc
      ν.fst ⊗ₘ κ = ν.fst ⊗ₘ κ₀ := by
        ext E hE
        rw [Measure.compProd_apply hE, Measure.compProd_apply hE]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_iff.mpr hbad_null] with s hs
        dsimp only [κ]
        rw [Kernel.piecewise_apply]
        simp [hs]
      _ = ν := hdisint
  have hocc_stat_disint := M.occupationMeasure_stationary_disintegrate κ μ
  have hbal_nu :
      ν.fst = (1 - (M.discount : ℝ≥0∞)) • μ +
        (M.discount : ℝ≥0∞) • (M.policyTransition κ ∘ₘ ν.fst) := by
    have hb := hν.balance
    have hbind : M.transition ∘ₘ ν = M.policyTransition κ ∘ₘ ν.fst := by
      conv_lhs => rw [← hκ_disint]
      ext B hB
      rw [Measure.bind_apply hB M.transition.aemeasurable,
        Measure.bind_apply hB (M.policyTransition κ).aemeasurable,
        Measure.lintegral_compProd (M.transition.measurable_coe hB)]
      refine lintegral_congr fun s ↦ (M.policyTransition_apply κ s hB).symm
    rw [hbind] at hb
    exact hb
  have hbal_stat :
      M.stateOccupationMeasure (stationaryPolicy κ) μ =
        (1 - (M.discount : ℝ≥0∞)) • μ +
          (M.discount : ℝ≥0∞) •
            (M.policyTransition κ ∘ₘ M.stateOccupationMeasure (stationaryPolicy κ) μ) := by
    have hb := M.stateOccupationMeasure_balance (stationaryPolicy κ) μ
    have hbind :
        M.transition ∘ₘ M.occupationMeasure (stationaryPolicy κ) μ =
          M.policyTransition κ ∘ₘ M.stateOccupationMeasure (stationaryPolicy κ) μ := by
      rw [hocc_stat_disint]
      ext B hB
      rw [Measure.bind_apply hB M.transition.aemeasurable,
        Measure.bind_apply hB (M.policyTransition κ).aemeasurable,
        Measure.lintegral_compProd (M.transition.measurable_coe hB)]
      refine lintegral_congr fun s ↦ (M.policyTransition_apply κ s hB).symm
    rw [hbind] at hb
    exact hb
  have hstate_eq : M.stateOccupationMeasure (stationaryPolicy κ) μ = ν.fst :=
    M.discounted_flow_unique hbal_stat hbal_nu
  have hocc_eq : M.occupationMeasure (stationaryPolicy κ) μ = ν := by
    rw [hocc_stat_disint, hstate_eq, hκ_disint]
  have hret_eq : M.discountedReturn (stationaryPolicy κ) μ =
      (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂ν := by
    rw [M.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ) μ, hocc_eq]
  exact ⟨κ, hκ_markov, hκ_adm, hocc_eq, hret_eq⟩

/-- **Exact occupancy flow-constraint characterization** on an arbitrary measurable state space
`S` and Polish Standard-Borel action space `A`: a measure `ν` on `S × A` satisfies the discounted
flow constraints if and only if it is the occupation measure of an everywhere admissible
stationary randomized Markov policy [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := generalizes)]
theorem isDiscountedFlow_iff_exists_stationary_policy
    [BorelSpace A] [PolishSpace A] [StandardBorelSpace A] [Nonempty A]
    {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure (S × A)} :
    M.IsDiscountedFlow μ ν ↔
      ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
        M.IsAdmissibleStationary κ ∧
        M.occupationMeasure (stationaryPolicy κ) μ = ν := by
  constructor
  · intro hν
    obtain ⟨κ, hmk, hadm, hocc, _⟩ := M.exists_stationary_of_isDiscountedFlow hν
    exact ⟨κ, hmk, hadm, hocc⟩
  · rintro ⟨κ, _, hadm, rfl⟩
    exact M.occupationMeasure_isDiscountedFlow (stationaryPolicy κ) μ
      ((M.isAdmissiblePolicy_stationaryPolicy_iff κ).mpr hadm)

/-- Exact equivalence between feasible discounted flows and occupation measures of admissible
full-history randomized policies [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := generalizes)]
theorem isDiscountedFlow_iff_exists_history_policy
    [BorelSpace A] [PolishSpace A] [StandardBorelSpace A] [Nonempty A]
    {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure (S × A)} :
    M.IsDiscountedFlow μ ν ↔
      ∃ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        (_ : IsMarkovKernel π.initial) (_ : ∀ n, IsMarkovKernel (π.continuation n)),
        M.IsAdmissiblePolicy π ∧
        M.occupationMeasure π μ = ν := by
  constructor
  · intro hν
    obtain ⟨κ, _, hadm, hocc, _⟩ := M.exists_stationary_of_isDiscountedFlow hν
    exact ⟨stationaryPolicy κ, inferInstance, inferInstance,
      (M.isAdmissiblePolicy_stationaryPolicy_iff κ).mpr hadm, hocc⟩
  · rintro ⟨π, _, _, hπ, rfl⟩
    exact M.occupationMeasure_isDiscountedFlow π μ hπ

/-- Every admissible marginal flow admits an everywhere admissible stationary randomized Markov
kernel with the identical normalized discounted occupation measure [puterman1994]. -/
theorem MarginalFlow.exists_stationary_realization
    [BorelSpace A] [PolishSpace A] [StandardBorelSpace A] [Nonempty A]
    {μ : Measure S} [IsProbabilityMeasure μ] (F : M.MarginalFlow μ) :
    ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧
      M.occupationMeasure (stationaryPolicy κ) μ = F.occupationMeasure := by
  obtain ⟨κ, hmk, hadm, hocc, _⟩ := M.exists_stationary_of_isDiscountedFlow F.isDiscountedFlow
  exact ⟨κ, hmk, hadm, hocc⟩

end OptimizationDynamics.GeneralMDP
