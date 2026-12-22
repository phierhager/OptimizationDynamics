/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Basic
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Graph
import OptimizationDynamics.Meta.Provenance

/-!
# Discounted occupation measures and sufficiency of stationary Markov policies

For any general discounted MDP `M` on an arbitrary measurable state space `S` and a Polish
Standard-Borel action space `A`, every admissible full-history randomized policy `π` and initial
probability measure `μ` induces a normalized discounted state-action occupation probability measure
`M.occupationMeasure π μ` on `S × A` from the Ionescu–Tulcea trajectory marginals.

Using mathlib's disintegration theorem (`Measure.condKernel`), Kuratowski–Ryll-Nardzewski
(`Correspondence.exists_measurable_forall_mem`) to enforce everywhere admissibility on null sets,
and uniqueness of discounted invariant flows, we prove **exact stationary randomized realization**:
for every admissible full-history policy `π` and initial probability measure `μ`, there exists an
everywhere admissible stationary randomized Markov kernel `κ : Kernel S A` with the **identical**
discounted state-action occupation measure and the **identical** discounted expected cost, with no
continuity assumptions on the cost or transition kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Normalized discounted state-action occupation measure of a full-history policy under initial
law `μ`: `ν = (1 - γ) ∑_{n ≥ 0} γ^n Law(S_n, A_n)`. -/
noncomputable def occupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : Measure (S × A) :=
  ((1 - (M.discount : ℝ≥0∞)) •
    Measure.sum (fun n : ℕ ↦ ((M.discount : ℝ≥0∞) ^ n) • M.jointMarginal π μ n))

/-- Normalized discounted state occupation measure: `ν_S = ν.fst`. -/
noncomputable def stateOccupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S) : Measure S :=
  (M.occupationMeasure π μ).fst

theorem occupationMeasure_apply
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S)
    {E : Set (S × A)} (hE : MeasurableSet E) :
    M.occupationMeasure π μ E =
      (1 - (M.discount : ℝ≥0∞)) *
        ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n * M.jointMarginal π μ n E := by
  simp [occupationMeasure, Measure.sum_apply _ hE]

theorem stateOccupationMeasure_apply
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S)
    {B : Set S} (hB : MeasurableSet B) :
    M.stateOccupationMeasure π μ B =
      (1 - (M.discount : ℝ≥0∞)) *
        ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n * M.stateMarginal π μ n B := by
  rw [stateOccupationMeasure, Measure.fst_apply hB,
    M.occupationMeasure_apply π μ (measurable_fst hB)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [M.stateMarginal_eq_fst π μ n, Measure.fst_apply hB]

theorem discount_ennreal_lt_one : (M.discount : ℝ≥0∞) < 1 := by
  exact_mod_cast M.discount_lt_one

theorem one_sub_discount_ennreal_ne_top : (1 - (M.discount : ℝ≥0∞)) ≠ ∞ :=
  ENNReal.sub_ne_top ENNReal.one_ne_top

theorem tsum_discount_ennreal :
    ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n = (1 - (M.discount : ℝ≥0∞))⁻¹ :=
  ENNReal.tsum_geometric (M.discount : ℝ≥0∞)

theorem isProbabilityMeasure_occupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (M.occupationMeasure π μ) := by
  refine ⟨?_⟩
  rw [M.occupationMeasure_apply π μ MeasurableSet.univ]
  simp_rw [measure_univ, mul_one]
  rw [M.tsum_discount_ennreal]
  have hpos : (1 - (M.discount : ℝ≥0∞)) ≠ 0 := (tsub_pos_of_lt M.discount_ennreal_lt_one).ne'
  exact ENNReal.mul_inv_cancel hpos M.one_sub_discount_ennreal_ne_top

instance
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (M.occupationMeasure π μ) :=
  M.isProbabilityMeasure_occupationMeasure π μ

instance
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (M.stateOccupationMeasure π μ) :=
  ⟨by
    rw [stateOccupationMeasure, Measure.fst_apply MeasurableSet.univ]
    simp⟩

/-- The discounted state-action occupation measure satisfies the exact flow balance equation
`ν_S = (1 - γ) • μ + γ • (M.transition ∘ₘ ν)`. -/
theorem stateOccupationMeasure_balance
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.stateOccupationMeasure π μ =
      (1 - (M.discount : ℝ≥0∞)) • μ +
        (M.discount : ℝ≥0∞) • (M.transition ∘ₘ M.occupationMeasure π μ) := by
  ext B hB
  have hsplit :
      ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n * M.stateMarginal π μ n B =
        M.stateMarginal π μ 0 B +
          ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ (n + 1) * M.stateMarginal π μ (n + 1) B := by
    have h := (tsum_eq_zero_add' (f := fun n : ℕ ↦
      (M.discount : ℝ≥0∞) ^ n * M.stateMarginal π μ n B) ENNReal.summable)
    simpa only [pow_zero, one_mul] using h
  rw [M.stateOccupationMeasure_apply π μ hB, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, hsplit, M.stateMarginal_zero π μ]
  rw [mul_add]
  congr 1
  rw [Measure.bind_apply hB M.transition.aemeasurable]
  simp_rw [occupationMeasure, lintegral_smul_measure, lintegral_sum_measure, lintegral_smul_measure]
  have hRHS : (M.discount : ℝ≥0∞) *
      ((1 - (M.discount : ℝ≥0∞)) *
        ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n * ∫⁻ p, M.transition p B ∂M.jointMarginal π μ n) =
      (1 - (M.discount : ℝ≥0∞)) *
        ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ (n + 1) * M.stateMarginal π μ (n + 1) B := by
    rw [← mul_assoc, mul_comm (M.discount : ℝ≥0∞) (1 - (M.discount : ℝ≥0∞)), mul_assoc]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [M.stateMarginal_succ π μ n, Measure.bind_apply hB M.transition.aemeasurable,
      pow_succ', mul_assoc]
  simpa only [smul_eq_mul] using hRHS.symm

/-- **Uniqueness of discounted invariant probability flows.** If two probability measures satisfy
the same affine fixed-point equation `ρ = (1 - γ) • μ + γ • (K ∘ₘ ρ)` for a Markov kernel `K` and
strict discount `0 ≤ γ < 1`, then `ρ₁ = ρ₂`. -/
theorem discounted_flow_unique {K : Kernel S S} [IsMarkovKernel K]
    {μ ρ₁ ρ₂ : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h₁ : ρ₁ = (1 - (M.discount : ℝ≥0∞)) • μ + (M.discount : ℝ≥0∞) • (K ∘ₘ ρ₁))
    (h₂ : ρ₂ = (1 - (M.discount : ℝ≥0∞)) • μ + (M.discount : ℝ≥0∞) • (K ∘ₘ ρ₂)) :
    ρ₁ = ρ₂ := by
  let Kop (f : BoundedMeasurable S) : BoundedMeasurable S :=
    { toFun := fun s ↦ ∫ s', f s' ∂K s
      measurable_toFun :=
        ((f.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × S))).integral_kernel_prod_right'
            (κ := K.comap Prod.fst measurable_fst)).measurable.comp
          (measurable_id.prodMk measurable_id)
      exists_bound := ⟨‖f‖, fun s ↦ f.abs_integral_le_norm (K s)⟩ }
  have hKop_norm (f : BoundedMeasurable S) : ‖Kop f‖ ≤ ‖f‖ :=
    (BoundedMeasurable.norm_le_iff (norm_nonneg f)).mpr fun s ↦ f.abs_integral_le_norm (K s)
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  have hint_eq (ρ : Measure S) [IsProbabilityMeasure ρ]
      (hρ : ρ = (1 - (M.discount : ℝ≥0∞)) • μ + (M.discount : ℝ≥0∞) • (K ∘ₘ ρ))
      (f : BoundedMeasurable S) :
      ∫ s, f s ∂ρ = (1 - (M.discount : ℝ)) * ∫ s, f s ∂μ +
        (M.discount : ℝ) * ∫ s, Kop f s ∂ρ := by
    conv_lhs => rw [hρ]
    rw [integral_add_measure ((f.integrable μ).smul_measure M.one_sub_discount_ennreal_ne_top)
        ((f.integrable (K ∘ₘ ρ)).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, hcoef,
      ENNReal.coe_toReal, integral_bind_kernel K ρ (f.integrable (K ∘ₘ ρ))]
    rfl
  have hiter (N : ℕ) (f : BoundedMeasurable S) :
      |∫ s, f s ∂ρ₁ - ∫ s, f s ∂ρ₂| ≤ 2 * (M.discount : ℝ) ^ N * ‖f‖ := by
    induction N generalizing f with
    | zero =>
      simp only [pow_zero, mul_one]
      have h1 := f.abs_integral_le_norm ρ₁
      have h2 := f.abs_integral_le_norm ρ₂
      exact (abs_sub _ _).trans (by linarith)
    | succ N ih =>
      rw [hint_eq ρ₁ h₁ f, hint_eq ρ₂ h₂ f,
        show ∀ a b c : ℝ, a + b - (a + c) = b - c by intros; ring,
        ← mul_sub, abs_mul, abs_of_nonneg M.discount_nonneg, pow_succ']
      calc
        (M.discount : ℝ) * |∫ s, Kop f s ∂ρ₁ - ∫ s, Kop f s ∂ρ₂|
            ≤ (M.discount : ℝ) * (2 * (M.discount : ℝ) ^ N * ‖Kop f‖) :=
          mul_le_mul_of_nonneg_left (ih (Kop f)) M.discount_nonneg
        _ ≤ (M.discount : ℝ) * (2 * (M.discount : ℝ) ^ N * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hKop_norm f)
              (mul_nonneg (by positivity) (pow_nonneg M.discount_nonneg N)))
            M.discount_nonneg
        _ = 2 * ((M.discount : ℝ) * (M.discount : ℝ) ^ N) * ‖f‖ := by ring
  ext B hB
  let f := BoundedMeasurable.indicator B hB
  have hzero : |∫ s, f s ∂ρ₁ - ∫ s, f s ∂ρ₂| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    have htend : Tendsto (fun N : ℕ ↦ 2 * (M.discount : ℝ) ^ N * ‖f‖) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
        M.discount_lt_one_real).const_mul 2).mul_const ‖f‖
      simpa only [mul_zero, zero_mul] using h
    exact ge_of_tendsto' htend fun N ↦ hiter N f
  have heq_int : ∫ s, f s ∂ρ₁ = ∫ s, f s ∂ρ₂ := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have heval (ρ : Measure S) [IsProbabilityMeasure ρ] : ∫ s, f s ∂ρ = (ρ B).toReal := by
    change ∫ s, B.indicator (fun _ ↦ (1 : ℝ)) s ∂ρ = (ρ B).toReal
    rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one, measureReal_def]
  rw [heval ρ₁, heval ρ₂] at heq_int
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ₁ B) (measure_ne_top ρ₂ B)).mp heq_int

/-- Express the discounted expected cost directly as an integral against the normalized
discounted state-action occupation measure. -/
theorem discountedReturn_eq_integral_occupationMeasure
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    M.discountedReturn π μ =
      (1 - (M.discount : ℝ))⁻¹ * ∫ p, M.cost p.1 p.2 ∂M.occupationMeasure π μ := by
  let μsum : Measure (S × A) :=
    Measure.sum (fun n : ℕ ↦ ((M.discount : ℝ≥0∞) ^ n) • M.jointMarginal π μ n)
  have : IsFiniteMeasure μsum := by
    refine ⟨?_⟩
    change μsum Set.univ < ∞
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, M.tsum_discount_ennreal]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt M.discount_ennreal_lt_one)
  have hint_sum : Integrable (fun p : S × A ↦ M.cost p.1 p.2) μsum :=
    Integrable.of_bound M.measurable_cost.aestronglyMeasurable M.costBound
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound p.1 p.2)
  rw [occupationMeasure, integral_smul_measure, integral_sum_measure hint_sum]
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  rw [hcoef, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ M.one_sub_discount_pos.ne', one_mul, discountedReturn]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ← M.stageCost_eq_integral_jointMarginal π μ n]
  simp [ENNReal.toReal_pow]

/-- **Exact stationary randomized sufficiency (Puterman Theorem 6.2.10 / Hernández-Lerma & Lasserre
Theorem 6.3.7).** On an arbitrary measurable state space `S` and Polish Standard-Borel action space
`A` (with no continuity assumptions on the cost or transition kernel), every admissible full-history
randomized policy `π` and initial probability measure `μ` admit an everywhere admissible stationary
randomized Markov kernel `κ : Kernel S A` with the **identical** discounted state-action occupation
measure and the **identical** discounted expected cost [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := generalizes)]
theorem stationary_realization_of_history_policy
    [BorelSpace A] [PolishSpace A] [StandardBorelSpace A] [Nonempty A]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) :
    ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
      M.IsAdmissibleStationary κ ∧
      M.occupationMeasure (stationaryPolicy κ) μ = M.occupationMeasure π μ ∧
      M.discountedReturn (stationaryPolicy κ) μ = M.discountedReturn π μ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  let ν := M.occupationMeasure π μ
  let κ₀ : Kernel S A := ν.condKernel
  have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
    M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
      (fun s ↦ (M.isCompact_admissible s).isClosed)
  have hν_compl : ν {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
    rw [M.occupationMeasure_apply π μ hG.compl]
    have hzero (n : ℕ) : M.jointMarginal π μ n {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
      have hae := M.ae_admissible_trajectoryMeasure π μ hπ n
      rw [ae_iff] at hae
      rw [jointMarginal, Measure.map_apply (measurable_pi_apply n) hG.compl]
      exact hae
    simp [hzero]
  have hdisint : ν.fst ⊗ₘ κ₀ = ν := Measure.IsCondKernel.disintegrate
  have hbad_null : ν.fst {s : S | κ₀ s (M.admissible s) ≠ 1} = 0 := by
    have hlin : ∫⁻ s, κ₀ s (M.admissible s)ᶜ ∂ν.fst = 0 := by
      have h0 : (ν.fst ⊗ₘ κ₀) {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
        rw [hdisint]; exact hν_compl
      rw [Measure.compProd_apply hG.compl] at h0
      exact h0
    have hmeas_compl : Measurable (fun s : S ↦ κ₀ s (M.admissible s)ᶜ) := by
      have h : (fun s : S ↦ κ₀ s (M.admissible s)ᶜ) =
          fun s : S ↦ ∫⁻ a,
            ({p : S × A | p.2 ∈ M.admissible p.1}ᶜ).indicator (1 : S × A → ℝ≥0∞) (s, a) ∂κ₀ s := by
        funext s
        have hind : (fun a : A ↦
            ({p : S × A | p.2 ∈ M.admissible p.1}ᶜ).indicator (1 : S × A → ℝ≥0∞) (s, a)) =
            (M.admissible s)ᶜ.indicator (fun _ : A ↦ (1 : ℝ≥0∞)) := by
          funext a
          by_cases ha : a ∈ M.admissible s <;> simp [ha]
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
            ({p : S × A | p.2 ∈ M.admissible p.1}).indicator (1 : S × A → ℝ≥0∞) (s, a) ∂κ₀ s := by
        funext s
        have hind : (fun a : A ↦
            ({p : S × A | p.2 ∈ M.admissible p.1}).indicator (1 : S × A → ℝ≥0∞) (s, a)) =
            (M.admissible s).indicator (fun _ : A ↦ (1 : ℝ≥0∞)) := by
          funext a
          by_cases ha : a ∈ M.admissible s <;> simp [ha]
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
  have hocc_stat_disint :
      M.occupationMeasure (stationaryPolicy κ) μ =
        M.stateOccupationMeasure (stationaryPolicy κ) μ ⊗ₘ κ := by
    ext E hE
    rw [M.occupationMeasure_apply _ μ hE, Measure.compProd_apply hE]
    simp_rw [M.jointMarginal_stationary_eq_compProd μ κ, Measure.compProd_apply hE]
    have hsum :
        ∫⁻ s, κ s (Prod.mk s ⁻¹' E) ∂M.stateOccupationMeasure (stationaryPolicy κ) μ =
          (1 - (M.discount : ℝ≥0∞)) *
            ∑' n : ℕ, (M.discount : ℝ≥0∞) ^ n *
              ∫⁻ s, κ s (Prod.mk s ⁻¹' E) ∂M.stateMarginal (stationaryPolicy κ) μ n := by
      have hf : M.stateOccupationMeasure (stationaryPolicy κ) μ =
          (1 - (M.discount : ℝ≥0∞)) •
            Measure.sum (fun n : ℕ ↦
              ((M.discount : ℝ≥0∞) ^ n) • M.stateMarginal (stationaryPolicy κ) μ n) := by
        ext B hB
        rw [M.stateOccupationMeasure_apply _ μ hB, Measure.smul_apply, Measure.sum_apply _ hB]
        simp [smul_eq_mul]
      rw [hf, lintegral_smul_measure, lintegral_sum_measure]
      simp_rw [lintegral_smul_measure, smul_eq_mul]
    exact hsum.symm
  have hbal_pi :
      ν.fst = (1 - (M.discount : ℝ≥0∞)) • μ +
        (M.discount : ℝ≥0∞) • (M.policyTransition κ ∘ₘ ν.fst) := by
    have hb : ν.fst = (1 - (M.discount : ℝ≥0∞)) • μ +
        (M.discount : ℝ≥0∞) • (M.transition ∘ₘ ν) := M.stateOccupationMeasure_balance π μ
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
    M.discounted_flow_unique hbal_stat hbal_pi
  have hocc_eq : M.occupationMeasure (stationaryPolicy κ) μ = ν := by
    rw [hocc_stat_disint, hstate_eq, hκ_disint]
  have hret_eq : M.discountedReturn (stationaryPolicy κ) μ = M.discountedReturn π μ := by
    rw [M.discountedReturn_eq_integral_occupationMeasure (stationaryPolicy κ) μ,
      M.discountedReturn_eq_integral_occupationMeasure π μ, hocc_eq]
  exact ⟨κ, hκ_markov, hκ_adm, hocc_eq, hret_eq⟩

end OptimizationDynamics.GeneralMDP
