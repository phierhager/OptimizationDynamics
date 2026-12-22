/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Kernel.WeightedTV
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.NonFellerDrift

/-! # General-state Doeblin and Harris `V`-uniform geometric ergodicity

On an arbitrary measurable space `S` — without finiteness, topology, compactness, Feller
continuity, or standard-Borel assumptions — this module proves:

1. **General-state Doeblin theorem** (`doeblin_tv_dist_contraction`,
   `doeblin_mstep_tv_dist_bound`, `doeblin_invariant_and_tv_convergence`):
   Under `∀ x, α • ν ≤ (K ^ m) x` with `m ≥ 1`, `α ∈ (0, 1]`, and `ν` a probability measure,
   total variation contracts by `(1 - α)` per `m`-step block, yielding a unique invariant
   probability `π` and every-horizon geometric mixing
   `tvDist ((K ^ n : Kernel S S) ∘ₘ μ) π ≤ (1 - α) ^ (n / m) * tvDist μ π ≤ 2 * (1 - α) ^ (n / m)`.

2. **Hairer–Mattingly `V`-uniform geometric ergodicity**
   (`hairer_mattingly_seminorm_contraction`, `hairer_mattingly_weighted_tv_contraction`,
   `harris_geometric_ergodicity`, `harris_mstep_geometric_ergodicity`):
   Under a measurable drift inequality `∫⁻ V d(K x) ≤ γ V x + K_d` (`γ < 1`) and sublevel
   minorization `∀ x, V x ≤ R → α • ν ≤ (K ^ m) x` (`α ∈ (0, 1]`, `2 K_d < (1 - γ) R`),
   explicit constants `β = α / (2 (K_d + 1))` and `ᾱ ∈ (0, 1)` give strict one-step
   contraction in `weightedTV (1 + β V)`, constructing the unique invariant probability `π`
   (with finite `V`-moment `∫⁻ V dπ ≤ K_d / (1 - γ)`) directly from weighted-TV completeness,
   together with every-horizon `V`-uniform geometric convergence in `weightedTV (1 + V)`,
   `tvDist`, and for all measurable observables `|f x| ≤ M (1 + V x)`.

3. **Foster–Lyapunov geometric ergodicity bridge**
   (`foster_lyapunov_geometric_ergodicity`):
   For `P V ≤ λ V + b 1_C` with `C ⊇ {x | V x ≤ R}`, `2 b < (1 - λ) R`, and minorization on
   `C`, `V`-uniform geometric ergodicity follows immediately.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.MarkovChain

variable {S : Type*} [MeasurableSpace S]

/-- Composing a kernel with a Dirac measure evaluates the kernel at that point. -/
@[folklore, nolint taxonomy]
lemma comp_dirac_eq (L : Kernel S S) (x : S) : L ∘ₘ Measure.dirac x = L x :=
  Measure.ext fun A hA ↦ by
    rw [Measure.bind_apply hA L.aemeasurable, lintegral_dirac' x (L.measurable_coe hA)]

/-! ### Part 1: General-state Doeblin mixing -/

/-- One-step Doeblin contraction in total variation on an arbitrary measurable space.
This differs from [doeblin1940] by expressing the contraction in the `L¹` total variation metric
`tvDist`. -/
@[main_result, cite doeblin1940 "uniform minorization contraction" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "(1 - α) one-step contraction in total variation")]
theorem doeblin_tv_dist_contraction {K : Kernel S S} [IsMarkovKernel K]
    {α : ℝ≥0} (_hα1 : α ≤ 1) {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, (α : ℝ≥0∞) • ν ≤ K x)
    {μ₁ μ₂ : Measure S} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hmass : μ₁ univ = μ₂ univ) :
    tvDist (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≤ ((1 - α : ℝ≥0) : ℝ≥0∞) * tvDist μ₁ μ₂ := by
  let T := K.minorizedTaboo MeasurableSet.univ (fun x _ ↦ hmin x)
  have hdec (μ : Measure S) : K ∘ₘ μ = T ∘ₘ μ + ((α : ℝ≥0∞) * μ univ) • ν := by
    exact (K.minorizedTaboo_comp_add_eq MeasurableSet.univ (fun x _ ↦ hmin x) μ).symm
  have hT_univ (x : S) : T x univ = ((1 - α : ℝ≥0) : ℝ≥0∞) := by
    have hx := congrArg (fun m ↦ m univ)
      (K.minorizedTaboo_add_eq MeasurableSet.univ (fun x _ ↦ hmin x) x)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Set.indicator_of_mem (mem_univ x), measure_univ, mul_one] at hx
    rw [ENNReal.coe_sub, ENNReal.coe_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hx
  have hT_fin (μ : Measure S) [IsFiniteMeasure μ] : IsFiniteMeasure (T ∘ₘ μ) := by
    constructor
    rw [show (T ∘ₘ μ) univ = ∫⁻ x, T x univ ∂μ from
      Measure.bind_apply MeasurableSet.univ T.aemeasurable]
    simp_rw [hT_univ, MeasureTheory.lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ univ)
  let σ : Measure S := ((α : ℝ≥0∞) * μ₁ univ) • ν
  have : IsFiniteMeasure σ :=
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ₁ univ))
      (by simp [measure_univ])⟩
  have h1 : K ∘ₘ μ₁ = T ∘ₘ μ₁ + σ := hdec μ₁
  have h2 : K ∘ₘ μ₂ = T ∘ₘ μ₂ + σ := by rw [hdec μ₂, ← hmass]
  let ρ := T ∘ₘ μ₁ + T ∘ₘ μ₂ + σ
  have : IsFiniteMeasure ρ := inferInstance
  have hμ1ρ : K ∘ₘ μ₁ ≪ ρ := by
    rw [h1]
    exact Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (T ∘ₘ μ₁ + σ) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]
        exact add_le_add_left le_self_add _
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  have hμ2ρ : K ∘ₘ μ₂ ≪ ρ := by
    rw [h2]
    exact Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (T ∘ₘ μ₂ + σ) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]
        exact add_le_add_left le_add_self _
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  have hT1ρ : T ∘ₘ μ₁ ≪ ρ :=
    Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (T ∘ₘ μ₁) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]
        exact le_self_add.trans le_self_add
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  have hT2ρ : T ∘ₘ μ₂ ≪ ρ :=
    Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
      have hle : (T ∘ₘ μ₂) A ≤ ρ A := by
        simp only [ρ, Measure.add_apply]
        exact le_add_self.trans le_self_add
      exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
  have htv_cancel : tvDist (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≤ tvDist (T ∘ₘ μ₁) (T ∘ₘ μ₂) := by
    rw [tvDist, weightedTV_eq_lintegral_of_ac measurable_const hμ1ρ hμ2ρ,
      tvDist, weightedTV_eq_lintegral_of_ac measurable_const hT1ρ hT2ρ]
    simp only [ENNReal.coe_one, one_mul]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_add (T ∘ₘ μ₁) σ ρ,
      Measure.rnDeriv_add (T ∘ₘ μ₂) σ ρ,
      Measure.rnDeriv_lt_top σ ρ] with y hy1 hy2 htop
    rw [h1, h2, hy1, hy2, Pi.add_apply, Pi.add_apply, add_comm ((T ∘ₘ μ₁).rnDeriv ρ y),
      add_comm ((T ∘ₘ μ₂).rnDeriv ρ y), ennrealDist_add_left_of_ne_top htop.ne]
  have hT_le : tvDist (T ∘ₘ μ₁) (T ∘ₘ μ₂) ≤ ((1 - α : ℝ≥0) : ℝ≥0∞) * tvDist μ₁ μ₂ := by
    have hs1 : T ∘ₘ μ₁ = T ∘ₘ measureInf μ₁ μ₂ + T ∘ₘ measurePosPart μ₁ μ₂ := by
      conv_lhs => rw [← measureInf_add_posPart μ₁ μ₂]
      exact Measure.comp_add
    have hs2 : T ∘ₘ μ₂ = T ∘ₘ measureInf μ₁ μ₂ + T ∘ₘ measurePosPart μ₂ μ₁ := by
      conv_lhs => rw [← measureInf_add_negPart μ₁ μ₂]
      exact Measure.comp_add
    have : IsFiniteMeasure (T ∘ₘ measureInf μ₁ μ₂) := hT_fin (measureInf μ₁ μ₂)
    have : IsFiniteMeasure (T ∘ₘ measurePosPart μ₁ μ₂) := hT_fin (measurePosPart μ₁ μ₂)
    have : IsFiniteMeasure (T ∘ₘ measurePosPart μ₂ μ₁) := hT_fin (measurePosPart μ₂ μ₁)
    let ρ' := T ∘ₘ measureInf μ₁ μ₂ + T ∘ₘ measurePosPart μ₁ μ₂ + T ∘ₘ measurePosPart μ₂ μ₁
    have ha1 : T ∘ₘ μ₁ ≪ ρ' := by
      rw [hs1]; exact Measure.AbsolutelyContinuous.rfl.add_right _
    have ha2 : T ∘ₘ μ₂ ≪ ρ' := by
      rw [hs2]; exact Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
        have hle : (T ∘ₘ measureInf μ₁ μ₂ + T ∘ₘ measurePosPart μ₂ μ₁) A ≤ ρ' A := by
          simp only [ρ', Measure.add_apply]
          exact add_le_add_left (le_self_add (a := (T ∘ₘ measureInf μ₁ μ₂) A)
            (b := (T ∘ₘ measurePosPart μ₁ μ₂) A)) _
        exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
    have hp1 : T ∘ₘ measurePosPart μ₁ μ₂ ≪ ρ' :=
      Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
        have hle : (T ∘ₘ measurePosPart μ₁ μ₂) A ≤ ρ' A := by
          simp only [ρ', Measure.add_apply]; exact le_add_self.trans le_self_add
        exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
    have hp2 : T ∘ₘ measurePosPart μ₂ μ₁ ≪ ρ' :=
      Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
        have hle : (T ∘ₘ measurePosPart μ₂ μ₁) A ≤ ρ' A := by
          simp only [ρ', Measure.add_apply]; exact le_add_self
        exact nonpos_iff_eq_zero.mp (hle.trans hA.le)
    calc tvDist (T ∘ₘ μ₁) (T ∘ₘ μ₂)
        = ∫⁻ y, ennrealDist ((T ∘ₘ μ₁).rnDeriv ρ' y) ((T ∘ₘ μ₂).rnDeriv ρ' y) ∂ρ' := by
          simpa [tvDist] using weightedTV_eq_lintegral_of_ac (W := fun _ ↦ 1) measurable_const
            ha1 ha2
      _ ≤ (T ∘ₘ measurePosPart μ₁ μ₂) univ + (T ∘ₘ measurePosPart μ₂ μ₁) univ := by
          have hm1 : ∫⁻ y, (T ∘ₘ measurePosPart μ₁ μ₂).rnDeriv ρ' y ∂ρ' =
              (T ∘ₘ measurePosPart μ₁ μ₂) univ := by
            rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
              Measure.withDensity_rnDeriv_eq _ ρ' hp1]
          have hm2 : ∫⁻ y, (T ∘ₘ measurePosPart μ₂ μ₁).rnDeriv ρ' y ∂ρ' =
              (T ∘ₘ measurePosPart μ₂ μ₁) univ := by
            rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
              Measure.withDensity_rnDeriv_eq _ ρ' hp2]
          rw [← hm1, ← hm2, ← lintegral_add_left (Measure.measurable_rnDeriv _ ρ')]
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_add (T ∘ₘ measureInf μ₁ μ₂)
              (T ∘ₘ measurePosPart μ₁ μ₂) ρ',
            Measure.rnDeriv_add (T ∘ₘ measureInf μ₁ μ₂)
              (T ∘ₘ measurePosPart μ₂ μ₁) ρ',
            Measure.rnDeriv_lt_top (T ∘ₘ measureInf μ₁ μ₂) ρ'] with y hy1 hy2 htop
          rw [hs1, hs2, hy1, hy2, Pi.add_apply, Pi.add_apply,
            ennrealDist_add_left_of_ne_top htop.ne]
          exact ennrealDist_le_add _ _
      _ = ((1 - α : ℝ≥0) : ℝ≥0∞) * (measurePosPart μ₁ μ₂ univ + measurePosPart μ₂ μ₁ univ) := by
          rw [show (T ∘ₘ measurePosPart μ₁ μ₂) univ = ∫⁻ x, T x univ ∂measurePosPart μ₁ μ₂ from
              Measure.bind_apply MeasurableSet.univ T.aemeasurable,
            show (T ∘ₘ measurePosPart μ₂ μ₁) univ = ∫⁻ x, T x univ ∂measurePosPart μ₂ μ₁ from
              Measure.bind_apply MeasurableSet.univ T.aemeasurable]
          simp_rw [hT_univ, MeasureTheory.lintegral_const, ← mul_add]
      _ = ((1 - α : ℝ≥0) : ℝ≥0∞) * tvDist μ₁ μ₂ := by
          congr 1
          have h := weightedTV_eq_lintegral_posPart (W := fun _ ↦ 1) measurable_const μ₁ μ₂
          simpa [tvDist, MeasureTheory.lintegral_const] using h.symm
  exact htv_cancel.trans hT_le

/-- Every-horizon total variation contraction under `m`-step Doeblin minorization. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "(1 - α)^(n / m) contraction in total variation")]
theorem doeblin_mstep_tv_dist_bound {K : Kernel S S} [IsMarkovKernel K]
    {m : ℕ} (_hm : 0 < m) {α : ℝ≥0} (hα1 : α ≤ 1)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, (α : ℝ≥0∞) • ν ≤ (K ^ m) x)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (n : ℕ) :
    tvDist ((K ^ n : Kernel S S) ∘ₘ μ₁) ((K ^ n : Kernel S S) ∘ₘ μ₂) ≤
      ((1 - α : ℝ≥0) : ℝ≥0∞) ^ (n / m) * tvDist μ₁ μ₂ := by
  have hblk (q : ℕ) : tvDist (((K ^ m) ^ q : Kernel S S) ∘ₘ μ₁) (((K ^ m) ^ q : Kernel S S) ∘ₘ μ₂) ≤
      ((1 - α : ℝ≥0) : ℝ≥0∞) ^ q * tvDist μ₁ μ₂ := by
    induction q with
    | zero =>
      simp only [pow_zero, one_mul]
      rw [show (1 : Kernel S S) ∘ₘ μ₁ = μ₁ from Measure.id_comp,
        show (1 : Kernel S S) ∘ₘ μ₂ = μ₂ from Measure.id_comp]
    | succ q ih =>
      let L : Kernel S S := (K ^ m) ^ q
      have hfin_q (μ : Measure S) [IsProbabilityMeasure μ] : IsFiniteMeasure (L ∘ₘ μ) :=
        ⟨by rw [show (L ∘ₘ μ) univ = ∫⁻ x, L x univ ∂μ from
            Measure.bind_apply MeasurableSet.univ L.aemeasurable]; simp [measure_univ]⟩
      have : IsFiniteMeasure (L ∘ₘ μ₁) := hfin_q μ₁
      have : IsFiniteMeasure (L ∘ₘ μ₂) := hfin_q μ₂
      rw [pow_succ']
      change tvDist (((K ^ m) * L : Kernel S S) ∘ₘ μ₁) (((K ^ m) * L : Kernel S S) ∘ₘ μ₂) ≤ _
      rw [Kernel.mul_eq_comp, ← Measure.comp_assoc, ← Measure.comp_assoc]
      have hstep := doeblin_tv_dist_contraction (K := K ^ m) hα1 hmin
        (μ₁ := L ∘ₘ μ₁) (μ₂ := L ∘ₘ μ₂)
        (by
          rw [show (L ∘ₘ μ₁) univ = ∫⁻ x, L x univ ∂μ₁ from
              Measure.bind_apply MeasurableSet.univ L.aemeasurable,
            show (L ∘ₘ μ₂) univ = ∫⁻ x, L x univ ∂μ₂ from
              Measure.bind_apply MeasurableSet.univ L.aemeasurable]
          simp [measure_univ])
      refine hstep.trans ?_
      refine (mul_le_mul_right ih _).trans_eq ?_
      rw [← mul_assoc, ← pow_succ']
  have hdiv : n = n % m + m * (n / m) := (Nat.mod_add_div n m).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Kernel.mul_eq_comp, ← Measure.comp_assoc,
    ← Measure.comp_assoc]
  exact (tvDist_comp_le (K ^ (n % m)) _ _).trans (hblk (n / m))

/-- **General-state Doeblin ergodic theorem.** Under `m`-step minorization
`∀ x, α • ν ≤ (K ^ m) x` (`m ≥ 1`, `0 < α ≤ 1`, `ν` a probability measure) on an arbitrary
measurable space `S` (no finiteness, topology, or standard-Borel hypothesis), there exists a
unique invariant probability `π` and every initial probability converges geometrically in total
variation: `tvDist ((K ^ n : Kernel S S) ∘ₘ μ) π ≤ (1 - α) ^ (n / m) * tvDist μ π
≤ 2 * (1 - α) ^ (n / m)`.
This differs from [doeblin1940] by constructing `π` via `L¹` completeness of `tvDist` and giving
an every-horizon bound for `m`-step minorization. -/
@[main_result, cite doeblin1940 "uniform geometric ergodicity" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "(1 - α)^(n / m) mixing to unique invariant law")]
theorem doeblin_invariant_and_tv_convergence {K : Kernel S S} [IsMarkovKernel K]
    {m : ℕ} (hm : 0 < m) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, (α : ℝ≥0∞) • ν ≤ (K ^ m) x) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∀ (μ : Measure S), IsProbabilityMeasure μ → ∀ n : ℕ,
        tvDist ((K ^ n : Kernel S S) ∘ₘ μ) π ≤ ((1 - α : ℝ≥0) : ℝ≥0∞) ^ (n / m) * tvDist μ π := by
  let q : ℝ≥0 := 1 - α
  have hq_lt : q < 1 := tsub_lt_self zero_lt_one hα
  let μseq : ℕ → Measure S := fun n ↦ (K ^ n : Kernel S S) ∘ₘ ν
  have hprob (n : ℕ) : IsProbabilityMeasure (μseq n) := by
    constructor
    rw [show μseq n univ = ∫⁻ x, (K ^ n) x univ ∂ν from
      Measure.bind_apply MeasurableSet.univ (K ^ n).aemeasurable]
    simp [measure_univ]
  have hdist_le (i j : ℕ) (hij : i ≤ j) :
      tvDist (μseq i) (μseq j) ≤ (q : ℝ≥0∞) ^ (i / m) * 2 := by
    have heq : μseq j = (K ^ i : Kernel S S) ∘ₘ μseq (j - i) := by
      dsimp only [μseq]
      rw [Measure.comp_assoc, ← Kernel.mul_eq_comp, ← pow_add, Nat.add_sub_of_le hij]
    rw [heq]
    calc tvDist ((K ^ i : Kernel S S) ∘ₘ ν) ((K ^ i : Kernel S S) ∘ₘ μseq (j - i))
        ≤ (q : ℝ≥0∞) ^ (i / m) * tvDist ν (μseq (j - i)) :=
          doeblin_mstep_tv_dist_bound hm hα1 hmin i
      _ ≤ (q : ℝ≥0∞) ^ (i / m) * 2 := by
          gcongr
          simpa [measure_univ, one_add_one_eq_two] using tvDist_le_add_univ ν (μseq (j - i))
  have hcauchy : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, tvDist (μseq i) (μseq j) ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun k : ℕ ↦ (q : ℝ≥0∞) ^ k * 2) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ ↦ (q : ℝ≥0∞) ^ k) atTop (𝓝 0) := by
        have ht0 := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le : 0 ≤ q) hq_lt)
        exact ht0.congr (fun k ↦ by simp [ENNReal.coe_pow])
      simpa using ENNReal.Tendsto.mul_const hp (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    obtain ⟨k₀, hk₀⟩ := (ht.eventually (eventually_le_nhds hε)).exists
    refine ⟨k₀ * m, fun i hi j hj ↦ ?_⟩
    rcases le_total i j with hij | hji
    · refine (hdist_le i j hij).trans ?_
      have hk : k₀ ≤ i / m := (Nat.le_div_iff_mul_le hm).mpr hi
      have hp : (q : ℝ≥0∞) ^ (i / m) ≤ (q : ℝ≥0∞) ^ k₀ :=
        pow_le_pow_of_le_one zero_le (by exact_mod_cast (tsub_le_self : q ≤ 1)) hk
      exact (mul_le_mul_left hp 2).trans hk₀
    · rw [tvDist_symm]
      refine (hdist_le j i hji).trans ?_
      have hk : k₀ ≤ j / m := (Nat.le_div_iff_mul_le hm).mpr hj
      have hp : (q : ℝ≥0∞) ^ (j / m) ≤ (q : ℝ≥0∞) ^ k₀ :=
        pow_le_pow_of_le_one zero_le (by exact_mod_cast (tsub_le_self : q ≤ 1)) hk
      exact (mul_le_mul_left hp 2).trans hk₀
  obtain ⟨π, hπ_prob, _, hπ_lim⟩ := exists_limit_of_weightedTV_cauchy (W := fun _ ↦ 1)
    measurable_const (fun _ ↦ le_rfl) μseq (M := 1) (fun n ↦ by simp [measure_univ]) hcauchy
  have hπ_inv : K.Invariant π := by
    have hK_lim : Tendsto (fun n ↦ tvDist (K ∘ₘ μseq n) (K ∘ₘ π)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hπ_lim
        (fun _ ↦ zero_le) (fun n ↦ tvDist_comp_le K (μseq n) π)
    have hshift : Tendsto (fun n ↦ tvDist (μseq (n + 1)) π) atTop (𝓝 0) :=
      hπ_lim.comp (tendsto_add_atTop_nat 1)
    have htri (n : ℕ) : tvDist (K ∘ₘ π) π ≤
        tvDist (K ∘ₘ μseq n) (K ∘ₘ π) + tvDist (μseq (n + 1)) π := by
      have : IsProbabilityMeasure (K ∘ₘ π) :=
        ⟨by rw [show (K ∘ₘ π) univ = ∫⁻ x, K x univ ∂π from
          Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp [measure_univ]⟩
      rw [show (K ∘ₘ μseq n) = μseq (n + 1) by
        dsimp only [μseq]; rw [Measure.comp_assoc, ← Kernel.mul_eq_comp, ← pow_succ'],
        tvDist_symm (μseq (n + 1)) (K ∘ₘ π)]
      exact tvDist_triangle (K ∘ₘ π) (μseq (n + 1)) π
    have hzero : tvDist (K ∘ₘ π) π = 0 :=
      nonpos_iff_eq_zero.mp (ge_of_tendsto (by simpa using hK_lim.add hshift) (.of_forall htri))
    exact tvDist_eq_zero_iff.mp hzero
  have hrate (μ : Measure S) (hμ : IsProbabilityMeasure μ) (n : ℕ) :
      tvDist ((K ^ n : Kernel S S) ∘ₘ μ) π ≤ (q : ℝ≥0∞) ^ (n / m) * tvDist μ π := by
    let _ := hμ
    have hfix : (K ^ n : Kernel S S) ∘ₘ π = π := Kernel.pow_invariant_of_invariant hπ_inv n
    have hb := doeblin_mstep_tv_dist_bound hm hα1 hmin (μ₁ := μ) (μ₂ := π) n
    rwa [hfix] at hb
  have huniq (π' : Measure S) (hπ'_prob : IsProbabilityMeasure π') (hπ'_inv : K.Invariant π') :
      π' = π := by
    have hfix (n : ℕ) : (K ^ n : Kernel S S) ∘ₘ π' = π' :=
      Kernel.pow_invariant_of_invariant hπ'_inv n
    have hle (k : ℕ) : tvDist π' π ≤ (q : ℝ≥0∞) ^ k * 2 := by
      calc tvDist π' π = tvDist ((K ^ (k * m)) ∘ₘ π') π := by rw [hfix]
        _ ≤ (q : ℝ≥0∞) ^ (k * m / m) * tvDist π' π := hrate π' hπ'_prob (k * m)
        _ = (q : ℝ≥0∞) ^ k * tvDist π' π := by rw [Nat.mul_div_cancel _ hm]
        _ ≤ (q : ℝ≥0∞) ^ k * 2 := by
            gcongr
            let _ := hπ'_prob
            simpa [measure_univ, one_add_one_eq_two] using tvDist_le_add_univ π' π
    have ht : Tendsto (fun k : ℕ ↦ (q : ℝ≥0∞) ^ k * 2) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ ↦ (q : ℝ≥0∞) ^ k) atTop (𝓝 0) := by
        have ht0 := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le : 0 ≤ q) hq_lt)
        exact ht0.congr (fun k ↦ by simp [ENNReal.coe_pow])
      simpa using ENNReal.Tendsto.mul_const hp (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    exact tvDist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (ge_of_tendsto ht (.of_forall hle)))
  exact ⟨π, ⟨hπ_prob, hπ_inv, hrate⟩, fun π' ⟨h1, h2, _⟩ ↦ huniq π' h1 h2⟩

/-! ### Part 2: Hairer–Mattingly (2011) `V`-uniform geometric ergodicity -/

/-- Explicit Hairer–Mattingly weight parameter `β = α / (2 (K_d + 1))`. -/
noncomputable def hmBeta (α K_d : ℝ≥0) : ℝ≥0 := α / (2 * (K_d + 1))

/-- Explicit Hairer–Mattingly contraction factor `ᾱ ∈ (0, 1)`. -/
noncomputable def hmRate (γ K_d R α : ℝ≥0) : ℝ≥0 :=
  let β := hmBeta α K_d
  let γ₀ := (γ + 1 + 2 * K_d / R) / 2
  let α₁ := 1 - α / 2
  let α₂ := (2 + β * γ₀ * R) / (2 + β * R)
  max (max α₁ γ) α₂

@[folklore, nolint taxonomy]
lemma hmBeta_pos {α K_d : ℝ≥0} (hα : 0 < α) : 0 < hmBeta α K_d := by
  dsimp only [hmBeta]
  positivity

@[folklore, nolint taxonomy]
lemma hmBeta_mul_Kd_le {α K_d : ℝ≥0} : hmBeta α K_d * K_d ≤ α / 2 := by
  dsimp only [hmBeta]
  have hpos : (0 : ℝ) < 2 * ((K_d : ℝ) + 1) := by positivity
  apply NNReal.coe_le_coe.mp
  push_cast
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [α.coe_nonneg, K_d.coe_nonneg]

@[folklore, nolint taxonomy]
lemma hmRate_lt_one {γ K_d R α : ℝ≥0} (hγ : γ < 1) (hα : 0 < α)
    (hR : 2 * K_d < (1 - γ) * R) : hmRate γ K_d R α < 1 := by
  have hR_pos : 0 < R := by
    by_contra h; push Not at h
    have hR0 : R = 0 := nonpos_iff_eq_zero.mp h
    simp [hR0] at hR
  have hβ_pos : 0 < hmBeta α K_d := hmBeta_pos hα
  have hγ₀_lt : (γ + 1 + 2 * K_d / R) / 2 < 1 := by
    have hdiv : 2 * K_d / R < 1 - γ := (div_lt_iff₀ hR_pos).mpr hR
    apply NNReal.coe_lt_coe.mp
    push_cast
    have hdiv' : (2 * (K_d : ℝ)) / R < 1 - γ := by
      have := NNReal.coe_lt_coe.mpr hdiv
      rwa [NNReal.coe_div, NNReal.coe_sub hγ.le, NNReal.coe_one, NNReal.coe_mul] at this
    linarith
  have hα₁_lt : 1 - α / 2 < 1 := tsub_lt_self zero_lt_one (by positivity)
  have hα₂_lt : (2 + hmBeta α K_d * ((γ + 1 + 2 * K_d / R) / 2) * R) /
      (2 + hmBeta α K_d * R) < 1 := by
    rw [div_lt_one (by positivity)]
    have hlt : hmBeta α K_d * ((γ + 1 + 2 * K_d / R) / 2) * R < hmBeta α K_d * R := by
      calc hmBeta α K_d * ((γ + 1 + 2 * K_d / R) / 2) * R
          < hmBeta α K_d * 1 * R := by gcongr
        _ = hmBeta α K_d * R := by rw [mul_one]
    exact add_lt_add_right hlt 2
  exact max_lt (max_lt hα₁_lt hγ) hα₂_lt

/-- **Hairer–Mattingly one-step seminorm contraction.** Under drift `P V ≤ γ V + K_d` (`γ < 1`)
and minorization `α • ν ≤ K x` on `{x | V x ≤ R}` with `2 K_d < (1 - γ) R`, every measurable
observable `φ` with `|φ x| ≤ 1 + β V x` satisfies
`|P φ x - P φ y| ≤ ᾱ * (2 + β V x + β V y)` for all `x, y : S`. This differs from
[hairermattingly2011], Theorem 1.3, by fixing `β = α / (2 (K_d + 1))` and proving the bound
directly for measurable test functions with `|φ x| ≤ 1 + β V x`. -/
@[main_result, cite hairermattingly2011 "Theorem 1.3" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "one-step Hairer–Mattingly weighted seminorm contraction")]
theorem hairer_mattingly_seminorm_contraction {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d R α : ℝ≥0}
    (hγ : γ < 1) (_hα : 0 < α) (hα1 : α ≤ 1) (hR : 2 * K_d < (1 - γ) * R)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d)
    {φ : S → ℝ} (hφ : Measurable φ)
    (hb : ∀ x, |φ x| ≤ 1 + (hmBeta α K_d : ℝ) * V x) (x y : S) :
    |∫ z, φ z ∂K x - ∫ z, φ z ∂K y| ≤
      (hmRate γ K_d R α : ℝ) * (2 + (hmBeta α K_d : ℝ) * V x + (hmBeta α K_d : ℝ) * V y) := by
  let β := hmBeta α K_d
  let γ₀ := (γ + 1 + 2 * K_d / R) / 2
  let α₁ := 1 - α / 2
  let α₂ := (2 + β * γ₀ * R) / (2 + β * R)
  let αbar := hmRate γ K_d R α
  have hα_le_1 : α ≤ 1 := hα1
  have hR_pos : 0 < R := by
    by_contra h; push Not at h
    have hR0 : R = 0 := nonpos_iff_eq_zero.mp h
    simp [hR0] at hR
  have hVK_fin (z : S) : ∫⁻ w, (V w : ℝ≥0∞) ∂K z ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (hD z)
  have hW_int (z : S) : Integrable (fun w ↦ 1 + (β : ℝ) * (V w : ℝ)) (K z) := by
    refine (integrable_const (1 : ℝ)).add ?_
    exact (integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable
      (hVK_fin z)).const_mul _
  have hφ_int (z : S) : Integrable φ (K z) :=
    (hW_int z).mono' hφ.aestronglyMeasurable (.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using hb w)
  have hPV (z : S) : ∫ w, (V w : ℝ) ∂K z ≤ (γ : ℝ) * V z + K_d := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (hD z)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w ↦ (V w).coe_nonneg)
      (NNReal.continuous_coe.measurable.comp hV).aestronglyMeasurable]
    simpa [ENNReal.ofReal_coe_nnreal, ENNReal.toReal_add, ENNReal.toReal_mul,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top] using h
  -- Case split on whether both `x` and `y` lie in the small set `{V ≤ R}`.
  by_cases hxy : V x ≤ R ∧ V y ≤ R
  · -- Case 2: Both `x, y ∈ {V ≤ R}`. Subtract the common minorizing measure `α • ν`.
    have hα_fin : IsFiniteMeasure ((α : ℝ≥0∞) • ν) :=
      ⟨by simp [Measure.smul_apply, measure_univ]⟩
    let rx := K x - (α : ℝ≥0∞) • ν
    let ry := K y - (α : ℝ≥0∞) • ν
    have hrx_add : rx + (α : ℝ≥0∞) • ν = K x := Measure.sub_add_cancel_of_le (hmin x hxy.1)
    have hry_add : ry + (α : ℝ≥0∞) • ν = K y := Measure.sub_add_cancel_of_le (hmin y hxy.2)
    have hrx_le : rx ≤ K x := Measure.sub_le
    have hry_le : ry ≤ K y := Measure.sub_le
    have hrx_univ : rx univ = ((1 - α : ℝ≥0) : ℝ≥0∞) := by
      have h := congrArg (fun m ↦ m univ) hrx_add
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
      rw [ENNReal.coe_sub, ENNReal.coe_one]
      exact ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top h
    have hry_univ : ry univ = ((1 - α : ℝ≥0) : ℝ≥0∞) := by
      have h := congrArg (fun m ↦ m univ) hry_add
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
      rw [ENNReal.coe_sub, ENNReal.coe_one]
      exact ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top h
    have hdiff_eq : ∫ z, φ z ∂K x - ∫ z, φ z ∂K y = ∫ z, φ z ∂rx - ∫ z, φ z ∂ry := by
      have hν_le : (α : ℝ≥0∞) • ν ≤ K x := hmin x hxy.1
      have hiν : Integrable φ ((α : ℝ≥0∞) • ν) := (hφ_int x).mono_measure hν_le
      have hx_eq : ∫ z, φ z ∂K x = ∫ z, φ z ∂rx + ∫ z, φ z ∂((α : ℝ≥0∞) • ν) := by
        conv_lhs => rw [← hrx_add]
        exact integral_add_measure ((hφ_int x).mono_measure hrx_le) hiν
      have hy_eq : ∫ z, φ z ∂K y = ∫ z, φ z ∂ry + ∫ z, φ z ∂((α : ℝ≥0∞) • ν) := by
        conv_lhs => rw [← hry_add]
        exact integral_add_measure ((hφ_int y).mono_measure hry_le) hiν
      linarith
    have hr_bound (z : S) (rz : Measure S) (hrz : rz ≤ K z)
        (huniv : rz univ = ((1 - α : ℝ≥0) : ℝ≥0∞)) :
        |∫ w, φ w ∂rz| ≤ (1 - (α : ℝ)) + (β : ℝ) * ((γ : ℝ) * V z + K_d) := by
      have h1 : |∫ w, φ w ∂rz| ≤ ∫ w, (1 + (β : ℝ) * (V w : ℝ)) ∂rz :=
        abs_integral_le_integral_abs.trans
          (integral_mono ((hφ_int z).mono_measure hrz).abs ((hW_int z).mono_measure hrz) hb)
      have h2 : ∫ w, (1 + (β : ℝ) * (V w : ℝ)) ∂rz =
          (rz univ).toReal + (β : ℝ) * ∫ w, (V w : ℝ) ∂rz := by
        have h1i : Integrable (fun _ : S ↦ (1 : ℝ)) rz :=
          (integrable_const (1 : ℝ)).mono_measure hrz
        have h2i : Integrable (fun w : S ↦ (β : ℝ) * (V w : ℝ)) rz :=
          ((integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable
            (hVK_fin z)).const_mul _).mono_measure hrz
        rw [integral_add h1i h2i, integral_const, smul_eq_mul, mul_one, measureReal_def,
          integral_const_mul]
      have h3 : ∫ w, (V w : ℝ) ∂rz ≤ ∫ w, (V w : ℝ) ∂K z :=
        integral_mono_measure hrz (.of_forall fun w ↦ (V w).coe_nonneg)
          (integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable (hVK_fin z))
      have h4 : (rz univ).toReal = 1 - (α : ℝ) := by
        rw [huniv, ENNReal.coe_toReal, NNReal.coe_sub hα_le_1, NNReal.coe_one]
      have := hPV z
      nlinarith [β.coe_nonneg]
    rw [hdiff_eq]
    have hsum := (abs_sub _ _).trans (add_le_add (hr_bound x rx hrx_le hrx_univ)
      (hr_bound y ry hry_le hry_univ))
    have hβKd : (β : ℝ) * (K_d : ℝ) ≤ (α : ℝ) / 2 := by exact_mod_cast hmBeta_mul_Kd_le
    have hα₁_le : (1 : ℝ) - (α : ℝ) / 2 ≤ (αbar : ℝ) := by
      have h : α₁ ≤ αbar := (le_max_left α₁ γ).trans (le_max_left _ α₂)
      have h' : (α₁ : ℝ) ≤ (αbar : ℝ) := by exact_mod_cast h
      have hhalf : α / 2 ≤ 1 := by
        apply NNReal.coe_le_coe.mp; push_cast; linarith [show (α : ℝ) ≤ 1 by exact_mod_cast hα_le_1]
      have hsub : (α₁ : ℝ) = 1 - (α : ℝ) / 2 := by
        dsimp only [α₁]
        rw [NNReal.coe_sub hhalf, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
      linarith
    have hγ_le : (γ : ℝ) ≤ (αbar : ℝ) := by
      exact_mod_cast (le_max_right α₁ γ).trans (le_max_left _ α₂)
    have hsum' : |∫ z, φ z ∂rx - ∫ z, φ z ∂ry| ≤
        2 * (1 - (α : ℝ) / 2) + (γ : ℝ) * (β : ℝ) * ((V x : ℝ) + (V y : ℝ)) := by
      have h1 : 2 * (1 - (α : ℝ)) + 2 * ((β : ℝ) * (K_d : ℝ)) ≤ 2 * (1 - (α : ℝ) / 2) := by
        linarith [hβKd]
      linarith [hsum, h1]
    have ht1 : 2 * (1 - (α : ℝ) / 2) ≤ 2 * (αbar : ℝ) := by linarith [hα₁_le]
    have ht2 : (γ : ℝ) * (β : ℝ) * ((V x : ℝ) + (V y : ℝ)) ≤
        (αbar : ℝ) * ((β : ℝ) * ((V x : ℝ) + (V y : ℝ))) := by
      have hnn : 0 ≤ (β : ℝ) * ((V x : ℝ) + (V y : ℝ)) :=
        mul_nonneg β.coe_nonneg (add_nonneg (V x).coe_nonneg (V y).coe_nonneg)
      calc (γ : ℝ) * (β : ℝ) * ((V x : ℝ) + (V y : ℝ))
          = (γ : ℝ) * ((β : ℝ) * ((V x : ℝ) + (V y : ℝ))) := mul_assoc _ _ _
        _ ≤ (αbar : ℝ) * ((β : ℝ) * ((V x : ℝ) + (V y : ℝ))) :=
          mul_le_mul_of_nonneg_right hγ_le hnn
    linarith [hsum', ht1, ht2]
  · -- Case 1: At least one of `x, y` is outside `{V ≤ R}`, so `R ≤ V x + V y`.
    have hsum_R : (R : ℝ) ≤ (V x : ℝ) + (V y : ℝ) := by
      push Not at hxy
      by_cases hx : V x ≤ R
      · have hy := hxy hx
        linarith [(V x).coe_nonneg, show (R : ℝ) < V y from by exact_mod_cast hy]
      · linarith [(V y).coe_nonneg, show (R : ℝ) < V x from by exact_mod_cast (lt_of_not_ge hx)]
    have hb_step (z : S) : |∫ w, φ w ∂K z| ≤ 1 + (β : ℝ) * ((γ : ℝ) * V z + K_d) := by
      calc |∫ w, φ w ∂K z|
          ≤ ∫ w, (1 + (β : ℝ) * (V w : ℝ)) ∂K z :=
            abs_integral_le_integral_abs.trans (integral_mono (hφ_int z).abs (hW_int z) hb)
        _ = 1 + (β : ℝ) * ∫ w, (V w : ℝ) ∂K z := by
            have h1i : Integrable (fun _ : S ↦ (1 : ℝ)) (K z) := integrable_const (1 : ℝ)
            have h2i : Integrable (fun w : S ↦ (β : ℝ) * (V w : ℝ)) (K z) :=
              (integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable
                (hVK_fin z)).const_mul _
            rw [integral_add h1i h2i, integral_const, smul_eq_mul, mul_one, measureReal_def,
              measure_univ, ENNReal.toReal_one, integral_const_mul]
        _ ≤ 1 + (β : ℝ) * ((γ : ℝ) * V z + K_d) := by
            have := hPV z; nlinarith [β.coe_nonneg]
    have h1 := (abs_sub _ _).trans (add_le_add (hb_step x) (hb_step y))
    have h2Kd : 2 * (K_d : ℝ) ≤ ((γ₀ : ℝ) - (γ : ℝ)) * R := by
      have hdiv : 2 * (K_d : ℝ) / R < 1 - γ := by
        have := NNReal.coe_lt_coe.mpr ((div_lt_iff₀ hR_pos).mpr hR)
        rwa [NNReal.coe_div, NNReal.coe_sub hγ.le, NNReal.coe_one, NNReal.coe_mul] at this
      have hγ₀_eq : (γ₀ : ℝ) = ((γ : ℝ) + 1 + 2 * (K_d : ℝ) / R) / 2 := by
        simp [γ₀]
      have hR_pos' : (0 : ℝ) < R := by exact_mod_cast hR_pos
      have : 2 * (K_d : ℝ) / R ≤ (γ₀ : ℝ) - γ := by linarith
      exact (div_le_iff₀ hR_pos').mp this
    have hγ₀_lt_1 : (γ₀ : ℝ) < 1 := by
      have hdiv : 2 * (K_d : ℝ) / R < 1 - γ := by
        have := NNReal.coe_lt_coe.mpr ((div_lt_iff₀ hR_pos).mpr hR)
        rwa [NNReal.coe_div, NNReal.coe_sub hγ.le, NNReal.coe_one, NNReal.coe_mul] at this
      simp only [γ₀]; push_cast; linarith
    have hγ₀_ge_γ : (γ : ℝ) ≤ γ₀ := by
      have hpos : (0 : ℝ) ≤ 2 * (K_d : ℝ) / R := by positivity
      have hγ₀_eq : (γ₀ : ℝ) = ((γ : ℝ) + 1 + 2 * (K_d : ℝ) / R) / 2 := by simp [γ₀]
      linarith [hγ.le]
    have hα₂_le : (α₂ : ℝ) ≤ αbar := by exact_mod_cast le_max_right (max α₁ γ) α₂
    have hα₂_eq : (α₂ : ℝ) * (2 + (β : ℝ) * R) = 2 + (β : ℝ) * γ₀ * R := by
      have hden : (2 : ℝ) + (β : ℝ) * R ≠ 0 := by positivity
      simp only [α₂, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
      exact div_mul_cancel₀ _ hden
    have hγ₀_le_α₂ : (γ₀ : ℝ) ≤ α₂ := by
      have hden : (0 : ℝ) < 2 + (β : ℝ) * R := by positivity
      nlinarith [hα₂_eq, hγ₀_lt_1]
    set Sv : ℝ := (V x : ℝ) + (V y : ℝ)
    have hstep1 : 2 + (β : ℝ) * ((γ : ℝ) * Sv + 2 * K_d) ≤ 2 + (β : ℝ) * (γ₀ : ℝ) * Sv := by
      have : (γ : ℝ) * Sv + 2 * K_d ≤ (γ₀ : ℝ) * Sv := by nlinarith [h2Kd, hsum_R, hγ₀_ge_γ]
      nlinarith [β.coe_nonneg]
    have hstep2 : 2 + (β : ℝ) * (γ₀ : ℝ) * Sv ≤ (α₂ : ℝ) * (2 + (β : ℝ) * Sv) := by
      have hkey : (2 : ℝ) * (1 - (α₂ : ℝ)) = (β : ℝ) * ((α₂ : ℝ) - (γ₀ : ℝ)) * R := by
        linarith [hα₂_eq]
      have hdiff_nn : 0 ≤ (α₂ : ℝ) - (γ₀ : ℝ) := sub_nonneg.mpr hγ₀_le_α₂
      have hmul : (β : ℝ) * ((α₂ : ℝ) - (γ₀ : ℝ)) * R ≤ (β : ℝ) * ((α₂ : ℝ) - (γ₀ : ℝ)) * Sv :=
        mul_le_mul_of_nonneg_left hsum_R (mul_nonneg β.coe_nonneg hdiff_nn)
      linarith [hkey, hmul]
    have hstep3 : (α₂ : ℝ) * (2 + (β : ℝ) * Sv) ≤ (αbar : ℝ) * (2 + (β : ℝ) * Sv) :=
      mul_le_mul_of_nonneg_right hα₂_le (by positivity)
    linarith [h1, hstep1, hstep2, hstep3]

/-- **Hairer–Mattingly one-step weighted-TV contraction.** Under drift `P V ≤ γ V + K_d`
(`γ < 1`) and sublevel minorization `α • ν ≤ K x` on `{V ≤ R}` with `2 K_d < (1 - γ) R`,
`weightedTV (1 + β V)` contracts strictly by factor `ᾱ ∈ (0, 1)` on all probability measures
with finite `V`-moment. This differs from [hairermattingly2011], Theorem 1.3, by deducing the
contraction directly on the Radon–Nikodym weighted total variation metric `weightedTV`. -/
@[main_result, cite hairermattingly2011 "Theorem 1.3" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "one-step Hairer–Mattingly weighted-TV contraction")]
theorem hairer_mattingly_weighted_tv_contraction {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d R α : ℝ≥0}
    (hγ : γ < 1) (hα : 0 < α) (hα1 : α ≤ 1) (hR : 2 * K_d < (1 - γ) * R)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₁ ≠ ∞) (hμ₂ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₂ ≠ ∞) :
    weightedTV (fun x ↦ 1 + hmBeta α K_d * V x) (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≤
      (hmRate γ K_d R α : ℝ≥0∞) * weightedTV (fun x ↦ 1 + hmBeta α K_d * V x) μ₁ μ₂ := by
  let β := hmBeta α K_d
  let W : S → ℝ≥0 := fun x ↦ 1 + β * V x
  have hW : Measurable W := measurable_const.add (measurable_const.mul hV)
  have hW_fin (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
      ∫⁻ x, (W x : ℝ≥0∞) ∂μ ≠ ∞ := by
    have heq : (fun x ↦ (W x : ℝ≥0∞)) = fun x ↦ 1 + (β : ℝ≥0∞) * (V x : ℝ≥0∞) := by
      funext x; simp [W]
    rw [heq, lintegral_add_left measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
      MeasureTheory.lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hμ⟩
  have hKW_fin (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
      ∫⁻ x, (W x : ℝ≥0∞) ∂(K ∘ₘ μ) ≠ ∞ := by
    refine hW_fin (K ∘ₘ μ) ?_
    rw [Measure.lintegral_bind K.aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hD)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
      MeasureTheory.lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hμ, ENNReal.coe_ne_top⟩
  have : IsProbabilityMeasure (K ∘ₘ μ₁) :=
    ⟨by rw [show (K ∘ₘ μ₁) univ = ∫⁻ x, K x univ ∂μ₁ from
      Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp [measure_univ]⟩
  have : IsProbabilityMeasure (K ∘ₘ μ₂) :=
    ⟨by rw [show (K ∘ₘ μ₂) univ = ∫⁻ x, K x univ ∂μ₂ from
      Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp [measure_univ]⟩
  obtain ⟨φ, hφ_meas, hφ_bound, hφ_eq⟩ := exists_weightedTV_achieving hW
    (hKW_fin μ₁ hμ₁) (hKW_fin μ₂ hμ₂)
  let p := measurePosPart μ₁ μ₂
  let q := measurePosPart μ₂ μ₁
  have hpq_mass : p univ = q univ := measurePosPart_univ_eq (by simp [measure_univ])
  by_cases hc0 : p univ = 0
  · have hq0 : q univ = 0 := hpq_mass ▸ hc0
    have hμeq : μ₁ = μ₂ := by
      have h1 : p = 0 := Measure.measure_univ_eq_zero.mp hc0
      have h2 : q = 0 := Measure.measure_univ_eq_zero.mp hq0
      have hm1 : measureInf μ₁ μ₂ = μ₁ := by
        simpa [p, h1] using measureInf_add_posPart μ₁ μ₂
      have hm2 : measureInf μ₁ μ₂ = μ₂ := by
        simpa [q, h2] using measureInf_add_negPart μ₁ μ₂
      exact hm1.symm.trans hm2
    subst hμeq; simp
  · have hc_pos : 0 < (p univ).toReal := ENNReal.toReal_pos hc0 (measure_ne_top p univ)
    let Pφ : S → ℝ := fun x ↦ ∫ z, φ z ∂K x
    have hφ_int_K (x : S) : Integrable φ (K x) :=
      ⟨hφ_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun z ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hφ_bound z))
        (hW_fin (K x) (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)
          (hD x))).lt_top⟩
    have hφ_int_Kμ (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        Integrable φ (K ∘ₘ μ) :=
      ⟨hφ_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun z ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hφ_bound z)) (hKW_fin μ hμ).lt_top⟩
    have hPφ_int (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        Integrable Pφ μ :=
      (hφ_int_Kμ μ hμ).integral_comp
        (κ := Kernel.const Unit μ) (η := K) (a := ())
    have hPφ_eq (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
        ∫ z, φ z ∂(K ∘ₘ μ) = ∫ x, Pφ x ∂μ :=
      Kernel.integral_comp (κ := Kernel.const Unit μ) (η := K) (a := ()) (hφ_int_Kμ μ hμ)
    have hWp_fin : ∫⁻ x, (W x : ℝ≥0∞) ∂p ≠ ∞ :=
      ne_top_of_le_ne_top (hW_fin μ₁ hμ₁) (lintegral_mono' (measurePosPart_le_left μ₁ μ₂) le_rfl)
    have hWq_fin : ∫⁻ x, (W x : ℝ≥0∞) ∂q ≠ ∞ :=
      ne_top_of_le_ne_top (hW_fin μ₂ hμ₂) (lintegral_mono' (measurePosPart_le_left μ₂ μ₁) le_rfl)
    have hW_int_p : Integrable (fun x ↦ (W x : ℝ)) p :=
      integrable_toReal_of_lintegral_ne_top hW.coe_nnreal_ennreal.aemeasurable hWp_fin
    have hW_int_q : Integrable (fun x ↦ (W x : ℝ)) q :=
      integrable_toReal_of_lintegral_ne_top hW.coe_nnreal_ennreal.aemeasurable hWq_fin
    have hPφ_p : Integrable Pφ p := (hPφ_int μ₁ hμ₁).mono_measure (measurePosPart_le_left μ₁ μ₂)
    have hPφ_q : Integrable Pφ q := (hPφ_int μ₂ hμ₂).mono_measure (measurePosPart_le_left μ₂ μ₁)
    have hreal : (weightedTV W (K ∘ₘ μ₁) (K ∘ₘ μ₂)).toReal ≤
        (hmRate γ K_d R α : ℝ) * (weightedTV W μ₁ μ₂).toReal := by
      have h1 : (weightedTV W (K ∘ₘ μ₁) (K ∘ₘ μ₂)).toReal =
          ∫ x, Pφ x ∂p - ∫ y, Pφ y ∂q := by
        rw [← hφ_eq, hPφ_eq μ₁ hμ₁, hPφ_eq μ₂ hμ₂,
          integral_sub_eq_posPart (hPφ_int μ₁ hμ₁) (hPφ_int μ₂ hμ₂)]
      have hprod_eq : (p univ).toReal * (∫ x, Pφ x ∂p - ∫ y, Pφ y ∂q) =
          ∫ z : S × S, (Pφ z.1 - Pφ z.2) ∂(p.prod q) := by
        rw [integral_sub (hPφ_p.comp_fst q) (hPφ_q.comp_snd p),
          integral_prod _ (hPφ_p.comp_fst q), integral_prod _ (hPφ_q.comp_snd p)]
        simp only [integral_const, smul_eq_mul, measureReal_def, ← hpq_mass,
          integral_const_mul, mul_sub]
      have hprod_le : ∫ z : S × S, (Pφ z.1 - Pφ z.2) ∂(p.prod q) ≤
          (hmRate γ K_d R α : ℝ) * (p univ).toReal *
            (∫ x, (W x : ℝ) ∂p + ∫ y, (W y : ℝ) ∂q) := by
        have hWsum_int : Integrable (fun z : S × S ↦
            (hmRate γ K_d R α : ℝ) * ((W z.1 : ℝ) + (W z.2 : ℝ))) (p.prod q) :=
          ((hW_int_p.comp_fst q).add (hW_int_q.comp_snd p)).const_mul _
        calc ∫ z : S × S, (Pφ z.1 - Pφ z.2) ∂(p.prod q)
            ≤ ∫ z : S × S, (hmRate γ K_d R α : ℝ) * ((W z.1 : ℝ) + (W z.2 : ℝ)) ∂(p.prod q) := by
              refine integral_mono ((hPφ_p.comp_fst q).sub (hPφ_q.comp_snd p)) hWsum_int fun z ↦ ?_
              refine (le_abs_self _).trans ?_
              have hsc := hairer_mattingly_seminorm_contraction hV hγ hα hα1 hR hmin hD
                hφ_meas (fun w ↦ by simpa [W] using hφ_bound w) z.1 z.2
              convert hsc using 2
              simp [W]; ring
          _ = (hmRate γ K_d R α : ℝ) * (p univ).toReal *
                (∫ x, (W x : ℝ) ∂p + ∫ y, (W y : ℝ) ∂q) := by
              rw [integral_const_mul, integral_add (hW_int_p.comp_fst q) (hW_int_q.comp_snd p),
                integral_prod _ (hW_int_p.comp_fst q), integral_prod _ (hW_int_q.comp_snd p)]
              simp only [integral_const, smul_eq_mul, measureReal_def, ← hpq_mass,
                integral_const_mul]
              ring
      have htv_eq : (weightedTV W μ₁ μ₂).toReal = ∫ x, (W x : ℝ) ∂p + ∫ y, (W y : ℝ) ∂q := by
        rw [weightedTV_eq_lintegral_posPart hW, ENNReal.toReal_add hWp_fin hWq_fin]
        congr 1
        · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (W x).coe_nonneg)
            (NNReal.continuous_coe.measurable.comp hW).aestronglyMeasurable]
          simp [ENNReal.ofReal_coe_nnreal]
        · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (W x).coe_nonneg)
            (NNReal.continuous_coe.measurable.comp hW).aestronglyMeasurable]
          simp [ENNReal.ofReal_coe_nnreal]
      rw [h1, htv_eq]
      nlinarith [hc_pos, hprod_eq, hprod_le]
    have hfin_lhs : weightedTV W (K ∘ₘ μ₁) (K ∘ₘ μ₂) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hKW_fin μ₁ hμ₁, hKW_fin μ₂ hμ₂⟩)
        (weightedTV_le_add_lintegral hW _ _)
    have hfin_rhs : weightedTV W μ₁ μ₂ ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hW_fin μ₁ hμ₁, hW_fin μ₂ hμ₂⟩)
        (weightedTV_le_add_lintegral hW _ _)
    rw [← ENNReal.ofReal_toReal hfin_lhs, ← ENNReal.ofReal_toReal hfin_rhs,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (hmRate γ K_d R α).coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal

/-- **Harris–Hairer–Mattingly `V`-uniform geometric ergodicity.** On an arbitrary measurable
space `S` (no topology, compactness, Feller continuity, standard-Borel assumption, or
finiteness), drift `∫⁻ V d(K x) ≤ γ V x + K_d` (`γ < 1`) and sublevel minorization
`∀ x, V x ≤ R → α • ν ≤ K x` (`0 < α ≤ 1`, `2 K_d < (1 - γ) R`) yield a unique invariant
probability `π` with finite `V`-moment `∫⁻ V dπ ≤ K_d / (1 - γ)`, together with explicit
`V`-uniform geometric convergence in `weightedTV (1 + β V)`, `weightedTV (1 + V)`, `tvDist`,
and for all measurable observables `|f x| ≤ M (1 + V x)`. This differs from
[hairermattingly2011], Theorem 1.2, by using the explicit weight `β = α / (2 (K_d + 1))` and
constructing `π` from weighted-TV completeness on an arbitrary measurable space. -/
@[main_result, cite hairermattingly2011 "Theorem 1.2" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "O((1 + V x) ρ^n) V-uniform geometric ergodicity")]
theorem harris_geometric_ergodicity {K : Kernel S S} [IsMarkovKernel K] [Nonempty S]
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d R α : ℝ≥0}
    (hγ : γ < 1) (hα : 0 < α) (hα1 : α ≤ 1) (hR : 2 * K_d < (1 - γ) * R)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d) :
    let β := hmBeta α K_d
    let ρ := hmRate γ K_d R α
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞) ∧
      (∀ (μ : Measure S), IsProbabilityMeasure μ → ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞ → ∀ n : ℕ,
        weightedTV (fun x ↦ 1 + β * V x) ((K ^ n : Kernel S S) ∘ₘ μ) π ≤
          (ρ : ℝ≥0∞) ^ n * weightedTV (fun x ↦ 1 + β * V x) μ π) ∧
      (∀ (x : S) (n : ℕ),
        weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π ≤
          (((max 1 β) / (min 1 β) * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) *
            (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n) ∧
      (∀ (x : S) (n : ℕ),
        tvDist ((K ^ n) x) π ≤
          (((max 1 β) / (min 1 β) * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) *
            (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n) ∧
      (∀ (π' : Measure S), IsProbabilityMeasure π' → K.Invariant π' →
        ∫⁻ x, (V x : ℝ≥0∞) ∂π' ≠ ∞ → π' = π) := by
  intro β ρ
  have hβ_pos : 0 < β := hmBeta_pos hα
  have hρ_lt : ρ < 1 := hmRate_lt_one hγ hα hR
  let W : S → ℝ≥0 := fun x ↦ 1 + β * V x
  have hW : Measurable W := measurable_const.add (measurable_const.mul hV)
  have hW1 : ∀ x, 1 ≤ W x := fun x ↦ le_self_add
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let M_V : ℝ≥0 := V x₀ + K_d / (1 - γ)
  let M_W : ℝ≥0 := 1 + β * M_V
  have h_pos_γ : (1 - γ : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hγ).ne'
  have hMV_step : γ * M_V + K_d ≤ M_V := by
    apply NNReal.coe_le_coe.mp
    push_cast [M_V]
    rw [NNReal.coe_sub hγ.le, NNReal.coe_one]
    have heq : (1 - (γ : ℝ)) * ((K_d : ℝ) / (1 - γ)) = K_d :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hγ.ne'))
    have hlhs : (γ : ℝ) * ((V x₀ : ℝ) + (K_d : ℝ) / (1 - γ)) + K_d =
        (γ : ℝ) * (V x₀ : ℝ) + (K_d : ℝ) / (1 - γ) := by linarith [heq]
    have hγV : (γ : ℝ) * (V x₀ : ℝ) ≤ (V x₀ : ℝ) :=
      mul_le_of_le_one_left (V x₀).coe_nonneg (by exact_mod_cast hγ.le)
    linarith [hlhs, hγV]
  let μseq : ℕ → Measure S := fun n ↦ (K ^ n) x₀
  have hprob (n : ℕ) : IsProbabilityMeasure (μseq n) := inferInstance
  have hμ_V (n : ℕ) : ∫⁻ x, (V x : ℝ≥0∞) ∂μseq n ≤ M_V := by
    have hd := Kernel.pow_lintegral_drift hV hD n x₀
    refine hd.trans ?_
    have hgeom : (∑ j ∈ Finset.range n, γ ^ j * K_d : ℝ≥0) ≤ K_d / (1 - γ) := by
      apply NNReal.coe_le_coe.mp
      push_cast
      rw [← Finset.sum_mul, geom_sum_eq (by exact_mod_cast hγ.ne)]
      have hpos : (0 : ℝ) < 1 - (γ : ℝ) := by
        have hlt : (γ : ℝ) < 1 := by exact_mod_cast hγ
        linarith
      rw [NNReal.coe_sub hγ.le, NNReal.coe_one]
      have hfrac : (1 - (γ : ℝ) ^ n) / (1 - (γ : ℝ)) ≤ 1 / (1 - (γ : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg γ.coe_nonneg n]) hpos.le
      calc ((γ : ℝ) ^ n - 1) / ((γ : ℝ) - 1) * K_d
          = (1 - (γ : ℝ) ^ n) / (1 - (γ : ℝ)) * K_d := by
            have h1 : (γ : ℝ) - 1 ≠ 0 := by linarith
            have h2 : 1 - (γ : ℝ) ≠ 0 := by linarith
            field_simp [h1, h2]; ring
        _ ≤ 1 / (1 - (γ : ℝ)) * K_d := mul_le_mul_of_nonneg_right hfrac K_d.coe_nonneg
        _ = (K_d : ℝ) / (1 - (γ : ℝ)) := by ring
    have hγn : γ ^ n * V x₀ ≤ V x₀ := by
      calc γ ^ n * V x₀ ≤ 1 * V x₀ := by
            gcongr; exact pow_le_one₀ zero_le hγ.le
        _ = V x₀ := one_mul _
    exact_mod_cast (add_le_add hγn hgeom)
  have hμ_W (n : ℕ) : ∫⁻ x, (W x : ℝ≥0∞) ∂μseq n ≤ M_W := by
    have heq : (fun x ↦ (W x : ℝ≥0∞)) = fun x ↦ 1 + (β : ℝ≥0∞) * (V x : ℝ≥0∞) := by
      funext x; simp [W]
    rw [heq, lintegral_add_left measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
      MeasureTheory.lintegral_const, measure_univ, mul_one]
    calc (1 : ℝ≥0∞) + (β : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞) ∂μseq n
        ≤ 1 + (β : ℝ≥0∞) * M_V := by gcongr; exact hμ_V n
      _ = M_W := by simp [M_W]
  have hμ_V_fin (n : ℕ) : ∫⁻ x, (V x : ℝ≥0∞) ∂μseq n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hμ_V n)
  have hiter_W (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (h1 : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₁ ≠ ∞) (h2 : ∫⁻ x, (V x : ℝ≥0∞) ∂μ₂ ≠ ∞) (n : ℕ) :
      weightedTV W ((K ^ n : Kernel S S) ∘ₘ μ₁) ((K ^ n : Kernel S S) ∘ₘ μ₂) ≤
        (ρ : ℝ≥0∞) ^ n * weightedTV W μ₁ μ₂ := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_mul,
        show (1 : Kernel S S) ∘ₘ μ₁ = μ₁ from Measure.id_comp,
        show (1 : Kernel S S) ∘ₘ μ₂ = μ₂ from Measure.id_comp]
    | succ n ih =>
      have hfin_pow (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) :
          ∫⁻ x, (V x : ℝ≥0∞) ∂((K ^ n : Kernel S S) ∘ₘ μ) ≠ ∞ := by
        rw [Measure.lintegral_bind (K ^ n).aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
        refine ne_top_of_le_ne_top ?_ (lintegral_mono (Kernel.pow_lintegral_drift hV hD n))
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
          MeasureTheory.lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hμ, ENNReal.coe_ne_top⟩
      have : IsProbabilityMeasure ((K ^ n : Kernel S S) ∘ₘ μ₁) :=
        ⟨by rw [show ((K ^ n : Kernel S S) ∘ₘ μ₁) univ = ∫⁻ x, (K ^ n) x univ ∂μ₁ from
          Measure.bind_apply MeasurableSet.univ (K ^ n).aemeasurable]; simp [measure_univ]⟩
      have : IsProbabilityMeasure ((K ^ n : Kernel S S) ∘ₘ μ₂) :=
        ⟨by rw [show ((K ^ n : Kernel S S) ∘ₘ μ₂) univ = ∫⁻ x, (K ^ n) x univ ∂μ₂ from
          Measure.bind_apply MeasurableSet.univ (K ^ n).aemeasurable]; simp [measure_univ]⟩
      rw [pow_succ', Kernel.mul_eq_comp, ← Measure.comp_assoc, ← Measure.comp_assoc]
      calc weightedTV W (K ∘ₘ ((K ^ n : Kernel S S) ∘ₘ μ₁)) (K ∘ₘ ((K ^ n : Kernel S S) ∘ₘ μ₂))
          ≤ (ρ : ℝ≥0∞) * weightedTV W ((K ^ n : Kernel S S) ∘ₘ μ₁) ((K ^ n : Kernel S S) ∘ₘ μ₂) :=
            hairer_mattingly_weighted_tv_contraction hV hγ hα hα1 hR hmin hD
              (hfin_pow μ₁ h1) (hfin_pow μ₂ h2)
        _ ≤ (ρ : ℝ≥0∞) * ((ρ : ℝ≥0∞) ^ n * weightedTV W μ₁ μ₂) := by gcongr
        _ = (ρ : ℝ≥0∞) ^ (n + 1) * weightedTV W μ₁ μ₂ := by rw [← mul_assoc, ← pow_succ']
  have hμ_eq_comp (n : ℕ) : μseq n = (K ^ n : Kernel S S) ∘ₘ Measure.dirac x₀ := by
    dsimp only [μseq]
    exact (comp_dirac_eq (K ^ n) x₀).symm
  have hdist_le (i j : ℕ) (hij : i ≤ j) :
      weightedTV W (μseq i) (μseq j) ≤ (ρ : ℝ≥0∞) ^ i * (2 * (M_W : ℝ≥0∞)) := by
    have heq : μseq j = (K ^ i : Kernel S S) ∘ₘ μseq (j - i) := by
      rw [hμ_eq_comp j, hμ_eq_comp (j - i), Measure.comp_assoc, ← Kernel.mul_eq_comp,
        ← pow_add, Nat.add_sub_of_le hij]
    rw [hμ_eq_comp i, heq]
    calc weightedTV W ((K ^ i : Kernel S S) ∘ₘ Measure.dirac x₀)
            ((K ^ i : Kernel S S) ∘ₘ μseq (j - i))
        ≤ (ρ : ℝ≥0∞) ^ i * weightedTV W (Measure.dirac x₀) (μseq (j - i)) :=
          hiter_W _ _ (by rw [lintegral_dirac' x₀ hV.coe_nnreal_ennreal]; exact ENNReal.coe_ne_top)
            (hμ_V_fin (j - i)) i
      _ ≤ (ρ : ℝ≥0∞) ^ i * (2 * (M_W : ℝ≥0∞)) := by
          gcongr
          calc weightedTV W (Measure.dirac x₀) (μseq (j - i))
              ≤ ∫⁻ x, (W x : ℝ≥0∞) ∂Measure.dirac x₀ + ∫⁻ x, (W x : ℝ≥0∞) ∂μseq (j - i) :=
                weightedTV_le_add_lintegral hW _ _
            _ ≤ (M_W : ℝ≥0∞) + (M_W : ℝ≥0∞) := by
                have hd0 : ∫⁻ x, (W x : ℝ≥0∞) ∂Measure.dirac x₀ ≤ M_W := by
                  rw [lintegral_dirac' x₀ hW.coe_nnreal_ennreal]
                  exact_mod_cast (by
                    dsimp only [W, M_W, M_V]; gcongr; exact le_self_add : W x₀ ≤ M_W)
                exact add_le_add hd0 (hμ_W (j - i))
            _ = 2 * (M_W : ℝ≥0∞) := (two_mul _).symm
  have hcauchy : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, weightedTV W (μseq i) (μseq j) ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun k : ℕ ↦ (ρ : ℝ≥0∞) ^ k * (2 * (M_W : ℝ≥0∞))) atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ ↦ (ρ : ℝ≥0∞) ^ k) atTop (𝓝 0) := by
        have ht0 := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le : 0 ≤ ρ) hρ_lt)
        exact ht0.congr (fun k ↦ by simp [ENNReal.coe_pow])
      simpa using ENNReal.Tendsto.mul_const hp
        (Or.inr (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ENNReal.coe_ne_top))
    obtain ⟨N, hN⟩ := (ht.eventually (eventually_le_nhds hε)).exists
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rcases le_total i j with hij | hji
    · exact (hdist_le i j hij).trans
        ((mul_le_mul_left (pow_le_pow_of_le_one zero_le (by exact_mod_cast hρ_lt.le) hi) _).trans
          hN)
    · rw [weightedTV_symm]
      exact (hdist_le j i hji).trans
        ((mul_le_mul_left (pow_le_pow_of_le_one zero_le (by exact_mod_cast hρ_lt.le) hj) _).trans
          hN)
  obtain ⟨π, hπ_prob, hπ_W, hπ_lim⟩ := exists_limit_of_weightedTV_cauchy hW hW1 μseq hμ_W hcauchy
  let _ := hπ_prob
  have hπ_V_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := by
    have hβ_ne : (β : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hβ_pos.ne'
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hβ_ne)
      (ENNReal.coe_ne_top (r := M_W))) ?_
    calc ∫⁻ x, (V x : ℝ≥0∞) ∂π
        = (β : ℝ≥0∞)⁻¹ * ∫⁻ x, (β : ℝ≥0∞) * (V x : ℝ≥0∞) ∂π := by
          rw [lintegral_const_mul _ hV.coe_nnreal_ennreal, ← mul_assoc,
            ENNReal.inv_mul_cancel hβ_ne ENNReal.coe_ne_top, one_mul]
      _ ≤ (β : ℝ≥0∞)⁻¹ * ∫⁻ x, (W x : ℝ≥0∞) ∂π := by
          gcongr with x; dsimp only [W]; push_cast; exact le_add_self
      _ ≤ (β : ℝ≥0∞)⁻¹ * M_W := by gcongr
  have hπ_inv : K.Invariant π := by
    have hK_lim : Tendsto (fun n ↦ weightedTV W (K ∘ₘ μseq n) (K ∘ₘ π)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul hπ_lim (Or.inr ENNReal.coe_ne_top))
        (fun _ ↦ zero_le)
        (fun n ↦ hairer_mattingly_weighted_tv_contraction hV hγ hα hα1 hR hmin hD
          (hμ_V_fin n) hπ_V_fin)
    have hshift : Tendsto (fun n ↦ weightedTV W (μseq (n + 1)) π) atTop (𝓝 0) :=
      hπ_lim.comp (tendsto_add_atTop_nat 1)
    have htri (n : ℕ) : weightedTV W (K ∘ₘ π) π ≤
        weightedTV W (K ∘ₘ μseq n) (K ∘ₘ π) + weightedTV W (μseq (n + 1)) π := by
      have heq : K ∘ₘ μseq n = μseq (n + 1) := by
        rw [hμ_eq_comp n, hμ_eq_comp (n + 1), Measure.comp_assoc, ← Kernel.mul_eq_comp, ← pow_succ']
      rw [heq, weightedTV_symm W (K ∘ₘ π) π]
      have h1 := weightedTV_triangle hW π (μseq (n + 1)) (K ∘ₘ π)
      rw [weightedTV_symm W π (μseq (n + 1)), add_comm] at h1
      exact h1
    have : IsProbabilityMeasure (K ∘ₘ π) :=
      ⟨by rw [show (K ∘ₘ π) univ = ∫⁻ x, K x univ ∂π from
        Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp [measure_univ]⟩
    have hz : weightedTV W (K ∘ₘ π) π = 0 :=
      nonpos_iff_eq_zero.mp (ge_of_tendsto (by simpa using hK_lim.add hshift) (.of_forall htri))
    exact (weightedTV_eq_zero_iff hW (fun x ↦ lt_of_lt_of_le zero_lt_one (hW1 x))).mp hz
  have hπ_V_best : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞) := by
    have := Kernel.foster_lyapunov_invariant_moment_le hV MeasurableSet.univ hγ
      (fun x ↦ by simpa using hD x) hπ_inv hπ_V_fin
    simpa [measure_univ] using this
  have hrate_W (μ : Measure S) (hμ : IsProbabilityMeasure μ)
      (hμV : ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ∞) (n : ℕ) :
      weightedTV W ((K ^ n : Kernel S S) ∘ₘ μ) π ≤ (ρ : ℝ≥0∞) ^ n * weightedTV W μ π := by
    let _ := hμ
    have hfix : (K ^ n : Kernel S S) ∘ₘ π = π := Kernel.pow_invariant_of_invariant hπ_inv n
    simpa [hfix] using hiter_W μ π hμV hπ_V_fin n
  have hrate_V (x : S) (n : ℕ) :
      weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π ≤
        (((max 1 β) / (min 1 β) * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) *
          (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n := by
    have hmin_pos : (0 : ℝ≥0) < min 1 β := lt_min zero_lt_one hβ_pos
    have h1 := le_weightedTV_one_add_mul (V := V) (β := β) ((K ^ n) x) π
    have h1 : (K ^ n) x = (K ^ n : Kernel S S) ∘ₘ Measure.dirac x := (comp_dirac_eq (K ^ n) x).symm
    have h2 : weightedTV W ((K ^ n) x) π ≤ (ρ : ℝ≥0∞) ^ n * weightedTV W (Measure.dirac x) π := by
      rw [h1]
      exact hrate_W (Measure.dirac x) inferInstance
        (by rw [lintegral_dirac' x hV.coe_nnreal_ennreal]; exact ENNReal.coe_ne_top) n
    have h3 : weightedTV W (Measure.dirac x) π ≤
        ((max 1 β * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := by
      calc weightedTV W (Measure.dirac x) π
          ≤ ∫⁻ y, (W y : ℝ≥0∞) ∂Measure.dirac x + ∫⁻ y, (W y : ℝ≥0∞) ∂π :=
            weightedTV_le_add_lintegral hW _ _
        _ = (1 + (β : ℝ≥0∞) * (V x : ℝ≥0∞)) + (1 + (β : ℝ≥0∞) * ∫⁻ y, (V y : ℝ≥0∞) ∂π) := by
            rw [lintegral_dirac' x hW.coe_nnreal_ennreal]
            have heq : (fun y ↦ (W y : ℝ≥0∞)) = fun y ↦ 1 + (β : ℝ≥0∞) * (V y : ℝ≥0∞) := by
              funext y; simp [W]
            rw [heq, lintegral_add_left measurable_const,
              lintegral_const_mul _ hV.coe_nnreal_ennreal,
              MeasureTheory.lintegral_const, measure_univ, mul_one]
            simp [W]
        _ ≤ (1 + (β : ℝ≥0∞) * (V x : ℝ≥0∞)) +
              (1 + (β : ℝ≥0∞) * ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞)) := by gcongr
        _ ≤ ((max 1 β : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) +
              ((1 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞) := by
            refine add_le_add ?_ (by push_cast; rfl)
            calc (1 : ℝ≥0∞) + (β : ℝ≥0∞) * (V x : ℝ≥0∞)
                ≤ ((max 1 β : ℝ≥0) : ℝ≥0∞) * 1 + ((max 1 β : ℝ≥0) : ℝ≥0∞) * (V x : ℝ≥0∞) := by
                  refine add_le_add ?_ ?_
                  · rw [mul_one]; exact ENNReal.one_le_coe_iff.mpr (le_max_left 1 β)
                  · exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right 1 β)) _
              _ = ((max 1 β : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := (mul_add _ _ _).symm
        _ ≤ ((max 1 β * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := by
            have hge : (1 : ℝ≥0∞) ≤ (1 + (V x : ℝ≥0∞)) := le_self_add
            have hm1 : (1 : ℝ≥0∞) ≤ ((max 1 β : ℝ≥0) : ℝ≥0∞) :=
              ENNReal.one_le_coe_iff.mpr (le_max_left 1 β)
            calc ((max 1 β : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) +
                    ((1 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞)
                ≤ ((max 1 β : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) +
                    ((max 1 β : ℝ≥0) : ℝ≥0∞) *
                      ((1 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := by
                  gcongr
                  calc ((1 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞)
                      = 1 * ((1 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞) * 1 := by ring
                    _ ≤ ((max 1 β : ℝ≥0) : ℝ≥0∞) *
                          ((1 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := by
                        gcongr
              _ = ((max 1 β * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := by
                  push_cast; ring
    -- Note: clean constant factor uses max 1 β / min 1 β.
    have hfin_min : (((min 1 β : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hmin_pos.ne'
    calc weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π
        = (((min 1 β : ℝ≥0) : ℝ≥0∞))⁻¹ *
            (((min 1 β : ℝ≥0) : ℝ≥0∞) * weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hfin_min ENNReal.coe_ne_top, one_mul]
      _ ≤ (((min 1 β : ℝ≥0) : ℝ≥0∞))⁻¹ * weightedTV W ((K ^ n) x) π := by gcongr
      _ ≤ (((min 1 β : ℝ≥0) : ℝ≥0∞))⁻¹ *
            ((ρ : ℝ≥0∞) ^ n * weightedTV W (Measure.dirac x) π) := by gcongr
      _ ≤ (((min 1 β : ℝ≥0) : ℝ≥0∞))⁻¹ *
            ((ρ : ℝ≥0∞) ^ n *
              (((max 1 β * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)))) :=
          mul_le_mul_right (mul_le_mul_right h3 _) _
      _ = (((max 1 β) / (min 1 β) * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) *
            (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n := by
          have h1 : (((max 1 β) / (min 1 β) * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) =
              ((max 1 β : ℝ≥0) : ℝ≥0∞) * (((min 1 β : ℝ≥0) : ℝ≥0∞))⁻¹ *
                ((2 + β * (K_d / (1 - γ)) : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ENNReal.coe_div hmin_pos.ne', div_eq_mul_inv]
          rw [h1, ENNReal.coe_mul]
          ring
  have hrate_tv (x : S) (n : ℕ) :
      tvDist ((K ^ n) x) π ≤
        (((max 1 β) / (min 1 β) * (2 + β * (K_d / (1 - γ))) : ℝ≥0) : ℝ≥0∞) *
          (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n :=
    (weightedTV_mono (fun y ↦ le_self_add) _ _).trans (hrate_V x n)
  have huniq (π' : Measure S) (hπ'_prob : IsProbabilityMeasure π')
      (hπ'_inv : K.Invariant π') (hπ'_V : ∫⁻ x, (V x : ℝ≥0∞) ∂π' ≠ ∞) : π' = π := by
    let _ := hπ'_prob
    have hfix (n : ℕ) : (K ^ n : Kernel S S) ∘ₘ π' = π' :=
      Kernel.pow_invariant_of_invariant hπ'_inv n
    have hfin_d : weightedTV W π' π ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (weightedTV_le_add_lintegral hW π' π)
      have hW_fin' : ∫⁻ x, (W x : ℝ≥0∞) ∂π' ≠ ∞ := by
        have heq : (fun x ↦ (W x : ℝ≥0∞)) = fun x ↦ 1 + (β : ℝ≥0∞) * (V x : ℝ≥0∞) := by
          funext x; simp [W]
        rw [heq, lintegral_add_left measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
          MeasureTheory.lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_ne_top.mpr
          ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hπ'_V⟩
      exact ENNReal.add_ne_top.mpr ⟨hW_fin', ne_top_of_le_ne_top ENNReal.coe_ne_top hπ_W⟩
    have hle (n : ℕ) : weightedTV W π' π ≤ (ρ : ℝ≥0∞) ^ n * weightedTV W π' π := by
      simpa [hfix] using hrate_W π' hπ'_prob hπ'_V n
    have ht : Tendsto (fun n : ℕ ↦ (ρ : ℝ≥0∞) ^ n * weightedTV W π' π) atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ ↦ (ρ : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
        have ht0 := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le : 0 ≤ ρ) hρ_lt)
        exact ht0.congr (fun k ↦ by simp [ENNReal.coe_pow])
      simpa using ENNReal.Tendsto.mul_const hp (Or.inr hfin_d)
    have hz : weightedTV W π' π = 0 :=
      nonpos_iff_eq_zero.mp (ge_of_tendsto ht (.of_forall hle))
    exact (weightedTV_eq_zero_iff hW (fun x ↦ lt_of_lt_of_le zero_lt_one (hW1 x))).mp hz
  exact ⟨π, hπ_prob, hπ_inv, hπ_V_best, hrate_W, hrate_V, hrate_tv, huniq⟩

/-- **Observable `V`-uniform geometric ergodicity.** From
`weightedTV (1 + V) ((K^n) x) π ≤ C (1 + V x) ρ^n`,
every measurable observable `f : S → ℝ` with `|f x| ≤ M * (1 + V x)` satisfies
`|∫ f d((K^n) x) - ∫ f dπ| ≤ C * M * (1 + V x) * ρ^n`. -/
@[folklore, nolint taxonomy]
theorem observable_error_le_of_weightedTV {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {π : Measure S} [IsProbabilityMeasure π]
    (hπV : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞)
    {C ρ : ℝ≥0} {x : S} {n : ℕ}
    (hKV : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x ≠ ∞)
    (hbound : weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π ≤
      (C : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n)
    {f : S → ℝ} (hf : Measurable f) {M : ℝ≥0} (hM : ∀ y, |f y| ≤ (M : ℝ) * (1 + V y)) :
    |∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π| ≤
      (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n := by
  let W : S → ℝ≥0 := fun y ↦ M * (1 + V y)
  have hW : Measurable W := measurable_const.mul (measurable_const.add hV)
  have h1V_fin (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ y, (V y : ℝ≥0∞) ∂μ ≠ ∞) :
      ∫⁻ y, (W y : ℝ≥0∞) ∂μ ≠ ∞ := by
    have heq : ∫⁻ y, (W y : ℝ≥0∞) ∂μ = (M : ℝ≥0∞) * ∫⁻ y, (1 + (V y : ℝ≥0∞)) ∂μ := by
      have hfun : (fun y ↦ (W y : ℝ≥0∞)) = fun y ↦ (M : ℝ≥0∞) * (1 + (V y : ℝ≥0∞)) := by
        funext y; simp [W]
      rw [hfun]
      exact lintegral_const_mul (M : ℝ≥0∞) (measurable_const.add hV.coe_nnreal_ennreal)
    rw [heq, lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hμ⟩)
  have habs := abs_integral_sub_le_weightedTV hW hf (fun y ↦ by simpa [W] using hM y)
    (h1V_fin ((K ^ n) x) hKV) (h1V_fin π hπV)
  have hle : weightedTV W ((K ^ n) x) π ≤
      (M : ℝ≥0∞) * ((C : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n) := by
    rw [show weightedTV W ((K ^ n) x) π =
      (M : ℝ≥0∞) * weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π from
      weightedTV_const_mul (measurable_const.add hV) M _ _]
    gcongr
  refine habs.trans ?_
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top))) hle
  calc (weightedTV W ((K ^ n) x) π).toReal
      ≤ ((M : ℝ≥0∞) * ((C : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ n)).toReal := hreal
    _ = (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n := by
        simp [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow]; ring

/-- **`m`-step small-set Harris `V`-uniform geometric ergodicity.** If a Markov kernel satisfies
drift `∫⁻ V d(K x) ≤ γ V x + K_d` (`γ < 1`) and `m`-step minorization
`∀ x, V x ≤ R → α • ν ≤ (K ^ m) x` (`m ≥ 1`, `0 < α ≤ 1`, `2 K_d < (1 - γ) R`), then applying
Hairer–Mattingly to `K ^ m` yields a unique finite-moment invariant probability `π` for `K` and
every-horizon `V`-uniform geometric convergence. This differs from [hairermattingly2011],
Theorem 1.2, by extending one-step sublevel minorization to `m`-step minorization. -/
@[main_result, cite hairermattingly2011 "Theorem 1.2" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "O((1 + V x) ρ^(n / m)) V-uniform geometric ergodicity")]
theorem harris_mstep_geometric_ergodicity {K : Kernel S S} [IsMarkovKernel K] [Nonempty S]
    {m : ℕ} (hm : 0 < m)
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d R α : ℝ≥0}
    (hγ : γ < 1) (hα : 0 < α) (hα1 : α ≤ 1) (hR : 2 * K_d < (1 - γ) * R)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → (α : ℝ≥0∞) • ν ≤ (K ^ m) x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d) :
    ∃ (π : Measure S) (C ρ : ℝ≥0), IsProbabilityMeasure π ∧ K.Invariant π ∧
      ρ < 1 ∧ ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞) ∧
      (∀ (x : S) (n : ℕ),
        weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π ≤
          (C : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ (n / m)) ∧
      (∀ (x : S) (n : ℕ),
        tvDist ((K ^ n) x) π ≤
          (C : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ (n / m)) := by
  let Kdm : ℝ≥0 := ∑ j ∈ Finset.range m, γ ^ j * K_d
  have hγm : γ ^ m < 1 := pow_lt_one₀ zero_le hγ hm.ne'
  have hKdm_eq : Kdm = K_d * (1 - γ ^ m) / (1 - γ) := by
    apply NNReal.coe_injective
    dsimp only [Kdm]
    push_cast
    have hγne : (γ : ℝ) ≠ 1 := by exact_mod_cast hγ.ne
    have h1 : (γ : ℝ) - 1 ≠ 0 := by linarith [show (γ : ℝ) < 1 by exact_mod_cast hγ]
    have h2 : 1 - (γ : ℝ) ≠ 0 := by linarith [show (γ : ℝ) < 1 by exact_mod_cast hγ]
    rw [← Finset.sum_mul, geom_sum_eq hγne,
      NNReal.coe_sub hγ.le, NNReal.coe_sub hγm.le, NNReal.coe_one]
    push_cast
    field_simp [h1, h2]
    ring
  have hRm : 2 * Kdm < (1 - γ ^ m) * R := by
    apply NNReal.coe_lt_coe.mp
    have hR' : 2 * (K_d : ℝ) < (1 - (γ : ℝ)) * R := by
      have h' : ((2 * K_d : ℝ≥0) : ℝ) < (((1 - γ) * R : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hR
      rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hγ.le, NNReal.coe_one,
        NNReal.coe_ofNat] at h'
      exact h'
    rw [hKdm_eq]
    push_cast
    rw [NNReal.coe_sub hγ.le, NNReal.coe_sub hγm.le, NNReal.coe_one]
    have hpm : (0 : ℝ) < 1 - (γ : ℝ) ^ m := by
      have h' : (γ ^ m : ℝ) < 1 := by exact_mod_cast hγm
      linarith
    have hpg : (0 : ℝ) < 1 - (γ : ℝ) := by
      have h' : (γ : ℝ) < 1 := by exact_mod_cast hγ
      linarith
    calc 2 * ((K_d : ℝ) * (1 - (γ : ℝ) ^ m) / (1 - (γ : ℝ)))
        = (1 - (γ : ℝ) ^ m) * (2 * (K_d : ℝ) / (1 - (γ : ℝ))) := by ring
      _ < (1 - (γ : ℝ) ^ m) * (R : ℝ) := by
          gcongr; exact (div_lt_iff₀ hpg).mpr (by linarith [hR'])
  have hDm (x : S) : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ m) x ≤ (γ ^ m : ℝ≥0) * (V x : ℝ≥0∞) + Kdm :=
    Kernel.pow_lintegral_drift hV hD m x
  obtain ⟨π, hπ_prob, hπ_invm, hπ_Vm, _, hrate_m, _, huniq_m⟩ :=
    harris_geometric_ergodicity (K := K ^ m) hV hγm hα hα1 hRm hmin hDm
  let _ := hπ_prob
  have hπ_V_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hπ_Vm
  -- Uniqueness for `K^m` forces `K ∘ₘ π = π`!
  have hπ_inv : K.Invariant π := by
    have hKp_prob : IsProbabilityMeasure (K ∘ₘ π) :=
      ⟨by rw [show (K ∘ₘ π) univ = ∫⁻ x, K x univ ∂π from
        Measure.bind_apply MeasurableSet.univ K.aemeasurable]; simp [measure_univ]⟩
    have hKp_invm : (K ^ m).Invariant (K ∘ₘ π) := by
      change (K ^ m) ∘ₘ (K ∘ₘ π) = K ∘ₘ π
      rw [Measure.comp_assoc, ← Kernel.mul_eq_comp, ← pow_succ, pow_succ',
        Kernel.mul_eq_comp, ← Measure.comp_assoc]
      exact congrArg (fun ρ ↦ K ∘ₘ ρ) hπ_invm
    have hKp_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂(K ∘ₘ π) ≠ ∞ := by
      rw [Measure.lintegral_bind K.aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
      refine ne_top_of_le_ne_top ?_ (lintegral_mono hD)
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
        MeasureTheory.lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hπ_V_fin, ENNReal.coe_ne_top⟩
    exact huniq_m (K ∘ₘ π) hKp_prob hKp_invm hKp_fin
  have hπ_V_best : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞) := by
    have := Kernel.foster_lyapunov_invariant_moment_le hV MeasurableSet.univ hγ
      (fun x ↦ by simpa using hD x) hπ_inv hπ_V_fin
    simpa [measure_univ] using this
  let β := hmBeta α Kdm
  let ρ := hmRate (γ ^ m) Kdm R α
  let C₀ : ℝ≥0 := (max 1 β) / (min 1 β) * (2 + β * (Kdm / (1 - γ ^ m)))
  let A_r : ℝ≥0 := 1 + ∑ j ∈ Finset.range m, γ ^ j * K_d
  let C : ℝ≥0 := C₀ * A_r
  have hrate_all (x : S) (n : ℕ) :
      weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π ≤
        (C : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ (n / m) := by
    set q := n / m
    set r := n % m
    have hr_lt : r < m := Nat.mod_lt n hm
    have hdiv : n = m * q + r := (Nat.div_add_mod n m).symm
    have hcomp_eq : (K ^ n) x = ((K ^ m) ^ q : Kernel S S) ∘ₘ ((K ^ r) x) := by
      rw [hdiv, pow_add, pow_mul, Kernel.mul_eq_comp, Kernel.comp_apply]
    have hKr_V : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ r) x ≤
        (V x : ℝ≥0∞) + (∑ j ∈ Finset.range m, γ ^ j * K_d : ℝ≥0) := by
      refine (Kernel.pow_lintegral_drift hV hD r x).trans ?_
      have hγr : (γ ^ r : ℝ≥0) ≤ 1 := pow_le_one₀ zero_le hγ.le
      have hsum_le : (∑ j ∈ Finset.range r, γ ^ j * K_d : ℝ≥0) ≤
          ∑ j ∈ Finset.range m, γ ^ j * K_d :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hr_lt.le)
      have hγr_mul : (γ ^ r : ℝ≥0) * V x ≤ V x := by
        simpa using mul_le_mul_of_nonneg_right hγr (zero_le (a := V x))
      gcongr
      exact_mod_cast hγr_mul
    have hKr_fin : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ r) x ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) hKr_V
    -- Apply `weightedTV` bound by conditioning on `y ~ (K^r) x`.
    let W₁ : S → ℝ≥0 := fun y ↦ 1 + V y
    have hW₁ : Measurable W₁ := measurable_const.add hV
    have hKmq_fin : ∫⁻ y, (W₁ y : ℝ≥0∞) ∂(((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) ≠ ∞ := by
      have heq : (fun y ↦ (W₁ y : ℝ≥0∞)) = fun y ↦ 1 + (V y : ℝ≥0∞) := by funext y; simp [W₁]
      rw [heq, lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
        show (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) univ = 1 by
          rw [show (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) univ =
                ∫⁻ y, ((K ^ m) ^ q) y univ ∂(K ^ r) x from
            Measure.bind_apply MeasurableSet.univ ((K ^ m) ^ q).aemeasurable]; simp [measure_univ],
        one_mul, Measure.lintegral_bind ((K ^ m) ^ q).aemeasurable
          hV.coe_nnreal_ennreal.aemeasurable]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩
      refine ne_top_of_le_ne_top ?_ (lintegral_mono (Kernel.pow_lintegral_drift hV hDm q))
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.coe_nnreal_ennreal,
        MeasureTheory.lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hKr_fin, ENNReal.coe_ne_top⟩
    have hπW₁_fin : ∫⁻ y, (W₁ y : ℝ≥0∞) ∂π ≠ ∞ := by
      have heq : (fun y ↦ (W₁ y : ℝ≥0∞)) = fun y ↦ 1 + (V y : ℝ≥0∞) := by funext y; simp [W₁]
      rw [heq, lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ,
        one_mul]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hπ_V_fin⟩
    rw [hcomp_eq]
    have : IsProbabilityMeasure (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) :=
      ⟨by rw [show (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) univ =
                ∫⁻ y, ((K ^ m) ^ q) y univ ∂(K ^ r) x from
        Measure.bind_apply MeasurableSet.univ ((K ^ m) ^ q).aemeasurable]; simp [measure_univ]⟩
    obtain ⟨φ, hφ_meas, hφ_bound, hφ_eq⟩ := exists_weightedTV_achieving hW₁ hKmq_fin hπW₁_fin
    have hφ_int_Kmq : Integrable φ (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) :=
      ⟨hφ_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun z ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hφ_bound z)) hKmq_fin.lt_top⟩
    have hφ_int_π : Integrable φ π :=
      ⟨hφ_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun z ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hφ_bound z)) hπW₁_fin.lt_top⟩
    have hreal : (weightedTV W₁ (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) π).toReal ≤
        (C : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ q := by
      have hK_int : Integrable (fun y ↦ ∫ z, φ z ∂((K ^ m) ^ q : Kernel S S) y) ((K ^ r) x) :=
        hφ_int_Kmq.integral_comp (κ := Kernel.const Unit ((K ^ r) x)) (η := (K ^ m) ^ q) (a := ())
      have hconst_int : ∫ z, φ z ∂π = ∫ _y, (∫ z, φ z ∂π) ∂(K ^ r) x := by
        simp [measureReal_def, measure_univ]
      have hsub_eq : ∫ z, φ z ∂(((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) =
          ∫ y, ∫ z, φ z ∂((K ^ m) ^ q : Kernel S S) y ∂(K ^ r) x :=
        Kernel.integral_comp (κ := Kernel.const Unit ((K ^ r) x))
          (η := (K ^ m) ^ q) (a := ()) hφ_int_Kmq
      rw [← hφ_eq, hsub_eq, hconst_int, ← integral_sub hK_int (integrable_const _)]
      have hpt (y : S) : ∫ z, φ z ∂((K ^ m) ^ q) y - ∫ z, φ z ∂π ≤
          (C₀ : ℝ) * (1 + (V y : ℝ)) * (ρ : ℝ) ^ q := by
        refine (le_abs_self _).trans ?_
        have hVqy : ∫⁻ z, (V z : ℝ≥0∞) ∂((K ^ m) ^ q) y ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
            ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (Kernel.pow_lintegral_drift hV hDm q y)
        have hobs := observable_error_le_of_weightedTV hV hπ_V_fin hVqy
          (hrate_m y q) hφ_meas (M := 1) (fun z ↦ by simpa [W₁] using hφ_bound z)
        have hC0 : (C₀ : ℝ) =
            max 1 (β : ℝ) / min 1 (β : ℝ) * (2 + (β : ℝ) * ((Kdm : ℝ) / (1 - (γ ^ m : ℝ)))) := by
          dsimp only [C₀]
          rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_mul,
            NNReal.coe_div, NNReal.coe_sub hγm.le, NNReal.coe_one, NNReal.coe_max, NNReal.coe_min,
            NNReal.coe_one, NNReal.coe_pow]
        simpa [C₀, β, ρ, mul_one, hC0] using hobs
      have hV_int_r : Integrable (fun y ↦ (V y : ℝ)) ((K ^ r) x) :=
        integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable hKr_fin
      calc ∫ y, (∫ z, φ z ∂((K ^ m) ^ q) y - ∫ z, φ z ∂π) ∂(K ^ r) x
          ≤ ∫ y, (C₀ : ℝ) * (1 + (V y : ℝ)) * (ρ : ℝ) ^ q ∂(K ^ r) x :=
            integral_mono ((hφ_int_Kmq.integral_comp
              (κ := Kernel.const Unit ((K ^ r) x)) (η := (K ^ m) ^ q) (a := ())).sub
              (integrable_const _)) (((integrable_const 1).add hV_int_r).const_mul _ |>.mul_const _)
              hpt
        _ = (C₀ : ℝ) * (1 + ∫ y, (V y : ℝ) ∂(K ^ r) x) * (ρ : ℝ) ^ q := by
            rw [integral_mul_const, integral_const_mul,
              integral_add (integrable_const 1) hV_int_r, integral_const]
            simp [measureReal_def, measure_univ]
        _ ≤ (C₀ : ℝ) * (1 + ((V x : ℝ) + ↑(∑ j ∈ Finset.range m, γ ^ j * K_d))) * (ρ : ℝ) ^ q := by
            gcongr
            have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) hKr_V
            rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ (V y).coe_nonneg)
              (NNReal.continuous_coe.measurable.comp hV).aestronglyMeasurable]
            have hsum_real : ((V x : ℝ≥0∞) +
                ((∑ j ∈ Finset.range m, γ ^ j * K_d : ℝ≥0) : ℝ≥0∞)).toReal =
                (V x : ℝ) + ((∑ j ∈ Finset.range m, γ ^ j * K_d : ℝ≥0) : ℝ) := by
              rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
                ENNReal.coe_toReal, ENNReal.coe_toReal]
            rw [hsum_real] at h
            simpa [ENNReal.ofReal_coe_nnreal] using h
        _ ≤ (C : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ q := by
            have hpos : (0 : ℝ) ≤ (C₀ : ℝ) * (ρ : ℝ) ^ q := by positivity
            have hbound1 : 1 + ((V x : ℝ) + ↑(∑ j ∈ Finset.range m, γ ^ j * K_d)) ≤
                (A_r : ℝ) * (1 + (V x : ℝ)) := by
              have hs_nn : (0 : ℝ) ≤ ((∑ j ∈ Finset.range m, γ ^ j * K_d : ℝ≥0) : ℝ) :=
                NNReal.coe_nonneg _
              have hAr : (A_r : ℝ) = 1 + ((∑ j ∈ Finset.range m, γ ^ j * K_d : ℝ≥0) : ℝ) := by
                simp [A_r]
              rw [hAr]; nlinarith [(V x).coe_nonneg, hs_nn]
            have hC : (C : ℝ) = (C₀ : ℝ) * (A_r : ℝ) := by simp [C]
            rw [hC]
            calc (C₀ : ℝ) * (1 + ((V x : ℝ) + ↑(∑ j ∈ Finset.range m, γ ^ j * K_d))) * (ρ : ℝ) ^ q
                = ((C₀ : ℝ) * (ρ : ℝ) ^ q) *
                    (1 + ((V x : ℝ) + ↑(∑ j ∈ Finset.range m, γ ^ j * K_d))) := by ring
              _ ≤ ((C₀ : ℝ) * (ρ : ℝ) ^ q) * ((A_r : ℝ) * (1 + (V x : ℝ))) :=
                  mul_le_mul_of_nonneg_left hbound1 hpos
              _ = (C₀ : ℝ) * (A_r : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ q := by ring
    have hfin_lhs : weightedTV W₁ (((K ^ m) ^ q : Kernel S S) ∘ₘ (K ^ r) x) π ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hKmq_fin, hπW₁_fin⟩)
        (weightedTV_le_add_lintegral hW₁ _ _)
    rw [← ENNReal.ofReal_toReal hfin_lhs]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (V x).coe_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_pow ρ.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact ⟨π, C, ρ, hπ_prob, hπ_inv, hmRate_lt_one hγm hα hRm, hπ_V_best, hrate_all,
    fun x n ↦ (weightedTV_mono (fun y ↦ le_self_add) _ _).trans (hrate_all x n)⟩

/-- **Foster–Lyapunov `V`-uniform geometric ergodicity.** Direct bridge from the classical
measurable drift criterion `P V ≤ λ V + b 1_C` (`λ < 1`) with minorization `α • ν ≤ K^m x` on
`C ⊇ {x | V x ≤ R}` (`2 b < (1 - λ) R`, `m ≥ 1`, `0 < α ≤ 1`). -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "O((1 + V x) ρ^(n / m)) Foster–Lyapunov ergodicity")]
theorem foster_lyapunov_geometric_ergodicity {K : Kernel S S} [IsMarkovKernel K] [Nonempty S]
    {m : ℕ} (hm : 0 < m)
    {V : S → ℝ≥0} (hV : Measurable V) {C : Set S}
    {lam b R α : ℝ≥0} (hlam : lam < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * b < (1 - lam) * R) (hsub : {x | V x ≤ R} ⊆ C)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x ∈ C, (α : ℝ≥0∞) • ν ≤ (K ^ m) x)
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      lam * (V x : ℝ≥0∞) + C.indicator (fun _ ↦ (b : ℝ≥0∞)) x) :
    ∃ (π : Measure S) (C₀ ρ : ℝ≥0), IsProbabilityMeasure π ∧ K.Invariant π ∧
      ρ < 1 ∧ ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ ((b / (1 - lam) : ℝ≥0) : ℝ≥0∞) ∧
      (∀ (x : S) (n : ℕ),
        weightedTV (fun y ↦ 1 + V y) ((K ^ n) x) π ≤
          (C₀ : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ (n / m)) ∧
      (∀ (x : S) (n : ℕ),
        tvDist ((K ^ n) x) π ≤
          (C₀ : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) * (ρ : ℝ≥0∞) ^ (n / m)) :=
  harris_mstep_geometric_ergodicity hm hV hlam hα hα1 hR (fun x hx ↦ hmin x (hsub hx))
    (fun x ↦ (hD x).trans (add_le_add_right (Set.indicator_le_self' (fun _ _ ↦ zero_le) x) _))

end OptimizationDynamics.MarkovChain

