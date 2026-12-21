/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalTransport.ExtendedFreeEnergy
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.OptimalTransport.ExtendedJKO
import OptimizationDynamics.Dynamics.OptimalTransport.CoerciveJKO
import OptimizationDynamics.Transport.MultidimBrenier

/-!
# Free-energy JKO minimizers, discrete dissipation, and uniqueness (`23.13`)

Establishes the full extended Jordan–Kinderlehrer–Otto (JKO) variational scheme theory
(`[jordan1998]`, `[ambrosio2008]`) for the combined extended free-energy functional
`extendedFreeEnergy V W ref β μ = ∫⁻ V dμ + (1/2) ∬⁻ W d(μ × μ) + β * klDiv μ ref`:

- `free_energy_jko_step_exists` and `coercive_potential_jko_step_exists`: JKO minimizer existence
  on arbitrary Polish metric spaces `X` from any `P₂` input (including `F(μ) = ∞`) and one finite
  competitor `σ ∈ P₂` (for `β ∈ Ioo 0 ∞`, and also for `β = 0` with compact sublevel potential `V`).
- `freeEnergyJKOIterate` and `free_energy_jko_dissipation_sum`: iterated discrete JKO gradient flow
  and telescoping `tsum` dissipation `∑' k, (W₂(μ_{k+2}, μ_{k+1}))² ≤ 2 * τ * (F(μ₁)).toReal`.
- `free_energy_jko_unique_of_kl`: JKO minimizer uniqueness on arbitrary pseudometric Borel spaces
  for `W = 0, β ∈ Ioo 0 ∞` via linear mixtures and `kl_div_strict_convex`.
- `free_energy_jko_unique_euclidean`: JKO minimizer uniqueness on `EuclideanSpace ℝ (Fin d)` for
  `μ ≪ volume`, `β = 0`, and midpoint-convex `V`, `W` via Brenier–McCann generalized geodesics
  (`brenier_mccann_existence`) and the Euclidean parallelogram identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics

section ExistenceAndDissipation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace X]
  [SecondCountableTopology X]

/-- **Free-energy JKO step existence (`23.13`).**
Following `[jordan1998]`, on any Polish metric space `X`, for lower-semicontinuous `V : X → ℝ≥0∞`
and `W : X × X → ℝ≥0∞`, any reference probability `ref`, and `β ∈ Ioo 0 ∞`, the extended JKO
problem admits a finite-energy minimizer from any `P₂` input `μ` (including `F(μ) = ∞`) whenever a
finite-energy `P₂` competitor `σ` exists. -/
@[main_result, cite jordan1998 "Free-energy JKO step existence on Polish spaces"
  (relation := generalizes)]
theorem free_energy_jko_step_exists (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (μ σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞) :
    ∃ ν : Measure X,
      IsExtendedJKOStep o τ (extendedFreeEnergy V W (ref : Measure X) β)
        (μ.toProbabilityMeasure : Measure X) ν ∧
      extendedFreeEnergy V W (ref : Measure X) β ν < ∞ ∧
      extendedJKOObjective τ (extendedFreeEnergy V W (ref : Measure X) β)
        (μ.toProbabilityMeasure : Measure X) ν < ∞ := by
  obtain ⟨hLsc, hcomp, _⟩ := extended_free_energy_lsc_and_coercive hV hW ref hβ0 hβtop
  exact exists_finite_isExtendedJKOStep_of_compact_energy_sublevels o hLsc hcomp hτ μ σ hσ

omit [CompleteSpace X] in
/-- Compact sublevels of `V : X → ℝ≥0∞` yield weakly compact sublevels of `∫⁻ V dμ + β₀ * ...`
even when the entropic parameter is `β = 0` (`23.13`). -/
theorem isCompact_sublevel_of_compact_potential_sublevels
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    (hV_comp : ∀ C : ℝ≥0∞, C < ∞ → IsCompact {x : X | V x ≤ C})
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : Measure X) {M : ℝ≥0∞} (hM : M < ∞) :
    IsCompact {μ : ProbabilityMeasure X |
      extendedFreeEnergy V W ref 0 (μ : Measure X) ≤ M} := by
  let S : Set (ProbabilityMeasure X) :=
    {μ : ProbabilityMeasure X | extendedFreeEnergy V W ref 0 (μ : Measure X) ≤ M}
  have hLsc : LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
      extendedFreeEnergy V W ref 0 (μ : Measure X)) := by
    have h1 := lowerSemicontinuous_extendedPotentialEnergyENNReal hV
    have h2 := extended_interaction_energy_lower_semicontinuous hW
    have h_eq : (fun μ : ProbabilityMeasure X ↦
        extendedFreeEnergy V W ref 0 (μ : Measure X)) =
        fun μ : ProbabilityMeasure X ↦
          extendedPotentialEnergyENNReal V (μ : Measure X) +
          extendedInteractionEnergy W (μ : Measure X) := by
      funext μ
      simp [extendedFreeEnergy]
    rw [h_eq]
    exact h1.add h2
  have hclosed : IsClosed S := hLsc.isClosed_preimage M
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ∞
    · refine ⟨∅, isCompact_empty, fun _ _ ↦ by simp [hεtop]⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let m : ℝ := M.toReal + 1
    let C₀ : ℝ≥0∞ := ENNReal.ofReal (m / ε.toReal)
    have hC₀ : C₀ < ∞ := ENNReal.ofReal_lt_top
    have hC₀_pos : 0 < C₀ := ENNReal.ofReal_pos.mpr (by positivity)
    refine ⟨{x : X | V x ≤ C₀}, hV_comp C₀ hC₀, ?_⟩
    rintro _ ⟨μ, hμM, rfl⟩
    have hVμ : ∫⁻ x, V x ∂(μ : Measure X) ≤ M := by
      have hμ' : extendedFreeEnergy V W ref 0 (μ : Measure X) ≤ M := hμM
      simpa [extendedFreeEnergy, extendedPotentialEnergyENNReal] using
        (le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans hμ')
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (μ : Measure X)) hV.measurable.aemeasurable C₀
    have hset : {x : X | V x ≤ C₀}ᶜ = {x : X | C₀ < V x} := by ext x; simp
    rw [hset]
    have hsub : {x : X | C₀ < V x} ⊆ {x : X | C₀ ≤ V x} :=
      fun _ hx ↦ le_of_lt (show C₀ < V _ from hx)
    have h1 : C₀ * (μ : Measure X) {x : X | C₀ < V x} ≤ M :=
      (mul_le_mul_right (measure_mono hsub) C₀).trans (hmarkov.trans hVμ)
    calc (μ : Measure X) {x : X | C₀ < V x}
        ≤ M / C₀ := (ENNReal.le_div_iff_mul_le (Or.inl hC₀_pos.ne') (Or.inl hC₀.ne)).mpr
            (by rwa [mul_comm])
      _ ≤ ENNReal.ofReal M.toReal / ENNReal.ofReal (m / ε.toReal) := by
          rw [ENNReal.ofReal_toReal hM.ne]
      _ ≤ ENNReal.ofReal m / ENNReal.ofReal (m / ε.toReal) := by
          gcongr
          linarith
      _ = ENNReal.ofReal ε.toReal := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          have hm0 : (0 : ℝ) < m := by positivity
          rw [div_div_cancel₀ hm0.ne']
      _ = ε := ENNReal.ofReal_toReal hεtop
  have hc := isCompact_closure_of_isTightMeasureSet (S := S) htight
  rwa [hclosed.closure_eq] at hc

/-- **Zero-diffusion coercive-potential JKO step existence (`23.13`).**
Generalizes `[jordan1998]` to `β = 0` (`extendedFreeEnergy V W ref 0`) whenever `V` is lower
semicontinuous with compact sublevels `{x : X | V x ≤ C}` for `C < ∞`. -/
@[main_result, cite jordan1998 "Coercive potential-interaction JKO existence for beta = 0"
  (relation := generalizes)]
theorem coercive_potential_jko_step_exists (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    (hV_comp : ∀ C : ℝ≥0∞, C < ∞ → IsCompact {x : X | V x ≤ C})
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : Measure X) {τ : ℝ} (hτ : 0 < τ) (μ σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W ref 0 (σ.toProbabilityMeasure : Measure X) < ∞) :
    ∃ ν : Measure X,
      IsExtendedJKOStep o τ (extendedFreeEnergy V W ref 0)
        (μ.toProbabilityMeasure : Measure X) ν ∧
      extendedFreeEnergy V W ref 0 ν < ∞ ∧
      extendedJKOObjective τ (extendedFreeEnergy V W ref 0)
        (μ.toProbabilityMeasure : Measure X) ν < ∞ := by
  have hLsc : LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦
      extendedFreeEnergy V W ref 0 (μ : Measure X)) := by
    have h1 := lowerSemicontinuous_extendedPotentialEnergyENNReal hV
    have h2 := extended_interaction_energy_lower_semicontinuous hW
    have h_eq : (fun μ : ProbabilityMeasure X ↦
        extendedFreeEnergy V W ref 0 (μ : Measure X)) =
        fun μ : ProbabilityMeasure X ↦
          extendedPotentialEnergyENNReal V (μ : Measure X) +
          extendedInteractionEnergy W (μ : Measure X) := by
      funext μ; simp [extendedFreeEnergy]
    rw [h_eq]; exact h1.add h2
  exact exists_finite_isExtendedJKOStep_of_compact_energy_sublevels o hLsc
    (fun _ hM ↦ isCompact_sublevel_of_compact_potential_sublevels hV hV_comp hW ref hM)
    hτ μ σ hσ

/-- Euclidean Gibbs JKO step existence from any `P₂` initial distribution (even with infinite
initial free energy `F(μ) = ∞`), using `stdGaussian E` itself as the finite-energy competitor
whenever `∫⁻ V d(stdGaussian) < ∞` and `∬⁻ W d(stdGaussian × stdGaussian) < ∞` (`23.13`). -/
theorem euclidean_gibbs_jko_step_exists {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hW : LowerSemicontinuous W)
    {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞) {τ : ℝ} (hτ : 0 < τ)
    (hV_gauss : (∫⁻ x, V x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) < ∞)
    (hW_gauss : (∫⁻ p, W p ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))))) < ∞)
    (μ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ
        (euclideanGibbsFreeEnergy V W β) (μ.toProbabilityMeasure : Measure _) ν ∧
      euclideanGibbsFreeEnergy V W β ν < ∞ := by
  let E := EuclideanSpace ℝ (Fin d)
  let gRef : ProbabilityMeasure E := (stdGaussian E).toProbabilityMeasure
  have hg_mom : (∫⁻ x : E, edist x 0 ^ 2 ∂(gRef : Measure E)) < ∞ := by
    have h_eq : (fun x : E ↦ edist x 0 ^ 2) = fun x ↦ ENNReal.ofReal (dist x 0 ^ 2) := by
      ext x; rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
    have hint : Integrable (fun x : E ↦ dist x 0 ^ 2) (stdGaussian E) := by
      have hexp := integrable_exp_sq_stdGaussian d (α := 1 / 4) (by norm_num)
      refine (hexp.const_mul 4).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := Real.add_one_le_exp (dist x 0 ^ 2 / 4)
      have h2 : dist x 0 ^ 2 / 4 ≤ Real.exp (1 / 4 * dist x 0 ^ 2) := by
        calc dist x 0 ^ 2 / 4 ≤ dist x 0 ^ 2 / 4 + 1 := by linarith
          _ ≤ Real.exp (dist x 0 ^ 2 / 4) := h1
          _ = Real.exp (1 / 4 * dist x 0 ^ 2) := by ring_nf
      linarith
    rw [h_eq]
    change (∫⁻ x, ENNReal.ofReal (dist x 0 ^ 2) ∂(stdGaussian E)) < ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  let σ : WassersteinTwoProbability (0 : E) := ⟨gRef, hg_mom⟩
  have hσ : extendedFreeEnergy V W (gRef : Measure E) β
      (σ.toProbabilityMeasure : Measure E) < ∞ := by
    change extendedPotentialEnergyENNReal V (stdGaussian E) +
      extendedInteractionEnergy W (stdGaussian E) +
      β * klDiv (stdGaussian E) (stdGaussian E) < ∞
    rw [klDiv_self, mul_zero, add_zero]
    exact ENNReal.add_lt_top.mpr ⟨hV_gauss,
      ENNReal.mul_lt_top (by simp) hW_gauss⟩
  obtain ⟨ν, hstep, hfin, _⟩ := free_energy_jko_step_exists (0 : E) hV hW gRef hβ0 hβtop hτ μ σ hσ
  exact ⟨ν, hstep, hfin⟩

/-- Single extended free-energy JKO step operator selecting a finite-energy minimizer (`23.13`). -/
def freeEnergyJKONext (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞)
    (μ : WassersteinTwoProbability o) : WassersteinTwoProbability o :=
  let h := free_energy_jko_step_exists o hV hW ref hβ0 hβtop hτ μ σ hσ
  let ν := Classical.choose h
  let hν := Classical.choose_spec h
  ⟨⟨ν, hν.1.2.2.1.1⟩, hν.1.2.2.1.2⟩

private lemma freeEnergyJKONext_spec (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞)
    (μ : WassersteinTwoProbability o) :
    IsExtendedJKOStep o τ (extendedFreeEnergy V W (ref : Measure X) β)
      (μ.toProbabilityMeasure : Measure X)
      ((freeEnergyJKONext o hV hW ref hβ0 hβtop hτ σ hσ μ).toProbabilityMeasure : Measure X) ∧
    extendedFreeEnergy V W (ref : Measure X) β
      ((freeEnergyJKONext o hV hW ref hβ0 hβtop hτ σ hσ μ).toProbabilityMeasure : Measure X) < ∞ :=
  let hspec := Classical.choose_spec (free_energy_jko_step_exists o hV hW ref hβ0 hβtop hτ μ σ hσ)
  ⟨hspec.1, hspec.2.1⟩

/-- Iterated discrete extended free-energy JKO trajectory starting from `μ₀` (`23.13`). -/
def freeEnergyJKOIterate (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (μ₀ σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞) :
    ℕ → WassersteinTwoProbability o
  | 0 => μ₀
  | n + 1 => freeEnergyJKONext o hV hW ref hβ0 hβtop hτ σ hσ
      (freeEnergyJKOIterate o hV hW ref hβ0 hβtop hτ μ₀ σ hσ n)

/-- **Discrete free-energy JKO step dissipation and summable `W₂²` displacement (`23.13`).**
Following `[jordan1998]`, the sequence `μₙ := freeEnergyJKOIterate ... n` has finite energy
`F(μₙ) < ∞` for all `n ≥ 1` (even when `F(μ₀) = ∞`), satisfies step dissipation
`F(μ_{n+1}) + (1/(2τ)) W₂²(μ_{n+1}, μₙ) ≤ F(μₙ)`, and obeys the infinite-horizon dissipation sum
`∑' k, W₂²(μ_{k+2}, μ_{k+1}) ≤ 2 * τ * (F(μ₁)).toReal`. -/
@[main_result, cite jordan1998 "Discrete free-energy JKO step dissipation and tsum displacement"
  (relation := generalizes)]
theorem free_energy_jko_dissipation_sum (o : X)
    {V : X → ℝ≥0∞} (hV : LowerSemicontinuous V)
    {W : X × X → ℝ≥0∞} (hW : LowerSemicontinuous W)
    (ref : ProbabilityMeasure X) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} (hτ : 0 < τ) (μ₀ σ : WassersteinTwoProbability o)
    (hσ : extendedFreeEnergy V W (ref : Measure X) β (σ.toProbabilityMeasure : Measure X) < ∞) :
    let F := extendedFreeEnergy V W (ref : Measure X) β
    let seq := freeEnergyJKOIterate o hV hW ref hβ0 hβtop hτ μ₀ σ hσ
    (∀ n : ℕ, IsExtendedJKOStep o τ F
        ((seq n).toProbabilityMeasure : Measure X)
        ((seq (n + 1)).toProbabilityMeasure : Measure X)) ∧
    (∀ n : ℕ, F ((seq (n + 1)).toProbabilityMeasure : Measure X) < ∞) ∧
    (∀ n : ℕ, F ((seq (n + 1)).toProbabilityMeasure : Measure X) +
        ENNReal.ofReal (1 / (2 * τ)) *
          wassersteinTwoCost ((seq (n + 1)).toProbabilityMeasure : Measure X)
            ((seq n).toProbabilityMeasure : Measure X) ≤
        F ((seq n).toProbabilityMeasure : Measure X)) ∧
    Summable (fun k : ℕ ↦
      (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
        ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal) ∧
    (∑' k : ℕ,
      (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
        ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal) ≤
      2 * τ * (F ((seq 1).toProbabilityMeasure : Measure X)).toReal := by
  intro F seq
  have hstep : ∀ n : ℕ, IsExtendedJKOStep o τ F
      ((seq n).toProbabilityMeasure : Measure X)
      ((seq (n + 1)).toProbabilityMeasure : Measure X) := fun n ↦ by
    dsimp only [F, seq, freeEnergyJKOIterate]
    exact (freeEnergyJKONext_spec o hV hW ref hβ0 hβtop hτ σ hσ (seq n)).1
  have hfin : ∀ n : ℕ, F ((seq (n + 1)).toProbabilityMeasure : Measure X) < ∞ := fun n ↦ by
    dsimp only [F, seq, freeEnergyJKOIterate]
    exact (freeEnergyJKONext_spec o hV hW ref hβ0 hβtop hτ σ hσ (seq n)).2
  have hdiss : ∀ n : ℕ, F ((seq (n + 1)).toProbabilityMeasure : Measure X) +
      ENNReal.ofReal (1 / (2 * τ)) *
        wassersteinTwoCost ((seq (n + 1)).toProbabilityMeasure : Measure X)
          ((seq n).toProbabilityMeasure : Measure X) ≤
      F ((seq n).toProbabilityMeasure : Measure X) := fun n ↦
    (hstep n).energy_dissipation
  let w : ℕ → ℝ := fun k ↦
    (wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
      ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal
  let f : ℕ → ℝ := fun k ↦ (F ((seq (k + 1)).toProbabilityMeasure : Measure X)).toReal
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ ENNReal.toReal_nonneg
  have hf_nn : ∀ k, 0 ≤ f k := fun _ ↦ ENNReal.toReal_nonneg
  have hreal_step : ∀ k : ℕ, w k / (2 * τ) ≤ f k - f (k + 1) := by
    intro k
    have hk := hdiss (k + 1)
    have hfk : F ((seq (k + 1)).toProbabilityMeasure : Measure X) < ∞ := hfin k
    have hfk1 : F ((seq (k + 2)).toProbabilityMeasure : Measure X) < ∞ := hfin (k + 1)
    have hwk_lt : wassersteinTwoCost ((seq (k + 2)).toProbabilityMeasure : Measure X)
        ((seq (k + 1)).toProbabilityMeasure : Measure X) < ∞ :=
      wassersteinTwoCost_lt_top o (seq (k + 2)).finiteMoment (seq (k + 1)).finiteMoment
    have h_toReal := ENNReal.toReal_mono hfk.ne hk
    rw [ENNReal.toReal_add hfk1.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwk_lt).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h_toReal
    change f (k + 1) + (1 / (2 * τ)) * w k ≤ f k at h_toReal
    rw [one_div_mul_eq_div] at h_toReal
    linarith
  have hpartial : ∀ N : ℕ, (∑ k ∈ Finset.range N, w k) ≤ 2 * τ * f 0 := by
    intro N
    have hsum_div : (∑ k ∈ Finset.range N, w k / (2 * τ)) ≤ f 0 := by
      have h1 : (∑ k ∈ Finset.range N, w k / (2 * τ)) ≤
          ∑ k ∈ Finset.range N, (f k - f (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hreal_step k
      rw [Finset.sum_range_sub' f N] at h1
      linarith [hf_nn N]
    have hdiv : (∑ k ∈ Finset.range N, w k) / (2 * τ) ≤ f 0 := by
      simpa [Finset.sum_div] using hsum_div
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp hdiv).trans_eq (mul_comm _ _)
  have hsumm : Summable w := summable_of_sum_range_le hw_nn hpartial
  have htsum : (∑' k : ℕ, w k) ≤ 2 * τ * f 0 := hsumm.tsum_le_of_sum_range_le hpartial
  exact ⟨hstep, hfin, hdiss, hsumm, htsum⟩

end ExistenceAndDissipation

section Uniqueness

private lemma isCoupling_half_mix {X : Type*} [MeasurableSpace X]
    {π₁ π₂ : Measure (X × X)} {ν₁ ν₂ μ : Measure X}
    (h₁ : IsCoupling π₁ ν₁ μ) (h₂ : IsCoupling π₂ ν₂ μ) :
    let hhalf : ℝ≥0∞ := 1 / 2
    IsCoupling (hhalf • π₁ + hhalf • π₂) (hhalf • ν₁ + hhalf • ν₂) μ := by
  intro hhalf
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_fst hs]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Measure.map_apply measurable_fst hs, h₁.map_fst,
      ← Measure.map_apply measurable_fst hs, h₂.map_fst]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Measure.map_apply measurable_snd hs, h₁.map_snd,
      ← Measure.map_apply measurable_snd hs, h₂.map_snd, ← add_mul]
    have h12 : hhalf + hhalf = (1 : ℝ≥0∞) := by
      dsimp [hhalf]
      exact ENNReal.add_halves 1
    rw [h12, one_mul]

private lemma wassersteinTwoCost_half_mix {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (o : X)
    {ν₁ ν₂ μ : Measure X} (hν₁ : ν₁ ∈ secondMomentProbabilities o)
    (hν₂ : ν₂ ∈ secondMomentProbabilities o) (hμ : μ ∈ secondMomentProbabilities o) :
    let hhalf : ℝ≥0∞ := 1 / 2
    wassersteinTwoCost (hhalf • ν₁ + hhalf • ν₂) μ ≤
      hhalf * wassersteinTwoCost ν₁ μ + hhalf * wassersteinTwoCost ν₂ μ := by
  intro hhalf
  have : IsProbabilityMeasure ν₁ := hν₁.1
  have : IsProbabilityMeasure ν₂ := hν₂.1
  have : IsProbabilityMeasure μ := hμ.1
  have hw₁ : wassersteinTwoCost ν₁ μ < ∞ := wassersteinTwoCost_lt_top o hν₁.2 hμ.2
  have hw₂ : wassersteinTwoCost ν₂ μ < ∞ := wassersteinTwoCost_lt_top o hν₂.2 hμ.2
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt₁ : wassersteinTwoCost ν₁ μ < wassersteinTwoCost ν₁ μ + ε := by
    simpa using ENNReal.add_lt_add_left hw₁.ne (ENNReal.coe_pos.mpr hε)
  have hlt₂ : wassersteinTwoCost ν₂ μ < wassersteinTwoCost ν₂ μ + ε := by
    simpa using ENNReal.add_lt_add_left hw₂.ne (ENNReal.coe_pos.mpr hε)
  obtain ⟨π₁, hπ₁, hc₁⟩ := by
    simpa only [wassersteinTwoCost, iInf_lt_iff] using hlt₁
  obtain ⟨π₂, hπ₂, hc₂⟩ := by
    simpa only [wassersteinTwoCost, iInf_lt_iff] using hlt₂
  have hmix := isCoupling_half_mix hπ₁ hπ₂
  calc wassersteinTwoCost (hhalf • ν₁ + hhalf • ν₂) μ
      ≤ ∫⁻ p, edist p.1 p.2 ^ 2 ∂(hhalf • π₁ + hhalf • π₂) :=
        wassersteinTwoCost_le_lintegral hmix
    _ = hhalf * (∫⁻ p, edist p.1 p.2 ^ 2 ∂π₁) +
          hhalf * (∫⁻ p, edist p.1 p.2 ^ 2 ∂π₂) := by
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
        simp only [smul_eq_mul]
    _ ≤ hhalf * (wassersteinTwoCost ν₁ μ + ε) + hhalf * (wassersteinTwoCost ν₂ μ + ε) :=
        add_le_add (mul_le_mul_right hc₁.le _) (mul_le_mul_right hc₂.le _)
    _ = hhalf * wassersteinTwoCost ν₁ μ + hhalf * wassersteinTwoCost ν₂ μ +
          (hhalf + hhalf) * ε := by ring
    _ = hhalf * wassersteinTwoCost ν₁ μ + hhalf * wassersteinTwoCost ν₂ μ + ε := by
        have h12 : hhalf + hhalf = 1 := by dsimp [hhalf]; exact ENNReal.add_halves 1
        rw [h12, one_mul]

/-- **Free-energy JKO minimizer uniqueness via strict KL convexity (`23.13`).**
Following `[jordan1998]`, on any pseudometric Borel space `X` with `OpensMeasurableSpace X`,
for any `V : X → ℝ≥0∞`, any probability `ref`, and `β ∈ Ioo 0 ∞`, the extended JKO
minimizer of `extendedFreeEnergy V 0 ref β` from any `μ ∈ secondMomentProbabilities o` is unique
whenever at least one finite-energy `P₂` competitor exists. No convexity of `V` or Lebesgue absolute
continuity of `μ` is assumed. -/
@[main_result, cite jordan1998 "Unique JKO minimizer from strict linear-mixture KL convexity"
  (relation := generalizes)]
theorem free_energy_jko_unique_of_kl {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (o : X) (V : X → ℝ≥0∞)
    (ref : Measure X) [IsProbabilityMeasure ref] {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβtop : β ≠ ∞)
    {τ : ℝ} {μ ν₁ ν₂ : Measure X}
    (hfeas : ∃ ρ ∈ secondMomentProbabilities o,
      extendedFreeEnergy V (fun _ ↦ 0) ref β ρ < ∞)
    (h₁ : IsExtendedJKOStep o τ (extendedFreeEnergy V (fun _ ↦ 0) ref β) μ ν₁)
    (h₂ : IsExtendedJKOStep o τ (extendedFreeEnergy V (fun _ ↦ 0) ref β) μ ν₂) :
    ν₁ = ν₂ := by
  by_contra hne
  have hτ : 0 < τ := h₁.1
  let F := extendedFreeEnergy V (fun _ ↦ 0) ref β
  have : IsProbabilityMeasure μ := h₁.2.1.1
  have : IsProbabilityMeasure ν₁ := h₁.2.2.1.1
  have : IsProbabilityMeasure ν₂ := h₂.2.2.1.1
  obtain ⟨ρ, hρ, hρ_lt⟩ := hfeas
  have : IsProbabilityMeasure ρ := hρ.1
  have hobj_ρ : extendedJKOObjective τ F μ ρ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hρ_lt,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wassersteinTwoCost_lt_top o hρ.2 h₁.2.1.2)⟩
  have hobj₁ : extendedJKOObjective τ F μ ν₁ < ∞ := (h₁.2.2.2 hρ).trans_lt hobj_ρ
  have hobj₂ : extendedJKOObjective τ F μ ν₂ < ∞ := (h₂.2.2.2 hρ).trans_lt hobj_ρ
  have hF₁ : F ν₁ < ∞ := (le_add_of_nonneg_right zero_le).trans_lt hobj₁
  have hF₂ : F ν₂ < ∞ := (le_add_of_nonneg_right zero_le).trans_lt hobj₂
  have heq_obj : extendedJKOObjective τ F μ ν₁ = extendedJKOObjective τ F μ ν₂ :=
    le_antisymm (h₁.2.2.2 h₂.2.2.1) (h₂.2.2.2 h₁.2.2.1)
  have hF₁ : F ν₁ < ∞ := (le_add_of_nonneg_right zero_le).trans_lt hobj₁
  have hF₂ : F ν₂ < ∞ := (le_add_of_nonneg_right zero_le).trans_lt hobj₂
  have hkl₁ : klDiv ν₁ ref < ∞ := by
    have h1 : β * klDiv ν₁ ref < ∞ := (le_add_of_nonneg_left zero_le).trans_lt hF₁
    exact ENNReal.lt_top_of_mul_ne_top_right h1.ne hβ0
  have hkl₂ : klDiv ν₂ ref < ∞ := by
    have h1 : β * klDiv ν₂ ref < ∞ := (le_add_of_nonneg_left zero_le).trans_lt hF₂
    exact ENNReal.lt_top_of_mul_ne_top_right h1.ne hβ0
  let hhalf : ℝ≥0∞ := 1 / 2
  have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = hhalf := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]; simp [hhalf]
  have hhalf_eq1 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = hhalf := by norm_num [hhalf_eq]
  let νm : Measure X := hhalf • ν₁ + hhalf • ν₂
  have hνm_prob : IsProbabilityMeasure νm := ⟨by
    simp only [νm, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, hhalf]
    exact ENNReal.add_halves 1⟩
  have hνm_mom : (∫⁻ x, edist x o ^ 2 ∂νm) < ∞ := by
    dsimp only [νm]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp [hhalf]) h₁.2.2.1.2,
      ENNReal.mul_lt_top (by simp [hhalf]) h₂.2.2.1.2⟩
  have hνm_mem : νm ∈ secondMomentProbabilities o := ⟨hνm_prob, hνm_mom⟩
  have hV_eq : extendedPotentialEnergyENNReal V νm =
      hhalf * extendedPotentialEnergyENNReal V ν₁ +
        hhalf * extendedPotentialEnergyENNReal V ν₂ := by
    dsimp only [extendedPotentialEnergyENNReal, νm]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [smul_eq_mul]
  have hW_zero : ∀ σ, extendedInteractionEnergy (fun _ : X × X ↦ (0 : ℝ≥0∞)) σ = 0 := fun σ ↦ by
    simp [extendedInteractionEnergy]
  have hkl_lt :=
    kl_div_strict_convex ref hne hkl₁ hkl₂ (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hkl_lt
  rw [hhalf_eq1, hhalf_eq] at hkl_lt
  change klDiv νm ref < hhalf * klDiv ν₁ ref + hhalf * klDiv ν₂ ref at hkl_lt
  have hkl_lt_beta : β * klDiv νm ref <
      hhalf * (β * klDiv ν₁ ref) + hhalf * (β * klDiv ν₂ ref) := by
    have h_mul := ENNReal.mul_lt_mul_right hβ0 hβtop hkl_lt
    calc β * klDiv νm ref
        < β * (hhalf * klDiv ν₁ ref + hhalf * klDiv ν₂ ref) := h_mul
      _ = hhalf * (β * klDiv ν₁ ref) + hhalf * (β * klDiv ν₂ ref) := by ring
  have hw_le := wassersteinTwoCost_half_mix o h₁.2.2.1 h₂.2.2.1 h₁.2.1
  have h_fin_rhs : hhalf * extendedJKOObjective τ F μ ν₁ +
      hhalf * extendedJKOObjective τ F μ ν₂ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp [hhalf]) hobj₁,
      ENNReal.mul_lt_top (by simp [hhalf]) hobj₂⟩
  have h_obj_lt : extendedJKOObjective τ F μ νm <
      hhalf * extendedJKOObjective τ F μ ν₁ + hhalf * extendedJKOObjective τ F μ ν₂ := by
    dsimp only [extendedJKOObjective, F, extendedFreeEnergy]
    rw [hV_eq, hW_zero νm, hW_zero ν₁, hW_zero ν₂, add_zero, add_zero, add_zero]
    have h_sum_eq :
        hhalf * (extendedPotentialEnergyENNReal V ν₁ + β * klDiv ν₁ ref +
          ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
        hhalf * (extendedPotentialEnergyENNReal V ν₂ + β * klDiv ν₂ ref +
          ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) =
        (hhalf * extendedPotentialEnergyENNReal V ν₁ +
          hhalf * extendedPotentialEnergyENNReal V ν₂) +
        (hhalf * (β * klDiv ν₁ ref) + hhalf * (β * klDiv ν₂ ref)) +
        (hhalf * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
          hhalf * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ)) := by ring
    rw [h_sum_eq]
    have hV_lt : hhalf * extendedPotentialEnergyENNReal V ν₁ +
        hhalf * extendedPotentialEnergyENNReal V ν₂ < ∞ := by
      have h1 : extendedPotentialEnergyENNReal V ν₁ < ∞ :=
        (le_add_of_nonneg_right zero_le).trans_lt
          ((le_add_of_nonneg_right zero_le).trans_lt hF₁)
      have h2 : extendedPotentialEnergyENNReal V ν₂ < ∞ :=
        (le_add_of_nonneg_right zero_le).trans_lt
          ((le_add_of_nonneg_right zero_le).trans_lt hF₂)
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp [hhalf]) h1,
        ENNReal.mul_lt_top (by simp [hhalf]) h2⟩
    have h_klm_lt : β * klDiv νm ref < ∞ :=
      lt_of_lt_of_le hkl_lt_beta (le_of_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by simp [hhalf]) (ENNReal.mul_lt_top hβtop.lt_top hkl₁),
          ENNReal.mul_lt_top (by simp [hhalf]) (ENNReal.mul_lt_top hβtop.lt_top hkl₂)⟩))
    have hw_mul : ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ ≤
        hhalf * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
          hhalf * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) := by
      calc ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ
          ≤ ENNReal.ofReal (1 / (2 * τ)) *
              (hhalf * wassersteinTwoCost ν₁ μ + hhalf * wassersteinTwoCost ν₂ μ) :=
            mul_le_mul_right hw_le _
        _ = hhalf * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
              hhalf * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) := by ring
    have hw_m_fin : ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ ≠ ∞ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wassersteinTwoCost_lt_top o hνm_mom h₁.2.1.2)).ne
    exact ENNReal.add_lt_add_of_lt_of_le hw_m_fin
      (ENNReal.add_lt_add_of_le_of_lt hV_lt.ne le_rfl hkl_lt_beta) hw_mul
  have hmin := h₁.2.2.2 hνm_mem
  have hrhs_eq : hhalf * extendedJKOObjective τ F μ ν₁ +
      hhalf * extendedJKOObjective τ F μ ν₂ = extendedJKOObjective τ F μ ν₁ := by
    rw [← heq_obj, ← add_mul]
    have h12 : hhalf + hhalf = 1 := by dsimp [hhalf]; exact ENNReal.add_halves 1
    rw [h12, one_mul]
  rw [hrhs_eq] at h_obj_lt
  exact not_lt_of_ge hmin h_obj_lt

private lemma euclidean_midpoint_parallelogram {d : ℕ}
    (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    dist ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) x ^ 2 + (1 / 4 : ℝ) * dist y₁ y₂ ^ 2 =
      (1 / 2 : ℝ) * dist y₁ x ^ 2 + (1 / 2 : ℝ) * dist y₂ x ^ 2 := by
  let u := y₁ - x
  let v := y₂ - x
  have hu_mid : ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) - x = (1 / 2 : ℝ) • (u + v) := by
    dsimp only [u, v]
    ext i
    simp [smul_eq_mul]
    ring
  have huv : y₁ - y₂ = u - v := by dsimp only [u, v]; abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hu_mid, huv,
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow,
    norm_add_sq_real u v, norm_sub_sq_real u v]
  ring

private lemma edist_midpoint_parallelogram {d : ℕ}
    (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    edist ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) x ^ 2 +
        ENNReal.ofReal (1 / 4) * edist y₁ y₂ ^ 2 =
      (1 / 2 : ℝ≥0∞) * edist y₁ x ^ 2 + (1 / 2 : ℝ≥0∞) * edist y₂ x ^ 2 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow dist_nonneg,
    ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow dist_nonneg,
    ← hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    euclidean_midpoint_parallelogram x y₁ y₂]

/-- **Euclidean JKO minimizer uniqueness via Brenier–McCann generalized geodesics (`23.13`).**
Following `[ambrosio2008]`, on `E := EuclideanSpace ℝ (Fin d)`, if `μ ≪ volume` is a finite
second-moment probability measure, `V : E → ℝ≥0∞` and `W : E × E → ℝ≥0∞` are measurable and
midpoint-convex, and at least one finite-energy `P₂` competitor exists, then the extended JKO
minimizer of `extendedFreeEnergy V W ref 0` from `μ` is unique. -/
@[main_result, cite ambrosio2008 "Unique JKO minimizer via generalized W2 geodesics"
  (relation := generalizes)]
theorem free_energy_jko_unique_euclidean {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hV_m : Measurable V)
    (hV_conv : ∀ x y : EuclideanSpace ℝ (Fin d),
      V ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ≥0∞) * V x + (1 / 2 : ℝ≥0∞) * V y)
    {W : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hW_m : Measurable W)
    (hW_conv : ∀ p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      W ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ≤ (1 / 2 : ℝ≥0∞) * W p + (1 / 2 : ℝ≥0∞) * W q)
    (ref : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} {μ ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_ac : μ ≪ volume)
    (hfeas : ∃ ρ ∈ secondMomentProbabilities (0 : EuclideanSpace ℝ (Fin d)),
      extendedFreeEnergy V W ref 0 ρ < ∞)
    (h₁ : IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ
      (extendedFreeEnergy V W ref 0) μ ν₁)
    (h₂ : IsExtendedJKOStep (0 : EuclideanSpace ℝ (Fin d)) τ
      (extendedFreeEnergy V W ref 0) μ ν₂) :
    ν₁ = ν₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  by_contra hne
  have hτ : 0 < τ := h₁.1
  let F := extendedFreeEnergy V W ref 0
  have : IsProbabilityMeasure μ := h₁.2.1.1
  have : IsProbabilityMeasure ν₁ := h₁.2.2.1.1
  have : IsProbabilityMeasure ν₂ := h₂.2.2.1.1
  obtain ⟨ρ, hρ, hρ_lt⟩ := hfeas
  have : IsProbabilityMeasure ρ := hρ.1
  have hobj_ρ : extendedJKOObjective τ F μ ρ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hρ_lt,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wassersteinTwoCost_lt_top 0 hρ.2 h₁.2.1.2)⟩
  have hobj₁ : extendedJKOObjective τ F μ ν₁ < ∞ := (h₁.2.2.2 hρ).trans_lt hobj_ρ
  have hobj₂ : extendedJKOObjective τ F μ ν₂ < ∞ := (h₂.2.2.2 hρ).trans_lt hobj_ρ
  have hF₁ : F ν₁ < ∞ := (le_add_of_nonneg_right zero_le).trans_lt hobj₁
  have hF₂ : F ν₂ < ∞ := (le_add_of_nonneg_right zero_le).trans_lt hobj₂
  have heq_obj : extendedJKOObjective τ F μ ν₁ = extendedJKOObjective τ F μ ν₂ :=
    le_antisymm (h₁.2.2.2 h₂.2.2.1) (h₂.2.2.2 h₁.2.2.1)
  obtain ⟨_, φ₁, _, _, _, _, hT₁_m, hpush₁, hex₁, hall₁, _⟩ :=
    brenier_mccann_existence h₁.2.1 h₁.2.2.1 hμ_ac
  obtain ⟨_, φ₂, _, _, _, _, hT₂_m, hpush₂, hex₂, hall₂, _⟩ :=
    brenier_mccann_existence h₁.2.1 h₂.2.2.1 hμ_ac
  let T₁ := gradient φ₁
  let T₂ := gradient φ₂
  change Measurable T₁ at hT₁_m
  change Measurable T₂ at hT₂_m
  change μ.map T₁ = ν₁ at hpush₁
  change μ.map T₂ = ν₂ at hpush₂
  have hcost₁ : (∫⁻ x, edist (T₁ x) x ^ 2 ∂μ) = wassersteinTwoCost ν₁ μ := by
    obtain ⟨π₁, ⟨hπ₁_c, hπ₁_opt⟩, _⟩ := hex₁
    have h_eq := (hall₁ π₁ hπ₁_c hπ₁_opt).2
    rw [h_eq] at hπ₁_opt
    have hmap := lintegral_map (μ := μ) (f := fun p : E × E ↦ edist p.1 p.2 ^ 2) (by fun_prop)
      (by fun_prop : Measurable fun x : E ↦ (x, T₁ x))
    rw [wassersteinTwoCost_comm ν₁ μ, ← hπ₁_opt, hmap]
    exact lintegral_congr fun x ↦ by dsimp only; rw [edist_comm]
  have hcost₂ : (∫⁻ x, edist (T₂ x) x ^ 2 ∂μ) = wassersteinTwoCost ν₂ μ := by
    obtain ⟨π₂, ⟨hπ₂_c, hπ₂_opt⟩, _⟩ := hex₂
    have h_eq := (hall₂ π₂ hπ₂_c hπ₂_opt).2
    rw [h_eq] at hπ₂_opt
    have hmap := lintegral_map (μ := μ) (f := fun p : E × E ↦ edist p.1 p.2 ^ 2) (by fun_prop)
      (by fun_prop : Measurable fun x : E ↦ (x, T₂ x))
    rw [wassersteinTwoCost_comm ν₂ μ, ← hπ₂_opt, hmap]
    exact lintegral_congr fun x ↦ by dsimp only; rw [edist_comm]
  let Tm : E → E := fun x ↦ (1 / 2 : ℝ) • T₁ x + (1 / 2 : ℝ) • T₂ x
  have hTm_m : Measurable Tm :=
    (hT₁_m.const_smul (1 / 2 : ℝ)).add (hT₂_m.const_smul (1 / 2 : ℝ))
  let νm : Measure E := μ.map Tm
  have hνm_prob : IsProbabilityMeasure νm :=
    ⟨by rw [Measure.map_apply hTm_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hνm_mom : (∫⁻ z : E, edist z 0 ^ 2 ∂νm) < ∞ := by
    rw [show νm = μ.map Tm from rfl, lintegral_map (by fun_prop) hTm_m]
    have h_le : (fun x : E ↦ edist (Tm x) 0 ^ 2) ≤
        fun x ↦ (1 / 2 : ℝ≥0∞) * edist (T₁ x) 0 ^ 2 + (1 / 2 : ℝ≥0∞) * edist (T₂ x) 0 ^ 2 := by
      intro x
      have hp := edist_midpoint_parallelogram (0 : E) (T₁ x) (T₂ x)
      exact le_of_le_of_eq le_self_add hp
    calc (∫⁻ x, edist (Tm x) 0 ^ 2 ∂μ)
        ≤ ∫⁻ x, ((1 / 2 : ℝ≥0∞) * edist (T₁ x) 0 ^ 2 +
            (1 / 2 : ℝ≥0∞) * edist (T₂ x) 0 ^ 2) ∂μ := lintegral_mono h_le
      _ = (1 / 2 : ℝ≥0∞) * (∫⁻ x, edist (T₁ x) 0 ^ 2 ∂μ) +
            (1 / 2 : ℝ≥0∞) * (∫⁻ x, edist (T₂ x) 0 ^ 2 ∂μ) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
      _ = (1 / 2 : ℝ≥0∞) * (∫⁻ z, edist z 0 ^ 2 ∂ν₁) +
            (1 / 2 : ℝ≥0∞) * (∫⁻ z, edist z 0 ^ 2 ∂ν₂) := by
          rw [← hpush₁, ← hpush₂, lintegral_map (by fun_prop) hT₁_m,
            lintegral_map (by fun_prop) hT₂_m]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h₁.2.2.1.2,
          ENNReal.mul_lt_top (by simp) h₂.2.2.1.2⟩
  have hνm_mem : νm ∈ secondMomentProbabilities (0 : E) := ⟨hνm_prob, hνm_mom⟩
  have hV_le : extendedPotentialEnergyENNReal V νm ≤
      (1 / 2 : ℝ≥0∞) * extendedPotentialEnergyENNReal V ν₁ +
        (1 / 2 : ℝ≥0∞) * extendedPotentialEnergyENNReal V ν₂ := by
    dsimp only [extendedPotentialEnergyENNReal, νm]
    have hc₁ := lintegral_const_mul (1 / 2 : ℝ≥0∞) (hV_m.comp hT₁_m) (μ := μ)
    have hc₂ := lintegral_const_mul (1 / 2 : ℝ≥0∞) (hV_m.comp hT₂_m) (μ := μ)
    dsimp only [Function.comp_def] at hc₁ hc₂
    have hadd := lintegral_add_left (f := fun x ↦ (1 / 2 : ℝ≥0∞) * V (T₁ x))
      (measurable_const.mul (hV_m.comp hT₁_m)) (fun x ↦ (1 / 2 : ℝ≥0∞) * V (T₂ x)) (μ := μ)
    rw [lintegral_map hV_m hTm_m, ← hpush₁, ← hpush₂, lintegral_map hV_m hT₁_m,
      lintegral_map hV_m hT₂_m, ← hc₁, ← hc₂, ← hadd]
    exact lintegral_mono fun x ↦ hV_conv (T₁ x) (T₂ x)
  have hW_le : extendedInteractionEnergy W νm ≤
      (1 / 2 : ℝ≥0∞) * extendedInteractionEnergy W ν₁ +
        (1 / 2 : ℝ≥0∞) * extendedInteractionEnergy W ν₂ := by
    dsimp only [extendedInteractionEnergy]
    have h_prod : ∀ {S : E → E} (hS : Measurable S),
        (μ.map S).prod (μ.map S) = (μ.prod μ).map (Prod.map S S) := fun hS ↦
      Measure.map_prod_map μ μ hS hS
    rw [show νm = μ.map Tm from rfl, h_prod hTm_m, ← hpush₁, h_prod hT₁_m, ← hpush₂, h_prod hT₂_m,
      lintegral_map hW_m (hTm_m.prodMap hTm_m),
      lintegral_map hW_m (hT₁_m.prodMap hT₁_m),
      lintegral_map hW_m (hT₂_m.prodMap hT₂_m)]
    have h_in : (∫⁻ q : E × E, W (Prod.map Tm Tm q) ∂(μ.prod μ)) ≤
        (1 / 2 : ℝ≥0∞) * (∫⁻ q : E × E, W (Prod.map T₁ T₁ q) ∂(μ.prod μ)) +
          (1 / 2 : ℝ≥0∞) * (∫⁻ q : E × E, W (Prod.map T₂ T₂ q) ∂(μ.prod μ)) := by
      have hc₁ := lintegral_const_mul (1 / 2 : ℝ≥0∞) (hW_m.comp (hT₁_m.prodMap hT₁_m))
        (μ := μ.prod μ)
      have hc₂ := lintegral_const_mul (1 / 2 : ℝ≥0∞) (hW_m.comp (hT₂_m.prodMap hT₂_m))
        (μ := μ.prod μ)
      dsimp only [Function.comp_def] at hc₁ hc₂
      have hadd := lintegral_add_left (f := fun q ↦ (1 / 2 : ℝ≥0∞) * W (Prod.map T₁ T₁ q))
        (measurable_const.mul (hW_m.comp (hT₁_m.prodMap hT₁_m)))
        (fun q ↦ (1 / 2 : ℝ≥0∞) * W (Prod.map T₂ T₂ q)) (μ := μ.prod μ)
      rw [← hc₁, ← hc₂, ← hadd]
      refine lintegral_mono fun q ↦ ?_
      change W (Tm q.1, Tm q.2) ≤
        (1 / 2 : ℝ≥0∞) * W (T₁ q.1, T₁ q.2) + (1 / 2 : ℝ≥0∞) * W (T₂ q.1, T₂ q.2)
      have h_eq : (Tm q.1, Tm q.2) =
          (1 / 2 : ℝ) • (T₁ q.1, T₁ q.2) + (1 / 2 : ℝ) • (T₂ q.1, T₂ q.2) := rfl
      rw [h_eq]
      exact hW_conv _ _
    calc (1 / 2 : ℝ≥0∞) * (∫⁻ q, W (Prod.map Tm Tm q) ∂(μ.prod μ))
        ≤ (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (∫⁻ q, W (Prod.map T₁ T₁ q) ∂(μ.prod μ)) +
            (1 / 2 : ℝ≥0∞) * (∫⁻ q, W (Prod.map T₂ T₂ q) ∂(μ.prod μ))) :=
          mul_le_mul_right h_in _
      _ = (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (∫⁻ q, W (Prod.map T₁ T₁ q) ∂(μ.prod μ))) +
            (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (∫⁻ q, W (Prod.map T₂ T₂ q) ∂(μ.prod μ))) := by
          ring
  have hdiff_pos : 0 < ∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ := by
    by_contra h0
    push Not at h0
    have hz : (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ) = 0 := le_antisymm h0 zero_le
    rw [lintegral_eq_zero_iff (by fun_prop)] at hz
    have hae : T₁ =ᵐ[μ] T₂ := by
      filter_upwards [hz] with x hx
      rw [Pi.zero_apply, pow_eq_zero_iff (by norm_num), edist_eq_zero] at hx
      exact hx
    exact hne (by rw [← hpush₁, ← hpush₂]; exact Measure.map_congr hae)
  have hgap_pos : 0 < ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (1 / 4) *
      (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ) :=
    ENNReal.mul_pos (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hdiff_pos.ne'
  have hπm_c : IsCoupling (μ.map (fun x ↦ (Tm x, x))) νm μ := by
    constructor
    · rw [Measure.map_map measurable_fst (by fun_prop : Measurable fun x : E ↦ (Tm x, x))]; rfl
    · rw [Measure.map_map measurable_snd (by fun_prop : Measurable fun x : E ↦ (Tm x, x))]
      exact Measure.map_id
  have hw_para : ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ +
      ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (1 / 4) *
        (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ) ≤
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
        (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) := by
    have h1 := wassersteinTwoCost_le_lintegral hπm_c
    have hmap_m := lintegral_map (μ := μ) (f := fun p : E × E ↦ edist p.1 p.2 ^ 2) (by fun_prop)
      (by fun_prop : Measurable fun x : E ↦ (Tm x, x))
    rw [hmap_m] at h1
    have hc_gap := lintegral_const_mul (ENNReal.ofReal (1 / 4))
      (f := fun x ↦ edist (T₁ x) (T₂ x) ^ 2) (by fun_prop) (μ := μ)
    have hc_w1 := lintegral_const_mul (1 / 2 : ℝ≥0∞)
      (f := fun x ↦ edist (T₁ x) x ^ 2) (by fun_prop) (μ := μ)
    have hc_w2 := lintegral_const_mul (1 / 2 : ℝ≥0∞)
      (f := fun x ↦ edist (T₂ x) x ^ 2) (by fun_prop) (μ := μ)
    have h2 : (∫⁻ x, edist (Tm x) x ^ 2 ∂μ) +
        ENNReal.ofReal (1 / 4) * (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ) =
        (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ μ + (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ μ := by
      rw [← hc_gap, ← hcost₁, ← hcost₂, ← hc_w1, ← hc_w2,
        ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
      exact lintegral_congr fun x ↦ edist_midpoint_parallelogram x (T₁ x) (T₂ x)
    calc ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ +
          ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (1 / 4) *
            (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ)
        ≤ ENNReal.ofReal (1 / (2 * τ)) * (∫⁻ x, edist (Tm x) x ^ 2 ∂μ) +
            ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (1 / 4) *
              (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ) :=
          add_le_add (mul_le_mul_right h1 _) le_rfl
      _ = ENNReal.ofReal (1 / (2 * τ)) * ((∫⁻ x, edist (Tm x) x ^ 2 ∂μ) +
            ENNReal.ofReal (1 / 4) * (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ)) := by ring
      _ = ENNReal.ofReal (1 / (2 * τ)) * ((1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₁ μ +
            (1 / 2 : ℝ≥0∞) * wassersteinTwoCost ν₂ μ) := by rw [h2]
      _ = (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
            (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) := by ring
  have hw_lt : ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ <
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
        (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) := by
    have h_ne : ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ ≠ ∞ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wassersteinTwoCost_lt_top 0 hνm_mom h₁.2.1.2)).ne
    have h_lt_add : ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ <
        ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost νm μ +
          ENNReal.ofReal (1 / (2 * τ)) * ENNReal.ofReal (1 / 4) *
            (∫⁻ x, edist (T₁ x) (T₂ x) ^ 2 ∂μ) := by
      simpa using ENNReal.add_lt_add_left h_ne hgap_pos
    exact h_lt_add.trans_le hw_para
  · have h_sum : (1 / 2 : ℝ≥0∞) * extendedJKOObjective τ F μ ν₁ +
        (1 / 2 : ℝ≥0∞) * extendedJKOObjective τ F μ ν₂ = extendedJKOObjective τ F μ ν₁ := by
      rw [← heq_obj, ← add_mul, ENNReal.add_halves 1, one_mul]
    have hV_fin : (1 / 2 : ℝ≥0∞) * extendedPotentialEnergyENNReal V ν₁ +
        (1 / 2 : ℝ≥0∞) * extendedPotentialEnergyENNReal V ν₂ < ∞ := by
      have h1 : extendedPotentialEnergyENNReal V ν₁ < ∞ :=
        (le_add_of_nonneg_right zero_le).trans_lt
          ((le_add_of_nonneg_right zero_le).trans_lt hF₁)
      have h2 : extendedPotentialEnergyENNReal V ν₂ < ∞ :=
        (le_add_of_nonneg_right zero_le).trans_lt
          ((le_add_of_nonneg_right zero_le).trans_lt hF₂)
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h1,
        ENNReal.mul_lt_top (by simp) h2⟩
    have hW_fin : (1 / 2 : ℝ≥0∞) * extendedInteractionEnergy W ν₁ +
        (1 / 2 : ℝ≥0∞) * extendedInteractionEnergy W ν₂ < ∞ := by
      simp only [F, extendedFreeEnergy, zero_mul, add_zero] at hF₁ hF₂
      have h1 : extendedInteractionEnergy W ν₁ < ∞ :=
        (le_add_of_nonneg_left zero_le).trans_lt hF₁
      have h2 : extendedInteractionEnergy W ν₂ < ∞ :=
        (le_add_of_nonneg_left zero_le).trans_lt hF₂
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h1,
        ENNReal.mul_lt_top (by simp) h2⟩
    have h_obj_lt : extendedJKOObjective τ F μ νm < extendedJKOObjective τ F μ ν₁ := by
      rw [← h_sum]
      dsimp only [extendedJKOObjective, F, extendedFreeEnergy]
      simp only [zero_mul, add_zero]
      have h_rhs_eq :
          (1 / 2 : ℝ≥0∞) * (extendedPotentialEnergyENNReal V ν₁ + extendedInteractionEnergy W ν₁ +
            ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
          (1 / 2 : ℝ≥0∞) * (extendedPotentialEnergyENNReal V ν₂ + extendedInteractionEnergy W ν₂ +
            ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ) =
          ((1 / 2 : ℝ≥0∞) * extendedPotentialEnergyENNReal V ν₁ +
            (1 / 2 : ℝ≥0∞) * extendedPotentialEnergyENNReal V ν₂) +
          ((1 / 2 : ℝ≥0∞) * extendedInteractionEnergy W ν₁ +
            (1 / 2 : ℝ≥0∞) * extendedInteractionEnergy W ν₂) +
          ((1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₁ μ) +
            (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * τ)) * wassersteinTwoCost ν₂ μ)) := by ring
      rw [h_rhs_eq]
      have hlhs_fin : extendedPotentialEnergyENNReal V νm + extendedInteractionEnergy W νm < ∞ :=
        (add_le_add hV_le hW_le).trans_lt (ENNReal.add_lt_top.mpr ⟨hV_fin, hW_fin⟩)
      exact ENNReal.add_lt_add_of_le_of_lt hlhs_fin.ne (add_le_add hV_le hW_le) hw_lt
    exact not_lt_of_ge (h₁.2.2.2 hνm_mem) h_obj_lt

end Uniqueness

end OptimizationDynamics
