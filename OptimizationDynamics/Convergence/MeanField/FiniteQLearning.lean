/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FiniteQLearning
public import OptimizationDynamics.Convergence.StochasticApproximation.Gradient
import OptimizationDynamics.Probability.RobbinsSiegmund
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.StochasticApproximation.RobbinsMonro

/-!
# Convergence of deterministic and stochastic mean-field Q-learning

We prove last-iterate convergence rates for both deterministic and stochastic mean-field
Q-learning toward the constructed entropy-regularized mean-field equilibrium
`(QStar, piStar, mStar)`:

1. **Deterministic mean-field soft Q-iteration (`mfQIteration`)**: geometric `qⁿ` convergence in the
   supremum norm for Q-values, statewise `ℓ₁` convergence of the induced softmax policy, and
   supremum-norm convergence of the induced discounted population whenever
   `q = γ + 2 γ L_c / (τ (1 - γ)²) < 1`.
2. **Stochastic mean-field Q-learning (`stochasticMFQ`)**: almost-sure convergence of
   `Q_{n+1} = (1 - α_n) Q_n + α_n (T_MF Q_n + ξ_n)` under standard Robbins–Monro step sizes and
   ONLY the supremum-norm contraction `q < 1`, proved via residual-noise splitting (`Δ_n + W_n`)
   combining `robbinsMonro_almost_sure_convergence` with a contraction-relaxation lemma. This also
   yields almost-sure convergence of the softmax policies and induced populations.
3. **Nonasymptotic `L²` rate**: under the `ℓ₂`-contraction condition `√|S×A| * q < 1` and
   inverse-linear steps `robbinsMonroStrongStep κ`, `robbinsMonro_mean_square_rate` gives an
   explicit `O(1 / (n + 1))` expected squared error rate.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.FiniteMeanFieldGame

section ContractionRelaxation

private lemma tendsto_zero_of_contraction_relaxation {d β e : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n ≤ 1)
    (hβs : ¬ Summable β) (he : Tendsto e atTop (𝓝 0))
    (hrec : ∀ n, d (n + 1) ≤ (1 - β n) * d n + β n * e n) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he (ε / 2) (half_pos hε)
  have he_le (k : ℕ) : e (N + k) ≤ ε / 2 := by
    have h := hN (N + k) (Nat.le_add_right N k)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  let u (k : ℕ) : ℝ := max (d (N + k) - ε / 2) 0
  have hu_nonneg (k : ℕ) : 0 ≤ u k := le_max_right _ _
  have hu_step (k : ℕ) : u (k + 1) + β (N + k) * u k ≤ u k := by
    have h1β : 0 ≤ 1 - β (N + k) := sub_nonneg.mpr (hβ1 (N + k))
    have hmul1 : (1 - β (N + k)) * (d (N + k) - ε / 2) ≤ (1 - β (N + k)) * u k :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) h1β
    have hmul2 : β (N + k) * (e (N + k) - ε / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hβ0 (N + k)) (sub_nonpos.mpr (he_le k))
    have hd_step : d (N + (k + 1)) - ε / 2 ≤ (1 - β (N + k)) * u k := by
      calc
        d (N + (k + 1)) - ε / 2 = d ((N + k) + 1) - ε / 2 := by rw [Nat.add_assoc]
        _ ≤ ((1 - β (N + k)) * d (N + k) + β (N + k) * e (N + k)) - ε / 2 :=
          sub_le_sub_right (hrec (N + k)) _
        _ = (1 - β (N + k)) * (d (N + k) - ε / 2) + β (N + k) * (e (N + k) - ε / 2) := by
          ring
        _ ≤ (1 - β (N + k)) * u k + 0 := add_le_add hmul1 hmul2
        _ = (1 - β (N + k)) * u k := add_zero _
    have hu_le : u (k + 1) ≤ (1 - β (N + k)) * u k :=
      max_le hd_step (mul_nonneg h1β (hu_nonneg k))
    linarith
  obtain ⟨⟨l, hl⟩, hsum⟩ := tendsto_and_summable_of_le_add_sub
    (C := fun _ : ℕ ↦ (0 : ℝ)) hu_nonneg (fun k ↦ mul_nonneg (hβ0 (N + k)) (hu_nonneg k))
    (fun k ↦ by simpa only [sub_self, add_zero] using hu_step k) tendsto_const_nhds
  have hβN_nsum : ¬ Summable (fun k ↦ β (N + k)) := by
    intro hs
    exact hβs ((summable_nat_add_iff N).mp (by simpa only [Nat.add_comm] using hs))
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_not_summable_of_summable_mul hu_nonneg (fun k ↦ hβ0 (N + k)) hβN_nsum hl hsum
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu0 (ε / 2) (half_pos hε)
  refine ⟨N + K, fun n hn ↦ ?_⟩
  have hk_le : K ≤ n - N := Nat.le_sub_of_add_le' hn
  have huk := hK (n - N) hk_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg (n - N))] at huk
  have hd_sub : d n - ε / 2 < ε / 2 := by
    have h1 : d (N + (n - N)) - ε / 2 ≤ u (n - N) := le_max_left _ _
    rw [Nat.add_sub_of_le (Nat.le_of_add_right_le hn)] at h1
    exact h1.trans_lt huk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd n)]
  linarith

end ContractionRelaxation

section Deterministic

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (G : FiniteMeanFieldGame S A)

/-- Deterministic mean-field soft Q-iteration `Q_{n+1} = T_MF Q_n`. -/
noncomputable def mfQIteration (μ : S → ℝ) (τ : ℝ) (Q₀ : (s : S) → A s → ℝ) (n : ℕ) :
    (s : S) → A s → ℝ :=
  (G.mfSoftBellman μ τ)^[n] Q₀

/-- **Deterministic mean-field Q-iteration last-iterate convergence (`20.15`).**
Under the soft-Bellman contraction condition `q = γ + 2 γ L_c / (τ (1 - γ)²) < 1`,
`mfQIteration G μ τ Q₀ n` converges to the unique regularized MFE `QStar`. -/
@[main_result, folklore,
  convergence (problem := regularized) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "geometric with factor γ + 2 γ L_c / (τ (1 - γ)²)")]
theorem mfQIteration_last_iterate_convergence {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) (Q₀ : (s : S) → A s → ℝ) :
    Tendsto (G.mfQIteration μ τ Q₀) atTop
      (𝓝 (G.regMFEQ hμ hτ hLc hcoup hq)) :=
  (G.mfSoftBellman_contracting hμ hτ hLc hcoup hq).tendsto_iterate_fixedPoint Q₀

/-- **Deterministic mean-field Q-iteration geometric rate (`20.15`).**
The supremum-norm Q-error contracts by `(G.mfSoftContractionModulus τ Lc) ^ n`. -/
@[folklore,
  convergence (problem := regularized) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "q^n times initial Q-error")]
theorem mfQIteration_error_le {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) (Q₀ : (s : S) → A s → ℝ) (n : ℕ) :
    ‖G.mfQIteration μ τ Q₀ n - G.regMFEQ hμ hτ hLc hcoup hq‖ ≤
      G.mfSoftContractionModulus τ Lc ^ n * ‖Q₀ - G.regMFEQ hμ hτ hLc hcoup hq‖ := by
  let QStar := G.regMFEQ hμ hτ hLc hcoup hq
  induction n with
  | zero => simp [mfQIteration]
  | succ n ih =>
    calc
      ‖G.mfQIteration μ τ Q₀ (n + 1) - QStar‖ ≤
          G.mfSoftContractionModulus τ Lc * ‖G.mfQIteration μ τ Q₀ n - QStar‖ := by
        have hfix : G.mfSoftBellman μ τ QStar = QStar :=
          G.regMFE_Q_fixed hμ hτ hLc hcoup hq
        rw [mfQIteration, Function.iterate_succ_apply']
        conv_lhs => rw [← hfix]
        exact G.norm_mfSoftBellman_sub_le hμ hτ hLc hcoup _ QStar
      _ ≤ G.mfSoftContractionModulus τ Lc *
            (G.mfSoftContractionModulus τ Lc ^ n * ‖Q₀ - QStar‖) :=
        mul_le_mul_of_nonneg_left ih (G.mfSoftContractionModulus_nonneg hτ hLc)
      _ = G.mfSoftContractionModulus τ Lc ^ (n + 1) * ‖Q₀ - QStar‖ := by
        rw [pow_succ']
        ring

/-- Statewise `ℓ₁` policy error of deterministic mean-field Q-iteration decays geometrically. -/
@[folklore,
  convergence (problem := regularized) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "(2 / τ) * q^n times initial Q-error")]
theorem mfQIteration_policy_l1_error_le {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) (Q₀ : (s : S) → A s → ℝ)
    (n : ℕ) (s : S) :
    ∑ a, |(softmaxPolicy τ (G.mfQIteration μ τ Q₀ n) s).1 a -
        (G.regMFEPolicy hμ hτ hLc hcoup hq s).1 a| ≤
      (2 / τ) * (G.mfSoftContractionModulus τ Lc ^ n *
        ‖Q₀ - G.regMFEQ hμ hτ hLc hcoup hq‖) := by
  refine (softmaxPolicy_l1_sub_le hτ _ _ s).trans ?_
  exact mul_le_mul_of_nonneg_left (G.mfQIteration_error_le hμ hτ hLc hcoup hq Q₀ n)
    (by positivity)

/-- Induced population error of deterministic mean-field Q-iteration decays geometrically. -/
@[folklore,
  convergence (problem := regularized) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "(2 γ / (τ (1 - γ)²)) * q^n times initial Q-error")]
theorem mfQIteration_population_error_le {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) (Q₀ : (s : S) → A s → ℝ) (n : ℕ) :
    ‖G.inducedPopulation μ τ (G.mfQIteration μ τ Q₀ n) -
        G.regMFEPopulation hμ hτ hLc hcoup hq‖ ≤
      (2 * (G.base.discount : ℝ) / (τ * (1 - (G.base.discount : ℝ)) ^ 2)) *
        (G.mfSoftContractionModulus τ Lc ^ n * ‖Q₀ - G.regMFEQ hμ hτ hLc hcoup hq‖) := by
  refine (G.norm_inducedPopulation_sub_le hμ hτ _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (G.mfQIteration_error_le hμ hτ hLc hcoup hq Q₀ n) ?_
  have h1 : 0 ≤ (G.base.discount : ℝ) := G.base.discount.coe_nonneg
  positivity

end Deterministic

section Stochastic

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)]

/-- Stochastic mean-field Q-learning recursion with step sizes `α` and Bellman noise `ξ`:
`Q_{n+1}(s, a) = (1 - α_n) Q_n(s, a) + α_n (mfSoftBellman G μ τ Q_n s a + ξ_n s a)`. -/
noncomputable def stochasticMFQ {Ω : Type*} (G : FiniteMeanFieldGame S A)
    (μ : S → ℝ) (τ : ℝ) (α : ℕ → ℝ)
    (ξ : ℕ → Ω → ((s : S) → A s → ℝ))
    (Q₀ : Ω → ((s : S) → A s → ℝ)) (n : ℕ) (ω : Ω) : (s : S) → A s → ℝ :=
  Nat.rec (Q₀ ω)
    (fun k prev s a ↦
      (1 - α k) * prev s a + α k * (G.mfSoftBellman μ τ prev s a + ξ k ω s a))
    n

/-- **Almost-sure convergence of stochastic mean-field Q-learning (`20.15`).**
Under Robbins–Monro step sizes `0 ≤ α_n ≤ 1`, `∑ α_n = ∞`, `∑ α_n² < ∞`, conditionally centered
square-integrable Bellman noise with bounded conditional second moment
`μ[‖ξ_n‖² | ℱ_n] ≤ A₀`, and ONLY the supremum-norm soft-Bellman contraction
`q = γ + 2 γ L_c / (τ (1 - γ)²) < 1`, the stochastic Q-learning iterates, softmax policies,
and induced populations converge almost surely to `(QStar, piStar, mStar)`. -/
@[main_result, folklore,
  convergence (problem := regularized) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "almost sure convergence under sup-norm contraction q < 1")]
theorem stochasticMFQ_almost_sure_convergence {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μP : Measure Ω} [IsFiniteMeasure μP] {ℱ : Filtration ℕ m0}
    (G : FiniteMeanFieldGame S A) {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1)
    {α : ℕ → ℝ} (hα0 : ∀ n, 0 ≤ α n) (hα1 : ∀ n, α n ≤ 1)
    (hαs : ¬ Summable α) (hα2 : Summable fun n ↦ α n ^ 2)
    {ξ : ℕ → Ω → ((s : S) → A s → ℝ)} (hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ : ∀ n, MemLp (ξ n) 2 μP) (hmean : ∀ n, μP[ξ n | ℱ n] =ᵐ[μP] 0)
    {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hvar : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun _ ↦ A0)
    (Q₀ : Ω → ((s : S) → A s → ℝ)) :
    let QStar := G.regMFEQ hμ hτ hLc hcoup hq
    let piStar := G.regMFEPolicy hμ hτ hLc hcoup hq
    let mStar := G.regMFEPopulation hμ hτ hLc hcoup hq
    ∀ᵐ ω ∂μP,
      Tendsto (fun n ↦ stochasticMFQ G μ τ α ξ Q₀ n ω) atTop (𝓝 QStar) ∧
      (∀ s, Tendsto (fun n ↦ ∑ a,
        |(softmaxPolicy τ (stochasticMFQ G μ τ α ξ Q₀ n ω) s).1 a - (piStar s).1 a|)
        atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ G.inducedPopulation μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω))
        atTop (𝓝 mStar) := by
  intro QStar piStar mStar
  let L : ((s : S) → A s → ℝ) →L[ℝ] EuclideanSpace ℝ (Σ s : S, A s) := toQEuclCLM
  let negL_ξ : ℕ → Ω → EuclideanSpace ℝ (Σ s : S, A s) := fun n ω ↦ -(L (ξ n ω))
  let W : ℕ → Ω → EuclideanSpace ℝ (Σ s : S, A s) :=
    Nat.rec (fun _ ↦ 0) (fun n prev ω ↦ prev ω - α n • (prev ω + negL_ξ n ω))
  have hW_adapt : StronglyAdapted ℱ W := by
    intro n
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      have hprev : StronglyMeasurable[ℱ (n + 1)] (W n) := ih.mono (ℱ.mono (Nat.le_succ n))
      have hneg : StronglyMeasurable[ℱ (n + 1)] (negL_ξ n) :=
        (L.continuous.comp_stronglyMeasurable (hξ_meas n)).neg
      exact hprev.sub ((hprev.add hneg).const_smul (α n))
  have hnegL_memLp (n : ℕ) : MemLp (negL_ξ n) 2 μP :=
    (L.comp_memLp' (hξ n)).neg
  have hnegL_mean (n : ℕ) : μP[negL_ξ n | ℱ n] =ᵐ[μP] 0 := by
    have h1 := (L.comp_condExp_comm (m := ℱ n) ((hξ n).integrable (by norm_num))).symm
    have h2 : (fun ω ↦ L (μP[ξ n | ℱ n] ω)) =ᵐ[μP] 0 := by
      filter_upwards [hmean n] with ω hω
      simp [hω]
    have hneg_ce := condExp_neg (μ := μP) (fun ω ↦ L (ξ n ω)) (ℱ n)
    filter_upwards [hneg_ce, h1, h2] with ω h3 h4 h5
    change μP[negL_ξ n | ℱ n] ω = 0
    have heq : (negL_ξ n) = - (fun ω ↦ L (ξ n ω)) := rfl
    rw [heq]
    have h4' : μP[fun ω ↦ L (ξ n ω) | ℱ n] ω = L (μP[ξ n | ℱ n] ω) := h4
    have h5' : L (μP[ξ n | ℱ n] ω) = 0 := h5
    rw [h3]
    change -(μP[fun ω ↦ L (ξ n ω) | ℱ n] ω) = 0
    rw [h4', h5', neg_zero]
  let cCard : ℝ := (Fintype.card (Σ s : S, A s) : ℝ)
  have hcCard : 0 ≤ cCard := Nat.cast_nonneg _
  have hnegL_var (n : ℕ) :
      μP[fun ω ↦ ‖negL_ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun ω ↦ cCard * A0 + 0 * ‖W n ω - 0‖ ^ 2 := by
    have hpt (ω : Ω) : ‖negL_ξ n ω‖ ^ 2 ≤ cCard * ‖ξ n ω‖ ^ 2 := by
      have hL : negL_ξ n ω = -toQEuclFun (ξ n ω) := rfl
      rw [hL, norm_neg]
      exact norm_toQEuclFun_sq_le (ξ n ω)
    have hint1 : Integrable (fun ω ↦ ‖negL_ξ n ω‖ ^ 2) μP := (hnegL_memLp n).norm.integrable_sq
    have hint2 : Integrable (fun ω ↦ cCard * ‖ξ n ω‖ ^ 2) μP :=
      ((hξ n).norm.integrable_sq).const_mul cCard
    have hce_mono := condExp_mono hint1 hint2 (ae_of_all _ hpt) (m := ℱ n)
    have hce_mul := condExp_smul (μ := μP) cCard (fun ω ↦ ‖ξ n ω‖ ^ 2) (ℱ n)
    have hvar_mul :
        μP[fun ω ↦ cCard * ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun _ ↦ cCard * A0 := by
      filter_upwards [hce_mul, hvar n] with ω hm hv
      have hm' : μP[fun ω ↦ cCard * ‖ξ n ω‖ ^ 2 | ℱ n] ω =
          cCard * μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ω := hm
      rw [hm']
      exact mul_le_mul_of_nonneg_left hv hcCard
    filter_upwards [hce_mono, hvar_mul] with ω h1 h2
    simpa only [zero_mul, add_zero] using h1.trans h2
  have hW_ae : ∀ᵐ ω ∂μP, Tendsto (fun n ↦ W n ω) atTop (𝓝 (0 : EuclideanSpace ℝ (Σ s : S, A s))) :=
    robbinsMonro_almost_sure_convergence (g := id) (xStar := 0) (κ := 1) (L := 1)
      (A := cCard * A0) (B := 0) zero_lt_one
      (fun v ↦ by simp only [sub_zero, id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl])
      (fun v ↦ by simp only [id_eq, sub_zero, one_mul, le_refl])
      hα0 hαs hα2 hW_adapt (memLp_const 0)
      (fun _ _ ↦ rfl) hnegL_memLp hnegL_mean (mul_nonneg hcCard hA0) le_rfl hnegL_var
  filter_upwards [hW_ae] with ω hWω
  let q : ℝ := G.mfSoftContractionModulus τ Lc
  have hq0 : 0 ≤ q := G.mfSoftContractionModulus_nonneg hτ hLc
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  let Δ : ℕ → ((s : S) → A s → ℝ) := fun n ↦
    (stochasticMFQ G μ τ α ξ Q₀ n ω - QStar) - ofQEuclFun (W n ω)
  have hΔ_rec (n : ℕ) :
      Δ (n + 1) = (1 - α n) • Δ n +
        α n • (G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) -
          G.mfSoftBellman μ τ QStar) := by
    funext s a
    have hfix : G.mfSoftBellman μ τ QStar s a = QStar s a :=
      congrFun (congrFun (G.regMFE_Q_fixed hμ hτ hLc hcoup hq) s) a
    have hWn1 : ofQEuclFun (W (n + 1) ω) s a =
        (1 - α n) * ofQEuclFun (W n ω) s a + α n * ξ n ω s a := by
      change (W n ω - α n • (W n ω + negL_ξ n ω)) ⟨s, a⟩ =
        (1 - α n) * (W n ω ⟨s, a⟩) + α n * ξ n ω s a
      have hneg_val : negL_ξ n ω ⟨s, a⟩ = -(ξ n ω s a) := rfl
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      rw [hneg_val]
      ring
    have hQstep : stochasticMFQ G μ τ α ξ Q₀ (n + 1) ω s a =
        (1 - α n) * stochasticMFQ G μ τ α ξ Q₀ n ω s a +
          α n * (G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) s a + ξ n ω s a) := rfl
    simp only [Δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hQstep, hWn1]
    have hfix' : QStar s a = G.mfSoftBellman μ τ QStar s a := hfix.symm
    rw [hfix']
    ring
  have hd_rec (n : ℕ) :
      ‖Δ (n + 1)‖ ≤ (1 - (1 - q) * α n) * ‖Δ n‖ +
        ((1 - q) * α n) * ((q / (1 - q)) * ‖W n ω‖) := by
    have hT_le :
        ‖G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) - G.mfSoftBellman μ τ QStar‖ ≤
          q * (‖Δ n‖ + ‖W n ω‖) := by
      calc
        ‖G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) - G.mfSoftBellman μ τ QStar‖ ≤
            q * ‖stochasticMFQ G μ τ α ξ Q₀ n ω - QStar‖ :=
          G.norm_mfSoftBellman_sub_le hμ hτ hLc hcoup _ QStar
        _ = q * ‖Δ n + ofQEuclFun (W n ω)‖ := by
          congr 2
          ext s a
          simp [Δ]
        _ ≤ q * (‖Δ n‖ + ‖ofQEuclFun (W n ω)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hq0
        _ ≤ q * (‖Δ n‖ + ‖W n ω‖) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_ofQEuclFun_le (W n ω))) hq0
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα1 n)
    calc
      ‖Δ (n + 1)‖ =
          ‖(1 - α n) • Δ n +
            α n • (G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) -
              G.mfSoftBellman μ τ QStar)‖ := by
        rw [hΔ_rec n]
      _ ≤ ‖(1 - α n) • Δ n‖ +
            ‖α n • (G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) -
              G.mfSoftBellman μ τ QStar)‖ :=
        norm_add_le _ _
      _ = (1 - α n) * ‖Δ n‖ +
            α n * ‖G.mfSoftBellman μ τ (stochasticMFQ G μ τ α ξ Q₀ n ω) -
              G.mfSoftBellman μ τ QStar‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1α, norm_smul, Real.norm_of_nonneg (hα0 n)]
      _ ≤ (1 - α n) * ‖Δ n‖ + α n * (q * (‖Δ n‖ + ‖W n ω‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hT_le (hα0 n))
      _ = (1 - (1 - q) * α n) * ‖Δ n‖ + ((1 - q) * α n) * ((q / (1 - q)) * ‖W n ω‖) := by
        have hne : 1 - q ≠ 0 := h1q.ne'
        field_simp
        ring
  have hβ0 (n : ℕ) : 0 ≤ (1 - q) * α n := mul_nonneg h1q.le (hα0 n)
  have hβ1 (n : ℕ) : (1 - q) * α n ≤ 1 := by
    have h1q_le1 : 1 - q ≤ 1 := by linarith
    nlinarith [hα0 n, hα1 n, h1q_le1]
  have hβs : ¬ Summable (fun n ↦ (1 - q) * α n) := by
    intro hs
    exact hαs ((hs.mul_left (1 - q)⁻¹).congr fun n ↦ by
      have hne : 1 - q ≠ 0 := h1q.ne'
      field_simp)
  have heW : Tendsto (fun n ↦ (q / (1 - q)) * ‖W n ω‖) atTop (𝓝 0) := by
    have hn : Tendsto (fun n ↦ ‖W n ω‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hWω
    simpa only [mul_zero] using hn.const_mul (q / (1 - q))
  have hΔ_tendsto : Tendsto (fun n ↦ ‖Δ n‖) atTop (𝓝 0) :=
    tendsto_zero_of_contraction_relaxation (fun _ ↦ norm_nonneg _) hβ0 hβ1 hβs heW hd_rec
  have hQ_norm_tendsto :
      Tendsto (fun n ↦ ‖stochasticMFQ G μ τ α ξ Q₀ n ω - QStar‖) atTop (𝓝 0) := by
    have hW_norm : Tendsto (fun n ↦ ‖W n ω‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hWω
    have hsum_lim : Tendsto (fun n ↦ ‖Δ n‖ + ‖W n ω‖) atTop (𝓝 0) := by
      simpa only [add_zero] using hΔ_tendsto.add hW_norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hrew : stochasticMFQ G μ τ α ξ Q₀ n ω - QStar = Δ n + ofQEuclFun (W n ω) := by
      ext s a; simp [Δ]
    rw [hrew]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_ofQEuclFun_le (W n ω)))
  have hQ_tendsto : Tendsto (fun n ↦ stochasticMFQ G μ τ α ξ Q₀ n ω) atTop (𝓝 QStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hQ_norm_tendsto
  refine ⟨hQ_tendsto, fun s ↦ ?_, ?_⟩
  · have hlin : Tendsto (fun n ↦ (2 / τ) * ‖stochasticMFQ G μ τ α ξ Q₀ n ω - QStar‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hQ_norm_tendsto.const_mul (2 / τ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlin
      (fun n ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun n ↦ softmaxPolicy_l1_sub_le hτ _ QStar s)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlin : Tendsto (fun n ↦
        (2 * (G.base.discount : ℝ) / (τ * (1 - (G.base.discount : ℝ)) ^ 2)) *
          ‖stochasticMFQ G μ τ α ξ Q₀ n ω - QStar‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        hQ_norm_tendsto.const_mul
          (2 * (G.base.discount : ℝ) / (τ * (1 - (G.base.discount : ℝ)) ^ 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlin
      (fun _ ↦ norm_nonneg _)
      (fun n ↦ G.norm_inducedPopulation_sub_le hμ hτ _ QStar)

/-- **Expected `O(1 / (n + 1))` squared error rate for stochastic mean-field Q-learning (`20.15`).**
Under the `ℓ₂`-contraction condition `q₂ := √|S×A| * q < 1` and inverse-linear step sizes
`α_n = ((1 - q₂) * (n + 2))⁻¹`, `robbinsMonro_mean_square_rate` yields an explicit `C / (n + 1)`
bound on the expected squared Q-error against `QStar`. -/
@[main_result, folklore,
  convergence (problem := regularized) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "last iterate: expected squared Q-error ≤ C / (n + 1)")]
theorem stochasticMFQ_mean_square_rate {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP] {ℱ : Filtration ℕ m0}
    (G : FiniteMeanFieldGame S A) {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq2 : Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
      G.mfSoftContractionModulus τ Lc < 1)
    {ξ : ℕ → Ω → ((s : S) → A s → ℝ)}
    {Q₀ : (s : S) → A s → ℝ} {C B : ℝ}
    (hq : G.mfSoftContractionModulus τ Lc < 1 := by
      have hcard : (1 : ℝ) ≤ Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) := by
        obtain ⟨s₀⟩ := (by
          by_contra h
          have hempty : IsEmpty S := not_nonempty_iff.mp h
          have h0 := hμ.2
          simp [Finset.univ_eq_empty] at h0 : Nonempty S)
        obtain ⟨a₀⟩ := (inferInstance : Nonempty (A s₀))
        have hpos : (1 : ℝ) ≤ Fintype.card (Σ s : S, A s) := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨⟨s₀, a₀⟩⟩
        exact Real.one_le_sqrt.mpr hpos
      nlinarith [G.mfSoftContractionModulus_nonneg hτ hLc])
    (hC : ‖toQEuclFun (Q₀ - G.regMFEQ hμ hτ hLc hcoup hq)‖ ^ 2 ≤ C)
    (hB : B ≤ (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
      G.mfSoftContractionModulus τ Lc) ^ 2 * C)
    (hξ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ_int : ∀ n, Integrable (ξ n) μP)
    (hmean : ∀ n, μP[ξ n | ℱ n] =ᵐ[μP] 0)
    (hx : ∀ n, MemLp (fun ω ↦ toQEuclFun
      (stochasticMFQ G μ τ
        (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
          G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω)) 2 μP)
    (hpair : ∀ n, Integrable (fun ω ↦
      ⟪-(toQEuclFun (ξ n ω)),
        toQEuclFun (stochasticMFQ G μ τ
          (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
            G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω) -
          toQEuclFun (G.regMFEQ hμ hτ hLc hcoup hq)⟫_ℝ) μP)
    (hmom : ∀ n, Integrable (fun ω ↦
      ‖toQEuclFun (stochasticMFQ G μ τ
        (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
          G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω -
        G.mfSoftBellman μ τ (stochasticMFQ G μ τ
          (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
            G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω) - ξ n ω)‖ ^ 2) μP)
    (hbound : ∀ n, (∫ ω,
      ‖toQEuclFun (stochasticMFQ G μ τ
        (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
          G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω -
        G.mfSoftBellman μ τ (stochasticMFQ G μ τ
          (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
            G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω) - ξ n ω)‖ ^ 2 ∂μP) ≤ B)
    (n : ℕ) :
    (∫ ω, ‖stochasticMFQ G μ τ
        (robbinsMonroStrongStep (1 - Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
          G.mfSoftContractionModulus τ Lc)) ξ (fun _ ↦ Q₀) n ω -
        G.regMFEQ hμ hτ hLc hcoup hq‖ ^ 2 ∂μP) ≤ C / ((n : ℝ) + 1) := by
  let q₂ : ℝ := Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) * G.mfSoftContractionModulus τ Lc
  let κ : ℝ := 1 - q₂
  have hκ : 0 < κ := sub_pos.mpr hq2
  let η := robbinsMonroStrongStep κ
  let QStar := G.regMFEQ hμ hτ hLc hcoup hq
  let p : EuclideanSpace ℝ (Σ s : S, A s) := toQEuclFun QStar
  let F : EuclideanSpace ℝ (Σ s : S, A s) → EuclideanSpace ℝ (Σ s : S, A s) :=
    fun v ↦ v - toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v))
  let ζ : ℕ → Ω → EuclideanSpace ℝ (Σ s : S, A s) := fun k ω ↦ -(toQEuclFun (ξ k ω))
  let y := robbinsMonro F η ζ (fun _ ↦ toQEuclFun Q₀)
  have hy_eq (k : ℕ) (ω : Ω) :
      y k ω = toQEuclFun (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      ext ⟨s, a⟩
      change y k ω ⟨s, a⟩ - η k * ((F (y k ω)) ⟨s, a⟩ + ζ k ω ⟨s, a⟩) =
        (1 - η k) * stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω s a +
          η k * (G.mfSoftBellman μ τ (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) s a + ξ k ω s a)
      rw [ih]
      have hF : F (toQEuclFun (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω)) ⟨s, a⟩ =
          stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω s a -
            G.mfSoftBellman μ τ (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) s a := rfl
      have hζ : ζ k ω ⟨s, a⟩ = -(ξ k ω s a) := rfl
      have hQ : toQEuclFun (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) ⟨s, a⟩ =
          stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω s a := rfl
      rw [hQ, hF, hζ]
      ring
  have hF_coercive (v : EuclideanSpace ℝ (Σ s : S, A s)) :
      κ * ‖v - p‖ ^ 2 ≤ ⟪F v, v - p⟫_ℝ := by
    have hT_lip : ‖toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p‖ ≤ q₂ * ‖v - p‖ := by
      have hfix : G.mfSoftBellman μ τ QStar = QStar := G.regMFE_Q_fixed hμ hτ hLc hcoup hq
      have hsub : toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p =
          toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v) - G.mfSoftBellman μ τ QStar) := by
        ext ⟨s, a⟩
        change G.mfSoftBellman μ τ (ofQEuclFun v) s a - QStar s a =
          G.mfSoftBellman μ τ (ofQEuclFun v) s a - G.mfSoftBellman μ τ QStar s a
        rw [hfix]
      have h1 : ‖toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p‖ ≤
          Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
            ‖G.mfSoftBellman μ τ (ofQEuclFun v) - G.mfSoftBellman μ τ QStar‖ := by
        rw [hsub]
        have hsq : ‖toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v) -
              G.mfSoftBellman μ τ QStar)‖ ^ 2 ≤
            (Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
              ‖G.mfSoftBellman μ τ (ofQEuclFun v) - G.mfSoftBellman μ τ QStar‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact norm_toQEuclFun_sq_le _
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have h2 := G.norm_mfSoftBellman_sub_le hμ hτ hLc hcoup (ofQEuclFun v) QStar
      have h3 : ‖ofQEuclFun v - QStar‖ ≤ ‖v - p‖ := by
        have hrew : ofQEuclFun v - QStar = ofQEuclFun (v - p) := rfl
        rw [hrew]
        exact norm_ofQEuclFun_le (v - p)
      calc
        ‖toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p‖ ≤
            Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
              (G.mfSoftContractionModulus τ Lc * ‖ofQEuclFun v - QStar‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt (Fintype.card (Σ s : S, A s) : ℝ) *
              (G.mfSoftContractionModulus τ Lc * ‖v - p‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (G.mfSoftContractionModulus_nonneg hτ hLc))
            (Real.sqrt_nonneg _)
        _ = q₂ * ‖v - p‖ := by ring
    have hcs : ⟪toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p, v - p⟫_ℝ ≤
        q₂ * ‖v - p‖ ^ 2 := by
      calc
        ⟪toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p, v - p⟫_ℝ ≤
            ‖toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p‖ * ‖v - p‖ :=
          real_inner_le_norm _ _
        _ ≤ (q₂ * ‖v - p‖) * ‖v - p‖ := mul_le_mul_of_nonneg_right hT_lip (norm_nonneg _)
        _ = q₂ * ‖v - p‖ ^ 2 := by ring
    have hinner : ⟪F v, v - p⟫_ℝ =
        ‖v - p‖ ^ 2 - ⟪toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p, v - p⟫_ℝ := by
      have hF_split : F v = (v - p) - (toQEuclFun (G.mfSoftBellman μ τ (ofQEuclFun v)) - p) := by
        ext ⟨s, a⟩
        simp [F]
      rw [hF_split, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hinner]
    dsimp [κ]
    linarith
  let L : ((s : S) → A s → ℝ) →L[ℝ] EuclideanSpace ℝ (Σ s : S, A s) := toQEuclCLM
  have hy_adapt : StronglyAdapted ℱ y := by
    intro k
    induction k with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have hF_cont : Continuous F := by
        have h1 : Continuous (fun v : EuclideanSpace ℝ (Σ s : S, A s) ↦
            G.mfSoftBellman μ τ (ofQEuclFun v)) := by
          refine continuous_iff_continuousAt.mpr fun v ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
          let q := G.mfSoftContractionModulus τ Lc
          have hq_nonneg : 0 ≤ q := G.mfSoftContractionModulus_nonneg hτ hLc
          refine ⟨ε / (q + 1), by positivity, fun u hu ↦ ?_⟩
          have hnorm := G.norm_mfSoftBellman_sub_le hμ hτ hLc hcoup (ofQEuclFun u) (ofQEuclFun v)
          have hdiff : ofQEuclFun u - ofQEuclFun v = ofQEuclFun (u - v) := rfl
          rw [dist_eq_norm]
          rw [hdiff] at hnorm
          calc
            ‖G.mfSoftBellman μ τ (ofQEuclFun u) - G.mfSoftBellman μ τ (ofQEuclFun v)‖ ≤
                q * ‖ofQEuclFun (u - v)‖ := hnorm
            _ ≤ q * ‖u - v‖ := mul_le_mul_of_nonneg_left (norm_ofQEuclFun_le _) hq_nonneg
            _ ≤ q * (ε / (q + 1)) := by
              have hlt : ‖u - v‖ < ε / (q + 1) := by simpa [dist_eq_norm] using hu
              exact mul_le_mul_of_nonneg_left hlt.le hq_nonneg
            _ < ε := by
              have hq1 : 0 < q + 1 := by linarith
              rw [mul_div_assoc', div_lt_iff₀ hq1]
              nlinarith
        exact continuous_id.sub (L.continuous.comp h1)
      have hprev : StronglyMeasurable[ℱ (k + 1)] (y k) := ih.mono (ℱ.mono (Nat.le_succ k))
      have hFprev : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F (y k ω)) :=
        hF_cont.comp_stronglyMeasurable hprev
      have hζ : StronglyMeasurable[ℱ (k + 1)] (ζ k) :=
        (L.continuous.comp_stronglyMeasurable (hξ_meas k)).neg
      exact hprev.sub ((hFprev.add hζ).const_smul (η k))
  have hζ_int (k : ℕ) : Integrable (ζ k) μP := (L.integrable_comp (hξ_int k)).neg
  have hnoise : IsCenteredOracleNoise μP ℱ y (fun k ω ↦ innerSL ℝ (ζ k ω)) := by
    refine ⟨hy_adapt, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · exact ((innerSL ℝ).continuous.comp_stronglyMeasurable
        ((L.continuous.comp_stronglyMeasurable (hξ_meas k)).neg))
    · exact (innerSL ℝ).integrable_comp (hζ_int k)
    · have h1 := ((innerSL ℝ).comp L).comp_condExp_comm (m := ℱ k) (hξ_int k)
      have h2 := condExp_neg (μ := μP) (fun ω ↦ ((innerSL ℝ).comp L) (ξ k ω)) (ℱ k)
      have heq : (fun ω ↦ innerSL ℝ (ζ k ω)) = -fun ω ↦ ((innerSL ℝ).comp L) (ξ k ω) := by
        funext ω
        simp [ζ, L, toQEuclCLM]
      rw [heq]
      filter_upwards [h2, h1, hmean k] with ω ha hb hc
      change μP[-fun ω ↦ ((innerSL ℝ).comp L) (ξ k ω) | ℱ k] ω = 0
      rw [ha]
      change -(μP[⇑((innerSL ℝ).comp L) ∘ ξ k | ℱ k] ω) = 0
      rw [← hb]
      change -(((innerSL ℝ).comp L) (μP[ξ k | ℱ k] ω)) = 0
      rw [hc, Pi.zero_apply, map_zero, neg_zero]
  have hy_memLp (k : ℕ) : MemLp (y k) 2 μP := by
    have hfn : y k = fun ω ↦ toQEuclFun (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) :=
      funext (hy_eq k)
    rw [hfn]
    exact hx k
  have hpair' (k : ℕ) : Integrable (fun ω ↦ ⟪ζ k ω, y k ω - p⟫_ℝ) μP := by
    simpa only [hy_eq, ζ] using hpair k
  have hmom_rew (k : ℕ) (ω : Ω) :
      F (y k ω) + ζ k ω =
        toQEuclFun (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω -
          G.mfSoftBellman μ τ (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) - ξ k ω) := by
    rw [hy_eq k ω]
    dsimp only [F, ζ]
    rw [ofQEuclFun_toQEuclFun]
    ext ⟨s, a⟩
    change (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω s a -
        G.mfSoftBellman μ τ (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) s a) +
        -(ξ k ω s a) =
      stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω s a -
        G.mfSoftBellman μ τ (stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) k ω) s a - ξ k ω s a
    ring
  have hmom' (k : ℕ) : Integrable (fun ω ↦ ‖F (y k ω) + ζ k ω‖ ^ 2) μP := by
    simpa only [hmom_rew] using hmom k
  have hbound' (k : ℕ) : (∫ ω, ‖F (y k ω) + ζ k ω‖ ^ 2 ∂μP) ≤ B := by
    simpa only [hmom_rew] using hbound k
  have hC' : ‖toQEuclFun Q₀ - p‖ ^ 2 ≤ C := by
    have hsub : toQEuclFun Q₀ - p = toQEuclFun (Q₀ - QStar) := rfl
    simpa only [hsub] using hC
  have hrate := robbinsMonro_mean_square_rate (F := F) (ξ := ζ) (p := p) (x₀ := toQEuclFun Q₀)
    (κ := κ) (B := B) (C := C) hκ hF_coercive
    hC' hB hnoise hy_memLp hpair' hmom' hbound' n
  have hpt_le (ω : Ω) :
      ‖stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) n ω - QStar‖ ^ 2 ≤ ‖y n ω - p‖ ^ 2 := by
    have hrew : stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) n ω - QStar = ofQEuclFun (y n ω - p) := by
      rw [hy_eq n ω]
      rfl
    rw [hrew]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ofQEuclFun_le (y n ω - p)) 2
  have hint_sup :
      Integrable (fun ω ↦ ‖stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) n ω - QStar‖ ^ 2) μP := by
    have hint_y : Integrable (fun ω ↦ ‖y n ω - p‖ ^ 2) μP :=
      ((hy_memLp n).sub (memLp_const p)).norm.integrable_sq
    refine hint_y.mono' ?_ (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt_le ω)
    have hm : AEStronglyMeasurable
        (fun ω ↦ stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) n ω - QStar) μP := by
      have hfn : (fun ω ↦ stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) n ω - QStar) =
          fun ω ↦ ofQEuclFun (y n ω - p) := by
        funext ω
        ext s a
        change stochasticMFQ G μ τ η ξ (fun _ ↦ Q₀) n ω s a - QStar s a =
          y n ω ⟨s, a⟩ - p ⟨s, a⟩
        rw [hy_eq n ω]
        rfl
      rw [hfn]
      have hcont : Continuous (ofQEuclFun : EuclideanSpace ℝ (Σ s : S, A s) → (s : S) → A s → ℝ) :=
        continuous_pi fun s ↦ continuous_pi fun a ↦
          PiLp.continuous_apply 2 (fun _ : Σ s : S, A s ↦ ℝ) ⟨s, a⟩
      exact hcont.comp_aestronglyMeasurable
        (((hy_memLp n).sub (memLp_const p)).aestronglyMeasurable)
    exact (hm.norm.pow 2)
  have hint_y : Integrable (fun ω ↦ ‖y n ω - p‖ ^ 2) μP :=
    ((hy_memLp n).sub (memLp_const p)).norm.integrable_sq
  exact (integral_mono_ae hint_sup hint_y (ae_of_all _ hpt_le)).trans hrate

end Stochastic

end OptimizationDynamics.FiniteMeanFieldGame
