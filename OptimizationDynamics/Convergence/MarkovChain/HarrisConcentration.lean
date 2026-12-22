/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GeneralPoisson
public import OptimizationDynamics.Probability.MarkovMarginal
public import OptimizationDynamics.Probability.PoissonMartingale
public import OptimizationDynamics.Foundations.Probability.Martingale.SharpFreedman
public import OptimizationDynamics.Foundations.Probability.Martingale.SubexpBernstein
public import OptimizationDynamics.Foundations.Probability.Martingale.VectorSelfNormalized
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.MarkovChain.Concentration
import OptimizationDynamics.Foundations.Probability.Martingale.SelfNormalizedSubGaussian

/-! # General Harris-Chain Empirical, Freedman, and Self-Normalized Concentration (`4.18`)

This module lifts Markov-chain empirical concentration from finite Doeblin chains to arbitrary
nonempty standard Borel Harris chains and unbounded `V`-norm observables `|f x| ≤ c (1 + V x)` by
composing general-state Poisson equations (`GeneralPoisson`) with sharp bounded Freedman
(`SharpFreedman`), unbounded conditional sub-exponential Freedman (`SubexpBernstein`), and
time-uniform self-normalized / vector Abbasi–Yadkori martingale inequalities
(`SelfNormalizedSubGaussian`, `VectorSelfNormalized`).

## Main results

* `markovChain_doeblin_hoeffding_concentration`: arbitrary standard-Borel Doeblin Hoeffding bound
  removing the `[Finite S]` assumption.
* `markovChain_doeblin_freedman_sharp`: sharp two-sided time-uniform Freedman bound with exact
  constant `1/3` for Doeblin chains on standard Borel spaces.
* `markovChain_harris_subexp_concentration`: finite-sample empirical average tail bound for
  **unbounded** `V`-norm observables `|f x| ≤ c (1 + V x)` on general Harris chains with drift and
  small-set minorization, combining `conditional_subexp_freedman_two_sided` with a Markov endpoint
  bound derived from `lintegral_pow_drift_le`.
* `markovChain_harris_self_normalized_bound`: time-uniform self-normalized Markovian concentration
  for unbounded `V`-norm observables via `self_normalized_subgaussian_bound`.
* `markovChain_harris_vector_self_normalized_bound`: time-uniform `d`-dimensional vector
  Abbasi–Yadkori concentration for predictable covariates and conditionally sub-Gaussian Harris
  Poisson innovations via `abbasi_yadkori_vector_trace_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- **General standard-Borel Doeblin Hoeffding concentration (`4.18`):**
Under uniform minorization `α • ν ≤ K x` on an arbitrary nonempty standard Borel state space (no
finiteness, compactness, or stationarity required), `Kernel.exists_unique_poisson_of_doeblin` gives
a unique invariant law `π` and a uniform constant `C > 0` such that for every bounded measurable
observable `f` (`|f| ≤ c`), initial probability law `μ`, horizon `n > 0`, and `ε ≥ 0`,
`P(|avg_n(f) - ∫ f dπ| ≥ 2 C c / n + ε) ≤ 2 exp(-n ε² / (8 C² c²))`.

Adapted from [meyntweedie2009]: differs from the source theorem by removing finiteness via
`Kernel.exists_unique_poisson_of_doeblin` and connecting to `markovChain_poisson_concentration`. -/
@[main_result, cite meyntweedie2009 "Doeblin empirical Hoeffding concentration"
  (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := highProbability) (rate := "subGaussian")]
theorem markovChain_doeblin_hoeffding_concentration
    (K : Kernel S S) [IsMarkovKernel K]
    {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hminor : ∀ x : S, (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → K.Invariant π' → π' = π) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f → (∀ x, |f x| ≤ c) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ}, 0 < n → ∀ {ε : ℝ}, 0 ≤ ε →
        (markovTrajectoryMeasure K μ).real
            {ω : ℕ → S | 2 * (C * c) / n + ε ≤ |(∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π|} ≤
          2 * Real.exp (-(n : ℝ) * ε ^ 2 / (8 * (C * c) ^ 2)) := by
  obtain ⟨π, hprob, hinv, huniq, C, hC, hsol⟩ :=
    Kernel.exists_unique_poisson_of_doeblin K hα0 hα1 hminor
  refine ⟨π, hprob, hinv, huniq, C, hC, fun f c hc hfm hf μ _ n hn ε hε ↦ ?_⟩
  obtain ⟨hg_m, hg_bd, -, hg_eq, -⟩ := hsol f c hc hfm hf
  let M : ℝ≥0 := Real.toNNReal (C * c)
  have hM_coe : (M : ℝ) = C * c := Real.coe_toNNReal _ (mul_nonneg hC.le hc)
  have hM_bd : ∀ x, ‖Kernel.generalPoissonBias K π f x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs, hM_coe]; exact hg_bd x
  have h := markovChain_poisson_concentration K μ hg_m.stronglyMeasurable M hM_bd
    (∫ y, f y ∂π) hg_eq hn hε
  simpa [hM_coe] using h

/-- **Sharp time-uniform Freedman concentration for standard-Borel Doeblin chains (`4.18`):**
Under uniform minorization `α • ν ≤ K x` on any nonempty standard Borel state space, the Poisson
martingale differences `d_k = g(X_{k+1}) - Kg(X_k)` satisfy the sharp two-sided Freedman bound
with exact constant `1/3` (improving the conservative Azuma constant in Hoeffding bounds).

Adapted from [freedman1975]: differs from the source theorem by applying `two_sided_freedman_sharp`
to the Poisson martingale differences produced by `Kernel.exists_unique_poisson_of_doeblin`. -/
@[main_result, cite freedman1975 "Sharp Freedman concentration for Doeblin chains"
  (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := timeUniform) (rate := "bernstein")]
theorem markovChain_doeblin_freedman_sharp
    (K : Kernel S S) [IsMarkovKernel K]
    {α : ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hminor : ∀ x : S, (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f → (∀ x, |f x| ≤ c) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ] {v t : ℝ}, 0 ≤ v → 0 ≤ t →
        let g := Kernel.generalPoissonBias K π f
        let d := poissonDifference K g
        let P := markovTrajectoryMeasure K μ
        let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
        (∀ ω n, ∑ k ∈ range n, (f (ω k) - ∫ y, f y ∂π) =
          g (ω 0) - g (ω n) + ∑ k ∈ range n, d k ω) ∧
        P.real {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableVar P ℱ d N ω ≤ v} ≤
          2 * Real.exp (-t ^ 2 / (2 * (v + (2 * (C * c)) * t / 3))) := by
  obtain ⟨π, hprob, hinv, -, C, hC, hsol⟩ :=
    Kernel.exists_unique_poisson_of_doeblin K hα0 hα1 hminor
  refine ⟨π, hprob, hinv, C, hC, fun f c hc hfm hf μ _ v t hv ht ↦ ?_⟩
  obtain ⟨hg_m, hg_bd, -, hg_eq, -⟩ := hsol f c hc hfm hf
  let M : ℝ≥0 := Real.toNNReal (C * c)
  have hM_coe : (M : ℝ) = C * c := Real.coe_toNNReal _ (mul_nonneg hC.le hc)
  have hM_bd : ∀ x, ‖Kernel.generalPoissonBias K π f x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs, hM_coe]; exact hg_bd x
  refine ⟨fun ω n ↦ poissonDifference_telescope K _ f _ hg_eq ω n, ?_⟩
  have hfr := two_sided_freedman_sharp
    (μ := markovTrajectoryMeasure K μ) (ℱ := Filtration.piLE)
    (d := poissonDifference K (Kernel.generalPoissonBias K π f))
    (fun n ↦ poissonDifference_stronglyMeasurable K hg_m.stronglyMeasurable n)
    (fun n ↦ poissonDifference_condExp K μ hg_m.stronglyMeasurable M hM_bd n)
    (M := 2 * (M : ℝ)) (by positivity)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      have h := poissonDifference_bound K M hM_bd n ω
      change |poissonDifference K (K.generalPoissonBias π f) n ω| ≤ 2 * (M : ℝ)
      rw [← Real.norm_eq_abs]
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using h)
    hv ht
  simpa only [hM_coe] using hfr

omit [StandardBorelSpace S] [Nonempty S] in
/-- Exact `n`-step Lyapunov moment bound along the actual `markovTrajectoryMeasure K μ` path:
`∫⁻ ω, V (ω n) ∂P ≤ γ^n * ∫⁻ x, V x ∂μ + B / (1 - γ)`. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := inExpectation) (rate := "geometric")]
lemma markovChain_trajectory_drift_le
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    ∫⁻ ω : ℕ → S, (V (ω n) : ℝ≥0∞) ∂markovTrajectoryMeasure K μ ≤
      (γ : ℝ≥0∞) ^ n * ∫⁻ x, (V x : ℝ≥0∞) ∂μ + (B / (1 - γ) : ℝ≥0) := by
  have h_law : (markovTrajectoryMeasure K μ).map (fun ω : ℕ → S ↦ ω n) =
      ((Kernel.probabilityPush K)^[n] μ.toProbabilityMeasure : Measure S) := by
    change (markovMarginal K μ.toProbabilityMeasure n : Measure S) = _
    exact congrArg ProbabilityMeasure.toMeasure
      (markovMarginal_eq_iterate K μ.toProbabilityMeasure n)
  rw [← lintegral_map' hV.coe_nnreal_ennreal.aemeasurable (measurable_pi_apply n).aemeasurable,
    h_law]
  have h_step : ∀ k : ℕ,
      ∫⁻ x, (V x : ℝ≥0∞) ∂((Kernel.probabilityPush K)^[k] μ.toProbabilityMeasure : Measure S) ≤
        (γ : ℝ≥0∞) ^ k * ∫⁻ x, (V x : ℝ≥0∞) ∂μ + (B : ℝ≥0∞) * ∑ j ∈ range k, (γ : ℝ≥0∞) ^ j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ∫⁻ y, (V y : ℝ≥0∞) ∂(((Kernel.probabilityPush K)^[k] μ.toProbabilityMeasure :
        Measure S).bind K) ≤ _
      rw [Measure.lintegral_bind K.aemeasurable hV.coe_nnreal_ennreal.aemeasurable]
      calc ∫⁻ x, (∫⁻ y, (V y : ℝ≥0∞) ∂K x) ∂((Kernel.probabilityPush K)^[k] μ.toProbabilityMeasure :
              Measure S)
          ≤ ∫⁻ x, ((γ : ℝ≥0∞) * (V x : ℝ≥0∞) + (B : ℝ≥0∞))
              ∂((Kernel.probabilityPush K)^[k] μ.toProbabilityMeasure : Measure S) :=
                lintegral_mono hD
        _ = (γ : ℝ≥0∞) * ∫⁻ x, (V x : ℝ≥0∞)
              ∂((Kernel.probabilityPush K)^[k] μ.toProbabilityMeasure : Measure S) +
              (B : ℝ≥0∞) := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul _ hV.coe_nnreal_ennreal, lintegral_const, measure_univ, mul_one]
        _ ≤ (γ : ℝ≥0∞) * ((γ : ℝ≥0∞) ^ k * ∫⁻ x, (V x : ℝ≥0∞) ∂μ +
              (B : ℝ≥0∞) * ∑ j ∈ range k, (γ : ℝ≥0∞) ^ j) + (B : ℝ≥0∞) :=
              add_le_add (mul_le_mul_right ih _) le_rfl
        _ = (γ : ℝ≥0∞) ^ (k + 1) * ∫⁻ x, (V x : ℝ≥0∞) ∂μ +
              (B : ℝ≥0∞) * ∑ j ∈ range (k + 1), (γ : ℝ≥0∞) ^ j := by
              have h_geo : (γ : ℝ≥0∞) * ((B : ℝ≥0∞) * ∑ j ∈ range k, (γ : ℝ≥0∞) ^ j) +
                  (B : ℝ≥0∞) = (B : ℝ≥0∞) * ∑ j ∈ range (k + 1), (γ : ℝ≥0∞) ^ j := by
                calc (γ : ℝ≥0∞) * ((B : ℝ≥0∞) * ∑ j ∈ range k, (γ : ℝ≥0∞) ^ j) + (B : ℝ≥0∞)
                    = (∑ j ∈ range k, (B : ℝ≥0∞) * (γ : ℝ≥0∞) ^ (j + 1)) + (B : ℝ≥0∞) := by
                        congr 1
                        rw [Finset.mul_sum, Finset.mul_sum]
                        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
                  _ = (B : ℝ≥0∞) * (1 + ∑ j ∈ range k, (γ : ℝ≥0∞) ^ (j + 1)) := by
                        rw [mul_add, mul_one, Finset.mul_sum, add_comm]
                  _ = (B : ℝ≥0∞) * ∑ j ∈ range (k + 1), (γ : ℝ≥0∞) ^ j := by
                        rw [Finset.sum_range_succ', pow_zero, add_comm]
              rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, h_geo]
  refine (h_step n).trans (add_le_add le_rfl ?_)
  have hsum : ∑ j ∈ range n, (γ : ℝ≥0∞) ^ j ≤ (1 - (γ : ℝ≥0∞))⁻¹ :=
    (ENNReal.sum_le_tsum _).trans_eq (ENNReal.tsum_geometric _)
  calc (B : ℝ≥0∞) * ∑ j ∈ range n, (γ : ℝ≥0∞) ^ j
      ≤ (B : ℝ≥0∞) * (1 - (γ : ℝ≥0∞))⁻¹ := mul_le_mul_right hsum _
    _ = ((B / (1 - γ) : ℝ≥0) : ℝ≥0∞) := by
          rw [← div_eq_mul_inv, ENNReal.coe_div (tsub_pos_of_lt hγ).ne',
            ENNReal.coe_sub, ENNReal.coe_one]

omit [StandardBorelSpace S] in
/-- **General Harris-chain concentration for unbounded `V`-norm observables (`4.18`):**
On any nonempty standard Borel state space with drift `K V ≤ γ V + B` (`γ < 1`) and small-set
minorization `α • ν ≤ K x` on `{V ≤ R}` (`2 B < (1 - γ) R`),
`Kernel.exists_unique_poisson_of_drift_minorization`
constructs the unique invariant law `π` and centered `V`-norm Poisson solution `g`
(`|g x| ≤ C c (1 + V x)`) for ANY unbounded observable `|f x| ≤ c (1 + V x)`.
Assuming a conditional sub-exponential MGF bound on `d_k = g(X_{k+1}) - Kg(X_k)`,
combining `conditional_subexp_freedman_two_sided` with a Markov endpoint bound derived from
`markovChain_trajectory_drift_le` yields a full finite-sample tail bound for the sampled
empirical average `|(1/n) ∑_{k<n} f(X_k) - ∫ f dπ|`.

Adapted from [meyntweedie2009]: differs from the source theorem by proving nonasymptotic
finite-sample empirical concentration for unbounded `V`-norm observables on general Harris chains
via `conditional_subexp_freedman_two_sided` and Lyapunov endpoint control. -/
@[main_result, cite meyntweedie2009 "Harris-chain concentration for unbounded observables"
  (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := highProbability) (rate := "subExponential")]
theorem markovChain_harris_subexp_concentration
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (B : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≤ (B / (1 - γ) : ℝ≥0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f →
        (∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ],
        ∫⁻ x, (V x : ℝ≥0∞) ∂μ ≠ ⊤ →
        let g := Kernel.generalPoissonBias K π f
        let d := poissonDifference K g
        let P := markovTrajectoryMeasure K μ
        let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
        ∀ (W : ℕ → (ℕ → S) → ℝ),
          (∀ k, Measurable[ℱ k] (W k)) → (∀ k ω, 0 ≤ W k ω) →
          ∀ {b : ℝ}, 0 ≤ b →
          (∀ k lam, |lam| * b < 1 →
            Integrable (fun ω ↦ Real.exp (lam * d k ω)) P ∧
            P[fun ω ↦ Real.exp (lam * d k ω) | ℱ k] ≤ᵐ[P]
              fun ω ↦ Real.exp (lam ^ 2 * W k ω / (2 * (1 - b * |lam|)))) →
          ∀ {n : ℕ}, 0 < n → ∀ {v ε₁ ε₂ : ℝ}, 0 ≤ v → 0 < ε₁ → 0 ≤ ε₂ →
          P.real {ω | ε₁ + ε₂ ≤ |(∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π| ∧
            predictableSum W n ω ≤ v} ≤
            ((C * c * (2 + (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
              ((γ : ℝ) ^ n * (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
                ((B / (1 - γ) : ℝ≥0) : ℝ)))) / ((n : ℝ) * ε₁)) +
            2 * Real.exp (-((n : ℝ) * ε₂) ^ 2 / (2 * (v + b * ((n : ℝ) * ε₂)))) := by
  obtain ⟨π, hprob, hinv, hπV, -, C, hC, hsol⟩ :=
    Kernel.exists_unique_poisson_of_drift_minorization K hV hγ hD hα0 hα1 hR hminor
  refine ⟨π, hprob, hinv, hπV, C, hC,
    fun f c hc hfm hf μ _ hV0_top W hWm hWnn b hb hmgf n hn v ε₁ ε₂ hv hε₁ hε₂ ↦ ?_⟩
  let g := Kernel.generalPoissonBias K π f
  let d := poissonDifference K g
  let P := markovTrajectoryMeasure K μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  obtain ⟨hg_m, hg_bd, -, hg_eq, -⟩ := hsol f c hc hfm hf
  have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {ω : ℕ → S | ε₁ + ε₂ ≤ |(∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π| ∧
        predictableSum W n ω ≤ v} ⊆
      {ω | (n : ℝ) * ε₁ ≤ |g (ω 0) - g (ω n)|} ∪
      {ω | ∃ N, (n : ℝ) * ε₂ ≤ |∑ k ∈ range N, d k ω| ∧ predictableSum W N ω ≤ v} := by
    intro ω ⟨havg, hW⟩
    have htel := poissonDifference_telescope K g f (∫ y, f y ∂π) hg_eq ω n
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htel
    have hsum : (n : ℝ) * (ε₁ + ε₂) ≤ |g (ω 0) - g (ω n)| + |∑ k ∈ range n, d k ω| := by
      have h1 : (n : ℝ) * (ε₁ + ε₂) ≤ |∑ k ∈ range n, f (ω k) - (n : ℝ) * ∫ y, f y ∂π| := by
        have hmul : (n : ℝ) * ((∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π) =
            ∑ k ∈ range n, f (ω k) - (n : ℝ) * ∫ y, f y ∂π := by field_simp
        calc (n : ℝ) * (ε₁ + ε₂)
            ≤ (n : ℝ) * |(∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π| :=
                mul_le_mul_of_nonneg_left havg hpos_n.le
          _ = |(n : ℝ) * ((∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π)| := by
                rw [abs_mul, abs_of_pos hpos_n]
          _ = |∑ k ∈ range n, f (ω k) - (n : ℝ) * ∫ y, f y ∂π| := by
                rw [hmul]
      exact h1.trans (calc |∑ k ∈ range n, f (ω k) - (n : ℝ) * ∫ y, f y ∂π|
          = |(g (ω 0) - g (ω n)) + ∑ k ∈ range n, d k ω| := by rw [htel]
        _ ≤ |g (ω 0) - g (ω n)| + |∑ k ∈ range n, d k ω| := abs_add_le _ _)
    by_cases h1 : (n : ℝ) * ε₁ ≤ |g (ω 0) - g (ω n)|
    · exact Or.inl h1
    · exact Or.inr ⟨n, by linarith, hW⟩
  -- Bound the martingale sum tail using `conditional_subexp_freedman_two_sided`.
  have h_mart : P.real {ω | ∃ N, (n : ℝ) * ε₂ ≤ |∑ k ∈ range N, d k ω| ∧
      predictableSum W N ω ≤ v} ≤
      2 * Real.exp (-((n : ℝ) * ε₂) ^ 2 / (2 * (v + b * ((n : ℝ) * ε₂)))) :=
    conditional_subexp_freedman_two_sided
      (fun k ↦ poissonDifference_stronglyMeasurable K hg_m.stronglyMeasurable k)
      hWm hWnn hb hmgf hv (mul_nonneg hpos_n.le hε₂)
  -- Bound the endpoint tail `P(|g(ω 0) - g(ω n)| ≥ n ε₁)` via Markov's inequality + Lyapunov drift.
  have h_end : P.real {ω | (n : ℝ) * ε₁ ≤ |g (ω 0) - g (ω n)|} ≤
      (C * c * (2 + (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
        ((γ : ℝ) ^ n * (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
          ((B / (1 - γ) : ℝ≥0) : ℝ)))) / ((n : ℝ) * ε₁) := by
    let r : ℝ := (n : ℝ) * ε₁
    have hr_pos : 0 < r := mul_pos hpos_n hε₁
    have hV_mom_0 : ∫⁻ ω : ℕ → S, (V (ω 0) : ℝ≥0∞) ∂P = ∫⁻ x, (V x : ℝ≥0∞) ∂μ := by
      have h0 : (P).map (fun ω : ℕ → S ↦ ω 0) = μ := by
        change (markovMarginal K μ.toProbabilityMeasure 0 : Measure S) = μ
        simp [markovMarginal_eq_iterate]
      rw [← lintegral_map' hV.coe_nnreal_ennreal.aemeasurable (measurable_pi_apply 0).aemeasurable,
        h0]
    have hV_mom_n := markovChain_trajectory_drift_le K hV hγ hD μ n
    have h_pt : ∀ ω : ℕ → S, ENNReal.ofReal |g (ω 0) - g (ω n)| ≤
        ENNReal.ofReal (C * c) * ((2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞) + (V (ω n) : ℝ≥0∞)) := fun ω ↦ by
      have htri : |g (ω 0) - g (ω n)| ≤ C * c * (2 + (V (ω 0) : ℝ) + (V (ω n) : ℝ)) := by
        have := (abs_sub (g (ω 0)) (g (ω n))).trans (add_le_add (hg_bd (ω 0)) (hg_bd (ω n)))
        linarith
      calc ENNReal.ofReal |g (ω 0) - g (ω n)|
          ≤ ENNReal.ofReal (C * c * (2 + (V (ω 0) : ℝ) + (V (ω n) : ℝ))) :=
              ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal (C * c) * ((2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞) + (V (ω n) : ℝ≥0∞)) := by
              rw [ENNReal.ofReal_mul (mul_nonneg hC.le hc),
                ENNReal.ofReal_add (by positivity) (V (ω n)).coe_nonneg,
                ENNReal.ofReal_add (by norm_num) (V (ω 0)).coe_nonneg,
                show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    have h_lin_le : ∫⁻ ω, ENNReal.ofReal |g (ω 0) - g (ω n)| ∂P ≤
        ENNReal.ofReal (C * c * (2 + (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
          ((γ : ℝ) ^ n * (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
            ((B / (1 - γ) : ℝ≥0) : ℝ)))) := by
      calc ∫⁻ ω, ENNReal.ofReal |g (ω 0) - g (ω n)| ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (C * c) *
              ((2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞) + (V (ω n) : ℝ≥0∞)) ∂P := lintegral_mono h_pt
        _ = ENNReal.ofReal (C * c) *
              ((2 : ℝ≥0∞) + ∫⁻ ω, (V (ω 0) : ℝ≥0∞) ∂P + ∫⁻ ω, (V (ω n) : ℝ≥0∞) ∂P) := by
              have hm0 : Measurable (fun ω : ℕ → S ↦ (V (ω 0) : ℝ≥0∞)) :=
                hV.coe_nnreal_ennreal.comp (measurable_pi_apply 0)
              have hmn : Measurable (fun ω : ℕ → S ↦ (V (ω n) : ℝ≥0∞)) :=
                hV.coe_nnreal_ennreal.comp (measurable_pi_apply n)
              have hadd1 := lintegral_add_left (μ := P)
                (f := fun ω ↦ (2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞))
                (measurable_const.add hm0) (fun ω ↦ (V (ω n) : ℝ≥0∞))
              have hadd2 := lintegral_add_left (μ := P)
                (f := fun _ : ℕ → S ↦ (2 : ℝ≥0∞)) measurable_const
                (fun ω ↦ (V (ω 0) : ℝ≥0∞))
              calc ∫⁻ ω, ENNReal.ofReal (C * c) *
                    ((2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞) + (V (ω n) : ℝ≥0∞)) ∂P
                  = ENNReal.ofReal (C * c) *
                      ∫⁻ ω, ((2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞) + (V (ω n) : ℝ≥0∞)) ∂P :=
                      lintegral_const_mul _ ((measurable_const.add hm0).add hmn)
                _ = ENNReal.ofReal (C * c) *
                      ((∫⁻ ω, ((2 : ℝ≥0∞) + (V (ω 0) : ℝ≥0∞)) ∂P) +
                        ∫⁻ ω, (V (ω n) : ℝ≥0∞) ∂P) := by rw [hadd1]
                _ = ENNReal.ofReal (C * c) *
                      ((2 : ℝ≥0∞) + ∫⁻ ω, (V (ω 0) : ℝ≥0∞) ∂P +
                        ∫⁻ ω, (V (ω n) : ℝ≥0∞) ∂P) := by
                      rw [hadd2, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (C * c) *
              ((2 : ℝ≥0∞) + (∫⁻ x, (V x : ℝ≥0∞) ∂μ) +
                ((γ : ℝ≥0∞) ^ n * ∫⁻ x, (V x : ℝ≥0∞) ∂μ + ((B / (1 - γ) : ℝ≥0) : ℝ≥0∞))) := by
              rw [hV_mom_0]
              exact mul_le_mul_right (add_le_add le_rfl hV_mom_n) _
        _ = ENNReal.ofReal (C * c * (2 + (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
              ((γ : ℝ) ^ n * (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal +
                ((B / (1 - γ) : ℝ≥0) : ℝ)))) := by
              let v0 : ℝ := (∫⁻ x, (V x : ℝ≥0∞) ∂μ).toReal
              have hv0 : ∫⁻ x, (V x : ℝ≥0∞) ∂μ = ENNReal.ofReal v0 :=
                (ENNReal.ofReal_toReal hV0_top).symm
              have hv0_nn : 0 ≤ v0 := ENNReal.toReal_nonneg
              change ENNReal.ofReal (C * c) *
                  ((2 : ℝ≥0∞) + ∫⁻ x, (V x : ℝ≥0∞) ∂μ +
                    ((γ : ℝ≥0∞) ^ n * ∫⁻ x, (V x : ℝ≥0∞) ∂μ +
                      ((B / (1 - γ) : ℝ≥0) : ℝ≥0∞))) =
                ENNReal.ofReal (C * c * (2 + v0 +
                  ((γ : ℝ) ^ n * v0 + ((B / (1 - γ) : ℝ≥0) : ℝ))))
              rw [hv0,
                show (γ : ℝ≥0∞) = ENNReal.ofReal (γ : ℝ) from (ENNReal.ofReal_coe_nnreal).symm,
                ← ENNReal.ofReal_pow γ.coe_nonneg,
                ← ENNReal.ofReal_mul (pow_nonneg γ.coe_nonneg n),
                show ((B / (1 - γ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((B / (1 - γ) : ℝ≥0) : ℝ) from
                  (ENNReal.ofReal_coe_nnreal).symm,
                ← ENNReal.ofReal_add (by positivity) (B / (1 - γ)).coe_nonneg,
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_add (by norm_num) hv0_nn,
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (mul_nonneg hC.le hc)]
    have h_mk : ENNReal.ofReal r * P {ω | ENNReal.ofReal r ≤ ENNReal.ofReal |g (ω 0) - g (ω n)|} ≤
        ∫⁻ ω, ENNReal.ofReal |g (ω 0) - g (ω n)| ∂P :=
      mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((hg_m.comp (measurable_pi_apply 0)).sub
            (hg_m.comp (measurable_pi_apply n))))).aemeasurable _
    have h_set_eq : {ω : ℕ → S | r ≤ |g (ω 0) - g (ω n)|} =
        {ω : ℕ → S | ENNReal.ofReal r ≤ ENNReal.ofReal |g (ω 0) - g (ω n)|} := by
      ext ω; simp [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    rw [h_set_eq]
    have h_tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_mk.trans h_lin_le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at h_tr
    exact (le_div_iff₀' hr_pos).mpr h_tr
  calc P.real {ω | ε₁ + ε₂ ≤ |(∑ k ∈ range n, f (ω k)) / n - ∫ y, f y ∂π| ∧
          predictableSum W n ω ≤ v}
      ≤ P.real ({ω | (n : ℝ) * ε₁ ≤ |g (ω 0) - g (ω n)|} ∪
          {ω | ∃ N, (n : ℝ) * ε₂ ≤ |∑ k ∈ range N, d k ω| ∧ predictableSum W N ω ≤ v}) :=
          measureReal_mono hsub
    _ ≤ P.real {ω | (n : ℝ) * ε₁ ≤ |g (ω 0) - g (ω n)|} +
          P.real {ω | ∃ N, (n : ℝ) * ε₂ ≤ |∑ k ∈ range N, d k ω| ∧ predictableSum W N ω ≤ v} :=
          measureReal_union_le _ _
    _ ≤ _ := add_le_add h_end h_mart

omit [StandardBorelSpace S] in
/-- **Time-uniform self-normalized concentration for general Harris chains (`4.18`):**
Directly composes `Kernel.exists_unique_poisson_of_drift_minorization` (`4.14`) with
`self_normalized_subgaussian_bound` (`4.17`) for unbounded `V`-norm observables whose Poisson
innovations satisfy a predictable conditional sub-Gaussian bound.

Adapted from [abbasiyadkori2011]: differs from the source martingale bound by instantiating it on
the Poisson martingale differences `g(X_{k+1}) - Kg(X_k)` of a general Harris chain with unbounded
`V`-norm observables. -/
@[main_result, cite abbasiyadkori2011 "Self-normalized concentration for Harris chains"
  (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := timeUniform) (rate := "selfNormalized")]
theorem markovChain_harris_self_normalized_bound
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (B : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f →
        (∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ],
        let g := Kernel.generalPoissonBias K π f
        let d := poissonDifference K g
        let P := markovTrajectoryMeasure K μ
        let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
        ∀ (W : ℕ → (ℕ → S) → ℝ),
          (∀ k, Measurable[ℱ k] (W k)) → (∀ k ω, 0 ≤ W k ω) →
          (∀ k θ, Integrable (fun ω ↦ Real.exp (θ * d k ω)) P ∧
            P[fun ω ↦ Real.exp (θ * d k ω) | ℱ k] ≤ᵐ[P]
              fun ω ↦ Real.exp (θ ^ 2 * W k ω / 2)) →
          ∀ {lam0 δ : ℝ}, 0 < lam0 → 0 < δ →
          P.real {ω | ∃ N,
            Real.sqrt (2 * ((∑ k ∈ range N, W k ω) + lam0) *
              Real.log (Real.sqrt (((∑ k ∈ range N, W k ω) + lam0) / lam0) / δ)) ≤
            |∑ k ∈ range N, d k ω|} ≤ δ := by
  obtain ⟨π, hprob, hinv, -, -, _, _, hsol⟩ :=
    Kernel.exists_unique_poisson_of_drift_minorization K hV hγ hD hα0 hα1 hR hminor
  refine ⟨π, hprob, hinv, fun f c hc hfm hf μ _ W hWm hWnn hsubG lam0 δ hlam0 hδ ↦ ?_⟩
  obtain ⟨hg_m, -, -, -, -⟩ := hsol f c hc hfm hf
  exact self_normalized_subgaussian_bound
    (fun k ↦ poissonDifference_stronglyMeasurable K hg_m.stronglyMeasurable k)
    hWm hWnn hsubG hlam0 hδ

omit [StandardBorelSpace S] in
/-- **Time-uniform `d`-dimensional vector Abbasi–Yadkori bound for Harris chains (`4.18`):**
Directly composes `Kernel.exists_unique_poisson_of_drift_minorization` (`4.14`) with
`abbasi_yadkori_vector_trace_bound` (`4.17`) for predictable vector covariates `X_k` and
conditionally `R_σ`-sub-Gaussian Harris Poisson innovations `d_k = g(X_{k+1}) - Kg(X_k)`.

Adapted from [abbasiyadkori2011]: differs from the source vector self-normalized bound by deriving
the conditionally sub-Gaussian innovations from the Harris-chain Poisson equation via
`Kernel.exists_unique_poisson_of_drift_minorization` and applying the trace-based bound. -/
@[main_result, cite abbasiyadkori2011 "Vector self-normalized bound for Harris chains"
  (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := timeUniform) (rate := "selfNormalized")]
theorem markovChain_harris_vector_self_normalized_bound
    (K : Kernel S S) [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ B R α : ℝ≥0} (hγ : γ < 1)
    (hD : ∀ x : S, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + B)
    {ν : Measure S} [IsProbabilityMeasure ν] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * (B : ℝ) < (1 - (γ : ℝ)) * (R : ℝ))
    (hminor : ∀ x : S, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∀ (f : S → ℝ) (c : ℝ), 0 ≤ c → Measurable f →
        (∀ x : S, |f x| ≤ c * (1 + (V x : ℝ))) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ] {dim : ℕ}, 0 < dim →
        let g := Kernel.generalPoissonBias K π f
        let d := poissonDifference K g
        let P := markovTrajectoryMeasure K μ
        let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
        ∀ (X : ℕ → (ℕ → S) → Fin dim → ℝ),
          (∀ k, Measurable[ℱ k] (X k)) →
          ∀ {Rσ : ℝ}, 0 < Rσ →
          (∀ k (η : (ℕ → S) → ℝ), Measurable[ℱ k] η →
            Integrable (fun ω ↦ Real.exp (η ω * d k ω)) P ∧
            P[fun ω ↦ Real.exp (η ω * d k ω) | ℱ k] ≤ᵐ[P]
              fun ω ↦ Real.exp ((Rσ * η ω) ^ 2 / 2)) →
          ∀ {lam0 δ : ℝ}, 0 < lam0 → 0 < δ →
          let Sn := fun n ω ↦ ∑ k ∈ range n, d k ω • X k ω
          let Vn := ridgeGram lam0 X
          let trX := fun n ω ↦ ∑ k ∈ range n, X k ω ⬝ᵥ X k ω
          P.real {ω | ∃ N,
            2 * Rσ ^ 2 * Real.log (Real.sqrt ((1 + trX N ω / ((dim : ℝ) * lam0)) ^ dim) / δ) ≤
              Sn N ω ⬝ᵥ (Vn N ω)⁻¹.mulVec (Sn N ω)} ≤ δ := by
  obtain ⟨π, hprob, hinv, -, -, _, _, hsol⟩ :=
    Kernel.exists_unique_poisson_of_drift_minorization K hV hγ hD hα0 hα1 hR hminor
  refine ⟨π, hprob, hinv,
    fun f c hc hfm hf μ _ dim hdim X hXm Rσ hRσ hsubG lam0 δ hlam0 hδ ↦ ?_⟩
  obtain ⟨hg_m, -, -, -, -⟩ := hsol f c hc hfm hf
  exact abbasi_yadkori_vector_trace_bound hdim hXm
    (fun k ↦ (poissonDifference_stronglyMeasurable K hg_m.stronglyMeasurable k).measurable)
    hRσ hsubG hlam0 hδ

end OptimizationDynamics
