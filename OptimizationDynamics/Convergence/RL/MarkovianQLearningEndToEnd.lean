/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.MarkovianSA
public import OptimizationDynamics.Probability.FiniteKernelMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import OptimizationDynamics.Convergence.RL.FiniteTimeQLearning
public import OptimizationDynamics.Convergence.RL.QLearningSARSA
import OptimizationDynamics.Convergence.RL.MarkovianQLearning
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson

/-!
# End-to-End Markovian Q-Learning and Irreducible Markovian SA (`15.11`, `8.03`)

Closes two concrete hypothesis gaps in `MarkovianQLearning.lean`:

1. **Recursion-free Markovian Q-learning bounds (`markovian_sa_end_to_end_constant_step_bound`,
   `markovian_q_learning_end_to_end_diminishing_rate`):**
   Eliminates the unproved `hrec` Lyapunov-recursion hypothesis from
   `markovian_sa_constant_step_bound`, `markovian_sa_diminishing_step_rate`, and
   `markovian_q_learning_mean_sq_convergence` by chaining
   `markovian_sa_poisson_expectation_recursion` across `t : ℕ` under an explicit step-size
   stability condition. Also provides `poisson_martingale_orth_of_condExp` to discharge `hm_orth`
   directly from the conditional-expectation martingale-difference property.

2. **Constructed vector Poisson potentials & recursion-free irreducible Markovian SA
   (`exists_vector_poisson_of_irreducible`, `markovian_sa_irreducible_const_step_le`,
   `markovian_sa_irreducible_diminishing_le`):**
   Composes `FiniteProbability.exists_invariant_and_unique_poisson_solution_of_irreducible` with
   `Convergence.StochasticOptimization.markovian_sa_poisson_{const_step,diminishing}_mean_square_le`
   to eliminate **both** `hrec` and the supplied Poisson potential `b` (and invariant measure `π`)
   for bounded Lipschitz drifts on any finite-dimensional real Hilbert space driven by an
   irreducible (possibly periodic) finite Markov chain.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace
open OptimizationDynamics.RL.QLearningSARSA
open OptimizationDynamics.FiniteProbability
open OptimizationDynamics.StochasticOptimization

namespace OptimizationDynamics.RL.MarkovianQLearningEndToEnd

section Helpers

@[nolint unusedArguments]
private lemma stronglyMeasurable_pNorm {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m : MeasurableSpace Ω} {p : ℝ} {x : Ω → ι → ℝ}
    (hx : ∀ i, StronglyMeasurable[m] fun ω ↦ x ω i) :
    StronglyMeasurable[m] fun ω ↦ pNorm p (x ω) := by
  have hsum : StronglyMeasurable[m] fun ω ↦ ∑ i : ι, |x ω i| ^ p :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
      simpa only [Real.norm_eq_abs] using ((hx i).norm.measurable.pow_const p).stronglyMeasurable
  exact (hsum.measurable.pow_const (1 / p)).stronglyMeasurable

private lemma stronglyMeasurable_pNormGrad {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m : MeasurableSpace Ω} {p : ℝ} {x : Ω → ι → ℝ}
    (hx : ∀ i, StronglyMeasurable[m] fun ω ↦ x ω i) (i : ι) :
    StronglyMeasurable[m] fun ω ↦ pNormGrad p (x ω) i := by
  have hp_sm : StronglyMeasurable[m] fun ω ↦ pNorm p (x ω) := stronglyMeasurable_pNorm hx
  have hzero : MeasurableSet[m] {ω | pNorm p (x ω) = 0} :=
    hp_sm.measurable (measurableSet_singleton 0)
  have hbody : StronglyMeasurable[m] fun ω ↦
      pNorm p (x ω) ^ (2 - p) * |x ω i| ^ (p - 2) * x ω i :=
    (((hp_sm.measurable.pow_const (2 - p)).stronglyMeasurable).mul
      (((hx i).norm.measurable.pow_const (p - 2)).stronglyMeasurable)).mul (hx i)
  have heq : (fun ω ↦ pNormGrad p (x ω) i) =
      fun ω ↦ if pNorm p (x ω) = 0 then (0 : ℝ)
        else pNorm p (x ω) ^ (2 - p) * |x ω i| ^ (p - 2) * x ω i :=
    funext fun ω ↦ by dsimp only [pNormGrad]
  rw [heq]
  exact stronglyMeasurable_const.ite hzero hbody

@[nolint unusedArguments]
private lemma condExp_sum_ae_eq {Ω ι : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Ω → ℝ)
    (hint : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (μ[f i | m]) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Finset.sum_empty]
    change μ[(0 : Ω → ℝ) | m] ω = 0
    rw [condExp_zero]
    rfl
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hint a (Finset.mem_insert_self a t)
    have hft : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
      integrable_finsetSum t fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have hadd := condExp_add hfa hft m
    have iht := ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, iht] with ω hω hih
    simp only [Finset.sum_insert ha]
    change μ[f a + fun ω' ↦ ∑ i ∈ t, f i ω' | m] ω = _
    rw [hω, Pi.add_apply, hih]

end Helpers

/-! ### Part 1: Recursion-free Markovian Q-learning bounds (`15.11`) -/

/-- **Conditional-expectation discharge of `hm_orth` (`15.11`).**
For any `m`-measurable iterate `x : Ω → ι → ℝ` (with `m ≤ m0`) and any martingale-difference
noise `M : Ω → ι → ℝ` satisfying `μ[fun ω ↦ M ω i | m] =ᵐ[μ] 0` for each coordinate `i`,
the smooth `ℓ_p` gradient inner product vanishes in expectation:
`∫ ω, ∑ i, pNormGrad p (x ω - xstar) i * M ω i ∂μ = 0`. -/
@[folklore, nolint taxonomy]
theorem poisson_martingale_orth_of_condExp {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℝ} {xstar : ι → ℝ} {x M : Ω → ι → ℝ}
    (hxm : ∀ i, StronglyMeasurable[m] fun ω ↦ x ω i)
    (hM_int : ∀ i, Integrable (fun ω ↦ M ω i) μ)
    (hterm_int : ∀ i, Integrable (fun ω ↦ pNormGrad p (x ω - xstar) i * M ω i) μ)
    (hM_zero : ∀ i, μ[fun ω ↦ M ω i | m] =ᵐ[μ] 0) :
    ∫ ω, ∑ i : ι, pNormGrad p (x ω - xstar) i * M ω i ∂μ = 0 := by
  have hg_sm (i : ι) : StronglyMeasurable[m] fun ω ↦ pNormGrad p (x ω - xstar) i :=
    stronglyMeasurable_pNormGrad (fun j ↦ (hxm j).sub stronglyMeasurable_const) i
  have hce_zero : μ[fun ω ↦ ∑ i : ι, pNormGrad p (x ω - xstar) i * M ω i | m] =ᵐ[μ] 0 := by
    have hsum := condExp_sum_ae_eq (μ := μ) (m := m) Finset.univ
      (fun i ω ↦ pNormGrad p (x ω - xstar) i * M ω i) (fun i _ ↦ hterm_int i)
    have hcoord (i : ι) :
        μ[fun ω ↦ pNormGrad p (x ω - xstar) i * M ω i | m] =ᵐ[μ] 0 := by
      have hp := condExp_mul_of_stronglyMeasurable_left (hg_sm i) (hterm_int i) (hM_int i)
      filter_upwards [hp, hM_zero i] with ω hω hz
      change μ[(fun ω' ↦ pNormGrad p (x ω' - xstar) i) * (fun ω' ↦ M ω' i) | m] ω = 0
      rw [hω, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
    have hall := ae_all_iff.mpr hcoord
    filter_upwards [hsum, hall] with ω hs ha
    rw [hs, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ ha i
  rw [← integral_condExp hm]
  calc ∫ ω, (μ[fun ω' ↦ ∑ i : ι, pNormGrad p (x ω' - xstar) i * M ω' i | m]) ω ∂μ
      = ∫ _ω, (0 : ℝ) ∂μ := integral_congr_ae hce_zero
    _ = 0 := integral_zero _ _

/-- **End-to-end constant-step Markovian SA bound via Poisson equation (`15.11`, `[chen2020]`,
`[srikant2019]`).**
Chains `markovian_sa_poisson_expectation_recursion` directly across `t : ℕ` under the explicit
step-size condition `2 * α * (p - 1) * (1 + γ d^(1/p))² ≤ 1 - γ d^(1/p)`, eliminating the
unproved `hrec` hypothesis from `markovian_sa_constant_step_bound`.
Adapted from [srikant2019]; differs from the cited statement in formalization scope. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O((1 - αρ)^T + α (p σ² + p τ_mix C_m) / ρ)"),
  cite srikant2019 "Theorem 7 (End-to-end constant-step Markovian SA)" (relation := adapted)]
theorem markovian_sa_end_to_end_constant_step_bound {Ω ι 𝒳 : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω)
    {H : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {γ p α σSq τMix Cm : ℝ}
    (hp : 2 ≤ p) (hγ_nn : 0 ≤ γ) (hα : 0 < α)
    (hσ : 0 ≤ σSq) (hτ : 0 ≤ τMix) (hCm : 0 ≤ Cm)
    (hγd_lt : γ * (Fintype.card ι : ℝ) ^ (1 / p) < 1)
    (hstep_stab : 2 * α * (p - 1) * (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤
      1 - γ * (Fintype.card ι : ℝ) ^ (1 / p))
    (hαρ : α * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)) ≤ 1)
    (hfix : H xstar = xstar)
    (hcon : ∀ x y : ι → ℝ, supNorm (H x - H y) ≤ γ * supNorm (x - y))
    (g : (ι → ℝ) → 𝒳 → (ι → ℝ)) (u Pu : (ι → ℝ) → 𝒳 → (ι → ℝ))
    (hpois : ∀ x z, g x z - H x = u x z - Pu x z)
    (x : ℕ → Ω → ι → ℝ) (z : ℕ → Ω → 𝒳)
    (hupd : ∀ t ω, x (t + 1) ω = x t ω + α • (g (x t ω) (z t ω) - x t ω))
    (hint_x : ∀ t, Integrable (fun ω ↦ pNorm p (x t ω - xstar) ^ 2) μ)
    (hint_inf : ∀ t, Integrable (fun ω ↦ supNorm (x t ω - xstar) ^ 2) μ)
    (hint_drift : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (x t ω - xstar) i * (H (x t ω) i - x t ω i)) μ)
    (hint_m_cross : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (x t ω - xstar) i *
        (u (x t ω) (z (t + 1) ω) i - Pu (x t ω) (z t ω) i)) μ)
    (hint_rem_cross : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (x t ω - xstar) i *
        ((u (x t ω) (z t ω) i - u (x (t + 1) ω) (z (t + 1) ω) i) +
          (u (x (t + 1) ω) (z (t + 1) ω) i - u (x t ω) (z (t + 1) ω) i))) μ)
    (hint_xi_sq : ∀ t, Integrable (fun ω ↦ pNorm p (g (x t ω) (z t ω) - H (x t ω)) ^ 2) μ)
    (hint_m_sq : ∀ t, Integrable (fun ω ↦
      pNorm p (u (x t ω) (z (t + 1) ω) - Pu (x t ω) (z t ω)) ^ 2) μ)
    (hint_rem_sq : ∀ t, Integrable (fun ω ↦
      pNorm p ((u (x t ω) (z t ω) - u (x (t + 1) ω) (z (t + 1) ω)) +
        (u (x (t + 1) ω) (z (t + 1) ω) - u (x t ω) (z (t + 1) ω))) ^ 2) μ)
    (hm_orth : ∀ t, ∫ ω, ∑ i : ι, pNormGrad p (x t ω - xstar) i *
      (u (x t ω) (z (t + 1) ω) i - Pu (x t ω) (z t ω) i) ∂μ = 0)
    (hrem_cross_le : ∀ t, ∫ ω, ∑ i : ι, pNormGrad p (x t ω - xstar) i *
      ((u (x t ω) (z t ω) i - u (x (t + 1) ω) (z (t + 1) ω) i) +
        (u (x (t + 1) ω) (z (t + 1) ω) i - u (x t ω) (z (t + 1) ω) i)) ∂μ ≤
      α * (τMix * Cm))
    (hm_var : ∀ t, ∫ ω, pNorm p (u (x t ω) (z (t + 1) ω) - Pu (x t ω) (z t ω)) ^ 2 ∂μ ≤ σSq)
    (hrem_var : ∀ t, ∫ ω, pNorm p ((u (x t ω) (z t ω) - u (x (t + 1) ω) (z (t + 1) ω)) +
      (u (x (t + 1) ω) (z (t + 1) ω) - u (x t ω) (z (t + 1) ω))) ^ 2 ∂μ ≤ τMix * Cm) (T : ℕ) :
    let ρ := 1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)
    ∫ ω, supNorm (x T ω - xstar) ^ 2 ∂μ ≤
      (1 - α * ρ) ^ T * (Fintype.card ι : ℝ) ^ (2 / p) *
        (∫ ω, supNorm (x 0 ω - xstar) ^ 2 ∂μ) +
      α * (4 * (p - 1) * σSq + τMix * (2 * (2 * p - 1) * Cm)) / ρ := by
  intro ρ
  have hp_pos : 0 < p := by linarith
  have hρ : 0 < ρ := sub_pos.mpr hγd_lt
  have hσ' : 0 ≤ 4 * (p - 1) * σSq := by nlinarith
  have hCm' : 0 ≤ 2 * (2 * p - 1) * Cm := by nlinarith
  have hcmp_lo : ∀ t, (∫ ω, supNorm (x t ω - xstar) ^ 2 ∂μ) ≤
      ∫ ω, pNorm p (x t ω - xstar) ^ 2 ∂μ := fun t ↦
    integral_mono (hint_inf t) (hint_x t) fun ω ↦
      pow_le_pow_left₀ (supNorm_nonneg _) (supNorm_le_pNorm hp_pos _) 2
  have hcmp_hi : (∫ ω, pNorm p (x 0 ω - xstar) ^ 2 ∂μ) ≤
      (Fintype.card ι : ℝ) ^ (2 / p) * ∫ ω, supNorm (x 0 ω - xstar) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_x 0) ((hint_inf 0).const_mul _) fun ω ↦ ?_
    have h1 := pow_le_pow_left₀ (pNorm_nonneg (ι := ι) p (x 0 ω - xstar))
      (pNorm_le_card_rpow_mul_supNorm hp_pos _) 2
    rw [mul_pow, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ (1 / p)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    simpa only [show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring] using h1
  have hrec : ∀ t, (∫ ω, pNorm p (x (t + 1) ω - xstar) ^ 2 ∂μ) ≤
      (1 - α * ρ) * (∫ ω, pNorm p (x t ω - xstar) ^ 2 ∂μ) +
      α ^ 2 * (4 * (p - 1) * σSq + τMix * (2 * (2 * p - 1) * Cm)) := by
    intro t
    have hx'_int : Integrable
        (fun ω ↦ pNorm p (x t ω + α • (g (x t ω) (z t ω) - x t ω) - xstar) ^ 2) μ :=
      (hint_x (t + 1)).congr (ae_of_all _ fun ω ↦ by dsimp only; rw [hupd t ω])
    have h1 := markovian_sa_poisson_expectation_recursion μ hp hγ_nn hα.le hfix hcon g u Pu
      hpois (x t) (x (t + 1)) (z t) (z (t + 1))
      (hint_x t) hx'_int
      (hint_drift t) (hint_m_cross t) (hint_rem_cross t)
      (hint_xi_sq t) (hint_m_sq t) (hint_rem_sq t)
      (hm_orth t) (hrem_cross_le t) (hm_var t) (hrem_var t)
    simp_rw [← hupd t] at h1
    have hxnn : 0 ≤ ∫ ω, pNorm p (x t ω - xstar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef : 1 - 2 * α * ρ + 2 * α ^ 2 * (p - 1) *
        (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤ 1 - α * ρ := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hcoef hxnn
    dsimp only [ρ] at hm ⊢
    linarith
  exact markovian_sa_constant_step_bound (ι := ι) hα hρ hσ' hτ hCm' hαρ hcmp_lo hcmp_hi hrec T

/-- **End-to-end diminishing-step Markovian tabular Q-learning (`15.11`, `[srikant2019]`).**
Instantiates `p = max 2 (4 * log |S × A| / (1 - γ))` and chains
`markovian_sa_poisson_expectation_recursion` directly across `t : ℕ` for `α_t = h / (t + t₀)`,
eliminating the `hrec` hypothesis from `markovian_q_learning_mean_sq_convergence`.
Adapted from [srikant2019]; differs from the cited statement in formalization scope. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(h² (p σ² + p τ_mix C_m) / (T + t₀))"),
  cite srikant2019 "Theorem 9 (End-to-end Markovian Q-learning)" (relation := adapted)]
theorem markovian_q_learning_end_to_end_diminishing_rate {S A Ω 𝒳 : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [MeasurableSpace Ω]
    (μ : Measure Ω) (M : FiniteDiscountedMDP S A)
    {h σSq τMix Cm : ℝ} (hh : 0 < h)
    (hσ : 0 ≤ σSq) (hτ : 0 ≤ τMix) (hCm : 0 ≤ Cm)
    (hhγ : 4 ≤ h * (1 - M.discount))
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hstep_le : h * ((1 - M.discount) / 2) ≤ (t₀ : ℝ))
    (hstep_stab0 :
      let p := max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount))
      2 * (h / (t₀ : ℝ)) * (p - 1) * (1 + M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p)) ^ 2 ≤
        1 - M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p))
    {Qstar : S × A → ℝ} (hfix : bellmanQOpt M Qstar = Qstar)
    (g : (S × A → ℝ) → 𝒳 → (S × A → ℝ)) (u Pu : (S × A → ℝ) → 𝒳 → (S × A → ℝ))
    (hpois : ∀ Q z, g Q z - bellmanQOpt M Q = u Q z - Pu Q z)
    (Q : ℕ → Ω → S × A → ℝ) (z : ℕ → Ω → 𝒳)
    (hupd : ∀ t ω, Q (t + 1) ω =
      Q t ω + (h / ((t : ℝ) + (t₀ : ℝ))) • (g (Q t ω) (z t ω) - Q t ω))
    (hint_Q : ∀ t, Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (Q t ω - Qstar) ^ 2) μ)
    (hint_inf : ∀ t, Integrable (fun ω ↦ supNorm (Q t ω - Qstar) ^ 2) μ)
    (hint_drift : ∀ t, Integrable (fun ω ↦
      ∑ i : S × A, pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (Q t ω - Qstar) i * (bellmanQOpt M (Q t ω) i - Q t ω i)) μ)
    (hint_m_cross : ∀ t, Integrable (fun ω ↦
      ∑ i : S × A, pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (Q t ω - Qstar) i * (u (Q t ω) (z (t + 1) ω) i - Pu (Q t ω) (z t ω) i)) μ)
    (hint_rem_cross : ∀ t, Integrable (fun ω ↦
      ∑ i : S × A, pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (Q t ω - Qstar) i *
        ((u (Q t ω) (z t ω) i - u (Q (t + 1) ω) (z (t + 1) ω) i) +
          (u (Q (t + 1) ω) (z (t + 1) ω) i - u (Q t ω) (z (t + 1) ω) i))) μ)
    (hint_xi_sq : ∀ t, Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (g (Q t ω) (z t ω) - bellmanQOpt M (Q t ω)) ^ 2) μ)
    (hint_m_sq : ∀ t, Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (u (Q t ω) (z (t + 1) ω) - Pu (Q t ω) (z t ω)) ^ 2) μ)
    (hint_rem_sq : ∀ t, Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        ((u (Q t ω) (z t ω) - u (Q (t + 1) ω) (z (t + 1) ω)) +
          (u (Q (t + 1) ω) (z (t + 1) ω) - u (Q t ω) (z (t + 1) ω))) ^ 2) μ)
    (hm_orth : ∀ t, ∫ ω, ∑ i : S × A,
      pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (Q t ω - Qstar) i * (u (Q t ω) (z (t + 1) ω) i - Pu (Q t ω) (z t ω) i) ∂μ = 0)
    (hrem_cross_le : ∀ t, ∫ ω, ∑ i : S × A,
      pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (Q t ω - Qstar) i *
        ((u (Q t ω) (z t ω) i - u (Q (t + 1) ω) (z (t + 1) ω) i) +
          (u (Q (t + 1) ω) (z (t + 1) ω) i - u (Q t ω) (z (t + 1) ω) i)) ∂μ ≤
      (h / ((t : ℝ) + (t₀ : ℝ))) * (τMix * Cm))
    (hm_var : ∀ t, ∫ ω,
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        (u (Q t ω) (z (t + 1) ω) - Pu (Q t ω) (z t ω)) ^ 2 ∂μ ≤ σSq)
    (hrem_var : ∀ t, ∫ ω,
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount)))
        ((u (Q t ω) (z t ω) - u (Q (t + 1) ω) (z (t + 1) ω)) +
          (u (Q (t + 1) ω) (z (t + 1) ω) - u (Q t ω) (z (t + 1) ω))) ^ 2 ∂μ ≤ τMix * Cm) (T : ℕ) :
    let p := max 2 (4 * Real.log (Fintype.card (S × A)) / (1 - M.discount))
    ∫ ω, supNorm (Q T ω - Qstar) ^ 2 ∂μ ≤
      ((t₀ : ℝ) / (T + t₀ : ℝ)) * (Fintype.card (S × A) : ℝ) ^ (2 / p) *
        (∫ ω, supNorm (Q 0 ω - Qstar) ^ 2 ∂μ) +
      h ^ 2 * (4 * (p - 1) * σSq + τMix * (2 * (2 * p - 1) * Cm)) / (T + t₀ : ℝ) := by
  intro p
  have h1γ : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have hp2 : 2 ≤ p := le_max_left _ _
  have hp_pos : 0 < p := by linarith
  have hε4 : 0 < (1 - M.discount) / 4 := by linarith
  have hdist : (Fintype.card (S × A) : ℝ) ^ (1 / p) ≤ Real.exp ((1 - M.discount) / 4) :=
    card_rpow_inv_p_le_exp hε4 (by
      have : Real.log (Fintype.card (S × A)) / ((1 - M.discount) / 4) =
          4 * Real.log (Fintype.card (S × A)) / (1 - M.discount) := by
        field_simp [h1γ.ne']
      rw [this]; exact le_max_right _ _)
  have hexp_le : M.discount * Real.exp ((1 - M.discount) / 4) ≤ (1 + M.discount) / 2 := by
    have hx0 : 0 ≤ (1 - M.discount) / 4 := hε4.le
    have hx1 : (1 - M.discount) / 4 ≤ 1 / 4 := by linarith [M.discount_nonneg]
    have h1 : Real.exp ((1 - M.discount) / 4) ≤ 1 + (1 - M.discount) / 2 := by
      have hsq : Real.exp ((1 - M.discount) / 4) ≤ 1 + (1 - M.discount) / 4 +
          ((1 - M.discount) / 4) ^ 2 := by
        have := Real.exp_bound (x := (1 - M.discount) / 4) (by
          rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          abs_of_nonneg hx0] at this
        have hrem : |Real.exp ((1 - M.discount) / 4) - (1 + (1 - M.discount) / 4)| ≤
            ((1 - M.discount) / 4) ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) := this
        have hc : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ)) ≤ 1 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg ((1 - M.discount) / 4))
        linarith [(abs_le.mp hrem).2, hm]
      nlinarith [hx0, hx1]
    have hmul := mul_le_mul_of_nonneg_left h1 M.discount_nonneg
    nlinarith [sq_nonneg (1 - M.discount), hmul]
  have hγ_eff : M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p) ≤ (1 + M.discount) / 2 :=
    (mul_le_mul_of_nonneg_left hdist M.discount_nonneg).trans hexp_le
  have hcon (Q₁ Q₂ : S × A → ℝ) :
      supNorm (bellmanQOpt M Q₁ - bellmanQOpt M Q₂) ≤ M.discount * supNorm (Q₁ - Q₂) := by
    refine supNorm_le_iff.mpr fun sa ↦ ?_
    have h := (bellman_q_optimality_contraction M).1 Q₁ Q₂ sa
    have hsup_le : (univ.sup' univ_nonempty fun sa' ↦ |Q₁ sa' - Q₂ sa'|) ≤ supNorm (Q₁ - Q₂) :=
      Finset.sup'_le _ _ fun sa' _ ↦ abs_le_supNorm (Q₁ - Q₂) sa'
    exact h.trans (mul_le_mul_of_nonneg_left hsup_le M.discount_nonneg)
  have hσ' : 0 ≤ 4 * (p - 1) * σSq := by nlinarith
  have hCm' : 0 ≤ 2 * (2 * p - 1) * Cm := by nlinarith
  have he0 : 0 ≤ ∫ ω, pNorm p (Q 0 ω - Qstar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcmp_lo : ∀ t, (∫ ω, supNorm (Q t ω - Qstar) ^ 2 ∂μ) ≤
      ∫ ω, pNorm p (Q t ω - Qstar) ^ 2 ∂μ := fun t ↦
    integral_mono (hint_inf t) (hint_Q t) fun ω ↦
      pow_le_pow_left₀ (supNorm_nonneg _) (supNorm_le_pNorm hp_pos _) 2
  have hcmp_hi : (∫ ω, pNorm p (Q 0 ω - Qstar) ^ 2 ∂μ) ≤
      (Fintype.card (S × A) : ℝ) ^ (2 / p) * ∫ ω, supNorm (Q 0 ω - Qstar) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_Q 0) ((hint_inf 0).const_mul _) fun ω ↦ ?_
    have h1 := pow_le_pow_left₀ (pNorm_nonneg (ι := S × A) p (Q 0 ω - Qstar))
      (pNorm_le_card_rpow_mul_supNorm hp_pos _) 2
    rw [mul_pow, ← Real.rpow_natCast ((Fintype.card (S × A) : ℝ) ^ (1 / p)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    simpa only [show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring] using h1
  have hrec : ∀ t : ℕ,
      let α := h / ((t : ℝ) + (t₀ : ℝ))
      (∫ ω, pNorm p (Q (t + 1) ω - Qstar) ^ 2 ∂μ) ≤
        (1 - α * ((1 - M.discount) / 2)) * (∫ ω, pNorm p (Q t ω - Qstar) ^ 2 ∂μ) +
        α ^ 2 * (4 * (p - 1) * σSq + τMix * (2 * (2 * p - 1) * Cm)) := by
    intro t α
    have ht0_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
    have hα_pos : 0 < α := div_pos hh (by positivity)
    have hα_le : α ≤ h / (t₀ : ℝ) :=
      div_le_div_of_nonneg_left hh.le ht0_pos (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hstab : 2 * α * (p - 1) * (1 + M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p)) ^ 2 ≤
        1 - M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p) := by
      have hc_nn : 0 ≤ 2 * (p - 1) *
          (1 + M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p)) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hα_le hc_nn
      dsimp only at hstep_stab0
      linarith
    have hQ'_int : Integrable
        (fun ω ↦ pNorm p (Q t ω + α • (g (Q t ω) (z t ω) - Q t ω) - Qstar) ^ 2) μ :=
      (hint_Q (t + 1)).congr (ae_of_all _ fun ω ↦ by dsimp only; rw [hupd t ω])
    have h1 := markovian_sa_poisson_expectation_recursion μ hp2 M.discount_nonneg hα_pos.le
      hfix hcon g u Pu hpois (Q t) (Q (t + 1)) (z t) (z (t + 1))
      (hint_Q t) hQ'_int
      (hint_drift t) (hint_m_cross t) (hint_rem_cross t)
      (hint_xi_sq t) (hint_m_sq t) (hint_rem_sq t)
      (hm_orth t) (hrem_cross_le t) (hm_var t) (hrem_var t)
    have heq_lhs : (fun ω ↦ pNorm p (Q t ω + α • (g (Q t ω) (z t ω) - Q t ω) - Qstar) ^ 2) =
        fun ω ↦ pNorm p (Q (t + 1) ω - Qstar) ^ 2 :=
      funext fun ω ↦ by rw [← hupd t ω]
    rw [heq_lhs] at h1
    have hQnn : 0 ≤ ∫ ω, pNorm p (Q t ω - Qstar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hρ_le : (1 - M.discount) / 2 ≤ 1 - M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p) := by
      linarith [hγ_eff]
    have hcoef : 1 - 2 * α * (1 - M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p)) +
        2 * α ^ 2 * (p - 1) * (1 + M.discount * (Fintype.card (S × A) : ℝ) ^ (1 / p)) ^ 2 ≤
        1 - α * ((1 - M.discount) / 2) := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hcoef hQnn
    linarith
  exact (markovian_q_learning_mean_sq_convergence (S := S) (A := A) M hh hσ' hτ hCm' hhγ ht₀
    hstep_le hfix he0 hcmp_lo hcmp_hi hrec).2.2 T

/-! ### Part 2: Constructed vector Poisson potentials for irreducible finite chains (`8.03`) -/

/-- **Constructed vector Poisson potential on irreducible finite Markov chains.**
Given a finite-dimensional real Hilbert space `E`, an irreducible (possibly periodic)
row-stochastic matrix `K : Matrix S S ℝ`, and a bounded Lipschitz drift `g : E → S → E`
(`‖g v s‖ ≤ σ_g`, `‖g u s - g v s‖ ≤ L_g * ‖u - v‖`), constructs the unique invariant
probability `π`, the stationary mean `F v = ∑ s, π s • g v s`, and a measurable, uniformly
bounded, uniformly Lipschitz vector Poisson potential `b : E → S → E` solving
`b v s - ∫ y, b v y ∂(toKernel hK s) = g v s - F v`.
Adapted from [srikant2019]; differs from the cited statement in formalization scope. -/
@[main_result, cite srikant2019 "Section 2, vector Poisson solution on finite ergodic chains"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)]
theorem exists_vector_poisson_of_irreducible {E S : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K)
    {g : E → S → E} {σ_g L_g : ℝ} (hσ_g : 0 ≤ σ_g) (hL_g : 0 ≤ L_g)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ σ_g)
    (hg_lip : ∀ u v s, ‖g u s - g v s‖ ≤ L_g * ‖u - v‖) :
    ∃ (π : S → ℝ) (b : E → S → E) (M_b L_b : ℝ),
      IsInvariant K π ∧ 0 ≤ M_b ∧ 0 ≤ L_b ∧
      Measurable (Function.uncurry b) ∧
      (∀ v s, b v s - (∫ y, b v y ∂(toKernel hK s)) = g v s - ∑ t : S, π t • g v t) ∧
      (∀ v s, ‖b v s‖ ≤ M_b) ∧
      (∀ u v s, ‖b u s - b v s‖ ≤ L_b * ‖u - v‖) := by
  classical
  obtain ⟨π, hπ, _, C, hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  let d := Module.finrank ℝ E
  let e : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let coord (j : Fin d) (v : E) (s : S) : ℝ := ⟪e j, g v s⟫_ℝ
  have hcoord_ex : ∀ (j : Fin d) (v : E), ∃ b_j : S → ℝ,
      expectation π b_j = 0 ∧
      b_j - FiniteProbability.markovOperator K b_j =
        (coord j v - fun _ ↦ expectation π (coord j v)) ∧
      ‖b_j‖ ≤ C * ‖coord j v‖ := fun j v ↦ (hsolve (coord j v)).exists
  choose bj hbj0 hbj_eq hbj_norm using hcoord_ex
  let b : E → S → E := fun v s ↦ ∑ j : Fin d, bj j v s • e j
  have hnorm_sum_le (c : Fin d → ℝ) : ‖∑ j : Fin d, c j • e j‖ ≤ ∑ j : Fin d, |c j| := by
    calc ‖∑ j : Fin d, c j • e j‖
        ≤ ∑ j : Fin d, ‖c j • e j‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, |c j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 j, mul_one]
  have hbj_abs_bd (j : Fin d) (v : E) (s : S) : |bj j v s| ≤ C * σ_g := by
    have hf_norm : ‖coord j v‖ ≤ σ_g := by
      refine (pi_norm_le_iff_of_nonneg hσ_g).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs]
      calc |⟪e j, g v t⟫_ℝ|
          ≤ ‖e j‖ * ‖g v t‖ := abs_real_inner_le_norm _ _
        _ = ‖g v t‖ := by rw [e.orthonormal.1 j, one_mul]
        _ ≤ σ_g := hg_bound v t
    calc |bj j v s|
        = ‖bj j v s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖bj j v‖ := norm_le_pi_norm _ s
      _ ≤ C * ‖coord j v‖ := hbj_norm j v
      _ ≤ C * σ_g := mul_le_mul_of_nonneg_left hf_norm hC.le
  have hbj_lip (j : Fin d) (u v : E) (s : S) : |bj j u s - bj j v s| ≤ C * L_g * ‖u - v‖ := by
    have hdiff_eq : (bj j u - bj j v) - FiniteProbability.markovOperator K (bj j u - bj j v) =
        (coord j u - coord j v) - fun _ ↦ expectation π (coord j u - coord j v) := by
      funext t
      have hu := congrFun (hbj_eq j u) t
      have hv := congrFun (hbj_eq j v) t
      have hmo : FiniteProbability.markovOperator K (bj j u - bj j v) t =
          FiniteProbability.markovOperator K (bj j u) t -
            FiniteProbability.markovOperator K (bj j v) t :=
        congrFun (FiniteProbability.markovOperator_sub (fun a b ↦ K a b) (bj j u) (bj j v)) t
      rw [Pi.sub_apply, hmo, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, expectation_sub]
      simp only [Pi.sub_apply] at hu hv
      linarith
    have hdiff_zero : expectation π (bj j u - bj j v) = 0 := by
      rw [expectation_sub, hbj0 j u, hbj0 j v, sub_zero]
    obtain ⟨w, ⟨hw0, hw_eq, hw_norm⟩, _⟩ := hsolve (coord j u - coord j v)
    have hdw : bj j u - bj j v = w :=
      poisson_solution_unique_of_irreducible hK hI hπ hdiff_eq hw_eq hdiff_zero hw0
    have hf_lip_norm : ‖coord j u - coord j v‖ ≤ L_g * ‖u - v‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL_g (norm_nonneg _))).mpr fun t ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      dsimp only [coord]
      rw [← inner_sub_right]
      calc |⟪e j, g u t - g v t⟫_ℝ|
          ≤ ‖e j‖ * ‖g u t - g v t‖ := abs_real_inner_le_norm _ _
        _ = ‖g u t - g v t‖ := by rw [e.orthonormal.1 j, one_mul]
        _ ≤ L_g * ‖u - v‖ := hg_lip u v t
    calc |bj j u s - bj j v s|
        = ‖(bj j u - bj j v) s‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖bj j u - bj j v‖ := norm_le_pi_norm _ s
      _ = ‖w‖ := by rw [hdw]
      _ ≤ C * ‖coord j u - coord j v‖ := hw_norm
      _ ≤ C * (L_g * ‖u - v‖) := mul_le_mul_of_nonneg_left hf_lip_norm hC.le
      _ = C * L_g * ‖u - v‖ := by ring
  let M_b : ℝ := (d : ℝ) * (C * σ_g)
  let L_b : ℝ := (d : ℝ) * (C * L_g)
  have hM_b_nn : 0 ≤ M_b := by dsimp only [M_b]; positivity
  have hL_b_nn : 0 ≤ L_b := by dsimp only [L_b]; positivity
  have hb_bd (v : E) (s : S) : ‖b v s‖ ≤ M_b := by
    calc ‖b v s‖ ≤ ∑ j : Fin d, |bj j v s| := hnorm_sum_le _
      _ ≤ ∑ _j : Fin d, C * σ_g := Finset.sum_le_sum fun j _ ↦ hbj_abs_bd j v s
      _ = M_b := by simp [M_b]
  have hb_lip (u v : E) (s : S) : ‖b u s - b v s‖ ≤ L_b * ‖u - v‖ := by
    have hsub : b u s - b v s = ∑ j : Fin d, (bj j u s - bj j v s) • e j := by
      dsimp only [b]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    rw [hsub]
    calc ‖∑ j : Fin d, (bj j u s - bj j v s) • e j‖
        ≤ ∑ j : Fin d, |bj j u s - bj j v s| := hnorm_sum_le _
      _ ≤ ∑ _j : Fin d, C * L_g * ‖u - v‖ := Finset.sum_le_sum fun j _ ↦ hbj_lip j u v s
      _ = L_b * ‖u - v‖ := by simp [L_b, mul_assoc]
  have hb_cont (s : S) : Continuous fun v : E ↦ b v s :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_b, hL_b_nn⟩) fun u v ↦ by
      change dist (b u s) (b v s) ≤ L_b * dist u v
      simpa only [dist_eq_norm] using hb_lip u v s).continuous
  have hb_m : Measurable (Function.uncurry b) := by
    have heq : Function.uncurry b = fun p : E × S ↦ ∑ s : S, if p.2 = s then b p.1 s else 0 := by
      ext ⟨v, s⟩; simp [Finset.sum_ite_eq]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    exact Measurable.ite (measurable_snd (measurableSet_singleton s))
      ((hb_cont s).measurable.comp measurable_fst) measurable_const
  have hb_pois (v : E) (s : S) :
      b v s - (∫ y, b v y ∂(toKernel hK s)) = g v s - ∑ t : S, π t • g v t := by
    have hint_b : ∫ y, b v y ∂(toKernel hK s) = ∑ y : S, K s y • b v y := by
      rw [integral_fintype (Integrable.of_finite)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Measure.real, toKernel_singleton hK s y,
        ENNReal.toReal_ofReal ((hK s).1 y)]
    rw [hint_b]
    refine e.repr.injective ?_
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have hproj_sum (w : S → ℝ) (f : S → E) :
        ⟪e j, ∑ y : S, w y • f y⟫_ℝ = ∑ y : S, w y * ⟪e j, f y⟫_ℝ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun y _ ↦ real_inner_smul_right _ _ _
    have hproj_b (y : S) : ⟪e j, b v y⟫_ℝ = bj j v y := by
      dsimp only [b]
      rw [inner_sum]
      simp_rw [real_inner_smul_right]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
      · intro k _ hkj; rw [e.orthonormal.2 hkj.symm, mul_zero]
      · intro h; exact absurd (mem_univ j) h
    have h1 := congrFun (hbj_eq j v) s
    simp only [Pi.sub_apply, FiniteProbability.markovOperator, expectation, coord] at h1
    rw [inner_sub_right, inner_sub_right, hproj_b s, hproj_sum, hproj_sum]
    simp_rw [hproj_b]
    exact h1
  exact ⟨π, b, M_b, L_b, hπ, hM_b_nn, hL_b_nn, hb_m, hb_pois, hb_bd, hb_lip⟩

/-- **End-to-end constant-step Markovian SA on irreducible finite chains (`8.03`,
`[srikant2019]`).**
Eliminates both `hrec` and the supplied Poisson potential `b` / invariant distribution `π` by
composing `exists_vector_poisson_of_irreducible` with
`markovian_sa_poisson_const_step_mean_square_le`.
Adapted; differs from [srikant2019] in formalization scope. -/
@[main_result,
  cite srikant2019 "Theorem 7, irreducible finite-chain Markovian SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "Geometric decay plus O(η) Markovian floor")]
theorem markovian_sa_irreducible_const_step_le {E S : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [StandardBorelSpace S]
    {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K)
    (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} {xStar : E} {κ σ_g L_g η₀ : ℝ}
    (hκ : 0 < κ) (hσ_g : 0 ≤ σ_g) (hL_g : 0 ≤ L_g) (hη₀ : 0 < η₀)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ σ_g)
    (hg_lip : ∀ u v s, ‖g u s - g v s‖ ≤ L_g * ‖u - v‖)
    (hmono : ∀ π : S → ℝ, IsInvariant K π →
      ∀ v : E, κ * ‖v - xStar‖ ^ 2 ≤ ⟪∑ t : S, π t • g v t, v - xStar⟫_ℝ)
    (hstep : η₀ * κ ≤ 1)
    (x₀ : E) :
    ∃ M_b L_b : ℝ, 0 ≤ M_b ∧ 0 ≤ L_b ∧ ∀ n : ℕ,
      let ν := markovTrajectoryMeasure (toKernel hK) μ
      let x := markovianSA g (fun _ ↦ η₀) x₀
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) ≤
        2 * (1 - κ * η₀) ^ n * (‖x₀ - xStar‖ ^ 2 + 2 * η₀ * ‖x₀ - xStar‖ * M_b) +
          4 * η₀ * (σ_g ^ 2 + M_b * σ_g) / κ +
          2 * η₀ ^ 2 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g + 8 * L_b ^ 2 * σ_g ^ 2 / κ) / κ +
          4 * η₀ ^ 2 * M_b ^ 2 := by
  classical
  obtain ⟨π, b, M_b, L_b, hπ, hM_b, hL_b, hb_m, hb_pois, hb_bd, hb_lip⟩ :=
    exists_vector_poisson_of_irreducible hK hI hσ_g hL_g hg_bound hg_lip
  have hg_cont (s : S) : Continuous fun v : E ↦ g v s :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_g, hL_g⟩) fun u v ↦ by
      change dist (g u s) (g v s) ≤ L_g * dist u v
      simpa only [dist_eq_norm] using hg_lip u v s).continuous
  have hg_m : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = fun p : E × S ↦ ∑ s : S, if p.2 = s then g p.1 s else 0 := by
      ext ⟨v, s⟩; simp [Finset.sum_ite_eq]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun s _ ↦
      Measurable.ite (measurable_snd (measurableSet_singleton s))
        ((hg_cont s).measurable.comp measurable_fst) measurable_const
  refine ⟨M_b, L_b, hM_b, hL_b, fun n ↦ ?_⟩
  have h := markovian_sa_poisson_const_step_mean_square_le (toKernel hK) μ
    (F := fun v ↦ ∑ t : S, π t • g v t) (b := b) (xStar := xStar)
    (κ := κ) (L_g := 0) (σ_g := σ_g) (M_b := M_b) (L_b := L_b) (η₀ := η₀)
    hκ le_rfl hσ_g hM_b hL_b hη₀ hg_m hb_m (hmono π hπ)
    (fun v s ↦ by simpa only [zero_mul, zero_add] using hg_bound v s)
    hb_pois hb_bd hb_lip (by simpa using hκ.le) hstep (by norm_num) x₀ n
  simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, mul_assoc] using h

/-- **End-to-end diminishing-step `O(1/T)` Markovian SA on irreducible finite chains (`8.03`,
`[srikant2019]`).**
Eliminates `hrec`, the supplied Poisson potential `b`, and the invariant distribution `π` by
composing `exists_vector_poisson_of_irreducible` with
`markovian_sa_poisson_diminishing_mean_square_le`.
Adapted; differs from [srikant2019] in formalization scope. -/
@[main_result, cite srikant2019 "Theorem 7, diminishing-step irreducible finite-chain Markovian SA"
  (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "O(1/T)")]
theorem markovian_sa_irreducible_diminishing_le {E S : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [StandardBorelSpace S]
    {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K)
    (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} {xStar : E} {κ σ_g L_g γ : ℝ}
    (hκ : 0 < κ) (hσ_g : 0 ≤ σ_g) (hL_g : 0 ≤ L_g) (hγ : 4 ≤ γ)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ σ_g)
    (hg_lip : ∀ u v s, ‖g u s - g v s‖ ≤ L_g * ‖u - v‖)
    (hmono : ∀ π : S → ℝ, IsInvariant K π →
      ∀ v : E, κ * ‖v - xStar‖ ^ 2 ≤ ⟪∑ t : S, π t • g v t, v - xStar⟫_ℝ)
    (x₀ : E) :
    ∃ M_b L_b : ℝ, 0 ≤ M_b ∧ 0 ≤ L_b ∧ ∀ n : ℕ,
      let ν := markovTrajectoryMeasure (toKernel hK) μ
      let η : ℕ → ℝ := fun k ↦ 2 / (κ * ((k : ℝ) + γ))
      let x := markovianSA g η x₀
      let C_inc : ℝ := 8 * (σ_g ^ 2 + M_b * σ_g) / κ ^ 2 +
        8 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g + 8 * L_b ^ 2 * σ_g ^ 2 / κ) / (κ ^ 3 * γ)
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) ≤
        8 * (γ - 1) * (γ - 2) * (‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b) /
            (((n : ℝ) + γ) ^ 2) +
          8 * C_inc / ((n : ℝ) + γ) + 4 * η n ^ 2 * M_b ^ 2 := by
  classical
  obtain ⟨π, b, M_b, L_b, hπ, hM_b, hL_b, hb_m, hb_pois, hb_bd, hb_lip⟩ :=
    exists_vector_poisson_of_irreducible hK hI hσ_g hL_g hg_bound hg_lip
  have hg_cont (s : S) : Continuous fun v : E ↦ g v s :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_g, hL_g⟩) fun u v ↦ by
      change dist (g u s) (g v s) ≤ L_g * dist u v
      simpa only [dist_eq_norm] using hg_lip u v s).continuous
  have hg_m : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = fun p : E × S ↦ ∑ s : S, if p.2 = s then g p.1 s else 0 := by
      ext ⟨v, s⟩; simp [Finset.sum_ite_eq]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun s _ ↦
      Measurable.ite (measurable_snd (measurableSet_singleton s))
        ((hg_cont s).measurable.comp measurable_fst) measurable_const
  refine ⟨M_b, L_b, hM_b, hL_b, fun n ↦ ?_⟩
  have h := markovian_sa_poisson_diminishing_mean_square_le (toKernel hK) μ
    (F := fun v ↦ ∑ t : S, π t • g v t) (b := b) (xStar := xStar)
    (κ := κ) (L_g := 0) (σ_g := σ_g) (M_b := M_b) (L_b := L_b) (γ := γ)
    hκ le_rfl hσ_g hM_b hL_b hγ hg_m hb_m (hmono π hπ)
    (fun v s ↦ by simpa only [zero_mul, zero_add] using hg_bound v s)
    hb_pois hb_bd hb_lip (by simpa using hκ.le) (by norm_num) x₀ n
  simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, mul_assoc] using h

end OptimizationDynamics.RL.MarkovianQLearningEndToEnd
