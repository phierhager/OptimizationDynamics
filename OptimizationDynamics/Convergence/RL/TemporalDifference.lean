/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Adapted
import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Temporal-difference learning (`TD(0)`) convergence (`15.05`)

Formalizes `TD(0)` contraction, almost-sure Robbins–Monro convergence, constant-stepsize `L²`
tracking bounds, and tabular weighted `L²(d)` Markov kernel nonexpansiveness `[tsitsiklis1997]`,
`[robbins1971]`, `[sutton2018]`:

* `td0_expected_operator_contraction`: strong monotonicity
  `⟪g θ - g θ*, θ - θ*⟫ ≥ (1 - γ) ‖θ - θ*‖²`
  for any nonexpansive transition operator `P` on any real Hilbert space `H` (covering tabular
  `L²(d)` and infinite-dimensional linear function approximation simultaneously).
* `td0_tabular_l2_d_contraction`: exact weighted `L²(d)` nonexpansiveness of any row-stochastic
  finite Markov kernel `P` with stationary distribution `d`.
* `td0_robbins_monro_ae_convergence`: almost-sure convergence of `TD(0)` on any real inner product
  space `H` and any filtered probability space `(Ω, ℱ, μ)` under Robbins–Monro stepsizes,
  reusing `ae_tendsto_of_condExp_norm_sub_sq_le`.
* `td0_const_step_l2_rate`: non-asymptotic constant-stepsize geometric `L²` convergence to an
  `O(η A / (1 - γ))` noise ball.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace OptimizationDynamics.RL

/-! ### Part 1: Mean-path strong monotonicity and weighted `L²(d)` contraction -/

/-- **Expected `TD(0)` operator strong monotonicity (`15.05`, [tsitsiklis1997]).**
On any real inner product space `H`, for any nonexpansive linear transition operator `P : H →L[ℝ] H`
(`∀ v, ‖P v‖ ≤ ‖v‖`), discount `γ ∈ [0, 1)`, and target vector `r : H`, the expected `TD(0)` drift
`g(θ) = (θ - γ • P θ) - r` is `(1 - γ)`-strongly monotone:
`(1 - γ) * ‖θ₁ - θ₂‖ ^ 2 ≤ ⟪g θ₁ - g θ₂, θ₁ - θ₂⟫_ℝ`.
This differs from [tsitsiklis1997] by holding on arbitrary infinite-dimensional real inner product
spaces `H` (including weighted `L²(d)` and arbitrary linear function approximation subspaces). -/
@[main_result, cite tsitsiklis1997 "Lemma 1, TD(0) mean-path operator contraction"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)
    (rate := "(1 - γ)-strong monotonicity in L²(d)")]
theorem td0_expected_operator_contraction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (hP : ∀ v : H, ‖P v‖ ≤ ‖v‖) {γ : ℝ} (hγ0 : 0 ≤ γ) (r : H)
    (θ₁ θ₂ : H) :
    (1 - γ) * ‖θ₁ - θ₂‖ ^ 2 ≤
      inner ℝ (((θ₁ - γ • P θ₁) - r) - ((θ₂ - γ • P θ₂) - r)) (θ₁ - θ₂) := by
  have hdiff : ((θ₁ - γ • P θ₁) - r) - ((θ₂ - γ • P θ₂) - r) =
      (θ₁ - θ₂) - γ • P (θ₁ - θ₂) := by
    rw [map_sub, smul_sub]; abel
  rw [hdiff, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  have hcs : inner ℝ (P (θ₁ - θ₂)) (θ₁ - θ₂) ≤ ‖θ₁ - θ₂‖ ^ 2 := by
    calc inner ℝ (P (θ₁ - θ₂)) (θ₁ - θ₂)
        ≤ ‖P (θ₁ - θ₂)‖ * ‖θ₁ - θ₂‖ := real_inner_le_norm _ _
      _ ≤ ‖θ₁ - θ₂‖ * ‖θ₁ - θ₂‖ := mul_le_mul_of_nonneg_right (hP _) (norm_nonneg _)
      _ = ‖θ₁ - θ₂‖ ^ 2 := (sq _).symm
  nlinarith

/-- **Tabular Markov kernel weighted `L²(d)` nonexpansiveness (`15.05`, [tsitsiklis1997]).**
For any finite state space `S`, any row-stochastic transition matrix `P : S → S → ℝ`
(`∀ s s', 0 ≤ P s s'`, `∀ s, ∑ s', P s s' = 1`), and any stationary distribution `d : S → ℝ`
(`∀ s, 0 ≤ d s`, `∀ s', ∑ s, d s * P s s' = d s'`), the transition operator
`(P v) s = ∑ s', P s s' * v s'`
is nonexpansive in weighted `L²(d)`:
`∑ s, d s * (∑ s', P s s' * v s') ^ 2 ≤ ∑ s, d s * (v s) ^ 2`.
This differs from [tsitsiklis1997] by giving the exact self-contained Cauchy–Schwarz proof on
any finite state space `S` without requiring positivity of `d s`. -/
@[main_result, cite tsitsiklis1997 "Lemma 1, stationary L²(d) nonexpansiveness"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)
    (rate := "exact L²(d) nonexpansiveness of stationary kernel")]
theorem td0_tabular_l2_d_contraction {S : Type*} [Fintype S]
    (P : S → S → ℝ) (d : S → ℝ)
    (hP_nn : ∀ s s', 0 ≤ P s s') (hP_row : ∀ s, ∑ s', P s s' = 1)
    (hd_nn : ∀ s, 0 ≤ d s) (hd_stat : ∀ s', ∑ s, d s * P s s' = d s')
    (v : S → ℝ) :
    ∑ s : S, d s * (∑ s' : S, P s s' * v s') ^ 2 ≤ ∑ s : S, d s * (v s) ^ 2 := by
  have hjensen : ∀ s : S, (∑ s' : S, P s s' * v s') ^ 2 ≤ ∑ s' : S, P s s' * (v s') ^ 2 := by
    intro s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s' ↦ Real.sqrt (P s s')) (fun s' ↦ Real.sqrt (P s s') * v s')
    have h1 : ∑ s' : S, Real.sqrt (P s s') * (Real.sqrt (P s s') * v s') =
        ∑ s' : S, P s s' * v s' :=
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hP_nn s s')]
    have h2 : ∑ s' : S, (Real.sqrt (P s s')) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hP_nn s _)]; exact hP_row s
    have h3 : ∑ s' : S, (Real.sqrt (P s s') * v s') ^ 2 = ∑ s' : S, P s s' * (v s') ^ 2 :=
      Finset.sum_congr rfl fun s' _ ↦ by rw [mul_pow, Real.sq_sqrt (hP_nn s s')]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  calc ∑ s : S, d s * (∑ s' : S, P s s' * v s') ^ 2
      ≤ ∑ s : S, d s * ∑ s' : S, P s s' * (v s') ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hjensen s) (hd_nn s)
    _ = ∑ s' : S, (∑ s : S, d s * P s s') * (v s') ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ s' : S, d s' * (v s') ^ 2 := by
        simp_rw [hd_stat]

/-! ### Part 2: Robbins–Monro a.s. convergence and constant-stepsize `L²` bound -/

/-- **Almost-sure convergence of `TD(0)` under Robbins–Monro stepsizes (`15.05`, [tsitsiklis1997],
[robbins1971]).** On any real inner product space `H` and any filtered probability space
`(Ω, ℱ, μ)`, consider the `TD(0)` recursion `θ (n + 1) = θ n - η n • δ n` where `g : H → H` is
`κ`-strongly monotone at `θ*` (`κ > 0`, e.g. `κ = 1 - γ` from `td0_expected_operator_contraction`),
`μ[δ n | ℱ n] = g (θ n)` a.s., `μ[‖δ n‖² | ℱ n] ≤ A + B ‖θ n - θ*‖²` a.s., and `η n ≥ 0` satisfies
`∑ η n = ∞` and `∑ (η n)² < ∞`. Then `θ n → θ*` almost surely.
This differs from [tsitsiklis1997] by holding on arbitrary infinite-dimensional real inner product
spaces `H` via `ae_tendsto_of_condExp_norm_sub_sq_le`. -/
@[main_result, cite tsitsiklis1997 "Theorem 1, TD(0) almost-sure convergence"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "almost-sure convergence to projected Bellman fixed point")]
theorem td0_robbins_monro_ae_convergence {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ δ : ℕ → Ω → H} {g : H → H} {θstar : H} {η : ℕ → ℝ} {κ A B : ℝ}
    (hκ : 0 < κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη_nn : ∀ n, 0 ≤ η n) (hη_nsum : ¬ Summable η)
    (hη_sq : Summable (fun n ↦ (η n) ^ 2))
    (hθ_ad : StronglyAdapted ℱ θ)
    (hstep_eq : ∀ n ω, θ (n + 1) ω = θ n ω - η n • δ n ω)
    (hVi : ∀ n, Integrable (fun ω ↦ ‖θ n ω - θstar‖ ^ 2) μ)
    (hcross_int : ∀ n, Integrable (fun ω ↦ inner ℝ (θ n ω - θstar) (δ n ω)) μ)
    (hδ2_int : ∀ n, Integrable (fun ω ↦ ‖δ n ω‖ ^ 2) μ)
    (hstrong : ∀ θ', κ * ‖θ' - θstar‖ ^ 2 ≤ inner ℝ (g θ') (θ' - θstar))
    (hcross_ce : ∀ n,
      μ[fun ω ↦ inner ℝ (θ n ω - θstar) (δ n ω) | ℱ n] =ᵐ[μ]
        fun ω ↦ inner ℝ (θ n ω - θstar) (g (θ n ω)))
    (hvar_ce : ∀ n,
      μ[fun ω ↦ ‖δ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ A + B * ‖θ n ω - θstar‖ ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ n ω) atTop (𝓝 θstar) := by
  refine ae_tendsto_of_condExp_norm_sub_sq_le (ℱ := ℱ) hθ_ad hVi
    (a := fun n ↦ (η n) ^ 2 * B) (fun n ↦ mul_nonneg (sq_nonneg _) hB)
    (hη_sq.mul_right B)
    (b := fun n ↦ (η n) ^ 2 * A) (fun n ↦ mul_nonneg (sq_nonneg _) hA)
    (hη_sq.mul_right A)
    (γ := fun n ↦ 2 * κ * η n) (fun n ↦ mul_nonneg (by positivity) (hη_nn n))
    (fun hs ↦ hη_nsum (by
      have := hs.mul_left ((2 * κ)⁻¹)
      refine this.congr fun n ↦ ?_; field_simp [hκ.ne']))
    fun n ↦ ?_
  have hexp : ∀ ω, ‖θ (n + 1) ω - θstar‖ ^ 2 =
      ‖θ n ω - θstar‖ ^ 2 - 2 * η n * inner ℝ (θ n ω - θstar) (δ n ω) +
        (η n) ^ 2 * ‖δ n ω‖ ^ 2 := fun ω ↦ by
    rw [hstep_eq n ω, show θ n ω - η n • δ n ω - θstar = (θ n ω - θstar) - η n • δ n ω by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hη_nn n), mul_pow]
    ring
  simp_rw [hexp]
  have h1 : μ[fun ω ↦ ‖θ n ω - θstar‖ ^ 2 - 2 * η n * inner ℝ (θ n ω - θstar) (δ n ω) +
      (η n) ^ 2 * ‖δ n ω‖ ^ 2 | ℱ n] =ᵐ[μ]
      μ[fun ω ↦ ‖θ n ω - θstar‖ ^ 2 | ℱ n] -
        (2 * η n) • μ[fun ω ↦ inner ℝ (θ n ω - θstar) (δ n ω) | ℱ n] +
        ((η n) ^ 2) • μ[fun ω ↦ ‖δ n ω‖ ^ 2 | ℱ n] := by
    have hadd := condExp_add ((hVi n).sub ((hcross_int n).const_mul (2 * η n)))
      ((hδ2_int n).const_mul ((η n) ^ 2)) (ℱ n)
    have hsub := condExp_sub (hVi n) ((hcross_int n).const_mul (2 * η n)) (ℱ n)
    have hc1 := condExp_smul (2 * η n) (fun ω ↦ inner ℝ (θ n ω - θstar) (δ n ω)) (ℱ n) (μ := μ)
    have hc2 := condExp_smul ((η n) ^ 2) (fun ω ↦ ‖δ n ω‖ ^ 2) (ℱ n) (μ := μ)
    filter_upwards [hadd, hsub, hc1, hc2] with ω ha hs h1' h2'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs h1' h2' ⊢
    change μ[((fun ω ↦ ‖θ n ω - θstar‖ ^ 2) -
        fun ω ↦ 2 * η n * inner ℝ (θ n ω - θstar) (δ n ω)) +
        fun ω ↦ (η n) ^ 2 * ‖δ n ω‖ ^ 2 | ℱ n] ω = _
    rw [ha, hs]
    change _ - μ[(2 * η n) • fun ω ↦ inner ℝ (θ n ω - θstar) (δ n ω) | ℱ n] ω +
        μ[((η n) ^ 2) • fun ω ↦ ‖δ n ω‖ ^ 2 | ℱ n] ω = _
    rw [h1', h2']
  have hself : μ[fun ω ↦ ‖θ n ω - θstar‖ ^ 2 | ℱ n] = fun ω ↦ ‖θ n ω - θstar‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n)
      ((((hθ_ad n).sub stronglyMeasurable_const).norm).pow 2) (hVi n)
  filter_upwards [h1, hcross_ce n, hvar_ce n] with ω hlin hc hv
  rw [hself] at hlin
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hlin
  have hs := hstrong (θ n ω)
  rw [real_inner_comm] at hs
  nlinarith [hη_nn n, sq_nonneg (η n)]

/-- **Constant-stepsize `TD(0)` geometric `L²` tracking bound (`15.05`, [sutton2018]).**
On any normed additive commutative group `H` and any measure space `(Ω, μ)`, if the `TD(0)`
iteration `θ (n + 1) = θ n - η • δ n` with constant step size `η > 0` satisfies the mean-square
contraction `E[‖θ (n + 1) - θ*‖²] ≤ (1 - 2 η κ + η² B) * E[‖θ n - θ*‖²] + η² A` with
`0 < 2 η κ - η² B < 1` (i.e. `η < 2 κ / B`), then for every `n : ℕ`:
`E[‖θ n - θ*‖²] ≤ (1 - 2 η κ + η² B) ^ n * E[‖θ 0 - θ*‖²] + η * A / (2 * κ - η * B)`.
This differs from [sutton2018] by holding on arbitrary normed groups `H` with explicit
noise-ball radius `η * A / (2 * κ - η * B)`. -/
@[main_result, cite sutton2018 "Chapter 6, constant-step TD(0) convergence neighborhood"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "ρ^n E[‖θ₀ - θ*‖²] + η A / (2 κ - η B)")]
theorem td0_const_step_l2_rate {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H]
    (θ : ℕ → Ω → H) (θstar : H) {η κ A B : ℝ}
    (hη : 0 < η) (hA : 0 ≤ A) (hdenom : 0 < 2 * κ - η * B)
    (hρ0 : 0 ≤ 1 - 2 * η * κ + η ^ 2 * B)
    (hstep : ∀ n, ∫ ω, ‖θ (n + 1) ω - θstar‖ ^ 2 ∂μ ≤
      (1 - 2 * η * κ + η ^ 2 * B) * (∫ ω, ‖θ n ω - θstar‖ ^ 2 ∂μ) + η ^ 2 * A)
    (n : ℕ) :
    ∫ ω, ‖θ n ω - θstar‖ ^ 2 ∂μ ≤
      (1 - 2 * η * κ + η ^ 2 * B) ^ n * (∫ ω, ‖θ 0 ω - θstar‖ ^ 2 ∂μ) +
        η * A / (2 * κ - η * B) := by
  let ρ : ℝ := 1 - 2 * η * κ + η ^ 2 * B
  let C : ℝ := η * A / (2 * κ - η * B)
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg hη.le hA) hdenom.le
  have hfix : ρ * C + η ^ 2 * A = C := by
    dsimp only [ρ, C]
    field_simp [hdenom.ne']
    ring
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    calc ∫ ω, ‖θ (n + 1) ω - θstar‖ ^ 2 ∂μ
        ≤ ρ * (∫ ω, ‖θ n ω - θstar‖ ^ 2 ∂μ) + η ^ 2 * A := hstep n
      _ ≤ ρ * (ρ ^ n * (∫ ω, ‖θ 0 ω - θstar‖ ^ 2 ∂μ) + C) + η ^ 2 * A :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
      _ = ρ ^ (n + 1) * (∫ ω, ‖θ 0 ω - θstar‖ ^ 2 ∂μ) + (ρ * C + η ^ 2 * A) := by ring
      _ = ρ ^ (n + 1) * (∫ ω, ‖θ 0 ω - θstar‖ ^ 2 ∂μ) + C := by rw [hfix]

end OptimizationDynamics.RL
