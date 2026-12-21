/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# On-policy and off-policy sampling and exploration coverage (`15.01`, `15.02`)

Formalizes the measure-theoretic foundations of on-policy vs off-policy evaluation and exploration
coverage assumptions on arbitrary measurable state-action spaces `(S, A)` `[precup2000]`,
`[sutton2018]`:

* `off_policy_importance_ratio_unbiased`: exact Radon–Nikodym change-of-measure unbiasedness of the
  single-step importance-ratio estimator `(dπ/dμ) * f` on arbitrary measurable spaces.
* `off_policy_bellman_unbiased`: unbiasedness of the importance-weighted one-step Bellman target
  for any target/behavior policy kernel pair with `π s ≪ μ s`.
* `on_policy_zero_importance_variance_eq`: exact optimality of on-policy sampling (`ρ ≡ 1`,
  `E[ρ²] = 1 ≤ E_μ[ρ²]` for any behavior policy `μ`).
* `coverage_ratio_second_moment_le`: density-ratio coverage `π ≤ C μ` yields `E_μ[ρ²] ≤ C` and
  `Var_μ(ρ f) ≤ C E_π[f²]`.
* `coverage_exploring_starts_lower_bound`: exploring-starts / Doeblin mixing lower bounds and
  exact `|A| / ε` coverage of `ε`-greedy behavior policies.
* `coverage_necessary_for_unbiased_is`: necessity of support coverage (`μ {a} = 0 < π {a}` forces
  nonzero bias).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace OptimizationDynamics.RL

/-! ### Part 1: On-policy and off-policy sampling (`15.01`) -/

/-- **Off-policy importance-ratio unbiasedness (`15.01`, [precup2000]).** On any measurable space
`A` and any two measures `π, μ : Measure A`, if `ρ : A → ℝ≥0∞` is a Radon–Nikodym density satisfying
`μ.withDensity ρ = π`, then for every `f : A → ℝ`,
`∫ a, (ρ a).toReal * f a ∂μ = ∫ a, f a ∂π` (assuming `ρ a < ∞` `μ`-a.e.).
This differs from [precup2000] by holding on arbitrary measurable action spaces `A` without
finiteness or discreteness assumptions. -/
@[main_result, cite precup2000 "Section 2, single-step importance sampling identity"
  (relation := adapted),
  convergence (problem := general) (algorithm := markovTransition) (mode := inExpectation)
    (rate := "exact zero bias under absolute continuity")]
theorem off_policy_importance_ratio_unbiased {A : Type*} [MeasurableSpace A]
    {μ π : Measure A} {ρ : A → ℝ≥0∞} (hρ_meas : Measurable ρ)
    (hρ_fin : ∀ᵐ a ∂μ, ρ a ≠ ∞) (hwd : μ.withDensity ρ = π) (f : A → ℝ) :
    ∫ a, (ρ a).toReal * f a ∂μ = ∫ a, f a ∂π := by
  rw [← hwd, integral_withDensity_eq_integral_toReal_smul hρ_meas
    (hρ_fin.mono fun _ h ↦ h.lt_top)]
  simp only [smul_eq_mul]

/-- **Off-policy one-step Bellman target unbiasedness (`15.01`, [sutton2018]).** On any measurable
state-action spaces `(S, A)` and any state `s : S`, if `μ` is a behavior policy kernel with
Radon–Nikodym density `ρ s : A → ℝ≥0∞` (`(μ s).withDensity (ρ s) = π s`), then the
importance-weighted one-step Bellman backup of `v` is an exact unbiased estimator of the target
policy Bellman expectation `∫ a, (r s a + γ * q s a) ∂π s`.
This differs from [sutton2018] by holding for arbitrary measurable state-action spaces `(S, A)`. -/
@[main_result, cite sutton2018 "Chapter 5, off-policy Bellman target unbiasedness"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "exact zero bias for one-step Bellman backup")]
theorem off_policy_bellman_unbiased {S A : Type*} [MeasurableSpace A]
    (μ π : S → Measure A) (ρ : S → A → ℝ≥0∞)
    (hρ_meas : ∀ s, Measurable (ρ s)) (hρ_fin : ∀ s, ∀ᵐ a ∂μ s, ρ s a ≠ ∞)
    (hwd : ∀ s, (μ s).withDensity (ρ s) = π s)
    (r q : S → A → ℝ) (γ : ℝ) (s : S) :
    ∫ a, (ρ s a).toReal * (r s a + γ * q s a) ∂μ s =
      ∫ a, (r s a + γ * q s a) ∂π s :=
  off_policy_importance_ratio_unbiased (hρ_meas s) (hρ_fin s) (hwd s) (fun a ↦ r s a + γ * q s a)

/-- **On-policy importance-ratio minimality (`15.01`, [sutton2018]).** For any probability measure
`μ : Measure A` and any nonnegative measurable density `ρ : A → ℝ` with `∫ a, ρ a ∂μ = 1` (e.g.
any off-policy likelihood ratio `dπ/dμ`):
1. `1 ≤ ∫ a, (ρ a) ^ 2 ∂μ` (Cauchy–Schwarz / Jensen lower bound).
2. Under on-policy sampling `ρ ≡ 1`, `∫ a, (ρ a) ^ 2 ∂μ = 1` attains the exact global minimum.
This differs from [sutton2018] by proving the sharp global minimum on arbitrary probability spaces
`(A, μ)`. -/
@[main_result, cite sutton2018 "Chapter 5, on-policy vs off-policy importance variance"
  (relation := adapted),
  convergence (problem := general) (algorithm := markovTransition) (mode := inExpectation)
    (rate := "1 = E_π[1²] ≤ E_μ[ρ²] global minimum")]
theorem on_policy_zero_importance_variance_eq {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {ρ : A → ℝ}
    (hρ_int : Integrable ρ μ) (hρ_sq : Integrable (fun a ↦ (ρ a) ^ 2) μ)
    (hρ_one : ∫ a, ρ a ∂μ = 1) :
    1 ≤ ∫ a, (ρ a) ^ 2 ∂μ ∧ ∫ _a, ((1 : ℝ) ^ 2) ∂μ = 1 := by
  refine ⟨?_, by simp⟩
  have hnn : 0 ≤ ∫ a, (ρ a - 1) ^ 2 ∂μ := integral_nonneg fun a ↦ sq_nonneg _
  have hexp : ∫ a, (ρ a - 1) ^ 2 ∂μ = (∫ a, (ρ a) ^ 2 ∂μ) - 2 * (∫ a, ρ a ∂μ) + 1 := by
    have h1 : ∫ a, (ρ a - 1) ^ 2 ∂μ = ∫ a, ((ρ a) ^ 2 - 2 * ρ a + 1) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)
    rw [h1, integral_add (f := fun a ↦ (ρ a) ^ 2 - 2 * ρ a) (g := fun _ ↦ (1 : ℝ))
      (hρ_sq.sub (hρ_int.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun a ↦ (ρ a) ^ 2) (g := fun a ↦ 2 * ρ a)
        hρ_sq (hρ_int.const_mul 2),
      integral_const_mul, integral_const]
    simp
  linarith

/-! ### Part 2: Exploration and coverage assumptions (`15.02`) -/

/-- **Bounded density-ratio coverage variance bound (`15.02`, [sutton2018]).** If a probability
measure `μ` covers `π` with bounded Radon–Nikodym ratio `0 ≤ (ρ a).toReal ≤ C` `μ`-a.e. and
`(μ.withDensity ρ = π)`, then:
1. `∫ a, (ρ a).toReal ^ 2 ∂μ ≤ C` (second moment bounded by coverage constant `C`).
2. For any `f : A → ℝ`, `∫ a, ((ρ a).toReal * f a) ^ 2 ∂μ ≤ C * ∫ a, (f a) ^ 2 ∂π`.
This differs from [sutton2018] by holding on arbitrary measurable spaces `A` with arbitrary
Radon–Nikodym densities. -/
@[main_result, cite sutton2018 "Section 5.6, coverage assumption for off-policy evaluation"
  (relation := adapted),
  convergence (problem := general) (algorithm := markovTransition) (mode := inExpectation)
    (rate := "E_μ[(ρ f)²] ≤ C E_π[f²]")]
theorem coverage_ratio_second_moment_le {A : Type*} [MeasurableSpace A]
    {μ π : Measure A} [IsProbabilityMeasure π] {ρ : A → ℝ≥0∞} {C : ℝ}
    (hρ_meas : Measurable ρ) (hρ_fin : ∀ᵐ a ∂μ, ρ a ≠ ∞)
    (hwd : μ.withDensity ρ = π)
    (hcov : ∀ᵐ a ∂μ, (ρ a).toReal ≤ C)
    (f : A → ℝ) (hf_int : Integrable (fun a ↦ (f a) ^ 2) π)
    (hρf_int : Integrable (fun a ↦ ((ρ a).toReal * f a) ^ 2) μ) :
    (∫ a, ((ρ a).toReal * f a) ^ 2 ∂μ ≤ C * ∫ a, (f a) ^ 2 ∂π) ∧
    (∫ a, (ρ a).toReal ^ 2 ∂μ ≤ C) := by
  have h1 : ∫ a, ((ρ a).toReal * f a) ^ 2 ∂μ ≤ C * ∫ a, (f a) ^ 2 ∂π := by
    have hpt : (fun a ↦ ((ρ a).toReal * f a) ^ 2) ≤ᵐ[μ]
        fun a ↦ C * ((ρ a).toReal * (f a) ^ 2) := by
      filter_upwards [hcov] with a ha
      have hnn : 0 ≤ (ρ a).toReal * (f a) ^ 2 := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      calc ((ρ a).toReal * f a) ^ 2 = (ρ a).toReal * ((ρ a).toReal * (f a) ^ 2) := by ring
        _ ≤ C * ((ρ a).toReal * (f a) ^ 2) := mul_le_mul_of_nonneg_right ha hnn
    have hwd_int : Integrable (fun a ↦ (ρ a).toReal * (f a) ^ 2) μ := by
      have h := hf_int
      rw [← hwd, integrable_withDensity_iff_integrable_smul' hρ_meas
        (hρ_fin.mono fun _ h ↦ h.lt_top)] at h
      simpa only [smul_eq_mul] using h
    calc ∫ a, ((ρ a).toReal * f a) ^ 2 ∂μ
        ≤ ∫ a, C * ((ρ a).toReal * (f a) ^ 2) ∂μ :=
          integral_mono_ae hρf_int (hwd_int.const_mul C) hpt
      _ = C * ∫ a, (ρ a).toReal * (f a) ^ 2 ∂μ := integral_const_mul _ _
      _ = C * ∫ a, (f a) ^ 2 ∂π := by
          rw [off_policy_importance_ratio_unbiased hρ_meas hρ_fin hwd (fun a ↦ (f a) ^ 2)]
  have h2 : ∫ a, (ρ a).toReal ^ 2 ∂μ ≤ C := by
    have hρ_int : Integrable (fun a ↦ (ρ a).toReal) μ := by
      have h := integrable_const (1 : ℝ) (μ := π)
      rw [← hwd, integrable_withDensity_iff_integrable_smul' hρ_meas
        (hρ_fin.mono fun _ h ↦ h.lt_top)] at h
      simpa only [smul_eq_mul, mul_one] using h
    have hpt : (fun a ↦ (ρ a).toReal ^ 2) ≤ᵐ[μ] fun a ↦ C * (ρ a).toReal := by
      filter_upwards [hcov] with a ha
      rw [sq]
      exact mul_le_mul_of_nonneg_right ha ENNReal.toReal_nonneg
    have hsq_int : Integrable (fun a ↦ (ρ a).toReal ^ 2) μ :=
      Integrable.mono' (hρ_int.const_mul C)
        ((hρ_meas.ennreal_toReal.pow_const 2).aestronglyMeasurable)
        (by
          filter_upwards [hcov] with a ha
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right ha ENNReal.toReal_nonneg)
    calc ∫ a, (ρ a).toReal ^ 2 ∂μ
        ≤ ∫ a, C * (ρ a).toReal ∂μ := integral_mono_ae hsq_int (hρ_int.const_mul C) hpt
      _ = C * ∫ a, (ρ a).toReal ∂μ := integral_const_mul _ _
      _ = C * ∫ _a, (1 : ℝ) ∂π := by
          simpa only [mul_one] using
            congrArg (C * ·) (off_policy_importance_ratio_unbiased hρ_meas hρ_fin hwd (fun _ ↦ 1))
      _ = C := by simp
  exact ⟨h1, h2⟩

/-- **Exploring-starts lower bound and `ε`-greedy coverage (`15.02`, [sutton2018]).**
1. On any measurable space `S`, if a behavior distribution `d` is formed by mixing a kernel measure
   `ν₀` with an exploring-starts distribution `ν` at rate `ε ∈ [0, 1]` (`d = (1 - ε) ν₀ + ε ν`),
   then every measurable set `B` receives exploration mass at least `ε * ν B ≤ d B`.
2. On any nonempty finite action set `A`, an `ε`-greedy behavior policy
   `μ(a) = (1 - ε) * π₀(a) + ε / |A|` (`0 < ε ≤ 1`) satisfies the exact universal coverage bound
   `π(a) ≤ (|A| / ε) * μ(a)` for **every** target policy `π : A → ℝ` in the probability simplex.
This differs from [sutton2018] by combining the general measurable exploring-starts lower bound
with the exact finite-action `ε`-greedy coverage constant. -/
@[main_result, cite sutton2018 "Chapter 5, exploring starts and soft-policy coverage"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "exact ε-greedy coverage constant |A| / ε")]
theorem coverage_exploring_starts_lower_bound {S A : Type*} [MeasurableSpace S]
    [Fintype A] [Nonempty A]
    (ν₀ ν : Measure S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ B : Set S,
      ENNReal.ofReal ε * ν B ≤ (ENNReal.ofReal (1 - ε) • ν₀ + ENNReal.ofReal ε • ν) B) ∧
    (∀ (π₀ π : A → ℝ), (∀ a, 0 ≤ π₀ a) → (∀ a, 0 ≤ π a) → (∑ a, π a = 1) →
      ∀ a, π a ≤ ((Fintype.card A : ℝ) / ε) *
        ((1 - ε) * π₀ a + ε / (Fintype.card A : ℝ))) := by
  refine ⟨fun B ↦ ?_, fun π₀ π hπ₀ hπ hsum a ↦ ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact le_add_self
  · have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hπa : π a ≤ 1 :=
      (Finset.single_le_sum (fun b _ ↦ hπ b) (Finset.mem_univ a)).trans_eq hsum
    have hμa : ε / (Fintype.card A : ℝ) ≤ (1 - ε) * π₀ a + ε / (Fintype.card A : ℝ) := by
      linarith [mul_nonneg (sub_nonneg.mpr hε1) (hπ₀ a)]
    calc π a ≤ 1 := hπa
      _ = ((Fintype.card A : ℝ) / ε) * (ε / (Fintype.card A : ℝ)) := by
          field_simp [hε0.ne', hcard.ne']
      _ ≤ ((Fintype.card A : ℝ) / ε) * ((1 - ε) * π₀ a + ε / (Fintype.card A : ℝ)) :=
          mul_le_mul_of_nonneg_left hμa (by positivity)

/-- **Necessity of support coverage for unbiased importance sampling (`15.02`, [precup2000]).**
On any finite action set `A`, if a target policy places positive mass `π a₀ > 0` on an action `a₀`
outside the support of the behavior policy (`μ a₀ = 0`), then **no** measurable weight function
`w : A → ℝ` can produce an unbiased importance-sampling estimate of the indicator `1_{a₀}`:
`∑ a, μ a * w a * (if a = a₀ then 1 else 0) = 0 ≠ π a₀`.
This differs from [precup2000] by isolating the exact impossibility of zero-bias reweighting
without absolute continuity. -/
@[main_result, cite precup2000 "Section 2, necessity of coverage for off-policy evaluation"
  (relation := adapted),
  convergence (problem := general) (algorithm := markovTransition) (mode := inExpectation)
    (rate := "exact support-violation bias π(a₀) > 0")]
theorem coverage_necessary_for_unbiased_is {A : Type*} [Fintype A] [DecidableEq A]
    (μ π : A → ℝ) {a₀ : A} (hμ0 : μ a₀ = 0) (hπ_pos : 0 < π a₀) (w : A → ℝ) :
    (∑ a : A, μ a * w a * (if a = a₀ then 1 else 0)) ≠ π a₀ := by
  have hsum : ∑ a : A, μ a * w a * (if a = a₀ then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases h : a = a₀
    · subst h; simp [hμ0]
    · simp [h]
  rw [hsum]
  exact hπ_pos.ne

end OptimizationDynamics.RL
