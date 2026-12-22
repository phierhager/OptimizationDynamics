/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import OptimizationDynamics.Foundations.Probability.Moments.HoeffdingRange
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Monte Carlo policy evaluation (`15.04`)

Formalizes episodic Monte Carlo policy evaluation on arbitrary probability spaces `(Ω, μ)`
`[sutton2018]`, `[hoeffding1963]`:

* `mc_policy_eval_unbiased_and_mse_le`: unbiasedness and exact `O(M² / n)` MSE bound for i.i.d.
  or uncorrelated episodic returns bounded in `[0, M]`.
* `mc_policy_eval_hoeffding_le`: finite-sample two-sided Hoeffding concentration
  `P(|V_n - v| ≥ ε) ≤ 2 exp(-2 n ε² / M²)` reusing `hoeffding_twoSided`.
* `mc_policy_eval_discounted_sample_complexity`: explicit discounted-horizon sample complexity
  `n ≥ (R_max / (1 - γ))² / (2 ε²) * log(2 / δ)` guaranteeing `P(|V_n - v| ≥ ε) ≤ δ`.
* `mc_incremental_update_eq_average`: exact pointwise equivalence between the incremental Monte
  Carlo update `V_{k+1} = V_k + (1 / (k + 1)) (G_k - V_k)` and the sample mean.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics.RL

/-- **Monte Carlo policy evaluation unbiasedness and MSE bound (`15.04`, [sutton2018]).**
For `n ≥ 1` episodic returns `G : Fin n → Ω → ℝ` on any measure space `(Ω, μ)` with common
expectation `v` (`∀ i, ∫ ω, G i ω ∂μ = v`), uncorrelated centered errors
(`∀ i ≠ j, ∫ ω, (G i ω - v) * (G j ω - v) ∂μ = 0`), and bounded variance
(`∀ i, ∫ ω, (G i ω - v) ^ 2 ∂μ ≤ σ²`), the Monte Carlo average `V_n ω = n⁻¹ ∑ i, G i ω` satisfies:
1. Exact unbiasedness: `∫ ω, V_n ω ∂μ = v`.
2. Exact MSE bound: `∫ ω, (V_n ω - v) ^ 2 ∂μ ≤ σ² / n`.
This differs from [sutton2018] by requiring only pairwise uncorrelatedness rather than full
independence, on an arbitrary measure space `(Ω, μ)`. -/
@[main_result, cite sutton2018 "Chapter 5, Monte Carlo policy evaluation unbiasedness and variance"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "σ² / n mean-square error")]
theorem mc_policy_eval_unbiased_and_mse_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (hn : 0 < n)
    (G : Fin n → Ω → ℝ) {v σsq : ℝ}
    (hG_int : ∀ i, Integrable (G i) μ)
    (hG_mean : ∀ i, ∫ ω, G i ω ∂μ = v)
    (hprod_int : ∀ i j, Integrable (fun ω ↦ (G i ω - v) * (G j ω - v)) μ)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, (G i ω - v) * (G j ω - v) ∂μ = 0)
    (hvar : ∀ i, ∫ ω, (G i ω - v) ^ 2 ∂μ ≤ σsq) :
    let Vn : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, G i ω
    (∫ ω, Vn ω ∂μ = v) ∧
    (∫ ω, (Vn ω - v) ^ 2 ∂μ ≤ σsq / n) := by
  intro Vn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean : ∫ ω, Vn ω ∂μ = v := by
    dsimp only [Vn]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hG_int i)]
    simp only [hG_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmse : ∫ ω, (Vn ω - v) ^ 2 ∂μ ≤ σsq / n := by
    have hrewrite : ∀ ω, (Vn ω - v) ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (G i ω - v) * (G j ω - v) := fun ω ↦ by
      have hdiff : Vn ω - v = (n : ℝ)⁻¹ * ∑ i : Fin n, (G i ω - v) := by
        dsimp only [Vn]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hdiff, mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hrewrite]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ
        (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j)]
    have hdiag : ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (G i ω - v) * (G j ω - v) ∂μ =
        ∑ i : Fin n, ∫ ω, (G i ω - v) ^ 2 ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (fun j _ ↦ hprod_int i j),
        Finset.sum_eq_single i (fun j _ hji ↦ huncorr i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hdiag]
    have hsum_le : ∑ i : Fin n, ∫ ω, (G i ω - v) ^ 2 ∂μ ≤ (n : ℝ) * σsq := by
      calc ∑ i : Fin n, ∫ ω, (G i ω - v) ^ 2 ∂μ
          ≤ ∑ _i : Fin n, σsq := Finset.sum_le_sum fun i _ ↦ hvar i
        _ = (n : ℝ) * σsq := by simp
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∫ ω, (G i ω - v) ^ 2 ∂μ
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * σsq) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = σsq / n := by field_simp [hn_pos.ne']
  exact ⟨hmean, hmse⟩

/-- **Monte Carlo finite-sample Hoeffding concentration (`15.04`, [hoeffding1963], [sutton2018]).**
For `n ≥ 1` independent episodic returns `G : Fin n → Ω → ℝ` lying in `[a, b]` almost surely
(`a < b`) with common mean `v`, the sample-average MC estimator satisfies for every `ε ≥ 0`:
`μ.real {ω | ε ≤ |V_n ω - v|} ≤ 2 * exp(-2 n ε² / (b - a)²)`.
This differs from [sutton2018] by giving the exact non-asymptotic exponential concentration bound
reusing `hoeffding_twoSided` on an arbitrary probability space `(Ω, μ)`. -/
@[main_result, cite hoeffding1963 "Theorem 2, (2.6), two-sided Hoeffding bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := highProbability)
    (rate := "2 exp(-2 n ε² / (b - a)²)")]
theorem mc_policy_eval_hoeffding_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {G : Fin n → Ω → ℝ} (hind : iIndepFun G μ)
    (hG_meas : ∀ i, AEMeasurable (G i) μ)
    {a b v ε : ℝ} (hε : 0 ≤ ε)
    (hab : ∀ i, ∀ᵐ ω ∂μ, G i ω ∈ Set.Icc a b)
    (hmean : ∀ i, ∫ ω, G i ω ∂μ = v) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, G i ω) - v|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := hoeffding_twoSided hind (s := Finset.univ) (fun i _ ↦ hG_meas i)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (fun i _ ↦ hab i) (mul_nonneg hn_pos.le hε)
  have hset : {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, G i ω) - v|} =
      {ω | (n : ℝ) * ε ≤ |∑ i : Fin n, (G i ω - ∫ x, G i x ∂μ)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, G i ω) - v) =
        (∑ i : Fin n, G i ω) - (n : ℝ) * v := by field_simp [hn_pos.ne']
    rw [← heq, abs_mul, abs_of_pos hn_pos]
    exact ⟨fun hle ↦ mul_le_mul_of_nonneg_left hle hn_pos.le,
      fun hle ↦ le_of_mul_le_mul_left hle hn_pos⟩
  rw [hset]
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 2
  by_cases hba : b - a = 0
  · simp [hba]
  · field_simp [hn_pos.ne', hba]

/-- **Discounted Monte Carlo sample complexity (`15.04`, [sutton2018]).**
For independent episodic returns bounded in `[0, R_max / (1 - γ)]` (`γ ∈ [0, 1)`, `R_max > 0`),
tolerance `ε > 0`, and failure probability `δ ∈ (0, 1]`, any sample count
`n ≥ ((R_max / (1 - γ)) ^ 2 / (2 * ε ^ 2)) * log (2 / δ)` guarantees
`μ.real {ω | ε ≤ |V_n ω - v|} ≤ δ`.
This differs from [sutton2018] by expressing the horizon-explicit `(1 - γ)⁻² ε⁻² log(2/δ)`
finite-sample guarantee directly from `mc_policy_eval_hoeffding_le`. -/
@[main_result, cite sutton2018 "Chapter 5, Monte Carlo sample complexity"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := highProbability)
    (rate := "((R_max / (1 - γ))² / (2 ε²)) log(2 / δ) episodes")]
theorem mc_policy_eval_discounted_sample_complexity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {G : Fin n → Ω → ℝ} (hind : iIndepFun G μ)
    (hG_meas : ∀ i, AEMeasurable (G i) μ)
    {Rmax γ v ε δ : ℝ} (hR : 0 < Rmax) (hγ : γ < 1)
    (hε : 0 < ε) (hδ0 : 0 < δ)
    (hab : ∀ i, ∀ᵐ ω ∂μ, G i ω ∈ Set.Icc 0 (Rmax / (1 - γ)))
    (hmean : ∀ i, ∫ ω, G i ω ∂μ = v)
    (hN : ((Rmax / (1 - γ)) ^ 2 / (2 * ε ^ 2)) * Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, G i ω) - v|} ≤ δ := by
  have hM : 0 < Rmax / (1 - γ) := div_pos hR (sub_pos.mpr hγ)
  have hhoeff := mc_policy_eval_hoeffding_le μ hn hind hG_meas hε.le hab hmean
  simp only [sub_zero] at hhoeff
  refine hhoeff.trans ?_
  have hexp_le : -2 * (n : ℝ) * ε ^ 2 / (Rmax / (1 - γ)) ^ 2 ≤ -Real.log (2 / δ) := by
    have hM2 : 0 < (Rmax / (1 - γ)) ^ 2 := sq_pos_of_pos hM
    have hmul : (Rmax / (1 - γ)) ^ 2 * Real.log (2 / δ) ≤ 2 * ε ^ 2 * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * ε ^ 2 by positivity)
      have hl : 2 * ε ^ 2 * ((Rmax / (1 - γ)) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ)) =
          (Rmax / (1 - γ)) ^ 2 * Real.log (2 / δ) := by field_simp [hε.ne']
      linarith
    rw [div_le_iff₀ hM2]
    linarith
  calc 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (Rmax / (1 - γ)) ^ 2)
      ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    _ = 2 * ((2 / δ)⁻¹) := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = δ := by field_simp [hδ0.ne']

/-- **Exact equivalence of incremental Monte Carlo update and sample average (`15.04`,
[sutton2018]).** For any return sequence `G : ℕ → ℝ` and initial value `v₀ : ℝ`, the incremental
update `V 0 = v₀`, `V (k + 1) = V k + (1 / (k + 1)) * (G k - V k)` equals the exact sample mean
`(1 / n) * ∑ k ∈ range n, G k` for every `n ≥ 1` (independent of `v₀`).
This differs from [sutton2018] by stating the exact pointwise algebraic identity for all `n ≥ 1`. -/
@[main_result, cite sutton2018 "Section 2.4, incremental sample-average implementation"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := ergodic)
    (rate := "exact equality to empirical return mean")]
theorem mc_incremental_update_eq_average (G : ℕ → ℝ) (v₀ : ℝ) :
    let V : ℕ → ℝ := Nat.rec v₀ fun k val ↦ val + ((k + 1 : ℝ)⁻¹) * (G k - val)
    ∀ {n : ℕ}, 0 < n → V n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, G k := by
  intro V n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [V]
    | succ m =>
      have ih' := ih (Nat.succ_pos m)
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (m + 1))
      dsimp only [V] at ih' ⊢
      rw [Finset.sum_range_succ, ih']
      push_cast at hm1 hm2 ⊢
      field_simp [hm1.ne', hm2.ne']
      ring

end OptimizationDynamics.RL
