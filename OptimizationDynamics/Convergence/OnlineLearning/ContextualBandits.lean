/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.OnlineLearning.Exp3IX
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Contextual bandits: EXP4, EXP4-IX high-probability regret, and regression reduction (`12.14`)

This module formalizes **EXP4** [auer2002], **EXP4-IX / EXP4.P-style high-probability contextual
bandit regret** [beygelzimer2011] [neu2015], and an importance-weighted regression-oracle
reduction, reusing `exp3IXEst`, `exp3IXWeight`, `exp3IXPolicy`, and `exp3ix_estimated_regret_le`
from `Exp3IX.lean` without duplication:

1. **EXP4 definitions**: `exp4ActionProb` (`p_t(a) = ∑_π q_t(π) ξ_t(π)(a)`),
   `exp4PolicyEst` (`r̂_t(π) = ∑_a ξ_t(π)(a) ℓ̂_t(a)`), and `exp4PolicyDist`.
2. **EXP4 estimated & expected regret (`exp4_estimated_regret_le`, `exp4_expected_regret_le`,
   `[auer2002]`)**: Reusing `exp3ix_estimated_regret_le` on the policy simplex `Fin N`, together
   with the exact second-moment identity `E_t[∑_π q_t(π) r̂_t(π)²] ≤ ∑_a ℓ_t(a)² ≤ K`, giving the
   exact `O(√(K T log |Π|))` expected regret bound (`exp4_sqrt_expected_regret_le`).
3. **EXP4-IX high-probability contextual regret (`exp4_ix_high_prob_regret_le`,
   `[beygelzimer2011]`, `[neu2015]`)**: By Jensen's inequality on `exp` and `exp3ix_lemma1_mgf`,
   the IX policy loss estimates satisfy `E_t[exp(η (r̂_t(π) - r_t(π)))] ≤ 1` for every policy `π`,
   yielding simultaneous `O(√(K T log(|Π| / δ)) + K log(|Π| / δ))` high-probability regret over all
   `π ∈ Π`.
4. **Importance-weighted regression-oracle reduction (`contextual_bandit_iw_reg_reduction`)**:
   Converts squared importance-weighted prediction error of a regression oracle under minimum
   exploration probability `p_min > 0` into contextual-bandit regret against any policy `π ∈ Π`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace OptimizationDynamics.OnlineLearning

section Definitions

/-- Action sampling distribution induced by policy weights `q : Fin N → ℝ` and policy action
recommendations `ξ : Fin N → Fin K → ℝ`. -/
def exp4ActionProb {N K : ℕ} (q : Fin N → ℝ) (ξ : Fin N → Fin K → ℝ) (a : Fin K) : ℝ :=
  ∑ π : Fin N, q π * ξ π a

/-- Estimated policy loss `r̂(π) = ∑_a ξ(π, a) * ℓhat(a)` under action loss estimate `ℓhat`. -/
def exp4PolicyEst {N K : ℕ} (ξ : Fin N → Fin K → ℝ) (ℓhat : Fin K → ℝ) (π : Fin N) : ℝ :=
  ∑ a : Fin K, ξ π a * ℓhat a

@[folklore, nolint taxonomy]
theorem exp4ActionProb_nonneg {N K : ℕ} {q : Fin N → ℝ} {ξ : Fin N → Fin K → ℝ}
    (hq : ∀ π, 0 ≤ q π) (hξ : ∀ π a, 0 ≤ ξ π a) (a : Fin K) :
    0 ≤ exp4ActionProb q ξ a :=
  Finset.sum_nonneg fun π _ ↦ mul_nonneg (hq π) (hξ π a)

@[folklore, nolint taxonomy]
theorem sum_exp4ActionProb_eq_one {N K : ℕ} {q : Fin N → ℝ} {ξ : Fin N → Fin K → ℝ}
    (hq : ∑ π : Fin N, q π = 1) (hξ : ∀ π, ∑ a : Fin K, ξ π a = 1) :
    ∑ a : Fin K, exp4ActionProb q ξ a = 1 := by
  simp only [exp4ActionProb]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hξ, mul_one]
  exact hq

@[folklore, nolint taxonomy]
theorem exp4_policy_loss_swap {N K : ℕ} (q : Fin N → ℝ) (ξ : Fin N → Fin K → ℝ)
    (ℓ : Fin K → ℝ) :
    ∑ π : Fin N, q π * exp4PolicyEst ξ ℓ π =
      ∑ a : Fin K, exp4ActionProb q ξ a * ℓ a := by
  simp only [exp4PolicyEst, exp4ActionProb, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun π _ ↦ by ring

@[folklore, nolint taxonomy]
theorem exp4_policy_est_sq_le {N K : ℕ} {ξ : Fin N → Fin K → ℝ} {ℓhat : Fin K → ℝ}
    (hξ_nn : ∀ π a, 0 ≤ ξ π a) (hξ_sum : ∀ π, ∑ a : Fin K, ξ π a = 1) (π : Fin N) :
    (exp4PolicyEst ξ ℓhat π) ^ 2 ≤ ∑ a : Fin K, ξ π a * (ℓhat a) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin K ↦ Real.sqrt (ξ π a)) (fun a : Fin K ↦ Real.sqrt (ξ π a) * ℓhat a)
  have hleft : ∑ a : Fin K, Real.sqrt (ξ π a) * (Real.sqrt (ξ π a) * ℓhat a) =
      exp4PolicyEst ξ ℓhat π := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hξ_nn π a)]
  have hr1 : ∑ a : Fin K, (Real.sqrt (ξ π a)) ^ 2 = 1 := by
    simpa only [Real.sq_sqrt (hξ_nn π _)] using hξ_sum π
  have hr2 : ∑ a : Fin K, (Real.sqrt (ξ π a) * ℓhat a) ^ 2 =
      ∑ a : Fin K, ξ π a * (ℓhat a) ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [mul_pow, Real.sq_sqrt (hξ_nn π a)]
  rw [hleft, hr1, hr2, one_mul] at h
  exact h

end Definitions

section EXP4Expected

/-- **EXP4 deterministic estimated-loss regret bound (`12.14`, `[auer2002]`).**
Running exponential weights (`exp3IXPolicy`) over `N` policies with policy loss estimates
`rhat t π = ∑_a ξ t π a * ℓhat t a` yields:
`∑_{t<T} ∑_a p_t(a) ℓhat_t(a) - ∑_{t<T} ∑_a ξ_t(π*, a) ℓhat_t(a)
  ≤ log N / η + (η / 2) ∑_{t<T} ∑_a p_t(a) (ℓhat_t(a))²`.

Adapted from [auer2002]; differs from the paper's proof by reusing `exp3ix_estimated_regret_le`
on the policy simplex and applying Jensen's inequality to each policy's action mixture. -/
@[main_result, cite auer2002 "Theorem 7.1, EXP4 potential bound" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp4_estimated_regret_le {N K : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    {ξ : ℕ → Fin N → Fin K → ℝ} {ℓhat : ℕ → Fin K → ℝ}
    (hξ_nn : ∀ t π a, 0 ≤ ξ t π a)
    (hξ_sum : ∀ t π, ∑ a : Fin K, ξ t π a = 1)
    (hℓ_nn : ∀ t a, 0 ≤ ℓhat t a)
    (T : ℕ) (πStar : Fin N) :
    let rhat : ℕ → Fin N → ℝ := fun t π ↦ exp4PolicyEst (ξ t) (ℓhat t) π
    let p : ℕ → Fin K → ℝ := fun t a ↦ exp4ActionProb (exp3IXPolicy η rhat t) (ξ t) a
    (∑ t ∈ range T, ∑ a : Fin K, p t a * ℓhat t a) -
      (∑ t ∈ range T, rhat t πStar) ≤
      Real.log N / η + (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, p t a * (ℓhat t a) ^ 2 := by
  intro rhat p
  have hrhat_nn : ∀ t π, 0 ≤ rhat t π := fun t π ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hξ_nn t π a) (hℓ_nn t a)
  have hdet := exp3ix_estimated_regret_le hN hη hrhat_nn T πStar
  have hlhs : ∑ t ∈ range T, ∑ π : Fin N, exp3IXPolicy η rhat t π * rhat t π =
      ∑ t ∈ range T, ∑ a : Fin K, p t a * ℓhat t a :=
    Finset.sum_congr rfl fun t _ ↦ exp4_policy_loss_swap _ _ _
  have hsq : ∑ t ∈ range T, ∑ π : Fin N, exp3IXPolicy η rhat t π * (rhat t π) ^ 2 ≤
      ∑ t ∈ range T, ∑ a : Fin K, p t a * (ℓhat t a) ^ 2 := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    calc ∑ π : Fin N, exp3IXPolicy η rhat t π * (rhat t π) ^ 2
        ≤ ∑ π : Fin N, exp3IXPolicy η rhat t π * ∑ a : Fin K, ξ t π a * (ℓhat t a) ^ 2 :=
          Finset.sum_le_sum fun π _ ↦
            mul_le_mul_of_nonneg_left
              (exp4_policy_est_sq_le (hξ_nn t) (hξ_sum t) π)
              (exp3IXPolicy_nonneg η rhat t π)
      _ = ∑ a : Fin K, p t a * (ℓhat t a) ^ 2 :=
          exp4_policy_loss_swap _ _ _
  have hsq_half :
      (η / 2) * ∑ t ∈ range T, ∑ π : Fin N, exp3IXPolicy η rhat t π * (rhat t π) ^ 2 ≤
      (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, p t a * (ℓhat t a) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith [hdet, hlhs, hsq_half]

/-- **EXP4 expected regret bound (`12.14`, `[auer2002]`).**
On any sequential probability space `(Ω, mΩ, μ, ℱ)`, given `N` policies recommending action
distributions `ξ_t(π) ∈ Δ(K)` and losses `ℓ_t(a) ∈ [0, 1]`, if the action-loss estimates `ℓ̂_t(a)`
satisfy unbiasedness `μ[ℓ̂_t(a) | ℱ_t] = ℓ_t(a)` and conditional second-moment bound
`μ[p_t(a) (ℓ̂_t(a))² | ℱ_t] ≤ ℓ_t(a)²`, then for every fixed policy `πStar : Fin N`:
`E[∑_{t<T} ∑_a p_t(a) ℓ_t(a) - ∑_{t<T} ∑_a ξ_t(πStar, a) ℓ_t(a)] ≤ log N / η + (η / 2) * K * T`.

Adapted from [auer2002]; differs from the paper's proof by phrasing the conditional unbiasedness
and variance conditions directly on an arbitrary filtered probability space `(Ω, ℱ, μ)`. -/
@[main_result, cite auer2002 "Theorem 7.1, EXP4 expected regret" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := inExpectation)]
theorem exp4_expected_regret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {N K : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    {ξ : ℕ → Ω → Fin N → Fin K → ℝ} {ℓ ℓhat : ℕ → Ω → Fin K → ℝ}
    (hξ_nn : ∀ t ω π a, 0 ≤ ξ t ω π a)
    (hξ_sum : ∀ t ω π, ∑ a : Fin K, ξ t ω π a = 1)
    (hℓ : ∀ t ω a, ℓ t ω a ∈ Icc (0 : ℝ) 1)
    (hℓhat_nn : ∀ t ω a, 0 ≤ ℓhat t ω a)
    (hp_meas : ∀ t a,
      let p : Ω → ℝ := fun ω ↦ exp4ActionProb
        (exp3IXPolicy η (fun s π ↦ exp4PolicyEst (ξ s ω) (ℓhat s ω) π) t) (ξ t ω) a
      StronglyMeasurable[ℱ t] p)
    (hξ_meas : ∀ t π a, StronglyMeasurable[ℱ t] (fun ω ↦ ξ t ω π a))
    (hint_lhs : ∀ t a,
      Integrable (fun ω ↦ exp4ActionProb
        (exp3IXPolicy η (fun s π ↦ exp4PolicyEst (ξ s ω) (ℓhat s ω) π) t) (ξ t ω) a *
          ℓhat t ω a) μ)
    (hint_ℓhat : ∀ t a, Integrable (fun ω ↦ ℓhat t ω a) μ)
    (hint_rhs : ∀ t π a, Integrable (fun ω ↦ ξ t ω π a * ℓhat t ω a) μ)
    (hint_sq : ∀ t a,
      Integrable (fun ω ↦ exp4ActionProb
        (exp3IXPolicy η (fun s π ↦ exp4PolicyEst (ξ s ω) (ℓhat s ω) π) t) (ξ t ω) a *
          (ℓhat t ω a) ^ 2) μ)
    (hunbias : ∀ t a, μ[fun ω ↦ ℓhat t ω a | ℱ t] =ᵐ[μ] fun ω ↦ ℓ t ω a)
    (hℓ_meas : ∀ t a, StronglyMeasurable[ℱ t] (fun ω ↦ ℓ t ω a))
    (hsec : ∀ t a,
      μ[fun ω ↦ exp4ActionProb
        (exp3IXPolicy η (fun s π ↦ exp4PolicyEst (ξ s ω) (ℓhat s ω) π) t) (ξ t ω) a *
          (ℓhat t ω a) ^ 2 | ℱ t] ≤ᵐ[μ] fun ω ↦ (ℓ t ω a) ^ 2)
    (T : ℕ) (πStar : Fin N) :
    let p : ℕ → Ω → Fin K → ℝ := fun t ω a ↦ exp4ActionProb
      (exp3IXPolicy η (fun s π ↦ exp4PolicyEst (ξ s ω) (ℓhat s ω) π) t) (ξ t ω) a
    ∫ ω, ((∑ t ∈ range T, ∑ a : Fin K, p t ω a * ℓ t ω a) -
      (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a)) ∂μ ≤
      Real.log N / η + (η / 2) * (K : ℝ) * (T : ℝ) := by
  intro p
  have hpt : ∀ ω, (∑ t ∈ range T, ∑ a : Fin K, p t ω a * ℓhat t ω a) -
      (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓhat t ω a) ≤
      Real.log N / η + (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, p t ω a * (ℓhat t ω a) ^ 2 :=
    fun ω ↦ exp4_estimated_regret_le hN hη (fun t ↦ hξ_nn t ω) (fun t ↦ hξ_sum t ω)
      (fun t ↦ hℓhat_nn t ω) T πStar
  have hint_pℓ : ∀ t a, Integrable (fun ω ↦ p t ω a * ℓ t ω a) μ := fun t a ↦ by
    refine Integrable.of_bound
      (((hp_meas t a).mono (ℱ.le t)).mul ((hℓ_meas t a).mono (ℱ.le t))).aestronglyMeasurable 1 ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hp0 : 0 ≤ p t ω a := exp4ActionProb_nonneg
      (fun π ↦ exp3IXPolicy_nonneg η _ t π) (fun π ↦ hξ_nn t ω π) a
    have hp1 : p t ω a ≤ 1 := by
      calc p t ω a ≤ ∑ b : Fin K, p t ω b :=
            Finset.single_le_sum (fun b _ ↦ exp4ActionProb_nonneg
              (fun π ↦ exp3IXPolicy_nonneg η _ t π) (fun π ↦ hξ_nn t ω π) b) (mem_univ a)
        _ = 1 := sum_exp4ActionProb_eq_one (sum_exp3IXPolicy_eq_one hN η _ t) (hξ_sum t ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (hℓ t ω a).1)]
    nlinarith [(hℓ t ω a).2]
  have hint_ξℓ : ∀ t a, Integrable (fun ω ↦ ξ t ω πStar a * ℓ t ω a) μ := fun t a ↦ by
    refine Integrable.of_bound
      (((hξ_meas t πStar a).mono (ℱ.le t)).mul ((hℓ_meas t a).mono (ℱ.le t))).aestronglyMeasurable
      1 ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hξ0 : 0 ≤ ξ t ω πStar a := hξ_nn t ω πStar a
    have hξ1 : ξ t ω πStar a ≤ 1 := by
      calc ξ t ω πStar a ≤ ∑ b : Fin K, ξ t ω πStar b :=
            Finset.single_le_sum (fun b _ ↦ hξ_nn t ω πStar b) (mem_univ a)
        _ = 1 := hξ_sum t ω πStar
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hξ0 (hℓ t ω a).1)]
    nlinarith [(hℓ t ω a).2]
  have hE_lhs : ∀ t a, ∫ ω, p t ω a * ℓhat t ω a ∂μ = ∫ ω, p t ω a * ℓ t ω a ∂μ := by
    intro t a
    calc ∫ ω, p t ω a * ℓhat t ω a ∂μ
        = ∫ ω, μ[fun ω ↦ p t ω a * ℓhat t ω a | ℱ t] ω ∂μ :=
          (integral_condExp (ℱ.le t)).symm
      _ = ∫ ω, p t ω a * μ[fun ω ↦ ℓhat t ω a | ℱ t] ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hp_meas t a)
            (hint_lhs t a) (hint_ℓhat t a))
      _ = ∫ ω, p t ω a * ℓ t ω a ∂μ :=
          integral_congr_ae ((hunbias t a).mono fun ω hω ↦ congrArg (p t ω a * ·) hω)
  have hE_rhs : ∀ t a, ∫ ω, ξ t ω πStar a * ℓhat t ω a ∂μ =
      ∫ ω, ξ t ω πStar a * ℓ t ω a ∂μ := by
    intro t a
    calc ∫ ω, ξ t ω πStar a * ℓhat t ω a ∂μ
        = ∫ ω, μ[fun ω ↦ ξ t ω πStar a * ℓhat t ω a | ℱ t] ω ∂μ :=
          (integral_condExp (ℱ.le t)).symm
      _ = ∫ ω, ξ t ω πStar a * μ[fun ω ↦ ℓhat t ω a | ℱ t] ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hξ_meas t πStar a)
            (hint_rhs t πStar a) (hint_ℓhat t a))
      _ = ∫ ω, ξ t ω πStar a * ℓ t ω a ∂μ :=
          integral_congr_ae ((hunbias t a).mono fun ω hω ↦ congrArg (ξ t ω πStar a * ·) hω)
  have hE_sq : ∀ t a, ∫ ω, p t ω a * (ℓhat t ω a) ^ 2 ∂μ ≤ 1 := by
    intro t a
    have hℓsq_int : Integrable (fun ω ↦ (ℓ t ω a) ^ 2) μ := by
      refine Integrable.of_bound
        (((hℓ_meas t a).mono (ℱ.le t)).pow 2).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hℓ t ω a).1, (hℓ t ω a).2]
    calc ∫ ω, p t ω a * (ℓhat t ω a) ^ 2 ∂μ
        = ∫ ω, μ[fun ω ↦ p t ω a * (ℓhat t ω a) ^ 2 | ℱ t] ω ∂μ :=
          (integral_condExp (ℱ.le t)).symm
      _ ≤ ∫ ω, (ℓ t ω a) ^ 2 ∂μ := integral_mono_ae integrable_condExp hℓsq_int (hsec t a)
      _ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono hℓsq_int (integrable_const 1) fun ω ↦ by
            nlinarith [(hℓ t ω a).1, (hℓ t ω a).2]
      _ = 1 := by simp
  have hI_lhs : Integrable (fun ω ↦ (∑ t ∈ range T, ∑ a : Fin K, p t ω a * ℓhat t ω a) -
      (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓhat t ω a)) μ :=
    (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_lhs t a).sub
      (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_rhs t πStar a)
  have hI_rhs : Integrable (fun ω ↦ Real.log N / η +
      (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, p t ω a * (ℓhat t ω a) ^ 2) μ :=
    (integrable_const _).add ((integrable_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun a _ ↦ hint_sq t a).const_mul (η / 2))
  have hmono := integral_mono hI_lhs hI_rhs hpt
  rw [integral_sub
        (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_lhs t a)
        (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_rhs t πStar a),
      integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_lhs t a,
      integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_rhs t πStar a,
      integral_add (integrable_const _)
        ((integrable_finsetSum _ fun t _ ↦
          integrable_finsetSum _ fun a _ ↦ hint_sq t a).const_mul (η / 2)),
      integral_const, integral_const_mul,
      integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_sq t a] at hmono
  have hsum_lhs : ∀ t, ∫ ω, ∑ a : Fin K, p t ω a * ℓhat t ω a ∂μ =
      ∑ a : Fin K, ∫ ω, p t ω a * ℓhat t ω a ∂μ := fun t ↦
    integral_finsetSum _ fun a _ ↦ hint_lhs t a
  have hsum_rhs : ∀ t, ∫ ω, ∑ a : Fin K, ξ t ω πStar a * ℓhat t ω a ∂μ =
      ∑ a : Fin K, ∫ ω, ξ t ω πStar a * ℓhat t ω a ∂μ := fun t ↦
    integral_finsetSum _ fun a _ ↦ hint_rhs t πStar a
  have hsum_sq : ∀ t, ∫ ω, ∑ a : Fin K, p t ω a * (ℓhat t ω a) ^ 2 ∂μ =
      ∑ a : Fin K, ∫ ω, p t ω a * (ℓhat t ω a) ^ 2 ∂μ := fun t ↦
    integral_finsetSum _ fun a _ ↦ hint_sq t a
  have h1_eq : ∑ t ∈ range T, ∫ ω, ∑ a : Fin K, p t ω a * ℓhat t ω a ∂μ =
      ∑ t ∈ range T, ∑ a : Fin K, ∫ ω, p t ω a * ℓ t ω a ∂μ :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [hsum_lhs t]; exact Finset.sum_congr rfl fun a _ ↦ hE_lhs t a
  have h2_eq : ∑ t ∈ range T, ∫ ω, ∑ a : Fin K, ξ t ω πStar a * ℓhat t ω a ∂μ =
      ∑ t ∈ range T, ∑ a : Fin K, ∫ ω, ξ t ω πStar a * ℓ t ω a ∂μ :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [hsum_rhs t]; exact Finset.sum_congr rfl fun a _ ↦ hE_rhs t a
  have h3_eq : ∑ t ∈ range T, ∫ ω, ∑ a : Fin K, p t ω a * (ℓhat t ω a) ^ 2 ∂μ =
      ∑ t ∈ range T, ∑ a : Fin K, ∫ ω, p t ω a * (ℓhat t ω a) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun t _ ↦ hsum_sq t
  rw [h1_eq, h2_eq, h3_eq] at hmono
  rw [integral_sub
        (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_pℓ t a)
        (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_ξℓ t a),
      integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_pℓ t a,
      integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun a _ ↦ hint_ξℓ t a]
  have hsum_pℓ : ∀ t, ∫ ω, ∑ a : Fin K, p t ω a * ℓ t ω a ∂μ =
      ∑ a : Fin K, ∫ ω, p t ω a * ℓ t ω a ∂μ := fun t ↦
    integral_finsetSum _ fun a _ ↦ hint_pℓ t a
  have hsum_ξℓ : ∀ t, ∫ ω, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a ∂μ =
      ∑ a : Fin K, ∫ ω, ξ t ω πStar a * ℓ t ω a ∂μ := fun t ↦
    integral_finsetSum _ fun a _ ↦ hint_ξℓ t a
  simp_rw [hsum_pℓ, hsum_ξℓ]
  have hsq_sum : ∑ t ∈ range T, ∑ a : Fin K, ∫ ω, p t ω a * (ℓhat t ω a) ^ 2 ∂μ ≤
      (K : ℝ) * (T : ℝ) := by
    calc ∑ t ∈ range T, ∑ a : Fin K, ∫ ω, p t ω a * (ℓhat t ω a) ^ 2 ∂μ
        ≤ ∑ _t ∈ range T, ∑ _a : Fin K, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun a _ ↦ hE_sq t a
      _ = (K : ℝ) * (T : ℝ) := by simp [mul_comm]
  simp only [probReal_univ, one_smul] at hmono
  nlinarith

/-- **EXP4-IX high-probability contextual bandit regret bound (`12.14`, `[beygelzimer2011]`).**
Running EXP4 with implicit exploration `γ = η / 2` over a finite policy class `Fin N` yields
simultaneous high-probability regret over all policies `πStar : Fin N` on any filtered probability
space `(Ω, mΩ, μ, ℱ)`:
`P(∃ π*, ∑_{t<T} ℓ_t(A_t) - ∑_{t<T} ∑_a ξ_t(π*, a) ℓ_t(a)
   > (log N + log(2 N / δ)) / η + η * K * T + K * log(2 K / δ)) ≤ δ`.

Adapted from [beygelzimer2011]; differs from EXP4.P by combining Neu's implicit exploration
[neu2015] (`exp3ix_estimator_high_prob_le`) over both actions and policies with
`exp4_estimated_regret_le`. -/
@[main_result, cite beygelzimer2011 "Theorem 3, EXP4.P high-probability regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp4_ix_high_prob_regret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {N K : ℕ} (hN : 0 < N) (hK : 0 < K) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {ξ : ℕ → Ω → Fin N → Fin K → ℝ} {ℓ ℓhat : ℕ → Ω → Fin K → ℝ} {A : ℕ → Ω → Fin K}
    (hξ_nn : ∀ t ω π a, 0 ≤ ξ t ω π a)
    (hξ_sum : ∀ t ω π, ∑ a : Fin K, ξ t ω π a = 1)
    (hℓ : ∀ t ω a, ℓ t ω a ∈ Icc (0 : ℝ) 1)
    (hℓhat_def : ∀ t ω a, ℓhat t ω a =
      exp3IXEst (exp4ActionProb
        (exp3IXPolicy η (fun s π ↦ exp4PolicyEst (ξ s ω) (ℓhat s ω) π) t) (ξ t ω))
        (fun b ↦ ℓ t ω b) (η / 2) (A t ω) a)
    (hmeas_a : ∀ t a, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓhat t ω a - ℓ t ω a))
    (hint_a : ∀ t a, Integrable (fun ω ↦ Real.exp (η * (ℓhat t ω a - ℓ t ω a))) μ)
    (hint_prod_a : ∀ t a,
      Integrable (fun ω ↦ Real.exp (η * ∑ s ∈ range (t + 1), (ℓhat s ω a - ℓ s ω a))) μ)
    (hmgf_a : ∀ t a, μ[fun ω ↦ Real.exp (η * (ℓhat t ω a - ℓ t ω a)) | ℱ t] ≤ᵐ[μ] 1)
    (hmeas_p : ∀ t π, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ exp4PolicyEst (ξ t ω) (ℓhat t ω) π - exp4PolicyEst (ξ t ω) (ℓ t ω) π))
    (hint_p : ∀ t π, Integrable (fun ω ↦ Real.exp
      (η * (exp4PolicyEst (ξ t ω) (ℓhat t ω) π - exp4PolicyEst (ξ t ω) (ℓ t ω) π))) μ)
    (hint_prod_p : ∀ t π, Integrable (fun ω ↦ Real.exp (η * ∑ s ∈ range (t + 1),
      (exp4PolicyEst (ξ s ω) (ℓhat s ω) π - exp4PolicyEst (ξ s ω) (ℓ s ω) π))) μ)
    (hmgf_p : ∀ t π, μ[fun ω ↦ Real.exp
      (η * (exp4PolicyEst (ξ t ω) (ℓhat t ω) π - exp4PolicyEst (ξ t ω) (ℓ t ω) π)) | ℱ t]
      ≤ᵐ[μ] 1)
    (T : ℕ) :
    μ.real {ω | ∃ πStar : Fin N,
      (Real.log N + Real.log ((N : ℝ) / (δ / 2))) / η + η * (K : ℝ) * (T : ℝ) +
        (K : ℝ) * Real.log ((K : ℝ) / (δ / 2)) <
      (∑ t ∈ range T, ℓ t ω (A t ω)) -
        (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a)} ≤ δ := by
  have hγ : 0 < η / 2 := half_pos hη
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let badA : Set Ω := {ω | ∃ a : Fin K,
    Real.log ((K : ℝ) / (δ / 2)) / η < ∑ t ∈ range T, (ℓhat t ω a - ℓ t ω a)}
  let badP : Set Ω := {ω | ∃ π : Fin N,
    Real.log ((N : ℝ) / (δ / 2)) / η <
      ∑ t ∈ range T, (exp4PolicyEst (ξ t ω) (ℓhat t ω) π - exp4PolicyEst (ξ t ω) (ℓ t ω) π)}
  have hbadA_le : μ.real badA ≤ δ / 2 :=
    exp3ix_estimator_high_prob_le hK hη hδ2 (ℓ := fun t a ω ↦ ℓ t ω a)
      (ℓhat := fun t a ω ↦ ℓhat t ω a) hmeas_a hint_a hint_prod_a hmgf_a T
  have hbadP_le : μ.real badP ≤ δ / 2 :=
    exp3ix_estimator_high_prob_le hN hη hδ2
      (ℓ := fun t π ω ↦ exp4PolicyEst (ξ t ω) (ℓ t ω) π)
      (ℓhat := fun t π ω ↦ exp4PolicyEst (ξ t ω) (ℓhat t ω) π)
      hmeas_p hint_p hint_prod_p hmgf_p T
  have hsub : {ω | ∃ πStar : Fin N,
      (Real.log N + Real.log ((N : ℝ) / (δ / 2))) / η + η * (K : ℝ) * (T : ℝ) +
        (K : ℝ) * Real.log ((K : ℝ) / (δ / 2)) <
      (∑ t ∈ range T, ℓ t ω (A t ω)) -
        (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a)} ⊆ badA ∪ badP := by
    intro ω hω
    by_contra hgood
    rw [mem_union, not_or] at hgood
    obtain ⟨hgoodA, hgoodP⟩ := hgood
    change ¬ ∃ a : Fin K, _ at hgoodA
    change ¬ ∃ π : Fin N, _ at hgoodP
    push Not at hgoodA hgoodP
    obtain ⟨πStar, hlt⟩ := hω
    let rhat : ℕ → Fin N → ℝ := fun t π ↦ exp4PolicyEst (ξ t ω) (ℓhat t ω) π
    let p : ℕ → Fin K → ℝ := fun t a ↦ exp4ActionProb (exp3IXPolicy η rhat t) (ξ t ω) a
    have hp_nn : ∀ t a, 0 ≤ p t a := fun t a ↦
      exp4ActionProb_nonneg (fun π ↦ exp3IXPolicy_nonneg η rhat t π) (fun π ↦ hξ_nn t ω π) a
    have hℓhat_nn : ∀ t a, 0 ≤ ℓhat t ω a := fun t a ↦ by
      rw [hℓhat_def]
      exact exp3IXEst_nonneg hγ (hp_nn t) (fun b ↦ (hℓ t ω b).1) _ _
    have hp_mul : ∀ t a, p t a * ℓhat t ω a ≤ 1 := fun t a ↦ by
      rw [hℓhat_def]
      exact exp3IXEst_mul_prob_le_one hγ (hp_nn t) (fun b ↦ hℓ t ω b) _ _
    have hdet := exp4_estimated_regret_le hN hη (fun t ↦ hξ_nn t ω) (fun t ↦ hξ_sum t ω)
      hℓhat_nn T πStar
    have hsq_le : ∑ t ∈ range T, ∑ a : Fin K, p t a * (ℓhat t ω a) ^ 2 ≤
        ∑ t ∈ range T, ∑ a : Fin K, ℓhat t ω a :=
      Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun a _ ↦ by
        calc p t a * (ℓhat t ω a) ^ 2
            = (p t a * ℓhat t ω a) * ℓhat t ω a := by ring
          _ ≤ 1 * ℓhat t ω a := mul_le_mul_of_nonneg_right (hp_mul t a) (hℓhat_nn t a)
          _ = ℓhat t ω a := one_mul _
    have hbias : ∑ t ∈ range T, ℓ t ω (A t ω) - ∑ t ∈ range T, ∑ a : Fin K, p t a * ℓhat t ω a =
        (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, ℓhat t ω a := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [hℓhat_def]
      exact exp3IX_realized_sub_expected_est hγ (hp_nn t) (A t ω)
    have hpi_le : ∑ t ∈ range T, rhat t πStar -
        ∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a ≤
        Real.log ((N : ℝ) / (δ / 2)) / η := by
      have h1 := hgoodP πStar
      rw [Finset.sum_sub_distrib] at h1
      exact h1
    have hsum_lh : ∑ t ∈ range T, ∑ a : Fin K, ℓhat t ω a ≤
        (K : ℝ) * (T : ℝ) + (K : ℝ) * (Real.log ((K : ℝ) / (δ / 2)) / η) := by
      rw [Finset.sum_comm]
      calc ∑ a : Fin K, ∑ t ∈ range T, ℓhat t ω a
          ≤ ∑ a : Fin K, (∑ t ∈ range T, ℓ t ω a + Real.log ((K : ℝ) / (δ / 2)) / η) :=
            Finset.sum_le_sum fun a _ ↦ by
              have h1 := hgoodA a
              rw [Finset.sum_sub_distrib] at h1
              linarith
        _ ≤ ∑ _a : Fin K, ((T : ℝ) + Real.log ((K : ℝ) / (δ / 2)) / η) :=
            Finset.sum_le_sum fun a _ ↦ add_le_add_left
              (calc ∑ t ∈ range T, ℓ t ω a ≤ ∑ _t ∈ range T, (1 : ℝ) :=
                      Finset.sum_le_sum fun t _ ↦ (hℓ t ω a).2
                _ = (T : ℝ) := by simp) _
        _ = (K : ℝ) * (T : ℝ) + (K : ℝ) * (Real.log ((K : ℝ) / (δ / 2)) / η) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hη_term : η * (∑ t ∈ range T, ∑ a : Fin K, ℓhat t ω a) ≤
        η * (K : ℝ) * (T : ℝ) + (K : ℝ) * Real.log ((K : ℝ) / (δ / 2)) := by
      calc η * (∑ t ∈ range T, ∑ a : Fin K, ℓhat t ω a)
          ≤ η * ((K : ℝ) * (T : ℝ) + (K : ℝ) * (Real.log ((K : ℝ) / (δ / 2)) / η)) :=
            mul_le_mul_of_nonneg_left hsum_lh hη.le
        _ = η * (K : ℝ) * (T : ℝ) + (K : ℝ) * Real.log ((K : ℝ) / (δ / 2)) := by field_simp
    have hcomb : (∑ t ∈ range T, ℓ t ω (A t ω)) -
        (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a) ≤
        (Real.log N + Real.log ((N : ℝ) / (δ / 2))) / η + η * (K : ℝ) * (T : ℝ) +
          (K : ℝ) * Real.log ((K : ℝ) / (δ / 2)) := by
      rw [add_div]
      have hsq_half : (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, p t a * (ℓhat t ω a) ^ 2 ≤
          (η / 2) * ∑ t ∈ range T, ∑ a : Fin K, ℓhat t ω a :=
        mul_le_mul_of_nonneg_left hsq_le hγ.le
      linarith [hdet, hsq_half, hbias, hpi_le, hη_term]
    linarith
  calc μ.real {ω | ∃ πStar : Fin N,
          (Real.log N + Real.log ((N : ℝ) / (δ / 2))) / η + η * (K : ℝ) * (T : ℝ) +
            (K : ℝ) * Real.log ((K : ℝ) / (δ / 2)) <
          (∑ t ∈ range T, ℓ t ω (A t ω)) -
            (∑ t ∈ range T, ∑ a : Fin K, ξ t ω πStar a * ℓ t ω a)}
      ≤ μ.real (badA ∪ badP) := measureReal_mono hsub
    _ ≤ μ.real badA + μ.real badP := measureReal_union_le badA badP
    _ ≤ δ / 2 + δ / 2 := add_le_add hbadA_le hbadP_le
    _ = δ := by ring

/-- **Importance-weighted contextual regression-oracle regret reduction (`12.14`).**
If a policy `p_t` selects at each round `t` an action achieving greedy reward relative to a
predicted loss vector `fhat_t(a)` with exploration floor `p_min ≤ p_t(a)` and realized action
`A_t`, then the cumulative expected regret against any comparator policy `πStar` is bounded by
`2 * √(T / p_min) * √(∑_{t<T} ∑_a p_t(a) * (fhat_t(a) - ℓ_t(a))²)`. -/
@[main_result, folklore,
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem contextual_bandit_iw_reg_reduction {K : ℕ} (T : ℕ) {p_min : ℝ} (hp_min : 0 < p_min)
    {p ℓ fhat : ℕ → Fin K → ℝ} {aPol πStar : ℕ → Fin K}
    (hp_lb : ∀ t a, p_min ≤ p t a)
    (hgreedy : ∀ t, fhat t (aPol t) ≤ fhat t (πStar t)) :
    (∑ t ∈ range T, (ℓ t (aPol t) - ℓ t (πStar t))) ≤
      2 * Real.sqrt ((T : ℝ) / p_min) *
        Real.sqrt (∑ t ∈ range T, ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2) := by
  have hdiff : ∑ t ∈ range T, (ℓ t (aPol t) - ℓ t (πStar t)) ≤
      ∑ t ∈ range T, (|fhat t (aPol t) - ℓ t (aPol t)| + |fhat t (πStar t) - ℓ t (πStar t)|) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hg := hgreedy t
    linarith [neg_le_abs (fhat t (aPol t) - ℓ t (aPol t)),
      le_abs_self (fhat t (πStar t) - ℓ t (πStar t))]
  have hcs : ∀ seq : ℕ → Fin K,
      ∑ t ∈ range T, |fhat t (seq t) - ℓ t (seq t)| ≤
        Real.sqrt ((T : ℝ) / p_min) *
          Real.sqrt (∑ t ∈ range T, ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2) := by
    intro seq
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (range T)
      (fun _ ↦ (1 : ℝ)) (fun t ↦ |fhat t (seq t) - ℓ t (seq t)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      sq_abs] at hsq
    have hsum_le : ∑ t ∈ range T, (fhat t (seq t) - ℓ t (seq t)) ^ 2 ≤
        (1 / p_min) * ∑ t ∈ range T, ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have h1 : p_min * (fhat t (seq t) - ℓ t (seq t)) ^ 2 ≤
          p t (seq t) * (fhat t (seq t) - ℓ t (seq t)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hp_lb t (seq t)) (sq_nonneg _)
      have h2 : p t (seq t) * (fhat t (seq t) - ℓ t (seq t)) ^ 2 ≤
          ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin K ↦ p t a * (fhat t a - ℓ t a) ^ 2)
          (fun a _ ↦ mul_nonneg (hp_min.le.trans (hp_lb t a)) (sq_nonneg _)) (mem_univ (seq t))
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 1 / p_min by positivity)
      have hc : 1 / p_min * (p_min * (fhat t (seq t) - ℓ t (seq t)) ^ 2) =
          (fhat t (seq t) - ℓ t (seq t)) ^ 2 := by field_simp
      linarith
    have hprod : (∑ t ∈ range T, |fhat t (seq t) - ℓ t (seq t)|) ^ 2 ≤
        ((T : ℝ) / p_min) * ∑ t ∈ range T, ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2 := by
      calc (∑ t ∈ range T, |fhat t (seq t) - ℓ t (seq t)|) ^ 2
          ≤ (T : ℝ) * ∑ t ∈ range T, (fhat t (seq t) - ℓ t (seq t)) ^ 2 := hsq
        _ ≤ (T : ℝ) * ((1 / p_min) *
              ∑ t ∈ range T, ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg T)
        _ = ((T : ℝ) / p_min) * ∑ t ∈ range T, ∑ a : Fin K, p t a * (fhat t a - ℓ t a) ^ 2 := by
            ring
    have hnn_sum : 0 ≤ ∑ t ∈ range T, |fhat t (seq t) - ℓ t (seq t)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrt := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq hnn_sum, Real.sqrt_mul (by positivity)] at hrt
    exact hrt
  rw [Finset.sum_add_distrib] at hdiff
  linarith [hcs aPol, hcs πStar]

end EXP4Expected

end OptimizationDynamics.OnlineLearning
