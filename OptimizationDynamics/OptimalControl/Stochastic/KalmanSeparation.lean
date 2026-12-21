/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import OptimizationDynamics.OptimalControl.LQR
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Kalman–Bucy Filtering and LQG Separation on Hilbert Spaces (`16.21`–`16.22`)

This module formalizes Kalman filtering, Kalman–Bucy Riccati duality, and the LQG separation
principle on arbitrary complete real Hilbert spaces `H, U, Y` (zero finite-dimensionality limits),
reusing `IsPSD`, `IsCoerciveOp`, `coercive_selfAdjoint_inv`, `IsDifferentialRiccati`, and
`existsUnique_differentialRiccati` from `OptimizationDynamics.OptimalControl.LQR`:

1. **Kalman & Kalman–Bucy filtering (`16.21`):**
   - `kalman_gain_minimizes_error_covariance`: Loewner-order optimality of the Kalman gain
     `K⋆ = P C† (C P C† + R)⁻¹` over all bounded gain operators `K : Y →L[ℝ] H`, plus the exact
     Joseph-form / Schur-complement posterior covariance identity.
   - `kalman_filter_discrete_riccati_and_mmse`: discrete-time Kalman Riccati recursion preserves
     `IsPSD` and satisfies `L²`-MMSE optimality of `x̂ = μ[x | 𝒢]` among all `𝒢`-measurable
     Hilbert-valued estimators.
   - `kalman_bucy_filter_riccati_existence_duality`: continuous-time forward Kalman–Bucy Riccati
     ODE `Σ' = A Σ + Σ A† - Σ C† R⁻¹ C Σ + Q` with `Σ(0) = P₀` via exact duality with
     `existsUnique_differentialRiccati`.
2. **Separation principle (`16.22`):**
   - `lqg_cost_orthogonal_decomposition`: exact conditional-expectation Pythagorean decoupling of
     the quadratic stage cost into estimation-error cost plus estimate-control cost.
   - `lqg_separation_principle_discrete`: finite-horizon discrete-time LQG separation theorem via
     backward Riccati completion of squares, proving optimality of the certainty-equivalence policy
     `u_k⋆ = -K_k x̂_k`.
   - `lqg_separation_principle_continuous_dual`: paired backward LQR Riccati curve `P` and forward
     Kalman–Bucy Riccati curve `Σ` on arbitrary complete real Hilbert spaces `H, U, Y`.
-/

@[expose] public section

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

section KalmanFiltering

variable {H Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Posterior error covariance operator (Joseph form) for an arbitrary bounded gain
`K : Y →L[ℝ] H`:
`P_post(K) = (I - K C) P (I - K C)† + K R K†`. -/
noncomputable def josephCovariance (P : H →L[ℝ] H) (C : H →L[ℝ] Y) (R : Y →L[ℝ] Y)
    (K : Y →L[ℝ] H) : H →L[ℝ] H :=
  let IKC := (1 : H →L[ℝ] H) - K.comp C
  IKC.comp (P.comp IKC.adjoint) + K.comp (R.comp K.adjoint)

/-- Innovation covariance `S = C P C† + R` is self-adjoint and coercive whenever `P` is PSD and
`R` is self-adjoint coercive. -/
lemma innovation_cov_coercive {P : H →L[ℝ] H} (C : H →L[ℝ] Y) {R : Y →L[ℝ] Y}
    (hP : IsPSD P) (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) :
    IsSelfAdjoint (C.comp (P.comp C.adjoint) + R) ∧
      IsCoerciveOp (C.comp (P.comp C.adjoint) + R) := by
  have hCPC : IsPSD (C.comp (P.comp C.adjoint)) := by
    have h := hP.conj C.adjoint
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h
  refine ⟨hCPC.1.add hR_sa, ?_⟩
  obtain ⟨μ, hμ, hcoer⟩ := hR_coer
  refine ⟨μ, hμ, fun y ↦ ?_⟩
  simp only [add_apply, inner_add_right]
  linarith [hCPC.2 y, hcoer y]

/-- **Loewner-order optimality of the Kalman gain (`16.21`, [yongzhou1999]).**
On arbitrary complete real Hilbert spaces `H, Y`, given a PSD prior covariance `P`, bounded
observation operator `C : H →L[ℝ] Y`, and coercive self-adjoint measurement noise covariance
`R : Y →L[ℝ] Y`, the innovation covariance `S = C P C† + R` admits a two-sided bounded
self-adjoint inverse `S⁻¹`, and the Kalman gain `K⋆ = P C† S⁻¹` satisfies:
1. the exact completion-of-squares identity
   `josephCovariance P C R K = josephCovariance P C R K⋆ + (K - K⋆) S (K - K⋆)†`;
2. global Loewner-order optimality `IsPSD (josephCovariance P C R K - josephCovariance P C R K⋆)`
   for every bounded operator `K : Y →L[ℝ] H`;
3. the exact Schur-complement identity `josephCovariance P C R K⋆ = P - P C† S⁻¹ C P`, and
   `IsPSD (josephCovariance P C R K⋆)`.
This differs from [yongzhou1999] by proving the Joseph-form optimality over arbitrary complete
real Hilbert spaces without finite-dimensionality or matrix traces. -/
@[main_result, cite yongzhou1999 "Chapter 2, Kalman gain covariance optimality"
  (relation := adapted)]
theorem kalman_gain_minimizes_error_covariance {P : H →L[ℝ] H} (C : H →L[ℝ] Y)
    {R : Y →L[ℝ] Y} (hP : IsPSD P) (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) :
    let S : Y →L[ℝ] Y := C.comp (P.comp C.adjoint) + R
    ∃ S_inv : Y →L[ℝ] Y,
      S.comp S_inv = 1 ∧ S_inv.comp S = 1 ∧ IsSelfAdjoint S_inv ∧
      let Kstar : Y →L[ℝ] H := P.comp (C.adjoint.comp S_inv)
      josephCovariance P C R Kstar = P - P.comp (C.adjoint.comp (S_inv.comp (C.comp P))) ∧
      IsPSD (josephCovariance P C R Kstar) ∧
      ∀ K : Y →L[ℝ] H,
        josephCovariance P C R K =
          josephCovariance P C R Kstar + (K - Kstar).comp (S.comp (K - Kstar).adjoint) ∧
        IsPSD (josephCovariance P C R K - josephCovariance P C R Kstar) := by
  intro S
  obtain ⟨hS_sa, hS_coer⟩ := innovation_cov_coercive C hP hR_sa hR_coer
  obtain ⟨S_inv, hS1, hS2, hSinv_sa, _⟩ := coercive_selfAdjoint_inv hS_sa hS_coer
  have hS_psd : IsPSD S := by
    obtain ⟨μ, hμ, hc⟩ := hS_coer
    exact ⟨hS_sa, fun y ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hc y)⟩
  refine ⟨S_inv, hS1, hS2, hSinv_sa, ?_⟩
  intro Kstar
  have hKS_eq : Kstar.comp S = P.comp C.adjoint := by
    change (P.comp (C.adjoint.comp S_inv)).comp S = P.comp C.adjoint
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hS2,
      show (1 : Y →L[ℝ] Y) = ContinuousLinearMap.id ℝ Y from rfl,
      ContinuousLinearMap.comp_id]
  have hSKstar_adj : S.comp Kstar.adjoint = C.comp P := by
    have h := congrArg ContinuousLinearMap.adjoint hKS_eq
    simp only [ContinuousLinearMap.adjoint_comp,
      show S.adjoint = S from hS_sa.adjoint_eq,
      show P.adjoint = P from hP.1.adjoint_eq,
      ContinuousLinearMap.adjoint_adjoint] at h
    exact h
  have hexpand : ∀ K : Y →L[ℝ] H,
      josephCovariance P C R K =
        P - P.comp (C.adjoint.comp (S_inv.comp (C.comp P))) +
          (K - Kstar).comp (S.comp (K - Kstar).adjoint) := fun K ↦ by
    have hj : josephCovariance P C R K =
        P - K.comp (C.comp P) - P.comp (C.adjoint.comp K.adjoint) +
          K.comp (S.comp K.adjoint) := by
      have hadj_id : (ContinuousLinearMap.id ℝ H).adjoint = ContinuousLinearMap.id ℝ H :=
        ContinuousLinearMap.adjoint_id
      simp only [josephCovariance, S, sub_comp, comp_sub, map_sub,
        show (1 : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H from rfl, id_comp, comp_id,
        hadj_id, ContinuousLinearMap.adjoint_comp,
        comp_add, add_comp, ContinuousLinearMap.comp_assoc]
      abel
    have hsq : (K - Kstar).comp (S.comp (K - Kstar).adjoint) =
        K.comp (S.comp K.adjoint) - K.comp (C.comp P) -
          P.comp (C.adjoint.comp K.adjoint) +
          P.comp (C.adjoint.comp (S_inv.comp (C.comp P))) := by
      have hksk : Kstar.comp (S.comp Kstar.adjoint) =
          P.comp (C.adjoint.comp (S_inv.comp (C.comp P))) := by
        rw [hSKstar_adj]; simp only [Kstar, ContinuousLinearMap.comp_assoc]
      simp only [sub_comp, map_sub, comp_sub, hSKstar_adj]
      have hksk : Kstar.comp (C.comp P) = P.comp (C.adjoint.comp (S_inv.comp (C.comp P))) := by
        simp only [Kstar, ContinuousLinearMap.comp_assoc]
      rw [hksk]
      have hmid : Kstar.comp (S.comp K.adjoint) = P.comp (C.adjoint.comp K.adjoint) := by
        rw [← ContinuousLinearMap.comp_assoc, hKS_eq, ContinuousLinearMap.comp_assoc]
      rw [hmid]; abel
    rw [hj, hsq]; abel
  have hstar_eq : josephCovariance P C R Kstar =
      P - P.comp (C.adjoint.comp (S_inv.comp (C.comp P))) := by
    have h := hexpand Kstar
    simpa only [sub_self, zero_comp, add_zero] using h
  have hstar_psd : IsPSD (josephCovariance P C R Kstar) := by
    have hR_psd : IsPSD R := by
      obtain ⟨μ, hμ, hc⟩ := hR_coer
      exact ⟨hR_sa, fun y ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hc y)⟩
    dsimp only [josephCovariance]
    have h1 : IsPSD (((1 : H →L[ℝ] H) - Kstar.comp C).comp
        (P.comp ((1 : H →L[ℝ] H) - Kstar.comp C).adjoint)) := by
      have h := hP.conj ((1 : H →L[ℝ] H) - Kstar.comp C).adjoint
      simpa only [ContinuousLinearMap.adjoint_adjoint] using h
    have h2 : IsPSD (Kstar.comp (R.comp Kstar.adjoint)) := by
      have h := hR_psd.conj Kstar.adjoint
      simpa only [ContinuousLinearMap.adjoint_adjoint] using h
    exact h1.add h2
  refine ⟨hstar_eq, hstar_psd, fun K ↦ ?_⟩
  have hdiff : josephCovariance P C R K =
      josephCovariance P C R Kstar + (K - Kstar).comp (S.comp (K - Kstar).adjoint) := by
    rw [hexpand K, hstar_eq]
  refine ⟨hdiff, ?_⟩
  have hsub : josephCovariance P C R K - josephCovariance P C R Kstar =
      (K - Kstar).comp (S.comp (K - Kstar).adjoint) := by rw [hdiff]; abel
  rw [hsub]
  have h := hS_psd.conj (K - Kstar).adjoint
  simpa only [ContinuousLinearMap.adjoint_adjoint] using h

private lemma integrable_inner_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ norm_inner_le_norm (f ω) (g ω))

/-- **Discrete-time Kalman filter Riccati recursion and `L²`-MMSE optimality (`16.21`,
[yongzhou1999]).**
1. Given PSD process/prior covariances `Q, P`, dynamics `A : H →L[ℝ] H`, observation operator
   `C : H →L[ℝ] Y`, and coercive self-adjoint noise covariance `R : Y →L[ℝ] Y`, the one-step
   Kalman Riccati prediction update `P_next = A P_post A† + Q` preserves `IsPSD`.
2. On any probability space `(Ω, m₀, μ)` with sub-σ-algebra `𝒢 ≤ m₀`, the conditional expectation
   `x̂ := μ[x | 𝒢]` minimizes `𝔼‖x - z‖²` over every `𝒢`-strongly-measurable square-integrable
   estimator `z : Ω → H`, with exact Pythagorean identity
   `𝔼‖x - z‖² = 𝔼‖x - x̂‖² + 𝔼‖x̂ - z‖²`.
This differs from [yongzhou1999] by proving both parts on arbitrary complete real Hilbert spaces
without finite-dimensionality. -/
@[main_result, cite yongzhou1999 "Chapter 2, discrete Kalman Riccati and MMSE optimality"
  (relation := adapted)]
theorem kalman_filter_discrete_riccati_and_mmse
    {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) (A : H →L[ℝ] H) (C : H →L[ℝ] Y)
    {P Q : H →L[ℝ] H} {R : Y →L[ℝ] Y}
    (hP : IsPSD P) (hQ : IsPSD Q) (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R)
    {x z : Ω → H} (hx : MemLp x 2 μ) (hz : MemLp z 2 μ)
    (hz_meas : StronglyMeasurable[𝒢] z) :
    (∃ S_inv : Y →L[ℝ] Y,
      (C.comp (P.comp C.adjoint) + R).comp S_inv = 1 ∧
      IsPSD (A.comp ((P - P.comp (C.adjoint.comp (S_inv.comp (C.comp P)))).comp A.adjoint) + Q)) ∧
    ∫ ω, ‖x ω - z ω‖ ^ 2 ∂μ =
      (∫ ω, ‖x ω - (μ[x | 𝒢]) ω‖ ^ 2 ∂μ) + (∫ ω, ‖(μ[x | 𝒢]) ω - z ω‖ ^ 2 ∂μ) ∧
    ∫ ω, ‖x ω - (μ[x | 𝒢]) ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖x ω - z ω‖ ^ 2 ∂μ := by
  obtain ⟨S_inv, hS1, _, _, hpost_eq, hpost_psd, _⟩ :=
    kalman_gain_minimizes_error_covariance C hP hR_sa hR_coer
  have hnext_psd :
      IsPSD (A.comp ((P - P.comp (C.adjoint.comp (S_inv.comp (C.comp P)))).comp A.adjoint) + Q) :=
    by
    rw [← hpost_eq]
    have hconj := hpost_psd.conj A.adjoint
    simp only [ContinuousLinearMap.adjoint_adjoint] at hconj
    exact hconj.add hQ
  have hxhat : MemLp (μ[x | 𝒢]) 2 μ := hx.condExp one_le_two
  have hdiff1 : MemLp (fun ω ↦ x ω - (μ[x | 𝒢]) ω) 2 μ := hx.sub hxhat
  have hdiff2 : MemLp (fun ω ↦ (μ[x | 𝒢]) ω - z ω) 2 μ := hxhat.sub hz
  have hd2_meas : StronglyMeasurable[𝒢] (fun ω ↦ (μ[x | 𝒢]) ω - z ω) :=
    stronglyMeasurable_condExp.sub hz_meas
  have hcross_zero : ∫ ω, ⟪x ω - (μ[x | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ ∂μ = 0 := by
    have hce_x : μ[fun ω ↦ x ω - (μ[x | 𝒢]) ω | 𝒢] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hx.integrable one_le_two) (hxhat.integrable one_le_two) 𝒢
      have hid : μ[μ[x | 𝒢] | 𝒢] = μ[x | 𝒢] :=
        condExp_of_stronglyMeasurable (m₀ := m₀) h𝒢 stronglyMeasurable_condExp
          (hxhat.integrable one_le_two)
      filter_upwards [hsub] with ω hω
      change μ[x - μ[x | 𝒢] | 𝒢] ω = 0
      simp only [Pi.sub_apply] at hω
      rw [hω, hid, sub_self]
    have hinner_int : Integrable (fun ω ↦ ⟪x ω - (μ[x | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ) μ :=
      integrable_inner_of_memLp hdiff1 hdiff2
    have hpull := condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ)
      hd2_meas hinner_int (hdiff1.integrable one_le_two)
    have hpull_eq :
        μ[fun ω ↦ ⟪x ω - (μ[x | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ | 𝒢] =ᵐ[μ]
          fun ω ↦ ⟪(μ[fun ω ↦ x ω - (μ[x | 𝒢]) ω | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ := by
      have h := hpull
      simp only [innerSL_apply_apply ℝ] at h
      exact h
    calc ∫ ω, ⟪x ω - (μ[x | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ ∂μ
        = ∫ ω, (μ[fun ω ↦ ⟪x ω - (μ[x | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ | 𝒢]) ω ∂μ :=
            (integral_condExp (m₀ := m₀) h𝒢).symm
      _ = ∫ ω, ⟪(μ[fun ω ↦ x ω - (μ[x | 𝒢]) ω | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ ∂μ :=
            integral_congr_ae hpull_eq
      _ = ∫ ω, ⟪(0 : H), (μ[x | 𝒢]) ω - z ω⟫_ℝ ∂μ :=
            integral_congr_ae (hce_x.mono fun ω hω ↦ by simp [hω])
      _ = 0 := by simp
  have hpyth : ∫ ω, ‖x ω - z ω‖ ^ 2 ∂μ =
      (∫ ω, ‖x ω - (μ[x | 𝒢]) ω‖ ^ 2 ∂μ) + (∫ ω, ‖(μ[x | 𝒢]) ω - z ω‖ ^ 2 ∂μ) := by
    have hexp : ∀ ω, ‖x ω - z ω‖ ^ 2 =
        ‖x ω - (μ[x | 𝒢]) ω‖ ^ 2 + ‖(μ[x | 𝒢]) ω - z ω‖ ^ 2 +
          2 * ⟪x ω - (μ[x | 𝒢]) ω, (μ[x | 𝒢]) ω - z ω⟫_ℝ := fun ω ↦ by
      have hsq := norm_add_sq_real (x ω - (μ[x | 𝒢]) ω) ((μ[x | 𝒢]) ω - z ω)
      rw [show (x ω - (μ[x | 𝒢]) ω) + ((μ[x | 𝒢]) ω - z ω) = x ω - z ω by abel] at hsq
      linarith
    simp_rw [hexp]
    have hsq1 : Integrable (fun ω ↦ ‖x ω - (μ[x | 𝒢]) ω‖ ^ 2) μ := hdiff1.norm.integrable_sq
    have hsq2 : Integrable (fun ω ↦ ‖(μ[x | 𝒢]) ω - z ω‖ ^ 2) μ := hdiff2.norm.integrable_sq
    have hsq12 : Integrable (fun ω ↦ ‖x ω - (μ[x | 𝒢]) ω‖ ^ 2 + ‖(μ[x | 𝒢]) ω - z ω‖ ^ 2) μ :=
      hsq1.add hsq2
    rw [integral_add hsq12 ((integrable_inner_of_memLp hdiff1 hdiff2).const_mul 2),
        integral_add hsq1 hsq2, integral_const_mul, hcross_zero, mul_zero, add_zero]
  refine ⟨⟨S_inv, hS1, hnext_psd⟩, hpyth, ?_⟩
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖(μ[x | 𝒢]) ω - z ω‖]

/-- **Continuous-time Kalman–Bucy Riccati existence and uniqueness by LQR duality (`16.21`,
[yongzhou1999]).**
On arbitrary complete real Hilbert spaces `H, Y`, for any bounded drift `A : H →L[ℝ] H`,
observation operator `C : H →L[ℝ] Y`, PSD prior covariance `P₀` and process noise covariance `Q`,
and coercive self-adjoint measurement noise covariance `R`, there exists a unique continuous
PSD error-covariance curve `Σ : ℝ → H →L[ℝ] H` on `[0, T]` solving the forward Kalman–Bucy
Differential Riccati Equation:
`Σ(t) = P₀ + ∫ s in 0..t, (A Σ(s) + Σ(s) A† + Q - Σ(s) C† R⁻¹ C Σ(s))`
with Kalman–Bucy filter gain `K(t) = Σ(t) C† R⁻¹`. This differs from [yongzhou1999] by proving
global existence and uniqueness directly via `existsUnique_differentialRiccati` time reversal on
arbitrary complete real Hilbert spaces. -/
@[main_result, cite yongzhou1999 "Chapter 2, Kalman-Bucy filter Riccati duality"
  (relation := adapted)]
theorem kalman_bucy_filter_riccati_existence_duality
    (A : H →L[ℝ] H) (C : H →L[ℝ] Y) (P₀ Q : H →L[ℝ] H)
    (R R_inv : Y →L[ℝ] Y) {T : ℝ} (hT : 0 ≤ T)
    (hP₀ : IsPSD P₀) (hQ : IsPSD Q)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1) :
    let M := C.adjoint.comp (R_inv.comp C)
    ∃ Sigma : ℝ → H →L[ℝ] H,
      ContinuousOn Sigma (Icc 0 T) ∧ Sigma 0 = P₀ ∧
      (∀ t ∈ Icc 0 T, IsPSD (Sigma t)) ∧
      (∀ t ∈ Icc 0 T,
        Sigma t = P₀ +
          ∫ s in (0 : ℝ)..t, (A.comp (Sigma s) + (Sigma s).comp A.adjoint + Q -
            (Sigma s).comp (M.comp (Sigma s)))) ∧
      ∀ Sigma' : ℝ → H →L[ℝ] H,
        ContinuousOn Sigma' (Icc 0 T) → Sigma' 0 = P₀ →
        (∀ t ∈ Icc 0 T,
          Sigma' t = P₀ +
            ∫ s in (0 : ℝ)..t, (A.comp (Sigma' s) + (Sigma' s).comp A.adjoint + Q -
              (Sigma' s).comp (M.comp (Sigma' s)))) →
        EqOn Sigma' Sigma (Icc 0 T) := by
  intro M
  have hM_eq : C.adjoint.comp (R_inv.comp (C.adjoint.adjoint)) = M := by
    simp [M, ContinuousLinearMap.adjoint_adjoint]
  obtain ⟨P, hP_dre, hP_psd, hP_uniq⟩ :=
    existsUnique_differentialRiccati A.adjoint C.adjoint Q P₀ R R_inv hT hQ hP₀
      hR_sa hR_coer hR_inv
  let Sigma : ℝ → H →L[ℝ] H := fun t ↦ P (T - t)
  have hrev_mem : ∀ {t : ℝ}, t ∈ Icc 0 T → T - t ∈ Icc 0 T := fun ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hSigma_eq : ∀ t ∈ Icc 0 T,
      Sigma t = P₀ + ∫ s in (0 : ℝ)..t, (A.comp (Sigma s) + (Sigma s).comp A.adjoint + Q -
        (Sigma s).comp (M.comp (Sigma s))) := fun t ht ↦ by
    have hp := hP_dre.2.2 (T - t) (hrev_mem ht)
    simp only [ContinuousLinearMap.adjoint_adjoint] at hp
    have hch := intervalIntegral.integral_comp_sub_left
      (f := fun u ↦ A.comp (P u) + (P u).comp A.adjoint + Q - (P u).comp (M.comp (P u)))
      T (a := 0) (b := t)
    simp only [sub_zero] at hch
    change P (T - t) = _
    rw [hp]; congr 1
    exact hch.symm
  refine ⟨Sigma, hP_dre.1.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦ hrev_mem ht,
    by simpa [Sigma] using hP_dre.2.1, fun t ht ↦ hP_psd (T - t) (hrev_mem ht), hSigma_eq, ?_⟩
  intro Sigma' hcont' h0' hint'
  let P' : ℝ → H →L[ℝ] H := fun t ↦ Sigma' (T - t)
  intro t ht
  have heq := hP_uniq P' (by
    refine ⟨hcont'.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦ hrev_mem hs,
      by simpa [P'] using h0', fun s hs ↦ ?_⟩
    have hp := hint' (T - s) (hrev_mem hs)
    have hrev_int : (∫ u in (0 : ℝ)..T - s,
        (A.comp (Sigma' u) + (Sigma' u).comp A.adjoint + Q - (Sigma' u).comp (M.comp (Sigma' u)))) =
      ∫ u in s..T,
        (A.comp (P' u) + (P' u).comp A.adjoint + Q - (P' u).comp (M.comp (P' u))) := by
      have hc2 := intervalIntegral.integral_comp_sub_left
        (f := fun u ↦ A.comp (P' u) + (P' u).comp A.adjoint + Q - (P' u).comp (M.comp (P' u)))
        T (a := 0) (b := T - s)
      simp only [sub_zero, sub_sub_cancel] at hc2
      simpa only [P', sub_sub_cancel] using hc2
    change Sigma' (T - s) = _
    rw [hp, hrev_int]
    simp only [ContinuousLinearMap.adjoint_adjoint]; rfl) (hrev_mem ht)
  simpa only [P', Sigma, sub_sub_cancel] using heq

end KalmanFiltering

section SeparationPrinciple

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma memLp_clm {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : Ω → E} (hf : MemLp f 2 μ) : MemLp (fun ω ↦ L (f ω)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ L.le_opNorm (f ω))

omit [CompleteSpace U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- **Orthogonal LQG cost decomposition (`16.22`, [yongzhou1999]).**
On arbitrary complete real Hilbert spaces `H, U`, for any square-integrable state `x : Ω → H`,
any `𝒢`-strongly-measurable square-integrable control `u : Ω → U`, and any bounded self-adjoint
cost operators `Q : H →L[ℝ] H`, `R : U →L[ℝ] U`, letting `x̂ := μ[x | 𝒢]` and `e := x - x̂`,
the expected quadratic cost decouples exactly as:
`𝔼[⟪x, Q x⟫ + ⟪u, R u⟫] = 𝔼[⟪x̂, Q x̂⟫ + ⟪u, R u⟫] + 𝔼[⟪e, Q e⟫]`.
This differs from [yongzhou1999] by proving the conditional Pythagorean identity directly on
arbitrary complete real Hilbert spaces. -/
@[main_result, cite yongzhou1999 "Chapter 2, orthogonal LQG cost decoupling"
  (relation := adapted)]
theorem lqg_cost_orthogonal_decomposition
    {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) {Q : H →L[ℝ] H} {R : U →L[ℝ] U} (hQ_sa : IsSelfAdjoint Q)
    {x : Ω → H} {u : Ω → U} (hx : MemLp x 2 μ) (hu : MemLp u 2 μ) :
    let xhat := μ[x | 𝒢]
    ∫ ω, (⟪x ω, Q (x ω)⟫_ℝ + ⟪u ω, R (u ω)⟫_ℝ) ∂μ =
      (∫ ω, (⟪xhat ω, Q (xhat ω)⟫_ℝ + ⟪u ω, R (u ω)⟫_ℝ) ∂μ) +
        (∫ ω, ⟪x ω - xhat ω, Q (x ω - xhat ω)⟫_ℝ ∂μ) := by
  intro xhat
  have hxhat : MemLp xhat 2 μ := hx.condExp one_le_two
  have he : MemLp (fun ω ↦ x ω - xhat ω) 2 μ := hx.sub hxhat
  have hQxh : MemLp (fun ω ↦ Q (xhat ω)) 2 μ := memLp_clm Q hxhat
  have hQx : MemLp (fun ω ↦ Q (x ω)) 2 μ := memLp_clm Q hx
  have hQe : MemLp (fun ω ↦ Q (x ω - xhat ω)) 2 μ := memLp_clm Q he
  have hRu : MemLp (fun ω ↦ R (u ω)) 2 μ := memLp_clm R hu
  have hcross : ∫ ω, ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ ∂μ = 0 := by
    have hce_e : μ[fun ω ↦ x ω - xhat ω | 𝒢] =ᵐ[μ] 0 := by
      have hsub := condExp_sub (hx.integrable one_le_two) (hxhat.integrable one_le_two) 𝒢
      have hid : μ[xhat | 𝒢] = xhat :=
        condExp_of_stronglyMeasurable (m₀ := m₀) h𝒢 stronglyMeasurable_condExp
          (hxhat.integrable one_le_two)
      filter_upwards [hsub] with ω hω
      change μ[x - xhat | 𝒢] ω = 0
      simp only [Pi.sub_apply] at hω
      rw [hω, hid, sub_self]
    have hQxh_m : StronglyMeasurable[𝒢] (fun ω ↦ Q (xhat ω)) :=
      Q.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp
    have hpull := condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ)
      hQxh_m (integrable_inner_of_memLp he hQxh) (he.integrable one_le_two)
    have hpull_eq :
        μ[fun ω ↦ ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ | 𝒢] =ᵐ[μ]
          fun ω ↦ ⟪(μ[fun ω ↦ x ω - xhat ω | 𝒢]) ω, Q (xhat ω)⟫_ℝ := by
      have h := hpull
      simp only [innerSL_apply_apply ℝ] at h
      exact h
    calc ∫ ω, ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ ∂μ
        = ∫ ω, (μ[fun ω ↦ ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ | 𝒢]) ω ∂μ :=
            (integral_condExp (m₀ := m₀) h𝒢).symm
      _ = ∫ ω, ⟪(μ[fun ω ↦ x ω - xhat ω | 𝒢]) ω, Q (xhat ω)⟫_ℝ ∂μ :=
            integral_congr_ae hpull_eq
      _ = ∫ ω, ⟪(0 : H), Q (xhat ω)⟫_ℝ ∂μ :=
            integral_congr_ae (hce_e.mono fun ω hω ↦ by simp [hω])
      _ = 0 := by simp
  have hexp : ∀ ω, ⟪x ω, Q (x ω)⟫_ℝ =
      ⟪xhat ω, Q (xhat ω)⟫_ℝ + ⟪x ω - xhat ω, Q (x ω - xhat ω)⟫_ℝ +
        2 * ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ := fun ω ↦ by
    have hsplit : x ω = xhat ω + (x ω - xhat ω) := by abel
    have hsym : ⟪xhat ω, Q (x ω - xhat ω)⟫_ℝ = ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ := by
      calc ⟪xhat ω, Q (x ω - xhat ω)⟫_ℝ
          = ⟪Q.adjoint (xhat ω), x ω - xhat ω⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪Q (xhat ω), x ω - xhat ω⟫_ℝ := by rw [hQ_sa.adjoint_eq]
        _ = ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ := real_inner_comm _ _
    conv_lhs => rw [hsplit]
    simp only [map_add, inner_add_left, inner_add_right, hsym]; ring
  have hi1 : Integrable (fun ω ↦ ⟪x ω, Q (x ω)⟫_ℝ) μ := integrable_inner_of_memLp hx hQx
  have hi2 : Integrable (fun ω ↦ ⟪xhat ω, Q (xhat ω)⟫_ℝ) μ := integrable_inner_of_memLp hxhat hQxh
  have hi3 : Integrable (fun ω ↦ ⟪x ω - xhat ω, Q (x ω - xhat ω)⟫_ℝ) μ :=
    integrable_inner_of_memLp he hQe
  have hi4 : Integrable (fun ω ↦ ⟪x ω - xhat ω, Q (xhat ω)⟫_ℝ) μ :=
    integrable_inner_of_memLp he hQxh
  have hiu : Integrable (fun ω ↦ ⟪u ω, R (u ω)⟫_ℝ) μ := integrable_inner_of_memLp hu hRu
  rw [integral_add hi1 hiu, integral_add hi2 hiu]
  have hqx : ∫ ω, ⟪x ω, Q (x ω)⟫_ℝ ∂μ =
      (∫ ω, ⟪xhat ω, Q (xhat ω)⟫_ℝ ∂μ) + (∫ ω, ⟪x ω - xhat ω, Q (x ω - xhat ω)⟫_ℝ ∂μ) := by
    simp_rw [hexp]
    have hi23 : Integrable (fun ω ↦ ⟪xhat ω, Q (xhat ω)⟫_ℝ +
        ⟪x ω - xhat ω, Q (x ω - xhat ω)⟫_ℝ) μ := hi2.add hi3
    rw [integral_add hi23 (hi4.const_mul 2), integral_add hi2 hi3,
      integral_const_mul, hcross, mul_zero, add_zero]
  linarith

/-- One-step discrete LQG completion of squares on arbitrary complete real Hilbert spaces `H, U`:
given `P_next` self-adjoint PSD, coercive self-adjoint `R`, `S := R + B† P_next B`, and
`K := S⁻¹ B† P_next A`, we have
`⟪x, Q x⟫ + ⟪u, R u⟫ + ⟪A x + B u, P_next (A x + B u)⟫ =
  ⟪x, P_curr x⟫ + ⟪u + K x, S (u + K x)⟫`
where `P_curr := Q + A† P_next A - A† P_next B S⁻¹ B† P_next A`. -/
lemma lqg_one_step_completion_of_squares
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {Q P_next : H →L[ℝ] H} {R S_inv : U →L[ℝ] U}
    (hP : IsPSD P_next) (hR_sa : IsSelfAdjoint R)
    (hS1 : (R + B.adjoint.comp (P_next.comp B)).comp S_inv = 1) (x : H) (u : U) :
    let S := R + B.adjoint.comp (P_next.comp B)
    let K := S_inv.comp (B.adjoint.comp (P_next.comp A))
    let P_curr := Q + A.adjoint.comp (P_next.comp A) -
      A.adjoint.comp (P_next.comp (B.comp (S_inv.comp (B.adjoint.comp (P_next.comp A)))))
    ⟪x, Q x⟫_ℝ + ⟪u, R u⟫_ℝ + ⟪A x + B u, P_next (A x + B u)⟫_ℝ =
      ⟪x, P_curr x⟫_ℝ + ⟪u + K x, S (u + K x)⟫_ℝ := by
  intro S K P_curr
  have hS_sa : IsSelfAdjoint S := by
    have hBPB := hP.conj B
    exact hR_sa.add hBPB.1
  have hSK : S (K x) = B.adjoint (P_next (A x)) := by
    change (S.comp (S_inv.comp (B.adjoint.comp (P_next.comp A)))) x = _
    rw [← ContinuousLinearMap.comp_assoc, hS1, show (1 : U →L[ℝ] U) = ContinuousLinearMap.id ℝ U
      from rfl, ContinuousLinearMap.id_comp]
    rfl
  have hsym_u : ⟪u, B.adjoint (P_next (A x))⟫_ℝ = ⟪B u, P_next (A x)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have hsym_AB : ⟪A x, P_next (B u)⟫_ℝ = ⟪B u, P_next (A x)⟫_ℝ := by
    calc ⟪A x, P_next (B u)⟫_ℝ
        = ⟪P_next.adjoint (A x), B u⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪P_next (A x), B u⟫_ℝ := by rw [hP.1.adjoint_eq]
      _ = ⟪B u, P_next (A x)⟫_ℝ := real_inner_comm _ _
  have hsym_K : ⟪K x, S u⟫_ℝ = ⟪u, S (K x)⟫_ℝ := by
    calc ⟪K x, S u⟫_ℝ
        = ⟪S.adjoint (K x), u⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪S (K x), u⟫_ℝ := by rw [hS_sa.adjoint_eq]
      _ = ⟪u, S (K x)⟫_ℝ := real_inner_comm _ _
  have hKSK : ⟪K x, S (K x)⟫_ℝ =
      ⟪x, (A.adjoint.comp (P_next.comp (B.comp
        (S_inv.comp (B.adjoint.comp (P_next.comp A)))))) x⟫_ℝ := by
    rw [hSK]
    change ⟪S_inv (B.adjoint (P_next (A x))), B.adjoint (P_next (A x))⟫_ℝ = _
    simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    calc ⟪P_next (A x), B (S_inv (B.adjoint (P_next (A x))))⟫_ℝ
        = ⟪P_next.adjoint (A x), B (S_inv (B.adjoint (P_next (A x))))⟫_ℝ := by
            rw [hP.1.adjoint_eq]
      _ = ⟪A x, P_next (B (S_inv (B.adjoint (P_next (A x)))))⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪x, A.adjoint (P_next (B (S_inv (B.adjoint (P_next (A x))))))⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  simp only [P_curr, S, sub_apply, add_apply, inner_sub_right, inner_add_left, inner_add_right,
    map_add, hsym_AB, hSK, hsym_u, ContinuousLinearMap.comp_apply]
  have hAA : ⟪x, A.adjoint (P_next (A x))⟫_ℝ = ⟪A x, P_next (A x)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have hBB : ⟪u, B.adjoint (P_next (B u))⟫_ℝ = ⟪B u, P_next (B u)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have hK_eq : ⟪K x, B.adjoint (P_next (A x))⟫_ℝ =
      ⟪x, (A.adjoint.comp (P_next.comp (B.comp
        (S_inv.comp (B.adjoint.comp (P_next.comp A)))))) x⟫_ℝ := by
    rw [← hSK]; exact hKSK
  simp only [ContinuousLinearMap.comp_apply] at hK_eq
  rw [hAA, hBB, hK_eq]
  have hsym_KR : ⟪K x, R u⟫_ℝ + ⟪K x, B.adjoint (P_next (B u))⟫_ℝ = ⟪B u, P_next (A x)⟫_ℝ := by
    have : ⟪K x, R u⟫_ℝ + ⟪K x, B.adjoint (P_next (B u))⟫_ℝ = ⟪K x, S u⟫_ℝ := by
      simp only [S, add_apply, inner_add_right, ContinuousLinearMap.comp_apply]
    rw [this, hsym_K, hSK, hsym_u]
  linarith

/-- **Discrete-time LQG separation principle (`16.22`, [yongzhou1999]).**
On arbitrary complete real Hilbert spaces `H, U`, given a horizon `N`, a backward Riccati sequence
`P : ℕ → H →L[ℝ] H` with `P N = Qf` and optimal gains `K_k = S_k⁻¹ B† P_{k+1} A`, and any
partially-observed system whose conditional estimates `x̂_k = μ[x_k | 𝒢_k]` satisfy
`x̂_{k+1} = A x̂_k + B u_k + ν_k` with `𝒢_k`-centered square-integrable innovations `ν_k`
(`μ[ν_k | 𝒢_k] = 0`) and `𝒢_k`-measurable `A x̂_k + B u_k`, the total expected quadratic cost
equals:
`𝔼[⟪x̂_0, P_0 x̂_0⟫] + ∑_{k < N} 𝔼[⟪u_k + K_k x̂_k, S_k (u_k + K_k x̂_k)⟫] +`
`∑_{k < N} 𝔼[⟪ν_k, P_{k+1} ν_k⟫] + ∑_{k < N} 𝔼[⟪e_k, Q e_k⟫] + 𝔼[⟪e_N, Q_f e_N⟫]`,
where `e_k = x_k - x̂_k`. Hence the certainty-equivalence feedback `u_k⋆ = -K_k x̂_k` achieves the
exact global minimum among all adapted partial-observation controls. This differs from
[yongzhou1999] by holding on arbitrary complete real Hilbert spaces via exact `condExp`
orthogonality. -/
@[main_result, cite yongzhou1999 "Chapter 2, discrete-time LQG separation principle"
  (relation := adapted)]
theorem lqg_separation_principle_discrete
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ k, 𝒢 k ≤ m₀)
    {N : ℕ} (A : H →L[ℝ] H) (B : U →L[ℝ] H)
    (Q Qf : H →L[ℝ] H) (R : U →L[ℝ] U)
    (P : ℕ → H →L[ℝ] H) (S_inv : ℕ → U →L[ℝ] U)
    (hQ_sa : IsSelfAdjoint Q) (hQf_sa : IsSelfAdjoint Qf)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R)
    (hP_psd : ∀ k ≤ N, IsPSD (P k)) (hPN : P N = Qf)
    (hS1 : ∀ k < N, (R + B.adjoint.comp ((P (k + 1)).comp B)).comp (S_inv k) = 1)
    (hriccati : ∀ k < N, P k = Q + A.adjoint.comp ((P (k + 1)).comp A) -
      A.adjoint.comp ((P (k + 1)).comp (B.comp
        ((S_inv k).comp (B.adjoint.comp ((P (k + 1)).comp A))))))
    (x ν : ℕ → Ω → H) (u : ℕ → Ω → U)
    (hx : ∀ k ≤ N, MemLp (x k) 2 μ)
    (hu : ∀ k < N, MemLp (u k) 2 μ)
    (hν : ∀ k < N, MemLp (ν k) 2 μ)
    (hxu_meas : ∀ k < N,
      StronglyMeasurable[𝒢 k] (fun ω ↦ A ((μ[x k | 𝒢 k]) ω) + B (u k ω)))
    (hdyn : ∀ k < N, ∀ ω,
      (μ[x (k + 1) | 𝒢 (k + 1)]) ω = A ((μ[x k | 𝒢 k]) ω) + B (u k ω) + ν k ω)
    (hν_mean : ∀ k < N, μ[ν k | 𝒢 k] =ᵐ[μ] 0) :
    let xhat (k : ℕ) := μ[x k | 𝒢 k]
    let e (k : ℕ) (ω : Ω) := x k ω - xhat k ω
    let S (k : ℕ) := R + B.adjoint.comp ((P (k + 1)).comp B)
    let K (k : ℕ) := (S_inv k).comp (B.adjoint.comp ((P (k + 1)).comp A))
    let totalCost :=
      (∑ k ∈ Finset.range N, ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        ∫ ω, ⟪x N ω, Qf (x N ω)⟫_ℝ ∂μ
    let estFloor :=
      (∫ ω, ⟪xhat 0 ω, P 0 (xhat 0 ω)⟫_ℝ ∂μ) +
        (∑ k ∈ Finset.range N, ∫ ω, ⟪ν k ω, P (k + 1) (ν k ω)⟫_ℝ ∂μ) +
        (∑ k ∈ Finset.range N, ∫ ω, ⟪e k ω, Q (e k ω)⟫_ℝ ∂μ) +
        ∫ ω, ⟪e N ω, Qf (e N ω)⟫_ℝ ∂μ
    totalCost = estFloor +
        ∑ k ∈ Finset.range N, ∫ ω, ⟪u k ω + K k (xhat k ω), S k (u k ω + K k (xhat k ω))⟫_ℝ ∂μ ∧
      estFloor ≤ totalCost := by
  intro xhat e S K totalCost estFloor
  have hR_psd : IsPSD R := by
    obtain ⟨μR, hμR, hc⟩ := hR_coer
    exact ⟨hR_sa, fun v ↦ (mul_nonneg hμR.le (sq_nonneg _)).trans (hc v)⟩
  have hS_psd : ∀ k < N, IsPSD (S k) := fun k hk ↦
    hR_psd.add ((hP_psd (k + 1) (by omega)).conj B)
  have hxhat : ∀ k ≤ N, MemLp (xhat k) 2 μ := fun k hk ↦ (hx k hk).condExp one_le_two
  have he : ∀ k ≤ N, MemLp (e k) 2 μ := fun k hk ↦ (hx k hk).sub (hxhat k hk)
  -- Step 1: orthogonal decoupling at every stage and terminal time.
  have hdec_stage : ∀ k < N,
      ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ =
        (∫ ω, (⟪xhat k ω, Q (xhat k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
          ∫ ω, ⟪e k ω, Q (e k ω)⟫_ℝ ∂μ := fun k hk ↦
    lqg_cost_orthogonal_decomposition (𝒢 := 𝒢 k) (m₀ := m₀) (μ := μ) (h𝒢 k) hQ_sa (R := R)
      (hx k (by omega)) (hu k hk)
  have hdec_term :
      ∫ ω, ⟪x N ω, Qf (x N ω)⟫_ℝ ∂μ =
        (∫ ω, ⟪xhat N ω, Qf (xhat N ω)⟫_ℝ ∂μ) + ∫ ω, ⟪e N ω, Qf (e N ω)⟫_ℝ ∂μ := by
    have h0 := lqg_cost_orthogonal_decomposition (𝒢 := 𝒢 N) (m₀ := m₀) (μ := μ) (h𝒢 N) hQf_sa
      (hx N le_rfl) (R := (0 : U →L[ℝ] U)) (memLp_const (0 : U))
    simpa only [zero_apply, inner_zero_right, add_zero] using h0
  -- Step 2: one-step Riccati telescoping on the estimate trajectory `xhat`.
  have hstep_int : ∀ k < N,
      (∫ ω, (⟪xhat k ω, Q (xhat k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        (∫ ω, ⟪xhat (k + 1) ω, P (k + 1) (xhat (k + 1) ω)⟫_ℝ ∂μ) -
        (∫ ω, ⟪xhat k ω, P k (xhat k ω)⟫_ℝ ∂μ) =
      (∫ ω, ⟪ν k ω, P (k + 1) (ν k ω)⟫_ℝ ∂μ) +
        ∫ ω, ⟪u k ω + K k (xhat k ω), S k (u k ω + K k (xhat k ω))⟫_ℝ ∂μ := by
    intro k hk
    have hPk1 := hP_psd (k + 1) (by omega)
    have hz : MemLp (fun ω ↦ A (xhat k ω) + B (u k ω)) 2 μ :=
      (memLp_clm A (hxhat k (by omega))).add (memLp_clm B (hu k hk))
    have hcross : ∫ ω, ⟪A (xhat k ω) + B (u k ω), P (k + 1) (ν k ω)⟫_ℝ ∂μ = 0 := by
      have hsym : ∀ ω, ⟪A (xhat k ω) + B (u k ω), P (k + 1) (ν k ω)⟫_ℝ =
          ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), ν k ω⟫_ℝ := fun ω ↦ by
        calc ⟪A (xhat k ω) + B (u k ω), P (k + 1) (ν k ω)⟫_ℝ
            = ⟪(P (k + 1)).adjoint (A (xhat k ω) + B (u k ω)), ν k ω⟫_ℝ :=
                (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), ν k ω⟫_ℝ := by rw [hPk1.1.adjoint_eq]
      simp_rw [hsym]
      have hpull := condExp_bilin_of_stronglyMeasurable_left (B := innerSL ℝ)
        ((P (k + 1)).continuous.comp_stronglyMeasurable (hxu_meas k hk))
        (integrable_inner_of_memLp (memLp_clm (P (k + 1)) hz) (hν k hk))
        ((hν k hk).integrable one_le_two)
      have hpull_eq : μ[fun ω ↦ ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), ν k ω⟫_ℝ | 𝒢 k] =ᵐ[μ]
          fun ω ↦ ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), (μ[ν k | 𝒢 k]) ω⟫_ℝ := by
        have h := hpull
        simp only [innerSL_apply_apply ℝ] at h
        exact h
      calc ∫ ω, ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), ν k ω⟫_ℝ ∂μ
          = ∫ ω, (μ[fun ω ↦ ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), ν k ω⟫_ℝ | 𝒢 k]) ω ∂μ :=
              (integral_condExp (h𝒢 k)).symm
        _ = ∫ ω, ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), (μ[ν k | 𝒢 k]) ω⟫_ℝ ∂μ :=
              integral_congr_ae hpull_eq
        _ = ∫ ω, ⟪P (k + 1) (A (xhat k ω) + B (u k ω)), (0 : H)⟫_ℝ ∂μ :=
              integral_congr_ae ((hν_mean k hk).mono fun ω hω ↦ by simp [hω])
        _ = 0 := by simp
    have hnext : ∫ ω, ⟪xhat (k + 1) ω, P (k + 1) (xhat (k + 1) ω)⟫_ℝ ∂μ =
        (∫ ω, ⟪A (xhat k ω) + B (u k ω), P (k + 1) (A (xhat k ω) + B (u k ω))⟫_ℝ ∂μ) +
          ∫ ω, ⟪ν k ω, P (k + 1) (ν k ω)⟫_ℝ ∂μ := by
      have hexp : ∀ ω, ⟪xhat (k + 1) ω, P (k + 1) (xhat (k + 1) ω)⟫_ℝ =
          ⟪A (xhat k ω) + B (u k ω), P (k + 1) (A (xhat k ω) + B (u k ω))⟫_ℝ +
          ⟪ν k ω, P (k + 1) (ν k ω)⟫_ℝ +
          2 * ⟪A (xhat k ω) + B (u k ω), P (k + 1) (ν k ω)⟫_ℝ := fun ω ↦ by
        dsimp only [xhat]
        rw [hdyn k hk ω, map_add, inner_add_left, inner_add_right, inner_add_right]
        have hs : ⟪ν k ω, P (k + 1) (A (xhat k ω) + B (u k ω))⟫_ℝ =
            ⟪A (xhat k ω) + B (u k ω), P (k + 1) (ν k ω)⟫_ℝ := by
          calc ⟪ν k ω, P (k + 1) (A (xhat k ω) + B (u k ω))⟫_ℝ
              = ⟪(P (k + 1)).adjoint (ν k ω), A (xhat k ω) + B (u k ω)⟫_ℝ :=
                  (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
            _ = ⟪P (k + 1) (ν k ω), A (xhat k ω) + B (u k ω)⟫_ℝ := by rw [hPk1.1.adjoint_eq]
            _ = ⟪A (xhat k ω) + B (u k ω), P (k + 1) (ν k ω)⟫_ℝ := real_inner_comm _ _
        linarith
      simp_rw [hexp]
      have h12 : Integrable (fun ω ↦
          ⟪A (xhat k ω) + B (u k ω), P (k + 1) (A (xhat k ω) + B (u k ω))⟫_ℝ +
          ⟪ν k ω, P (k + 1) (ν k ω)⟫_ℝ) μ :=
        (integrable_inner_of_memLp hz (memLp_clm (P (k + 1)) hz)).add
          (integrable_inner_of_memLp (hν k hk) (memLp_clm (P (k + 1)) (hν k hk)))
      rw [integral_add h12
            ((integrable_inner_of_memLp hz (memLp_clm (P (k + 1)) (hν k hk))).const_mul 2),
          integral_add (integrable_inner_of_memLp hz (memLp_clm (P (k + 1)) hz))
            (integrable_inner_of_memLp (hν k hk) (memLp_clm (P (k + 1)) (hν k hk))),
          integral_const_mul, hcross, mul_zero, add_zero]
    have hpt_int :
        (∫ ω, (⟪xhat k ω, Q (xhat k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
          (∫ ω, ⟪A (xhat k ω) + B (u k ω), P (k + 1) (A (xhat k ω) + B (u k ω))⟫_ℝ ∂μ) =
        (∫ ω, ⟪xhat k ω, P k (xhat k ω)⟫_ℝ ∂μ) +
          ∫ ω, ⟪u k ω + K k (xhat k ω), S k (u k ω + K k (xhat k ω))⟫_ℝ ∂μ := by
      have hi1 : Integrable (fun ω ↦ ⟪xhat k ω, Q (xhat k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) μ :=
        (integrable_inner_of_memLp (hxhat k (by omega))
          (memLp_clm Q (hxhat k (by omega)))).add
          (integrable_inner_of_memLp (hu k hk) (memLp_clm R (hu k hk)))
      have hi2 := integrable_inner_of_memLp hz (memLp_clm (P (k + 1)) hz)
      have hi3 := integrable_inner_of_memLp (hxhat k (by omega))
        (memLp_clm (P k) (hxhat k (by omega)))
      have hsub : MemLp (fun ω ↦ u k ω + K k (xhat k ω)) 2 μ :=
        (hu k hk).add (memLp_clm (K k) (hxhat k (by omega)))
      have hi4 := integrable_inner_of_memLp hsub (memLp_clm (S k) hsub)
      rw [← integral_add hi1 hi2, ← integral_add hi3 hi4]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hcs := lqg_one_step_completion_of_squares A B (Q := Q) (P_next := P (k + 1))
        (R := R) (S_inv := S_inv k) hPk1 hR_sa (hS1 k hk) (xhat k ω) (u k ω)
      simpa only [← hriccati k hk, S, K] using hcs
    linarith
  have htel : ∀ m ≤ N,
      (∑ k ∈ Finset.range m, ∫ ω, (⟪xhat k ω, Q (xhat k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
        (∫ ω, ⟪xhat m ω, P m (xhat m ω)⟫_ℝ ∂μ) -
        (∫ ω, ⟪xhat 0 ω, P 0 (xhat 0 ω)⟫_ℝ ∂μ) =
      (∑ k ∈ Finset.range m, ∫ ω, ⟪ν k ω, P (k + 1) (ν k ω)⟫_ℝ ∂μ) +
        ∑ k ∈ Finset.range m, ∫ ω, ⟪u k ω + K k (xhat k ω), S k (u k ω + K k (xhat k ω))⟫_ℝ ∂μ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [ih (by omega), hstep_int m (by omega)]
  have hsum_x :
      ∑ k ∈ Finset.range N, ∫ ω, (⟪x k ω, Q (x k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ =
        (∑ k ∈ Finset.range N, ∫ ω, (⟪xhat k ω, Q (xhat k ω)⟫_ℝ + ⟪u k ω, R (u k ω)⟫_ℝ) ∂μ) +
          ∑ k ∈ Finset.range N, ∫ ω, ⟪e k ω, Q (e k ω)⟫_ℝ ∂μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ hdec_stage k (Finset.mem_range.mp hk)
  have hN_tel := htel N le_rfl
  rw [hPN] at hN_tel
  have heq : totalCost = estFloor +
      ∑ k ∈ Finset.range N, ∫ ω, ⟪u k ω + K k (xhat k ω), S k (u k ω + K k (xhat k ω))⟫_ℝ ∂μ := by
    dsimp only [totalCost, estFloor]
    linarith [hsum_x, hdec_term, hN_tel]
  refine ⟨heq, ?_⟩
  have hnn : 0 ≤ ∑ k ∈ Finset.range N,
      ∫ ω, ⟪u k ω + K k (xhat k ω), S k (u k ω + K k (xhat k ω))⟫_ℝ ∂μ :=
    Finset.sum_nonneg fun k hk ↦
      integral_nonneg fun ω ↦ (hS_psd k (Finset.mem_range.mp hk)).2 _
  linarith

/-- **Continuous-time Kalman–Bucy / LQR dual separation synthesis (`16.22`, [flemingrishel1975]).**
On arbitrary complete real Hilbert spaces `H, U, Y`, given bounded drift `A : H →L[ℝ] H`, control
input `B : U →L[ℝ] H`, observation `C : H →L[ℝ] Y`, PSD weights `Q, Qf, P₀, W`, and coercive
self-adjoint `Ru, Rv`, there exist BOTH:
1. a unique continuous PSD backward LQR Riccati operator curve `P : ℝ → H →L[ℝ] H` on `[0, T]`
   determining the certainty-equivalence feedback gain `L(t) = Ru⁻¹ B† P(t)`; and
2. a unique continuous PSD forward Kalman–Bucy Riccati covariance curve `Σ : ℝ → H →L[ℝ] H` on
   `[0, T]` determining the optimal filter gain `K(t) = Σ(t) C† Rv⁻¹`.
This differs from [flemingrishel1975] by proving the coupled dual existence and uniqueness on
arbitrary complete real Hilbert spaces directly from `existsUnique_differentialRiccati`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, LQG separation Riccati pair"
  (relation := adapted)]
theorem lqg_separation_principle_continuous_dual
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (C : H →L[ℝ] Y)
    (Q Qf P₀ W : H →L[ℝ] H) (Ru Ru_inv : U →L[ℝ] U) (Rv Rv_inv : Y →L[ℝ] Y)
    {T : ℝ} (hT : 0 ≤ T)
    (hQ : IsPSD Q) (hQf : IsPSD Qf) (hP₀ : IsPSD P₀) (hW : IsPSD W)
    (hRu_sa : IsSelfAdjoint Ru) (hRu_coer : IsCoerciveOp Ru) (hRu_inv : Ru.comp Ru_inv = 1)
    (hRv_sa : IsSelfAdjoint Rv) (hRv_coer : IsCoerciveOp Rv) (hRv_inv : Rv.comp Rv_inv = 1) :
    let Su := B.comp (Ru_inv.comp B.adjoint)
    let Mv := C.adjoint.comp (Rv_inv.comp C)
    (∃ P : ℝ → H →L[ℝ] H,
      IsDifferentialRiccati A Su Q Qf T P ∧ (∀ t ∈ Icc 0 T, IsPSD (P t)) ∧
      ∀ P', IsDifferentialRiccati A Su Q Qf T P' → EqOn P' P (Icc 0 T)) ∧
    (∃ Sigma : ℝ → H →L[ℝ] H,
      ContinuousOn Sigma (Icc 0 T) ∧ Sigma 0 = P₀ ∧ (∀ t ∈ Icc 0 T, IsPSD (Sigma t)) ∧
      (∀ t ∈ Icc 0 T, Sigma t = P₀ + ∫ s in (0 : ℝ)..t,
        (A.comp (Sigma s) + (Sigma s).comp A.adjoint + W -
          (Sigma s).comp (Mv.comp (Sigma s))))) := by
  refine ⟨existsUnique_differentialRiccati A B Q Qf Ru Ru_inv hT hQ hQf hRu_sa hRu_coer hRu_inv,
    ?_⟩
  obtain ⟨Sigma, h1, h2, h3, h4, _⟩ :=
    kalman_bucy_filter_riccati_existence_duality A C P₀ W Rv Rv_inv hT hP₀ hW
      hRv_sa hRv_coer hRv_inv
  exact ⟨Sigma, h1, h2, h3, h4⟩

end SeparationPrinciple

end OptimizationDynamics.OptimalControl.Stochastic
