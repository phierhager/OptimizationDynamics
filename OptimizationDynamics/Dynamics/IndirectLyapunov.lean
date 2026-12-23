/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OptimizationDynamics.Dynamics.SpectralStability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import OptimizationDynamics.Dynamics.LinearStability
import OptimizationDynamics.Dynamics.Linearization
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Discrete and continuous-time indirect Lyapunov stability and instability

This module extends `OptimizationDynamics.Dynamics.Linearization` with:

1. **Real Banach discrete linearization stability** (`nonlinear_real_spectral_stability`,
   `nonlinear_real_spectral_asymptotic_stability`) via `Complexification E`.
2. **Abstract discrete and continuous-time Chetaev instability theorems** on arbitrary real
   normed spaces (`discrete_chetaev_instability`, `continuous_chetaev_instability`).
3. **Banach-space spectral-splitting instability theorems** (no renorming required) for both
   discrete iterations (`discrete_splitting_instability`) and continuous-time ODEs
   `x' = A x + g(x)` (`continuous_splitting_instability`) with `‖g(x)‖ = o(‖x‖)`.
4. **Continuous-time indirect Lyapunov exponential stability** on arbitrary complex and real
   Banach spaces (`complex_continuous_linearization_exp_stability`,
   `real_continuous_linearization_exp_stability`) via Duhamel's formula and Grönwall's lemma.
5. **Hilbert-space Lyapunov quadratic instability** (`hilbert_lyapunov_quadratic_instability`)
   from an indefinite self-adjoint operator `P` with positive-definite Lyapunov derivative
   `A† P + P A ≥ c I`, valid on arbitrary (including infinite-dimensional) real Hilbert spaces.
6. **Finite-dimensional indirect Lyapunov instability without spectral-gap assumptions**
   (`finiteDim_discrete_spectral_instability`, `finiteDim_continuous_spectral_instability`)
   via conjugate-symmetric generalized eigenspace decomposition of `Complexification E`.

## References

* [khalil2002]
* [chetaev1961]
* [daleckii1974]
* [engel2000]
-/

set_option linter.style.longFile 2100

@[expose] public section

open Filter Function Metric Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace OptimizationDynamics

/-! ### 1. Real Banach discrete linearization stability -/

section RealDiscreteLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {T : E →L[ℝ] E} {p : E}

/-- **Real Banach nonlinear geometric stability from complexified spectral radius.**
Differentiability at a fixed point `p` and `spectralRadius ℂ (complexifyCLM T) < 1`
construct a positive block length, a neighborhood, and a geometric bound on every actual
real nonlinear iterate ([khalil2002]). -/
@[main_result, cite khalil2002 "Indirect Lyapunov method for discrete-time systems"
  (relation := exact)]
theorem nonlinear_real_spectral_stability (hf : HasFDerivAt f T p) (hfp : f p = p)
    (hρ : spectralRadius ℂ (Complexification.complexifyCLM T) < 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ R C q : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < q ∧ q < 1 ∧
      ∀ x, ‖x - p‖ < R → ∀ n : ℕ, ‖(f^[n]) x - p‖ ≤ C * q ^ (n / N) * ‖x - p‖ := by
  obtain ⟨N, hN, hpower⟩ := (real_spectral_radius_power_criterion T).mp hρ
  exact ⟨N, hN, nonlinear_power_stability hf hfp hN hpower⟩

/-- Attraction of a neighborhood and Lyapunov stability for real Banach discrete iterations
from complexified spectral radius strictly below one. -/
theorem nonlinear_real_spectral_asymptotic_stability (hf : HasFDerivAt f T p) (hfp : f p = p)
    (hρ : spectralRadius ℂ (Complexification.complexifyCLM T) < 1) :
    (∃ R : ℝ, 0 < R ∧ ∀ x, ‖x - p‖ < R →
      Tendsto (fun n : ℕ ↦ (f^[n]) x) atTop (𝓝 p)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ x, ‖x - p‖ < η → ∀ n : ℕ, ‖(f^[n]) x - p‖ < ε := by
  obtain ⟨N, hN, hpower⟩ := (real_spectral_radius_power_criterion T).mp hρ
  exact nonlinear_power_asymptotic_stability hf hfp hN hpower

end RealDiscreteLinearization

/-! ### 2. Abstract discrete and continuous-time Chetaev instability theorems -/

section Chetaev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **Discrete-time Chetaev instability theorem** on an arbitrary real normed space.
If a region `U` touches every neighborhood of `p` with `V > 0`, `V` is bounded above on
`U ∩ ball p ε₀`, and inside `U ∩ ball p ε₀ ∩ {V > 0}` the map `f` keeps states in `U`
while multiplying `V` by at least `ρ > 1`, then `p` is Lyapunov unstable ([chetaev1961]).
This differs from the classical continuous-time formulation by replacing the differential
inequality `V̇ > 0` with a discrete-time multiplicative growth factor `ρ > 1`. -/
@[main_result, cite chetaev1961 "Chetaev instability theorem (discrete-time analogue)"
  (relation := adapted)]
theorem discrete_chetaev_instability {f : E → E} {p : E} {U : Set E} {V : E → ℝ}
    {ε₀ M ρ : ℝ} (hε₀ : 0 < ε₀) (hρ : 1 < ρ)
    (htouch : ∀ δ : ℝ, 0 < δ → ∃ x ∈ U, ‖x - p‖ < δ ∧ 0 < V x)
    (hupper : ∀ x ∈ U, ‖x - p‖ < ε₀ → V x ≤ M)
    (hstep : ∀ x ∈ U, ‖x - p‖ < ε₀ → 0 < V x → f x ∈ U ∧ ρ * V x ≤ V (f x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : E, ‖x - p‖ < δ ∧
      ∃ n : ℕ, ε ≤ ‖(f^[n]) x - p‖ := by
  refine ⟨ε₀, hε₀, fun δ hδ ↦ ?_⟩
  obtain ⟨x, hxU, hxδ, hxV⟩ := htouch δ hδ
  refine ⟨x, hxδ, ?_⟩
  by_contra hstay
  push Not at hstay
  have hinv : ∀ n : ℕ, (f^[n]) x ∈ U ∧ ρ ^ n * V x ≤ V ((f^[n]) x) := by
    intro n
    induction n with
    | zero => simp [hxU]
    | succ n ih =>
      have hVpos : 0 < V ((f^[n]) x) :=
        lt_of_lt_of_le (mul_pos (pow_pos (by linarith) n) hxV) ih.2
      obtain ⟨hU', hV'⟩ := hstep ((f^[n]) x) ih.1 (hstay n) hVpos
      rw [iterate_succ_apply', pow_succ]
      refine ⟨hU', ?_⟩
      calc ρ ^ n * ρ * V x = ρ * (ρ ^ n * V x) := by ring
        _ ≤ ρ * V ((f^[n]) x) := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ ≤ V (f ((f^[n]) x)) := hV'
  have hbound : ∀ n : ℕ, ρ ^ n * V x ≤ M := fun n ↦
    (hinv n).2.trans (hupper _ (hinv n).1 (hstay n))
  have htend : Tendsto (fun n : ℕ ↦ ρ ^ n * V x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const hxV
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop M)).exists
  linarith [hbound n, hn]

omit [NormedSpace ℝ E] in
/-- **Continuous-time Chetaev instability theorem** on an arbitrary real normed space.
If every neighborhood of `p` meets a region `U` where `V > 0`, `V` is bounded above on
`U ∩ ball p ε₀`, and every trajectory starting in `U` with `V (x 0) > 0` that stays in
`ball p ε₀` satisfies `V (x 0) * exp (α * t) ≤ V (x t)` (`α > 0`), then no solution
family starting arbitrarily close to `p` can stay inside `ball p ε₀` for all `t ≥ 0`
([chetaev1961]). This differs from the classical ODE statement by expressing positive
invariance and exponential growth directly on a given trajectory family `sol`. -/
@[main_result, cite chetaev1961 "Chetaev instability theorem"
  (relation := adapted)]
theorem continuous_chetaev_instability {p : E} {U : Set E} {V : E → ℝ}
    {ε₀ M α : ℝ} (hε₀ : 0 < ε₀) (hα : 0 < α)
    (htouch : ∀ δ : ℝ, 0 < δ → ∃ x ∈ U, ‖x - p‖ < δ ∧ 0 < V x)
    (hupper : ∀ x ∈ U, ‖x - p‖ < ε₀ → V x ≤ M)
    (sol : E → ℝ → E)
    (_hsol_init : ∀ x, sol x 0 = x)
    (hgrow : ∀ x ∈ U, 0 < V x → (∀ t : ℝ, 0 ≤ t → ‖sol x t - p‖ < ε₀) →
      ∀ t : ℝ, 0 ≤ t → sol x t ∈ U ∧ V x * Real.exp (α * t) ≤ V (sol x t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : E, ‖x - p‖ < δ ∧
      ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖sol x t - p‖ := by
  refine ⟨ε₀, hε₀, fun δ hδ ↦ ?_⟩
  obtain ⟨x, hxU, hxδ, hxV⟩ := htouch δ hδ
  refine ⟨x, hxδ, ?_⟩
  by_contra hstay
  push Not at hstay
  have hg := hgrow x hxU hxV hstay
  have hbound : ∀ t : ℝ, 0 ≤ t → V x * Real.exp (α * t) ≤ M := fun t ht ↦
    (hg t ht).2.trans (hupper _ (hg t ht).1 (hstay t ht))
  have htend : Tendsto (fun t : ℝ ↦ V x * Real.exp (α * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hα)).const_mul_atTop hxV
  have hev : ∀ᶠ t : ℝ in atTop, 0 ≤ t ∧ M < V x * Real.exp (α * t) :=
    (eventually_ge_atTop (0 : ℝ)).and (htend.eventually (eventually_gt_atTop M))
  obtain ⟨t, ht0, hgt⟩ := hev.exists
  linarith [hbound t ht0, hgt]

end Chetaev

/-! ### 3. Banach-space cone-invariance instability (no renorming needed) -/

section SplittingInstability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Core cone-invariance step lemma** (used for both discrete and continuous-time Banach
instability without renorming). Given a continuous projection `P` with complement `Q = 1 - P`
and a linear operator `S` commuting with `P` such that `‖S x_u‖ ≥ 4 ‖x_u‖` and
`‖S x_s‖ ≤ r * ‖x_s‖` with `r ≤ 1`, any small perturbation `h` with `‖h‖ ≤ η ‖x‖`
preserves the cone `K = {x | ‖Q x‖ ≤ ‖P x‖}` and multiplies `‖P x‖` by at least `3`. -/
private lemma cone_invariance_step {P S : E →L[ℝ] E} (hP : P * P = P)
    (hcomm : S * P = P * S)
    {M_u M_s : ℝ} (hMu : 4 ≤ M_u) (hMs : M_s ≤ 1)
    (hu_exp : ∀ x : E, P x = x → M_u * ‖x‖ ≤ ‖S x‖)
    (hs_bound : ∀ x : E, P x = 0 → ‖S x‖ ≤ M_s * ‖x‖)
    {x h : E} (hcone : ‖x - P x‖ ≤ ‖P x‖)
    (hpert : (‖P‖ + ‖1 - P‖) * ‖h‖ ≤ (1 / 2 : ℝ) * ‖x‖) :
    ‖(S x + h) - P (S x + h)‖ ≤ ‖P (S x + h)‖ ∧ 3 * ‖P x‖ ≤ ‖P (S x + h)‖ := by
  let Q : E →L[ℝ] E := 1 - P
  have hQ_apply : ∀ y : E, Q y = y - P y := fun y ↦ rfl
  have hP_idem : ∀ y : E, P (P y) = P y := fun y ↦ by
    have := congrArg (fun L : E →L[ℝ] E ↦ L y) hP
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
  have hP_Q : ∀ y : E, P (Q y) = 0 := fun y ↦ by
    simp only [hQ_apply, map_sub, hP_idem, sub_self]
  have hP_S : ∀ y : E, P (S y) = S (P y) := fun y ↦ by
    have := congrArg (fun L : E →L[ℝ] E ↦ L y) hcomm.symm
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
  have hQ_S : ∀ y : E, Q (S y) = S (Q y) := fun y ↦ by
    simp only [hQ_apply, map_sub, hP_S]
  have hx_le : ‖x‖ ≤ 2 * ‖P x‖ := by
    have hsplit : x = P x + Q x := by simp [hQ_apply]
    calc ‖x‖ = ‖P x + Q x‖ := congrArg norm hsplit
      _ ≤ ‖P x‖ + ‖Q x‖ := norm_add_le _ _
      _ ≤ ‖P x‖ + ‖P x‖ := add_le_add le_rfl hcone
      _ = 2 * ‖P x‖ := by ring
  have hPh : ‖P h‖ ≤ ‖P x‖ := by
    have h1 : ‖P h‖ ≤ ‖P‖ * ‖h‖ := P.le_opNorm h
    have h2 : ‖P‖ * ‖h‖ ≤ (‖P‖ + ‖Q‖) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg Q)) (norm_nonneg h)
    have hp : (‖P‖ + ‖Q‖) * ‖h‖ ≤ (1 / 2 : ℝ) * ‖x‖ := hpert
    linarith [h1, h2, hp, hx_le]
  have hQh : ‖Q h‖ ≤ ‖P x‖ := by
    have h1 : ‖Q h‖ ≤ ‖Q‖ * ‖h‖ := Q.le_opNorm h
    have h2 : ‖Q‖ * ‖h‖ ≤ (‖P‖ + ‖Q‖) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg P)) (norm_nonneg h)
    have hp : (‖P‖ + ‖Q‖) * ‖h‖ ≤ (1 / 2 : ℝ) * ‖x‖ := hpert
    linarith [h1, h2, hp, hx_le]
  have hSPx : 4 * ‖P x‖ ≤ ‖S (P x)‖ :=
    (mul_le_mul_of_nonneg_right hMu (norm_nonneg _)).trans (hu_exp (P x) (hP_idem x))
  have hSQx : ‖S (Q x)‖ ≤ ‖P x‖ :=
    (hs_bound (Q x) (hP_Q x)).trans (by
      have h1 : M_s * ‖Q x‖ ≤ 1 * ‖Q x‖ := mul_le_mul_of_nonneg_right hMs (norm_nonneg _)
      have h2 : ‖Q x‖ ≤ ‖P x‖ := hcone
      linarith)
  have hP_new : 3 * ‖P x‖ ≤ ‖P (S x + h)‖ := by
    rw [map_add, hP_S]
    have hrev : ‖S (P x)‖ - ‖P h‖ ≤ ‖S (P x) + P h‖ := by
      have := norm_add_le (S (P x) + P h) (-P h)
      rw [add_neg_cancel_right, norm_neg] at this; linarith
    linarith
  have hQ_new : ‖Q (S x + h)‖ ≤ 2 * ‖P x‖ := by
    rw [map_add, hQ_S]
    exact (norm_add_le _ _).trans (by linarith)
  exact ⟨by change ‖Q (S x + h)‖ ≤ ‖P (S x + h)‖; linarith [hP_new, hQ_new, norm_nonneg (P x)],
    hP_new⟩

/-- **Banach-space discrete indirect Lyapunov instability from a spectral splitting.**
If `f` is differentiable at a fixed point `p` with derivative `T` admitting a continuous
projection `P` commuting with `T` (with nonzero unstable range `range P ≠ {0}`) and an
exponential gap `‖T^k|_{ker P}‖ ≤ M r_s^k`, `‖(T^k|_{range P})⁻¹‖ ≤ M r_u^{-k}` with
`r_s < r_u` and `1 < r_u`, then `p` is Lyapunov unstable for ANY `o(‖x - p‖)` nonlinearity
([daleckii1974]). -/
@[main_result, cite daleckii1974 "First-approximation instability under spectral dichotomy"
  (relation := exact)]
theorem discrete_splitting_instability {f : E → E} {T P : E →L[ℝ] E} {p : E}
    (hf : HasFDerivAt f T p) (hfp : f p = p)
    (hP : P * P = P) (hcomm : T * P = P * T)
    (hnontriv : ∃ u : E, P u = u ∧ u ≠ 0)
    {M r_s r_u : ℝ} (hM : 0 < M) (hrs : 0 < r_s) (hgap : r_s < r_u) (hru : 1 < r_u)
    (hs_bound : ∀ (k : ℕ) (x : E), P x = 0 → ‖(T ^ k) x‖ ≤ M * r_s ^ k * ‖x‖)
    (hu_exp : ∀ (k : ℕ) (x : E), P x = x → ‖x‖ ≤ M * r_u⁻¹ ^ k * ‖(T ^ k) x‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : E, ‖x - p‖ < δ ∧
      ∃ n : ℕ, ε ≤ ‖(f^[n]) x - p‖ := by
  have hru_pos : 0 < r_u := zero_lt_one.trans hru
  -- Choose a block length `N` so that `r_u^N / M ≥ 4` and `M² (r_s / r_u)^N ≤ 1 / 4`.
  have hgrow_lim : Tendsto (fun k : ℕ ↦ r_u ^ k / M) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hru).atTop_div_const hM
  have hratio_lim : Tendsto (fun k : ℕ ↦ M ^ 2 * (r_s / r_u) ^ k) atTop (𝓝 0) := by
    have hlt : r_s / r_u < 1 := (div_lt_one hru_pos).mpr hgap
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hrs.le hru_pos.le) hlt).const_mul (M ^ 2)
  obtain ⟨N, hN1, hN2⟩ :=
    ((hgrow_lim.eventually (eventually_ge_atTop (4 : ℝ))).and
      (hratio_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  -- Wait: for the cone step we need `M_s ≤ 1`, which holds whenever `r_s < 1` OR by scaling `S`!
  -- General case (`r_s` possibly `≥ 1`): divide both `M_u` and `M_s` by `M * r_s^N`? Even simpler:
  -- use `‖S x_s‖ ≤ (1/4) ‖S x_u‖` directly (which needs only `M² (r_s/r_u)^N ≤ 1/4`!).
  let S : E →L[ℝ] E := T ^ N
  have hcomm_N : S * P = P * S := (Commute.pow_left hcomm N).eq
  let M_u : ℝ := r_u ^ N / M
  let M_s : ℝ := M * r_s ^ N
  have hMu_ge : 4 ≤ M_u := hN1
  have hratio_le : M_s ≤ (1 / 4 : ℝ) * M_u := by
    have h1 : M ^ 2 * (r_s ^ N / r_u ^ N) ≤ 1 / 4 := by
      simpa only [div_pow] using hN2.le
    have hpow_pos : 0 < r_u ^ N := pow_pos hru_pos N
    have h2 : M * r_s ^ N ≤ (1 / 4 : ℝ) * (r_u ^ N / M) := by
      have hm := mul_le_mul_of_nonneg_right h1 (div_pos hpow_pos hM).le
      calc M * r_s ^ N = M ^ 2 * (r_s ^ N / r_u ^ N) * (r_u ^ N / M) := by
            field_simp [hM.ne', hpow_pos.ne']
        _ ≤ (1 / 4 : ℝ) * (r_u ^ N / M) := hm
    exact h2
  have hu_N : ∀ x : E, P x = x → M_u * ‖x‖ ≤ ‖S x‖ := fun x hx ↦ by
    have h := hu_exp N x hx
    rw [inv_pow] at h
    have hpow_pos : 0 < r_u ^ N := pow_pos hru_pos N
    calc M_u * ‖x‖ = (r_u ^ N / M) * ‖x‖ := rfl
      _ ≤ (r_u ^ N / M) * (M * (r_u ^ N)⁻¹ * ‖S x‖) :=
          mul_le_mul_of_nonneg_left h (div_nonneg hpow_pos.le hM.le)
      _ = ‖S x‖ := by field_simp [hM.ne', hpow_pos.ne']
  have hs_N : ∀ x : E, P x = 0 → ‖S x‖ ≤ M_s * ‖x‖ := hs_bound N
  let Q : E →L[ℝ] E := 1 - P
  let C_PQ : ℝ := ‖P‖ + ‖Q‖ + 1
  have hCPQ_pos : 0 < C_PQ := by dsimp [C_PQ]; positivity
  let η : ℝ := 1 / (2 * C_PQ)
  have hη_pos : 0 < η := by positivity
  have hfN := hf.iterate hfp N
  have hfpN := iterate_fixed hfp N
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp (hfN.isLittleO.def hη_pos)
  let U : Set E := {x | ‖(x - p) - P (x - p)‖ ≤ ‖P (x - p)‖}
  let V : E → ℝ := fun x ↦ ‖P (x - p)‖
  obtain ⟨u, huP, hu_ne⟩ := hnontriv
  obtain ⟨ε, hε, hinst⟩ := discrete_chetaev_instability (f := f^[N]) (p := p) (U := U) (V := V)
    (ε₀ := ε₀) (M := ‖P‖ * ε₀) (ρ := 3) hε₀ (by norm_num)
    (fun δ hδ ↦ by
      let t : ℝ := δ / (2 * ‖u‖)
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have ht_pos : 0 < t := div_pos hδ (by linarith)
      refine ⟨p + t • u, ?_, ?_, ?_⟩
      · change ‖((p + t • u) - p) - P ((p + t • u) - p)‖ ≤ ‖P ((p + t • u) - p)‖
        simp [map_smul, huP]
      · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]; field_simp [hu_pos.ne']; linarith
      · change 0 < ‖P ((p + t • u) - p)‖
        rw [add_sub_cancel_left, map_smul, huP, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact mul_pos ht_pos hu_pos)
    (fun x _ hx ↦ (P.le_opNorm (x - p)).trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg P)))
    (fun x hxU hxε _ ↦ by
      let y : E := x - p
      let h : E := (f^[N]) x - p - S y
      have hpert : ‖h‖ ≤ η * ‖y‖ := by
        have hb := hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hxε)
        have hb' : ‖(f^[N]) x - p - S (x - p)‖ ≤ η * ‖x - p‖ := by
          simpa only [Set.mem_ofPred_eq, S, hfpN] using hb
        exact hb'
      have hP_idem : ∀ z : E, P (P z) = P z := fun z ↦ by
        have := congrArg (fun L : E →L[ℝ] E ↦ L z) hP
        simpa only [ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply] using this
      have hP_Q : ∀ z : E, P (Q z) = 0 := fun z ↦ by simp [Q, map_sub, hP_idem]
      have hP_S : ∀ z : E, P (S z) = S (P z) := fun z ↦ by
        have := congrArg (fun L : E →L[ℝ] E ↦ L z) hcomm_N.symm
        simpa only [ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply] using this
      have hQ_S : ∀ z : E, Q (S z) = S (Q z) := fun z ↦ by simp [Q, map_sub, hP_S]
      have hy_le : ‖y‖ ≤ 2 * ‖P y‖ := by
        have hsplit : y = P y + Q y := by simp [Q]
        calc ‖y‖ = ‖P y + Q y‖ := congrArg norm hsplit
          _ ≤ ‖P y‖ + ‖Q y‖ := norm_add_le _ _
          _ ≤ ‖P y‖ + ‖P y‖ := add_le_add le_rfl hxU
          _ = 2 * ‖P y‖ := by ring
      have hPh : ‖P h‖ ≤ ‖P y‖ := by
        have h1 : ‖P h‖ ≤ ‖P‖ * (η * ‖y‖) := (P.le_opNorm h).trans
          (mul_le_mul_of_nonneg_left hpert (norm_nonneg P))
        have h2 : ‖P‖ * η ≤ 1 / 2 := by
          dsimp only [η, C_PQ]
          have : ‖P‖ ≤ ‖P‖ + ‖Q‖ + 1 := by linarith [norm_nonneg Q]
          calc ‖P‖ * (1 / (2 * (‖P‖ + ‖Q‖ + 1))) = ‖P‖ / (2 * (‖P‖ + ‖Q‖ + 1)) := by ring
            _ ≤ (‖P‖ + ‖Q‖ + 1) / (2 * (‖P‖ + ‖Q‖ + 1)) := by gcongr
            _ = 1 / 2 := by field_simp [hCPQ_pos.ne']
        calc ‖P h‖ ≤ (‖P‖ * η) * ‖y‖ := by simpa only [mul_assoc] using h1
          _ ≤ (1 / 2 : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
          _ ≤ (1 / 2 : ℝ) * (2 * ‖P y‖) := mul_le_mul_of_nonneg_left hy_le (by norm_num)
          _ = ‖P y‖ := by ring
      have hQh : ‖Q h‖ ≤ ‖P y‖ := by
        have h1 : ‖Q h‖ ≤ ‖Q‖ * (η * ‖y‖) := (Q.le_opNorm h).trans
          (mul_le_mul_of_nonneg_left hpert (norm_nonneg Q))
        have h2 : ‖Q‖ * η ≤ 1 / 2 := by
          dsimp only [η, C_PQ]
          have : ‖Q‖ ≤ ‖P‖ + ‖Q‖ + 1 := by linarith [norm_nonneg P]
          calc ‖Q‖ * (1 / (2 * (‖P‖ + ‖Q‖ + 1))) = ‖Q‖ / (2 * (‖P‖ + ‖Q‖ + 1)) := by ring
            _ ≤ (‖P‖ + ‖Q‖ + 1) / (2 * (‖P‖ + ‖Q‖ + 1)) := by gcongr
            _ = 1 / 2 := by field_simp [hCPQ_pos.ne']
        calc ‖Q h‖ ≤ (‖Q‖ * η) * ‖y‖ := by simpa only [mul_assoc] using h1
          _ ≤ (1 / 2 : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
          _ ≤ (1 / 2 : ℝ) * (2 * ‖P y‖) := mul_le_mul_of_nonneg_left hy_le (by norm_num)
          _ = ‖P y‖ := by ring
      have hSPy : M_u * ‖P y‖ ≤ ‖S (P y)‖ := hu_N (P y) (hP_idem y)
      have hSQy : ‖S (Q y)‖ ≤ (1 / 4 : ℝ) * (M_u * ‖P y‖) :=
        (hs_N (Q y) (hP_Q y)).trans (by
          have hMs_nn : 0 ≤ M_s := by dsimp [M_s]; positivity
          calc M_s * ‖Q y‖ ≤ M_s * ‖P y‖ := mul_le_mul_of_nonneg_left hxU hMs_nn
            _ ≤ (1 / 4 : ℝ) * M_u * ‖P y‖ := mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
            _ = (1 / 4 : ℝ) * (M_u * ‖P y‖) := by ring)
      have hnew_eq : (f^[N]) x - p = S y + h := by dsimp [h]; abel
      have hP_new : ‖S (P y)‖ - ‖P y‖ ≤ ‖P ((f^[N]) x - p)‖ := by
        rw [hnew_eq, map_add, hP_S]
        have hrev : ‖S (P y)‖ - ‖P h‖ ≤ ‖S (P y) + P h‖ := by
          have := norm_add_le (S (P y) + P h) (-P h)
          rw [add_neg_cancel_right, norm_neg] at this; linarith
        linarith
      have hQ_new : ‖Q ((f^[N]) x - p)‖ ≤ (1 / 4 : ℝ) * ‖S (P y)‖ + ‖P y‖ := by
        rw [hnew_eq, map_add, hQ_S]
        exact (norm_add_le _ _).trans (by linarith)
      have h4 : 4 * ‖P y‖ ≤ ‖S (P y)‖ :=
        (mul_le_mul_of_nonneg_right hMu_ge (norm_nonneg (P y))).trans hSPy
      refine ⟨?_, ?_⟩
      · change ‖Q ((f^[N]) x - p)‖ ≤ ‖P ((f^[N]) x - p)‖
        linarith [h4, hP_new, hQ_new, norm_nonneg (P y)]
      · change 3 * ‖P y‖ ≤ ‖P ((f^[N]) x - p)‖
        linarith [h4, hP_new, norm_nonneg (P y)])
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨x, hxδ, k, hk⟩ := hinst δ hδ
  exact ⟨x, hxδ, N * k, by rwa [iterate_mul]⟩

end SplittingInstability

/-! ### 4. Duhamel's formula and continuous-time indirect Lyapunov stability -/

section ContinuousDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Duhamel's variation-of-constants formula** for a differentiable solution of
`x'(t) = A (x t) + g (x t)` on `[0, t]`. -/
theorem duhamel_formula {A : E →L[ℝ] E} {g : E → E} {x : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt x (A (x s) + g (x s)) s)
    (hgc : ContinuousOn (fun s ↦ g (x s)) (Icc 0 t)) :
    x t = NormedSpace.exp (t • A) (x 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (g (x s)) := by
  let ψ : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • A) (x s)
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt ψ (NormedSpace.exp ((t - s) • A) (g (x s))) s := by
    intro s hs
    have hlin : HasDerivAt (fun r : ℝ ↦ (t - r) • A) (-A) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
        (hasDerivAt_id s).const_sub t
      simpa only [neg_one_smul] using hsub.smul_const A
    have hcomm : ∀ r : ℝ, Commute ((t - r) • A) (-A) := fun r ↦
      ((Commute.refl A).smul_left (t - r)).neg_right
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      have h := (hasDerivAt_exp_smul_const A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      simpa only [Function.comp_def, neg_smul, one_smul, mul_neg, neg_one_smul,
        ContinuousLinearMap.smul_comp, smul_neg] using h
    have happ := hexp.clm_apply (hx s hs)
    convert happ using 1
    simp only [map_add, neg_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    abel
  have hcont_int : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • A) (g (x s))) (Icc 0 t) := by
    have he : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A)) :=
      continuous_iff_continuousAt.mpr fun s ↦
        ((hasDerivAt_exp_smul_const A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)).continuousAt
    exact he.continuousOn.clm_apply hgc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hψ_deriv s (by simpa only [uIcc_of_le ht] using hs))
    (hcont_int.intervalIntegrable_of_Icc ht)
  have h0 : ψ 0 = NormedSpace.exp (t • A) (x 0) := by simp [ψ]
  have ht_eq : ψ t = x t := by simp [ψ]
  rw [h0, ht_eq] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- **Continuous-time indirect Lyapunov exponential stability from a Hurwitz bound.**
On any real Banach space `E`, if `‖exp (t • A)‖ ≤ M * exp (-α * t)` for `t ≥ 0` and
`g(0) = 0`, `Dg(0) = 0` (`g(x) = o(‖x‖)`), then every global solution of `x' = A x + g(x)`
starting in `‖x 0‖ < δ` satisfies `‖x t‖ ≤ M * exp (-(α / 2) * t) * ‖x 0‖` for all `t ≥ 0`. -/
theorem continuous_linearization_exp_stability_of_hurwitz {A : E →L[ℝ] E} {g : E → E}
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hdec : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-α * t))
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (0 : E →L[ℝ] E) 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ → E, ‖x 0‖ < δ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A (x t) + g (x t)) t) →
        (∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s ↦ g (x s)) (Icc 0 t)) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * Real.exp (-(α / 2) * t) * ‖x 0‖ := by
  let η : ℝ := α / (2 * M)
  have hη : 0 < η := div_pos hα (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hg.isLittleO.def hη)
  have hg_bound : ∀ y : E, ‖y‖ < r → ‖g y‖ ≤ η * ‖y‖ := fun y hy ↦ by
    have hb := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    exact by simpa only [Set.mem_ofPred_eq, hg0, sub_zero, zero_apply] using hb
  let δ : ℝ := r / (2 * M + 1)
  have hδ : 0 < δ := div_pos hr (by linarith)
  refine ⟨δ, hδ, fun x hx0 hdx hgc ↦ ?_⟩
  have hx_cont : ContinuousOn x (Ici 0) :=
    fun s hs ↦ (hdx s hs).continuousAt.continuousWithinAt
  -- Local Grönwall bound on any `[0, T]` where `‖x s‖ < r`.
  have hgron : ∀ T : ℝ, 0 ≤ T → (∀ s ∈ Icc (0 : ℝ) T, ‖x s‖ < r) →
      ∀ t ∈ Icc (0 : ℝ) T, ‖x t‖ ≤ M * Real.exp (-(α / 2) * t) * ‖x 0‖ := by
    intro T hT hstay
    let u : ℝ → ℝ := fun t ↦ Real.exp (α * t) * ‖x t‖
    have hu_cont : ContinuousOn u (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hx_cont.mono Icc_subset_Ici_self).norm)
    have hu_int : ∀ t ∈ Icc (0 : ℝ) T,
        u t ≤ M * ‖x 0‖ + (α / 2) * ∫ s in (0 : ℝ)..t, u s := by
      intro t ht
      have hduh := duhamel_formula ht.1 (fun s hs ↦ hdx s hs.1)
        (hgc t ht.1)
      have hnorm : ‖x t‖ ≤ M * Real.exp (-α * t) * ‖x 0‖ +
          ∫ s in (0 : ℝ)..t, M * Real.exp (-α * (t - s)) * (η * ‖x s‖) := by
        rw [hduh]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.le_opNorm (NormedSpace.exp (t • A)) _).trans
            (mul_le_mul_of_nonneg_right (hdec t ht.1) (norm_nonneg _))
        · have hint_norm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun s ↦ NormedSpace.exp ((t - s) • A) (g (x s))) ht.1
          refine hint_norm.trans ?_
          have hf1 : IntervalIntegrable
              (fun s ↦ ‖NormedSpace.exp ((t - s) • A) (g (x s))‖) volume 0 t := by
            have he : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • A)) (Icc 0 t) :=
              (continuous_iff_continuousAt.mpr fun s ↦
                ((hasDerivAt_exp_smul_const A (t - s)).scomp s
                  ((hasDerivAt_id s).const_sub t)).continuousAt).continuousOn
            exact (he.clm_apply (hgc t ht.1)).norm.intervalIntegrable_of_Icc ht.1
          have hf2 : IntervalIntegrable
              (fun s ↦ M * Real.exp (-α * (t - s)) * (η * ‖x s‖)) volume 0 t := by
            have h1 : ContinuousOn (fun s ↦ M * Real.exp (-α * (t - s))) (Icc 0 t) :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
            have h2 : ContinuousOn (fun s ↦ η * ‖x s‖) (Icc 0 t) :=
              continuousOn_const.mul (hx_cont.mono Icc_subset_Ici_self).norm
            exact (h1.mul h2).intervalIntegrable_of_Icc ht.1
          refine intervalIntegral.integral_mono_on ht.1 hf1 hf2 fun s hs ↦ ?_
          calc ‖NormedSpace.exp ((t - s) • A) (g (x s))‖
              ≤ ‖NormedSpace.exp ((t - s) • A)‖ * ‖g (x s)‖ :=
                (NormedSpace.exp ((t - s) • A)).le_opNorm _
            _ ≤ (M * Real.exp (-α * (t - s))) * (η * ‖x s‖) :=
                mul_le_mul (hdec (t - s) (sub_nonneg.mpr hs.2))
                  (hg_bound (x s) (hstay s ⟨hs.1, hs.2.trans ht.2⟩))
                  (norm_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (α * t)).le
      have hrew_int : Real.exp (α * t) *
          ∫ s in (0 : ℝ)..t, M * Real.exp (-α * (t - s)) * (η * ‖x s‖) =
          (α / 2) * ∫ s in (0 : ℝ)..t, u s := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [u, η]
        have hexp : Real.exp (α * t) * Real.exp (-α * (t - s)) = Real.exp (α * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (α * t) * (M * Real.exp (-α * (t - s)) * (α / (2 * M) * ‖x s‖))
            = (Real.exp (α * t) * Real.exp (-α * (t - s))) * (M * (α / (2 * M))) * ‖x s‖ := by ring
          _ = Real.exp (α * s) * (α / 2) * ‖x s‖ := by rw [hexp]; field_simp [hM.ne']
          _ = α / 2 * (Real.exp (α * s) * ‖x s‖) := by ring
      have hrew_0 : Real.exp (α * t) * (M * Real.exp (-α * t) * ‖x 0‖) = M * ‖x 0‖ := by
        calc Real.exp (α * t) * (M * Real.exp (-α * t) * ‖x 0‖)
            = M * (Real.exp (α * t) * Real.exp (-α * t)) * ‖x 0‖ := by ring
          _ = M * ‖x 0‖ := by rw [← Real.exp_add]; simp
      rw [mul_add, hrew_0, hrew_int] at hmul
      exact hmul
    -- Standard integral Grönwall inequality for `u t ≤ M ‖x 0‖ + (α/2) ∫₀ᵗ u s ds`.
    have hgron_u : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ M * ‖x 0‖ * Real.exp ((α / 2) * t) := by
      let w : ℝ → ℝ := fun t ↦ M * ‖x 0‖ + (α / 2) * ∫ s in (0 : ℝ)..t, u s
      let φ : ℝ → ℝ := fun t ↦ Real.exp (-(α / 2) * t) * w t
      have hw_cont : ContinuousOn w (Icc 0 T) := by
        refine continuousOn_const.add (continuousOn_const.mul ?_)
        have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          ((hu_cont.integrableOn_Icc (μ := volume)).mono_set (by rw [uIcc_of_le hT]))
        simpa only [uIcc_of_le hT] using hprim
      have hφ_cont : ContinuousOn φ (Icc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_cont
      have hφ_deriv : ∀ t ∈ interior (Icc (0 : ℝ) T),
          HasDerivAt φ (Real.exp (-(α / 2) * t) * ((α / 2) * (u t - w t))) t := by
        intro t ht
        rw [interior_Icc] at ht
        have hu_ii : IntervalIntegrable u volume 0 t :=
          (hu_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
        have hnhds : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hmeas : StronglyMeasurableAtFilter u (𝓝 t) volume :=
          (hu_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
            (nhdsWithin_eq_nhds.mpr hnhds).symm.le
        have hca : ContinuousAt u t := (hu_cont t ⟨ht.1.le, ht.2.le⟩).continuousAt hnhds
        have hI : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, u s) (u t) t :=
          intervalIntegral.integral_hasDerivAt_right hu_ii hmeas hca
        have hwd : HasDerivAt w ((α / 2) * u t) t := by
          have := (hasDerivAt_const t (M * ‖x 0‖)).add (hI.const_mul (α / 2))
          convert this using 1; simp
        have hed : HasDerivAt (fun r ↦ Real.exp (-(α / 2) * r))
            (Real.exp (-(α / 2) * t) * (-(α / 2))) t := by
          have := ((hasDerivAt_id t).const_mul (-(α / 2))).exp
          simpa only [Function.comp_def, id_eq, mul_one] using this
        convert hed.mul hwd using 1; ring
      intro t ht
      have hφ_le : φ t ≤ φ 0 := by
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
          (fun s hs ↦ (hφ_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hφ_deriv s hs).deriv]
            rw [interior_Icc] at hs
            have hle : u s ≤ w s := hu_int s ⟨hs.1.le, hs.2.le⟩
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hle)))
        exact hanti ⟨le_rfl, hT⟩ ht ht.1
      have hφ0 : φ 0 = M * ‖x 0‖ := by simp [φ, w]
      rw [hφ0] at hφ_le
      have hwt : w t ≤ M * ‖x 0‖ * Real.exp ((α / 2) * t) := by
        have hm := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos ((α / 2) * t)).le
        have hc : Real.exp ((α / 2) * t) * (Real.exp (-(α / 2) * t) * w t) = w t := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        simpa only [φ, hc, mul_comm (Real.exp ((α / 2) * t))] using hm
      exact (hu_int t ht).trans hwt
    intro t ht
    have h := hgron_u t ht
    dsimp only [u] at h
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-α * t)).le
    have hc1 : Real.exp (-α * t) * (Real.exp (α * t) * ‖x t‖) = ‖x t‖ := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hc2 : Real.exp (-α * t) * (M * ‖x 0‖ * Real.exp ((α / 2) * t)) =
        M * Real.exp (-(α / 2) * t) * ‖x 0‖ := by
      calc Real.exp (-α * t) * (M * ‖x 0‖ * Real.exp ((α / 2) * t))
          = M * (Real.exp (-α * t) * Real.exp ((α / 2) * t)) * ‖x 0‖ := by ring
        _ = M * Real.exp (-(α / 2) * t) * ‖x 0‖ := by rw [← Real.exp_add]; congr 2; ring
    linarith [hm, hc1, hc2]
  -- Bootstrap: `‖x t‖ < r` for all `t ≥ 0`!
  have hall : ∀ t : ℝ, 0 ≤ t → ‖x t‖ < r := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ r ≤ ‖x t‖}
    have hSne : S.Nonempty := hnot
    have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := by
      have hSclosed : IsClosed S :=
        isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap _
          ((isClosed_Ici (a := r)).preimage
            ((continuousOn_iff_continuous_domRestrict.mp hx_cont).norm))
        |> fun h ↦ by convert h using 1; ext t; simp [S, and_comm]
      exact hSclosed.csInf_mem hSne hSbdd
    have hM_x0 : M * ‖x 0‖ < r := by
      have h1 : (2 * M + 1) * ‖x 0‖ < r := (lt_div_iff₀' (by linarith : 0 < 2 * M + 1)).mp hx0
      have h2 : M * ‖x 0‖ ≤ (2 * M + 1) * ‖x 0‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (x 0))
      linarith
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1 fun h0 ↦ ?_
      have h0le : r ≤ ‖x 0‖ := h0 ▸ htstar_mem.2
      have hM1 : 1 ≤ M := by
        have := hdec 0 le_rfl; simp only [zero_smul, NormedSpace.exp_zero, mul_zero, Real.exp_zero,
          mul_one] at this
        by_cases hnt : Nontrivial E
        · have h1 : ‖(1 : E →L[ℝ] E)‖ = 1 := ContinuousLinearMap.norm_id
          linarith
        · have := not_nontrivial_iff_subsingleton.mp hnt
          have hx00 : ‖x 0‖ = 0 := by simp [Subsingleton.elim (x 0) 0]
          linarith [hr, h0le, hx00]
      nlinarith only [h0le, hM_x0, hM1, norm_nonneg (x 0)]
    have hlt_before : ∀ s ∈ Ico (0 : ℝ) tstar, ‖x s‖ < r := fun s hs ↦ by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (csInf_le hSbdd ⟨hs.1, hge⟩) hs.2
    have hbound_before : ∀ s ∈ Ico (0 : ℝ) tstar, ‖x s‖ ≤ M * ‖x 0‖ := fun s hs ↦ by
      have h1 := hgron s hs.1 (fun τ hτ ↦ hlt_before τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩) s ⟨hs.1, le_rfl⟩
      have hexp : Real.exp (-(α / 2) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hα, hs.1])
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hM.le hexp) (norm_nonneg _))
    have htend : Tendsto (fun s : ℝ ↦ ‖x s‖) (𝓝[Ico 0 tstar] tstar) (𝓝 ‖x tstar‖) :=
      ((hx_cont tstar htstar_mem.1).norm).mono_left
        (nhdsWithin_mono tstar fun s hs ↦ hs.1)
    have hle_tstar : ‖x tstar‖ ≤ M * ‖x 0‖ := by
      have : (𝓝[Ico 0 tstar] tstar).NeBot := by
        have : tstar ∈ closure (Ico 0 tstar) := by
          rw [closure_Ico htstar_pos.ne]; exact ⟨htstar_mem.1, le_rfl⟩
        exact mem_closure_iff_nhdsWithin_neBot.mp this
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hbound_before s hs)
    linarith [htstar_mem.2, hle_tstar, hM_x0]
  intro t ht
  exact hgron t ht (fun s hs ↦ hall s hs.1) t ⟨ht, le_rfl⟩

/-- **Continuous-time indirect Lyapunov exponential stability on arbitrary real Banach spaces.**
If `A : E →L[ℝ] E` has strictly negative spectral abscissa (`∀ λ ∈ σ(A_ℂ), Re λ < 0`) and
`g(0) = 0`, `Dg(0) = 0` (`g(x) = o(‖x‖)`), then there exist `δ > 0`, `M > 0`, `α > 0` such that
every global solution `x : ℝ → E` of `x'(t) = A (x t) + g (x t)` with `‖x 0‖ < δ` satisfies
`‖x t‖ ≤ M * exp (-α * t) * ‖x 0‖` for all `t ≥ 0` ([khalil2002]). -/
@[main_result, cite khalil2002 "Lyapunov indirect method for continuous-time systems"
  (relation := exact)]
theorem real_continuous_linearization_exp_stability {A : E →L[ℝ] E} {g : E → E}
    (hspec : ∀ lam ∈ spectrum ℂ (Complexification.complexifyCLM A), lam.re < 0)
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (0 : E →L[ℝ] E) 0) :
    ∃ δ M α : ℝ, 0 < δ ∧ 0 < M ∧ 0 < α ∧
      ∀ x : ℝ → E, ‖x 0‖ < δ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A (x t) + g (x t)) t) →
        (∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s ↦ g (x s)) (Icc 0 t)) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨M, α, hM, hα, hdec⟩ := (real_bounded_hurwitz_iff A).mp hspec
  obtain ⟨δ, hδ, hb⟩ := continuous_linearization_exp_stability_of_hurwitz hM hα hdec hg0 hg
  exact ⟨δ, M, α / 2, hδ, hM, by linarith, hb⟩

/-- **Continuous-time indirect Lyapunov exponential stability on arbitrary complex Banach
spaces** ([khalil2002]). -/
@[main_result, cite khalil2002 "Complex Banach indirect Lyapunov stability"
  (relation := exact)]
theorem complex_continuous_linearization_exp_stability {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {g : H → H}
    (hspec : ∀ lam ∈ spectrum ℂ A, lam.re < 0)
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (0 : H →L[ℂ] H) 0) :
    ∃ δ M α : ℝ, 0 < δ ∧ 0 < M ∧ 0 < α ∧
      ∀ x : ℝ → H, ‖x 0‖ < δ →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (A (x t) + g (x t)) t) →
        (∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s ↦ g (x s)) (Icc 0 t)) →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨M, α, hM, hα, hdec⟩ := (complex_bounded_hurwitz_iff A).mp hspec
  let AR : H →L[ℝ] H := A.restrictScalars ℝ
  have hdec_R : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • AR)‖ ≤ M * Real.exp (-α * t) := by
    intro t ht
    have hexp_eq : ∀ x : H, NormedSpace.exp (t • AR) x = NormedSpace.exp ((t : ℂ) • A) x := by
      intro x
      have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℝ)⁻¹ • (t • AR) ^ n)
          (NormedSpace.exp (t • AR)) :=
        NormedSpace.expSeries_hasSum_exp_of_mem_ball' (t • AR) (by
          rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
      have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℂ)⁻¹ • ((t : ℂ) • A) ^ n)
          (NormedSpace.exp ((t : ℂ) • A)) :=
        NormedSpace.expSeries_hasSum_exp_of_mem_ball' ((t : ℂ) • A) (by
          rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
      have h1x := h1.map (ContinuousLinearMap.apply ℝ H x).toAddMonoidHom
        (ContinuousLinearMap.apply ℝ H x).continuous
      have h2x := h2.map (ContinuousLinearMap.apply ℂ H x).toAddMonoidHom
        (ContinuousLinearMap.apply ℂ H x).continuous
      refine h1x.unique (h2x.congr_fun fun n ↦ ?_)
      have hpow : ∀ k : ℕ, ((t • AR) ^ k) x = (((t : ℂ) • A) ^ k) x := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih]
          rfl
      change ((n.factorial : ℕ) : ℝ)⁻¹ • ((t • AR) ^ n) x =
        ((n.factorial : ℕ) : ℂ)⁻¹ • (((t : ℂ) • A) ^ n) x
      rw [hpow n]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.coe_smul]
    refine (NormedSpace.exp (t • AR)).opNorm_le_bound (by positivity) fun x ↦ ?_
    rw [hexp_eq x]
    exact ((NormedSpace.exp ((t : ℂ) • A)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg x))
  obtain ⟨δ, hδ, hb⟩ := continuous_linearization_exp_stability_of_hurwitz hM hα hdec_R hg0
    (hg.restrictScalars ℝ)
  exact ⟨δ, M, α / 2, hδ, hM, by linarith, hb⟩

end ContinuousDuhamel

/-! ### 5. Hilbert-space Lyapunov quadratic instability (infinite-dimensional) -/

section HilbertQuadraticInstability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert-space Lyapunov quadratic instability theorem** (arbitrary, possibly
infinite-dimensional, real Hilbert spaces). If `P : H →L[ℝ] H` is self-adjoint, takes a
strictly positive value `⟪u, P u⟫ > 0`, and satisfies the strict Lyapunov inequality
`c * ‖x‖² ≤ ⟪x, (A† P + P A) x⟫` (`c > 0`), then the origin is Lyapunov unstable for
`x' = A x + g(x)` with `g(x) = o(‖x‖)` ([khalil2002]). This differs from finite-dimensional
matrix statements by allowing an arbitrary (possibly infinite-dimensional) real Hilbert space. -/
@[main_result, cite khalil2002 "Lyapunov instability theorem via indefinite quadratic form"
  (relation := adapted)]
theorem hilbert_lyapunov_quadratic_instability {A P : H →L[ℝ] H} {g : H → H}
    (hsa : IsSelfAdjoint P) {c : ℝ} (hc : 0 < c)
    (hpos : ∃ u : H, 0 < ⟪u, P u⟫_ℝ)
    (hlyap : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪x, (A.adjoint.comp P + P.comp A) x⟫_ℝ)
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (0 : H →L[ℝ] H) 0)
    (sol : H → ℝ → H)
    (hsol_init : ∀ x, sol x 0 = x)
    (hsol_deriv : ∀ x, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (sol x) (A (sol x t) + g (sol x t)) t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : H, ‖x‖ < δ ∧
      ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖sol x t‖ := by
  obtain ⟨u, hu⟩ := hpos
  have hP_pos : 0 < ‖P‖ := by
    by_contra h0
    have hPn : P = 0 := norm_le_zero_iff.mp (le_of_not_gt h0)
    simp [hPn] at hu
  let η : ℝ := c / (4 * ‖P‖)
  have hη : 0 < η := div_pos hc (by positivity)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp (hg.isLittleO.def hη)
  have hg_bound : ∀ y : H, ‖y‖ < ε₀ → ‖g y‖ ≤ η * ‖y‖ := fun y hy ↦ by
    have hb := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    exact by simpa only [Set.mem_ofPred_eq, hg0, sub_zero, zero_apply] using hb
  let V : H → ℝ := fun x ↦ ⟪x, P x⟫_ℝ
  let α : ℝ := c / (2 * ‖P‖)
  have hα : 0 < α := div_pos hc (by positivity)
  have hV_up : ∀ x : H, V x ≤ ‖P‖ * ‖x‖ ^ 2 := fun x ↦ by
    calc ⟪x, P x⟫_ℝ ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg _)
      _ = ‖P‖ * ‖x‖ ^ 2 := by ring
  have hinst := continuous_chetaev_instability (p := (0 : H)) (U := univ) (V := V)
    (ε₀ := ε₀) (M := ‖P‖ * ε₀ ^ 2) (α := α) hε₀ hα
    (fun δ hδ ↦ by
      have hu_pos : 0 < ‖u‖ := by
        by_contra h0; have : u = 0 := norm_le_zero_iff.mp (le_of_not_gt h0); simp [this] at hu
      let s : ℝ := δ / (2 * ‖u‖)
      have hs : 0 < s := div_pos hδ (by linarith)
      refine ⟨s • u, mem_univ _, ?_, ?_⟩
      · rw [sub_zero, norm_smul, Real.norm_of_nonneg hs.le]
        dsimp [s]; field_simp [hu_pos.ne']; linarith
      · change 0 < ⟪s • u, P (s • u)⟫_ℝ
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        exact mul_pos hs (mul_pos hs hu))
    (fun x _ hx ↦ by
      have hx' : ‖x‖ < ε₀ := by simpa only [sub_zero] using hx
      exact (hV_up x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx'.le 2)
        hP_pos.le))
    sol hsol_init
    (fun x _ hxV hstay ↦ by
      let W : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * V (sol x t)
      have hW_deriv : ∀ t : ℝ, 0 ≤ t →
          ∃ d : ℝ, HasDerivAt W d t ∧ 0 ≤ d := by
        intro t ht
        have hxt := hsol_deriv x t ht
        have hPxt : HasDerivAt (fun r ↦ P (sol x r)) (P (A (sol x t) + g (sol x t))) t :=
          P.hasFDerivAt.comp_hasDerivAt t hxt
        have hVt : HasDerivAt (fun r ↦ V (sol x r))
            (⟪sol x t, P (A (sol x t) + g (sol x t))⟫_ℝ +
              ⟪A (sol x t) + g (sol x t), P (sol x t)⟫_ℝ) t :=
          HasDerivAt.inner ℝ hxt hPxt
        have hexp : HasDerivAt (fun r ↦ Real.exp (-α * r)) (Real.exp (-α * t) * (-α)) t := by
          simpa [mul_one] using ((hasDerivAt_id t).const_mul (-α)).exp
        refine ⟨Real.exp (-α * t) * (-α * V (sol x t) +
            (⟪sol x t, P (A (sol x t) + g (sol x t))⟫_ℝ +
              ⟪A (sol x t) + g (sol x t), P (sol x t)⟫_ℝ)), ?_, ?_⟩
        · convert hexp.mul hVt using 1; ring
        · refine mul_nonneg (Real.exp_pos _).le ?_
          have hlin_eq : ⟪sol x t, P (A (sol x t))⟫_ℝ + ⟪A (sol x t), P (sol x t)⟫_ℝ =
              ⟪sol x t, (A.adjoint.comp P + P.comp A) (sol x t)⟫_ℝ := by
            simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
            rw [← ContinuousLinearMap.adjoint_inner_right A (sol x t) (P (sol x t)), add_comm]
          have hpert_eq : ⟪sol x t, P (g (sol x t))⟫_ℝ = ⟪g (sol x t), P (sol x t)⟫_ℝ := by
            have hPadj : P.adjoint = P := hsa
            rw [← ContinuousLinearMap.adjoint_inner_left P (sol x t) (g (sol x t)), hPadj,
              real_inner_comm]
          have hsplit : ⟪sol x t, P (A (sol x t) + g (sol x t))⟫_ℝ +
              ⟪A (sol x t) + g (sol x t), P (sol x t)⟫_ℝ =
              ⟪sol x t, (A.adjoint.comp P + P.comp A) (sol x t)⟫_ℝ +
                2 * ⟪g (sol x t), P (sol x t)⟫_ℝ := by
            rw [map_add, inner_add_right, inner_add_left, hpert_eq]
            linarith [hlin_eq]
          rw [hsplit]
          have hxt_lt : ‖sol x t‖ < ε₀ := by simpa only [sub_zero] using hstay t ht
          have hg_est : |2 * ⟪g (sol x t), P (sol x t)⟫_ℝ| ≤ (c / 2) * ‖sol x t‖ ^ 2 := by
            have h1 : |⟪g (sol x t), P (sol x t)⟫_ℝ| ≤ ‖g (sol x t)‖ * ‖P (sol x t)‖ :=
              abs_real_inner_le_norm _ _
            have h2 := hg_bound (sol x t) hxt_lt
            have h3 := P.le_opNorm (sol x t)
            calc |2 * ⟪g (sol x t), P (sol x t)⟫_ℝ|
                = 2 * |⟪g (sol x t), P (sol x t)⟫_ℝ| := by rw [abs_mul, abs_of_pos (by norm_num)]
              _ ≤ 2 * (‖g (sol x t)‖ * ‖P (sol x t)‖) := by gcongr
              _ ≤ 2 * ((η * ‖sol x t‖) * (‖P‖ * ‖sol x t‖)) := by gcongr
              _ = 2 * η * ‖P‖ * ‖sol x t‖ ^ 2 := by ring
              _ = (c / 2) * ‖sol x t‖ ^ 2 := by dsimp [η]; field_simp [hP_pos.ne']; ring
          have hlow := hlyap (sol x t)
          have hup : α * V (sol x t) ≤ (c / 2) * ‖sol x t‖ ^ 2 := by
            calc α * V (sol x t) ≤ α * (‖P‖ * ‖sol x t‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hV_up (sol x t)) hα.le
              _ = (c / 2) * ‖sol x t‖ ^ 2 := by dsimp [α]; field_simp [hP_pos.ne']
          linarith [(abs_le.mp hg_est).1, hlow, hup]
      have hmono : MonotoneOn W (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht ↦ (hW_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            rw [interior_Ici] at ht
            exact (hW_deriv t ht.le).choose_spec.1.differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [interior_Ici] at ht
            have hd := (hW_deriv t ht.le).choose_spec
            rw [hd.1.deriv]; exact hd.2)
      intro t ht
      refine ⟨mem_univ _, ?_⟩
      have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      simp only [W, mul_zero, Real.exp_zero, one_mul, hsol_init] at hle
      have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (α * t)).le
      have hcanc : Real.exp (α * t) * (Real.exp (-α * t) * V (sol x t)) = V (sol x t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith [hm, hcanc])
  simpa only [sub_zero] using hinst

end HilbertQuadraticInstability

/-! ### 6. Continuous-time Banach-space splitting instability -/

section ContinuousSplittingInstability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space continuous-time indirect Lyapunov instability from a spectral splitting.**
If `A : E →L[ℝ] E` admits a continuous projection `P` commuting with `A` (with nonzero unstable
range `range P ≠ {0}`) and an exponential dichotomy `‖exp (t A)|_{ker P}‖ ≤ M e^{β t}`,
`‖x‖ ≤ M e^{-γ t} ‖exp (t A) x‖` on `range P` with `β < γ` and `0 < γ`, then `0` is Lyapunov
unstable for `x' = A x + g(x)` for ANY `o(‖x‖)` nonlinearity `g` ([daleckii1974]). -/
@[main_result, cite daleckii1974 "Continuous-time instability under spectral dichotomy"
  (relation := exact)]
theorem continuous_splitting_instability {A P : E →L[ℝ] E} {g : E → E}
    (hP : P * P = P) (hcomm : A * P = P * A)
    (hnontriv : ∃ u : E, P u = u ∧ u ≠ 0)
    {M β γ : ℝ} (hM : 0 < M) (hgap : β < γ) (hγ : 0 < γ)
    (hs_bound : ∀ t : ℝ, 0 ≤ t → ∀ x : E, P x = 0 →
      ‖NormedSpace.exp (t • A) x‖ ≤ M * Real.exp (β * t) * ‖x‖)
    (hu_exp : ∀ t : ℝ, 0 ≤ t → ∀ x : E, P x = x →
      ‖x‖ ≤ M * Real.exp (-γ * t) * ‖NormedSpace.exp (t • A) x‖)
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (0 : E →L[ℝ] E) 0)
    (sol : E → ℝ → E)
    (hsol_init : ∀ x, sol x 0 = x)
    (hsol_deriv : ∀ x, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (sol x) (A (sol x t) + g (sol x t)) t)
    (hsol_gcont : ∀ x, ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s ↦ g (sol x s)) (Icc 0 t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : E, ‖x‖ < δ ∧
      ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖sol x t‖ := by
  -- Choose `T > 0` so that `exp (γ T) / M ≥ 4` and `M² exp ((β - γ) T) ≤ 1 / 4`.
  have hgrow_lim : Tendsto (fun T : ℝ ↦ Real.exp (γ * T) / M) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)).atTop_div_const hM
  have hratio_lim : Tendsto (fun T : ℝ ↦ M ^ 2 * Real.exp ((β - γ) * T)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun T : ℝ ↦ (β - γ) * T) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hgap) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (M ^ 2)
  obtain ⟨T, hT_pos, hT1, hT2⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((hgrow_lim.eventually (eventually_ge_atTop (4 : ℝ))).and
        (hratio_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))).exists
  let S : E →L[ℝ] E := NormedSpace.exp (T • A)
  have hcomm_S : S * P = P * S := by
    have hc : Commute (T • A) P := (show Commute A P from hcomm).smul_left T
    have hpow : ∀ n : ℕ, (T • A) ^ n * P = P * (T • A) ^ n := fun n ↦ (hc.pow_left n).eq
    have hs := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) (T • A) (by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    have hL := hs.map (ContinuousLinearMap.compL ℝ E E E P).toAddMonoidHom
      (ContinuousLinearMap.compL ℝ E E E P).continuous
    have hR := hs.map ((ContinuousLinearMap.compL ℝ E E E).flip P).toAddMonoidHom
      ((ContinuousLinearMap.compL ℝ E E E).flip P).continuous
    have hres := hL.unique (hR.congr_fun fun n ↦ by
      change P * (((n.factorial : ℕ) : ℝ)⁻¹ • (T • A) ^ n) =
        (((n.factorial : ℕ) : ℝ)⁻¹ • (T • A) ^ n) * P
      rw [mul_smul_comm, smul_mul_assoc, hpow n])
    exact hres.symm
  let Q : E →L[ℝ] E := 1 - P
  let M_u : ℝ := Real.exp (γ * T) / M
  let M_s : ℝ := M * Real.exp (β * T)
  have hMu_ge : 4 ≤ M_u := hT1
  have hratio_le : M_s ≤ (1 / 4 : ℝ) * M_u := by
    have h1 : M ^ 2 * Real.exp ((β - γ) * T) ≤ 1 / 4 := hT2.le
    have hsplit : Real.exp ((β - γ) * T) = Real.exp (β * T) / Real.exp (γ * T) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hsplit] at h1
    have hp : 0 < Real.exp (γ * T) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_right h1 (div_pos hp hM).le
    calc M_s = M ^ 2 * (Real.exp (β * T) / Real.exp (γ * T)) * (Real.exp (γ * T) / M) := by
          dsimp [M_s]; field_simp [hM.ne', hp.ne']
      _ ≤ (1 / 4 : ℝ) * (Real.exp (γ * T) / M) := hm
  have hu_T : ∀ x : E, P x = x → M_u * ‖x‖ ≤ ‖S x‖ := fun x hx ↦ by
    have h := hu_exp T hT_pos.le x hx
    have hp : 0 < Real.exp (γ * T) := Real.exp_pos _
    have hneg : Real.exp (-γ * T) = (Real.exp (γ * T))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg] at h
    calc M_u * ‖x‖ = (Real.exp (γ * T) / M) * ‖x‖ := rfl
      _ ≤ (Real.exp (γ * T) / M) * (M * (Real.exp (γ * T))⁻¹ * ‖S x‖) :=
          mul_le_mul_of_nonneg_left h (div_nonneg hp.le hM.le)
      _ = ‖S x‖ := by field_simp [hM.ne', hp.ne']
  have hs_T : ∀ x : E, P x = 0 → ‖S x‖ ≤ M_s * ‖x‖ := hs_bound T hT_pos.le
  -- Bound `‖exp (s • A)‖ ≤ C_A` for `s ∈ [0, T]`.
  let C_A : ℝ := Real.exp (T * ‖A‖)
  have hCA_pos : 0 < C_A := Real.exp_pos _
  have hCA_bound : ∀ s ∈ Icc (0 : ℝ) T, ‖NormedSpace.exp (s • A)‖ ≤ C_A := fun s hs ↦ by
    have hexp_le : ‖NormedSpace.exp (s • A)‖ ≤ Real.exp ‖s • A‖ := by
      have hpow_le : ∀ k : ℕ, ‖(s • A) ^ k‖ ≤ ‖s • A‖ ^ k := fun k ↦ by
        cases k with
        | zero =>
          simp only [pow_zero]
          by_cases hnt : Nontrivial E
          · exact ContinuousLinearMap.norm_id.le
          · have := not_nontrivial_iff_subsingleton.mp hnt
            simp [Subsingleton.elim (1 : E →L[ℝ] E) 0]
        | succ k =>
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, pow_succ]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
      have hts := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) (s • A) (by
        rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).tsum_eq.symm
      rw [hts]
      have hbound : ∀ k : ℕ, ‖((k.factorial : ℕ) : ℝ)⁻¹ • (s • A) ^ k‖ ≤
          ‖s • A‖ ^ k / (k.factorial : ℝ) := fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hpow_le k) (by positivity)
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖s • A‖ ^ k / (k.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun k ↦ by
            rw [norm_norm]; exact hbound k
      · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        refine Summable.tsum_le_tsum hbound ?_ (Real.summable_pow_div_factorial _)
        exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
          (Real.summable_pow_div_factorial _)
    calc ‖NormedSpace.exp (s • A)‖
        ≤ Real.exp ‖s • A‖ := hexp_le
      _ = Real.exp (s * ‖A‖) := by rw [norm_smul, Real.norm_of_nonneg hs.1]
      _ ≤ Real.exp (T * ‖A‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg A))
  let C_PQ : ℝ := ‖P‖ + ‖Q‖ + 1
  have hCPQ_pos : 0 < C_PQ := by dsimp [C_PQ]; positivity
  let η : ℝ := min (1 / (C_A * T)) (1 / (4 * C_PQ * T * C_A ^ 2 * Real.exp 1))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hg.isLittleO.def hη_pos)
  have hg_bound : ∀ y : E, ‖y‖ < r → ‖g y‖ ≤ η * ‖y‖ := fun y hy ↦ by
    have hb := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    exact by simpa only [Set.mem_ofPred_eq, hg0, sub_zero, zero_apply] using hb
  -- One-step Duhamel perturbation estimate on `[t₀, t₀ + T]`.
  have hstep : ∀ (x : E) (t₀ : ℝ), 0 ≤ t₀ →
      (∀ s ∈ Icc (0 : ℝ) T, ‖sol x (t₀ + s)‖ < r) →
      ‖(sol x (t₀ + T) - S (sol x t₀))‖ ≤ (1 / (4 * C_PQ)) * ‖sol x t₀‖ := by
    intro x t₀ ht₀ hstay
    let y : ℝ → E := fun s ↦ sol x (t₀ + s)
    have hy_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt y (A (y s) + g (y s)) s := fun s hs ↦ by
      have := (hsol_deriv x (t₀ + s) (by linarith [ht₀, hs.1])).scomp s
        ((hasDerivAt_id s).const_add t₀)
      simpa only [y, one_smul, Function.comp_def, id_eq] using this
    have hy_gcont : ∀ s ∈ Icc (0 : ℝ) T, ContinuousOn (fun τ ↦ g (y τ)) (Icc 0 s) := fun s hs ↦
      (hsol_gcont x (t₀ + s) (by linarith [ht₀, hs.1])).comp
        (continuous_const.add continuous_id).continuousOn
        fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hy_cont : ContinuousOn y (Icc 0 T) :=
      fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
    -- Local Grönwall bound: `‖y s‖ ≤ C_A * exp 1 * ‖y 0‖` for `s ∈ [0, T]`.
    have hy_gron : ∀ s ∈ Icc (0 : ℝ) T, ‖y s‖ ≤ C_A * Real.exp 1 * ‖y 0‖ := by
      let w : ℝ → ℝ := fun s ↦ C_A * ‖y 0‖ + (C_A * η) * ∫ τ in (0 : ℝ)..s, ‖y τ‖
      have hw_cont : ContinuousOn w (Icc 0 T) :=
        continuousOn_const.add (continuousOn_const.mul (by
          have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
            ((hy_cont.norm.integrableOn_Icc (μ := volume)).mono_set (fun τ hτ ↦ by
              rwa [uIcc_of_le hT_pos.le] at hτ))
          simpa only [uIcc_of_le hT_pos.le] using hp))
      have hle_w : ∀ s ∈ Icc (0 : ℝ) T, ‖y s‖ ≤ w s := fun s hs ↦ by
        have hduh := duhamel_formula hs.1 (fun τ hτ ↦ hy_deriv τ ⟨hτ.1, hτ.2.trans hs.2⟩)
          (hy_gcont s hs)
        rw [hduh]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.le_opNorm (NormedSpace.exp (s • A)) _).trans
            (mul_le_mul_of_nonneg_right (hCA_bound s hs) (norm_nonneg _))
        · refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
          have hf1 : IntervalIntegrable
              (fun τ ↦ ‖NormedSpace.exp ((s - τ) • A) (g (y τ))‖) volume 0 s := by
            have he : ContinuousOn (fun τ ↦ NormedSpace.exp ((s - τ) • A)) (Icc 0 s) :=
              (continuous_iff_continuousAt.mpr fun τ ↦
                ((hasDerivAt_exp_smul_const A (s - τ)).scomp τ
                  ((hasDerivAt_id τ).const_sub s)).continuousAt).continuousOn
            exact (he.clm_apply (hy_gcont s hs)).norm.intervalIntegrable_of_Icc hs.1
          have hf2 : IntervalIntegrable (fun τ ↦ C_A * η * ‖y τ‖) volume 0 s :=
            ((hy_cont.mono (Icc_subset_Icc_right hs.2)).norm.const_mul _).intervalIntegrable_of_Icc
              hs.1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hs.1 hf1 hf2 fun τ hτ ↦ ?_
          calc ‖NormedSpace.exp ((s - τ) • A) (g (y τ))‖
              ≤ ‖NormedSpace.exp ((s - τ) • A)‖ * ‖g (y τ)‖ :=
                (NormedSpace.exp ((s - τ) • A)).le_opNorm _
            _ ≤ C_A * (η * ‖y τ‖) := mul_le_mul
                (hCA_bound (s - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, hs.2]⟩)
                (hg_bound (y τ) (hstay τ ⟨hτ.1, hτ.2.trans hs.2⟩))
                (norm_nonneg _) hCA_pos.le
            _ = C_A * η * ‖y τ‖ := by ring
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-(C_A * η) * s) * w s
      have hφ_cont : ContinuousOn φ (Icc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_cont
      have hφ_deriv : ∀ s ∈ interior (Icc (0 : ℝ) T),
          HasDerivAt φ (Real.exp (-(C_A * η) * s) * ((C_A * η) * (‖y s‖ - w s))) s := by
        intro s hs
        rw [interior_Icc] at hs
        have hii : IntervalIntegrable (fun τ ↦ ‖y τ‖) volume 0 s :=
          (hy_cont.mono (Icc_subset_Icc_right hs.2.le)).norm.intervalIntegrable_of_Icc hs.1.le
        have hnhds : Icc (0 : ℝ) T ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hmeas : StronglyMeasurableAtFilter (fun τ ↦ ‖y τ‖) (𝓝 s) volume :=
          ((hy_cont.norm).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
            ((nhdsWithin_eq_nhds.mpr hnhds).symm.le)
        have hca : ContinuousAt (fun τ ↦ ‖y τ‖) s :=
          (hy_cont.norm s ⟨hs.1.le, hs.2.le⟩).continuousAt hnhds
        have hI : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, ‖y τ‖) ‖y s‖ s :=
          intervalIntegral.integral_hasDerivAt_right hii hmeas hca
        have hwd : HasDerivAt w ((C_A * η) * ‖y s‖) s := by
          have := (hasDerivAt_const s (C_A * ‖y 0‖)).add (hI.const_mul (C_A * η))
          convert this using 1; simp
        have hed : HasDerivAt (fun r ↦ Real.exp (-(C_A * η) * r))
            (Real.exp (-(C_A * η) * s) * (-(C_A * η))) s := by
          have := ((hasDerivAt_id s).const_mul (-(C_A * η))).exp
          simpa only [Function.comp_def, id_eq, mul_one] using this
        convert hed.mul hwd using 1; ring
      intro s hs
      have hφ_le : φ s ≤ φ 0 :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
          (fun τ hτ ↦ (hφ_deriv τ hτ).differentiableAt.differentiableWithinAt)
          (fun τ hτ ↦ by
            rw [(hφ_deriv τ hτ).deriv]
            rw [interior_Icc] at hτ
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (sub_nonpos.mpr (hle_w τ ⟨hτ.1.le, hτ.2.le⟩))))
          ⟨le_rfl, hT_pos.le⟩ hs hs.1
      have hφ0 : φ 0 = C_A * ‖y 0‖ := by simp [φ, w]
      rw [hφ0] at hφ_le
      have hws : w s ≤ C_A * ‖y 0‖ * Real.exp ((C_A * η) * s) := by
        have hm := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos ((C_A * η) * s)).le
        have hc : Real.exp ((C_A * η) * s) * (Real.exp (-(C_A * η) * s) * w s) = w s := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        simpa only [φ, hc, mul_comm (Real.exp ((C_A * η) * s))] using hm
      have hexp1 : Real.exp ((C_A * η) * s) ≤ Real.exp 1 := by
        refine Real.exp_le_exp.mpr ?_
        have hη1 : η ≤ 1 / (C_A * T) := min_le_left _ _
        calc (C_A * η) * s ≤ (C_A * η) * T := by gcongr; exact hs.2
          _ ≤ (C_A * (1 / (C_A * T))) * T := by gcongr
          _ = 1 := by field_simp [hCA_pos.ne', hT_pos.ne']
      calc ‖y s‖ ≤ w s := hle_w s hs
        _ ≤ C_A * ‖y 0‖ * Real.exp 1 := hws.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
        _ = C_A * Real.exp 1 * ‖y 0‖ := by ring
    -- Apply Duhamel on `[0, T]` and bound the integral remainder.
    have hduh := duhamel_formula hT_pos.le hy_deriv (hy_gcont T ⟨hT_pos.le, le_rfl⟩)
    have heq_sub : sol x (t₀ + T) - S (sol x t₀) =
        ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (g (y s)) := by
      simpa only [y, S, add_zero] using sub_eq_of_eq_add' hduh
    rw [heq_sub]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_A ^ 2 * Real.exp 1 * η * ‖sol x t₀‖) fun s hs ↦ ?_).trans ?_
    · rw [uIoc_of_le hT_pos.le] at hs
      have hsm : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      calc ‖NormedSpace.exp ((T - s) • A) (g (y s))‖
          ≤ ‖NormedSpace.exp ((T - s) • A)‖ * ‖g (y s)‖ :=
            ContinuousLinearMap.le_opNorm (NormedSpace.exp ((T - s) • A)) _
        _ ≤ C_A * (η * ‖y s‖) := mul_le_mul
            (hCA_bound (T - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩)
            (hg_bound (y s) (hstay s hsm)) (norm_nonneg _) hCA_pos.le
        _ ≤ C_A * (η * (C_A * Real.exp 1 * ‖y 0‖)) := by gcongr; exact hy_gron s hsm
        _ = C_A ^ 2 * Real.exp 1 * η * ‖sol x t₀‖ := by simp only [y, add_zero]; ring
    · rw [sub_zero, abs_of_pos hT_pos]
      have hη2 : η ≤ 1 / (4 * C_PQ * T * C_A ^ 2 * Real.exp 1) := min_le_right _ _
      calc C_A ^ 2 * Real.exp 1 * η * ‖sol x t₀‖ * T
          = (T * C_A ^ 2 * Real.exp 1 * η) * ‖sol x t₀‖ := by ring
        _ ≤ (T * C_A ^ 2 * Real.exp 1 * (1 / (4 * C_PQ * T * C_A ^ 2 * Real.exp 1))) *
              ‖sol x t₀‖ := by gcongr
        _ = (1 / (4 * C_PQ)) * ‖sol x t₀‖ := by
            field_simp [hCPQ_pos.ne', hT_pos.ne', hCA_pos.ne', (Real.exp_pos 1).ne']
  -- Conclude Lyapunov instability by iterating the cone invariance step at times `k * T`.
  obtain ⟨u, huP, hu_ne⟩ := hnontriv
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  let s₀ : ℝ := δ / (2 * ‖u‖)
  have hs₀ : 0 < s₀ := div_pos hδ (by linarith)
  let x : E := s₀ • u
  refine ⟨x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hs₀.le]
    dsimp [s₀]; field_simp [hu_pos.ne']; linarith
  · by_contra hstay
    push Not at hstay
    have hP_idem : ∀ z : E, P (P z) = P z := fun z ↦ by
      have := congrArg (fun L : E →L[ℝ] E ↦ L z) hP
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
    have hP_Q : ∀ z : E, P (Q z) = 0 := fun z ↦ by simp [Q, map_sub, hP_idem]
    have hP_S : ∀ z : E, P (S z) = S (P z) := fun z ↦ by
      have := congrArg (fun L : E →L[ℝ] E ↦ L z) hcomm_S.symm
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
    have hQ_S : ∀ z : E, Q (S z) = S (Q z) := fun z ↦ by simp [Q, map_sub, hP_S]
    have hPx_pos : 0 < ‖P x‖ := by
      rw [map_smul, huP, norm_smul, Real.norm_of_nonneg hs₀.le]
      exact mul_pos hs₀ hu_pos
    have hinv : ∀ k : ℕ,
        ‖Q (sol x (k * T))‖ ≤ ‖P (sol x (k * T))‖ ∧
        (3 : ℝ) ^ k * ‖P x‖ ≤ ‖P (sol x (k * T))‖ := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, hsol_init, pow_zero, one_mul]
        exact ⟨by simp [Q, x, map_smul, huP], le_rfl⟩
      | succ k ih =>
        let z : E := sol x (k * T)
        let h : E := sol x ((k + 1 : ℕ) * T) - S z
        have heq_t : ((k + 1 : ℕ) : ℝ) * T = k * T + T := by push_cast; ring
        have hpert : ‖h‖ ≤ (1 / (4 * C_PQ)) * ‖z‖ := by
          dsimp only [h, z]; rw [heq_t]
          exact hstep x (k * T) (by positivity) fun s hs ↦ hstay _ (by
            linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hT_pos.le])
        have hz_le : ‖z‖ ≤ 2 * ‖P z‖ := by
          have hsp : z = P z + Q z := by simp [Q]
          calc ‖z‖ = ‖P z + Q z‖ := congrArg norm hsp
            _ ≤ ‖P z‖ + ‖Q z‖ := norm_add_le _ _
            _ ≤ ‖P z‖ + ‖P z‖ := add_le_add le_rfl ih.1
            _ = 2 * ‖P z‖ := by ring
        have hPh : ‖P h‖ ≤ (1 / 2 : ℝ) * ‖P z‖ := by
          have h1 : ‖P h‖ ≤ ‖P‖ * ((1 / (4 * C_PQ)) * ‖z‖) :=
            (P.le_opNorm h).trans (mul_le_mul_of_nonneg_left hpert (norm_nonneg P))
          have h2 : ‖P‖ ≤ C_PQ := by dsimp [C_PQ]; linarith [norm_nonneg Q]
          calc ‖P h‖ ≤ C_PQ * ((1 / (4 * C_PQ)) * ‖z‖) :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
            _ = (1 / 4 : ℝ) * ‖z‖ := by field_simp [hCPQ_pos.ne']
            _ ≤ (1 / 4 : ℝ) * (2 * ‖P z‖) := mul_le_mul_of_nonneg_left hz_le (by norm_num)
            _ = (1 / 2 : ℝ) * ‖P z‖ := by ring
        have hQh : ‖Q h‖ ≤ (1 / 2 : ℝ) * ‖P z‖ := by
          have h1 : ‖Q h‖ ≤ ‖Q‖ * ((1 / (4 * C_PQ)) * ‖z‖) :=
            (Q.le_opNorm h).trans (mul_le_mul_of_nonneg_left hpert (norm_nonneg Q))
          have h2 : ‖Q‖ ≤ C_PQ := by dsimp [C_PQ]; linarith [norm_nonneg P]
          calc ‖Q h‖ ≤ C_PQ * ((1 / (4 * C_PQ)) * ‖z‖) :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
            _ = (1 / 4 : ℝ) * ‖z‖ := by field_simp [hCPQ_pos.ne']
            _ ≤ (1 / 4 : ℝ) * (2 * ‖P z‖) := mul_le_mul_of_nonneg_left hz_le (by norm_num)
            _ = (1 / 2 : ℝ) * ‖P z‖ := by ring
        have hSPz : M_u * ‖P z‖ ≤ ‖S (P z)‖ := hu_T (P z) (hP_idem z)
        have hSQz : ‖S (Q z)‖ ≤ (1 / 4 : ℝ) * (M_u * ‖P z‖) :=
          (hs_T (Q z) (hP_Q z)).trans (by
            have hMs_nn : 0 ≤ M_s := by dsimp [M_s]; positivity
            calc M_s * ‖Q z‖ ≤ M_s * ‖P z‖ := mul_le_mul_of_nonneg_left ih.1 hMs_nn
              _ ≤ (1 / 4 : ℝ) * M_u * ‖P z‖ := mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
              _ = (1 / 4 : ℝ) * (M_u * ‖P z‖) := by ring)
        have hnew : sol x ((k + 1 : ℕ) * T) = S z + h := by dsimp [h]; abel
        have hP_new : ‖S (P z)‖ - (1 / 2 : ℝ) * ‖P z‖ ≤ ‖P (sol x ((k + 1 : ℕ) * T))‖ := by
          rw [hnew, map_add, hP_S]
          have hrev : ‖S (P z)‖ - ‖P h‖ ≤ ‖S (P z) + P h‖ := by
            have := norm_add_le (S (P z) + P h) (-P h)
            rw [add_neg_cancel_right, norm_neg] at this; linarith
          linarith
        have hQ_new : ‖Q (sol x ((k + 1 : ℕ) * T))‖ ≤
            (1 / 4 : ℝ) * ‖S (P z)‖ + (1 / 2 : ℝ) * ‖P z‖ := by
          rw [hnew, map_add, hQ_S]
          exact (norm_add_le _ _).trans (by linarith)
        have h4 : 4 * ‖P z‖ ≤ ‖S (P z)‖ :=
          (mul_le_mul_of_nonneg_right hMu_ge (norm_nonneg (P z))).trans hSPz
        refine ⟨by linarith [h4, hP_new, hQ_new, norm_nonneg (P z)], ?_⟩
        rw [pow_succ']
        have h3 : 3 * ‖P z‖ ≤ ‖P (sol x ((k + 1 : ℕ) * T))‖ := by
          linarith [h4, hP_new, norm_nonneg (P z)]
        nlinarith [ih.2, h3]
    have hbound : ∀ k : ℕ, (3 : ℝ) ^ k * ‖P x‖ ≤ ‖P‖ * r := fun k ↦
      (hinv k).2.trans ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hstay _ (by positivity)).le (norm_nonneg P)))
    have htend : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ k * ‖P x‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const hPx_pos
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_gt_atTop (‖P‖ * r))).exists
    linarith [hbound k, hk]

end ContinuousSplittingInstability

/-! ### 7. Finite-dimensional indirect Lyapunov instability (no spectral gap assumption) -/

section FiniteDimSpectralInstability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: `Complexification E` is finite-dimensional over `ℂ` whenever `E` is over `ℝ`. -/
private lemma finiteDimensional_complexification :
    FiniteDimensional ℂ (Complexification E) := by
  let e : (E × E) ≃ₗ[ℝ] Complexification E :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun z ↦ (z.re, z.im)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℝ (Complexification E) := e.finiteDimensional
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (Complexification E)

private lemma spectralRadius_lt_one_of_spectrum_lt_one {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    (h : ∀ μ ∈ spectrum ℂ a, ‖μ‖ < 1) : spectralRadius ℂ a < 1 := by
  by_cases hsub : Subsingleton A
  · simp [spectralRadius]
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨w, hw, hmax⟩ :=
    (spectrum.isCompact a).exists_isMaxOn (spectrum.nonempty a) continuous_norm.continuousOn
  have hle : spectralRadius ℂ a ≤ (‖w‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    exact iSup₂_le fun μ hμ ↦ by exact_mod_cast (hmax hμ : ‖μ‖ ≤ ‖w‖)
  exact hle.trans_lt (by exact_mod_cast h w hw)

private lemma clm_mem_spectrum_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (L : W →L[ℂ] W) (μ : ℂ) :
    μ ∈ spectrum ℂ L ↔ μ ∈ spectrum ℂ L.toLinearMap := by
  simp only [spectrum.mem_iff]
  refine not_congr ⟨fun ⟨U, hU⟩ ↦ ⟨⟨(algebraMap ℂ (W →L[ℂ] W) μ - L).toLinearMap,
    U.inv.toLinearMap,
    by
      ext x; exact congrArg (fun f : W →L[ℂ] W ↦ f x)
        (show (algebraMap ℂ (W →L[ℂ] W) μ - L) * U.inv = 1 by rw [← hU]; exact U.val_inv),
    by
      ext x; exact congrArg (fun f : W →L[ℂ] W ↦ f x)
        (show U.inv * (algebraMap ℂ (W →L[ℂ] W) μ - L) = 1 by rw [← hU]; exact U.inv_val)⟩, rfl⟩,
    fun ⟨U, hU⟩ ↦ ⟨⟨algebraMap ℂ (W →L[ℂ] W) μ - L,
      U.inv.toContinuousLinearMap,
      by
        ext x; exact congrArg (fun f : W →ₗ[ℂ] W ↦ f x)
          (show (algebraMap ℂ (W →L[ℂ] W) μ - L).toLinearMap * U.inv = 1 by
            rw [show (algebraMap ℂ (W →L[ℂ] W) μ - L).toLinearMap =
              algebraMap ℂ (W →ₗ[ℂ] W) μ - L.toLinearMap from rfl, ← hU]; exact U.val_inv),
      by
        ext x; exact congrArg (fun f : W →ₗ[ℂ] W ↦ f x)
          (show U.inv * (algebraMap ℂ (W →L[ℂ] W) μ - L).toLinearMap = 1 by
            rw [show (algebraMap ℂ (W →L[ℂ] W) μ - L).toLinearMap =
              algebraMap ℂ (W →ₗ[ℂ] W) μ - L.toLinearMap from rfl, ← hU]; exact U.inv_val)⟩, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Conjugate action on generalized eigenspaces of `complexifyCLM L`. -/
private lemma conj_mem_maxGenEigenspace (L : E →L[ℝ] E) {μ : ℂ} {z : Complexification E}
    (hz : z ∈ Module.End.maxGenEigenspace (Complexification.complexifyCLM L).toLinearMap μ) :
    Complexification.conj z ∈
      Module.End.maxGenEigenspace (Complexification.complexifyCLM L).toLinearMap
        (starRingEnd ℂ μ) := by
  rw [Module.End.mem_maxGenEigenspace] at hz ⊢
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, ?_⟩
  have hcomm : ∀ (n : ℕ) (w : Complexification E),
      (((Complexification.complexifyCLM L).toLinearMap -
        algebraMap ℂ _ (starRingEnd ℂ μ)) ^ n) (Complexification.conj w) =
      Complexification.conj
        ((((Complexification.complexifyCLM L).toLinearMap - algebraMap ℂ _ μ) ^ n) w) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      change Complexification.complexifyCLM L (Complexification.conj _) -
          starRingEnd ℂ μ • Complexification.conj _ =
        Complexification.conj (Complexification.complexifyCLM L _ - μ • _)
      rw [Complexification.complexifyCLM_comm_conj, ← Complexification.conj_smul]
      ext <;> simp [sub_eq_add_neg, Complexification.conj_add]
  have hstep : (((Complexification.complexifyCLM L).toLinearMap -
      (starRingEnd ℂ μ) • 1) ^ k) (Complexification.conj z) =
      Complexification.conj ((((Complexification.complexifyCLM L).toLinearMap -
        μ • 1) ^ k) z) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hcomm k z
  rw [hstep, hk]
  ext <;> simp

/-- **Generalized eigenspace spectral splitting** on any finite-dimensional real normed space.
For any conjugation-invariant spectral criterion `pred : ℂ → Prop` (e.g. `1 < ‖μ‖` or
`0 < μ.re`), `E` decomposes as a direct sum `range P ⊕ ker P` of `L`-invariant subspaces such
that `spectrum ℂ (L_ℂ|_{range P}) ⊆ {μ | pred μ}` and
`spectrum ℂ (L_ℂ|_{ker P}) ⊆ {μ | ¬ pred μ}`. -/
private lemma finiteDim_real_spectral_splitting (L : E →L[ℝ] E)
    (pred : ℂ → Prop) (hconj : ∀ μ : ℂ, pred (starRingEnd ℂ μ) ↔ pred μ) :
    ∃ (P : E →L[ℝ] E) (Wu Ws : Submodule ℂ (Complexification E)),
      P * P = P ∧ L * P = P * L ∧
      (∀ z : Complexification E, z ∈ Wu ↔ Complexification.complexifyCLM P z = z) ∧
      (∀ z : Complexification E, z ∈ Ws ↔ Complexification.complexifyCLM P z = 0) ∧
      (∀ z ∈ Wu, Complexification.complexifyCLM L z ∈ Wu) ∧
      (∀ z ∈ Ws, Complexification.complexifyCLM L z ∈ Ws) ∧
      ((∃ lam ∈ spectrum ℂ (Complexification.complexifyCLM L), pred lam) →
        ∃ u : E, P u = u ∧ u ≠ 0) ∧
      (∀ (μ : ℂ), ∀ (v : Wu), v ≠ 0 →
        Complexification.complexifyCLM L v.val = μ • v.val → pred μ) ∧
      (∀ (μ : ℂ), ∀ (v : Ws), v ≠ 0 →
        Complexification.complexifyCLM L v.val = μ • v.val → ¬ pred μ) := by
  have : FiniteDimensional ℂ (Complexification E) := finiteDimensional_complexification
  let LC : Module.End ℂ (Complexification E) := (Complexification.complexifyCLM L).toLinearMap
  let Wu : Submodule ℂ (Complexification E) := ⨆ (μ : ℂ) (_ : pred μ), LC.maxGenEigenspace μ
  let Ws : Submodule ℂ (Complexification E) := ⨆ (μ : ℂ) (_ : ¬ pred μ), LC.maxGenEigenspace μ
  have hind := LC.independent_maxGenEigenspace
  have hsup : Wu ⊔ Ws = ⊤ := by
    have htop := Module.End.iSup_maxGenEigenspace_eq_top LC
    refine top_unique ?_
    rw [← htop]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : pred μ
    · exact le_sup_of_le_left (le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hμ)
    · exact le_sup_of_le_right (le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hμ)
  have hdisj : Disjoint Wu Ws :=
    hind.disjoint_biSup_biSup (s := {μ | pred μ}) (t := {μ | ¬ pred μ})
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1)
  have hcompl : IsCompl Wu Ws := ⟨hdisj, codisjoint_iff.mpr hsup⟩
  -- Invariance under `LC`.
  have hWu_inv : ∀ z ∈ Wu, LC z ∈ Wu := by
    intro z hz
    have hmem : ∀ μ : ℂ, pred μ → ∀ w ∈ LC.maxGenEigenspace μ, LC w ∈ Wu := fun μ hμ w hw ↦
      le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hμ (LC.mapsTo_maxGenEigenspace_of_comm rfl μ hw)
    induction hz using Submodule.iSup_induction' with
    | mem μ w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem hμ w' hw' => exact hmem μ hμ w' hw'
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Wu.add_mem ha hb
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Wu.add_mem ha hb
  have hWs_inv : ∀ z ∈ Ws, LC z ∈ Ws := by
    intro z hz
    have hmem : ∀ μ : ℂ, ¬ pred μ → ∀ w ∈ LC.maxGenEigenspace μ, LC w ∈ Ws := fun μ hμ w hw ↦
      le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hμ (LC.mapsTo_maxGenEigenspace_of_comm rfl μ hw)
    induction hz using Submodule.iSup_induction' with
    | mem μ w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem hμ w' hw' => exact hmem μ hμ w' hw'
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Ws.add_mem ha hb
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Ws.add_mem ha hb
  -- Invariance under `Complexification.conj`.
  have hconj0 : Complexification.conj (0 : Complexification E) = 0 := by ext <;> simp
  have hWu_conj : ∀ z ∈ Wu, Complexification.conj z ∈ Wu := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem μ w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem hμ w' hw' =>
        exact le_biSup (fun ν ↦ LC.maxGenEigenspace ν) ((hconj μ).mpr hμ)
          (conj_mem_maxGenEigenspace L hw')
      | zero => simp [hconj0]
      | add _ _ _ _ ha hb => rw [Complexification.conj_add]; exact Wu.add_mem ha hb
    | zero => simp [hconj0]
    | add _ _ _ _ ha hb => rw [Complexification.conj_add]; exact Wu.add_mem ha hb
  have hWs_conj : ∀ z ∈ Ws, Complexification.conj z ∈ Ws := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem μ w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem hμ w' hw' =>
        exact le_biSup (fun ν ↦ LC.maxGenEigenspace ν) (mt (hconj μ).mp hμ)
          (conj_mem_maxGenEigenspace L hw')
      | zero => simp [hconj0]
      | add _ _ _ _ ha hb => rw [Complexification.conj_add]; exact Ws.add_mem ha hb
    | zero => simp [hconj0]
    | add _ _ _ _ ha hb => rw [Complexification.conj_add]; exact Ws.add_mem ha hb
  -- Complex projection `PC` onto `Wu` along `Ws`.
  let PC : Complexification E →ₗ[ℂ] Complexification E :=
    Wu.subtype.comp (Submodule.projectionOnto Wu Ws hcompl)
  have hPC_of_mem_u : ∀ z ∈ Wu, PC z = z := fun z hz ↦ by
    simp [PC, Submodule.projectionOnto_apply_left hcompl ⟨z, hz⟩]
  have hPC_of_mem_s : ∀ z ∈ Ws, PC z = 0 := fun z hz ↦ by
    simp [PC, Submodule.projectionOnto_apply_right hcompl ⟨z, hz⟩]
  have hdecomp : ∀ z : Complexification E, ∃ u ∈ Wu, ∃ s ∈ Ws, z = u + s := fun z ↦ by
    have hz : z ∈ Wu ⊔ Ws := hsup.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, s, hs, heq⟩ := Submodule.mem_sup.mp hz
    exact ⟨u, hu, s, hs, heq.symm⟩
  have hPC_eq_u : ∀ z : Complexification E, PC z = z ↔ z ∈ Wu := fun z ↦ by
    constructor
    · intro h; rw [← h]; exact (Submodule.projectionOnto Wu Ws hcompl z).property
    · exact hPC_of_mem_u z
  have hPC_eq_s : ∀ z : Complexification E, PC z = 0 ↔ z ∈ Ws := fun z ↦ by
    constructor
    · intro h
      obtain ⟨u, hu, s, hs, rfl⟩ := hdecomp z
      rw [map_add, hPC_of_mem_u u hu, hPC_of_mem_s s hs, add_zero] at h
      simpa [h] using hs
    · exact hPC_of_mem_s z
  have hPC_conj : ∀ z : Complexification E, PC (Complexification.conj z) =
      Complexification.conj (PC z) := fun z ↦ by
    obtain ⟨u, hu, s, hs, rfl⟩ := hdecomp z
    rw [Complexification.conj_add, map_add, map_add,
      hPC_of_mem_u u hu, hPC_of_mem_s s hs, add_zero,
      hPC_of_mem_u _ (hWu_conj u hu), hPC_of_mem_s _ (hWs_conj s hs), add_zero]
  have hPC_comm : ∀ z : Complexification E, PC (LC z) = LC (PC z) := fun z ↦ by
    obtain ⟨u, hu, s, hs, rfl⟩ := hdecomp z
    rw [map_add, map_add, map_add,
      hPC_of_mem_u u hu, hPC_of_mem_s s hs, add_zero,
      hPC_of_mem_u _ (hWu_inv u hu), hPC_of_mem_s _ (hWs_inv s hs), add_zero]
  have hPC_idem : ∀ z : Complexification E, PC (PC z) = PC z := fun z ↦
    hPC_of_mem_u _ (Submodule.projectionOnto Wu Ws hcompl z).property
  -- Real projection `P x = (PC ⟨x, 0⟩).re`.
  let P_lin : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ (PC ⟨x, 0⟩).re
      map_add' := fun x y ↦ by
        have : (⟨x + y, 0⟩ : Complexification E) = ⟨x, 0⟩ + ⟨y, 0⟩ := by ext <;> simp
        rw [this, map_add]; rfl
      map_smul' := fun r x ↦ by
        have : (⟨r • x, 0⟩ : Complexification E) = (r : ℂ) • ⟨x, 0⟩ := by
          ext
          · simp only [Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_smul, sub_zero]
          · simp only [Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_smul, add_zero, smul_zero]
        rw [this, map_smul]; change ((r : ℂ) • PC ⟨x, 0⟩).re = r • (PC ⟨x, 0⟩).re
        simp only [Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, sub_zero] }
  let P : E →L[ℝ] E := P_lin.toContinuousLinearMap
  have hPC_real : ∀ x : E, PC ⟨x, 0⟩ = ⟨P x, 0⟩ := fun x ↦ by
    have hc := hPC_conj ⟨x, 0⟩
    have hfix : Complexification.conj (⟨x, 0⟩ : Complexification E) = ⟨x, 0⟩ := by ext <;> simp
    rw [hfix] at hc
    have him : -(PC ⟨x, 0⟩).im = (PC ⟨x, 0⟩).im := congrArg Complexification.im hc.symm
    have h0 : (PC ⟨x, 0⟩).im = 0 := by
      have h2 : (2 : ℝ) • (PC ⟨x, 0⟩).im = 0 := by
        rw [two_smul]
        have := congrArg (· + (PC ⟨x, 0⟩).im) him
        simpa only [neg_add_cancel] using this.symm
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    ext
    · rfl
    · exact h0
  have hPC_eq_comp : ∀ z : Complexification E,
      Complexification.complexifyCLM P z = PC z := fun z ↦ by
    have hz : z = ⟨z.re, 0⟩ + Complex.I • ⟨z.im, 0⟩ := by ext <;> simp
    rw [hz, map_add, map_smul, map_add, map_smul, hPC_real z.re, hPC_real z.im]
    ext <;> simp
  refine ⟨P, Wu, Ws, ?_, ?_, ?_, ?_, hWu_inv, hWs_inv, ?_, ?_, ?_⟩
  · ext x
    have h := congrArg Complexification.re (hPC_idem ⟨x, 0⟩)
    rw [hPC_real x, hPC_real (P x)] at h
    exact h
  · ext x
    have h := congrArg Complexification.re (hPC_comm ⟨x, 0⟩)
    rw [hPC_real x] at h
    have hLx : LC ⟨x, 0⟩ = ⟨L x, 0⟩ := by ext <;> simp [LC]
    rw [hLx, hPC_real (L x)] at h
    exact h.symm
  · intro z; rw [hPC_eq_comp z]; exact (hPC_eq_u z).symm
  · intro z; rw [hPC_eq_comp z]; exact (hPC_eq_s z).symm
  · rintro ⟨lam, hlam, hpred⟩
    have hev : LC.HasEigenvalue lam :=
      Module.End.hasEigenvalue_iff_mem_spectrum.mpr
        ((clm_mem_spectrum_iff (Complexification.complexifyCLM L) lam).mp hlam)
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hv_mem : v ∈ Wu := by
      refine le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hpred ?_
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact sub_eq_zero.mpr (Module.End.mem_genEigenspace_one.mp hv.1)
    have hPv : PC v = v := hPC_of_mem_u v hv_mem
    have hPre : P v.re = v.re := by
      have h := congrArg Complexification.re hPv
      rw [← hPC_eq_comp v] at h; simpa using h
    have hPim : P v.im = v.im := by
      have h := congrArg Complexification.im hPv
      rw [← hPC_eq_comp v] at h; simpa using h
    by_cases hre : v.re ≠ 0
    · exact ⟨v.re, hPre, hre⟩
    · push Not at hre
      have him : v.im ≠ 0 := fun h0 ↦ hv_ne (by ext <;> simp [hre, h0])
      exact ⟨v.im, hPim, him⟩
  · intro μ v hv_ne heig
    by_contra hnot
    have h1 : v.val ∈ LC.maxGenEigenspace μ := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simp [LC, heig]⟩
    have h2 : v.val ∈ Ws := le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hnot h1
    have h0 : v.val = 0 := by
      have := Submodule.mem_inf.mpr ⟨v.property, h2⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at this
    exact hv_ne (Subtype.ext h0)
  · intro μ v hv_ne heig
    by_contra hpred
    have h1 : v.val ∈ LC.maxGenEigenspace μ := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simp [LC, heig]⟩
    have h2 : v.val ∈ Wu := le_biSup (fun ν ↦ LC.maxGenEigenspace ν) hpred h1
    have h0 : v.val = 0 := by
      have := Submodule.mem_inf.mpr ⟨h2, v.property⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at this
    exact hv_ne (Subtype.ext h0)

/-- **Finite-dimensional discrete indirect Lyapunov instability** (no spectral-gap assumption).
If `f : E → E` is differentiable at a fixed point `p` with derivative `T` whose complexified
spectrum contains at least one eigenvalue with `‖λ‖ > 1`, then `p` is Lyapunov unstable
([khalil2002]). -/
@[main_result, cite khalil2002 "Finite-dimensional discrete Lyapunov instability theorem"
  (relation := exact)]
theorem finiteDim_discrete_spectral_instability {f : E → E} {T : E →L[ℝ] E} {p : E}
    (hf : HasFDerivAt f T p) (hfp : f p = p)
    (hunst : ∃ lam ∈ spectrum ℂ (Complexification.complexifyCLM T), 1 < ‖lam‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : E, ‖x - p‖ < δ ∧
      ∃ n : ℕ, ε ≤ ‖(f^[n]) x - p‖ := by
  have : FiniteDimensional ℂ (Complexification E) := finiteDimensional_complexification
  obtain ⟨P, Wu, Ws, hP, hcomm, hmem_u, hmem_s, hWu_inv, hWs_inv, hnontriv, heig_u, heig_s⟩ :=
    finiteDim_real_spectral_splitting T (fun μ ↦ 1 < ‖μ‖) (fun μ ↦ by simp)
  -- Choose `r_s, r_u` with `1 < r_s < r_u` and `∀ μ ∈ σ(T_ℂ|_{Wu}), r_u < ‖μ‖`.
  let Tu : Wu →L[ℂ] Wu :=
    (LinearMap.restrict (Complexification.complexifyCLM T).toLinearMap hWu_inv)
      |>.toContinuousLinearMap
  let Ts : Ws →L[ℂ] Ws :=
    (LinearMap.restrict (Complexification.complexifyCLM T).toLinearMap hWs_inv)
      |>.toContinuousLinearMap
  have hspec_u : ∀ μ ∈ spectrum ℂ Tu, 1 < ‖μ‖ := fun μ hμ ↦ by
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((clm_mem_spectrum_iff Tu μ).mp hμ)).exists_hasEigenvector
    exact heig_u μ v hv.2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1))
  have hspec_s : ∀ μ ∈ spectrum ℂ Ts, ‖μ‖ ≤ 1 := fun μ hμ ↦ by
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((clm_mem_spectrum_iff Ts μ).mp hμ)).exists_hasEigenvector
    exact not_lt.mp (heig_s μ v hv.2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)))
  -- Uniform lower bound `r_u > 1` on `‖μ‖` for `μ ∈ spectrum ℂ Tu`.
  have hTu_unit : IsUnit Tu := by
    by_contra hnu
    have h0 : (0 : ℂ) ∈ spectrum ℂ Tu := by
      simpa only [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] using hnu
    have := hspec_u 0 h0; norm_num at this
  obtain ⟨Uu, hUu⟩ := hTu_unit
  let Tu_inv : Wu →L[ℂ] Wu := Uu.inv
  have hρ_inv_lt : spectralRadius ℂ Tu_inv < 1 := by
    refine spectralRadius_lt_one_of_spectrum_lt_one ?_
    intro μ hμ
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((clm_mem_spectrum_iff Tu_inv μ).mp hμ)).exists_hasEigenvector
    have hTv : Tu v = μ⁻¹ • v := by
      have h1 : Tu_inv v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
      have hμ0 : μ ≠ 0 := by
        intro h0; subst h0; simp only [zero_smul] at h1
        have h2 := congrArg (fun L : Wu →L[ℂ] Wu ↦ L v) (show Tu * Tu_inv = 1 by
          rw [← hUu]; exact Uu.val_inv)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          h1, map_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h2
        exact hv.2 h2.symm
      have h2 := congrArg (fun w : Wu ↦ Tu w) h1
      have h3 : Tu (Tu_inv v) = v := by
        have := congrArg (fun L : Wu →L[ℂ] Wu ↦ L v) (show Tu * Tu_inv = 1 by
          rw [← hUu]; exact Uu.val_inv)
        simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using this
      rw [h3, map_smul] at h2
      have h4 := congrArg (fun w : Wu ↦ μ⁻¹ • w) h2
      simpa only [smul_smul, inv_mul_cancel₀ hμ0, one_smul] using h4.symm
    have hmem : μ⁻¹ ∈ spectrum ℂ Tu :=
      (clm_mem_spectrum_iff Tu _).mpr <|
        Module.End.hasEigenvalue_iff_mem_spectrum.mp
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv.2⟩)
    have hgt : 1 < ‖μ⁻¹‖ := hspec_u μ⁻¹ hmem
    rw [norm_inv] at hgt
    have hμ0 : μ ≠ 0 := by
      intro h0; subst h0; norm_num at hgt
    exact (one_lt_inv₀ (norm_pos_iff.mpr hμ0)).mp hgt
  -- Pick `r_s, r_u` with `1 < r_s < r_u` and `spectralRadius ℂ (r_u • Tu_inv) < 1`.
  obtain ⟨r_u, hru_gt, hρ_u⟩ : ∃ r_u : ℝ, 1 < r_u ∧ spectralRadius ℂ ((r_u : ℂ) • Tu_inv) < 1 := by
    obtain ⟨N, hN, hpow⟩ := (spectral_radius_power_criterion Tu_inv).mp hρ_inv_lt
    let a : ℝ := max ‖Tu_inv ^ N‖ (1 / 2)
    have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ha_lt1 : a < 1 := max_lt hpow (by norm_num)
    let r_u : ℝ := (a⁻¹) ^ ((2 * (N : ℝ))⁻¹)
    have hinv_gt1 : 1 < a⁻¹ := one_lt_inv₀ ha_pos |>.mpr ha_lt1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hru_gt1 : 1 < r_u := Real.one_lt_rpow hinv_gt1 (by positivity)
    have hru_pow : r_u ^ N = (a⁻¹) ^ ((2 : ℝ)⁻¹) := by
      dsimp only [r_u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; field_simp [hN_pos.ne']
    have hru_mul : r_u ^ N * a < 1 := by
      rw [hru_pow]
      have h1 : (a⁻¹) ^ ((2 : ℝ)⁻¹) < a⁻¹ := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_lt hinv_gt1 (by norm_num : (2 : ℝ)⁻¹ < 1)
      calc (a⁻¹) ^ ((2 : ℝ)⁻¹) * a < a⁻¹ * a := mul_lt_mul_of_pos_right h1 ha_pos
        _ = 1 := inv_mul_cancel₀ ha_pos.ne'
    refine ⟨r_u, hru_gt1, (spectral_radius_power_criterion _).mpr ⟨N, hN, ?_⟩⟩
    rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc r_u ^ N * ‖Tu_inv ^ N‖ ≤ r_u ^ N * a :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ < 1 := hru_mul
  let r_s : ℝ := (1 + r_u) / 2
  have hrs_gt1 : 1 < r_s := by dsimp [r_s]; linarith
  have hgap : r_s < r_u := by dsimp [r_s]; linarith
  have hρ_s : spectralRadius ℂ (((r_s : ℂ)⁻¹) • Ts) < 1 := by
    refine spectralRadius_lt_one_of_spectrum_lt_one fun μ hμ ↦ ?_
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((clm_mem_spectrum_iff _ μ).mp hμ)).exists_hasEigenvector
    have hTv : Ts v = ((r_s : ℂ) * μ) • v := by
      have h1 : ((r_s : ℂ)⁻¹ • Ts) v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
      have hr0 : (r_s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r_s ≠ 0)
      have h2 := congrArg (fun w : Ws ↦ (r_s : ℂ) • w) h1
      simpa only [smul_apply, smul_smul, mul_inv_cancel₀ hr0, one_smul] using h2
    have hmem : (r_s : ℂ) * μ ∈ spectrum ℂ Ts :=
      (clm_mem_spectrum_iff Ts _).mpr <|
        Module.End.hasEigenvalue_iff_mem_spectrum.mp
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv.2⟩)
    have hle : ‖(r_s : ℂ) * μ‖ ≤ 1 := hspec_s _ hmem
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
    nlinarith only [hle, hrs_gt1, norm_nonneg μ]
  obtain ⟨Cs, qs, hCs, hqs0, hqs1, hbs⟩ := (linear_spectral_stability _).mp hρ_s
  obtain ⟨Cu, qu, hCu, hqu0, hqu1, hbu⟩ := (linear_spectral_stability _).mp hρ_u
  refine discrete_splitting_instability hf hfp hP hcomm (hnontriv hunst)
    (M := max Cs Cu) (r_s := r_s) (r_u := r_u)
    (lt_of_lt_of_le hCs (le_max_left _ _)) (by linarith) hgap hru_gt ?_ ?_
  · intro k x hx
    have hzx : (⟨x, 0⟩ : Complexification E) ∈ Ws := by
      rw [hmem_s]
      ext <;> simp [hx]
    have hb := hbs k ⟨⟨x, 0⟩, hzx⟩
    have hqpow : (qs : ℝ) ^ k ≤ 1 := pow_le_one₀ hqs0.le hqs1.le
    have hpow_eq : ∀ m : ℕ, ((((r_s : ℂ)⁻¹ • Ts)^[m]) ⟨⟨x, 0⟩, hzx⟩).val =
        ((r_s : ℂ)⁻¹) ^ m • ⟨(T ^ m) x, 0⟩ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        change (r_s : ℂ)⁻¹ • Complexification.complexifyCLM T
          ((((r_s : ℂ)⁻¹ • Ts)^[m]) ⟨⟨x, 0⟩, hzx⟩).val = _
        rw [ih, map_smul, smul_smul]
        congr 1; ext <;> simp [pow_succ']
    have hnorm : ‖(((r_s : ℂ)⁻¹ • Ts)^[k]) ⟨⟨x, 0⟩, hzx⟩‖ = r_s⁻¹ ^ k * ‖(T ^ k) x‖ := by
      change ‖((((r_s : ℂ)⁻¹ • Ts)^[k]) ⟨⟨x, 0⟩, hzx⟩).val‖ = _
      rw [hpow_eq k, norm_smul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Complexification.norm_mk_zero]
    have hnorm_x : ‖(⟨⟨x, 0⟩, hzx⟩ : Ws)‖ = ‖x‖ := Complexification.norm_mk_zero x
    rw [hnorm, hnorm_x] at hb
    change ‖(T ^ k) x‖ ≤ _
    have hpos : 0 < r_s ^ k := pow_pos (by linarith) k
    have h1 : ‖(T ^ k) x‖ ≤ Cs * r_s ^ k * ‖x‖ := by
      rw [inv_pow] at hb
      calc ‖(T ^ k) x‖ = r_s ^ k * ((r_s ^ k)⁻¹ * ‖(T ^ k) x‖) := by field_simp [hpos.ne']
        _ ≤ r_s ^ k * (Cs * (qs : ℝ) ^ k * ‖x‖) := mul_le_mul_of_nonneg_left hb hpos.le
        _ ≤ r_s ^ k * (Cs * 1 * ‖x‖) := by gcongr
        _ = Cs * r_s ^ k * ‖x‖ := by ring
    exact h1.trans (by gcongr; exact le_max_left _ _)
  · intro k x hx
    have hzx : (⟨x, 0⟩ : Complexification E) ∈ Wu := by
      rw [hmem_u]
      ext <;> simp [hx]
    have hpow_z : ∀ (m : ℕ) (y : E), (⟨y, 0⟩ : Complexification E) ∈ Wu →
        (⟨(T ^ m) y, 0⟩ : Complexification E) ∈ Wu := fun m y hy ↦ by
      induction m with
      | zero => simpa using hy
      | succ m ih =>
        have h1 := hWu_inv _ ih
        have h2 : Complexification.complexifyCLM T ⟨(T ^ m) y, 0⟩ = ⟨(T ^ (m + 1)) y, 0⟩ := by
          ext <;> simp [pow_succ']
        rwa [h2] at h1
    have hinv_T : ∀ (y : E) (hy : (⟨y, 0⟩ : Complexification E) ∈ Wu),
        Tu_inv ⟨⟨T y, 0⟩, by
          have := hWu_inv _ hy
          have heq : Complexification.complexifyCLM T ⟨y, 0⟩ = ⟨T y, 0⟩ := by
            ext <;> simp
          rwa [heq] at this⟩ = ⟨⟨y, 0⟩, hy⟩ := fun y hy ↦ by
      have h1 := congrArg (fun L : Wu →L[ℂ] Wu ↦ L ⟨⟨y, 0⟩, hy⟩) (show Tu_inv * Tu = 1 by
        rw [← hUu]; exact Uu.inv_val)
      have hTu_y : Tu ⟨⟨y, 0⟩, hy⟩ = ⟨⟨T y, 0⟩, by
        have := hWu_inv _ hy
        have heq : Complexification.complexifyCLM T ⟨y, 0⟩ = ⟨T y, 0⟩ := by ext <;> simp
        rwa [heq] at this⟩ := by apply Subtype.ext; ext <;> simp [Tu]
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hTu_y, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using h1
    have hpow_eq : ∀ (m : ℕ) (y : E) (hy : (⟨y, 0⟩ : Complexification E) ∈ Wu),
        ((((r_u : ℂ) • Tu_inv)^[m]) ⟨⟨(T ^ m) y, 0⟩, hpow_z m y hy⟩) =
          (r_u : ℂ) ^ m • ⟨⟨y, 0⟩, hy⟩ := fun m ↦ by
      induction m with
      | zero => intro y hy; simp
      | succ m ih =>
        intro y hy
        rw [Function.iterate_succ_apply']
        have hTy : (⟨T y, 0⟩ : Complexification E) ∈ Wu := by
          have := hWu_inv _ hy
          have heq : Complexification.complexifyCLM T ⟨y, 0⟩ = ⟨T y, 0⟩ := by
            ext <;> simp
          rwa [heq] at this
        have harg : (⟨⟨(T ^ (m + 1)) y, 0⟩, hpow_z (m + 1) y hy⟩ : Wu) =
            ⟨⟨(T ^ m) (T y), 0⟩, hpow_z m (T y) hTy⟩ := by
          apply Subtype.ext; ext <;> simp [pow_succ]
        rw [harg, ih (T y) hTy, smul_apply, map_smul, hinv_T y hy,
          smul_smul, pow_succ']
    have hb := hbu k ⟨⟨(T ^ k) x, 0⟩, hpow_z k x hzx⟩
    have hnorm : ‖(((r_u : ℂ) • Tu_inv)^[k]) ⟨⟨(T ^ k) x, 0⟩, hpow_z k x hzx⟩‖ =
        r_u ^ k * ‖x‖ := by
      rw [hpow_eq k x hzx]
      change ‖(r_u : ℂ) ^ k • (⟨x, 0⟩ : Complexification E)‖ = _
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complexification.norm_mk_zero]
    have hnorm_tk : ‖(⟨⟨(T ^ k) x, 0⟩, hpow_z k x hzx⟩ : Wu)‖ = ‖(T ^ k) x‖ :=
      Complexification.norm_mk_zero _
    rw [hnorm, hnorm_tk] at hb
    have hpos : 0 < r_u ^ k := pow_pos (by linarith) k
    have hqu_le : (qu : ℝ) ^ k ≤ 1 := pow_le_one₀ hqu0.le hqu1.le
    calc ‖x‖ = r_u⁻¹ ^ k * (r_u ^ k * ‖x‖) := by rw [inv_pow]; field_simp [hpos.ne']
      _ ≤ r_u⁻¹ ^ k * (Cu * (qu : ℝ) ^ k * ‖(T ^ k) x‖) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ r_u⁻¹ ^ k * (Cu * 1 * ‖(T ^ k) x‖) := by gcongr
      _ = Cu * r_u⁻¹ ^ k * ‖(T ^ k) x‖ := by ring
      _ ≤ max Cs Cu * r_u⁻¹ ^ k * ‖(T ^ k) x‖ := by gcongr; exact le_max_right _ _

/-- **Finite-dimensional continuous-time indirect Lyapunov instability** (no spectral-gap
assumption). If `A : E →L[ℝ] E` has at least one eigenvalue in the open right half-plane
(`∃ λ ∈ σ(A_ℂ), Re λ > 0`) and `g(0) = 0`, `Dg(0) = 0` (`g(x) = o(‖x‖)`), then the origin is
Lyapunov unstable for `x' = A x + g(x)` ([khalil2002]). -/
@[main_result, cite khalil2002 "Finite-dimensional continuous Lyapunov instability theorem"
  (relation := exact)]
theorem finiteDim_continuous_spectral_instability {A : E →L[ℝ] E} {g : E → E}
    (hunst : ∃ lam ∈ spectrum ℂ (Complexification.complexifyCLM A), 0 < lam.re)
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (0 : E →L[ℝ] E) 0)
    (sol : E → ℝ → E)
    (hsol_init : ∀ x, sol x 0 = x)
    (hsol_deriv : ∀ x, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (sol x) (A (sol x t) + g (sol x t)) t)
    (hsol_gcont : ∀ x, ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun s ↦ g (sol x s)) (Icc 0 t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : E, ‖x‖ < δ ∧
      ∃ t : ℝ, 0 ≤ t ∧ ε ≤ ‖sol x t‖ := by
  have : FiniteDimensional ℂ (Complexification E) := finiteDimensional_complexification
  obtain ⟨P, Wu, Ws, hP, hcomm, hmem_u, hmem_s, hWu_inv, hWs_inv, hnontriv, heig_u, heig_s⟩ :=
    finiteDim_real_spectral_splitting A (fun μ ↦ 0 < μ.re) (fun μ ↦ by simp)
  let Au : Wu →L[ℂ] Wu :=
    (LinearMap.restrict (Complexification.complexifyCLM A).toLinearMap hWu_inv)
      |>.toContinuousLinearMap
  let As : Ws →L[ℂ] Ws :=
    (LinearMap.restrict (Complexification.complexifyCLM A).toLinearMap hWs_inv)
      |>.toContinuousLinearMap
  have hspec_u : ∀ μ ∈ spectrum ℂ Au, 0 < μ.re := fun μ hμ ↦ by
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((clm_mem_spectrum_iff Au μ).mp hμ)).exists_hasEigenvector
    exact heig_u μ v hv.2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1))
  have hspec_s : ∀ μ ∈ spectrum ℂ As, μ.re ≤ 0 := fun μ hμ ↦ by
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((clm_mem_spectrum_iff As μ).mp hμ)).exists_hasEigenvector
    exact not_lt.mp (heig_s μ v hv.2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)))
  -- Uniform lower bound `γ > 0` on `Re μ` for `μ ∈ spectrum ℂ Au`.
  have hAu_fin : (spectrum ℂ Au).Finite := by
    have : FiniteDimensional ℂ Wu := Submodule.finiteDimensional_of_le (le_top : Wu ≤ ⊤)
    refine (Module.End.finite_spectrum (K := ℂ) Au.toLinearMap).subset ?_
    intro μ hμ; exact (clm_mem_spectrum_iff Au μ).mp hμ
  have hAu_ne : (spectrum ℂ Au).Nonempty := by
    obtain ⟨u, huP, hu_ne⟩ := hnontriv hunst
    have : Nontrivial Wu := ⟨⟨⟨⟨u, 0⟩, (hmem_u _).mpr (by
      ext <;> simp [huP])⟩, 0, fun h ↦
        hu_ne (congrArg (fun w : Wu ↦ w.val.re) h)⟩⟩
    exact spectrum.nonempty Au
  have hAu_ne_img : (hAu_fin.toFinset.image Complex.re).Nonempty := by
    obtain ⟨μ, hμ⟩ := hAu_ne
    exact ⟨μ.re, Finset.mem_image.mpr ⟨μ, hAu_fin.mem_toFinset.mpr hμ, rfl⟩⟩
  let γ_min : ℝ := (hAu_fin.toFinset.image Complex.re).min' hAu_ne_img
  have hγ_min_pos : 0 < γ_min := by
    have hmem := Finset.min'_mem (hAu_fin.toFinset.image Complex.re) hAu_ne_img
    obtain ⟨μ, hμ, heq⟩ := Finset.mem_image.mp hmem
    dsimp only [γ_min]; rw [← heq]; exact hspec_u μ (hAu_fin.mem_toFinset.mp hμ)
  let γ : ℝ := γ_min / 2
  let β : ℝ := γ / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hgap : β < γ := by dsimp [β]; linarith
  have hspec_s' : ∀ lam ∈ spectrum ℂ (As - (β : ℂ) • 1), lam.re < 0 := fun lam hlam ↦ by
    have hmem : lam + (β : ℂ) ∈ spectrum ℂ As := by
      intro hu; apply hlam
      change IsUnit (algebraMap ℂ _ lam - (As - (β : ℂ) • 1))
      have heq : algebraMap ℂ _ lam - (As - (β : ℂ) • 1) =
          algebraMap ℂ _ (lam + (β : ℂ)) - As := by
        simp [Algebra.algebraMap_eq_smul_one, add_smul]; abel
      rw [heq]; exact hu
    have := hspec_s _ hmem
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  have hspec_u' : ∀ lam ∈ spectrum ℂ ((γ : ℂ) • 1 - Au), lam.re < 0 := fun lam hlam ↦ by
    have hmem : (γ : ℂ) - lam ∈ spectrum ℂ Au := by
      intro hu; apply hlam
      change IsUnit (algebraMap ℂ _ lam - ((γ : ℂ) • 1 - Au))
      have heq : algebraMap ℂ _ lam - ((γ : ℂ) • 1 - Au) =
          -(algebraMap ℂ _ ((γ : ℂ) - lam) - Au) := by
        simp [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
      rw [heq]; exact hu.neg
    have hmin_le : γ_min ≤ ((γ : ℂ) - lam).re :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hAu_fin.mem_toFinset.mpr hmem, rfl⟩)
    simp only [Complex.sub_re, Complex.ofReal_re] at hmin_le
    dsimp [γ] at hmin_le; linarith
  obtain ⟨Ms, αs, hMs, hαs, hbs⟩ := (complex_bounded_hurwitz_iff (As - (β : ℂ) • 1)).mp hspec_s'
  obtain ⟨Mu, αu, hMu, hαu, hbu⟩ := (complex_bounded_hurwitz_iff ((γ : ℂ) • 1 - Au)).mp hspec_u'
  have hexp_s : ∀ (t : ℝ) (v : Ws),
      (NormedSpace.exp ((t : ℂ) • As) v).val =
        NormedSpace.exp ((t : ℂ) • Complexification.complexifyCLM A) v.val := fun t v ↦ by
    have hs1 := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) ((t : ℂ) • As) (by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).map
      (ContinuousLinearMap.apply ℂ Ws v).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ Ws v).continuous
    have hs2 := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ)
      ((t : ℂ) • Complexification.complexifyCLM A) (by
        rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).map
      (ContinuousLinearMap.apply ℂ (Complexification E) v.val).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ (Complexification E) v.val).continuous
    have h1 := hs1.map Ws.subtype.toAddMonoidHom continuous_subtype_val
    refine h1.unique (hs2.congr_fun fun n ↦ ?_)
    have hpow : ∀ k : ℕ, ((((t : ℂ) • As) ^ k) v).val =
        (((t : ℂ) • Complexification.complexifyCLM A) ^ k) v.val := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply]
        change (t : ℂ) • Complexification.complexifyCLM A (((((t : ℂ) • As) ^ k) v).val) = _
        rw [ih]; rfl
    change ((n.factorial : ℕ) : ℂ)⁻¹ • (((((t : ℂ) • As) ^ n) v).val) = _
    rw [hpow n]; rfl
  have hexp_u : ∀ (t : ℝ) (v : Wu),
      (NormedSpace.exp ((t : ℂ) • Au) v).val =
        NormedSpace.exp ((t : ℂ) • Complexification.complexifyCLM A) v.val := fun t v ↦ by
    have hs1 := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) ((t : ℂ) • Au) (by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).map
      (ContinuousLinearMap.apply ℂ Wu v).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ Wu v).continuous
    have hs2 := (NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ)
      ((t : ℂ) • Complexification.complexifyCLM A) (by
        rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).map
      (ContinuousLinearMap.apply ℂ (Complexification E) v.val).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ (Complexification E) v.val).continuous
    have h1 := hs1.map Wu.subtype.toAddMonoidHom continuous_subtype_val
    refine h1.unique (hs2.congr_fun fun n ↦ ?_)
    have hpow : ∀ k : ℕ, ((((t : ℂ) • Au) ^ k) v).val =
        (((t : ℂ) • Complexification.complexifyCLM A) ^ k) v.val := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply]
        change (t : ℂ) • Complexification.complexifyCLM A (((((t : ℂ) • Au) ^ k) v).val) = _
        rw [ih]; rfl
    change ((n.factorial : ℕ) : ℂ)⁻¹ • (((((t : ℂ) • Au) ^ n) v).val) = _
    rw [hpow n]; rfl
  refine continuous_splitting_instability hP hcomm (hnontriv hunst)
    (M := max Ms Mu) (β := β) (γ := γ) (lt_of_lt_of_le hMs (le_max_left _ _)) hgap hγ_pos
    ?_ ?_ hg0 hg sol hsol_init hsol_deriv hsol_gcont
  · intro t ht x hx
    have hzx : (⟨x, 0⟩ : Complexification E) ∈ Ws := by
      rw [hmem_s]; ext <;> simp [hx]
    have hfac : NormedSpace.exp ((t : ℂ) • As) =
        Complex.exp ((t : ℂ) * (β : ℂ)) • NormedSpace.exp ((t : ℂ) • (As - (β : ℂ) • 1)) := by
      let : NormedAlgebra ℚ (Ws →L[ℂ] Ws) := NormedAlgebra.restrictScalars ℚ ℂ _
      have hc : Commute (algebraMap ℂ (Ws →L[ℂ] Ws) ((t : ℂ) * (β : ℂ)))
          ((t : ℂ) • (As - (β : ℂ) • 1)) := Algebra.commutes _ _
      have heq : (t : ℂ) • As =
          algebraMap ℂ (Ws →L[ℂ] Ws) ((t : ℂ) * (β : ℂ)) + (t : ℂ) • (As - (β : ℂ) • 1) := by
        simp [Algebra.algebraMap_eq_smul_one, smul_sub, mul_smul]
      rw [heq, NormedSpace.exp_add_of_commute hc]
      rw [show NormedSpace.exp (algebraMap ℂ (Ws →L[ℂ] Ws) ((t : ℂ) * (β : ℂ))) =
          algebraMap ℂ _ (Complex.exp ((t : ℂ) * (β : ℂ))) from by
        rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.algebraMap_exp_comm (𝔸 := Ws →L[ℂ] Ws) _).symm]
      exact (Algebra.smul_def _ _).symm
    have hb := hbs t ht
    have hnorm_eq : ‖NormedSpace.exp (t • A) x‖ =
        ‖NormedSpace.exp ((t : ℂ) • As) ⟨⟨x, 0⟩, hzx⟩‖ := by
      change ‖NormedSpace.exp (t • A) x‖ = ‖(NormedSpace.exp ((t : ℂ) • As) ⟨⟨x, 0⟩, hzx⟩).val‖
      rw [hexp_s]
      have hsm : (t : ℂ) • Complexification.complexifyCLM A =
          Complexification.complexifyCLM (t • A) := by
        ext z
        · change ((t : ℂ) • (Complexification.complexifyCLM A z)).re = t • A z.re
          simp only [Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero, Complexification.complexifyCLM_re]
        · change ((t : ℂ) • (Complexification.complexifyCLM A z)).im = t • A z.im
          simp only [Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, add_zero, Complexification.complexifyCLM_im]
      rw [hsm, Complexification.complexifyCLM_exp]
      have hev : (Complexification.complexifyCLM (NormedSpace.exp (t • A))) ⟨x, 0⟩ =
          ⟨NormedSpace.exp (t • A) x, 0⟩ := by ext <;> simp
      rw [show (↑(⟨⟨x, 0⟩, hzx⟩ : Ws) : Complexification E) = ⟨x, 0⟩ from rfl, hev,
        Complexification.norm_mk_zero]
    rw [hnorm_eq, hfac, smul_apply, norm_smul, Complex.norm_exp]
    have hre : ((t : ℂ) * (β : ℂ)).re = β * t := by simp; ring
    rw [hre]
    calc Real.exp (β * t) * ‖NormedSpace.exp ((t : ℂ) • (As - (β : ℂ) • 1)) ⟨⟨x, 0⟩, hzx⟩‖
        ≤ Real.exp (β * t) * (Ms * Real.exp (-αs * t) * ‖x‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm
            (NormedSpace.exp ((t : ℂ) • (As - (β : ℂ) • 1))) _ |>.trans (by
            have : ‖(⟨⟨x, 0⟩, hzx⟩ : Ws)‖ = ‖x‖ := Complexification.norm_mk_zero x
            rw [this]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg x))
      _ ≤ Real.exp (β * t) * (Ms * 1 * ‖x‖) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith only [hαs, ht])
      _ = Ms * Real.exp (β * t) * ‖x‖ := by ring
      _ ≤ max Ms Mu * Real.exp (β * t) * ‖x‖ := by gcongr; exact le_max_left _ _
  · intro t ht x hx
    have hzx : (⟨x, 0⟩ : Complexification E) ∈ Wu := by
      rw [hmem_u]; ext <;> simp [hx]
    have hinv : NormedSpace.exp ((t : ℂ) • ((γ : ℂ) • 1 - Au)) *
        NormedSpace.exp ((t : ℂ) • Au) = Complex.exp ((t : ℂ) * (γ : ℂ)) • 1 := by
      let : NormedAlgebra ℚ (Wu →L[ℂ] Wu) := NormedAlgebra.restrictScalars ℚ ℂ _
      have hc : Commute ((t : ℂ) • ((γ : ℂ) • 1 - Au)) ((t : ℂ) • Au) :=
        ((((Commute.one_left Au).smul_left _).sub_left (Commute.refl Au)).smul_left _).smul_right _
      rw [← NormedSpace.exp_add_of_commute hc]
      have heq : (t : ℂ) • ((γ : ℂ) • 1 - Au) + (t : ℂ) • Au =
          algebraMap ℂ (Wu →L[ℂ] Wu) ((t : ℂ) * (γ : ℂ)) := by
        simp [Algebra.algebraMap_eq_smul_one, smul_sub, mul_smul]
      rw [heq, Complex.exp_eq_exp_ℂ, (NormedSpace.algebraMap_exp_comm (𝔸 := Wu →L[ℂ] Wu) _).symm,
        Algebra.algebraMap_eq_smul_one]
    have h1 := congrArg (fun L : Wu →L[ℂ] Wu ↦ ‖L ⟨⟨x, 0⟩, hzx⟩‖) hinv
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      norm_smul, Complex.norm_exp] at h1
    have hre : ((t : ℂ) * (γ : ℂ)).re = γ * t := by simp; ring
    rw [hre] at h1
    have hnorm_x : ‖(⟨⟨x, 0⟩, hzx⟩ : Wu)‖ = ‖x‖ := Complexification.norm_mk_zero x
    have hnorm_exp : ‖NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩‖ =
        ‖NormedSpace.exp (t • A) x‖ := by
      change ‖(NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩).val‖ = _
      rw [hexp_u]
      have hsm : (t : ℂ) • Complexification.complexifyCLM A =
          Complexification.complexifyCLM (t • A) := by
        ext z
        · change ((t : ℂ) • (Complexification.complexifyCLM A z)).re = t • A z.re
          simp only [Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero, Complexification.complexifyCLM_re]
        · change ((t : ℂ) • (Complexification.complexifyCLM A z)).im = t • A z.im
          simp only [Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, add_zero, Complexification.complexifyCLM_im]
      rw [hsm, Complexification.complexifyCLM_exp]
      have hev : (Complexification.complexifyCLM (NormedSpace.exp (t • A))) ⟨x, 0⟩ =
          ⟨NormedSpace.exp (t • A) x, 0⟩ := by ext <;> simp
      rw [show (↑(⟨⟨x, 0⟩, hzx⟩ : Wu) : Complexification E) = ⟨x, 0⟩ from rfl, hev,
        Complexification.norm_mk_zero]
    rw [hnorm_x] at h1
    have hb := hbu t ht
    have hbound : Real.exp (γ * t) * ‖x‖ ≤ Mu * ‖NormedSpace.exp (t • A) x‖ := by
      rw [← h1, ← hnorm_exp]
      calc ‖NormedSpace.exp ((t : ℂ) • ((γ : ℂ) • 1 - Au))
              (NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩)‖
          ≤ ‖NormedSpace.exp ((t : ℂ) • ((γ : ℂ) • 1 - Au))‖ *
              ‖NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩‖ :=
            ContinuousLinearMap.le_opNorm
              (NormedSpace.exp ((t : ℂ) • ((γ : ℂ) • 1 - Au))) _
        _ ≤ (Mu * Real.exp (-αu * t)) * ‖NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ ≤ (Mu * 1) * ‖NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩‖ := by
            gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith only [hαu, ht])
        _ = Mu * ‖NormedSpace.exp ((t : ℂ) • Au) ⟨⟨x, 0⟩, hzx⟩‖ := by ring
    have hm := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-γ * t)).le
    have hc : Real.exp (-γ * t) * (Real.exp (γ * t) * ‖x‖) = ‖x‖ := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc ‖x‖ ≤ Real.exp (-γ * t) * (Mu * ‖NormedSpace.exp (t • A) x‖) := by linarith
      _ = Mu * Real.exp (-γ * t) * ‖NormedSpace.exp (t • A) x‖ := by ring
      _ ≤ max Ms Mu * Real.exp (-γ * t) * ‖NormedSpace.exp (t • A) x‖ := by
          gcongr; exact le_max_right _ _

end FiniteDimSpectralInstability

end OptimizationDynamics
