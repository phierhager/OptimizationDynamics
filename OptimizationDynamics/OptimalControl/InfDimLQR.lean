/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.HilleYosida
public import OptimizationDynamics.OptimalControl.InfDimControllability
public import OptimizationDynamics.OptimalControl.RiccatiOperators
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-! # Infinite-dimensional `C₀`-semigroup LQR, operator Riccati equations, and Datko–Pazy

Extends `OptimizationDynamics.OptimalControl.InfDimControllability` and
`OptimizationDynamics.OptimalControl.RiccatiOperators` from bounded generators to arbitrary
strongly continuous semigroups `C0Semigroup ℝ H` on real Hilbert spaces `H, U, Y`
(zero `[FiniteDimensional]` assumptions):

1. **General `C₀`-semigroup Datko–Pazy theorem** (`datko_pazy_c0Semigroup`):
   if `∫₀^τ ‖T(t) x‖² dt ≤ C_d ‖x‖²` uniformly in `τ ≥ 0` and `x ∈ H`, then `T` is uniformly
   exponentially stable: `∃ M > 0, ω > 0, ∀ t ≥ 0, ‖T(t)‖ ≤ M exp(-ω t)`.
2. **Finite-horizon infinite-dimensional LQR & operator Riccati map**
   (`InfDimLQRProblem`, `hilbert_lq_completion_of_squares`):
   constructs the unique optimal control via the coercive Gramian `G = R + Φ† Φ`, proves the
   exact completion-of-squares identity `J(x₀, u) = ⟪x₀, P x₀⟫ + ⟪u - K x₀, G (u - K x₀)⟫`,
   and establishes self-adjointness and PSD of `P`.
3. **Infinite-horizon LQR & Vigier strong convergence**
   (`lqr_infinite_horizon_riccati_vigier`): under optimizability (`⟪x, P(t) x⟫ ≤ C ‖x‖²`),
   `vigier_strong_convergence` produces the minimal PSD self-adjoint `P_∞ : H →L[ℝ] H` with
   `P(t) x → P_∞ x` strongly.
4. **Weak Algebraic Riccati Equation & closed-loop exponential stability**
   (`lqr_weak_are_of_dpp`, `lqr_closed_loop_exp_stable`): derives the exact domain ARE
   `⟪A x, P y⟫ + ⟪P x, A y⟫ - ⟪B† P x, R⁻¹ B† P y⟫ + ⟪C x, C y⟫ = 0` on `D(A) × D(A)` from the
   dynamic-programming identity, and proves uniform exponential stability of any closed-loop
   `C₀`-semigroup satisfying exact observability via `datko_pazy_c0Semigroup`.

## References

* [pazy1983]
* [engel2000]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamics.OptimalControl.InfDimLQR

section DatkoPazyC0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma c0_op_add_apply (T : C0Semigroup ℝ H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    T.op (s + t) x = T.op s (T.op t x) := by
  have h := T.op_add s t hs ht
  exact congrArg (fun L : H →L[ℝ] H ↦ L x) h

omit [CompleteSpace H] in
private lemma c0_op_zero_apply (T : C0Semigroup ℝ H) (x : H) : T.op 0 x = x := by
  exact congrArg (fun L : H →L[ℝ] H ↦ L x) T.op_zero

/-- **Datko–Pazy theorem for arbitrary `C₀`-semigroups** (Pazy Ch. 4, Thm. 4.1):
on any real Hilbert space `H` (without assuming a bounded generator), if every orbit of
`T : C0Semigroup ℝ H` is uniformly square-integrable (`∫₀^τ ‖T(t) x‖² dt ≤ C_d ‖x‖²` for all
`τ ≥ 0`, `x ∈ H`), then `T` is uniformly exponentially stable. Ref: [pazy1983]. -/
@[main_result, cite pazy1983 "Chapter 4, Theorem 4.1"]
theorem datko_pazy_c0Semigroup (T : C0Semigroup ℝ H) {C_d : ℝ} (hCd : 0 < C_d)
    (hl2 : ∀ (x : H) (τ : ℝ), 0 ≤ τ →
      ∫ t in (0 : ℝ)..τ, ‖T.op t x‖ ^ 2 ≤ C_d * ‖x‖ ^ 2) :
    ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (-ω * t) := by
  let K : ℝ := semigroupBoundOn T 1
  have hK : 0 < K := semigroupBoundOn_pos T 1
  let M₀ : ℝ := max K (K * Real.sqrt C_d)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le hK (le_max_left _ _)
  -- Step 1: Uniform bound `‖T(t)‖ ≤ M₀` for all `t ≥ 0`.
  have hunif : ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M₀ := fun t ht ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hM₀.le fun x ↦ ?_
    by_cases ht1 : t ≤ 1
    · calc ‖T.op t x‖
          ≤ ‖T.op t‖ * ‖x‖ := (T.op t).le_opNorm x
        _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right
            (semigroup_op_norm_le_boundOn T ht ht1) (norm_nonneg x)
        _ ≤ M₀ * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
    · push Not at ht1
      have hsub : 0 ≤ t - 1 := by linarith
      have hc : ContinuousOn (fun s : ℝ ↦ ‖T.op s x‖ ^ 2) (Icc (t - 1) t) :=
        (((T.strong_continuous x).mono (fun s hs ↦ by
          change 0 ≤ s; linarith [hs.1])).norm).pow 2
      have hpt : ∀ s ∈ Icc (t - 1) t, ‖T.op t x‖ ^ 2 ≤ K ^ 2 * ‖T.op s x‖ ^ 2 := fun s hs ↦ by
        have hcomp : T.op t x = T.op (t - s) (T.op s x) := by
          have hs0 : 0 ≤ s := by linarith [hs.1]
          have h := c0_op_add_apply T (s := t - s) (t := s) (sub_nonneg.mpr hs.2) hs0 x
          simpa only [sub_add_cancel] using h
        have hle : ‖T.op t x‖ ≤ K * ‖T.op s x‖ := by
          rw [hcomp]
          exact ((T.op (t - s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
            (semigroup_op_norm_le_boundOn T (sub_nonneg.mpr hs.2) (by linarith [hs.1]))
            (norm_nonneg _))
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
        simpa only [mul_pow] using hsq
      have h1 : ‖T.op t x‖ ^ 2 ≤ K ^ 2 * ∫ s in (t - 1)..t, ‖T.op s x‖ ^ 2 := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t - 1 ≤ t)
          (continuous_const.intervalIntegrable (t - 1) t)
          ((hc.mono (by rw [uIcc_of_le (by linarith)])).const_mul (K ^ 2)).intervalIntegrable
          hpt
        simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul,
          intervalIntegral.integral_const_mul] using hmono
      have h2 : ∫ s in (t - 1)..t, ‖T.op s x‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, ‖T.op s x‖ ^ 2 := by
        have hc_full : ContinuousOn (fun s : ℝ ↦ ‖T.op s x‖ ^ 2) (Icc 0 t) :=
          (((T.strong_continuous x).mono Icc_subset_Ici_self).norm).pow 2
        have hi1 : IntervalIntegrable (fun s : ℝ ↦ ‖T.op s x‖ ^ 2) volume 0 (t - 1) :=
          (hc_full.mono (by
            rw [uIcc_of_le hsub]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
        have hi2 : IntervalIntegrable (fun s : ℝ ↦ ‖T.op s x‖ ^ 2) volume (t - 1) t :=
          (hc.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..(t - 1), ‖T.op s x‖ ^ 2 :=
          intervalIntegral.integral_nonneg hsub fun _ _ ↦ sq_nonneg _
        linarith
      have hsq_le : ‖T.op t x‖ ^ 2 ≤ (K * Real.sqrt C_d * ‖x‖) ^ 2 := by
        have hrhs : (K * Real.sqrt C_d * ‖x‖) ^ 2 = K ^ 2 * (C_d * ‖x‖ ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hCd.le]; ring
        rw [hrhs]
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hl2 x t ht)) (sq_nonneg K))
      have hnorm := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  -- Step 2: Find `T₁ > 0` with `‖T(T₁)‖ ≤ 1 / 2`.
  let T₁ : ℝ := 4 * M₀ ^ 2 * C_d + 1
  have hT₁ : 0 < T₁ := by positivity
  have hhalf : ‖T.op T₁‖ ≤ (1 / 2 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hc : ContinuousOn (fun s : ℝ ↦ ‖T.op s x‖ ^ 2) (Icc 0 T₁) :=
      (((T.strong_continuous x).mono Icc_subset_Ici_self).norm).pow 2
    have hpt : ∀ s ∈ Icc 0 T₁, ‖T.op T₁ x‖ ^ 2 ≤ M₀ ^ 2 * ‖T.op s x‖ ^ 2 := fun s hs ↦ by
      have hcomp : T.op T₁ x = T.op (T₁ - s) (T.op s x) := by
        have h := c0_op_add_apply T (s := T₁ - s) (t := s) (sub_nonneg.mpr hs.2) hs.1 x
        simpa only [sub_add_cancel] using h
      have hle : ‖T.op T₁ x‖ ≤ M₀ * ‖T.op s x‖ := by
        rw [hcomp]
        exact ((T.op (T₁ - s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hunif (T₁ - s) (sub_nonneg.mpr hs.2)) (norm_nonneg _))
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
      simpa only [mul_pow] using hsq
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hT₁.le
      (continuous_const.intervalIntegrable 0 T₁)
      ((hc.mono (by rw [uIcc_of_le hT₁.le])).const_mul (M₀ ^ 2)).intervalIntegrable
      hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hmono
    have hbd : T₁ * ‖T.op T₁ x‖ ^ 2 ≤ M₀ ^ 2 * C_d * ‖x‖ ^ 2 := by
      calc T₁ * ‖T.op T₁ x‖ ^ 2
          ≤ M₀ ^ 2 * ∫ s in (0 : ℝ)..T₁, ‖T.op s x‖ ^ 2 := hmono
        _ ≤ M₀ ^ 2 * (C_d * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hl2 x T₁ hT₁.le) (sq_nonneg M₀)
        _ = M₀ ^ 2 * C_d * ‖x‖ ^ 2 := by ring
    have hsq : ‖T.op T₁ x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      have h1 : 4 * M₀ ^ 2 * C_d * ‖T.op T₁ x‖ ^ 2 ≤ T₁ * ‖T.op T₁ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [T₁]; linarith) (sq_nonneg _)
      have h2 : M₀ ^ 2 * C_d * (4 * ‖T.op T₁ x‖ ^ 2) ≤ M₀ ^ 2 * C_d * ‖x‖ ^ 2 := by linarith
      have hpos : 0 < M₀ ^ 2 * C_d := by positivity
      have h3 : 4 * ‖T.op T₁ x‖ ^ 2 ≤ ‖x‖ ^ 2 := le_of_mul_le_mul_left h2 hpos
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  -- Step 3: Geometric decay across multiples of `T₁`.
  let ω : ℝ := Real.log 2 / T₁
  have hω : 0 < ω := div_pos (Real.log_pos (by norm_num)) hT₁
  refine ⟨2 * M₀, ω, by positivity, hω, fun t ht ↦ ?_⟩
  let n : ℕ := ⌊t / T₁⌋₊
  let r : ℝ := t - (n : ℝ) * T₁
  have hr0 : 0 ≤ r := by
    dsimp only [r, n]
    have hle : (⌊t / T₁⌋₊ : ℝ) ≤ t / T₁ := Nat.floor_le (div_nonneg ht hT₁.le)
    linarith [(le_div_iff₀ hT₁).mp hle]
  have hpow : ∀ m : ℕ, ‖T.op ((m : ℝ) * T₁)‖ ≤ ((1 / 2 : ℝ)) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      rw [T.op_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      have hcomp : T.op ((m : ℝ) * T₁ + T₁) = (T.op ((m : ℝ) * T₁)).comp (T.op T₁) :=
        T.op_add _ _ (by positivity) hT₁.le
      rw [hcomp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hhalf (norm_nonneg _) (by positivity))
  have ht_decomp : T.op t = (T.op r).comp (T.op ((n : ℝ) * T₁)) := by
    have ht_eq : t = r + (n : ℝ) * T₁ := by dsimp only [r]; ring
    rw [ht_eq]
    exact T.op_add _ _ hr0 (by positivity)
  have hexp_ge : ((1 / 2 : ℝ)) ^ n ≤ 2 * Real.exp (-ω * t) := by
    have hlog : ((1 / 2 : ℝ)) ^ n = Real.exp (-Real.log 2 * (n : ℝ)) := by
      have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [h2, ← Real.exp_nat_mul]; congr 1; ring
    rw [hlog, show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_exp]
    have hdiv : t / T₁ - 1 ≤ (n : ℝ) := by
      dsimp only [n]; linarith [Nat.lt_floor_add_one (t / T₁)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.log 2 * (t / T₁ - 1) ≤ Real.log 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv hlog2.le
    have heq_rhs : Real.log 2 + -ω * t = -(Real.log 2 * (t / T₁ - 1)) := by
      dsimp only [ω]; field_simp [hT₁.ne']; ring
    rw [heq_rhs]
    linarith
  calc ‖T.op t‖
      = ‖(T.op r).comp (T.op ((n : ℝ) * T₁))‖ := by rw [ht_decomp]
    _ ≤ ‖T.op r‖ * ‖T.op ((n : ℝ) * T₁)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M₀ * ((1 / 2 : ℝ)) ^ n :=
        mul_le_mul (hunif r hr0) (hpow n) (norm_nonneg _) hM₀.le
    _ ≤ M₀ * (2 * Real.exp (-ω * t)) := mul_le_mul_of_nonneg_left hexp_ge hM₀.le
    _ = 2 * M₀ * Real.exp (-ω * t) := by ring

end DatkoPazyC0

section InfDimLQRTheory

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Infinite-dimensional continuous-time linear-quadratic regulator (LQR) problem on a
`C₀`-semigroup system `InfDimLTISystem H U Y`, with self-adjoint coercive control weight
`R` and positive semidefinite terminal cost `P_f`. -/
structure InfDimLQRProblem (H U Y : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    extends InfDimLTISystem H U Y where
  /-- Control weighting operator `R : U →L[ℝ] U`. -/
  R : U →L[ℝ] U
  /-- Symmetry (self-adjointness) of `R`. -/
  hR_sa : IsSelfAdjoint R
  /-- Uniform coercivity constant `r > 0` for `R`. -/
  rCoerc : ℝ
  hr_pos : 0 < rCoerc
  hR_coerc : ∀ u : U, rCoerc * ‖u‖ ^ 2 ≤ ⟪u, R u⟫_ℝ
  /-- Terminal state cost operator `P_f : H →L[ℝ] H`. -/
  Pf : H →L[ℝ] H
  /-- Positive semidefiniteness of `P_f`. -/
  hPf_psd : IsPSD Pf

/-- Bounded self-adjoint inverse `R⁻¹ : U →L[ℝ] U` of the coercive control weight `R`. -/
def InfDimLQRProblem.Rinv (prob : InfDimLQRProblem H U Y) : U →L[ℝ] U :=
  let hco : IsCoercive (LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ ⟪u, prob.R v⟫_ℝ
            map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
            map_smul' := fun c v ↦ by
              rw [RingHom.id_apply, map_smul, real_inner_smul_right, smul_eq_mul] }
        map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left _ _ _
        map_smul' := fun c u ↦ by ext v; exact real_inner_smul_left _ _ _ }
      ‖prob.R‖
      (fun u v ↦ (abs_real_inner_le_norm _ _).trans (by
        calc ‖u‖ * ‖prob.R v‖ ≤ ‖u‖ * (‖prob.R‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (prob.R.le_opNorm v) (norm_nonneg u)
          _ = ‖prob.R‖ * ‖u‖ * ‖v‖ := by ring))) :=
    ⟨prob.rCoerc, prob.hr_pos, fun u ↦ by
      have h := prob.hR_coerc u
      simpa only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        mul_assoc, ← sq] using h⟩
  hco.continuousLinearEquivOfBilin.symm.toContinuousLinearMap

/-- **Abstract finite-horizon LQR operator theory** on real Hilbert spaces `H, U, Z`:
given a free-state-to-cost map `Ψ : H →L[ℝ] Z`, a forced-control-to-cost map
`Φ : U →L[ℝ] Z`, and a self-adjoint coercive control weight `R : U →L[ℝ] U`
(`r * ‖u‖² ≤ ⟪u, R u⟫`), the quadratic cost `J(x₀, u) = ‖Ψ x₀ + Φ u‖² + ⟪u, R u⟫` has:
1. A unique bounded linear optimal control operator `K_opt : H →L[ℝ] U`;
2. A bounded self-adjoint PSD Riccati operator `P : H →L[ℝ] H`;
3. The exact completing-the-square identity
   `J(x₀, u) = ⟪x₀, P x₀⟫ + ⟪u - K_opt x₀, G (u - K_opt x₀)⟫`
   for all `x₀ : H` and `u : U` (where `G = R + Φ† Φ`).
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem hilbert_lq_completion_of_squares
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (Ψ : H →L[ℝ] Z) (Φ : U →L[ℝ] Z) (R : U →L[ℝ] U)
    (hR_sa : IsSelfAdjoint R) {r : ℝ} (hr : 0 < r)
    (hR_coerc : ∀ u : U, r * ‖u‖ ^ 2 ≤ ⟪u, R u⟫_ℝ) :
    let G : U →L[ℝ] U := R + Φ.adjoint.comp Φ
    ∃ (K_opt : H →L[ℝ] U) (P : H →L[ℝ] H),
      IsPSD P ∧
      G.comp K_opt = -(Φ.adjoint.comp Ψ) ∧
      (∀ (x₀ : H) (u : U),
        ‖Ψ x₀ + Φ u‖ ^ 2 + ⟪u, R u⟫_ℝ =
          ⟪x₀, P x₀⟫_ℝ + ⟪u - K_opt x₀, G (u - K_opt x₀)⟫_ℝ) ∧
      (∀ x₀ : H, ‖Ψ x₀ + Φ (K_opt x₀)‖ ^ 2 + ⟪K_opt x₀, R (K_opt x₀)⟫_ℝ = ⟪x₀, P x₀⟫_ℝ) := by
  intro G
  have hG_sa : IsSelfAdjoint G := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪R u + Φ.adjoint (Φ u), v⟫_ℝ = ⟪u, R v + Φ.adjoint (Φ v)⟫_ℝ
    rw [inner_add_left, inner_add_right]
    have h1 : ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa u v
    have h2 : ⟪Φ.adjoint (Φ u), v⟫_ℝ = ⟪u, Φ.adjoint (Φ v)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, h2]
  have hG_coerc : ∀ u : U, r * ‖u‖ ^ 2 ≤ ⟪u, G u⟫_ℝ := fun u ↦ by
    change r * ‖u‖ ^ 2 ≤ ⟪u, R u + Φ.adjoint (Φ u)⟫_ℝ
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    linarith [hR_coerc u, sq_nonneg ‖Φ u‖]
  let gBilin : U →L[ℝ] U →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ ⟪u, G v⟫_ℝ
            map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
            map_smul' := fun c v ↦ by
              rw [RingHom.id_apply, map_smul, real_inner_smul_right, smul_eq_mul] }
        map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left _ _ _
        map_smul' := fun c u ↦ by ext v; exact real_inner_smul_left _ _ _ }
      ‖G‖
      (fun u v ↦ (abs_real_inner_le_norm _ _).trans (by
        calc ‖u‖ * ‖G v‖ ≤ ‖u‖ * (‖G‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg u)
          _ = ‖G‖ * ‖u‖ * ‖v‖ := by ring))
  have hgBilin_coerc : IsCoercive gBilin :=
    ⟨r, hr, fun u ↦ by
      have h := hG_coerc u
      simpa only [gBilin, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        mul_assoc, ← sq] using h⟩
  let G_inv : U →L[ℝ] U :=
    hgBilin_coerc.continuousLinearEquivOfBilin.symm.toContinuousLinearMap
  have hG_Ginv : ∀ w : U, G (G_inv w) = w := fun w ↦ by
    refine ext_inner_left ℝ fun u ↦ ?_
    have hspec := hgBilin_coerc.continuousLinearEquivOfBilin.apply_symm_apply w
    have hin : ⟪u, hgBilin_coerc.continuousLinearEquivOfBilin (G_inv w)⟫_ℝ = ⟪u, w⟫_ℝ :=
      congrArg (fun z : U ↦ ⟪u, z⟫_ℝ) hspec
    rw [← hin]
    have hlhs : ⟪u, hgBilin_coerc.continuousLinearEquivOfBilin (G_inv w)⟫_ℝ =
        ⟪G_inv w, G u⟫_ℝ := by
      rw [real_inner_comm]
      exact hgBilin_coerc.continuousLinearEquivOfBilin_apply (G_inv w) u
    have hsymG : ⟪G_inv w, G u⟫_ℝ = ⟪u, G (G_inv w)⟫_ℝ :=
      calc ⟪G_inv w, G u⟫_ℝ
          = ⟪G u, G_inv w⟫_ℝ := real_inner_comm _ _
        _ = ⟪u, G (G_inv w)⟫_ℝ :=
            ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG_sa u (G_inv w)
    exact hsymG.symm.trans hlhs.symm
  let K_opt : H →L[ℝ] U := -(G_inv.comp (Φ.adjoint.comp Ψ))
  let P : H →L[ℝ] H :=
    (Ψ + Φ.comp K_opt).adjoint.comp (Ψ + Φ.comp K_opt) +
      K_opt.adjoint.comp (R.comp K_opt)
  have hGK : G.comp K_opt = -(Φ.adjoint.comp Ψ) := by
    ext x
    simp only [K_opt, ContinuousLinearMap.comp_apply, neg_apply, map_neg, hG_Ginv]
  have hP_quad : ∀ x₀ : H,
      ⟪x₀, P x₀⟫_ℝ = ‖Ψ x₀ + Φ (K_opt x₀)‖ ^ 2 + ⟪K_opt x₀, R (K_opt x₀)⟫_ℝ := fun x₀ ↦ by
    change ⟪x₀, (Ψ + Φ.comp K_opt).adjoint ((Ψ + Φ.comp K_opt) x₀) +
        K_opt.adjoint (R (K_opt x₀))⟫_ℝ = _
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      add_apply, ContinuousLinearMap.comp_apply]
  have hP_sa : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(Ψ + Φ.comp K_opt).adjoint ((Ψ + Φ.comp K_opt) x) + K_opt.adjoint (R (K_opt x)), y⟫_ℝ =
      ⟪x, (Ψ + Φ.comp K_opt).adjoint ((Ψ + Φ.comp K_opt) y) + K_opt.adjoint (R (K_opt y))⟫_ℝ
    rw [inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    congr 1
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa (K_opt x) (K_opt y)
  have hP_psd : IsPSD P :=
    ⟨hP_sa, fun x₀ ↦ by
      rw [hP_quad x₀]
      exact add_nonneg (sq_nonneg _) (le_trans (by positivity) (hR_coerc (K_opt x₀)))⟩
  have hcs : ∀ (x₀ : H) (u : U),
      ‖Ψ x₀ + Φ u‖ ^ 2 + ⟪u, R u⟫_ℝ =
        ⟪x₀, P x₀⟫_ℝ + ⟪u - K_opt x₀, G (u - K_opt x₀)⟫_ℝ := fun x₀ u ↦ by
    set d : U := u - K_opt x₀
    have hu : u = K_opt x₀ + d := by dsimp only [d]; abel
    have hopt : ⟪d, G (K_opt x₀) + Φ.adjoint (Ψ x₀)⟫_ℝ = 0 := by
      have h := congrArg (fun T : H →L[ℝ] U ↦ T x₀) hGK
      simp only [ContinuousLinearMap.comp_apply, neg_apply] at h
      rw [h, neg_add_cancel, inner_zero_right]
    have hsymR : ⟪R d, K_opt x₀⟫_ℝ = ⟪d, R (K_opt x₀)⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa d (K_opt x₀)
    have hsymR' : ⟪K_opt x₀, R d⟫_ℝ = ⟪d, R (K_opt x₀)⟫_ℝ :=
      (real_inner_comm (K_opt x₀) (R d)).symm.trans hsymR
    have hG_d : ⟪d, G d⟫_ℝ = ⟪d, R d⟫_ℝ + ‖Φ d‖ ^ 2 := by
      change ⟪d, R d + Φ.adjoint (Φ d)⟫_ℝ = _
      rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hG_K : ⟪d, G (K_opt x₀) + Φ.adjoint (Ψ x₀)⟫_ℝ =
        ⟪d, R (K_opt x₀)⟫_ℝ + ⟪Ψ x₀, Φ d⟫_ℝ + ⟪Φ (K_opt x₀), Φ d⟫_ℝ := by
      change ⟪d, R (K_opt x₀) + Φ.adjoint (Φ (K_opt x₀)) + Φ.adjoint (Ψ x₀)⟫_ℝ = _
      rw [inner_add_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm (Φ d) (Φ (K_opt x₀)),
        real_inner_comm (Φ d) (Ψ x₀)]
      ring
    have hexp_lhs : ‖Ψ x₀ + Φ u‖ ^ 2 + ⟪u, R u⟫_ℝ =
        (‖Ψ x₀ + Φ (K_opt x₀)‖ ^ 2 + ⟪K_opt x₀, R (K_opt x₀)⟫_ℝ) +
        ⟪d, G d⟫_ℝ + 2 * ⟪d, G (K_opt x₀) + Φ.adjoint (Ψ x₀)⟫_ℝ := by
      rw [hG_d, hG_K, hu, map_add, map_add, ← add_assoc, norm_add_sq_real,
        inner_add_left (Ψ x₀), inner_add_right (K_opt x₀ + d),
        inner_add_left (K_opt x₀) d, inner_add_left (K_opt x₀) d, hsymR']
      ring
    rw [hexp_lhs, hopt, mul_zero, add_zero, hP_quad x₀]
  exact ⟨K_opt, P, hP_psd, hGK, hcs, fun x₀ ↦ (hP_quad x₀).symm⟩

/-- **Vigier infinite-horizon LQR convergence**: given any horizon-indexed family of
symmetric PSD finite-horizon Riccati operators `P(t) : H →L[ℝ] H` that is monotone in `t`
and uniformly bounded under optimizability (`⟪x, P(t) x⟫ ≤ C ‖x‖²`), there exists a unique
minimal PSD self-adjoint operator `P_∞ : H →L[ℝ] H` such that `P(t) x → P_∞ x` strongly
for every `x ∈ H`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem lqr_infinite_horizon_riccati_vigier {P : ℝ → H →L[ℝ] H}
    (hpsd : ∀ t ≥ 0, IsPSD (P t))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ x : H, ⟪x, P t₁ x⟫_ℝ ≤ ⟪x, P t₂ x⟫_ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hopt : ∀ t ≥ 0, ∀ x : H, ⟪x, P t x⟫_ℝ ≤ C * ‖x‖ ^ 2) :
    ∃ P_inf : H →L[ℝ] H, IsPSD P_inf ∧
      (∀ x : H, Tendsto (fun t ↦ P t x) atTop (𝓝 (P_inf x))) ∧
      (∀ t ≥ 0, ∀ x : H, ⟪x, P t x⟫_ℝ ≤ ⟪x, P_inf x⟫_ℝ) ∧
      (∀ x : H, ⟪x, P_inf x⟫_ℝ ≤ C * ‖x‖ ^ 2) := by
  obtain ⟨P_inf, hinf_psd, htend, hge, hle⟩ :=
    vigier_strong_convergence hpsd hmono hC hopt
  exact ⟨P_inf, hinf_psd, htend, hge, hle⟩

/-- **Weak / domain Algebraic Riccati Equation on `D(A) × D(A)`** derived by differentiating
the dynamic-programming identity along orbits of a `C₀`-semigroup `T : C0Semigroup ℝ H`:
for all `x, y ∈ T.generatorDomain`,
`⟪A x, P y⟫ + ⟪P x, A y⟫ - ⟪B† P x, R_inv (B† P y)⟫ + ⟪C x, C y⟫ = 0`.
Adapted from [engel2000]; differs from the cited statement in formalization scope. -/
@[main_result, cite engel2000 "Chapter II" (relation := adapted)]
theorem lqr_weak_are_of_dpp (sys : InfDimLTISystem H U Y)
    (P : H →L[ℝ] H) (hP_sa : IsSelfAdjoint P) (R_inv : U →L[ℝ] U)
    (h_dpp : ∀ (x y : H) (t : ℝ), 0 ≤ t →
      ⟪x, P y⟫_ℝ = ⟪sys.T.op t x, P (sys.T.op t y)⟫_ℝ +
        ∫ s in (0 : ℝ)..t,
          (⟪sys.C (sys.T.op s x), sys.C (sys.T.op s y)⟫_ℝ -
            ⟪sys.B.adjoint (P (sys.T.op s x)), R_inv (sys.B.adjoint (P (sys.T.op s y)))⟫_ℝ))
    (x y : sys.T.generatorDomain) :
    ⟪sys.T.generator x, P y.1⟫_ℝ + ⟪P x.1, sys.T.generator y⟫_ℝ -
      ⟪sys.B.adjoint (P x.1), R_inv (sys.B.adjoint (P y.1))⟫_ℝ +
      ⟪sys.C x.1, sys.C y.1⟫_ℝ = 0 := by
  let f : ℝ → ℝ := fun t ↦
    ⟪sys.T.op t x.1, P (sys.T.op t y.1)⟫_ℝ +
      ∫ s in (0 : ℝ)..t,
        (⟪sys.C (sys.T.op s x.1), sys.C (sys.T.op s y.1)⟫_ℝ -
          ⟪sys.B.adjoint (P (sys.T.op s x.1)), R_inv (sys.B.adjoint (P (sys.T.op s y.1)))⟫_ℝ)
  have hf_const : ∀ t ∈ Ici (0 : ℝ), f t = ⟪x.1, P y.1⟫_ℝ := fun t ht ↦ (h_dpp x.1 y.1 t ht).symm
  have hIoi_eq : (Ici (0 : ℝ) \ {0}) = Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hdx : HasDerivWithinAt (fun t ↦ sys.T.op t x.1) (sys.T.generator x) (Ici 0) 0 := by
    have hg := sys.T.hasGeneratorValue_generator x
    rw [C0Semigroup.HasGeneratorValue] at hg
    rw [hasDerivWithinAt_iff_tendsto_slope, hIoi_eq]
    have h0 : sys.T.op 0 x.1 = x.1 := c0_op_zero_apply sys.T x.1
    refine hg.congr fun t ↦ ?_
    simp only [slope_def_module, h0, sub_zero]
    change t⁻¹ • (sys.T.op t x.1 - x.1) = t⁻¹ • (sys.T.op t x.1 - x.1)
    rfl
  have hdy : HasDerivWithinAt (fun t ↦ sys.T.op t y.1) (sys.T.generator y) (Ici 0) 0 := by
    have hg := sys.T.hasGeneratorValue_generator y
    rw [C0Semigroup.HasGeneratorValue] at hg
    rw [hasDerivWithinAt_iff_tendsto_slope, hIoi_eq]
    have h0 : sys.T.op 0 y.1 = y.1 := c0_op_zero_apply sys.T y.1
    refine hg.congr fun t ↦ ?_
    simp only [slope_def_module, h0, sub_zero]
    change t⁻¹ • (sys.T.op t y.1 - y.1) = t⁻¹ • (sys.T.op t y.1 - y.1)
    rfl
  have hPdy : HasDerivWithinAt (fun t ↦ P (sys.T.op t y.1)) (P (sys.T.generator y)) (Ici 0) 0 :=
    P.hasFDerivAt.comp_hasDerivWithinAt 0 hdy
  have hterm1 : HasDerivWithinAt (fun t ↦ ⟪sys.T.op t x.1, P (sys.T.op t y.1)⟫_ℝ)
      (⟪sys.T.generator x, P y.1⟫_ℝ + ⟪P x.1, sys.T.generator y⟫_ℝ) (Ici 0) 0 := by
    have h := HasDerivWithinAt.inner ℝ hdx hPdy
    have h0x : sys.T.op 0 x.1 = x.1 := c0_op_zero_apply sys.T x.1
    have h0y : sys.T.op 0 y.1 = y.1 := c0_op_zero_apply sys.T y.1
    rw [h0x, h0y] at h
    have hsym : ⟪x.1, P (sys.T.generator y)⟫_ℝ = ⟪P x.1, sys.T.generator y⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa x.1 (sys.T.generator y)).symm
    exact h.congr_deriv (by rw [hsym]; ring)
  let q : ℝ → ℝ := fun s ↦
    ⟪sys.C (sys.T.op s x.1), sys.C (sys.T.op s y.1)⟫_ℝ -
      ⟪sys.B.adjoint (P (sys.T.op s x.1)), R_inv (sys.B.adjoint (P (sys.T.op s y.1)))⟫_ℝ
  have hq_cont : ContinuousOn q (Ici 0) :=
    ((sys.C.continuous.comp_continuousOn (sys.T.strong_continuous x.1)).inner
      (sys.C.continuous.comp_continuousOn (sys.T.strong_continuous y.1))).sub
      ((sys.B.adjoint.continuous.comp_continuousOn
          (P.continuous.comp_continuousOn (sys.T.strong_continuous x.1))).inner
        (R_inv.continuous.comp_continuousOn (sys.B.adjoint.continuous.comp_continuousOn
          (P.continuous.comp_continuousOn (sys.T.strong_continuous y.1)))))
  have hterm2 : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, q s) (q 0) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hIoi_eq]
    have hlim : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ * ∫ s in (0 : ℝ)..t, q s) (𝓝[>] 0) (𝓝 (q 0)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hca := hq_cont 0 (self_mem_Ici)
      rw [Metric.continuousWithinAt_iff] at hca
      obtain ⟨δ, hδ, hδ_spec⟩ := hca (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
      have ht_pos : 0 < t := ht
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdt
      rw [sub_zero, Real.dist_eq]
      have hq_int : IntervalIntegrable q volume 0 t :=
        (hq_cont.mono (by rw [uIcc_of_le ht_pos.le]; exact fun s hs ↦ hs.1)).intervalIntegrable
      have hsub : t⁻¹ * (∫ s in (0 : ℝ)..t, q s) - q 0 =
          t⁻¹ * ∫ s in (0 : ℝ)..t, (q s - q 0) := by
        rw [intervalIntegral.integral_sub hq_int (continuous_const.intervalIntegrable 0 t),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub]
        field_simp [ht_pos.ne']
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (C := ε / 2) (f := fun s ↦ q s - q 0) fun s hs ↦ by
          rw [uIoc_of_le ht_pos.le] at hs
          have hds : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact hs.2.trans_lt hdt
          exact (Real.dist_eq _ _ ▸ hδ_spec hs.1.le hds).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_pos.le), sub_zero] at hbd
      calc t⁻¹ * |∫ s in (0 : ℝ)..t, (q s - q 0)|
          ≤ t⁻¹ * (ε / 2 * t) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht_pos.le)
        _ = ε / 2 := by field_simp [ht_pos.ne']
        _ < ε := half_lt_self hε
    refine hlim.congr fun t ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hf_d : HasDerivWithinAt f (⟪sys.T.generator x, P y.1⟫_ℝ +
      ⟪P x.1, sys.T.generator y⟫_ℝ + q 0) (Ici 0) 0 := hterm1.add hterm2
  have hf_zero : HasDerivWithinAt f 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) ⟪x.1, P y.1⟫_ℝ).congr hf_const (hf_const 0 le_rfl)
  have heq : ⟪sys.T.generator x, P y.1⟫_ℝ + ⟪P x.1, sys.T.generator y⟫_ℝ + q 0 = 0 := by
    rw [← hf_d.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)),
      hf_zero.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  have hq0 : q 0 = ⟪sys.C x.1, sys.C y.1⟫_ℝ -
      ⟪sys.B.adjoint (P x.1), R_inv (sys.B.adjoint (P y.1))⟫_ℝ := by
    dsimp only [q]; rw [sys.T.op_zero]; rfl
  linarith

omit [CompleteSpace Y] in
/-- **Closed-loop uniform exponential stability of LQR via Datko–Pazy**:
if a closed-loop `C₀`-semigroup `T_cl` has finite output energy
`∫₀^τ ‖C (T_cl(t) x)‖² dt ≤ ⟪x, P x⟫` (from the LQR cost bound) and satisfies exact
observability `c² ‖x‖² ≤ ∫₀^{τ₀} ‖C (T_cl(t) x)‖² dt`, then `T_cl` is uniformly exponentially
stable on `H`. Ref: [pazy1983]. -/
@[main_result, cite pazy1983 "Chapter 4, Theorem 4.1"]
theorem lqr_closed_loop_exp_stable (T_cl : C0Semigroup ℝ H) (C_obs : H →L[ℝ] Y)
    (P : H →L[ℝ] H) {c τ₀ : ℝ} (hc : 0 < c) (hτ₀ : 0 < τ₀)
    (hcost : ∀ (x : H) (τ : ℝ), 0 ≤ τ →
      ∫ t in (0 : ℝ)..τ, ‖C_obs (T_cl.op t x)‖ ^ 2 ≤ ⟪x, P x⟫_ℝ)
    (hobs : ∀ x : H, c ^ 2 * ‖x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..τ₀, ‖C_obs (T_cl.op t x)‖ ^ 2) :
    ∃ M ω : ℝ, 0 < M ∧ 0 < ω ∧ ∀ t : ℝ, 0 ≤ t → ‖T_cl.op t‖ ≤ M * Real.exp (-ω * t) := by
  have hbound : ∀ (x : H) (τ : ℝ), 0 ≤ τ →
      ∫ t in (0 : ℝ)..τ, ‖T_cl.op t x‖ ^ 2 ≤ ((τ₀ * ‖P‖ + 1) / c ^ 2) * ‖x‖ ^ 2 := fun x τ hτ ↦ by
    let g : ℝ → ℝ := fun r ↦ ‖C_obs (T_cl.op r x)‖ ^ 2
    have hg_c : ContinuousOn g (Ici 0) :=
      ((C_obs.continuous.comp_continuousOn (T_cl.strong_continuous x)).norm).pow 2
    have hpt : ∀ t ∈ Icc 0 τ,
        c ^ 2 * ‖T_cl.op t x‖ ^ 2 ≤ ∫ s in (0 : ℝ)..τ₀, g (t + s) := fun t ht ↦ by
      have h := hobs (T_cl.op t x)
      refine h.trans_eq ?_
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ₀.le] at hs
      dsimp only [g]
      rw [← c0_op_add_apply T_cl hs.1 ht.1 x, add_comm s t]
    let μt : Measure ℝ := volume.restrict (Ioc 0 τ)
    let μs : Measure ℝ := volume.restrict (Ioc 0 τ₀)
    have hprod_int : Integrable (Function.uncurry fun t s ↦ g (t + s)) (μt.prod μs) := by
      have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.1 + p.2)) (Icc 0 τ ×ˢ Icc 0 τ₀) :=
        hg_c.comp (continuousOn_fst.add continuousOn_snd) (fun p hp ↦ add_nonneg hp.1.1 hp.2.1)
      have hint_icc : IntegrableOn (fun p : ℝ × ℝ ↦ g (p.1 + p.2))
          (Icc 0 τ ×ˢ Icc 0 τ₀) (volume.prod volume) :=
        hc2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [Measure.prod_restrict]
      exact hint_icc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hfub : ∫ t, (∫ s, g (t + s) ∂μs) ∂μt = ∫ s, (∫ t, g (t + s) ∂μt) ∂μs :=
      MeasureTheory.integral_integral_swap hprod_int
    have hshift : ∀ s ∈ Ioc 0 τ₀,
        ∫ t, g (t + s) ∂μt ≤ ∫ r in (0 : ℝ)..(τ + τ₀), g r := fun s hs ↦ by
      rw [← intervalIntegral.integral_of_le hτ,
        intervalIntegral.integral_comp_add_right g s, zero_add]
      have hi1 : IntervalIntegrable g volume 0 s :=
        (hg_c.mono fun r hr ↦ by rw [uIcc_of_le hs.1.le] at hr; exact hr.1).intervalIntegrable
      have hi2 : IntervalIntegrable g volume s (τ + s) :=
        (hg_c.mono fun r hr ↦ by
          rw [uIcc_of_le (by linarith : s ≤ τ + s)] at hr
          exact le_trans hs.1.le hr.1).intervalIntegrable
      have hi3 : IntervalIntegrable g volume (τ + s) (τ + τ₀) :=
        (hg_c.mono fun r hr ↦ by
          rw [uIcc_of_le (by linarith [hs.2] : τ + s ≤ τ + τ₀)] at hr
          exact le_trans (add_nonneg hτ hs.1.le) hr.1).intervalIntegrable
      have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
      have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..s, g r :=
        intervalIntegral.integral_nonneg hs.1.le fun _ _ ↦ sq_nonneg _
      have hnn3 : 0 ≤ ∫ r in (τ + s)..(τ + τ₀), g r :=
        intervalIntegral.integral_nonneg (by linarith [hs.2]) fun _ _ ↦ sq_nonneg _
      linarith
    have hswap : ∫ t, (∫ s, g (t + s) ∂μs) ∂μt ≤ τ₀ * ∫ r in (0 : ℝ)..(τ + τ₀), g r := by
      rw [hfub]
      have hle := integral_mono_ae (Integrable.integral_prod_right hprod_int)
        (integrable_const (∫ r in (0 : ℝ)..(τ + τ₀), g r))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hshift s hs)
      have hvol : μs.real univ = τ₀ := by
        simp [μs, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hτ₀.le]
      simpa only [integral_const, smul_eq_mul, hvol, Function.uncurry_apply_pair] using hle
    have hP_le : ⟪x, P x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 :=
      (real_inner_le_norm x (P x)).trans (by
        calc ‖x‖ * ‖P x‖ ≤ ‖x‖ * (‖P‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg x)
          _ = ‖P‖ * ‖x‖ ^ 2 := by ring)
    have hc_l : Integrable (fun t ↦ c ^ 2 * ‖T_cl.op t x‖ ^ 2) μt := by
      have hc0 : ContinuousOn (fun t ↦ c ^ 2 * ‖T_cl.op t x‖ ^ 2) (Icc 0 τ) :=
        continuousOn_const.mul ((((T_cl.strong_continuous x).mono Icc_subset_Ici_self).norm).pow 2)
      exact (hc0.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hmul : c ^ 2 * ∫ t in (0 : ℝ)..τ, ‖T_cl.op t x‖ ^ 2 ≤
        (τ₀ * ‖P‖ + 1) * ‖x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hτ, ← integral_const_mul]
      calc ∫ t, c ^ 2 * ‖T_cl.op t x‖ ^ 2 ∂μt
          ≤ ∫ t, (∫ s, g (t + s) ∂μs) ∂μt :=
            integral_mono_ae hc_l (Integrable.integral_prod_left hprod_int) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              have h := hpt t (Ioc_subset_Icc_self ht)
              rwa [intervalIntegral.integral_of_le hτ₀.le] at h)
        _ ≤ τ₀ * ∫ r in (0 : ℝ)..(τ + τ₀), g r := hswap
        _ ≤ τ₀ * ⟪x, P x⟫_ℝ :=
            mul_le_mul_of_nonneg_left (hcost x (τ + τ₀) (by linarith)) hτ₀.le
        _ ≤ τ₀ * (‖P‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hP_le hτ₀.le
        _ ≤ (τ₀ * ‖P‖ + 1) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    calc ∫ t in (0 : ℝ)..τ, ‖T_cl.op t x‖ ^ 2
        = (c ^ 2)⁻¹ * (c ^ 2 * ∫ t in (0 : ℝ)..τ, ‖T_cl.op t x‖ ^ 2) := by
            field_simp [hc.ne']
      _ ≤ (c ^ 2)⁻¹ * ((τ₀ * ‖P‖ + 1) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = ((τ₀ * ‖P‖ + 1) / c ^ 2) * ‖x‖ ^ 2 := by ring
  exact datko_pazy_c0Semigroup T_cl (by positivity) hbound

end InfDimLQRTheory

end OptimizationDynamics.OptimalControl.InfDimLQR
