/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEulerEnergy
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Probability.WienerForwardEquation

/-! # Original scalar Euler–Maruyama mean-square convergence

The original filtered stochastic-calculus components are the attributed
proved [mathfin2026calculus] ports; all finite Euler classes and comparisons
are formed on the original Wiener probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The actual original solution-minus-Euler state is the original Ito process of the constructed
error classes. The original solution equation constructs one drift class before quantifying over
all finite grids.
-/
theorem IsWienerSDESolution.exists_euler_error_representation {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ β : PredictableL2 wienerMeasure wienerFiltration T,
      (⇑β =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] fun z ↦ b (X z.1 z.2)) ∧
      ∀ (h : ℝ≥0) (N : ℕ) (hNT : wienerEulerTime h N ≤ T),
        (fun ω ↦ X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω)
          =ᵐ[wienerMeasure] wienerItoProcess T 0
            (wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hb β)
            (wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hσ H) T := by
  obtain ⟨β, hβ, hpath⟩ := hX.exists_ito_representation hb
  refine ⟨β, hβ, ?_⟩
  intro h N hNT
  let Bd := wienerBandIntegrand T 0 (wienerEulerTime h N) β
  let Bn := wienerBandIntegrand T 0 (wienerEulerTime h N) H
  let Fd := wienerEulerIntegrand T hb hσ h x₀ N hNT hb
  let Fn := wienerEulerIntegrand T hb hσ h x₀ N hNT hσ
  filter_upwards [hpath, wienerEulerState_eq_original_ito T hb hσ h x₀ N hNT,
    wienerBandIntegrand_drift T 0 (wienerEulerTime h N) zero_le hNT β,
    wienerBandIntegrand_integral T 0 (wienerEulerTime h N) zero_le hNT H,
    wienerDriftProcess_zero_time_ae T β, wienerItoIntegralProcess_zero_time T H,
    wienerDriftProcess_sub_ae T Bd Fd T le_rfl, wienerItoIntegral_sub_ae T Bn Fn,
    wienerItoIntegralProcess_terminal T (Bn - Fn), wienerItoIntegralProcess_terminal T Fn]
    with ω hx he hbandd hbandn hd0 hm0 hdsub hisub htermD htermF
  have hxt := hx (wienerEulerTime h N) hNT
  change X (wienerEulerTime h N) ω = x₀ + wienerDriftProcess T β
    (wienerEulerTime h N) ω + wienerItoIntegralProcess T H (wienerEulerTime h N) ω at hxt
  change wienerEulerState b σ h x₀ N ω = x₀ + wienerDriftProcess T Fd T ω +
    wienerItoIntegralProcess T Fn T ω at he
  have hm0' : wienerItoIntegralProcess T H 0 ω = 0 := by
    simpa only [Pi.zero_apply] using hm0
  change X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω =
    0 + wienerDriftProcess T (Bd - Fd) T ω + wienerItoIntegralProcess T (Bn - Fn) T ω
  rw [hdsub, htermD, hisub, hbandd, hbandn, hd0, hm0', hxt, he, htermF]
  ring

/-- The original SDE equation derives the cumulative Euler mean-square error inequality. All state
integrability, time regularity and coefficient errors are derived from the original data.
-/
theorem IsWienerSDESolution.exists_euler_cumulative_error_bound {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N ≤ T →
      MemLp (fun ω ↦ X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω)
        2 wienerMeasure ∧
      (∫ ω, (X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω) ^ 2
        ∂wienerMeasure) ≤ A * (h : ℝ) + B * (h : ℝ) *
          ∑ k : Fin N, ∫ ω, (X (wienerEulerTime h k.val) ω -
            wienerEulerState b σ h x₀ k.val ω) ^ 2 ∂wienerMeasure := by
  obtain ⟨β, hβ, herror⟩ := hX.exists_euler_error_representation hb hσ
  obtain ⟨C, hC, hinc⟩ := hX.exists_increment_second_moment_bound hb hσ
  let B := 6 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2)
  let A := B * C * (T : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A, B, hA, hB, ?_⟩
  intro h N hNT
  let Db := wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hb β
  let Ds := wienerEulerDefectIntegrand T hb hσ h x₀ N hNT hσ H
  let S := ∑ k : Fin N, ∫ ω, (X (wienerEulerTime h k.val) ω -
    wienerEulerState b σ h x₀ k.val ω) ^ 2 ∂wienerMeasure
  let Q := C * (N : ℝ) * (h : ℝ) ^ 2 + (h : ℝ) * S
  have hrep := herror h N hNT
  have hL2 := (wienerItoProcess_memLp T 0 Db Ds le_rfl).ae_eq hrep.symm
  refine ⟨hL2, ?_⟩
  have heq : (∫ ω, (X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω) ^ 2
      ∂wienerMeasure) = ∫ ω, wienerItoProcess T 0 Db Ds T ω ^ 2 ∂wienerMeasure :=
    integral_congr_ae (hrep.mono fun ω hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω)
  have hDb : ‖Db‖ ^ 2 ≤ 2 * (Lb : ℝ) ^ 2 * Q :=
    wienerEulerDefectIntegrand_energy_le T hb hσ h x₀ N hNT hX hb β hβ C hC
      (fun a d had hdT ↦ (hinc a d had hdT).2)
  have hDs : ‖Ds‖ ^ 2 ≤ 2 * (Lσ : ℝ) ^ 2 * Q :=
    wienerEulerDefectIntegrand_energy_le T hb hσ h x₀ N hNT hX hσ H hX.diffusion C hC
      (fun a d had hdT ↦ (hinc a d had hdT).2)
  have hIto := wienerItoProcess_second_moment_le T 0 Db Ds le_rfl
  norm_num at hIto
  have hNcap : (N : ℝ) * (h : ℝ) ≤ (T : ℝ) := by
    have hc : (wienerEulerTime h N : ℝ) ≤ (T : ℝ) := hNT
    simpa only [wienerEulerTime, NNReal.coe_mul, NNReal.coe_natCast] using hc
  rw [heq]
  calc
    _ ≤ 3 * ((T : ℝ) * ‖Db‖ ^ 2 + ‖Ds‖ ^ 2) := hIto
    _ ≤ 3 * ((T : ℝ) * (2 * (Lb : ℝ) ^ 2 * Q) + 2 * (Lσ : ℝ) ^ 2 * Q) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hDb T.coe_nonneg) hDs) (by norm_num)
    _ = B * Q := by dsimp [B]; ring
    _ ≤ A * (h : ℝ) + B * (h : ℝ) * S := by
      have hp := mul_le_mul_of_nonneg_left hNcap
        (show 0 ≤ B * C * (h : ℝ) by positivity)
      dsimp [A, Q]
      nlinarith only [hp]

/-- A finite cumulative Gronwall inequality gives an exponential bound without an infinite
recurrence assumption.
-/
theorem discrete_integral_gronwall_finite {u : ℕ → ℝ} {A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q) (N : ℕ)
    (hrec : ∀ k ≤ N, u k ≤ A + q * ∑ i : Fin k, u i.val) :
    u N ≤ A * Real.exp ((N : ℝ) * q) := by
  let U := fun k : ℕ ↦ A + q * ∑ i : Fin k, u i.val
  have hU : ∀ k ≤ N, U k ≤ A * (1 + q) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [U]
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := (Nat.le_succ k).trans hk
      have hUk : U (k + 1) ≤ (1 + q) * U k := by
        calc
          _ = U k + q * u k := by
            dsimp [U]
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            ring
          _ ≤ U k + q * U k := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrec k hkN) hq)
          _ = _ := by ring
      calc
        _ ≤ (1 + q) * U k := hUk
        _ ≤ (1 + q) * (A * (1 + q) ^ k) :=
          mul_le_mul_of_nonneg_left (ih hkN) (by linarith)
        _ = _ := by rw [pow_succ]; ring
  have hpow : (1 + q) ^ N ≤ Real.exp ((N : ℝ) * q) := by
    calc
      _ ≤ (Real.exp q) ^ N := pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp q]) N
      _ = _ := (Real.exp_nat_mul q N).symm
  exact (hrec N le_rfl).trans ((hU N le_rfl).trans (mul_le_mul_of_nonneg_left hpow hA))

/-- Every actual original scalar Lipschitz solution has one grid-independent Euler mean-square error
constant. All original grid sizes and grid points inside the fixed horizon are covered.
-/
theorem IsWienerSDESolution.exists_euler_mean_square_error_le {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N ≤ T →
      MemLp (fun ω ↦ X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω)
        2 wienerMeasure ∧
      (∫ ω, (X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω) ^ 2
        ∂wienerMeasure) ≤ C * (h : ℝ) := by
  obtain ⟨A, B, hA, hB, hrec⟩ := hX.exists_euler_cumulative_error_bound hb hσ
  refine ⟨A * Real.exp (B * (T : ℝ)), by positivity, ?_⟩
  intro h N hNT
  refine ⟨(hrec h N hNT).1, ?_⟩
  have hG := discrete_integral_gronwall_finite
    (u := fun k ↦ ∫ ω, (X (wienerEulerTime h k) ω - wienerEulerState b σ h x₀ k ω) ^ 2
      ∂wienerMeasure) (A := A * (h : ℝ)) (q := B * (h : ℝ))
    (by positivity) (by positivity) N
    (fun k hk ↦ (hrec h k ((wienerEulerTime_mono h hk).trans hNT)).2)
  have hNcap : (N : ℝ) * (h : ℝ) ≤ (T : ℝ) := by
    have hc : (wienerEulerTime h N : ℝ) ≤ (T : ℝ) := hNT
    simpa only [wienerEulerTime, NNReal.coe_mul, NNReal.coe_natCast] using hc
  have hExp : (N : ℝ) * (B * (h : ℝ)) ≤ B * (T : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hNcap hB]
  exact hG.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
    (show 0 ≤ A * (h : ℝ) by positivity)).trans_eq (by ring))

/-- A positive-number-of-steps refinement reaches the original terminal time exactly. -/
theorem wienerEulerTime_refinement (T : ℝ≥0) (N : ℕ) :
    wienerEulerTime (T / (N + 1 : ℕ)) (N + 1) = T := by
  unfold wienerEulerTime
  have hne : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  field_simp

/-- The actual original Euler terminal states converge in mean square along the original refining
meshes.
-/
theorem IsWienerSDESolution.euler_mean_square_convergence {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (X T ω -
      wienerEulerState b σ (T / (N + 1 : ℕ)) x₀ (N + 1) ω) ^ 2 ∂wienerMeasure)
      atTop (nhds 0) := by
  obtain ⟨C, _hC, hbound⟩ := hX.exists_euler_mean_square_error_le hb hσ
  have hmesh : Tendsto (fun N : ℕ ↦ ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) atTop (nhds 0) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hupper : Tendsto (fun N : ℕ ↦ C * ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) atTop (nhds 0) :=
    by simpa only [mul_zero] using hmesh.const_mul C
  apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _ hupper
  intro N
  have hN := wienerEulerTime_refinement T N
  have he := (hbound (T / (N + 1 : ℕ)) (N + 1) hN.le).2
  simpa only [hN] using he

end OptimizationDynamics
