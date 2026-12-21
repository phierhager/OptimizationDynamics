/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.BrownianMotion
import OptimizationDynamics.Probability.ItoIntegral

/-! # Euler states from the original Wiener coordinates -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The original deterministic Euler grid on the nonnegative time axis. -/
def wienerEulerTime (h : ℝ≥0) (n : ℕ) : ℝ≥0 := n * h

/-- Euler states defined directly from the original Brownian coordinate increments. -/
noncomputable def wienerEulerState (b σ : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ) :
    ℕ → C(ℝ≥0, ℝ) → ℝ
  | 0, _ => x₀
  | n + 1, ω => wienerEulerState b σ h x₀ n ω + (h : ℝ) * b (wienerEulerState b σ h x₀ n ω) +
      σ (wienerEulerState b σ h x₀ n ω) *
        (ω (wienerEulerTime h (n + 1)) - ω (wienerEulerTime h n))

/-- The grid is monotone, including zero step size. -/
theorem wienerEulerTime_mono (h : ℝ≥0) : Monotone (wienerEulerTime h) := by
  intro n m hnm
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) h.coe_nonneg

/-- Successive original grid times are exactly one step apart. -/
theorem wienerEulerTime_succ (h : ℝ≥0) (n : ℕ) :
    wienerEulerTime h (n + 1) = wienerEulerTime h n + h := by
  simp [wienerEulerTime, add_mul]

/-- Constant coefficients telescope pointwise on the original Brownian coordinates. -/
theorem wienerEulerState_const (b σ : ℝ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (ω : C(ℝ≥0, ℝ)) :
    wienerEulerState (fun _ ↦ b) (fun _ ↦ σ) h x₀ n ω =
      x₀ + b * (wienerEulerTime h n : ℝ) + σ * (ω (wienerEulerTime h n) - ω 0) := by
  induction n with
  | zero => simp [wienerEulerState, wienerEulerTime]
  | succ n hn =>
    rw [wienerEulerState, hn, wienerEulerTime_succ, NNReal.coe_add]
    ring

/-- Borel coefficient data give actual past measurability of every Euler state. -/
theorem wienerEulerState_measurable {b σ : ℝ → ℝ} (hb : Measurable b) (hσ : Measurable σ)
    (h : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    Measurable[wienerFiltration (wienerEulerTime h n)] (wienerEulerState b σ h x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n hn =>
    have htime := wienerEulerTime_mono h (Nat.le_succ n)
    have hz := hn.mono (wienerFiltration.mono htime) le_rfl
    have hw₁ := (isFilteredPreBrownian_wienerMeasure.stronglyAdapted
      (wienerEulerTime h (n + 1))).measurable
    have hw₀ := ((isFilteredPreBrownian_wienerMeasure.stronglyAdapted
      (wienerEulerTime h n)).measurable).mono (wienerFiltration.mono htime) le_rfl
    exact (hz.add (measurable_const.mul (hb.comp hz))).add ((hσ.comp hz).mul (hw₁.sub hw₀))

private theorem lipschitz_wiener_comp_memLp {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {Z : C(ℝ≥0, ℝ) → ℝ} (hZ : MemLp Z 2 wienerMeasure) :
    MemLp (fun ω ↦ g (Z ω)) 2 wienerMeasure := by
  have hsub : LipschitzWith L (fun x ↦ g x - g 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show g x - g 0 - (g y - g 0) = g x - g y by ring]
    simpa only [Real.dist_eq] using hg.dist_le_mul x y
  have hm := (hsub.comp_memLp (by simp) hZ).add (memLp_const (g 0))
  simpa only [Function.comp_def, Pi.add_def, sub_add_cancel] using hm

/-- Original globally Lipschitz coefficients give square-integrable actual Euler
states by Brownian past/future independence at each grid step. -/
theorem wienerEulerState_memLp {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    MemLp (wienerEulerState b σ h x₀ n) 2 wienerMeasure := by
  induction n with
  | zero => exact memLp_const x₀
  | succ n hn =>
    have hBm := wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
      h x₀ n
    have hnoise := MathFin.ItoIsometryAdapted.memLp_adapted_mul_increment
      isFilteredPreBrownian_wienerMeasure (wienerEulerTime_mono h (Nat.le_succ n))
      (hσ.continuous.measurable.comp hBm) (lipschitz_wiener_comp_memLp hσ hn)
    exact (hn.add ((lipschitz_wiener_comp_memLp hb hn).const_mul (h : ℝ))).add hnoise

/-- The actual one-step second moment includes no cross term: the original
future Brownian increment is centered and independent of the original past. -/
theorem wienerEulerState_second_moment_succ {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    (∫ ω, wienerEulerState b σ h x₀ (n + 1) ω ^ 2 ∂wienerMeasure) =
      (∫ ω, (wienerEulerState b σ h x₀ n ω +
        (h : ℝ) * b (wienerEulerState b σ h x₀ n ω)) ^ 2 ∂wienerMeasure) +
      (h : ℝ) * ∫ ω, σ (wienerEulerState b σ h x₀ n ω) ^ 2 ∂wienerMeasure := by
  let Z := wienerEulerState b σ h x₀ n
  let A := fun ω ↦ Z ω + (h : ℝ) * b (Z ω)
  let N := fun ω ↦ σ (Z ω) *
    (ω (wienerEulerTime h (n + 1)) - ω (wienerEulerTime h n))
  have htime := wienerEulerTime_mono h (Nat.le_succ n)
  have hZm := wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
    h x₀ n
  have hZ := wienerEulerState_memLp hb hσ h x₀ n
  have hA : MemLp A 2 wienerMeasure :=
    hZ.add ((lipschitz_wiener_comp_memLp hb hZ).const_mul (h : ℝ))
  have hAm : Measurable[wienerFiltration (wienerEulerTime h n)] A :=
    hZm.add (measurable_const.mul (hb.continuous.measurable.comp hZm))
  have hN : MemLp N 2 wienerMeasure :=
    MathFin.ItoIsometryAdapted.memLp_adapted_mul_increment
      isFilteredPreBrownian_wienerMeasure htime
      (hσ.continuous.measurable.comp hZm) (lipschitz_wiener_comp_memLp hσ hZ)
  have hcross : (∫ ω, A ω * N ω ∂wienerMeasure) = 0 := by
    have hc := MathFin.ItoIsometryAdapted.integral_adapted_mul_increment
      isFilteredPreBrownian_wienerMeasure htime
      (φ := fun ω ↦ A ω * σ (Z ω))
      (hAm.mul (hσ.continuous.measurable.comp hZm))
    simpa only [A, N, Z, mul_assoc] using hc
  have hnoise : (∫ ω, N ω ^ 2 ∂wienerMeasure) =
      (h : ℝ) * ∫ ω, σ (Z ω) ^ 2 ∂wienerMeasure := by
    simp_rw [N, mul_pow]
    rw [MathFin.ItoIsometryAdapted.integral_adapted_sq_mul_increment_sq
      isFilteredPreBrownian_wienerMeasure htime (φ := fun ω ↦ σ (Z ω))
      (hσ.continuous.measurable.comp hZm)]
    rw [wienerEulerTime_succ, NNReal.coe_add]
    ring
  have hrec (ω : C(ℝ≥0, ℝ)) : wienerEulerState b σ h x₀ (n + 1) ω ^ 2 =
      (A ω ^ 2 + 2 * (A ω * N ω)) + N ω ^ 2 := by
    dsimp [wienerEulerState, A, N, Z]
    ring
  simp_rw [hrec]
  have hAN : Integrable (fun ω ↦ A ω * N ω) wienerMeasure := hA.integrable_mul hN
  calc
    _ = (∫ ω, A ω ^ 2 + 2 * (A ω * N ω) ∂wienerMeasure) +
        ∫ ω, N ω ^ 2 ∂wienerMeasure :=
      integral_add (hA.integrable_sq.add (hAN.const_mul 2)) hN.integrable_sq
    _ = ((∫ ω, A ω ^ 2 ∂wienerMeasure) + 2 *
        ∫ ω, A ω * N ω ∂wienerMeasure) + ∫ ω, N ω ^ 2 ∂wienerMeasure := by
      rw [integral_add hA.integrable_sq (hAN.const_mul 2), integral_const_mul]
    _ = _ := by rw [hcross, mul_zero, add_zero, hnoise]

/-- **Exact original-Wiener mean-square amplification of linear Euler states.**
The discrete stability calculation is classical. This differs from
[mathfin2026calculus] by applying its proved adapted increment identities to
the actual original-coordinate Euler recursion, deriving every state moment
from raw damping, noise, step size and deterministic initial data.
-/
@[main_result, cite mathfin2026calculus "ItoIsometryAdapted: adapted increment identities"
  (relation := adapted)]
theorem wienerEulerState_linear_second_moment (a c : ℝ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -a * x) (fun x ↦ c * x) h x₀ n ω ^ 2
      ∂wienerMeasure) = x₀ ^ 2 * ((1 - a * (h : ℝ)) ^ 2 + c ^ 2 * (h : ℝ)) ^ n := by
  have hmul (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ ↦ c * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  have hb := hmul (-a)
  have hσ := hmul c
  induction n with
  | zero => simp [wienerEulerState]
  | succ n hn =>
    rw [wienerEulerState_second_moment_succ hb hσ]
    have hdrift (x : ℝ) : (x + (h : ℝ) * (-a * x)) ^ 2 =
        (1 - a * (h : ℝ)) ^ 2 * x ^ 2 := by ring
    simp_rw [hdrift, mul_pow]
    rw [integral_const_mul, integral_const_mul, hn, pow_succ]
    ring

/-- A strictly contracting actual mean-square amplification gives decay of the
original Euler states, with no supplied moment recurrence or noise law. -/
theorem wienerEulerState_linear_second_moment_tendsto (a c : ℝ) (h : ℝ≥0) (x₀ : ℝ)
    (hq : (1 - a * (h : ℝ)) ^ 2 + c ^ 2 * (h : ℝ) < 1) :
    Tendsto (fun n ↦ ∫ ω, wienerEulerState (fun x ↦ -a * x) (fun x ↦ c * x)
      h x₀ n ω ^ 2 ∂wienerMeasure) atTop (nhds 0) := by
  simp_rw [wienerEulerState_linear_second_moment]
  have hq₀ : 0 ≤ (1 - a * (h : ℝ)) ^ 2 + c ^ 2 * (h : ℝ) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h.coe_nonneg)
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq))

/-- At a positive step size the exact linear Euler mean-square contraction
condition is `a² h + c² < 2a`, including zero and negative damping parameters. -/
theorem wienerEulerState_linear_factor_lt_one_iff (a c : ℝ) {h : ℝ≥0} (hh : 0 < h) :
    (1 - a * (h : ℝ)) ^ 2 + c ^ 2 * (h : ℝ) < 1 ↔
      a ^ 2 * (h : ℝ) + c ^ 2 < 2 * a := by
  have hh' : (0 : ℝ) < h := hh
  calc
    _ ↔ (h : ℝ) * (a ^ 2 * (h : ℝ) + c ^ 2) < (h : ℝ) * (2 * a) := by
      constructor <;> intro hq <;> nlinarith only [hq]
    _ ↔ _ := by constructor <;> intro hq <;> nlinarith only [hq, hh']

end OptimizationDynamics
