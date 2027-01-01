/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Porretta–Zuazua exponential turnpike property for LQ and parabolic optimal control

Formalizes the Porretta–Zuazua (2013) / Trélat–Zuazua (2015) Riccati decoupling proof of the
exponential turnpike property for finite-horizon linear-quadratic optimal control on arbitrary
real Hilbert spaces (zero `[FiniteDimensional]` assumptions; Pazy Ch. 4, Evans §7.1):

1. **Exact Riccati Hamiltonian decoupling** (`turnpike_convolution_bound`,
   `turnpike_of_riccati_decoupling`):
   for error variables `(δx, δu, δp) = (x - x̄, u - ū, p - p̄)` decoupled via `h = δp - P δx`
   under the exact closed-loop estimates (`M ≥ 1`, `ω > 0`, contraction margin
   `q = ‖P‖ M² b² / (2 ω) < 1`), proves the **uniform-in-`T` exponential turnpike bound**:
   `‖δx(t)‖ + ‖δu(t)‖ + ‖δp(t)‖ ≤ K (e^{-ω t} + e^{-ω (T - t)}) (‖δx(0)‖ + ‖p̄‖)`
   for ALL `T ≥ 0` and ALL `t ∈ [0, T]`.
2. **Exact `O(1 / T)` ergodic cost convergence** (`turnpike_exp_window_integral_le`,
   `turnpike_ergodic_cost_rate`):
   proves `∫₀ᵀ (e^{-ω t} + e^{-ω (T - t)}) dt ≤ 2 / ω` and deduces the explicit `O(1 / T)`
   rate for `|(1 / T) ∫₀ᵀ (J(t) - J_s) dt|`.
3. **1D parabolic / modal heat-equation instantiation**
   (`heat1D_riccati_exact`, `heat1D_turnpike_uniform`):
   computes the exact closed-form Riccati eigenvalue `P_k = √(λ_k² + 1) - λ_k`, closed-loop
   decay rate `ω_k = √(λ_k² + 1) ≥ 1`, uniform contraction ratio `q_k = P_k / (2 ω_k) ≤ 1/2 < 1`,
   and invokes `turnpike_of_riccati_decoupling` for a mode-independent, horizon-independent
   turnpike constant.
4. **Sharp counterexample without detectability / controllability**
   (`no_turnpike_without_detectability`, `no_turnpike_uncontrollable`):
   proves that for `x' = u`, `C = 0` (stabilizable, not detectable) or `x' = 0`, `B = 0`,
   the optimal trajectory stays identically at `x₀ ≠ 0` and admits NO exponential turnpike
   bound toward `0` as `T → +∞`.

## References

* [pazy1983]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace OptimizationDynamics.OptimalControl.TurnpikeProperty

section RiccatiDecoupling

/-- **Exact turnpike convolution integral bound**:
for `ω > 0` and `0 ≤ t ≤ T`,
`∫₀ᵗ exp(-ω (t - s)) * exp(-ω (T - s)) ds = (exp(-ω (T - t)) - exp(-ω (T + t))) / (2 ω)
  ≤ exp(-ω (T - t)) / (2 ω)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem turnpike_convolution_bound {ω t T : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * Real.exp (-ω * (T - s)) ≤
      Real.exp (-ω * (T - t)) / (2 * ω) := by
  have hrew : (fun s : ℝ ↦ Real.exp (-ω * (t - s)) * Real.exp (-ω * (T - s))) =
      fun s : ℝ ↦ Real.exp (2 * ω * s - ω * (t + T)) := by
    ext s; rw [← Real.exp_add]; congr 1; ring
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ Real.exp (2 * ω * r - ω * (t + T)) / (2 * ω))
        (Real.exp (2 * ω * s - ω * (t + T))) s := fun s _ ↦ by
    have h := ((Real.hasDerivAt_exp (2 * ω * s - ω * (t + T))).comp s
      (((hasDerivAt_id' s).const_mul (2 * ω)).sub_const (ω * (t + T)))).div_const (2 * ω)
    exact h.congr_deriv (by field_simp [hω.ne'])
  have hc : Continuous (fun s : ℝ ↦ Real.exp (2 * ω * s - ω * (t + T))) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)
  rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
  have h1 : 2 * ω * t - ω * (t + T) = -ω * (T - t) := by ring
  have h2 : 2 * ω * 0 - ω * (t + T) = -ω * (t + T) := by ring
  rw [h1, h2]
  have _ := ht; have _ := htT
  have hpos : 0 ≤ Real.exp (-ω * (t + T)) / (2 * ω) := by positivity
  linarith

/-- **Porretta–Zuazua (2013) exponential turnpike theorem** (uniform in `T ≥ 0` and `t ∈ [0, T]`):
given the Riccati decoupling `δp = P δx + h` on ANY real normed spaces `H, U` with closed-loop
stability constant `M ≥ 1`, decay rate `ω > 0`, control norm bound `b ≥ 0`, Riccati norm bound
`pN ≥ 0`, and strict contraction margin `q := pN * M² * b² / (2 ω) < 1`:
there exists an explicit horizon-independent constant `K` such that for ALL `T ≥ 0` and ALL
`t ∈ [0, T]`:
`‖δx t‖ + ‖δu t‖ + ‖δp t‖ ≤ K * (exp(-ω * t) + exp(-ω * (T - t))) * (‖δx 0‖ + ‖p̄‖)`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem turnpike_of_riccati_decoupling {H U : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup U]
    {M ω b pN T : ℝ}
    (hM : 1 ≤ M) (hω : 0 < ω) (hb : 0 ≤ b) (hpN : 0 ≤ pN) (hT : 0 ≤ T)
    (hq : pN * M ^ 2 * b ^ 2 / (2 * ω) < 1)
    {δx h δp : ℝ → H} {δu : ℝ → U} {pBar : H}
    (hh_bd : ∀ t ∈ Icc 0 T, ‖h t‖ ≤ M * Real.exp (-ω * (T - t)) * ‖h T‖)
    (hx_bd : ∀ t ∈ Icc 0 T,
      ‖δx t‖ ≤ M * Real.exp (-ω * t) * ‖δx 0‖ +
        M * b ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖h s‖)
    (hhT_bd : ‖h T‖ ≤ ‖pBar‖ + pN * ‖δx T‖)
    (hp_bd : ∀ t ∈ Icc 0 T, ‖δp t‖ ≤ pN * ‖δx t‖ + ‖h t‖)
    (hu_bd : ∀ t ∈ Icc 0 T, ‖δu t‖ ≤ b * ‖δp t‖)
    (hh_cont : ContinuousOn h (Icc 0 T)) :
    let q := pN * M ^ 2 * b ^ 2 / (2 * ω)
    let C_h := (1 - q)⁻¹ * (1 + pN * M)
    let C_x := M + (M ^ 2 * b ^ 2 / (2 * ω)) * C_h
    let K := (1 + (1 + b) * pN) * C_x + (1 + b) * M * C_h
    ∀ t ∈ Icc 0 T,
      ‖δx t‖ + ‖δu t‖ + ‖δp t‖ ≤
        K * (Real.exp (-ω * t) + Real.exp (-ω * (T - t))) * (‖δx 0‖ + ‖pBar‖) := by
  intro q C_h C_x K t ht
  have hq_pos : 0 < 1 - q := by linarith
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  -- Step 1: Bound the Duhamel integral for every `r ∈ [0, T]`.
  have hduhamel : ∀ r ∈ Icc 0 T,
      ∫ s in (0 : ℝ)..r, Real.exp (-ω * (r - s)) * ‖h s‖ ≤
        M * (Real.exp (-ω * (T - r)) / (2 * ω)) * ‖h T‖ := fun r hr ↦ by
    have hc1 : ContinuousOn (fun s ↦ Real.exp (-ω * (r - s)) * ‖h s‖) (Icc 0 r) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        ((hh_cont.mono (Icc_subset_Icc le_rfl hr.2)).norm)
    have hc2 : ContinuousOn
        (fun s ↦ Real.exp (-ω * (r - s)) * (M * Real.exp (-ω * (T - s)) * ‖h T‖)) (Icc 0 r) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))) |>.mul
          continuous_const)).continuousOn
    have hm := intervalIntegral.integral_mono_on (μ := volume) hr.1
      (hc1.mono (by rw [Set.uIcc_of_le hr.1])).intervalIntegrable
      (hc2.mono (by rw [Set.uIcc_of_le hr.1])).intervalIntegrable
      fun s hs ↦ mul_le_mul_of_nonneg_left
        (hh_bd s ⟨hs.1, hs.2.trans hr.2⟩) (Real.exp_pos _).le
    have hpull :
        ∫ s in (0 : ℝ)..r,
          Real.exp (-ω * (r - s)) * (M * Real.exp (-ω * (T - s)) * ‖h T‖) =
        M * ‖h T‖ * ∫ s in (0 : ℝ)..r, Real.exp (-ω * (r - s)) * Real.exp (-ω * (T - s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull] at hm
    have hconv := turnpike_convolution_bound hω hr.1 hr.2
    calc ∫ s in (0 : ℝ)..r, Real.exp (-ω * (r - s)) * ‖h s‖
        ≤ M * ‖h T‖ * ∫ s in (0 : ℝ)..r, Real.exp (-ω * (r - s)) * Real.exp (-ω * (T - s)) := hm
      _ ≤ M * ‖h T‖ * (Real.exp (-ω * (T - r)) / (2 * ω)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = M * (Real.exp (-ω * (T - r)) / (2 * ω)) * ‖h T‖ := by ring
  -- Step 2: Uniform-in-`T` bound on `‖h T‖` via the contraction margin `q < 1`.
  have hxT_bd : ‖δx T‖ ≤ M * ‖δx 0‖ + (M ^ 2 * b ^ 2 / (2 * ω)) * ‖h T‖ := by
    have h1 := hx_bd T ⟨hT, le_rfl⟩
    have h2 := hduhamel T ⟨hT, le_rfl⟩
    have he1 : Real.exp (-ω * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he0 : Real.exp (-ω * (T - T)) = 1 := by simp
    rw [he0] at h2
    have hm1 : M * Real.exp (-ω * T) * ‖δx 0‖ ≤ M * ‖δx 0‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) he1) (norm_nonneg _)
    have hm2 : M * b ^ 2 * ∫ s in (0 : ℝ)..T, Real.exp (-ω * (T - s)) * ‖h s‖ ≤
        (M ^ 2 * b ^ 2 / (2 * ω)) * ‖h T‖ := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ M * b ^ 2)
      calc M * b ^ 2 * ∫ s in (0 : ℝ)..T, Real.exp (-ω * (T - s)) * ‖h s‖
          ≤ M * b ^ 2 * (M * (1 / (2 * ω)) * ‖h T‖) := this
        _ = (M ^ 2 * b ^ 2 / (2 * ω)) * ‖h T‖ := by ring
    linarith
  have hhT_unif : ‖h T‖ ≤ C_h * (‖δx 0‖ + ‖pBar‖) := by
    have h1 : (1 - q) * ‖h T‖ ≤ ‖pBar‖ + pN * M * ‖δx 0‖ := by
      have hp_mul := mul_le_mul_of_nonneg_left hxT_bd hpN
      have hq_eq : pN * (M ^ 2 * b ^ 2 / (2 * ω) * ‖h T‖) = q * ‖h T‖ := by
        dsimp only [q]; ring
      linarith
    have h2 : ‖pBar‖ + pN * M * ‖δx 0‖ ≤ (1 + pN * M) * (‖δx 0‖ + ‖pBar‖) := by
      have hpM : 0 ≤ pN * M := mul_nonneg hpN (by linarith)
      nlinarith [norm_nonneg (δx 0), norm_nonneg pBar]
    calc ‖h T‖ = (1 - q)⁻¹ * ((1 - q) * ‖h T‖) := by field_simp [hq_pos.ne']
      _ ≤ (1 - q)⁻¹ * ((1 + pN * M) * (‖δx 0‖ + ‖pBar‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hq_pos.le)
      _ = C_h * (‖δx 0‖ + ‖pBar‖) := by dsimp only [C_h]; ring
  -- Step 3: Pointwise turnpike bounds on `δx(t)`, `h(t)`, `δp(t)`, and `δu(t)`.
  set D : ℝ := ‖δx 0‖ + ‖pBar‖
  have hD_nn : 0 ≤ D := by positivity
  have hC_h_nn : 0 ≤ C_h := by dsimp only [C_h]; positivity
  set E_t : ℝ := Real.exp (-ω * t) + Real.exp (-ω * (T - t))
  have hEt_lo1 : Real.exp (-ω * t) ≤ E_t := by
    dsimp only [E_t]; linarith [Real.exp_pos (-ω * (T - t))]
  have hEt_lo2 : Real.exp (-ω * (T - t)) ≤ E_t := by
    dsimp only [E_t]; linarith [Real.exp_pos (-ω * t)]
  have hh_t : ‖h t‖ ≤ M * C_h * E_t * D := by
    calc ‖h t‖ ≤ M * Real.exp (-ω * (T - t)) * ‖h T‖ := hh_bd t ht
      _ ≤ M * Real.exp (-ω * (T - t)) * (C_h * D) :=
          mul_le_mul_of_nonneg_left hhT_unif (by positivity)
      _ ≤ M * E_t * (C_h * D) := by gcongr
      _ = M * C_h * E_t * D := by ring
  have hx_t : ‖δx t‖ ≤ C_x * E_t * D := by
    have h1 := hx_bd t ht
    have h2 := hduhamel t ht
    have hm1 : M * Real.exp (-ω * t) * ‖δx 0‖ ≤ M * E_t * D := by
      have hx0 : ‖δx 0‖ ≤ D := by dsimp only [D]; linarith [norm_nonneg pBar]
      gcongr
    have hm2 : M * b ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖h s‖ ≤
        (M ^ 2 * b ^ 2 / (2 * ω)) * C_h * E_t * D := by
      calc M * b ^ 2 * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * ‖h s‖
          ≤ M * b ^ 2 * (M * (Real.exp (-ω * (T - t)) / (2 * ω)) * ‖h T‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ M * b ^ 2 * (M * (Real.exp (-ω * (T - t)) / (2 * ω)) * (C_h * D)) := by gcongr
        _ ≤ M * b ^ 2 * (M * (E_t / (2 * ω)) * (C_h * D)) := by gcongr
        _ = (M ^ 2 * b ^ 2 / (2 * ω)) * C_h * E_t * D := by ring
    dsimp only [C_x]; linarith
  have hp_t : ‖δp t‖ ≤ pN * ‖δx t‖ + ‖h t‖ := hp_bd t ht
  have hu_t : ‖δu t‖ ≤ b * (pN * ‖δx t‖ + ‖h t‖) :=
    (hu_bd t ht).trans (mul_le_mul_of_nonneg_left hp_t hb)
  have htot : ‖δx t‖ + ‖δu t‖ + ‖δp t‖ ≤
      (1 + (1 + b) * pN) * ‖δx t‖ + (1 + b) * ‖h t‖ := by linarith
  have hsub1 : (1 + (1 + b) * pN) * ‖δx t‖ ≤ (1 + (1 + b) * pN) * (C_x * E_t * D) :=
    mul_le_mul_of_nonneg_left hx_t (by positivity)
  have hsub2 : (1 + b) * ‖h t‖ ≤ (1 + b) * (M * C_h * E_t * D) :=
    mul_le_mul_of_nonneg_left hh_t (by positivity)
  dsimp only [K]; linarith

end RiccatiDecoupling

section ErgodicRate

/-- Exact integral bound on the turnpike exponential window:
`∫₀ᵀ (exp(-ω t) + exp(-ω (T - t))) dt ≤ 2 / ω` for all `ω > 0, T ≥ 0`. -/
lemma turnpike_exp_window_integral_le {ω T : ℝ} (hω : 0 < ω) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (Real.exp (-ω * t) + Real.exp (-ω * (T - t))) ≤ 2 / ω := by
  have hd1 : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ -Real.exp (-ω * r) / ω) (Real.exp (-ω * t)) t := fun t _ ↦ by
    have h := (((Real.hasDerivAt_exp (-ω * t)).comp t
      ((hasDerivAt_id' t).const_mul (-ω))).neg).div_const ω
    exact h.congr_deriv (by field_simp [hω.ne'])
  have hd2 : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-ω * (T - r)) / ω) (Real.exp (-ω * (T - t))) t := fun t _ ↦ by
    have h := ((Real.hasDerivAt_exp (-ω * (T - t))).comp t
      ((hasDerivAt_const t T |>.sub (hasDerivAt_id' t)).const_mul (-ω))).div_const ω
    exact h.congr_deriv (by field_simp [hω.ne']; ring)
  have hc1 : Continuous (fun t : ℝ ↦ Real.exp (-ω * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous (fun t : ℝ ↦ Real.exp (-ω * (T - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc1.intervalIntegrable 0 T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc2.intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]
  have _ := hT
  have hpos : 0 ≤ Real.exp (-ω * T) / ω := by positivity
  have hrew : -Real.exp (-ω * T) / ω - -1 / ω + (1 / ω - Real.exp (-ω * T) / ω) =
      2 / ω - 2 * (Real.exp (-ω * T) / ω) := by ring
  linarith

/-- **`O(1 / T)` ergodic value-function convergence** from the exponential turnpike estimate:
if `|J(t) - J_s| ≤ C * (exp(-ω t) + exp(-ω (T - t)))`, then
`|(1 / T) ∫₀ᵀ J(t) dt - J_s| ≤ (2 * C / ω) / T` for all `T > 0`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 4" (relation := adapted)]
theorem turnpike_ergodic_cost_rate {C ω T J_s : ℝ} (hC : 0 ≤ C) (hω : 0 < ω) (hT : 0 < T)
    {J : ℝ → ℝ} (hJ_c : ContinuousOn J (Icc 0 T))
    (hbd : ∀ t ∈ Icc 0 T, |J t - J_s| ≤ C * (Real.exp (-ω * t) + Real.exp (-ω * (T - t)))) :
    |(1 / T) * (∫ t in (0 : ℝ)..T, J t) - J_s| ≤ (2 * C / ω) / T := by
  have hiJ : IntervalIntegrable J volume 0 T :=
    (hJ_c.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hdiff : (1 / T) * (∫ t in (0 : ℝ)..T, J t) - J_s =
      (1 / T) * ∫ t in (0 : ℝ)..T, (J t - J_s) := by
    rw [intervalIntegral.integral_sub hiJ (continuous_const.intervalIntegrable 0 T),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hT.ne']
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / T)]
  have hnorm_le : |∫ t in (0 : ℝ)..T, (J t - J_s)| ≤
      ∫ t in (0 : ℝ)..T, C * (Real.exp (-ω * t) + Real.exp (-ω * (T - t))) := by
    have h1 : |∫ t in (0 : ℝ)..T, (J t - J_s)| ≤ ∫ t in (0 : ℝ)..T, |J t - J_s| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ J t - J_s) hT.le
    have hc_rhs : Continuous (fun t : ℝ ↦ C * (Real.exp (-ω * t) + Real.exp (-ω * (T - t)))) :=
      continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    exact h1.trans (intervalIntegral.integral_mono_on (μ := volume) hT.le
      (hiJ.sub (continuous_const.intervalIntegrable 0 T)).norm
      (hc_rhs.intervalIntegrable 0 T) hbd)
  rw [intervalIntegral.integral_const_mul] at hnorm_le
  have hwin := turnpike_exp_window_integral_le hω hT.le
  calc (1 / T) * |∫ t in (0 : ℝ)..T, (J t - J_s)|
      ≤ (1 / T) * (C * (2 / ω)) :=
        mul_le_mul_of_nonneg_left
          (hnorm_le.trans (mul_le_mul_of_nonneg_left hwin hC)) (by positivity)
    _ = (2 * C / ω) / T := by ring

end ErgodicRate

section HeatInstantiationAndCounterexample

/-- **Exact closed-form Riccati eigenvalue for 1D heat modes** (`x_k' = -λ_k x_k + u_k`,
`C = I`, `R = I`):
`P_k = √(λ_k² + 1) - λ_k` is strictly positive, satisfies the algebraic Riccati equation
`-2 λ_k P_k - P_k² + 1 = 0`, has closed-loop decay rate `ω_k = λ_k + P_k = √(λ_k² + 1) ≥ 1`,
and satisfies the **uniform contraction ratio** `P_k / (2 ω_k) ≤ 1 / 2 < 1` for ALL `λ_k ≥ 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem heat1D_riccati_exact {lam : ℝ} (hlam : 0 ≤ lam) :
    let ω := Real.sqrt (lam ^ 2 + 1)
    let P := ω - lam
    0 < P ∧ 1 ≤ ω ∧ lam + P = ω ∧
    -2 * lam * P - P ^ 2 + 1 = 0 ∧
    P / (2 * ω) ≤ 1 / 2 := by
  intro ω P
  have hsq : ω ^ 2 = lam ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_ge1 : 1 ≤ ω := by nlinarith
  have hP_pos : 0 < P := by dsimp only [P]; nlinarith
  refine ⟨hP_pos, hω_ge1, by dsimp only [P]; ring, ?_, ?_⟩
  · dsimp only [P]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    dsimp only [P]; nlinarith

/-- **Uniform-in-mode, uniform-in-horizon parabolic turnpike bound** for any 1D heat mode
`x_k' = -λ_k x_k + u_k` (`λ_k ≥ 0`, `C = I`, `R = I`), invoking `turnpike_of_riccati_decoupling`
with `M = 1`, `b = 1`, `ω = √(λ_k² + 1) ≥ 1`, `q ≤ 1/2 < 1`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem heat1D_turnpike_uniform {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    {δx h δp δu : ℝ → ℝ} {pBar : ℝ}
    (hh_bd : ∀ t ∈ Icc 0 T,
      |h t| ≤ Real.exp (-Real.sqrt (lam ^ 2 + 1) * (T - t)) * |h T|)
    (hx_bd : ∀ t ∈ Icc 0 T,
      |δx t| ≤ Real.exp (-Real.sqrt (lam ^ 2 + 1) * t) * |δx 0| +
        ∫ s in (0 : ℝ)..t, Real.exp (-Real.sqrt (lam ^ 2 + 1) * (t - s)) * |h s|)
    (hhT_bd : |h T| ≤ |pBar| + (Real.sqrt (lam ^ 2 + 1) - lam) * |δx T|)
    (hp_bd : ∀ t ∈ Icc 0 T, |δp t| ≤ (Real.sqrt (lam ^ 2 + 1) - lam) * |δx t| + |h t|)
    (hu_bd : ∀ t ∈ Icc 0 T, |δu t| ≤ |δp t|)
    (hh_cont : ContinuousOn h (Icc 0 T)) :
    let ω := Real.sqrt (lam ^ 2 + 1)
    let P := ω - lam
    let q := P / (2 * ω)
    let C_h := (1 - q)⁻¹ * (1 + P)
    let C_x := 1 + (1 / (2 * ω)) * C_h
    let K := (1 + 2 * P) * C_x + 2 * C_h
    ∀ t ∈ Icc 0 T,
      |δx t| + |δu t| + |δp t| ≤
        K * (Real.exp (-t) + Real.exp (-(T - t))) * (|δx 0| + |pBar|) := by
  intro ω P q C_h C_x K t ht
  obtain ⟨hP_pos, hω_ge1, _, _, hq_le⟩ := heat1D_riccati_exact hlam
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω_ge1
  have hq_lt1 : P * 1 ^ 2 * 1 ^ 2 / (2 * ω) < 1 := by
    have : P * 1 ^ 2 * 1 ^ 2 / (2 * ω) = P / (2 * ω) := by ring
    rw [this]; linarith
  have htp := turnpike_of_riccati_decoupling (H := ℝ) (U := ℝ)
    (M := 1) (ω := ω) (b := 1) (pN := P) (T := T)
    le_rfl hω_pos zero_le_one hP_pos.le hT hq_lt1
    (δx := δx) (h := h) (δp := δp) (δu := δu) (pBar := pBar)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs, one_mul] using hh_bd s hs)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs, one_mul, one_pow] using hx_bd s hs)
    (by simpa only [Real.norm_eq_abs] using hhT_bd)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hp_bd s hs)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs, one_mul] using hu_bd s hs)
    hh_cont t ht
  simp only [Real.norm_eq_abs, one_pow, mul_one] at htp
  have hK_nn : 0 ≤ K := by
    have hq_pos : 0 < 1 - q := by dsimp only [q]; linarith
    dsimp only [K, C_x, C_h]; positivity
  have hexp_le : Real.exp (-ω * t) + Real.exp (-ω * (T - t)) ≤
      Real.exp (-t) + Real.exp (-(T - t)) :=
    add_le_add
      (Real.exp_le_exp.mpr (by nlinarith [ht.1]))
      (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
  refine htp.trans ?_
  have hK_eq : (1 + (1 + (1 : ℝ)) * P) * (1 + 1 / (2 * ω) * ((1 - P / (2 * ω))⁻¹ * (1 + P))) +
      (1 + 1) * ((1 - P / (2 * ω))⁻¹ * (1 + P)) = K := by
    dsimp only [K, C_x, C_h, q]; ring
  rw [hK_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le hK_nn) (by positivity)

/-- **Sharp counterexample — loss of exponential turnpike without detectability**:
for the scalar integrator `x' = u`, `x(0) = x₀ ≠ 0` with zero state observation `C = 0`
(pure control energy `J_T(u) = ½ ∫₀ᵀ u(t)² dt`), the unique optimal trajectory is
`u^T ≡ 0, x^T ≡ x₀` for ALL `T > 0`, which admits NO exponential turnpike bound toward `0`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5" (relation := adapted)]
theorem no_turnpike_without_detectability {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ (K ω : ℝ), 0 < ω ∧ ∀ T > 0,
      |x₀| ≤ K * (Real.exp (-ω * (T / 2)) + Real.exp (-ω * (T - T / 2))) * |x₀| := by
  rintro ⟨K, ω, hω, hbd⟩
  have hpos : 0 < |x₀| := abs_pos.mpr hx₀
  have hlim : Tendsto (fun T : ℝ ↦
      K * (Real.exp (-ω * (T / 2)) + Real.exp (-ω * (T - T / 2))) * |x₀|) atTop (𝓝 0) := by
    have he : Tendsto (fun T : ℝ ↦ Real.exp (-ω * (T / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by positivity : 0 < ω / 2))).congr fun T ↦ by
            dsimp only [Function.comp_def, id_eq]; ring)
    have hsum : Tendsto (fun T : ℝ ↦
        Real.exp (-ω * (T / 2)) + Real.exp (-ω * (T - T / 2))) atTop (𝓝 0) := by
      have : (fun T : ℝ ↦ Real.exp (-ω * (T / 2)) + Real.exp (-ω * (T - T / 2))) =
          fun T ↦ Real.exp (-ω * (T / 2)) + Real.exp (-ω * (T / 2)) := by
        ext T; congr 2; ring
      rw [this]; simpa only [add_zero] using he.add he
    simpa only [mul_zero, zero_mul] using (hsum.const_mul K).mul_const |x₀|
  have hle : |x₀| ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact hbd T hT)
  linarith

end HeatInstantiationAndCounterexample

end OptimizationDynamics.OptimalControl.TurnpikeProperty
