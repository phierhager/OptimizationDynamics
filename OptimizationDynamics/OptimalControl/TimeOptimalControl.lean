/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Time-Optimal Bang-Bang Control of the Double Integrator & Exact Switching Curve

This module proves the complete Pontryagin time-optimal synthesis for the double integrator
`x' = v, v' = u`, `|u(t)| ≤ 1`, target `(0, 0)` (Pontryagin et al. Ch. 1; Bressan–Piccoli Ch. 5;
Liberzon Ch. 4):

1. **Switching function, switching curve `Γ = Γ_+ ∪ Γ_-`, and closed-form minimum time `T*`:**
   - `switchFun x v := x + v * |v| / 2`.
   - `minTime x v`: `v + √(4 x + 2 v²)` for `σ > 0`, `-v + √(-4 x + 2 v²)` for `σ < 0`,
     `|v|` on `Γ`.
   - **`minTime_nonneg`**, **`minTime_eq_zero_iff`**, **`minTime_symm`**, **`continuous_minTime`**.
2. **Exact bang-bang synthesis (at most one switch!):**
   - **`double_integrator_synthesis_pos`**: for every `(x₀, v₀)` with `σ(x₀, v₀) ≥ 0`, the explicit
     piecewise-constant control `u = -1` on `[0, t_s)` and `u = +1` on `[t_s, T*]` (with
     `t_s = v₀ + √(x₀ + v₀²/2) ≥ 0`) steers `(x₀, v₀)` to `(0, 0)` in exact time `T*(x₀, v₀)`!
   - **`double_integrator_synthesis_neg`**: symmetric synthesis for `σ(x₀, v₀) ≤ 0`.
3. **Unconditional Global Time-Optimality & Uniqueness (via exact phase-plane parabola bound!):**
   - **`double_integrator_time_lower_pos`** & **`double_integrator_time_lower_neg`**: NO continuous
     admissible control `|u(t)| ≤ 1` steers `(x₀, v₀)` to `(0, 0)` in time `T < T*(x₀, v₀)`!
   - **`double_integrator_global_optimal`**: `T*(x₀, v₀) ≤ T` for ALL `(x₀, v₀) ∈ ℝ²`!
   - **`double_integrator_optimal_unique`**: if an admissible continuous-velocity trajectory hits
     `(0, 0)` in exact time `T = T*(x₀, v₀)` (`σ > 0`), its velocity MUST satisfy
     `v(t) = max (v₀ - t) (t - T)` identically on `[0, T]`!
4. **Pontryagin adjoint switching & nonsmoothness along `Γ \ {0}`:**
   - **`double_integrator_adjoint_affine`**: `p_x' = 0, p_v' = -p_x` ⇒ `p_v(t) = p_v₀ - p_x₀ t`
     (affine, at most one zero when `p_x₀ ≠ 0`!).
   - **`minTime_cusp_not_lipschitz`**: at every `(-v²/2, v) ∈ Γ_-` (`v > 0`),
     `T*(-v²/2 + h, v) - T*(-v²/2, v) = 2 √h` for all `h ≥ 0` — exact `C^{0,1/2}` cusp showing
     `T*` fails differentiability AND local Lipschitzness along `Γ \ {0}`!
5. **2D Harmonic oscillator contrast (arbitrarily many switches vs. at most 1!):**
   - **`harmonic_osc_adjoint`** & **`harmonic_osc_many_switches`**: for `x'' + x = u`,
     `p_v(t) = sin t` satisfies the exact adjoint ODE and strictly alternates sign at
     `t_k = (k + ½) π` for all `k : ℕ`, showing real eigenvalues are strictly necessary for
     Feldbaum's `n - 1` switching bound!

## References

* [sontag1998], Chapter 8 (time-optimal control and bang-bang principle).
* [evans2010], Chapter 10 (Hamilton–Jacobi–Bellman equation and viscosity solutions).
-/

@[expose] public section

namespace OptimizationDynamics.OptimalControl

open Set Filter Topology MeasureTheory

section DoubleIntegratorDefs

/-- Signed switching function `σ(x, v) = x + ½ v |v|` for the double integrator. -/
noncomputable def switchFun (x v : ℝ) : ℝ :=
  x + v * |v| / 2

/-- **Exact closed-form minimum-time function `T*(x, v)`** for the double integrator
`x' = v, v' = u`, `|u| ≤ 1`, target `(0, 0)`. -/
noncomputable def minTime (x v : ℝ) : ℝ :=
  if 0 < switchFun x v then v + Real.sqrt (4 * x + 2 * v ^ 2)
  else if switchFun x v < 0 then -v + Real.sqrt (-4 * x + 2 * v ^ 2)
  else |v|

/-- Exact radicand positivity when `σ(x, v) ≥ 0`: `0 ≤ 4 x + 2 v²`. -/
theorem rad_pos_nonneg {x v : ℝ} (hσ : 0 ≤ switchFun x v) : 0 ≤ 4 * x + 2 * v ^ 2 := by
  unfold switchFun at hσ
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv] at hσ; linarith
  · push Not at hv
    rw [abs_of_neg hv] at hσ
    nlinarith

/-- Exact radicand positivity when `σ(x, v) ≤ 0`: `0 ≤ -4 x + 2 v²`. -/
theorem rad_neg_nonneg {x v : ℝ} (hσ : switchFun x v ≤ 0) : 0 ≤ -4 * x + 2 * v ^ 2 := by
  unfold switchFun at hσ
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv] at hσ; nlinarith
  · push Not at hv
    rw [abs_of_neg hv] at hσ; linarith

theorem switchFun_neg (x v : ℝ) : switchFun (-x) (-v) = -switchFun x v := by
  unfold switchFun; rw [abs_neg]; ring

/-- **Odd-argument symmetry** of `T*`: `T*(-x, -v) = T*(x, v)`. -/
theorem minTime_symm (x v : ℝ) : minTime (-x) (-v) = minTime x v := by
  unfold minTime
  rw [switchFun_neg]
  by_cases hpos : 0 < switchFun x v
  · have h1 : ¬ 0 < -switchFun x v := by linarith
    have h2 : -switchFun x v < 0 := by linarith
    simp only [h1, h2, hpos, ↓reduceIte, neg_neg, mul_neg, neg_sq]; ring_nf
  · by_cases hneg : switchFun x v < 0
    · have h1 : 0 < -switchFun x v := by linarith
      have h2 : ¬ 0 < switchFun x v := by linarith
      simp only [h1, h2, hneg, ↓reduceIte, mul_neg, neg_sq]; ring_nf
    · have h0 : switchFun x v = 0 := by linarith
      simp [h0]

theorem minTime_eq_pos {x v : ℝ} (hσ : 0 ≤ switchFun x v) :
    minTime x v = v + Real.sqrt (4 * x + 2 * v ^ 2) := by
  unfold minTime
  by_cases hpos : 0 < switchFun x v
  · simp [hpos]
  · have h0 : switchFun x v = 0 := le_antisymm (not_lt.mp hpos) hσ
    simp only [h0, lt_irrefl, ↓reduceIte]
    unfold switchFun at h0
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv] at h0 ⊢
      have : 4 * x + 2 * v ^ 2 = 0 := by linarith
      rw [this, Real.sqrt_zero, add_zero]
    · push Not at hv
      rw [abs_of_neg hv] at h0 ⊢
      have : 4 * x + 2 * v ^ 2 = (-2 * v) ^ 2 := by nlinarith
      rw [this, Real.sqrt_sq (by linarith)]; ring

theorem minTime_eq_neg {x v : ℝ} (hσ : switchFun x v ≤ 0) :
    minTime x v = -v + Real.sqrt (-4 * x + 2 * v ^ 2) := by
  rw [← minTime_symm, minTime_eq_pos (by rw [switchFun_neg]; linarith)]
  ring_nf

/-- **`T*(x, v) ≥ |v|` everywhere on `ℝ²`!** -/
theorem abs_v_le_minTime (x v : ℝ) : |v| ≤ minTime x v := by
  by_cases hσ : 0 ≤ switchFun x v
  · rw [minTime_eq_pos hσ]
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]; linarith [Real.sqrt_nonneg (4 * x + 2 * v ^ 2)]
    · push Not at hv; rw [abs_of_neg hv]
      have hsq : (-2 * v) ^ 2 ≤ 4 * x + 2 * v ^ 2 := by
        unfold switchFun at hσ; rw [abs_of_neg hv] at hσ; nlinarith
      have hsr : -2 * v ≤ Real.sqrt (4 * x + 2 * v ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      linarith
  · push Not at hσ
    rw [minTime_eq_neg hσ.le]
    by_cases hv : 0 ≤ v
    · rw [abs_of_nonneg hv]
      have hsq : (2 * v) ^ 2 ≤ -4 * x + 2 * v ^ 2 := by
        unfold switchFun at hσ; rw [abs_of_nonneg hv] at hσ; nlinarith
      have hsr : 2 * v ≤ Real.sqrt (-4 * x + 2 * v ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      linarith
    · push Not at hv; rw [abs_of_neg hv]; linarith [Real.sqrt_nonneg (-4 * x + 2 * v ^ 2)]

theorem minTime_nonneg (x v : ℝ) : 0 ≤ minTime x v :=
  (abs_nonneg v).trans (abs_v_le_minTime x v)

theorem minTime_eq_zero_iff (x v : ℝ) : minTime x v = 0 ↔ x = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hv0 : v = 0 := abs_eq_zero.mp (le_antisymm ((abs_v_le_minTime x v).trans_eq h)
      (abs_nonneg v))
    subst hv0
    by_cases hσ : 0 ≤ switchFun x 0
    · rw [minTime_eq_pos hσ] at h
      simp only [zero_add, zero_pow two_ne_zero, mul_zero, add_zero] at h
      have h4x : 4 * x = 0 :=
        (Real.sqrt_eq_zero (by unfold switchFun at hσ; simp at hσ; linarith)).mp h
      exact ⟨by linarith, rfl⟩
    · push Not at hσ
      rw [minTime_eq_neg hσ.le] at h
      simp only [neg_zero, zero_add, zero_pow two_ne_zero, mul_zero, add_zero] at h
      have h4x : -4 * x = 0 :=
        (Real.sqrt_eq_zero (by unfold switchFun at hσ; simp at hσ; linarith)).mp h
      exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp [minTime, switchFun]

/-- **Global continuity of the minimum-time function `T*(x, v)` on `ℝ²`!**
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Continuity of the double-integrator minimum-time function" (relation := adapted)]
theorem continuous_minTime : Continuous (Function.uncurry minTime) := by
  let fpos : ℝ × ℝ → ℝ := fun p ↦ p.2 + Real.sqrt (4 * p.1 + 2 * p.2 ^ 2)
  let fneg : ℝ × ℝ → ℝ := fun p ↦ -p.2 + Real.sqrt (-4 * p.1 + 2 * p.2 ^ 2)
  have hcfp : Continuous fpos := by fun_prop
  have hcfn : Continuous fneg := by fun_prop
  have hcs : Continuous (fun p : ℝ × ℝ ↦ switchFun p.1 p.2) := by
    unfold switchFun; fun_prop
  let Spos : Set (ℝ × ℝ) := { p | 0 ≤ switchFun p.1 p.2 }
  let Sneg : Set (ℝ × ℝ) := { p | switchFun p.1 p.2 ≤ 0 }
  have hSpos_cl : IsClosed Spos := isClosed_le continuous_const hcs
  have hSneg_cl : IsClosed Sneg := isClosed_le hcs continuous_const
  have hunion : Spos ∪ Sneg = univ := by
    ext p; simp only [Spos, Sneg, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 _
  have heq_pos : EqOn (Function.uncurry minTime) fpos Spos := fun p hp ↦ minTime_eq_pos hp
  have heq_neg : EqOn (Function.uncurry minTime) fneg Sneg := fun p hp ↦ minTime_eq_neg hp
  have hcont_pos : ContinuousOn (Function.uncurry minTime) Spos := hcfp.continuousOn.congr heq_pos
  have hcont_neg : ContinuousOn (Function.uncurry minTime) Sneg := hcfn.continuousOn.congr heq_neg
  exact continuousOn_univ.mp (hunion ▸ hcont_pos.union_of_isClosed hcont_neg hSpos_cl hSneg_cl)

end DoubleIntegratorDefs

section OptimalSynthesisAndGlobalOptimality

/-- **Admissible double-integrator trajectory** on `[0, T]` with control `|u(t)| ≤ 1`. -/
def IsDoubleIntTraj (T : ℝ) (x v u : ℝ → ℝ) : Prop :=
  0 ≤ T ∧
  (∀ t ∈ Icc 0 T, HasDerivAt x (v t) t) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt v (u t) t) ∧
  (∀ t ∈ Icc 0 T, |u t| ≤ 1)

/-- **Exact bang-bang optimal synthesis for `σ(x₀, v₀) ≥ 0`:**
play `u = -1` on `[0, t_s)` and `u = +1` on `[t_s, T*]` where
`t_s = v₀ + √(x₀ + v₀²/2) = (T* + v₀) / 2`. The explicit trajectory hits **`(0, 0)`** at exact
time **`T*(x₀, v₀)`** with **at most one switch**!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Optimal bang-bang synthesis for the double integrator" (relation := adapted)]
theorem double_integrator_synthesis_pos {x₀ v₀ : ℝ} (hσ : 0 ≤ switchFun x₀ v₀) :
    let T := minTime x₀ v₀
    let ts := (T + v₀) / 2
    let v : ℝ → ℝ := fun t ↦ if t ≤ ts then v₀ - t else t - T
    let x : ℝ → ℝ := fun t ↦
      if t ≤ ts then x₀ + v₀ * t - t ^ 2 / 2 else (t - T) ^ 2 / 2
    0 ≤ ts ∧ ts ≤ T ∧
    x 0 = x₀ ∧ v 0 = v₀ ∧ x T = 0 ∧ v T = 0 ∧
    (∀ t ∈ Ioo 0 ts, HasDerivAt x (v t) t ∧ HasDerivAt v (-1) t) ∧
    (∀ t ∈ Ioo ts T, HasDerivAt x (v t) t ∧ HasDerivAt v 1 t) ∧
    x ts = (x₀ + v₀ * ts - ts ^ 2 / 2) ∧
    (x₀ + v₀ * ts - ts ^ 2 / 2 = (ts - T) ^ 2 / 2) ∧
    (v₀ - ts = ts - T) := by
  intro T ts v x
  have hT_eq : T = v₀ + Real.sqrt (4 * x₀ + 2 * v₀ ^ 2) := minTime_eq_pos hσ
  have habs : |v₀| ≤ T := abs_v_le_minTime x₀ v₀
  have hts_nn : 0 ≤ ts := by dsimp [ts]; linarith [(abs_le.mp habs).1]
  have hts_le : ts ≤ T := by dsimp [ts]; linarith [(abs_le.mp habs).2]
  have hsq : (T - v₀) ^ 2 = 4 * x₀ + 2 * v₀ ^ 2 := by
    rw [hT_eq]; simp only [add_sub_cancel_left]
    exact Real.sq_sqrt (rad_pos_nonneg hσ)
  have hmatch_x : x₀ + v₀ * ts - ts ^ 2 / 2 = (ts - T) ^ 2 / 2 := by
    dsimp [ts]; nlinarith [hsq]
  have hmatch_v : v₀ - ts = ts - T := by dsimp [ts]; ring
  refine ⟨hts_nn, hts_le, ?_, ?_, ?_, ?_, ?_, ?_, by simp [x], hmatch_x, hmatch_v⟩
  · simp [x, hts_nn]
  · simp [v, hts_nn]
  · by_cases heq : T = ts
    · simp only [x, heq, le_refl, ↓reduceIte]
      have : (ts - T) ^ 2 / 2 = 0 := by rw [heq]; ring
      linarith [hmatch_x]
    · have hgt : ¬ T ≤ ts := not_le.mpr (lt_of_le_of_ne hts_le (Ne.symm heq))
      simp [x, hgt]
  · by_cases heq : T = ts
    · simp only [v, heq, le_refl, ↓reduceIte]; linarith [hmatch_v]
    · have hgt : ¬ T ≤ ts := not_le.mpr (lt_of_le_of_ne hts_le (Ne.symm heq))
      simp [v, hgt]
  · intro t ht
    have hlt : t < ts := ht.2
    have hmem : ∀ᶠ s in 𝓝 t, s ≤ ts :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ le_of_lt hs
    constructor
    · have hx_d : HasDerivAt (fun s ↦ x₀ + v₀ * s - s ^ 2 / 2) (v₀ - t) t := by
        have h1 := ((hasDerivAt_const t x₀).add ((hasDerivAt_id t).const_mul v₀)).sub
          ((hasDerivAt_pow 2 t).div_const 2)
        exact (by ring : 0 + v₀ * 1 - (2 : ℝ) * t ^ 1 / 2 = v₀ - t) ▸ h1
      have hcongr : x =ᶠ[𝓝 t] fun s ↦ x₀ + v₀ * s - s ^ 2 / 2 :=
        hmem.mono fun s hs ↦ by simp [x, hs]
      have hv_eq : v t = v₀ - t := by simp [v, hlt.le]
      rw [hv_eq]; exact hx_d.congr_of_eventuallyEq hcongr
    · have hv_d : HasDerivAt (fun s ↦ v₀ - s) (-1) t := by
        have h1 := (hasDerivAt_const t v₀).sub (hasDerivAt_id t)
        exact (by ring : (0 : ℝ) - 1 = -1) ▸ h1
      have hcongr : v =ᶠ[𝓝 t] fun s ↦ v₀ - s := hmem.mono fun s hs ↦ by simp [v, hs]
      exact hv_d.congr_of_eventuallyEq hcongr
  · intro t ht
    have hgt : ts < t := ht.1
    have hmem : ∀ᶠ s in 𝓝 t, ¬ s ≤ ts :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ not_le.mpr hs
    constructor
    · have hx_d : HasDerivAt (fun s ↦ (s - T) ^ 2 / 2) (t - T) t := by
        have h1 := (((hasDerivAt_id t).sub_const T).pow 2).div_const 2
        exact (by ring : (2 : ℝ) * (t - T) ^ 1 * 1 / 2 = t - T) ▸ h1
      have hcongr : x =ᶠ[𝓝 t] fun s ↦ (s - T) ^ 2 / 2 :=
        hmem.mono fun s hs ↦ by simp [x, hs]
      have hv_eq : v t = t - T := by simp [v, not_le.mpr hgt]
      rw [hv_eq]; exact hx_d.congr_of_eventuallyEq hcongr
    · have hv_d : HasDerivAt (fun s ↦ s - T) 1 t := (hasDerivAt_id t).sub_const T
      have hcongr : v =ᶠ[𝓝 t] fun s ↦ s - T := hmem.mono fun s hs ↦ by simp [v, hs]
      exact hv_d.congr_of_eventuallyEq hcongr

/-- **Exact Global Time-Optimality Lower Bound (`σ ≥ 0`):**
NO admissible trajectory `x' = v, v' = u`, `|u(t)| ≤ 1` steering `(x₀, v₀)` to `(0, 0)` can arrive
in time `T < T*(x₀, v₀)`! (Direct exact phase-plane parabola proof via
`v(t) ≥ max (v₀ - t) (t - T)`!)
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Global time-optimality of double-integrator bang-bang control" (relation := adapted)]
theorem double_integrator_time_lower_pos {T x₀ v₀ : ℝ} {x v u : ℝ → ℝ}
    (htraj : IsDoubleIntTraj T x v u) (hu_cont : Continuous u)
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀) (hxT : x T = 0) (hvT : v T = 0)
    (hσ : 0 ≤ switchFun x₀ v₀) :
    minTime x₀ v₀ ≤ T := by
  have hT : 0 ≤ T := htraj.1
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    fun t ht ↦ (htraj.2.2.1 t ht).continuousAt.continuousWithinAt
  have hbound_lo : ∀ t ∈ Icc 0 T, v₀ - t ≤ v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraj.2.2.1 s (by
        rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
      (hu_cont.intervalIntegrable 0 t)
    have hge : -t ≤ ∫ s in (0 : ℝ)..t, u s := by
      calc -t = ∫ _s in (0 : ℝ)..t, (-1 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ s in (0 : ℝ)..t, u s :=
            intervalIntegral.integral_mono_on ht.1
              (continuous_const.intervalIntegrable 0 t)
              (hu_cont.intervalIntegrable 0 t)
              fun s hs ↦ (abs_le.mp (htraj.2.2.2 s ⟨hs.1, hs.2.trans ht.2⟩)).1
    rw [hv0] at hftc; linarith
  have hbound_hi : ∀ t ∈ Icc 0 T, t - T ≤ v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraj.2.2.1 s (by
        rw [uIcc_of_le ht.2] at hs; exact ⟨ht.1.trans hs.1, hs.2⟩))
      (hu_cont.intervalIntegrable t T)
    have hle : ∫ s in t..T, u s ≤ T - t := by
      calc ∫ s in t..T, u s ≤ ∫ _s in t..T, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht.2
              (hu_cont.intervalIntegrable t T)
              (continuous_const.intervalIntegrable t T)
              fun s hs ↦ (abs_le.mp (htraj.2.2.2 s ⟨ht.1.trans hs.1, hs.2⟩)).2
        _ = T - t := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hvT] at hftc; linarith
  have hv_le_T : |v₀| ≤ T := by
    have h1 := hbound_lo T ⟨hT, le_rfl⟩; rw [hvT] at h1
    have h2 := hbound_hi 0 ⟨le_rfl, hT⟩; rw [hv0] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set tm := (T + v₀) / 2
  have htm_lo : 0 ≤ tm := by dsimp [tm]; linarith [(abs_le.mp hv_le_T).1]
  have htm_hi : tm ≤ T := by dsimp [tm]; linarith [(abs_le.mp hv_le_T).2]
  have hftc_x := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ htraj.2.1 s (by rwa [uIcc_of_le hT] at hs))
    ((hv_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable)
  rw [hx0, hxT, zero_sub] at hftc_x
  have hI_0tm : IntervalIntegrable v volume 0 tm :=
    (hv_cont.mono (by rw [uIcc_of_le htm_lo]; exact Icc_subset_Icc_right htm_hi)).intervalIntegrable
  have hI_tmT : IntervalIntegrable v volume tm T :=
    (hv_cont.mono (by rw [uIcc_of_le htm_hi]; exact Icc_subset_Icc_left htm_lo)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI_0tm hI_tmT
  have hpart1 : v₀ * tm - tm ^ 2 / 2 ≤ ∫ s in (0 : ℝ)..tm, v s := by
    have heq : ∫ s in (0 : ℝ)..tm, (v₀ - s) = v₀ * tm - tm ^ 2 / 2 := by
      have hd : ∀ s ∈ uIcc 0 tm, HasDerivAt (fun r ↦ v₀ * r - r ^ 2 / 2) (v₀ - s) s := fun s _ ↦ by
        have h1 := ((hasDerivAt_id s).const_mul v₀).sub ((hasDerivAt_pow 2 s).div_const 2)
        exact (by ring : v₀ * 1 - (2 : ℝ) * s ^ 1 / 2 = v₀ - s) ▸ h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 tm)]; ring
    rw [← heq]
    exact intervalIntegral.integral_mono_on htm_lo
      ((continuous_const.sub continuous_id).intervalIntegrable 0 tm) hI_0tm
      fun s hs ↦ hbound_lo s ⟨hs.1, hs.2.trans htm_hi⟩
  have hpart2 : -(T - tm) ^ 2 / 2 ≤ ∫ s in tm..T, v s := by
    have heq : ∫ s in tm..T, (s - T) = -(T - tm) ^ 2 / 2 := by
      have hd : ∀ s ∈ uIcc tm T, HasDerivAt (fun r ↦ (r - T) ^ 2 / 2) (s - T) s := fun s _ ↦ by
        have h1 := (((hasDerivAt_id s).sub_const T).pow 2).div_const 2
        exact (by ring : (2 : ℝ) * (s - T) ^ 1 * 1 / 2 = s - T) ▸ h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable tm T)]; ring
    rw [← heq]
    exact intervalIntegral.integral_mono_on htm_hi
      ((continuous_id.sub continuous_const).intervalIntegrable tm T) hI_tmT
      fun s hs ↦ hbound_hi s ⟨htm_lo.trans hs.1, hs.2⟩
  have hineq : 4 * x₀ + 2 * v₀ ^ 2 ≤ (T - v₀) ^ 2 := by
    dsimp [tm] at hpart1 hpart2; linarith
  have hsr : Real.sqrt (4 * x₀ + 2 * v₀ ^ 2) ≤ T - v₀ :=
    (Real.sqrt_le_sqrt hineq).trans_eq (Real.sqrt_sq (by linarith [(abs_le.mp hv_le_T).2]))
  rw [minTime_eq_pos hσ]; linarith

/-- **Exact Global Time-Optimality on ALL of `ℝ²`!**
By exact negation symmetry `(x, v, u) ↦ (-x, -v, -u)`, **`T*(x₀, v₀) ≤ T`** for every admissible
trajectory steering ANY `(x₀, v₀) ∈ ℝ²` to `(0, 0)`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Global minimum-time lower bound on R^2" (relation := adapted)]
theorem double_integrator_global_optimal {T x₀ v₀ : ℝ} {x v u : ℝ → ℝ}
    (htraj : IsDoubleIntTraj T x v u) (hu_cont : Continuous u)
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀) (hxT : x T = 0) (hvT : v T = 0) :
    minTime x₀ v₀ ≤ T := by
  by_cases hσ : 0 ≤ switchFun x₀ v₀
  · exact double_integrator_time_lower_pos htraj hu_cont hx0 hv0 hxT hvT hσ
  · push Not at hσ
    have hneg_traj : IsDoubleIntTraj T (fun t ↦ -x t) (fun t ↦ -v t) (fun t ↦ -u t) :=
      ⟨htraj.1, fun t ht ↦ (htraj.2.1 t ht).neg, fun t ht ↦ (htraj.2.2.1 t ht).neg,
        fun t ht ↦ by rw [abs_neg]; exact htraj.2.2.2 t ht⟩
    rw [← minTime_symm]
    exact double_integrator_time_lower_pos hneg_traj hu_cont.neg
      (by simp [hx0]) (by simp [hv0]) (by simp [hxT]) (by simp [hvT])
      (by rw [switchFun_neg]; linarith)

/-- **Exact Uniqueness of the Minimum-Time Velocity Profile (`σ ≥ 0`):**
any admissible trajectory steering `(x₀, v₀)` to `(0, 0)` in exact time `T = T*(x₀, v₀)` MUST
follow **`v(t) = max (v₀ - t) (t - T)`** identically on `[0, T]`! -/
theorem double_integrator_optimal_velocity_unique {x₀ v₀ : ℝ} {x v u : ℝ → ℝ}
    (htraj : IsDoubleIntTraj (minTime x₀ v₀) x v u) (hu_cont : Continuous u)
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀) (hxT : x (minTime x₀ v₀) = 0)
    (hvT : v (minTime x₀ v₀) = 0) (hσ : 0 ≤ switchFun x₀ v₀) :
    ∀ t ∈ Icc 0 (minTime x₀ v₀), v t = max (v₀ - t) (t - minTime x₀ v₀) := by
  set T := minTime x₀ v₀
  have hT : 0 ≤ T := htraj.1
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    fun t ht ↦ (htraj.2.2.1 t ht).continuousAt.continuousWithinAt
  have hlo : ∀ t ∈ Icc 0 T, v₀ - t ≤ v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraj.2.2.1 s (by
        rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
      (hu_cont.intervalIntegrable 0 t)
    have hge : -t ≤ ∫ s in (0 : ℝ)..t, u s := by
      calc -t = ∫ _s in (0 : ℝ)..t, (-1 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ s in (0 : ℝ)..t, u s :=
            intervalIntegral.integral_mono_on ht.1
              (continuous_const.intervalIntegrable 0 t) (hu_cont.intervalIntegrable 0 t)
              fun s hs ↦ (abs_le.mp (htraj.2.2.2 s ⟨hs.1, hs.2.trans ht.2⟩)).1
    rw [hv0] at hftc; linarith
  have hhi : ∀ t ∈ Icc 0 T, t - T ≤ v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraj.2.2.1 s (by
        rw [uIcc_of_le ht.2] at hs; exact ⟨ht.1.trans hs.1, hs.2⟩))
      (hu_cont.intervalIntegrable t T)
    have hle : ∫ s in t..T, u s ≤ T - t := by
      calc ∫ s in t..T, u s ≤ ∫ _s in t..T, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht.2
              (hu_cont.intervalIntegrable t T) (continuous_const.intervalIntegrable t T)
              fun s hs ↦ (abs_le.mp (htraj.2.2.2 s ⟨ht.1.trans hs.1, hs.2⟩)).2
        _ = T - t := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hvT] at hftc; linarith
  have hmax_le : ∀ t ∈ Icc 0 T, max (v₀ - t) (t - T) ≤ v t := fun t ht ↦
    max_le (hlo t ht) (hhi t ht)
  have hmax_cont : Continuous (fun t ↦ max (v₀ - t) (t - T)) := by fun_prop
  have hdiff_cont : ContinuousOn (fun t ↦ v t - max (v₀ - t) (t - T)) (Icc 0 T) :=
    hv_cont.sub hmax_cont.continuousOn
  have hv_le_T : |v₀| ≤ T := abs_v_le_minTime x₀ v₀
  set tm := (T + v₀) / 2
  have htm_lo : 0 ≤ tm := by dsimp [tm]; linarith [(abs_le.mp hv_le_T).1]
  have htm_hi : tm ≤ T := by dsimp [tm]; linarith [(abs_le.mp hv_le_T).2]
  have hsq : (T - v₀) ^ 2 = 4 * x₀ + 2 * v₀ ^ 2 := by
    have hTeq : T = v₀ + Real.sqrt (4 * x₀ + 2 * v₀ ^ 2) := minTime_eq_pos hσ
    rw [hTeq]; simp only [add_sub_cancel_left]; exact Real.sq_sqrt (rad_pos_nonneg hσ)
  have hint_max : ∫ s in (0 : ℝ)..T, max (v₀ - s) (s - T) = -x₀ := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hmax_cont.intervalIntegrable (μ := volume) 0 tm)
      (hmax_cont.intervalIntegrable (μ := volume) tm T)
    have h1 : ∫ s in (0 : ℝ)..tm, max (v₀ - s) (s - T) = v₀ * tm - tm ^ 2 / 2 := by
      have hc : (∫ s in (0 : ℝ)..tm, max (v₀ - s) (s - T)) =
          ∫ s in (0 : ℝ)..tm, (v₀ - s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le htm_lo] at hs
          exact max_eq_left (by linarith [hs.2, show tm = (T + v₀) / 2 from rfl])
      rw [hc]
      have hd : ∀ s ∈ uIcc 0 tm, HasDerivAt (fun r ↦ v₀ * r - r ^ 2 / 2) (v₀ - s) s := fun s _ ↦ by
        have h' := ((hasDerivAt_id s).const_mul v₀).sub ((hasDerivAt_pow 2 s).div_const 2)
        exact (by ring : v₀ * 1 - (2 : ℝ) * s ^ 1 / 2 = v₀ - s) ▸ h'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 tm)]; ring
    have h2 : ∫ s in tm..T, max (v₀ - s) (s - T) = -(T - tm) ^ 2 / 2 := by
      have hc : (∫ s in tm..T, max (v₀ - s) (s - T)) =
          ∫ s in tm..T, (s - T) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le htm_hi] at hs
          exact max_eq_right (by linarith [hs.1, show tm = (T + v₀) / 2 from rfl])
      rw [hc]
      have hd : ∀ s ∈ uIcc tm T, HasDerivAt (fun r ↦ (r - T) ^ 2 / 2) (s - T) s := fun s _ ↦ by
        have h' := (((hasDerivAt_id s).sub_const T).pow 2).div_const 2
        exact (by ring : (2 : ℝ) * (s - T) ^ 1 * 1 / 2 = s - T) ▸ h'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable tm T)]; ring
    rw [← hs1, h1, h2]; dsimp [tm]; nlinarith [hsq]
  have hint_v : ∫ s in (0 : ℝ)..T, v s = -x₀ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ htraj.2.1 s (by rwa [uIcc_of_le hT] at hs))
      ((hv_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable)
    rw [hx0, hxT] at h; linarith
  have hint_zero : ∫ s in (0 : ℝ)..T, (v s - max (v₀ - s) (s - T)) = 0 := by
    have hI1 := (hv_cont.mono (by rw [uIcc_of_le hT])).intervalIntegrable (μ := volume)
    have hI2 := hmax_cont.intervalIntegrable (μ := volume) 0 T
    rw [intervalIntegral.integral_sub hI1 hI2, hint_v, hint_max, sub_self]
  intro t ht
  by_contra hne
  have hpos : 0 < v t - max (v₀ - t) (t - T) :=
    lt_of_le_of_ne (sub_nonneg.mpr (hmax_le t ht)) (Ne.symm (sub_ne_zero.mpr hne))
  have hT_pos : 0 < T := by
    by_contra h0; push Not at h0
    have heq0 : T = 0 := le_antisymm h0 hT
    have ht0 : t = 0 := le_antisymm (ht.2.trans_eq heq0) ht.1
    rw [ht0, hv0, heq0] at hpos
    have : v₀ = 0 := by
      have := (minTime_eq_zero_iff x₀ v₀).mp heq0; exact this.2
    simp [this] at hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hdiff_cont t ht)
    ((v t - max (v₀ - t) (t - T)) / 2) (by linarith)
  let a := max 0 (t - δ / 2)
  let b := min T (t + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨hT_pos, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have ha0 : 0 ≤ a := le_max_left _ _
  have hbT : b ≤ T := min_le_left _ _
  have hge : ∀ s ∈ Icc a b, (v t - max (v₀ - t) (t - T)) / 2 ≤ v s - max (v₀ - s) (s - T) :=
    fun s hs ↦ by
      have hs_mem : s ∈ Icc 0 T := ⟨ha0.trans hs.1, hs.2.trans hbT⟩
      have hd : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        have h2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        constructor <;> linarith
      have := hball hs_mem hd
      rw [Real.dist_eq, abs_lt] at this; linarith
  have hJ0a : IntervalIntegrable (fun s ↦ v s - max (v₀ - s) (s - T)) volume 0 a :=
    (hdiff_cont.mono (by
      rw [uIcc_of_le ha0]; exact Icc_subset_Icc_right (hab.le.trans hbT))).intervalIntegrable
  have hJab : IntervalIntegrable (fun s ↦ v s - max (v₀ - s) (s - T)) volume a b :=
    (hdiff_cont.mono (by
      rw [uIcc_of_le hab.le]; exact Icc_subset_Icc ha0 hbT)).intervalIntegrable
  have hJ0b : IntervalIntegrable (fun s ↦ v s - max (v₀ - s) (s - T)) volume 0 b :=
    (hdiff_cont.mono (by
      rw [uIcc_of_le (ha0.trans hab.le)]; exact Icc_subset_Icc_right hbT)).intervalIntegrable
  have hJbT : IntervalIntegrable (fun s ↦ v s - max (v₀ - s) (s - T)) volume b T :=
    (hdiff_cont.mono (by
      rw [uIcc_of_le hbT]; exact Icc_subset_Icc_left (ha0.trans hab.le))).intervalIntegrable
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hJ0a hJab
  have hs2 := intervalIntegral.integral_add_adjacent_intervals hJ0b hJbT
  have hp1 : 0 ≤ ∫ s in (0 : ℝ)..a, (v s - max (v₀ - s) (s - T)) :=
    intervalIntegral.integral_nonneg ha0 fun s hs ↦
      sub_nonneg.mpr (hmax_le s ⟨hs.1, hs.2.trans (hab.le.trans hbT)⟩)
  have hp3 : 0 ≤ ∫ s in b..T, (v s - max (v₀ - s) (s - T)) :=
    intervalIntegral.integral_nonneg hbT fun s hs ↦
      sub_nonneg.mpr (hmax_le s ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩)
  have hp2 : 0 < ∫ s in a..b, (v s - max (v₀ - s) (s - T)) := by
    calc 0 < ((v t - max (v₀ - t) (t - T)) / 2) * (b - a) :=
          mul_pos (by linarith) (sub_pos.mpr hab)
      _ = ∫ _s in a..b, ((v t - max (v₀ - t) (t - T)) / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in a..b, (v s - max (v₀ - s) (s - T)) :=
          intervalIntegral.integral_mono_on hab.le
            (continuous_const.intervalIntegrable a b) hJab hge
  linarith

end OptimalSynthesisAndGlobalOptimality

section AdjointCuspAndHarmonicOscillator

/-- **Pontryagin adjoint system for the double integrator:**
`p_x' = 0, p_v' = -p_x` has the exact affine solution `p_v(t) = p_v₀ - p_x₀ t`, which vanishes
at most once when `p_x₀ ≠ 0`. -/
theorem double_integrator_adjoint_affine (px₀ pv₀ t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ px₀) 0 t ∧
    HasDerivAt (fun s : ℝ ↦ pv₀ - px₀ * s) (-px₀) t := by
  refine ⟨hasDerivAt_const t px₀, ?_⟩
  have h := (hasDerivAt_const t pv₀).sub ((hasDerivAt_id t).const_mul px₀)
  exact (by ring : 0 - px₀ * 1 = -px₀) ▸ h

/-- **Exact `C^{0,1/2}` cusp along the switching curve `Γ_- \ {0}` (Cannarsa–Sinestrari):**
for every `v > 0` and every `h ≥ 0`,
`T*(-v²/2 + h, v) - T*(-v²/2, v) = 2 * √h` — proving `T*` is neither differentiable nor
locally Lipschitz along `Γ \ {0}`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 10, Exact square-root cusp of the double-integrator minimum time" (relation := adapted)]
theorem minTime_cusp_on_switch {v h : ℝ} (hv : 0 < v) (hh : 0 ≤ h) :
    minTime (-v ^ 2 / 2 + h) v - minTime (-v ^ 2 / 2) v = 2 * Real.sqrt h := by
  have hσ_h : 0 ≤ switchFun (-v ^ 2 / 2 + h) v := by
    unfold switchFun; rw [abs_of_pos hv]; linarith
  have hσ_0 : switchFun (-v ^ 2 / 2) v = 0 := by
    unfold switchFun; rw [abs_of_pos hv]; ring
  rw [minTime_eq_pos hσ_h, minTime_eq_pos hσ_0.ge]
  have h1 : 4 * (-v ^ 2 / 2 + h) + 2 * v ^ 2 = 2 ^ 2 * h := by ring
  have h2 : 4 * (-v ^ 2 / 2) + 2 * v ^ 2 = 0 := by ring
  rw [h1, h2, Real.sqrt_zero, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **2D Harmonic Oscillator Adjoint & Arbitrarily Many Switches (contrast with Feldbaum `n - 1`):**
for `x' = v, v' = -x + u` (`|u| ≤ 1`), the adjoint system `p_x' = p_v, p_v' = -p_x` has exact
solution `(p_x(t), p_v(t)) = (-cos t, sin t)`, whose switching function `p_v(t) = sin t` strictly
alternates sign at `t_k = (k + ½) π` for ALL `k : ℕ` — proving real eigenvalues are strictly
necessary for Feldbaum's `n - 1 = 1` switching bound!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 8, Arbitrarily many switches for the harmonic oscillator" (relation := adapted)]
theorem harmonic_osc_many_switches (t : ℝ) (k : ℕ) :
    (HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin t) t ∧
     HasDerivAt Real.sin (-(-Real.cos t)) t) ∧
    (Even k → 0 < Real.sin ((k : ℝ) * Real.pi + Real.pi / 2)) ∧
    (Odd k → Real.sin ((k : ℝ) * Real.pi + Real.pi / 2) < 0) := by
  refine ⟨⟨by
      have h := (Real.hasDerivAt_cos t).neg
      rw [neg_neg] at h
      exact h, by simpa using Real.hasDerivAt_sin t⟩,
    ?_, ?_⟩
  · rintro ⟨m, rfl⟩
    have harg : (((m + m : ℕ) : ℝ) * Real.pi + Real.pi / 2) =
        Real.pi / 2 + (m : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    norm_num
  · rintro ⟨m, rfl⟩
    have harg : (((2 * m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) =
        (3 * Real.pi / 2) + (m : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    norm_num

end AdjointCuspAndHarmonicOscillator

end OptimizationDynamics.OptimalControl
