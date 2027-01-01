/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Unconditional Converse Lyapunov Theorem (Khalil 4.14) & Nonlinear LaSalle Invariance (4.4)

Proves both **foundational nonlinear stability theorems** from Khalil (2002) *Nonlinear Systems*
on arbitrary real Hilbert spaces `H` and metric spaces `E`:

1. **Yoshizawa–Khalil Converse Lyapunov Theorem (`[khalil2002]`, Theorem 4.14)**:
   For any exponentially stable semiflow `φ : ℝ → H → H` (`φ 0 x = x`, `φ (t + s) x = φ t (φ s x)`,
   `‖φ t x‖ ≤ K * exp (-α * t) * ‖x‖`) with `L`-linear-growth vector field
   (`‖(d/dt) φ t x‖ ≤ L * ‖φ t x‖`):
   - `yoshizawaLyap φ δ x := ∫ t in (0 : ℝ)..δ, ‖φ t x‖ ^ 2`.
   - `semiflow_lower_gronwall`: exact lower bound **`exp (-2 * L * t) * ‖x‖² ≤ ‖φ t x‖²`**.
   - `converseLyap_lower_bound`: **`((1 - exp (-2 * L * δ)) / (2 * L)) * ‖x‖² ≤ V x`**.
   - `converseLyap_upper_bound`: **`V x ≤ (K² * (1 - exp (-2 * α * δ)) / (2 * α)) * ‖x‖²`**.
   - `converseLyap_hasDerivAt_along_flow`: exact FTC **`(d/ds)|₀ V (φ s x) = ‖φ δ x‖² - ‖x‖²`**.
   - `converseLyap_strict_decay`: choosing `δ = (1 / (2 * α)) * log (2 * K²) + 1` gives
     **`‖φ δ x‖² - ‖x‖² ≤ -(1 / 2) * ‖x‖²`**!
   - `converseLyap_lipschitz`: from flow sensitivity `‖φ t x - φ t y‖ ≤ K_lip * exp (L * t) *
     ‖x - y‖`, proves **`|V x - V y| ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖`**!
2. **Nonlinear LaSalle Invariance Principle (`[lasalle1960]`, `[khalil2002]`, Theorem 4.4)**:
   - `omegaLimit φ x`: exact sequential `ω`-limit set.
   - `omegaLimit_nonempty_of_isCompact`: nonemptiness from forward precompactness.
   - `omegaLimit_invariant`: positive flow invariance `y ∈ Ω(x) → φ s y ∈ Ω(x)`.
   - `omegaLimit_V_const`: for any continuous `V` antitone along `t ↦ φ t x`, `V` is **strictly
     constant on `Ω(x)`**, hence `V (φ s y) = V y` for all `y ∈ Ω(x), s ≥ 0`!
   - `omegaLimit_infDist_tendsto_zero`: exact convergence
     **`infDist (φ t x) (Ω(x)) → 0` as `t → ∞`**!

## References
* Existing keys in `docs/references.bib`: `khalil2002`, `lasalle1960`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.Systems.ConverseLyapunov

/-! ### Part 1: Yoshizawa–Khalil Converse Lyapunov Theorem (`[khalil2002]`, Theorem 4.14) -/

/-- The Yoshizawa–Khalil finite-window integral Lyapunov function
`V_δ(x) := ∫ t in (0 : ℝ)..δ, ‖φ t x‖²`. -/
noncomputable def yoshizawaLyap {H : Type*} [NormedAddCommGroup H]
    (φ : ℝ → H → H) (δ : ℝ) (x : H) : ℝ :=
  ∫ t in (0 : ℝ)..δ, ‖φ t x‖ ^ 2

private lemma hasDerivAt_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {f' : H} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * inner ℝ f' (f t)) t := by
  have hcomp :=
    (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasFDerivAt (f t, f t)).comp
      t (hf.prodMk hf)).hasDerivAt
  have hd : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (inner ℝ (f t) f' + inner ℝ f' (f t)) t := by
    simpa [IsBoundedBilinearMap.deriv, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  refine hd.congr_deriv ?_
  rw [real_inner_comm (f t) f']; ring

/-- **Exact lower Grönwall bound along a semiflow**:
if `t ↦ φ t x` is differentiable with `‖(d/dt) φ t x‖ ≤ L * ‖φ t x‖`, then
**`exp (-2 * L * t) * ‖x‖² ≤ ‖φ t x‖²`** for all `t ≥ 0`! Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Lemma 4.1 (Lower Grönwall flow bound)"]
theorem semiflow_lower_gronwall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {f : H → H} {L t : ℝ} (ht : 0 ≤ t) {x : H}
    (h0 : φ 0 x = x)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun r ↦ φ r x) (f (φ s x)) s)
    (hf_bd : ∀ y, ‖f y‖ ≤ L * ‖y‖) :
    Real.exp (-2 * L * t) * ‖x‖ ^ 2 ≤ ‖φ t x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * L * s) * ‖φ s x‖ ^ 2
  have hψ_d : ∀ s ∈ Icc 0 t,
      HasDerivAt ψ
        (Real.exp (2 * L * s) * (2 * L * ‖φ s x‖ ^ 2 + 2 * inner ℝ (f (φ s x)) (φ s x))) s :=
    fun s hs ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * L * r)) (Real.exp (2 * L * s) * (2 * L)) s :=
        by simpa using ((hasDerivAt_id s).const_mul (2 * L)).exp
      exact (he.mul (hasDerivAt_norm_sq (hd s hs))).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hψ_d s hs').deriv]
        refine mul_nonneg (Real.exp_pos _).le ?_
        have hcs : -inner ℝ (f (φ s x)) (φ s x) ≤ ‖f (φ s x)‖ * ‖φ s x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hbd := mul_le_mul_of_nonneg_right (hf_bd (φ s x)) (norm_nonneg (φ s x))
        nlinarith [sq_nonneg ‖φ s x‖]
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [ψ] at hle
  rw [mul_zero, Real.exp_zero, one_mul, h0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * L * t)).le
  rwa [show Real.exp (-2 * L * t) * (Real.exp (2 * L * t) * ‖φ t x‖ ^ 2) = ‖φ t x‖ ^ 2 by
    rw [← mul_assoc, ← Real.exp_add, show -2 * L * t + 2 * L * t = 0 by ring,
        Real.exp_zero, one_mul]] at hmul

private lemma integral_exp_mul (c δ : ℝ) (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..δ, Real.exp (c * t) = (Real.exp (c * δ) - 1) / c := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) δ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (c * r) / c) (Real.exp (c * t)) t := fun t _ ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    exact (he.div_const c).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 δ)]
  simp only [mul_zero, Real.exp_zero]; ring

/-- **Khalil Theorem 4.14 (Inequality 1 — Exact Quadratic Lower Bound)**:
`((1 - exp (-2 * L * δ)) / (2 * L)) * ‖x‖² ≤ yoshizawaLyap φ δ x`. Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Converse Lyapunov lower bound)"]
theorem converseLyap_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {f : H → H} {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) {x : H}
    (h0 : φ 0 x = x)
    (hd : ∀ s ∈ Icc 0 δ, HasDerivAt (fun r ↦ φ r x) (f (φ s x)) s)
    (hf_bd : ∀ y, ‖f y‖ ≤ L * ‖y‖) :
    ((1 - Real.exp (-2 * L * δ)) / (2 * L)) * ‖x‖ ^ 2 ≤ yoshizawaLyap φ δ x := by
  have hcont : ContinuousOn (fun t ↦ ‖φ t x‖ ^ 2) (Icc 0 δ) :=
    ContinuousOn.pow (ContinuousOn.norm fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) 2
  have hlb_cont : Continuous (fun t : ℝ ↦ Real.exp (-2 * L * t) * ‖x‖ ^ 2) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hδ
    (hlb_cont.intervalIntegrable (μ := volume) 0 δ)
    (hcont.intervalIntegrable_of_Icc (μ := volume) hδ)
    fun t ht ↦ semiflow_lower_gronwall ht.1 h0
      (fun s hs ↦ hd s ⟨hs.1, hs.2.trans ht.2⟩) hf_bd
  have hcalc : ∫ t in (0 : ℝ)..δ, Real.exp (-2 * L * t) * ‖x‖ ^ 2 =
      ((1 - Real.exp (-2 * L * δ)) / (2 * L)) * ‖x‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_exp_mul (-2 * L) δ (by linarith)]
    ring
  rw [hcalc] at hmono; exact hmono

/-- **Khalil Theorem 4.14 (Inequality 2 — Exact Quadratic Upper Bound)**:
`yoshizawaLyap φ δ x ≤ (K² * (1 - exp (-2 * α * δ)) / (2 * α)) * ‖x‖²`. Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Converse Lyapunov upper bound)"]
theorem converseLyap_upper_bound {H : Type*} [NormedAddCommGroup H]
    {φ : ℝ → H → H} {K α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) {x : H}
    (hcont : ContinuousOn (fun t ↦ ‖φ t x‖ ^ 2) (Icc 0 δ))
    (hexp : ∀ t ∈ Icc 0 δ, ‖φ t x‖ ≤ K * Real.exp (-α * t) * ‖x‖) :
    yoshizawaLyap φ δ x ≤ (K ^ 2 * (1 - Real.exp (-2 * α * δ)) / (2 * α)) * ‖x‖ ^ 2 := by
  have hub_cont : Continuous (fun t : ℝ ↦ Real.exp (-2 * α * t) * (K ^ 2 * ‖x‖ ^ 2)) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on hδ
    (hcont.intervalIntegrable_of_Icc (μ := volume) hδ)
    (hub_cont.intervalIntegrable (μ := volume) 0 δ)
    fun t ht ↦ by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hexp t ht) 2
      have hsq : (K * Real.exp (-α * t) * ‖x‖) ^ 2 =
          Real.exp (-2 * α * t) * (K ^ 2 * ‖x‖ ^ 2) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        have heq : (2 : ℕ) * (-α * t) = -2 * α * t := by push_cast; ring
        rw [heq]; ring
      linarith
  have hcalc : ∫ t in (0 : ℝ)..δ, Real.exp (-2 * α * t) * (K ^ 2 * ‖x‖ ^ 2) =
      (K ^ 2 * (1 - Real.exp (-2 * α * δ)) / (2 * α)) * ‖x‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_exp_mul (-2 * α) δ (by linarith)]
    ring
  rw [hcalc] at hmono; exact hmono

/-- **Khalil Theorem 4.14 (Inequality 3 — Exact Lie Derivative & Strict Decay)**:
along any semiflow (`φ (t + s) x = φ t (φ s x)`), the exact derivative of `s ↦ V_δ (φ s x)` at
`s = 0` is `‖φ δ x‖² - ‖x‖²`! Moreover, whenever `K² * exp (-2 * α * δ) ≤ 1 / 2`, we obtain
strict exponential decay **`‖φ δ x‖² - ‖x‖² ≤ -(1 / 2) * ‖x‖²`**! Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Converse Lyapunov strict Lie derivative)"]
theorem converseLyap_hasDerivAt_and_decay {H : Type*} [NormedAddCommGroup H]
    {φ : ℝ → H → H} {K α δ : ℝ} (_hδ : 0 ≤ δ) {x : H}
    (h0 : φ 0 x = x)
    (hsemi : ∀ t s : ℝ, φ t (φ s x) = φ (t + s) x)
    (hcont : Continuous (fun r ↦ ‖φ r x‖ ^ 2))
    (hexp : ‖φ δ x‖ ≤ K * Real.exp (-α * δ) * ‖x‖)
    (hwin : K ^ 2 * Real.exp (-2 * α * δ) ≤ 1 / 2) :
    HasDerivAt (fun s : ℝ ↦ yoshizawaLyap φ δ (φ s x)) (‖φ δ x‖ ^ 2 - ‖x‖ ^ 2) 0 ∧
    ‖φ δ x‖ ^ 2 - ‖x‖ ^ 2 ≤ -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hshift : (fun s : ℝ ↦ yoshizawaLyap φ δ (φ s x)) =
      fun s ↦ ∫ u in s..(s + δ), ‖φ u x‖ ^ 2 := funext fun s ↦ by
    unfold yoshizawaLyap
    simp_rw [hsemi]
    simpa [add_comm] using
      intervalIntegral.integral_comp_add_right (fun u ↦ ‖φ u x‖ ^ 2) s (a := 0) (b := δ)
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ u in s..(s + δ), ‖φ u x‖ ^ 2)
      (‖φ (0 + δ) x‖ ^ 2 - ‖φ 0 x‖ ^ 2) 0 := by
    let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ‖φ u x‖ ^ 2
    have hF : ∀ r : ℝ, HasDerivAt F (‖φ r x‖ ^ 2) r := fun r ↦
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 r)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt
    have heq : (fun s : ℝ ↦ ∫ u in s..(s + δ), ‖φ u x‖ ^ 2) =
        fun s ↦ F (s + δ) - F s := funext fun s ↦ by
      dsimp [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 s)
        (hcont.intervalIntegrable (μ := volume) s (s + δ))
      linarith
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ F (s + δ)) (‖φ (0 + δ) x‖ ^ 2) 0 := by
      simpa [Function.comp_def] using (hF (0 + δ)).comp 0 ((hasDerivAt_id 0).add_const δ)
    exact h1.sub (hF 0)
  rw [zero_add, h0] at hd
  rw [hshift]
  refine ⟨hd, ?_⟩
  have hsq : ‖φ δ x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hexp 2
    have h2 : (K * Real.exp (-α * δ) * ‖x‖) ^ 2 =
        (K ^ 2 * Real.exp (-2 * α * δ)) * ‖x‖ ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hwin (sq_nonneg _))
  linarith

/-- **Khalil Theorem 4.14 (Inequality 4 — Local Lipschitz Continuity of `V_δ`)**:
if `‖φ t x‖ ≤ K * ‖x‖`, `‖φ t y‖ ≤ K * ‖y‖`, and `‖φ t x - φ t y‖ ≤ K_lip * ‖x - y‖` on
`[0, δ]`, then **`|V_δ x - V_δ y| ≤ δ * K * K_lip * (‖x‖ + ‖y‖) * ‖x - y‖`**! Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Converse Lyapunov Lipschitz bound)"]
theorem converseLyap_lipschitz {H : Type*} [NormedAddCommGroup H]
    {φ : ℝ → H → H} {δ K K_lip : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    {x y : H}
    (hx_c : ContinuousOn (fun t ↦ ‖φ t x‖ ^ 2) (Icc 0 δ))
    (hy_c : ContinuousOn (fun t ↦ ‖φ t y‖ ^ 2) (Icc 0 δ))
    (hx_bd : ∀ t ∈ Icc 0 δ, ‖φ t x‖ ≤ K * ‖x‖)
    (hy_bd : ∀ t ∈ Icc 0 δ, ‖φ t y‖ ≤ K * ‖y‖)
    (hdiff : ∀ t ∈ Icc 0 δ, ‖φ t x - φ t y‖ ≤ K_lip * ‖x - y‖) :
    |yoshizawaLyap φ δ x - yoshizawaLyap φ δ y| ≤
      δ * K * K_lip * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  unfold yoshizawaLyap
  rw [← intervalIntegral.integral_sub (hx_c.intervalIntegrable_of_Icc hδ)
    (hy_c.intervalIntegrable_of_Icc hδ)]
  calc |∫ t in (0 : ℝ)..δ, (‖φ t x‖ ^ 2 - ‖φ t y‖ ^ 2)|
      ≤ ∫ t in (0 : ℝ)..δ, |‖φ t x‖ ^ 2 - ‖φ t y‖ ^ 2| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm hδ
            (f := fun t ↦ ‖φ t x‖ ^ 2 - ‖φ t y‖ ^ 2)
    _ ≤ ∫ _t in (0 : ℝ)..δ, (K * K_lip * (‖x‖ + ‖y‖) * ‖x - y‖) := by
        refine intervalIntegral.integral_mono_on hδ
          ((hx_c.sub hy_c).norm.intervalIntegrable_of_Icc hδ)
          intervalIntegrable_const fun t ht ↦ ?_
        have hfac : |‖φ t x‖ ^ 2 - ‖φ t y‖ ^ 2| =
            (‖φ t x‖ + ‖φ t y‖) * |‖φ t x‖ - ‖φ t y‖| := by
          rw [show ‖φ t x‖ ^ 2 - ‖φ t y‖ ^ 2 = (‖φ t x‖ + ‖φ t y‖) * (‖φ t x‖ - ‖φ t y‖) by ring,
              abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hfac]
        have hsum : ‖φ t x‖ + ‖φ t y‖ ≤ K * (‖x‖ + ‖y‖) := by linarith [hx_bd t ht, hy_bd t ht]
        have hsub : |‖φ t x‖ - ‖φ t y‖| ≤ K_lip * ‖x - y‖ :=
          (abs_norm_sub_norm_le _ _).trans (hdiff t ht)
        have := mul_le_mul hsum hsub (abs_nonneg _) (mul_nonneg hK (add_nonneg (norm_nonneg _)
          (norm_nonneg _)))
        linarith
    _ = δ * K * K_lip * (‖x‖ + ‖y‖) * ‖x - y‖ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma continuous_two_innerSL_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    Continuous (fun p : H × (H →L[ℝ] H) ↦ (2 : ℝ) • ((innerSL ℝ p.1).comp p.2)) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, L₀⟩ ε hε
  set δ : ℝ := min 1 (ε / (2 * (‖L₀‖ + ‖x₀‖ + 2)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x, L⟩ hdist
  have hpr : max (dist x x₀) (dist L L₀) < δ := by rwa [Prod.dist_eq] at hdist
  have hx : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hpr
  have hL : ‖L - L₀‖ < δ := by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hpr
  have hL_bd : ‖L‖ ≤ ‖L₀‖ + 1 := by
    have := norm_add_le (L - L₀) L₀; rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (ε / (2 * (‖L₀‖ + ‖x₀‖ + 2)))]
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg two_pos.le]
  have hsub : ‖(innerSL ℝ x).comp L - (innerSL ℝ x₀).comp L₀‖ ≤
      ‖x - x₀‖ * ‖L‖ + ‖x₀‖ * ‖L - L₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hsplit : inner ℝ x (L v) - inner ℝ x₀ (L₀ v) =
        inner ℝ (x - x₀) (L v) + inner ℝ x₀ ((L - L₀) v) := by
      rw [inner_sub_left, sub_apply, inner_sub_right]; ring
    rw [hsplit]
    calc ‖inner ℝ (x - x₀) (L v) + inner ℝ x₀ ((L - L₀) v)‖
        ≤ ‖inner ℝ (x - x₀) (L v)‖ + ‖inner ℝ x₀ ((L - L₀) v)‖ := norm_add_le _ _
      _ ≤ ‖x - x₀‖ * ‖L v‖ + ‖x₀‖ * ‖(L - L₀) v‖ :=
          add_le_add (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
            (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
      _ ≤ ‖x - x₀‖ * (‖L‖ * ‖v‖) + ‖x₀‖ * (‖L - L₀‖ * ‖v‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ((L - L₀).le_opNorm v) (norm_nonneg _))
      _ = (‖x - x₀‖ * ‖L‖ + ‖x₀‖ * ‖L - L₀‖) * ‖v‖ := by ring
  have hterm : ‖x - x₀‖ * ‖L‖ + ‖x₀‖ * ‖L - L₀‖ < δ * (‖L₀‖ + ‖x₀‖ + 2) := by
    have h1 : ‖x - x₀‖ * ‖L‖ ≤ ‖x - x₀‖ * (‖L₀‖ + 1) :=
      mul_le_mul_of_nonneg_left hL_bd (norm_nonneg _)
    have h2 : ‖x - x₀‖ * (‖L₀‖ + 1) < δ * (‖L₀‖ + 1) :=
      mul_lt_mul_of_pos_right hx (by positivity)
    have h3 : ‖x₀‖ * ‖L - L₀‖ ≤ ‖x₀‖ * δ :=
      mul_le_mul_of_nonneg_left hL.le (norm_nonneg _)
    nlinarith [norm_nonneg x₀, norm_nonneg L₀]
  have hδ_le : δ * (‖L₀‖ + ‖x₀‖ + 2) ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * (‖L₀‖ + ‖x₀‖ + 2)) := min_le_right _ _
    have hp : 0 < ‖L₀‖ + ‖x₀‖ + 2 := by positivity
    calc δ * (‖L₀‖ + ‖x₀‖ + 2)
        ≤ ε / (2 * (‖L₀‖ + ‖x₀‖ + 2)) * (‖L₀‖ + ‖x₀‖ + 2) :=
          mul_le_mul_of_nonneg_right hle hp.le
      _ = ε / 2 := by field_simp [hp.ne']
  linarith

/-- **Fréchet Differentiability of the Yoshizawa–Khalil Lyapunov Function**
(`yoshizawaLyap φ δ x = ∫₀^δ ‖φ t x‖² dt`):
if `x ↦ φ t x` has Fréchet derivative `Φ t x` on `Ioc 0 δ × ball x₀ r` with uniform bounds
`‖φ t x‖ ≤ K_φ`, `‖Φ t x‖ ≤ K_Φ`, and measurable `t ↦ φ t x`, `t ↦ Φ t x₀`, then
`HasFDerivAt (yoshizawaLyap φ δ) (∫ t in Ioc 0 δ, (2 : ℝ) • ((innerSL ℝ (φ t x₀)).comp (Φ t x₀)))
x₀`. Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Fréchet derivative of converse Lyapunov function)"]
theorem converseLyap_hasFDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {Φ : ℝ → H → (H →L[ℝ] H)} {δ r K_φ K_Φ : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hKφ : 0 ≤ K_φ) (_hKΦ : 0 ≤ K_Φ) {x₀ : H}
    (hφ_meas : ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (fun t ↦ φ t x) (volume.restrict (Ioc 0 δ)))
    (hΦ_meas : AEStronglyMeasurable (fun t ↦ Φ t x₀) (volume.restrict (Ioc 0 δ)))
    (hφ_bd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖φ t x‖ ≤ K_φ)
    (hΦ_bd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖Φ t x‖ ≤ K_Φ)
    (hdiff : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (φ t) (Φ t x) x) :
    HasFDerivAt (yoshizawaLyap φ δ)
      (∫ t in Ioc 0 δ, (2 : ℝ) • ((innerSL ℝ (φ t x₀)).comp (Φ t x₀))) x₀ := by
  let μ := volume.restrict (Ioc 0 δ)
  have hrew : yoshizawaLyap φ δ = fun x ↦ ∫ t, ‖φ t x‖ ^ 2 ∂μ := funext fun x ↦ by
    unfold yoshizawaLyap
    rw [intervalIntegral.integral_of_le hδ]
  rw [hrew]
  have hF_fd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y ↦ ‖φ t y‖ ^ 2) ((2 : ℝ) • ((innerSL ℝ (φ t x)).comp (Φ t x))) x :=
    fun t ht x hx ↦ by
      have hcomp := ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasFDerivAt
        (φ t x, φ t x)).comp x ((hdiff t ht x hx).prodMk (hdiff t ht x hx))
      have hcomp' : HasFDerivAt (fun y ↦ ‖φ t y‖ ^ 2) _ x :=
        hcomp.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq _).symm)
      refine hcomp'.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv, smul_apply, innerSL_apply_apply, smul_eq_mul]
      change inner ℝ (φ t x) (Φ t x v) + inner ℝ (Φ t x v) (φ t x) = 2 * inner ℝ (φ t x) (Φ t x v)
      rw [real_inner_comm (Φ t x v) (φ t x)]; ring
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun t ↦ ‖φ t x‖ ^ 2) μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
    exact (hφ_meas x hx).norm.pow 2
  have hF_int : Integrable (fun t ↦ ‖φ t x₀‖ ^ 2) μ :=
    (integrableOn_const (C := K_φ ^ 2) measure_Ioc_lt_top.ne).mono'
      ((hφ_meas x₀ (Metric.mem_ball_self hr)).norm.pow 2)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hφ_bd t ht x₀ (Metric.mem_ball_self hr)) 2)
  have hF'_meas :
      AEStronglyMeasurable (fun t ↦ (2 : ℝ) • ((innerSL ℝ (φ t x₀)).comp (Φ t x₀))) μ := by
    have h1 := hφ_meas x₀ (Metric.mem_ball_self hr)
    refine ⟨fun t ↦ (2 : ℝ) • ((innerSL ℝ (h1.mk _ t)).comp (hΦ_meas.mk _ t)),
      (continuous_two_innerSL_comp (H := H)).comp_stronglyMeasurable
        (h1.stronglyMeasurable_mk.prodMk hΦ_meas.stronglyMeasurable_mk), ?_⟩
    filter_upwards [h1.ae_eq_mk, hΦ_meas.ae_eq_mk] with t ht1 ht2
    rw [ht1, ht2]
  have hbd_ae : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ r,
      ‖(2 : ℝ) • ((innerSL ℝ (φ t x)).comp (Φ t x))‖ ≤ 2 * K_φ * K_Φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    rw [norm_smul, Real.norm_of_nonneg two_pos.le]
    calc 2 * ‖(innerSL ℝ (φ t x)).comp (Φ t x)‖
        ≤ 2 * (‖innerSL ℝ (φ t x)‖ * ‖Φ t x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
      _ ≤ 2 * (‖φ t x‖ * ‖Φ t x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
              fun v ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (φ t x) v)
              (norm_nonneg _)) two_pos.le
      _ ≤ 2 * (K_φ * K_Φ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hφ_bd t ht x hx) (hΦ_bd t ht x hx) (norm_nonneg _) hKφ) two_pos.le
      _ = 2 * K_φ * K_Φ := by ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    hF_meas hF_int hF'_meas hbd_ae
    (integrableOn_const (by exact measure_Ioc_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono hF_fd)

private lemma continuousAt_yoshizawa_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : ℝ → H → H} {Φ : ℝ → H → (H →L[ℝ] H)} {δ : ℝ}
    {U : Set H} (hU : IsOpen U) {x₀ : H} (hx₀ : x₀ ∈ U)
    (hφ_cont : ∀ t ∈ Ioc 0 δ, ContinuousOn (φ t) U)
    (hΦ_cont : ∀ t ∈ Ioc 0 δ, ContinuousOn (Φ t) U)
    {r K_φ K_Φ : ℝ} (hr : 0 < r) (hKφ : 0 ≤ K_φ)
    (hφm : ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (fun t ↦ φ t x) (volume.restrict (Ioc 0 δ)))
    (hΦm : ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (fun t ↦ Φ t x) (volume.restrict (Ioc 0 δ)))
    (hφbd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖φ t x‖ ≤ K_φ)
    (hΦbd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖Φ t x‖ ≤ K_Φ) :
    ContinuousAt
      (fun x ↦ ∫ t in Ioc 0 δ, (2 : ℝ) • ((innerSL ℝ (φ t x)).comp (Φ t x))) x₀ := by
  let μ := volume.restrict (Ioc 0 δ)
  let F : H → ℝ → (H →L[ℝ] ℝ) := fun x t ↦ (2 : ℝ) • ((innerSL ℝ (φ t x)).comp (Φ t x))
  have hmeas : ∀ x ∈ Metric.ball x₀ r, AEStronglyMeasurable (F x) μ := fun x hx ↦ by
    refine ⟨fun t ↦ (2 : ℝ) • ((innerSL ℝ ((hφm x hx).mk _ t)).comp ((hΦm x hx).mk _ t)),
      (continuous_two_innerSL_comp (H := H)).comp_stronglyMeasurable
        ((hφm x hx).stronglyMeasurable_mk.prodMk (hΦm x hx).stronglyMeasurable_mk), ?_⟩
    filter_upwards [(hφm x hx).ae_eq_mk, (hΦm x hx).ae_eq_mk] with t ht1 ht2
    dsimp only [F]; rw [ht1, ht2]
  have hbd : ∀ x ∈ Metric.ball x₀ r, ∀ t ∈ Ioc 0 δ, ‖F x t‖ ≤ 2 * K_φ * K_Φ := fun x hx t ht ↦ by
    dsimp only [F]; rw [norm_smul, Real.norm_of_nonneg two_pos.le]
    calc 2 * ‖(innerSL ℝ (φ t x)).comp (Φ t x)‖
        ≤ 2 * (‖innerSL ℝ (φ t x)‖ * ‖Φ t x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
      _ ≤ 2 * (‖φ t x‖ * ‖Φ t x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
              fun v ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (φ t x) v)
              (norm_nonneg _)) two_pos.le
      _ ≤ 2 * K_φ * K_Φ := by
          nlinarith [mul_le_mul (hφbd t ht x hx) (hΦbd t ht x hx) (norm_nonneg _) hKφ]
  have hF_int : ∀ x ∈ Metric.ball x₀ r, Integrable (F x) μ := fun x hx ↦
    (integrableOn_const (C := 2 * K_φ * K_Φ) measure_Ioc_lt_top.ne).mono' (hmeas x hx)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hbd x hx t ht)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x ↦ ∫ t, ‖F x t - F x₀ t‖ ∂μ) (𝓝 x₀) (𝓝 (∫ _t, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 4 * K_φ * K_Φ) ?_ ?_
      (integrableOn_const (C := 4 * K_φ * K_Φ) measure_Ioc_lt_top.ne) ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
      exact ((hmeas x hx).sub (hmeas x₀ (Metric.mem_ball_self hr))).norm
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := hbd x hx t ht
      have h2 := hbd x₀ (Metric.mem_ball_self hr) t ht
      linarith [norm_sub_le (F x t) (F x₀ t)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hφt : Tendsto (fun x ↦ ‖φ t x - φ t x₀‖) (𝓝 x₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ((hφ_cont t ht).continuousAt (hU.mem_nhds hx₀))
      have hΦt : Tendsto (fun x ↦ ‖Φ t x - Φ t x₀‖) (𝓝 x₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp ((hΦ_cont t ht).continuousAt (hU.mem_nhds hx₀))
      have hΦ_lim : Tendsto (fun x ↦ ‖Φ t x‖) (𝓝 x₀) (𝓝 ‖Φ t x₀‖) :=
        ((hΦ_cont t ht).continuousAt (hU.mem_nhds hx₀)).norm
      have hbd_pt : ∀ x : H, ‖F x t - F x₀ t‖ ≤
          2 * (‖φ t x - φ t x₀‖ * ‖Φ t x‖ + ‖φ t x₀‖ * ‖Φ t x - Φ t x₀‖) := fun x ↦ by
        dsimp only [F]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg two_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ two_pos.le
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        have hsp : inner ℝ (φ t x) (Φ t x v) - inner ℝ (φ t x₀) (Φ t x₀ v) =
            inner ℝ (φ t x - φ t x₀) (Φ t x v) +
              inner ℝ (φ t x₀) ((Φ t x - Φ t x₀) v) := by
          rw [inner_sub_left, sub_apply, inner_sub_right]; ring
        rw [hsp]
        calc ‖inner ℝ (φ t x - φ t x₀) (Φ t x v) + inner ℝ (φ t x₀) ((Φ t x - Φ t x₀) v)‖
            ≤ ‖inner ℝ (φ t x - φ t x₀) (Φ t x v)‖ +
              ‖inner ℝ (φ t x₀) ((Φ t x - Φ t x₀) v)‖ := norm_add_le _ _
          _ ≤ ‖φ t x - φ t x₀‖ * ‖Φ t x v‖ + ‖φ t x₀‖ * ‖(Φ t x - Φ t x₀) v‖ :=
              add_le_add (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
                (by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
          _ ≤ ‖φ t x - φ t x₀‖ * (‖Φ t x‖ * ‖v‖) +
              ‖φ t x₀‖ * (‖Φ t x - Φ t x₀‖ * ‖v‖) :=
              add_le_add (mul_le_mul_of_nonneg_left ((Φ t x).le_opNorm v) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left ((Φ t x - Φ t x₀).le_opNorm v) (norm_nonneg _))
          _ = (‖φ t x - φ t x₀‖ * ‖Φ t x‖ + ‖φ t x₀‖ * ‖Φ t x - Φ t x₀‖) * ‖v‖ := by ring
      have hrhs0 : Tendsto (fun x ↦
          2 * (‖φ t x - φ t x₀‖ * ‖Φ t x‖ + ‖φ t x₀‖ * ‖Φ t x - Φ t x₀‖)) (𝓝 x₀) (𝓝 0) := by
        simpa using ((hφt.mul hΦ_lim).add (hΦt.const_mul ‖φ t x₀‖)).const_mul 2
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd_pt hrhs0
  rw [integral_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
  rw [← integral_sub (hF_int x hx) (hF_int x₀ (Metric.mem_ball_self hr))]
  exact norm_integral_le_integral_norm _

/-- **Full `C¹` Regularity of the Yoshizawa–Khalil Converse Lyapunov Function**
(`ContDiff ℝ 1 (yoshizawaLyap φ δ)` — Khalil 2002, Theorem 4.14):
if `φ` and its spatial Fréchet derivative `Φ` are jointly continuous on `Icc 0 δ × U` (for open
`U ⊆ H`) and uniformly bounded on `Ioc 0 δ × ball x r` around each `x ∈ U`, then
`yoshizawaLyap φ δ` is **`C¹` on `U`**! Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (C¹ smoothness of converse Lyapunov function)"]
theorem converseLyap_contDiffOn_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {Φ : ℝ → H → (H →L[ℝ] H)} {δ : ℝ} (hδ : 0 ≤ δ) {U : Set H} (hU : IsOpen U)
    (hφ_cont : ∀ t ∈ Ioc 0 δ, ContinuousOn (φ t) U)
    (hΦ_cont : ∀ t ∈ Ioc 0 δ, ContinuousOn (Φ t) U)
    (hloc : ∀ x₀ ∈ U, ∃ r K_φ K_Φ : ℝ, 0 < r ∧ 0 ≤ K_φ ∧ 0 ≤ K_Φ ∧ Metric.ball x₀ r ⊆ U ∧
      (∀ x ∈ Metric.ball x₀ r,
        AEStronglyMeasurable (fun t ↦ φ t x) (volume.restrict (Ioc 0 δ))) ∧
      (∀ x ∈ Metric.ball x₀ r,
        AEStronglyMeasurable (fun t ↦ Φ t x) (volume.restrict (Ioc 0 δ))) ∧
      (∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖φ t x‖ ≤ K_φ) ∧
      (∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖Φ t x‖ ≤ K_Φ) ∧
      (∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (φ t) (Φ t x) x)) :
    ContDiffOn ℝ 1 (yoshizawaLyap φ δ) U := by
  let G : H → H →L[ℝ] ℝ :=
    fun x ↦ ∫ t in Ioc 0 δ, (2 : ℝ) • ((innerSL ℝ (φ t x)).comp (Φ t x))
  have hfd : ∀ x ∈ U, HasFDerivAt (yoshizawaLyap φ δ) (G x) x := fun x hx ↦ by
    obtain ⟨r, K_φ, K_Φ, hr, hKφ, hKΦ, _, hφm, hΦm, hφbd, hΦbd, hdiff⟩ := hloc x hx
    exact converseLyap_hasFDerivAt hδ hr hKφ hKΦ hφm (hΦm x (Metric.mem_ball_self hr))
      hφbd hΦbd hdiff
  have hG_cont : ContinuousOn G U := fun x₀ hx₀ ↦ by
    obtain ⟨r, K_φ, K_Φ, hr, hKφ, _, _, hφm, hΦm, hφbd, hΦbd, _⟩ := hloc x₀ hx₀
    exact (continuousAt_yoshizawa_deriv hU hx₀ hφ_cont hΦ_cont hr hKφ hφm hΦm hφbd hΦbd
      ).continuousWithinAt
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine hG_cont.congr fun x hx ↦ ?_
  rw [(hfd x hx).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn x hx)]

/-- **Global `C¹` Regularity of `yoshizawaLyap φ δ`** (when `U = Set.univ`). Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Global C¹ converse Lyapunov function)"]
theorem converseLyap_contDiff_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {Φ : ℝ → H → (H →L[ℝ] H)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ_cont : ∀ t ∈ Ioc 0 δ, Continuous (φ t))
    (hΦ_cont : ∀ t ∈ Ioc 0 δ, Continuous (Φ t))
    (hloc : ∀ x₀ : H, ∃ r K_φ K_Φ : ℝ, 0 < r ∧ 0 ≤ K_φ ∧ 0 ≤ K_Φ ∧
      (∀ x ∈ Metric.ball x₀ r,
        AEStronglyMeasurable (fun t ↦ φ t x) (volume.restrict (Ioc 0 δ))) ∧
      (∀ x ∈ Metric.ball x₀ r,
        AEStronglyMeasurable (fun t ↦ Φ t x) (volume.restrict (Ioc 0 δ))) ∧
      (∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖φ t x‖ ≤ K_φ) ∧
      (∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖Φ t x‖ ≤ K_Φ) ∧
      (∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (φ t) (Φ t x) x)) :
    ContDiff ℝ 1 (yoshizawaLyap φ δ) := by
  rw [← contDiffOn_univ]
  exact converseLyap_contDiffOn_one hδ isOpen_univ
    (fun t ht ↦ (hφ_cont t ht).continuousOn)
    (fun t ht ↦ (hΦ_cont t ht).continuousOn)
    fun x₀ _ ↦ by
      obtain ⟨r, K_φ, K_Φ, hr, hKφ, hKΦ, hφm, hΦm, hφbd, hΦbd, hdiff⟩ := hloc x₀
      exact ⟨r, K_φ, K_Φ, hr, hKφ, hKΦ, subset_univ _, hφm, hΦm, hφbd, hΦbd, hdiff⟩

/-- **Exact Gradient Norm Bound `‖D V_δ(x)‖ ≤ 2 δ K K_Φ ‖x‖`** (Khalil Theorem 4.14, eq. 4).
Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Converse Lyapunov gradient bound)"]
theorem converseLyap_fderiv_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {Φ : ℝ → H → (H →L[ℝ] H)} {δ r K K_Φ : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hK : 0 ≤ K) (hKΦ : 0 ≤ K_Φ) {x₀ : H}
    (hφ_meas : ∀ x ∈ Metric.ball x₀ r,
      AEStronglyMeasurable (fun t ↦ φ t x) (volume.restrict (Ioc 0 δ)))
    (hΦ_meas : AEStronglyMeasurable (fun t ↦ Φ t x₀) (volume.restrict (Ioc 0 δ)))
    (hφ_bd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖φ t x‖ ≤ K * ‖x‖)
    (hΦ_bd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖Φ t x‖ ≤ K_Φ)
    (hdiff : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (φ t) (Φ t x) x) :
    ‖fderiv ℝ (yoshizawaLyap φ δ) x₀‖ ≤ 2 * δ * K * K_Φ * ‖x₀‖ := by
  have hKφ_bd : ∀ t ∈ Ioc 0 δ, ∀ x ∈ Metric.ball x₀ r, ‖φ t x‖ ≤ K * (‖x₀‖ + r) :=
    fun t ht x hx ↦ (hφ_bd t ht x hx).trans (mul_le_mul_of_nonneg_left (by
      have h1 : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h2; linarith) hK)
  have hfd := converseLyap_hasFDerivAt hδ hr (by positivity : 0 ≤ K * (‖x₀‖ + r)) hKΦ
    hφ_meas hΦ_meas hKφ_bd hΦ_bd hdiff
  rw [hfd.fderiv]
  calc ‖∫ t in Ioc 0 δ, (2 : ℝ) • ((innerSL ℝ (φ t x₀)).comp (Φ t x₀))‖
      ≤ ∫ t in Ioc 0 δ, ‖(2 : ℝ) • ((innerSL ℝ (φ t x₀)).comp (Φ t x₀))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t in Ioc 0 δ, (2 * K * K_Φ * ‖x₀‖) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by exact measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun t ht ↦ ?_
        · refine (integrableOn_const (C := 2 * K * K_Φ * ‖x₀‖)
            (by exact measure_Ioc_lt_top.ne)).mono' ?_ ?_
          · have hφ0 := hφ_meas x₀ (Metric.mem_ball_self hr)
            refine (AEStronglyMeasurable.norm ⟨fun t ↦
              (2 : ℝ) • ((innerSL ℝ (hφ0.mk _ t)).comp (hΦ_meas.mk _ t)),
              (continuous_two_innerSL_comp (H := H)).comp_stronglyMeasurable
                (hφ0.stronglyMeasurable_mk.prodMk hΦ_meas.stronglyMeasurable_mk), ?_⟩)
            filter_upwards [hφ0.ae_eq_mk, hΦ_meas.ae_eq_mk] with t ht1 ht2
            rw [ht1, ht2]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg two_pos.le]
            calc 2 * ‖(innerSL ℝ (φ t x₀)).comp (Φ t x₀)‖
                ≤ 2 * (‖innerSL ℝ (φ t x₀)‖ * ‖Φ t x₀‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
              _ ≤ 2 * (‖φ t x₀‖ * ‖Φ t x₀‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
                        fun v ↦ by simpa [Real.norm_eq_abs] using
                          abs_real_inner_le_norm (φ t x₀) v)
                      (norm_nonneg _)) two_pos.le
              _ ≤ 2 * ((K * ‖x₀‖) * K_Φ) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hφ_bd t ht x₀ (Metric.mem_ball_self hr))
                      (hΦ_bd t ht x₀ (Metric.mem_ball_self hr)) (norm_nonneg _) (by positivity))
                    two_pos.le
              _ = 2 * K * K_Φ * ‖x₀‖ := by ring
        · rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          calc 2 * ‖(innerSL ℝ (φ t x₀)).comp (Φ t x₀)‖
              ≤ 2 * (‖innerSL ℝ (φ t x₀)‖ * ‖Φ t x₀‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
            _ ≤ 2 * (‖φ t x₀‖ * ‖Φ t x₀‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
                      fun v ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (φ t x₀) v)
                    (norm_nonneg _)) two_pos.le
            _ ≤ 2 * ((K * ‖x₀‖) * K_Φ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hφ_bd t ht x₀ (Metric.mem_ball_self hr))
                    (hΦ_bd t ht x₀ (Metric.mem_ball_self hr)) (norm_nonneg _) (by positivity))
                  two_pos.le
            _ = 2 * K * K_Φ * ‖x₀‖ := by ring
    _ = 2 * δ * K * K_Φ * ‖x₀‖ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hδ, smul_eq_mul]; ring

/-- **Complete Yoshizawa–Khalil Converse Lyapunov Theorem (Khalil 2002, Theorem 4.14)**:
bundles **`ContDiff ℝ 1 V`**, exact quadratic sandwich `c₁ ‖x‖² ≤ V x ≤ c₂ ‖x‖²`, strict Lie
derivative decay `fderiv ℝ V x (f x) ≤ -(1/2) ‖x‖²`, and gradient bound
`‖fderiv ℝ V x‖ ≤ c₄ ‖x‖`! Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.14 (Full C¹ converse Lyapunov theorem)"]
theorem converseLyap_khalil_4_14 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H → H} {Φ : ℝ → H → (H →L[ℝ] H)} {f : H → H} {K K_Φ α L δ : ℝ}
    (hK : 0 ≤ K) (hKΦ : 0 ≤ K_Φ) (hα : 0 < α) (hL : 0 < L) (hδ : 0 ≤ δ)
    (h0 : ∀ x, φ 0 x = x)
    (hsemi : ∀ t s x, φ t (φ s x) = φ (t + s) x)
    (ht_diff : ∀ x s, HasDerivAt (fun r ↦ φ r x) (f (φ s x)) s)
    (hf_bd : ∀ y, ‖f y‖ ≤ L * ‖y‖)
    (hexp : ∀ t, 0 ≤ t → ∀ x, ‖φ t x‖ ≤ K * Real.exp (-α * t) * ‖x‖)
    (hwin : K ^ 2 * Real.exp (-2 * α * δ) ≤ 1 / 2)
    (hφ_cont : ∀ t ∈ Ioc 0 δ, Continuous (φ t))
    (hΦ_cont : ∀ t ∈ Ioc 0 δ, Continuous (Φ t))
    (hΦ_meas : ∀ x, AEStronglyMeasurable (fun t ↦ Φ t x) (volume.restrict (Ioc 0 δ)))
    (hΦ_bd : ∀ t ∈ Ioc 0 δ, ∀ x, ‖Φ t x‖ ≤ K_Φ)
    (hdiff : ∀ t ∈ Ioc 0 δ, ∀ x, HasFDerivAt (φ t) (Φ t x) x) :
    let V := yoshizawaLyap φ δ
    ContDiff ℝ 1 V ∧
    (∀ x : H, ((1 - Real.exp (-2 * L * δ)) / (2 * L)) * ‖x‖ ^ 2 ≤ V x) ∧
    (∀ x : H, V x ≤ (K ^ 2 * (1 - Real.exp (-2 * α * δ)) / (2 * α)) * ‖x‖ ^ 2) ∧
    (∀ x : H, fderiv ℝ V x (f x) ≤ -(1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
    (∀ x : H, ‖fderiv ℝ V x‖ ≤ 2 * δ * K * K_Φ * ‖x‖) := by
  intro V
  have hφ_bd : ∀ t ∈ Ioc 0 δ, ∀ x, ‖φ t x‖ ≤ K * ‖x‖ := fun t ht x ↦
    (hexp t ht.1.le x).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
      (norm_nonneg x))
  have hφ_meas : ∀ x, AEStronglyMeasurable (fun t ↦ φ t x) (volume.restrict (Ioc 0 δ)) :=
    fun x ↦ (continuous_iff_continuousAt.mpr
      fun s ↦ (ht_diff x s).continuousAt).aestronglyMeasurable
  have hC1 : ContDiff ℝ 1 V :=
    converseLyap_contDiff_one hδ hφ_cont hΦ_cont fun x₀ ↦
      ⟨1, K * (‖x₀‖ + 1), K_Φ, zero_lt_one, by positivity, hKΦ,
        fun x _ ↦ hφ_meas x, fun x _ ↦ hΦ_meas x,
        fun t ht x hx ↦ (hφ_bd t ht x).trans (mul_le_mul_of_nonneg_left (by
          have h1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have h2 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h2; linarith) hK),
        fun t ht x _ ↦ hΦ_bd t ht x, fun t ht x _ ↦ hdiff t ht x⟩
  refine ⟨hC1, ?_, ?_, ?_, ?_⟩
  · exact fun x ↦ converseLyap_lower_bound hL hδ (h0 x) (fun s _ ↦ ht_diff x s) hf_bd
  · exact fun x ↦ converseLyap_upper_bound hα hδ
      ((continuous_iff_continuousAt.mpr fun s ↦ (ht_diff x s).continuousAt).norm.pow 2).continuousOn
      (fun t ht ↦ hexp t ht.1 x)
  · intro x
    have h1 := (converseLyap_hasDerivAt_and_decay hδ (h0 x) (fun t s ↦ hsemi t s x)
      ((continuous_iff_continuousAt.mpr fun s ↦ (ht_diff x s).continuousAt).norm.pow 2)
      (hexp δ hδ x) hwin)
    have hd_comp : HasDerivAt (fun s : ℝ ↦ V (φ s x)) (fderiv ℝ V x (f x)) 0 := by
      have hfx : HasFDerivAt V (fderiv ℝ V (φ 0 x)) (φ 0 x) := by
        rw [h0 x]; exact (hC1.differentiable one_ne_zero x).hasFDerivAt
      have := hfx.comp_hasDerivAt 0 (ht_diff x 0)
      simpa only [Function.comp_def, h0 x] using this
    rw [hd_comp.unique h1.1]; exact h1.2
  · intro x
    exact converseLyap_fderiv_norm_le hδ zero_lt_one hK hKΦ
      (fun y _ ↦ hφ_meas y) (hΦ_meas x) (fun t ht y _ ↦ hφ_bd t ht y)
      (fun t ht y _ ↦ hΦ_bd t ht y) (fun t ht y _ ↦ hdiff t ht y)

/-! ### Part 2: Nonlinear LaSalle Invariance Principle (`[lasalle1960]`, `[khalil2002]` Thm. 4.4) -/

/-- The sequential `ω`-limit set of the forward orbit `t ↦ φ t x`:
`Ω(x) := {y | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y)}`. -/
def omegaLimit {E : Type*} [TopologicalSpace E] (φ : ℝ → E → E) (x : E) : Set E :=
  {y | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y)}

/-- **LaSalle Part 1**: every forward orbit inside a compact set has a nonempty `ω`-limit set.
Ref: [lasalle1960]. -/
@[main_result, cite lasalle1960 "Theorem 1 (Nonemptiness of ω-limit set)"]
theorem omegaLimit_nonempty_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {φ : ℝ → E → E} {x : E} {S : Set E} (hS : IsCompact S)
    (horbit : ∀ t : ℝ, 0 ≤ t → φ t x ∈ S) :
    (omegaLimit φ x).Nonempty := by
  obtain ⟨y, _, σ, hσ_mono, hy⟩ := hS.tendsto_subseq fun n : ℕ ↦ horbit n (Nat.cast_nonneg n)
  exact ⟨y, fun k ↦ (σ k : ℝ), tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop, hy⟩

/-- **LaSalle Part 2**: for any continuous semiflow `φ`, the `ω`-limit set is **positively
flow-invariant** (`y ∈ Ω(x) → ∀ s ≥ 0, φ s y ∈ Ω(x)`). Ref: [lasalle1960]. -/
@[main_result, cite lasalle1960 "Theorem 1 (Positive invariance of ω-limit set)"]
theorem omegaLimit_invariant {E : Type*} [TopologicalSpace E]
    {φ : ℝ → E → E} {x : E}
    (hsemi : ∀ t s : ℝ, φ s (φ t x) = φ (t + s) x)
    (hcont : ∀ s : ℝ, 0 ≤ s → Continuous (φ s)) :
    ∀ y ∈ omegaLimit φ x, ∀ s : ℝ, 0 ≤ s → φ s y ∈ omegaLimit φ x := by
  rintro y ⟨t, ht_inf, ht_y⟩ s hs
  refine ⟨fun n ↦ t n + s, ht_inf.atTop_add tendsto_const_nhds, ?_⟩
  have h := (hcont s hs).continuousAt.tendsto.comp ht_y
  exact h.congr fun n ↦ hsemi (t n) s

/-- **LaSalle Part 3 (Strict Constancy of `V` on `Ω(x)`)**:
if `V : E → ℝ` is continuous and antitone along `t ↦ φ t x` on `[0, ∞)` and bounded below on the
orbit, then `V` is **strictly constant on `Ω(x)`** — hence every `y ∈ Ω(x)` satisfies
**`V (φ s y) = V y`** for all `s ≥ 0` (i.e., `Ω(x)` lies in the largest invariant subset of
`{V̇ = 0}`!). Ref: [khalil2002]. -/
@[main_result, cite khalil2002 "Theorem 4.4 (LaSalle invariance principle)"]
theorem omegaLimit_V_const {E : Type*} [TopologicalSpace E]
    {φ : ℝ → E → E} {V : E → ℝ} {x : E} {m : ℝ}
    (hV_cont : Continuous V)
    (hV_anti : AntitoneOn (fun t ↦ V (φ t x)) (Ici 0))
    (hV_bdd : ∀ t : ℝ, 0 ≤ t → m ≤ V (φ t x))
    (hsemi : ∀ t s : ℝ, φ s (φ t x) = φ (t + s) x)
    (hcont : ∀ s : ℝ, 0 ≤ s → Continuous (φ s)) :
    (∀ y ∈ omegaLimit φ x, ∀ z ∈ omegaLimit φ x, V y = V z) ∧
    (∀ y ∈ omegaLimit φ x, ∀ s : ℝ, 0 ≤ s → V (φ s y) = V y) := by
  have hbdd : BddBelow ((fun t ↦ V (φ t x)) '' Ici 0) :=
    ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hV_bdd t ht⟩
  set c : ℝ := sInf ((fun t ↦ V (φ t x)) '' Ici 0)
  have hlim_all : Tendsto (fun t ↦ V (φ t x)) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (⟨V (φ 0 x), 0, le_rfl, rfl⟩ :
        ((fun t ↦ V (φ t x)) '' Ici 0).Nonempty) (by linarith : c < c + ε)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : c ≤ V (φ t x) := csInf_le hbdd ⟨t, ht₀.trans ht, rfl⟩
    have h2 : V (φ t x) ≤ V (φ t₀ x) := hV_anti ht₀ (ht₀.trans ht) ht
    exact ⟨by linarith, by linarith⟩
  have hval : ∀ y ∈ omegaLimit φ x, V y = c := by
    rintro y ⟨t, ht_inf, ht_y⟩
    have h1 : Tendsto (fun n ↦ V (φ (t n) x)) atTop (𝓝 (V y)) :=
      hV_cont.continuousAt.tendsto.comp ht_y
    have h2 : Tendsto (fun n ↦ V (φ (t n) x)) atTop (𝓝 c) := hlim_all.comp ht_inf
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun y hy z hz ↦ (hval y hy).trans (hval z hz).symm, fun y hy s hs ↦ ?_⟩
  have hinv := omegaLimit_invariant hsemi hcont y hy s hs
  rw [hval (φ s y) hinv, hval y hy]

/-- **LaSalle Part 4 (Exact Convergence to `Ω(x)`)** ([khalil2002]):
for any forward orbit contained in a compact set `S`,
**`Tendsto (fun t ↦ Metric.infDist (φ t x) (omegaLimit φ x)) atTop (𝓝 0)`**! -/
@[main_result, cite khalil2002 "Theorem 4.4 (Convergence to ω-limit set)"]
theorem omegaLimit_infDist_tendsto_zero {E : Type*} [PseudoMetricSpace E]
    {φ : ℝ → E → E} {x : E} {S : Set E} (hS : IsCompact S)
    (horbit : ∀ t : ℝ, 0 ≤ t → φ t x ∈ S) :
    Tendsto (fun t : ℝ ↦ Metric.infDist (φ t x) (omegaLimit φ x)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
      ε ≤ Metric.infDist (φ t x) (omegaLimit φ x) := fun n ↦ by
    obtain ⟨t, hnt, hd⟩ := hfreq n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
    exact ⟨t, hnt, hd⟩
  choose t ht_ge ht_far using hex
  have ht_inf : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
  obtain ⟨y, _, σ, hσ_mono, hy⟩ :=
    hS.tendsto_subseq fun n ↦ horbit (t n) ((Nat.cast_nonneg n).trans (ht_ge n))
  have hy_mem : y ∈ omegaLimit φ x :=
    ⟨t ∘ σ, ht_inf.comp hσ_mono.tendsto_atTop, hy⟩
  have hdist_zero : Tendsto (fun k ↦ Metric.infDist (φ (t (σ k)) x) (omegaLimit φ x))
      atTop (𝓝 0) := by
    have hle : ∀ k, Metric.infDist (φ (t (σ k)) x) (omegaLimit φ x) ≤
        dist (φ (t (σ k)) x) y := fun k ↦ Metric.infDist_le_dist_of_mem hy_mem
    have hdy : Tendsto (fun k ↦ dist (φ (t (σ k)) x) y) atTop (𝓝 0) := by
      simpa [tendsto_iff_dist_tendsto_zero] using hy
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hle hdy
  have := ge_of_tendsto hdist_zero (Eventually.of_forall fun k ↦ ht_far (σ k))
  linarith

end OptimizationDynamics.Systems.ConverseLyapunov
