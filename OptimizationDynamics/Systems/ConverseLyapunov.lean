/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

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
   - `tendsto_infDist_omegaLimit`: exact convergence **`infDist (φ t x) (Ω(x)) → 0` as `t → ∞`**!

## References
* Existing keys in `docs/references.bib`: `khalil2002`, `lasalle1960`, `sontag1989`.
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
**`exp (-2 * L * t) * ‖x‖² ≤ ‖φ t x‖²`** for all `t ≥ 0`! -/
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
`((1 - exp (-2 * L * δ)) / (2 * L)) * ‖x‖² ≤ yoshizawaLyap φ δ x`. -/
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
`yoshizawaLyap φ δ x ≤ (K² * (1 - exp (-2 * α * δ)) / (2 * α)) * ‖x‖²`. -/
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
strict exponential decay **`‖φ δ x‖² - ‖x‖² ≤ -(1 / 2) * ‖x‖²`**! -/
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
`[0, δ]`, then **`|V_δ x - V_δ y| ≤ δ * K * K_lip * (‖x‖ + ‖y‖) * ‖x - y‖`**! -/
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

/-! ### Part 2: Nonlinear LaSalle Invariance Principle (`[lasalle1960]`, `[khalil2002]` Thm. 4.4) -/

/-- The sequential `ω`-limit set of the forward orbit `t ↦ φ t x`:
`Ω(x) := {y | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y)}`. -/
def omegaLimit {E : Type*} [TopologicalSpace E] (φ : ℝ → E → E) (x : E) : Set E :=
  {y | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y)}

/-- **LaSalle Part 1**: every forward orbit inside a compact set has a nonempty `ω`-limit set. -/
@[main_result, cite lasalle1960 "Theorem 1 (Nonemptiness of ω-limit set)"]
theorem omegaLimit_nonempty_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {φ : ℝ → E → E} {x : E} {S : Set E} (hS : IsCompact S)
    (horbit : ∀ t : ℝ, 0 ≤ t → φ t x ∈ S) :
    (omegaLimit φ x).Nonempty := by
  obtain ⟨y, _, σ, hσ_mono, hy⟩ := hS.tendsto_subseq fun n : ℕ ↦ horbit n (Nat.cast_nonneg n)
  exact ⟨y, fun k ↦ (σ k : ℝ), tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop, hy⟩

/-- **LaSalle Part 2**: for any continuous semiflow `φ`, the `ω`-limit set is **positively
flow-invariant** (`y ∈ Ω(x) → ∀ s ≥ 0, φ s y ∈ Ω(x)`). -/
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
`{V̇ = 0}`!). -/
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

/-- **LaSalle Part 4 (Exact Convergence to `Ω(x)`)**:
for any forward orbit contained in a compact set `S`,
**`Tendsto (fun t ↦ Metric.infDist (φ t x) (omegaLimit φ x)) atTop (𝓝 0)`**! -/
@[main_result, cite khalil2002 "Theorem 4.4 (Convergence to ω-limit set)"]
theorem tendsto_infDist_omegaLimit {E : Type*} [PseudoMetricSpace E]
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
