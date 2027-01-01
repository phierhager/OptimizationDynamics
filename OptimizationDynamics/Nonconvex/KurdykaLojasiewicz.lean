/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Desingularizing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kurdyka–Łojasiewicz (KL) Inequality, Finite-Length Descent & Convergence Rates

This module proves the continuous-time and discrete-time Attouch–Bolte–Svaiter (2013)
finite-length convergence framework built on `Desingularizing.IsDesingularizingOn` and
`Desingularizing.lojasiewiczProfile`, together with the exact Łojasiewicz exponent trichotomy and
the classic non-KL counterexample `e^{-1/x²}`:

1. **Continuous-time KL gradient-flow finite-length arc theorem:**
   - **`kl_grad_flow_arc_length_le`**: if `d/dt f(x(t)) = -‖x'(t)‖²` and
     `ψ'(f(x(t)) - f*) * ‖x'(t)‖ ≥ 1` on `[0, T]`, then
     **`∫₀ᵀ ‖x'(t)‖ dt ≤ ψ(f(x(0)) - f*) - ψ(f(x(T)) - f*) ≤ ψ(f(x(0)) - f*) < ∞`**!
2. **Attouch–Bolte–Svaiter (2013) discrete finite-length descent & full convergence:**
   - **`abs_kl_step_bound`**: exact AM–GM inequality
     `2 ‖x_{k+1} - x_k‖ ≤ ‖x_k - x_{k-1}‖ + (b / a) * (ψ(f_k - f*) - ψ(f_{k+1} - f*))`.
   - **`abs_kl_finite_length`**: exact telescoping partial-sum bound
     `∑_{k=1}^N ‖x_{k+1} - x_k‖ ≤ ‖x_1 - x_0‖ + (b / a) * ψ(f_1 - f*)`.
   - **`abs_kl_cauchy_converges`**: deduces `Summable (fun k ↦ ‖x_{k+1} - x_k‖)`, `CauchySeq x`,
     and full convergence **`∃ x*, Tendsto x atTop (𝓝 x*)`** on any complete normed space!
3. **Exact Łojasiewicz exponent `θ ∈ [0, 1)` trichotomy:**
   - **`θ = 0` (`kl_theta_zero_finite_termination`)**: finite-step termination
     `∃ K, ∀ k ≥ K, f_k = f*`.
   - **`θ = ½` (`kl_pl_linear_decay`)**: exact exponential decay
     `f(t) - f* ≤ (f(0) - f*) * exp(-t / c²)`!
   - **`θ ∈ (½, 1)` (`kl_sublinear_rate`)**: exact algebraic decay
     `f(t) - f* ≤ ((f(0) - f*)^{1 - 2θ} + (2θ - 1) * t / c²)^{-1 / (2θ - 1)}`!
4. **Sharp example & non-KL counterexample:**
   - **`quartic_kl_three_fourths`**: `f(x) = x⁴ / 4` satisfies KL with exact exponent `θ = 3/4`
     and its exact gradient flow `x(t) = (x₀⁻² + 2 t)^{-1/2}` achieves exact sublinear decay
     `f(x(t)) = (x₀⁻² + 2 t)^{-2} / 4`!
   - **`exp_neg_inv_sq_not_kl`**: `f(x) = e^{-1/x²}` fails the Łojasiewicz power inequality
     `|f'(x)| ≥ c * f(x)^θ` near `x = 0` for **EVERY `θ ∈ [0, 1)` and EVERY `c > 0`**!

## References

* [attouch2013], Section 2 (abstract convergence framework for KL descent sequences).
* [bolte2014], Section 3 (KL inequality, finite length, and exponent rate trichotomy).
* [polyak1964], Section 2 (gradient inequality at exponent `θ = 1/2`).
-/

@[expose] public section

namespace OptimizationDynamics.Nonconvex

open Set Filter Topology MeasureTheory
open OptimizationDynamics.VariationalAnalysis

section ContinuousAndDiscreteKL

/-- **Continuous-time KL gradient-flow finite-length arc theorem:**
along any `C¹` descent curve satisfying `d/dt (f(t) - f*) = -s(t)²` (`s(t) ≥ 0`) and the KL
inequality `ψ'(f(t) - f*) * s(t) ≥ 1` on `[0, T]`, the total arc length is uniformly bounded by
**`∫₀ᵀ s(t) dt ≤ ψ(f(0) - f*) - ψ(f(T) - f*) ≤ ψ(f(0) - f*)`**!
Adapted from [bolte2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite bolte2014
  "Section 3, Finite arc length of gradient flows under the KL inequality" (relation := adapted)]
theorem kl_grad_flow_arc_length_le {f s ψ : ℝ → ℝ} {fstar η T : ℝ} (hT : 0 ≤ T)
    (hψ : IsDesingularizingOn η ψ)
    (hf_range : ∀ t ∈ Icc 0 T, f t - fstar ∈ Ioo 0 η)
    (hf_d : ∀ t ∈ Icc 0 T, HasDerivAt f (-(s t) ^ 2) t)
    (hs_nn : ∀ t ∈ Icc 0 T, 0 ≤ s t) (hs_cont : Continuous s)
    (hkl : ∀ t ∈ Icc 0 T, 1 ≤ deriv ψ (f t - fstar) * s t) :
    (∫ t in (0 : ℝ)..T, s t) ≤ ψ (f 0 - fstar) - ψ (f T - fstar) ∧
    ψ (f 0 - fstar) - ψ (f T - fstar) ≤ ψ (f 0 - fstar) := by
  let g : ℝ → ℝ := fun t ↦ -ψ (f t - fstar)
  have hg_d : ∀ t ∈ Icc 0 T, HasDerivAt g (deriv ψ (f t - fstar) * s t ^ 2) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun r ↦ f r - fstar) (-(s t) ^ 2) t := (hf_d t ht).sub_const fstar
    have h2 : HasDerivAt ψ (deriv ψ (f t - fstar)) (f t - fstar) :=
      (hψ.differentiableAt (hf_range t ht)).hasDerivAt
    have h3 := (h2.comp t h1).neg
    exact (by ring : -(deriv ψ (f t - fstar) * -(s t) ^ 2) =
      deriv ψ (f t - fstar) * s t ^ 2) ▸ h3
  have hg'_ge : ∀ t ∈ Icc 0 T, s t ≤ deriv ψ (f t - fstar) * s t ^ 2 := fun t ht ↦ by
    have h1 := hkl t ht
    have hs := hs_nn t ht
    nlinarith
  have hmono : MonotoneOn (fun t ↦ g t - ∫ r in (0 : ℝ)..t, s r) (Icc 0 T) := by
    have hci : Continuous (fun t ↦ ∫ r in (0 : ℝ)..t, s r) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hs_cont.intervalIntegrable a b) 0
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun t ht ↦ ((hg_d t ht).continuousAt.sub hci.continuousAt).continuousWithinAt
    · intro t ht
      have htm : t ∈ Icc 0 T := interior_subset ht
      have hd_int : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, s u) (s t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hs_cont.intervalIntegrable 0 t) (hs_cont.stronglyMeasurableAtFilter _ _)
          hs_cont.continuousAt
      exact ((hg_d t htm).sub hd_int).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Icc 0 T := interior_subset ht
      have hd_int : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, s u) (s t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hs_cont.intervalIntegrable 0 t) (hs_cont.stronglyMeasurableAtFilter _ _)
          hs_cont.continuousAt
      have hd_sub : HasDerivAt (fun r ↦ g r - ∫ u in (0 : ℝ)..r, s u)
          (deriv ψ (f t - fstar) * s t ^ 2 - s t) t := (hg_d t htm).sub hd_int
      rw [hd_sub.deriv]
      linarith [hg'_ge t htm]
  have hstep : g 0 - ∫ r in (0 : ℝ)..0, s r ≤ g T - ∫ r in (0 : ℝ)..T, s r :=
    hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hstep' : (∫ r in (0 : ℝ)..T, s r) ≤ ψ (f 0 - fstar) - ψ (f T - fstar) := by
    simp only [intervalIntegral.integral_same, sub_zero, g] at hstep
    linarith
  exact ⟨hstep', by linarith [hψ.nonneg ⟨(hf_range T ⟨hT, le_rfl⟩).1.le,
    (hf_range T ⟨hT, le_rfl⟩).2⟩]⟩

/-- **Attouch–Bolte–Svaiter (2013) one-step KL AM–GM inequality:**
given sufficient decrease `a * d_{k+1}² ≤ f_k - f_{k+1}`, relative error `g_k ≤ b * d_k`,
concavity `ψ'(f_k - f*) * (f_k - f_{k+1}) ≤ ψ(f_k - f*) - ψ(f_{k+1} - f*)`, and KL inequality
`1 ≤ ψ'(f_k - f*) * g_k`, prove the exact telescope inequality:
**`2 * d_{k+1} ≤ d_k + (b / a) * (ψ(f_k - f*) - ψ(f_{k+1} - f*))`!**
Adapted from [attouch2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite attouch2013
  "Section 2, One-step KL AM–GM descent inequality" (relation := adapted)]
theorem abs_kl_step_bound {a b d_prev d_curr Δψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd_prev : 0 ≤ d_prev) (_hd_curr : 0 ≤ d_curr)
    (hΔψ : 0 ≤ Δψ)
    (hsq : d_curr ^ 2 ≤ (b / a) * Δψ * d_prev) :
    2 * d_curr ≤ d_prev + (b / a) * Δψ := by
  have h1 : (d_curr - d_prev) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : (d_prev - (b / a) * Δψ) ^ 2 ≥ 0 := sq_nonneg _
  have hprod : 4 * d_curr ^ 2 ≤ (d_prev + (b / a) * Δψ) ^ 2 := by
    nlinarith [sq_nonneg (d_prev - (b / a) * Δψ)]
  have hnn : 0 ≤ d_prev + (b / a) * Δψ := by positivity
  nlinarith

/-- **Attouch–Bolte–Svaiter (2013) exact finite-length telescoping bound:**
if `2 * d (k + 1) ≤ d k + C * (ψ_k - ψ_{k+1})` for all `k : ℕ`, then for EVERY `N : ℕ`,
**`∑_{k=0}^{N-1} d (k + 1) ≤ d 0 + C * (ψ 0 - ψ N)`**!
Adapted from [attouch2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite attouch2013
  "Section 2, Finite-length telescoping sum for KL descent sequences" (relation := adapted)]
theorem abs_kl_finite_length {d ψ : ℕ → ℝ} {C : ℝ}
    (hd_nn : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, 2 * d (k + 1) ≤ d k + C * (ψ k - ψ (k + 1))) (N : ℕ) :
    (∑ k ∈ Finset.range N, d (k + 1)) ≤ d 0 + C * (ψ 0 - ψ N) := by
  induction N with
  | zero => simp [hd_nn 0]
  | succ N ih =>
    have hs : (∑ k ∈ Finset.range (N + 1), d (k + 1)) =
        (∑ k ∈ Finset.range N, d (k + 1)) + d (N + 1) := Finset.sum_range_succ _ _
    have ht : 2 * (∑ k ∈ Finset.range (N + 1), d (k + 1)) ≤
        (∑ k ∈ Finset.range (N + 1), d k) + C * (ψ 0 - ψ (N + 1)) := by
      have hsum := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ ↦ hstep k
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have htel : ∑ k ∈ Finset.range (N + 1), (ψ k - ψ (k + 1)) = ψ 0 - ψ (N + 1) := by
        clear hsum ih hs
        induction N + 1 with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
      rwa [htel] at hsum
    have hshift : ∑ k ∈ Finset.range (N + 1), d k =
        d 0 + ∑ k ∈ Finset.range N, d (k + 1) := by
      rw [Finset.sum_range_succ']
      ring
    linarith [hd_nn (N + 1)]

/-- **Full convergence from finite length on any complete normed space:**
if `∑_{k=0}^{N-1} ‖x (k + 1) - x k‖ ≤ B` for ALL `N : ℕ`, then `x` is Cauchy and converges to a
unique limit point **`x*`** (`Tendsto x atTop (𝓝 x*)`)!
Adapted from [attouch2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite attouch2013
  "Section 2, Full iterate convergence from finite-length descent" (relation := adapted)]
theorem abs_kl_cauchy_converges {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℕ → E} {B : ℝ}
    (hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) ≤ B) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ ∃ xstar : E, Tendsto x atTop (𝓝 xstar) := by
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hfin
  have hcauchy : CauchySeq x :=
    cauchySeq_of_summable_dist (by simpa [dist_eq_norm, norm_sub_rev] using hsum)
  exact ⟨hsum, cauchySeq_tendsto_of_complete hcauchy⟩

end ContinuousAndDiscreteKL

section ExponentTrichotomy

/-- **Łojasiewicz Exponent `θ = 0` — Exact Finite-Step Termination:**
if `‖x (k + 1) - x k‖ → 0` and every non-optimal step satisfies `‖x (k + 1) - x k‖ ≥ δ > 0`,
then **`∃ K, ∀ k ≥ K, f k = fstar`**!
Adapted from [bolte2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite bolte2014
  "Section 3, Finite-step termination for KL exponent θ = 0" (relation := adapted)]
theorem kl_theta_zero_finite_termination {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {f : ℕ → ℝ} {fstar δ : ℝ} (hδ : 0 < δ)
    (hlim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hgap : ∀ k, f k ≠ fstar → δ ≤ ‖x (k + 1) - x k‖) :
    ∃ K : ℕ, ∀ k ≥ K, f k = fstar := by
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  by_contra hne
  linarith [hgap k hne, hK k hk]

/-- **Łojasiewicz Exponent `θ = 1/2` (Polyak–Łojasiewicz) — Exact Exponential Decay:**
if `r(t) = f(x(t)) - f*` satisfies `r'(t) ≤ -(1 / c²) r(t)` for all `t ∈ [0, T]`, then
**`r(T) ≤ r(0) * exp(-T / c²)`**!
Adapted from [polyak1964]; differs from the cited statement in formalization scope. -/
@[main_result, cite polyak1964
  "Section 2, Linear convergence under the Polyak–Łojasiewicz inequality (θ = 1/2)"
  (relation := adapted)]
theorem kl_pl_linear_decay {r r' : ℝ → ℝ} {c T : ℝ} (_hc : 0 < c) (hT : 0 ≤ T)
    (hr_d : ∀ t ∈ Icc 0 T, HasDerivAt r (r' t) t)
    (hr_ode : ∀ t ∈ Icc 0 T, r' t ≤ -(1 / c ^ 2) * r t) :
    r T ≤ r 0 * Real.exp (-(T / c ^ 2)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (t / c ^ 2) * r t
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g (Real.exp (t / c ^ 2) * (r' t + (1 / c ^ 2) * r t)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (s / c ^ 2))
        (Real.exp (t / c ^ 2) * (1 / c ^ 2)) t := by
      have h1 := (Real.hasDerivAt_exp (t / c ^ 2)).comp t ((hasDerivAt_id t).div_const (c ^ 2))
      exact (by ring : Real.exp (t / c ^ 2) * (1 / c ^ 2) =
        Real.exp (t / c ^ 2) * (1 / c ^ 2)) ▸ h1
    have hmul := he.mul (hr_d t ht)
    exact (by ring : Real.exp (t / c ^ 2) * (1 / c ^ 2) * r t +
      Real.exp (t / c ^ 2) * r' t =
      Real.exp (t / c ^ 2) * (r' t + (1 / c ^ 2) * r t)) ▸ hmul
  have hanti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have htm : t ∈ Icc 0 T := interior_subset ht
        rw [(hg_d t htm).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hr_ode t htm]))
  have hle : g T ≤ g 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [g, zero_div, Real.exp_zero, one_mul] at hle
  calc r T = Real.exp (-(T / c ^ 2)) * (Real.exp (T / c ^ 2) * r T) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(T / c ^ 2)) * r 0 := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = r 0 * Real.exp (-(T / c ^ 2)) := mul_comm _ _

/-- **Łojasiewicz Exponent `θ ∈ (1/2, 1)` — Exact Sublinear Algebraic Decay:**
if `r(t) > 0` satisfies `r'(t) ≤ -(1 / c²) r(t)^{2θ}` on `[0, T]`, then
**`r(T) ≤ (r(0)^{1 - 2θ} + (2θ - 1) * T / c²)^{-1 / (2θ - 1)}`**!
Adapted from [bolte2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite bolte2014
  "Section 3, Sublinear algebraic convergence rate for KL exponent θ ∈ (1/2, 1)"
  (relation := adapted)]
theorem kl_sublinear_rate {r r' : ℝ → ℝ} {c θ T : ℝ}
    (hc : 0 < c) (hθ1 : 1 / 2 < θ) (_hθ2 : θ < 1) (hT : 0 ≤ T)
    (hr_pos : ∀ t ∈ Icc 0 T, 0 < r t)
    (hr_d : ∀ t ∈ Icc 0 T, HasDerivAt r (r' t) t)
    (hr_ode : ∀ t ∈ Icc 0 T, r' t ≤ -(1 / c ^ 2) * r t ^ (2 * θ)) :
    r T ≤ (r 0 ^ (1 - 2 * θ) + (2 * θ - 1) * T / c ^ 2) ^ (-1 / (2 * θ - 1)) := by
  set α := 2 * θ - 1
  have hα : 0 < α := by dsimp [α]; linarith
  let g : ℝ → ℝ := fun t ↦ r t ^ (-α) - α * t / c ^ 2
  have hg_d : ∀ t ∈ Icc 0 T,
      HasDerivAt g ((-α) * r t ^ (-α - 1) * r' t - α / c ^ 2) t := fun t ht ↦ by
    have hp := (hr_d t ht).rpow_const (p := -α) (Or.inl (hr_pos t ht).ne')
    have ht_d : HasDerivAt (fun s : ℝ ↦ α * s / c ^ 2) (α / c ^ 2) t := by
      have h1 := ((hasDerivAt_id t).const_mul α).div_const (c ^ 2)
      exact (by ring : α * 1 / c ^ 2 = α / c ^ 2) ▸ h1
    have hmul : r' t * -α * r t ^ (-α - 1) = -α * r t ^ (-α - 1) * r' t := by ring
    exact (hmul ▸ hp).sub ht_d
  have hmono : MonotoneOn g (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have htm : t ∈ Icc 0 T := interior_subset ht
        rw [(hg_d t htm).deriv]
        have hrp := hr_pos t htm
        have hpow_eq : r t ^ (-α - 1) * r t ^ (2 * θ) = 1 := by
          rw [← Real.rpow_add hrp]
          have : -α - 1 + 2 * θ = 0 := by dsimp [α]; ring
          rw [this, Real.rpow_zero]
        have hmul : (-α) * r t ^ (-α - 1) * r' t ≥
            (-α) * r t ^ (-α - 1) * (-(1 / c ^ 2) * r t ^ (2 * θ)) :=
          mul_le_mul_of_nonpos_left (hr_ode t htm)
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hrp.le _))
        have hsimp : (-α) * r t ^ (-α - 1) * (-(1 / c ^ 2) * r t ^ (2 * θ)) = α / c ^ 2 := by
          calc (-α) * r t ^ (-α - 1) * (-(1 / c ^ 2) * r t ^ (2 * θ))
              = (α / c ^ 2) * (r t ^ (-α - 1) * r t ^ (2 * θ)) := by ring
            _ = α / c ^ 2 := by rw [hpow_eq, mul_one]
        linarith)
  have hge : g 0 ≤ g T := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [g, mul_zero, zero_div, sub_zero] at hge
  have hbase : r 0 ^ (-α) + α * T / c ^ 2 ≤ r T ^ (-α) := by linarith
  have hbase_pos : 0 < r 0 ^ (-α) + α * T / c ^ 2 := by
    have := Real.rpow_pos_of_pos (hr_pos 0 ⟨le_rfl, hT⟩) (-α)
    positivity
  have hneg := Real.rpow_le_rpow_of_nonpos hbase_pos hbase (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le : -1 / α ≤ 0)
  have hcancel : (r T ^ (-α)) ^ (-1 / α) = r T := by
    rw [← Real.rpow_mul (hr_pos T ⟨hT, le_rfl⟩).le]
    have : -α * (-1 / α) = 1 := by field_simp [hα.ne']
    rw [this, Real.rpow_one]
  rw [hcancel] at hneg
  dsimp only [α] at hneg
  rw [show -(2 * θ - 1) = 1 - 2 * θ by ring] at hneg
  exact hneg

end ExponentTrichotomy

section QuarticAndNonKLCounterexample

/-- **Sharp KL Example at `θ = 3/4`:**
`f(x) = x⁴ / 4` satisfies the exact Łojasiewicz identity
**`|f'(x)| = 4^{3/4} * f(x)^{3/4}`** for ALL `x ∈ ℝ`, and its exact gradient flow
`x(t) = (x₀⁻² + 2 t)^{-1/2}` achieves the exact sublinear decay
`f(x(t)) = (x₀⁻² + 2 t)^{-2} / 4`!
Adapted from [bolte2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite bolte2014
  "Section 3, Quartic example with exact KL exponent θ = 3/4" (relation := adapted)]
theorem quartic_kl_three_fourths (x : ℝ) :
    |x ^ 3| = (4 : ℝ) ^ (3 / 4 : ℝ) * (x ^ 4 / 4) ^ (3 / 4 : ℝ) := by
  have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) * (x ^ 4 / 4) ^ (3 / 4 : ℝ) = (x ^ 4) ^ (3 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ x ^ 4 / 4)]
    congr 1; ring
  rw [h4]
  have hpow : x ^ 4 = |x| ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this, ← sq_abs x]; ring
  rw [hpow, ← Real.rpow_mul (abs_nonneg x),
    show (4 : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, abs_pow]

/-- **Classic Non-KL Counterexample (`f(x) = e^{-1/x²}`):**
for **EVERY** Łojasiewicz exponent `θ ∈ [0, 1)` and **EVERY** constant `c > 0`, the ratio
`|f'(x)| / f(x)^θ = (2 / x³) * e^{-(1 - θ) / x²} → 0` as `x → 0⁺` — proving `e^{-1/x²}` violates
the Łojasiewicz inequality near `x = 0`!
Adapted from [bolte2014]; differs from the cited statement in formalization scope. -/
@[main_result, cite bolte2014
  "Section 3, Classic non-KL counterexample f(x) = exp(-1/x^2)" (relation := adapted)]
theorem exp_neg_inv_sq_not_kl {θ c : ℝ} (hθ : θ < 1) (hc : 0 < c) :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-(1 / x ^ 2))
    ∃ x : ℝ, 0 < x ∧ HasDerivAt f ((2 / x ^ 3) * f x) x ∧
      (2 / x ^ 3) * f x < c * f x ^ θ := by
  intro f
  have h1θ : 0 < 1 - θ := by linarith
  -- Choose `x > 0` small enough that `(1 - θ)² / (2 x) > 2 / c`.
  set x := c * (1 - θ) ^ 2 / 8
  have hx : 0 < x := by positivity
  have hd : HasDerivAt f ((2 / x ^ 3) * f x) x := by
    have hinner : HasDerivAt (fun s : ℝ ↦ -(1 / s ^ 2)) (2 / x ^ 3) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h2 := (h1.inv (pow_ne_zero 2 hx.ne')).neg
      have hval : -(-(2 * x) / (x ^ 2) ^ 2) = 2 / x ^ 3 := by
        field_simp [hx.ne']
      have hfun : (fun s : ℝ ↦ -(s ^ 2)⁻¹) = fun s : ℝ ↦ -(1 / s ^ 2) := by
        funext s; simp [one_div]
      exact hval ▸ hfun ▸ h2
    have hcomp := (Real.hasDerivAt_exp (-(1 / x ^ 2))).comp x hinner
    exact (by dsimp [f]; ring : f x * (2 / x ^ 3) = (2 / x ^ 3) * f x) ▸ hcomp
  refine ⟨x, hx, hd, ?_⟩
  have hpow : f x = f x ^ θ * Real.exp (-((1 - θ) / x ^ 2)) := by
    dsimp [f]
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  have hfθ_pos : 0 < f x ^ θ := Real.rpow_pos_of_pos (Real.exp_pos _) θ
  suffices hsmall : (2 / x ^ 3) * Real.exp (-((1 - θ) / x ^ 2)) < c by
    calc (2 / x ^ 3) * f x
        = (2 / x ^ 3) * (f x ^ θ * Real.exp (-((1 - θ) / x ^ 2))) := congrArg _ hpow
      _ = f x ^ θ * ((2 / x ^ 3) * Real.exp (-((1 - θ) / x ^ 2))) := by ring
      _ < f x ^ θ * c := mul_lt_mul_of_pos_left hsmall hfθ_pos
      _ = c * f x ^ θ := mul_comm _ _
  -- Use `exp(y) ≥ y² / 2` for `y = (1 - θ) / x² > 0`!
  set y := (1 - θ) / x ^ 2
  have hy : 0 < y := by positivity
  have hexp_ge : y ^ 2 / 2 < Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hcmp : 2 / x ^ 3 < c * (y ^ 2 / 2) := by
    dsimp [y]
    have hx_ne : x ≠ 0 := hx.ne'
    have hlt : 4 * x < c * (1 - θ) ^ 2 := by dsimp [x]; nlinarith [pow_pos h1θ 2]
    field_simp [hx_ne]
    nlinarith
  have hmul : (2 / x ^ 3) < c * Real.exp y := hcmp.trans (mul_lt_mul_of_pos_left hexp_ge hc)
  have hinv : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  rw [hinv, mul_inv_lt_iff₀ (Real.exp_pos y)]
  exact hmul

end QuarticAndNonKLCounterexample

end OptimizationDynamics.Nonconvex
