/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Exp-concave online convex optimization (`12.05`)

Formalizes `α`-exp-concave loss theory on arbitrary real vector and Hilbert spaces `[hazan2007]`:

* `IsExpConcaveOn`: concavity of `x ↦ exp(-α f x)` on a convex set `K`.
* `exp_concave_directional_curvature_le`: the fundamental directional quadratic lower bound
  `f y ≥ f x + ⟪g, y - x⟫ + (β / 2) ⟪g, y - x⟫²` for `β = (1 / 2) * min (1 / (4 G D)) α` on any
  real Hilbert space `H` (Lemma 3 of `[hazan2007]`).
* `strongly_convex_implies_exp_concave_le`: `μ`-strong convexity with `G`-bounded gradients implies
  `(μ / G²)`-exp-concavity on any real Hilbert space `H`.
* `exp_concave_log_loss_quadratic_lower_bound`: universal affine log-loss `x ↦ -log ⟪a, x⟫` is
  `1`-exp-concave on `{x | 0 < ⟪a, x⟫}` in any real Hilbert space `H`.
* `ewoo_mixable_regret_le`: exact `O((1 / α) log |ι|)` regret of Exponentially Weighted Online
  Optimization (`EWOO`) over any finite dictionary of strategies in any real vector space `E`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.OnlineLearning

/-! ### Part 1: Exp-concavity definition and elementary logarithmic inequality -/

/-- A function `f : E → ℝ` is *`α`-exp-concave* on `K` if `K` is convex and
`x ↦ exp(-α * f x)` is concave on `K`. -/
def IsExpConcaveOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (f : E → ℝ) (K : Set E) : Prop :=
  ConcaveOn ℝ K (fun x ↦ Real.exp (-α * f x))

/-- Elementary quadratic bound: for `u ≥ -1/2`, `u - u² ≤ log (1 + u)`. -/
private lemma sub_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h1 : Real.exp (u - u ^ 2) ≤ 1 + u := by
    by_cases h0 : 0 ≤ u
    · -- On `[0, ∞)`, `e^(u - u²) ≤ 1 + u`
      have hf : ∀ t ∈ Set.Icc (0 : ℝ) u,
          HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2))
            (1 / (1 + t) - (1 - 2 * t)) t := fun t ht ↦ by
        have htpos : 0 < 1 + t := by linarith [ht.1]
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa using hd1.log htpos.ne'
        have hd3 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t :=
          ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by norm_num)
        exact hd2.sub hd3
      have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ 1 / (1 + t) - (1 - 2 * t) := fun t ht ↦ by
        have htpos : 0 < 1 + t := by linarith [ht.1]
        rw [sub_nonneg, le_div_iff₀ htpos]
        nlinarith [sq_nonneg t, ht.1]
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hf t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hf t (Set.Ioo_subset_Icc_self ht)).deriv]
          exact hnonneg t (Set.Ioo_subset_Icc_self ht))
      have hval := hmono (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hval
      exact (Real.le_log_iff_exp_le hpos).mp (by linarith)
    · push Not at h0
      have hf : ∀ t ∈ Set.Icc u 0,
          HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2))
            (1 / (1 + t) - (1 - 2 * t)) t := fun t ht ↦ by
        have htpos : 0 < 1 + t := by linarith [ht.1]
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa using hd1.log htpos.ne'
        have hd3 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t :=
          ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by norm_num)
        exact hd2.sub hd3
      have hnonpos : ∀ t ∈ Set.Icc u 0, 1 / (1 + t) - (1 - 2 * t) ≤ 0 := fun t ht ↦ by
        have htpos : 0 < 1 + t := by linarith [ht.1]
        rw [sub_nonpos, div_le_iff₀ htpos]
        have htm : -(1 / 2 : ℝ) ≤ t := hu.trans ht.1
        nlinarith [ht.2]
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u 0)
        (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hf t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hf t (Set.Ioo_subset_Icc_self ht)).deriv]
          exact hnonpos t (Set.Ioo_subset_Icc_self ht))
      have hval := hanti (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0.le
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hval
      exact (Real.le_log_iff_exp_le hpos).mp (by linarith)
  exact (Real.le_log_iff_exp_le hpos).mpr h1

/-- Elementary quadratic bound: for `|u| ≤ 1/2`, `log (1 + u) ≤ u - u² / 4`. -/
private lemma log_one_add_le_sub_quarter_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.log (1 + u) ≤ u - u ^ 2 / 4 := by
  have h1 : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have h2 : u ≤ 1 / 2 := (abs_le.mp hu).2
  have hderiv : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - (s - s ^ 2 / 4))
        (1 / (1 + t) - (1 - t / 2)) t := fun t ht ↦ by
    have htpos : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using hd1.log htpos.ne'
    have hd3 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 4) (1 - t / 2) t := by
      have := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 4)
      have hfn : (fun s : ℝ ↦ s - s ^ 2 / 4) = id - (fun s : ℝ ↦ s ^ 2 / 4) := rfl
      have hdv : 1 - t / 2 = 1 - ((2 : ℝ) * t ^ (2 - 1)) / 4 := by ring
      rw [hfn, hdv]; exact this
    exact hd2.sub hd3
  by_cases h0 : 0 ≤ u
  · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (1 / 2))
      (fun t ht ↦ (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [ht.1], ht.2.le⟩
        rw [(hderiv t ht').deriv]
        have htpos : 0 < 1 + t := by linarith [ht.1]
        rw [sub_nonpos, div_le_iff₀ htpos]
        nlinarith [ht.1, ht.2.le])
    have hval := hanti (Set.left_mem_Icc.mpr (by norm_num)) ⟨h0, h2⟩ h0
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at hval
    linarith
  · push Not at h0
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 2 : ℝ)) 0)
      (fun t ht ↦ (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨ht.1.le, by linarith [ht.2]⟩
        rw [(hderiv t ht').deriv]
        have htpos : 0 < 1 + t := by linarith [ht.1]
        rw [sub_nonneg, le_div_iff₀ htpos]
        nlinarith [ht.1.le, ht.2])
    have hval := hmono ⟨h1, h0.le⟩ (Set.right_mem_Icc.mpr (by norm_num)) h0.le
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at hval
    linarith

/-! ### Part 2: Directional quadratic lower bound and strong-convexity bridge -/

section HilbertExpConcave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Fundamental quadratic lower bound for exp-concave losses (`12.05`, [hazan2007]).**
On any real Hilbert space `H`, if `f` is `α`-exp-concave on a convex set `K` of diameter `≤ D`,
with `α > 0`, `G > 0`, `D > 0`, and `g` satisfies the supporting-hyperplane condition for
`exp(-α * f)` at `x` with `‖g‖ ≤ G` (in particular, any `g` with `HasGradientAt f g x` when `f` is
differentiable), then for `β = (1 / 2) * min (1 / (4 * G * D)) α` and every `y ∈ K`:
`f x - f y ≤ ⟪g, x - y⟫ - (β / 2) * ⟪g, x - y⟫ ^ 2`.
This differs from [hazan2007] by holding on arbitrary infinite-dimensional real Hilbert spaces `H`
and allowing general supporting gradients. -/
@[main_result, cite hazan2007 "Lemma 3, quadratic lower bound for exp-concave functions"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := regret)
    (rate := "directional quadratic curvature β = min(1/(4GD), α)/2")]
theorem exp_concave_directional_curvature_le {K : Set H} {f : H → ℝ} {α G D : ℝ}
    (hα : 0 < α) (hG : 0 < G) (hD : 0 < D)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    {x y g : H} (hx : x ∈ K) (hy : y ∈ K) (hg : ‖g‖ ≤ G)
    (hsupp : ∀ z ∈ K,
      Real.exp (-α * f z) ≤ Real.exp (-α * f x) * (1 - α * inner ℝ g (z - x))) :
    let β := (1 / 2 : ℝ) * min (1 / (4 * G * D)) α
    f x - f y ≤ inner ℝ g (x - y) - (β / 2) * (inner ℝ g (x - y)) ^ 2 := by
  intro β
  have hβ_pos : 0 < β := by
    dsimp only [β]; positivity
  have hβ_le_α : 2 * β ≤ α := by
    dsimp only [β]
    linarith [min_le_right (1 / (4 * G * D)) α]
  have hβ_le_gd : 2 * β ≤ 1 / (4 * G * D) := by
    dsimp only [β]
    linarith [min_le_left (1 / (4 * G * D)) α]
  -- Apply supporting-hyperplane inequality to `(2β)`-exp-concave function `h = exp(-2β f)`
  have h2β_pos : 0 < 2 * β := by linarith
  have hratio_Ioc : 2 * β / α ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos h2β_pos hα, (div_le_one hα).mpr hβ_le_α⟩
  have hsupp_2β : Real.exp (-(2 * β) * f y) ≤
      Real.exp (-(2 * β) * f x) * (1 - (2 * β) * inner ℝ g (y - x)) := by
    let p : ℝ := 2 * β / α
    have hp0 : 0 < p := hratio_Ioc.1
    have hp1 : p ≤ 1 := hratio_Ioc.2
    have ha_pos : 0 < Real.exp (-α * f y) := Real.exp_pos _
    have hb_pos : 0 < Real.exp (-α * f x) := Real.exp_pos _
    have hstep := hsupp y hy
    have hlin : Real.exp (-α * f y) / Real.exp (-α * f x) ≤ 1 - α * inner ℝ g (y - x) :=
      (div_le_iff₀ hb_pos).mpr (by linarith)
    have h1_pos : 0 < 1 - α * inner ℝ g (y - x) :=
      lt_of_lt_of_le (div_pos ha_pos hb_pos) hlin
    have hrpow : (Real.exp (-α * f y) / Real.exp (-α * f x)) ^ p ≤
        (1 - α * inner ℝ g (y - x)) ^ p :=
      Real.rpow_le_rpow (div_pos ha_pos hb_pos).le hlin hp0.le
    have hconc := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1)
      h1_pos.le (by norm_num : (0 : ℝ) ≤ 1) (add_sub_cancel p 1)
    have hpow_eq : (Real.exp (-α * f y) / Real.exp (-α * f x)) ^ p =
        Real.exp (-(2 * β) * f y) / Real.exp (-(2 * β) * f x) := by
      rw [← Real.exp_sub, ← Real.exp_mul, ← Real.exp_sub]
      congr 1; dsimp only [p]; field_simp [hα.ne']
    have hrhs_eq : p * (1 - α * inner ℝ g (y - x)) + (1 - p) * 1 =
        1 - (2 * β) * inner ℝ g (y - x) := by
      dsimp only [p]; field_simp [hα.ne']; ring
    rw [hpow_eq] at hrpow
    have hber : (1 - α * inner ℝ g (y - x)) ^ p ≤ 1 - (2 * β) * inner ℝ g (y - x) := by
      simp only [Real.one_rpow, mul_one] at hconc
      linarith [hrhs_eq]
    exact (div_le_iff₀ (Real.exp_pos _)).mp (hrpow.trans hber) |>.trans_eq (mul_comm _ _)
  -- Now bound `u = 2 β ⟪g, x - y⟫` in `[-1/2, 1/2]`
  let u : ℝ := 2 * β * inner ℝ g (x - y)
  have hinner_abs : |inner ℝ g (x - y)| ≤ G * D := by
    calc |inner ℝ g (x - y)| ≤ ‖g‖ * ‖x - y‖ := abs_real_inner_le_norm g (x - y)
      _ ≤ G * D := mul_le_mul hg (hdiam x hx y hy) (norm_nonneg _) hG.le
  have hu_abs : |u| ≤ 1 / 2 := by
    dsimp only [u]
    rw [abs_mul, abs_of_pos h2β_pos]
    calc 2 * β * |inner ℝ g (x - y)|
        ≤ (1 / (4 * G * D)) * (G * D) :=
          mul_le_mul hβ_le_gd hinner_abs (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hG.ne', hD.ne']
      _ ≤ 1 / 2 := by norm_num
  have hlog_step : 2 * β * (f x - f y) ≤ Real.log (1 + u) := by
    have heq : 1 - 2 * β * inner ℝ g (y - x) = 1 + u := by
      dsimp only [u]
      rw [show y - x = -(x - y) by abel, inner_neg_right]; ring
    rw [heq] at hsupp_2β
    have hdiv : Real.exp (2 * β * (f x - f y)) ≤ 1 + u := by
      have : Real.exp (-(2 * β) * f y) / Real.exp (-(2 * β) * f x) =
          Real.exp (2 * β * (f x - f y)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [← this]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    exact (Real.le_log_iff_exp_le (by linarith [(abs_le.mp hu_abs).1])).mpr hdiv
  have hlog_bd : Real.log (1 + u) ≤ u - u ^ 2 / 4 := log_one_add_le_sub_quarter_sq hu_abs
  have hcomb : 2 * β * (f x - f y) ≤ u - u ^ 2 / 4 := hlog_step.trans hlog_bd
  have hfin : 2 * β * (f x - f y) ≤
      2 * β * (inner ℝ g (x - y) - (β / 2) * (inner ℝ g (x - y)) ^ 2) := by
    dsimp only [u] at hcomb
    linarith [show (2 * β * inner ℝ g (x - y)) ^ 2 / 4 =
        β ^ 2 * (inner ℝ g (x - y)) ^ 2 by ring]
  exact le_of_mul_le_mul_left hfin h2β_pos

/-- **Strong convexity implies exp-concavity (`12.05`, [hazan2007]).** On any real Hilbert space
`H`, if a twice-differentiable restriction along segments `φ(s) = f(x + s • (y - x))` is
`μ`-strongly convex (`φ''(s) ≥ μ * ‖y - x‖²`) with `G`-bounded directional slope
(`|φ'(s)| ≤ G * ‖y - x‖`) for all `s ∈ [0, 1]`, then for any `0 < α ≤ μ / G²`,
`ψ(s) = exp(-α * φ(s))` is concave on `[0, 1]` and satisfies the supporting-hyperplane inequality
`exp(-α f y) ≤ exp(-α f x) * (1 - α φ'(0))`.
This differs from [hazan2007] by holding on arbitrary infinite-dimensional real Hilbert spaces
`H`. -/
@[main_result, cite hazan2007 "Section 2.2, strong convexity implies exp-concavity"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := regret)
    (rate := "α = μ / G² exp-concavity modulus")]
theorem strongly_convex_implies_exp_concave_le {φ φ' φ'' : ℝ → ℝ} {μ G α : ℝ} {d : ℝ}
    (hG : 0 < G) (hα : 0 < α) (hαμ : α ≤ μ / G ^ 2)
    (hd1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (hd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s)
    (hslope : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ' s| ≤ G * d)
    (hcurv : ∀ s ∈ Set.Icc (0 : ℝ) 1, μ * d ^ 2 ≤ φ'' s) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun s ↦ Real.exp (-α * φ s)) ∧
      Real.exp (-α * φ 1) ≤ Real.exp (-α * φ 0) * (1 - α * φ' 0) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-α * φ s)
  let ψ' : ℝ → ℝ := fun s ↦ -α * φ' s * ψ s
  let ψ'' : ℝ → ℝ := fun s ↦ (α ^ 2 * (φ' s) ^ 2 - α * φ'' s) * ψ s
  have hψ1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have := ((hd1 s hs).const_mul (-α)).exp
    convert this using 1; dsimp only [ψ, ψ']; ring
  have hψ2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' s) s := fun s hs ↦ by
    have h1 := ((hd2 s hs).const_mul (-α)).mul (hψ1 s hs)
    convert h1 using 1; dsimp only [ψ, ψ', ψ'']; ring
  have hαG : α * G ^ 2 ≤ μ := (le_div_iff₀ (sq_pos_of_pos hG)).mp hαμ
  have hψ''_np : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ'' s ≤ 0 := fun s hs ↦ by
    have hsq : (φ' s) ^ 2 ≤ (G * d) ^ 2 := by
      rw [← sq_abs (φ' s)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hslope s hs) 2
    have hcoef : α ^ 2 * (φ' s) ^ 2 - α * φ'' s ≤ 0 := by
      have h1 : α * (φ' s) ^ 2 ≤ μ * d ^ 2 := by
        calc α * (φ' s) ^ 2 ≤ α * (G * d) ^ 2 := mul_le_mul_of_nonneg_left hsq hα.le
          _ = (α * G ^ 2) * d ^ 2 := by ring
          _ ≤ μ * d ^ 2 := mul_le_mul_of_nonneg_right hαG (sq_nonneg d)
      nlinarith [hcurv s hs]
    exact mul_nonpos_of_nonpos_of_nonneg hcoef (Real.exp_pos _).le
  have hψ'_anti : AntitoneOn ψ' (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hψ2 s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hψ2 s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hψ2 s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact hψ''_np s (Set.Ioo_subset_Icc_self hs))
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) ψ :=
    concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hψ1 s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hψ1 s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hd_eq : deriv ψ =ᶠ[nhds s] ψ' :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦
            (hψ1 r (Set.Ioo_subset_Icc_self hr)).deriv
        exact (hψ2 s (Set.Ioo_subset_Icc_self hs)).congr_of_eventuallyEq hd_eq
          |>.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hd_eq : deriv ψ =ᶠ[nhds s] ψ' :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦
            (hψ1 r (Set.Ioo_subset_Icc_self hr)).deriv
        rw [show deriv^[2] ψ s = deriv (deriv ψ) s from rfl, hd_eq.deriv_eq,
          (hψ2 s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact hψ''_np s (Set.Ioo_subset_Icc_self hs))
  have hsupp : ψ 1 ≤ ψ 0 + ψ' 0 := by
    have hanti_g : AntitoneOn (fun s ↦ ψ s - (ψ 0 + ψ' 0 * s)) (Set.Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s hs ↦ ((hψ1 s hs).sub
          (((hasDerivAt_id s).const_mul (ψ' 0)).const_add (ψ 0))).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hψ1 s (Set.Ioo_subset_Icc_self hs)).sub
            (((hasDerivAt_id s).const_mul (ψ' 0)).const_add
              (ψ 0))).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsub_d : HasDerivAt (fun r ↦ ψ r - (ψ 0 + ψ' 0 * r)) (ψ' s - ψ' 0) s :=
            ((hψ1 s (Set.Ioo_subset_Icc_self hs)).sub
              (((hasDerivAt_id s).const_mul (ψ' 0)).const_add (ψ 0))).congr_deriv (by ring)
          rw [hsub_d.deriv]
          have := hψ'_anti (Set.left_mem_Icc.mpr (by norm_num)) (Set.Ioo_subset_Icc_self hs) hs.1.le
          linarith)
    have hval := hanti_g (Set.left_mem_Icc.mpr (by norm_num))
      (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
    simp only [mul_zero, add_zero, sub_self, mul_one] at hval
    linarith
  refine ⟨hconc, ?_⟩
  dsimp only [ψ, ψ'] at hsupp
  linarith

/-- **Universal affine log-loss is `1`-exp-concave (`12.05`, [hazan2007]).** On any real Hilbert
space `H` and any vector `a : H`, the portfolio / logarithmic loss `f(x) = -log ⟪a, x⟫` is
`1`-exp-concave on the open half-space `{x : H | 0 < ⟪a, x⟫}`, with exact supporting-hyperplane
equality `exp(-f y) = exp(-f x) * (1 - ⟪g, y - x⟫)` for `g = -(1 / ⟪a, x⟫) • a`.
This differs from [hazan2007] by holding on arbitrary infinite-dimensional real Hilbert spaces
`H`. -/
@[main_result, cite hazan2007 "Section 1.2, universal portfolio log-loss exp-concavity"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent) (mode := regret)
    (rate := "exact α = 1 exp-concavity of -log ⟪a, x⟫")]
theorem exp_concave_log_loss_quadratic_lower_bound (a : H) :
    let K : Set H := {x : H | 0 < inner ℝ a x}
    let f : H → ℝ := fun x ↦ -Real.log (inner ℝ a x)
    IsExpConcaveOn 1 f K ∧
      ∀ x ∈ K, ∀ y ∈ K,
        Real.exp (-f y) = Real.exp (-f x) * (1 - inner ℝ (-(inner ℝ a x)⁻¹ • a) (y - x)) := by
  intro K f
  have hconv : Convex ℝ K := fun x hx y hy s t hs ht hst ↦ by
    change 0 < inner ℝ a (s • x + t • y)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    by_cases hs0 : s = 0
    · subst hs0; simp only [zero_add] at hst; subst hst
      change 0 < 0 * inner ℝ a x + 1 * inner ℝ a y
      rw [zero_mul, zero_add, one_mul]
      exact hy
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      nlinarith [mul_pos hs_pos (hx : 0 < inner ℝ a x), mul_nonneg ht (hy : 0 < inner ℝ a y).le]
  have heq : ∀ x ∈ K, Real.exp (-1 * f x) = inner ℝ a x := fun x hx ↦ by
    dsimp only [f]; rw [neg_mul, one_mul, neg_neg, Real.exp_log hx]
  refine ⟨⟨hconv, fun x hx y hy s t hs ht hst ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
  · dsimp only [smul_eq_mul]
    rw [heq x hx, heq y hy, heq (s • x + t • y) (hconv hx hy hs ht hst),
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
  · have hfx : Real.exp (-f x) = inner ℝ a x := by
      simpa only [neg_mul, one_mul] using heq x hx
    have hfy : Real.exp (-f y) = inner ℝ a y := by
      simpa only [neg_mul, one_mul] using heq y hy
    rw [hfx, hfy, real_inner_smul_left, inner_sub_right]
    have hx_ne : inner ℝ a x ≠ 0 := hx.ne'
    field_simp [hx_ne]; ring

end HilbertExpConcave

/-! ### Part 3: Exponentially Weighted Online Optimization (`EWOO`) -/

section EWOO

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Exponentially Weighted Online Optimization (`EWOO`) logarithmic regret (`12.05`,
[hazan2007]).** Over any finite dictionary `x : ι → E` inside a convex set `K` of any real vector
space `E`, if every round loss `f t` is `α`-exp-concave (`α > 0`) on `K` and the learner plays the
Bayes-weighted mixture `x̄ t = ∑ i, p t i • x i` with
`p t i = exp(-α ∑_{s < t} f s (x i)) / ∑ j, exp(-α ∑_{s < t} f s (x j))`, then against every
fixed strategy `i : ι`:
`∑_{t < T} (f t (x̄ t) - f t (x i)) ≤ (1 / α) * log |ι|`.
This differs from [hazan2007] by replacing the continuous integral over `K ⊆ ℝ^d` with an exact
finite-dictionary mixture on an arbitrary real vector space `E` with zero `√T` penalty. -/
@[main_result, cite hazan2007 "Section 3, EWOO logarithmic regret for exp-concave losses"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "(1 / α) * log |ι|")]
theorem ewoo_mixable_regret_le {K : Set E} {f : ℕ → E → ℝ} {x : ι → E} {α : ℝ}
    (hα : 0 < α) (hx : ∀ i, x i ∈ K)
    (hexp : ∀ t, IsExpConcaveOn α (f t) K) (T : ℕ) (i : ι) :
    let w : ℕ → ι → ℝ := fun t j ↦ Real.exp (-α * ∑ s ∈ range t, f s (x j))
    let Z : ℕ → ℝ := fun t ↦ ∑ j : ι, w t j
    let xbar : ℕ → E := fun t ↦ ∑ j : ι, (w t j / Z t) • x j
    (∑ t ∈ range T, f t (xbar t)) - (∑ t ∈ range T, f t (x i)) ≤
      (1 / α) * Real.log (Fintype.card ι) := by
  intro w Z xbar
  have hZ_pos : ∀ t, 0 < Z t := fun t ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hstep : ∀ t,
      Real.exp (-α * f t (xbar t)) ≥ Z (t + 1) / Z t := fun t ↦ by
    have hsum_one : ∑ j : ι, w t j / Z t = 1 := by
      rw [← Finset.sum_div]; exact div_self (hZ_pos t).ne'
    have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w t j / Z t := fun j _ ↦
      div_nonneg (Real.exp_pos _).le (hZ_pos t).le
    have hjensen_neg := (hexp t).neg.map_sum_le hnn hsum_one (fun j _ ↦ hx j)
    have hjensen : ∑ j : ι, (w t j / Z t) • Real.exp (-α * f t (x j)) ≤
        Real.exp (-α * f t (∑ j : ι, (w t j / Z t) • x j)) := by
      simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hjensen_neg
      exact hjensen_neg
    have hratio : Z (t + 1) / Z t = ∑ j : ι, (w t j / Z t) * Real.exp (-α * f t (x j)) := by
      dsimp only [Z, w]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
    rw [hratio]
    simpa only [xbar, smul_eq_mul] using hjensen
  have hlog_step : ∀ t,
      α * f t (xbar t) ≤ Real.log (Z t) - Real.log (Z (t + 1)) := fun t ↦ by
    have hle : Z (t + 1) / Z t ≤ Real.exp (-α * f t (xbar t)) := hstep t
    have hlog := Real.log_le_log (div_pos (hZ_pos (t + 1)) (hZ_pos t)) hle
    rw [Real.log_div (hZ_pos (t + 1)).ne' (hZ_pos t).ne', Real.log_exp] at hlog
    linarith
  have htele : α * ∑ t ∈ range T, f t (xbar t) ≤ Real.log (Z 0) - Real.log (Z T) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hlog_step T]
  have hZ0 : Z 0 = (Fintype.card ι : ℝ) := by simp [Z, w]
  have hZT : -α * ∑ t ∈ range T, f t (x i) ≤ Real.log (Z T) := by
    have hle : w T i ≤ Z T :=
      Finset.single_le_sum (f := w T) (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    simpa only [w, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
  rw [hZ0] at htele
  have hmul : α * ((∑ t ∈ range T, f t (xbar t)) - (∑ t ∈ range T, f t (x i))) ≤
      Real.log (Fintype.card ι) := by
    linarith
  rw [one_div_mul_eq_div, le_div_iff₀ hα]
  linarith

end EWOO

end OptimizationDynamics.OnlineLearning
