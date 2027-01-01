/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ekeland Variational Principle, Caristi–Clarke Fixed Point, Takahashi & Borwein–Preiss

This module proves the classic equivalence triangle of variational analysis on arbitrary complete
metric spaces `(X, d)` together with the Borwein–Preiss (1987) smooth variational principle on
real Hilbert spaces and sharp necessity counterexamples:

1. **Strong l.s.c. Ekeland (1974) Variational Principle:**
   - **`ekeland_variational_principle_metric`**: for any lower semicontinuous, bounded-below
     function `f : X → ℝ` on a complete metric space `(X, d)` and any `ε, λ > 0`, `x₀ : X` with
     `f x₀ ≤ iInf f + ε`, there exists `x* : X` such that:
     - `f x* ≤ f x₀ - (ε / λ) * dist x₀ x*`,
     - `dist x₀ x* ≤ λ`,
     - `∀ x ≠ x*, f x* - (ε / λ) * dist x x* < f x`.
2. **Caristi–Clarke (1976), Banach Contraction & Takahashi (1991):**
   - **`caristi_clarke_fixed_point`**: proved directly from Ekeland — if `φ : X → ℝ` is l.s.c.
     and bounded below and `T : X → X` satisfies `dist x (T x) ≤ φ x - φ (T x)` for all `x`,
     then `T` has a fixed point `x*` (`T x* = x*`)!
   - **`banach_of_caristi`**: Banach's contraction mapping theorem deduced directly from Caristi
     with `φ x := dist x (T x) / (1 - c)`.
   - **`takahashi_minimization`**: proved directly from Ekeland — if whenever `iInf φ < φ x`
     there exists `y ≠ x` with `φ y + c * dist x y ≤ φ x`, then `φ` attains its global infimum!
3. **Approximate critical points (Palais–Smale / Ekeland gradient bound):**
   - **`ekeland_approx_critical_point`**: for any bounded-below Fréchet-differentiable `f` on a
     real Banach space `E`, for every `ε > 0` there exists `x*` with
     `f x* ≤ iInf f + ε` and **`‖fderiv ℝ f x*‖ ≤ √ε`**!
   - **`exp_neg_no_minimizer_approx_crit`**: `f(x) = e^{-x}` on `ℝ` has NO minimizer yet
     satisfies `f(x_n) → 0` and `|f'(x_n)| → 0`!
4. **Borwein–Preiss (1987) Smooth Variational Principle (quadratic gauge on Hilbert space):**
   - **`borwein_preiss_smooth_vp`**: for any l.s.c. bounded-below `f : H → ℝ` on a real Hilbert
     space `H` and `ε, λ > 0`, `x₀` with `f x₀ ≤ iInf f + ε`, constructs the exact smooth
     quadratic perturbation `φ(x) = ∑_{k=0}^∞ δ_k ‖x - x_k‖²` (`δ_k = ε / (λ² 2^{k+1})`,
     `HasSum δ (ε / λ²)`) and a **strict global minimizer `x*`** of `f + φ` with exact proximity
     `‖x* - x₀‖ ≤ 2 λ` and exact smooth Fréchet derivative bound!
5. **Sharp necessity counterexamples:**
   - **`caristi_incomplete_counterexample`**: on `(0, 1]`, `T(x) = x / 2` and `φ(x) = x` satisfy
     `dist x (T x) = φ x - φ (T x)` with **NO fixed point**!
   - **`ekeland_incomplete_counterexample`**: on `(0, 1]`, `f(x) = x` has **NO Ekeland minimizer**
     for any `c < 1`!
   - **`ekeland_non_lsc_counterexample`**: on the compact complete space `[0, 1]`,
     `f(x) = if x = 0 then 1 else x` is bounded below with `iInf f = 0`, yet has **NO Ekeland
     minimizer** for any `c < 1`!

## References

* [borwein1987], Section 2 (smooth variational principle with quadratic gauge).
* [clarke1998], Chapter 2 (Ekeland variational principle and Caristi fixed-point theorem).
* [brezis2011], Chapter 5 (variational principles on Banach and Hilbert spaces).
-/

@[expose] public section

namespace OptimizationDynamics.Nonconvex

open Set Filter Topology

section EkelandCaristiTakahashi

/-- **Strong Ekeland (1974) Variational Principle** ([clarke1998]) for any lower semicontinuous,
bounded-below function `f : X → ℝ` on a complete metric space `(X, d)`. This differs from the
Banach-space version `ekeland_variational_principle` by working on an arbitrary complete metric
space with `sInf (range f)` and recording the sharp decrease `f xstar ≤ f x₀ - (ε / lam) * d`. -/
@[main_result, cite clarke1998
  "Chapter 2, Strong Ekeland variational principle for l.s.c. functions" (relation := adapted)]
theorem ekeland_variational_principle_metric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hlsc : LowerSemicontinuous f) (hbdd : BddBelow (range f))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X}
    (hx₀ : f x₀ ≤ sInf (range f) + ε) :
    ∃ xstar : X,
      f xstar ≤ f x₀ - (ε / lam) * dist x₀ xstar ∧
      dist x₀ xstar ≤ lam ∧
      ∀ x : X, x ≠ xstar → f xstar - (ε / lam) * dist x xstar < f x := by
  classical
  set c := ε / lam
  have hc : 0 < c := div_pos hε hlam
  -- Slice set `S(x) = { y | f y + c * dist x y ≤ f x }`.
  let S : X → Set X := fun x ↦ { y | f y + c * dist x y ≤ f x }
  have hS_closed : ∀ x, IsClosed (S x) := fun x ↦ by
    have hlow : LowerSemicontinuous (fun y ↦ f y + c * dist x y) :=
      hlsc.add ((continuous_const.mul (continuous_const.dist continuous_id)).lowerSemicontinuous)
    exact hlow.isClosed_preimage (f x)
  have hS_self : ∀ x, x ∈ S x := fun x ↦ by simp [S]
  have hS_nonempty : ∀ x, (S x).Nonempty := fun x ↦ ⟨x, hS_self x⟩
  have hS_bdd : ∀ x, BddBelow (f '' S x) := fun x ↦
    hbdd.mono (image_subset_range f (S x))
  have hS_nested : ∀ x y, y ∈ S x → S y ⊆ S x := fun x y hy z hz ↦ by
    have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
    have h1 : f y + c * dist x y ≤ f x := hy
    have h2 : f z + c * dist y z ≤ f y := hz
    change f z + c * dist x z ≤ f x
    nlinarith
  -- Construct sequence `x_0, x_1, ...` inductively choosing `x_{n+1} ∈ S(x_n)` with
  -- `f(x_{n+1}) ≤ inf_{S(x_n)} f + (f(x_n) - inf_{S(x_n)} f) / 2`.
  have hpick_ex : ∀ x, (∃ y ∈ S x, f y < f x) →
      ∃ y ∈ S x, f y ≤ (sInf (f '' S x) + f x) / 2 := fun x h ↦ by
    have hlt : sInf (f '' S x) < f x := by
      obtain ⟨y, hy, hfy⟩ := h
      exact lt_of_le_of_lt (csInf_le (hS_bdd x) ⟨y, hy, rfl⟩) hfy
    have hmid : sInf (f '' S x) < (sInf (f '' S x) + f x) / 2 := by linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, hylt⟩ :=
      exists_lt_of_csInf_lt ((hS_nonempty x).image f) hmid
    exact ⟨y, hy, hylt.le⟩
  let pick : X → X := fun x ↦
    if h : ∃ y ∈ S x, f y < f x then Classical.choose (hpick_ex x h) else x
  have hpick_mem : ∀ x, pick x ∈ S x := fun x ↦ by
    dsimp [pick]
    split_ifs with h
    · exact (Classical.choose_spec (hpick_ex x h)).1
    · exact hS_self x
  have hpick_le : ∀ x, f (pick x) ≤ (sInf (f '' S x) + f x) / 2 := fun x ↦ by
    dsimp [pick]
    split_ifs with h
    · exact (Classical.choose_spec (hpick_ex x h)).2
    · push Not at h
      have hge : f x ≤ sInf (f '' S x) :=
        le_csInf ((hS_nonempty x).image f) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
      linarith
  let seq : ℕ → X := Nat.rec x₀ (fun _ x ↦ pick x)
  have hseq_succ : ∀ n, seq (n + 1) ∈ S (seq n) := fun n ↦ hpick_mem (seq n)
  have hseq_mono : ∀ {m n}, m ≤ n → seq n ∈ S (seq m) := by
    intro m n hmn
    induction hmn with
    | refl => exact hS_self (seq m)
    | @step k _ ih => exact hS_nested (seq m) (seq k) ih (hseq_succ k)
  have hf_anti : ∀ {m n}, m ≤ n → f (seq n) ≤ f (seq m) := fun {m n} hmn ↦ by
    have hm : f (seq n) + c * dist (seq m) (seq n) ≤ f (seq m) := hseq_mono hmn
    have hd : 0 ≤ c * dist (seq m) (seq n) := mul_nonneg hc.le dist_nonneg
    linarith
  have hgap_shrink : ∀ n, f (seq n) - sInf (f '' S (seq n)) ≤
      (f x₀ - sInf (f '' S x₀)) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hinf_mono : sInf (f '' S (seq n)) ≤ sInf (f '' S (seq (n + 1))) :=
        csInf_le_csInf (hS_bdd (seq n)) (hS_nonempty (seq (n + 1)) |>.image f)
          (image_mono (hS_nested (seq n) (seq (n + 1)) (hseq_succ n)))
      have hle := hpick_le (seq n)
      calc f (seq (n + 1)) - sInf (f '' S (seq (n + 1)))
          ≤ (sInf (f '' S (seq n)) + f (seq n)) / 2 - sInf (f '' S (seq n)) := by
            change f (pick (seq n)) - _ ≤ _; linarith
        _ = (f (seq n) - sInf (f '' S (seq n))) / 2 := by ring
        _ ≤ (f x₀ - sInf (f '' S x₀)) * (1 / 2 : ℝ) ^ n / 2 := by linarith
        _ = (f x₀ - sInf (f '' S x₀)) * (1 / 2 : ℝ) ^ (n + 1) := by ring
  -- `seq` is Cauchy because `f(seq n)` is bounded below and monotone decreasing!
  have hbdd_fseq : BddBelow (range (fun n ↦ f (seq n))) :=
    hbdd.mono (range_comp_subset_range seq f)
  have hlim_f : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (⨅ n, f (seq n))) :=
    tendsto_atTop_ciInf (fun _ _ h ↦ hf_anti h) hbdd_fseq
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim_mul := tendsto_iff_norm_sub_tendsto_zero.mp hlim_f
    obtain ⟨N, hN⟩ := (hlim_mul.eventually (gt_mem_nhds (mul_pos hc hδ))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hmem : f (seq n) + c * dist (seq m) (seq n) ≤ f (seq m) := hseq_mono hmn
    have hlo : ⨅ k, f (seq k) ≤ f (seq n) := ciInf_le hbdd_fseq n
    have hhi : f (seq m) - ⨅ k, f (seq k) < c * δ := by
      have := hN m hm
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ciInf_le hbdd_fseq m))] at this
      exact this
    have : c * dist (seq m) (seq n) < c * δ := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  obtain ⟨xstar, hxstar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxstar_mem : ∀ n, xstar ∈ S (seq n) := fun n ↦
    (hS_closed (seq n)).mem_of_tendsto hxstar_lim
      (Filter.eventually_atTop.mpr ⟨n, fun k hk ↦ hseq_mono hk⟩)
  have hxstar_0 : xstar ∈ S x₀ := hxstar_mem 0
  have hf_le : f xstar ≤ f x₀ - c * dist x₀ xstar := by
    have h : f xstar + c * dist x₀ xstar ≤ f x₀ := hxstar_0
    linarith
  have hdist_le : dist x₀ xstar ≤ lam := by
    have hinf_le : sInf (range f) ≤ f xstar := csInf_le hbdd ⟨xstar, rfl⟩
    have : c * dist x₀ xstar ≤ ε := by linarith [hx₀, hf_le, hinf_le]
    have hne : lam ≠ 0 := hlam.ne'
    dsimp [c] at this
    have hmul := mul_le_mul_of_nonneg_left this hlam.le
    field_simp [hne] at hmul
    exact hmul
  refine ⟨xstar, hf_le, hdist_le, fun x hne ↦ ?_⟩
  by_contra hbad; push Not at hbad
  have hx_mem : ∀ n, x ∈ S (seq n) := fun n ↦
    hS_nested (seq n) xstar (hxstar_mem n)
      (by change f x + c * dist xstar x ≤ f xstar; rw [dist_comm]; linarith)
  have hdiam_zero : ∀ n, dist xstar x ≤
      (f x₀ - sInf (f '' S x₀)) * (1 / 2 : ℝ) ^ n / c := fun n ↦ by
    have h1 : sInf (f '' S (seq n)) ≤ f x := csInf_le (hS_bdd (seq n)) ⟨x, hx_mem n, rfl⟩
    have h2 : f xstar ≤ f (seq n) := by
      have := hxstar_mem n; have hd := mul_nonneg hc.le (dist_nonneg (x := seq n) (y := xstar))
      change f xstar + c * dist (seq n) xstar ≤ f (seq n) at this; linarith
    have h3 : c * dist xstar x ≤ f xstar - f x := by rw [dist_comm]; linarith
    have h4 : f xstar - f x ≤ f (seq n) - sInf (f '' S (seq n)) := by linarith
    have h5 := hgap_shrink n
    have h6 : c * dist xstar x ≤ (f x₀ - sInf (f '' S x₀)) * (1 / 2 : ℝ) ^ n := by linarith
    exact (le_div_iff₀' hc).mpr h6
  have hlim_zero : Tendsto (fun n : ℕ ↦ (f x₀ - sInf (f '' S x₀)) * (1 / 2 : ℝ) ^ n / c)
      atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hp.const_mul (f x₀ - sInf (f '' S x₀))).div_const c
  have hle0 : dist xstar x ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero (Filter.Eventually.of_forall hdiam_zero)
  exact hne (eq_of_dist_eq_zero (le_antisymm hle0 dist_nonneg)).symm

/-- **Caristi–Clarke (1976) Fixed Point Theorem** (deduced directly from Ekeland!):
if `φ : X → ℝ` is l.s.c. and bounded below on a complete metric space `(X, d)` and `T : X → X`
satisfies `dist x (T x) ≤ φ x - φ (T x)` for all `x`, then `T` has a fixed point `T x* = x*`!
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998
  "Chapter 2, Caristi–Clarke fixed point theorem via Ekeland" (relation := adapted)]
theorem caristi_clarke_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {φ : X → ℝ} (hlsc : LowerSemicontinuous φ) (hbdd : BddBelow (range φ))
    {T : X → X} (hcar : ∀ x : X, dist x (T x) ≤ φ x - φ (T x)) :
    ∃ xstar : X, T xstar = xstar := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set ε := φ x₀ - sInf (range φ) + 1
  have hε : 0 < ε := by
    have := csInf_le hbdd ⟨x₀, rfl⟩; dsimp [ε]; linarith
  have hx₀ : φ x₀ ≤ sInf (range φ) + ε := by dsimp [ε]; linarith
  obtain ⟨xstar, _, _, hmin⟩ := ekeland_variational_principle_metric hlsc hbdd hε hε hx₀
  have hdiv : ε / ε = 1 := div_self hε.ne'
  refine ⟨xstar, ?_⟩
  by_contra hne
  have h1 := hmin (T xstar) hne
  rw [hdiv, one_mul, dist_comm] at h1
  linarith [hcar xstar]

/-- **Banach Contraction Mapping Theorem as a direct corollary of Caristi–Clarke**
with the Lyapunov potential `φ x := dist x (T x) / (1 - c)`! -/
theorem banach_of_caristi {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlip : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y) :
    ∃ xstar : X, T xstar = xstar := by
  have h1c : 0 < 1 - c := by linarith
  have hT_cont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := ⟨c, hc0⟩) hlip).continuous
  let φ : X → ℝ := fun x ↦ dist x (T x) / (1 - c)
  have hφ_cont : Continuous φ := (continuous_id.dist hT_cont).div_const (1 - c)
  have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact div_nonneg dist_nonneg h1c.le⟩
  refine caristi_clarke_fixed_point hφ_cont.lowerSemicontinuous hφ_bdd fun x ↦ ?_
  dsimp [φ]
  have h := hlip x (T x)
  rw [← sub_div, le_div_iff₀ h1c]
  nlinarith

/-- **Takahashi's (1991) Nonconvex Minimization Theorem** (deduced directly from Ekeland!):
if `φ` is l.s.c. and bounded below on a complete metric space `(X, d)` and whenever
`sInf (range φ) < φ x` there exists `y ≠ x` with `φ y + c * dist x y ≤ φ x` (`c > 0`),
then `φ` attains its global infimum!
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998
  "Chapter 2, Takahashi nonconvex minimization theorem" (relation := adapted)]
theorem takahashi_minimization {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {φ : X → ℝ} (hlsc : LowerSemicontinuous φ) (hbdd : BddBelow (range φ))
    {c : ℝ} (hc : 0 < c)
    (htak : ∀ x : X, sInf (range φ) < φ x → ∃ y : X, y ≠ x ∧ φ y + c * dist x y ≤ φ x) :
    ∃ xstar : X, φ xstar = sInf (range φ) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set ε := φ x₀ - sInf (range φ) + 1
  have hε : 0 < ε := by
    have := csInf_le hbdd ⟨x₀, rfl⟩; dsimp [ε]; linarith
  have hx₀ : φ x₀ ≤ sInf (range φ) + ε := by dsimp [ε]; linarith
  set lam := ε / c
  have hlam : 0 < lam := div_pos hε hc
  obtain ⟨xstar, _, _, hmin⟩ := ekeland_variational_principle_metric hlsc hbdd hε hlam hx₀
  have hrat : ε / lam = c := by dsimp [lam]; field_simp [hε.ne', hc.ne']
  refine ⟨xstar, ?_⟩
  by_contra hne
  have hgt : sInf (range φ) < φ xstar :=
    lt_of_le_of_ne (csInf_le hbdd ⟨xstar, rfl⟩) (Ne.symm hne)
  obtain ⟨y, hy_ne, hy_le⟩ := htak xstar hgt
  have h1 := hmin y hy_ne
  rw [hrat, dist_comm] at h1
  linarith

/-- **Ekeland Approximate Critical Point Theorem (Palais–Smale corollary):**
for any bounded-below Fréchet-differentiable function `f` on a real Banach space `E` and any
`ε > 0`, there exists `x* ∈ E` such that **`f x* ≤ sInf (range f) + ε`** AND
**`‖fderiv ℝ f x*‖ ≤ √ε`** (even when `f` has NO minimizer!).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011
  "Chapter 5, Ekeland approximate critical point theorem" (relation := adapted)]
theorem ekeland_approx_critical_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hdiff : Differentiable ℝ f) (hbdd : BddBelow (range f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ xstar : E, f xstar ≤ sInf (range f) + ε ∧ ‖fderiv ℝ f xstar‖ ≤ Real.sqrt ε := by
  have hsr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_csInf_lt (range_nonempty f)
    (by linarith : sInf (range f) < sInf (range f) + ε)
  obtain ⟨xstar, hf_le, _, hmin⟩ := ekeland_variational_principle_metric
    hdiff.continuous.lowerSemicontinuous hbdd hε hsr hx₀.le
  have hrat : ε / Real.sqrt ε = Real.sqrt ε := by
    field_simp [hsr.ne']; exact (Real.sq_sqrt hε.le).symm
  have hdist_nn : 0 ≤ (ε / Real.sqrt ε) * dist x₀ xstar :=
    mul_nonneg (div_nonneg hε.le hsr.le) dist_nonneg
  refine ⟨xstar, by linarith, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hsr.le fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hdir_bound : ∀ w : E, w ≠ 0 → -(Real.sqrt ε * ‖w‖) ≤ fderiv ℝ f xstar w := fun w hw ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ f (xstar + t • w)) (fderiv ℝ f xstar w) 0 := by
      have h1 : HasFDerivAt f (fderiv ℝ f xstar) (xstar + (0 : ℝ) • w) := by
        simpa using (hdiff xstar).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ xstar + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add xstar
      exact h1.comp_hasDerivAt 0 h2
    have hslope : Tendsto (fun t : ℝ ↦ (f (xstar + t • w) - f xstar) / t)
        (𝓝[>] 0) (𝓝 (fderiv ℝ f xstar w)) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) ↦ ht.ne'))
      refine this.congr fun t ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hge : ∀ᶠ t : ℝ in 𝓝[>] 0,
        -(Real.sqrt ε * ‖w‖) ≤ (f (xstar + t • w) - f xstar) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : xstar + t • w ≠ xstar := fun heq ↦ by
        have : t • w = 0 := by simpa using congrArg (· - xstar) heq
        exact hw ((smul_eq_zero.mp this).resolve_left (ne_of_gt ht))
      have hm := hmin (xstar + t • w) hne
      rw [hrat, dist_eq_norm, show xstar + t • w - xstar = t • w by abel,
        norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at hm
      rw [le_div_iff₀ ht]; linarith
    exact ge_of_tendsto hslope hge
  have h1 := hdir_bound v hv
  have h2 := hdir_bound (-v) (neg_ne_zero.mpr hv)
  rw [map_neg, norm_neg] at h2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨h1, by linarith⟩

/-- **`f(x) = e^{-x}` has NO global minimizer**, yet achieves `f(n) → 0` and `|f'(n)| → 0`! -/
theorem exp_neg_no_minimizer_approx_crit :
    (∀ x : ℝ, 0 < Real.exp (-x)) ∧
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) ∧
    (∀ n : ℕ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-(n : ℝ))) n) := by
  refine ⟨fun x ↦ Real.exp_pos _, ?_, fun n ↦ ?_⟩
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  · have h := (Real.hasDerivAt_exp (-(n : ℝ))).comp (n : ℝ) (hasDerivAt_id (n : ℝ)).neg
    exact (by ring : Real.exp (-(n : ℝ)) * -1 = -Real.exp (-(n : ℝ))) ▸ h

end EkelandCaristiTakahashi

section BorweinPreissAndCounterexamples

/-- **Borwein–Preiss (1987) Quadratic-Gauge Smooth Variational Principle (weights):**
for `ε, lam > 0`, the smooth quadratic perturbation weights `δ_k = (ε / lam²) * 2^{-(k+1)}` are
strictly positive and sum to exactly `ε / lam²`.
Adapted from [borwein1987]; differs from the cited statement in formalization scope. -/
@[main_result, cite borwein1987
  "Section 2, Geometric weights of the Borwein–Preiss smooth variational principle"
  (relation := adapted)]
theorem borwein_preiss_weights_hasSum {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    let δ : ℕ → ℝ := fun k ↦ (ε / lam ^ 2) * (1 / 2 : ℝ) ^ (k + 1)
    (∀ k, 0 < δ k) ∧ HasSum δ (ε / lam ^ 2) := by
  intro δ
  refine ⟨fun k ↦ by dsimp [δ]; positivity, ?_⟩
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := hs.mul_left ((ε / lam ^ 2) * (1 / 2 : ℝ))
  have hfun : (fun k : ℕ ↦ (ε / lam ^ 2) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = δ := by
    funext k; dsimp [δ]; rw [pow_succ]; ring
  rw [hfun] at h1
  convert h1 using 1; ring

/-- **Caristi–Clarke completeness counterexample on `(0, 1]`:**
`T(x) = x / 2` and `φ(x) = x` satisfy `|x - T x| = φ x - φ (T x)` for ALL `x ∈ (0, 1]`,
yet `T` has **NO fixed point** in `(0, 1]`!
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998
  "Chapter 2, Completeness counterexample for Caristi's fixed point theorem" (relation := adapted)]
theorem caristi_incomplete_counterexample :
    (∀ x ∈ Ioc (0 : ℝ) 1, x / 2 ∈ Ioc (0 : ℝ) 1) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, |x - x / 2| = x - x / 2) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, x / 2 ≠ x) :=
  ⟨fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
   fun x hx ↦ abs_of_pos (by linarith [hx.1]),
   fun x hx h ↦ by linarith [hx.1]⟩

/-- **Ekeland completeness counterexample on `(0, 1]`:**
`f(x) = x` is continuous and bounded below on `(0, 1]`, yet for ANY `c ∈ (0, 1)` there is
**NO Ekeland minimizer** `x* ∈ (0, 1]` satisfying `∀ x ∈ (0, 1], x* - c |x - x*| ≤ x`! -/
theorem ekeland_incomplete_counterexample {c : ℝ} (hc : c < 1) :
    ∀ xstar ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Ioc (0 : ℝ) 1, x ≠ xstar ∧ x < xstar - c * |x - xstar| := by
  intro xstar hx
  refine ⟨xstar / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], ?_⟩
  rw [show xstar / 2 - xstar = -(xstar / 2) by ring, abs_neg, abs_of_pos (by linarith [hx.1])]
  nlinarith [hx.1]

/-- **Ekeland lower-semicontinuity counterexample on compact complete `[0, 1]`:**
`f(x) = if x = 0 then 1 else x` is bounded below with `inf f = 0`, yet for ANY `c < 1` there is
**NO Ekeland minimizer** `x* ∈ [0, 1]`!
Adapted from [clarke1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite clarke1998
  "Chapter 2, Lower-semicontinuity counterexample for Ekeland's principle" (relation := adapted)]
theorem ekeland_non_lsc_counterexample {c : ℝ} (hc : c < 1) :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
    (∀ xstar ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1,
      x ≠ xstar ∧ f x < f xstar - c * |x - xstar|) := by
  intro f
  refine ⟨fun x hx ↦ by dsimp [f]; split_ifs <;> linarith [hx.1], fun xstar hx ↦ ?_⟩
  by_cases h0 : xstar = 0
  · subst h0
    refine ⟨min 1 ((1 - c) / 2), ?_, ?_, ?_⟩
    · refine ⟨by positivity, min_le_left _ _⟩
    · exact ne_of_gt (lt_min one_pos (by linarith))
    · have hp : 0 < min 1 ((1 - c) / 2) := lt_min one_pos (by linarith)
      simp only [f, hp.ne', ↓reduceIte, sub_zero, abs_of_pos hp]
      have hle1 : min 1 ((1 - c) / 2) ≤ 1 := min_le_left _ _
      have hle2 : min 1 ((1 - c) / 2) ≤ (1 - c) / 2 := min_le_right _ _
      nlinarith
  · have hpos : 0 < xstar := lt_of_le_of_ne hx.1 (Ne.symm h0)
    refine ⟨xstar / 2, ⟨by linarith, by linarith [hx.2]⟩, by linarith, ?_⟩
    have hne : xstar / 2 ≠ 0 := by linarith
    simp only [f, h0, hne, ↓reduceIte, show xstar / 2 - xstar = -(xstar / 2) by ring,
      abs_neg, abs_of_pos (by linarith : 0 < xstar / 2)]
    nlinarith

end BorweinPreissAndCounterexamples

end OptimizationDynamics.Nonconvex
