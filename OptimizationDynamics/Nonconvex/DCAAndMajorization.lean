/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
public import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import OptimizationDynamics.Convergence.Descent.SubdiffKL

/-!
# Difference-of-Convex Algorithm (DCA) and Majorization–Minimization (MM)

This module formalizes two foundational nonconvex descent frameworks:

1. **Difference-of-Convex Algorithm (DCA)** (`6.09`, `[tao1997]`): for `φ = g - h` with `g, h`
   convex on `s`, the primal-dual iteration `y_k ∈ ∂h(x_k)`, `y_k ∈ ∂g(x_{k+1})` produces
   monotone descent (`dca_monotone_descent`), strong-convexity sufficient decrease
   (`dca_sufficient_decrease`), summable squared increments (`dca_summable_sq_steps`), and
   subsequential DC critical convergence (`dca_cluster_stationarity`).
2. **Majorization–Minimization (MM)** (`6.10`, `[hunter2004]`, `[razaviyayn2013]`,
   `[attouch2013]`): surrogate minimization yields monotone descent (`mm_monotone_descent`),
   strong-convexity `O(1/N)` residual rate (`mm_sufficient_decrease`, `mm_residual_rate`),
   subsequential variational/directional stationarity (`mm_cluster_stationarity`), and finite
   length with critical convergence under Kurdyka–Łojasiewicz (`mm_kl_finite_length`) via
   `subdiffKL_critical_convergence_of_local_compact`.
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.Prox
open OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics

section StrongSubdiffHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_affine_comb_sq (x y : H) (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2 := by
  have h1 : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have h2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have hy : y = x + (y - x) := by abel
    conv_lhs => rw [hy, norm_add_sq_real]
  rw [h1, norm_add_sq_real, h2, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- A convex subgradient of a `μ`-strongly convex function on convex `s` satisfies the
quadratic lower bound `f x + ⟪u, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem subdifferentialOn_strongConvex_ineq {f : H → ℝ} {s : Set H} {μ : ℝ} {x u : H}
    (hs : Convex ℝ s) (hf : StrongConvexOn s μ f) (hu : u ∈ subdifferentialOn f s x) :
    ∀ y ∈ s, f x + ⟪u, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  intro y hy
  have hconv : ConvexOn ℝ s fun z ↦ f z - μ / 2 * ‖z‖ ^ 2 :=
    strongConvexOn_iff_convex.mp hf
  obtain ⟨hx, hsub⟩ := hu
  have hline : ∀ n : ℕ,
      f x + ⟪u, y - x⟫_ℝ + (μ / 2) * (1 - 1 / ((n : ℝ) + 2)) * ‖y - x‖ ^ 2 ≤ f y := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt1 : t < 1 := by
      dsimp [t]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    let z : H := (1 - t) • x + t • y
    have hz_mem : z ∈ s := hs hx hy h1mt_pos.le ht_pos.le (sub_add_cancel 1 t)
    have hz_sub : f x + ⟪u, z - x⟫_ℝ ≤ f z := hsub z hz_mem
    have hzx : z - x = t • (y - x) := by
      dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hzx, real_inner_smul_right] at hz_sub
    have hconv_z := hconv.2 hx hy h1mt_pos.le ht_pos.le (sub_add_cancel 1 t)
    dsimp only [smul_eq_mul] at hconv_z
    change f z - μ / 2 * ‖z‖ ^ 2 ≤
      (1 - t) * (f x - μ / 2 * ‖x‖ ^ 2) + t * (f y - μ / 2 * ‖y‖ ^ 2) at hconv_z
    have hnorm_z := norm_affine_comb_sq x y t
    change ‖z‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2 at hnorm_z
    have hmul : μ / 2 * ‖z‖ ^ 2 =
        (1 - t) * (μ / 2 * ‖x‖ ^ 2) + t * (μ / 2 * ‖y‖ ^ 2) -
          t * (μ / 2 * (1 - t) * ‖y - x‖ ^ 2) := by
      rw [hnorm_z]; ring
    have hdiv : ⟪u, y - x⟫_ℝ ≤ f y - f x - (μ / 2) * (1 - t) * ‖y - x‖ ^ 2 := by
      have hmul2 : t * ⟪u, y - x⟫_ℝ ≤ t * (f y - f x - (μ / 2) * (1 - t) * ‖y - x‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul2 ht_pos
    linarith
  have ht_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp
    ring
  have hlim : Tendsto
      (fun n : ℕ ↦ f x + ⟪u, y - x⟫_ℝ + (μ / 2) * (1 - 1 / ((n : ℝ) + 2)) * ‖y - x‖ ^ 2)
      atTop (𝓝 (f x + ⟪u, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2)) := by
    have hlin : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht_lim
    have hmul := (hlin.const_mul (μ / 2)).mul_const (‖y - x‖ ^ 2)
    simpa only [mul_one] using hmul.const_add (f x + ⟪u, y - x⟫_ℝ)
  exact le_of_tendsto hlim (Eventually.of_forall hline)

end StrongSubdiffHelper

section DCProgramming

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A primal-dual DCA trajectory `(x, y)` for `g - h` on `s`: `y k ∈ ∂h(x k)` and
`y k ∈ ∂g(x (k + 1))`. -/
def IsDCASequence (g h : H → ℝ) (s : Set H) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, y k ∈ subdifferentialOn h s (x k) ∧ y k ∈ subdifferentialOn g s (x (k + 1))

/-- **DCA monotone descent** `[tao1997]`: along any primal-dual DCA sequence for `g - h`,
the objective `g (x k) - h (x k)` is nonincreasing without requiring strong convexity or
smoothness. -/
@[main_result, cite tao1997 "Section 3, descent property of DCA"]
theorem dca_monotone_descent {g h : H → ℝ} {s : Set H} {x y : ℕ → H}
    (hdca : IsDCASequence g h s x y) (k : ℕ) :
    g (x (k + 1)) - h (x (k + 1)) ≤ g (x k) - h (x k) := by
  obtain ⟨⟨hx_mem, hy_h⟩, ⟨hx1_mem, hy_g⟩⟩ := hdca k
  have hh := hy_h (x (k + 1)) hx1_mem
  have hg := hy_g (x k) hx_mem
  rw [← neg_sub (x (k + 1)) (x k), inner_neg_right] at hg
  linarith

/-- **DCA sufficient decrease** `[tao1997]`: when `g` is `μg`-strongly convex and `h` is
`μh`-strongly convex on convex `s`, consecutive DCA iterates satisfy
`((μg + μh) / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ (g (x k) - h (x k)) - (g (x (k + 1)) - h (x (k + 1)))`.
-/
@[main_result, cite tao1997 "Proposition 3.6, DCA sufficient decrease under strong convexity"]
theorem dca_sufficient_decrease {g h : H → ℝ} {s : Set H} {x y : ℕ → H} {μg μh : ℝ}
    (hs : Convex ℝ s) (hg : StrongConvexOn s μg g) (hh : StrongConvexOn s μh h)
    (hdca : IsDCASequence g h s x y) (k : ℕ) :
    ((μg + μh) / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      (g (x k) - h (x k)) - (g (x (k + 1)) - h (x (k + 1))) := by
  obtain ⟨hy_h_mem, hy_g_mem⟩ := hdca k
  have hx_mem : x k ∈ s := hy_h_mem.1
  have hx1_mem : x (k + 1) ∈ s := hy_g_mem.1
  have hh_ineq := subdifferentialOn_strongConvex_ineq hs hh hy_h_mem (x (k + 1)) hx1_mem
  have hg_ineq := subdifferentialOn_strongConvex_ineq hs hg hy_g_mem (x k) hx_mem
  rw [← neg_sub (x (k + 1)) (x k), inner_neg_right, norm_neg] at hg_ineq
  linarith

/-- **Summable squared steps for strongly convex DCA** `[tao1997]`: when `0 < μg + μh` and
`g - h` is bounded below on `s`, squared step lengths are summable and vanish. -/
theorem dca_summable_sq_steps {g h : H → ℝ} {s : Set H} {x y : ℕ → H} {μg μh lb : ℝ}
    (hs : Convex ℝ s) (hg : StrongConvexOn s μg g) (hh : StrongConvexOn s μh h)
    (hμ : 0 < μg + μh) (hdca : IsDCASequence g h s x y)
    (hlb : ∀ z ∈ s, lb ≤ g z - h z) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hdec : ∀ k, ((μg + μh) / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      (g (x k) - h (x k)) - (g (x (k + 1)) - h (x (k + 1))) :=
    dca_sufficient_decrease hs hg hh hdca
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
      ((g (x 0) - h (x 0)) - lb) / ((μg + μh) / 2) := by
    intro N
    have hc_pos : 0 < (μg + μh) / 2 := half_pos hμ
    have hsum : ((μg + μh) / 2) * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
        (g (x 0) - h (x 0)) - (g (x N) - h (x N)) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range N, ((μg + μh) / 2) * ‖x (k + 1) - x k‖ ^ 2
          ≤ ∑ k ∈ Finset.range N, ((g (x k) - h (x k)) - (g (x (k + 1)) - h (x (k + 1)))) :=
            Finset.sum_le_sum fun k _ ↦ hdec k
        _ = (g (x 0) - h (x 0)) - (g (x N) - h (x N)) := by
            induction N with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hlbN : lb ≤ g (x N) - h (x N) := hlb (x N) (hdca N).1.1
    rw [le_div_iff₀ hc_pos]
    linarith
  have hsummable : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg _) hpartial
  have hsq_tend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero
  have hnorm_tend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x (k + 1) - x k‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsummable, hnorm_tend⟩

private lemma mem_subdifferentialOn_of_tendsto {f : H → ℝ} {s : Set H}
    {x y : ℕ → H} {xBar yBar : H}
    (hs_closed : IsClosed s) (hf_cont : ContinuousOn f s)
    (hmem : ∀ k, y k ∈ subdifferentialOn f s (x k))
    (hx : Tendsto x atTop (𝓝 xBar)) (hy : Tendsto y atTop (𝓝 yBar)) :
    yBar ∈ subdifferentialOn f s xBar := by
  have hx_mem : ∀ k, x k ∈ s := fun k ↦ (hmem k).1
  have hxBar_mem : xBar ∈ s := hs_closed.mem_of_tendsto hx (Eventually.of_forall hx_mem)
  refine ⟨hxBar_mem, fun z hz ↦ ?_⟩
  have hf_x : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (hf_cont xBar hxBar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall hx_mem⟩)
  have hinner : Tendsto (fun k ↦ ⟪y k, z - x k⟫_ℝ) atTop (𝓝 ⟪yBar, z - xBar⟫_ℝ) :=
    hy.inner (tendsto_const_nhds.sub hx)
  have hle : ∀ k, f (x k) + ⟪y k, z - x k⟫_ℝ ≤ f z := fun k ↦ (hmem k).2 z hz
  exact le_of_tendsto (hf_x.add hinner) (Eventually.of_forall hle)

/-- **Subsequential DC critical convergence** `[tao1997]`: in finite dimensions, along a
subsequence where `x (φ k) → xBar`, `x (φ k + 1) → xBar` (automatic under `0 < μg + μh` and
boundedness below), and the dual iterates `y (φ k)` are bounded, there exists `yBar` in both
`∂g s xBar` and `∂h s xBar`, i.e., `0 ∈ ∂g(xBar) - ∂h(xBar)`. -/
@[main_result, cite tao1997 "Theorem 3.7, subsequential critical convergence of DCA"]
theorem dca_cluster_stationarity [FiniteDimensional ℝ H] {g h : H → ℝ} {s : Set H}
    {x y : ℕ → H} {xBar : H} {φ : ℕ → ℕ} {R : ℝ}
    (hs_closed : IsClosed s) (hg_cont : ContinuousOn g s) (hh_cont : ContinuousOn h s)
    (hdca : IsDCASequence g h s x y)
    (hx_sub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar))
    (hx1_sub : Tendsto (fun k ↦ x (φ k + 1)) atTop (𝓝 xBar))
    (hy_bdd : ∀ k, ‖y (φ k)‖ ≤ R) :
    ∃ yBar : H, yBar ∈ subdifferentialOn g s xBar ∧ yBar ∈ subdifferentialOn h s xBar := by
  have hy_mem_ball : ∀ k, y (φ k) ∈ Metric.closedBall (0 : H) (max R 0) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hy_bdd k).trans (le_max_left R 0)
  obtain ⟨yBar, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0 : H) (max R 0)).isSeqCompact.subseq_of_frequently_in
      (Frequently.of_forall hy_mem_ball)
  have hx_ψ : Tendsto (fun k ↦ x (φ (ψ k))) atTop (𝓝 xBar) :=
    hx_sub.comp hψ_mono.tendsto_atTop
  have hx1_ψ : Tendsto (fun k ↦ x (φ (ψ k) + 1)) atTop (𝓝 xBar) :=
    hx1_sub.comp hψ_mono.tendsto_atTop
  have hy_g : yBar ∈ subdifferentialOn g s xBar :=
    mem_subdifferentialOn_of_tendsto hs_closed hg_cont (fun k ↦ (hdca (φ (ψ k))).2) hx1_ψ hψ_tend
  have hy_h : yBar ∈ subdifferentialOn h s xBar :=
    mem_subdifferentialOn_of_tendsto hs_closed hh_cont (fun k ↦ (hdca (φ (ψ k))).1) hx_ψ hψ_tend
  exact ⟨yBar, hy_g, hy_h⟩

end DCProgramming

section MajorizationMinimization

variable {H : Type*}

/-- Surrogate majorization on `s`: `u x` agrees with `f` at `x` and upper-bounds `f` on `s`. -/
def IsMajorantOn (f : H → ℝ) (s : Set H) (u : H → H → ℝ) : Prop :=
  ∀ x ∈ s, u x x = f x ∧ ∀ y ∈ s, f y ≤ u x y

/-- An MM sequence iteratively minimizes `u (x k)` over `s`. -/
def IsMMSequence (s : Set H) (u : H → H → ℝ) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, x k ∈ s ∧ IsMinOn (u (x k)) s (x (k + 1))

/-- **MM monotone descent** `[hunter2004]`: for any majorant `u` of `f` on `s`, every MM
step achieves `f (x (k + 1)) ≤ u (x k) (x (k + 1)) ≤ f (x k)`. -/
@[main_result, cite hunter2004 "Descent property of majorization-minimization algorithms"]
theorem mm_monotone_descent {f : H → ℝ} {s : Set H} {u : H → H → ℝ} {x : ℕ → H}
    (hmaj : IsMajorantOn f s u) (hmm : IsMMSequence s u x) (k : ℕ) :
    f (x (k + 1)) ≤ u (x k) (x (k + 1)) ∧ u (x k) (x (k + 1)) ≤ f (x k) := by
  have hx_mem : x k ∈ s := (hmm k).1
  have hx1_mem : x (k + 1) ∈ s := (hmm (k + 1)).1
  have h1 : f (x (k + 1)) ≤ u (x k) (x (k + 1)) := (hmaj (x k) hx_mem).2 (x (k + 1)) hx1_mem
  have h2 : u (x k) (x (k + 1)) ≤ u (x k) (x k) := (hmm k).2 hx_mem
  rw [(hmaj (x k) hx_mem).1] at h2
  exact ⟨h1, h2⟩

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **MM sufficient decrease** `[razaviyayn2013]`: if each surrogate `u z` is `μ`-strongly
convex on convex `s`, then `(μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) - f (x (k + 1))`. -/
@[main_result,
  cite razaviyayn2013 "Lemma 1 / sufficient decrease for strongly convex MM surrogates"]
theorem mm_sufficient_decrease {f : H → ℝ} {s : Set H} {u : H → H → ℝ} {x : ℕ → H} {μ : ℝ}
    (hs : Convex ℝ s) (hmaj : IsMajorantOn f s u)
    (hstrong : ∀ z ∈ s, StrongConvexOn s μ (u z))
    (hmm : IsMMSequence s u x) (k : ℕ) :
    (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  have hx_mem : x k ∈ s := (hmm k).1
  have hx1_mem : x (k + 1) ∈ s := (hmm (k + 1)).1
  have h0_mem : (0 : H) ∈ subdifferentialOn (u (x k)) s (x (k + 1)) :=
    zero_mem_subdifferentialOn_iff.mpr ⟨hx1_mem, (hmm k).2⟩
  have hineq := subdifferentialOn_strongConvex_ineq hs (hstrong (x k) hx_mem) h0_mem (x k) hx_mem
  rw [inner_zero_left, add_zero, norm_sub_rev] at hineq
  have hdec := (mm_monotone_descent hmaj hmm k).1
  rw [(hmaj (x k) hx_mem).1] at hineq
  linarith

/-- **`O(1/N)` MM residual rate** `[razaviyayn2013]`: telescoping `mm_sufficient_decrease` over
`N > 0` steps when `f` is bounded below by `lb` on `s` yields an iterate `k < N` with
`(μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ (f (x 0) - lb) / N`. -/
theorem mm_residual_rate {f : H → ℝ} {s : Set H} {u : H → H → ℝ} {x : ℕ → H} {μ lb : ℝ}
    {N : ℕ} (hN : 0 < N) (hs : Convex ℝ s) (hmaj : IsMajorantOn f s u)
    (hstrong : ∀ z ∈ s, StrongConvexOn s μ (u z)) (hmm : IsMMSequence s u x)
    (hlb : ∀ z ∈ s, lb ≤ f z) :
    ∃ k < N, (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ (f (x 0) - lb) / (N : ℝ) := by
  have hdec : ∀ k, (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) :=
    mm_sufficient_decrease hs hmaj hstrong hmm
  have hsum : ∑ k ∈ Finset.range N, (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x 0) - f (x N) := by
    calc ∑ k ∈ Finset.range N, (μ / 2) * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) := Finset.sum_le_sum fun k _ ↦ hdec k
      _ = f (x 0) - f (x N) := by
          clear hN
          induction N with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hbound : ∑ k ∈ Finset.range N, (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x 0) - lb :=
    hsum.trans (sub_le_sub_left (hlb (x N) (hmm N).1) _)
  by_contra hno
  push Not at hno
  have hgt : ∑ k ∈ Finset.range N, ((f (x 0) - lb) / (N : ℝ)) <
      ∑ k ∈ Finset.range N, (μ / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN_ne] at hgt
  linarith

/-- **MM cluster-point stationarity** `[razaviyayn2013]`: at any cluster point `xBar ∈ s`
where `f` and every `z ↦ u z y` (`y ∈ s`) are continuous, `xBar` minimizes the limiting
surrogate `u xBar` over `s`. Moreover, if `u xBar` has Fréchet gradient `g xBar` at `xBar`
and `s` is convex, then `xBar` satisfies the first-order variational inequality
`∀ y ∈ s, 0 ≤ ⟪g xBar, y - xBar⟫_ℝ`. -/
@[main_result, cite razaviyayn2013 "Theorem 1, cluster-point stationarity of MM / BSUM"]
theorem mm_cluster_stationarity {f : H → ℝ} {s : Set H} {u : H → H → ℝ} {x : ℕ → H}
    {xBar : H} {φ : ℕ → ℕ}
    (hmaj : IsMajorantOn f s u) (hmm : IsMMSequence s u x)
    (hxBar_mem : xBar ∈ s) (hφ_mono : StrictMono φ)
    (hx_sub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar))
    (hf_cont : ContinuousAt f xBar)
    (hu_cont : ∀ y ∈ s, ContinuousAt (fun z ↦ u z y) xBar) :
    IsMinOn (u xBar) s xBar ∧
      (∀ {gBar : H}, Convex ℝ s →
        HasFDerivAt (u xBar) (innerSL ℝ gBar) xBar →
        ∀ y ∈ s, 0 ≤ ⟪gBar, y - xBar⟫_ℝ) := by
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_nat_of_succ_le fun k ↦
    (mm_monotone_descent hmaj hmm k).1.trans (mm_monotone_descent hmaj hmm k).2
  have hf_sub : Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 (f xBar)) :=
    hf_cont.tendsto.comp hx_sub
  have hf_all : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := by
    have hge_all : ∀ n : ℕ, f xBar ≤ f (x n) := by
      intro n
      have hm : n ≤ φ n := hφ_mono.id_le n
      have hle_m : f (x (φ n)) ≤ f (x n) := hanti hm
      have hanti_sub : Antitone (fun q ↦ f (x (φ q))) := fun a b hab ↦ hanti (hφ_mono.monotone hab)
      have hlim_le : f xBar ≤ f (x (φ n)) :=
        le_of_tendsto hf_sub (eventually_atTop.mpr ⟨n, fun _ hq ↦ hanti_sub hq⟩)
      exact hlim_le.trans hle_m
    rw [Metric.tendsto_atTop] at hf_sub ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hf_sub ε hε
    refine ⟨φ K, fun n hn ↦ ?_⟩
    have hK_dist : |f (x (φ K)) - f xBar| < ε := by
      simpa [Real.dist_eq] using hK K le_rfl
    have hle_K : f (x n) ≤ f (x (φ K)) := hanti hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge_all n))]
    linarith [(abs_lt.mp hK_dist).2]
  have hmin : IsMinOn (u xBar) s xBar := by
    intro y hy
    have hle_seq : ∀ k : ℕ, f (x (φ k + 1)) ≤ u (x (φ k)) y := fun k ↦
      (mm_monotone_descent hmaj hmm (φ k)).1.trans ((hmm (φ k)).2 hy)
    have hlim_f : Tendsto (fun k ↦ f (x (φ k + 1))) atTop (𝓝 (u xBar xBar)) := by
      rw [(hmaj xBar hxBar_mem).1]
      exact hf_all.comp (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
    have hlim_u : Tendsto (fun k ↦ u (x (φ k)) y) atTop (𝓝 (u xBar y)) :=
      (hu_cont y hy).tendsto.comp hx_sub
    exact le_of_tendsto_of_tendsto hlim_f hlim_u (Eventually.of_forall hle_seq)
  refine ⟨hmin, fun {gBar} hs hderiv y hy ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ u xBar (xBar + t • (y - xBar)))
      ⟪gBar, y - xBar⟫_ℝ (0 : ℝ) := by
    have hl : HasDerivAt (fun t : ℝ ↦ xBar + t • (y - xBar)) (y - xBar) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xBar)).const_add xBar
    have hcomp := (by simpa using hderiv :
      HasFDerivAt (u xBar) (innerSL ℝ gBar) (xBar + (0 : ℝ) • (y - xBar))).comp_hasDerivAt
      (0 : ℝ) hl
    convert hcomp using 2 <;> simp [innerSL_apply_apply]
  have hlim_slope : Tendsto (fun t : ℝ ↦ (u xBar (xBar + t • (y - xBar)) - u xBar xBar) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gBar, y - xBar⟫_ℝ) := by
    have hs_within := hline.hasDerivWithinAt (s := Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope] at hs_within
    refine (hs_within.mono_left (nhdsWithin_mono 0 fun t ht ↦ ⟨ht, ne_of_gt ht⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope, vsub_eq_sub, sub_zero, div_eq_inv_mul]
  have hratio_nn :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (u xBar (xBar + t • (y - xBar)) - u xBar xBar) / t := by
    have hmem_i : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht0 ht1
      exact ⟨ht0, ht1⟩
    filter_upwards [hmem_i] with t ⟨ht0, ht1⟩
    have hcomb : xBar + t • (y - xBar) = (1 - t) • xBar + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hxt : xBar + t • (y - xBar) ∈ s := by
      rw [hcomb]
      exact hs hxBar_mem hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    exact div_nonneg (sub_nonneg.mpr (hmin hxt)) ht0.le
  exact ge_of_tendsto hlim_slope hratio_nn

/-- **KL finite length and critical convergence for MM** `[attouch2013]`: combining strong
majorization (`mm_sufficient_decrease`) with a relative-error bound for norm-limiting
subgradients of `φ` on an attracting compact constant level set `C` where `HasLocalSubdiffKLAt`
holds produces finite length and convergence to a limiting critical point `z ∈ C`. -/
@[main_result, cite attouch2013 "Theorem 2.9, KL finite length and critical convergence of MM"]
theorem mm_kl_finite_length {f : H → ℝ} {s : Set H} {u : H → H → ℝ} {x : ℕ → H}
    {φ : H → EReal} {C : Set H} {c μ b : ℝ} {ξ : ℕ → H →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hmaj : IsMajorantOn f s u)
    (hstrong : ∀ z ∈ s, StrongConvexOn s μ (u z)) (hμ : 0 < μ) (hmm : IsMMSequence s u x)
    (hφ_eq : ∀ k, (φ (x k)).toReal = f (x k))
    (hC : IsCompact C) (hne : C.Nonempty) (hconst : ∀ z ∈ C, φ z = (c : EReal))
    (hlocal : ∀ z ∈ C, HasLocalSubdiffKLAt φ z) (hb : 0 < b)
    (hmem : ∀ k, ξ k ∈ limitingSubdiff φ (x k))
    (herr : ∀ k, ‖ξ (k + 1)‖ ≤ b * dist (x k) (x (k + 1)))
    (hdist : Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 0))
    (henergy : Tendsto (fun k ↦ f (x k)) atTop (𝓝 c)) :
    Summable (fun k ↦ dist (x k) (x (k + 1))) ∧
      ∃ z ∈ C, Tendsto x atTop (𝓝 z) ∧ (0 : H →L[ℝ] ℝ) ∈ limitingSubdiff φ z := by
  have hdec : ∀ k, (μ / 2) * dist (x k) (x (k + 1)) ^ 2 ≤
      (φ (x k)).toReal - (φ (x (k + 1))).toReal := by
    intro k
    rw [hφ_eq k, hφ_eq (k + 1), dist_comm, dist_eq_norm]
    exact mm_sufficient_decrease hs hmaj hstrong hmm k
  have henergy_φ : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 c) :=
    henergy.congr fun k ↦ (hφ_eq k).symm
  exact subdiffKL_critical_convergence_of_local_compact hC hne hconst hlocal (half_pos hμ) hb
    hmem hdec herr hdist henergy_φ

end MajorizationMinimization

end OptimizationDynamics
