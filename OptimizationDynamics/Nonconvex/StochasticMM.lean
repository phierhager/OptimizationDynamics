/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import OptimizationDynamics.Nonconvex.DCAAndMajorization
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Convergence.Descent.SubdiffKL
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Foundations.Probability.FinitePrefix

/-!
# Inexact, First-Order Surrogate, Stochastic MM, and MISO

This module deepens `OptimizationDynamics.Nonconvex.DCAAndMajorization` (`6.10`) to arbitrary real
Hilbert spaces (no finite-dimensionality assumptions):

* **Inexact Majorization–Minimization**: `IsInexactMMSequence`, `inexact_mm_descent`,
  `inexact_mm_sufficient_decrease`, `inexact_mm_residual_rate` (`O(1/N)`),
  `inexact_mm_cluster_stationarity`, and relative-inexact KL finite-length convergence
  (`inexact_mm_rel_kl_convergence`).
* **First-order surrogate functions** ([mairal2013]): `IsFirstOrderSurrogateOn`,
  `firstOrderSurrogate_grad_norm_le`, and `firstOrderSurrogate_grad_rate` (`O(1/N)` squared
  gradient norm).
* **Stochastic MM** ([mairal2013], [razaviyayn2013]): `stochastic_mm_one_step_expected`,
  `stochastic_mm_const_step_rate`, `stochastic_mm_sqrt_t_rate` (`O(T^{-1/2})` expected squared
  gradient norm / `O(T^{-1/4})` expected gradient norm), and `stochastic_mm_diminishing_rate`.
* **Incremental MISO** ([mairal2013]): `misoAnchorUpdate`, `miso_one_step_contraction`, and
  `miso_expected_linear_rate` (exact expected linear convergence for finite-sum strongly convex
  surrogate minimization on arbitrary real Hilbert spaces).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open OptimizationDynamics.Prox
open OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics

section InexactMM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An **inexact MM sequence** with additive minimization tolerances `ε k ≥ 0`:
`x k ∈ s` and `u (x k) (x (k + 1)) ≤ u (x k) y + ε k` for every `y ∈ s`. -/
def IsInexactMMSequence (s : Set H) (u : H → H → ℝ) (ε : ℕ → ℝ) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, x k ∈ s ∧ ∀ y ∈ s, u (x k) (x (k + 1)) ≤ u (x k) y + ε k

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- **Inexact MM objective bound**: `f (x (k + 1)) ≤ u (x k) (x (k + 1)) ≤ f (x k) + ε k`.
This differs from [razaviyayn2013] Section 2 by allowing additive minimization tolerances. -/
@[cite razaviyayn2013 "Section 2, inexact MM quasi-descent" (relation := adapted)]
theorem inexact_mm_descent {f : H → ℝ} {s : Set H} {u : H → H → ℝ} {ε : ℕ → ℝ} {x : ℕ → H}
    (hmaj : IsMajorantOn f s u) (hmm : IsInexactMMSequence s u ε x) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) + ε k := by
  have hx := (hmm k).1
  have hx1 := (hmm (k + 1)).1
  have h1 := (hmaj (x k) hx).2 (x (k + 1)) hx1
  have h2 := (hmm k).2 (x k) hx
  rw [(hmaj (x k) hx).1] at h2
  linarith

/-- **Inexact MM sufficient decrease**: when each surrogate `u z` is `μ`-strongly convex on convex
`s`, `(μ / 4) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) + 2 * ε k`. This differs from
[razaviyayn2013] Lemma 1 by avoiding exact minimization via a midpoint convexity bound. -/
@[main_result, cite razaviyayn2013 "Lemma 1, inexact MM sufficient decrease"
    (relation := adapted)]
theorem inexact_mm_sufficient_decrease {f : H → ℝ} {s : Set H} {u : H → H → ℝ}
    {ε : ℕ → ℝ} {x : ℕ → H} {μ : ℝ}
    (hs : Convex ℝ s) (hmaj : IsMajorantOn f s u)
    (hstrong : ∀ z ∈ s, StrongConvexOn s μ (u z))
    (hmm : IsInexactMMSequence s u ε x) (k : ℕ) :
    (μ / 4) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) + 2 * ε k := by
  have hx := (hmm k).1
  have hx1 := (hmm (k + 1)).1
  have hmid_mem : (1 / 2 : ℝ) • x (k + 1) + (1 / 2 : ℝ) • x k ∈ s :=
    hs hx1 hx (by norm_num) (by norm_num) (by norm_num)
  have hmin := (hmm k).2 _ hmid_mem
  have hsc := (hstrong (x k) hx).2 hx1 hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have hmaj_l := (hmaj (x k) hx).2 (x (k + 1)) hx1
  have hmaj_eq := (hmaj (x k) hx).1
  linarith

/-- **`O(1/N)` residual rate for inexact MM** with cumulative tolerance `∑_{k<N} ε k ≤ E`.
This differs from [razaviyayn2013] Theorem 1 by tracking additive subproblem tolerances. -/
@[main_result, cite razaviyayn2013 "Theorem 1, inexact MM O(1/N) rate" (relation := adapted)]
theorem inexact_mm_residual_rate {f : H → ℝ} {s : Set H} {u : H → H → ℝ}
    {ε : ℕ → ℝ} {x : ℕ → H} {μ lb E : ℝ} {N : ℕ}
    (hN : 0 < N) (hμ : 0 < μ) (hs : Convex ℝ s) (hmaj : IsMajorantOn f s u)
    (hstrong : ∀ z ∈ s, StrongConvexOn s μ (u z))
    (hmm : IsInexactMMSequence s u ε x)
    (hlb : ∀ z ∈ s, lb ≤ f z)
    (hE : ∑ k ∈ Finset.range N, ε k ≤ E) :
    ∃ k < N, ‖x (k + 1) - x k‖ ^ 2 ≤ 4 * (f (x 0) - lb + 2 * E) / (μ * (N : ℝ)) := by
  have hdec := inexact_mm_sufficient_decrease hs hmaj hstrong hmm
  have hsum : (μ / 4) * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
      f (x 0) - lb + 2 * E := by
    rw [Finset.mul_sum]
    have htel (n : ℕ) : ∑ k ∈ Finset.range n, (f (x k) - f (x (k + 1))) = f (x 0) - f (x n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, (μ / 4) * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1)) + 2 * ε k) :=
          Finset.sum_le_sum fun k _ ↦ hdec k
      _ = (f (x 0) - f (x N)) + 2 * ∑ k ∈ Finset.range N, ε k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel N]
      _ ≤ f (x 0) - lb + 2 * E := by linarith [hlb (x N) (hmm N).1, hE]
  by_contra hno
  push Not at hno
  have hgt : ∑ _ ∈ Finset.range N, 4 * (f (x 0) - lb + 2 * E) / (μ * (N : ℝ)) <
      ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt (show 0 < μ / 4 by positivity)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcancel : (μ / 4) * ((N : ℝ) * (4 * (f (x 0) - lb + 2 * E) / (μ * (N : ℝ)))) =
      f (x 0) - lb + 2 * E := by
    field_simp [hμ.ne', hNne]
  linarith

omit [InnerProductSpace ℝ H] in
/-- **Inexact MM cluster-point stationarity** when `ε k → 0` and `f (x k)` converges along `φ`
(with `f (x (φ k + 1)) → f xBar`). This differs from [razaviyayn2013] Theorem 1 by allowing
vanishing additive subproblem tolerances on arbitrary real Hilbert spaces. -/
@[cite razaviyayn2013 "Theorem 1, inexact MM cluster stationarity" (relation := adapted)]
theorem inexact_mm_cluster_stationarity {f : H → ℝ} {s : Set H} {u : H → H → ℝ}
    {ε : ℕ → ℝ} {x : ℕ → H} {xBar : H} {φ : ℕ → ℕ}
    (hmaj : IsMajorantOn f s u) (hmm : IsInexactMMSequence s u ε x)
    (hxBar : xBar ∈ s)
    (hε_tend : Tendsto ε atTop (𝓝 0))
    (hφ_mono : StrictMono φ)
    (hx_sub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar))
    (hf1_sub : Tendsto (fun k ↦ f (x (φ k + 1))) atTop (𝓝 (f xBar)))
    (hu_cont : ∀ y ∈ s, ContinuousAt (fun z ↦ u z y) xBar) :
    IsMinOn (u xBar) s xBar := by
  intro y hy
  have hle (k : ℕ) : f (x (φ k + 1)) ≤ u (x (φ k)) y + ε (φ k) :=
    ((hmaj (x (φ k)) (hmm (φ k)).1).2 (x (φ k + 1)) (hmm (φ k + 1)).1).trans ((hmm (φ k)).2 y hy)
  have hlim_l : Tendsto (fun k ↦ f (x (φ k + 1))) atTop (𝓝 (u xBar xBar)) := by
    rwa [(hmaj xBar hxBar).1]
  have hlim_r : Tendsto (fun k ↦ u (x (φ k)) y + ε (φ k)) atTop (𝓝 (u xBar y)) := by
    simpa using ((hu_cont y hy).tendsto.comp hx_sub).add (hε_tend.comp hφ_mono.tendsto_atTop)
  exact le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hle)

/-- **Relative-inexact MM KL convergence** ([attouch2013], [razaviyayn2013]): if the subproblem
inexactness satisfies `u (x k) (x (k + 1)) ≤ u (x k) y + η * ‖x (k + 1) - x k‖ ^ 2` with
`0 ≤ η < μ / 8`, the sequence still enjoys strict quadratic sufficient decrease and converges
with finite length to a limiting critical point under local KL. This differs from [attouch2013]
Theorem 2.9 by permitting relative minimization errors in arbitrary real Hilbert spaces. -/
@[main_result, cite attouch2013 "Theorem 2.9, KL convergence of relative-inexact MM"
    (relation := adapted)]
theorem inexact_mm_rel_kl_convergence {f : H → ℝ} {s : Set H} {u : H → H → ℝ}
    {x : ℕ → H} {φ : H → EReal} {C : Set H} {c μ η b : ℝ} {ξ : ℕ → StrongDual ℝ H}
    (hs : Convex ℝ s) (hmaj : IsMajorantOn f s u)
    (hstrong : ∀ z ∈ s, StrongConvexOn s μ (u z))
    (hη_gap : 0 < μ / 4 - 2 * η)
    (hmm : IsInexactMMSequence s u (fun k ↦ η * ‖x (k + 1) - x k‖ ^ 2) x)
    (hφ_eq : ∀ k, (φ (x k)).toReal = f (x k))
    (hC : IsCompact C) (hne : C.Nonempty) (hconst : ∀ z ∈ C, φ z = (c : EReal))
    (hlocal : ∀ z ∈ C, HasLocalSubdiffKLAt φ z) (hb : 0 < b)
    (hmem : ∀ k, ξ k ∈ limitingSubdiff φ (x k))
    (herr : ∀ k, ‖ξ (k + 1)‖ ≤ b * dist (x k) (x (k + 1)))
    (hdist : Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 0))
    (henergy : Tendsto (fun k ↦ f (x k)) atTop (𝓝 c)) :
    Summable (fun k ↦ dist (x k) (x (k + 1))) ∧
      ∃ z ∈ C, Tendsto x atTop (𝓝 z) ∧ (0 : StrongDual ℝ H) ∈ limitingSubdiff φ z := by
  have hdec (k : ℕ) :
      (μ / 4 - 2 * η) * dist (x k) (x (k + 1)) ^ 2 ≤
        (φ (x k)).toReal - (φ (x (k + 1))).toReal := by
    have hsuf := inexact_mm_sufficient_decrease hs hmaj hstrong hmm k
    rw [hφ_eq k, hφ_eq (k + 1), dist_comm, dist_eq_norm]
    linarith
  exact subdiffKL_critical_convergence_of_local_compact hC hne hconst hlocal hη_gap hb
    hmem hdec herr hdist (henergy.congr fun k ↦ (hφ_eq k).symm)

end InexactMM

section FirstOrderSurrogate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A **first-order surrogate** `u` of `f` on `s` with approximation smoothness `L ≥ 0`
([mairal2013]): `u` majorizes `f` on `s`, and the error gradient difference satisfies
`‖gU x y - g y‖ ≤ L * ‖y - x‖`. -/
def IsFirstOrderSurrogateOn (f : H → ℝ) (g : H → H) (s : Set H)
    (u : H → H → ℝ) (gU : H → H → H) (L : ℝ) : Prop :=
  IsMajorantOn f s u ∧
    ∀ x ∈ s, ∀ y ∈ s,
      HasFDerivAt (u x) (innerSL ℝ (gU x y)) y ∧
      ‖gU x y - g y‖ ≤ L * ‖y - x‖

/-- **First-order surrogate gradient bound** ([mairal2013]): at any unconstrained minimizer `x'`
of `u x`, `‖g x'‖ ≤ L * ‖x' - x‖`. This differs from [mairal2013] Section 2 by stating the bound
directly from `IsFirstOrderSurrogateOn` on arbitrary real Hilbert spaces. -/
@[cite mairal2013 "Section 2, first-order surrogate gradient bound" (relation := adapted)]
theorem firstOrderSurrogate_grad_norm_le {f : H → ℝ} {g : H → H} {u : H → H → ℝ}
    {gU : H → H → H} {L : ℝ} {x x' : H}
    (hsur : IsFirstOrderSurrogateOn f g Set.univ u gU L)
    (hmin : IsMinOn (u x) Set.univ x') :
    ‖g x'‖ ≤ L * ‖x' - x‖ := by
  have ⟨hderiv, hbd⟩ := hsur.2 x (Set.mem_univ x) x' (Set.mem_univ x')
  have hzero_f : innerSL ℝ (gU x x') = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (IsMinOn.isLocalMin hmin Filter.univ_mem) hderiv
  have hzero : gU x x' = 0 := by
    have h0 := congrArg (fun (l : StrongDual ℝ H) ↦ l (gU x x')) hzero_f
    simp only [innerSL_apply_apply, zero_apply] at h0
    exact inner_self_eq_zero.mp h0
  rw [hzero, zero_sub, norm_neg] at hbd
  exact hbd

/-- **`O(1/N)` squared gradient norm rate for first-order surrogate MM** ([mairal2013]) on
arbitrary real Hilbert spaces. This differs from [mairal2013] Proposition 2.2 by transferring
`mm_residual_rate` through `IsFirstOrderSurrogateOn` in arbitrary real Hilbert spaces. -/
@[main_result, cite mairal2013 "Proposition 2.2, O(1/N) gradient-norm rate for surrogate MM"
    (relation := adapted)]
theorem firstOrderSurrogate_grad_rate {f : H → ℝ} {g : H → H} {u : H → H → ℝ}
    {gU : H → H → H} {x : ℕ → H} {L μ lb : ℝ} {N : ℕ}
    (hN : 0 < N) (hμ : 0 < μ) (_hL : 0 ≤ L)
    (hsur : IsFirstOrderSurrogateOn f g Set.univ u gU L)
    (hstrong : ∀ z, StrongConvexOn Set.univ μ (u z))
    (hmm : IsMMSequence Set.univ u x)
    (hlb : ∀ z, lb ≤ f z) :
    ∃ k < N, ‖g (x (k + 1))‖ ^ 2 ≤ 2 * L ^ 2 * (f (x 0) - lb) / (μ * (N : ℝ)) := by
  obtain ⟨k, hk, hstep⟩ := mm_residual_rate hN convex_univ hsur.1
    (fun z _ ↦ hstrong z) hmm (fun z _ ↦ hlb z)
  refine ⟨k, hk, ?_⟩
  have hgn : ‖g (x (k + 1))‖ ≤ L * ‖x (k + 1) - x k‖ :=
    firstOrderSurrogate_grad_norm_le hsur (hmm k).2
  have hsq : ‖g (x (k + 1))‖ ^ 2 ≤ L ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    calc ‖g (x (k + 1))‖ ^ 2
        ≤ (L * ‖x (k + 1) - x k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgn 2
      _ = L ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := mul_pow ..
  have hstep' : ‖x (k + 1) - x k‖ ^ 2 ≤ 2 * (f (x 0) - lb) / (μ * (N : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 / μ by positivity)
    have hlhs : (2 / μ) * ((μ / 2) * ‖x (k + 1) - x k‖ ^ 2) = ‖x (k + 1) - x k‖ ^ 2 := by
      field_simp [hμ.ne']
    have hrhs : (2 / μ) * ((f (x 0) - lb) / (N : ℝ)) = 2 * (f (x 0) - lb) / (μ * (N : ℝ)) := by
      ring
    linarith
  calc ‖g (x (k + 1))‖ ^ 2
      ≤ L ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := hsq
    _ ≤ L ^ 2 * (2 * (f (x 0) - lb) / (μ * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep' (sq_nonneg L)
    _ = 2 * L ^ 2 * (f (x 0) - lb) / (μ * (N : ℝ)) := by ring

end FirstOrderSurrogate

section StochasticMM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step expected descent for stochastic MM** ([mairal2013], [razaviyayn2013]) on arbitrary
real Hilbert spaces `H` and arbitrary probability spaces `(Ω, P)`.
If `xNext = x - η • v` with `0 < η ≤ 1 / L`, `f` satisfies the `L`-smooth descent inequality,
the noise `e := v - g x` is conditionally unbiased (`∫ ⟪g x, e⟫ = 0`) and has second moment
bounded by `σSq`, then:
`(η / 2) * ∫ ‖g (x ω)‖ ^ 2 ∂P ≤ ∫ f (x ω) ∂P - ∫ f (xNext ω) ∂P + (L * η ^ 2 / 2) * σSq`.
This differs from [mairal2013] Section 3 by proving the exact expected descent over arbitrary
probability spaces and real Hilbert spaces. -/
@[main_result, cite mairal2013 "Section 3, stochastic MM expected descent" (relation := adapted)]
theorem stochastic_mm_one_step_expected
    {f : H → ℝ} {g : H → H} {L η σSq : ℝ}
    {x v : Ω → H}
    (hL : 0 < L) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hsmooth : ∀ a b : H, f b ≤ f a + ⟪g a, b - a⟫_ℝ + (L / 2) * ‖b - a‖ ^ 2)
    (hfx_int : Integrable (fun ω ↦ f (x ω)) P)
    (hfx1_int : Integrable (fun ω ↦ f (x ω - η • v ω)) P)
    (hg2_int : Integrable (fun ω ↦ ‖g (x ω)‖ ^ 2) P)
    (he2_int : Integrable (fun ω ↦ ‖v ω - g (x ω)‖ ^ 2) P)
    (hcross_int : Integrable (fun ω ↦ ⟪g (x ω), v ω - g (x ω)⟫_ℝ) P)
    (hunbiased : ∫ ω, ⟪g (x ω), v ω - g (x ω)⟫_ℝ ∂P = 0)
    (hvar : ∫ ω, ‖v ω - g (x ω)‖ ^ 2 ∂P ≤ σSq) :
    (η / 2) * ∫ ω, ‖g (x ω)‖ ^ 2 ∂P ≤
      ∫ ω, f (x ω) ∂P - ∫ ω, f (x ω - η • v ω) ∂P + (L * η ^ 2 / 2) * σSq := by
  have hpt (ω : Ω) :
      η * (1 - L * η / 2) * ‖g (x ω)‖ ^ 2 ≤
        (f (x ω) - f (x ω - η • v ω)) +
          (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ +
          (L * η ^ 2 / 2) * ‖v ω - g (x ω)‖ ^ 2 := by
    have hsm := hsmooth (x ω) (x ω - η • v ω)
    have hdiff : x ω - η • v ω - x ω = -(η • v ω) := by abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη_pos.le, mul_pow] at hsm
    have hv_split : v ω = g (x ω) + (v ω - g (x ω)) := by abel
    have hip : ⟪g (x ω), v ω⟫_ℝ = ‖g (x ω)‖ ^ 2 + ⟪g (x ω), v ω - g (x ω)⟫_ℝ := by
      conv_lhs => rw [hv_split, inner_add_right, real_inner_self_eq_norm_sq]
    have hnv : ‖v ω‖ ^ 2 =
        ‖g (x ω)‖ ^ 2 + 2 * ⟪g (x ω), v ω - g (x ω)⟫_ℝ + ‖v ω - g (x ω)‖ ^ 2 := by
      conv_lhs => rw [hv_split, norm_add_sq_real]
    rw [hip, hnv] at hsm
    linarith
  have hl_int : Integrable (fun ω ↦ η * (1 - L * η / 2) * ‖g (x ω)‖ ^ 2) P :=
    hg2_int.const_mul _
  have hr_int : Integrable (fun ω ↦
      (f (x ω) - f (x ω - η • v ω)) +
        (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ +
        (L * η ^ 2 / 2) * ‖v ω - g (x ω)‖ ^ 2) P :=
    ((hfx_int.sub hfx1_int).add (hcross_int.const_mul _)).add (he2_int.const_mul _)
  have hint := integral_mono hl_int hr_int hpt
  have hr_eq : ∫ ω, ((f (x ω) - f (x ω - η • v ω)) +
        (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ +
        (L * η ^ 2 / 2) * ‖v ω - g (x ω)‖ ^ 2) ∂P =
      (∫ ω, f (x ω) ∂P - ∫ ω, f (x ω - η • v ω) ∂P) +
        (L * η ^ 2 / 2) * ∫ ω, ‖v ω - g (x ω)‖ ^ 2 ∂P := by
    have h1 : ∫ ω, (f (x ω) - f (x ω - η • v ω) +
          (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ +
          (L * η ^ 2 / 2) * ‖v ω - g (x ω)‖ ^ 2) ∂P =
        ∫ ω, (f (x ω) - f (x ω - η • v ω) +
          (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ) ∂P +
        ∫ ω, (L * η ^ 2 / 2) * ‖v ω - g (x ω)‖ ^ 2 ∂P :=
      integral_add (f := fun ω ↦ f (x ω) - f (x ω - η • v ω) +
          (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ)
        (g := fun ω ↦ (L * η ^ 2 / 2) * ‖v ω - g (x ω)‖ ^ 2)
        ((hfx_int.sub hfx1_int).add (hcross_int.const_mul (-η + L * η ^ 2)))
        (he2_int.const_mul (L * η ^ 2 / 2))
    have h2 : ∫ ω, (f (x ω) - f (x ω - η • v ω) +
          (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ) ∂P =
        ∫ ω, (f (x ω) - f (x ω - η • v ω)) ∂P +
        ∫ ω, (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ ∂P :=
      integral_add (f := fun ω ↦ f (x ω) - f (x ω - η • v ω))
        (g := fun ω ↦ (-η + L * η ^ 2) * ⟪g (x ω), v ω - g (x ω)⟫_ℝ)
        (hfx_int.sub hfx1_int) (hcross_int.const_mul (-η + L * η ^ 2))
    have h3 : ∫ ω, (f (x ω) - f (x ω - η • v ω)) ∂P =
        ∫ ω, f (x ω) ∂P - ∫ ω, f (x ω - η • v ω) ∂P :=
      integral_sub hfx_int hfx1_int
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, hunbiased, mul_zero, add_zero]
  rw [integral_const_mul, hr_eq] at hint
  have hcoef : η / 2 ≤ η * (1 - L * η / 2) := by
    have : L * η ≤ 1 := by rwa [le_div_iff₀' hL] at hη_le
    nlinarith
  have hg2_nn : 0 ≤ ∫ ω, ‖g (x ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_mul := mul_le_mul_of_nonneg_left hvar (show 0 ≤ L * η ^ 2 / 2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hcoef hg2_nn, hint, hvar_mul]

/-- **Constant-step stochastic MM expected gradient rate**:
`∃ k < T, ∫ ‖g (x k ω)‖ ^ 2 ∂P ≤ 2 * (∫ f (x 0 ω) ∂P - lb) / (η * T) + L * η * σSq`.
This differs from [mairal2013] Section 3 by giving an explicit nonasymptotic finite-horizon bound
on arbitrary probability and real Hilbert spaces. -/
@[cite mairal2013 "Section 3, constant-step stochastic MM rate" (relation := adapted)]
theorem stochastic_mm_const_step_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {g : H → H} {L η σSq lb : ℝ} {T : ℕ}
    {x v : ℕ → Ω → H}
    (hT : 0 < T) (hL : 0 < L) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hsmooth : ∀ a b : H, f b ≤ f a + ⟪g a, b - a⟫_ℝ + (L / 2) * ‖b - a‖ ^ 2)
    (hupd : ∀ k ω, x (k + 1) ω = x k ω - η • v k ω)
    (hlb : ∀ a : H, lb ≤ f a)
    (hfx_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) P)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) P)
    (he2_int : ∀ k, Integrable (fun ω ↦ ‖v k ω - g (x k ω)‖ ^ 2) P)
    (hcross_int : ∀ k, Integrable (fun ω ↦ ⟪g (x k ω), v k ω - g (x k ω)⟫_ℝ) P)
    (hunbiased : ∀ k, ∫ ω, ⟪g (x k ω), v k ω - g (x k ω)⟫_ℝ ∂P = 0)
    (hvar : ∀ k, ∫ ω, ‖v k ω - g (x k ω)‖ ^ 2 ∂P ≤ σSq) :
    ∃ k < T, ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, f (x 0 ω) ∂P - lb) / (η * (T : ℝ)) + L * η * σSq := by
  have hstep (k : ℕ) :
      (η / 2) * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P ≤
        ∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P + (L * η ^ 2 / 2) * σSq := by
    have hfx1_eq : (fun ω ↦ f (x k ω - η • v k ω)) = fun ω ↦ f (x (k + 1) ω) := by
      funext ω; rw [hupd k ω]
    have h := stochastic_mm_one_step_expected hL hη_pos hη_le hsmooth (hfx_int k)
      (by rw [hfx1_eq]; exact hfx_int (k + 1)) (hg2_int k) (he2_int k) (hcross_int k)
      (hunbiased k) (hvar k)
    rwa [hfx1_eq] at h
  have htel (n : ℕ) : ∑ k ∈ Finset.range n, (∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P) =
      ∫ ω, f (x 0 ω) ∂P - ∫ ω, f (x n ω) ∂P := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hlb_int : lb ≤ ∫ ω, f (x T ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const lb) (hfx_int T) (fun ω ↦ hlb (x T ω))
  have hsum : (η / 2) * ∑ k ∈ Finset.range T, ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P ≤
      (∫ ω, f (x 0 ω) ∂P - lb) + (T : ℝ) * ((L * η ^ 2 / 2) * σSq) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range T, (η / 2) * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P
        ≤ ∑ k ∈ Finset.range T,
            (∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P + (L * η ^ 2 / 2) * σSq) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (∫ ω, f (x 0 ω) ∂P - ∫ ω, f (x T ω) ∂P) + (T : ℝ) * ((L * η ^ 2 / 2) * σSq) := by
          rw [Finset.sum_add_distrib, htel T, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (∫ ω, f (x 0 ω) ∂P - lb) + (T : ℝ) * ((L * η ^ 2 / 2) * σSq) := by linarith
  by_contra hno
  push Not at hno
  have hgt : ∑ _ ∈ Finset.range T,
      (2 * (∫ ω, f (x 0 ω) ∂P - lb) / (η * (T : ℝ)) + L * η * σSq) <
      ∑ k ∈ Finset.range T, ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hT⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt (half_pos hη_pos)
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcancel : (η / 2) * ((T : ℝ) *
      (2 * (∫ ω, f (x 0 ω) ∂P - lb) / (η * (T : ℝ)) + L * η * σSq)) =
      (∫ ω, f (x 0 ω) ∂P - lb) + (T : ℝ) * ((L * η ^ 2 / 2) * σSq) := by
    field_simp [hη_pos.ne', hTne]
  linarith

/-- **`O(T^{-1/2})` expected squared gradient-norm rate for stochastic MM** ([mairal2013]):
choosing `η = min (1 / L) (1 / √T)` yields an explicit `O(T^{-1/2})` bound on the best iterate's
expected squared gradient norm over any probability space and arbitrary real Hilbert space. This
differs from [mairal2013] Theorem 3.1 by deriving the explicit finite-horizon constant. -/
@[main_result, cite mairal2013 "Theorem 3.1, O(T^{-1/2}) stochastic MM rate"
    (relation := adapted)]
theorem stochastic_mm_sqrt_t_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {g : H → H} {L σSq lb : ℝ} {T : ℕ}
    {x v : ℕ → Ω → H}
    (hT : 0 < T) (hL : 0 < L) (hσ : 0 ≤ σSq)
    (hsmooth : ∀ a b : H, f b ≤ f a + ⟪g a, b - a⟫_ℝ + (L / 2) * ‖b - a‖ ^ 2)
    (hupd : ∀ k ω, x (k + 1) ω = x k ω - min (1 / L) (1 / Real.sqrt (T : ℝ)) • v k ω)
    (hlb : ∀ a : H, lb ≤ f a)
    (hfx_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) P)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) P)
    (he2_int : ∀ k, Integrable (fun ω ↦ ‖v k ω - g (x k ω)‖ ^ 2) P)
    (hcross_int : ∀ k, Integrable (fun ω ↦ ⟪g (x k ω), v k ω - g (x k ω)⟫_ℝ) P)
    (hunbiased : ∀ k, ∫ ω, ⟪g (x k ω), v k ω - g (x k ω)⟫_ℝ ∂P = 0)
    (hvar : ∀ k, ∫ ω, ‖v k ω - g (x k ω)‖ ^ 2 ∂P ≤ σSq) :
    ∃ k < T, ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, f (x 0 ω) ∂P - lb) * L / (T : ℝ) +
        (2 * (∫ ω, f (x 0 ω) ∂P - lb) + L * σSq) / Real.sqrt (T : ℝ) := by
  let η : ℝ := min (1 / L) (1 / Real.sqrt (T : ℝ))
  have hsqT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hη_pos : 0 < η := lt_min (div_pos one_pos hL) (div_pos one_pos hsqT_pos)
  have hη_le : η ≤ 1 / L := min_le_left _ _
  have hη_sq : η ≤ 1 / Real.sqrt (T : ℝ) := min_le_right _ _
  obtain ⟨k, hk, hbd⟩ := stochastic_mm_const_step_rate hT hL hη_pos hη_le hsmooth hupd hlb
    hfx_int hg2_int he2_int hcross_int hunbiased hvar
  refine ⟨k, hk, hbd.trans ?_⟩
  have hD_nn : 0 ≤ ∫ ω, f (x 0 ω) ∂P - lb := by
    have : lb ≤ ∫ ω, f (x 0 ω) ∂P := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const lb) (hfx_int 0) (fun ω ↦ hlb (x 0 ω))
    linarith
  have hinv_η : 1 / η ≤ L + Real.sqrt (T : ℝ) := by
    by_cases hcmp : 1 / L ≤ 1 / Real.sqrt (T : ℝ)
    · have : η = 1 / L := min_eq_left hcmp
      rw [this, one_div_one_div]; linarith [hsqT_pos]
    · push Not at hcmp
      have : η = 1 / Real.sqrt (T : ℝ) := min_eq_right hcmp.le
      rw [this, one_div_one_div]; linarith [hL]
  have hterm1 : 2 * (∫ ω, f (x 0 ω) ∂P - lb) / (η * (T : ℝ)) ≤
      2 * (∫ ω, f (x 0 ω) ∂P - lb) * L / (T : ℝ) +
        2 * (∫ ω, f (x 0 ω) ∂P - lb) / Real.sqrt (T : ℝ) := by
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have h1 : 2 * (∫ ω, f (x 0 ω) ∂P - lb) / (η * (T : ℝ)) =
        (2 * (∫ ω, f (x 0 ω) ∂P - lb) / (T : ℝ)) * (1 / η) := by
      field_simp [hη_pos.ne', hT_pos.ne']
    have h2 : (2 * (∫ ω, f (x 0 ω) ∂P - lb) / (T : ℝ)) * (L + Real.sqrt (T : ℝ)) =
        2 * (∫ ω, f (x 0 ω) ∂P - lb) * L / (T : ℝ) +
          2 * (∫ ω, f (x 0 ω) ∂P - lb) / Real.sqrt (T : ℝ) := by
      have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      field_simp [hT_pos.ne', hsqT_pos.ne']
      nlinarith [hsq]
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_left hinv_η (by positivity)
  have hterm2 : L * η * σSq ≤ L * σSq / Real.sqrt (T : ℝ) := by
    calc L * η * σSq = (L * σSq) * η := by ring
      _ ≤ (L * σSq) * (1 / Real.sqrt (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hη_sq (mul_nonneg hL.le hσ)
      _ = L * σSq / Real.sqrt (T : ℝ) := by ring
  linarith [hterm1, hterm2,
    show 2 * (∫ ω, f (x 0 ω) ∂P - lb) / Real.sqrt (T : ℝ) + L * σSq / Real.sqrt (T : ℝ) =
      (2 * (∫ ω, f (x 0 ω) ∂P - lb) + L * σSq) / Real.sqrt (T : ℝ) by ring]

/-- **Diminishing-stepsize stochastic MM convergence**: weighted sum of expected squared gradient
norms is uniformly bounded by `2 (E[f(x₀)] - lb) + L ∑ η_k² σ_k²`. This differs from [mairal2013]
Section 3 by stating the exact finite-horizon weighted sum inequality in Hilbert spaces. -/
@[cite mairal2013 "Section 3, diminishing-step stochastic MM bound" (relation := adapted)]
theorem stochastic_mm_diminishing_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {g : H → H} {L lb : ℝ} {η σSq : ℕ → ℝ} {T : ℕ}
    {x v : ℕ → Ω → H}
    (hL : 0 < L) (hη_pos : ∀ k, 0 < η k) (hη_le : ∀ k, η k ≤ 1 / L)
    (hsmooth : ∀ a b : H, f b ≤ f a + ⟪g a, b - a⟫_ℝ + (L / 2) * ‖b - a‖ ^ 2)
    (hupd : ∀ k ω, x (k + 1) ω = x k ω - η k • v k ω)
    (hlb : ∀ a : H, lb ≤ f a)
    (hfx_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) P)
    (hg2_int : ∀ k, Integrable (fun ω ↦ ‖g (x k ω)‖ ^ 2) P)
    (he2_int : ∀ k, Integrable (fun ω ↦ ‖v k ω - g (x k ω)‖ ^ 2) P)
    (hcross_int : ∀ k, Integrable (fun ω ↦ ⟪g (x k ω), v k ω - g (x k ω)⟫_ℝ) P)
    (hunbiased : ∀ k, ∫ ω, ⟪g (x k ω), v k ω - g (x k ω)⟫_ℝ ∂P = 0)
    (hvar : ∀ k, ∫ ω, ‖v k ω - g (x k ω)‖ ^ 2 ∂P ≤ σSq k) :
    ∑ k ∈ Finset.range T, η k * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, f (x 0 ω) ∂P - lb) + L * ∑ k ∈ Finset.range T, (η k) ^ 2 * σSq k := by
  have hstep (k : ℕ) :
      η k * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P ≤
        2 * (∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P) + L * (η k) ^ 2 * σSq k := by
    have hfx1_eq : (fun ω ↦ f (x k ω - η k • v k ω)) = fun ω ↦ f (x (k + 1) ω) := by
      funext ω; rw [hupd k ω]
    have h := stochastic_mm_one_step_expected hL (hη_pos k) (hη_le k) hsmooth (hfx_int k)
      (by rw [hfx1_eq]; exact hfx_int (k + 1)) (hg2_int k) (he2_int k) (hcross_int k)
      (hunbiased k) (hvar k)
    rw [hfx1_eq] at h
    linarith
  have htel (n : ℕ) : ∑ k ∈ Finset.range n, (∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P) =
      ∫ ω, f (x 0 ω) ∂P - ∫ ω, f (x n ω) ∂P := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hlb_int : lb ≤ ∫ ω, f (x T ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const lb) (hfx_int T) (fun ω ↦ hlb (x T ω))
  calc ∑ k ∈ Finset.range T, η k * ∫ ω, ‖g (x k ω)‖ ^ 2 ∂P
      ≤ ∑ k ∈ Finset.range T,
          (2 * (∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P) + L * (η k) ^ 2 * σSq k) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 2 * (∫ ω, f (x 0 ω) ∂P - ∫ ω, f (x T ω) ∂P) +
          L * ∑ k ∈ Finset.range T, (η k) ^ 2 * σSq k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel T, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ 2 * (∫ ω, f (x 0 ω) ∂P - lb) + L * ∑ k ∈ Finset.range T, (η k) ^ 2 * σSq k := by
        linarith

end StochasticMM

section IncrementalMISO

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Refresh anchor `i` of a finite-sum MISO table `z : Fin n → H` to `xNext`. -/
def misoAnchorUpdate {n : ℕ} (z : Fin n → H) (i : Fin n) (xNext : H) : Fin n → H :=
  Function.update z i xNext

/-- Finite-prefix recursion for the random MISO anchor table driven by `u : Fin k → Fin n`. -/
def misoAnchorPrefix {n : ℕ} (next : (Fin n → H) → H) (z₀ : Fin n → H) :
    ∀ k : ℕ, (Fin k → Fin n) → (Fin n → H)
  | 0, _ => z₀
  | k + 1, u =>
    let z := misoAnchorPrefix next z₀ k (Fin.init u)
    misoAnchorUpdate z (u (Fin.last k)) (next z)

/-- Actual infinite-horizon random MISO anchor trajectory driven by `ω : ℕ → Fin n`. -/
def misoAnchorSeq {n : ℕ} (next : (Fin n → H) → H) (z₀ : Fin n → H) (ω : ℕ → Fin n) (k : ℕ) :
    Fin n → H :=
  misoAnchorPrefix next z₀ k (ω ∘ Fin.val)

omit [InnerProductSpace ℝ H] in
/-- **MISO one-step expected anchor contraction** ([mairal2013], Proposition 3.4) on arbitrary
real Hilbert spaces `H`.
When the incremental surrogate minimizer `xNext` satisfies `‖xNext - xStar‖ ^ 2 ≤ q * D(z)`
(where `D(z) := (1 / n) * ∑ i, ‖z i - xStar‖ ^ 2`, and `q = (1 - μ / L) ^ 2 < 1` for
`μ`-strongly convex `L`-smooth quadratic surrogates), refreshing one uniformly chosen index
`i : Fin n` contracts the expected anchor potential by `1 - (1 - q) / n`. This differs from
[mairal2013] Proposition 3.4 by stating the contraction for arbitrary real Hilbert spaces and
general contraction factors `q`. -/
@[main_result, cite mairal2013 "Proposition 3.4, MISO one-step expected contraction"
    (relation := adapted)]
theorem miso_one_step_contraction {n : ℕ} (hn : 0 < n) {q : ℝ} {xStar xNext : H}
    (z : Fin n → H)
    (hstep : ‖xNext - xStar‖ ^ 2 ≤ q * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖z i - xStar‖ ^ 2)) :
    let D (w : Fin n → H) := (1 / (n : ℝ)) * ∑ i : Fin n, ‖w i - xStar‖ ^ 2
    (1 / (n : ℝ)) * ∑ i : Fin n, D (misoAnchorUpdate z i xNext) ≤
      (1 - (1 - q) / (n : ℝ)) * D z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let D (w : Fin n → H) := (1 / (n : ℝ)) * ∑ i : Fin n, ‖w i - xStar‖ ^ 2
  have hsum_upd (i : Fin n) :
      ∑ j : Fin n, ‖misoAnchorUpdate z i xNext j - xStar‖ ^ 2 =
        (∑ j : Fin n, ‖z j - xStar‖ ^ 2) - ‖z i - xStar‖ ^ 2 + ‖xNext - xStar‖ ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ ‖misoAnchorUpdate z i xNext j - xStar‖ ^ 2)
      (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ ‖z j - xStar‖ ^ 2) (Finset.mem_univ i)
    have heq : ∑ j ∈ Finset.univ.erase i, ‖misoAnchorUpdate z i xNext j - xStar‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase i, ‖z j - xStar‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [misoAnchorUpdate, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [misoAnchorUpdate, Function.update_self] at h1
    dsimp only [misoAnchorUpdate] at heq ⊢
    linarith
  have havg : (1 / (n : ℝ)) * ∑ i : Fin n, D (misoAnchorUpdate z i xNext) =
      (1 - 1 / (n : ℝ)) * D z + (1 / (n : ℝ)) * ‖xNext - xStar‖ ^ 2 := by
    dsimp only [D]
    have htot : ∑ i : Fin n, ∑ j : Fin n, ‖misoAnchorUpdate z i xNext j - xStar‖ ^ 2 =
        ((n : ℝ) - 1) * (∑ j : Fin n, ‖z j - xStar‖ ^ 2) + (n : ℝ) * ‖xNext - xStar‖ ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, ‖misoAnchorUpdate z i xNext j - xStar‖ ^ 2
          = ∑ i : Fin n,
              ((∑ j : Fin n, ‖z j - xStar‖ ^ 2) - ‖z i - xStar‖ ^ 2 + ‖xNext - xStar‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hsum_upd i
        _ = (n : ℝ) * (∑ j : Fin n, ‖z j - xStar‖ ^ 2) -
              (∑ i : Fin n, ‖z i - xStar‖ ^ 2) + (n : ℝ) * ‖xNext - xStar‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * (∑ j : Fin n, ‖z j - xStar‖ ^ 2) +
              (n : ℝ) * ‖xNext - xStar‖ ^ 2 := by ring
    rw [← Finset.mul_sum, htot]
    field_simp [hn_pos.ne']
  dsimp only
  rw [havg]
  have hstep_mul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 1 / (n : ℝ) by positivity)
  linarith [show (1 - 1 / (n : ℝ)) * D z + (1 / (n : ℝ)) * (q * D z) =
    (1 - (1 - q) / (n : ℝ)) * D z by field_simp [hn_pos.ne']; ring]

omit [InnerProductSpace ℝ H] in
/-- **MISO expected linear convergence on `Measure.infinitePi`** ([mairal2013], Proposition 3.4):
for the actual uniformly sampled finite-sum MISO trajectory `misoAnchorSeq next z₀ ω k` over the
infinite i.i.d. uniform product law on `ℕ → Fin n`, the expected anchor potential contracts at the
exact geometric rate `(1 - (1 - q) / n) ^ k` (on arbitrary real Hilbert spaces, no finite
dimensionality or measurability assumptions required). This differs from [mairal2013]
Proposition 3.4 by instantiating the i.i.d. uniform process directly on `Measure.infinitePi`. -/
@[main_result, cite mairal2013 "Proposition 3.4, MISO global expected linear rate"
    (relation := adapted)]
theorem miso_expected_linear_rate {n : ℕ} [NeZero n] {q : ℝ} (_hq_nn : 0 ≤ q) (_hq_le : q ≤ 1)
    {xStar : H} (next : (Fin n → H) → H)
    (hstep : ∀ z, ‖next z - xStar‖ ^ 2 ≤ q * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖z i - xStar‖ ^ 2))
    (z₀ : Fin n → H) :
    let p : ℕ → PMF (Fin n) := fun _ ↦ PMF.uniformOfFintype (Fin n)
    let μ := Measure.infinitePi (fun k ↦ (p k).toMeasure)
    let D (w : Fin n → H) := (1 / (n : ℝ)) * ∑ i : Fin n, ‖w i - xStar‖ ^ 2
    ∀ k : ℕ, ∫ ω : ℕ → Fin n, D (misoAnchorSeq next z₀ ω k) ∂μ ≤
      (1 - (1 - q) / (n : ℝ)) ^ k * D z₀ := by
  have hn : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_nn : 0 ≤ 1 - (1 - q) / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact sub_nonneg.mpr ((div_le_one hn_pos).mpr (by linarith))
  intro p μ D k
  induction k with
  | zero =>
    simp only [misoAnchorSeq, misoAnchorPrefix, pow_zero, one_mul,
      integral_const, probReal_univ, one_smul]
    exact le_rfl
  | succ k ih =>
    let f : (Fin k → Fin n) → Fin n → ℝ := fun u i ↦
      let z := misoAnchorPrefix next z₀ k u
      D (misoAnchorUpdate z i (next z))
    have hlhs : (fun ω : ℕ → Fin n ↦ D (misoAnchorSeq next z₀ ω (k + 1))) =
        fun ω ↦ f (ω ∘ Fin.val) (ω k) := by
      funext ω; rfl
    rw [hlhs, integral_infinitePi_finPrefix_step p k f]
    have hpt (ω : ℕ → Fin n) :
        ∑ i : Fin n, (p k i).toReal • f (ω ∘ Fin.val) i ≤
          (1 - (1 - q) / (n : ℝ)) * D (misoAnchorSeq next z₀ ω k) := by
      have hp_eq (i : Fin n) : (p k i).toReal = 1 / (n : ℝ) := by
        simp [p, PMF.uniformOfFintype_apply, one_div]
      simp only [hp_eq, smul_eq_mul, ← Finset.mul_sum]
      exact miso_one_step_contraction hn (misoAnchorSeq next z₀ ω k)
        (hstep (misoAnchorSeq next z₀ ω k))
    have hint_l : Integrable (fun ω : ℕ → Fin n ↦ ∑ i, (p k i).toReal • f (ω ∘ Fin.val) i) μ := by
      let g : (Fin k → Fin n) → ℝ := fun u ↦ ∑ i, (p k i).toReal • f u i
      have hmeas : Measurable (fun ω : ℕ → Fin n ↦ g (ω ∘ Fin.val)) :=
        (measurable_of_finite g).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
      obtain ⟨C, hC⟩ := (Set.toFinite (Set.range g)).isCompact.isBounded.exists_norm_le
      refine Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)
      exact hC _ ⟨ω ∘ Fin.val, rfl⟩
    have hint_r : Integrable (fun ω : ℕ → Fin n ↦ D (misoAnchorSeq next z₀ ω k)) μ := by
      let g : (Fin k → Fin n) → ℝ := fun u ↦ D (misoAnchorPrefix next z₀ k u)
      have hmeas : Measurable (fun ω : ℕ → Fin n ↦ g (ω ∘ Fin.val)) :=
        (measurable_of_finite g).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
      obtain ⟨C, hC⟩ := (Set.toFinite (Set.range g)).isCompact.isBounded.exists_norm_le
      refine Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)
      exact hC _ ⟨ω ∘ Fin.val, rfl⟩
    calc ∫ ω, ∑ i, (p k i).toReal • f (ω ∘ Fin.val) i ∂μ
        ≤ ∫ ω, (1 - (1 - q) / (n : ℝ)) * D (misoAnchorSeq next z₀ ω k) ∂μ :=
          integral_mono hint_l (hint_r.const_mul _) hpt
      _ = (1 - (1 - q) / (n : ℝ)) * ∫ ω, D (misoAnchorSeq next z₀ ω k) ∂μ :=
          integral_const_mul ..
      _ ≤ (1 - (1 - q) / (n : ℝ)) * ((1 - (1 - q) / (n : ℝ)) ^ k * D z₀) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
      _ = (1 - (1 - q) / (n : ℝ)) ^ (k + 1) * D z₀ := by ring

end IncrementalMISO

end OptimizationDynamics
