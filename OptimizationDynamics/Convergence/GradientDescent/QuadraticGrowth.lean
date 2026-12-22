/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/GradientDominance.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026x]).
Changes: shared actual gradient steps, derivative and PL objects, actual minimizing
trajectories, and standard metric distance and projection interfaces.
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OptimizationDynamics.Convergence.GradientDescent.Nonconvex
import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Constructed minimizing PL trajectories and quadratic distance bounds -/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {g : H → H} {L : NNReal} {μ fmin : ℝ}

/-- A global objective floor and actual Lipschitz gradient give the self-bound on the
gradient square. This differs from [paperlib2026x] by deriving it through the existing
actual `gradientStep` descent estimate and the shared derivative interface. -/
@[main_result, cite paperlib2026x (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Actual gradient square at most 2L times the objective gap")]
theorem gradientStep_gradient_norm_sq_le_objective_gap
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hlower : ∀ x, fmin ≤ f x) (x : H) :
    ‖g x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - fmin) := by
  have hd := gradientStep_objective_le (η := (L : ℝ)⁻¹) (x := x) hF hLip
  have hc : (L : ℝ)⁻¹ - (L : ℝ) * (L : ℝ)⁻¹ ^ 2 / 2 = (2 * (L : ℝ))⁻¹ := by
    field_simp
    ring
  rw [hc] at hd
  have hb : ‖g x‖ ^ 2 / (2 * (L : ℝ)) ≤ f x - fmin := by
    rw [div_eq_mul_inv, mul_comm]
    linarith only [hd, hlower (gradientStep (L : ℝ)⁻¹ g x)]
  have hh := (div_le_iff₀ (mul_pos zero_lt_two hL)).mp hb
  simpa only [mul_comm] using hh

private lemma gd_sqrt_path_bound
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x) {η : ℝ} (hη : η ∈ Ioo 0 (2 / (L : ℝ)))
    (x₀ : H) (k : ℕ) :
    let u := (gradientStep η g)^[k] x₀
    let uNext := (gradientStep η g)^[k + 1] x₀
    (1 - η * (L : ℝ) / 2) * Real.sqrt (μ / 2) * ‖uNext - u‖ ≤
      Real.sqrt (f u - fmin) - Real.sqrt (f uNext - fmin) := by
  intro u uNext
  let r := Real.sqrt (f u - fmin)
  let rNext := Real.sqrt (f uNext - fmin)
  have hηL : η * (L : ℝ) < 2 := (lt_div_iff₀ hL).mp hη.2
  have hfac : 0 < 1 - η * (L : ℝ) / 2 := by linarith
  have hnext : uNext = u - η • g u := Function.iterate_succ_apply' _ k x₀
  have hd := gradientStep_objective_le (η := η) (x := u) hF hLip
  rw [show gradientStep η g u = uNext from hnext.symm] at hd
  have hdesc : η * (1 - η * (L : ℝ) / 2) * ‖g u‖ ^ 2 ≤
      (f u - fmin) - (f uNext - fmin) := by nlinarith only [hd]
  have hu : 0 ≤ f u - fmin := sub_nonneg.mpr (hlower u)
  have huNext : 0 ≤ f uNext - fmin := sub_nonneg.mpr (hlower uNext)
  rcases hu.eq_or_lt with hu0 | hupos
  · have hgnorm := gradientStep_gradient_norm_sq_le_objective_gap hF hLip hL hlower u
    rw [← hu0, mul_zero] at hgnorm
    have hgz : g u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hgnorm (sq_nonneg _)))
    have heq : uNext = u := by rw [hnext, hgz, smul_zero, sub_zero]
    simp [heq]
  · have hrpos : 0 < r := Real.sqrt_pos.mpr hupos
    have hrle : rNext ≤ r := Real.sqrt_le_sqrt (by
      have hh : 0 ≤ η * (1 - η * (L : ℝ) / 2) * ‖g u‖ ^ 2 :=
        mul_nonneg (mul_nonneg hη.1.le hfac.le) (sq_nonneg _)
      linarith only [hdesc, hh])
    have hdiff : (r - rNext) * (r + rNext) = (f u - fmin) - (f uNext - fmin) := by
      rw [show (r - rNext) * (r + rNext) = r ^ 2 - rNext ^ 2 by ring,
        Real.sq_sqrt hu, Real.sq_sqrt huNext]
    have hplsqrt : Real.sqrt (2 * μ) * r ≤ ‖g u‖ := by
      rw [← Real.sqrt_mul (mul_nonneg zero_le_two hμ.le), ← Real.sqrt_sq (norm_nonneg (g u))]
      exact Real.sqrt_le_sqrt (hPL u)
    have hnorm : ‖uNext - u‖ = η * ‖g u‖ := by
      rw [hnext, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη.1.le]
    have hprod : (1 - η * (L : ℝ) / 2) * Real.sqrt (2 * μ) * r * ‖uNext - u‖ ≤
        (r - rNext) * (2 * r) := by
      calc
        _ = η * (1 - η * (L : ℝ) / 2) * (Real.sqrt (2 * μ) * r) * ‖g u‖ := by rw [hnorm]; ring
        _ ≤ η * (1 - η * (L : ℝ) / 2) * ‖g u‖ * ‖g u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hplsqrt
            (mul_nonneg hη.1.le hfac.le)) (norm_nonneg _)
        _ = η * (1 - η * (L : ℝ) / 2) * ‖g u‖ ^ 2 := by ring
        _ ≤ (f u - fmin) - (f uNext - fmin) := hdesc
        _ = (r - rNext) * (r + rNext) := hdiff.symm
        _ ≤ (r - rNext) * (2 * r) := mul_le_mul_of_nonneg_left
          (by linarith only [hrle]) (sub_nonneg.mpr hrle)
    have hsqrt : Real.sqrt (2 * μ) = 2 * Real.sqrt (μ / 2) := by
      rw [show 2 * μ = 4 * (μ / 2) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfinal : ((1 - η * (L : ℝ) / 2) * Real.sqrt (μ / 2) * ‖uNext - u‖) * (2 * r) ≤
        (r - rNext) * (2 * r) := by
      rw [hsqrt] at hprod
      nlinarith only [hprod]
    exact le_of_mul_le_mul_right hfinal (by positivity)

variable [CompleteSpace H]

/-- The actual gradient-descent trajectory under global PL has finite length and a
constructed global-minimum limit in a real Hilbert space. This differs from [paperlib2026x]
by exposing the actual shared trajectory, its convergence and length, and using the shared
PL objective rate. No minimum, cluster point, compact sublevel, or convexity is supplied. -/
@[main_result, cite paperlib2026x (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Constructed minimizing limit and finite length in real Hilbert spaces")]
theorem gradientDescent_tendsto_minimum_of_pl
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x) {η : ℝ} (hη : 0 < η)
    (hstep : η * (L : ℝ) ≤ 1) (hημ : η * μ ≤ 1) (x₀ : H) :
    ∃ xStar : H,
      Tendsto (fun k ↦ (gradientStep η g)^[k] x₀) atTop (𝓝 xStar) ∧ f xStar = fmin ∧
      Summable (fun k ↦ dist ((gradientStep η g)^[k] x₀) ((gradientStep η g)^[k + 1] x₀)) ∧
      (1 - η * (L : ℝ) / 2) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ ≤
        Real.sqrt (f x₀ - fmin) := by
  let u : ℕ → H := fun k ↦ (gradientStep η g)^[k] x₀
  let r : ℕ → ℝ := fun k ↦ Real.sqrt (f (u k) - fmin)
  let a : ℝ := (1 - η * (L : ℝ) / 2) * Real.sqrt (μ / 2)
  have ha : 0 < a := by
    have hf : 0 < 1 - η * (L : ℝ) / 2 := by linarith only [hstep]
    exact mul_pos hf (Real.sqrt_pos.mpr (half_pos hμ))
  have hηrange : η ∈ Ioo 0 (2 / (L : ℝ)) := ⟨hη,
    (lt_div_iff₀ hL).mpr (hstep.trans_lt (by norm_num))⟩
  have hbound (k : ℕ) : ‖u (k + 1) - u k‖ ≤ a⁻¹ * (r k - r (k + 1)) :=
    (le_inv_mul_iff₀ ha).mpr (gd_sqrt_path_bound hF hLip hL hμ hPL hlower hηrange x₀ k)
  have hsum (N : ℕ) : (∑ k ∈ Finset.range N, dist (u k) (u (k + 1))) ≤ a⁻¹ * r 0 := by
    calc
      _ = ∑ k ∈ Finset.range N, ‖u (k + 1) - u k‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [dist_comm, dist_eq_norm]
      _ ≤ ∑ k ∈ Finset.range N, a⁻¹ * (r k - r (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hbound k
      _ = a⁻¹ * (r 0 - r N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ a⁻¹ * r 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
        (inv_nonneg.mpr ha.le)
  have hsumm : Summable (fun k ↦ dist (u k) (u (k + 1))) :=
    summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum
  obtain ⟨xStar, hxStar⟩ := CompleteSpace.complete (cauchySeq_of_summable_dist hsumm)
  have hdecay : Tendsto (fun k ↦ f (u k) - fmin) atTop (𝓝 0) := by
    have hρ : 0 ≤ 1 - η * μ := sub_nonneg.mpr hημ
    have hρ₁ : 1 - η * μ < 1 := by nlinarith only [mul_pos hη hμ]
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁).mul_const (f x₀ - fmin)
    rw [zero_mul] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ sub_nonneg.mpr (hlower (u k)))
      (fun k ↦ gradientDescent_linear_convergence_of_pl hF hLip hη hstep hημ hPL x₀ k)
  have hfcont : Continuous f :=
    (show Differentiable ℝ f from fun x ↦ (hF x).differentiableAt).continuous
  have hcost : f xStar = fmin := sub_eq_zero.mp
    (tendsto_nhds_unique (((hfcont.tendsto xStar).comp hxStar).sub_const fmin) hdecay)
  have hdist : ‖x₀ - xStar‖ ≤ a⁻¹ * r 0 := by
    have hdlim : Tendsto (fun N ↦ dist (u 0) (u N)) atTop (𝓝 ‖x₀ - xStar‖) := by
      simpa only [u, Function.iterate_zero_apply, dist_eq_norm] using
        (tendsto_const_nhds.dist hxStar)
    exact le_of_tendsto hdlim (Eventually.of_forall fun N ↦
      (dist_le_range_sum_dist u N).trans (hsum N))
  exact ⟨xStar, hxStar, hcost, hsumm, (le_inv_mul_iff₀ ha).mp hdist⟩

private lemma exists_minimum_epsilon_distance
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : H) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ xStar, f xStar = fmin ∧
      (1 - ε) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ ≤ Real.sqrt (f x₀ - fmin) := by
  let η := min (L : ℝ)⁻¹ (min (2 * ε / (L : ℝ)) μ⁻¹)
  have hη : 0 < η := lt_min (inv_pos.mpr hL)
    (lt_min (div_pos (mul_pos zero_lt_two hε.1) hL) (inv_pos.mpr hμ))
  have hηL : η ≤ (L : ℝ)⁻¹ := min_le_left _ _
  have hηε : η ≤ 2 * ε / (L : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hημ : η ≤ μ⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hstep : η * (L : ℝ) ≤ 1 := (le_div_iff₀ hL).mp (by simpa only [one_div] using hηL)
  have hstepμ : η * μ ≤ 1 := (le_div_iff₀ hμ).mp (by simpa only [one_div] using hημ)
  obtain ⟨xStar, _, hcost, _, hdist⟩ :=
    gradientDescent_tendsto_minimum_of_pl hF hLip hL hμ hPL hlower hη hstep hstepμ x₀
  have hfac : 1 - ε ≤ 1 - η * (L : ℝ) / 2 := by
    have hh := (le_div_iff₀ hL).mp hηε
    linarith only [hh]
  exact ⟨xStar, hcost, (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)) (norm_nonneg _)).trans hdist⟩

/-- Global PL and actual Lipschitz-gradient descent construct a nonempty minimum set
and its sharp quadratic distance bound. This differs from [paperlib2026x] by constructing
actual shared minimizing paths first and using the standard `Metric.infDist`. Convexity,
finite-dimensionality, compactness, and a supplied minimizer are unnecessary. -/
@[main_result, cite paperlib2026x (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Constructed minimum attainment and sharp μ/2 quadratic distance bound")]
theorem polyakLojasiewicz_minimum_exists_and_distance_sq_le
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : H) :
    {z : H | f z = fmin}.Nonempty ∧
      μ / 2 * Metric.infDist x₀ {z : H | f z = fmin} ^ 2 ≤ f x₀ - fmin := by
  obtain ⟨z₀, hz₀, _⟩ := exists_minimum_epsilon_distance hF hLip hL hμ hPL hlower x₀
    (ε := 1 / 2) (by norm_num)
  refine ⟨⟨z₀, hz₀⟩, ?_⟩
  have heps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (1 - ε) ^ 2 * (μ / 2) * Metric.infDist x₀ {z : H | f z = fmin} ^ 2 ≤ f x₀ - fmin := by
    intro ε hε
    obtain ⟨z, hz, hdist⟩ := exists_minimum_epsilon_distance hF hLip hL hμ hPL hlower x₀ hε
    have hinf : Metric.infDist x₀ {z : H | f z = fmin} ≤ ‖x₀ - z‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hz
    have hε₁ : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
    have hleft : 0 ≤ (1 - ε) * Real.sqrt (μ / 2) := mul_nonneg hε₁ (Real.sqrt_nonneg _)
    have hh := (mul_le_mul_of_nonneg_left hinf hleft).trans hdist
    have hs := pow_le_pow_left₀ (mul_nonneg hleft Metric.infDist_nonneg) hh 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (half_pos hμ).le,
      Real.sq_sqrt (sub_nonneg.mpr (hlower x₀))] at hs
    exact hs
  have hlim : Tendsto (fun ε : ℝ ↦
      (1 - ε) ^ 2 * (μ / 2) * Metric.infDist x₀ {z : H | f z = fmin} ^ 2)
      (𝓝[>] 0) (𝓝 ((1 - 0) ^ 2 * (μ / 2) * Metric.infDist x₀ {z : H | f z = fmin} ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have htail := eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ heps ε hε
  simpa using le_of_tendsto hlim htail

/-- Convex PL objectives on complete real inner-product spaces have an attained closest
global minimum with the sharp quadratic growth bound. This differs from [paperlib2026x]
by reusing the existing metric projection onto the constructed minimum set, without a
parallel quadratic-growth or projection object and without a supplied minimum. -/
@[main_result, cite paperlib2026x (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Constructed closest convex minimum with μ/2 quadratic distance growth")]
theorem polyakLojasiewicz_nearest_minimizer_of_convex
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x) (hf : ConvexOn ℝ univ f) (x₀ : H) :
    ∃ z, f z = fmin ∧ IsMinOn f univ z ∧
      ‖x₀ - z‖ = Metric.infDist x₀ {z : H | f z = fmin} ∧
      μ / 2 * ‖x₀ - z‖ ^ 2 ≤ f x₀ - fmin := by
  let S : Set H := {z | f z = fmin}
  obtain ⟨hne, hgrowth⟩ :=
    polyakLojasiewicz_minimum_exists_and_distance_sq_le hF hLip hL hμ hPL hlower x₀
  have hfcont : Continuous f :=
    (show Differentiable ℝ f from fun x ↦ (hF x).differentiableAt).continuous
  have hclosed : IsClosed S := isClosed_eq hfcont continuous_const
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hh := hf.2 (mem_univ x) (mem_univ y) ha hb hab
    rw [hx, hy, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul] at hh
    exact le_antisymm hh (hlower _)
  have hP := isMetricProjection_metricProjection hne hclosed.isComplete hconv
  let z := metricProjection S x₀
  have hz : f z = fmin := hP.mem x₀
  have hdist : ‖x₀ - z‖ = Metric.infDist x₀ S := by
    simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using! hP.norm_sub_apply_eq_iInf x₀
  refine ⟨z, hz, ?_, hdist, ?_⟩
  · intro y _
    change f z ≤ f y
    rw [hz]
    exact hlower y
  · change μ / 2 * Metric.infDist x₀ S ^ 2 ≤ f x₀ - fmin at hgrowth
    rwa [← hdist] at hgrowth

omit [CompleteSpace H] in
/-- Finite-dimensional nonconvex PL objectives have an attained closest minimum and
the sharp quadratic distance bound. This differs from [paperlib2026x] by constructing
minimum attainment through the shared actual descent path and then using mathlib's
closed-set nearest-point theorem, without a supplied minimum or a convexity assumption. -/
@[main_result, cite paperlib2026x (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Constructed closest finite-dimensional nonconvex minimum and sharp distance bound")]
theorem polyakLojasiewicz_nearest_minimizer_of_finite_dimensional [FiniteDimensional ℝ H]
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : H) :
    ∃ z, f z = fmin ∧ IsMinOn f univ z ∧
      ‖x₀ - z‖ = Metric.infDist x₀ {z : H | f z = fmin} ∧
      μ / 2 * ‖x₀ - z‖ ^ 2 ≤ f x₀ - fmin := by
  obtain ⟨hne, hgrowth⟩ :=
    polyakLojasiewicz_minimum_exists_and_distance_sq_le hF hLip hL hμ hPL hlower x₀
  have hclosed : IsClosed {z : H | f z = fmin} := isClosed_eq
    (show Differentiable ℝ f from fun x ↦ (hF x).differentiableAt).continuous continuous_const
  obtain ⟨z, hz, hdist⟩ := hclosed.exists_infDist_eq_dist hne x₀
  have hn : ‖x₀ - z‖ = Metric.infDist x₀ {z : H | f z = fmin} := by
    simpa only [dist_eq_norm] using hdist.symm
  refine ⟨z, hz, ?_, hn, ?_⟩
  · intro y _
    change f z ≤ f y
    rw [hz]
    exact hlower y
  · rwa [← hn] at hgrowth

omit [CompleteSpace H] in
/-- Convex metric quadratic growth implies the shared PL inequality with modulus `μ/4`.
This differs from [paperlib2026x] by using the actual minimum level set and `Metric.infDist`
directly, without an attained nearest point, ambient completeness, finite dimension,
gradient Lipschitzness, or a parallel quadratic-growth predicate. -/
@[main_result, cite paperlib2026x (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Convex metric quadratic growth implies μ/4 PL without completeness")]
theorem polyakLojasiewicz_of_convex_distance_growth
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hf : ConvexOn ℝ univ f)
    (hμ : 0 < μ) (hlower : ∀ x, fmin ≤ f x) (hne : {z : H | f z = fmin}.Nonempty)
    (hgrowth : ∀ x, μ / 2 * Metric.infDist x {z : H | f z = fmin} ^ 2 ≤ f x - fmin) :
    IsPolyakLojasiewicz (μ / 4) f g fmin := by
  intro x
  have hgap : 0 ≤ f x - fmin := sub_nonneg.mpr (hlower x)
  have hsupport (z : H) (hz : f z = fmin) : f x - fmin ≤ ‖g x‖ * ‖x - z‖ := by
    have hh := hf.fderiv_apply_sub_le (mem_univ x) (mem_univ z) (hF x)
    rw [innerSL_apply_apply, hz, show z - x = -(x - z) by abel, inner_neg_right] at hh
    exact (by linarith only [hh] : f x - fmin ≤ ⟪g x, x - z⟫_ℝ).trans (real_inner_le_norm _ _)
  by_cases hg : g x = 0
  · obtain ⟨z, hz⟩ := hne
    have hh := hsupport z hz
    rw [hg, norm_zero, zero_mul] at hh
    have hzero : f x - fmin = 0 := le_antisymm hh hgap
    rw [hzero, mul_zero, hg, norm_zero, zero_pow two_ne_zero]
  · have hn : 0 < ‖g x‖ := norm_pos_iff.mpr hg
    have hdist : (f x - fmin) / ‖g x‖ ≤ Metric.infDist x {z : H | f z = fmin} := by
      apply (Metric.le_infDist hne).mpr
      intro z hz
      apply (div_le_iff₀ hn).mpr
      simpa only [dist_eq_norm, mul_comm] using hsupport z hz
    have hprod : f x - fmin ≤ ‖g x‖ * Metric.infDist x {z : H | f z = fmin} := by
      simpa only [mul_comm] using (div_le_iff₀ hn).mp hdist
    have hsquare : (f x - fmin) ^ 2 ≤ ‖g x‖ ^ 2 *
        Metric.infDist x {z : H | f z = fmin} ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hgap hprod 2
    have hm : ((μ / 2) * (f x - fmin)) * (f x - fmin) ≤ ‖g x‖ ^ 2 * (f x - fmin) := by
      have h₁ := mul_le_mul_of_nonneg_left hsquare (half_pos hμ).le
      have h₂ := mul_le_mul_of_nonneg_left (hgrowth x) (sq_nonneg ‖g x‖)
      nlinarith only [h₁, h₂]
    rcases hgap.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact sq_nonneg _
    · have hh := le_of_mul_le_mul_right hm hpos
      nlinarith only [hh]

end OptimizationDynamics
