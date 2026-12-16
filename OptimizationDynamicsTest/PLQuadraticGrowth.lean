/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Mul

/-! # Constructed minimizing paths with nonconvex objectives and flat minimum sets -/

noncomputable section

open Filter Set Topology OptimizationDynamics
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.PLQuadraticGrowth

private def W (r : ℝ) : ℝ := r ^ 2 + 3 * Real.sin r ^ 2
private def G (r : ℝ) : ℝ := 2 * r + 3 * Real.sin (2 * r)

private lemma W_derivative (r : ℝ) : HasFDerivAt W (innerSL ℝ (G r)) r := by
  have hd : HasDerivAt W (G r) r := by
    convert! ((hasDerivAt_id r).pow 2).add
      (((Real.hasDerivAt_sin r).pow 2).const_mul 3) using 1
    simp only [G, Real.sin_two_mul, id_eq, mul_one, Nat.cast_ofNat]
    ring
  convert! hd.hasFDerivAt using 1

private lemma G_lipschitz : LipschitzWith 8 G := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat]
  have hs := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
  calc
    |G x - G y| = |2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y))| := by
      congr 1
      dsimp only [G]
      ring
    _ ≤ |2 * (x - y)| + |3 * (Real.sin (2 * x) - Real.sin (2 * y))| := abs_add_le _ _
    _ ≤ 2 * |x - y| + 3 * |2 * x - 2 * y| := by
      simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] using
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3))
    _ = 8 * |x - y| := by rw [← mul_sub, abs_mul]; norm_num; ring

private lemma W_lower (r : ℝ) : 0 ≤ W r := by dsimp only [W]; positivity

private lemma G_ge_half {r : ℝ} (hr : 0 ≤ r) : r / 2 ≤ G r := by
  by_cases hp : r ≤ Real.pi / 2
  · have hs : 0 ≤ Real.sin (2 * r) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    dsimp only [G]
    linarith
  · by_cases h₂ : r ≤ 2
    · have hs := Real.abs_sin_sub_sin_le (2 * r) Real.pi
      rw [Real.sin_pi, sub_zero, abs_of_nonneg (by linarith : 0 ≤ 2 * r - Real.pi)] at hs
      have hsin : -(2 * r - Real.pi) ≤ Real.sin (2 * r) := (abs_le.mp hs).1
      dsimp only [G]
      linarith [Real.pi_gt_three]
    · have hs := Real.neg_one_le_sin (2 * r)
      dsimp only [G]
      linarith

private lemma W_PL : IsPolyakLojasiewicz (1 / 32) W G 0 := by
  have hnorm (r : ℝ) : |r| / 2 ≤ |G r| := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
      exact (G_ge_half hr).trans (le_abs_self _)
    · have hh := G_ge_half (neg_nonneg.mpr hr)
      have hodd : G (-r) = -G r := by simp [G, Real.sin_neg, mul_neg]; ring
      rw [hodd] at hh
      rw [abs_of_nonpos hr]
      exact hh.trans (neg_le_abs _)
  intro r
  have hs : W r ≤ 4 * r ^ 2 := by
    dsimp only [W]
    nlinarith only [Real.sin_sq_le_sq (x := r)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |r| / 2) (hnorm r) 2
  rw [div_pow, sq_abs, sq_abs] at hsq
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith only [hs, hsq]

-- A midpoint violates convexity, although the actual derivative is globally Lipschitz
-- and satisfies PL at the true objective floor.
example : ¬ ConvexOn ℝ univ W := by
  intro hc
  have hh := hc.2 (mem_univ (0 : ℝ)) (mem_univ Real.pi)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hh
  norm_num [W, Real.sin_pi_div_two, Real.sin_pi, smul_eq_mul] at hh
  have hπ : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    (sq_lt_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d2
  nlinarith

-- The constructed actual path converges to zero and has finite length. Every finite
-- iterate stays strictly positive, so this is not a terminating algorithm example.
example :
    Tendsto (fun n ↦ (gradientStep (1 / 16) G)^[n] (1 : ℝ)) atTop (𝓝 0) ∧
    Summable (fun n ↦ dist ((gradientStep (1 / 16) G)^[n] (1 : ℝ))
      ((gradientStep (1 / 16) G)^[n + 1] 1)) ∧
    ∀ n, 0 < (gradientStep (1 / 16) G)^[n] (1 : ℝ) := by
  obtain ⟨z, hzlim, hz, hlength, _⟩ := gradientDescent_tendsto_minimum_of_pl
    W_derivative G_lipschitz (by norm_num) (by norm_num) W_PL W_lower
    (η := 1 / 16) (by norm_num) (by norm_num) (by norm_num) 1
  have hz0 : z = 0 := by
    dsimp only [W] at hz
    have hs : z ^ 2 = 0 := by nlinarith only [sq_nonneg z, sq_nonneg (Real.sin z), hz]
    exact sq_eq_zero_iff.mp hs
  refine ⟨by simpa only [hz0] using hzlim, hlength, ?_⟩
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let r := (gradientStep (1 / 16) G)^[n] (1 : ℝ)
    have hr : 0 < r := ih
    have hs := Real.abs_sin_le_abs (x := 2 * r)
    rw [abs_of_nonneg (by linarith only [hr] : 0 ≤ 2 * r)] at hs
    have hh := (le_abs_self _).trans hs
    change 0 < r - (1 / 16) * (2 * r + 3 * Real.sin (2 * r))
    linarith

-- Finite-dimensional nearest-minimum attainment does not need convexity either.
example (x : ℝ) : ∃ z, W z = 0 ∧ IsMinOn W univ z ∧
    |x - z| = Metric.infDist x {z | W z = 0} ∧ (x - z) ^ 2 / 64 ≤ W x := by
  obtain ⟨z, hz, hmin, hdist, hgrowth⟩ :=
    polyakLojasiewicz_nearest_minimizer_of_finite_dimensional W_derivative G_lipschitz
      (by norm_num) (by norm_num) W_PL W_lower x
  refine ⟨z, hz, hmin, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hdist
  · norm_num [Real.norm_eq_abs, sq_abs] at hgrowth
    linarith only [hgrowth]

private abbrev V := EuclideanSpace ℝ (Fin 2)
private def F (p : V) : ℝ := (p 0) ^ 2 / 2
private def D (p : V) : V := PiLp.single 2 0 (p 0)
private def start : V := WithLp.toLp 2 ![1, 7]

private lemma F_derivative (p : V) : HasFDerivAt F (innerSL ℝ (D p)) p := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := p)
  convert! (hp.pow 2).const_mul (1 / 2 : ℝ) using 1
  · funext v
    dsimp only [F]
    simp only [EuclideanSpace.proj, PiLp.proj_apply]
    ring
  · ext v
    simp [D, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    ring

private lemma D_lipschitz : LipschitzWith 1 D := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  dsimp only [D]
  rw [← PiLp.single_sub, PiLp.norm_single]
  exact PiLp.norm_apply_le (p := 2) (x - y) 0

private lemma F_lower (p : V) : 0 ≤ F p := by dsimp only [F]; positivity

private lemma F_PL : IsPolyakLojasiewicz 1 F D 0 := by
  intro p
  simp only [F, D, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  linarith

private lemma F_convex : ConvexOn ℝ univ F := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (a * x 0 + b * y 0) ^ 2 / 2 ≤ a * (x 0 ^ 2 / 2) + b * (y 0 ^ 2 / 2)
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))
  obtain rfl := eq_sub_of_add_eq hab
  nlinarith only [hh]

-- The minimum set is a whole line. The theorem constructs a minimum and a nearest
-- minimum without a unique optimizer or a bounded initial sublevel.
example : (∀ t : ℝ, F (WithLp.toLp 2 ![0, t]) = 0) ∧
    ∃ z, F z = 0 ∧ IsMinOn F univ z ∧
      ‖start - z‖ = Metric.infDist start {z | F z = 0} ∧
      ‖start - z‖ ^ 2 / 2 ≤ F start := by
  refine ⟨fun t ↦ by norm_num [F], ?_⟩
  obtain ⟨z, hz, hmin, hdist, hgrowth⟩ := polyakLojasiewicz_nearest_minimizer_of_convex
    F_derivative D_lipschitz (by norm_num) (by norm_num) F_PL F_lower F_convex start
  refine ⟨z, hz, hmin, hdist, ?_⟩
  linarith only [hgrowth]

-- Actual iterates preserve the inactive coordinate. The constructed limiting minimum
-- is therefore (0,7), rather than the distinguished origin on the same minimum line.
example : Tendsto (fun n ↦ (gradientStep (1 / 2) D)^[n] start) atTop
    (𝓝 (WithLp.toLp 2 ![0, 7])) := by
  obtain ⟨z, hzlim, hz, _, _⟩ := gradientDescent_tendsto_minimum_of_pl
    F_derivative D_lipschitz (by norm_num) (by norm_num) F_PL F_lower
    (η := 1 / 2) (by norm_num) (by norm_num) (by norm_num) start
  have hcoord (n : ℕ) : ((gradientStep (1 / 2) D)^[n] start) 1 = 7 := by
    induction n with
    | zero => norm_num [start]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa only [gradientStep, D, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0), smul_zero, sub_zero]
        using ih
  have hz₀ : z 0 = 0 := by
    dsimp only [F] at hz
    exact sq_eq_zero_iff.mp (by linarith only [hz])
  have hz₁lim : Tendsto (fun n ↦ ((gradientStep (1 / 2) D)^[n] start) 1) atTop (𝓝 (z 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.continuousAt.tendsto.comp hzlim
  have hz₁ : z 1 = 7 := tendsto_nhds_unique hz₁lim (by
    simpa only [hcoord] using (tendsto_const_nhds (x := (7 : ℝ)) (f := atTop)))
  have heq : z = WithLp.toLp 2 ![0, 7] := by
    ext i
    fin_cases i
    · exact hz₀
    · exact hz₁
  simpa only [heq] using hzlim

-- The converse works on an arbitrary real inner-product space without completeness
-- or finite-dimensionality. Its actual derivative is supplied, but no Lipschitz
-- derivative or attained-nearest-point hypothesis is passed to the converse.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsPolyakLojasiewicz (1 / 4) (fun x : H ↦ ‖x‖ ^ 2 / 2) id 0 := by
  have hd (x : H) : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x := by
    convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    · funext v
      ring
    · ext v
      simp
  have hc : ConvexOn ℝ univ (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
    have hh : ConvexOn ℝ univ (fun x : H ↦ ‖x‖ ^ 2) :=
      (convexOn_norm convex_univ).pow (fun p _ ↦ norm_nonneg p) 2
    simpa only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm] using!
      ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) hh
  apply polyakLojasiewicz_of_convex_distance_growth (g := id) hd hc (by norm_num)
    (fun x ↦ by positivity) ⟨0, by simp⟩
  intro x
  have hs : {z : H | ‖z‖ ^ 2 / 2 = (0 : ℝ)} = {0} := by
    ext z
    simp only [mem_ofPred_eq, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero,
      norm_eq_zero, OfNat.ofNat_ne_zero, or_false, mem_singleton_iff]
  rw [hs, Metric.infDist_singleton, dist_zero_right]
  ring_nf
  exact le_rfl

-- Differentiability and an attained true floor cannot replace PL: a quartic has no
-- positive global PL modulus at its minimum level zero.
example {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsPolyakLojasiewicz μ (fun x : ℝ ↦ x ^ 4 / 4) (fun x ↦ x ^ 3) 0 := by
  intro hpl
  let x := Real.sqrt (μ / 4)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx₂ : x ^ 2 = μ / 4 := Real.sq_sqrt (by positivity)
  have hx₆ : (x ^ 3) ^ 2 = μ / 4 * x ^ 4 := by
    calc
      _ = x ^ 2 * x ^ 4 := by ring
      _ = _ := by rw [hx₂]
  have hh := hpl x
  simp only [Real.norm_eq_abs, sq_abs, sub_zero] at hh
  rw [hx₆] at hh
  nlinarith only [hh, mul_pos hμ (pow_pos hx 4)]

end OptimizationDynamicsTest.PLQuadraticGrowth
