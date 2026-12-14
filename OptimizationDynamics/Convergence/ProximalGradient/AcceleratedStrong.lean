/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence
public import OptimizationDynamics.Dynamics.Splitting.ProximalGradient

/-!
# Direct acceleration for strongly convex composite objectives

The constant-parameter estimate-sequence update combines one proximal
gradient step with an update of the estimate-sequence center. The
objective error plus a squared distance decays at each proximal evaluation.
-/

@[expose] public section

open Set Function
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {f g : H → ℝ} {F J : H → H} {C : Set H} {L : NNReal} {γ μ : ℝ}

private theorem acceleratedProximalGradientStep_energy_le
    (hf : StrongConvexOn univ μ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g C).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hμ : 0 < μ) (ha1 : γ * μ ≤ 1)
    {x v p : H} (hx : x ∈ C) (hp : p ∈ C) :
    let a := Real.sqrt (γ * μ)
    let (x', v') := acceleratedProximalGradientStep γ μ (forwardBackwardStep γ F J) (x, v)
    (f x' + g x') - (f p + g p) + μ / 2 * ‖v' - p‖ ^ 2 ≤
      (1 - a) * ((f x + g x) - (f p + g p) + μ / 2 * ‖v - p‖ ^ 2) := by
  let a := Real.sqrt (γ * μ)
  let q := 1 - a
  let y : H := (1 + a)⁻¹ • (x + a • v)
  let x' := forwardBackwardStep γ F J y
  let G : H := γ⁻¹ • (y - x')
  let z : H := q • (v - p) + a • (y - p)
  let φ (x : H) := f x + g x
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = γ * μ := Real.sq_sqrt (mul_nonneg hγ.le hμ.le)
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.sqrt_le_one.mpr ha1)
  have hstep' : γ • G = y - x' := by
    dsimp only [G]
    rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  have hmodel (u : H) (hu : u ∈ C) :
      φ x' - φ u ≤ ⟪G, y - u⟫_ℝ - γ / 2 * ‖G‖ ^ 2 - μ / 2 * ‖y - u‖ ^ 2 := by
    have h := proximalGradient_three_point_strong hf (subset_univ C) (fun w _ ↦ hF w)
      hL.lipschitzOnWith hJ hγ hstep (mem_univ y) hu
    change γ * (f x' + g x' - (f u + g u) + μ / 2 * ‖u - y‖ ^ 2) ≤
      (‖y - u‖ ^ 2 - ‖x' - u‖ ^ 2) / 2 at h
    rw [norm_sub_rev u y, show x' - u = (y - u) - γ • G by rw [hstep']; abel,
      norm_sub_sq_real (y - u) (γ • G), norm_smul (γ : ℝ) G, Real.norm_of_nonneg hγ.le, mul_pow,
      real_inner_smul_right, real_inner_comm G (y - u)] at h
    apply le_of_mul_le_mul_left _ hγ
    dsimp only [φ]
    linarith only [h]
  have hcenter : (1 + a) • y = x + a • v := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (by positivity : 1 + a ≠ 0), one_smul]
  have hz : ‖z‖ ^ 2 = q * ‖v - p‖ ^ 2 + a * ‖y - p‖ ^ 2 - q * a * ‖v - y‖ ^ 2 := by
    dsimp only [z]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hq, Real.norm_of_nonneg ha,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      show v - y = (v - p) - (y - p) by abel, norm_sub_sq_real (v - p) (y - p)]
    dsimp only [q]
    ring
  have hcancel : q * ⟪G, y - x⟫_ℝ + a * ⟪G, y - p⟫_ℝ = a * ⟪z, G⟫_ℝ := by
    rw [real_inner_comm G z, ← real_inner_smul_right, ← real_inner_smul_right,
      ← inner_add_right, ← real_inner_smul_right]
    congr 1
    dsimp only [z, q]
    calc
      _ = a • ((1 - a) • (v - p) + a • (y - p)) + (1 - a) • ((1 + a) • y - (x + a • v)) := by
        module
      _ = _ := by rw [hcenter, sub_self, smul_zero, add_zero]
  have hnorm : ‖q • v + a • y - (a / μ) • G - p‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * (a / μ) * ⟪z, G⟫_ℝ + (a / μ) ^ 2 * ‖G‖ ^ 2 := by
    rw [show q • v + a • y - (a / μ) • G - p = z - (a / μ) • G by dsimp only [z, q]; module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (div_nonneg ha hμ.le),
      mul_pow]
    ring
  have hsq : μ * (a / μ) ^ 2 = γ := by field_simp [hμ.ne']; linarith only [ha2]
  have hmul : μ * (a / μ) = a := by field_simp [hμ.ne']
  have hqnonneg : 0 ≤ q * (μ / 2 * ‖y - x‖ ^ 2) := by positivity
  have hznonneg : 0 ≤ μ / 2 * (q * a * ‖v - y‖ ^ 2) := by positivity
  change φ x' - φ p + μ / 2 * ‖q • v + a • y - (a / μ) • G - p‖ ^ 2 ≤
    q * (φ x - φ p + μ / 2 * ‖v - p‖ ^ 2)
  rw [hnorm, hz]
  have hx' := mul_le_mul_of_nonneg_left (hmodel x hx) hq
  have hp' := mul_le_mul_of_nonneg_left (hmodel p hp) ha
  nlinarith only [hx', hp', hqnonneg, hznonneg, hcancel,
    congrArg (· * (φ x' - φ p)) (sub_add_cancel 1 a),
    congrArg (· * (γ * ‖G‖ ^ 2)) (sub_add_cancel 1 a),
    congrArg (· * ‖G‖ ^ 2) hsq, congrArg (· * ⟪z, G⟫_ℝ) hmul]

/-- Direct accelerated proximal gradient with factor `1 - √(γ μ)` per
proximal evaluation. The smooth term is `μ`-strongly convex, and the
nonsmooth term enters through its subdifferential resolvent. This specializes
the strongly convex accelerated composite scheme of [nesterov2013] to a
constant step and an initial center equal to the initial iterate. -/
@[main_result, cite nesterov2013 "Accelerated composite gradient scheme for strong convexity"
  (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := acceleratedProximalGradient)
    (mode := lastIterate) (rate := "Accelerated geometric factor 1 − √(γ μ)")]
theorem _root_.OptimizationDynamics.acceleratedProximalGradient_linear_convergence
    (hf : StrongConvexOn univ μ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g C).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hμ : 0 < μ) (ha1 : γ * μ ≤ 1)
    {x₀ p : H} (hx₀ : x₀ ∈ C) (hp : p ∈ C) (n : ℕ) :
    let x := (acceleratedProximalGradientIterate γ μ (forwardBackwardStep γ F J) x₀ n).1
    (f x + g x) - (f p + g p) ≤ (1 - Real.sqrt (γ * μ)) ^ n *
      ((f x₀ + g x₀) - (f p + g p) + μ / 2 * ‖x₀ - p‖ ^ 2) := by
  let S := acceleratedProximalGradientStep γ μ (forwardBackwardStep γ F J)
  let v (k : ℕ) := S^[k] (x₀, x₀)
  let V (k : ℕ) := f (v k).1 + g (v k).1 - (f p + g p) + μ / 2 * ‖(v k).2 - p‖ ^ 2
  have hS (z : H × H) : (S z).1 ∈ C := by
    change forwardBackwardStep γ F J _ ∈ C
    exact (hJ.yosida_mem hγ.ne' _).1
  have hx (k : ℕ) : (v k).1 ∈ C := by
    cases k with
    | zero => exact hx₀
    | succ k => simp only [v, iterate_succ_apply']; exact hS _
  have hV (k : ℕ) : V (k + 1) ≤ (1 - Real.sqrt (γ * μ)) * V k := by
    dsimp only [V, v]
    rw [iterate_succ_apply']
    exact acceleratedProximalGradientStep_energy_le hf hF hL hJ hγ hstep hμ ha1 (hx k) hp
  have h := le_pow_mul_of_le_mul (sub_nonneg.mpr (Real.sqrt_le_one.mpr ha1)) hV n
  apply (le_add_of_nonneg_right (show 0 ≤ μ / 2 * ‖(v n).2 - p‖ ^ 2 by positivity)).trans
  simpa only [V, v, S, iterate_zero_apply] using h

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Splitting.acceleratedProximalGradient_objective_sub_le :=
  acceleratedProximalGradient_linear_convergence

@[deprecated (since := "2026-12-13")]
alias acceleratedProximalGradient_objective_sub_le :=
  acceleratedProximalGradient_linear_convergence

@[deprecated (since := "2026-12-13")]
alias acceleratedProximalGradient_linearConvergence :=
  OptimizationDynamics.acceleratedProximalGradient_linear_convergence

end OptimizationDynamics
