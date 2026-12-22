/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FISTA
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Convergence.ProximalGradient.FISTA
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Dynamics.Splitting.ProximalGradient

/-!
# Strongly convex composite objectives

Strong convexity of the sum gives objective contraction for proximal gradient,
even when the two individual terms are only convex. Quadratic growth and the
convex FISTA estimate give an accelerated geometric rate by periodic restart.
-/

public section

open Set Function
open scoped InnerProductSpace

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {F J : H → H} {s : Set H} {L : NNReal} {γ μ : ℝ} {x₀ u : H}

private theorem forwardBackward_mem (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (x : H) : forwardBackwardStep γ F J x ∈ s :=
  (hJ.yosida_mem hγ.ne' (x - γ • F x)).1

/-- Proximal gradient has a geometric objective bound with factor
`1/(1+γμ)` under strong convexity of the composite. This differs from
[nesterov2013] by using curvature of the sum and the three-point inequality
with a comparator on the segment toward the solution. -/
@[main_result, cite nesterov2013 "Strongly convex composite gradient schemes" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "Geometric objective gap with factor 1/(1+γμ)")]
theorem _root_.OptimizationDynamics.proximalGradient_linear_convergence
    (hf : ConvexOn ℝ s f) (hG : StrongConvexOn s μ (fun x ↦ f x + g x))
    (hF : ∀ x ∈ s, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzOnWith L F s) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hμ : 0 < μ)
    (hx₀ : x₀ ∈ s) (hu : u ∈ s) (n : ℕ) :
    let x := forwardBackwardIterate γ F J x₀ n
    (f x + g x) - (f u + g u) ≤ (1 + γ * μ)⁻¹ ^ n * ((f x₀ + g x₀) - (f u + g u)) := by
  let G (x : H) := f x + g x
  let T := forwardBackwardStep γ F J
  let q := (1 + γ * μ)⁻¹
  let a := γ * μ * q
  have hpos : 0 < 1 + γ * μ := by positivity
  have hq : 0 ≤ q := inv_nonneg.mpr hpos.le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsum : q + a = 1 := by
    change (1 + γ * μ)⁻¹ + γ * μ * (1 + γ * μ)⁻¹ = 1
    rw [← one_add_mul, mul_inv_cancel₀ hpos.ne']
  have hstep' (x : H) (hx : x ∈ s) : G (T x) - G u ≤ q * (G x - G u) := by
    let z := q • x + a • u
    have hz : z ∈ s := hf.1 hx hu hq ha hsum
    have hc := hG.2 hx hu hq ha hsum
    change G z ≤ q * G x + a * G u - q * a * (μ / 2 * ‖x - u‖ ^ 2) at hc
    have heq : x - z = a • (x - u) := by
      dsimp only [z]
      rw [show x - (q • x + a • u) = (1 - q) • x - a • u by
        rw [sub_smul, one_smul, sub_sub], show 1 - q = a by linarith only [hsum], smul_sub]
    have he := proximalGradient_three_point hf Subset.rfl hF hL hJ hγ hstep hx hz
    change γ * (G (T x) - G z) ≤ (‖x - z‖ ^ 2 - ‖T x - z‖ ^ 2) / 2 at he
    rw [heq, norm_smul, Real.norm_of_nonneg ha, mul_pow] at he
    have hcancel : a ^ 2 * ‖x - u‖ ^ 2 = γ * q * a * μ * ‖x - u‖ ^ 2 := by
      dsimp [a]
      ring
    apply le_of_mul_le_mul_left _ hγ
    nlinarith only [he, mul_le_mul_of_nonneg_left hc hγ.le, hcancel, sq_nonneg ‖T x - z‖,
      congrArg (· * (γ * G u)) hsum]
  have hx (k : ℕ) : T^[k] x₀ ∈ s := by
    cases k with
    | zero => exact hx₀
    | succ k =>
      rw [iterate_succ_apply']
      exact forwardBackward_mem (F := F) hJ hγ _
  simpa only [G, T, q, iterate_zero_apply] using
    le_pow_mul_of_le_mul (u := fun k ↦ G (T^[k] x₀) - G u) hq
      (fun k ↦ by simpa only [iterate_succ_apply'] using hstep' _ (hx k)) n

/-- Periodic FISTA restart for a strongly convex composite objective. Each
epoch of `n+1` proximal evaluations multiplies the objective bound by
`4/(γμ(n+2)²)`. The bound gives linear convergence when this factor is below one.
This specializes the restart argument of [fercoq2019] to global strong convexity on the
effective domain. -/
@[main_result, cite fercoq2019 "FISTA restart under quadratic growth" (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := fista) (mode := lastIterate)
    (rate := "Epoch factor q = 4/(γ μ (n+2)²), geometric convergence for q < 1")]
theorem _root_.OptimizationDynamics.restartedFista_linear_convergence
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hG : StrongConvexOn s μ (fun x ↦ f x + g x))
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hμ : 0 < μ)
    (hx₀ : x₀ ∈ s) (hu : u ∈ s) (hmin : IsMinOn (fun x ↦ f x + g x) s u) (n k : ℕ) :
    let x := restartedFistaIterate (forwardBackwardStep γ F J) (n + 1) x₀ k
    (f x + g x) - (f u + g u) ≤
      (4 / (γ * μ * ((n : ℝ) + 2) ^ 2)) ^ k * ((f x₀ + g x₀) - (f u + g u)) := by
  let G (x : H) := f x + g x
  let T (x : H) := (fistaIterate (forwardBackwardStep γ F J) x (n + 1)).1
  let q := 4 / (γ * μ * ((n : ℝ) + 2) ^ 2)
  have hmem (x : H) : T x ∈ s :=
    forwardBackward_mem hJ hγ (fistaIterate (forwardBackwardStep γ F J) x n).2
  have hx (j : ℕ) : T^[j] x₀ ∈ s := by
    cases j with
    | zero => exact hx₀
    | succ j => rw [iterate_succ_apply']; exact hmem _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hstep' (x : H) (hx : x ∈ s) : G (T x) - G u ≤ q * (G x - G u) := by
    have hh := fista_objective_gap_le hf hg hF hL hJ hγ hstep hx hu hmin n
    have hgrowth := hG.quadratic_growth_of_isMinOn hu hx hmin
    have hden : 0 < γ * ((n : ℝ) + 2) ^ 2 := by positivity
    apply hh.trans
    change 2 * ‖x - u‖ ^ 2 / (γ * ((n : ℝ) + 2) ^ 2) ≤ q * (G x - G u)
    have h := (div_le_div_iff_of_pos_right hden).mpr
      (show 2 * ‖x - u‖ ^ 2 ≤ 4 * (G x - G u) / μ by
        apply (le_div_iff₀ hμ).mpr
        linarith only [hgrowth])
    convert h using 1
    dsimp [q]
    field_simp [hγ.ne', hμ.ne']
  simpa only [restartedFistaIterate, T, G, q, iterate_zero_apply] using
    le_pow_mul_of_le_mul (u := fun j ↦ G (T^[j] x₀) - G u) hq
      (fun j ↦ by simpa only [iterate_succ_apply'] using hstep' _ (hx j)) k

/-- A fixed restart period of order `1/√(γμ)` halves the objective gap per
epoch. This is the global strong-convexity case of [fercoq2019]. -/
@[main_result, cite fercoq2019 "Fixed restart under quadratic growth" (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := fista) (mode := lastIterate)
    (rate := "Factor 1/2 per epoch of ⌈√(8/(γμ))⌉+1 proximal evaluations")]
theorem _root_.OptimizationDynamics.restartedFista_halving_rate
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hG : StrongConvexOn s μ (fun x ↦ f x + g x))
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hJ : (subdifferentialOn g s).IsResolvent γ J)
    (hγ : 0 < γ) (hstep : γ * (L : ℝ) ≤ 1) (hμ : 0 < μ)
    (hx₀ : x₀ ∈ s) (hu : u ∈ s) (hmin : IsMinOn (fun x ↦ f x + g x) s u) (k : ℕ) :
    let m := ⌈Real.sqrt (8 / (γ * μ))⌉₊
    let x := restartedFistaIterate (forwardBackwardStep γ F J) (m + 1) x₀ k
    (f x + g x) - (f u + g u) ≤ (1 / 2 : ℝ) ^ k * ((f x₀ + g x₀) - (f u + g u)) := by
  let m := ⌈Real.sqrt (8 / (γ * μ))⌉₊
  let q := 4 / (γ * μ * ((m : ℝ) + 2) ^ 2)
  have hroot := Nat.le_ceil (Real.sqrt (8 / (γ * μ)))
  have hsq : 8 / (γ * μ) ≤ ((m : ℝ) + 2) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 8 / (γ * μ)),
      sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)]
    exact hroot.trans (le_add_of_nonneg_right (by positivity))
  have hq : q ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < γ * μ * ((m : ℝ) + 2) ^ 2)).mpr
    have h := (div_le_iff₀ (mul_pos hγ hμ)).mp hsq
    nlinarith only [h]
  have hgap : 0 ≤ (f x₀ + g x₀) - (f u + g u) := sub_nonneg.mpr (hmin hx₀)
  have hr := restartedFista_linear_convergence
    hf hg hG hF hL hJ hγ hstep hμ hx₀ hu hmin m k
  exact hr.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [q]; positivity) hq k) hgap)

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Splitting.proximalGradient_objective_sub_le_pow_of_strongConvexOn :=
  proximalGradient_linear_convergence

@[deprecated (since := "2026-12-13")]
alias proximalGradient_sub_le_pow_of_strongConvexOn :=
  proximalGradient_linear_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.restartedFista_objective_sub_le_pow_of_strongConvexOn :=
  restartedFista_linear_convergence

@[deprecated (since := "2026-12-13")]
alias restartedFista_sub_le_pow_of_strongConvexOn :=
  restartedFista_linear_convergence

@[deprecated (since := "2026-12-13")]
alias Splitting.restartedFista_objective_sub_le_half_pow_of_strongConvexOn :=
  restartedFista_halving_rate

@[deprecated (since := "2026-12-13")]
alias restartedFista_sub_le_half_pow_of_strongConvexOn :=
  restartedFista_halving_rate

@[deprecated (since := "2026-12-13")]
alias proximalGradient_linearConvergence := OptimizationDynamics.proximalGradient_linear_convergence

@[deprecated (since := "2026-12-13")]
alias restartedFista_halvingRate := OptimizationDynamics.restartedFista_halving_rate

@[deprecated (since := "2026-12-13")]
alias restartedFista_linearConvergence := OptimizationDynamics.restartedFista_linear_convergence

end OptimizationDynamics
