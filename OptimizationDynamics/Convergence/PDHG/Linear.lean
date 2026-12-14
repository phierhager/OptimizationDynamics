/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.PDHGPreconditioned
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Prox.SmoothPerturbation

/-!
# Linear convergence of fixed-step PDHG

For two strongly convex blocks, the fully extrapolated Chambolle–Pock iteration
contracts in the preconditioned quadratic energy on its staggered state.
-/

public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
  {K : X →L[ℝ] Y} {τ σ ρ : ℝ} {G : X → ℝ} {H : Y → ℝ} {s : Set X} {t : Set Y}
  {JG : X → X} {JH : Y → Y} {u : X} {v : Y}

private theorem pdhgEnergy_step
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖K‖ ^ 2 ≤ 1) (hρ : 0 < ρ)
    (hG : (subdifferentialOn G s).IsStronglyMonotone (ρ * τ⁻¹))
    (hH : (subdifferentialOn H t).IsStronglyMonotone (ρ * σ⁻¹))
    (hu : -(K.adjoint v) ∈ subdifferentialOn G s u)
    (hv : K u ∈ subdifferentialOn H t v)
    {x x' : X} {y y' : Y}
    (hx : τ⁻¹ • (x - x') - K.adjoint y ∈ subdifferentialOn G s x')
    (hy : σ⁻¹ • (y - y') + K (x' + (x' - x)) ∈ subdifferentialOn H t y') :
    (1 + ρ) * pdhgEnergy K τ σ (x' - u) (y' - v) ≤ pdhgEnergy K τ σ (x - u) (y - v) := by
  let a := x' - u
  let b := y' - v
  let d := x - x'
  let e := y - y'
  have hg := hG hx hu
  rw [show τ⁻¹ • (x - x') - K.adjoint y - (-K.adjoint v) =
    τ⁻¹ • d - K.adjoint b - K.adjoint e by
      dsimp [d, b, e]; simp only [map_sub]; abel,
    inner_sub_left, inner_sub_left, real_inner_smul_left, K.adjoint_inner_left,
    K.adjoint_inner_left,
    show ⟪b, K (x' - u)⟫_ℝ = ⟪K a, b⟫_ℝ from real_inner_comm _ _,
    show ⟪e, K (x' - u)⟫_ℝ = ⟪K a, e⟫_ℝ from real_inner_comm _ _] at hg
  have hh := hH hy hv
  rw [show σ⁻¹ • (y - y') + K (x' + (x' - x)) - K u = σ⁻¹ • e + K a - K d by
      dsimp [e, a, d]; simp only [map_add, map_sub]; abel,
    inner_sub_left, inner_add_left, real_inner_smul_left] at hh
  have hg' : ρ * τ⁻¹ * ‖a‖ ^ 2 ≤ τ⁻¹ * ⟪d, a⟫_ℝ - ⟪K a, b⟫_ℝ - ⟪K a, e⟫_ℝ := hg
  have hh' : ρ * σ⁻¹ * ‖b‖ ^ 2 ≤ σ⁻¹ * ⟪e, b⟫_ℝ + ⟪K a, b⟫_ℝ - ⟪K d, b⟫_ℝ := hh
  have henergy : pdhgEnergy K τ σ (x - u) (y - v) =
      pdhgEnergy K τ σ a b + pdhgEnergy K τ σ d e +
        2 * (τ⁻¹ * ⟪d, a⟫_ℝ + σ⁻¹ * ⟪e, b⟫_ℝ - ⟪K a, e⟫_ℝ - ⟪K d, b⟫_ℝ) := by
    have hdx : x - u = d + a := by dsimp [d, a]; abel
    have hdy : y - v = e + b := by dsimp [e, b]; abel
    unfold pdhgEnergy
    rw [hdx, hdy, norm_add_sq_real, norm_add_sq_real, map_add, inner_add_left,
      inner_add_right, inner_add_right]
    ring
  have hnonneg := pdhgEnergy_nonneg hτ hσ hstep d e
  have hbound := mul_le_mul_of_nonneg_left (pdhgEnergy_le hτ hσ hstep a b) hρ.le
  change (1 + ρ) * pdhgEnergy K τ σ a b ≤ _
  rw [henergy]
  nlinarith only [hg', hh', hnonneg, hbound]

/-- Geometric decay of the staggered PDHG energy for two strongly convex blocks.
    This differs from [he2012] by using both block curvature moduli to obtain a
    geometric bound at fixed steps and full extrapolation. For a strict product
    stepsize bound, the energy controls both squared distances to the saddle. -/
@[main_result, cite he2012 "Section 2, contraction in the preconditioned metric"
  (relation := adapted),
  convergence (problem := convexConcave) (algorithm := chambollePock) (mode := lastIterate)
    (rate := "geometric in the staggered PDHG metric under two-sided strong convexity")]
theorem pdhg_energy_le_geometric
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖K‖ ^ 2 < 1) (hρ : 0 < ρ)
    (hG : StrongConvexOn s (ρ * τ⁻¹) G) (hH : StrongConvexOn t (ρ * σ⁻¹) H)
    (hJG : (subdifferentialOn G s).IsResolvent τ JG)
    (hJH : (subdifferentialOn H t).IsResolvent σ JH)
    (hu : u ∈ s) (hv : v ∈ t) (hs : IsSaddlePointOn s t (primalDualSaddle K G H) u v)
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    let p := chambollePock K τ σ JG JH x₀ y₀
    pdhgEnergy K τ σ ((p n).1 - u) ((p (n + 1)).2.1 - v) ≤
      (1 + ρ)⁻¹ ^ n * pdhgEnergy K τ σ (x₀ - u) ((p 1).2.1 - v) := by
  let p := chambollePock K τ σ JG JH x₀ y₀
  let E := fun k ↦ pdhgEnergy K τ σ ((p k).1 - u) ((p (k + 1)).2.1 - v)
  have hc := (isSaddlePointOn_primalDualSaddle_iff K hu hv).mp hs
  have hmG := isStronglyMonotone_subdifferentialOn_of_strongConvexOn (by positivity) hG
  have hmH := isStronglyMonotone_subdifferentialOn_of_strongConvexOn (by positivity) hH
  have hfac : 0 < 1 + ρ := by positivity
  have hrec (k : ℕ) : E (k + 1) ≤ (1 + ρ)⁻¹ * E k := by
    have h := chambollePock_staggered_subgradients (K := K) hτ hσ hJG hJH x₀ y₀ k
    have hs := pdhgEnergy_step hτ hσ hstep.le hρ hmG hmH hc.1 hc.2 h.1 h.2
    exact (le_div_iff₀ hfac).mpr ((mul_comm _ _).trans_le hs) |>.trans_eq (div_eq_inv_mul _ _)
  change E n ≤ (1 + ρ)⁻¹ ^ n * E 0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (hrec n).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hfac.le))

@[deprecated (since := "2026-12-13")]
alias chambollePock_pdhgEnergy_le_geometric := OptimizationDynamics.pdhg_energy_le_geometric

end OptimizationDynamics
