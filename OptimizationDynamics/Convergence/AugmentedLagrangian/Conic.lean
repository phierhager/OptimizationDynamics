/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.AugmentedLagrangian.ConicGeometry
public import OptimizationDynamics.Dynamics.AugmentedLagrangian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Dynamics.FixedPoint.Fejer

/-!
# Conic and inequality-constrained Augmented Lagrangian Method

This module develops the general conic-constrained convex optimization problem
`min { f x | x ∈ s, g x ∈ K }` in arbitrary real Hilbert spaces `X` and `Y`, where `s ⊆ X` is a
convex set, `f : X → ℝ` is convex on `s`, `K ⊆ Y` is a nonempty closed convex cone, and `g : X → Y`
is `(-K)`-convex (`IsConeConvex K g s`), using the cone geometry from
`OptimizationDynamics.Convergence.AugmentedLagrangian.ConicGeometry`.

## Main definitions and results

* `conicLagrangian`, `conicAugmentedLagrangian`, exact saddle-point equivalence
  (`isSaddlePointOn_conic_lagrangian_iff`, `isSaddlePointOn_conic_augmented_lagrangian_iff`), and
  equality specialization (`conicAugmentedLagrangian_singleton_zero`).
* **Exact penalty theorem** (`conicExactPenalty_min_of_ge`, `conicExactPenalty_min_iff_of_gt`) for
  `x ↦ f x + c * Metric.infDist (g x) K`.
* Variable-penalty inexact conic Method of Multipliers (`IsInexactConicALMStep`, `IsConicALMStep`),
  first-order subproblem optimality (`conicALM_subproblem_first_order`,
  `IsConicALMStep.to_inexact`).
* One-step saddle inequality (`conicALM_one_step_saddle_bound`), quasi-Fejér dual monotonicity
  (`conicALM_dual_quasi_fejer`), summability and vanishing of dual increments and feasibility
  residuals (`conicALM_residuals_summable`), objective convergence (`conicALM_objective_tendsto`),
  **weak dual convergence** in arbitrary real Hilbert spaces (`conicALM_dual_weak_convergence`),
  **strong dual convergence** in finite dimensions (`conicALM_dual_tendsto_finite_dimensional`),
  **`O(1 / ∑ ρ_n)` ergodic feasibility, saddle-gap, and objective bounds**
  (`conicALM_ergodic_rates`), **weak primal-dual cluster optimality**
  (`conicALM_primal_weak_cluster_optimal`), and pure function-value inexact ergodic rates
  (`conicALM_value_inexact_ergodic_rates`).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section ConicAugmentedLagrangian

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Ordinary conic Lagrangian `f x + ⟪μ, g x⟫` for `min { f x | x ∈ s, g x ∈ K }`. -/
def conicLagrangian (f : X → ℝ) (g : X → Y) (x : X) (μ : Y) : ℝ :=
  f x + ⟪μ, g x⟫_ℝ

/-- **Rockafellar–Wierzbicki conic Augmented Lagrangian**
`f x + (2 * ρ)⁻¹ * (‖P_{K°}(μ + ρ • g x)‖ ^ 2 - ‖μ‖ ^ 2)`. -/
noncomputable def conicAugmentedLagrangian (ρ : ℝ) (K : Set Y) (f : X → ℝ) (g : X → Y)
    (x : X) (μ : Y) : ℝ :=
  f x + (2 * ρ)⁻¹ * (‖metricProjection (polarCone K) (μ + ρ • g x)‖ ^ 2 - ‖μ‖ ^ 2)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Specialization to equality constraints `K = {0}`, `g x = A x - b` recovers
`augmentedLagrangian` identically. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicAugmentedLagrangian_singleton_zero {ρ : ℝ} (hρ : ρ ≠ 0)
    (f : X → ℝ) (A : X →L[ℝ] Y) (b : Y) (x : X) (μ : Y) :
    conicAugmentedLagrangian ρ ({0} : Set Y) f (fun u ↦ A u - b) x μ =
      augmentedLagrangian ρ f A b x μ := by
  simp only [conicAugmentedLagrangian, polarCone_singleton_zero,
    isMetricProjection_univ.eq_metricProjection.symm, id_eq, augmentedLagrangian,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hρ]
  ring

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Saddle-point characterization for the ordinary conic Lagrangian.**
For `xStar ∈ s` and `μStar ∈ polarCone K`, `(xStar, μStar)` is a saddle point of
`conicLagrangian f g` on `s ×ˢ polarCone K` iff `g xStar ∈ K`, `⟪μStar, g xStar⟫ = 0`, and
`∀ x ∈ s, f xStar ≤ f x + ⟪μStar, g x⟫`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  folklore]
theorem isSaddlePointOn_conic_lagrangian_iff {K : Set Y} (hK : IsClosedConvexCone K)
    (f : X → ℝ) (g : X → Y) (s : Set X) {xStar : X} (hxStar : xStar ∈ s)
    {μStar : Y} (hμStar : μStar ∈ polarCone K) :
    IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar ↔
      g xStar ∈ K ∧ ⟪μStar, g xStar⟫_ℝ = 0 ∧
        ∀ x ∈ s, f xStar ≤ f x + ⟪μStar, g x⟫_ℝ := by
  constructor
  · intro hsad
    have hge : ∀ μ ∈ polarCone K, ⟪μ, g xStar⟫_ℝ ≤ ⟪μStar, g xStar⟫_ℝ := fun μ hμ ↦ by
      have h := hsad xStar hxStar μ hμ
      dsimp [conicLagrangian] at h
      linarith
    have hcs : ⟪μStar, g xStar⟫_ℝ = 0 := by
      have h0 : 0 ≤ ⟪μStar, g xStar⟫_ℝ := by
        simpa using hge 0 (isClosedConvexCone_polar_cone K).zero_mem
      have h2 : 2 * ⟪μStar, g xStar⟫_ℝ ≤ ⟪μStar, g xStar⟫_ℝ := by
        have := hge ((2 : ℝ) • μStar)
          ((isClosedConvexCone_polar_cone K).smul_mem (by norm_num) hμStar)
        rwa [inner_smul_left, RCLike.conj_to_real] at this
      linarith
    have hfeas : g xStar ∈ K := by
      rw [← polarCone_polar_cone_eq hK]
      intro μ hμ
      have h := hge μ hμ
      rw [hcs] at h
      rw [real_inner_comm]
      exact h
    refine ⟨hfeas, hcs, fun x hx ↦ ?_⟩
    have h := hsad x hx μStar hμStar
    dsimp [conicLagrangian] at h
    linarith
  · rintro ⟨hfeas, hcs, hmin⟩ x hx μ hμ
    dsimp [conicLagrangian]
    have hle : ⟪μ, g xStar⟫_ℝ ≤ 0 := hμ (g xStar) hfeas
    have h1 := hmin x hx
    linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Exact penalty theorem for conic convex optimization** (`c ≥ ‖μStar‖`).
If `(xStar, μStar)` is a saddle point of `conicLagrangian f g` on `s ×ˢ polarCone K` and
`‖μStar‖ ≤ c`, then `xStar` minimizes `x ↦ f x + c * Metric.infDist (g x) K` on `s`.
This differs from the exact penalty argument of [rockafellar1976] Section 2 by working on
arbitrary closed convex cones in real Hilbert spaces. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 2, exact penalty lower bound for conic Lagrangian"
    (relation := adapted)]
theorem conicExactPenalty_min_of_ge {K : Set Y} (hK : IsClosedConvexCone K)
    {f : X → ℝ} {g : X → Y} {s : Set X} {xStar : X} (hxStar : xStar ∈ s)
    {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar)
    {c : ℝ} (hc : ‖μStar‖ ≤ c) :
    IsMinOn (fun x ↦ f x + c * Metric.infDist (g x) K) s xStar := by
  obtain ⟨hfeas, _, hmin⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  intro x hx
  have hdist_star : Metric.infDist (g xStar) K = 0 :=
    Metric.infDist_zero_of_mem hfeas
  have hinner_le : ⟪μStar, g x⟫_ℝ ≤ ‖μStar‖ * Metric.infDist (g x) K := by
    let p := metricProjection K (g x)
    have hm := moreau_cone_decomposition hK (g x)
    have hμp : ⟪μStar, p⟫_ℝ ≤ 0 := hμStar p hm.1
    have hcs : ⟪μStar, g x - p⟫_ℝ ≤ ‖μStar‖ * Metric.infDist (g x) K := by
      have h1 : ⟪μStar, g x - p⟫_ℝ ≤ ‖μStar‖ * ‖g x - p‖ := real_inner_le_norm μStar (g x - p)
      rwa [infDist_cone_eq_norm_polar_proj hK (g x), hm.2.2.2.1]
    have hadd : ⟪μStar, g x⟫_ℝ = ⟪μStar, p⟫_ℝ + ⟪μStar, g x - p⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith
  have hc_mul : ‖μStar‖ * Metric.infDist (g x) K ≤ c * Metric.infDist (g x) K :=
    mul_le_mul_of_nonneg_right hc Metric.infDist_nonneg
  change f xStar + c * Metric.infDist (g xStar) K ≤ f x + c * Metric.infDist (g x) K
  rw [hdist_star, mul_zero, add_zero]
  have hmx : f xStar ≤ f x + ⟪μStar, g x⟫_ℝ := hmin x hx
  linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Sharp exact penalty equivalence** (`c > ‖μStar‖`).
If `(xStar, μStar)` is a saddle point of `conicLagrangian f g` on `s ×ˢ polarCone K` and
`‖μStar‖ < c`, then `x ∈ s` minimizes the exact penalty function
`x ↦ f x + c * Metric.infDist (g x) K` on `s` if and only if `g x ∈ K` and `f x = f xStar`.
This differs from the exact penalty characterization of [rockafellar1976] Section 2 by working on
closed convex cones in real Hilbert spaces. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 2, exact penalty recovery above multiplier norm"
    (relation := adapted)]
theorem conicExactPenalty_min_iff_of_gt {K : Set Y} (hK : IsClosedConvexCone K)
    {f : X → ℝ} {g : X → Y} {s : Set X} {xStar : X} (hxStar : xStar ∈ s)
    {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar)
    {c : ℝ} (hc : ‖μStar‖ < c) {x : X} (hx : x ∈ s) :
    IsMinOn (fun u ↦ f u + c * Metric.infDist (g u) K) s x ↔
      g x ∈ K ∧ f x = f xStar := by
  obtain ⟨hfeas_star, _, hmin_star⟩ :=
    (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  have hstar_min := conicExactPenalty_min_of_ge hK hxStar hμStar hsad hc.le
  constructor
  · intro hmin_x
    have hle : f x + c * Metric.infDist (g x) K ≤ f xStar := by
      have := hmin_x hxStar
      change f x + c * Metric.infDist (g x) K ≤ f xStar + c * Metric.infDist (g xStar) K at this
      rwa [Metric.infDist_zero_of_mem hfeas_star, mul_zero, add_zero] at this
    have hinner_le : ⟪μStar, g x⟫_ℝ ≤ ‖μStar‖ * Metric.infDist (g x) K := by
      let p := metricProjection K (g x)
      have hm := moreau_cone_decomposition hK (g x)
      have hμp : ⟪μStar, p⟫_ℝ ≤ 0 := hμStar p hm.1
      have hcs : ⟪μStar, g x - p⟫_ℝ ≤ ‖μStar‖ * Metric.infDist (g x) K := by
        have h1 : ⟪μStar, g x - p⟫_ℝ ≤ ‖μStar‖ * ‖g x - p‖ := real_inner_le_norm μStar (g x - p)
        rwa [infDist_cone_eq_norm_polar_proj hK (g x), hm.2.2.2.1]
      have hadd : ⟪μStar, g x⟫_ℝ = ⟪μStar, p⟫_ℝ + ⟪μStar, g x - p⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      linarith
    have hgap : (c - ‖μStar‖) * Metric.infDist (g x) K ≤ 0 := by
      have hmx : f xStar ≤ f x + ⟪μStar, g x⟫_ℝ := hmin_star x hx
      linarith
    have hdist_zero : Metric.infDist (g x) K = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hgap (sub_pos.mpr hc)) Metric.infDist_nonneg
    have hfeas_x : g x ∈ K := (hK.isClosed.mem_iff_infDist_zero hK.nonempty).mpr hdist_zero
    have hfx_le : f x ≤ f xStar := by rwa [hdist_zero, mul_zero, add_zero] at hle
    have hfx_ge : f xStar ≤ f x := by
      linarith [hmin_star x hx, hμStar (g x) hfeas_x]
    exact ⟨hfeas_x, le_antisymm hfx_le hfx_ge⟩
  · rintro ⟨hfeas_x, hfx⟩ u hu
    have h := hstar_min hu
    change f xStar + c * Metric.infDist (g xStar) K ≤ f u + c * Metric.infDist (g u) K at h
    change f x + c * Metric.infDist (g x) K ≤ f u + c * Metric.infDist (g u) K
    rwa [hfx, Metric.infDist_zero_of_mem hfeas_x, ← Metric.infDist_zero_of_mem hfeas_star]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Conic Augmented Lagrangian dual-update identity.**
For `μ' = metricProjection (polarCone K) (μ + ρ • g x)` and `ρ > 0`:
`conicAugmentedLagrangian ρ K f g x μ = f x + ⟪μ', g x⟫ - (2 * ρ)⁻¹ * ‖μ' - μ‖ ^ 2`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicAugmentedLagrangian_eq_dual_step {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) (f : X → ℝ) (g : X → Y) (x : X) (μ : Y) :
    let μ' := metricProjection (polarCone K) (μ + ρ • g x)
    conicAugmentedLagrangian ρ K f g x μ =
      f x + ⟪μ', g x⟫_ℝ - (2 * ρ)⁻¹ * ‖μ' - μ‖ ^ 2 := by
  intro μ'
  have hm := moreau_cone_decomposition hK (μ + ρ • g x)
  have hq : μ' = (μ + ρ • g x) - metricProjection K (μ + ρ • g x) := hm.2.2.2.1
  have horth : ⟪μ', metricProjection K (μ + ρ • g x)⟫_ℝ = 0 := by
    rw [hq, real_inner_comm]; exact hm.2.2.1
  have hdecomp : ρ • g x = (μ' - μ) + metricProjection K (μ + ρ • g x) := by
    rw [hq]; abel
  have hinner : ρ * ⟪μ', g x⟫_ℝ = ⟪μ', μ' - μ⟫_ℝ := by
    rw [← inner_smul_right, hdecomp, inner_add_right, horth, add_zero]
  have hpol : 2 * ⟪μ', μ' - μ⟫_ℝ = ‖μ'‖ ^ 2 - ‖μ‖ ^ 2 + ‖μ' - μ‖ ^ 2 := by
    have h0 := norm_sub_sq_real μ' (μ' - μ)
    rw [show μ' - (μ' - μ) = μ by abel] at h0
    linarith
  have h2ρ : 2 * ρ ≠ 0 := by positivity
  dsimp [conicAugmentedLagrangian]
  have hscaled : (2 * ρ)⁻¹ * (‖μ'‖ ^ 2 - ‖μ‖ ^ 2) = ⟪μ', g x⟫_ℝ - (2 * ρ)⁻¹ * ‖μ' - μ‖ ^ 2 := by
    field_simp [h2ρ]
    linarith
  linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Rockafellar minimax gap for the conic Augmented Lagrangian.**
For any closed convex cone `K`, `ρ > 0`, and `ν ∈ polarCone K`,
``conicAugmentedLagrangian ρ K f g x μ` is achieved as the unique maximum over `ν ∈ polarCone K`
of `conicLagrangian f g x ν - (2 * ρ)⁻¹ * ‖ν - μ‖ ^ 2` at
`μ' = metricProjection (polarCone K) (μ + ρ • g x)`, with exact `(1 / ρ)`-strong-concavity gap
([rockafellar1976], Section 4). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, saddle representation of conic augmented Lagrangian"
    (relation := exact)]
theorem conicAugmentedLagrangian_max_dual_gap {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) (f : X → ℝ) (g : X → Y) (x : X) (μ : Y)
    {ν : Y} (hν : ν ∈ polarCone K) :
    let μ' := metricProjection (polarCone K) (μ + ρ • g x)
    conicLagrangian f g x ν - (2 * ρ)⁻¹ * ‖ν - μ‖ ^ 2 + (2 * ρ)⁻¹ * ‖ν - μ'‖ ^ 2 ≤
      conicAugmentedLagrangian ρ K f g x μ := by
  intro μ'
  have hPpol_c := isClosedConvexCone_polar_cone K
  have hPpol := isMetricProjection_metricProjection hPpol_c.nonempty
    hPpol_c.isClosed.isComplete hPpol_c.convex
  have hvi : ⟪(μ + ρ • g x) - μ', ν - μ'⟫_ℝ ≤ 0 := hPpol.inner_sub_apply_le_zero _ hν
  have heq := conicAugmentedLagrangian_eq_dual_step hK hρ f g x μ
  have hsq : ‖ν - μ‖ ^ 2 = ‖ν - μ'‖ ^ 2 + ‖μ' - μ‖ ^ 2 + 2 * ⟪μ' - μ, ν - μ'⟫_ℝ := by
    have hsplit : ν - μ = (ν - μ') + (μ' - μ) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm (ν - μ') (μ' - μ)]
    ring
  have hvi' : ρ * ⟪ν - μ', g x⟫_ℝ ≤ ⟪μ' - μ, ν - μ'⟫_ℝ := by
    have hsplit : (μ + ρ • g x) - μ' = ρ • g x - (μ' - μ) := by abel
    rw [hsplit, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hvi
    have hcomm : ⟪g x, ν - μ'⟫_ℝ = ⟪ν - μ', g x⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hvi
    linarith
  have hdiv : ⟪ν - μ', g x⟫_ℝ ≤ (2 * ρ)⁻¹ * (‖ν - μ‖ ^ 2 - ‖ν - μ'‖ ^ 2 - ‖μ' - μ‖ ^ 2) := by
    rw [le_inv_mul_iff₀ (by positivity : 0 < 2 * ρ)]
    linarith
  have hdiv' : ⟪ν, g x⟫_ℝ - ⟪μ', g x⟫_ℝ ≤
      (2 * ρ)⁻¹ * ‖ν - μ‖ ^ 2 - (2 * ρ)⁻¹ * ‖ν - μ'‖ ^ 2 - (2 * ρ)⁻¹ * ‖μ' - μ‖ ^ 2 := by
    rw [inner_sub_left] at hdiv
    linarith
  dsimp [conicLagrangian]
  rw [heq]
  linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- For any feasible point `xStar` (`g xStar ∈ K`),
`conicAugmentedLagrangian ρ K f g xStar μ ≤ f xStar`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicAugmentedLagrangian_le_of_mem_cone {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) (f : X → ℝ) (g : X → Y) {xStar : X} (hfeas : g xStar ∈ K) (μ : Y) :
    conicAugmentedLagrangian ρ K f g xStar μ ≤ f xStar := by
  let μ' := metricProjection (polarCone K) (μ + ρ • g xStar)
  have hμ'_pol : μ' ∈ polarCone K := metricProjection_polar_cone_mem _
  have heq := conicAugmentedLagrangian_eq_dual_step hK hρ f g xStar μ
  have hle : ⟪μ', g xStar⟫_ℝ ≤ 0 := hμ'_pol _ hfeas
  have hsq : 0 ≤ (2 * ρ)⁻¹ * ‖μ' - μ‖ ^ 2 := by positivity
  linarith

omit [CompleteSpace X] in
/-- **First-order optimality condition for minimizing the conic Augmented Lagrangian.**
If `f` is convex on `s`, `g` is `(-K)`-convex on `s`, `ρ > 0`, and `x' ∈ s` minimizes
`x ↦ conicAugmentedLagrangian ρ K f g x μ` on `s`, then letting
`μ' := metricProjection (polarCone K) (μ + ρ • g x')`, we have
`∀ x ∈ s, f x' + ⟪μ', g x'⟫ ≤ f x + ⟪μ', g x⟫`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicALM_subproblem_first_order {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {μ : Y} {x' : X} (hx' : x' ∈ s)
    (hmin : IsMinOn (fun x ↦ conicAugmentedLagrangian ρ K f g x μ) s x') :
    let μ' := metricProjection (polarCone K) (μ + ρ • g x')
    ∀ x ∈ s, f x' + ⟪μ', g x'⟫_ℝ ≤ f x + ⟪μ', g x⟫_ℝ := by
  intro μ' x hx
  let φ : Y → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖metricProjection (polarCone K) w‖ ^ 2
  let v₀ : Y := μ + ρ • g x'
  let d : Y := ρ • (g x - g x')
  have hdiff : HasDerivAt (fun t : ℝ ↦ ρ⁻¹ * φ (v₀ + t • d)) ⟪μ', g x - g x'⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ v₀ + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add v₀
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (v₀ + t • d)) (innerSL ℝ μ' d) 0 := by
      have hfd := hasFDerivAt_half_norm_polar_proj_sq hK (v₀ + (0 : ℝ) • d)
      simp only [zero_smul, add_zero] at hfd
      have hfd' : HasFDerivAt φ (innerSL ℝ μ') (v₀ + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hfd
      exact hfd'.comp_hasDerivAt 0 hline
    have hsc := hcomp.const_mul ρ⁻¹
    have hval : ρ⁻¹ * innerSL ℝ μ' d = ⟪μ', g x - g x'⟫_ℝ := by
      simp only [innerSL_apply_apply, d, inner_smul_right, inv_mul_cancel_left₀ hρ.ne']
    rwa [hval] at hsc
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (ρ⁻¹ * φ (v₀ + t • d) - ρ⁻¹ * φ v₀))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪μ', g x - g x'⟫_ℝ) := by
    have h := hdiff.tendsto_slope_zero_right
    simpa [smul_eq_mul, zero_smul, add_zero] using h
  have hineq (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      0 ≤ (f x - f x') + t⁻¹ * (ρ⁻¹ * φ (v₀ + t • d) - ρ⁻¹ * φ v₀) := by
    let xt : X := (1 - t) • x' + t • x
    have hxt : xt ∈ s := hf.1 hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hconv : f xt ≤ (1 - t) * f x' + t * f x := by
      simpa [xt, smul_eq_mul] using hf.2 hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hg_cone : g xt - ((1 - t) • g x' + t • g x) ∈ K :=
      hg hx' hx (sub_nonneg.mpr ht1) ht0.le (by ring)
    have harg : μ + ρ • g xt = (v₀ + t • d) + ρ • (g xt - ((1 - t) • g x' + t • g x)) := by
      dsimp [v₀, d]; module
    have hφ_le : φ (μ + ρ • g xt) ≤ φ (v₀ + t • d) := by
      have hnorm := norm_polar_proj_add_le hK (v₀ + t • d) (hK.smul_mem hρ.le hg_cone)
      rw [← harg] at hnorm
      dsimp [φ]
      gcongr
    have hmin_t : conicAugmentedLagrangian ρ K f g x' μ ≤
        conicAugmentedLagrangian ρ K f g xt μ := hmin hxt
    have hLag_eq (u : X) : conicAugmentedLagrangian ρ K f g u μ =
        f u + ρ⁻¹ * φ (μ + ρ • g u) - (2 * ρ)⁻¹ * ‖μ‖ ^ 2 := by
      dsimp [conicAugmentedLagrangian, φ]; ring
    rw [hLag_eq x', hLag_eq xt] at hmin_t
    have hcomb : 0 ≤ t * (f x - f x') + (ρ⁻¹ * φ (v₀ + t • d) - ρ⁻¹ * φ v₀) := by
      have h1 : ρ⁻¹ * φ (μ + ρ • g xt) ≤ ρ⁻¹ * φ (v₀ + t • d) :=
        mul_le_mul_of_nonneg_left hφ_le (inv_nonneg.mpr hρ.le)
      dsimp [v₀] at h1 ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht0.le)
    rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
    exact hmul
  have hlim_nonneg : 0 ≤ (f x - f x') + ⟪μ', g x - g x'⟫_ℝ :=
    ge_of_tendsto (hslope.const_add (f x - f x')) (eventually_nhdsWithin_iff.mpr
      (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun t ht htpos ↦
        hineq t htpos (le_of_lt (by simpa [Real.dist_eq, abs_of_pos htpos] using ht))⟩))
  rw [inner_sub_right] at hlim_nonneg
  linarith

omit [CompleteSpace X] in
/-- **Saddle-point equivalence for the conic Augmented Lagrangian.**
For convex `f` on `s`, `(-K)`-convex `g` on `s`, and `ρ > 0`, `(xStar, μStar) ∈ s ×ˢ polarCone K`
is a saddle point of `conicAugmentedLagrangian ρ K f g` on `s ×ˢ polarCone K` iff it is a saddle
point of `conicLagrangian f g` on `s ×ˢ polarCone K`. This differs from [rockafellar1976] Section 2
by working on general closed convex cones in arbitrary real Hilbert spaces. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 2, saddle-point equivalence for conic augmented Lagrangian"
    (relation := adapted)]
theorem isSaddlePointOn_conic_augmented_lagrangian_iff {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K) :
    IsSaddlePointOn s (polarCone K) (conicAugmentedLagrangian ρ K f g) xStar μStar ↔
      IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar := by
  have hPpol_c := isClosedConvexCone_polar_cone K
  have hPpol := isMetricProjection_metricProjection hPpol_c.nonempty
    hPpol_c.isClosed.isComplete hPpol_c.convex
  constructor
  · intro hsad
    -- Step 1: Prove `g xStar ∈ K` by testing `ν = t • P_{K°}(g xStar)`.
    let q := metricProjection (polarCone K) (g xStar)
    have hq_mem : q ∈ polarCone K := metricProjection_polar_cone_mem _
    have hq_zero : q = 0 := by
      by_contra hne
      have hq2 : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      let t : ℝ := max 0 ((conicAugmentedLagrangian ρ K f g xStar μStar - f xStar) / ‖q‖ ^ 2) + 1
      have ht : 0 < t := by positivity
      have ht_mem : t • q ∈ polarCone K := hPpol_c.smul_mem ht.le hq_mem
      have hproj_tq : metricProjection (polarCone K) (t • q + ρ • g xStar) = (t + ρ) • q := by
        have htr_mem : (t + ρ) • q ∈ polarCone K := hPpol_c.smul_mem (by linarith) hq_mem
        have hm := moreau_cone_decomposition hK (g xStar)
        have hdecomp : g xStar = metricProjection K (g xStar) + q := by
          rw [show q = g xStar - metricProjection K (g xStar) from hm.2.2.2.1]; abel
        refine hPpol.eq_of_inner_le_zero htr_mem fun u hu ↦ ?_
        have hsub : (t • q + ρ • g xStar) - (t + ρ) • q = ρ • metricProjection K (g xStar) := by
          calc (t • q + ρ • g xStar) - (t + ρ) • q
              = (t • q + ρ • (metricProjection K (g xStar) + q)) - (t • q + ρ • q) := by
                  nth_rw 1 [hdecomp]; rw [add_smul t ρ q]
            _ = ρ • metricProjection K (g xStar) := by rw [smul_add]; abel
        rw [hsub, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
        have h1 : ⟪metricProjection K (g xStar), u⟫_ℝ ≤ 0 := by
          rw [real_inner_comm]; exact hu _ hm.1
        have h2 : ⟪metricProjection K (g xStar), (t + ρ) • q⟫_ℝ = 0 := by
          rw [inner_smul_right, show q = g xStar - metricProjection K (g xStar) from hm.2.2.2.1,
            hm.2.2.1, mul_zero]
        rw [h2, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hρ.le h1
      have hval := hsad xStar hxStar (t • q) ht_mem
      change f xStar + (2 * ρ)⁻¹ * (‖metricProjection (polarCone K) (t • q + ρ • g xStar)‖ ^ 2 -
          ‖t • q‖ ^ 2) ≤ conicAugmentedLagrangian ρ K f g xStar μStar at hval
      rw [hproj_tq, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t + ρ),
        Real.norm_of_nonneg ht.le, mul_pow, mul_pow] at hval
      have hdiff : (2 * ρ)⁻¹ * ((t + ρ) ^ 2 * ‖q‖ ^ 2 - t ^ 2 * ‖q‖ ^ 2) =
          (t + ρ / 2) * ‖q‖ ^ 2 := by field_simp [hρ.ne']; ring
      rw [hdiff] at hval
      have ht_big : (conicAugmentedLagrangian ρ K f g xStar μStar - f xStar) / ‖q‖ ^ 2 < t := by
        dsimp [t]; linarith [le_max_right 0
          ((conicAugmentedLagrangian ρ K f g xStar μStar - f xStar) / ‖q‖ ^ 2)]
      have ht_mul : conicAugmentedLagrangian ρ K f g xStar μStar - f xStar < t * ‖q‖ ^ 2 :=
        (div_lt_iff₀ hq2).mp ht_big
      have hpos_half : 0 < (ρ / 2) * ‖q‖ ^ 2 := by positivity
      linarith
    have hfeas : g xStar ∈ K := by
      have hdist : Metric.infDist (g xStar) K = 0 := by
        rw [infDist_cone_eq_norm_polar_proj hK (g xStar)]
        change ‖q‖ = 0
        simp [hq_zero]
      exact (hK.isClosed.mem_iff_infDist_zero hK.nonempty).mpr hdist
    -- Step 2: Deduce `L_ρ(xStar, μStar) = f xStar`, `μ' = μStar`, and `⟪μStar, g xStar⟫ = 0`.
    have hL0 : conicAugmentedLagrangian ρ K f g xStar 0 = f xStar := by
      have hproj0 : metricProjection (polarCone K) (0 + ρ • g xStar) = 0 := by
        rw [zero_add]
        exact hPpol.eq_of_inner_le_zero hPpol_c.zero_mem fun u hu ↦ by
          rw [sub_zero, sub_zero, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
          exact mul_nonpos_of_nonneg_of_nonpos hρ.le (hu _ hfeas)
      simp only [conicAugmentedLagrangian, hproj0, norm_zero, zero_pow two_ne_zero, sub_self,
        mul_zero, add_zero]
    have hval_eq : conicAugmentedLagrangian ρ K f g xStar μStar = f xStar :=
      le_antisymm (conicAugmentedLagrangian_le_of_mem_cone hK hρ f g hfeas μStar)
        (hL0 ▸ hsad xStar hxStar 0 hPpol_c.zero_mem)
    let μ' := metricProjection (polarCone K) (μStar + ρ • g xStar)
    have hμ'_mem : μ' ∈ polarCone K := metricProjection_polar_cone_mem _
    have hstep_eq := conicAugmentedLagrangian_eq_dual_step hK hρ f g xStar μStar
    change conicAugmentedLagrangian ρ K f g xStar μStar =
      f xStar + ⟪μ', g xStar⟫_ℝ - (2 * ρ)⁻¹ * ‖μ' - μStar‖ ^ 2 at hstep_eq
    have hμ'g : ⟪μ', g xStar⟫_ℝ ≤ 0 := hμ'_mem _ hfeas
    have hμ'_eq : μ' = μStar := by
      have hsq : ‖μ' - μStar‖ ^ 2 = 0 := by
        have hle : (2 * ρ)⁻¹ * ‖μ' - μStar‖ ^ 2 ≤ 0 := by linarith
        exact le_antisymm
          (nonpos_of_mul_nonpos_right hle (inv_pos.mpr (by positivity))) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hcs : ⟪μStar, g xStar⟫_ℝ = 0 := by
      rw [hμ'_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hstep_eq
      linarith
    -- Step 3: Apply first-order optimality to `xStar`.
    have hmin_x : IsMinOn (fun x ↦ conicAugmentedLagrangian ρ K f g x μStar) s xStar :=
      fun x hx ↦ (hsad x hx μStar hμStar).trans' (le_refl _)
    have hfo := conicALM_subproblem_first_order hK hρ hf hg hxStar hmin_x
    rw [show metricProjection (polarCone K) (μStar + ρ • g xStar) = μStar from hμ'_eq] at hfo
    refine (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mpr
      ⟨hfeas, hcs, fun x hx ↦ ?_⟩
    have := hfo x hx
    linarith
  · intro hsad
    obtain ⟨hfeas, hcs, hmin⟩ :=
      (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
    have hproj_eq : metricProjection (polarCone K) (μStar + ρ • g xStar) = μStar := by
      refine hPpol.eq_of_inner_le_zero hμStar fun ν hν ↦ ?_
      rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
      have h1 : ⟪g xStar, μStar⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcs
      have h2 : ⟪g xStar, ν⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hν _ hfeas
      rw [h1, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hρ.le h2
    have hval_star : conicAugmentedLagrangian ρ K f g xStar μStar = f xStar := by
      simp [conicAugmentedLagrangian, hproj_eq]
    intro x hx ν hν
    have h1 : conicAugmentedLagrangian ρ K f g xStar ν ≤ f xStar :=
      conicAugmentedLagrangian_le_of_mem_cone hK hρ f g hfeas ν
    have h2 : f xStar ≤ conicAugmentedLagrangian ρ K f g x μStar := by
      have hlow := conicAugmentedLagrangian_max_dual_gap hK hρ f g x μStar hμStar
      have hnn : 0 ≤ (2 * ρ)⁻¹ * ‖μStar - metricProjection (polarCone K) (μStar + ρ • g x)‖ ^ 2 :=
        by positivity
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
        conicLagrangian] at hlow
      linarith [hmin x hx]
    exact h1.trans h2

/-! ### Variable-penalty inexact conic Method of Multipliers -/

/-- One step of the **exact conic Method of Multipliers**: given penalty `ρ > 0` and multiplier
`μ`, `x'` minimizes `conicAugmentedLagrangian ρ K f g · μ` on `s`, and
`μ' = metricProjection (polarCone K) (μ + ρ • g x')`. -/
def IsConicALMStep (ρ : ℝ) (K : Set Y) (f : X → ℝ) (g : X → Y) (s : Set X)
    (μ : Y) (x' : X) (μ' : Y) : Prop :=
  x' ∈ s ∧ IsMinOn (fun x ↦ conicAugmentedLagrangian ρ K f g x μ) s x' ∧
    μ' = metricProjection (polarCone K) (μ + ρ • g x')

/-- One step of the **first-order `δ`-inexact conic Method of Multipliers** with variable penalty
`ρ > 0`:
1. `x' ∈ s`,
2. `μ' = metricProjection (polarCone K) (μ + ρ • g x')`,
3. `∀ x ∈ s, f x' + ⟪μ', g x'⟫ ≤ f x + ⟪μ', g x⟫ + δ`.

Exact subproblem minimization satisfies this with `δ = 0` (`IsConicALMStep.toInexact`). -/
def IsInexactConicALMStep (ρ δ : ℝ) (K : Set Y) (f : X → ℝ) (g : X → Y) (s : Set X)
    (μ : Y) (x' : X) (μ' : Y) : Prop :=
  x' ∈ s ∧ μ' = metricProjection (polarCone K) (μ + ρ • g x') ∧
    ∀ x ∈ s, f x' + ⟪μ', g x'⟫_ℝ ≤ f x + ⟪μ', g x⟫_ℝ + δ

omit [CompleteSpace X] in
/-- Every exact conic ALM step satisfies `IsInexactConicALMStep` with `δ = 0`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem IsConicALMStep.to_inexact {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {μ : Y} {x' : X} {μ' : Y}
    (hstep : IsConicALMStep ρ K f g s μ x' μ') :
    IsInexactConicALMStep ρ 0 K f g s μ x' μ' := by
  refine ⟨hstep.1, hstep.2.2, fun x hx ↦ ?_⟩
  have hfo := conicALM_subproblem_first_order hK hρ hf hg hstep.1 hstep.2.1 x hx
  rw [← hstep.2.2] at hfo
  linarith

/-- Primal feasibility residual is controlled by the scaled dual step:
`Metric.infDist (g x') K ≤ ρ⁻¹ * ‖μ' - μ‖`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicALM_inf_dist_le_dual_step {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ : ℝ} (hρ : 0 < ρ) {x_g : Y} {μ μ' : Y}
    (hμ' : μ' = metricProjection (polarCone K) (μ + ρ • x_g)) :
    Metric.infDist x_g K ≤ ρ⁻¹ * ‖μ' - μ‖ := by
  have hm := moreau_cone_decomposition hK (μ + ρ • x_g)
  have hq : μ' = (μ + ρ • x_g) - metricProjection K (μ + ρ • x_g) := by
    rw [hμ']; exact hm.2.2.2.1
  have hdecomp : ρ • x_g - metricProjection K (μ + ρ • x_g) = μ' - μ := by
    rw [hq]; abel
  have hp_div : ρ⁻¹ • metricProjection K (μ + ρ • x_g) ∈ K :=
    hK.smul_mem (inv_nonneg.mpr hρ.le) hm.1
  calc Metric.infDist x_g K
      ≤ dist x_g (ρ⁻¹ • metricProjection K (μ + ρ • x_g)) :=
        Metric.infDist_le_dist_of_mem hp_div
    _ = ‖ρ⁻¹ • (ρ • x_g - metricProjection K (μ + ρ • x_g))‖ := by
        rw [dist_eq_norm, smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    _ = ρ⁻¹ * ‖μ' - μ‖ := by
        rw [hdecomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **One-step saddle-point inequality** for variable-penalty inexact conic ALM.
For every `n : ℕ`, any feasible `xStar ∈ s` (`g xStar ∈ K`), and any dual probe `ν ∈ polarCone K`:
`f (x n) - f xStar + ⟪ν, g (x n)⟫ + (2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2 +
(2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2 ≤ (2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2 + δ n`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicALM_one_step_saddle_bound {K : Set Y} (_hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    {f : X → ℝ} {g : X → Y} {s : Set X}
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) (hfeas : g xStar ∈ K)
    {ν : Y} (hν : ν ∈ polarCone K) (n : ℕ) :
    f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ +
        (2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2 + (2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2 ≤
      (2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2 + δ n := by
  have hPpol_c := isClosedConvexCone_polar_cone K
  have hPpol := isMetricProjection_metricProjection hPpol_c.nonempty
    hPpol_c.isClosed.isComplete hPpol_c.convex
  obtain ⟨_, hμ_eq, hfo⟩ := hstep n
  have hμ1_mem : μ (n + 1) ∈ polarCone K := hμ_eq ▸ metricProjection_polar_cone_mem _
  have hsub : f (x n) - f xStar + ⟪μ (n + 1), g (x n)⟫_ℝ ≤ δ n := by
    have h1 := hfo xStar hxStar
    have h2 : ⟪μ (n + 1), g xStar⟫_ℝ ≤ 0 := hμ1_mem _ hfeas
    linarith
  have hvi : ⟪(μ n + ρ n • g (x n)) - μ (n + 1), ν - μ (n + 1)⟫_ℝ ≤ 0 := by
    rw [hμ_eq]
    exact hPpol.inner_sub_apply_le_zero _ hν
  have hvi' : ρ n * ⟪μ (n + 1) - ν, g (x n)⟫_ℝ ≥ ⟪μ (n + 1) - ν, μ (n + 1) - μ n⟫_ℝ := by
    have hsplit : (μ n + ρ n • g (x n)) - μ (n + 1) = ρ n • g (x n) - (μ (n + 1) - μ n) := by abel
    have hneg : ν - μ (n + 1) = -(μ (n + 1) - ν) := by abel
    rw [hsplit, hneg, inner_neg_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hvi
    have hc1 : ⟪g (x n), μ (n + 1) - ν⟫_ℝ = ⟪μ (n + 1) - ν, g (x n)⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪μ (n + 1) - μ n, μ (n + 1) - ν⟫_ℝ = ⟪μ (n + 1) - ν, μ (n + 1) - μ n⟫_ℝ :=
      real_inner_comm _ _
    rw [hc1, hc2] at hvi
    linarith
  have hid : 2 * ⟪μ (n + 1) - ν, μ (n + 1) - μ n⟫_ℝ =
      ‖μ (n + 1) - ν‖ ^ 2 + ‖μ (n + 1) - μ n‖ ^ 2 - ‖μ n - ν‖ ^ 2 := by
    have h0 : ‖μ n - ν‖ ^ 2 =
        ‖μ (n + 1) - ν‖ ^ 2 - 2 * ⟪μ (n + 1) - ν, μ (n + 1) - μ n⟫_ℝ + ‖μ (n + 1) - μ n‖ ^ 2 := by
      have hsub3 : μ n - ν = (μ (n + 1) - ν) - (μ (n + 1) - μ n) := by abel
      rw [hsub3, norm_sub_sq_real]
    linarith
  have hdiv : (2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2 + (2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2 -
      (2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2 ≤ ⟪μ (n + 1) - ν, g (x n)⟫_ℝ := by
    rw [show (2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2 + (2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2 -
        (2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2 =
        (2 * ρ n)⁻¹ * (‖μ (n + 1) - ν‖ ^ 2 + ‖μ (n + 1) - μ n‖ ^ 2 - ‖μ n - ν‖ ^ 2) by ring,
      inv_mul_le_iff₀ (by linarith [hρ n] : 0 < 2 * ρ n)]
    linarith
  have hsplit_ip : ⟪ν, g (x n)⟫_ℝ = ⟪μ (n + 1), g (x n)⟫_ℝ - ⟪μ (n + 1) - ν, g (x n)⟫_ℝ := by
    rw [inner_sub_left]; abel
  linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Quasi-Fejér dual monotonicity for variable-penalty inexact conic ALM.**
At every step `n`, for every saddle multiplier `μStar ∈ polarCone K` for `xStar`:
`‖μ (n + 1) - μStar‖ ^ 2 + ‖μ (n + 1) - μ n‖ ^ 2 ≤ ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n`.
This differs from the dual Fejér inequality of [rockafellar1976] Section 4 by allowing variable
penalties and first-order subproblem tolerances. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, dual Fejér inequality for inexact conic ALM"
    (relation := adapted)]
theorem conicALM_dual_quasi_fejer {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    {f : X → ℝ} {g : X → Y} {s : Set X}
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar) (n : ℕ) :
    ‖μ (n + 1) - μStar‖ ^ 2 + ‖μ (n + 1) - μ n‖ ^ 2 ≤
      ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n := by
  obtain ⟨hfeas, _, hmin⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  have hone := conicALM_one_step_saddle_bound hK hρ hstep hxStar hfeas hμStar n
  have hlow : 0 ≤ f (x n) - f xStar + ⟪μStar, g (x n)⟫_ℝ := by
    linarith [hmin (x n) (hstep n).1]
  have hmul : (2 * ρ n) * ((2 * ρ n)⁻¹ * ‖μ (n + 1) - μStar‖ ^ 2 +
      (2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2) ≤
      (2 * ρ n) * ((2 * ρ n)⁻¹ * ‖μ n - μStar‖ ^ 2 + δ n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hρ n])
  have h2ρ : 2 * ρ n ≠ 0 := by linarith [hρ n]
  have hlhs : (2 * ρ n) * ((2 * ρ n)⁻¹ * ‖μ (n + 1) - μStar‖ ^ 2 +
      (2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2) =
      ‖μ (n + 1) - μStar‖ ^ 2 + ‖μ (n + 1) - μ n‖ ^ 2 := by field_simp [h2ρ, (hρ n).ne']
  have hrhs : (2 * ρ n) * ((2 * ρ n)⁻¹ * ‖μ n - μStar‖ ^ 2 + δ n) =
      ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n := by field_simp [h2ρ, (hρ n).ne']
  linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Summability of dual increments and vanishing feasibility residuals** for variable-penalty
inexact conic ALM when `0 < ρMin ≤ ρ n`, `0 ≤ δ n`, and `Summable (fun n ↦ ρ n * δ n)`. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicALM_residuals_summable {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ : ∀ n, ρMin ≤ ρ n)
    (hδ0 : ∀ n, 0 ≤ δ n) (hδsum : Summable (fun n ↦ ρ n * δ n))
    {f : X → ℝ} {g : X → Y} {s : Set X}
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar) :
    Summable (fun n ↦ ‖μ (n + 1) - μ n‖ ^ 2) ∧
      Tendsto (fun n ↦ μ (n + 1) - μ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (g (x n)) K) atTop (𝓝 0) ∧
      (∀ μHat ∈ polarCone K,
        IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μHat →
        ∃ l : ℝ, Tendsto (fun n ↦ ‖μ n - μHat‖) atTop (𝓝 l)) := by
  have hρ_pos (n : ℕ) : 0 < ρ n := hρMin.trans_le (hρ n)
  have hqf := conicALM_dual_quasi_fejer hK hρ_pos hstep hxStar hμStar hsad
  have hsum_step : Summable (fun n ↦ ‖μ (n + 1) - μ n‖ ^ 2) :=
    summable_of_add_le_add (p := fun n ↦ 2 * (ρ n * δ n))
      (V := fun n ↦ ‖μ n - μStar‖ ^ 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      (fun n ↦ by positivity [hρ_pos n, hδ0 n])
      (hδsum.mul_left 2) (fun n ↦ by linarith [hqf n])
  have hnorm_tend : Tendsto (fun n ↦ ‖μ (n + 1) - μ n‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsum_step.tendsto_atTop_zero.sqrt
  have hdiff_tend : Tendsto (fun n ↦ μ (n + 1) - μ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have hfeas_tend : Tendsto (fun n ↦ Metric.infDist (g (x n)) K) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_)
      (by simpa using hnorm_tend.const_mul ρMin⁻¹)
    exact (conicALM_inf_dist_le_dual_step hK (hρ_pos n) (hstep n).2.1).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hρMin (hρ n)) (norm_nonneg _))
  have hdist_conv : ∀ μHat ∈ polarCone K,
      IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μHat →
      ∃ l : ℝ, Tendsto (fun n ↦ ‖μ n - μHat‖) atTop (𝓝 l) := by
    intro μHat hμHat hsadHat
    have hq := conicALM_dual_quasi_fejer hK hρ_pos hstep hxStar hμHat hsadHat
    let b : ℕ → ℝ := fun n ↦ ‖μ n - μHat‖ ^ 2 - 2 * ∑ k ∈ range n, ρ k * δ k
    have hb_anti : Antitone b := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      dsimp [b]; rw [Finset.sum_range_succ]; linarith [hq n, sq_nonneg ‖μ (n + 1) - μ n‖]
    have hb_bdd : BddBelow (range b) := by
      refine ⟨-(2 * ∑' k, ρ k * δ k), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle := hδsum.sum_le_tsum (range n) fun k _ ↦ mul_nonneg (hρ_pos k).le (hδ0 k)
      linarith [sq_nonneg ‖μ n - μHat‖]
    let l₀ := ⨅ n, b n
    have hsq_tend : Tendsto (fun n ↦ ‖μ n - μHat‖ ^ 2) atTop
        (𝓝 (l₀ + 2 * ∑' k, ρ k * δ k)) := by
      have heq : (fun n ↦ ‖μ n - μHat‖ ^ 2) = fun n ↦ b n + 2 * ∑ k ∈ range n, ρ k * δ k :=
        funext fun n ↦ by dsimp [b]; ring
      rw [heq]
      exact (tendsto_atTop_ciInf hb_anti hb_bdd).add (hδsum.hasSum.tendsto_sum_nat.const_mul 2)
    refine ⟨Real.sqrt (l₀ + 2 * ∑' k, ρ k * δ k), ?_⟩
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  exact ⟨hsum_step, hdiff_tend, hfeas_tend, hdist_conv⟩

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Objective value convergence** for variable-penalty inexact conic ALM on arbitrary real
Hilbert spaces (no strong convexity or unique primal minimizer required). This differs from
[rockafellar1976] Section 4 by allowing variable penalties and first-order subproblem tolerances. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, objective convergence of inexact conic ALM"
    (relation := adapted)]
theorem conicALM_objective_tendsto {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ : ∀ n, ρMin ≤ ρ n)
    (hδ0 : ∀ n, 0 ≤ δ n) (hδsum : Summable (fun n ↦ ρ n * δ n))
    {f : X → ℝ} {g : X → Y} {s : Set X}
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar) :
    Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f xStar)) := by
  have hρ_pos (n : ℕ) : 0 < ρ n := hρMin.trans_le (hρ n)
  obtain ⟨hfeas, _, hmin⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  have hres := conicALM_residuals_summable hK hρMin hρ hδ0 hδsum hstep hxStar hμStar hsad
  obtain ⟨l, hl⟩ := hres.2.2.2 μStar hμStar hsad
  obtain ⟨R, hR⟩ := hl.cauchySeq.isBounded_range.exists_norm_le
  have hμ_bd (n : ℕ) : ‖μ n‖ ≤ ‖μStar‖ + R := by
    have hle : ‖μ n - μStar‖ ≤ R := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hR _ (mem_range_self n)
    calc ‖μ n‖ = ‖(μ n - μStar) + μStar‖ := by abel_nf
      _ ≤ ‖μ n - μStar‖ + ‖μStar‖ := norm_add_le _ _
      _ ≤ ‖μStar‖ + R := by linarith
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero hδ0 (fun n ↦ ?_) (by simpa using hδsum.tendsto_atTop_zero.const_mul ρMin⁻¹)
    have h1 : ρMin * δ n ≤ ρ n * δ n := mul_le_mul_of_nonneg_right (hρ n) (hδ0 n)
    exact (le_inv_mul_iff₀ hρMin).mpr h1
  have hlow (n : ℕ) : -‖μStar‖ * Metric.infDist (g (x n)) K ≤ f (x n) - f xStar := by
    let p := metricProjection K (g (x n))
    have hm := moreau_cone_decomposition hK (g (x n))
    have hμp : ⟪μStar, p⟫_ℝ ≤ 0 := hμStar p hm.1
    have hcs : ⟪μStar, g (x n) - p⟫_ℝ ≤ ‖μStar‖ * Metric.infDist (g (x n)) K := by
      have h1 : ⟪μStar, g (x n) - p⟫_ℝ ≤ ‖μStar‖ * ‖g (x n) - p‖ :=
        real_inner_le_norm μStar (g (x n) - p)
      rwa [infDist_cone_eq_norm_polar_proj hK (g (x n)), hm.2.2.2.1]
    have hsplit : ⟪μStar, g (x n)⟫_ℝ = ⟪μStar, p⟫_ℝ + ⟪μStar, g (x n) - p⟫_ℝ := by
      rw [← inner_add_right, show p + (g (x n) - p) = g (x n) by abel]
    have hmx : f xStar ≤ f (x n) + ⟪μStar, g (x n)⟫_ℝ := hmin (x n) (hstep n).1
    linarith
  have hup (n : ℕ) : f (x n) - f xStar ≤
      (‖μStar‖ + R) * ρMin⁻¹ * ‖μ (n + 1) - μ n‖ + δ n := by
    obtain ⟨_, hμ_eq, hfo⟩ := hstep n
    have hμ1_mem : μ (n + 1) ∈ polarCone K := hμ_eq ▸ metricProjection_polar_cone_mem _
    have h1 : f (x n) - f xStar ≤ -⟪μ (n + 1), g (x n)⟫_ℝ + δ n := by
      linarith [hfo xStar hxStar, hμ1_mem _ hfeas]
    have hm := moreau_cone_decomposition hK (μ n + ρ n • g (x n))
    have hq : μ (n + 1) = (μ n + ρ n • g (x n)) - metricProjection K (μ n + ρ n • g (x n)) := by
      rw [hμ_eq]; exact hm.2.2.2.1
    have horth : ⟪μ (n + 1), metricProjection K (μ n + ρ n • g (x n))⟫_ℝ = 0 := by
      rw [hq, real_inner_comm]; exact hm.2.2.1
    have hdecomp : ρ n • g (x n) =
        (μ (n + 1) - μ n) + metricProjection K (μ n + ρ n • g (x n)) := by
      rw [hq]; abel
    have hip : ⟪μ (n + 1), g (x n)⟫_ℝ = (ρ n)⁻¹ * ⟪μ (n + 1), μ (n + 1) - μ n⟫_ℝ := by
      have hmul : ρ n * ⟪μ (n + 1), g (x n)⟫_ℝ = ⟪μ (n + 1), μ (n + 1) - μ n⟫_ℝ := by
        rw [← inner_smul_right, hdecomp, inner_add_right, horth, add_zero]
      field_simp [(hρ_pos n).ne']
      linarith
    have hcs : -⟪μ (n + 1), g (x n)⟫_ℝ ≤ (‖μStar‖ + R) * ρMin⁻¹ * ‖μ (n + 1) - μ n‖ := by
      rw [hip]
      have h1' : -⟪μ (n + 1), μ (n + 1) - μ n⟫_ℝ ≤ ‖μ (n + 1)‖ * ‖μ (n + 1) - μ n‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-μ (n + 1)) (μ (n + 1) - μ n)
      calc -((ρ n)⁻¹ * ⟪μ (n + 1), μ (n + 1) - μ n⟫_ℝ)
          = (ρ n)⁻¹ * (-⟪μ (n + 1), μ (n + 1) - μ n⟫_ℝ) := by ring
        _ ≤ (ρ n)⁻¹ * (‖μ (n + 1)‖ * ‖μ (n + 1) - μ n‖) :=
            mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr (hρ_pos n).le)
        _ ≤ ρMin⁻¹ * ((‖μStar‖ + R) * ‖μ (n + 1) - μ n‖) := by
            apply mul_le_mul (inv_anti₀ hρMin (hρ n))
              (mul_le_mul_of_nonneg_right (hμ_bd (n + 1)) (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hρMin.le)
        _ = (‖μStar‖ + R) * ρMin⁻¹ * ‖μ (n + 1) - μ n‖ := by ring
    linarith
  have hlow_t : Tendsto (fun n ↦ f xStar + (-‖μStar‖) * Metric.infDist (g (x n)) K)
      atTop (𝓝 (f xStar)) := by
    simpa using (hres.2.2.1.const_mul (-‖μStar‖)).const_add (f xStar)
  have hup_t : Tendsto (fun n ↦ f xStar + ((‖μStar‖ + R) * ρMin⁻¹ * ‖μ (n + 1) - μ n‖ + δ n))
      atTop (𝓝 (f xStar)) := by
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hres.2.1
    simpa using ((hnorm.const_mul ((‖μStar‖ + R) * ρMin⁻¹)).add hδ_tend).const_add (f xStar)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hup_t
    (fun n ↦ by linarith [hlow n]) (fun n ↦ by linarith [hup n])

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Weak dual convergence in arbitrary real Hilbert spaces** for variable-penalty inexact conic
ALM (without strong convexity, unique primal minimizers, finite dimension, or fixed penalty).
This differs from [rockafellar1976] Section 4 by allowing variable penalties and first-order
subproblem tolerances on general closed convex cones. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
    (mode := lastIterate),
  cite rockafellar1976 "Section 4, weak dual convergence of inexact conic ALM"
    (relation := adapted)]
theorem conicALM_dual_weak_convergence {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ : ∀ n, ρMin ≤ ρ n)
    (hδ0 : ∀ n, 0 ≤ δ n) (hδsum : Summable (fun n ↦ ρ n * δ n))
    {f : X → ℝ} {g : X → Y} {s : Set X}
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar) :
    ∃ μLim ∈ polarCone K,
      IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μLim ∧
      Tendsto (fun n ↦ toWeakSpace ℝ Y (μ n)) atTop (𝓝 (toWeakSpace ℝ Y μLim)) := by
  have hρ_pos (n : ℕ) : 0 < ρ n := hρMin.trans_le (hρ n)
  let S : Set Y := {ν ∈ polarCone K |
    IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar ν}
  have hres := conicALM_residuals_summable hK hρMin hρ hδ0 hδsum hstep hxStar hμStar hsad
  have hf_tend := conicALM_objective_tendsto hK hρMin hρ hδ0 hδsum hstep hxStar hμStar hsad
  have hfeas := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad |>.1
  obtain ⟨l₀, hl₀⟩ := hres.2.2.2 μStar hμStar hsad
  obtain ⟨R, hR⟩ := hl₀.cauchySeq.isBounded_range.exists_norm_le
  have hbd_range : Bornology.IsBounded (range μ) := by
    rw [Metric.isBounded_iff_subset_closedBall μStar]
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg (norm_nonneg _)] using
      hR _ (mem_range_self n)
  have hμ_norm_bd (n : ℕ) : ‖μ n‖ ≤ ‖μStar‖ + R := by
    have hle : ‖μ n - μStar‖ ≤ R := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hR _ (mem_range_self n)
    calc ‖μ n‖ = ‖(μ n - μStar) + μStar‖ := by abel_nf
      _ ≤ ‖μ n - μStar‖ + ‖μStar‖ := norm_add_le _ _
      _ ≤ ‖μStar‖ + R := by linarith
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero hδ0 (fun n ↦ ?_) (by simpa using hδsum.tendsto_atTop_zero.const_mul ρMin⁻¹)
    exact (le_inv_mul_iff₀ hρMin).mpr (mul_le_mul_of_nonneg_right (hρ n) (hδ0 n))
  obtain ⟨μLim, ⟨hμLim_pol, hsadLim⟩, hw⟩ :=
    exists_tendsto_toWeakSpace_of_tendsto_distances (S := S) hbd_range
      (fun ν hν ↦ hres.2.2.2 ν hν.1 hν.2)
      (fun φ hφ μLim hμLim ↦ by
        have hμ1_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (μ (φ k + 1))) atTop
            (𝓝 (toWeakSpace ℝ Y μLim)) := by
          have hdiff : Tendsto (fun k ↦ toWeakSpace ℝ Y (μ (φ k + 1) - μ (φ k))) atTop
              (𝓝 (toWeakSpace ℝ Y 0)) :=
            (hres.2.1.comp hφ.tendsto_atTop).toWeakSpace
          have hsum := hμLim.add hdiff
          have hcongr : (fun k ↦ toWeakSpace ℝ Y (μ (φ k)) +
              toWeakSpace ℝ Y (μ (φ k + 1) - μ (φ k))) =
              fun k ↦ toWeakSpace ℝ Y (μ (φ k + 1)) := funext fun k ↦ by
            rw [← map_add]; congr 1; abel
          rw [hcongr, map_zero, add_zero] at hsum
          exact hsum
        have hμLim_pol : μLim ∈ polarCone K :=
          (isClosedConvexCone_polar_cone K).convex.mem_of_tendsto_toWeakSpace
            (isClosedConvexCone_polar_cone K).isClosed
            (Eventually.of_forall fun k ↦ (hstep (φ k)).2.1 ▸ metricProjection_polar_cone_mem _)
            hμ1_weak
        have hcross : Tendsto (fun k ↦ ⟪μ (φ k + 1), g (x (φ k))⟫_ℝ) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hr : Tendsto (fun k ↦ (‖μStar‖ + R) * ρMin⁻¹ * ‖μ (φ k + 1) - μ (φ k)‖)
              atTop (𝓝 0) := by
            simpa using
              ((tendsto_zero_iff_norm_tendsto_zero.mp hres.2.1).comp hφ.tendsto_atTop).const_mul
                ((‖μStar‖ + R) * ρMin⁻¹)
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hr
          have hm := moreau_cone_decomposition hK (μ (φ k) + ρ (φ k) • g (x (φ k)))
          have hq : μ (φ k + 1) = (μ (φ k) + ρ (φ k) • g (x (φ k))) -
              metricProjection K (μ (φ k) + ρ (φ k) • g (x (φ k))) := by
            rw [(hstep (φ k)).2.1]; exact hm.2.2.2.1
          have horth : ⟪μ (φ k + 1),
              metricProjection K (μ (φ k) + ρ (φ k) • g (x (φ k)))⟫_ℝ = 0 := by
            rw [hq, real_inner_comm]; exact hm.2.2.1
          have hdecomp : ρ (φ k) • g (x (φ k)) = (μ (φ k + 1) - μ (φ k)) +
              metricProjection K (μ (φ k) + ρ (φ k) • g (x (φ k))) := by rw [hq]; abel
          have hip : ⟪μ (φ k + 1), g (x (φ k))⟫_ℝ =
              (ρ (φ k))⁻¹ * ⟪μ (φ k + 1), μ (φ k + 1) - μ (φ k)⟫_ℝ := by
            have hmul : ρ (φ k) * ⟪μ (φ k + 1), g (x (φ k))⟫_ℝ =
                ⟪μ (φ k + 1), μ (φ k + 1) - μ (φ k)⟫_ℝ := by
              rw [← inner_smul_right, hdecomp, inner_add_right, horth, add_zero]
            field_simp [(hρ_pos (φ k)).ne']; linarith
          rw [hip, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hρ_pos (φ k)))]
          calc (ρ (φ k))⁻¹ * |⟪μ (φ k + 1), μ (φ k + 1) - μ (φ k)⟫_ℝ|
              ≤ ρMin⁻¹ * (‖μ (φ k + 1)‖ * ‖μ (φ k + 1) - μ (φ k)‖) :=
                mul_le_mul (inv_anti₀ hρMin (hρ (φ k))) (abs_real_inner_le_norm _ _)
                  (abs_nonneg _) (inv_nonneg.mpr hρMin.le)
            _ ≤ ρMin⁻¹ * ((‖μStar‖ + R) * ‖μ (φ k + 1) - μ (φ k)‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hμ_norm_bd (φ k + 1)) (norm_nonneg _))
                  (inv_nonneg.mpr hρMin.le)
            _ = (‖μStar‖ + R) * ρMin⁻¹ * ‖μ (φ k + 1) - μ (φ k)‖ := by ring
        have hmin_lim : ∀ u ∈ s, f xStar ≤ f u + ⟪μLim, g u⟫_ℝ := by
          intro u hu
          have hle_k (k : ℕ) : f (x (φ k)) + ⟪μ (φ k + 1), g (x (φ k))⟫_ℝ ≤
              f u + ⟪μ (φ k + 1), g u⟫_ℝ + δ (φ k) := (hstep (φ k)).2.2 u hu
          have h_lhs : Tendsto (fun k ↦ f (x (φ k)) + ⟪μ (φ k + 1), g (x (φ k))⟫_ℝ)
              atTop (𝓝 (f xStar)) := by
            simpa using (hf_tend.comp hφ.tendsto_atTop).add hcross
          have h_rhs : Tendsto (fun k ↦ f u + ⟪μ (φ k + 1), g u⟫_ℝ + δ (φ k))
              atTop (𝓝 (f u + ⟪μLim, g u⟫_ℝ)) := by
            have hiu := tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hμ1_weak (g u)
            simpa using (hiu.const_add (f u)).add (hδ_tend.comp hφ.tendsto_atTop)
          exact le_of_tendsto_of_tendsto' h_lhs h_rhs hle_k
        have hcs_lim : ⟪μLim, g xStar⟫_ℝ = 0 :=
          le_antisymm (hμLim_pol _ hfeas) (by linarith [hmin_lim xStar hxStar])
        exact ⟨hμLim_pol, (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμLim_pol).mpr
          ⟨hfeas, hcs_lim, hmin_lim⟩⟩)
  exact ⟨μLim, hμLim_pol, hsadLim, hw⟩

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- **Strong dual convergence in finite dimensions** for variable-penalty inexact conic ALM. -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := lastIterate), folklore]
theorem conicALM_dual_tendsto_finite_dimensional [FiniteDimensional ℝ Y]
    {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ : ∀ n, ρMin ≤ ρ n)
    (hδ0 : ∀ n, 0 ≤ δ n) (hδsum : Summable (fun n ↦ ρ n * δ n))
    {f : X → ℝ} {g : X → Y} {s : Set X}
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar) :
    ∃ μLim ∈ polarCone K,
      IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μLim ∧
      Tendsto μ atTop (𝓝 μLim) := by
  obtain ⟨μLim, hpol, hsadLim, hw⟩ :=
    conicALM_dual_weak_convergence hK hρMin hρ hδ0 hδsum hstep hxStar hμStar hsad
  exact ⟨μLim, hpol, hsadLim, (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hw⟩

omit [CompleteSpace X] in
/-- **`O(1 / ∑ ρ_n)` ergodic feasibility, saddle-gap, and two-sided objective bounds** for
variable-penalty inexact conic ALM (`O(1/N)` for constant penalty `ρ n = ρ`). -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian) (mode := ergodic),
  folklore]
theorem conicALM_ergodic_rates {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hδ0 : ∀ n, 0 ≤ δ n)
    {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar)
    {N : ℕ} (hN : 1 ≤ N) :
    let S : ℝ := ∑ n ∈ range N, ρ n
    let E : ℝ := ∑ n ∈ range N, ρ n * δ n
    let xBar : X := S⁻¹ • ∑ n ∈ range N, ρ n • x n
    let C_dual : ℝ := 2 * ‖μ 0 - μStar‖ + Real.sqrt (2 * E)
    xBar ∈ s ∧
      Metric.infDist (g xBar) K ≤ C_dual / S ∧
      (∀ ν ∈ polarCone K,
        f xBar - f xStar + ⟪ν, g xBar⟫_ℝ ≤ ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) / S) ∧
      (-(‖μStar‖ * (C_dual / S)) ≤ f xBar - f xStar ∧
        f xBar - f xStar ≤ ((1 / 2 : ℝ) * ‖μ 0‖ ^ 2 + E) / S) := by
  intro S E xBar C_dual
  have hS_pos : 0 < S := Finset.sum_pos (fun n _ ↦ hρ n) (Finset.nonempty_range_iff.mpr (by omega))
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun n _ ↦ mul_nonneg (hρ n).le (hδ0 n)
  let w : ℕ → ℝ := fun n ↦ S⁻¹ * ρ n
  have hw0 : ∀ n ∈ range N, 0 ≤ w n := fun n _ ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hρ n).le
  have hw1 : ∑ n ∈ range N, w n = 1 := by
    dsimp [w]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
  have hx_mem (n : ℕ) : x n ∈ s := (hstep n).1
  have hxBar_mem : xBar ∈ s := by
    dsimp [xBar]; rw [Finset.smul_sum]
    simpa only [w, smul_smul] using hf.1.sum_mem hw0 hw1 (fun n _ ↦ hx_mem n)
  have hf_jens : f xBar ≤ S⁻¹ * ∑ n ∈ range N, ρ n * f (x n) := by
    have h := hf.map_sum_le hw0 hw1 (fun n _ ↦ hx_mem n)
    have hL : ∑ n ∈ range N, w n • x n = xBar := by
      dsimp [xBar, w]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]
    have hR : ∑ n ∈ range N, w n • f (x n) = S⁻¹ * ∑ n ∈ range N, ρ n * f (x n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        change S⁻¹ * ρ n * f (x n) = S⁻¹ * (ρ n * f (x n)); ring
    rwa [hL, hR] at h
  have hg_jens : g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n) ∈ K := by
    have h := hg.map_sum_sub_mem hK hf.1 (range N) hw0 hw1 (fun n _ ↦ hx_mem n)
    have hL : ∑ n ∈ range N, w n • x n = xBar := by
      dsimp [xBar, w]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]
    have hR : ∑ n ∈ range N, w n • g (x n) = S⁻¹ • ∑ n ∈ range N, ρ n • g (x n) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [w]; rw [smul_smul]
    rwa [hL, hR] at h
  have hsum_cone_decomp :
      ∃ kSum ∈ K, ∑ n ∈ range N, ρ n • g (x n) = kSum + (μ N - μ 0) := by
    let p_n (n : ℕ) : Y := metricProjection K (μ n + ρ n • g (x n))
    refine ⟨∑ n ∈ range N, p_n n, ?_, ?_⟩
    · have hmem (n : ℕ) : p_n n ∈ K := (moreau_cone_decomposition hK _).1
      clear * - hK hmem
      induction N with
      | zero => simpa using hK.zero_mem
      | succ k ih => rw [Finset.sum_range_succ]; exact hK.add_mem ih (hmem k)
    · have hterm (n : ℕ) : ρ n • g (x n) = p_n n + (μ (n + 1) - μ n) := by
        have hm := moreau_cone_decomposition hK (μ n + ρ n • g (x n))
        have hq : μ (n + 1) = (μ n + ρ n • g (x n)) - p_n n := by
          rw [(hstep n).2.1]; exact hm.2.2.2.1
        rw [hq]; abel
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_add_distrib, Finset.sum_range_sub μ N]
  obtain ⟨kSum, hkSum, hdecomp⟩ := hsum_cone_decomp
  have hμN_bd : ‖μ N - μStar‖ ≤ ‖μ 0 - μStar‖ + Real.sqrt (2 * E) := by
    have hqf := conicALM_dual_quasi_fejer hK hρ hstep hxStar hμStar hsad
    have htele : ‖μ N - μStar‖ ^ 2 ≤ ‖μ 0 - μStar‖ ^ 2 + 2 * E := by
      have hsum_le : ∑ n ∈ range N, (‖μ (n + 1) - μStar‖ ^ 2 - ‖μ n - μStar‖ ^ 2) ≤ 2 * E := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ ↦ by linarith [hqf n, sq_nonneg ‖μ (n + 1) - μ n‖]
      rw [Finset.sum_range_sub (fun n ↦ ‖μ n - μStar‖ ^ 2) N] at hsum_le
      linarith
    have hsq : ‖μ N - μStar‖ ^ 2 ≤ (‖μ 0 - μStar‖ + Real.sqrt (2 * E)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * E)]
      nlinarith [mul_nonneg (norm_nonneg (μ 0 - μStar)) (Real.sqrt_nonneg (2 * E))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hfeas_norm : Metric.infDist (g xBar) K ≤ C_dual / S := by
    have hk_tot : (g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)) + S⁻¹ • kSum ∈ K :=
      hK.add_mem hg_jens (hK.smul_mem (inv_nonneg.mpr hS_pos.le) hkSum)
    have hdiff_eq : g xBar - ((g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)) + S⁻¹ • kSum) =
        S⁻¹ • (μ N - μ 0) := by
      rw [hdecomp, smul_add]; abel
    have hμ_diff : ‖μ N - μ 0‖ ≤ C_dual := by
      calc ‖μ N - μ 0‖ = ‖(μ N - μStar) - (μ 0 - μStar)‖ := by abel_nf
        _ ≤ ‖μ N - μStar‖ + ‖μ 0 - μStar‖ := norm_sub_le _ _
        _ ≤ C_dual := by dsimp [C_dual]; linarith
    calc Metric.infDist (g xBar) K
        ≤ dist (g xBar) ((g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)) + S⁻¹ • kSum) :=
          Metric.infDist_le_dist_of_mem hk_tot
      _ = S⁻¹ * ‖μ N - μ 0‖ := by
          rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
      _ ≤ S⁻¹ * C_dual := mul_le_mul_of_nonneg_left hμ_diff (inv_nonneg.mpr hS_pos.le)
      _ = C_dual / S := by rw [div_eq_inv_mul]
  obtain ⟨hfeas, _, hmin⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  have hsad_gap : ∀ ν ∈ polarCone K,
      f xBar - f xStar + ⟪ν, g xBar⟫_ℝ ≤ ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) / S := by
    intro ν hν
    have hone (n : ℕ) := conicALM_one_step_saddle_bound hK hρ hstep hxStar hfeas hν n
    have hsum_le : ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) ≤
        (1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E := by
      have hterm (n : ℕ) : ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) ≤
          ((1 / 2 : ℝ) * ‖μ n - ν‖ ^ 2 - (1 / 2 : ℝ) * ‖μ (n + 1) - ν‖ ^ 2) + ρ n * δ n := by
        have hmul := mul_le_mul_of_nonneg_left (hone n) (hρ n).le
        have h2ρ : ρ n * (2 * ρ n)⁻¹ = 1 / 2 := by field_simp [(hρ n).ne']
        have hnn : 0 ≤ (1 / 2 : ℝ) * ‖μ (n + 1) - μ n‖ ^ 2 := by positivity
        linarith [show ρ n * ((2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2) =
            (1 / 2 : ℝ) * ‖μ (n + 1) - ν‖ ^ 2 by rw [← mul_assoc, h2ρ],
          show ρ n * ((2 * ρ n)⁻¹ * ‖μ (n + 1) - μ n‖ ^ 2) =
            (1 / 2 : ℝ) * ‖μ (n + 1) - μ n‖ ^ 2 by rw [← mul_assoc, h2ρ],
          show ρ n * ((2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2) =
            (1 / 2 : ℝ) * ‖μ n - ν‖ ^ 2 by rw [← mul_assoc, h2ρ]]
      have hs := Finset.sum_le_sum fun n (_ : n ∈ range N) ↦ hterm n
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun n ↦ (1 / 2 : ℝ) * ‖μ n - ν‖ ^ 2) N]
        at hs
      linarith [sq_nonneg ‖μ N - ν‖]
    have hg_ip : ⟪ν, g xBar⟫_ℝ ≤ S⁻¹ * ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by
      have hle : ⟪ν, g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)⟫_ℝ ≤ 0 := hν _ hg_jens
      rw [inner_sub_right, inner_smul_right, inner_sum] at hle
      have heq : ∑ n ∈ range N, ⟪ν, ρ n • g (x n)⟫_ℝ = ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ :=
        Finset.sum_congr rfl fun n _ ↦ inner_smul_right _ _ _
      rw [heq] at hle
      linarith
    have havg : S⁻¹ * ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) =
        (S⁻¹ * ∑ n ∈ range N, ρ n * f (x n)) - f xStar +
          S⁻¹ * ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by
      have hsplit : ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) =
          (∑ n ∈ range N, ρ n * f (x n)) - (∑ n ∈ range N, ρ n) * f xStar +
            ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
      rw [hsplit]
      change S⁻¹ * (∑ n ∈ range N, ρ n * f (x n) - S * f xStar +
          ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ) = _
      rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
    calc f xBar - f xStar + ⟪ν, g xBar⟫_ℝ
        ≤ (S⁻¹ * ∑ n ∈ range N, ρ n * f (x n)) - f xStar +
            S⁻¹ * ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by linarith
      _ = S⁻¹ * ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) := havg.symm
      _ ≤ S⁻¹ * ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS_pos.le)
      _ = ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) / S := by ring
  have hobj_low : -(‖μStar‖ * (C_dual / S)) ≤ f xBar - f xStar := by
    let p := metricProjection K (g xBar)
    have hm := moreau_cone_decomposition hK (g xBar)
    have hμp : ⟪μStar, p⟫_ℝ ≤ 0 := hμStar p hm.1
    have hcs : ⟪μStar, g xBar - p⟫_ℝ ≤ ‖μStar‖ * Metric.infDist (g xBar) K := by
      have h1 : ⟪μStar, g xBar - p⟫_ℝ ≤ ‖μStar‖ * ‖g xBar - p‖ :=
        real_inner_le_norm μStar (g xBar - p)
      rwa [infDist_cone_eq_norm_polar_proj hK (g xBar), hm.2.2.2.1]
    have hsplit : ⟪μStar, g xBar⟫_ℝ = ⟪μStar, p⟫_ℝ + ⟪μStar, g xBar - p⟫_ℝ := by
      rw [← inner_add_right, show p + (g xBar - p) = g xBar by abel]
    have hmul : ‖μStar‖ * Metric.infDist (g xBar) K ≤ ‖μStar‖ * (C_dual / S) :=
      mul_le_mul_of_nonneg_left hfeas_norm (norm_nonneg _)
    have hmx : f xStar ≤ f xBar + ⟪μStar, g xBar⟫_ℝ := hmin xBar hxBar_mem
    linarith
  have hobj_up : f xBar - f xStar ≤ ((1 / 2 : ℝ) * ‖μ 0‖ ^ 2 + E) / S := by
    simpa using hsad_gap 0 (isClosedConvexCone_polar_cone K).zero_mem
  exact ⟨hxBar_mem, hfeas_norm, hsad_gap, hobj_low, hobj_up⟩

omit [CompleteSpace X] in
/-- **Primal weak subsequential optimality** for variable-penalty inexact conic ALM on arbitrary
real Hilbert spaces: if `s` is closed convex, `f` is weakly sequentially lower semicontinuous on
`s`, and `g` is weakly sequentially continuous with `g (x (φ k)) ⇀ g xLim`, then any weak cluster
point `xLim` of `(x n)` is feasible (`g xLim ∈ K`), optimal (`f xLim = f xStar`), and forms a
saddle point with the weak dual limit `μLim` (without strong convexity or uniqueness). -/
@[convergence (problem := convexOptimization) (algorithm := augmentedLagrangian)
  (mode := subsequential), folklore]
theorem conicALM_primal_weak_cluster_optimal {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} {ρMin : ℝ} (hρMin : 0 < ρMin) (hρ : ∀ n, ρMin ≤ ρ n)
    (hδ0 : ∀ n, 0 ≤ δ n) (hδsum : Summable (fun n ↦ ρ n * δ n))
    {f : X → ℝ} {g : X → Y} {s : Set X}
    (hs_closed : IsClosed s) (hs_conv : Convex ℝ s)
    {x : ℕ → X} {μ : ℕ → Y}
    (hstep : ∀ n, IsInexactConicALMStep (ρ n) (δ n) K f g s (μ n) (x n) (μ (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : X}
    (hxLim : Tendsto (fun k ↦ toWeakSpace ℝ X (x (φ k))) atTop (𝓝 (toWeakSpace ℝ X xLim)))
    (hgLim : Tendsto (fun k ↦ toWeakSpace ℝ Y (g (x (φ k)))) atTop (𝓝 (toWeakSpace ℝ Y (g xLim))))
    (hflsc : ∀ l : ℝ, (∀ᶠ k in atTop, f (x (φ k)) ≤ l) → f xLim ≤ l) :
    xLim ∈ s ∧ g xLim ∈ K ∧ f xLim = f xStar ∧
      ∀ μLim ∈ polarCone K,
        IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μLim →
        IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xLim μLim := by
  have hxLim_mem : xLim ∈ s :=
    hs_conv.mem_of_tendsto_toWeakSpace hs_closed
      (Eventually.of_forall fun k ↦ (hstep (φ k)).1) hxLim
  have hres := conicALM_residuals_summable hK hρMin hρ hδ0 hδsum hstep hxStar hμStar hsad
  have hf_tend := conicALM_objective_tendsto hK hρMin hρ hδ0 hδsum hstep hxStar hμStar hsad
  have hgLim_K : g xLim ∈ K := by
    rw [← polarCone_polar_cone_eq hK]
    intro ν hν
    have hinner_tend : Tendsto (fun k ↦ ⟪g (x (φ k)), ν⟫_ℝ) atTop (𝓝 ⟪g xLim, ν⟫_ℝ) :=
      tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hgLim ν
    have hup (k : ℕ) : ⟪g (x (φ k)), ν⟫_ℝ ≤ ‖ν‖ * Metric.infDist (g (x (φ k))) K := by
      let p := metricProjection K (g (x (φ k)))
      have hm := moreau_cone_decomposition hK (g (x (φ k)))
      have hp : ⟪p, ν⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hν p hm.1
      have hcs : ⟪g (x (φ k)) - p, ν⟫_ℝ ≤ ‖ν‖ * Metric.infDist (g (x (φ k))) K := by
        rw [infDist_cone_eq_norm_polar_proj hK (g (x (φ k))), hm.2.2.2.1, mul_comm]
        exact real_inner_le_norm (g (x (φ k)) - p) ν
      have hsplit : ⟪g (x (φ k)), ν⟫_ℝ = ⟪p, ν⟫_ℝ + ⟪g (x (φ k)) - p, ν⟫_ℝ := by
        rw [← inner_add_left, show p + (g (x (φ k)) - p) = g (x (φ k)) by abel]
      linarith
    have hr_tend : Tendsto (fun k ↦ ‖ν‖ * Metric.infDist (g (x (φ k))) K) atTop (𝓝 0) := by
      simpa using (hres.2.2.1.comp hφ.tendsto_atTop).const_mul ‖ν‖
    exact le_of_tendsto_of_tendsto' hinner_tend hr_tend hup
  have hf_le : f xLim ≤ f xStar := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (f xLim - f xStar) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hev : ∀ᶠ k in atTop, f (x (φ k)) ≤ f xStar + ε :=
      (hf_tend.comp hφ.tendsto_atTop).eventually (Iic_mem_nhds (by linarith))
    have hflsc' : f xLim ≤ f xStar + ε := hflsc (f xStar + ε) hev
    have hε_def : ε = (f xLim - f xStar) / 2 := rfl
    linarith
  have hmin_star := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad |>.2.2
  have hf_ge : f xStar ≤ f xLim := by
    linarith [hmin_star xLim hxLim_mem, hμStar (g xLim) hgLim_K]
  have hf_eq : f xLim = f xStar := le_antisymm hf_le hf_ge
  refine ⟨hxLim_mem, hgLim_K, hf_eq, fun μLim hμLim hsadLim ↦ ?_⟩
  obtain ⟨_, _, hminLim⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμLim).mp hsadLim
  refine (isSaddlePointOn_conic_lagrangian_iff hK f g s hxLim_mem hμLim).mpr
    ⟨hgLim_K, le_antisymm (hμLim _ hgLim_K) (by linarith [hminLim xLim hxLim_mem, hf_eq]),
      fun u hu ↦ by linarith [hminLim u hu, hf_eq]⟩

omit [CompleteSpace X] in
/-- **Direct value-inexact conic ALM ergodic and quasi-Fejér bounds** (no subgradient condition
or minimax assumption required).
If `x n ∈ s` satisfies `conicAugmentedLagrangian (ρ n) K f g (x n) (μ n) ≤
conicAugmentedLagrangian (ρ n) K f g xStar (μ n) + δ n` and
`μ (n + 1) = metricProjection (polarCone K) (μ n + ρ n • g (x n))`, then:
1. Quasi-Fejér monotonicity: `‖μ (n + 1) - μStar‖ ^ 2 ≤ ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n`.
2. `O(1 / ∑ ρ_n)` ergodic feasibility residual, saddle gap, and two-sided objective bounds.
This differs from [rockafellar1976] Section 4 by using pure function-value tolerances and
variable penalties. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := augmentedLagrangian) (mode := ergodic),
  cite rockafellar1976 "Section 4, value-inexact conic ALM bounds" (relation := adapted)]
theorem conicALM_value_inexact_ergodic_rates {K : Set Y} (hK : IsClosedConvexCone K)
    {ρ δ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hδ0 : ∀ n, 0 ≤ δ n)
    {f : X → ℝ} {g : X → Y} {s : Set X}
    (hf : ConvexOn ℝ s f) (hg : IsConeConvex K g s)
    {x : ℕ → X} {μ : ℕ → Y}
    {xStar : X} (hxStar : xStar ∈ s) {μStar : Y} (hμStar : μStar ∈ polarCone K)
    (hsad : IsSaddlePointOn s (polarCone K) (conicLagrangian f g) xStar μStar)
    (hx_mem : ∀ n, x n ∈ s)
    (hval : ∀ n, conicAugmentedLagrangian (ρ n) K f g (x n) (μ n) ≤
      conicAugmentedLagrangian (ρ n) K f g xStar (μ n) + δ n)
    (hμ_upd : ∀ n, μ (n + 1) = metricProjection (polarCone K) (μ n + ρ n • g (x n))) :
    (∀ n, ‖μ (n + 1) - μStar‖ ^ 2 ≤ ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n) ∧
      ∀ {N : ℕ}, 1 ≤ N →
        let S : ℝ := ∑ n ∈ range N, ρ n
        let E : ℝ := ∑ n ∈ range N, ρ n * δ n
        let xBar : X := S⁻¹ • ∑ n ∈ range N, ρ n • x n
        let C_dual : ℝ := 2 * ‖μ 0 - μStar‖ + Real.sqrt (2 * E)
        xBar ∈ s ∧
          Metric.infDist (g xBar) K ≤ C_dual / S ∧
          (∀ ν ∈ polarCone K,
            f xBar - f xStar + ⟪ν, g xBar⟫_ℝ ≤ ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) / S) := by
  obtain ⟨hfeas, _, hmin⟩ := (isSaddlePointOn_conic_lagrangian_iff hK f g s hxStar hμStar).mp hsad
  have hone (n : ℕ) {ν : Y} (hν : ν ∈ polarCone K) :
      f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ + (2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2 ≤
        (2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2 + δ n := by
    have hgap := conicAugmentedLagrangian_max_dual_gap hK (hρ n) f g (x n) (μ n) hν
    rw [← hμ_upd n] at hgap
    have hstar := conicAugmentedLagrangian_le_of_mem_cone hK (hρ n) f g hfeas (μ n)
    have hvn := hval n
    dsimp [conicLagrangian] at hgap
    rw [norm_sub_rev ν (μ (n + 1)), norm_sub_rev ν (μ n)] at hgap
    linarith
  have hqf (n : ℕ) : ‖μ (n + 1) - μStar‖ ^ 2 ≤ ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n := by
    have h1 := hone n hμStar
    have hlow : 0 ≤ f (x n) - f xStar + ⟪μStar, g (x n)⟫_ℝ := by linarith [hmin (x n) (hx_mem n)]
    have hmul := mul_le_mul_of_nonneg_left (show (2 * ρ n)⁻¹ * ‖μ (n + 1) - μStar‖ ^ 2 ≤
        (2 * ρ n)⁻¹ * ‖μ n - μStar‖ ^ 2 + δ n by linarith) (by linarith [hρ n] : 0 ≤ 2 * ρ n)
    have h2ρ : 2 * ρ n ≠ 0 := by linarith [hρ n]
    have hlhs : (2 * ρ n) * ((2 * ρ n)⁻¹ * ‖μ (n + 1) - μStar‖ ^ 2) = ‖μ (n + 1) - μStar‖ ^ 2 := by
      field_simp [h2ρ, (hρ n).ne']
    have hrhs : (2 * ρ n) * ((2 * ρ n)⁻¹ * ‖μ n - μStar‖ ^ 2 + δ n) =
        ‖μ n - μStar‖ ^ 2 + 2 * ρ n * δ n := by field_simp [h2ρ, (hρ n).ne']
    linarith
  refine ⟨hqf, fun {N} hN ↦ ?_⟩
  intro S E xBar C_dual
  have hS_pos : 0 < S := Finset.sum_pos (fun n _ ↦ hρ n) (Finset.nonempty_range_iff.mpr (by omega))
  let w : ℕ → ℝ := fun n ↦ S⁻¹ * ρ n
  have hw0 : ∀ n ∈ range N, 0 ≤ w n := fun n _ ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hρ n).le
  have hw1 : ∑ n ∈ range N, w n = 1 := by
    dsimp [w]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
  have hxBar_mem : xBar ∈ s := by
    dsimp [xBar]; rw [Finset.smul_sum]
    simpa only [w, smul_smul] using hf.1.sum_mem hw0 hw1 (fun n _ ↦ hx_mem n)
  have hf_jens : f xBar ≤ S⁻¹ * ∑ n ∈ range N, ρ n * f (x n) := by
    have h := hf.map_sum_le hw0 hw1 (fun n _ ↦ hx_mem n)
    have hL : ∑ n ∈ range N, w n • x n = xBar := by
      dsimp [xBar, w]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]
    have hR : ∑ n ∈ range N, w n • f (x n) = S⁻¹ * ∑ n ∈ range N, ρ n * f (x n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        change S⁻¹ * ρ n * f (x n) = S⁻¹ * (ρ n * f (x n)); ring
    rwa [hL, hR] at h
  have hg_jens : g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n) ∈ K := by
    have h := hg.map_sum_sub_mem hK hf.1 (range N) hw0 hw1 (fun n _ ↦ hx_mem n)
    have hL : ∑ n ∈ range N, w n • x n = xBar := by
      dsimp [xBar, w]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]
    have hR : ∑ n ∈ range N, w n • g (x n) = S⁻¹ • ∑ n ∈ range N, ρ n • g (x n) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [w]; rw [smul_smul]
    rwa [hL, hR] at h
  have hsum_cone_decomp :
      ∃ kSum ∈ K, ∑ n ∈ range N, ρ n • g (x n) = kSum + (μ N - μ 0) := by
    let p_n (n : ℕ) : Y := metricProjection K (μ n + ρ n • g (x n))
    refine ⟨∑ n ∈ range N, p_n n, ?_, ?_⟩
    · have hmem (n : ℕ) : p_n n ∈ K := (moreau_cone_decomposition hK _).1
      clear * - hK hmem
      induction N with
      | zero => simpa using hK.zero_mem
      | succ k ih => rw [Finset.sum_range_succ]; exact hK.add_mem ih (hmem k)
    · have hterm (n : ℕ) : ρ n • g (x n) = p_n n + (μ (n + 1) - μ n) := by
        have hm := moreau_cone_decomposition hK (μ n + ρ n • g (x n))
        have hq : μ (n + 1) = (μ n + ρ n • g (x n)) - p_n n := by
          rw [hμ_upd n]; exact hm.2.2.2.1
        rw [hq]; abel
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_add_distrib, Finset.sum_range_sub μ N]
  obtain ⟨kSum, hkSum, hdecomp⟩ := hsum_cone_decomp
  have hμN_bd : ‖μ N - μStar‖ ≤ ‖μ 0 - μStar‖ + Real.sqrt (2 * E) := by
    have htele : ‖μ N - μStar‖ ^ 2 ≤ ‖μ 0 - μStar‖ ^ 2 + 2 * E := by
      have hsum_le : ∑ n ∈ range N, (‖μ (n + 1) - μStar‖ ^ 2 - ‖μ n - μStar‖ ^ 2) ≤ 2 * E := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ ↦ by linarith [hqf n]
      rw [Finset.sum_range_sub (fun n ↦ ‖μ n - μStar‖ ^ 2) N] at hsum_le
      linarith
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun n _ ↦ mul_nonneg (hρ n).le (hδ0 n)
    have hsq : ‖μ N - μStar‖ ^ 2 ≤ (‖μ 0 - μStar‖ + Real.sqrt (2 * E)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by positivity : 0 ≤ 2 * E)]
      nlinarith [mul_nonneg (norm_nonneg (μ 0 - μStar)) (Real.sqrt_nonneg (2 * E))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hfeas_norm : Metric.infDist (g xBar) K ≤ C_dual / S := by
    have hk_tot : (g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)) + S⁻¹ • kSum ∈ K :=
      hK.add_mem hg_jens (hK.smul_mem (inv_nonneg.mpr hS_pos.le) hkSum)
    have hdiff_eq : g xBar - ((g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)) + S⁻¹ • kSum) =
        S⁻¹ • (μ N - μ 0) := by
      rw [hdecomp, smul_add]; abel
    have hμ_diff : ‖μ N - μ 0‖ ≤ C_dual := by
      calc ‖μ N - μ 0‖ = ‖(μ N - μStar) - (μ 0 - μStar)‖ := by abel_nf
        _ ≤ ‖μ N - μStar‖ + ‖μ 0 - μStar‖ := norm_sub_le _ _
        _ ≤ C_dual := by dsimp [C_dual]; linarith
    calc Metric.infDist (g xBar) K
        ≤ dist (g xBar) ((g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)) + S⁻¹ • kSum) :=
          Metric.infDist_le_dist_of_mem hk_tot
      _ = S⁻¹ * ‖μ N - μ 0‖ := by
          rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
      _ ≤ S⁻¹ * C_dual := mul_le_mul_of_nonneg_left hμ_diff (inv_nonneg.mpr hS_pos.le)
      _ = C_dual / S := by rw [div_eq_inv_mul]
  refine ⟨hxBar_mem, hfeas_norm, fun ν hν ↦ ?_⟩
  have hsum_le : ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) ≤
      (1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E := by
    have hterm (n : ℕ) : ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) ≤
        ((1 / 2 : ℝ) * ‖μ n - ν‖ ^ 2 - (1 / 2 : ℝ) * ‖μ (n + 1) - ν‖ ^ 2) + ρ n * δ n := by
      have hmul := mul_le_mul_of_nonneg_left (hone n hν) (hρ n).le
      have h2ρ : ρ n * (2 * ρ n)⁻¹ = 1 / 2 := by field_simp [(hρ n).ne']
      linarith [show ρ n * ((2 * ρ n)⁻¹ * ‖μ (n + 1) - ν‖ ^ 2) =
          (1 / 2 : ℝ) * ‖μ (n + 1) - ν‖ ^ 2 by rw [← mul_assoc, h2ρ],
        show ρ n * ((2 * ρ n)⁻¹ * ‖μ n - ν‖ ^ 2) =
          (1 / 2 : ℝ) * ‖μ n - ν‖ ^ 2 by rw [← mul_assoc, h2ρ]]
    have hs := Finset.sum_le_sum fun n (_ : n ∈ range N) ↦ hterm n
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun n ↦ (1 / 2 : ℝ) * ‖μ n - ν‖ ^ 2) N]
      at hs
    linarith [sq_nonneg ‖μ N - ν‖]
  have hg_ip : ⟪ν, g xBar⟫_ℝ ≤ S⁻¹ * ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by
    have hle : ⟪ν, g xBar - S⁻¹ • ∑ n ∈ range N, ρ n • g (x n)⟫_ℝ ≤ 0 := hν _ hg_jens
    rw [inner_sub_right, inner_smul_right, inner_sum] at hle
    have heq : ∑ n ∈ range N, ⟪ν, ρ n • g (x n)⟫_ℝ = ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ :=
      Finset.sum_congr rfl fun n _ ↦ inner_smul_right _ _ _
    rw [heq] at hle
    linarith
  have havg : S⁻¹ * ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) =
      (S⁻¹ * ∑ n ∈ range N, ρ n * f (x n)) - f xStar +
        S⁻¹ * ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by
    have hsplit : ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) =
        (∑ n ∈ range N, ρ n * f (x n)) - (∑ n ∈ range N, ρ n) * f xStar +
          ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
    rw [hsplit]
    change S⁻¹ * (∑ n ∈ range N, ρ n * f (x n) - S * f xStar +
        ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ) = _
    rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  calc f xBar - f xStar + ⟪ν, g xBar⟫_ℝ
      ≤ (S⁻¹ * ∑ n ∈ range N, ρ n * f (x n)) - f xStar +
          S⁻¹ * ∑ n ∈ range N, ρ n * ⟪ν, g (x n)⟫_ℝ := by linarith
    _ = S⁻¹ * ∑ n ∈ range N, ρ n * (f (x n) - f xStar + ⟪ν, g (x n)⟫_ℝ) := havg.symm
    _ ≤ S⁻¹ * ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS_pos.le)
    _ = ((1 / 2 : ℝ) * ‖μ 0 - ν‖ ^ 2 + E) / S := by ring

end ConicAugmentedLagrangian

end OptimizationDynamics
