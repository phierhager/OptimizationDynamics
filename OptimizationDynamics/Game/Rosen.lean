/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import OptimizationDynamics.VI.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add
import OptimizationDynamics.Meta.Provenance

/-!
# Rosen's weighted game operator and uniqueness

In the loss convention, diagonal strict concavity of utilities is strict
monotonicity of the gradient of the positively rescaled losses. Scaling a
player's loss by a positive constant preserves all unilateral comparisons.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

variable {ι : Type*} {E : ι → Type*} (G : Game ι E)

/-- Rescale each player's loss by its own weight. -/
def scaleLoss (r : ι → ℝ) : Game ι E where
  strategies := G.strategies
  loss i x := r i * G.loss i x

variable [DecidableEq ι]

/-- Positive player-wise weights preserve the Nash equilibrium predicate. -/
theorem isNashEquilibrium_scaleLoss_iff (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {x : ∀ i, E i} : (G.scaleLoss r).IsNashEquilibrium x ↔ G.IsNashEquilibrium x := by
  refine ⟨fun h ↦ ⟨h.1, fun i y hy ↦ ?_⟩, fun h ↦ ⟨h.1, fun i y hy ↦ ?_⟩⟩
  · exact (mul_le_mul_iff_right₀ (hr i)).mp (h.2 i y hy)
  · exact (mul_le_mul_iff_right₀ (hr i)).mpr (h.2 i y hy)

variable [Fintype ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Rosen's weighted diagonal strict concavity condition, expressed with loss gradients. -/
def IsDiagonallyStrictlyConcave (r : ι → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ G.profiles → ∀ ⦃y⦄, y ∈ G.profiles → x ≠ y →
    0 < ∑ i, r i * (G.individualGradient i x - G.individualGradient i y) (x i - y i)

/-- The operator of the rescaled game is the weighted pseudo-gradient. -/
theorem operator_scaleLoss_apply (r : ι → ℝ) (x v : ∀ i, E i)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i)) :
    (G.scaleLoss r).operator x v = ∑ i, r i * G.individualGradient i x (v i) := by
  rw [operator_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [individualGradient, scaleLoss]
  have hd := fderiv_const_smul (hdiff i) (r i)
  change fderiv ℝ (fun z ↦ r i * G.loss i (deviate x i z)) (x i) = _ at hd
  rw [hd, smul_apply, smul_eq_mul]

/-- Rosen's condition is exactly strict monotonicity of the positively weighted loss operator.
    The sign follows from the utility-maximizing convention of [rosen1965]. -/
@[main_result, cite rosen1965 "Diagonal strict concavity and the weighted pseudo-gradient"
  (relation := exact)]
theorem rosenDSC_iff_strictMonotonicity (r : ι → ℝ)
    (hdiff : ∀ x ∈ G.profiles, ∀ i,
      DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i)) :
    G.IsDiagonallyStrictlyConcave r ↔ IsStrictlyMonotoneOn (G.scaleLoss r).operator G.profiles := by
  constructor <;> intro h x hx y hy hne
  · have hh := h hx hy hne
    simpa only [sub_apply, operator_scaleLoss_apply G r x _ (hdiff x hx),
      operator_scaleLoss_apply G r y _ (hdiff y hy), ← sum_sub_distrib, Pi.sub_apply, mul_sub]
      using hh
  · have hh := h hx hy hne
    simp only [sub_apply, operator_scaleLoss_apply G r x _ (hdiff x hx),
      operator_scaleLoss_apply G r y _ (hdiff y hy), ← sum_sub_distrib, Pi.sub_apply, mul_sub]
      at hh ⊢
    exact hh

/-- Rosen's diagonal strict concavity implies uniqueness of Nash equilibrium for differentiable
    losses and convex strategy sets. This is the uniqueness implication of [rosen1965]. -/
@[main_result, cite rosen1965 "Theorem 2, uniqueness" (relation := specializes)]
theorem nash_unique_of_diagonal_strict_concavity {G : Game ι E}
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : G.IsDiagonallyStrictlyConcave r)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hdiff : ∀ x ∈ G.profiles, ∀ i,
      DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i))
    {x y : ∀ i, E i} (hx : G.IsNashEquilibrium x) (hy : G.IsNashEquilibrium y) : x = y := by
  have hxw := (G.isNashEquilibrium_scaleLoss_iff r hr).mpr hx
  have hyw := (G.isNashEquilibrium_scaleLoss_iff r hr).mpr hy
  have hgrad (u : ∀ i, E i) (hu : u ∈ G.profiles) (i : ι) :
      DifferentiableAt ℝ (fun z ↦ (G.scaleLoss r).loss i (deviate u i z)) (u i) :=
    (hdiff u hu i).const_smul (r i)
  exact (hxw.isVISolution hconv (hgrad x hx.1)).eq_of_strictlyMonotone
    (hyw.isVISolution hconv (hgrad y hy.1))
    ((G.rosenDSC_iff_strictMonotonicity r hdiff).mp hR)

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.isDiagonallyStrictlyConcave_iff_isStrictlyMonotoneOn :=
  Game.rosenDSC_iff_strictMonotonicity

@[deprecated (since := "2026-12-13")]
alias Game.IsNashEquilibrium.eq_of_isDiagonallyStrictlyConcave :=
  Game.nash_unique_of_diagonal_strict_concavity

alias Game.rosen_uniqueNash := OptimizationDynamics.Game.nash_unique_of_diagonal_strict_concavity

end OptimizationDynamics
