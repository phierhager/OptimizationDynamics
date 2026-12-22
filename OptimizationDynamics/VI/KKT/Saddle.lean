/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.KKT.Basic
public import Mathlib.Order.SaddlePoint
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# KKT and Lagrangian saddle points

Convexity identifies the KKT system with the feasible Lagrangian saddle condition.
-/

@[expose] public section

open Set Filter Topology
open Finset hiding Ici mem_Ici

namespace OptimizationDynamics.VI

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

variable {s : Set E} {f : E → ℝ} {g : I → E → ℝ} {x : E} {μ : I → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem dualVI_iff_lagrangian_le :
    IsVISolution (fun _ ↦ coordinateFunctional (fun i ↦ -g i x)) (Ici 0) μ ↔
      0 ≤ μ ∧ ∀ ν : I → ℝ, 0 ≤ ν → inequalityLagrangian f g x ν ≤ inequalityLagrangian f g x μ := by
  unfold IsVISolution
  simp only [mem_Ici]
  refine and_congr_right (fun _ ↦ forall_congr' (fun ν ↦ imp_congr_right fun _ ↦ ?_))
  have he : coordinateFunctional (fun i ↦ -g i x) (ν - μ) =
      inequalityLagrangian f g x μ - inequalityLagrangian f g x ν := by
    simp only [inequalityLagrangian, coordinateFunctional_apply, Pi.sub_apply,
      add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [he, sub_nonneg]

private theorem lagrangian_convexOn (hf : ConvexOn ℝ s f) (hg : ∀ i, ConvexOn ℝ s (g i))
    (hμ : 0 ≤ μ) : ConvexOn ℝ s (fun y ↦ inequalityLagrangian f g y μ) := by
  refine ⟨hf.1, fun a ha b hb c d hc hd hcd ↦ ?_⟩
  have hh := hf.2 ha hb hc hd hcd
  have hsum := sum_le_sum (s := (univ : Finset I)) (fun i _ ↦
    mul_le_mul_of_nonneg_left ((hg i).2 ha hb hc hd hcd) (hμ i))
  simp only [smul_eq_mul] at hh hsum ⊢
  have ht (w : E) (e : ℝ) :
      ∑ i, μ i * (e * g i w) = e * ∑ i, μ i * g i w := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_add, sum_add_distrib, ht] at hsum
  dsimp only [inequalityLagrangian]
  linarith only [hh, hsum]

/-- On a convex base set, the differentiable convex KKT system is equivalent
to the feasible Lagrangian saddle condition in [rockafellar1970b]. -/
@[main_result, cite rockafellar1970b "Section 28, Kuhn–Tucker conditions and saddle-points"
  (relation := specializes)]
theorem _root_.OptimizationDynamics.kkt_iff_lagrangianSaddlePoint
    (hf : ConvexOn ℝ s f) (hg : ∀ i, ConvexOn ℝ s (g i))
    (hd : DifferentiableAt ℝ (fun y ↦ inequalityLagrangian f g y μ) x) :
    IsInequalityKKT s f g x μ ↔
      x ∈ s ∧ 0 ≤ μ ∧ IsSaddlePointOn s (Ici 0) (inequalityLagrangian f g) x μ := by
  constructor
  · rintro ⟨hpr, hdu⟩
    have ⟨hμ, hdmax⟩ := (dualVI_iff_lagrangian_le (f := f)).mp
      (isVISolution_neg_constraint_iff_complementarity.mpr hdu)
    have hmin := ((lagrangian_convexOn hf hg hμ).isMinOn_iff_fderiv_apply_sub_nonneg
      hpr.1 hd.hasFDerivAt).mpr (fun y hy ↦ hpr.2 hy)
    exact ⟨hpr.1, hμ, fun y hy ν hν ↦ (hdmax ν hν).trans (hmin hy)⟩
  · rintro ⟨hx, hμ, hsa⟩
    have hmin : IsMinOn (fun y ↦ inequalityLagrangian f g y μ) s x :=
      fun y hy ↦ hsa y hy μ hμ
    have hpr : IsVISolution (fderiv ℝ (fun y ↦ inequalityLagrangian f g y μ)) s x :=
      ⟨hx, fun _ hy ↦ hmin.fderiv_apply_sub_nonneg hf.1 hx hy hd.hasFDerivAt⟩
    exact ⟨hpr, isVISolution_neg_constraint_iff_complementarity.mp
      ((dualVI_iff_lagrangian_le (f := f)).mpr ⟨hμ, fun ν hν ↦ hsa x hx ν hν⟩)⟩

/-- A convex differentiable KKT point gives a global minimizer over the
inequality-feasible set, by its Lagrangian saddle condition [rockafellar1970b]. -/
@[main_result, cite rockafellar1970b "Section 28, sufficiency of the Kuhn–Tucker conditions"
  (relation := specializes)]
theorem IsInequalityKKT.isMinOn (hk : IsInequalityKKT s f g x μ)
    (hf : ConvexOn ℝ s f) (hg : ∀ i, ConvexOn ℝ s (g i))
    (hd : DifferentiableAt ℝ (fun y ↦ inequalityLagrangian f g y μ) x) :
    IsMinOn f {y ∈ s | ∀ i, g i y ≤ 0} x := by
  rintro y ⟨hy, hgy⟩
  have ⟨_, hμ, hsa⟩ := (kkt_iff_lagrangianSaddlePoint hf hg hd).mp hk
  have hs : f x ≤ f y + ∑ i, μ i * g i y := by
    have hh := hsa y hy 0 (show (0 : I → ℝ) ≤ 0 from le_rfl)
    simpa only [inequalityLagrangian, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] using hh
  exact hs.trans (add_le_of_nonpos_right
    (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)))

end OptimizationDynamics.VI

namespace OptimizationDynamics


namespace IsInequalityKKT
export VI.IsInequalityKKT (isMinOn)
end IsInequalityKKT

@[deprecated (since := "2026-12-13")]
alias VI.isInequalityKKT_iff_isSaddlePointOn := kkt_iff_lagrangianSaddlePoint

@[deprecated (since := "2026-12-13")]
alias isInequalityKKT_iff_isSaddlePointOn := kkt_iff_lagrangianSaddlePoint

end OptimizationDynamics
