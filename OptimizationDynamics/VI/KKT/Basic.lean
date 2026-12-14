/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.Complementarity
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Meta.Provenance

/-!
# Inequality KKT conditions

The Lagrangian stationarity and complementarity system is equivalent to a primal-dual VI.
-/

@[expose] public section

open Set Filter Topology
open Finset hiding Ici mem_Ici

namespace OptimizationDynamics.VI

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- The Lagrangian of an inequality-constrained problem, with constraints `g i x ≤ 0`. -/
def inequalityLagrangian (f : E → ℝ) (g : I → E → ℝ) (x : E) (μ : I → ℝ) : ℝ :=
  f x + ∑ i, μ i * g i x

/-- The primal derivative and the negative dual derivative of the inequality Lagrangian. -/
noncomputable def inequalityLagrangianOperator (f : E → ℝ) (g : I → E → ℝ)
    (p : E × (I → ℝ)) : StrongDual ℝ (E × (I → ℝ)) :=
  (fderiv ℝ (fun x ↦ inequalityLagrangian f g x p.2) p.1).comp (ContinuousLinearMap.fst ℝ E _) +
    (coordinateFunctional (fun i ↦ -g i p.1)).comp (ContinuousLinearMap.snd ℝ E _)

/-- The KKT system for differentiable inequalities on a base set. Primal
stationarity is expressed as a VI on the base set, allowing an active normal cone. -/
def IsInequalityKKT (s : Set E) (f : E → ℝ) (g : I → E → ℝ) (x : E) (μ : I → ℝ) : Prop :=
  IsVISolution (fderiv ℝ (fun y ↦ inequalityLagrangian f g y μ)) s x ∧
    0 ≤ μ ∧ (∀ i, g i x ≤ 0) ∧ ∀ i, μ i * g i x = 0

variable {s : Set E} {f : E → ℝ} {g : I → E → ℝ} {x : E} {μ : I → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Dual stationarity of the inequality Lagrangian is feasibility and complementary slackness. -/
theorem isVISolution_neg_constraint_iff_complementarity :
    IsVISolution (fun _ ↦ coordinateFunctional (fun i ↦ -g i x)) (Ici 0) μ ↔
      0 ≤ μ ∧ (∀ i, g i x ≤ 0) ∧ ∀ i, μ i * g i x = 0 := by
  rw [orthantVI_iff_complementarity (F := fun _ i ↦ -g i x)]
  simp [Pi.le_def, mul_neg]

/-- The KKT system is the primal-dual VI of the Lagrangian, as in
[facchinei2004]. The multiplier component is a complementarity problem. -/
@[main_result, cite facchinei2004 "KKT conditions and primal-dual variational inequalities"
  (relation := specializes)]
theorem _root_.OptimizationDynamics.kkt_iff_lagrangianVI :
    IsInequalityKKT s f g x μ ↔
      IsVISolution (inequalityLagrangianOperator f g) (s ×ˢ Ici 0) (x, μ) := by
  symm
  constructor
  · intro h
    have hu : IsVISolution (fun _ ↦ coordinateFunctional (fun i ↦ -g i x)) (Ici 0) μ :=
      ⟨h.1.2, fun ν hν ↦ by
        have hh := h.2 (show (x, ν) ∈ s ×ˢ Ici 0 from ⟨h.1.1, hν⟩)
        simpa [inequalityLagrangianOperator, Prod.sub_def] using hh⟩
    refine ⟨⟨h.1.1, fun y hy ↦ ?_⟩, isVISolution_neg_constraint_iff_complementarity.mp hu⟩
    have hh := h.2 (show (y, μ) ∈ s ×ˢ Ici 0 from ⟨hy, h.1.2⟩)
    simpa [inequalityLagrangianOperator, Prod.sub_def] using hh
  · rintro ⟨hpr, hdu⟩
    have hh := isVISolution_neg_constraint_iff_complementarity.mpr hdu
    refine ⟨⟨hpr.1, hh.1⟩, fun y hy ↦ ?_⟩
    simpa only [inequalityLagrangianOperator, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub] using
      add_nonneg (hpr.2 hy.1) (hh.2 hy.2)

/-- The Lagrangian VI characterizes KKT, with the VI on the left. -/
theorem isVISolution_inequalityLagrangianOperator_iff :
    IsVISolution (inequalityLagrangianOperator f g) (s ×ˢ Ici 0) (x, μ) ↔
      IsInequalityKKT s f g x μ :=
  OptimizationDynamics.kkt_iff_lagrangianVI.symm

end OptimizationDynamics.VI

namespace OptimizationDynamics

export VI (inequalityLagrangian inequalityLagrangianOperator IsInequalityKKT
  isVISolution_inequalityLagrangianOperator_iff)

end OptimizationDynamics
