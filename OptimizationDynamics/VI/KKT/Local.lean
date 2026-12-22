/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.KKT.Basic
import OptimizationDynamics.VI.VariationalNormals
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeConstraints

/-!
# Constructed local KKT multipliers under common active descent

Strict derivatives and a common active-constraint descent direction on a convex base set
turn the finite-family nonsmooth construction into the existing differentiable KKT and
Lagrangian VI interfaces. Objectives and constraints may be nonconvex; no global Slater
point or supplied multiplier is assumed. Empty constraint types are permitted.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace OptimizationDynamics.VI

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- A feasible constrained local minimum with strict derivatives and one common contingent
active descent direction has actual multipliers in the existing KKT system. Only the base
set is required to be convex. The constraint family may be empty. -/
@[main_result, folklore]
theorem exists_isInequalityKKT_of_isLocalMinOn_of_active_descent
    {s : Set E} {f : E → ℝ} {g : I → E → ℝ} {x : E}
    {f' : StrongDual ℝ E} {g' : I → StrongDual ℝ E}
    (hs : Convex ℝ s) (hx : x ∈ s) (hxg : ∀ i, g i x ≤ 0)
    (hf : HasStrictFDerivAt f f' x) (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) x)
    (hmin : IsLocalMinOn f (s ∩ {y : E | ∀ i, g i y ≤ 0}) x)
    (hCQ : (∃ i, g i x = 0) → ∃ d ∈ tangentConeAt ℝ≥0 s x,
      ∀ i, g i x = 0 → g' i d < 0) :
    ∃ μ : I → ℝ, IsInequalityKKT s f g x μ := by
  obtain ⟨ξ, hξ, ν, hν, μ, z, hz, hμ, hcomp, hstat⟩ :=
    VariationalAnalysis.exists_clarke_kkt_finset_of_isLocalMinOn Finset.univ hx
      (fun i _ ↦ hxg i) hf.isLocallyLipschitzAt (fun i _ ↦ (hg i).isLocallyLipschitzAt)
      (by simpa using hmin) (by
        intro hactive
        obtain ⟨d, hd, hdesc⟩ := hCQ (by simpa using hactive)
        refine ⟨d, ?_, fun i _ hi ↦ ?_⟩
        · rwa [VariationalAnalysis.distClarkeTangentCone_eq_posTangentConeAt_of_convex hs hx]
        · rw [(hg i).clarkeDirDeriv_eq]
          simpa only [← EReal.coe_zero, EReal.coe_lt_coe_iff] using hdesc i hi)
  have hξeq : ξ = f' := by
    rwa [hf.clarkeSubdiff_eq_singleton, mem_singleton_iff] at hξ
  have hzeq : z = g' := by
    funext i
    have hi := hz i (Finset.mem_univ i)
    rwa [(hg i).clarkeSubdiff_eq_singleton, mem_singleton_iff] at hi
  have hνnormal : ν ∈ normalCone s x := by
    rwa [← dualClarkeNormalCone_eq_normalCone hs hx]
  have hlag : HasFDerivAt (fun y ↦ inequalityLagrangian f g y μ)
      (f' + ∑ i, μ i • g' i) x := by
    exact hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ (hg i).hasFDerivAt.const_mul (μ i))
  have heq : f' + ∑ i, μ i • g' i = -ν := by
    have hstat' : f' + ν + ∑ i, μ i • g' i = 0 := by simpa [hξeq, hzeq] using hstat
    calc
      f' + ∑ i, μ i • g' i = (f' + ν + ∑ i, μ i • g' i) - ν := by abel
      _ = -ν := by rw [hstat']; simp
  refine ⟨μ, ?_, fun i ↦ hμ i (Finset.mem_univ i), hxg,
    fun i ↦ hcomp i (Finset.mem_univ i)⟩
  rw [isVISolution_iff_neg_mem_normalCone]
  refine ⟨hx, ?_⟩
  rw [hlag.fderiv, heq, neg_neg]
  exact hνnormal

end OptimizationDynamics.VI
