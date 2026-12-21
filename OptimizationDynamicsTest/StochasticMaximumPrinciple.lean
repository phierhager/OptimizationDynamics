/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.MaximumPrinciple
import OptimizationDynamics.OptimalControl.Stochastic.NecessaryMaximumPrinciple
import Mathlib.Tactic.NormNum

/-! # Regression tests for the stochastic maximum principle and adjoint BSDEs (`16.14`, `16.17`) -/

open MeasureTheory ProbabilityTheory Set OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic
open scoped NNReal

namespace StochasticMaximumPrincipleRegression

-- 16.17: Concrete linear stochastic adjoint BSDE existence and uniqueness.
example (hmrt : HasMartingaleRepresentation 1) :
    let P : StochasticControlProblem (1 : ℝ≥0) (Icc (-1 : ℝ) 1) :=
      ⟨fun x u ↦ x + u, fun x _ ↦ x, fun x _ ↦ x, fun x ↦ x, 0⟩
    ∀ sys : StrongControlledSystem P,
      (∃ p q β p₀, IsStochasticAdjointSolution P (fun _ _ ↦ 1) (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) (fun _ ↦ 1) sys p q β p₀ ∧
        IsStronglyPredictable wienerFiltration p) ∧
      ∀ p₁ q₁ β₁ p₁₀ p₂ q₂ β₂ p₂₀,
        IsStochasticAdjointSolution P (fun _ _ ↦ 1) (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) (fun _ ↦ 1) sys p₁ q₁ β₁ p₁₀ →
        IsStochasticAdjointSolution P (fun _ _ ↦ 1) (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) (fun _ ↦ 1) sys p₂ q₂ β₂ p₂₀ →
        (∀ᵐ ω ∂wienerMeasure, p₁₀ ω = p₂₀ ω) ∧ q₁ = q₂ ∧ β₁ = β₂ ∧
          (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ (1 : ℝ≥0), p₁ t ω = p₂ t ω) := by
  intro P sys
  exact existsUnique_stochastic_adjoint hmrt (Cb_x := 1) (Cσ_x := 1) (Cℓ_x := (1 : ℝ))
    (Cg_x := (1 : ℝ)) (Cb := (1 : ℝ))
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)
    continuous_const continuous_const continuous_const continuous_const
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun x u ↦ by norm_num; linarith [abs_nonneg x, abs_nonneg u])
    (fun x ↦ by norm_num)
    (continuous_fst.add continuous_snd)
    (fun x u ↦ by simp only [P]; linarith [abs_add_le x u])
    sys

-- 16.14 / 16.17: Concrete LQ stochastic adjoint existence and optimality under `R = 1`.
example (hmrt : HasMartingaleRepresentation 1)
    (sys_opt : StrongControlledSystem
      (⟨fun x u ↦ 0 * x + 1 * u, fun x u ↦ 0 * x + 1 * u,
        fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2), 0⟩ : StochasticControlProblem 1 univ)) :
    ∃ p q β p₀,
      IsStochasticAdjointSolution
        (⟨fun x u ↦ 0 * x + 1 * u, fun x u ↦ 0 * x + 1 * u,
          fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2), 0⟩ : StochasticControlProblem 1 univ)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x _ ↦ (1 : ℝ) * x) (fun x ↦ (1 : ℝ) * x)
        sys_opt p q β p₀ ∧
      IsStronglyPredictable wienerFiltration p :=
  (lq_stochastic_adjoint_exists hmrt 0 1 0 1 1 1 1 0 sys_opt).1

example
    (sys_opt : StrongControlledSystem
      (⟨fun x u ↦ 0 * x + 1 * u, fun x u ↦ 0 * x + 1 * u,
        fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2), 0⟩ : StochasticControlProblem 1 univ))
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration 1}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution
      (⟨fun x u ↦ 0 * x + 1 * u, fun x u ↦ 0 * x + 1 * u,
        fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2), 0⟩ : StochasticControlProblem 1 univ)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x _ ↦ (1 : ℝ) * x) (fun x ↦ (1 : ℝ) * x)
      sys_opt p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p)
    (h_fb : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        (1 : ℝ) * p z.1 z.2 + (1 : ℝ) * q z + (1 : ℝ) * sys_opt.control.process z.1 z.2) =ᵐ[
      MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) 1 wienerFiltration] 0)
    (sys : StrongControlledSystem
      (⟨fun x u ↦ 0 * x + 1 * u, fun x u ↦ 0 * x + 1 * u,
        fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2), 0⟩ : StochasticControlProblem 1 univ)) :
    expectedHorizonCost wienerMeasure 1
        (fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2))
        (fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2)) sys_opt.state sys_opt.control.process ≤
      expectedHorizonCost wienerMeasure 1
        (fun x u ↦ 1 / 2 * ((1 : ℝ) * x ^ 2 + (1 : ℝ) * u ^ 2))
        (fun x ↦ 1 / 2 * ((1 : ℝ) * x ^ 2)) sys.state sys.control.process :=
  lq_stochastic_adjoint_optimality (T := (1 : ℝ≥0)) 0 1 0 1 1 1 1 0 sys_opt hadj hp_pred h_fb sys

-- 16.14: Necessary stochastic maximum principle instantiated on a convex box-constrained problem.
example :
    let P : StochasticControlProblem (1 : ℝ≥0) (Icc (-1 : ℝ) 1) :=
      ⟨fun _ u ↦ u, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, 0⟩
    ∀ (sys_opt : StrongControlledSystem P),
      (∀ sys : StrongControlledSystem P,
        expectedHorizonCost wienerMeasure 1 P.runningCost P.terminalCost
            sys_opt.state sys_opt.control.process ≤
          expectedHorizonCost wienerMeasure 1 P.runningCost P.terminalCost
            sys.state sys.control.process) →
      ∀ {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration 1}
        {p₀ : C(ℝ≥0, ℝ) → ℝ},
        IsStochasticAdjointSolution P (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
          sys_opt p q β p₀ →
        IsStronglyPredictable wienerFiltration p →
        ∀ᵐ z ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
            (μ := wienerMeasure) 1 wienerFiltration),
          ∀ v ∈ Icc (-1 : ℝ) 1,
            ((1 : ℝ) * p z.1 z.2 + 0 * q z + 0) * (v - sys_opt.control.process z.1 z.2) ≥ 0 := by
  intro P sys_opt hopt p q β p₀ hadj hp_pred
  have hb : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.drift)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q
    rw [zero_smul, one_smul, zero_add]
    exact hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
  have h0_fderiv : ∀ φ : ℝ → ℝ → ℝ, (∀ x u, φ x u = 0) →
      ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry φ)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro φ hφ q
    rw [zero_smul, zero_smul, zero_add]
    have h_eq : Function.uncurry φ = fun _ ↦ (0 : ℝ) := funext fun r ↦ hφ r.1 r.2
    rw [h_eq]
    exact hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) (0 : ℝ) q
  exact necessary_stochastic_maximum_principle_convex (convex_Icc (-1 : ℝ) 1)
    (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    hb (h0_fderiv P.diffusion fun _ _ ↦ rfl) (h0_fderiv P.runningCost fun _ _ ↦ rfl)
    (fun x ↦ hasDerivAt_const x (0 : ℝ))
    continuous_const continuous_const continuous_const continuous_const
    continuous_const continuous_const continuous_const
    (M := 1) (L := 0)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp)
    sys_opt hopt hadj hp_pred

#print axioms existsUnique_stochastic_adjoint
#print axioms sufficient_stochastic_maximum_principle
#print axioms lq_stochastic_adjoint_optimality
#print axioms necessary_stochastic_maximum_principle_convex

end StochasticMaximumPrincipleRegression
