/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Stochastic.MultidimControlledSDE
import OptimizationDynamics.OptimalControl.Stochastic.MultidimLocallyLipschitzGlobal
import OptimizationDynamics.OptimalControl.Stochastic.MultidimJumpDiffusion
import OptimizationDynamics.OptimalControl.Stochastic.WeakStrongMultidim
import OptimizationDynamics.OptimalControl.Stochastic.NonlinearExistence

/-! # Verification tests for Section 16.04–16.06

Concrete instantiations covering:
* `16.04`: radial retraction `2`-Lipschitzness and norm bounds in `MultiState 2`, `firstExitTime`
  horizon bound, and `jumpStepProcess_zero`.
* `16.05`: compact Young-measure helper attainment on `Bool` (nonconvex `if b then 1 else 0`).
* `16.06`: exponential discount measure total mass `expTimeMeasure_univ` (`ρ = 2 ↦ 1/2`), and
  nonlinear non-quadratic convex coercive l.s.c. attainment on `ℝ` (`u⁴ + u² + (1 + u)²` on
  `[-2, 2]`).
* `#print axioms` on all 11 `@[main_result]` declarations.
-/

open MeasureTheory ProbabilityTheory OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal BoundedContinuousFunction

namespace OptimizationDynamicsTest.Section16SDEExistenceChecked

/-- Concrete `16.04` test: `radialRetract` fixes interior points and projects exterior points. -/
example :
    radialRetract (d := 2) 1 0 = 0 ∧
    ‖radialRetract (d := 2) 1 (WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 : ℝ)))‖ ≤ 1 :=
  ⟨radialRetract_eq_self (by simp), norm_radialRetract_le_radius 1 _⟩

/-- Concrete `16.04` test: `firstExitTime` is bounded above by the horizon `T`. -/
example {Ω : Type*} (T R : ℝ≥0) (X : ℝ≥0 → Ω → MultiState 2) (ω : Ω) :
    firstExitTime T R X ω ≤ T :=
  firstExitTime_le_T T R X ω

/-- Concrete `16.04` test: `jumpStepProcess` vanishes identically at time `0`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {rate : ℝ≥0} (D : CompensatedPoissonDriver ℱ μ rate)
    (t : Fin 3 → ℝ≥0) (γ : Fin 2 → Ω → MultiState 2) (ω : Ω) :
    jumpStepProcess D t γ 0 ω = 0 :=
  jumpStepProcess_zero D t γ ω

/-- Concrete `16.05` helper test: optimal relaxed Young measure on compact `Bool` for a nonconvex
cost function. -/
example :
    let f : Bool →ᵇ ℝ := ⟨⟨fun b ↦ if b then (1 : ℝ) else 0, continuous_of_discreteTopology⟩,
      ⟨1, fun x y ↦ by cases x <;> cases y <;> norm_num⟩⟩
    ∃ νStar : ProbabilityMeasure Bool,
      ∀ ν : ProbabilityMeasure Bool,
        ∫ u, f u ∂(νStar : Measure Bool) ≤ ∫ u, f u ∂(ν : Measure Bool) :=
  isMinOn_integral_bcf_probabilityMeasure_compact _

/-- Concrete `16.06` test: exponential discount time measure has exact mass `1 / ρ`. -/
example : expTimeMeasure 2 Set.univ = ENNReal.ofReal (1 / 2) :=
  expTimeMeasure_univ (by norm_num)

/-- Concrete `16.06` test: genuine non-quadratic nonlinear convex coercive l.s.c. attainment
`J(u) = u⁴ + u² + (1 + u)²` on `K = [-2, 2] ⊆ ℝ`. -/
example :
    ∃ uStar ∈ Set.Icc (-2 : ℝ) 2, ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      (uStar ^ 4 + uStar ^ 2) + (1 + uStar) ^ 2 ≤ (u ^ 4 + u ^ 2) + (1 + u) ^ 2 := by
  let J (u : ℝ) : ℝ := (u ^ 4 + u ^ 2) + (1 + u) ^ 2
  have hJ_cont : Continuous J := by fun_prop
  have hJ_conv : ConvexOn ℝ (Set.Icc (-2 : ℝ) 2) J := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h4 : (a * x + b * y) ^ 4 ≤ a * x ^ 4 + b * y ^ 4 :=
      ((by decide : Even 4).convexOn_pow).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h2 : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
    have h1 : (1 + (a * x + b * y)) ^ 2 ≤ a * (1 + x) ^ 2 + b * (1 + y) ^ 2 := by
      have : 1 + (a * x + b * y) = a * (1 + x) + b * (1 + y) := by linarith
      rw [this]; nlinarith [sq_nonneg ((1 + x) - (1 + y)), mul_nonneg ha hb]
    dsimp only [J, smul_eq_mul]
    linarith
  have hJ_lsc : ∀ c : ℝ, IsClosed {u ∈ Set.Icc (-2 : ℝ) 2 | J u ≤ c} := fun c ↦
    isClosed_Icc.inter (isClosed_le hJ_cont continuous_const)
  have hJ_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ Set.Icc (-2 : ℝ) 2, J u ≤ M → ‖u‖ ≤ R := fun _ ↦
    ⟨2, fun u hu _ ↦ by rw [Real.norm_eq_abs, abs_le]; exact hu⟩
  exact exists_optimal_nonlinear_control_hilbert ⟨0, by norm_num⟩ hJ_conv hJ_lsc hJ_coercive

/-! ### Axiom checks for all 11 `@[main_result]` declarations -/

#print axioms exists_unique_truncated_locally_lipschitz_multi_sde
#print axioms truncated_multi_sde_uniform_l2_bound
#print axioms controlled_multi_sde_control_stability
#print axioms truncated_multi_sde_stopped_eq
#print axioms exists_global_locally_lipschitz_multi_sde
#print axioms controlled_jump_diffusion_l2_bound
#print axioms existsUnique_controlled_jump_diffusion_sde
#print axioms multi_weak_value_le_strong_value
#print axioms exists_optimal_nonlinear_control_hilbert
#print axioms exists_optimal_nonlinear_sde_bolza_control
#print axioms exists_optimal_discounted_infinite_horizon_control

end OptimizationDynamicsTest.Section16SDEExistenceChecked
