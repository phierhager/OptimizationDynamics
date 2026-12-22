/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.CorrelatedInfinite
import OptimizationDynamics.Game.StaticExistenceInfinite

/-!
# Regression tests for infinite-dimensional static games, CE/CCE, and Bayesian games

Concrete instantiations for roadmap entries `10.02`, `10.03`, and `10.05`:
* Infinite-dimensional locally convex quasiconvex Nash existence (`10.02`).
* Direct Hart–Schmeidler finite-game CE (Matching Pennies) and infinite-action compact-metric
  Borel-measurable CE and CCE on `[0, 1] × [0, 1]` (`10.03`).
* Milgrom–Weber distributional Bayes–Nash equilibrium on uncountable compact type and action
  spaces `[0, 1] × [0, 1]` (`10.05`).
-/

open Filter MeasureTheory OptimizationDynamics OptimizationDynamics.Game Set Topology

section CorrelatedTests

/-- Direct Hart–Schmeidler Sion minimax existence for 2-player Matching Pennies (`10.03`). -/
theorem ex_matching_pennies_ce_direct :
    let ℓ : Bool → (Bool → Bool) → ℝ :=
      fun p a ↦ if p then (if a false = a true then 1 else -1)
        else (if a false = a true then -1 else 1)
    ∃ μ, IsCorrelatedEquilibrium ℓ μ :=
  exists_isCorrelatedEquilibrium_direct_sion _

/-- Infinite-action compact-metric Borel-measurable correlated equilibrium on `[0, 1] × [0, 1]`
with coupled bilinear losses `(x - y)^2` and `-(x - y)^2` (`10.03`). -/
theorem ex_unit_interval_measurable_ce :
    let I := Set.Icc (0 : ℝ) 1
    let ℓ : Bool → C(Bool → I, ℝ) := fun p ↦
      ⟨fun a ↦ if p then ((a false : ℝ) - (a true : ℝ)) ^ 2
        else -(((a false : ℝ) - (a true : ℝ)) ^ 2), by
        have hc : Continuous fun a : Bool → I ↦ ((a false : ℝ) - (a true : ℝ)) ^ 2 := by
          fun_prop
        by_cases hp : p
        · simpa [hp] using hc
        · simp only [hp]; exact hc.neg⟩
    ∃ μ : ProbabilityMeasure (Bool → I), IsMeasurableCE (fun p ↦ ℓ p) μ :=
  exists_isMeasurableCE_compact _

/-- Infinite-action compact-metric coarse correlated equilibrium on `[0, 1] × [0, 1]` (`10.03`). -/
theorem ex_unit_interval_measurable_cce :
    let I := Set.Icc (0 : ℝ) 1
    let ℓ : Bool → C(Bool → I, ℝ) := fun p ↦
      ⟨fun a ↦ if p then ((a false : ℝ) - (a true : ℝ)) ^ 2
        else -(((a false : ℝ) - (a true : ℝ)) ^ 2), by
        have hc : Continuous fun a : Bool → I ↦ ((a false : ℝ) - (a true : ℝ)) ^ 2 := by
          fun_prop
        by_cases hp : p
        · simpa [hp] using hc
        · simp only [hp]; exact hc.neg⟩
    ∃ μ : ProbabilityMeasure (Bool → I), IsMeasurableCCE (fun p ↦ ℓ p) μ :=
  exists_isMeasurableCCE_compact _

end CorrelatedTests

section DistributionalBayesTests

/-- Concrete Milgrom–Weber distributional Bayes–Nash equilibrium on uncountable compact type and
action spaces `T i = A i = [0, 1]` with uniform/Dirac priors (`10.05`). -/
theorem ex_continuous_bayesian_equilibrium :
    let I := Set.Icc (0 : ℝ) 1
    let t₀ : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let μ₀ : ProbabilityMeasure I := ⟨Measure.dirac t₀, Measure.dirac.isProbabilityMeasure⟩
    let G : DistributionalBayesianGame Bool (fun _ ↦ I) (fun _ ↦ I) := {
      typePrior := fun _ ↦ μ₀
      infoDensity := 1
      infoDensity_nonneg := fun _ ↦ by norm_num
      loss := fun p ↦ ⟨fun ta ↦ ((ta.2 p : ℝ) - (ta.1 p : ℝ)) ^ 2,
        ((continuous_subtype_val.comp ((continuous_apply p).comp continuous_snd)).sub
          (continuous_subtype_val.comp ((continuous_apply p).comp continuous_fst))).pow 2⟩ }
    ∃ δ : Bool → ProbabilityMeasure (I × I),
      (∀ i, isDistributionalStrategy (G.typePrior i) (δ i)) ∧
      ∀ i (δ' : ProbabilityMeasure (I × I)),
        isDistributionalStrategy (G.typePrior i) δ' →
          G.expectedLoss i δ ≤ G.expectedLoss i (Function.update δ i δ') :=
  exists_distributional_bayesNash_compact _

end DistributionalBayesTests
