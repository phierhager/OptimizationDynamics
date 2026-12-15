/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.MirrorFlow.MintyBregman
import OptimizationDynamics.VI.LpMintyEndpoint
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Independent checks of the Bregman base point and the endpoint interfaces. -/

open OptimizationDynamics MeasureTheory Set

-- A nonquadratic potential distinguishes the two argument orders.
example : bregmanDivergence (fun x : ℝ ↦ x ^ 4) 2 1 = 11 := by
  unfold bregmanDivergence
  rw [(hasDerivAt_pow 4 (1 : ℝ)).hasFDerivAt.fderiv]
  norm_num

example : bregmanDivergence (fun x : ℝ ↦ x ^ 4) 1 2 = 17 := by
  unfold bregmanDivergence
  rw [(hasDerivAt_pow 4 (2 : ℝ)).hasFDerivAt.fderiv]
  norm_num

-- Both endpoint exponents are admitted without identifying the entire L∞ dual.
example : ¬ Function.Surjective
    (mintyIntegralMap (ν := ProbabilityTheory.gaussianReal 0 1) (q := 1) (p := ⊤)) :=
  mintyIntegralMap_top_not_surjective_gaussian

example {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} :
    WeightedMinty (univ : Set (Lp ℝ ⊤ ν)) 0 (fun _ ↦ (0 : Lp ℝ 1 ν)) := by
  refine ⟨mem_univ _, fun x _ ↦ ?_⟩
  simp [mintyIntegralMap]
