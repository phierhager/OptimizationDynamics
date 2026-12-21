/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.Multidim.SDEStrongMarkov
import Mathlib.Tactic.NormNum

/-! # Regression tests for multidimensional and `L¹` strong Markov theorems (`4.06`) -/

open MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.Probability.Multidim
open scoped NNReal

namespace StrongMarkovMultidimTest

-- 1. Discrete-time `L¹` strong Markov on an unbounded observable over `ℕ` at a constant time.
example (K : Kernel ℕ ℕ) [IsMarkovKernel K] (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (g : ℕ → ℝ) (hg : StronglyMeasurable g)
    (hint : ∀ n, Integrable (fun ω : ℕ → ℕ ↦ g (ω n)) (markovTrajectoryMeasure K μ)) :
    let τ : (ℕ → ℕ) → WithTop ℕ := fun _ ↦ (2 : ℕ)
    let hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) τ :=
      isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) (2 : ℕ)
    (markovTrajectoryMeasure K μ)[stoppedValue (fun n ω ↦ g (ω (n + 1))) τ | hτ.measurableSpace]
      =ᵐ[markovTrajectoryMeasure K μ]
        fun ω ↦ ((markovOperator K)^[1] g) (ω (τ ω).untopA) := by
  intro τ hτ
  refine markov_chain_strong_markov_integrable K μ hτ
    (ae_of_all _ fun _ ↦ WithTop.coe_ne_top) hg 1 hint ?_
  have heq : stoppedValue (fun n ω ↦ g (ω (n + 1))) τ = fun ω ↦ g (ω 3) :=
    funext fun ω ↦ by
      have : (τ ω).untopA = 2 :=
        le_antisymm
          ((WithTop.untopA_le_iff (x := τ ω) WithTop.coe_ne_top).mpr le_rfl)
          ((WithTop.le_untopA_iff (x := τ ω) WithTop.coe_ne_top).mpr le_rfl)
      change g (ω ((τ ω).untopA + 1)) = g (ω 3)
      rw [this]
  rw [heq]; exact hint 3

-- 2. Two-dimensional canonical Brownian motion strong Markov shift at a stopping time.
example :
    Indep (MeasurableSpace.comap (multiWienerShift
        (fun _ : MultiWienerPath 2 ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))) inferInstance)
      (isStoppingTime_const (multiWienerFiltration 2) (1 : ℝ≥0)).measurableSpace
      (multiWienerMeasure 2) ∧
    (multiWienerMeasure 2).map (multiWienerShift
      (fun _ : MultiWienerPath 2 ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))) = multiWienerMeasure 2 :=
  multiWiener_strong_markov_shift
    (isStoppingTime_const (multiWienerFiltration 2) (1 : ℝ≥0))
    (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)

-- 3. Two-dimensional Ornstein–Uhlenbeck SDE strong Markov property for an unbounded observable.
private def ouDrift (x : MultiState 2) : MultiState 2 := -x
private def ouDiff (_ : MultiState 2) (_ : Fin 2) : MultiState 2 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private theorem ouDrift_lip : LipschitzWith 1 ouDrift :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [ouDrift, dist_eq_norm, show -x - -y = -(x - y) by abel, norm_sub_rev]

private theorem ouDiff_lip (j : Fin 2) : LipschitzWith 0 (fun x ↦ ouDiff x j) :=
  LipschitzWith.const' _

example (t : ℝ≥0) :
    let X := multiAutoSol ouDrift ouDiff ouDrift_lip ouDiff_lip 0
    let τ : MultiWienerPath 2 → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
    let hτ : IsStoppingTime (multiWienerFiltration 2) τ :=
      isStoppingTime_const (multiWienerFiltration 2) (1 : ℝ≥0)
    (multiWienerMeasure 2)[fun ω ↦ ‖X ((τ ω).untopD 0 + t) ω‖ | hτ.measurableSpace]
      =ᵐ[multiWienerMeasure 2]
        fun ω ↦ multiSDESemigroup ouDrift ouDiff ouDrift_lip ouDiff_lip t
          (fun y : MultiState 2 ↦ ‖y‖) (X ((τ ω).untopD 0) ω) := by
  intro X τ hτ
  have hX := multiAutoSol_spec ouDrift ouDiff ouDrift_lip ouDiff_lip 0
  have hf_int : Integrable (fun ω ↦ ‖X ((τ ω).untopD 0 + t) ω‖) (multiWienerMeasure 2) := by
    obtain ⟨_, _, hs⟩ := hX.horizon_solution (1 + t)
    have hmem := isMultiSDESolution_eval_memLp (memLp_const (0 : MultiState 2)) hs le_rfl
    simpa [τ] using hmem.norm.integrable one_le_two
  exact multi_sde_strong_markov ouDrift ouDiff ouDrift_lip ouDiff_lip hX
    (memLp_const 0) hτ (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
    t continuous_norm.stronglyMeasurable hf_int

#print axioms markov_chain_strong_markov_integrable
#print axioms multiWiener_strong_markov_shift
#print axioms multi_sde_strong_markov

end StrongMarkovMultidimTest
