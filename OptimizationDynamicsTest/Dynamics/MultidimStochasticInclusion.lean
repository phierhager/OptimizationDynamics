/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.Multidim.StochasticInclusion
import Mathlib.Tactic.NormNum

/-! # Regression tests for multidimensional stochastic differential inclusions (`4.22`) -/

open MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.Probability.Multidim
open MathFin.ItoIntegralL2
open scoped NNReal

namespace MultidimStochasticInclusionTest

private def shiftedBall (x : MultiState 2) : Set (MultiState 2) := Metric.closedBall x 1

private theorem shiftedBall_hausdorff_lip (x y : MultiState 2) :
    Metric.hausdorffDist (shiftedBall x) (shiftedBall y) ≤ dist x y := by
  refine Metric.hausdorffDist_le_of_mem_dist (dist_nonneg) (fun u hu ↦ ?_) (fun v hv ↦ ?_)
  · refine ⟨u + (y - x), ?_, ?_⟩
    · simp only [shiftedBall, Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have : u + (y - x) - y = u - x := by abel
      rwa [this]
    · simp [dist_eq_norm]
  · refine ⟨v + (x - y), ?_, ?_⟩
    · simp only [shiftedBall, Metric.mem_closedBall, dist_eq_norm] at hv ⊢
      have : v + (x - y) - x = v - y := by abel
      rwa [this]
    · simp [dist_eq_norm, norm_sub_rev]

private noncomputable def ballSDIData :
    NonautonomousMultiSDIData (multiWienerFiltration 2) (multiWienerMeasure 2) 2 2 where
  drift _ _ x := shiftedBall x
  diff _ _ x _ := shiftedBall 0
  driftLip := 1
  diffLip := 0
  drift_nonempty _ _ x := ⟨x, Metric.mem_closedBall_self zero_le_one⟩
  drift_compact _ _ x := isCompact_closedBall x 1
  drift_convex _ _ x := convex_closedBall x 1
  drift_lipschitz _ _ x y := by simpa using shiftedBall_hausdorff_lip x y
  diff_nonempty _ _ _ _ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  diff_compact _ _ _ _ := isCompact_closedBall 0 1
  diff_convex _ _ _ _ := convex_closedBall 0 1
  diff_lipschitz _ _ _ _ _ := by simp [shiftedBall]
  drift_steiner_predictable hX := by
    have hlip : LipschitzWith ((2 : ℝ≥0) * 1)
        (fun x : MultiState 2 ↦ gaussianSteinerPoint (shiftedBall x)) :=
      (lipschitzWith_gaussianSteinerSelection shiftedBall
        (fun x ↦ ⟨x, Metric.mem_closedBall_self zero_le_one⟩)
        (fun x ↦ isCompact_closedBall x 1)
        (fun x ↦ convex_closedBall x 1)
        (fun x y ↦ by simpa using shiftedBall_hausdorff_lip x y)).2
    exact hlip.continuous.comp_stronglyMeasurable hX
  diff_steiner_predictable _ _ := stronglyMeasurable_const
  drift_steiner_zero_memLp _ := memLp_const _
  diff_steiner_zero_memLp _ _ := memLp_const _

-- 1. Finite-horizon Lipschitz SDI existence in 2D with 2D Brownian noise.
example :
    ∃ (X : ℝ≥0 → MultiWienerPath 2 → MultiState 2)
      (bZ : Fin 2 → Probability.Multidim.PredictableL2
        (multiWienerMeasure 2) (multiWienerFiltration 2) 1)
      (HZ : Fin 2 → Fin 2 → Probability.Multidim.PredictableL2
        (multiWienerMeasure 2) (multiWienerFiltration 2) 1),
      IsMultiSDISolution (isOrthogonalFilteredBrownian_multiWiener 2) 1
        ballSDIData.drift ballSDIData.diff (fun _ ↦ 0) X bZ HZ :=
  exists_multi_lipschitz_sdi (isOrthogonalFilteredBrownian_multiWiener 2) 1
    ballSDIData stronglyMeasurable_const (memLp_const 0)

-- 2. Global `[0, ∞)` Lipschitz SDI existence in 2D with 2D Brownian noise.
example :
    ∃ X : ℝ≥0 → MultiWienerPath 2 → MultiState 2,
      IsGlobalMultiSDISolution (isOrthogonalFilteredBrownian_multiWiener 2)
        ballSDIData.drift ballSDIData.diff (fun _ ↦ 0) X :=
  exists_global_multi_lipschitz_sdi (isOrthogonalFilteredBrownian_multiWiener 2)
    ballSDIData stronglyMeasurable_const (memLp_const 0)

-- 3. Filippov predictable control selection on the compact unit ball in 2D.
example (bZ : Fin 2 → Probability.Multidim.PredictableL2
      (multiWienerMeasure 2) (multiWienerFiltration 2) 1)
    (HZ : Fin 2 → Fin 2 → Probability.Multidim.PredictableL2
      (multiWienerMeasure 2) (multiWienerFiltration 2) 1)
    (h_pair : ∀ᵐ z ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := multiWienerMeasure 2) 1 (multiWienerFiltration 2)),
      ∃ a ∈ Metric.closedBall (0 : MultiState 2) 1,
        WithLp.toLp 2 (fun i : Fin 2 ↦ ⇑(bZ i) z) = a ∧
        ∀ j : Fin 2, WithLp.toLp 2 (fun i : Fin 2 ↦ ⇑(HZ i j) z) = a) :
    ∃ u : ℝ≥0 → MultiWienerPath 2 → MultiState 2,
      Measurable[(multiWienerFiltration 2).predictable] (Function.uncurry u) ∧
      (∀ t ω, u t ω ∈ Metric.closedBall (0 : MultiState 2) 1) ∧
      (∀ᵐ z ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := multiWienerMeasure 2) 1 (multiWienerFiltration 2)),
        WithLp.toLp 2 (fun i : Fin 2 ↦ ⇑(bZ i) z) = u z.1 z.2 ∧
        ∀ j : Fin 2, WithLp.toLp 2 (fun i : Fin 2 ↦ ⇑(HZ i j) z) = u z.1 z.2) :=
  exists_predictable_control_of_multi_sdi 1 (Metric.closedBall (0 : MultiState 2) 1)
    (isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (fun _ _ a ↦ a) (fun _ _ a _ ↦ a)
    continuous_snd (fun _ ↦ continuous_snd)
    (fun _ _ ↦ 0) stronglyMeasurable_const bZ HZ h_pair

private theorem shiftedBall_closed_graph :
    IsClosed {q : MultiState 2 × MultiState 2 | q.2 ∈ shiftedBall q.1} := by
  have : {q : MultiState 2 × MultiState 2 | q.2 ∈ shiftedBall q.1} =
      {q : MultiState 2 × MultiState 2 | dist q.2 q.1 ≤ 1} := rfl
  rw [this]
  exact isClosed_le (continuous_snd.dist continuous_fst) continuous_const

private theorem shiftedBall_growth (x v : MultiState 2) (hv : v ∈ shiftedBall x) :
    ‖v‖ ≤ (1 : ℝ) * (1 + ‖x‖) := by
  simp only [shiftedBall, Metric.mem_closedBall, dist_eq_norm] at hv
  have h := norm_le_norm_sub_add v x
  linarith

-- 4. Multidimensional Marchaud Euler–Maruyama measurable-selection approximations.
example :
    ∃ (b : MultiState 2 → MultiState 2) (σ : MultiState 2 → Fin 2 → MultiState 2),
      Measurable b ∧ (∀ j, Measurable (fun x ↦ σ x j)) ∧
      (∀ x, b x ∈ shiftedBall x) ∧ (∀ x j, σ x j ∈ shiftedBall x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ≥0) (k : ℕ), multiEulerTime h k ≤ 1 →
        StronglyMeasurable[(multiWienerFiltration 2) (multiEulerTime h k)]
          (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) (multiWienerCoord 2) h (fun _ ↦ 0) k) ∧
        MemLp (multiEulerState (fun _ ↦ b) (fun _ ↦ σ) (multiWienerCoord 2) h (fun _ ↦ 0) k)
          2 (multiWienerMeasure 2) ∧
        ∫ ω, ‖multiEulerState (fun _ ↦ b) (fun _ ↦ σ) (multiWienerCoord 2) h
          (fun _ ↦ 0) k ω‖ ^ 2 ∂(multiWienerMeasure 2) ≤ M :=
  exists_multi_marchaud_euler_sdi (isOrthogonalFilteredBrownian_multiWiener 2) 1
    shiftedBall (fun _ ↦ shiftedBall)
    (fun x ↦ ⟨x, Metric.mem_closedBall_self zero_le_one⟩) shiftedBall_closed_graph
    (fun _ x ↦ ⟨x, Metric.mem_closedBall_self zero_le_one⟩) (fun _ ↦ shiftedBall_closed_graph)
    shiftedBall_growth (fun _ ↦ shiftedBall_growth)
    stronglyMeasurable_const (memLp_const 0)

-- 5. Additive-noise Marchaud differential inclusion in 2D.
example (σ : Fin 2 → Fin 2 → Probability.Multidim.PredictableL2
      (multiWienerMeasure 2) (multiWienerFiltration 2) 1) :
    let M := multiItoIntegralAt (isOrthogonalFilteredBrownian_multiWiener 2) 1 σ
    ∃ X : ℝ≥0 → MultiWienerPath 2 → MultiState 2,
      ∀ᵐ ω ∂(multiWienerMeasure 2),
        X 0 ω = 0 ∧
        ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 1) ∧
        AbsolutelyContinuousOnInterval (fun r : ℝ ↦ X r.toNNReal ω - M r.toNNReal ω) 0 1 ∧
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          ∃ v : MultiState 2,
            HasDerivAt (fun s : ℝ ↦ X s.toNNReal ω - M s.toNNReal ω) v r ∧
            v ∈ shiftedBall (X r.toNNReal ω) := by
  have hM : ODE.IsMarchaudMap shiftedBall :=
    ODE.isMarchaudMap_of_isClosed_graph
      (fun x ↦ ⟨x, Metric.mem_closedBall_self zero_le_one⟩)
      (fun x ↦ convex_closedBall x 1)
      shiftedBall_closed_graph
      (C := 1) (fun x v hv ↦ by simpa using shiftedBall_growth x v hv)
  exact exists_multi_marchaud_additive_sdi (isOrthogonalFilteredBrownian_multiWiener 2) 1
    zero_lt_one hM shiftedBall_closed_graph σ (fun _ ↦ 0)

#print axioms exists_multi_lipschitz_sdi
#print axioms exists_global_multi_lipschitz_sdi
#print axioms exists_predictable_control_of_multi_sdi
#print axioms exists_multi_marchaud_euler_sdi
#print axioms exists_multi_marchaud_additive_sdi

end MultidimStochasticInclusionTest
