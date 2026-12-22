/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Weak-star graph stability with dual norms that do not converge

On the infinite-dimensional sequence space ℓ¹, coordinate evaluations converge pointwise
and weak-star to zero while their dual norms remain one. Each is an actual limiting
subgradient of the norm at zero. The weak-star graph theorem applies to this sequence;
its norm-convergence wrapper does not supply the needed convergence hypothesis.
-/

noncomputable section

open Filter Set Topology
open scoped ENNReal
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.ClarkeGraph

private abbrev E := lp (fun _ : ℕ ↦ ℝ) 1

private def coordinate (n : ℕ) : StrongDual ℝ E := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n

private lemma norm_coordinate (n : ℕ) : ‖coordinate n‖ = 1 := by
  apply le_antisymm
  · apply (coordinate n).opNorm_le_bound zero_le_one
    intro v
    change ‖v n‖ ≤ 1 * ‖v‖
    simpa using lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) v n
  · have hb := (coordinate n).le_opNorm (lp.single 1 n (1 : ℝ))
    have he : coordinate n (lp.single 1 n (1 : ℝ)) = 1 := by
      change lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) n = 1
      simp
    rw [he, lp.norm_single (by norm_num), norm_one, mul_one] at hb
    exact hb

private lemma coordinate_pointwise (v : E) :
    Tendsto (fun n ↦ coordinate n v) atTop (𝓝 0) := by
  change Tendsto (fun n ↦ v n) atTop (𝓝 0)
  exact (lp.memℓp v).summable_of_one.tendsto_atTop_zero

private lemma coordinate_weakStar :
    Tendsto (fun n ↦ StrongDual.toWeakDual (coordinate n)) atTop
      (𝓝 (0 : WeakDual ℝ E)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  exact coordinate_pointwise

-- The weak-star limit is real; dual-norm convergence to that same limit is false.
example :
    Tendsto (fun n ↦ StrongDual.toWeakDual (coordinate n)) atTop
      (𝓝 (0 : WeakDual ℝ E)) ∧
    ¬ Tendsto coordinate atTop (𝓝 (0 : StrongDual ℝ E)) ∧
    (∀ n, coordinate n ∈ limitingSubdiff (fun y : E ↦ (‖y‖ : EReal)) 0) ∧
    (0 : StrongDual ℝ E) ∈ clarkeSubdiff (fun y : E ↦ ‖y‖) 0 := by
  refine ⟨coordinate_weakStar, ?_, ?_, ?_⟩
  · intro h
    have hn := h.norm
    simp only [norm_coordinate, norm_zero] at hn
    have hbad := tendsto_nhds_unique hn (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at hbad
  · intro n
    rw [limitingSubdiff_norm_zero]
    exact (norm_coordinate n).le
  · have hmem : ∀ᶠ n in atTop, WeakDual.toStrongDual
        (StrongDual.toWeakDual (coordinate n)) ∈ clarkeSubdiff (fun y : E ↦ ‖y‖) 0 :=
      Eventually.of_forall fun n ↦ limitingSubdiff_coe_subset_clarkeSubdiff (fun y : E ↦ ‖y‖) 0 (by
          rw [limitingSubdiff_norm_zero]
          exact (norm_coordinate n).le)
    exact mem_clarkeSubdiff_of_tendsto_weakDual tendsto_const_nhds hmem coordinate_weakStar

-- This graph is closed in point × weak-star topology even in an infinite-dimensional Banach space.
example : IsClosed {p : E × WeakDual ℝ E |
    WeakDual.toStrongDual p.2 ∈ clarkeSubdiff (fun y : E ↦ ‖y‖) p.1} :=
  isClosed_graph_weakDual_clarkeSubdiff _

-- No local Lipschitz hypothesis is needed for the extended Clarke graph or limiting bridge.
example : ¬ IsLocallyLipschitzAt (fun x : ℝ ↦ Real.sqrt ‖x‖) 0 ∧
    (0 : StrongDual ℝ ℝ) ∈ limitingSubdiff (fun x : ℝ ↦ (Real.sqrt ‖x‖ : EReal)) 0 ∧
    IsClosed {p : ℝ × WeakDual ℝ ℝ | WeakDual.toStrongDual p.2 ∈
      clarkeSubdiff (fun x : ℝ ↦ Real.sqrt ‖x‖) p.1} := by
  refine ⟨not_isLocallyLipschitzAt_sqrt_norm_zero, ?_, isClosed_graph_weakDual_clarkeSubdiff _⟩
  apply zero_mem_limitingSubdiff_of_isLocalMin (by simp) (by simp)
  refine Eventually.of_forall fun y ↦ ?_
  simp

end OptimizationDynamicsTest.ClarkeGraph
