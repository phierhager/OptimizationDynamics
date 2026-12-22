/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.SeparableSubdiff
import OptimizationDynamics.Prox.FrechetConvex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Separable nonsmooth stationarity in different product norms

The limiting subdifferential of the Euclidean coordinate L1 cost is exactly the dual box.
It contains fractional coordinates and rejects an oversized coordinate. The same separable
cost on a PiLp 1 space admits the sum of coordinate functionals. A coupled smooth term with
an explicitly computed gradient satisfies the coordinate stationarity criterion at zero.
-/

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Gradient
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.SeparableSubdiff

private lemma mem_limiting_norm_zero_iff (a : ℝ) :
    a • ContinuousLinearMap.id ℝ ℝ ∈ limitingSubdiff (fun t : ℝ ↦ (‖t‖ : EReal)) 0 ↔
      |a| ≤ 1 := by
  have hb := OptimizationDynamics.Prox.mem_subdifferentialOn_iff_mem_limitingSubdiff
    (v := a) (x := (0 : ℝ)) (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℝ)))
  simp only [mem_univ, ↓reduceIte] at hb
  have heq : innerSL ℝ a = a • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    simp [mul_comm]
  rw [← heq, ← hb]
  change (0 ∈ (univ : Set ℝ) ∧ ∀ y ∈ (univ : Set ℝ), ‖(0 : ℝ)‖ + ⟪a, y - 0⟫_ℝ ≤ ‖y‖) ↔ _
  simp only [mem_univ, true_and, forall_true_left, norm_zero, zero_add, sub_zero]
  change (∀ y : ℝ, y * a ≤ |y|) ↔ |a| ≤ 1
  constructor
  · intro h
    have hp := h 1
    have hn := h (-1)
    norm_num at hp hn
    exact abs_le.mpr ⟨by linarith, hp⟩
  · intro ha y
    calc y * a ≤ |y * a| := le_abs_self _
      _ = |a| * |y| := by rw [abs_mul, mul_comm]
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg y)
      _ = |y| := one_mul _

-- Exact coordinate bounds are stated in Riesz coordinates, not merely a norm bound on the dual.
private lemma limiting_l1_zero_iff (g : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g ∈ limitingSubdiff
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((∑ i, ‖y.ofLp i‖ : ℝ) : EReal)) 0 ↔
      ∀ i, |g.ofLp i| ≤ 1 := by
  rw [mem_limitingSubdiff_sum_euclidean_iff (fun _ ↦ continuous_norm)]
  exact forall_congr' fun i ↦ by simpa using mem_limiting_norm_zero_iff (g.ofLp i)

example :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))) ∈ limitingSubdiff
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((∑ i, ‖y.ofLp i‖ : ℝ) : EReal)) 0 ∧
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun i ↦ if i = 0 then (2 : ℝ) else 0)) ∉ limitingSubdiff
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((∑ i, ‖y.ofLp i‖ : ℝ) : EReal)) 0 := by
  constructor
  · rw [limiting_l1_zero_iff]
    intro i
    norm_num
  · rw [limiting_l1_zero_iff]
    intro h
    have h0 := h 0
    norm_num at h0

-- The same cost is handled on PiLp 1, with the correct inverse-equivalence dual pullback.
example : (∑ i : Fin 2, PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) i) ∈ limitingSubdiff
    (fun y : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ ((∑ i, ‖y.ofLp i‖ : ℝ) : EReal)) 0 := by
  rw [mem_limitingSubdiff_sum_piLp_coe_iff (fun _ ↦ continuous_norm)]
  intro i
  have heq : ((∑ j : Fin 2, PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) j).comp
      ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm :
        (Fin 2 → ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ))).comp
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) =
      ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    fin_cases i <;> simp
  rw [heq]
  simpa using (mem_limiting_norm_zero_iff 1).mpr (by norm_num)

-- A coupled smooth term has an actual derivative, so the criterion constructs stationarity.
example : ∃ G : EuclideanSpace ℝ (Fin 2) → ℝ,
    G = (fun y ↦ ⟪WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)), y⟫_ℝ + y 0 * y 1) ∧
    (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈ limitingSubdiff
      (fun y ↦ ((G y + ∑ i : Fin 2, ‖y.ofLp i‖ : ℝ) : EReal)) 0 := by
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ g
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let G := fun y ↦ L y + P₀ y * P₁ y
  have hG : ContDiffAt ℝ 1 G 0 := L.contDiff.contDiffAt.add
    (P₀.contDiff.contDiffAt.mul P₁.contDiff.contDiffAt)
  have hgrad : HasGradientAt G g 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAt G L 0
    convert! (L.hasFDerivAt (x := 0)).add
      ((P₀.hasFDerivAt (x := 0)).mul (P₁.hasFDerivAt (x := 0))) using 1
    simp
  refine ⟨G, rfl, ?_⟩
  rw [zero_mem_limitingSubdiff_add_sum_euclidean_iff hG (fun _ ↦ continuous_norm),
    hgrad.gradient]
  intro i
  apply (mem_limiting_norm_zero_iff _).mpr
  norm_num [g]

end OptimizationDynamicsTest.SeparableSubdiff
