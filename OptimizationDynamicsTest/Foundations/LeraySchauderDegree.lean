/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OptimizationDynamics.Foundations.Topology.FixedPoint.LeraySchauderDegree

/-!
# Tests for Leray–Schauder Degree, Schaefer & Krasnoselskii Fixed-Point Theorems

Concrete checks on arbitrary real Banach spaces `E` and `EuclideanSpace ℝ (Fin 3)`:
1. Unconditional Schaefer fixed-point theorem (`schaefer_fixedPoint`) on the nonlinear
   rank-one map `T x = (1 / (1 + ‖x‖²)) • v₀` on ANY real Banach space `E`.
2. Unconditional Krasnoselskii fixed-point theorem (`krasnoselskii_sum_fixedPoint`) for
   `A x = (1/2) • x`, `B y = (1/2) • v₀` on `closedBall 0 ‖v₀‖` in ANY real Banach space `E`.
3. Unconditional Leray–Schauder nonlinear alternative (`leray_schauder_alternative`) on
   `closedBall 0 R` in `ℝ³`.
4. Full Leray–Schauder continuation (`leraySchauderDeg_schaefer`) for a compact map into a
   ball strictly contained in `ball 0 R` on any Banach space `E` carrying a `BrouwerDegreeFamily`.
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.Foundations.Topology.LeraySchauderDegree

namespace OptimizationDynamics.Test.Foundations.LeraySchauderDegree

/-- **Unconditional Schaefer fixed-point test** on ANY real Banach space `E` (including
infinite-dimensional spaces!): `T x = (1 / (1 + ‖x‖²)) • v₀` has a fixed point `T x = x`. -/
theorem schaefer_rank_one_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v₀ : E) :
    ∃ x : E, (1 / (1 + ‖x‖ ^ 2)) • v₀ = x := by
  let T : E → E := fun x ↦ (1 / (1 + ‖x‖ ^ 2)) • v₀
  have hT_cont : Continuous T :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').smul continuous_const
  have hT_comp : ∀ B : Set E, Bornology.IsBounded B → IsCompact (closure (T '' B)) :=
    fun B _ ↦ by
      have hseg : IsCompact ((fun t : ℝ ↦ t • v₀) '' Icc (0 : ℝ) 1) :=
        isCompact_Icc.image (continuous_id.smul continuous_const)
      have hsub : T '' B ⊆ (fun t : ℝ ↦ t • v₀) '' Icc (0 : ℝ) 1 := by
        rintro _ ⟨x, _, rfl⟩
        refine ⟨1 / (1 + ‖x‖ ^ 2), ⟨by positivity, ?_⟩, rfl⟩
        exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖x‖])
      exact hseg.of_isClosed_subset isClosed_closure (closure_minimal hsub hseg.isClosed)
  rcases schaefer_fixedPoint hT_cont hT_comp with hunbdd | hfix
  · exfalso
    apply hunbdd
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖v₀‖, ?_⟩
    rintro x ⟨t, ht, hxt⟩
    rw [Metric.mem_closedBall, dist_zero_right, hxt, norm_smul,
      Real.norm_of_nonneg ht.1]
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc t * (1 / (1 + ‖x‖ ^ 2) * ‖v₀‖)
        ≤ 1 * (1 * ‖v₀‖) := by
          refine mul_le_mul ht.2 (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            (by positivity) zero_le_one
          exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖x‖])
      _ = ‖v₀‖ := by ring
  · exact hfix

/-- **Unconditional Krasnoselskii fixed-point test** on ANY real Banach space `E`:
`A x = (1/2) • x`, `B y = (1/2) • v₀` on `closedBall 0 ‖v₀‖`. -/
theorem krasnoselskii_half_sum_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v₀ : E) :
    ∃ x ∈ Metric.closedBall (0 : E) ‖v₀‖, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v₀ = x := by
  let C : Set E := Metric.closedBall (0 : E) ‖v₀‖
  let A : E → E := fun x ↦ (1 / 2 : ℝ) • x
  let B : E → E := fun _ ↦ (1 / 2 : ℝ) • v₀
  refine krasnoselskii_sum_fixedPoint Metric.isClosed_closedBall (convex_closedBall _ _)
    ⟨0, Metric.mem_closedBall_self (norm_nonneg _)⟩ (k := (1 / 2 : NNReal))
    (by norm_num) ?_ continuousOn_const ?_ ?_
  · intro x hx y hy
    change edist ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • y) ≤ (1 / 2 : NNReal) * edist x y
    rw [edist_eq_enorm_sub, edist_eq_enorm_sub, ← smul_sub, enorm_smul]
    refine mul_le_mul' (le_of_eq ?_) le_rfl
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    norm_cast
  · have hsub : B '' C ⊆ {(1 / 2 : ℝ) • v₀} := by rintro _ ⟨_, _, rfl⟩; rfl
    exact isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_singleton)
  · intro x hx y _
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v₀‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • v₀‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖v₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ‖v₀‖ + (1 / 2 : ℝ) * ‖v₀‖ := by linarith
      _ = ‖v₀‖ := by ring

/-- **Unconditional Leray–Schauder alternative test on `ℝ³`**: any continuous map on
`closedBall 0 1` with range inside `ball 0 1` has a fixed point inside `closedBall 0 1`. -/
theorem leray_schauder_r3_ball {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT_cont : ContinuousOn T (Metric.closedBall 0 1))
    (hT_in : ∀ x ∈ Metric.closedBall 0 1, ‖T x‖ < 1) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, T x = x := by
  have hT_comp : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (by
        rintro _ ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hT_in x hx).le)
        Metric.isClosed_closedBall)
  rcases leray_schauder_alternative one_pos hT_cont hT_comp with ⟨x, hnx, t, ht, hxt⟩ | hfix
  · exfalso
    have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hnx]
    have hlt : ‖t • T x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, hT_in x hxB, norm_nonneg (T x)]
    rw [← hxt, hnx] at hlt; linarith
  · exact hfix

/-- **Degree-theoretic Leray–Schauder continuation test**: on any real Banach space `E` equipped
with a `BrouwerDegreeFamily`, any continuous compact map sending `frontier (ball 0 R)` strictly
inside `ball 0 R` has `leraySchauderDeg B (ball 0 R) K 0 = 1` and a fixed point in `ball 0 R`. -/
theorem leray_schauder_deg_ball_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : BrouwerDegreeFamily E) {R : ℝ} (hR : 0 < R) {K : E → E}
    (hK_cont : ContinuousOn K (closure (Metric.ball (0 : E) R)))
    (hK_comp : IsCompact (closure (K '' closure (Metric.ball (0 : E) R))))
    (hK_in : ∀ x ∈ frontier (Metric.ball (0 : E) R), ‖K x‖ < R) :
    leraySchauderDeg B (Metric.ball (0 : E) R) K 0 = 1 ∧
      ∃ x ∈ Metric.ball (0 : E) R, K x = x :=
  leraySchauderDeg_schaefer B Metric.isOpen_ball Metric.isBounded_ball
    (Metric.mem_ball_self hR) hK_cont hK_comp fun t ht x hx heq ↦ by
      have hnx : ‖x‖ = R := by
        have h1 : ‖x‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            (Metric.closure_ball_subset_closedBall (frontier_subset_closure hx))
        have h2 : R ≤ ‖x‖ := by
          have hx2 : x ∉ Metric.ball (0 : E) R := by
            have := hx.2; rwa [Metric.isOpen_ball.interior_eq] at this
          simpa [Metric.mem_ball, dist_zero_right] using hx2
        linarith
      have hlt : ‖t • K x‖ < R := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, hK_in x hx, norm_nonneg (K x)]
      rw [← heq, hnx] at hlt; linarith

end OptimizationDynamics.Test.Foundations.LeraySchauderDegree
