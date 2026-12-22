/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.MetricRegularityCoderivative
import OptimizationDynamics.Prox.MoscoEpiConvergence
import OptimizationDynamics.Prox.ParametricSensitivity

/-!
# Regression tests for regularity, Mosco convergence, and sensitivity (`2.15`, `2.17`, `2.18`)

Concrete non-vacuous witnesses exercising:
1. `2.15`: `x ↦ {2 * x}` on `ℝ` satisfies metric regularity with modulus `1/2`, linear openness,
   Lyusternik–Graves stability under `g(x) = x / 2` (yielding modulus `2/3`),
   and the Mordukhovich coderivative criterion.
2. `2.17`: shifting closed half-lines `Cₙ = Ici (1 / (n + 1))` converge in the Mosco sense to
   `C₀ = Ici 0` in `ℝ`, yielding strong convergence of metric projections.
3. `2.18`: Danskin right directional derivative of `v(p) = ⨅ x ∈ Icc 0 1, p * x`, quadratic-growth
   Hölder-`1/2` stability, strongly convex Lipschitz stability, and Robinson–Aubin generalized
   equation sensitivity on `ℝ`.
4. `#print axioms` checks for all 15 `@[main_result]` declarations.
-/

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamicsTest.VariationalRegularitySensChecked

open OptimizationDynamics OptimizationDynamics.ConvexAnalysis

/-! ## `2.15` witnesses on `ℝ` -/

private def scaleTwo (x : ℝ) : Set ℝ := {2 * x}

private lemma scaleTwo_hasMetricRegularityAt :
    HasMetricRegularityAt scaleTwo 0 0 (1 / 2) := by
  refine ⟨by norm_num, 1, zero_lt_one, 1, zero_lt_one, fun x _ y _ y' hy' ↦ ?_⟩
  have hy'_eq : y' = 2 * x := by simpa [scaleTwo] using hy'
  have hmem : y / 2 ∈ setInv scaleTwo y := by
    change y ∈ scaleTwo (y / 2)
    simp only [scaleTwo, mem_singleton_iff]
    ring
  refine ⟨⟨y / 2, hmem⟩, ?_⟩
  calc infDist x (setInv scaleTwo y)
      ≤ dist x (y / 2) := infDist_le_dist_of_mem hmem
    _ = |x - y / 2| := Real.dist_eq x (y / 2)
    _ = (1 / 2) * |y - 2 * x| := by
        rw [show y - 2 * x = -2 * (x - y / 2) by ring, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
    _ = (1 / 2) * dist y y' := by rw [hy'_eq, Real.dist_eq]

example : HasLinearOpennessAt scaleTwo 0 0 (1 / 2) :=
  (has_metric_regularity_iff_linear_openness (by norm_num : (0 : ℝ) < 1 / 2)).mp
    scaleTwo_hasMetricRegularityAt

example : HasMetricRegularityAt (addSingleValued scaleTwo (fun x : ℝ ↦ x / 2)) 0 0 (2 / 3) := by
  have hclosed : ∃ R > 0, IsClosed (setGraph scaleTwo ∩ closedBall ((0 : ℝ), (0 : ℝ)) R) := by
    refine ⟨1, zero_lt_one, IsClosed.inter ?_ isClosed_closedBall⟩
    have : setGraph scaleTwo = {p : ℝ × ℝ | p.2 = 2 * p.1} := by
      ext ⟨x, y⟩; simp [setGraph, scaleTwo]
    rw [this]
    exact isClosed_eq continuous_snd (continuous_const.mul continuous_fst)
  have hreg := lyusternik_graves_metric_regularity (F := scaleTwo) (g := fun x : ℝ ↦ x / 2)
    (x₀ := 0) (y₀ := 0) (κ := 1 / 2) (L := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by simp [scaleTwo]) hclosed scaleTwo_hasMetricRegularityAt
    ⟨1, zero_lt_one, fun x₁ _ x₂ _ ↦ by
      simp only [Real.norm_eq_abs, Real.dist_eq]
      rw [show x₁ / 2 - x₂ / 2 = (1 / 2) * (x₁ - x₂) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  have hmod : (1 / 2 : ℝ) / (1 - (1 / 2) * (1 / 2)) = 2 / 3 := by norm_num
  have h0 : (0 : ℝ) + 0 / 2 = 0 := by norm_num
  rwa [h0, hmod] at hreg

example :
    ∀ yStar : StrongDual ℝ ℝ, 0 ∈ limitingCoderivative scaleTwo 0 0 yStar → yStar = 0 := by
  have hclosed : ∃ R > 0, IsClosed (setGraph scaleTwo ∩ closedBall ((0 : ℝ), (0 : ℝ)) R) := by
    refine ⟨1, zero_lt_one, IsClosed.inter ?_ isClosed_closedBall⟩
    have : setGraph scaleTwo = {p : ℝ × ℝ | p.2 = 2 * p.1} := by
      ext ⟨x, y⟩; simp [setGraph, scaleTwo]
    rw [this]
    exact isClosed_eq continuous_snd (continuous_const.mul continuous_fst)
  exact (metric_regularity_iff_coderivative_criterion (F := scaleTwo)
    (x₀ := 0) (y₀ := 0) (by simp [scaleTwo]) hclosed).mp
    ⟨1 / 2, by norm_num, scaleTwo_hasMetricRegularityAt⟩

/-! ## `2.17` witness: shifting half-lines in `ℝ` -/

private lemma halfline_setMosco :
    SetMoscoConverges (fun n : ℕ ↦ Ici (1 / ((n : ℝ) + 1))) (Ici (0 : ℝ)) := by
  refine ⟨fun φ x x₀ hφ hxφ hlim ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · have hlim_r : Tendsto x atTop (𝓝 x₀) :=
      (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hlim
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto h0 hlim_r (Eventually.of_forall hxφ)
  · refine ⟨fun n ↦ max x₀ (1 / ((n : ℝ) + 1)), ?_,
      Eventually.of_forall fun _ ↦ mem_Ici.mpr (le_max_right _ _)⟩
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmax : Tendsto (fun n : ℕ ↦ max x₀ (1 / ((n : ℝ) + 1))) atTop (𝓝 (max x₀ 0)) :=
      tendsto_const_nhds.max h0
    simpa [max_eq_left (mem_Ici.mp hx₀)] using hmax

example (x : ℝ) :
    Tendsto (fun n : ℕ ↦ metricProjection (Ici (1 / ((n : ℝ) + 1))) x) atTop
      (𝓝 (metricProjection (Ici (0 : ℝ)) x)) :=
  (mosco_set_iff_projection_strong_tendsto
    (fun _ ↦ nonempty_Ici) (fun _ ↦ isClosed_Ici) (fun _ ↦ convex_Ici _)
    nonempty_Ici isClosed_Ici (convex_Ici _)).mp halfline_setMosco x

/-! ## `2.18` witnesses on `ℝ` -/

private abbrev UnitSeg := Icc (0 : ℝ) 1

private instance : Nonempty UnitSeg := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩

example :
    let v : ℝ → ℝ := fun p ↦ ⨅ x : UnitSeg, p * (x : ℝ)
    let S₀ : Set UnitSeg := {x : UnitSeg | (0 : ℝ) * (x : ℝ) = v 0}
    S₀.Nonempty ∧
    Tendsto (fun t : ℝ ↦ (v (0 + t • (1 : ℝ)) - v 0) / t) (𝓝[>] 0)
      (𝓝 (sInf ((fun x : UnitSeg ↦ ((x : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1) '' S₀))) :=
  danskin_directional_value_sensitivity
    (f := fun (x : UnitSeg) (p : ℝ) ↦ p * (x : ℝ))
    (Df := fun (x : UnitSeg) (_ : ℝ) ↦ (x : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (p₀ := 0) (d := 1)
    (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    ⟨1, zero_lt_one, fun x p _ ↦ by
      simpa [mul_comm] using (hasFDerivAt_id p).mul_const (x : ℝ)⟩

example :
    ∃ δx > 0, ∃ δp > 0, ∀ p₁ ∈ ball (0 : ℝ) δp, ∀ p₂ ∈ ball (0 : ℝ) δp,
      ∀ x₁ ∈ {x : ℝ | 0 ∈ addSingleValued scaleTwo (fun _ ↦ p₁) x} ∩ ball (0 : ℝ) δx,
        ({x : ℝ | 0 ∈ addSingleValued scaleTwo (fun _ ↦ p₂) x}).Nonempty ∧
        infDist x₁ {x : ℝ | 0 ∈ addSingleValued scaleTwo (fun _ ↦ p₂) x} ≤
          ((1 / 2) * 1 / (1 - (1 / 2) * 0)) * dist p₁ p₂ := by
  have hclosed : ∃ R > 0, IsClosed (setGraph scaleTwo ∩ closedBall ((0 : ℝ), (0 : ℝ)) R) := by
    refine ⟨1, zero_lt_one, IsClosed.inter ?_ isClosed_closedBall⟩
    have : setGraph scaleTwo = {p : ℝ × ℝ | p.2 = 2 * p.1} := by
      ext ⟨x, y⟩; simp [setGraph, scaleTwo]
    rw [this]
    exact isClosed_eq continuous_snd (continuous_const.mul continuous_fst)
  exact parametric_ge_aubin_lipschitz_sensitivity
    (G := scaleTwo) (g := fun (_ p : ℝ) ↦ p)
    (x₀ := 0) (p₀ := 0) (κ := 1 / 2) (L_x := 0) (L_p := 1)
    (by norm_num) le_rfl zero_le_one (by norm_num)
    (by simp [scaleTwo]) (by simpa only [neg_zero] using hclosed)
    (by simpa using scaleTwo_hasMetricRegularityAt)
    ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simp⟩
    ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ p₁ _ p₂ _ ↦ by simp [Real.dist_eq]⟩

/-! ## Axiom checks (15 / 15 `@[main_result]` declarations) -/

#print axioms OptimizationDynamics.ConvexAnalysis.has_metric_regularity_iff_linear_openness
#print axioms OptimizationDynamics.ConvexAnalysis.strong_subregularity_stability_calm
#print axioms OptimizationDynamics.ConvexAnalysis.lyusternik_graves_metric_regularity
#print axioms OptimizationDynamics.ConvexAnalysis.mordukhovich_coderivative_necessary
#print axioms OptimizationDynamics.ConvexAnalysis.metric_regularity_iff_coderivative_criterion
#print axioms OptimizationDynamics.ConvexAnalysis.mosco_implies_epi_convergence
#print axioms OptimizationDynamics.ConvexAnalysis.mosco_iff_epi_of_finite_dim
#print axioms OptimizationDynamics.ConvexAnalysis.epi_convergence_argmin_stability
#print axioms OptimizationDynamics.ConvexAnalysis.mosco_argmin_weak_stability_reflexive
#print axioms OptimizationDynamics.ConvexAnalysis.mosco_set_iff_projection_strong_tendsto
#print axioms OptimizationDynamics.ConvexAnalysis.parametric_value_and_argmin_stability
#print axioms OptimizationDynamics.ConvexAnalysis.danskin_directional_value_sensitivity
#print axioms OptimizationDynamics.ConvexAnalysis.parametric_argmin_holder_half_stability
#print axioms OptimizationDynamics.ConvexAnalysis.parametric_argmin_lipschitz_strongly_convex
#print axioms OptimizationDynamics.ConvexAnalysis.parametric_ge_aubin_lipschitz_sensitivity

end OptimizationDynamicsTest.VariationalRegularitySensChecked
