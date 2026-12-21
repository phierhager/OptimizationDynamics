/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.Transport.GaussianBrenier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Independent original Gaussian Brenier calculations

Given source N(1,4) and target N(-2,9), the actual affine convex-gradient graph
costs 10. A reflected graph has the same given target and costs 34; the native
independent product costs 22. The original-data constructor is forced to return
the explicit optimal map almost everywhere. A zero-variance target is included.
A zero-variance source cannot map to a nondegenerate Gaussian target.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set OptimizationDynamics.Transport.Gaussian
open scoped NNReal ENNReal
namespace OptimizationDynamicsTest.GaussianBrenier

def μ : Measure ℝ := gaussianReal 1 ((2 : ℝ≥0) ^ 2)
def ν : Measure ℝ := gaussianReal (-2) ((3 : ℝ≥0) ^ 2)
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
instance : IsProbabilityMeasure ν := by unfold ν; infer_instance

def positiveMap : ℝ → ℝ := affine (3 / 2) (-7 / 2)
def reflectedMap : ℝ → ℝ := affine (-3 / 2) (-1 / 2)
def positivePlan : Measure (ℝ × ℝ) := μ.map (fun x ↦ (x, positiveMap x))
def reflectedPlan : Measure (ℝ × ℝ) := μ.map (fun x ↦ (x, reflectedMap x))

theorem positive_marginal : μ.map positiveMap = ν := by
  have h := gaussian_affine_map 1 (-2) 2 3 (by norm_num)
  norm_num [μ, ν, positiveMap] at h ⊢
  exact h

theorem reflected_marginal : μ.map reflectedMap = ν := by
  unfold μ ν reflectedMap
  rw [map_affine]
  congr 1
  · norm_num
  · apply NNReal.coe_injective
    norm_num

theorem positive_coupling : IsCoupling positivePlan μ ν := by
  have h := isCoupling_map_prodMk μ (T := positiveMap)
    (measurable_affine (3 / 2) (-7 / 2)).aemeasurable
  rw [positive_marginal] at h
  exact h

theorem reflected_coupling : IsCoupling reflectedPlan μ ν := by
  have h := isCoupling_map_prodMk μ (T := reflectedMap)
    (measurable_affine (-3 / 2) (-1 / 2)).aemeasurable
  rw [reflected_marginal] at h
  exact h

theorem optimal_value : wassersteinTwoCost μ ν = 10 := by
  have h := wassersteinTwoCost_gaussian (m₁ := 1) (m₂ := -2) (s := 2) (t := 3) (by norm_num)
  norm_num [μ, ν] at h ⊢
  exact h

theorem positive_cost : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂positivePlan) = 10 := by
  have h := graph_cost (m₁ := 1) (m₂ := -2) (s := 2) (t := 3) (by norm_num)
  norm_num [μ, positivePlan, positiveMap] at h ⊢
  exact h

theorem reflected_cost : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂reflectedPlan) = 34 := by
  unfold reflectedPlan
  rw [integral_map (φ := fun x : ℝ ↦ (x, reflectedMap x))
    (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
    (measurable_id.prodMk (measurable_affine _ _)).aemeasurable (by fun_prop)]
  have he : (fun x : ℝ ↦ (x - reflectedMap x) ^ 2) =
      (fun x : ℝ ↦ ((5 / 2) * x + 1 / 2) ^ 2) := by
    funext x
    simp only [reflectedMap, affine]
    ring
  change (∫ x, (x - reflectedMap x) ^ 2 ∂μ) = _
  rw [he]
  unfold μ
  rw [integral_affine_sq]
  norm_num

theorem independent_cost : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂μ.prod ν) = 22 := by
  rw [integral_prod _ (integrable_cost (isCoupling_prod μ ν))]
  have hi (x : ℝ) : (∫ y, (x - y) ^ 2 ∂ν) = (x + 2) ^ 2 + 9 := by
    have he : (fun y : ℝ ↦ (x - y) ^ 2) = (fun y : ℝ ↦ ((-1) * y + x) ^ 2) := by
      funext y
      ring
    rw [he]
    unfold ν
    rw [integral_affine_sq]
    norm_num
    ring
  simp_rw [hi]
  have hf : Integrable (fun x : ℝ ↦ (x + 2) ^ 2) μ := by
    exact ((memLp_id_gaussianReal' (μ := (1 : ℝ)) (v := (2 : ℝ≥0) ^ 2)
      2 (by norm_num)).add (memLp_const (2 : ℝ))).integrable_sq
  rw [integral_add hf (integrable_const _)]
  have he : (∫ x : ℝ, (x + 2) ^ 2 ∂μ) = 13 := by
    have h := integral_affine_sq 1 2 1 2
    norm_num [μ] at h ⊢
    exact h
  rw [he]
  norm_num

example : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂reflectedPlan) -
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂positivePlan) = 24 ∧
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂μ.prod ν) -
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂positivePlan) = 12 := by
  norm_num [positive_cost, reflected_cost, independent_cost]

example : (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂positivePlan) = wassersteinTwoCost μ ν ∧
    (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂reflectedPlan) > wassersteinTwoCost μ ν := by
  rw [lintegral_cost positive_coupling, lintegral_cost reflected_coupling,
    positive_cost, reflected_cost, optimal_value]
  norm_num

example (π : Measure (ℝ × ℝ)) (hπ : IsCoupling π μ ν)
    (hcost : (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = 10) : π = positivePlan := by
  have ho : (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂π) = wassersteinTwoCost μ ν := by
    rw [optimal_value]
    exact hcost
  have h := (optimal_plan_iff hπ (by norm_num)).mp ho
  norm_num [μ, positivePlan, positiveMap] at h ⊢
  exact h

example : ∃ (T Φ : ℝ → ℝ), ConvexOn ℝ univ Φ ∧
    (∀ x, HasGradientAt Φ (T x) x) ∧ μ.map T = ν ∧ T =ᵐ[μ] positiveMap := by
  obtain ⟨T, Φ, _, hT, hΦ, hgrad, hmap, hcost, _⟩ := exists_brenier 1 (-2) 2 3 (by norm_num)
  refine ⟨T, Φ, hΦ, hgrad, hmap, ?_⟩
  have h := optimal_map_unique_ae T hT.measurable (by norm_num) hmap hcost
  norm_num [μ, positiveMap] at h ⊢
  exact h

example : gaussianReal 1 ((2 : ℝ≥0) ^ 2) ≪ volume := gaussian_source_ac 1 2 (by norm_num)

example : wassersteinTwoCost μ (gaussianReal 5 ((0 : ℝ≥0) ^ 2)) = 20 := by
  have h := wassersteinTwoCost_gaussian (m₁ := 1) (m₂ := 5) (s := 2) (t := 0) (by norm_num)
  norm_num [μ] at h ⊢
  exact h

example : ∃ (T Φ : ℝ → ℝ), ConvexOn ℝ univ Φ ∧
    (∀ x, HasGradientAt Φ (T x) x) ∧ μ.map T = Measure.dirac 5 ∧ T =ᵐ[μ] (fun _ ↦ 5) := by
  obtain ⟨T, Φ, _, hT, hΦ, hgrad, hmap, hcost, _⟩ := exists_brenier 1 5 2 0 (by norm_num)
  refine ⟨T, Φ, hΦ, hgrad, by simpa [μ] using hmap, ?_⟩
  have h := optimal_map_unique_ae T hT.measurable (by norm_num) hmap hcost
  have he : affine 0 5 = (fun _ : ℝ ↦ 5) := by funext x; simp [affine]
  norm_num [μ] at h ⊢
  rw [he] at h
  exact h

example (S : ℝ → ℝ) (hS : Measurable S) :
    (gaussianReal 1 0).map S ≠ ν := by
  let : NullSingletonClass ν := by
    unfold ν
    exact nullSingletonClass_gaussianReal (by norm_num)
  intro h
  have he := congrArg (fun ρ : Measure ℝ ↦ ρ {S 1}) h
  have hl : ((gaussianReal 1 0).map S) {S 1} = 1 := by
    rw [gaussianReal_zero_var, Measure.map_dirac' hS]
    simp
  rw [hl, measure_singleton] at he
  norm_num at he

end OptimizationDynamicsTest.GaussianBrenier
