/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.LinearGrowth
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Basic
import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.Compact

/-! # Constructed global Filippov solutions from original field bounds

An almost-everywhere linear-growth bound on the original discontinuous field gives
all Marchaud conditions of its essential convexification. The proved inclusion
engine then constructs actual forward trajectories and their quantitative bounds.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Essential convexification retains the original a.e. linear-growth coefficient. -/
theorem norm_le_filippovSet_of_ae_linearGrowth {μ : Measure E} {f : E → E} {C : NNReal}
    (hbound : ∀ᵐ y ∂μ, ‖f y‖ ≤ (C : ℝ) * (1 + ‖y‖)) (x : E) {v : E}
    (hv : v ∈ filippovSet μ f x) : ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((C : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlocal : ∀ᵐ y ∂μ, y ∈ ball x δ → ‖f y‖ ≤ (C : ℝ) * (1 + ‖x‖) + ε := by
    filter_upwards [hbound] with y hy hyball
    have hnorm : ‖y‖ ≤ ‖x‖ + δ := by
      have hd : ‖y - x‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hyball
      linarith [norm_sub_norm_le y x]
    have hδeq : δ * ((C : ℝ) + 1) = ε :=
      div_mul_cancel₀ ε (by positivity)
    have hCδ : (C : ℝ) * δ ≤ ε := by nlinarith [hδ.le]
    calc ‖f y‖ ≤ (C : ℝ) * (1 + ‖y‖) := hy
      _ ≤ (C : ℝ) * (1 + (‖x‖ + δ)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hnorm 1) C.coe_nonneg
      _ ≤ (C : ℝ) * (1 + ‖x‖) + ε := by nlinarith
  have hvball := filippovSet_subset_closedBall_of_ae_local_bound hδ hlocal hv
  simpa only [mem_closedBall, dist_zero_right] using hvball

/-- **Original a.e. linear growth makes the essential convexification a Marchaud map.**
Positivity of open sets, native compact intersection, the closed-graph theorem, and
the existing compact-tube criterion derive all correspondence regularity conditions. -/
@[main_result, folklore]
theorem isMarchaudMap_filippovSet_of_ae_linearGrowth [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {f : E → E} {C : NNReal}
    (hbound : ∀ᵐ y ∂μ, ‖f y‖ ≤ (C : ℝ) * (1 + ‖y‖)) : IsMarchaudMap (filippovSet μ f) := by
  apply isMarchaudMap_of_isClosed_graph (C := C) ?_ (convex_filippovSet μ f)
    (isClosed_graph_filippovSet μ f)
    (fun x v hv ↦ norm_le_filippovSet_of_ae_linearGrowth hbound x hv)
  intro x
  let M : NNReal := ⟨(C : ℝ) * (2 + ‖x‖), by positivity⟩
  apply nonempty_filippovSet_of_ae_local_bound (M := M) zero_lt_one
  filter_upwards [hbound] with y hy hyball
  have hnorm : ‖y‖ ≤ ‖x‖ + 1 := by
    have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyball
    linarith [norm_sub_norm_le y x]
  change ‖f y‖ ≤ (C : ℝ) * (2 + ‖x‖)
  exact hy.trans (mul_le_mul_of_nonneg_left (by linarith) C.coe_nonneg)

/-- A forward Filippov solution uses native local absolute continuity and the original
essential-convexification inclusion a.e. This differs from [paperlib2026ag] by using
native curve regularity and explicit derivatives instead of an additional Bochner-AC predicate. -/
@[expose, cite paperlib2026ag "FilippovSolutions" (relation := adapted)]
def IsFilippovSolutionFrom (μ : Measure E) (f : E → E) (s : ℝ) (γ : ℝ → E) : Prop :=
  (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
    ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ filippovSet μ f (γ t)

/-- The solution condition consists of native local absolute continuity and explicit a.e.
derivatives in the essential convexification. -/
theorem isFilippovSolutionFrom_iff (μ : Measure E) (f : E → E) (s : ℝ) (γ : ℝ → E) :
    IsFilippovSolutionFrom μ f s γ ↔
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
        ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ filippovSet μ f (γ t) :=
  Iff.rfl

/-- Null modifications preserve all forward Filippov solutions. -/
theorem isFilippovSolutionFrom_congr_ae {μ : Measure E} {f g : E → E}
    (h : f =ᵐ[μ] g) (s : ℝ) (γ : ℝ → E) :
    IsFilippovSolutionFrom μ f s γ ↔ IsFilippovSolutionFrom μ g s γ := by
  simp only [IsFilippovSolutionFrom, filippovSet_congr_ae h]

/-- **Constructed global Filippov solutions from original a.e. linear growth.**
The original field may be discontinuous and need not be measurable. The measure must
be positive on nonempty open sets. No essential-convexification regularity, solution,
solution family, or trapping region is an input. -/
@[main_result, folklore]
theorem exists_global_filippov_solution [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {f : E → E} {C : NNReal}
    (hbound : ∀ᵐ y ∂μ, ‖f y‖ ≤ (C : ℝ) * (1 + ‖y‖)) (s : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ s = x₀ ∧ IsFilippovSolutionFrom μ f s γ ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ t ≥ s, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp ((C : ℝ) * (t - s)) := by
  have hf := isMarchaudMap_filippovSet_of_ae_linearGrowth hbound
  obtain ⟨γ, hγ, hAC, hLip, hnorm, hinc⟩ :=
    exists_marchaud_differential_inclusion_solution hf.upperHemicontinuous hf.nonempty
      hf.isClosed hf.convex (fun x v hv ↦ norm_le_filippovSet_of_ae_linearGrowth hbound x hv) s x₀
  exact ⟨γ, hγ, ⟨hAC, hinc⟩, hLip, hnorm⟩

/-- An actual curve selected from public proved Filippov existence. -/
@[expose, folklore]
noncomputable def filippovSolution [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {f : E → E} {C : NNReal}
    (hbound : ∀ᵐ y ∂μ, ‖f y‖ ≤ (C : ℝ) * (1 + ‖y‖)) (s : ℝ) (x₀ : E) : ℝ → E :=
  (exists_global_filippov_solution hbound s x₀).choose

/-- The selected actual curve has its initial value, native solution property, local
Lipschitz regularity and the norm envelope with the original growth coefficient. -/
theorem filippovSolution_spec [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {f : E → E} {C : NNReal}
    (hbound : ∀ᵐ y ∂μ, ‖f y‖ ≤ (C : ℝ) * (1 + ‖y‖)) (s : ℝ) (x₀ : E) :
    let γ := filippovSolution hbound s x₀
    γ s = x₀ ∧ IsFilippovSolutionFrom μ f s γ ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ t ≥ s, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp ((C : ℝ) * (t - s)) :=
  (exists_global_filippov_solution hbound s x₀).choose_spec

end ODE
