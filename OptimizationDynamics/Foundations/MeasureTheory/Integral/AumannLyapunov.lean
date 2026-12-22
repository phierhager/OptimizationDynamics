/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OptimizationDynamics.Foundations.MeasureTheory.Integral.Lyapunov

/-!
# Nonatomic convexity of the raw Aumann integral

For a finite intrinsically atomless source measure and any finite-dimensional real normed
target, the raw Aumann integral is convex even when the fibers are nonconvex. Two actual
integrable selections are glued on a constructed Lyapunov splitting set. No correspondence
measurability, closedness, integrable envelope, or supplied selection is assumed.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace OptimizationDynamics.Correspondence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Set E}

/-- **Richter–Aumann nonatomic convexity.** Every raw Aumann integral in a finite-dimensional
real normed target is convex over a finite intrinsically atomless measure. No regularity
or convexity of the fibers, scalar bound, or supplied integrable selection is required. -/
@[main_result, folklore]
theorem convex_aumannIntegral_of_isAtomless (hμ : IsAtomless μ) :
    Convex ℝ (aumannIntegral μ M) := by
  classical
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb hab
  obtain ⟨B, _, hB, hsplit⟩ := exists_subset_setIntegral_eq_smul hμ (hf.1.sub hg.1)
    MeasurableSet.univ ha (by linarith)
  rw [setIntegral_univ] at hsplit
  refine ⟨B.piecewise f g, piecewise_mem_integrableSelections hB.nullMeasurableSet hf hg, ?_⟩
  change (∫ ω, B.piecewise f g ω ∂μ) = a • (∫ ω, f ω ∂μ) + b • (∫ ω, g ω ∂μ)
  have heq : B.piecewise f g = fun ω ↦ g ω + B.indicator (fun ω ↦ f ω - g ω) ω := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [heq]
  change (∫ ω, (g + B.indicator (f - g)) ω ∂μ) =
    a • (∫ ω, f ω ∂μ) + b • (∫ ω, g ω ∂μ)
  rw [integral_add' hg.1 ((hf.1.sub hg.1).indicator hB), integral_indicator hB,
    hsplit, integral_sub' hf.1 hg.1]
  have hb' : b = 1 - a := by linarith
  rw [hb']
  module

omit [IsFiniteMeasure μ] in
/-- **Finite constant-fiber convexification.** On an atomless probability space, the raw
Aumann integral of a finite constant set is its convex hull. Every hull point is an actual
selection integral, including in non-Euclidean finite-dimensional normed targets. -/
@[main_result, folklore]
theorem aumannIntegral_const_finite_of_isAtomless [IsProbabilityMeasure μ]
    (hμ : IsAtomless μ) {K : Set E} (hK : K.Finite) :
    aumannIntegral μ (fun _ ↦ K) = convexHull ℝ K := by
  apply Subset.antisymm
  · have h := aumannIntegral_subset_closedConvexHull (μ := μ) (M := fun _ ↦ K)
      (Eventually.of_forall fun _ ↦ subset_rfl)
    rwa [closedConvexHull_eq_closure_convexHull, (hK.isClosed_convexHull ℝ).closure_eq] at h
  · exact convexHull_min (subset_aumannIntegral (Eventually.of_forall fun _ ↦ subset_rfl))
      (convex_aumannIntegral_of_isAtomless hμ)

end OptimizationDynamics.Correspondence
