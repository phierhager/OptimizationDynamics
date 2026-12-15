/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.LpMinty
public import Mathlib.Probability.Distributions.Gaussian.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Non-surjectivity of the L∞ integral dual map

A Hahn–Banach extension of point evaluation gives a continuous functional
with no L¹ density for a finite atomless measure charging every open set.
-/

@[expose] public section

namespace OptimizationDynamics


open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology ENNReal

private theorem bc_toLinf_norm {μ : Measure ℝ} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : ℝ →ᵇ ℝ) : ‖BoundedContinuousFunction.toLp ⊤ μ ℝ f‖ = ‖f‖ := by
  let j := BoundedContinuousFunction.toLp (E := ℝ) ⊤ μ ℝ
  apply le_antisymm
  · have hj : ‖j‖ ≤ 1 := by
      simpa [j] using BoundedContinuousFunction.toLp_norm_le (E := ℝ) (𝕜 := ℝ)
        (p := (⊤ : ENNReal)) μ
    exact (j.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hj)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (j f))).2
    intro x
    have hl := ae_le_eLpNormEssSup (μ := μ) (f := j f)
    have hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ ‖j f‖ := by
      filter_upwards [hl, BoundedContinuousFunction.coeFn_toLp ⊤ μ ℝ f] with y hy hy'
      change (j f) y = f y at hy'
      rw [← hy']
      have hn : eLpNormEssSup (j f) μ ≠ ⊤ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (j f))]
        exact Lp.eLpNorm_ne_top (j f)
      simpa only [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (j f)),
        toReal_enorm] using
        ENNReal.toReal_mono hn hy
    by_contra! h
    let U : Set ℝ := {y | ‖j f‖ < ‖f y‖}
    have hU : IsOpen U := isOpen_lt continuous_const f.continuous.norm
    have hpos : μ U ≠ 0 := (hU.measure_pos μ ⟨x, h⟩).ne'
    have hzero : μ U = 0 := by
      have hh := ae_iff.mp hb
      simpa only [U, not_le] using hh
    exact hpos hzero

private noncomputable def endpointCone (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (1 - (n : ℝ) * |x|), by fun_prop⟩ 1 (by
      intro x y
      change dist (max 0 (1 - (n : ℝ) * |x|)) (max 0 (1 - (n : ℝ) * |y|)) ≤ 1
      rw [Real.dist_eq, abs_le]
      have h (z : ℝ) : max 0 (1 - (n : ℝ) * |z|) ≤ 1 :=
        max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
      exact ⟨by linarith [h y, le_max_left 0 (1 - (n : ℝ) * |x|)],
        by linarith [h x, le_max_left 0 (1 - (n : ℝ) * |y|)]⟩)

/-- On a finite atomless measure on `ℝ` charging every nonempty open set,
point evaluation on bounded continuous representatives extends to a functional
on `L∞` that no `L¹` density represents. -/
@[main_result, folklore]
theorem mintyIntegralMap_top_not_surjective (μ : Measure ℝ) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [NullSingletonClass μ] :
    ¬ Function.Surjective (mintyIntegralMap (ν := μ) (q := 1) (p := ⊤)) := by
  let j : (ℝ →ᵇ ℝ) →ₗᵢ[ℝ] Lp ℝ ⊤ μ :=
    ⟨(BoundedContinuousFunction.toLp ⊤ μ ℝ).toLinearMap, bc_toLinf_norm⟩
  let e := j.equivRange
  let ev : StrongDual ℝ (LinearMap.range j.toLinearMap) :=
    (BoundedContinuousFunction.evalCLM ℝ 0).comp
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨F, hF, _⟩ := exists_extension_norm_eq _ ev
  have hEval (f : ℝ →ᵇ ℝ) : F (BoundedContinuousFunction.toLp ⊤ μ ℝ f) = f 0 := by
    change F (j f) = f 0
    change F (e f : Lp ℝ ⊤ μ) = f 0
    rw [hF]
    change (e.symm (e f)) 0 = f 0
    rw [e.symm_apply_apply]
  intro hs
  obtain ⟨g, hg⟩ := hs F
  have hg1 : Integrable g μ := memLp_one_iff_integrable.mp (Lp.memLp g)
  have cone (n : ℕ) (x : ℝ) : endpointCone n x = max 0 (1 - (n : ℝ) * |x|) := rfl
  have hval (n : ℕ) : endpointCone n 0 = 1 := by simp [cone]
  have hi (n : ℕ) : (∫ x, g x * endpointCone n x ∂μ) = 1 := by
    rw [← hval n, ← hEval (endpointCone n), ← hg, mintyIntegralMap_apply]
    have he := BoundedContinuousFunction.coeFn_toLp ⊤ μ ℝ (endpointCone n)
    apply MeasureTheory.integral_congr_ae
    exact he.symm.mono (fun x hx ↦ congrArg (g x * ·) hx)
  have hlimit : Tendsto (fun n : ℕ ↦ ∫ x, g x * endpointCone n x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x ↦ g x * endpointCone n x) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖g x‖)
      (fun n ↦ hg1.aestronglyMeasurable.mul (endpointCone n).continuous.aestronglyMeasurable)
      hg1.norm
      (fun n ↦ ae_of_all _ (fun x ↦ by
        rw [norm_mul, cone, Real.norm_of_nonneg (le_max_left _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))))))
    simpa only [integral_zero] using h (by
      have ha : ∀ᵐ x ∂μ, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [ha] with x hx
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / |x|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hxn : 0 < |x| := abs_pos.mpr hx
      have hh : (1 / |x| : ℝ) ≤ n := hN.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hxn] at hh
      simp [cone, max_eq_left (sub_nonpos.mpr hh)])
  have hconst : Tendsto (fun n : ℕ ↦ ∫ x, g x * endpointCone n x ∂μ) atTop (𝓝 1) := by
    simpa only [hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  exact zero_ne_one (tendsto_nhds_unique hlimit hconst)

/-- A concrete example with a positive density relative to Lebesgue measure. -/
theorem mintyIntegralMap_top_not_surjective_gaussian :
    ¬ Function.Surjective
      (mintyIntegralMap (ν := ProbabilityTheory.gaussianReal 0 1) (q := 1) (p := ⊤)) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro U ho hn
    exact fun h ↦ (ho.measure_pos (volume : Measure ℝ) hn).ne'
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  exact mintyIntegralMap_top_not_surjective _

end OptimizationDynamics
