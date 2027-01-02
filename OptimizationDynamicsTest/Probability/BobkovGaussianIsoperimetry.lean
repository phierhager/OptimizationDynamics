/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BobkovGaussianIsoperimetry

/-! # Tests for Bobkov (1997) & Borell–Sudakov–Tsirelson Gaussian Isoperimetry

Verifies exact values, equality cases, and sharp instantiations:
1. Exact profile value `I(1 / 2) = (√(2 π))⁻¹` and differential equation `I(p) * I''(p) = -1`.
2. Half-space equality witness (`d = 1` and `d = 2`): `H = {x | x₀ ≤ a}` achieves **exact
   equality** `Φ(Φ⁻¹(γ_d(H)) + r) = γ_d(H^r)`.
3. Exact equality for Bobkov's `d = 2` functional inequality on `f(x) = Φ(a * x₀ + c)`.
4. Discrete hypercube Bobkov inequality on dictator (`n = 3`) and 3-variable majority (`I(1/2)`).
5. Gaussian median Lipschitz concentration on the coordinate projection `x ↦ x₀` (`d = 2`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.Probability.TalagrandKKLFriedgut
open OptimizationDynamics.Probability.BobkovGaussianIsoperimetry
open scoped BigOperators NNReal

namespace OptimizationDynamicsTest.Probability.BobkovGaussianIsoperimetry

/-- Exact profile value and ODE identity at `p = 1 / 2`. -/
theorem profile_half_and_ode :
    gaussIsoProfile (1 / 2) = (Real.sqrt (2 * Real.pi))⁻¹ ∧
    gaussIsoProfile (1 / 2) * (-1 / gaussIsoProfile (1 / 2)) = -1 :=
  ⟨gaussIsoProfile_half, gaussIsoProfile_mul_secondDeriv (by norm_num)⟩

/-- Exact equality of `gaussian_isoperimetry_halfspace` on a 1D half-line `{x | x 0 ≤ a}`. -/
theorem halfspace_1d_eq (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let H : Set (Fin 1 → ℝ) := {x | x 0 ≤ a}
    stdGaussCDF (stdGaussInvCDF ((gaussianRealPi 1).real H) + r) =
      (gaussianRealPi 1).real (euclThickening H r) := by
  intro H
  have hproj : ∀ t : ℝ, (gaussianRealPi 1).real {x : Fin 1 → ℝ | x 0 ≤ t} = stdGaussCDF t :=
    fun t ↦ by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin 1 ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
      have hpre : e.symm ⁻¹' {x : Fin 1 → ℝ | x 0 ≤ t} = Set.Iic t ×ˢ Set.univ := by
        ext ⟨s, w⟩; simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [gaussianRealPi, Measure.real, ← hmp.measure_preimage
        (isClosed_le (continuous_apply 0) continuous_const).measurableSet.nullMeasurableSet,
        hpre, Measure.prod_prod, measure_univ, mul_one, ← Measure.real, stdGaussCDF_eq_gaussianReal]
  have hthick : euclThickening H r = {x : Fin 1 → ℝ | x 0 ≤ a + r} := by
    ext x; constructor
    · rintro ⟨y, hy, hdy⟩
      have : |x 0 - y 0| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt (by simp)).trans hdy
      have hy0 : y 0 ≤ a := hy
      change x 0 ≤ a + r
      linarith [(abs_le.mp this).2]
    · intro hx
      refine ⟨fun _ ↦ min (x 0) a, show min (x 0) a ≤ a from min_le_right _ _, ?_⟩
      unfold euclDist; simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      by_cases h : x 0 ≤ a
      · rw [min_eq_left h, sub_self, abs_zero]; exact hr
      · rw [min_eq_right (le_of_not_ge h), abs_of_pos (by linarith)]
        have hx0 : x 0 ≤ a + r := hx
        linarith
  rw [hproj a, hthick, hproj (a + r), stdGaussInvCDF_CDF]

/-- Exact equality of `gaussian_isoperimetry_halfspace` on a 2D half-space `{x | x 0 ≤ a}`. -/
theorem halfspace_2d_eq (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let H : Set (Fin 2 → ℝ) := {x | x 0 ≤ a}
    stdGaussCDF (stdGaussInvCDF ((gaussianRealPi 2).real H) + r) =
      (gaussianRealPi 2).real (euclThickening H r) := by
  intro H
  have hproj : ∀ t : ℝ, (gaussianRealPi 2).real {x : Fin 2 → ℝ | x 0 ≤ t} = stdGaussCDF t :=
    fun t ↦ by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin 2 ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
      have hpre : e.symm ⁻¹' {x : Fin 2 → ℝ | x 0 ≤ t} = Set.Iic t ×ˢ Set.univ := by
        ext ⟨s, w⟩; simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [gaussianRealPi, Measure.real, ← hmp.measure_preimage
        (isClosed_le (continuous_apply 0) continuous_const).measurableSet.nullMeasurableSet,
        hpre, Measure.prod_prod, measure_univ, mul_one, ← Measure.real, stdGaussCDF_eq_gaussianReal]
  have hthick : euclThickening H r = {x : Fin 2 → ℝ | x 0 ≤ a + r} := by
    ext x; constructor
    · rintro ⟨y, hy, hdy⟩
      have : |x 0 - y 0| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]
        refine (Real.sqrt_le_sqrt ?_).trans hdy
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - y i)) (Finset.mem_univ 0)
      have hy0 : y 0 ≤ a := hy
      change x 0 ≤ a + r
      linarith [(abs_le.mp this).2]
    · intro hx
      refine ⟨Function.update x 0 (min (x 0) a),
        show Function.update x 0 (min (x 0) a) 0 ≤ a by simp, ?_⟩
      unfold euclDist
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp only [Function.update_self, Real.sqrt_sq_eq_abs]
        by_cases h : x 0 ≤ a
        · rw [min_eq_left h, sub_self, abs_zero]; exact hr
        · rw [min_eq_right (le_of_not_ge h), abs_of_pos (by linarith)]
          have hx0 : x 0 ≤ a + r := hx
          linarith
      · intro i _ hi; simp [Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hproj a, hthick, hproj (a + r), stdGaussInvCDF_CDF]

/-- Exact 2D Bobkov functional equality on `f(x) = Φ(a * x₀ + c)`. -/
theorem bobkov_2d_cdf_eq (a c : ℝ) :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ stdGaussCDF (a * x 0 + c)
    let f' : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦
      if i = 0 then a * stdGaussPDF (a * x 0 + c) else 0
    gaussIsoProfile (∫ x, f x ∂(gaussianRealPi 2)) =
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + ∑ i : Fin 2, (f' i x) ^ 2)
        ∂(gaussianRealPi 2) :=
  bobkov_gaussian_cdf_linear_eq (by norm_num) a c

/-- Discrete hypercube Bobkov isoperimetry on the 3-bit dictator `A = {x | x 0 = true}`. -/
theorem bobkov_cube_dictator3 :
    let A : Set (Fin 3 → Bool) := {x | x 0 = true}
    gaussIsoProfile ((uniformBoolPi 3).real A) ≤
      (1 / 2) * ∫ x, Real.sqrt ((Finset.univ.filter
        (fun i : Fin 3 ↦ (x ∈ A) ≠ (Function.update x i (!x i) ∈ A))).card : ℝ)
        ∂(uniformBoolPi 3) := by
  intro A
  convert bobkov_hypercube_set_isoperimetry A

/-- Discrete hypercube Bobkov functional inequality on 3-bit majority (`{0, 1}`-valued). -/
theorem bobkov_cube_maj3 :
    let f : (Fin 3 → Bool) → ℝ := fun x ↦
      if (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) ≥ (2 : ℕ) then
        1
      else
        0
    gaussIsoProfile (∫ x, f x ∂(uniformBoolPi 3)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 +
        ∑ i : Fin 3, (discreteDeriv 3 i f x) ^ 2) ∂(uniformBoolPi 3) :=
  bobkov_hypercube_ineq 3 fun x ↦ by split_ifs <;> norm_num

/-- Bobkov Lipschitz functional inequality on non-differentiable `f(x) = max 0 (min 1 (x 0))`. -/
theorem bobkov_lipschitz_clamp2 :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ max 0 (min 1 (x 0))
    gaussIsoProfile (∫ x, f x ∂(gaussianRealPi 2)) ≤
      ∫ x, Real.sqrt ((gaussIsoProfile (f x)) ^ 2 + 1 ^ 2) ∂(gaussianRealPi 2) := by
  intro f
  refine bobkov_gaussian_functional_ineq_lipschitz 2 zero_le_one
    (fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    fun x y ↦ ?_
  have h1 : |f x - f y| ≤ |x 0 - y 0| := by
    dsimp only [f]
    refine (abs_max_sub_max_le_max 0 (min 1 (x 0)) 0 (min 1 (y 0))).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max 1 (x 0) 1 (y 0)).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine h1.trans ?_
  rw [one_mul, ← Real.sqrt_sq_eq_abs]; unfold euclDist
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - y i)) (Finset.mem_univ 0))

/-- Gaussian median concentration applied to the 1-Lipschitz coordinate projection `x ↦ x₀`. -/
theorem gaussian_conc_proj2 {r : ℝ} (hr : 0 ≤ r) :
    (gaussianRealPi 2).real {x : Fin 2 → ℝ | r < x 0} ≤ 1 - stdGaussCDF r := by
  have hlip : ∀ x y : Fin 2 → ℝ, |x 0 - y 0| ≤ 1 * euclDist x y := fun x y ↦ by
    rw [one_mul, ← Real.sqrt_sq_eq_abs]; unfold euclDist
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i - y i)) (Finset.mem_univ 0))
  have hmed : (1 / 2 : ℝ) ≤ (gaussianRealPi 2).real {x : Fin 2 → ℝ | x 0 ≤ 0} := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin 2 ↦ gaussianReal 0 (1 : ℝ≥0)) 0).symm e
    have hpre : e.symm ⁻¹' {x : Fin 2 → ℝ | x 0 ≤ 0} = Set.Iic 0 ×ˢ Set.univ := by
      ext ⟨s, w⟩; simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [gaussianRealPi, Measure.real, ← hmp.measure_preimage
      (isClosed_le (continuous_apply 0) continuous_const).measurableSet.nullMeasurableSet,
      hpre, Measure.prod_prod, measure_univ, mul_one, ← Measure.real,
      ← stdGaussCDF_eq_gaussianReal, stdGaussCDF_zero]
  simpa using gaussian_lipschitz_concentration 2 one_pos hr hlip hmed

end OptimizationDynamicsTest.Probability.BobkovGaussianIsoperimetry
