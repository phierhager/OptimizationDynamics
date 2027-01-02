/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.RieszThorinInterpolation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tests for Hadamard Three-Lines, Riesz–Thorin Interpolation & Hausdorff–Young

Sharp concrete verification:
1. **Hadamard Three-Lines on `ℂ × ℂ`** (vector-valued, sharpness of `M₀^(1-θ) * M₁^θ`):
   `F(z) = (e^z, 0)` achieves exact bound `1^(1-θ) * e^θ = e^θ`.
2. **Riesz–Thorin on a 2-point diagonal multiplier** (`M₀ = 2, M₁ = 8, θ = 1/2 ⇒ M_{1/2} = 4`).
3. **Hausdorff–Young on `ZMod 4`** at `p = 4/3, q = 4` (constant `4^(1/4) = √2`, normalized `1`).
-/

@[expose] public section

open Complex Filter MeasureTheory
open scoped ENNReal

namespace OptimizationDynamics.Test.Foundations.RieszThorinInterpolation

open OptimizationDynamics.Foundations.MeasureTheory.RieszThorinInterpolation

/-- Sharp vector-valued Hadamard Three-Lines test on `ℂ × ℂ`:
`F(z) = (e^z, 0)` satisfies `‖F z‖ ≤ 1` on `Re z = 0`, `‖F z‖ ≤ e` on `Re z = 1`,
and achieves exact bound `e^θ` at `z = θ ∈ [0, 1]`. -/
theorem hadamard_prod_sharp {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let F : ℂ → ℂ × ℂ := fun z ↦ (Complex.exp z, 0)
    ‖F (θ : ℂ)‖ ≤ (1 : ℝ) ^ (1 - θ) * (Real.exp 1) ^ θ ∧
    ‖F (θ : ℂ)‖ = Real.exp θ := by
  intro F
  have hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    (Complex.differentiable_exp.prodMk (differentiable_const (0 : ℂ))).diffContOnCl
  have hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨Real.exp 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change max ‖Complex.exp z‖ ‖(0 : ℂ)‖ ≤ Real.exp 1
    simp [Complex.norm_exp, Real.exp_le_exp.mpr hz.2, (Real.exp_pos 1).le]
  have h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1 := fun z hz ↦ by
    change max ‖Complex.exp z‖ ‖(0 : ℂ)‖ ≤ 1
    simp [Complex.norm_exp, hz]
  have h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ Real.exp 1 := fun z hz ↦ by
    change max ‖Complex.exp z‖ ‖(0 : ℂ)‖ ≤ Real.exp 1
    simp [Complex.norm_exp, hz, (Real.exp_pos 1).le]
  refine ⟨?_, ?_⟩
  · simpa using hadamard_three_lines hd hB h0 h1
      (z := (θ : ℂ)) (by simpa using hθ0) (by simpa using hθ1)
  · change max ‖Complex.exp (θ : ℂ)‖ ‖(0 : ℂ)‖ = Real.exp θ
    simp [Complex.norm_exp, (Real.exp_pos θ).le]

/-- Sharp Riesz–Thorin diagonal-multiplier test: `T(x₀, x₁) = (2 x₀, 8 x₁)` on weighted
2-point space giving `M₀ = 2, M₁ = 8, θ = 1/2 ⇒ M_{1/2} = 4`! -/
theorem riesz_thorin_diag_2_8 (f : SimpleFunc (Fin 2) ℂ) :
    let : MeasurableSpace (Fin 2) := ⊤
    let μ : Measure (Fin 2) := Measure.dirac 0 + (16 : ℝ≥0∞) • Measure.dirac 1
    let ν : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1
    let T : SimpleFunc (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun g i ↦ if i = 0 then (2 : ℂ) * g 0 else (8 : ℂ) * g 1
        map_add' := fun g₁ g₂ ↦ by ext i; dsimp; split_ifs <;> simp [mul_add]
        map_smul' := fun c g ↦ by ext i; dsimp; split_ifs <;> simp [mul_left_comm] }
    eLpNorm (T f) 2 ν ≤ ENNReal.ofReal 4 * eLpNorm f 2 μ := by
  let : MeasurableSpace (Fin 2) := ⊤
  have : DiscreteMeasurableSpace (Fin 2) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Fin 2) := Measure.dirac 0 + (16 : ℝ≥0∞) • Measure.dirac 1
  let ν : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1
  let T : SimpleFunc (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun g i ↦ if i = 0 then (2 : ℂ) * g 0 else (8 : ℂ) * g 1
      map_add' := fun g₁ g₂ ↦ by ext i; dsimp; split_ifs <;> simp [mul_add]
      map_smul' := fun c g ↦ by ext i; dsimp; split_ifs <;> simp [mul_left_comm] }
  have h2_enorm : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; norm_num
  have h8_enorm : ‖(8 : ℂ)‖ₑ = 8 := by rw [← ofReal_norm]; norm_num
  have hT0 : ∀ g : SimpleFunc (Fin 2) ℂ, eLpNorm (T g) 1 ν ≤ ENNReal.ofReal 2 * eLpNorm g 1 μ := by
    intro g
    rw [eLpNorm_one_eq_lintegral_enorm (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm g.aestronglyMeasurable]
    simp only [ν, μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      T, LinearMap.coe_mk, AddHom.coe_mk, ite_true, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, enorm_mul]
    rw [mul_add, ← mul_assoc]
    refine add_le_add ?_ ?_
    · rw [h2_enorm, show ENNReal.ofReal 2 = 2 by norm_num]
    · rw [h8_enorm, show ENNReal.ofReal 2 = 2 by norm_num]
      exact mul_le_mul_left (by norm_num) _
  have hT1 : ∀ g : SimpleFunc (Fin 2) ℂ, eLpNorm (T g) ⊤ ν ≤ ENNReal.ofReal 8 * eLpNorm g ⊤ μ := by
    intro g
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_exponent_top g.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ ?_
    have h0_le : ‖g 0‖ₑ ≤ eLpNormEssSup g μ := by
      have hae : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNormEssSup g μ := ae_le_eLpNormEssSup
      have hnot : μ {0} ≠ 0 := by simp [μ, Measure.add_apply]
      by_contra hlt; push Not at hlt
      exact hnot (measure_mono_null (fun x hx ↦ by subst hx; exact not_le_of_gt hlt)
        (ae_iff.mp hae))
    have h1_le : ‖g 1‖ₑ ≤ eLpNormEssSup g μ := by
      have hae : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNormEssSup g μ := ae_le_eLpNormEssSup
      have hnot : μ {1} ≠ 0 := by simp [μ, Measure.add_apply, Measure.smul_apply]
      by_contra hlt; push Not at hlt
      exact hnot (measure_mono_null (fun x hx ↦ by subst hx; exact not_le_of_gt hlt)
        (ae_iff.mp hae))
    refine Eventually.of_forall fun i ↦ ?_
    fin_cases i
    · change ‖(2 : ℂ) * g 0‖ₑ ≤ ENNReal.ofReal 8 * eLpNormEssSup g μ
      rw [enorm_mul, h2_enorm, show ENNReal.ofReal 8 = 8 by norm_num]
      exact mul_le_mul' (by norm_num) h0_le
    · change ‖(8 : ℂ) * g 1‖ₑ ≤ ENNReal.ofReal 8 * eLpNormEssSup g μ
      rw [enorm_mul, h8_enorm, show ENNReal.ofReal 8 = 8 by norm_num]
      exact mul_le_mul_right h1_le _
  have h2eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 1 / 2) * (1 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (1 / 2) * (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, inv_one, mul_one,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hrt := riesz_thorin_simple (μ := μ) (ν := ν) (p := 2) (q := 2) (θ := 1 / 2)
    le_rfl le_top le_rfl le_top (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h2eq h2eq T (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable) hT0 hT1 f
  have hconst : (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (8 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num),
        show (2 : ℝ) * 8 = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rwa [hconst] at hrt

/-- **Hausdorff–Young on `ZMod 4`** at `p = 4/3, q = 4` (unnormalized constant `√2` and
normalized constant `1`)! -/
theorem hausdorff_young_zmod4 (f : ZMod 4 → ℂ) :
    let : MeasurableSpace (ZMod 4) := ⊤
    let : MeasurableSpace (AddChar (ZMod 4) ℂ) := ⊤
    eLpNorm (finDFT f) 4 Measure.count ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm f (4 / 3) Measure.count ∧
    eLpNorm (finDFT f) 4 ((4 : ℝ≥0∞)⁻¹ • Measure.count) ≤
      eLpNorm f (4 / 3) Measure.count := by
  let : MeasurableSpace (ZMod 4) := ⊤
  have : DiscreteMeasurableSpace (ZMod 4) := ⟨fun _ ↦ trivial⟩
  let : MeasurableSpace (AddChar (ZMod 4) ℂ) := ⊤
  have : DiscreteMeasurableSpace (AddChar (ZMod 4) ℂ) := ⟨fun _ ↦ trivial⟩
  have hp1 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  have hp2 : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
  have hpq : (4 / 3 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 1 := by
    rw [ENNReal.inv_div (by norm_num) (by norm_num),
        show (4 : ℝ≥0∞)⁻¹ = 1 / 4 by rw [one_div], ← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have h1 := hausdorff_young_finite_abelian hp1 hp2 hpq f
  have h2 := hausdorff_young_finite_abelian_normalized hp1 hp2 hpq f
  have hcard : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  have hconst : (4 : ℝ) ^ (1 - 1 / ((4 / 3 : ℝ≥0∞).toReal)) = Real.sqrt 2 := by
    have h43 : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by
      rw [ENNReal.toReal_div]; norm_num
    rw [h43, show (1 : ℝ) - 1 / (4 / 3) = 1 / 4 by norm_num,
        Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hcard, Nat.cast_ofNat, hconst] at h1
  rw [hcard, Nat.cast_ofNat] at h2
  exact ⟨h1, h2⟩

end OptimizationDynamics.Test.Foundations.RieszThorinInterpolation
