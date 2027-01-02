/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OptimizationDynamics.Foundations.MeasureTheory.Integral.ContinuousHausdorffYoung
public import Mathlib.Tactic.NormNum

/-!
# Tests for Continuous Hausdorff–Young & Heisenberg–Pauli–Weyl Uncertainty Principle

Concrete checks on `EuclideanSpace ℝ (Fin 3)` (`d = 3`) and arbitrary finite-dim `E`:
1. Exact Gaussian saturation of Heisenberg uncertainty in `ℝ³` (`3 / (4 * π)`).
2. Continuous Hausdorff–Young inequality on `EuclideanSpace ℝ (Fin 3)` at `p = 1, q = ∞`,
   `p = 4/3, q = 4`, and `p = 2, q = 2` (exact constant `1`).
3. General `d`-D Heisenberg–Pauli–Weyl uncertainty principle on `EuclideanSpace ℝ (Fin 3)`.
-/

@[expose] public section

open Complex FourierTransform MeasureTheory Real SchwartzMap
open scoped ENNReal

namespace OptimizationDynamics.Test.Foundations.ContinuousHausdorffYoung

open OptimizationDynamics.Foundations.MeasureTheory.ContinuousHausdorffYoung

/-- **Exact Gaussian saturation of Heisenberg uncertainty in `ℝ³`** (`3 / (4 * π)`). -/
theorem heisenberg_gaussian_r3
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))] :
    let g : EuclideanSpace ℝ (Fin 3) → ℂ :=
      fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)
    𝓕 g = g ∧
    (3 : ℝ) / (4 * Real.pi) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖g x‖ ^ 2 =
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 * ‖g x‖ ^ 2) *
        Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
  have h := gaussian_heisenberg_eq (E := EuclideanSpace ℝ (Fin 3))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  simpa [hfin] using h

/-- **Heisenberg–Pauli–Weyl uncertainty in `ℝ³`** for any Schwartz function `f`. -/
theorem heisenberg_r3
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (3 : ℝ) / (4 * Real.pi) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖f x‖ ^ 2 ≤
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖ξ‖ ^ 2 * ‖𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) := by
  have h := heisenberg_uncertainty_innerProduct f
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  simpa [hfin] using h

/-- **Continuous Hausdorff–Young in `ℝ³`** at `p = 1, q = ∞`, `p = 4/3, q = 4`, and `p = 2, q = 2`
(exact constant `1` in all three regimes!). -/
theorem hausdorff_young_r3_triple
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    eLpNorm (𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊤ volume ≤
      eLpNorm (f : EuclideanSpace ℝ (Fin 3) → ℂ) 1 volume ∧
    eLpNorm (𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ)) 4 volume ≤
      eLpNorm (f : EuclideanSpace ℝ (Fin 3) → ℂ) (4 / 3) volume ∧
    eLpNorm (𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ)) 2 volume ≤
      eLpNorm (f : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume := by
  refine ⟨hausdorff_young_schwartz le_rfl (by norm_num) (by simp) f, ?_, ?_⟩
  · have hp1 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
    have hp2 : (4 / 3 : ℝ≥0∞) ≤ 2 := by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
    have hpq : (4 / 3 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 1 := by
      rw [ENNReal.inv_div (by norm_num) (by norm_num),
          show (4 : ℝ≥0∞)⁻¹ = 1 / 4 by rw [one_div], ← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    exact hausdorff_young_schwartz hp1 hp2 hpq f
  · have hpq : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
      rw [show (2 : ℝ≥0∞)⁻¹ = 1 / 2 by rw [one_div], ← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    exact hausdorff_young_schwartz (by norm_num) le_rfl hpq f

/-- **Full `L^{4/3} → L^4` Hausdorff–Young operator bound in `ℝ³`** on ALL of `Lp ℂ (4/3)`. -/
theorem hausdorff_young_lp_r3
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    (hp1 : (1 : ℝ≥0∞) ≤ 4 / 3) (hp2 : (4 / 3 : ℝ≥0∞) ≤ 2)
    (hpq : (4 / 3 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 1)
    [Fact ((1 : ℝ≥0∞) ≤ 4 / 3)] [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (f : Lp ℂ (4 / 3) (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    eLpNorm (fourierTransformLp hp1 hp2 hpq f) 4 volume ≤ eLpNorm f (4 / 3) volume :=
  hausdorff_young_lp hp1 hp2 hpq f

/-- **Full `H¹(ℝ³) ∩ {f | ‖x‖ f ∈ L²(ℝ³)}` Heisenberg–Pauli–Weyl uncertainty** (no Schwartz!). -/
theorem heisenberg_h1_r3
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {g : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : MemLp f 2 volume)
    (hx_f : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hfg : ∀ i, HasWeakDirDeriv (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3)) i) f (g i)) :
    (3 : ℝ) / (4 * Real.pi) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖f x‖ ^ 2 ≤
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin 3),
          ‖ξ‖ ^ 2 * ‖(𝓕 (hf.toLp f) : Lp ℂ 2 volume) ξ‖ ^ 2) := by
  have h := heisenberg_uncertainty_H1 hf hx_f hg hfg
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  simpa [hfin] using h

end OptimizationDynamics.Test.Foundations.ContinuousHausdorffYoung
