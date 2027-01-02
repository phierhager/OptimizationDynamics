/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Regression tests for Marcinkiewicz interpolation and Hardy–Littlewood maximal theorem

Verifies:
1. Doubling-space `hlMax_weak_one_one_addHaar` and `hlMax_strong_lp_addHaar` on `Fin 2 → ℝ` and
   `Fin 3 → ℝ` (at `p = 2`, complex-valued functions `F = ℂ`, exact constant `D = 3^d`).
2. Sharp `p = 1` failure witness on `ℝ`: `f = 1_{[0, 1]} ∈ L¹(ℝ)` satisfies
   `hlMax volume f x ≥ 1 / (2 (x + 1))` for all `x ≥ 1`, hence `∫⁻ x, hlMax volume f x = ⊤`.
3. Direct `marcinkiewicz_interpolation` instantiation at `(p₀, p, p₁) = (1, 2, 4)` for the
   identity operator on any measure space `(α, μ)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz

section HardyLittlewoodTests

/-- Concrete `d = 2`, `p = 2`, complex-valued Hardy–Littlewood maximal bound (`D = 9`). -/
example {f : (Fin 2 → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, hlMax volume f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (2 * (2 / (2 - 1 : ℝ)) ^ (1 / (2 : ℝ)) * (9 : ℝ) ^ (1 / (2 : ℝ))) *
        eLpNorm f (ENNReal.ofReal 2) volume := by
  have h := hlMax_strong_lp_addHaar (E := Fin 2 → ℝ) (F := ℂ) volume (p := 2) (by norm_num) hf
  rw [Module.finrank_pi_fintype] at h
  norm_num at h ⊢
  exact h

/-- Concrete `d = 3` weak `(1, 1)` Hardy–Littlewood bound (`D = 27`). -/
example (f : (Fin 3 → ℝ) → ℂ) (t : ℝ≥0∞) :
    t * volume {x : Fin 3 → ℝ | t < hlMax volume f x} ≤
      ENNReal.ofReal 27 * ∫⁻ y, ‖f y‖ₑ := by
  have h := hlMax_weak_one_one_addHaar (E := Fin 3 → ℝ) (F := ℂ) volume f t
  rw [Module.finrank_pi_fintype] at h
  norm_num at h ⊢
  exact h

/-- **Sharp `p = 1` failure witness on `ℝ`**: `f = 1_{[0, 1]} ∈ L¹(ℝ)` has `∫⁻ ‖f‖ₑ = 1 < ⊤`,
yet `∫⁻ x, hlMax volume f x = ⊤` (showing `1 < p` in `hlMax_strong_lp` is strictly sharp). -/
theorem hlMax_l1_not_integrable_real :
    let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 1
    (∫⁻ x : ℝ, ‖f x‖ₑ = 1) ∧ (∫⁻ x : ℝ, hlMax volume f x = ⊤) := by
  intro f
  constructor
  · have h1 : (fun x : ℝ ↦ ‖f x‖ₑ) = (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞) := by
      funext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [f, hx]
    rw [h1, lintegral_indicator measurableSet_Icc, setLIntegral_const]
    simp [Real.volume_Icc]
  · have hpt : ∀ x ∈ Ioi (1 : ℝ), ENNReal.ofReal ((2 * (x + 1))⁻¹) ≤ hlMax volume f x := by
      intro x hx
      have hx1 : 1 < x := hx
      have hr : 0 < x + 1 := by linarith
      have hsub : Icc (0 : ℝ) 1 ⊆ Metric.ball x (x + 1) := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      have hnum : ∫⁻ y in Metric.ball x (x + 1), ‖f y‖ₑ = 1 := by
        have h1 : (fun y : ℝ ↦ ‖f y‖ₑ) = (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞) := by
          funext y; by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [f, hy]
        rw [h1, lintegral_indicator measurableSet_Icc,
          Measure.restrict_restrict measurableSet_Icc,
          inter_eq_self_of_subset_left hsub, setLIntegral_const]
        simp [Real.volume_Icc]
      have hden : volume (Metric.ball x (x + 1)) = ENNReal.ofReal (2 * (x + 1)) := by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
      have hstep : (∫⁻ y in Metric.ball x (x + 1), ‖f y‖ₑ) / volume (Metric.ball x (x + 1)) ≤
          hlMax volume f x :=
        le_iSup₂_of_le (x + 1) hr le_rfl
      rw [hnum, hden, one_div, ← ENNReal.ofReal_inv_of_pos (by linarith)] at hstep
      exact hstep
    have hdiv : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((2 * (x + 1))⁻¹) = ⊤ := by
      have hmp := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ))
      have hshift : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((2 * (x + 1))⁻¹) =
          ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal ((2 * y)⁻¹) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← hmp.lintegral_comp_emb (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
            ((Ioi (2 : ℝ)).indicator fun y ↦ ENNReal.ofReal ((2 * y)⁻¹))]
        congr 1; funext x
        by_cases hx : (1 : ℝ) < x
        · have hx1 : x ∈ Ioi (1 : ℝ) := hx
          have hx2 : x + 1 ∈ Ioi (2 : ℝ) := show (2 : ℝ) < x + 1 by linarith
          rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
        · have hx1 : x ∉ Ioi (1 : ℝ) := hx
          have hx2 : x + 1 ∉ Ioi (2 : ℝ) := show ¬(2 : ℝ) < x + 1 by linarith
          rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
      rw [hshift]
      have hhalf : ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal ((2 * y)⁻¹) =
          ENNReal.ofReal (2⁻¹ : ℝ) * ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal y⁻¹ := by
        rw [show (fun y : ℝ ↦ ENNReal.ofReal ((2 * y)⁻¹)) =
          fun y ↦ ENNReal.ofReal (2⁻¹ : ℝ) * ENNReal.ofReal y⁻¹ from funext fun y ↦ by
            rw [mul_inv, ENNReal.ofReal_mul (by norm_num)]]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hhalf]
      have hnot : ¬IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Ioi (2 : ℝ)) volume := by
        rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)]; norm_num
      have htop_i : ∫⁻ y in Ioi (2 : ℝ), ENNReal.ofReal y⁻¹ = ⊤ := by
        by_contra hne
        have hti : Integrable (fun y : ℝ ↦ (ENNReal.ofReal y⁻¹).toReal)
            (volume.restrict (Ioi (2 : ℝ))) :=
          (integrable_toReal_iff (ENNReal.measurable_ofReal.comp measurable_inv).aemeasurable
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)).mpr hne
        refine hnot (Integrable.mono' hti (measurable_id.pow_const _).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y (hy : 2 < y) ↦ by
            rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
              ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))])))
      rw [htop_i, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal ((2 * (x + 1))⁻¹) := hdiv.symm
      _ ≤ ∫⁻ x in Ioi (1 : ℝ), hlMax volume f x := setLIntegral_mono' measurableSet_Ioi hpt
      _ ≤ ∫⁻ x : ℝ, hlMax volume f x := setLIntegral_le_lintegral _ _

/-- Direct `marcinkiewicz_interpolation` instantiation at `(p₀, p, p₁) = (1, 2, 4)` for the
identity operator on an arbitrary measure space `(α, μ)`. -/
example {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (2 * (2 / (2 - 1 : ℝ) + 2 / (4 - 2 : ℝ)) ^ (1 / (2 : ℝ))) *
        (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hmk : ∀ q : ℝ, 0 < q → ∀ g : α → E, AEStronglyMeasurable g μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ q) * μ {x | ENNReal.ofReal t < ‖g x‖ₑ} ≤
        ENNReal.ofReal ((1 : ℝ) ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := fun q hq g hg t ht ↦ by
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_rpow_of_nonneg ht.le hq.le]
    let φ : α → ℝ≥0∞ := hg.enorm.mk (fun x ↦ ‖g x‖ₑ)
    have hφm : Measurable φ := hg.enorm.measurable_mk
    have hφ_ae : φ =ᵐ[μ] fun x ↦ ‖g x‖ₑ := hg.enorm.ae_eq_mk.symm
    have hset : ({x | ENNReal.ofReal t < ‖g x‖ₑ} : Set α) =ᵐ[μ]
        {x | ENNReal.ofReal t < φ x} := by
      filter_upwards [hφ_ae] with x hx; exact propext (by simp [hx])
    rw [measure_congr hset]
    calc (ENNReal.ofReal t) ^ q * μ {x | ENNReal.ofReal t < φ x}
        = ∫⁻ _ in {x | ENNReal.ofReal t < φ x}, (ENNReal.ofReal t) ^ q ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in {x | ENNReal.ofReal t < φ x}, φ x ^ q ∂μ :=
          setLIntegral_mono' (measurableSet_lt measurable_const hφm)
            fun _ hx ↦ ENNReal.rpow_le_rpow hx.le hq.le
      _ ≤ ∫⁻ x, φ x ^ q ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by
          dsimp only; rw [hx])
  have h := marcinkiewicz_interpolation (T := fun g x ↦ ‖g x‖ₑ)
    (p₀ := 1) (p := 2) (p₁ := 4) (C₀ := 1) (C₁ := 1)
    one_pos (by norm_num) (by norm_num) zero_le_one zero_le_one
    (fun g hg ↦ hg.enorm)
    (fun g₁ g₂ _ _ ↦ Eventually.of_forall fun x ↦ enorm_add_le (g₁ x) (g₂ x))
    (hmk 1 one_pos) (hmk 4 (by norm_num)) hf
  simpa [Real.one_rpow] using h

end HardyLittlewoodTests
