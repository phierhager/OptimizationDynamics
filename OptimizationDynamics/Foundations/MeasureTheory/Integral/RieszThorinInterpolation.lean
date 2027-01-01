/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Hadamard Three-Lines Lemma, Riesz–Thorin Interpolation & Hausdorff–Young Inequality

Three pillars of complex interpolation and harmonic analysis at maximal Mathlib generality:

1. **Hadamard Three-Lines Lemma** (arbitrary complex normed space `E`, no `[CompleteSpace E]`):
   - `hadamard_three_lines_complex`: `‖F z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re` on `{0 ≤ Re z ≤ 1}`.
   - `hadamard_three_lines`: lifted to any `[NormedAddCommGroup E] [NormedSpace ℂ E]` via
     Hahn–Banach (`exists_dual_vector'' ℂ`).

2. **Hölder / Littlewood `L^p` Log-Convexity** (arbitrary `(α, μ)`, all `1 ≤ p₀, p₁ ≤ ∞`):
   - `eLpNorm_interp_le`: `eLpNorm h p μ ≤ (eLpNorm h p₀ μ) ^ (1 - θ) * (eLpNorm h p₁ μ) ^ θ`.

3. **Full Riesz–Thorin Complex Interpolation Theorem** (arbitrary `[MeasurableSpace α]`,
   `[MeasurableSpace β]`, arbitrary `μ : Measure α`, `ν : Measure β`, all
   `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, all `θ ∈ [0, 1]`):
   - `riesz_thorin_simple`:
     `eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ`.

4. **Finite Abelian Fourier Plancherel & Hausdorff–Young Inequality** (arbitrary `[Fintype G]`,
   `[AddCommGroup G]`, via Mathlib `AddChar G ℂ` and `PontryaginDuality.sum_apply_eq_ite`):
   - `finDFT_plancherel`:
     `∑ ψ : AddChar G ℂ, ‖finDFT f ψ‖ ^ 2 = Fintype.card G * ∑ g : G, ‖f g‖ ^ 2`.
   - `hausdorff_young_finite_abelian` & `hausdorff_young_finite_abelian_normalized`.

## References
* Existing key in `docs/references.bib`: `brezis2011`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal ComplexConjugate

namespace OptimizationDynamics.Foundations.MeasureTheory.RieszThorinInterpolation

/-! ### Part 1: Hadamard Three-Lines Lemma (Complex & Normed-Space General) -/

/-- **Hadamard Three-Lines Lemma (`ℂ`-valued)** on `{z : ℂ | 0 ≤ z.re ≤ 1}`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Hadamard three-lines lemma)"]
theorem hadamard_three_lines_complex {F : ℂ → ℂ} {M₀ M₁ : ℝ}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₀)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M₁)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖F z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re := by
  rcases eq_or_lt_of_le hz0 with hze0 | _
  · rw [← hze0, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]; exact h0 z hze0.symm
  · rcases eq_or_lt_of_le hz1 with hze1 | _
    · rw [hze1, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]; exact h1 z hze1
    · exact Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F
        ⟨hz0, hz1⟩ hd hB (fun w hw ↦ h0 w hw) (fun w hw ↦ h1 w hw)

/-- **Hadamard Three-Lines Lemma (arbitrary complex normed space `E`)** — no `[CompleteSpace E]`
required, proved from `hadamard_three_lines_complex` and Hahn–Banach. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Banach-space Hadamard three-lines lemma)"]
theorem hadamard_three_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {M₀ M₁ : ℝ}
    (hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₀)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M₁)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖F z‖ ≤ M₀ ^ (1 - z.re) * M₁ ^ z.re := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℂ (F z)
  have hclm : DiffContOnCl ℂ (fun w ↦ φ (F w))
      (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    ⟨φ.differentiable.comp_differentiableOn hd.1, φ.continuous.comp_continuousOn hd.2⟩
  have hop : ∀ w, ‖φ (F w)‖ ≤ ‖F w‖ := fun w ↦
    (φ.le_opNorm (F w)).trans
      ((mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)).trans_eq (one_mul _))
  have hB' : BddAbove ((norm ∘ fun w ↦ φ (F w)) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    obtain ⟨B, hB⟩ := hB
    exact ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact (hop w).trans (hB ⟨w, hw, rfl⟩)⟩
  have h := hadamard_three_lines_complex hclm hB'
    (fun w hw ↦ (hop w).trans (h0 w hw)) (fun w hw ↦ (hop w).trans (h1 w hw)) hz0 hz1
  have hnorm_eq : ‖φ (F z)‖ = ‖F z‖ := by
    rw [hφ_eq]; simp [Complex.norm_real]
  rwa [hnorm_eq] at h

/-! ### Part 2: Hölder / Littlewood `L^p` Log-Convexity -/

private lemma eLpNorm_interp_top_left {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {h : α → E} (hh : AEStronglyMeasurable h μ)
    {p₁ p : ℝ≥0∞} {θ : ℝ}
    (hp₁ : 1 ≤ p₁) (h1_top : p₁ ≠ ⊤) (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    eLpNorm h p μ ≤ eLpNorm h ⊤ μ ^ (1 - θ) * eLpNorm h p₁ μ ^ θ := by
  have hp₁0 : p₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one hp₁).ne'
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hp_ne0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.inv_zero, ENNReal.inv_top, mul_zero, zero_add] at hp_eq
    have hlt : ENNReal.ofReal θ * p₁⁻¹ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hp₁0))
    exact hlt.ne hp_eq.symm
  have hp_ne_top : p ≠ ⊤ := fun ht ↦ by
    rw [ht, ENNReal.inv_top, mul_zero, zero_add] at hp_eq
    have hpos : 0 < ENNReal.ofReal θ * p₁⁻¹ :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hθ_pos).ne' (ENNReal.inv_pos.mpr h1_top).ne'
    exact hpos.ne' hp_eq.symm
  set pr := p.toReal
  set p₁r := p₁.toReal
  have hpr_pos : 0 < pr := ENNReal.toReal_pos hp_ne0 hp_ne_top
  have hp₁r_pos : 0 < p₁r := ENNReal.toReal_pos hp₁0 h1_top
  have hrel : pr⁻¹ = θ * p₁r⁻¹ := by
    have := congrArg ENNReal.toReal hp_eq
    simp only [ENNReal.inv_top, mul_zero, zero_add, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hθ_pos.le] at this
    exact this
  have hθpr : θ * pr = p₁r := by
    have := congrArg (fun r ↦ r * pr * p₁r) hrel
    field_simp [hpr_pos.ne', hp₁r_pos.ne'] at this; linarith
  have hdiff_nn : 0 ≤ (1 - θ) * pr := mul_nonneg h1θ_pos.le hpr_pos.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_ne_top hh,
      eLpNorm_exponent_top hh,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp₁0 h1_top hh]
  have hle : ∫⁻ x, ‖h x‖ₑ ^ pr ∂μ ≤
      eLpNormEssSup h μ ^ ((1 - θ) * pr) * ∫⁻ x, ‖h x‖ₑ ^ p₁r ∂μ := by
    calc ∫⁻ x, ‖h x‖ₑ ^ pr ∂μ
        = ∫⁻ x, ‖h x‖ₑ ^ ((1 - θ) * pr) * ‖h x‖ₑ ^ p₁r ∂μ := lintegral_congr fun x ↦ by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff_nn hp₁r_pos.le, ← hθpr]; congr 1; ring
      _ ≤ ∫⁻ x, eLpNormEssSup h μ ^ ((1 - θ) * pr) * ‖h x‖ₑ ^ p₁r ∂μ :=
          lintegral_mono_ae (by
            filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := μ)] with x hx
            exact mul_le_mul_left (ENNReal.rpow_le_rpow hx hdiff_nn) _)
      _ = eLpNormEssSup h μ ^ ((1 - θ) * pr) * ∫⁻ x, ‖h x‖ₑ ^ p₁r ∂μ :=
          lintegral_const_mul'' _ (hh.enorm.pow_const p₁r)
  refine (ENNReal.rpow_le_rpow hle (div_nonneg zero_le_one hpr_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hpr_pos.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2
  · field_simp [hpr_pos.ne']
  · change 1 / pr = 1 / p₁r * θ
    rw [← hθpr]; field_simp [hpr_pos.ne', hθ_pos.ne']

/-- **Hölder / Littlewood Log-Convexity of `L^p` Norms** on arbitrary measure spaces `(α, μ)`
and arbitrary `1 ≤ p₀, p₁ ≤ ∞`, `θ ∈ [0, 1]`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Log-convexity of L^p norms)"]
theorem eLpNorm_interp_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {h : α → E} (hh : AEStronglyMeasurable h μ)
    {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    eLpNorm h p μ ≤ eLpNorm h p₀ μ ^ (1 - θ) * eLpNorm h p₁ μ ^ θ := by
  have hp₀0 : p₀ ≠ 0 := (lt_of_lt_of_le zero_lt_one hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one hp₁).ne'
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at hp_eq
    rw [hp_eq]; simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · simp only [sub_self, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_one, one_mul, zero_add,
      inv_inj] at hp_eq
    rw [hp_eq]; simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  by_cases h0_top : p₀ = ⊤
  · subst h0_top
    by_cases h1_top : p₁ = ⊤
    · subst h1_top
      simp only [ENNReal.inv_top, mul_zero, add_zero, ENNReal.inv_eq_zero] at hp_eq
      subst hp_eq
      rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ_pos.le hθ_pos.le, sub_add_cancel, ENNReal.rpow_one]
    · exact eLpNorm_interp_top_left hh hp₁ h1_top hθ_pos hθ_lt1 hp_eq
  · by_cases h1_top : p₁ = ⊤
    · subst h1_top
      have hp_eq' : p⁻¹ = ENNReal.ofReal (1 - (1 - θ)) * (⊤ : ℝ≥0∞)⁻¹ +
          ENNReal.ofReal (1 - θ) * p₀⁻¹ := by
        simpa [sub_sub_cancel, add_comm] using hp_eq
      have h := eLpNorm_interp_top_left hh hp₀ h0_top h1θ_pos (by linarith) hp_eq'
      simpa [sub_sub_cancel, mul_comm] using h
    · have hp_ne0 : p ≠ 0 := fun h0 ↦ by
        rw [h0, ENNReal.inv_zero] at hp_eq
        have hfin : ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ < ⊤ :=
          ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hp₀0)),
             ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hp₁0))⟩
        exact hfin.ne hp_eq.symm
      have hp_ne_top : p ≠ ⊤ := fun ht ↦ by
        rw [ht, ENNReal.inv_top] at hp_eq
        have hpos : 0 < ENNReal.ofReal (1 - θ) * p₀⁻¹ :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1θ_pos).ne' (ENNReal.inv_pos.mpr h0_top).ne'
        exact (lt_of_lt_of_le hpos le_self_add).ne' hp_eq.symm
      set pr := p.toReal
      set p₀r := p₀.toReal
      set p₁r := p₁.toReal
      have hpr_pos : 0 < pr := ENNReal.toReal_pos hp_ne0 hp_ne_top
      have hp₀r_pos : 0 < p₀r := ENNReal.toReal_pos hp₀0 h0_top
      have hp₁r_pos : 0 < p₁r := ENNReal.toReal_pos hp₁0 h1_top
      have hrel : pr⁻¹ = (1 - θ) * p₀r⁻¹ + θ * p₁r⁻¹ := by
        have h := congrArg ENNReal.toReal hp_eq
        rw [ENNReal.toReal_add
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₀0))
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₁0)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
            ENNReal.toReal_inv, ENNReal.toReal_ofReal h1θ_pos.le,
            ENNReal.toReal_ofReal hθ_pos.le] at h
        exact h
      set r₀ : ℝ := p₀r / ((1 - θ) * pr)
      set r₁ : ℝ := p₁r / (θ * pr)
      have hsum : r₀⁻¹ + r₁⁻¹ = 1 := by
        dsimp [r₀, r₁]
        have := congrArg (· * pr) hrel
        field_simp [hpr_pos.ne', hp₀r_pos.ne', hp₁r_pos.ne', h1θ_pos.ne', hθ_pos.ne'] at this ⊢
        linarith
      have hr₀_pos : 0 < r₀ := div_pos hp₀r_pos (mul_pos h1θ_pos hpr_pos)
      have hr₁_pos : 0 < r₁ := div_pos hp₁r_pos (mul_pos hθ_pos hpr_pos)
      have hr₀_gt1 : 1 < r₀ := by
        have hlt : r₀⁻¹ < 1 := by linarith [inv_pos.mpr hr₁_pos]
        have h := (one_lt_inv₀ (inv_pos.mpr hr₀_pos)).mpr hlt
        rwa [inv_inv] at h
      have hr₀₁ : r₀.HolderConjugate r₁ := Real.holderConjugate_iff.mpr ⟨hr₀_gt1, hsum⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_ne_top hh,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀0 h0_top hh,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp₁0 h1_top hh]
      have hsplit : ∫⁻ x, ‖h x‖ₑ ^ pr ∂μ =
          ∫⁻ x, ‖h x‖ₑ ^ ((1 - θ) * pr) * ‖h x‖ₑ ^ (θ * pr) ∂μ := lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg h1θ_pos.le hpr_pos.le)
              (mul_nonneg hθ_pos.le hpr_pos.le)]
        congr 1; ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr₀₁
        (hh.enorm.pow_const ((1 - θ) * pr)) (hh.enorm.pow_const (θ * pr))
      have hpow0 : ∀ x, (‖h x‖ₑ ^ ((1 - θ) * pr)) ^ r₀ = ‖h x‖ₑ ^ p₀r := fun x ↦ by
        rw [← ENNReal.rpow_mul]; congr 1
        dsimp [r₀]; field_simp [h1θ_pos.ne', hpr_pos.ne']
      have hpow1 : ∀ x, (‖h x‖ₑ ^ (θ * pr)) ^ r₁ = ‖h x‖ₑ ^ p₁r := fun x ↦ by
        rw [← ENNReal.rpow_mul]; congr 1
        dsimp [r₁]; field_simp [hθ_pos.ne', hpr_pos.ne']
      rw [hsplit]
      refine (ENNReal.rpow_le_rpow hhold (div_nonneg zero_le_one hpr_pos.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hpr_pos.le),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      simp_rw [hpow0, hpow1]
      change (∫⁻ x, ‖h x‖ₑ ^ p₀r ∂μ) ^ (1 / r₀ * (1 / pr)) *
          (∫⁻ x, ‖h x‖ₑ ^ p₁r ∂μ) ^ (1 / r₁ * (1 / pr)) =
        (∫⁻ x, ‖h x‖ₑ ^ p₀r ∂μ) ^ (1 / p₀r * (1 - θ)) *
          (∫⁻ x, ‖h x‖ₑ ^ p₁r ∂μ) ^ (1 / p₁r * θ)
      congr 2
      · dsimp [r₀]; field_simp [hpr_pos.ne', hp₀r_pos.ne', h1θ_pos.ne']
      · dsimp [r₁]; field_simp [hpr_pos.ne', hp₁r_pos.ne', hθ_pos.ne']

/-! ### Part 3: Reusable Simple-Function Analytic Family & Full Riesz–Thorin -/

private noncomputable def sfInd {α : Type*} [MeasurableSpace α] (f : SimpleFunc α ℂ) (c : ℂ) :
    SimpleFunc α ℂ :=
  SimpleFunc.piecewise (f ⁻¹' {c}) (f.measurableSet_fiber c) (SimpleFunc.const α 1) 0

private lemma sfInd_apply {α : Type*} [MeasurableSpace α] (f : SimpleFunc α ℂ) (c : ℂ) (x : α) :
    sfInd f c x = if f x = c then 1 else 0 := by
  simp [sfInd, SimpleFunc.piecewise_apply]

private lemma sf_sum_apply {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (g : ι → SimpleFunc α ℂ) (x : α) :
    (∑ i ∈ S, g i) x = ∑ i ∈ S, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SimpleFunc.add_apply, ih]

private lemma sf_eq_sum_ind {α : Type*} [MeasurableSpace α] (f : SimpleFunc α ℂ) :
    f = ∑ c ∈ f.range.erase 0, c • sfInd f c := by
  ext x; rw [sf_sum_apply]
  by_cases hfx : f x = 0
  · simp [hfx, sfInd_apply]
  · have hmem : f x ∈ f.range.erase 0 := Finset.mem_erase.mpr ⟨hfx, f.mem_range_self x⟩
    rw [Finset.sum_eq_single (f x)]
    · simp [sfInd_apply]
    · intro c _ hne; simp [sfInd_apply, Ne.symm hne]
    · intro hnot; exact (hnot hmem).elim

private lemma sf_lintegral_enorm_rpow_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : SimpleFunc α ℂ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∑ c ∈ f.range.erase 0, ‖c‖ₑ ^ p * μ (f ⁻¹' {c}) := by
  have hpt : (fun x ↦ ‖f x‖ₑ ^ p) =
      fun x ↦ ∑ c ∈ f.range.erase 0, (f ⁻¹' {c}).indicator (fun _ ↦ ‖c‖ₑ ^ p) x := by
    ext x
    by_cases hfx : f x = 0
    · rw [hfx, enorm_zero, ENNReal.zero_rpow_of_pos hp]
      exact (Finset.sum_eq_zero fun c hc ↦ by
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        simp [Set.mem_preimage, hfx, hc0.symm]).symm
    · have hmem : f x ∈ f.range.erase 0 := Finset.mem_erase.mpr ⟨hfx, f.mem_range_self x⟩
      rw [Finset.sum_eq_single (f x)]
      · simp
      · intro c _ hne; simp [Set.mem_preimage, Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
  rw [hpt, lintegral_finsetSum _ fun c _ ↦
    measurable_const.indicator (f.measurableSet_fiber c)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lintegral_indicator (f.measurableSet_fiber c), setLIntegral_const]

private lemma sf_fiber_measure_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : SimpleFunc α ℂ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (hf : eLpNorm f p μ < ⊤)
    {c : ℂ} (hc : c ∈ f.range.erase 0) : μ (f ⁻¹' {c}) < ⊤ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top f.aestronglyMeasurable] at hf
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ⊤ := by
    have h := ENNReal.rpow_lt_top_of_nonneg hpr.le hf.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h
  rw [sf_lintegral_enorm_rpow_eq_sum μ f hpr] at hlint
  have hterm : ‖c‖ₑ ^ p.toReal * μ (f ⁻¹' {c}) < ⊤ :=
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun d ↦ ‖d‖ₑ ^ p.toReal * μ (f ⁻¹' {d}))
        (fun _ _ ↦ bot_le) hc) hlint
  have hcn_pos : 0 < ‖c‖ₑ ^ p.toReal :=
    ENNReal.rpow_pos (enorm_pos.mpr (Finset.mem_erase.mp hc).1) enorm_ne_top
  by_contra hinf; rw [not_lt_top_iff] at hinf
  rw [hinf, ENNReal.mul_top hcn_pos.ne'] at hterm
  exact lt_irrefl ⊤ hterm

private lemma sfInd_eLpNorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : SimpleFunc α ℂ) (c : ℂ) {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (hfib : r ≠ ⊤ → μ (f ⁻¹' {c}) < ⊤) : eLpNorm (sfInd f c) r μ < ⊤ := by
  by_cases hrt : r = ⊤
  · subst hrt
    rw [eLpNorm_exponent_top (sfInd f c).aestronglyMeasurable]
    refine lt_of_le_of_lt (essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ ?_))
      ENNReal.one_lt_top
    dsimp only; rw [sfInd_apply]; split_ifs <;> simp
  · have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
    have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt (sfInd f c).aestronglyMeasurable]
    have hlint : ∫⁻ x, ‖sfInd f c x‖ₑ ^ r.toReal ∂μ = μ (f ⁻¹' {c}) := by
      have : (fun x ↦ ‖sfInd f c x‖ₑ ^ r.toReal) =
          (f ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ f ⁻¹' {c}
        · have hfx : f x = c := hx
          simp [sfInd_apply, hfx, hx]
        · have hfx : f x ≠ c := hx
          simp [sfInd_apply, hfx, hx, ENNReal.zero_rpow_of_pos hrr]
      rw [this, lintegral_indicator (f.measurableSet_fiber c), setLIntegral_one]
    rw [hlint]
    exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hrr.le) (hfib hrt).ne

private lemma exp_lin_reg {a : ℝ} (ha : 0 < a) (α₀ α₁ : ℝ) :
    let φ : ℂ → ℂ := fun z ↦ (a : ℂ) ^ ((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ))
    DiffContOnCl ℂ φ (Complex.HadamardThreeLines.verticalStrip 0 1) ∧
    BddAbove ((norm ∘ φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  intro φ
  have hlin : Differentiable ℂ (fun z : ℂ ↦ (1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)) := by fun_prop
  refine ⟨(hlin.const_cpow (Or.inl (by exact_mod_cast ha.ne'))).diffContOnCl,
    ⟨max (a ^ α₀) (a ^ α₁), ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  dsimp [φ]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  have hre : ((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)).re = (1 - z.re) * α₀ + z.re * α₁ := by
    simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
  rw [hre]
  rcases le_total α₀ α₁ with hα | hα
  · rcases le_or_gt 1 a with ha1 | ha1
    · exact (Real.rpow_le_rpow_of_exponent_le ha1 (by nlinarith [hz.1, hz.2])).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1.le (by nlinarith [hz.1, hz.2])).trans
        (le_max_left _ _)
  · rcases le_or_gt 1 a with ha1 | ha1
    · exact (Real.rpow_le_rpow_of_exponent_le ha1 (by nlinarith [hz.1, hz.2])).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1.le (by nlinarith [hz.1, hz.2])).trans
        (le_max_right _ _)

private lemma one_le_of_interp {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) : 1 ≤ p :=
  ENNReal.inv_le_one.mp <| by
    calc p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := hp_eq
      _ ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 :=
          add_le_add (mul_le_mul_right (ENNReal.inv_le_one.mpr hp₀) _)
            (mul_le_mul_right (ENNReal.inv_le_one.mpr hp₁) _)
      _ = ENNReal.ofReal ((1 - θ) + θ) := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) hθ0]
      _ = 1 := by rw [sub_add_cancel, ENNReal.ofReal_one]

private lemma inv_toReal_interp {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    p⁻¹.toReal = (1 - θ) * p₀⁻¹.toReal + θ * p₁⁻¹.toReal := by
  have hp₀0 : p₀ ≠ 0 := (lt_of_lt_of_le zero_lt_one hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one hp₁).ne'
  have h := congrArg ENNReal.toReal hp_eq
  rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₀0))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hp₁0)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1), ENNReal.toReal_ofReal hθ0] at h
  exact h

private lemma interp_top_endpoints {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpt : p = ⊤) : p₀ = ⊤ ∧ p₁ = ⊤ := by
  rw [hpt, ENNReal.inv_top] at hp_eq
  have h0 : ENNReal.ofReal (1 - θ) * p₀⁻¹ = 0 :=
    le_antisymm (le_self_add.trans hp_eq.symm.le) bot_le
  have h1 : ENNReal.ofReal θ * p₁⁻¹ = 0 :=
    le_antisymm (le_add_self.trans hp_eq.symm.le) bot_le
  exact ⟨ENNReal.inv_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr hθ_lt1)).ne'),
         ENNReal.inv_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
          (ENNReal.ofReal_pos.mpr hθ_pos).ne')⟩

private lemma dual_exp_interp {q₀ q₁ q q₀' q₁' q' : ℝ≥0∞} {θ : ℝ}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (h0' : q₀'⁻¹ = 1 - q₀⁻¹) (h1' : q₁'⁻¹ = 1 - q₁⁻¹) (h' : q'⁻¹ = 1 - q⁻¹) :
    q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹ := by
  have hq := one_le_of_interp hq₀ hq₁ hθ0 hθ1 hq_eq
  have h_real := inv_toReal_interp hq₀ hq₁ hθ0 hθ1 hq_eq
  have hto : ∀ a b : ℝ≥0∞, a⁻¹ = 1 - b⁻¹ → 1 ≤ b → a⁻¹.toReal = 1 - b⁻¹.toReal :=
    fun a b hab hb ↦ by
      have h := congrArg ENNReal.toReal hab
      rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hb) ENNReal.one_ne_top,
          ENNReal.toReal_one] at h
      exact h
  have hL : q'⁻¹ ≠ ⊤ := h' ▸ (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have h0n : q₀'⁻¹ ≠ ⊤ := h0' ▸ (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have h1n : q₁'⁻¹ ≠ ⊤ := h1' ▸ (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have hR : ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0n,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1n⟩
  rw [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_toReal hR]
  congr 1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0n)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1n),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1), ENNReal.toReal_ofReal hθ0,
      hto q' q h' hq, hto q₀' q₀ h0' hq₀, hto q₁' q₁ h1' hq₁]
  linarith

/-- Unified analytic family coefficient for a normalized simple function `f` with `‖f‖_p = 1`. -/
private noncomputable def rieszCoeff (p p₀ p₁ : ℝ≥0∞) (c z : ℂ) : ℂ :=
  if p = ⊤ then c
  else (‖c‖ : ℂ) ^
    ((p.toReal : ℂ) * ((1 - z) * (p₀⁻¹.toReal : ℂ) + z * (p₁⁻¹.toReal : ℂ))) *
    (c / (‖c‖ : ℂ))

private noncomputable def rieszFamily {α : Type*} [MeasurableSpace α]
    (p p₀ p₁ : ℝ≥0∞) (f : SimpleFunc α ℂ) (z : ℂ) : SimpleFunc α ℂ :=
  ∑ c ∈ f.range.erase 0, rieszCoeff p p₀ p₁ c z • sfInd f c

private lemma rieszCoeff_reg {p p₀ p₁ : ℝ≥0∞} {c : ℂ} (hc : c ≠ 0) :
    DiffContOnCl ℂ (rieszCoeff p p₀ p₁ c) (Complex.HadamardThreeLines.verticalStrip 0 1) ∧
    BddAbove ((norm ∘ rieszCoeff p p₀ p₁ c) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hpt : p = ⊤
  · have heq : rieszCoeff p p₀ p₁ c = fun _ ↦ c := funext fun _ ↦ by simp [rieszCoeff, hpt]
    rw [heq]
    exact ⟨(differentiable_const c).diffContOnCl, ⟨‖c‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩⟩
  · have heq : rieszCoeff p p₀ p₁ c = fun z : ℂ ↦ (‖c‖ : ℂ) ^
        ((1 - z) * ((p.toReal * p₀⁻¹.toReal : ℝ) : ℂ) +
          z * ((p.toReal * p₁⁻¹.toReal : ℝ) : ℂ)) * (c / ‖c‖) := funext fun z ↦ by
      simp only [rieszCoeff, hpt, ite_false]; congr 2; push_cast; ring
    rw [heq]
    have hbase := exp_lin_reg hcp (p.toReal * p₀⁻¹.toReal) (p.toReal * p₁⁻¹.toReal)
    refine ⟨⟨hbase.1.1.mul_const _, hbase.1.2.mul_const _⟩, ?_⟩
    obtain ⟨B, hB⟩ := hbase.2
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hcp.le, div_self hcp.ne', mul_one]
    exact hB ⟨z, hz, rfl⟩

private lemma rieszFamily_at_theta {α : Type*} [MeasurableSpace α]
    {p p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (f : SimpleFunc α ℂ) : rieszFamily p p₀ p₁ f (θ : ℂ) = f := by
  have hp1 : 1 ≤ p := one_le_of_interp hp₀ hp₁ hθ0 hθ1 hp_eq
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_inv_r := inv_toReal_interp hp₀ hp₁ hθ0 hθ1 hp_eq
  have heq : rieszFamily p p₀ p₁ f (θ : ℂ) = ∑ c ∈ f.range.erase 0, c • sfInd f c := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    congr 1; dsimp [rieszCoeff]
    split_ifs with hpt
    · rfl
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      have hexp : (p.toReal : ℂ) *
          ((1 - (θ : ℂ)) * (p₀⁻¹.toReal : ℂ) + (θ : ℂ) * (p₁⁻¹.toReal : ℂ)) = 1 := by
        have : p.toReal * ((1 - θ) * p₀⁻¹.toReal + θ * p₁⁻¹.toReal) = 1 := by
          rw [← hp_inv_r, ENNReal.toReal_inv, mul_inv_cancel₀ hpr.ne']
        exact_mod_cast this
      rw [hexp, Complex.cpow_one]
      exact mul_div_cancel₀ c (by exact_mod_cast (norm_pos_iff.mpr hc0).ne')
  rw [heq]; exact (sf_eq_sum_ind f).symm

private lemma rieszFamily_norm_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p p₀ p₁ r : ℝ≥0∞} {f : SimpleFunc α ℂ} {z : ℂ}
    (hp1 : 1 ≤ p) (hf1 : eLpNorm f p μ = 1) (hr1 : 1 ≤ r)
    (hre : p ≠ ⊤ → r⁻¹.toReal = (1 - z.re) * p₀⁻¹.toReal + z.re * p₁⁻¹.toReal)
    (htop : p = ⊤ → r = ⊤) :
    eLpNorm (rieszFamily p p₀ p₁ f z) r μ ≤ 1 := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have happly : ∀ x, rieszFamily p p₀ p₁ f z x =
      if f x = 0 then 0 else rieszCoeff p p₀ p₁ (f x) z := fun x ↦ by
    dsimp [rieszFamily]; rw [sf_sum_apply]
    by_cases hfx : f x = 0
    · simp [hfx, sfInd_apply]
    · have hmem : f x ∈ f.range.erase 0 := Finset.mem_erase.mpr ⟨hfx, f.mem_range_self x⟩
      rw [Finset.sum_eq_single (f x)]
      · simp [hfx, sfInd_apply]
      · intro c _ hne; simp [sfInd_apply, Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
  have hnorm : ∀ x, ‖rieszFamily p p₀ p₁ f z x‖ = if f x = 0 then 0
      else if p = ⊤ then ‖f x‖
      else ‖f x‖ ^ (p.toReal * ((1 - z.re) * p₀⁻¹.toReal + z.re * p₁⁻¹.toReal)) := fun x ↦ by
    rw [happly x]; split_ifs with hfx hpt
    · exact norm_zero
    · dsimp only [rieszCoeff]; rw [ite_eq_left hpt]
    · dsimp only [rieszCoeff]; rw [ite_eq_right hpt]
      have hcp : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hcp,
          Complex.norm_real, Real.norm_of_nonneg hcp.le, div_self hcp.ne', mul_one]
      congr 1; simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
  by_cases hpt : p = ⊤
  · rw [htop hpt, eLpNorm_exponent_top (rieszFamily p p₀ p₁ f z).aestronglyMeasurable]
    rw [hpt, eLpNorm_exponent_top f.aestronglyMeasurable] at hf1
    refine essSup_le_of_ae_le 1 ?_
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    change ‖rieszFamily p p₀ p₁ f z x‖ₑ ≤ 1
    rw [← ofReal_norm, hnorm x]
    by_cases hfx : f x = 0
    · simp [hfx]
    · rw [ite_eq_right hfx, ite_eq_left hpt, ofReal_norm]; exact hx.trans_eq hf1
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hre' := hre hpt
    by_cases hrt : r = ⊤
    · subst hrt
      rw [eLpNorm_exponent_top (rieszFamily p p₀ p₁ f z).aestronglyMeasurable]
      have h0 : p.toReal * ((1 - z.re) * p₀⁻¹.toReal + z.re * p₁⁻¹.toReal) = 0 := by
        rw [← hre', ENNReal.inv_top, ENNReal.toReal_zero, mul_zero]
      refine essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ ?_)
      change ‖rieszFamily p p₀ p₁ f z x‖ₑ ≤ 1
      rw [← ofReal_norm, hnorm x]
      by_cases hfx : f x = 0
      · simp [hfx]
      · rw [ite_eq_right hfx, ite_eq_right hpt, h0, Real.rpow_zero, ENNReal.ofReal_one]
    · have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
      have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
      have hexp : p.toReal * ((1 - z.re) * p₀⁻¹.toReal + z.re * p₁⁻¹.toReal) * r.toReal =
          p.toReal := by rw [← hre', ENNReal.toReal_inv]; field_simp [hrr.ne']
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt
        (rieszFamily p p₀ p₁ f z).aestronglyMeasurable]
      have heq : ∫⁻ x, ‖rieszFamily p p₀ p₁ f z x‖ₑ ^ r.toReal ∂μ =
          ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrr.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le, hnorm x]
        split_ifs with hfx
        · simp [hfx, Real.zero_rpow hrr.ne', Real.zero_rpow hpr.ne']
        · rw [← Real.rpow_mul (norm_nonneg _), hexp]
      have hfl : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = 1 := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt f.aestronglyMeasurable] at hf1
        have h := congrArg (· ^ p.toReal) hf1
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
            ENNReal.one_rpow] at h
      rw [heq, hfl, ENNReal.one_rpow]

private lemma holder_lintegral_mul_le_eLpNorm {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq' : q'⁻¹ = 1 - q⁻¹)
    {h g : β → ℂ} (hh : AEStronglyMeasurable h ν) (hg : AEStronglyMeasurable g ν) :
    ∫⁻ x, ‖h x * g x‖ₑ ∂ν ≤ eLpNorm h q ν * eLpNorm g q' ν := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hq'1 : 1 ≤ q' := ENNReal.inv_le_one.mp (by rw [hq']; exact tsub_le_self)
  have hq'0 : q' ≠ 0 := (lt_of_lt_of_le zero_lt_one hq'1).ne'
  simp_rw [enorm_mul]
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [ENNReal.inv_top, tsub_zero, ENNReal.inv_eq_one] at hq'
    subst hq'
    rw [eLpNorm_exponent_top hh, eLpNorm_one_eq_lintegral_enorm hg]
    calc ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂ν
        ≤ ∫⁻ x, eLpNormEssSup h ν * ‖g x‖ₑ ∂ν :=
          lintegral_mono_ae (by
            filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := ν)] with x hx
            exact mul_le_mul_left hx _)
      _ = eLpNormEssSup h ν * ∫⁻ x, ‖g x‖ₑ ∂ν := lintegral_const_mul'' _ hg.enorm
  · by_cases hq't : q' = ⊤
    · subst hq't
      simp only [ENNReal.inv_top] at hq'
      have hq_eq1 : q = 1 :=
        le_antisymm (ENNReal.one_le_inv.mp (tsub_eq_zero_iff_le.mp hq'.symm)) hq1
      subst hq_eq1
      rw [eLpNorm_one_eq_lintegral_enorm hh, eLpNorm_exponent_top hg]
      calc ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂ν
          ≤ ∫⁻ x, ‖h x‖ₑ * eLpNormEssSup g ν ∂ν :=
            lintegral_mono_ae (by
              filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν)] with x hx
              exact mul_le_mul_right hx _)
        _ = (∫⁻ x, ‖h x‖ₑ ∂ν) * eLpNormEssSup g ν := lintegral_mul_const'' _ hh.enorm
    · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 fun h ↦ by
        rw [← h, inv_one, tsub_self] at hq'; exact hq't (ENNReal.inv_eq_zero.mp hq')
      have hconj : q.toReal.HolderConjugate q'.toReal := Real.holderConjugate_iff.mpr
        ⟨by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hqt hq_gt1,
         by
          have h := congrArg ENNReal.toReal hq'
          rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hq1) ENNReal.one_ne_top,
              ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
          linarith⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hh,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq't hg]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hh.enorm hg.enorm

private lemma holder_norm_integral_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq' : q'⁻¹ = 1 - q⁻¹)
    {h g : β → ℂ} (hh : AEStronglyMeasurable h ν) (hg : AEStronglyMeasurable g ν)
    (hfin : eLpNorm h q ν * eLpNorm g q' ν < ⊤) :
    ‖∫ x, h x * g x ∂ν‖ ≤ (eLpNorm h q ν * eLpNorm g q' ν).toReal := by
  have hlint := holder_lintegral_mul_le_eLpNorm hq1 hq' hh hg
  have hmul_sm : AEStronglyMeasurable (fun x ↦ ‖h x * g x‖) ν := (hh.mul hg).norm
  calc ‖∫ x, h x * g x ∂ν‖
      ≤ ∫ x, ‖h x * g x‖ ∂ν := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖h x * g x‖ₑ ∂ν).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _) hmul_sm]
        simp_rw [ofReal_norm]
    _ ≤ (eLpNorm h q ν * eLpNorm g q' ν).toReal := ENNReal.toReal_mono hfin.ne hlint

private lemma eLpNorm_le_of_simple_dual {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) (hq' : q'⁻¹ = 1 - q⁻¹)
    {M : ℝ} (hM : 0 ≤ M) {h : β → ℂ} (hh : AEStronglyMeasurable h ν)
    (hh_fin : eLpNorm h q ν < ⊤)
    (hdual : ∀ g : SimpleFunc β ℂ,
      (∀ d ∈ g.range.erase 0, ν (g ⁻¹' {d}) < ⊤) →
      eLpNorm g q' ν ≤ 1 →
      ‖∫ x, h x * g x ∂ν‖ ≤ M) :
    eLpNorm h q ν ≤ ENNReal.ofReal M := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  set h' : β → ℂ := hh.mk h
  have hh'_meas : Measurable h' := hh.stronglyMeasurable_mk.measurable
  have hh_eq : h =ᵐ[ν] h' := hh.ae_eq_mk
  rw [eLpNorm_congr_ae hh_eq] at hh_fin ⊢
  let u : ℕ → SimpleFunc β ℂ :=
    fun n ↦ SimpleFunc.approxOn h' hh'_meas (range h' ∪ {0}) 0 (by simp) n
  have hu_fib : ∀ n, ∀ c ∈ (u n).range.erase 0, ν ((u n) ⁻¹' {c}) < ⊤ := by
    intro n c hc
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr (Finset.mem_erase.mp hc).1
    have hsub : (u n) ⁻¹' {c} ⊆ {x | ENNReal.ofReal (‖c‖ / 2) ≤ ‖h' x‖ₑ} := fun x hx ↦ by
      have hle := SimpleFunc.norm_approxOn_zero_le hh'_meas
        (by simp : (0 : ℂ) ∈ range h' ∪ {0}) x n
      have hux : u n x = c := hx
      have hcl : ‖c‖ / 2 ≤ ‖h' x‖ := by
        change ‖u n x‖ ≤ ‖h' x‖ + ‖h' x‖ at hle; rw [hux] at hle; linarith
      change ENNReal.ofReal (‖c‖ / 2) ≤ ‖h' x‖ₑ
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hcl
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := ν)
      (hh'_meas.enorm.pow_const q.toReal).aemeasurable (ENNReal.ofReal (‖c‖ / 2) ^ q.toReal)
    have hset : {x | ENNReal.ofReal (‖c‖ / 2) ≤ ‖h' x‖ₑ} =
        {x | ENNReal.ofReal (‖c‖ / 2) ^ q.toReal ≤ ‖h' x‖ₑ ^ q.toReal} := by
      ext x; exact (ENNReal.rpow_le_rpow_iff hqr).symm
    have hlint_fin : ∫⁻ x, ‖h' x‖ₑ ^ q.toReal ∂ν < ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top hh'_meas.aestronglyMeasurable] at hh_fin
      have h := ENNReal.rpow_lt_top_of_nonneg hqr.le hh_fin.ne
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne', ENNReal.rpow_one] at h
    have hc_r_pos : 0 < ENNReal.ofReal (‖c‖ / 2) ^ q.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos hc_pos)) ENNReal.ofReal_ne_top
    have hge_fin : ν {x | ENNReal.ofReal (‖c‖ / 2) ≤ ‖h' x‖ₑ} < ⊤ := by
      rw [hset]; by_contra hinf; rw [not_lt_top_iff] at hinf
      rw [hinf, ENNReal.mul_top hc_r_pos.ne'] at hmarkov
      exact not_lt_of_ge hmarkov hlint_fin
    exact lt_of_le_of_lt (measure_mono hsub) hge_fin
  have hu_tendsto : Tendsto (fun n ↦ eLpNorm (⇑(u n) - h') q ν) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hq_top hh'_meas hh_fin
  have hu_norm_le : ∀ n, eLpNorm (u n) q ν ≤ ENNReal.ofReal M + eLpNorm (⇑(u n) - h') q ν :=
    fun n ↦ by
      set nu : ℝ≥0∞ := eLpNorm (u n) q ν
      by_cases hnu0 : nu = 0
      · rw [hnu0]; exact bot_le
      have hnu_fin : nu < ⊤ := by
        have hle : eLpNorm (u n) q ν ≤ eLpNorm (fun x ↦ ‖h' x‖ + ‖h' x‖) q ν :=
          eLpNorm_mono (u n).aestronglyMeasurable fun x ↦ by
            have h := SimpleFunc.norm_approxOn_zero_le hh'_meas
              (by simp : (0 : ℂ) ∈ range h' ∪ {0}) x n
            rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact h
        have hadd : eLpNorm ((fun x ↦ ‖h' x‖) + (fun x ↦ ‖h' x‖)) q ν ≤
            eLpNorm (fun x ↦ ‖h' x‖) q ν + eLpNorm (fun x ↦ ‖h' x‖) q ν :=
          eLpNorm_add_le hq1
        have hn : eLpNorm (fun x ↦ ‖h' x‖) q ν = eLpNorm h' q ν :=
          eLpNorm_norm h' hh'_meas.aestronglyMeasurable
        exact lt_of_le_of_lt (hle.trans hadd)
          (by rw [hn]; exact ENNReal.add_lt_top.mpr ⟨hh_fin, hh_fin⟩)
      set N : ℝ := nu.toReal
      have hN_pos : 0 < N := ENNReal.toReal_pos hnu0 hnu_fin.ne
      let φd : ℂ → ℂ := fun c ↦ if c = 0 then 0
        else (conj c / (‖c‖ : ℂ)) * (((‖c‖ ^ (q.toReal - 1) * N ^ (1 - q.toReal)) : ℝ) : ℂ)
      let g : SimpleFunc β ℂ := (u n).map φd
      have hg_fib : ∀ d ∈ g.range.erase 0, ν (g ⁻¹' {d}) < ⊤ := fun d hd ↦ by
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        have hsub : g ⁻¹' {d} ⊆ ⋃ c ∈ (u n).range.erase 0, (u n) ⁻¹' {c} := fun x hx ↦ by
          have hgx : φd (u n x) = d := hx
          have hux : u n x ≠ 0 := fun h0 ↦ hd0 (by simp [φd, h0] at hgx; exact hgx.symm)
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hux, (u n).mem_range_self x⟩) rfl
        exact lt_of_le_of_lt (measure_mono hsub) <|
          lt_of_le_of_lt (measure_biUnion_finset_le _ _)
            (ENNReal.sum_lt_top.mpr fun c hc ↦ hu_fib n c hc)
      have hg_norm_pt : ∀ x, ‖g x‖ = if u n x = 0 then 0
          else ‖u n x‖ ^ (q.toReal - 1) * N ^ (1 - q.toReal) := fun x ↦ by
        change ‖φd (u n x)‖ = _; dsimp [φd]; split_ifs with hux
        · simp
        · have hcp : 0 < ‖u n x‖ := norm_pos_iff.mpr hux
          rw [norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg hcp.le, div_self hcp.ne', one_mul, Complex.norm_real,
              Real.norm_of_nonneg
                (mul_nonneg (Real.rpow_nonneg hcp.le _) (Real.rpow_nonneg hN_pos.le _))]
      have hu_lint : ∫⁻ x, ‖u n x‖ₑ ^ q.toReal ∂ν = ENNReal.ofReal (N ^ q.toReal) := by
        have hdef := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := ν) hq0 hq_top
          (u n).aestronglyMeasurable
        have hp := congrArg (· ^ q.toReal) hdef
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne', ENNReal.rpow_one] at hp
        rw [← hp, ← ENNReal.ofReal_rpow_of_nonneg hN_pos.le hqr.le,
            ENNReal.ofReal_toReal hnu_fin.ne]
      have hg_norm_le1 : eLpNorm g q' ν ≤ 1 := by
        by_cases hq_eq1 : q = 1
        · have hq'_top : q' = ⊤ := by
            rw [hq_eq1, inv_one, tsub_self] at hq'; exact ENNReal.inv_eq_zero.mp hq'
          subst hq'_top
          rw [eLpNorm_exponent_top g.aestronglyMeasurable]
          refine essSup_le_of_ae_le 1 (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [← ofReal_norm, hg_norm_pt x, hq_eq1, ENNReal.toReal_one, sub_self,
              Real.rpow_zero, Real.rpow_zero, mul_one]
          split_ifs <;> simp
        · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hq_eq1)
          have hq'0 : q' ≠ 0 :=
            (lt_of_lt_of_le zero_lt_one (ENNReal.inv_le_one.mp (hq' ▸ tsub_le_self))).ne'
          have hq'_nt : q' ≠ ⊤ := fun ht ↦ by
            rw [ht, ENNReal.inv_top] at hq'
            exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hq_gt1)).ne' hq'.symm
          have hq'r_pos : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'_nt
          have hconj_eq : (q.toReal - 1) * q'.toReal = q.toReal := by
            have h := congrArg ENNReal.toReal hq'
            rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hq1) ENNReal.one_ne_top,
                ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
            field_simp [hqr.ne', hq'r_pos.ne'] at h ⊢; linarith
          have hN_exp : (1 - q.toReal) * q'.toReal = -q.toReal := by linarith
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'_nt g.aestronglyMeasurable]
          have hpt : (fun x ↦ ‖g x‖ₑ ^ q'.toReal) =
              fun x ↦ ENNReal.ofReal (N ^ (-q.toReal)) * ‖u n x‖ₑ ^ q.toReal := by
            ext x
            rw [← ofReal_norm, ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'r_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr.le,
                hg_norm_pt x, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_pos.le _)]
            split_ifs with hux
            · simp [hux, Real.zero_rpow hq'r_pos.ne', Real.zero_rpow hqr.ne']
            · rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.rpow_nonneg hN_pos.le _),
                  ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hN_pos.le,
                  hconj_eq, hN_exp, mul_comm]
          rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hu_lint,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_pos.le _),
              ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one,
              ENNReal.one_rpow]
      have hug_int_eq : ∫ x, u n x * g x ∂ν = (N : ℂ) := by
        have hpt : (fun x ↦ u n x * g x) =
            fun x ↦ (((‖u n x‖ ^ q.toReal * N ^ (1 - q.toReal)) : ℝ) : ℂ) := by
          ext x; change u n x * φd (u n x) = _; dsimp [φd]; split_ifs with hux
          · simp [hux, Real.zero_rpow hqr.ne']
          · have hcp : 0 < ‖u n x‖ := norm_pos_iff.mpr hux
            have hmul : u n x * (conj (u n x) / (‖u n x‖ : ℂ)) = (‖u n x‖ : ℂ) := by
              rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hc0 : (‖u n x‖ : ℂ) ≠ 0 := by exact_mod_cast hcp.ne'
              field_simp [hc0]; push_cast; ring
            rw [← mul_assoc, hmul]; norm_cast
            rw [show ‖u n x‖ * (‖u n x‖ ^ (q.toReal - 1) * N ^ (1 - q.toReal)) =
                  (‖u n x‖ ^ (1 : ℝ) * ‖u n x‖ ^ (q.toReal - 1)) * N ^ (1 - q.toReal) by
                  rw [Real.rpow_one]; ring,
                ← Real.rpow_add hcp, add_sub_cancel]
        rw [hpt]
        have hcast : ∫ x, (((‖u n x‖ ^ q.toReal * N ^ (1 - q.toReal)) : ℝ) : ℂ) ∂ν =
            ((∫ x, ‖u n x‖ ^ q.toReal * N ^ (1 - q.toReal) ∂ν : ℝ) : ℂ) :=
          integral_ofReal
        rw [hcast, integral_mul_const,
            integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              ((u n).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable]
        have hs : (fun x ↦ ENNReal.ofReal (‖u n x‖ ^ q.toReal)) =
            fun x ↦ ‖u n x‖ₑ ^ q.toReal := by
          ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr.le]
        rw [hs, hu_lint, ENNReal.toReal_ofReal (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
      have hdiff_fin : eLpNorm (⇑(u n) - h') q ν < ⊤ :=
        lt_of_le_of_lt (eLpNorm_sub_le hq1)
          (ENNReal.add_lt_top.mpr ⟨hnu_fin, hh_fin⟩)
      have hint_hg : Integrable (fun x ↦ h' x * g x) ν :=
        ⟨hh'_meas.aestronglyMeasurable.mul g.aestronglyMeasurable,
         lt_of_le_of_lt (holder_lintegral_mul_le_eLpNorm hq1 hq' hh'_meas.aestronglyMeasurable
           g.aestronglyMeasurable)
           (ENNReal.mul_lt_top hh_fin (lt_of_le_of_lt hg_norm_le1 ENNReal.one_lt_top))⟩
      have hint_dg : Integrable (fun x ↦ (u n x - h' x) * g x) ν :=
        ⟨((u n).aestronglyMeasurable.sub hh'_meas.aestronglyMeasurable).mul g.aestronglyMeasurable,
         lt_of_le_of_lt (holder_lintegral_mul_le_eLpNorm hq1 hq'
           ((u n).aestronglyMeasurable.sub hh'_meas.aestronglyMeasurable) g.aestronglyMeasurable)
           (ENNReal.mul_lt_top hdiff_fin (lt_of_le_of_lt hg_norm_le1 ENNReal.one_lt_top))⟩
      have hN_le : N ≤ M + (eLpNorm (⇑(u n) - h') q ν).toReal := by
        have hdecomp : ∫ x, u n x * g x ∂ν =
            ∫ x, h' x * g x ∂ν + ∫ x, (u n x - h' x) * g x ∂ν := by
          rw [← integral_add hint_hg hint_dg]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        have h1 : ‖∫ x, h' x * g x ∂ν‖ ≤ M := by
          rw [integral_congr_ae (by filter_upwards [hh_eq] with x hx; rw [← hx])]
          exact hdual g hg_fib hg_norm_le1
        have h2 : ‖∫ x, (u n x - h' x) * g x ∂ν‖ ≤ (eLpNorm (⇑(u n) - h') q ν).toReal :=
          (holder_norm_integral_le hq1 hq'
            ((u n).aestronglyMeasurable.sub hh'_meas.aestronglyMeasurable) g.aestronglyMeasurable
            (ENNReal.mul_lt_top hdiff_fin (lt_of_le_of_lt hg_norm_le1 ENNReal.one_lt_top))).trans
            (ENNReal.toReal_mono hdiff_fin.ne (by
              simpa [mul_one] using mul_le_mul_right hg_norm_le1 (eLpNorm (⇑(u n) - h') q ν)))
        calc N = ‖(N : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
          _ = ‖∫ x, u n x * g x ∂ν‖ := by rw [hug_int_eq]
          _ = ‖∫ x, h' x * g x ∂ν + ∫ x, (u n x - h' x) * g x ∂ν‖ := by rw [hdecomp]
          _ ≤ ‖∫ x, h' x * g x ∂ν‖ + ‖∫ x, (u n x - h' x) * g x ∂ν‖ := norm_add_le _ _
          _ ≤ M + (eLpNorm (⇑(u n) - h') q ν).toReal := add_le_add h1 h2
      calc nu = ENNReal.ofReal N := (ENNReal.ofReal_toReal hnu_fin.ne).symm
        _ ≤ ENNReal.ofReal (M + (eLpNorm (⇑(u n) - h') q ν).toReal) :=
            ENNReal.ofReal_le_ofReal hN_le
        _ = ENNReal.ofReal M + eLpNorm (⇑(u n) - h') q ν := by
            rw [ENNReal.ofReal_add hM ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hdiff_fin.ne]
  have hlim_u : Tendsto (fun n ↦ eLpNorm (u n) q ν) atTop (𝓝 (eLpNorm h' q ν)) := by
    have hlo : ∀ n, eLpNorm h' q ν - eLpNorm (⇑(u n) - h') q ν ≤ eLpNorm (u n) q ν := fun n ↦
      tsub_le_iff_right.mpr <| by
        have h : eLpNorm (⇑(u n) + (h' - ⇑(u n))) q ν ≤
            eLpNorm (u n) q ν + eLpNorm (h' - ⇑(u n)) q ν := eLpNorm_add_le hq1
        have hs : eLpNorm (h' - ⇑(u n)) q ν = eLpNorm (⇑(u n) - h') q ν := by
          rw [show h' - ⇑(u n) = -(⇑(u n) - h') by ext x; simp [neg_sub], eLpNorm_neg]
        simpa [add_sub_cancel, hs] using h
    have hhi : ∀ n, eLpNorm (u n) q ν ≤ eLpNorm h' q ν + eLpNorm (⇑(u n) - h') q ν := fun n ↦ by
      have h : eLpNorm (h' + (⇑(u n) - h')) q ν ≤
          eLpNorm h' q ν + eLpNorm (⇑(u n) - h') q ν := eLpNorm_add_le hq1
      simpa [add_sub_cancel] using h
    have ht_lo : Tendsto (fun n ↦ eLpNorm h' q ν - eLpNorm (⇑(u n) - h') q ν) atTop
        (𝓝 (eLpNorm h' q ν)) := by
      simpa [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds hu_tendsto (Or.inl hh_fin.ne)
    have ht_hi : Tendsto (fun n ↦ eLpNorm h' q ν + eLpNorm (⇑(u n) - h') q ν) atTop
        (𝓝 (eLpNorm h' q ν)) := by
      simpa [add_zero] using (tendsto_const_nhds (x := eLpNorm h' q ν)).add hu_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo ht_hi hlo hhi
  have ht_rhs : Tendsto (fun n ↦ ENNReal.ofReal M + eLpNorm (⇑(u n) - h') q ν) atTop
      (𝓝 (ENNReal.ofReal M)) := by
    simpa [add_zero] using (tendsto_const_nhds (x := ENNReal.ofReal M)).add hu_tendsto
  exact le_of_tendsto_of_tendsto hlim_u ht_rhs (Eventually.of_forall hu_norm_le)

private lemma rat_ceil_div_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((⌈y * n⌉ : ℚ) / n : ℝ)) atTop (𝓝 y) := by
  have h1 : Tendsto (fun n : ℕ ↦ y + 1 / (n : ℝ)) atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa [add_zero] using (tendsto_const_nhds (x := y)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast; rw [le_div_iff₀ hn']; exact Int.le_ceil _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast; rw [div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    exact (Int.ceil_lt_add_one _).le

private lemma tendsto_line_le_of_rat {F : ℂ → ℂ} {x M : ℝ}
    (hcont : ContinuousOn F (Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    (hx : x ∈ Icc (0 : ℝ) 1) (hM : ∀ r : ℚ, ‖F ((x : ℂ) + Complex.I * (r : ℂ))‖ ≤ M)
    {z : ℂ} (hz : z.re = x) : ‖F z‖ ≤ M := by
  have hz_eq : z = (x : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
  let seq : ℕ → ℂ := fun n ↦ (x : ℂ) + Complex.I * (((⌈z.im * n⌉ : ℚ) / n : ℚ) : ℂ)
  have ht_z : Tendsto seq atTop (𝓝 z) := by
    rw [hz_eq]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (rat_ceil_div_tendsto z.im)).congr
      fun n ↦ by dsimp [Function.comp_def]; push_cast; simp
  have hmem : ∀ n, seq n ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := fun n ↦ by
    simpa [seq, Complex.HadamardThreeLines.verticalClosedStrip] using hx
  have ht_n : Tendsto (fun n ↦ ‖F (seq n)‖) atTop (𝓝 ‖F z‖) :=
    ((hcont z (by simpa [Complex.HadamardThreeLines.verticalClosedStrip, hz] using hx)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_z
        (Eventually.of_forall hmem))).norm
  exact le_of_tendsto ht_n (Eventually.of_forall fun n ↦ hM ((⌈z.im * n⌉ : ℚ) / n))

/-- **Riesz–Thorin Complex Interpolation Theorem** on arbitrary measure spaces `(α, μ)` and
`(β, ν)` (NO `SigmaFinite`, NO `SFinite`), for all `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, all `θ ∈ [0, 1]`,
and all `M₀, M₁ ≥ 0`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Riesz–Thorin complex interpolation theorem)"]
theorem riesz_thorin_simple {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} {θ M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (T : SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ))
    (hT_meas : ∀ f, AEStronglyMeasurable (T f) ν)
    (hT₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm f p₀ μ)
    (hT₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc α ℂ) :
    eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at hp_eq hq_eq
    rw [hp_eq, hq_eq, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]; exact hT₀ f
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · simp only [sub_self, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_one, one_mul, zero_add,
      inv_inj] at hp_eq hq_eq
    rw [hp_eq, hq_eq, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]; exact hT₁ f
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hp1 : 1 ≤ p := one_le_of_interp hp₀ hp₁ hθ0 hθ1 hp_eq
  have hq1 : 1 ≤ q := one_le_of_interp hq₀ hq₁ hθ0 hθ1 hq_eq
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hq₀0 : q₀ ≠ 0 := (lt_of_lt_of_le zero_lt_one hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one hq₁).ne'
  by_cases hf0 : eLpNorm f p μ = 0
  · have hae : (f : α → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hf0
    have hf0_p₀ : eLpNorm f p₀ μ = 0 :=
      (eLpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp₀).ne').mpr hae
    have hTf0 : eLpNorm (T f) q₀ ν = 0 := le_antisymm (by simpa [hf0_p₀] using hT₀ f) bot_le
    rw [(eLpNorm_eq_zero_iff hq0).mpr ((eLpNorm_eq_zero_iff hq₀0).mp hTf0)]
    exact bot_le
  rcases eq_or_lt_of_le hM₀ with rfl | hM₀_pos
  · have hTf0 : eLpNorm (T f) q₀ ν = 0 := le_antisymm (by simpa using hT₀ f) bot_le
    rw [(eLpNorm_eq_zero_iff hq0).mpr ((eLpNorm_eq_zero_iff hq₀0).mp hTf0)]
    exact bot_le
  rcases eq_or_lt_of_le hM₁ with rfl | hM₁_pos
  · have hTf0 : eLpNorm (T f) q₁ ν = 0 := le_antisymm (by simpa using hT₁ f) bot_le
    rw [(eLpNorm_eq_zero_iff hq0).mpr ((eLpNorm_eq_zero_iff hq₁0).mp hTf0)]
    exact bot_le
  by_cases hf_top : eLpNorm f p μ = ⊤
  · rw [hf_top, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hM₀_pos _)
        (Real.rpow_pos_of_pos hM₁_pos _))).ne']
    exact le_top
  -- Normalize `f` to `eLpNorm f' p μ = 1`
  set s : ℝ := (eLpNorm f p μ).toReal
  have hs_pos : 0 < s := ENNReal.toReal_pos hf0 hf_top
  set f' : SimpleFunc α ℂ := ((s⁻¹ : ℝ) : ℂ) • f
  have hnorm_inv : ‖((s⁻¹ : ℝ) : ℂ)‖ₑ = (eLpNorm f p μ)⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        ENNReal.ofReal_inv_of_pos hs_pos, ENNReal.ofReal_toReal hf_top]
  have hf'_one : eLpNorm f' p μ = 1 := by
    change eLpNorm (((s⁻¹ : ℝ) : ℂ) • (f : α → ℂ)) p μ = 1
    rw [eLpNorm_const_smul, hnorm_inv, ENNReal.inv_mul_cancel hf0 hf_top]
  suffices hmain : eLpNorm (T f') q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) by
    rw [T.map_smul, eLpNorm_const_smul, hnorm_inv] at hmain
    calc eLpNorm (T f) q ν
        = ((eLpNorm f p μ)⁻¹ * eLpNorm (T f) q ν) * eLpNorm f p μ := by
          rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hf0 hf_top, one_mul]
      _ ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := mul_le_mul_left hmain _
  let fz := rieszFamily p p₀ p₁ f'
  have hTfz : ∀ z, T (fz z) = fun x ↦
      ∑ c ∈ f'.range.erase 0, rieszCoeff p p₀ p₁ c z * T (sfInd f' c) x := fun z ↦ by
    dsimp [fz, rieszFamily]; rw [map_sum]
    ext x; simp [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hf_at_θ : fz (θ : ℂ) = f' := rieszFamily_at_theta hp₀ hp₁ hθ0 hθ1 hp_eq f'
  have hp_imp := interp_top_endpoints hθ_pos hθ_lt1 hp_eq
  have hfz0 : ∀ z : ℂ, z.re = 0 → eLpNorm (fz z) p₀ μ ≤ 1 := fun z hz ↦
    rieszFamily_norm_le_one hp1 hf'_one hp₀ (fun _ ↦ by simp [hz]) (fun h ↦ (hp_imp h).1)
  have hfz1 : ∀ z : ℂ, z.re = 1 → eLpNorm (fz z) p₁ μ ≤ 1 := fun z hz ↦
    rieszFamily_norm_le_one hp1 hf'_one hp₁ (fun _ ↦ by simp [hz]) (fun h ↦ (hp_imp h).2)
  have hTind_fin : ∀ c ∈ f'.range.erase 0,
      eLpNorm (T (sfInd f' c)) q₀ ν < ⊤ ∧ eLpNorm (T (sfInd f' c)) q₁ ν < ⊤ := fun c hc ↦
    ⟨lt_of_le_of_lt (hT₀ _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (sfInd_eLpNorm_lt_top f' c hp₀ fun h0t ↦
        sf_fiber_measure_lt_top hp0 (fun hpt ↦ h0t (hp_imp hpt).1) (by simp [hf'_one]) hc)),
     lt_of_le_of_lt (hT₁ _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (sfInd_eLpNorm_lt_top f' c hp₁ fun h1t ↦
        sf_fiber_measure_lt_top hp0 (fun hpt ↦ h1t (hp_imp hpt).2) (by simp [hf'_one]) hc))⟩
  -- Closure of verticalStrip 0 1 equals verticalClosedStrip 0 1
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 1) =
      Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    ext z; constructor
    · intro hz
      exact closure_minimal
        (show Complex.HadamardThreeLines.verticalStrip 0 1 ⊆
            Complex.HadamardThreeLines.verticalClosedStrip 0 1 from fun _ hu ↦ ⟨hu.1.le, hu.2.le⟩)
        (isClosed_Icc.preimage Complex.continuous_re) hz
    · intro hz
      have hmem : z.re ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hz
      rw [Metric.mem_closure_iff] at hmem ⊢
      intro ε hε
      obtain ⟨r, hr, hdist⟩ := hmem ε hε
      refine ⟨(⟨r, z.im⟩ : ℂ), hr, ?_⟩
      rw [Complex.dist_eq, show z - (⟨r, z.im⟩ : ℂ) = ((z.re - r : ℝ) : ℂ) by
        apply Complex.ext <;> simp, Complex.norm_real]
      simpa [Real.dist_eq] using hdist
  by_cases hq_top : q = ⊤
  · -- Endpoint `q = ∞` (`q₀ = q₁ = ∞`): pointwise Hadamard on countable dense rational sets!
    have hq01 := interp_top_endpoints hθ_pos hθ_lt1 hq_eq hq_top
    have hnull_q0 : ∀ᵐ x ∂ν, ∀ r : ℚ, ‖T (fz ((0 : ℂ) + Complex.I * (r : ℂ))) x‖ ≤ M₀ := by
      rw [ae_all_iff]; intro r
      have hle : eLpNorm (T (fz ((0 : ℂ) + Complex.I * (r : ℂ)))) ⊤ ν ≤ ENNReal.ofReal M₀ := by
        rw [← hq01.1]
        exact (hT₀ _).trans (by
          simpa [mul_one] using mul_le_mul_right (hfz0 _ (by simp)) (ENNReal.ofReal M₀))
      rw [eLpNorm_exponent_top (hT_meas _)] at hle
      filter_upwards [ae_le_eLpNormEssSup (f := T (fz ((0 : ℂ) + Complex.I * (r : ℂ)))) (μ := ν)]
        with x hx
      have := hx.trans hle
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM₀_pos.le] at this
    have hnull_q1 : ∀ᵐ x ∂ν, ∀ r : ℚ, ‖T (fz ((1 : ℂ) + Complex.I * (r : ℂ))) x‖ ≤ M₁ := by
      rw [ae_all_iff]; intro r
      have hle : eLpNorm (T (fz ((1 : ℂ) + Complex.I * (r : ℂ)))) ⊤ ν ≤ ENNReal.ofReal M₁ := by
        rw [← hq01.2]
        exact (hT₁ _).trans (by
          simpa [mul_one] using mul_le_mul_right (hfz1 _ (by simp)) (ENNReal.ofReal M₁))
      rw [eLpNorm_exponent_top (hT_meas _)] at hle
      filter_upwards [ae_le_eLpNormEssSup (f := T (fz ((1 : ℂ) + Complex.I * (r : ℂ)))) (μ := ν)]
        with x hx
      have := hx.trans hle
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM₁_pos.le] at this
    rw [hq_top, eLpNorm_exponent_top (hT_meas f')]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hnull_q0, hnull_q1] with x hx0 hx1
    let Fx : ℂ → ℂ := fun z ↦ ∑ c ∈ f'.range.erase 0, rieszCoeff p p₀ p₁ c z * T (sfInd f' c) x
    have hFx_eq : ∀ z, Fx z = T (fz z) x := fun z ↦ (congrFun (hTfz z) x).symm
    have hFx_hd : DiffContOnCl ℂ Fx (Complex.HadamardThreeLines.verticalStrip 0 1) :=
      ⟨DifferentiableOn.fun_sum fun c hc ↦
          (rieszCoeff_reg (Finset.mem_erase.mp hc).1).1.1.mul_const _,
       continuousOn_finsetSum _ fun c hc ↦
          (rieszCoeff_reg (Finset.mem_erase.mp hc).1).1.2.mul_const _⟩
    have hFx_B : BddAbove ((norm ∘ Fx) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      choose Bc hBc using fun c (hc : c ∈ f'.range.erase 0) ↦
        (rieszCoeff_reg (p := p) (p₀ := p₀) (p₁ := p₁) (Finset.mem_erase.mp hc).1).2
      refine ⟨∑ c ∈ f'.range.erase 0,
        (if hc : c ∈ f'.range.erase 0 then max (Bc c hc) 0 else 0) * ‖T (sfInd f' c) x‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦ by
        rw [dite_eq_left hc, norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hBc c hc ⟨z, hz, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
    have hFx_cont : ContinuousOn Fx (Complex.HadamardThreeLines.verticalClosedStrip 0 1) :=
      hcl ▸ hFx_hd.2
    have hFx0 : ∀ z : ℂ, z.re = 0 → ‖Fx z‖ ≤ M₀ := fun z hz ↦
      tendsto_line_le_of_rat hFx_cont ⟨le_rfl, zero_le_one⟩
        (fun r ↦ by rw [hFx_eq]; exact hx0 r) hz
    have hFx1 : ∀ z : ℂ, z.re = 1 → ‖Fx z‖ ≤ M₁ := fun z hz ↦
      tendsto_line_le_of_rat hFx_cont ⟨zero_le_one, le_rfl⟩
        (fun r ↦ by rw [hFx_eq]; exact hx1 r) hz
    have hres := hadamard_three_lines_complex hFx_hd hFx_B hFx0 hFx1
      (z := (θ : ℂ)) (by simpa using hθ0) (by simpa using hθ1)
    rw [hFx_eq, hf_at_θ] at hres
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by simpa using hres)
  · -- Main case `1 ≤ q < ∞`: dualize over finite-measure simple functions `g`!
    set q₀' : ℝ≥0∞ := (1 - q₀⁻¹)⁻¹
    set q₁' : ℝ≥0∞ := (1 - q₁⁻¹)⁻¹
    set q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
    have hq₀'_eq : q₀'⁻¹ = 1 - q₀⁻¹ := inv_inv _
    have hq₁'_eq : q₁'⁻¹ = 1 - q₁⁻¹ := inv_inv _
    have hq'_eq : q'⁻¹ = 1 - q⁻¹ := inv_inv _
    have hq₀'1 : 1 ≤ q₀' := ENNReal.inv_le_one.mp (hq₀'_eq ▸ tsub_le_self)
    have hq₁'1 : 1 ≤ q₁' := ENNReal.inv_le_one.mp (hq₁'_eq ▸ tsub_le_self)
    have hq'1 : 1 ≤ q' := ENNReal.inv_le_one.mp (hq'_eq ▸ tsub_le_self)
    have hq'_interp := dual_exp_interp hq₀ hq₁ hθ0 hθ1 hq_eq hq₀'_eq hq₁'_eq hq'_eq
    have hTf_fin_i : ∀ r : ℝ≥0∞, 1 ≤ r →
        (∀ c ∈ f'.range.erase 0, eLpNorm (T (sfInd f' c)) r ν < ⊤) →
        eLpNorm (T f') r ν < ⊤ := fun r hr1 hc_fin ↦ by
      have hsum_fin : ∀ (S : Finset ℂ), (∀ c ∈ S, c ∈ f'.range.erase 0) →
          eLpNorm (T (∑ c ∈ S, c • sfInd f' c)) r ν < ⊤ := by
        intro S hS; classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, map_add]
          refine lt_of_le_of_lt (eLpNorm_add_le hr1)
            (ENNReal.add_lt_top.mpr ⟨?_, ih fun c hc ↦ hS c (Finset.mem_insert_of_mem hc)⟩)
          rw [map_smul, eLpNorm_const_smul]
          exact ENNReal.mul_lt_top enorm_lt_top (hc_fin a (hS a (Finset.mem_insert_self a s)))
      rw [sf_eq_sum_ind f']; exact hsum_fin _ fun _ h ↦ h
    have hTf_fin : eLpNorm (T f') q ν < ⊤ :=
      lt_of_le_of_lt (eLpNorm_interp_le (hT_meas f') hq₀ hq₁ hθ0 hθ1 hq_eq)
        (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg h1θ_pos.le
            (hTf_fin_i q₀ hq₀ fun c hc ↦ (hTind_fin c hc).1).ne)
          (ENNReal.rpow_lt_top_of_nonneg hθ_pos.le
            (hTf_fin_i q₁ hq₁ fun c hc ↦ (hTind_fin c hc).2).ne))
    refine eLpNorm_le_of_simple_dual hq1 hq_top hq'_eq
      (mul_nonneg (Real.rpow_nonneg hM₀_pos.le _) (Real.rpow_nonneg hM₁_pos.le _))
      (hT_meas f') hTf_fin fun g hg_fib hg_norm ↦ ?_
    by_cases hg0 : eLpNorm g q' ν = 0
    · have hga := (eLpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hq'1).ne').mp hg0
      rw [integral_eq_zero_of_ae (by filter_upwards [hga] with x hx; simp [hx]), norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hM₀_pos.le _) (Real.rpow_nonneg hM₁_pos.le _)
    have hg_lt_top : eLpNorm g q' ν < ⊤ := lt_of_le_of_lt hg_norm ENNReal.one_lt_top
    set sg : ℝ := (eLpNorm g q' ν).toReal
    have hsg_pos : 0 < sg := ENNReal.toReal_pos hg0 hg_lt_top.ne
    have hsg_le1 : sg ≤ 1 := by simpa [sg] using ENNReal.toReal_mono ENNReal.one_ne_top hg_norm
    set g' : SimpleFunc β ℂ := ((sg⁻¹ : ℝ) : ℂ) • g
    have hg'_inv : ‖((sg⁻¹ : ℝ) : ℂ)‖ₑ = (eLpNorm g q' ν)⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsg_pos.le),
          ENNReal.ofReal_inv_of_pos hsg_pos, ENNReal.ofReal_toReal hg_lt_top.ne]
    have hg'_one : eLpNorm g' q' ν = 1 := by
      change eLpNorm (((sg⁻¹ : ℝ) : ℂ) • (g : β → ℂ)) q' ν = 1
      rw [eLpNorm_const_smul, hg'_inv, ENNReal.inv_mul_cancel hg0 hg_lt_top.ne]
    have hg'_fib : ∀ d ∈ g'.range.erase 0, ν (g' ⁻¹' {d}) < ⊤ := fun d hd ↦ by
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have hback : ∀ x, g' x = d → g x = ((sg : ℝ) : ℂ) * d := fun x hx ↦ by
        change ((sg⁻¹ : ℝ) : ℂ) * g x = d at hx
        rw [← hx, ← mul_assoc, show ((sg : ℝ) : ℂ) * ((sg⁻¹ : ℝ) : ℂ) = 1 by
          exact_mod_cast mul_inv_cancel₀ hsg_pos.ne', one_mul]
      obtain ⟨x₀, hx₀⟩ := g'.mem_range.mp (Finset.mem_erase.mp hd).2
      exact lt_of_le_of_lt (measure_mono fun x hx ↦ hback x hx)
        (hg_fib _ (Finset.mem_erase.mpr
          ⟨mul_ne_zero (by exact_mod_cast hsg_pos.ne') hd0, g.mem_range.mpr ⟨x₀, hback x₀ hx₀⟩⟩))
    let gz := rieszFamily q' q₀' q₁' g'
    have hg_at_θ : gz (θ : ℂ) = g' := rieszFamily_at_theta hq₀'1 hq₁'1 hθ0 hθ1 hq'_interp g'
    have hq'_imp := interp_top_endpoints hθ_pos hθ_lt1 hq'_interp
    have hgz0 : ∀ z : ℂ, z.re = 0 → eLpNorm (gz z) q₀' ν ≤ 1 := fun z hz ↦
      rieszFamily_norm_le_one hq'1 hg'_one hq₀'1 (fun _ ↦ by simp [hz]) (fun h ↦ (hq'_imp h).1)
    have hgz1 : ∀ z : ℂ, z.re = 1 → eLpNorm (gz z) q₁' ν ≤ 1 := fun z hz ↦
      rieszFamily_norm_le_one hq'1 hg'_one hq₁'1 (fun _ ↦ by simp [hz]) (fun h ↦ (hq'_imp h).2)
    let F : ℂ → ℂ := fun z ↦
      ∑ c ∈ f'.range.erase 0, ∑ d ∈ g'.range.erase 0,
        (rieszCoeff p p₀ p₁ c z * rieszCoeff q' q₀' q₁' d z) *
          ∫ x, T (sfInd f' c) x * sfInd g' d x ∂ν
    have hint_pair : ∀ c ∈ f'.range.erase 0, ∀ d ∈ g'.range.erase 0,
        Integrable (fun x ↦ T (sfInd f' c) x * sfInd g' d x) ν := fun c hc d hd ↦
      ⟨(hT_meas _).mul (sfInd g' d).aestronglyMeasurable,
       lt_of_le_of_lt (holder_lintegral_mul_le_eLpNorm hq₀ hq₀'_eq (hT_meas _)
         (sfInd g' d).aestronglyMeasurable)
         (ENNReal.mul_lt_top (hTind_fin c hc).1
           (sfInd_eLpNorm_lt_top g' d hq₀'1 fun _ ↦ hg'_fib d hd))⟩
    have hF_eq : ∀ z : ℂ, F z = ∫ x, T (fz z) x * gz z x ∂ν := fun z ↦ by
      dsimp [F]
      have hin : ∀ c ∈ f'.range.erase 0,
          ∑ d ∈ g'.range.erase 0, (rieszCoeff p p₀ p₁ c z * rieszCoeff q' q₀' q₁' d z) *
            ∫ x, T (sfInd f' c) x * sfInd g' d x ∂ν =
          ∫ x, ∑ d ∈ g'.range.erase 0, (rieszCoeff p p₀ p₁ c z * rieszCoeff q' q₀' q₁' d z) *
            (T (sfInd f' c) x * sfInd g' d x) ∂ν := fun c hc ↦ by
        rw [integral_finsetSum _ fun d hd ↦ (hint_pair c hc d hd).const_mul _]
        exact Finset.sum_congr rfl fun _ _ ↦ (integral_const_mul _ _).symm
      rw [Finset.sum_congr rfl hin, ← integral_finsetSum _ fun c hc ↦
        integrable_finsetSum _ fun d hd ↦ (hint_pair c hc d hd).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [hTfz z]; dsimp [gz, rieszFamily]; rw [sf_sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [SimpleFunc.smul_apply]; ring
    have hF_hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) :=
      ⟨DifferentiableOn.fun_sum fun c hc ↦ DifferentiableOn.fun_sum fun d hd ↦
          ((rieszCoeff_reg (Finset.mem_erase.mp hc).1).1.1.mul
            (rieszCoeff_reg (Finset.mem_erase.mp hd).1).1.1).mul_const _,
       continuousOn_finsetSum _ fun c hc ↦ continuousOn_finsetSum _ fun d hd ↦
          ((rieszCoeff_reg (Finset.mem_erase.mp hc).1).1.2.mul
            (rieszCoeff_reg (Finset.mem_erase.mp hd).1).1.2).mul_const _⟩
    have hF_B : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      choose Bc hBc using fun c (hc : c ∈ f'.range.erase 0) ↦
        (rieszCoeff_reg (p := p) (p₀ := p₀) (p₁ := p₁) (Finset.mem_erase.mp hc).1).2
      choose Bd hBd using fun d (hd : d ∈ g'.range.erase 0) ↦
        (rieszCoeff_reg (p := q') (p₀ := q₀') (p₁ := q₁') (Finset.mem_erase.mp hd).1).2
      refine ⟨∑ c ∈ f'.range.erase 0, ∑ d ∈ g'.range.erase 0,
        ((if hc : c ∈ f'.range.erase 0 then max (Bc c hc) 0 else 0) *
         (if hd : d ∈ g'.range.erase 0 then max (Bd d hd) 0 else 0)) *
        ‖∫ x, T (sfInd f' c) x * sfInd g' d x ∂ν‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ by
          rw [dite_eq_left hc, dite_eq_left hd, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul ((hBc c hc ⟨z, hz, rfl⟩).trans (le_max_left _ _))
              ((hBd d hd ⟨z, hz, rfl⟩).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)))
    have hF_0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₀ := fun z hz ↦ by
      rw [hF_eq z]
      have hpr : eLpNorm (T (fz z)) q₀ ν * eLpNorm (gz z) q₀' ν ≤ ENNReal.ofReal M₀ :=
        (mul_le_mul' (hT₀ _) (hgz0 z hz)).trans <|
          (mul_le_mul_left (mul_le_mul_right (hfz0 z hz) _) _).trans_eq (by simp)
      exact (holder_norm_integral_le hq₀ hq₀'_eq (hT_meas _) (gz z).aestronglyMeasurable
        (lt_of_le_of_lt hpr ENNReal.ofReal_lt_top)).trans
        (by simpa [ENNReal.toReal_ofReal hM₀_pos.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hpr)
    have hF_1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M₁ := fun z hz ↦ by
      rw [hF_eq z]
      have hpr : eLpNorm (T (fz z)) q₁ ν * eLpNorm (gz z) q₁' ν ≤ ENNReal.ofReal M₁ :=
        (mul_le_mul' (hT₁ _) (hgz1 z hz)).trans <|
          (mul_le_mul_left (mul_le_mul_right (hfz1 z hz) _) _).trans_eq (by simp)
      exact (holder_norm_integral_le hq₁ hq₁'_eq (hT_meas _) (gz z).aestronglyMeasurable
        (lt_of_le_of_lt hpr ENNReal.ofReal_lt_top)).trans
        (by simpa [ENNReal.toReal_ofReal hM₁_pos.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hpr)
    have hres := hadamard_three_lines_complex hF_hd hF_B hF_0 hF_1
      (z := (θ : ℂ)) (by simpa using hθ0) (by simpa using hθ1)
    rw [hF_eq, hf_at_θ, hg_at_θ] at hres
    simp only [Complex.ofReal_re] at hres
    have hscale : ∫ x, T f' x * g' x ∂ν = ((sg⁻¹ : ℝ) : ℂ) * ∫ x, T f' x * g x ∂ν := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp [g', SimpleFunc.smul_apply]; ring)
    rw [hscale, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsg_pos.le)] at hres
    calc ‖∫ x, T f' x * g x ∂ν‖
        = sg * (sg⁻¹ * ‖∫ x, T f' x * g x ∂ν‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsg_pos.ne', one_mul]
      _ ≤ 1 * (M₀ ^ (1 - θ) * M₁ ^ θ) := mul_le_mul hsg_le1 hres (by positivity) zero_le_one
      _ = M₀ ^ (1 - θ) * M₁ ^ θ := one_mul _

/-! ### Part 4: Finite Abelian Fourier Plancherel & Hausdorff–Young Inequality -/

/-- Fourier transform on a finite abelian group `G` via Mathlib additive characters
`AddChar G ℂ`: `finDFT f ψ = ∑ g : G, f g * ψ (-g)`. -/
noncomputable def finDFT {G : Type*} [Fintype G] [AddCommGroup G] :
    (G → ℂ) →ₗ[ℂ] (AddChar G ℂ → ℂ) where
  toFun f ψ := ∑ g : G, f g * ψ (-g)
  map_add' f₁ f₂ := by ext ψ; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext ψ; simp [Finset.mul_sum, mul_assoc]

/-- Every complex additive character on a finite abelian group takes values on the unit circle. -/
theorem addChar_norm_eq_one {G : Type*} [Finite G] [AddCommGroup G]
    (ψ : AddChar G ℂ) (g : G) : ‖ψ g‖ = 1 := by
  let := Fintype.ofFinite G
  have hpow : ψ g ^ Fintype.card G = 1 := by
    rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnpow : ‖ψ g‖ ^ Fintype.card G = 1 := by rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨g⟩
  have h := congrArg (fun r : ℝ ↦ r ^ ((Fintype.card G : ℝ)⁻¹)) hnpow
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), Real.rpow_one, Real.one_rpow] at h
  exact h

/-- **Exact Plancherel / Parseval Identity on ANY Finite Abelian Group `G`**. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Plancherel identity on finite abelian groups)"]
theorem finDFT_plancherel {G : Type*} [Fintype G] [AddCommGroup G] (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖finDFT f ψ‖ ^ 2 = (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 := by
  classical
  have hcomplex : ∑ ψ : AddChar G ℂ, finDFT f ψ * conj (finDFT f ψ) =
      (Fintype.card G : ℂ) * ∑ g : G, f g * conj (f g) := by
    have hexp : ∀ ψ : AddChar G ℂ, finDFT f ψ * conj (finDFT f ψ) =
        ∑ g : G, ∑ h : G, (f g * conj (f h)) * ψ (h - g) := fun ψ ↦ by
      dsimp [finDFT]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hconj : conj (ψ (-h)) = ψ h := by
        have hunit : ψ (-h) * conj (ψ (-h)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, addChar_norm_eq_one, one_pow,
              Complex.ofReal_one]
        have hinv : ψ (-h) * ψ h = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv)
          (hunit.trans hinv.symm)
      rw [map_mul, hconj, show h - g = (-g) + h by abel, AddChar.map_add_eq_mul]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    calc ∑ g : G, ∑ ψ : AddChar G ℂ, ∑ h : G, (f g * conj (f h)) * ψ (h - g)
        = ∑ g : G, ∑ h : G, (f g * conj (f h)) * ∑ ψ : AddChar G ℂ, ψ (h - g) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ g : G, ∑ h : G, (f g * conj (f h)) *
            (if h - g = 0 then (Fintype.card G : ℂ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [AddChar.sum_apply_eq_ite]
      _ = ∑ g : G, (f g * conj (f g)) * (Fintype.card G : ℂ) :=
          Finset.sum_congr rfl fun g _ ↦ by
            rw [Finset.sum_eq_single g]
            · simp
            · intro h _ hne; simp [sub_eq_zero, hne]
            · intro hnot; exact (hnot (Finset.mem_univ g)).elim
      _ = (Fintype.card G : ℂ) * ∑ g : G, f g * conj (f g) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hreal := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hreal
  exact hreal

/-- **Hausdorff–Young Inequality on ANY Finite Abelian Group `G`** (counting measure).
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Hausdorff–Young inequality on finite abelian groups)"]
theorem hausdorff_young_finite_abelian {G : Type*} [Fintype G] [AddCommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    [MeasurableSpace (AddChar G ℂ)] [DiscreteMeasurableSpace (AddChar G ℂ)]
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) (f : G → ℂ) :
    eLpNorm (finDFT f) q Measure.count ≤
      ENNReal.ofReal ((Fintype.card G : ℝ) ^ (1 - 1 / p.toReal)) *
        eLpNorm f p Measure.count := by
  classical
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_r_pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast hcard_pos
  have hp_ne_top : p ≠ ⊤ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq0 : q ≠ 0 := fun h ↦ by
    rw [h, ENNReal.inv_zero, add_top] at hpq; exact ENNReal.top_ne_one hpq
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  have hpr_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_ne_top hp1
  have hpr_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  set θ : ℝ := 2 * (1 - 1 / p.toReal)
  have hθ0 : 0 ≤ θ :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (div_le_one_of_le₀ hpr_ge1 hpr_pos.le))
  have hθ1 : θ ≤ 1 := by
    have : 1 / 2 ≤ 1 / p.toReal := one_div_le_one_div_of_le hpr_pos hpr_le2
    linarith
  have h2_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [inv_one, mul_one, h2_inv, ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (mul_nonneg hθ0 (by norm_num))]
    have hr : (1 - θ) + θ * (1 / 2) = p.toReal⁻¹ := by dsimp [θ]; field_simp [hpr_pos.ne']; ring
    rw [hr, ENNReal.ofReal_inv_of_pos hpr_pos, ENNReal.ofReal_toReal hp_ne_top]
  have hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, h2_inv, ← ENNReal.ofReal_mul hθ0]
    have hadd := congrArg ENNReal.toReal hpq
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_inv, ENNReal.toReal_one] at hadd
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq0)]
    congr 1
    have hq_r : q⁻¹.toReal = 1 - p.toReal⁻¹ := by linarith
    rw [hq_r]; dsimp [θ]; field_simp [hpr_pos.ne']
  let T : SimpleFunc G ℂ →ₗ[ℂ] (AddChar G ℂ → ℂ) :=
    { toFun := fun s ↦ finDFT (s : G → ℂ)
      map_add' := fun s₁ s₂ ↦ finDFT.map_add (s₁ : G → ℂ) (s₂ : G → ℂ)
      map_smul' := fun c s ↦ finDFT.map_smul c (s : G → ℂ) }
  have hT₀ : ∀ s : SimpleFunc G ℂ,
      eLpNorm (T s) ⊤ Measure.count ≤ ENNReal.ofReal 1 * eLpNorm s 1 Measure.count := fun s ↦ by
    rw [ENNReal.ofReal_one, one_mul,
        eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm s.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun ψ ↦ ?_)
    rw [lintegral_fintype]; simp only [Measure.count_singleton, mul_one]
    calc ‖finDFT (s : G → ℂ) ψ‖ₑ
        ≤ ∑ g : G, ‖s g * ψ (-g)‖ₑ := enorm_sum_le _ _
      _ = ∑ g : G, ‖s g‖ₑ := Finset.sum_congr rfl fun g _ ↦ by
          rw [enorm_mul, ← ofReal_norm (ψ (-g)), addChar_norm_eq_one, ENNReal.ofReal_one, mul_one]
  have hT₁ : ∀ s : SimpleFunc G ℂ,
      eLpNorm (T s) 2 Measure.count ≤
        ENNReal.ofReal (Real.sqrt (Fintype.card G : ℝ)) * eLpNorm s 2 Measure.count := fun s ↦ by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) s.aestronglyMeasurable]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [htwo]
    have hL : ∫⁻ ψ : AddChar G ℂ, ‖T s ψ‖ₑ ^ (2 : ℝ) ∂Measure.count =
        ENNReal.ofReal (∑ ψ : AddChar G ℂ, ‖finDFT (s : G → ℂ) ψ‖ ^ 2) := by
      rw [lintegral_fintype]
      simp_rw [Measure.count_singleton, mul_one, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
    have hR : ∫⁻ g : G, ‖s g‖ₑ ^ (2 : ℝ) ∂Measure.count =
        ENNReal.ofReal (∑ g : G, ‖s g‖ ^ 2) := by
      rw [lintegral_fintype]
      simp_rw [Measure.count_singleton, mul_one, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
    rw [hL, hR, finDFT_plancherel, ENNReal.ofReal_mul hcard_r_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg hcard_r_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let fs : SimpleFunc G ℂ :=
    ⟨f, fun x ↦ measurable_of_countable f (measurableSet_singleton x),
      (Set.finite_range f).subset Subset.rfl⟩
  have hrt := riesz_thorin_simple (μ := Measure.count) (ν := Measure.count)
    le_rfl (by norm_num) le_top (by norm_num) hθ0 hθ1 zero_le_one (Real.sqrt_nonneg _)
    hp_eq hq_eq T (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable) hT₀ hT₁ fs
  have hconst : (1 : ℝ) ^ (1 - θ) * Real.sqrt (Fintype.card G : ℝ) ^ θ =
      (Fintype.card G : ℝ) ^ (1 - 1 / p.toReal) := by
    rw [Real.one_rpow, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hcard_r_pos.le]
    congr 1; dsimp [θ]; ring
  rw [hconst] at hrt
  exact hrt

/-- **Normalized Hausdorff–Young Inequality on ANY Finite Abelian Group `G`** (constant `1`!).
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Normalized Hausdorff–Young inequality)"]
theorem hausdorff_young_finite_abelian_normalized {G : Type*} [Fintype G] [AddCommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    [MeasurableSpace (AddChar G ℂ)] [DiscreteMeasurableSpace (AddChar G ℂ)]
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p⁻¹ + q⁻¹ = 1) (f : G → ℂ) :
    eLpNorm (finDFT f) q ((Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count) ≤
      eLpNorm f p Measure.count := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_r_pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast hcard_pos
  have hhy := hausdorff_young_finite_abelian hp1 hp2 hpq f
  have hp_ne_top : p ≠ ⊤ := (lt_of_le_of_lt hp2 (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  by_cases hqt : q = ⊤
  · subst hqt
    have hp_eq1 : p = 1 := by
      rw [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hpq; exact hpq
    have hc_ne0 : ((Fintype.card G : ℝ≥0∞)⁻¹) ≠ 0 := by
      rw [ne_eq, ENNReal.inv_eq_zero]; exact ENNReal.natCast_ne_top _
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable]
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable] at hhy
    have hsmul : eLpNormEssSup (finDFT f) ((Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count) ≤
        eLpNormEssSup (finDFT f) Measure.count :=
      essSup_le_of_ae_le _ (by
        change ∀ᵐ x ∂((Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count),
          ‖finDFT f x‖ₑ ≤ eLpNormEssSup (finDFT f) Measure.count
        rw [ae_iff, Measure.smul_apply, smul_eq_mul,
            ae_iff.mp (ae_le_eLpNormEssSup (f := finDFT f) (μ := Measure.count)), mul_zero])
    exact hsmul.trans (by simpa [hp_eq1] using hhy)
  · have hq0 : q ≠ 0 := fun h ↦ by
      rw [h, ENNReal.inv_zero, add_top] at hpq; exact ENNReal.top_ne_one hpq
    have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hq_inv : 1 / q.toReal = 1 - 1 / p.toReal := by
      have h := congrArg ENNReal.toReal hpq
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
      rw [one_div, one_div]; linarith
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt
          (measurable_of_countable _).aestronglyMeasurable,
        lintegral_smul_measure, smul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hqr_pos.le),
        ← eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt
          (measurable_of_countable _).aestronglyMeasurable]
    refine (mul_le_mul_right hhy _).trans_eq ?_
    rw [← mul_assoc]
    have hcancel : (Fintype.card G : ℝ≥0∞)⁻¹ ^ (1 / q.toReal) *
        ENNReal.ofReal ((Fintype.card G : ℝ) ^ (1 - 1 / p.toReal)) = 1 := by
      rw [← hq_inv, ENNReal.inv_rpow, ← ENNReal.ofReal_natCast (Fintype.card G),
          ENNReal.ofReal_rpow_of_nonneg hcard_r_pos.le (div_nonneg zero_le_one hqr_pos.le)]
      have hpos := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hcard_r_pos (1 / q.toReal))
      exact ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top
    rw [hcancel, one_mul]

end OptimizationDynamics.Foundations.MeasureTheory.RieszThorinInterpolation
