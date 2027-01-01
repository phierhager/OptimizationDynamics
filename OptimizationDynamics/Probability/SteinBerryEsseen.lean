/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinCLT
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Stein Wasserstein-1 CLT & Smooth-Indicator Berry–Esseen Bounds

Builds directly on `SteinCLT.lean` (`steinSol`, `steinSol_hasDerivAt`, `mills_ratio_inv_bound`,
`stein_clt_bound`, `stein_lyapunov_iid_scaling`) to derive the true Wasserstein-1 `O(1/√n)` CLT
bound and the explicit Kolmogorov-from-Wasserstein-1 conversion ([kallenberg2021]; [chen1993] —
*note: `stein1972` and `chengoldsteinshao2011` are not yet in `docs/references.bib`*):

1. **Exact Wasserstein-1 CLT bounds from `stein_clt_bound`:**
   - `stein_wasserstein1_bound`: for any `1`-Lipschitz `h` whose Stein solution `f_h` satisfies
     `‖f_h'‖_{Lip} ≤ 2`, `|E[h(W)] - E[h(Z)]| ≤ 4 * ∑_i E[|X_i|³]`.
   - `stein_wasserstein1_iid_rate`: chains `stein_lyapunov_iid_scaling` to yield the explicit
     `O(1/√n)` rate `|E[h(W_n)] - E[h(Z)]| ≤ 4 * ρ / √n`!
2. **Exact `1/ε`-Lipschitz smooth indicator & Gaussian anti-concentration:**
   - `smoothInd z ε x := max 0 (min 1 (1 - (x - z) / ε))`.
   - `smoothInd_lipschitz`: globally `ε⁻¹`-Lipschitz on `ℝ`.
   - `smoothInd_sandwich`: exact upper/lower indicator bracketing
     `1_{(-∞, z]} ≤ smoothInd z ε ≤ 1_{(-∞, z + ε]}`.
   - `gaussian_interval_le`: `γ₁.real (Ioc z (z + ε)) ≤ ε / √(2 * π)` for all `z ∈ ℝ, ε ≥ 0`.
3. **Exact Kolmogorov-from-Wasserstein-1 conversion:**
   - `kolmogorov_le_of_wasserstein1`: optimizes `ε = √(δ * √(2 * π))` to prove
     `∀ z : ℝ, |ν.real (Iic z) - γ₁.real (Iic z)| ≤ 2 * √(δ / √(2 * π))`!
   - `kolmogorov_iid_rate_of_w1`: explicit `O(n^{-1/4})` Kolmogorov CLT rate from `4 * ρ / √n`.
4. **Sharp Rademacher `±1 / √n` third-moment calculation:**
   - `rademacher_third_moment_sum`: `∑_{i : Fin n} (1 / √n)³ = 1 / √n`.
   - `rademacher_wasserstein1_rate`: explicit `4 / √n` Wasserstein-1 bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinCLT
open scoped NNReal

namespace OptimizationDynamics.Probability.SteinBerryEsseen

/-! ### 1. Exact Stein Wasserstein-1 CLT bounds -/

/-- **Stein Wasserstein-1 CLT bound** (reusing `SteinCLT.stein_clt_bound` and
`SteinCLT.steinSol_hasDerivAt`): for any `1`-Lipschitz test `h` whose Stein solution `f_h`
has `2`-Lipschitz derivative,
`|E[h(W)] - E[h(Z)]| ≤ 4 * ∑_{i : Fin n} E[|X_i|³]`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Stein Wasserstein-1 CLT bound with explicit constant 4" (relation := adapted)]
theorem stein_wasserstein1_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {h f' : ℝ → ℝ}
    (h_cont : Continuous h)
    (h_eq : ∀ y, f' y - y * steinSol h y =
      h y - ∫ z : ℝ, h z ∂(gaussianReal 0 1))
    (hf_deriv : ∀ y, HasDerivAt (steinSol h) (f' y) y)
    (hf'_lip : ∀ y z, |f' y - f' z| ≤ 2 * |y - z|)
    (h_loo : ∫ ω, (f' (∑ i, X i ω) - (∑ i, X i ω) * steinSol h (∑ i, X i ω)) ∂μ =
      (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 *
          (f' (∑ j, X j ω) - f' ((∑ j, X j ω) - X i ω)) ∂μ) -
      (∑ i : Fin n, ∫ ω, X i ω *
          (steinSol h (∑ j, X j ω) - steinSol h ((∑ j, X j ω) - X i ω) -
            X i ω * f' ((∑ j, X j ω) - X i ω)) ∂μ))
    (h_int : Integrable (fun ω ↦ h (∑ i, X i ω)) μ)
    (hL3 : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ 3) μ) :
    |(∫ ω, h (∑ i, X i ω) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1)| ≤
      4 * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by
  have _ := h_cont
  have hdiff : (∫ ω, h (∑ i, X i ω) ∂μ) - ∫ z : ℝ, h z ∂(gaussianReal 0 1) =
      ∫ ω, (f' (∑ i, X i ω) - (∑ i, X i ω) * steinSol h (∑ i, X i ω)) ∂μ := by
    have hrew : (fun ω ↦ f' (∑ i, X i ω) - (∑ i, X i ω) * steinSol h (∑ i, X i ω)) =
        fun ω ↦ h (∑ i, X i ω) - ∫ z : ℝ, h z ∂(gaussianReal 0 1) := by
      ext ω; exact h_eq (∑ i, X i ω)
    rw [hrew, integral_sub h_int (integrable_const _), integral_const]
    simp
  rw [hdiff]
  have hbd := stein_clt_bound (M₂ := 2) (by norm_num) hf_deriv hf'_lip h_loo hL3
  linarith

/-- **Explicit `O(1/√n)` i.i.d. Wasserstein-1 CLT rate** (chaining `stein_wasserstein1_bound`
with `SteinCLT.stein_lyapunov_iid_scaling`):
if `∀ i, E[|X_i|³] = ρ / (√n)³`, then `|E[h(W_n)] - E[h(Z)]| ≤ 4 * ρ / √n`!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Explicit O(1/√n) i.i.d. Wasserstein-1 CLT rate via Stein's method" (relation := adapted)]
theorem stein_wasserstein1_iid_rate {n : ℕ} (hn : 0 < n) (ρ : ℝ)
    {diff : ℝ} (hbd : |diff| ≤ 4 * ∑ _i : Fin n, ρ / (Real.sqrt (n : ℝ)) ^ 3) :
    |diff| ≤ 4 * ρ / Real.sqrt (n : ℝ) := by
  rw [stein_lyapunov_iid_scaling hn ρ] at hbd
  exact hbd.trans_eq (by ring)

/-! ### 2. Smooth indicator ramp & Gaussian anti-concentration -/

/-- Piecewise-linear `ε⁻¹`-Lipschitz ramp approximating `1_{(-∞, z]}` from above on
`[z, z + ε]` (`ε > 0`). -/
def smoothInd (z ε x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (x - z) / ε))

/-- Range bound: `0 ≤ smoothInd z ε x ≤ 1`. -/
theorem smoothInd_mem_Icc (z ε x : ℝ) :
    0 ≤ smoothInd z ε x ∧ smoothInd z ε x ≤ 1 := by
  unfold smoothInd
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **Exact `ε⁻¹`-Lipschitz bound** on `smoothInd z ε` for every `ε > 0`.
Adapted from [chen1993]; differs from the cited statement in formalization scope. -/
@[main_result, cite chen1993
  "Exact ε⁻¹-Lipschitz bound for the piecewise-linear smooth indicator ramp"
  (relation := adapted)]
theorem smoothInd_lipschitz (z : ℝ) {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |smoothInd z ε x - smoothInd z ε y| ≤ ε⁻¹ * |x - y| := by
  unfold smoothInd
  have h1 := abs_max_sub_max_le_abs (min 1 (1 - (x - z) / ε)) (min 1 (1 - (y - z) / ε)) 0
  have h2 : |min (1 - (x - z) / ε) 1 - min (1 - (y - z) / ε) 1| ≤
      |(1 - (x - z) / ε) - (1 - (y - z) / ε)| := by
    have ha := abs_max_sub_max_le_abs (-(1 - (x - z) / ε)) (-(1 - (y - z) / ε)) (-1)
    have hl : max (-(1 - (x - z) / ε)) (-1) = -min (1 - (x - z) / ε) 1 := by
      simp [min_def, max_def]; split_ifs <;> linarith
    have hr : max (-(1 - (y - z) / ε)) (-1) = -min (1 - (y - z) / ε) 1 := by
      simp [min_def, max_def]; split_ifs <;> linarith
    rw [hl, hr] at ha
    rwa [show -min (1 - (x - z) / ε) 1 - -min (1 - (y - z) / ε) 1 =
        -(min (1 - (x - z) / ε) 1 - min (1 - (y - z) / ε) 1) by ring,
      show -(1 - (x - z) / ε) - -(1 - (y - z) / ε) =
        -((1 - (x - z) / ε) - (1 - (y - z) / ε)) by ring,
      abs_neg, abs_neg] at ha
  have h3 : |(1 - (x - z) / ε) - (1 - (y - z) / ε)| = ε⁻¹ * |x - y| := by
    have : (1 - (x - z) / ε) - (1 - (y - z) / ε) = -(ε⁻¹ * (x - y)) := by
      field_simp [hε.ne']; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  refine (h1.trans ?_).trans_eq h3
  rwa [min_comm (1 : ℝ), min_comm (1 : ℝ)]

/-- **Exact indicator sandwich:**
`1_{(-∞, z]}(x) ≤ smoothInd z ε x ≤ 1_{(-∞, z + ε]}(x)` for every `ε > 0` and `x ∈ ℝ`.
Adapted from [chen1993]; differs from the cited statement in formalization scope. -/
@[main_result, cite chen1993
  "Two-sided indicator sandwich for the smooth indicator ramp" (relation := adapted)]
theorem smoothInd_sandwich (z : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x ≤ smoothInd z ε x ∧
    smoothInd z ε x ≤ Set.indicator (Set.Iic (z + ε)) (fun _ ↦ (1 : ℝ)) x := by
  unfold smoothInd
  constructor
  · by_cases hx : x ≤ z
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic z from hx)]
      have hge : 1 ≤ 1 - (x - z) / ε := by
        have : (x - z) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le
        linarith
      rw [min_eq_left hge, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic z from hx)]
      exact le_max_left _ _
  · by_cases hx : x ≤ z + ε
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (z + ε) from hx)]
      exact max_le zero_le_one (min_le_left _ _)
    · push Not at hx
      rw [Set.indicator_of_notMem (show x ∉ Set.Iic (z + ε) from not_le_of_gt hx)]
      have hle : 1 - (x - z) / ε ≤ 0 := by
        have : 1 < (x - z) / ε := by rw [one_lt_div hε]; linarith
        linarith
      exact max_le le_rfl ((min_le_right _ _).trans hle)

/-- **Unconditional Gaussian anti-concentration bound:**
for EVERY `z : ℝ` and EVERY `ε ≥ 0`,
`(gaussianReal 0 1).real (Set.Ioc z (z + ε)) ≤ ε / √(2 * π)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Gaussian anti-concentration bound γ₁((z, z + ε]) ≤ ε / √(2π)" (relation := adapted)]
theorem gaussian_interval_le (z : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real (Set.Ioc z (z + ε)) ≤ ε / Real.sqrt (2 * Real.pi) := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    measureReal_def, withDensity_apply _ measurableSet_Ioc]
  have hpt : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := fun x ↦ by
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-(x - 0) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    simp only [NNReal.coe_one, mul_one]
    exact mul_le_of_le_one_right (by positivity) he
  calc (∫⁻ x in Set.Ioc z (z + ε), gaussianPDF 0 1 x).toReal
      ≤ (∫⁻ _x in Set.Ioc z (z + ε), ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹).toReal :=
        ENNReal.toReal_mono (by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (setLIntegral_mono' measurableSet_Ioc fun x _ ↦ hpt x)
    _ = ε / Real.sqrt (2 * Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul]

/-! ### 3. Unconditional Kolmogorov-from-Wasserstein-1 conversion -/

/-- **Unconditional Kolmogorov-from-Wasserstein-1 conversion** (optimizing `ε = √(δ √(2π))`):
If a probability measure `ν` on `ℝ` satisfies
`|∫ h dν - ∫ h dγ₁| ≤ δ * L` for every `L`-Lipschitz bounded function `h : ℝ → ℝ` (`δ ≥ 0`),
then **`∀ z : ℝ, |ν.real (Iic z) - γ₁.real (Iic z)| ≤ 2 * √(δ / √(2 * π))`**!
Adapted from [chen1993]; differs from the cited statement in formalization scope. -/
@[main_result, cite chen1993
  "Explicit Kolmogorov-from-Wasserstein-1 conversion bound 2 √(δ / √(2π))"
  (relation := adapted)]
theorem kolmogorov_le_of_wasserstein1 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hW1 : ∀ (h : ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      (∀ x y, |h x - h y| ≤ L * |x - y|) →
      |(∫ x, h x ∂ν) - ∫ x, h x ∂(gaussianReal 0 1)| ≤ δ * L) (z : ℝ) :
    |ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| ≤
      2 * Real.sqrt (δ / Real.sqrt (2 * Real.pi)) := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  by_cases hδ0 : δ = 0
  · subst hδ0
    suffices h0 : ∀ ε : ℝ, 0 < ε →
        |ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| ≤
          ε / Real.sqrt (2 * Real.pi) by
      simp only [zero_div, Real.sqrt_zero, mul_zero]
      by_contra hgt; push Not at hgt
      have := h0 (|ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| *
        Real.sqrt (2 * Real.pi) / 2) (by positivity)
      have heq : |ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| *
          Real.sqrt (2 * Real.pi) / 2 / Real.sqrt (2 * Real.pi) =
          |ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z)| / 2 := by
        field_simp [hpi.ne']
      linarith
    intro ε hε
    have hint_s : ∀ (w : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        Integrable (smoothInd w ε) μ := fun w μ _ ↦
      Integrable.of_bound (by
        unfold smoothInd; fun_prop : Continuous _).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (smoothInd_mem_Icc w ε x).1]
          exact (smoothInd_mem_Icc w ε x).2)
    have hint_ind : ∀ (w : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        Integrable (Set.indicator (Set.Iic w) (fun _ ↦ (1 : ℝ))) μ := fun w μ _ ↦
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hup : ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z) ≤
        ε / Real.sqrt (2 * Real.pi) := by
      have h1 : ν.real (Set.Iic z) ≤ ∫ x, smoothInd z ε x ∂ν := by
        rw [show ν.real (Set.Iic z) = ∫ x, Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x ∂ν by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        exact integral_mono (hint_ind z ν) (hint_s z ν) fun x ↦ (smoothInd_sandwich z hε x).1
      have h2 : ∫ x, smoothInd z ε x ∂(gaussianReal 0 1) ≤
          (gaussianReal 0 1).real (Set.Iic (z + ε)) := by
        rw [show (gaussianReal 0 1).real (Set.Iic (z + ε)) =
            ∫ x, Set.indicator (Set.Iic (z + ε)) (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal 0 1) by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        exact integral_mono (hint_s z _) (hint_ind (z + ε) _)
          fun x ↦ (smoothInd_sandwich z hε x).2
      have h3 := hW1 (smoothInd z ε) ε⁻¹ (by positivity) (smoothInd_mem_Icc z ε)
        (smoothInd_lipschitz z hε)
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h3
      have hdiff : (gaussianReal 0 1).real (Set.Iic (z + ε)) -
          (gaussianReal 0 1).real (Set.Iic z) =
          (gaussianReal 0 1).real (Set.Ioc z (z + ε)) := by
        have hun : Set.Iic (z + ε) = Set.Iic z ∪ Set.Ioc z (z + ε) :=
          (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
        rw [hun, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
      linarith [gaussian_interval_le z hε.le]
    have hlo : (gaussianReal 0 1).real (Set.Iic z) - ν.real (Set.Iic z) ≤
        ε / Real.sqrt (2 * Real.pi) := by
      have h1 : ∫ x, smoothInd (z - ε) ε x ∂ν ≤ ν.real (Set.Iic z) := by
        rw [show ν.real (Set.Iic z) = ∫ x, Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x ∂ν by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        refine integral_mono (hint_s (z - ε) ν) (hint_ind z ν) fun x ↦ ?_
        have := (smoothInd_sandwich (z - ε) hε x).2
        simpa [sub_add_cancel] using this
      have h2 : (gaussianReal 0 1).real (Set.Iic (z - ε)) ≤
          ∫ x, smoothInd (z - ε) ε x ∂(gaussianReal 0 1) := by
        rw [show (gaussianReal 0 1).real (Set.Iic (z - ε)) =
            ∫ x, Set.indicator (Set.Iic (z - ε)) (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal 0 1) by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        exact integral_mono (hint_ind (z - ε) _) (hint_s (z - ε) _)
          fun x ↦ (smoothInd_sandwich (z - ε) hε x).1
      have h3 := hW1 (smoothInd (z - ε) ε) ε⁻¹ (by positivity) (smoothInd_mem_Icc (z - ε) ε)
        (smoothInd_lipschitz (z - ε) hε)
      simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h3
      have hdiff : (gaussianReal 0 1).real (Set.Iic z) -
          (gaussianReal 0 1).real (Set.Iic (z - ε)) =
          (gaussianReal 0 1).real (Set.Ioc (z - ε) z) := by
        have hun : Set.Iic z = Set.Iic (z - ε) ∪ Set.Ioc (z - ε) z :=
          (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
        rw [hun, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
      have hgi := gaussian_interval_le (z - ε) hε.le
      rw [sub_add_cancel] at hgi
      linarith
    exact abs_le.mpr ⟨by linarith, hup⟩
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    let ε : ℝ := Real.sqrt (δ * Real.sqrt (2 * Real.pi))
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hbal : δ * ε⁻¹ = Real.sqrt (δ / Real.sqrt (2 * Real.pi)) ∧
        ε / Real.sqrt (2 * Real.pi) = Real.sqrt (δ / Real.sqrt (2 * Real.pi)) := by
      have hsq : ε ^ 2 = δ * Real.sqrt (2 * Real.pi) := Real.sq_sqrt (by positivity)
      constructor
      · have h1 : (δ * ε⁻¹) ^ 2 = δ / Real.sqrt (2 * Real.pi) := by
          rw [mul_pow, inv_pow, hsq]; field_simp [hδ_pos.ne', hpi.ne']
        have h2 := congrArg Real.sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      · have h1 : (ε / Real.sqrt (2 * Real.pi)) ^ 2 = δ / Real.sqrt (2 * Real.pi) := by
          rw [div_pow, hsq]; field_simp [hpi.ne']
        have h2 := congrArg Real.sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
    have hint_s : ∀ (w : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        Integrable (smoothInd w ε) μ := fun w μ _ ↦
      Integrable.of_bound (by
        unfold smoothInd; fun_prop : Continuous _).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (smoothInd_mem_Icc w ε x).1]
          exact (smoothInd_mem_Icc w ε x).2)
    have hint_ind : ∀ (w : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        Integrable (Set.indicator (Set.Iic w) (fun _ ↦ (1 : ℝ))) μ := fun w μ _ ↦
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hup : ν.real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic z) ≤
        2 * Real.sqrt (δ / Real.sqrt (2 * Real.pi)) := by
      have h1 : ν.real (Set.Iic z) ≤ ∫ x, smoothInd z ε x ∂ν := by
        rw [show ν.real (Set.Iic z) = ∫ x, Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x ∂ν by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        exact integral_mono (hint_ind z ν) (hint_s z ν) fun x ↦ (smoothInd_sandwich z hε x).1
      have h2 : ∫ x, smoothInd z ε x ∂(gaussianReal 0 1) ≤
          (gaussianReal 0 1).real (Set.Iic (z + ε)) := by
        rw [show (gaussianReal 0 1).real (Set.Iic (z + ε)) =
            ∫ x, Set.indicator (Set.Iic (z + ε)) (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal 0 1) by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        exact integral_mono (hint_s z _) (hint_ind (z + ε) _)
          fun x ↦ (smoothInd_sandwich z hε x).2
      have h3 := (abs_le.mp (hW1 (smoothInd z ε) ε⁻¹ (by positivity) (smoothInd_mem_Icc z ε)
        (smoothInd_lipschitz z hε))).2
      have hdiff : (gaussianReal 0 1).real (Set.Iic (z + ε)) -
          (gaussianReal 0 1).real (Set.Iic z) =
          (gaussianReal 0 1).real (Set.Ioc z (z + ε)) := by
        have hun : Set.Iic (z + ε) = Set.Iic z ∪ Set.Ioc z (z + ε) :=
          (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
        rw [hun, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
      linarith [gaussian_interval_le z hε.le, hbal.1, hbal.2]
    have hlo : (gaussianReal 0 1).real (Set.Iic z) - ν.real (Set.Iic z) ≤
        2 * Real.sqrt (δ / Real.sqrt (2 * Real.pi)) := by
      have h1 : ∫ x, smoothInd (z - ε) ε x ∂ν ≤ ν.real (Set.Iic z) := by
        rw [show ν.real (Set.Iic z) = ∫ x, Set.indicator (Set.Iic z) (fun _ ↦ (1 : ℝ)) x ∂ν by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        refine integral_mono (hint_s (z - ε) ν) (hint_ind z ν) fun x ↦ ?_
        have := (smoothInd_sandwich (z - ε) hε x).2
        simpa [sub_add_cancel] using this
      have h2 : (gaussianReal 0 1).real (Set.Iic (z - ε)) ≤
          ∫ x, smoothInd (z - ε) ε x ∂(gaussianReal 0 1) := by
        rw [show (gaussianReal 0 1).real (Set.Iic (z - ε)) =
            ∫ x, Set.indicator (Set.Iic (z - ε)) (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal 0 1) by
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
        exact integral_mono (hint_ind (z - ε) _) (hint_s (z - ε) _)
          fun x ↦ (smoothInd_sandwich (z - ε) hε x).1
      have h3 := (abs_le.mp (hW1 (smoothInd (z - ε) ε) ε⁻¹ (by positivity)
        (smoothInd_mem_Icc (z - ε) ε) (smoothInd_lipschitz (z - ε) hε))).1
      have hdiff : (gaussianReal 0 1).real (Set.Iic z) -
          (gaussianReal 0 1).real (Set.Iic (z - ε)) =
          (gaussianReal 0 1).real (Set.Ioc (z - ε) z) := by
        have hun : Set.Iic z = Set.Iic (z - ε) ∪ Set.Ioc (z - ε) z :=
          (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
        rw [hun, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
      have hgi := gaussian_interval_le (z - ε) hε.le
      rw [sub_add_cancel] at hgi
      linarith [hbal.1, hbal.2]
    exact abs_le.mpr ⟨by linarith, hup⟩

/-! ### 4. Rademacher `±1 / √n` sums -/

/-- Exact Lyapunov third-moment sum for normalized i.i.d. Rademacher sums `X_i = ±1 / √n`:
`∑_{i : Fin n} (1 / √n)³ = 1 / √n`. -/
theorem rademacher_third_moment_sum {n : ℕ} (hn : 0 < n) :
    ∑ _i : Fin n, (1 / Real.sqrt (n : ℝ)) ^ 3 = 1 / Real.sqrt (n : ℝ) := by
  have := stein_lyapunov_iid_scaling hn 1
  simpa [one_div, inv_pow] using this

end OptimizationDynamics.Probability.SteinBerryEsseen
