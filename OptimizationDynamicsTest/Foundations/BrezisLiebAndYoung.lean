/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.BrezisLiebAndYoung
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tests for Brezis–Lieb Lemma, Minkowski Integral & Young Convolution on Groups

Concrete sharp verification:
1. **Brezis–Lieb sliding bump `f_n = 1_{[n, n+1]}`** on `(ℝ, volume)` at both non-Banach
   **`p = 1/2`** and Hilbert **`p = 2`**: pointwise limit is `g = 0`, yet
   `∫ ‖f_n‖^p - ∫ ‖f_n - 0‖^p` converges to `0` while each individual term has mass `1`.
2. **Young's convolution inequality on `(ℝ, +)`** with Lebesgue measure (`p = q = 3/2, r = 3`).
3. **Young's convolution inequality on the non-abelian symmetric group `Equiv.Perm (Fin 3)`**
   with counting measure (`p = q = 3/2, r = 3`)!
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace OptimizationDynamics.Test.Foundations.BrezisLiebAndYoung

open OptimizationDynamics.Foundations.MeasureTheory.BrezisLiebAndYoung

/-- Sliding indicator bump `1_{[n, n+1]}` on `ℝ`. -/
noncomputable def slidingBump (n : ℕ) (x : ℝ) : ℝ :=
  (Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x

/-- Exact Brezis–Lieb test on the sliding bump sequence `1_{[n, n+1]}` for ANY `p > 0`
(instantiated below at `p = 1/2` and `p = 2`). -/
theorem slidingBump_brezis_lieb {p : ℝ} (hp : 0 < p) :
    Tendsto
      (fun n ↦ ∫ x : ℝ, |‖slidingBump n x‖ ^ p - ‖slidingBump n x - 0‖ ^ p - ‖(0 : ℝ)‖ ^ p|)
      atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (slidingBump n) volume := fun n ↦
    (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
  have hnorm_eq : ∀ n, ∫⁻ x : ℝ, ‖slidingBump n x‖ₑ ^ p = 1 := fun n ↦ by
    have hpt : (fun x : ℝ ↦ ‖slidingBump n x‖ₑ ^ p) =
        (Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ Ico (n : ℝ) ((n : ℝ) + 1)
      · simp [slidingBump, hx]
      · simp [slidingBump, hx, ENNReal.zero_rpow_of_pos hp]
    rw [hpt, lintegral_indicator measurableSet_Ico, setLIntegral_one, Real.volume_Ico]
    simp
  have hbound : ⨆ n, ∫⁻ x : ℝ, ‖slidingBump n x‖ₑ ^ p < ⊤ := by
    simp_rw [hnorm_eq, iSup_const]; exact ENNReal.one_lt_top
  have hae : ∀ᵐ x : ℝ, Tendsto (fun n ↦ slidingBump n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil x + 1) fun n hn ↦ ?_
    have hx_lt : x < (n : ℝ) := by
      calc x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
        _ < (Nat.ceil x + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    simp [slidingBump, show x ∉ Ico (n : ℝ) ((n : ℝ) + 1) from fun h ↦ not_lt_of_ge h.1 hx_lt]
  exact brezis_lieb_diff_tendsto_zero hp hm aestronglyMeasurable_const hbound hae

/-- Non-Banach `p = 1/2` Brezis–Lieb verification on sliding bumps. -/
theorem slidingBump_brezis_lieb_half :
    Tendsto
      (fun n ↦ ∫ x : ℝ, |‖slidingBump n x‖ ^ (1 / 2 : ℝ) -
        ‖slidingBump n x - 0‖ ^ (1 / 2 : ℝ) - ‖(0 : ℝ)‖ ^ (1 / 2 : ℝ)|)
      atTop (𝓝 0) :=
  slidingBump_brezis_lieb (by norm_num)

/-- Hilbert `p = 2` Brezis–Lieb verification on sliding bumps. -/
theorem slidingBump_brezis_lieb_two :
    Tendsto
      (fun n ↦ ∫ x : ℝ, |‖slidingBump n x‖ ^ (2 : ℝ) -
        ‖slidingBump n x - 0‖ ^ (2 : ℝ) - ‖(0 : ℝ)‖ ^ (2 : ℝ)|)
      atTop (𝓝 0) :=
  slidingBump_brezis_lieb (by norm_num)

/-- **Young's convolution inequality on `(ℝ, +)`** (Lebesgue measure, `p = q = 3/2, r = 3`). -/
theorem young_real_32_32_3 {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (fun x : ℝ ↦ ∫⁻ y : ℝ, f (x + (-y)) * g y) 3 volume ≤
      eLpNorm f (3 / 2) volume * eLpNorm g (3 / 2) volume := by
  have : (volume : Measure ℝ).IsNegInvariant := ⟨by
    change Measure.map (fun x : ℝ ↦ -x) volume = volume
    have h := Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    simpa [neg_one_mul] using h⟩
  have h1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  have hpqr : (3 / 2 : ℝ≥0∞)⁻¹ + (3 / 2 : ℝ≥0∞)⁻¹ = 1 + (3 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_div (by norm_num) (by norm_num)]
    have hadd : (2 : ℝ≥0∞) / 3 + 2 / 3 = (4 : ℝ≥0∞) / 3 := by
      rw [← ENNReal.add_div]; norm_num
    rw [hadd]
    have hrhs : (1 : ℝ≥0∞) + (3 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞) / 3 := by
      rw [show (1 : ℝ≥0∞) = 3 / 3 by
            rw [ENNReal.div_self (by norm_num) (by norm_num)],
          show (3 : ℝ≥0∞)⁻¹ = 1 / 3 by rw [one_div],
          ← ENNReal.add_div]
      norm_num
    exact hrhs.symm
  exact young_convolution_lintegral_add_le h1 h1 (by norm_num) hpqr hf hg

/-- **Young's convolution inequality on the non-abelian group `S₃ = Equiv.Perm (Fin 3)`**
with counting measure for `p = q = 3/2, r = 3`! -/
theorem young_perm3_32_32_3
    (f g : Equiv.Perm (Fin 3) → ℝ≥0∞) :
    let : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    eLpNorm (fun x ↦ ∫⁻ y, f (x * y⁻¹) * g y ∂Measure.count) 3 Measure.count ≤
      eLpNorm f (3 / 2) Measure.count * eLpNorm g (3 / 2) Measure.count := by
  let : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have : MeasurableMul₂ (Equiv.Perm (Fin 3)) := ⟨measurable_of_countable _⟩
  have : MeasurableInv (Equiv.Perm (Fin 3)) := ⟨measurable_of_countable _⟩
  have : (Measure.count : Measure (Equiv.Perm (Fin 3))).IsMulLeftInvariant := ⟨fun a ↦ by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_const_mul a) hs,
        Measure.count_apply ((measurable_const_mul a) hs), Measure.count_apply hs]
    exact congrArg ENat.toENNReal <| by
      rw [show (fun x ↦ a * x) ⁻¹' s = (Equiv.mulLeft a).symm '' s by
        ext x; constructor
        · intro hx; exact ⟨a * x, hx, (Equiv.mulLeft a).symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy]
      exact (Equiv.mulLeft a).symm.injective.encard_image s⟩
  have : (Measure.count : Measure (Equiv.Perm (Fin 3))).IsInvInvariant := ⟨by
    change Measure.map Inv.inv Measure.count = Measure.count
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply measurable_inv hs,
        Measure.count_apply (measurable_inv hs), Measure.count_apply hs]
    exact congrArg ENat.toENNReal <| by
      rw [show (Inv.inv ⁻¹' s) = (Equiv.inv (Equiv.Perm (Fin 3))).symm '' s by
        ext x; constructor
        · intro hx; exact ⟨x⁻¹, hx, (Equiv.inv _).symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy]
      exact (Equiv.inv (Equiv.Perm (Fin 3))).symm.injective.encard_image s⟩
  have h1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  have hpqr : (3 / 2 : ℝ≥0∞)⁻¹ + (3 / 2 : ℝ≥0∞)⁻¹ = 1 + (3 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_div (by norm_num) (by norm_num), ← ENNReal.add_div]
    rw [show (1 : ℝ≥0∞) = 3 / 3 by rw [ENNReal.div_self (by norm_num) (by norm_num)],
        show (3 : ℝ≥0∞)⁻¹ = 1 / 3 by rw [one_div], ← ENNReal.add_div]
    norm_num
  exact young_convolution_lintegral_le (μ := Measure.count) h1 h1 (by norm_num) hpqr
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

end OptimizationDynamics.Test.Foundations.BrezisLiebAndYoung
