/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import OptimizationDynamics.PDE.Elliptic.Variational
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Fourier Sobolev Spaces on the `d`-Torus and 2D Box Sine-Series `H²` Regularity

This module constructs weighted Fourier Sobolev Hilbert spaces `TorusHs d s` on the
`d`-dimensional torus `𝕋^d` for arbitrary dimension `d : ℕ` and smoothness index `s ∈ ℝ`,
represented in Bessel-weighted Fourier coordinates so that the `lp 2` norm coincides exactly
with the canonical `H^s(𝕋^d)` norm
`‖u‖² = ∑_k (1 + ∑_i (2π k_i)²) ^ s |û_k|²`.

Main results:
- `torusEmbed`: continuous contractive Sobolev embeddings `H^t(𝕋^d) →L[ℝ] H^s(𝕋^d)` for `s ≤ t`,
  forming a functorial family (`torusEmbed_rfl`, `torusEmbed_comp`).
- `torusPartial`: continuous first-order partial derivatives `∂_i : H^{s+1}(𝕋^d) →L[ℝ] H^s(𝕋^d)`
  acting by the Fourier multiplier `2πi k_i`.
- `torusEllipticOp` and `torusElliptic_regularity`: exact `H^s(𝕋^d) ≃ H^{s+2}(𝕋^d)` elliptic
  regularity isomorphism for constant-coefficient uniformly elliptic operators
  `-∑_i κ_i ∂_i² + c₀` (`κ_i ≥ κ_min > 0`, `c₀ > 0`), with sharp inverse norm bound
  `(min c₀ κ_min)⁻¹` (see [evans2010], Section 6.3, and [brezis2011], Chapter 9).
- `torusEmbed_compact`: Rellich–Kondrachov compact embedding `H^t(𝕋^d) ↪ H^s(𝕋^d)` for all
  `d : ℕ` and `s < t`.
- `SineHs2D`, `sineEllipticOp2D`, and `torus_box_h2_dirichlet_sine`: exact 2D box
  Dirichlet sine-series `H²` regularity for `-κ₀ ∂₀² - κ₁ ∂₁² + c₀` (`κ_min > 0`, `c₀ ≥ 0`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ENNReal Real

namespace OptimizationDynamics.PDE.Elliptic

section TorusWeights

/-- Squared frequency norm `∑ i, (2π k_i)²` on `𝕋^d`. -/
def torusFreqSq (d : ℕ) (k : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (2 * Real.pi * (k i : ℝ)) ^ 2

/-- Fourier Bessel weight `(1 + ∑ i, (2π k_i)²)^(s / 2)` on `𝕋^d`. -/
def torusWeight (d : ℕ) (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + torusFreqSq d k) ^ (s / 2)

lemma torusFreqSq_nonneg (d : ℕ) (k : Fin d → ℤ) : 0 ≤ torusFreqSq d k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma one_le_one_add_torusFreqSq (d : ℕ) (k : Fin d → ℤ) : 1 ≤ 1 + torusFreqSq d k :=
  le_add_of_nonneg_right (torusFreqSq_nonneg d k)

lemma one_add_torusFreqSq_pos (d : ℕ) (k : Fin d → ℤ) : 0 < 1 + torusFreqSq d k :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_torusFreqSq d k)

lemma torusWeight_pos (d : ℕ) (s : ℝ) (k : Fin d → ℤ) : 0 < torusWeight d s k :=
  Real.rpow_pos_of_pos (one_add_torusFreqSq_pos d k) _

lemma torusWeight_nonneg (d : ℕ) (s : ℝ) (k : Fin d → ℤ) : 0 ≤ torusWeight d s k :=
  (torusWeight_pos d s k).le

@[simp]
lemma torusWeight_zero (d : ℕ) (k : Fin d → ℤ) : torusWeight d 0 k = 1 := by
  simp [torusWeight]

lemma torusWeight_add (d : ℕ) (s t : ℝ) (k : Fin d → ℤ) :
    torusWeight d s k * torusWeight d t k = torusWeight d (s + t) k := by
  unfold torusWeight
  rw [← Real.rpow_add (one_add_torusFreqSq_pos d k)]
  congr 1; ring

lemma torusWeight_le_one (d : ℕ) {s : ℝ} (hs : s ≤ 0) (k : Fin d → ℤ) :
    torusWeight d s k ≤ 1 := by
  unfold torusWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_torusFreqSq d k) (by linarith)

lemma torusWeight_mono (d : ℕ) {s t : ℝ} (hst : s ≤ t) (k : Fin d → ℤ) :
    torusWeight d s k ≤ torusWeight d t k := by
  unfold torusWeight
  exact Real.rpow_le_rpow_of_exponent_le (one_le_one_add_torusFreqSq d k) (by linarith)

lemma torusWeight_two (d : ℕ) (k : Fin d → ℤ) :
    torusWeight d 2 k = 1 + torusFreqSq d k := by
  unfold torusWeight
  norm_num

lemma torusWeight_neg_two (d : ℕ) (k : Fin d → ℤ) :
    torusWeight d (-2) k = (1 + torusFreqSq d k)⁻¹ := by
  unfold torusWeight
  norm_num
  exact Real.rpow_neg_one _

end TorusWeights

section TorusSobolevSpace

/-- Weighted Fourier Sobolev Hilbert space `H^s(𝕋^d)` in Bessel-weighted coordinates
`u_k = torusWeight d s k * û_k`. Its `lp 2` norm equals the exact `H^s(𝕋^d)` norm. -/
abbrev TorusHs (d : ℕ) (_s : ℝ) := lp (fun _ : Fin d → ℤ ↦ ℂ) 2

lemma memℓp_torusDiag (d : ℕ) (m : (Fin d → ℤ) → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    Memℓp (fun k ↦ m k * u k) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hu : Summable (fun k ↦ ‖u k‖ ^ (2 : ℝ)) := by
    simpa [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num] using (lp.memℓp u).summable h2
  have hdom : Summable (fun k ↦ M ^ (2 : ℝ) * ‖u k‖ ^ (2 : ℝ)) := hu.mul_left _
  refine hdom.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k ↦ ?_
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (hm k) (by norm_num))
    (Real.rpow_nonneg (norm_nonneg _) _)

lemma norm_torusDiag_le (d : ℕ) (m : (Fin d → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    ‖(⟨fun k ↦ m k * u k, memℓp_torusDiag d m hM hm u⟩ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)‖ ≤
      M * ‖u‖ := by
  set v : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ⟨fun k ↦ m k * u k, memℓp_torusDiag d m hM hm u⟩
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hv_sq : ‖v‖ ^ (2 : ℝ) = ∑' k, ‖v k‖ ^ (2 : ℝ) := by
    simpa [h2eq] using lp.norm_rpow_eq_tsum h2 v
  have hu_sq : ‖u‖ ^ (2 : ℝ) = ∑' k, ‖u k‖ ^ (2 : ℝ) := by
    simpa [h2eq] using lp.norm_rpow_eq_tsum h2 u
  have hv_sum : Summable (fun k ↦ ‖v k‖ ^ (2 : ℝ)) := by
    simpa [h2eq] using (lp.memℓp v).summable h2
  have hu_sum : Summable (fun k ↦ ‖u k‖ ^ (2 : ℝ)) := by
    simpa [h2eq] using (lp.memℓp u).summable h2
  have htsum : ‖v‖ ^ (2 : ℝ) ≤ (M * ‖u‖) ^ (2 : ℝ) := by
    rw [hv_sq, Real.mul_rpow hM (norm_nonneg u), hu_sq, ← tsum_mul_left]
    refine hv_sum.tsum_le_tsum (fun k ↦ ?_) (hu_sum.mul_left _)
    change ‖m k * u k‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖u k‖ ^ (2 : ℝ)
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hm k) (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hsq : ‖v‖ ^ (2 : ℕ) ≤ (M * ‖u‖) ^ (2 : ℕ) := by
    rwa [← Real.rpow_two ‖v‖, ← Real.rpow_two (M * ‖u‖)]
  exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hM (norm_nonneg u))).mp hsq

/-- Bounded diagonal Fourier multiplier on `lp (fun _ : Fin d → ℤ ↦ ℂ) 2`. -/
def torusDiagCLM (d : ℕ) (m : (Fin d → ℤ) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ m k * u k, memℓp_torusDiag d m hM hm u⟩
      map_add' := fun u v ↦ by
        ext k
        change m k * (u k + v k) = m k * u k + m k * v k
        ring
      map_smul' := fun c u ↦ by
        ext k
        change m k * ((c : ℂ) * u k) = (c : ℂ) * (m k * u k)
        ring }
    M (norm_torusDiag_le d m hM hm)

@[simp]
lemma torusDiagCLM_apply (d : ℕ) (m : (Fin d → ℤ) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (k : Fin d → ℤ) :
    torusDiagCLM d m M hM hm u k = m k * u k := rfl

lemma torusDiagCLM_opNorm_le (d : ℕ) (m : (Fin d → ℤ) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ k, ‖m k‖ ≤ M) :
    ‖torusDiagCLM d m M hM hm‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM (norm_torusDiag_le d m hM hm)

/-- Contractive Sobolev embedding `H^t(𝕋^d) →L[ℝ] H^s(𝕋^d)` for `s ≤ t`. -/
def torusEmbed (d : ℕ) {s t : ℝ} (hst : s ≤ t) : TorusHs d t →L[ℝ] TorusHs d s :=
  torusDiagCLM d (fun k ↦ (torusWeight d (s - t) k : ℂ)) 1 zero_le_one fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (torusWeight_nonneg d _ k)]
    exact torusWeight_le_one d (sub_nonpos.mpr hst) k

@[simp]
lemma torusEmbed_apply (d : ℕ) {s t : ℝ} (hst : s ≤ t) (u : TorusHs d t) (k : Fin d → ℤ) :
    torusEmbed d hst u k = (torusWeight d (s - t) k : ℂ) * u k := rfl

lemma torusEmbed_opNorm_le_one (d : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ‖torusEmbed d hst‖ ≤ 1 :=
  torusDiagCLM_opNorm_le d _ 1 zero_le_one _

@[simp]
lemma torusEmbed_rfl (d : ℕ) (s : ℝ) :
    torusEmbed d (le_refl s) = ContinuousLinearMap.id ℝ (TorusHs d s) := by
  ext u k
  simp [torusEmbed_apply]

lemma torusEmbed_comp (d : ℕ) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    (torusEmbed d hrs).comp (torusEmbed d hst) = torusEmbed d (hrs.trans hst) := by
  ext u k
  simp only [ContinuousLinearMap.comp_apply, torusEmbed_apply, ← mul_assoc]
  rw [← Complex.ofReal_mul, torusWeight_add]
  congr 1; congr 1; congr 1; ring

/-- First-order Fourier partial derivative `∂_i : H^{s+1}(𝕋^d) →L[ℝ] H^s(𝕋^d)`. -/
def torusPartial (d : ℕ) (i : Fin d) (s : ℝ) : TorusHs d (s + 1) →L[ℝ] TorusHs d s :=
  torusDiagCLM d
    (fun k ↦ ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * (torusWeight d (-1) k : ℂ))
    1 zero_le_one fun k ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (torusWeight_nonneg d (-1) k)]
      have hsq : (|2 * Real.pi * (k i : ℝ)| * torusWeight d (-1) k) ^ 2 ≤ 1 ^ 2 := by
        have hpos := one_add_torusFreqSq_pos d k
        have hw_sq : torusWeight d (-1) k ^ 2 = (1 + torusFreqSq d k)⁻¹ := by
          unfold torusWeight
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
          norm_num
          exact Real.rpow_neg_one _
        rw [mul_pow, sq_abs, hw_sq, one_pow]
        have hle : (2 * Real.pi * (k i : ℝ)) ^ 2 ≤ 1 + torusFreqSq d k :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (2 * Real.pi * (k j : ℝ)))
            (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
        calc (2 * Real.pi * (k i : ℝ)) ^ 2 * (1 + torusFreqSq d k)⁻¹
            ≤ (1 + torusFreqSq d k) * (1 + torusFreqSq d k)⁻¹ :=
              mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (torusWeight_nonneg d (-1) k))
        zero_le_one).mp hsq

@[simp]
lemma torusPartial_apply (d : ℕ) (i : Fin d) (s : ℝ) (u : TorusHs d (s + 1)) (k : Fin d → ℤ) :
    torusPartial d i s u k =
      ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * (torusWeight d (-1) k : ℂ) * u k := rfl

lemma torusPartial_opNorm_le_one (d : ℕ) (i : Fin d) (s : ℝ) :
    ‖torusPartial d i s‖ ≤ 1 :=
  torusDiagCLM_opNorm_le d _ 1 zero_le_one _

/-- Fourier symbol of the constant-coefficient elliptic operator `-∑_i κ_i ∂_i² + c₀`
in Bessel-weighted coordinates from `H^{s+2}(𝕋^d)` to `H^s(𝕋^d)`. -/
def torusEllipticSymbol (d : ℕ) (κ : Fin d → ℝ) (c₀ : ℝ) (k : Fin d → ℤ) : ℝ :=
  (c₀ + ∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2) / (1 + torusFreqSq d k)

lemma torusEllipticSymbol_bounds (d : ℕ) {κ : Fin d → ℝ} {κ_min κ_max c₀ : ℝ}
    (hκ_low : ∀ i, κ_min ≤ κ i) (hκ_hi : ∀ i, κ i ≤ κ_max) (k : Fin d → ℤ) :
    min c₀ κ_min ≤ torusEllipticSymbol d κ c₀ k ∧
      torusEllipticSymbol d κ c₀ k ≤ max c₀ κ_max := by
  have hpos := one_add_torusFreqSq_pos d k
  have hlow_sum : κ_min * torusFreqSq d k ≤
      ∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 := by
    rw [torusFreqSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hκ_low i) (sq_nonneg _)
  have hhi_sum : ∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 ≤
      κ_max * torusFreqSq d k := by
    rw [torusFreqSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hκ_hi i) (sq_nonneg _)
  constructor
  · rw [torusEllipticSymbol, le_div_iff₀ hpos]
    have hc : min c₀ κ_min ≤ c₀ := min_le_left _ _
    have hk : min c₀ κ_min ≤ κ_min := min_le_right _ _
    nlinarith [torusFreqSq_nonneg d k]
  · rw [torusEllipticSymbol, div_le_iff₀ hpos]
    have hc : c₀ ≤ max c₀ κ_max := le_max_left _ _
    have hk : κ_max ≤ max c₀ κ_max := le_max_right _ _
    nlinarith [torusFreqSq_nonneg d k]

/-- Constant-coefficient uniformly elliptic operator `-∑_i κ_i ∂_i² + c₀` acting from
`H^{s+2}(𝕋^d)` to `H^s(𝕋^d)`. -/
def torusEllipticOp (d : ℕ) (κ : Fin d → ℝ) (c₀ : ℝ) (s : ℝ) :
    TorusHs d (s + 2) →L[ℝ] TorusHs d s :=
  torusDiagCLM d (fun k ↦ (torusEllipticSymbol d κ c₀ k : ℂ))
    (max |c₀| (∑ i : Fin d, |κ i|))
    (le_trans (abs_nonneg c₀) (le_max_left _ _)) fun k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hpos := one_add_torusFreqSq_pos d k
      rw [torusEllipticSymbol, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have htri : |c₀ + ∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2| ≤
          |c₀| + (∑ i : Fin d, |κ i|) * torusFreqSq d k := by
        have hs1 : |∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2| ≤
            ∑ i : Fin d, |κ i| * (2 * Real.pi * (k i : ℝ)) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg (2 * Real.pi * (k i : ℝ)))]
        have hs2 : ∑ i : Fin d, |κ i| * (2 * Real.pi * (k i : ℝ)) ^ 2 ≤
            (∑ j : Fin d, |κ j|) * torusFreqSq d k := by
          rw [torusFreqSq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (κ j)) (Finset.mem_univ i))
            (sq_nonneg _)
        linarith [abs_add_le c₀ (∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2)]
      have h1 : |c₀| ≤ max |c₀| (∑ i : Fin d, |κ i|) := le_max_left _ _
      have h2 : ∑ i : Fin d, |κ i| ≤ max |c₀| (∑ i : Fin d, |κ i|) := le_max_right _ _
      nlinarith [torusFreqSq_nonneg d k]

@[simp]
lemma torusEllipticOp_apply (d : ℕ) (κ : Fin d → ℝ) (c₀ : ℝ) (s : ℝ)
    (u : TorusHs d (s + 2)) (k : Fin d → ℤ) :
    torusEllipticOp d κ c₀ s u k = (torusEllipticSymbol d κ c₀ k : ℂ) * u k := rfl

private lemma lp_sum_apply {ι α : Type*} (S : Finset ι) (f : ι → lp (fun _ : α ↦ ℂ) 2) (k : α) :
    (∑ i ∈ S, f i) k = ∑ i ∈ S, f i k := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a k) + (∑ i ∈ S, f i) k = f a k + ∑ i ∈ S, f i k
    rw [ih]

/-- Exact algebraic identification of `torusEllipticOp` with `c₀ I - ∑_i κ_i ∂_i²`. -/
theorem torusEllipticOp_eq_reaction_sub_div_grad (d : ℕ) (κ : Fin d → ℝ) (c₀ : ℝ) (s : ℝ)
    (u : TorusHs d (s + 2)) :
    torusEllipticOp d κ c₀ s u =
      c₀ • torusEmbed d (show s ≤ s + 2 by linarith) u -
        ∑ i : Fin d, κ i • torusPartial d i s
          (torusPartial d i (s + 1) u) := by
  ext k
  change (torusEllipticSymbol d κ c₀ k : ℂ) * u k =
    ((c₀ : ℂ) * ((torusWeight d (s - (s + 2)) k : ℂ) * u k)) -
      (∑ i : Fin d, κ i • torusPartial d i s (torusPartial d i (s + 1) u)) k
  rw [lp_sum_apply]
  have hterm : ∀ i : Fin d,
      (κ i • torusPartial d i s (torusPartial d i (s + 1) u)) k =
        -((κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 / (1 + torusFreqSq d k) : ℝ) : ℂ) * u k := by
    intro i
    change (κ i : ℂ) *
      (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * (torusWeight d (-1) k : ℂ) *
        (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * (torusWeight d (-1) k : ℂ) * u k)) = _
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hw : (torusWeight d (-1) k : ℂ) * (torusWeight d (-1) k : ℂ) =
        ((1 + torusFreqSq d k)⁻¹ : ℝ) := by
      rw [← Complex.ofReal_mul, torusWeight_add]
      norm_num [torusWeight_neg_two]
    calc (κ i : ℂ) *
          (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * (torusWeight d (-1) k : ℂ) *
            (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I * (torusWeight d (-1) k : ℂ) * u k))
        = (κ i : ℂ) * (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) ^ 2) * (Complex.I * Complex.I) *
            ((torusWeight d (-1) k : ℂ) * (torusWeight d (-1) k : ℂ)) * u k := by ring
      _ = -((κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 / (1 + torusFreqSq d k) : ℝ) : ℂ) * u k := by
          rw [hI, hw]; push_cast; ring
  have hsum_eq :
      (∑ i : Fin d, (κ i • torusPartial d i s (torusPartial d i (s + 1) u)) k) =
        -(((∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2) /
          (1 + torusFreqSq d k) : ℝ) : ℂ) * u k := by
    calc (∑ i : Fin d, (κ i • torusPartial d i s (torusPartial d i (s + 1) u)) k)
        = ∑ i : Fin d,
            -((κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 / (1 + torusFreqSq d k) : ℝ) : ℂ) * u k :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = -(∑ i : Fin d,
            ((κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 / (1 + torusFreqSq d k) : ℝ) : ℂ)) * u k := by
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      _ = -(((∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2) /
            (1 + torusFreqSq d k) : ℝ) : ℂ) * u k := by
          rw [Finset.sum_div]; push_cast; rfl
  rw [hsum_eq]
  have hw2 : torusWeight d (s - (s + 2)) k = (1 + torusFreqSq d k)⁻¹ := by
    have : s - (s + 2) = -2 := by ring
    rw [this, torusWeight_neg_two]
  rw [hw2]
  unfold torusEllipticSymbol
  push_cast
  ring

/-- **Higher-order elliptic regularity on `𝕋^d`**: for every dimension `d : ℕ`, smoothness
index `s ∈ ℝ`, uniformly positive diffusion `κ_i ≥ κ_min > 0`, and reaction `c₀ > 0`, the
operator `-∑_i κ_i ∂_i² + c₀` is a continuous linear isomorphism `H^{s+2}(𝕋^d) ≃L[ℝ] H^s(𝕋^d)`
with inverse operator norm bounded by `(min c₀ κ_min)⁻¹`. Adapts [evans2010], Section 6.3.1,
to arbitrary order `s ∈ ℝ` on the flat `d`-torus via Fourier multipliers.
Adapted; differs from [evans2010] in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3.1, Theorem 1" (relation := adapted)]
theorem torusElliptic_regularity (d : ℕ) {κ : Fin d → ℝ} {κ_min c₀ : ℝ}
    (hκ_min : 0 < κ_min) (hκ : ∀ i, κ_min ≤ κ i) (hc₀ : 0 < c₀) (s : ℝ) :
    ∃ e : TorusHs d (s + 2) ≃L[ℝ] TorusHs d s,
      (e : TorusHs d (s + 2) →L[ℝ] TorusHs d s) = torusEllipticOp d κ c₀ s ∧
      ‖(e.symm : TorusHs d s →L[ℝ] TorusHs d (s + 2))‖ ≤ (min c₀ κ_min)⁻¹ := by
  have hm_pos : 0 < min c₀ κ_min := lt_min hc₀ hκ_min
  have hsym_low : ∀ k, min c₀ κ_min ≤ torusEllipticSymbol d κ c₀ k := fun k ↦ by
    have hpos := one_add_torusFreqSq_pos d k
    rw [torusEllipticSymbol, le_div_iff₀ hpos]
    have hlow_sum : κ_min * torusFreqSq d k ≤
        ∑ i : Fin d, κ i * (2 * Real.pi * (k i : ℝ)) ^ 2 := by
      rw [torusFreqSq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hκ i) (sq_nonneg _)
    nlinarith [min_le_left c₀ κ_min, min_le_right c₀ κ_min, torusFreqSq_nonneg d k]
  let invOp : TorusHs d s →L[ℝ] TorusHs d (s + 2) :=
    torusDiagCLM d (fun k ↦ (((torusEllipticSymbol d κ c₀ k)⁻¹ : ℝ) : ℂ))
      (min c₀ κ_min)⁻¹ (inv_nonneg.mpr hm_pos.le) fun k ↦ by
        have hpos_k : 0 < torusEllipticSymbol d κ c₀ k := lt_of_lt_of_le hm_pos (hsym_low k)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_k)]
        exact inv_anti₀ hm_pos (hsym_low k)
  let e : TorusHs d (s + 2) ≃L[ℝ] TorusHs d s :=
    ContinuousLinearEquiv.equivOfInverse (torusEllipticOp d κ c₀ s) invOp
      (fun u ↦ by
        ext k
        have hne : torusEllipticSymbol d κ c₀ k ≠ 0 :=
          (lt_of_lt_of_le hm_pos (hsym_low k)).ne'
        change (((torusEllipticSymbol d κ c₀ k)⁻¹ : ℝ) : ℂ) *
          ((torusEllipticSymbol d κ c₀ k : ℂ) * u k) = u k
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul])
      (fun f ↦ by
        ext k
        have hne : torusEllipticSymbol d κ c₀ k ≠ 0 :=
          (lt_of_lt_of_le hm_pos (hsym_low k)).ne'
        change (torusEllipticSymbol d κ c₀ k : ℂ) *
          ((((torusEllipticSymbol d κ c₀ k)⁻¹ : ℝ) : ℂ) * f k) = f k
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul])
  refine ⟨e, rfl, torusDiagCLM_opNorm_le d _ (min c₀ κ_min)⁻¹ (inv_nonneg.mpr hm_pos.le) fun k ↦ ?_⟩
  have hpos_k : 0 < torusEllipticSymbol d κ c₀ k := lt_of_lt_of_le hm_pos (hsym_low k)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_k)]
  exact inv_anti₀ hm_pos (hsym_low k)

end TorusSobolevSpace

section TorusCompactEmbedding

/-- Finite Fourier frequency cube `{k : Fin d → ℤ | ∀ i, k i ∈ [-K, K]}`. -/
def torusFreqCube (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Finite-rank frequency truncation projection on `TorusHs d s`. -/
def torusCutoff (d K : ℕ) (s : ℝ) : TorusHs d s →L[ℝ] TorusHs d s :=
  torusDiagCLM d (fun k ↦ if k ∈ torusFreqCube d K then 1 else 0) 1 zero_le_one fun k ↦ by
    split_ifs <;> simp

private lemma finiteDimensional_range_torusCutoff (d K : ℕ) (s : ℝ) :
    FiniteDimensional ℝ (LinearMap.range (torusCutoff d K s).toLinearMap) := by
  classical
  let e1 : (Fin d → ℤ) → TorusHs d s := fun k ↦ lp.single 2 k (1 : ℂ)
  let eI : (Fin d → ℤ) → TorusHs d s := fun k ↦ lp.single 2 k Complex.I
  let S : Finset (TorusHs d s) := (torusFreqCube d K).biUnion fun k ↦ {e1 k, eI k}
  have hle : LinearMap.range (torusCutoff d K s).toLinearMap ≤
      Submodule.span ℝ (S : Set (TorusHs d s)) := by
    rintro _ ⟨u, rfl⟩
    let w : TorusHs d s :=
      ∑ k ∈ torusFreqCube d K, ((u k).re • e1 k + (u k).im • eI k)
    have heq : torusCutoff d K s u = w := by
      ext j
      change (if j ∈ torusFreqCube d K then (1 : ℂ) else 0) * u j = w j
      dsimp only [w]
      rw [lp_sum_apply]
      by_cases hj : j ∈ torusFreqCube d K
      · simp only [hj, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single j]
        · change u j = ((u j).re : ℂ) * (if j = j then (1 : ℂ) else 0) +
              ((u j).im : ℂ) * (if j = j then Complex.I else 0)
          simp [Complex.re_add_im]
        · intro k _ hkj
          simp only [e1, eI, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            Complex.real_smul, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hkj),
            mul_zero, add_zero]
        · intro hnot; exact absurd hj hnot
      · simp only [hj, ↓reduceIte, zero_mul]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have hkj : j ≠ k := fun h ↦ hj (h ▸ hk)
        simp only [e1, eI, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          Complex.real_smul, lp.single_apply, Pi.single_eq_of_ne hkj, mul_zero, add_zero]
    change torusCutoff d K s u ∈ Submodule.span ℝ (S : Set (TorusHs d s))
    rw [heq]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.add_mem _ ?_ ?_
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (S : Set (TorusHs d s))) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

private lemma torusWeight_tail_le (d K : ℕ) {r : ℝ} (hr : r ≤ 0)
    {k : Fin d → ℤ} (hk : k ∉ torusFreqCube d K) :
    torusWeight d r k ≤ (1 + (2 * Real.pi * (K : ℝ)) ^ 2) ^ (r / 2) := by
  have hnot : ¬ ∀ i : Fin d, k i ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    simpa [torusFreqCube, Fintype.mem_piFinset] using hk
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  have hK_le_abs : (K : ℝ) ≤ |(k i : ℝ)| := by
    rcases hi with hlt | hgt
    · have h1 : (K : ℝ) < -(k i : ℝ) := by exact_mod_cast (by omega : (K : ℤ) < -k i)
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (K : ℝ) < (k i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hsq_le : (2 * Real.pi * (K : ℝ)) ^ 2 ≤ torusFreqSq d k := by
    have h1 : (2 * Real.pi * (K : ℝ)) ^ 2 ≤ (2 * Real.pi * |(k i : ℝ)|) ^ 2 := by
      have hp : 0 ≤ 2 * Real.pi := by positivity
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hK_le_abs hp) 2
    have h2 : (2 * Real.pi * |(k i : ℝ)|) ^ 2 = (2 * Real.pi * (k i : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    exact (h1.trans_eq h2).trans
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (2 * Real.pi * (k j : ℝ))) (Finset.mem_univ i))
  unfold torusWeight
  have hbase_le : 1 + (2 * Real.pi * (K : ℝ)) ^ 2 ≤ 1 + torusFreqSq d k := by linarith
  have hbase_pos : 0 < 1 + (2 * Real.pi * (K : ℝ)) ^ 2 := by positivity
  exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by linarith)

/-- **Rellich–Kondrachov compact embedding on `𝕋^d`**: for every dimension `d : ℕ`,
every `s < t`, and every radius `R`, the image of `closedBall 0 R ⊆ H^t(𝕋^d)` under
`torusEmbed d hst.le` is precompact in `H^s(𝕋^d)`. See [evans2010], Section 5.7, and
[brezis2011], Theorem 9.16, for the analogous bounded-domain compactness statement.
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.16, Rellich–Kondrachov" (relation := adapted)]
theorem torusEmbed_compact (d : ℕ) {s t : ℝ} (hst : s < t) (R : ℝ) :
    IsCompact (closure (torusEmbed d hst.le '' Metric.closedBall (0 : TorusHs d t) R)) := by
  let A : Set (TorusHs d s) := torusEmbed d hst.le '' Metric.closedBall (0 : TorusHs d t) R
  have htot : TotallyBounded A := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let M : ℝ := max R 0
    have hM_nn : 0 ≤ M := le_max_right R 0
    have hδ_pos : 0 < ε / (2 * (M + 1)) := by positivity
    have hpow_pos : 0 < -((s - t) / 2) := by linarith
    have htend : Tendsto (fun K : ℕ ↦ (1 + (2 * Real.pi * (K : ℝ)) ^ 2) ^ ((s - t) / 2))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun K : ℕ ↦ 2 * Real.pi * (K : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)
      have hpow2 : Tendsto (fun K : ℕ ↦ (2 * Real.pi * (K : ℝ)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
      have hbase : Tendsto (fun K : ℕ ↦ 1 + (2 * Real.pi * (K : ℝ)) ^ 2) atTop atTop :=
        tendsto_atTop_mono (fun K ↦ le_add_of_nonneg_left zero_le_one) hpow2
      exact ((tendsto_rpow_neg_atTop hpow_pos).comp hbase).congr fun K ↦ by
        simp [Function.comp, neg_neg]
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (ε / (2 * (M + 1))) hδ_pos
    have htail_val : (1 + (2 * Real.pi * (K : ℝ)) ^ 2) ^ ((s - t) / 2) < ε / (2 * (M + 1)) := by
      have h := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at h
      exact h
    let P := torusCutoff d K s
    let tailOp : TorusHs d t →L[ℝ] TorusHs d s :=
      torusEmbed d hst.le - P.comp (torusEmbed d hst.le)
    have htail_norm : ∀ u : TorusHs d t, ‖tailOp u‖ ≤ (ε / 2) * (‖u‖ / (M + 1)) := by
      intro u
      have hbound : ‖tailOp u‖ ≤ (1 + (2 * Real.pi * (K : ℝ)) ^ 2) ^ ((s - t) / 2) * ‖u‖ := by
        let tailDiag := torusDiagCLM d
          (fun k ↦ if k ∈ torusFreqCube d K then 0 else (torusWeight d (s - t) k : ℂ))
          ((1 + (2 * Real.pi * (K : ℝ)) ^ 2) ^ ((s - t) / 2))
          (Real.rpow_nonneg (by positivity) _)
          (fun k ↦ by
            split_ifs with hk
            · simp [Real.rpow_nonneg
                (by positivity : (0 : ℝ) ≤ 1 + (2 * Real.pi * (K : ℝ)) ^ 2)]
            · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (torusWeight_nonneg d _ k)]
              exact torusWeight_tail_le d K (sub_nonpos.mpr hst.le) hk)
        have heq : tailOp u = tailDiag u := by
          ext k
          change (torusEmbed d hst.le u) k - (P (torusEmbed d hst.le u)) k =
            (if k ∈ torusFreqCube d K then 0 else (torusWeight d (s - t) k : ℂ)) * u k
          rw [torusEmbed_apply]
          change (torusWeight d (s - t) k : ℂ) * u k -
              (if k ∈ torusFreqCube d K then (1 : ℂ) else 0) *
                ((torusWeight d (s - t) k : ℂ) * u k) = _
          split_ifs <;> ring
        rw [heq]
        exact (ContinuousLinearMap.le_opNorm tailDiag u).trans
          (mul_le_mul_of_nonneg_right (torusDiagCLM_opNorm_le d _ _ _ _) (norm_nonneg u))
      calc ‖tailOp u‖
          ≤ (1 + (2 * Real.pi * (K : ℝ)) ^ 2) ^ ((s - t) / 2) * ‖u‖ := hbound
        _ ≤ (ε / (2 * (M + 1))) * ‖u‖ := mul_le_mul_of_nonneg_right htail_val.le (norm_nonneg u)
        _ = (ε / 2) * (‖u‖ / (M + 1)) := by
            have hM1 : M + 1 ≠ 0 := by linarith
            field_simp [hM1]
    let W := LinearMap.range P.toLinearMap
    have : FiniteDimensional ℝ W := finiteDimensional_range_torusCutoff d K s
    have hPA_comp : IsCompact (Metric.closedBall (0 : W) M) :=
      isCompact_closedBall (0 : W) M
    have hPA_tot :
        TotallyBounded ((W.subtype '' Metric.closedBall (0 : W) M) : Set (TorusHs d s)) :=
      (hPA_comp.image W.subtypeL.continuous).totallyBounded
    obtain ⟨t_net, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp hPA_tot (ε / 2) (by positivity)
    refine ⟨t_net, ht_fin, fun y hy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hy
    have hu_norm : ‖u‖ ≤ M :=
      (show ‖u‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hu).trans
        (le_max_left R 0)
    have hPu_mem : P (torusEmbed d hst.le u) ∈ W.subtype '' Metric.closedBall (0 : W) M := by
      refine ⟨⟨P (torusEmbed d hst.le u), ⟨torusEmbed d hst.le u, rfl⟩⟩, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖P (torusEmbed d hst.le u)‖ ≤ M
      calc ‖P (torusEmbed d hst.le u)‖
          ≤ 1 * ‖torusEmbed d hst.le u‖ :=
            (ContinuousLinearMap.le_opNorm P _).trans
              (mul_le_mul_of_nonneg_right (torusDiagCLM_opNorm_le d _ 1 zero_le_one _)
                (norm_nonneg _))
        _ = ‖torusEmbed d hst.le u‖ := one_mul _
        _ ≤ 1 * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm _ u).trans
              (mul_le_mul_of_nonneg_right (torusEmbed_opNorm_le_one d hst.le) (norm_nonneg u))
        _ ≤ M := by simpa using hu_norm
    have hcov := ht_cov hPu_mem
    simp only [Set.mem_iUnion, Metric.mem_ball] at hcov ⊢
    obtain ⟨z, hz_mem, hz_dist⟩ := hcov
    refine ⟨z, hz_mem, ?_⟩
    have htail_lt : dist (torusEmbed d hst.le u) (P (torusEmbed d hst.le u)) < ε / 2 := by
      rw [dist_eq_norm]
      have hdiv : ‖u‖ / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      calc ‖tailOp u‖
          ≤ (ε / 2) * (‖u‖ / (M + 1)) := htail_norm u
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hdiv (by positivity)
        _ = ε / 2 := mul_one _
    calc dist (torusEmbed d hst.le u) z
        ≤ dist (torusEmbed d hst.le u) (P (torusEmbed d hst.le u)) +
            dist (P (torusEmbed d hst.le u)) z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add htail_lt hz_dist
      _ = ε := add_halves ε
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨htot.closure, isClosed_closure.isComplete⟩

end TorusCompactEmbedding

section SineSobolev2D

/-- Dirichlet sine-series frequency `ω_j(m_j) = π (m_j + 1) / (b_j - a_j)` on a 2D box. -/
def sineFreq2D (a b : Fin 2 → ℝ) (j : Fin 2) (m : Fin 2 → ℕ) : ℝ :=
  Real.pi * ((m j : ℝ) + 1) / (b j - a j)

/-- Squared Dirichlet frequency `ω₀(m₀)² + ω₁(m₁)²` on a 2D box. -/
def sineFreqSq2D (a b : Fin 2 → ℝ) (m : Fin 2 → ℕ) : ℝ :=
  ∑ j : Fin 2, sineFreq2D a b j m ^ 2

/-- Dirichlet Bessel weight `(1 + ω₀(m₀)² + ω₁(m₁)²)^(s / 2)` on a 2D box. -/
def sineWeight2D (a b : Fin 2 → ℝ) (s : ℝ) (m : Fin 2 → ℕ) : ℝ :=
  (1 + sineFreqSq2D a b m) ^ (s / 2)

/-- Weighted 2D Dirichlet sine-series Sobolev Hilbert space `H_D^s(Ω)`. -/
abbrev SineHs2D (_a _b : Fin 2 → ℝ) (_s : ℝ) := lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2

lemma sineFreq2D_pos {a b : Fin 2 → ℝ} (hab : ∀ j, a j < b j) (j : Fin 2) (m : Fin 2 → ℕ) :
    0 < sineFreq2D a b j m := by
  unfold sineFreq2D
  exact div_pos (mul_pos Real.pi_pos (by positivity)) (sub_pos.mpr (hab j))

lemma sineFreqSq2D_ge_first {a b : Fin 2 → ℝ} (hab : ∀ j, a j < b j) (m : Fin 2 → ℕ) :
    ∑ j : Fin 2, (Real.pi / (b j - a j)) ^ 2 ≤ sineFreqSq2D a b m := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hL : 0 < b j - a j := sub_pos.mpr (hab j)
  have h1 : Real.pi / (b j - a j) ≤ sineFreq2D a b j m := by
    unfold sineFreq2D
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (m j)]))
      hL.le
  exact pow_le_pow_left₀ (by positivity) h1 2

lemma sineFreqSq2D_pos {a b : Fin 2 → ℝ} (hab : ∀ j, a j < b j) (m : Fin 2 → ℕ) :
    0 < sineFreqSq2D a b m := by
  have h0 : 0 < (Real.pi / (b 0 - a 0)) ^ 2 :=
    sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.mpr (hab 0)))
  have h1 : 0 ≤ (Real.pi / (b 1 - a 1)) ^ 2 := sq_nonneg _
  exact lt_of_lt_of_le (by rw [Fin.sum_univ_two]; linarith) (sineFreqSq2D_ge_first hab m)

lemma memℓp_sineDiag (μ : (Fin 2 → ℕ) → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hμ : ∀ m, |μ m| ≤ M) (u : lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2) :
    Memℓp (fun m ↦ μ m * u m) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  refine memℓp_gen ?_
  have hu : Summable (fun m ↦ |u m| ^ (2 : ℝ)) := by
    simpa [h2eq, Real.norm_eq_abs] using (lp.memℓp u).summable h2
  refine (hu.mul_left (M ^ (2 : ℝ))).of_nonneg_of_le
    (fun m ↦ Real.rpow_nonneg (norm_nonneg _) _) fun m ↦ ?_
  rw [h2eq, Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hμ m) (by norm_num))
    (Real.rpow_nonneg (abs_nonneg _) _)

lemma norm_sineDiag_le (μ : (Fin 2 → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ m, |μ m| ≤ M) (u : lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2) :
    ‖(⟨fun m ↦ μ m * u m, memℓp_sineDiag μ hM hμ u⟩ : lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2)‖ ≤
      M * ‖u‖ := by
  set v : lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2 := ⟨fun m ↦ μ m * u m, memℓp_sineDiag μ hM hμ u⟩
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hv_sq : ‖v‖ ^ (2 : ℝ) = ∑' m, ‖v m‖ ^ (2 : ℝ) := by
    simpa [h2eq] using lp.norm_rpow_eq_tsum h2 v
  have hu_sq : ‖u‖ ^ (2 : ℝ) = ∑' m, ‖u m‖ ^ (2 : ℝ) := by
    simpa [h2eq] using lp.norm_rpow_eq_tsum h2 u
  have hv_sum : Summable (fun m ↦ ‖v m‖ ^ (2 : ℝ)) := by
    simpa [h2eq] using (lp.memℓp v).summable h2
  have hu_sum : Summable (fun m ↦ ‖u m‖ ^ (2 : ℝ)) := by
    simpa [h2eq] using (lp.memℓp u).summable h2
  have htsum : ‖v‖ ^ (2 : ℝ) ≤ (M * ‖u‖) ^ (2 : ℝ) := by
    rw [hv_sq, Real.mul_rpow hM (norm_nonneg u), hu_sq, ← tsum_mul_left]
    refine hv_sum.tsum_le_tsum (fun m ↦ ?_) (hu_sum.mul_left _)
    change ‖μ m * u m‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖u m‖ ^ (2 : ℝ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hμ m) (by norm_num))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hsq : ‖v‖ ^ (2 : ℕ) ≤ (M * ‖u‖) ^ (2 : ℕ) := by
    rwa [← Real.rpow_two ‖v‖, ← Real.rpow_two (M * ‖u‖)]
  exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hM (norm_nonneg u))).mp hsq

/-- Bounded diagonal multiplier on `lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2`. -/
def sineDiagCLM (μ : (Fin 2 → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hμ : ∀ m, |μ m| ≤ M) :
    lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun m ↦ μ m * u m, memℓp_sineDiag μ hM hμ u⟩
      map_add' := fun u v ↦ by
        ext m; change μ m * (u m + v m) = μ m * u m + μ m * v m; ring
      map_smul' := fun c u ↦ by
        ext m; change μ m * (c * u m) = c * (μ m * u m); ring }
    M (norm_sineDiag_le μ hM hμ)

@[simp]
lemma sineDiagCLM_apply (μ : (Fin 2 → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hμ : ∀ m, |μ m| ≤ M)
    (u : lp (fun _ : Fin 2 → ℕ ↦ ℝ) 2) (m : Fin 2 → ℕ) :
    sineDiagCLM μ M hM hμ u m = μ m * u m := rfl

lemma sineDiagCLM_opNorm_le (μ : (Fin 2 → ℕ) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hμ : ∀ m, |μ m| ≤ M) :
    ‖sineDiagCLM μ M hM hμ‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM (norm_sineDiag_le μ hM hμ)

/-- Spectral symbol of the 2D Dirichlet operator `-κ₀ ∂₀² - κ₁ ∂₁² + c₀` from `H_D^{s+2}`
to `H_D^s`. -/
def sineEllipticSymbol2D (a b : Fin 2 → ℝ) (κ : Fin 2 → ℝ) (c₀ : ℝ) (m : Fin 2 → ℕ) : ℝ :=
  (c₀ + ∑ j : Fin 2, κ j * sineFreq2D a b j m ^ 2) / (1 + sineFreqSq2D a b m)

/-- Constant-coefficient 2D Dirichlet elliptic operator `-κ₀ ∂₀² - κ₁ ∂₁² + c₀` on `SineHs2D`. -/
def sineEllipticOp2D (a b : Fin 2 → ℝ) (κ : Fin 2 → ℝ) (c₀ : ℝ) (s : ℝ) :
    SineHs2D a b (s + 2) →L[ℝ] SineHs2D a b s :=
  sineDiagCLM (sineEllipticSymbol2D a b κ c₀)
    (max |c₀| (∑ j : Fin 2, |κ j|))
    (le_trans (abs_nonneg c₀) (le_max_left _ _)) fun m ↦ by
      have hfs_nn : 0 ≤ sineFreqSq2D a b m :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (sineFreq2D a b j m)
      have hpos : 0 < 1 + sineFreqSq2D a b m := by linarith
      rw [sineEllipticSymbol2D, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hs1 : |∑ j : Fin 2, κ j * sineFreq2D a b j m ^ 2| ≤
          ∑ j : Fin 2, |κ j| * sineFreq2D a b j m ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (sineFreq2D a b j m))]
      have hs2 : ∑ j : Fin 2, |κ j| * sineFreq2D a b j m ^ 2 ≤
          (∑ i : Fin 2, |κ i|) * sineFreqSq2D a b m := by
        rw [sineFreqSq2D, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ abs_nonneg (κ i)) (Finset.mem_univ j))
          (sq_nonneg _)
      have htri : |c₀ + ∑ j : Fin 2, κ j * sineFreq2D a b j m ^ 2| ≤
          |c₀| + (∑ i : Fin 2, |κ i|) * sineFreqSq2D a b m := by
        linarith [abs_add_le c₀ (∑ j : Fin 2, κ j * sineFreq2D a b j m ^ 2)]
      nlinarith [le_max_left |c₀| (∑ j : Fin 2, |κ j|),
        le_max_right |c₀| (∑ j : Fin 2, |κ j|)]

/-- **2D box Dirichlet sine-series `H²` regularity**: for any box `(a 0, b 0) × (a 1, b 1)`,
uniformly positive `κ j ≥ κ_min > 0`, and nonnegative reaction `c₀ ≥ 0` (no strict positivity
needed thanks to the Dirichlet Poincaré eigenvalue `λ₁ > 0`!), the operator
`-κ₀ ∂₀² - κ₁ ∂₁² + c₀` is an isomorphism `SineHs2D a b (s + 2) ≃L[ℝ] SineHs2D a b s` with
explicit inverse norm bound `max κ_min⁻¹ ((1 + λ₁) / (c₀ + κ_min * λ₁))` where
`λ₁ = (π / (b₀ - a₀))² + (π / (b₁ - a₁))²`. Adapts [evans2010], Section 6.3.2, Theorem 4,
to 2D rectangular boxes via Dirichlet sine-series spectral multipliers.
Adapted; differs from [evans2010] in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3.2, Theorem 4" (relation := adapted)]
theorem torus_box_h2_dirichlet_sine (a b : Fin 2 → ℝ) (hab : ∀ j, a j < b j)
    {κ : Fin 2 → ℝ} {κ_min c₀ : ℝ} (hκ_min : 0 < κ_min) (hκ : ∀ j, κ_min ≤ κ j)
    (hc₀ : 0 ≤ c₀) (s : ℝ) :
    let lam1 : ℝ := ∑ j : Fin 2, (Real.pi / (b j - a j)) ^ 2
    ∃ e : SineHs2D a b (s + 2) ≃L[ℝ] SineHs2D a b s,
      (e : SineHs2D a b (s + 2) →L[ℝ] SineHs2D a b s) = sineEllipticOp2D a b κ c₀ s ∧
      ‖(e.symm : SineHs2D a b s →L[ℝ] SineHs2D a b (s + 2))‖ ≤
        max κ_min⁻¹ ((1 + lam1) / (c₀ + κ_min * lam1)) := by
  intro lam1
  have hlam1_pos : 0 < lam1 := by
    have h0 : 0 < (Real.pi / (b 0 - a 0)) ^ 2 :=
      sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.mpr (hab 0)))
    have h1 : 0 ≤ (Real.pi / (b 1 - a 1)) ^ 2 := sq_nonneg _
    dsimp only [lam1]; rw [Fin.sum_univ_two]; linarith
  let α : ℝ := min κ_min ((c₀ + κ_min * lam1) / (1 + lam1))
  have hα_pos : 0 < α := lt_min hκ_min (div_pos (by nlinarith) (by linarith))
  have hα_inv_eq : α⁻¹ = max κ_min⁻¹ ((1 + lam1) / (c₀ + κ_min * lam1)) := by
    dsimp only [α]
    have hfrac_pos : 0 < (c₀ + κ_min * lam1) / (1 + lam1) := div_pos (by nlinarith) (by linarith)
    rcases le_total κ_min ((c₀ + κ_min * lam1) / (1 + lam1)) with hle | hle
    · rw [min_eq_left hle, max_eq_left]
      exact (inv_anti₀ hκ_min hle).trans_eq' (inv_div _ _)
    · rw [min_eq_right hle, inv_div, max_eq_right]
      exact (inv_anti₀ hfrac_pos hle).trans_eq (inv_div _ _)
  have hsym_low : ∀ m : Fin 2 → ℕ, α ≤ sineEllipticSymbol2D a b κ c₀ m := by
    intro m
    have hge : lam1 ≤ sineFreqSq2D a b m := sineFreqSq2D_ge_first hab m
    have hsum_ge : κ_min * sineFreqSq2D a b m ≤ ∑ j : Fin 2, κ j * sineFreq2D a b j m ^ 2 := by
      rw [sineFreqSq2D, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hκ j) (sq_nonneg _)
    have hnum_ge : c₀ + κ_min * sineFreqSq2D a b m ≤
        c₀ + ∑ j : Fin 2, κ j * sineFreq2D a b j m ^ 2 := by linarith
    have hpos_m : 0 < 1 + sineFreqSq2D a b m := by linarith
    have hfrac : α ≤ (c₀ + κ_min * sineFreqSq2D a b m) / (1 + sineFreqSq2D a b m) := by
      rw [le_div_iff₀ hpos_m]
      have h1 : α ≤ κ_min := min_le_left _ _
      have h2 : α ≤ (c₀ + κ_min * lam1) / (1 + lam1) := min_le_right _ _
      rw [le_div_iff₀ (by linarith : 0 < 1 + lam1)] at h2
      nlinarith
    exact hfrac.trans (div_le_div_of_nonneg_right hnum_ge hpos_m.le)
  let invOp : SineHs2D a b s →L[ℝ] SineHs2D a b (s + 2) :=
    sineDiagCLM (fun m ↦ (sineEllipticSymbol2D a b κ c₀ m)⁻¹) α⁻¹ (inv_nonneg.mpr hα_pos.le)
      fun m ↦ by
        have hpos_m : 0 < sineEllipticSymbol2D a b κ c₀ m := lt_of_lt_of_le hα_pos (hsym_low m)
        rw [abs_of_pos (inv_pos.mpr hpos_m)]
        exact inv_anti₀ hα_pos (hsym_low m)
  let e : SineHs2D a b (s + 2) ≃L[ℝ] SineHs2D a b s :=
    ContinuousLinearEquiv.equivOfInverse (sineEllipticOp2D a b κ c₀ s) invOp
      (fun u ↦ by
        ext m
        have hne : sineEllipticSymbol2D a b κ c₀ m ≠ 0 :=
          (lt_of_lt_of_le hα_pos (hsym_low m)).ne'
        simp [invOp, sineEllipticOp2D, hne])
      (fun f ↦ by
        ext m
        have hne : sineEllipticSymbol2D a b κ c₀ m ≠ 0 :=
          (lt_of_lt_of_le hα_pos (hsym_low m)).ne'
        simp [invOp, sineEllipticOp2D, hne])
  refine ⟨e, rfl, ?_⟩
  rw [← hα_inv_eq]
  exact sineDiagCLM_opNorm_le _ α⁻¹ (inv_nonneg.mpr hα_pos.le) fun m ↦ by
    have hpos_m : 0 < sineEllipticSymbol2D a b κ c₀ m := lt_of_lt_of_le hα_pos (hsym_low m)
    rw [abs_of_pos (inv_pos.mpr hpos_m)]
    exact inv_anti₀ hα_pos (hsym_low m)

end SineSobolev2D

end OptimizationDynamics.PDE.Elliptic
