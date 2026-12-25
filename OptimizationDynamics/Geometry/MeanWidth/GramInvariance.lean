/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Content
public import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Gram
public import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Height
public import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.HeightBudget
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Storage separation and scale-invariant signed-Gram normalization

This module formalizes two structural facts for planar arithmetic frames:

1. **Height versus total storage (D-13).** On the primitive anchored frame
   `{0, (2^k, 2^k), (1, 0)}` (`k ≥ 1`), multiplication by `1 + i` increases the
   maximum coordinate bit length by `1` while decreasing the sum of component
   magnitude bit lengths by `k - 1` (with or without sign bits).
2. **Scale-invariant signed-Gram normalization (D-20).** Given a finite indexed
   planar configuration `z : Fin n → GaussianInt` with squared-distance content
   `c = pointContent (image z)` and a nonzero minimum-norm reference `z r`, the
   signed-Gram coordinates `R_i = (z_i * conj z_r) / c` are integral, satisfy
   the exact metric scaling `N(R_i - R_j) = (N(z_r) / c) * (N(z_i - z_j) / c)`,
   match the ordinary reference-product coordinate-gcd normalization `P_i / D`
   after dividing out `d = coordGcd R` (with `D = c * d` and `d² ∣ N(z_r) / c`),
   and are strictly invariant—along with the reference choice, metric factor,
   normalized edge matrix, and support-direction projection keys—under scaling
   every offset by an arbitrary nonzero Gaussian integer `a`.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.MeanWidth.GramInvariance

/-! ### D-13: Primitive height does not minimize total component-bit storage -/

/-- The primitive anchored three-point frame `{0, (2^k, 2^k), (1, 0)}`. -/
def sepFrame (k : ℕ) : Fin 3 → GaussianInt
  | 0 => 0
  | 1 => ⟨(2 : ℤ) ^ k, (2 : ℤ) ^ k⟩
  | 2 => 1

/-- The scaled frame `(1 + i) * sepFrame k = {0, (0, 2^(k+1)), (1, 1)}`. -/
def sepFrameScaled (k : ℕ) : Fin 3 → GaussianInt :=
  fun i ↦ (⟨1, 1⟩ : GaussianInt) * sepFrame k i

/-- Explicit evaluation of `sepFrameScaled k`. -/
@[simp]
theorem sepFrameScaled_eq (k : ℕ) (i : Fin 3) :
    sepFrameScaled k i =
      match i with
      | 0 => 0
      | 1 => ⟨0, (2 : ℤ) ^ (k + 1)⟩
      | 2 => ⟨1, 1⟩ := by
  fin_cases i <;> (ext <;> simp [sepFrameScaled, sepFrame, pow_succ] <;> ring)

/-- `sepFrame k` is primitive (witnessed by `1 * (1, 0) = 1`). -/
@[folklore]
theorem sepFrame_primitive (k : ℕ) :
    ∃ coeff : Fin 3 → GaussianInt, ∑ i, coeff i * sepFrame k i = 1 := by
  refine ⟨fun i ↦ if i = 2 then 1 else 0, ?_⟩
  simp [sepFrame]

/-- `sepFrame k` is simultaneously coordinate-height minimal in its complex
similarity orbit, by `GaussianInt.primitive_coordinate_height_minimal`. -/
@[folklore]
theorem sepFrame_height_minimal (k : ℕ) (y : Fin 3 → GaussianInt) (alpha : ℂ)
    (halpha : alpha ≠ 0) (hsim : ∀ i, (y i : ℂ) = alpha * (sepFrame k i : ℂ)) :
    ∀ i, GaussianInt.coordHeight (sepFrame k i) ≤ GaussianInt.coordHeight (y i) := by
  obtain ⟨coeff, hcoeff⟩ := sepFrame_primitive k
  exact GaussianInt.primitive_coordinate_height_minimal (sepFrame k) y coeff alpha halpha
    hcoeff hsim

/-- Sum of binary magnitude bit lengths of all real and imaginary components. -/
def totalMagBits {n : ℕ} (f : Fin n → GaussianInt) : ℕ :=
  ∑ i : Fin n, ((f i).re.natAbs.size + (f i).im.natAbs.size)

/-- Sum of binary magnitude bit lengths plus one sign bit per component. -/
def totalSignedBits {n : ℕ} (f : Fin n → GaussianInt) : ℕ :=
  ∑ i : Fin n, (((f i).re.natAbs.size + 1) + ((f i).im.natAbs.size + 1))

private theorem size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
  · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (le_refl (2 ^ k)))

/-- Maximum coordinate bit length of `sepFrame k` is `k + 1` for `k ≥ 1`. -/
@[folklore]
theorem sepFrame_maxCoordSize (k : ℕ) (_hk : 1 ≤ k) :
    Finset.univ.sup (fun i ↦ GaussianInt.coordSize (sepFrame k i)) = k + 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · simp [sepFrame, GaussianInt.coordSize, GaussianInt.coordHeight]
    · simp [sepFrame, GaussianInt.coordSize, GaussianInt.coordHeight, size_two_pow]
    · have h1 : (1 : ℕ).size = 1 := by decide
      simp [sepFrame, GaussianInt.coordSize, GaussianInt.coordHeight, h1]
  · have hle : GaussianInt.coordSize (sepFrame k 1) ≤
        Finset.univ.sup (fun i ↦ GaussianInt.coordSize (sepFrame k i)) :=
      Finset.le_sup (f := fun i ↦ GaussianInt.coordSize (sepFrame k i))
        (Finset.mem_univ (1 : Fin 3))
    simpa [sepFrame, GaussianInt.coordSize, GaussianInt.coordHeight, size_two_pow] using hle

/-- Maximum coordinate bit length of `(1 + i) * sepFrame k` is `k + 2` for `k ≥ 1`. -/
@[folklore]
theorem sepFrameScaled_maxCoordSize (k : ℕ) (_hk : 1 ≤ k) :
    Finset.univ.sup (fun i ↦ GaussianInt.coordSize (sepFrameScaled k i)) = k + 2 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · simp [GaussianInt.coordSize, GaussianInt.coordHeight]
    · simp [GaussianInt.coordSize, GaussianInt.coordHeight, size_two_pow]
    · have h1 : (1 : ℕ).size = 1 := by decide
      simp [GaussianInt.coordSize, GaussianInt.coordHeight, h1]
  · have hle : GaussianInt.coordSize (sepFrameScaled k 1) ≤
        Finset.univ.sup (fun i ↦ GaussianInt.coordSize (sepFrameScaled k i)) :=
      Finset.le_sup (f := fun i ↦ GaussianInt.coordSize (sepFrameScaled k i))
        (Finset.mem_univ (1 : Fin 3))
    have hval : GaussianInt.coordSize (sepFrameScaled k 1) = k + 2 := by
      simp [GaussianInt.coordSize, GaussianInt.coordHeight, size_two_pow]
    exact hval ▸ hle

/-- Total component magnitude bit length of `sepFrame k` is `2k + 3`. -/
@[folklore]
theorem sepFrame_totalMagBits (k : ℕ) :
    totalMagBits (sepFrame k) = 2 * k + 3 := by
  simp only [totalMagBits, Fin.sum_univ_three, sepFrame]
  simp [size_two_pow]
  omega

/-- Total component magnitude bit length of `(1 + i) * sepFrame k` is `k + 4`. -/
@[folklore]
theorem sepFrameScaled_totalMagBits (k : ℕ) :
    totalMagBits (sepFrameScaled k) = k + 4 := by
  simp only [totalMagBits, Fin.sum_univ_three, sepFrameScaled_eq]
  simp [size_two_pow]

/-- **D-13 storage separation**: multiplying the height-minimal primitive frame
`{0, (2^k, 2^k), (1, 0)}` by `1 + i` increases the maximum coordinate bit length
by `1`, while reducing total component magnitude bits (and total signed
component bits) by `k - 1`. The exact inverse scale factor is `(1 - i) / 2`. -/
@[main_result, folklore]
theorem storage_separation_counts (k : ℕ) (hk : 1 ≤ k) :
    Finset.univ.sup (fun i ↦ GaussianInt.coordSize (sepFrameScaled k i)) =
      Finset.univ.sup (fun i ↦ GaussianInt.coordSize (sepFrame k i)) + 1 ∧
    totalMagBits (sepFrame k) = totalMagBits (sepFrameScaled k) + (k - 1) ∧
    totalSignedBits (sepFrame k) = totalSignedBits (sepFrameScaled k) + (k - 1) ∧
    ((1 - Complex.I) / 2) * (1 + Complex.I) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sepFrameScaled_maxCoordSize k hk, sepFrame_maxCoordSize k hk]
  · rw [sepFrame_totalMagBits k, sepFrameScaled_totalMagBits k]; omega
  · have hsig : ∀ f : Fin 3 → GaussianInt, totalSignedBits f = totalMagBits f + 6 := by
      intro f; simp [totalSignedBits, totalMagBits, Fin.sum_univ_three]; omega
    rw [hsig, hsig, sepFrame_totalMagBits k, sepFrameScaled_totalMagBits k]; omega
  · ring_nf
    rw [Complex.I_sq]
    norm_num

/-! ### D-20: Integral signed-Gram frames and full scale invariance -/

/-- Componentwise integer division of a Gaussian integer by a natural number. -/
def divNat (z : GaussianInt) (c : ℕ) : GaussianInt :=
  ⟨z.re / (c : ℤ), z.im / (c : ℤ)⟩

/-- Natural-number divisibility on `GaussianInt` is componentwise. -/
theorem natCast_dvd_iff (c : ℕ) (z : GaussianInt) :
    (c : GaussianInt) ∣ z ↔ (c : ℤ) ∣ z.re ∧ (c : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨q.re, ?_⟩, ⟨q.im, ?_⟩⟩ <;> simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [ha, hb]

/-- Exactness of `divNat` when `c` divides `z` in `GaussianInt`. -/
theorem mul_divNat_eq {c : ℕ} {z : GaussianInt} (h : (c : GaussianInt) ∣ z) :
    (c : GaussianInt) * divNat z c = z := by
  obtain ⟨hr, hi⟩ := (natCast_dvd_iff c z).mp h
  ext
  · simp [divNat, Int.mul_ediv_cancel' hr]
  · simp [divNat, Int.mul_ediv_cancel' hi]

/-- Exactness of `divNat` after multiplying by `c`. -/
theorem divNat_mul_left {c : ℕ} (hc : 0 < c) (z : GaussianInt) :
    divNat ((c : GaussianInt) * z) c = z := by
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  ext
  · simp [divNat, Int.mul_ediv_cancel_left _ hc']
  · simp [divNat, Int.mul_ediv_cancel_left _ hc']

/-- `divNat` commutes with subtraction for exact multiples of `c`. -/
theorem divNat_sub {c : ℕ} {x y : GaussianInt}
    (hx : (c : GaussianInt) ∣ x) (hy : (c : GaussianInt) ∣ y) :
    divNat x c - divNat y c = divNat (x - y) c := by
  by_cases hc : c = 0
  · subst hc
    simp only [Nat.cast_zero, zero_dvd_iff] at hx hy
    ext <;> simp [hx, hy, divNat]
  · apply mul_left_cancel₀ (a := (c : GaussianInt)) (by exact_mod_cast hc)
    rw [mul_sub, mul_divNat_eq hx, mul_divNat_eq hy, mul_divNat_eq (dvd_sub hx hy)]

/-- `divNat` cancels a common positive natural factor in numerator and denominator. -/
theorem divNat_mul_cancel {m c : ℕ} (hm : 0 < m) (z : GaussianInt) :
    divNat ((m : GaussianInt) * z) (m * c) = divNat z c := by
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  ext
  · simp only [divNat, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Nat.cast_mul]
    rw [show (m : ℤ) * z.re + -1 * 0 * z.im = (m : ℤ) * z.re by ring,
      Int.mul_ediv_mul_of_pos _ _ hm_pos]
  · simp only [divNat, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Nat.cast_mul]
    rw [show (m : ℤ) * z.im + 0 * z.re = (m : ℤ) * z.im by ring,
      Int.mul_ediv_mul_of_pos _ _ hm_pos]

/-- Squared-distance content of an indexed finite planar configuration. -/
def configContent {n : ℕ} (z : Fin n → GaussianInt) : ℕ :=
  GaussianInt.pointContent (Finset.univ.image z)

/-- Nonnegative Gaussian norm is multiplicative. -/
theorem normNat_mul (a z : GaussianInt) :
    GaussianInt.normNat (a * z) = GaussianInt.normNat a * GaussianInt.normNat z := by
  simp [GaussianInt.normNat, Zsqrtd.norm_mul, Int.natAbs_mul]

/-- Nonnegative Gaussian norm of a natural number cast is its square. -/
theorem normNat_natCast (c : ℕ) :
    GaussianInt.normNat (c : GaussianInt) = c ^ 2 := by
  simp [GaussianInt.normNat, Zsqrtd.norm, pow_two, Int.natAbs_mul]

/-- `configContent` scales by `normNat a` under common multiplication by `a`. -/
theorem configContent_scale {n : ℕ} (z : Fin n → GaussianInt) (a : GaussianInt) :
    configContent (fun i ↦ a * z i) = GaussianInt.normNat a * configContent z := by
  unfold configContent
  have him : Finset.univ.image (fun i ↦ a * z i) =
      (Finset.univ.image z).image (fun w ↦ a * w) := by
    ext w
    simp
  rw [him, GaussianInt.pointContent_image_mul]

/-- `GaussianInt.normNat z = 0` iff `z = 0`. -/
theorem normNat_eq_zero {z : GaussianInt} : GaussianInt.normNat z = 0 ↔ z = 0 := by
  simp only [GaussianInt.normNat, Int.natAbs_eq_zero]
  constructor
  · intro h
    by_contra hz
    exact (GaussianInt.norm_pos.mpr hz).ne' h
  · intro h; subst h; simp

/-- `GaussianInt.normNat z > 0` iff `z ≠ 0`. -/
theorem normNat_pos {z : GaussianInt} : 0 < GaussianInt.normNat z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, not_not, normNat_eq_zero]

/-- `configContent z` divides every squared norm `normNat (z i)`. -/
theorem configContent_dvd_normNat {n : ℕ} (z : Fin n → GaussianInt) (i : Fin n) :
    configContent z ∣ GaussianInt.normNat (z i) := by
  have hi : z i ∈ Finset.univ.image z := Finset.mem_image_of_mem z (Finset.mem_univ i)
  exact (Finset.gcd_dvd hi).trans (Nat.gcd_dvd_left _ _)

/-- `configContent z` divides every pairwise squared distance `normNat (z i - z j)`. -/
theorem configContent_dvd_normNat_sub {n : ℕ} (z : Fin n → GaussianInt) (i j : Fin n) :
    configContent z ∣ GaussianInt.normNat (z i - z j) := by
  have hi : z i ∈ Finset.univ.image z := Finset.mem_image_of_mem z (Finset.mem_univ i)
  have hj : z j ∈ Finset.univ.image z := Finset.mem_image_of_mem z (Finset.mem_univ j)
  exact ((Finset.gcd_dvd hi).trans (Nat.gcd_dvd_right _ _)).trans
    (Finset.gcd_dvd (f := fun w ↦ GaussianInt.normNat (z i - w)) hj)

/-- `configContent z` divides every Hermitian product `z i * star (z j)`. -/
theorem configContent_dvd_mul_star {n : ℕ} (z : Fin n → GaussianInt) (i j : Fin n) :
    (configContent z : GaussianInt) ∣ z i * star (z j) :=
  GaussianInt.pointContent_dvd_mul_star (Finset.univ.image z)
    (Finset.mem_image_of_mem z (Finset.mem_univ i))
    (Finset.mem_image_of_mem z (Finset.mem_univ j))

/-- The Hermitian product `z_i * conj z_r` encodes dot product and determinant. -/
theorem mul_star_components (w r : GaussianInt) :
    (w * star r).re = w.re * r.re + w.im * r.im ∧
    (w * star r).im = r.re * w.im - r.im * w.re := by
  constructor
  · simp
  · simp; ring

/-- Raw signed-Gram coordinates `R_i = (z_i * conj z_r) / c`. -/
def rawGram {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) (i : Fin n) : GaussianInt :=
  divNat (z i * star (z r)) (configContent z)

/-- Reference-product coordinates `P_i = z_i * conj z_r`. -/
def refProduct {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) (i : Fin n) : GaussianInt :=
  z i * star (z r)

/-- Raw metric factor `n_r = N(z_r) / c`. -/
def metricFactor {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) : ℕ :=
  GaussianInt.normNat (z r) / configContent z

/-- Ordinary integer gcd of all real and imaginary components of a finite frame. -/
def coordGcd {n : ℕ} (f : Fin n → GaussianInt) : ℕ :=
  Finset.univ.gcd fun i ↦ Nat.gcd (f i).re.natAbs (f i).im.natAbs

/-- Normalized signed-Gram frame `R_i / coordGcd R`. -/
def normGram {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) (i : Fin n) : GaussianInt :=
  divNat (rawGram z r i) (coordGcd (rawGram z r))

/-- Classical reference-product gcd-normalized frame `P_i / coordGcd P`. -/
def normRefProduct {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) (i : Fin n) : GaussianInt :=
  divNat (refProduct z r i) (coordGcd (refProduct z r))

/-- Reduced metric factor `n_r / d²` where `d = coordGcd (rawGram z r)`. -/
def normMetricFactor {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) : ℕ :=
  metricFactor z r / coordGcd (rawGram z r) ^ 2

/-- **Exact raw signed-Gram metric identity**:
`N(R_i - R_j) = (N(z_r) / c) * (N(z_i - z_j) / c)`. -/
@[main_result, folklore]
theorem normNat_rawGram_sub {n : ℕ} (z : Fin n → GaussianInt) (r i j : Fin n)
    (hc : 0 < configContent z) :
    GaussianInt.normNat (rawGram z r i - rawGram z r j) =
      metricFactor z r * (GaussianInt.normNat (z i - z j) / configContent z) := by
  have hi := configContent_dvd_mul_star z i r
  have hj := configContent_dvd_mul_star z j r
  have hsub : rawGram z r i - rawGram z r j =
      divNat ((z i - z j) * star (z r)) (configContent z) := by
    have := divNat_sub hi hj
    simpa [rawGram, sub_mul] using this
  have hmul : (configContent z : GaussianInt) * (rawGram z r i - rawGram z r j) =
      (z i - z j) * star (z r) := by
    rw [hsub, mul_divNat_eq (by simpa [sub_mul] using dvd_sub hi hj)]
  have hnorm := congrArg GaussianInt.normNat hmul
  have hstarnorm : GaussianInt.normNat (star (z r)) = GaussianInt.normNat (z r) := by
    simp [GaussianInt.normNat, Zsqrtd.norm]
  rw [normNat_mul, normNat_mul, normNat_natCast, hstarnorm] at hnorm
  have hr_dvd := configContent_dvd_normNat z r
  have hd_dvd := configContent_dvd_normNat_sub z i j
  have hfac : configContent z ^ 2 *
      (metricFactor z r * (GaussianInt.normNat (z i - z j) / configContent z)) =
      GaussianInt.normNat (z i - z j) * GaussianInt.normNat (z r) := by
    unfold metricFactor
    calc
      configContent z ^ 2 *
          ((GaussianInt.normNat (z r) / configContent z) *
            (GaussianInt.normNat (z i - z j) / configContent z))
        = (configContent z * (GaussianInt.normNat (z r) / configContent z)) *
            (configContent z * (GaussianInt.normNat (z i - z j) / configContent z)) := by ring
      _ = GaussianInt.normNat (z r) * GaussianInt.normNat (z i - z j) := by
        rw [Nat.mul_div_cancel' hr_dvd, Nat.mul_div_cancel' hd_dvd]
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < configContent z ^ 2) (hnorm.trans hfac.symm)

/-- The content of the raw signed-Gram frame equals the raw metric factor `n_r`. -/
@[folklore]
theorem configContent_rawGram {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n)
    (hc : 0 < configContent z) :
    configContent (rawGram z r) = metricFactor z r := by
  have hscale : configContent (refProduct z r) =
      GaussianInt.normNat (z r) * configContent z := by
    have : configContent (fun i ↦ star (z r) * z i) =
        GaussianInt.normNat (star (z r)) * configContent z :=
      configContent_scale z (star (z r))
    have hfun : (fun i ↦ star (z r) * z i) = refProduct z r := by
      funext i; simp [refProduct, mul_comm]
    have hst : GaussianInt.normNat (star (z r)) = GaussianInt.normNat (z r) := by
      simp [GaussianInt.normNat, Zsqrtd.norm]
    rwa [hfun, hst] at this
  have hmul : (fun i ↦ (configContent z : GaussianInt) * rawGram z r i) = refProduct z r := by
    funext i
    exact mul_divNat_eq (configContent_dvd_mul_star z i r)
  have hleft := configContent_scale (rawGram z r) (configContent z : GaussianInt)
  rw [hmul, hscale, normNat_natCast] at hleft
  have hr_dvd := configContent_dvd_normNat z r
  have hright : configContent z ^ 2 * metricFactor z r =
      GaussianInt.normNat (z r) * configContent z := by
    unfold metricFactor
    calc
      configContent z ^ 2 * (GaussianInt.normNat (z r) / configContent z)
        = (configContent z * (GaussianInt.normNat (z r) / configContent z)) *
            configContent z := by ring
      _ = GaussianInt.normNat (z r) * configContent z := by
        rw [Nat.mul_div_cancel' hr_dvd]
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < configContent z ^ 2)
    (hleft.symm.trans hright.symm)

/-- `coordGcd f` divides every element of `f` in `GaussianInt`. -/
theorem coordGcd_dvd {n : ℕ} (f : Fin n → GaussianInt) (i : Fin n) :
    (coordGcd f : GaussianInt) ∣ f i := by
  rw [natCast_dvd_iff]
  have hi : coordGcd f ∣ Nat.gcd (f i).re.natAbs (f i).im.natAbs :=
    Finset.gcd_dvd (Finset.mem_univ i)
  exact ⟨Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hi.trans (Nat.gcd_dvd_left _ _))),
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hi.trans (Nat.gcd_dvd_right _ _)))⟩

/-- `coordGcd` scales linearly under multiplication by any natural number. -/
theorem coordGcd_nat_mul {n : ℕ} (c : ℕ) (f : Fin n → GaussianInt) :
    coordGcd (fun i ↦ (c : GaussianInt) * f i) = c * coordGcd f := by
  unfold coordGcd
  have hpt : ∀ i : Fin n,
      Nat.gcd ((c : GaussianInt) * f i).re.natAbs ((c : GaussianInt) * f i).im.natAbs =
        c * Nat.gcd (f i).re.natAbs (f i).im.natAbs := by
    intro i
    simp [Int.natAbs_mul, Nat.gcd_mul_left]
  simp_rw [hpt, Finset.gcd_mul_left, normalize_eq]

/-- **Reference-product gcd identity**: `coordGcd P = c * coordGcd R`, so the
normalized signed-Gram frame `R_i / d` coincides identically with the classical
reference-product gcd frame `P_i / D`. -/
@[main_result, folklore]
theorem normGram_eq_normRefProduct {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n)
    (hc : 0 < configContent z) :
    coordGcd (refProduct z r) = configContent z * coordGcd (rawGram z r) ∧
    ∀ i, normGram z r i = normRefProduct z r i := by
  have hP : refProduct z r = fun i ↦ (configContent z : GaussianInt) * rawGram z r i := by
    funext i
    exact (mul_divNat_eq (configContent_dvd_mul_star z i r)).symm
  have hgcd : coordGcd (refProduct z r) = configContent z * coordGcd (rawGram z r) := by
    rw [hP, coordGcd_nat_mul]
  refine ⟨hgcd, fun i ↦ ?_⟩
  unfold normGram normRefProduct
  rw [hgcd, hP, divNat_mul_cancel hc]

/-- The square of `d = coordGcd (rawGram z r)` divides the metric factor `n_r`. -/
@[main_result, folklore]
theorem coordGcd_rawGram_sq_dvd_metricFactor {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n)
    (hc : 0 < configContent z) :
    coordGcd (rawGram z r) ^ 2 ∣ metricFactor z r := by
  rw [← configContent_rawGram z r hc]
  unfold configContent GaussianInt.pointContent
  set d := coordGcd (rawGram z r)
  have hd_norm : ∀ i, d ^ 2 ∣ GaussianInt.normNat (rawGram z r i) := by
    intro i
    obtain ⟨q, hq⟩ := coordGcd_dvd (rawGram z r) i
    rw [hq, normNat_mul, normNat_natCast]
    exact dvd_mul_right _ _
  apply Finset.dvd_gcd
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  apply Nat.dvd_gcd (hd_norm i)
  apply Finset.dvd_gcd
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨qi, hqi⟩ := coordGcd_dvd (rawGram z r) i
  obtain ⟨qj, hqj⟩ := coordGcd_dvd (rawGram z r) j
  have hsub : rawGram z r i - rawGram z r j = (d : GaussianInt) * (qi - qj) := by
    rw [hqi, hqj]; ring
  rw [hsub, normNat_mul, normNat_natCast]
  exact dvd_mul_right _ _

/-- **Exact normalized signed-Gram metric identity**:
`N(normGram_i - normGram_j) = (n_r / d²) * (N(z_i - z_j) / c)`. -/
@[main_result, folklore]
theorem normNat_normGram_sub {n : ℕ} (z : Fin n → GaussianInt) (r i j : Fin n)
    (hc : 0 < configContent z) (hd : 0 < coordGcd (rawGram z r)) :
    GaussianInt.normNat (normGram z r i - normGram z r j) =
      normMetricFactor z r * (GaussianInt.normNat (z i - z j) / configContent z) := by
  set d := coordGcd (rawGram z r)
  have hi := coordGcd_dvd (rawGram z r) i
  have hj := coordGcd_dvd (rawGram z r) j
  have hmul : (d : GaussianInt) * (normGram z r i - normGram z r j) =
      rawGram z r i - rawGram z r j := by
    unfold normGram
    rw [mul_sub, mul_divNat_eq hi, mul_divNat_eq hj]
  have hnorm := congrArg GaussianInt.normNat hmul
  rw [normNat_mul, normNat_natCast, normNat_rawGram_sub z r i j hc] at hnorm
  have hdvd : d ^ 2 ∣ metricFactor z r := coordGcd_rawGram_sq_dvd_metricFactor z r hc
  have hfac : d ^ 2 * (normMetricFactor z r * (GaussianInt.normNat (z i - z j) / configContent z)) =
      metricFactor z r * (GaussianInt.normNat (z i - z j) / configContent z) := by
    unfold normMetricFactor
    rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2) (hnorm.trans hfac.symm)

/-! ### Full invariance under nonzero common Gaussian multiplication -/

/-- Canonical reference predicate: `r` has a nonzero offset and attains the
lexicographic minimum of `(normNat (z i), i)` among all nonzero offsets. -/
def IsMinNonzeroRef {n : ℕ} (z : Fin n → GaussianInt) (r : Fin n) : Prop :=
  z r ≠ 0 ∧ ∀ i : Fin n, z i ≠ 0 →
    GaussianInt.normNat (z r) < GaussianInt.normNat (z i) ∨
      (GaussianInt.normNat (z r) = GaussianInt.normNat (z i) ∧ r ≤ i)

/-- The canonical minimum-norm, minimum-index nonzero reference is strictly
invariant under multiplication by any nonzero Gaussian integer `a`. -/
@[folklore]
theorem isMinNonzeroRef_scale {n : ℕ} (z : Fin n → GaussianInt) (a : GaussianInt)
    (ha : a ≠ 0) (r : Fin n) :
    IsMinNonzeroRef (fun i ↦ a * z i) r ↔ IsMinNonzeroRef z r := by
  have han : 0 < GaussianInt.normNat a := normNat_pos.mpr ha
  unfold IsMinNonzeroRef
  constructor
  · rintro ⟨hr, hmin⟩
    have hzr : z r ≠ 0 := right_ne_zero_of_mul hr
    refine ⟨hzr, fun i hi ↦ ?_⟩
    have h := hmin i (mul_ne_zero ha hi)
    simp only [normNat_mul] at h
    rcases h with hlt | ⟨heq, hle⟩
    · exact Or.inl (Nat.lt_of_mul_lt_mul_left hlt)
    · exact Or.inr ⟨Nat.eq_of_mul_eq_mul_left han heq, hle⟩
  · rintro ⟨hr, hmin⟩
    refine ⟨mul_ne_zero ha hr, fun i hi ↦ ?_⟩
    have hzi : z i ≠ 0 := right_ne_zero_of_mul hi
    simp only [normNat_mul]
    rcases hmin i hzi with hlt | ⟨heq, hle⟩
    · exact Or.inl (Nat.mul_lt_mul_of_pos_left hlt han)
    · exact Or.inr ⟨congrArg _ heq, hle⟩

/-- **Full scale invariance of planar signed-Gram normalization (D-20)**:
multiplying all offsets by any nonzero Gaussian integer `a` preserves the
canonical reference choice, the raw and normalized signed-Gram frames, the
ordinary coordinate gcd, the raw and reduced metric factors, and every
normalized squared distance `N(z_i - z_j) / c`. -/
@[main_result, folklore]
theorem signedGram_scale_invariant {n : ℕ} (z : Fin n → GaussianInt) (a : GaussianInt)
    (ha : a ≠ 0) (r : Fin n) :
    (IsMinNonzeroRef (fun i ↦ a * z i) r ↔ IsMinNonzeroRef z r) ∧
    (∀ i, rawGram (fun j ↦ a * z j) r i = rawGram z r i) ∧
    metricFactor (fun j ↦ a * z j) r = metricFactor z r ∧
    coordGcd (rawGram (fun j ↦ a * z j) r) = coordGcd (rawGram z r) ∧
    (∀ i, normGram (fun j ↦ a * z j) r i = normGram z r i) ∧
    normMetricFactor (fun j ↦ a * z j) r = normMetricFactor z r ∧
    (∀ i j, GaussianInt.normNat (a * z i - a * z j) / configContent (fun k ↦ a * z k) =
      GaussianInt.normNat (z i - z j) / configContent z) := by
  have han : 0 < GaussianInt.normNat a := normNat_pos.mpr ha
  have hraw : ∀ i, rawGram (fun j ↦ a * z j) r i = rawGram z r i := by
    intro i
    unfold rawGram
    rw [configContent_scale]
    have hnum : (a * z i) * star (a * z r) =
        (GaussianInt.normNat a : GaussianInt) * (z i * star (z r)) := by
      have hna : (GaussianInt.normNat a : GaussianInt) = (a.norm : GaussianInt) := by
        have h : (GaussianInt.normNat a : ℤ) = a.norm := by
          simp only [GaussianInt.normNat, Int.natCast_natAbs,
            abs_of_nonneg (GaussianInt.norm_nonneg a)]
        exact_mod_cast h
      rw [hna, Zsqrtd.norm_eq_mul_conj]
      simp only [star_mul]
      ring
    rw [hnum, divNat_mul_cancel han]
  have hmet : metricFactor (fun j ↦ a * z j) r = metricFactor z r := by
    unfold metricFactor
    rw [configContent_scale, normNat_mul, Nat.mul_div_mul_left _ _ han]
  have hraw_fun : rawGram (fun j ↦ a * z j) r = rawGram z r := funext hraw
  have hgcd : coordGcd (rawGram (fun j ↦ a * z j) r) = coordGcd (rawGram z r) := by
    rw [hraw_fun]
  refine ⟨isMinNonzeroRef_scale z a ha r, hraw, hmet, hgcd, ?_, ?_, ?_⟩
  · intro i
    simp [normGram, hraw_fun]
  · simp [normMetricFactor, hmet, hgcd]
  · intro i j
    rw [configContent_scale, show a * z i - a * z j = a * (z i - z j) by ring,
      normNat_mul, Nat.mul_div_mul_left _ _ han]

/-- Consequently, every support-direction projection key `(dot v R_i, det v R_i)`
is also invariant under multiplication by any nonzero Gaussian integer `a`. -/
@[folklore]
theorem signedGram_projection_invariant {n : ℕ} (z : Fin n → GaussianInt) (a v : GaussianInt)
    (ha : a ≠ 0) (r i : Fin n) :
    (normGram (fun j ↦ a * z j) r i * star v) = (normGram z r i * star v) := by
  have h := (signedGram_scale_invariant z a ha r).2.2.2.2.1 i
  rw [h]

/-- The benchmark common complex factor `a_L = (2^L + 1) + (3 * 2^L - 1) i`
has coprime real and imaginary parts for every `L ≥ 1`, so ordinary real
coordinate gcd cannot remove it. -/
@[folklore]
theorem benchmark_factor_coprime (L : ℕ) (hL : 1 ≤ L) :
    Nat.Coprime (2 ^ L + 1) (3 * 2 ^ L - 1) := by
  have hge : 1 ≤ 3 * 2 ^ L := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (2 ^ L + 1) (3 * 2 ^ L - 1)
  have h1 : d ∣ 2 ^ L + 1 := Nat.gcd_dvd_left _ _
  have h2 : d ∣ 3 * 2 ^ L - 1 := Nat.gcd_dvd_right _ _
  have h4 : d ∣ 4 := by
    have : 3 * (2 ^ L + 1) - (3 * 2 ^ L - 1) = 4 := by omega
    rw [← this]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 3) h2
  have hodd : ¬ 2 ∣ 2 ^ L + 1 := by
    have h2pow : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
    omega
  have hd_le : d ≤ 4 := Nat.le_of_dvd (by decide) h4
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos h4 (by decide)
  interval_cases d
  · rfl
  · exact absurd h1 hodd
  · omega
  · exact absurd ((by decide : 2 ∣ 4).trans h1) hodd

end OptimizationDynamics.MeanWidth.GramInvariance
