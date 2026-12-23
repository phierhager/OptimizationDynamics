/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import OptimizationDynamics.Dynamics.LinearStability
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Real complexification, spectral mapping, and continuous-time spectral stability

This module extends `OptimizationDynamics.Dynamics.LinearStability` in three directions:

1. **Real Banach space complexification** (`Complexification E`) equipped with the exact
   Taylor norm `‖(x, y)‖_ℂ = sup_{θ ∈ ℝ} ‖cos θ • x - sin θ • y‖`, giving an isometric
   `ℝ`-algebra embedding `(E →L[ℝ] E) →ₐ[ℝ] (Complexification E →L[ℂ] Complexification E)`
   and the exact equivalence between `spectralRadius ℂ (complexifyCLM T) < 1` and uniform
   geometric stability of real linear iterations on arbitrary real Banach spaces.
2. **Continuous-time spectral stability for bounded generators**: exact spectral mapping
   `spectrum ℂ (exp a) = Complex.exp '' spectrum ℂ a` in any complex Banach algebra via
   the bicommutant and Gelfand–Mazur theory, and the equivalence between negative spectral
   abscissa `spectralAbscissa A < 0` and exponential (Hurwitz) stability
   `‖exp (t • A)‖ ≤ M * exp (-α * t)` on arbitrary complex and real Banach spaces.
3. **Continuous-time `C₀`-semigroups and the Gearhart–Prüss theorem**: strongly continuous
   semigroups on arbitrary Banach spaces with exponential growth bounds and Laplace-transform
   resolvents, and the Gearhart–Prüss exponential stability criterion on complex Hilbert spaces
   (uniform resolvent bound on the closed right half-plane implies exponential decay).

## References

* [engel2000]
* [pazy1983]
* [gearhart1978]
* [pruss1984]
* [huang1985]
-/

set_option linter.style.longFile 3100

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise FourierTransform

namespace OptimizationDynamics

/-! ### 1. Real Banach space complexification -/

/-- The complexification `E_ℂ = E ⊕ i E` of a real vector space `E`. -/
@[ext]
structure Complexification (E : Type*) where
  /-- Real part. -/
  re : E
  /-- Imaginary part. -/
  im : E

namespace Complexification

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

instance : Zero (Complexification E) := ⟨⟨0, 0⟩⟩
instance : Add (Complexification E) := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Complexification E) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩
instance : Sub (Complexification E) := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

@[simp] lemma zero_re : (0 : Complexification E).re = 0 := rfl
@[simp] lemma zero_im : (0 : Complexification E).im = 0 := rfl
@[simp] lemma add_re (z w : Complexification E) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : Complexification E) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : Complexification E) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : Complexification E) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : Complexification E) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : Complexification E) : (z - w).im = z.im - w.im := rfl

instance : AddCommGroup (Complexification E) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

/-- Complex conjugation on `Complexification E`. -/
def conj (z : Complexification E) : Complexification E := ⟨z.re, -z.im⟩

@[simp] lemma conj_re (z : Complexification E) : (conj z).re = z.re := rfl
@[simp] lemma conj_im (z : Complexification E) : (conj z).im = -z.im := rfl
@[simp] lemma conj_conj (z : Complexification E) : conj (conj z) = z := by ext <;> simp

end AddCommGroup

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance : SMul ℂ (Complexification E) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩

instance : SMul ℝ (Complexification E) :=
  ⟨fun r z ↦ ⟨r • z.re, r • z.im⟩⟩

@[simp] lemma smul_re (c : ℂ) (z : Complexification E) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl
@[simp] lemma smul_im (c : ℂ) (z : Complexification E) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl
@[simp] lemma real_smul_re (r : ℝ) (z : Complexification E) : (r • z).re = r • z.re := rfl
@[simp] lemma real_smul_im (r : ℝ) (z : Complexification E) : (r • z).im = r • z.im := rfl

instance : Module ℂ (Complexification E) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by
    ext <;> simp [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add,
      smul_smul] <;> module
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp [smul_add] <;> module
  add_smul c d z := by ext <;> simp [add_smul] <;> module
  zero_smul z := by ext <;> simp

instance : Module ℝ (Complexification E) where
  one_smul z := by ext <;> simp
  mul_smul r s z := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r z w := by ext <;> simp [smul_add]
  add_smul r s z := by ext <;> simp [add_smul]
  zero_smul z := by ext <;> simp

instance : IsScalarTower ℝ ℂ (Complexification E) where
  smul_assoc r c z := by
    ext <;>
      simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_sub, smul_add, smul_smul]

lemma conj_smul (c : ℂ) (z : Complexification E) :
    conj (c • z) = starRingEnd ℂ c • conj z := by
  ext
  · change c.re • z.re - c.im • z.im = c.re • z.re - (-c.im) • (-z.im)
    simp [smul_neg, neg_smul]
  · change -(c.re • z.im + c.im • z.re) = c.re • (-z.im) + (-c.im) • z.re
    simp [smul_neg, neg_smul]; abel

omit [Module ℝ E] in
lemma conj_add (z w : Complexification E) : conj (z + w) = conj z + conj w := by
  ext <;> simp [add_comm]

lemma real_part_eq (z : Complexification E) :
    (⟨z.re, 0⟩ : Complexification E) = ((2 : ℂ)⁻¹) • (z + conj z) := by
  ext
  · simp [← add_smul]; norm_num
  · simp [show ((2 : ℂ)⁻¹).re = (2 : ℝ)⁻¹ by norm_num,
      show ((2 : ℂ)⁻¹).im = 0 by norm_num]

lemma imag_part_eq (z : Complexification E) :
    (⟨z.im, 0⟩ : Complexification E) = ((-(Complex.I / 2)) : ℂ) • (z - conj z) := by
  ext
  · simp [← add_smul]; norm_num
  · simp

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor norm `sup_{θ ∈ ℝ} ‖cos θ • x - sin θ • y‖`, which makes `Complexification E`
a complex Banach space with `‖T_ℂ‖ = ‖T‖` for every `T : E →L[ℝ] E`. -/
noncomputable def taylorNorm (z : Complexification E) : ℝ :=
  sSup (range fun θ : ℝ ↦ ‖Real.cos θ • z.re - Real.sin θ • z.im‖)

private lemma bddAbove_taylor (z : Complexification E) :
    BddAbove (range fun θ : ℝ ↦ ‖Real.cos θ • z.re - Real.sin θ • z.im‖) := by
  refine ⟨‖z.re‖ + ‖z.im‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖Real.cos θ • z.re - Real.sin θ • z.im‖
      ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_sub_le _ _
    _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by simp [norm_smul]
    _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ := add_le_add
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖z.re‖ + ‖z.im‖ := by ring

private lemma taylorNorm_re_le (z : Complexification E) : ‖z.re‖ ≤ taylorNorm z := by
  refine le_trans ?_ (le_csSup (bddAbove_taylor z) ⟨0, rfl⟩)
  simp

private lemma taylorNorm_im_le (z : Complexification E) : ‖z.im‖ ≤ taylorNorm z := by
  refine le_trans ?_ (le_csSup (bddAbove_taylor z) ⟨-(Real.pi / 2), rfl⟩)
  simp

private lemma taylorNorm_le_add (z : Complexification E) : taylorNorm z ≤ ‖z.re‖ + ‖z.im‖ :=
  csSup_le (range_nonempty _) (by
    rintro _ ⟨θ, rfl⟩
    calc ‖Real.cos θ • z.re - Real.sin θ • z.im‖
        ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_sub_le _ _
      _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by simp [norm_smul]
      _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ := add_le_add
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
      _ = ‖z.re‖ + ‖z.im‖ := by ring)

private lemma taylorNorm_mk_zero (x : E) : taylorNorm (⟨x, 0⟩ : Complexification E) = ‖x‖ :=
  le_antisymm (by simpa using taylorNorm_le_add (⟨x, 0⟩ : Complexification E))
    (taylorNorm_re_le ⟨x, 0⟩)

noncomputable instance : NormedAddCommGroup (Complexification E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := taylorNorm
      map_zero' := by
        change taylorNorm ⟨0, 0⟩ = 0
        rw [taylorNorm_mk_zero, norm_zero]
      add_le' := fun z w ↦ csSup_le (range_nonempty _) (by
        rintro _ ⟨θ, rfl⟩
        dsimp only
        have h : Real.cos θ • (z + w).re - Real.sin θ • (z + w).im =
            (Real.cos θ • z.re - Real.sin θ • z.im) +
              (Real.cos θ • w.re - Real.sin θ • w.im) := by
          simp only [add_re, add_im, smul_add]; abel
        rw [h]
        exact (norm_add_le _ _).trans (add_le_add
          (le_csSup (bddAbove_taylor z) ⟨θ, rfl⟩)
          (le_csSup (bddAbove_taylor w) ⟨θ, rfl⟩)))
      neg' := fun z ↦ by
        simp only [taylorNorm, neg_re, neg_im]
        congr 1; ext r; simp only [mem_range]
        constructor <;> rintro ⟨θ, rfl⟩ <;> refine ⟨θ, ?_⟩ <;>
          rw [show Real.cos θ • -z.re - Real.sin θ • -z.im =
            -(Real.cos θ • z.re - Real.sin θ • z.im) by rw [smul_neg, smul_neg]; abel, norm_neg]
      eq_zero_of_map_eq_zero' := fun z hz ↦ by
        have hre : ‖z.re‖ ≤ 0 := hz ▸ taylorNorm_re_le z
        have him : ‖z.im‖ ≤ 0 := hz ▸ taylorNorm_im_le z
        ext
        · exact norm_le_zero_iff.mp hre
        · exact norm_le_zero_iff.mp him }

lemma norm_def (z : Complexification E) :
    ‖z‖ = sSup (range fun θ : ℝ ↦ ‖Real.cos θ • z.re - Real.sin θ • z.im‖) := rfl

lemma norm_re_le (z : Complexification E) : ‖z.re‖ ≤ ‖z‖ := taylorNorm_re_le z
lemma norm_im_le (z : Complexification E) : ‖z.im‖ ≤ ‖z‖ := taylorNorm_im_le z
lemma max_norm_le_norm (z : Complexification E) : max ‖z.re‖ ‖z.im‖ ≤ ‖z‖ :=
  max_le (norm_re_le z) (norm_im_le z)
lemma norm_le_add (z : Complexification E) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := taylorNorm_le_add z
@[simp] lemma norm_mk_zero (x : E) : ‖(⟨x, 0⟩ : Complexification E)‖ = ‖x‖ := taylorNorm_mk_zero x

@[simp] lemma norm_conj (z : Complexification E) : ‖conj z‖ = ‖z‖ := by
  have h : range (fun θ : ℝ ↦ ‖Real.cos θ • (conj z).re - Real.sin θ • (conj z).im‖) =
      range (fun θ : ℝ ↦ ‖Real.cos θ • z.re - Real.sin θ • z.im‖) := by
    ext r
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨-θ, by simp [Real.cos_neg, Real.sin_neg]⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨-θ, by simp [Real.cos_neg, Real.sin_neg]⟩
  simp only [norm_def, h]

lemma norm_taylor_smul (c : ℂ) (z : Complexification E) :
    ‖c • z‖ = ‖c‖ * ‖z‖ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let φ : ℝ := Complex.arg c
    have hre : c.re = ‖c‖ * Real.cos φ := (Complex.norm_mul_cos_arg c).symm
    have him : c.im = ‖c‖ * Real.sin φ := (Complex.norm_mul_sin_arg c).symm
    have hterm : ∀ θ : ℝ,
        ‖Real.cos θ • (c • z).re - Real.sin θ • (c • z).im‖ =
          ‖c‖ * ‖Real.cos (θ + φ) • z.re - Real.sin (θ + φ) • z.im‖ := by
      intro θ
      have hvec : Real.cos θ • (c • z).re - Real.sin θ • (c • z).im =
          ‖c‖ • (Real.cos (θ + φ) • z.re - Real.sin (θ + φ) • z.im) := by
        simp only [smul_re, smul_im, hre, him, Real.cos_add, Real.sin_add]
        module
      rw [hvec, norm_smul, Real.norm_of_nonneg hpos.le]
    have hrange : range (fun θ : ℝ ↦ ‖Real.cos θ • (c • z).re - Real.sin θ • (c • z).im‖) =
        (‖c‖ • range (fun θ : ℝ ↦ ‖Real.cos θ • z.re - Real.sin θ • z.im‖)) := by
      ext r
      change (∃ θ : ℝ, ‖Real.cos θ • (c • z).re - Real.sin θ • (c • z).im‖ = r) ↔
        ∃ y : ℝ, (∃ θ : ℝ, ‖Real.cos θ • z.re - Real.sin θ • z.im‖ = y) ∧ ‖c‖ * y = r
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨_, ⟨θ + φ, rfl⟩, (hterm θ).symm⟩
      · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
        refine ⟨ψ - φ, ?_⟩
        rw [hterm (ψ - φ), sub_add_cancel]
    simp only [norm_def, hrange]
    exact Real.sSup_smul_of_nonneg hpos.le _

instance : NormedSpace ℂ (Complexification E) where
  norm_smul_le c z := (norm_taylor_smul c z).le

instance : NormedSpace ℝ (Complexification E) where
  norm_smul_le r z := by
    have h : (r • z : Complexification E) = ((r : ℂ) • z) := by
      ext
      · change r • z.re = (r : ℝ) • z.re - (0 : ℝ) • z.im; simp
      · change r • z.im = (r : ℝ) • z.im + (0 : ℝ) • z.re; simp
    rw [h, norm_taylor_smul, Complex.norm_real]

instance [CompleteSpace E] : CompleteSpace (Complexification E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hre : CauchySeq (fun n ↦ (u n).re) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have h := hN m hm n hn
        rw [dist_eq_norm] at h ⊢
        exact (norm_re_le (u m - u n)).trans_lt h⟩
  have him : CauchySeq (fun n ↦ (u n).im) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have h := hN m hm n hn
        rw [dist_eq_norm] at h ⊢
        exact (norm_im_le (u m - u n)).trans_lt h⟩
  obtain ⟨xr, hxr⟩ := cauchySeq_tendsto_of_complete hre
  obtain ⟨xi, hxi⟩ := cauchySeq_tendsto_of_complete him
  refine ⟨⟨xr, xi⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_le_add (u n - ⟨xr, xi⟩)) ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hxr
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hxi
  simpa only [add_zero, sub_re, sub_im] using h1.add h2

/-- Isometric real-linear embedding `x ↦ (x, 0)` into `Complexification E`. -/
def ofRealLI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] Complexification E where
  toFun x := ⟨x, 0⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  norm_map' x := norm_mk_zero x

/-- Real-part continuous linear projection `z ↦ z.re`. -/
noncomputable def reCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Complexification E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by
      change ‖z.re‖ ≤ 1 * ‖z‖
      simpa only [one_mul] using norm_re_le z)

/-- Complexification of a real continuous linear map `T : E →L[ℝ] E`. -/
noncomputable def complexifyCLM (T : E →L[ℝ] E) : Complexification E →L[ℂ] Complexification E :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨T z.re, T z.im⟩
      map_add' := fun z w ↦ by ext <;> simp
      map_smul' := fun c z ↦ by ext <;> simp [map_sub, map_add, map_smul] }
    ‖T‖
    (fun z ↦ csSup_le (range_nonempty _) (by
      rintro _ ⟨θ, rfl⟩
      change ‖Real.cos θ • T z.re - Real.sin θ • T z.im‖ ≤ ‖T‖ * ‖z‖
      have h : Real.cos θ • T z.re - Real.sin θ • T z.im =
          T (Real.cos θ • z.re - Real.sin θ • z.im) := by
        simp [map_sub, map_smul]
      rw [h]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_taylor z) ⟨θ, rfl⟩) (norm_nonneg T))))

@[simp] lemma complexifyCLM_re (T : E →L[ℝ] E) (z : Complexification E) :
    (complexifyCLM T z).re = T z.re := rfl
@[simp] lemma complexifyCLM_im (T : E →L[ℝ] E) (z : Complexification E) :
    (complexifyCLM T z).im = T z.im := rfl

/-- Exact operator-norm isometry: `‖T_ℂ‖ = ‖T‖` on every real normed space! -/
@[simp]
theorem norm_complexifyCLM (T : E →L[ℝ] E) : ‖complexifyCLM T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  · refine T.opNorm_le_bound (norm_nonneg (complexifyCLM T)) fun x ↦ ?_
    have heq : complexifyCLM T ⟨x, 0⟩ = ⟨T x, 0⟩ := by
      ext
      · change T x = T x; rfl
      · change T 0 = 0; exact map_zero T
    calc ‖T x‖ = ‖(⟨T x, 0⟩ : Complexification E)‖ := (norm_mk_zero (T x)).symm
      _ = ‖complexifyCLM T ⟨x, 0⟩‖ := by rw [heq]
      _ ≤ ‖complexifyCLM T‖ * ‖(⟨x, 0⟩ : Complexification E)‖ := (complexifyCLM T).le_opNorm _
      _ = ‖complexifyCLM T‖ * ‖x‖ := by rw [norm_mk_zero]

/-- `complexifyCLM` as an isometric unital `ℝ`-algebra homomorphism. -/
noncomputable def complexifyAlgHom :
    (E →L[ℝ] E) →ₐ[ℝ] (Complexification E →L[ℂ] Complexification E) where
  toFun := complexifyCLM
  map_one' := by ext z <;> rfl
  map_mul' S T := by ext z <;> rfl
  map_zero' := by ext z <;> rfl
  map_add' S T := by ext z <;> rfl
  commutes' r := by ext z <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp] lemma norm_complexifyCLM_pow (T : E →L[ℝ] E) (n : ℕ) :
    ‖(complexifyCLM T) ^ n‖ = ‖T ^ n‖ := by
  have h : (complexifyCLM T) ^ n = complexifyCLM (T ^ n) :=
    (map_pow complexifyAlgHom T n).symm
  rw [h, norm_complexifyCLM]

lemma continuous_complexifyCLM :
    Continuous (complexifyCLM : (E →L[ℝ] E) → (Complexification E →L[ℂ] Complexification E)) := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] (Complexification E →L[ℂ] Complexification E) :=
    complexifyAlgHom.toLinearMap
  refine (LinearMap.mkContinuous L 1 fun T ↦ ?_).continuous
  change ‖complexifyCLM T‖ ≤ 1 * ‖T‖
  rw [one_mul, norm_complexifyCLM]

lemma complexifyCLM_exp [CompleteSpace E] (T : E →L[ℝ] E) :
    NormedSpace.exp (complexifyCLM T) = complexifyCLM (NormedSpace.exp T) := by
  have h : NormedSpace.exp T = ∑' n : ℕ, ((n.factorial : ℕ) : ℝ)⁻¹ • T ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) T
  have hc : NormedSpace.exp (complexifyCLM T) =
      ∑' n : ℕ, ((n.factorial : ℕ) : ℂ)⁻¹ • (complexifyCLM T) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) (complexifyCLM T)
  have hcont : Continuous (complexifyAlgHom : (E →L[ℝ] E) →
      (Complexification E →L[ℂ] Complexification E)) :=
    continuous_complexifyCLM
  rw [hc, h]
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℝ)⁻¹ • T ^ n)
      (∑' n : ℕ, ((n.factorial : ℕ) : ℝ)⁻¹ • T ^ n) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) T).hasSum
  have hmap := hsum.map (complexifyAlgHom.toAddMonoidHom) hcont
  change ∑' n : ℕ, ((n.factorial : ℕ) : ℂ)⁻¹ • (complexifyCLM T) ^ n =
    complexifyAlgHom.toAddMonoidHom (∑' n : ℕ, ((n.factorial : ℕ) : ℝ)⁻¹ • T ^ n)
  rw [← hmap.tsum_eq]
  congr 1
  funext n
  change ((n.factorial : ℕ) : ℂ)⁻¹ • (complexifyCLM T) ^ n =
    complexifyCLM (((n.factorial : ℕ) : ℝ)⁻¹ • T ^ n)
  rw [show (complexifyCLM T) ^ n = complexifyCLM (T ^ n) from
    (map_pow complexifyAlgHom T n).symm]
  ext z
  · change (((n.factorial : ℕ) : ℂ)⁻¹).re • (T ^ n) z.re -
        (((n.factorial : ℕ) : ℂ)⁻¹).im • (T ^ n) z.im =
      ((n.factorial : ℕ) : ℝ)⁻¹ • (T ^ n) z.re
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  · change (((n.factorial : ℕ) : ℂ)⁻¹).re • (T ^ n) z.im +
        (((n.factorial : ℕ) : ℂ)⁻¹).im • (T ^ n) z.re =
      ((n.factorial : ℕ) : ℝ)⁻¹ • (T ^ n) z.im
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]

theorem norm_exp_complexifyCLM [CompleteSpace E] (t : ℝ) (T : E →L[ℝ] E) :
    ‖NormedSpace.exp ((t : ℂ) • complexifyCLM T)‖ = ‖NormedSpace.exp (t • T)‖ := by
  have hsmul : (t : ℂ) • complexifyCLM T = complexifyCLM (t • T) := by
    ext z
    · change t • T z.re - (0 : ℝ) • T z.im = (t • T) z.re; simp
    · change t • T z.im + (0 : ℝ) • T z.re = (t • T) z.im; simp
  rw [hsmul, complexifyCLM_exp, norm_complexifyCLM]

lemma complexifyCLM_comm_conj (T : E →L[ℝ] E) (z : Complexification E) :
    complexifyCLM T (conj z) = conj (complexifyCLM T z) := by
  ext <;> simp

/-- Spectrum of `T_ℂ` is symmetric under complex conjugation. -/
theorem star_mem_spectrum_complexifyCLM (T : E →L[ℝ] E) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (complexifyCLM T)) :
    starRingEnd ℂ lam ∈ spectrum ℂ (complexifyCLM T) := by
  by_contra hnot
  apply hlam
  change IsUnit (algebraMap ℂ _ lam - complexifyCLM T)
  have hu : IsUnit (algebraMap ℂ _ (starRingEnd ℂ lam) - complexifyCLM T) := by
    simpa only [spectrum.mem_iff, not_not] using hnot
  obtain ⟨U, hU⟩ := hu
  let J : Complexification E →ₗ[ℝ] Complexification E :=
    { toFun := conj
      map_add' := conj_add
      map_smul' := fun r z ↦ by ext <;> simp }
  let conjOp (S : Complexification E →L[ℂ] Complexification E) :
      Complexification E →L[ℂ] Complexification E :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ conj (S (conj z))
        map_add' := fun z w ↦ by simp [conj_add]
        map_smul' := fun c z ↦ by
          simp [conj_smul] }
      ‖S‖
      (fun z ↦ by
        change ‖conj (S (conj z))‖ ≤ ‖S‖ * ‖z‖
        rw [norm_conj]
        exact (S.le_opNorm (conj z)).trans (by rw [norm_conj]))
  have hconj_mul : ∀ S R, conjOp (S * R) = conjOp S * conjOp R := fun S R ↦ by
    ext z <;> simp [conjOp]
  have hconj_one : conjOp 1 = 1 := by ext z <;> simp [conjOp]
  have hconj_sub : conjOp (algebraMap ℂ _ (starRingEnd ℂ lam) - complexifyCLM T) =
      algebraMap ℂ _ lam - complexifyCLM T := by
    ext z <;> simp [conjOp, Algebra.algebraMap_eq_smul_one, conj_smul, sub_eq_add_neg, conj_add]
  refine ⟨⟨conjOp U.val, conjOp U.inv, ?_, ?_⟩, ?_⟩
  · rw [← hconj_mul, U.val_inv, hconj_one]
  · rw [← hconj_mul, U.inv_val, hconj_one]
  · change conjOp U.val = _
    rw [hU, hconj_sub]

end Normed

end Complexification

/-! ### 2. Real discrete spectral-radius stability -/

section RealDiscrete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Real Banach spectral-radius stability.** On an arbitrary real Banach space,
`spectralRadius ℂ (complexifyCLM T) < 1` is equivalent to uniform geometric stability
of the actual iterates `T^[n]`. -/
@[main_result, folklore]
theorem real_linear_spectral_stability (T : E →L[ℝ] E) :
    spectralRadius ℂ (Complexification.complexifyCLM T) < 1 ↔
      ∃ (C : ℝ) (q : NNReal), 0 < C ∧ 0 < q ∧ q < 1 ∧
        ∀ (n : ℕ) (x : E), ‖(T^[n]) x‖ ≤ C * (q : ℝ) ^ n * ‖x‖ := by
  rw [linear_spectral_stability]
  constructor
  · rintro ⟨C, q, hC, hq0, hq1, hb⟩
    refine ⟨C, q, hC, hq0, hq1, fun n x ↦ ?_⟩
    have hit : ∀ k : ℕ, ((Complexification.complexifyCLM T)^[k]) ⟨x, 0⟩ = ⟨(T^[k]) x, 0⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        calc ((Complexification.complexifyCLM T)^[k + 1]) ⟨x, 0⟩
            = Complexification.complexifyCLM T (((Complexification.complexifyCLM T)^[k]) ⟨x, 0⟩) :=
              Function.iterate_succ_apply' _ k _
          _ = Complexification.complexifyCLM T ⟨(T^[k]) x, 0⟩ := congrArg _ ih
          _ = ⟨T ((T^[k]) x), 0⟩ := by
              refine Complexification.ext ?_ ?_
              · change (Complexification.complexifyCLM T ⟨(T^[k]) x, 0⟩).re = T ((T^[k]) x)
                rfl
              · change T 0 = 0; exact map_zero T
          _ = ⟨(T^[k + 1]) x, 0⟩ := by rw [Function.iterate_succ_apply']
    have h := hb n ⟨x, 0⟩
    rw [hit n, Complexification.norm_mk_zero, Complexification.norm_mk_zero] at h
    exact h
  · rintro ⟨C, q, hC, hq0, hq1, hb⟩
    refine ⟨C, q, hC, hq0, hq1, fun n z ↦ ?_⟩
    rw [← FunLike.coe_pow_eq_iterate]
    have hnorm : ‖T ^ n‖ ≤ C * (q : ℝ) ^ n :=
      (T ^ n).opNorm_le_bound (by positivity) fun x ↦ by
        simpa only [FunLike.coe_pow_eq_iterate] using hb n x
    calc ‖((Complexification.complexifyCLM T) ^ n) z‖
        ≤ ‖(Complexification.complexifyCLM T) ^ n‖ * ‖z‖ :=
          ((Complexification.complexifyCLM T) ^ n).le_opNorm z
      _ = ‖T ^ n‖ * ‖z‖ := by rw [Complexification.norm_complexifyCLM_pow]
      _ ≤ C * (q : ℝ) ^ n * ‖z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)

/-- Real power-contraction criterion via complexification. -/
theorem real_spectral_radius_power_criterion (T : E →L[ℝ] E) :
    spectralRadius ℂ (Complexification.complexifyCLM T) < 1 ↔
      ∃ N : ℕ, 0 < N ∧ ‖T ^ N‖ < 1 := by
  rw [spectral_radius_power_criterion]
  simp only [Complexification.norm_complexifyCLM_pow]

end RealDiscrete

/-! ### 3. Spectral mapping theorem for `NormedSpace.exp` -/

section SpectralMapping

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The bicommutant `{x ∈ A | ∀ y, Commute a y → Commute x y}` of an element `a`,
which is a closed, unital, commutative, inverse-closed subalgebra containing `a`. -/
private def bicommutantSubalgebra (a : A) : Subalgebra ℂ A where
  carrier := {x | ∀ y : A, Commute a y → Commute x y}
  mul_mem' hx hz y hy := (hx y hy).mul_left (hz y hy)
  one_mem' _ _ := Commute.one_left _
  add_mem' hx hz y hy := (hx y hy).add_left (hz y hy)
  zero_mem' _ _ := Commute.zero_left _
  algebraMap_mem' c y _ := Algebra.commutes c y

omit [CompleteSpace A] in
private lemma isClosed_bicommutant (a : A) : IsClosed (bicommutantSubalgebra a : Set A) := by
  have h : (bicommutantSubalgebra a : Set A) =
      ⋂ (y : A) (_ : Commute a y), {x : A | x * y = y * x} := by
    ext x
    simp [bicommutantSubalgebra, Commute, SemiconjBy]
  rw [h]
  exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

omit [CompleteSpace A] in
private lemma mem_bicommutant_self (a : A) : a ∈ bicommutantSubalgebra a := fun _ hy ↦ hy

omit [CompleteSpace A] in
private lemma isUnit_in_bicommutant {a : A} {b : bicommutantSubalgebra a}
    (hb : IsUnit (b : A)) : IsUnit b := by
  obtain ⟨u, hu⟩ := hb
  have hinv : (u.inv : A) ∈ bicommutantSubalgebra a := fun y hy ↦ by
    have hby : Commute (u.val : A) y := by rw [hu]; exact b.property y hy
    exact hby.units_inv_left
  refine ⟨⟨b, ⟨u.inv, hinv⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change (b : A) * u.inv = 1; rw [← hu, u.val_inv]
  · change u.inv * (b : A) = 1; rw [← hu, u.inv_val]

omit [CompleteSpace A] in
private lemma spectrum_bicommutant (a : A) (b : bicommutantSubalgebra a) :
    spectrum ℂ b = spectrum ℂ (b : A) := by
  ext z
  simp only [spectrum.mem_iff]
  constructor
  · intro h hu
    exact h (isUnit_in_bicommutant hu)
  · intro h hu
    exact h (hu.map (bicommutantSubalgebra a).val)

private lemma exists_character_eq_of_mem_spectrum {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {b : B} {w : ℂ}
    (hw : w ∈ spectrum ℂ b) : ∃ φ : WeakDual.characterSpace ℂ B, φ b = w := by
  have hnotu : ¬ IsUnit (algebraMap ℂ B w - b) := hw
  have hne_top : Ideal.span ({algebraMap ℂ B w - b} : Set B) ≠ ⊤ := by
    intro htop
    have hmem : (1 : B) ∈ Ideal.span ({algebraMap ℂ B w - b} : Set B) := by
      rw [htop]; trivial
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnotu ⟨⟨algebraMap ℂ B w - b, c, hc.symm, mul_comm c _ ▸ hc.symm⟩, rfl⟩
  obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal _ hne_top
  have hMclosed : IsClosed (M : Set B) := by
    have hdisj : Disjoint (M : Set B) {x : B | IsUnit x} :=
      Set.disjoint_left.mpr fun x hx hu ↦ hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hx hu)
    have hcl_disj : Disjoint (closure (M : Set B)) {x : B | IsUnit x} :=
      hdisj.closure_left Units.isOpen
    let Mcl : Ideal B :=
      { carrier := closure (M : Set B)
        add_mem' := fun {a b} ha hb ↦ by
          have hcont : Continuous (fun p : B × B ↦ p.1 + p.2) := continuous_add
          have hprod : (a, b) ∈ closure ((M : Set B) ×ˢ (M : Set B)) := by
            rw [closure_prod_eq]; exact ⟨ha, hb⟩
          have him := image_closure_subset_closure_image hcont (s := (M : Set B) ×ˢ (M : Set B))
            ⟨(a, b), hprod, rfl⟩
          exact closure_mono (by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact M.add_mem hx hy) him
        zero_mem' := subset_closure M.zero_mem
        smul_mem' := fun c x hx ↦ by
          have hc : Continuous (fun y : B ↦ c * y) := continuous_const.mul continuous_id
          have him := image_closure_subset_closure_image hc (s := (M : Set B)) ⟨x, hx, rfl⟩
          exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact M.mul_mem_left c hy) him }
    have hMcl_ne : Mcl ≠ ⊤ := fun ht ↦
      Set.disjoint_left.mp hcl_disj (by rw [show closure (M : Set B) = Mcl from rfl, ht]; trivial)
        isUnit_one
    have heq : M = Mcl := hMmax.eq_of_le hMcl_ne subset_closure
    have : closure (M : Set B) = (M : Set B) := congrArg SetLike.coe heq.symm
    exact closure_eq_iff_isClosed.mp this
  let : Ideal.IsMaximal M := hMmax
  have : IsClosed (M : Set B) := hMclosed
  have : CompleteSpace (B ⧸ M) := Submodule.Quotient.completeSpace M
  let : NormedCommRing (B ⧸ M) := Ideal.Quotient.normedCommRing M
  let : NormedAlgebra ℂ (B ⧸ M) := Ideal.Quotient.normedAlgebra M ℂ
  have hunit_iff : ∀ {x : B ⧸ M}, IsUnit x ↔ x ≠ 0 := by
    let : Field (B ⧸ M) := Ideal.Quotient.field M
    intro x; exact isUnit_iff_ne_zero
  let e : ℂ ≃ₐ[ℂ] (B ⧸ M) :=
    @NormedRing.algEquivComplexOfComplete (B ⧸ M)
      (Ideal.Quotient.normedCommRing M).toNormedRing (Ideal.Quotient.normedAlgebra M ℂ)
      (Submodule.Quotient.completeSpace M) hunit_iff
  let ψ : B →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)
  have hψ_bound : ∀ x : B, ‖ψ x‖ ≤ ‖x‖ := fun x ↦ by
    by_contra hlt
    push Not at hlt
    have hnz : ψ x ≠ 0 := fun hz ↦ by simp [hz] at hlt; linarith [norm_nonneg x]
    let y : B := (ψ x)⁻¹ • x
    have hy : ‖y‖ < 1 := by
      simp only [y, norm_smul, norm_inv]
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hnz)).mpr (by simpa only [mul_one] using hlt)
    have hu : IsUnit (1 - y) := isUnit_one_sub_of_norm_lt_one hy
    have h0 : ψ (1 - y) = 0 := by
      simp only [y, map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ hnz, sub_self]
    exact (hu.map ψ).ne_zero h0
  let φCLM : StrongDual ℂ B := LinearMap.mkContinuous ψ.toLinearMap 1 (fun x ↦ by
    simpa only [one_mul, AlgHom.toLinearMap_apply] using hψ_bound x)
  have hφ_mem : StrongDual.toWeakDual φCLM ∈ WeakDual.characterSpace ℂ B := by
    refine ⟨?_, fun x y ↦ ψ.map_mul x y⟩
    intro h0
    have := congrArg (fun f : StrongDual ℂ B ↦ f 1) (congrArg WeakDual.toStrongDual h0)
    simp [φCLM, ψ] at this
  refine ⟨⟨StrongDual.toWeakDual φCLM, hφ_mem⟩, ?_⟩
  have hsub0 : algebraMap ℂ B w - b ∈ M := hMle (Ideal.subset_span rfl)
  have hmk0 : Ideal.Quotient.mk M (algebraMap ℂ B w - b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hsub0
  have hψ0 : ψ (algebraMap ℂ B w - b) = 0 := by
    simp [ψ, Ideal.Quotient.mkₐ_eq_mk, hmk0]
  have : w - ψ b = 0 := by
    simpa only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using hψ0
  exact (sub_eq_zero.mp this).symm

/-- **Spectral mapping theorem for `NormedSpace.exp`** in any complex Banach algebra:
`spectrum ℂ (exp a) = Complex.exp '' spectrum ℂ a`. -/
@[main_result, folklore]
theorem spectrum_exp_eq [NormOneClass A] (a : A) :
    spectrum ℂ (NormedSpace.exp a) = Complex.exp '' spectrum ℂ a := by
  by_cases hsub : Subsingleton A
  · simp [spectrum.of_subsingleton]
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
  let B := bicommutantSubalgebra a
  have : IsClosed (B : Set A) := isClosed_bicommutant a
  have : CompleteSpace B := isClosed_bicommutant a |>.completeSpace_coe
  let : NormOneClass B := ⟨norm_one (α := A)⟩
  have hcomm_B : ∀ x y : B, x * y = y * x := fun x y ↦
    Subtype.ext (y.property x.val (x.property a (Commute.refl a)).symm).symm
  let : NormedCommRing B :=
    { (inferInstance : NormedRing B) with
      mul_comm := hcomm_B }
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let aB : B := ⟨a, mem_bicommutant_self a⟩
  have hexp_eq : B.val (NormedSpace.exp aB) = NormedSpace.exp a := by
    have hc : Continuous (B.val : B → A) := continuous_subtype_val
    have hball_B : aB ∈ Metric.eball (0 : B) (NormedSpace.expSeries ℂ B).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
    have hball_A : a ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℂ A).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
    have hsB : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℂ)⁻¹ • aB ^ n) (NormedSpace.exp aB) :=
      NormedSpace.expSeries_hasSum_exp_of_mem_ball' aB hball_B
    have hsA : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℂ)⁻¹ • a ^ n) (NormedSpace.exp a) :=
      NormedSpace.expSeries_hasSum_exp_of_mem_ball' a hball_A
    have hm := hsB.map B.val.toAddMonoidHom hc
    have hm' : HasSum (fun n : ℕ ↦ ((n.factorial : ℕ) : ℂ)⁻¹ • a ^ n)
        (B.val (NormedSpace.exp aB)) := by
      refine hm.congr_fun fun n ↦ ?_
      change B.val (((n.factorial : ℕ) : ℂ)⁻¹ • aB ^ n) = ((n.factorial : ℕ) : ℂ)⁻¹ • a ^ n
      exact (by simp [aB])
    exact hm'.unique hsA
  have hsp1 : spectrum ℂ (B.val (NormedSpace.exp aB)) = spectrum ℂ (NormedSpace.exp aB) :=
    (spectrum_bicommutant a (NormedSpace.exp aB)).symm
  have hsp2 : spectrum ℂ a = spectrum ℂ aB := (spectrum_bicommutant a aB).symm
  rw [← hexp_eq, hsp1, hsp2]
  ext w
  constructor
  · intro hw
    obtain ⟨φ, hφ⟩ := exists_character_eq_of_mem_spectrum hw
    refine ⟨φ aB, WeakDual.CharacterSpace.apply_mem_spectrum φ aB, ?_⟩
    have hcont : Continuous (φ : B → ℂ) := map_continuous φ
    have hφexp : φ (NormedSpace.exp aB) = Complex.exp (φ aB) := by
      rw [congrFun (NormedSpace.exp_eq_tsum ℂ) aB, Complex.exp_eq_exp_ℂ,
        congrFun (NormedSpace.exp_eq_tsum ℂ) (φ aB)]
      have hs := (NormedSpace.expSeries_summable' (𝕂 := ℂ) aB).hasSum
      have hm := hs.map (WeakDual.CharacterSpace.toAlgHom φ).toAddMonoidHom hcont
      change (WeakDual.CharacterSpace.toAlgHom φ).toAddMonoidHom
        (∑' n : ℕ, ((n.factorial : ℕ) : ℂ)⁻¹ • aB ^ n) = _
      rw [← hm.tsum_eq]
      congr 1; ext n
      simp [map_smul, map_pow]
    rw [← hφexp, hφ]
  · rintro ⟨z, hz, rfl⟩
    intro hu
    apply hz
    change IsUnit (algebraMap ℂ B z - aB)
    have hfac : NormedSpace.exp aB - algebraMap ℂ B (Complex.exp z) =
        (aB - algebraMap ℂ B z) *
          (NormedSpace.exp (algebraMap ℂ B z) *
            ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (aB - algebraMap ℂ B z) ^ n) := by
      have hexp_z : algebraMap ℂ B (Complex.exp z) = NormedSpace.exp (algebraMap ℂ B z) := by
        rw [Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum ℂ) z,
          congrFun (NormedSpace.exp_eq_tsum ℂ) (algebraMap ℂ B z)]
        have hs := (NormedSpace.expSeries_summable' (𝕂 := ℂ) z).hasSum
        have hm := hs.map (Algebra.ofId ℂ B).toAddMonoidHom (continuous_algebraMap ℂ B)
        refine hm.tsum_eq.symm.trans ?_
        congr 1; ext n
        simp [Algebra.smul_def, map_pow]
      rw [hexp_z]
      have hcomm : Commute (algebraMap ℂ B z) (aB - algebraMap ℂ B z) :=
        Algebra.commutes z _
      have hadd : NormedSpace.exp aB =
          NormedSpace.exp (algebraMap ℂ B z) * NormedSpace.exp (aB - algebraMap ℂ B z) := by
        rw [← NormedSpace.exp_add_of_commute hcomm, add_sub_cancel]
      rw [hadd, show NormedSpace.exp (algebraMap ℂ B z) * NormedSpace.exp (aB - algebraMap ℂ B z) -
          NormedSpace.exp (algebraMap ℂ B z) =
          NormedSpace.exp (algebraMap ℂ B z) * (NormedSpace.exp (aB - algebraMap ℂ B z) - 1)
          by rw [mul_sub, mul_one]]
      have hseries : NormedSpace.exp (aB - algebraMap ℂ B z) - 1 =
          (aB - algebraMap ℂ B z) *
            ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (aB - algebraMap ℂ B z) ^ n := by
        let d := aB - algebraMap ℂ B z
        rw [congrFun (NormedSpace.exp_eq_tsum ℂ) d]
        have hs : Summable (fun n : ℕ ↦ ((n.factorial : ℕ) : ℂ)⁻¹ • d ^ n) :=
          NormedSpace.expSeries_summable' (𝕂 := ℂ) d
        rw [hs.tsum_eq_zero_add]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
          add_sub_cancel_left]
        have hs' : Summable (fun n : ℕ ↦ (((n + 1).factorial : ℕ) : ℂ)⁻¹ • d ^ n) :=
          Summable.of_norm_bounded (g := fun n : ℕ ↦ ((n.factorial : ℕ) : ℝ)⁻¹ * ‖d‖ ^ n)
            (Real.summable_pow_div_factorial ‖d‖ |>.congr fun n ↦ by ring) fun n ↦ by
              rw [norm_smul, norm_inv, Complex.norm_natCast]
              have hfact : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (Nat.le_succ n)
              have hpow : ‖d ^ n‖ ≤ ‖d‖ ^ n := norm_pow_le d n
              exact mul_le_mul (inv_anti₀ (by exact_mod_cast Nat.factorial_pos n) hfact)
                hpow (norm_nonneg _) (by positivity)
        rw [show (aB - algebraMap ℂ B z) = d from rfl, ← hs'.tsum_mul_left]
        congr 1; ext n
        simp [pow_succ']
      rw [hseries]
      ring
    have hu' : IsUnit (NormedSpace.exp aB - algebraMap ℂ B (Complex.exp z)) := by
      have : NormedSpace.exp aB - algebraMap ℂ B (Complex.exp z) =
          -(algebraMap ℂ B (Complex.exp z) - NormedSpace.exp aB) := by abel
      rw [this]
      exact hu.neg
    rw [hfac] at hu'
    have hunit : IsUnit (aB - algebraMap ℂ B z) := isUnit_of_mul_isUnit_left hu'
    have : algebraMap ℂ B z - aB = -(aB - algebraMap ℂ B z) := by abel
    rw [this]
    exact hunit.neg

end SpectralMapping

/-! ### 4. Continuous-time spectral abscissa and bounded-generator Hurwitz stability -/

section BoundedContinuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Spectral abscissa `s(A) = sup { Re λ | λ ∈ spectrum ℂ A }` of a bounded complex operator. -/
noncomputable def spectralAbscissa (A : E →L[ℂ] E) : ℝ :=
  sSup (Complex.re '' spectrum ℂ A)

/-- **Continuous-time Hurwitz spectral stability** on arbitrary complex Banach spaces:
`∀ λ ∈ spectrum ℂ A, λ.re < 0` is equivalent to exponential decay
`‖exp (t • A)‖ ≤ M * exp (-α * t)` for all `t ≥ 0` ([engel2000]). -/
@[main_result, cite engel2000 "Spectral bound equals growth bound for bounded generators"
  (relation := exact)]
theorem complex_bounded_hurwitz_iff (A : E →L[ℂ] E) :
    (∀ lam ∈ spectrum ℂ A, lam.re < 0) ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ M * Real.exp (-α * t) := by
  by_cases hsub : Subsingleton E
  · have : Subsingleton (E →L[ℂ] E) := inferInstance
    constructor
    · intro _
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t _ ↦ ?_⟩
      rw [Subsingleton.elim (NormedSpace.exp ((t : ℂ) • A)) 0, norm_zero]
      positivity
    · intro _ lam hlam
      simp [spectrum.of_subsingleton] at hlam
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have : Nontrivial (E →L[ℂ] E) := inferInstance
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  constructor
  · intro hspec
    have hρ : spectralRadius ℂ (NormedSpace.exp A) < 1 := by
      have hne : (spectrum ℂ (NormedSpace.exp A)).Nonempty := spectrum.nonempty _
      have hcomp : IsCompact (spectrum ℂ (NormedSpace.exp A)) := spectrum.isCompact _
      have hlt : ∀ w ∈ spectrum ℂ (NormedSpace.exp A), ‖w‖₊ < 1 := by
        intro w hw
        rw [spectrum_exp_eq] at hw
        rcases hw with ⟨lam, hlam, rfl⟩
        change ‖Complex.exp lam‖ < 1
        rw [Complex.norm_exp]
        exact Real.exp_lt_one_iff.mpr (hspec lam hlam)
      obtain ⟨w₀, hw₀, hmax⟩ := hcomp.exists_isMaxOn hne continuous_nnnorm.continuousOn
      have hsup : spectralRadius ℂ (NormedSpace.exp A) ≤ (‖w₀‖₊ : ℝ≥0∞) := by
        rw [spectralRadius_eq_of_unital]
        exact iSup₂_le fun w hw ↦ ENNReal.coe_le_coe.mpr (hmax hw)
      exact hsup.trans_lt (by exact_mod_cast hlt w₀ hw₀)
    obtain ⟨q, hρq, hq1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hρ
    have hq0 : 0 < q := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hρq)
    have hq0r : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hq1r : (q : ℝ) < 1 := by exact_mod_cast hq1
    obtain ⟨C, hC, hpow⟩ := spectral_power_bound (NormedSpace.exp A) hq0 hρq
    let α : ℝ := -Real.log q
    have hα : 0 < α := by dsimp [α]; linarith [Real.log_neg hq0r hq1r]
    let M : ℝ := C * Real.exp (‖A‖ + α)
    refine ⟨M, α, by positivity, hα, fun t ht ↦ ?_⟩
    let n : ℕ := ⌊t⌋₊
    let s : ℝ := t - n
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht)
    have hs1 : s ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    have hsplit : NormedSpace.exp ((t : ℂ) • A) =
        NormedSpace.exp ((s : ℂ) • A) * (NormedSpace.exp A) ^ n := by
      have h1 : (NormedSpace.exp A) ^ n = NormedSpace.exp ((n : ℂ) • A) := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih]
          have hc : Commute ((k : ℂ) • A) ((1 : ℂ) • A) :=
            ((Commute.refl A).smul_left _).smul_right _
          rw [show NormedSpace.exp A = NormedSpace.exp ((1 : ℂ) • A) by simp,
            ← NormedSpace.exp_add_of_commute hc, ← add_smul, Nat.cast_succ]
      have hc2 : Commute ((s : ℂ) • A) ((n : ℂ) • A) :=
        ((Commute.refl A).smul_left _).smul_right _
      rw [h1, ← NormedSpace.exp_add_of_commute hc2, ← add_smul]
      congr 2
      have hst : (t : ℂ) = (s : ℂ) + (n : ℂ) := by
        exact_mod_cast show t = s + (n : ℝ) by dsimp [s]; ring
      rw [hst]
    rw [hsplit]
    have hshort : ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ Real.exp ‖A‖ := by
      have hle : ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ Real.exp ‖(s : ℂ) • A‖ := by
        have hts : NormedSpace.exp ((s : ℂ) • A) =
            ∑' k : ℕ, ((k.factorial : ℕ) : ℂ)⁻¹ • ((s : ℂ) • A) ^ k :=
          (NormedSpace.expSeries_hasSum_exp_of_mem_ball' ((s : ℂ) • A) (by
            rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)).tsum_eq.symm
        rw [hts]
        have hs_norm : Summable (fun k : ℕ ↦ ‖((k.factorial : ℕ) : ℂ)⁻¹ • ((s : ℂ) • A) ^ k‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun k ↦ by
              rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
              exact div_le_div_of_nonneg_right (norm_pow_le ((s : ℂ) • A) k) (by positivity))
            (Real.summable_pow_div_factorial _)
        have hreal : Real.exp ‖(s : ℂ) • A‖ =
            ∑' k : ℕ, ‖(s : ℂ) • A‖ ^ k / (k.factorial : ℕ) := by
          rw [Real.exp_eq_exp_ℝ]
          exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖(s : ℂ) • A‖
        rw [hreal]
        refine (norm_tsum_le_tsum_norm hs_norm).trans
          (hs_norm.tsum_le_tsum (fun k ↦ ?_) (Real.summable_pow_div_factorial _))
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (norm_pow_le ((s : ℂ) • A) k) (by positivity)
      exact hle.trans (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg A) hs1))
    have hqn : (q : ℝ) ^ n = Real.exp (-α * n) := by
      rw [← Real.exp_log hq0r, ← Real.exp_nat_mul]
      congr 1; dsimp [α]; ring
    calc ‖NormedSpace.exp ((s : ℂ) • A) * (NormedSpace.exp A) ^ n‖
        ≤ ‖NormedSpace.exp ((s : ℂ) • A)‖ * ‖(NormedSpace.exp A) ^ n‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖A‖ * (C * (q : ℝ) ^ n) :=
          mul_le_mul hshort (hpow n) (norm_nonneg _) (Real.exp_pos _).le
      _ = C * Real.exp (‖A‖ + (-α * n)) := by rw [hqn, Real.exp_add]; ring
      _ ≤ C * Real.exp (‖A‖ + α - α * t) := by
          gcongr; nlinarith only [hα, hs1]
      _ = M * Real.exp (-α * t) := by
          dsimp [M]
          rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul_eq_neg_mul]
          ring
  · rintro ⟨M, α, hM, hα, hdec⟩ lam hlam
    have hle : ∀ n : ℕ, 0 < n → Real.exp (n * lam.re) ≤ M * Real.exp (-α * n) := fun n hn ↦ by
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hlam_n : (n : ℂ) * lam ∈ spectrum ℂ ((n : ℂ) • A) := by
        intro hu
        apply hlam
        change IsUnit (algebraMap ℂ _ lam - A)
        change IsUnit (algebraMap ℂ _ ((n : ℂ) * lam) - (n : ℂ) • A) at hu
        have heq : algebraMap ℂ _ ((n : ℂ) * lam) - (n : ℂ) • A =
            (n : ℂ) • (algebraMap ℂ _ lam - A) := by
          simp [Algebra.algebraMap_eq_smul_one, smul_sub, mul_smul]
        rw [heq] at hu
        have hinv := (IsUnit.smul (Units.mk0 (n : ℂ)⁻¹ (inv_ne_zero hn0)) hu)
        simpa only [Units.smul_def, Units.val_mk0, smul_smul, inv_mul_cancel₀ hn0, one_smul]
          using hinv
      have hmem : Complex.exp ((n : ℂ) * lam) ∈ spectrum ℂ (NormedSpace.exp ((n : ℂ) • A)) := by
        rw [spectrum_exp_eq]; exact ⟨(n : ℂ) * lam, hlam_n, rfl⟩
      have hbound : ‖Complex.exp ((n : ℂ) * lam)‖ ≤ ‖NormedSpace.exp ((n : ℂ) • A)‖ := by
        have h1 : (‖Complex.exp ((n : ℂ) * lam)‖₊ : ℝ≥0∞) ≤
            spectralRadius ℂ (NormedSpace.exp ((n : ℂ) • A)) := by
          have hq : Complex.exp ((n : ℂ) * lam) ∈
              quasispectrum ℂ (NormedSpace.exp ((n : ℂ) • A)) := by
            rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hmem
          exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ (NormedSpace.exp ((n : ℂ) • A))) ↦
            (‖k‖₊ : ℝ≥0∞)) _ hq
        have h2 := h1.trans (spectralRadius_le_nnnorm _)
        exact_mod_cast h2
      rw [Complex.norm_exp, show ((n : ℂ) * lam).re = (n : ℝ) * lam.re by simp] at hbound
      exact hbound.trans (by simpa only [Complex.ofReal_natCast] using hdec n (Nat.cast_nonneg n))
    by_contra hge
    push Not at hge
    have hcontr : ∀ n : ℕ, 0 < n → 1 ≤ M * Real.exp (-α * n) := fun n hn ↦
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hge)).trans (hle n hn)
    have htend : Tendsto (fun n : ℕ ↦ M * Real.exp (-α * n)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ -α * (n : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa only [mul_zero] using hexp.const_mul M
    obtain ⟨n, hn1, hn2⟩ :=
      ((eventually_gt_atTop (0 : ℕ)).and (htend.eventually (gt_mem_nhds zero_lt_one))).exists
    linarith [hcontr n hn1, hn2]

/-- **Real Banach continuous-time Hurwitz spectral stability** via complexification:
`∀ λ ∈ spectrum ℂ (complexifyCLM A), λ.re < 0` is equivalent to exponential decay
`‖exp (t • A)‖ ≤ M * exp (-α * t)` for all `t ≥ 0` ([engel2000]). -/
@[main_result, cite engel2000 "Real Banach bounded-generator Hurwitz equivalence"
  (relation := exact)]
theorem real_bounded_hurwitz_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : F →L[ℝ] F) :
    (∀ lam ∈ spectrum ℂ (Complexification.complexifyCLM A), lam.re < 0) ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (-α * t) := by
  rw [complex_bounded_hurwitz_iff]
  simp only [Complexification.norm_exp_complexifyCLM]

end BoundedContinuous

/-! ### 5. `C₀`-semigroups and the Gearhart–Prüss theorem on complex Hilbert spaces -/

/-- A strongly continuous (`C₀`) semigroup of bounded linear operators on a normed space `E`. -/
structure C0Semigroup (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The operator family `t ↦ T(t)`. -/
  op : ℝ → E →L[𝕜] E
  /-- Identity at `t = 0`. -/
  op_zero : op 0 = 1
  /-- Semigroup law for `s, t ≥ 0`. -/
  op_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → op (s + t) = op s * op t
  /-- Strong continuity on `[0, ∞)`. -/
  strong_continuous : ∀ x : E, ContinuousOn (fun t : ℝ ↦ op t x) (Ici 0)

namespace C0Semigroup

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Exponential stability of a `C₀`-semigroup at rate `ω`. -/
def IsExpStable (T : C0Semigroup 𝕜 E) (ω : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (-ω * t)

/-- Exponential growth bound `‖T(t)‖ ≤ M * exp (a * t)` for all `t ≥ 0`. -/
def HasGrowthBound (T : C0Semigroup 𝕜 E) (M a : ℝ) : Prop :=
  0 < M ∧ ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (a * t)

/-- **Automatic exponential growth bound** for every `C₀`-semigroup on a Banach space
(uniform boundedness principle on `[0, 1]` + submultiplicativity). -/
theorem exists_growthBound [CompleteSpace E] (T : C0Semigroup 𝕜 E) :
    ∃ M a : ℝ, T.HasGrowthBound M a := by
  have hb : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖T.op t‖ ≤ M₀ := by
    have hpt : ∀ x : E, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖T.op t x‖ ≤ C := fun x ↦ by
      have hc : ContinuousOn (fun t ↦ ‖T.op t x‖) (Icc 0 1) :=
        ((T.strong_continuous x).mono Icc_subset_Ici_self).norm
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨C, fun t ht ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC t ht⟩
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Icc (0 : ℝ) 1 ↦ T.op t.val) fun x ↦ by
      obtain ⟨Cx, hCx⟩ := hpt x
      exact ⟨Cx, fun t ↦ hCx t.val t.property⟩
    exact ⟨max C 1, le_max_right _ _, fun t ht ↦ (hC ⟨t, ht⟩).trans (le_max_left _ _)⟩
  obtain ⟨M₀, hM₀, hunit⟩ := hb
  refine ⟨M₀, Real.log M₀, zero_lt_one.trans_le hM₀, fun t ht ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  let s : ℝ := t - n
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht)
  have hs1 : s ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hpow : ∀ k : ℕ, ‖T.op (k : ℝ)‖ ≤ M₀ ^ k := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, T.op_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [Nat.cast_succ, T.op_add (k : ℝ) 1 (Nat.cast_nonneg k) zero_le_one, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (hunit 1 ⟨zero_le_one, le_rfl⟩)
        (norm_nonneg _) (by positivity))
  have hsplit : T.op t = T.op s * T.op (n : ℝ) := by
    have : t = s + (n : ℝ) := by dsimp [s]; ring
    conv_lhs => rw [this]
    exact T.op_add s (n : ℝ) hs0 (Nat.cast_nonneg n)
  rw [hsplit]
  have hlog : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀
  calc ‖T.op s * T.op (n : ℝ)‖
      ≤ ‖T.op s‖ * ‖T.op (n : ℝ)‖ := norm_mul_le _ _
    _ ≤ M₀ * M₀ ^ n := mul_le_mul (hunit s ⟨hs0, hs1⟩) (hpow n) (norm_nonneg _) (by positivity)
    _ = M₀ * Real.exp (Real.log M₀ * n) := by
        rw [← Real.exp_log (zero_lt_one.trans_le hM₀), ← Real.exp_nat_mul]
        congr 1; rw [mul_comm, Real.exp_log (zero_lt_one.trans_le hM₀)]
    _ ≤ M₀ * Real.exp (Real.log M₀ * t) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.floor_le ht) hlog))
          (zero_le_one.trans hM₀)

end C0Semigroup

section GearhartPruss

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Laplace-transform resolvent `R(z) x = ∫₀^∞ e^{-z t} T(t) x dt` of a complex `C₀`-semigroup. -/
noncomputable def laplaceResolvent (T : C0Semigroup ℂ H) (z : ℂ) (x : H) : H :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) • T.op t x

/-- **Vector-valued Plancherel `L²` inequality** for `f ∈ L¹(ℝ, H) ∩ L²(ℝ, H)` on an
arbitrary (possibly non-separable) complex Hilbert space `H`, proved via a Gaussian multiplier
and Fatou's lemma without Schwartz-space density. -/
private theorem lintegral_norm_sq_fourier_le {f : ℝ → H}
    (hf1 : Integrable f volume) (hf2 : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume) :
    ∫⁻ w : ℝ, ENNReal.ofReal (‖VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ ℝ) f w‖ ^ 2) ≤ ENNReal.ofReal (∫ t : ℝ, ‖f t‖ ^ 2) := by
  let F : ℝ → H := fun w ↦ VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f w
  have hF_bound : ∀ w : ℝ, ‖F w‖ ≤ ∫ t : ℝ, ‖f t‖ := fun w ↦ by
    dsimp only [F, VectorFourier.fourierIntegral]
    exact (norm_integral_le_integral_norm _).trans_eq (by
      congr 1; ext t; rw [Circle.norm_smul])
  have hF_cont : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf1
  have hF_exp : ∀ w : ℝ, F w =
      ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * w * t) • f t := fun w ↦ by
    dsimp only [F, VectorFourier.fourierIntegral]
    congr 1; ext t
    rw [Circle.smul_def, Real.fourierChar_apply]
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  have hreg : ∀ ε : ℝ, 0 < ε →
      ∫ w : ℝ, Real.exp (-Real.pi * ε * w ^ 2) * ‖F w‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖ ^ 2 := by
    intro ε hε
    let K : ℝ → ℝ := fun u ↦ (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / ε) * u ^ 2)
    have hK_nn : ∀ u : ℝ, 0 ≤ K u := fun u ↦ by dsimp [K]; positivity
    have hK_int : Integrable K volume :=
      (integrable_exp_neg_mul_sq (div_pos Real.pi_pos hε)).const_mul _
    have hK_val : ∫ u : ℝ, K u = 1 := by
      dsimp only [K]
      rw [integral_const_mul, integral_gaussian (Real.pi / ε)]
      have hpi : Real.pi / (Real.pi / ε) = ε := by field_simp [Real.pi_ne_zero, hε.ne']
      rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne']
    have hG_int : Integrable (fun w : ℝ ↦ Real.exp (-(Real.pi * ε) * w ^ 2)) volume :=
      integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hε)
    have hG_fourier : ∀ u : ℝ,
        ∫ w : ℝ, Complex.exp (-(Real.pi * ε) * w ^ 2 - 2 * Real.pi * Complex.I * w * u) =
          (K u : ℂ) := by
      intro u
      have h := congrFun (fourier_gaussian_pi (b := (ε : ℂ)) (by simpa using hε)) u
      rw [Real.fourier_real_eq_integral_exp_smul] at h
      have hsqrt : ((ε : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt ε : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hε.le]; norm_num
      rw [hsqrt] at h
      convert h using 1
      · congr 1; ext w
        simp only [smul_eq_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      · dsimp only [K]; push_cast; rw [one_div]; congr 2; ring
    let Φ : ℝ → ℝ × ℝ → ℂ := fun w p ↦
      Complex.exp (-(Real.pi * ε) * w ^ 2 - 2 * Real.pi * Complex.I * w * (p.2 - p.1)) *
        ⟪f p.1, f p.2⟫_ℂ
    have hΦ_norm : ∀ w p, ‖Φ w p‖ = Real.exp (-(Real.pi * ε) * w ^ 2) * ‖⟪f p.1, f p.2⟫_ℂ‖ := by
      intro w p
      dsimp only [Φ]
      rw [norm_mul, Complex.norm_exp]
      congr 2
      have : (-(Real.pi * ε) * (w : ℂ) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * ((p.2 : ℂ) - (p.1 : ℂ))).re =
          -(Real.pi * ε) * w ^ 2 := by
        simp [Complex.sub_re, Complex.mul_re, sq]
      exact this
    have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod (volume.prod volume)) := by
      refine (hG_int.mul_prod (hf1.norm.mul_prod hf1.norm)).mono' ?_
        (Eventually.of_forall fun p ↦ ?_)
      · exact (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) ↦
          Complex.exp (-(Real.pi * ε) * p.1 ^ 2 -
            2 * Real.pi * Complex.I * p.1 * (p.2.2 - p.2.1))).aestronglyMeasurable.mul
          (continuous_inner.comp_aestronglyMeasurable
            ((hf1.aestronglyMeasurable.comp_fst.comp_snd).prodMk
              (hf1.aestronglyMeasurable.comp_snd.comp_snd)))
      · change ‖Φ p.1 p.2‖ ≤ _
        rw [hΦ_norm]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.exp_pos _).le
    have hinner_w : ∀ w : ℝ,
        (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ⟪F w, F w⟫_ℂ =
          ∫ p : ℝ × ℝ, Φ w p := fun w ↦ by
      let gw : ℝ → H := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * w * t) • f t
      have hgw_int : Integrable gw volume := by
        refine hf1.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
        · exact (by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * w * t)).aestronglyMeasurable.smul
            hf1.aestronglyMeasurable
        · dsimp only [gw]; rw [norm_smul, Complex.norm_exp]
          have : (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (t : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [this, Real.exp_zero, one_mul]
      have h1 : ⟪F w, F w⟫_ℂ = ∫ t : ℝ, ⟪F w, gw t⟫_ℂ := by
        have := ((innerSL ℂ (F w)).integral_comp_comm hgw_int).symm
        simp only [innerSL_apply_apply] at this
        change ⟪F w, ∫ t : ℝ, gw t⟫_ℂ = _ at this
        rwa [← hF_exp w] at this
      have h2 : ∀ t : ℝ, ⟪F w, gw t⟫_ℂ = ∫ s : ℝ, ⟪gw s, gw t⟫_ℂ := fun t ↦ by
        have hconj := ((innerSL ℂ (gw t)).integral_comp_comm hgw_int).symm
        simp only [innerSL_apply_apply] at hconj
        have := congrArg (starRingEnd ℂ) hconj
        rw [inner_conj_symm] at this
        have hF_eq : ∫ s : ℝ, gw s = F w := (hF_exp w).symm
        rw [hF_eq] at this
        rw [this, ← integral_conj]
        congr 1; ext s; exact inner_conj_symm _ _
      have hg_prod_int : Integrable (fun p : ℝ × ℝ ↦ ⟪gw p.1, gw p.2⟫_ℂ) (volume.prod volume) := by
        refine (hf1.norm.mul_prod hf1.norm).mono'
          (continuous_inner.comp_aestronglyMeasurable
            ((hgw_int.aestronglyMeasurable.comp_fst).prodMk
              (hgw_int.aestronglyMeasurable.comp_snd)))
          (Eventually.of_forall fun p ↦ ?_)
        refine (norm_inner_le_norm _ _).trans_eq ?_
        have hgn : ∀ t : ℝ, ‖gw t‖ = ‖f t‖ := fun t ↦ by
          dsimp only [gw]; rw [norm_smul, Complex.norm_exp]
          have : (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (t : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [this, Real.exp_zero, one_mul]
        rw [hgn, hgn]
      have hg_swap_int : Integrable (Function.uncurry fun t s : ℝ ↦ ⟪gw s, gw t⟫_ℂ)
          (volume.prod volume) :=
        Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hg_prod_int
      rw [h1]
      calc (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ∫ t : ℝ, ⟪F w, gw t⟫_ℂ
          = (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ∫ t : ℝ, ∫ s : ℝ, ⟪gw s, gw t⟫_ℂ := by
              congr 1; congr 1; ext t; exact h2 t
        _ = (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ∫ s : ℝ, ∫ t : ℝ, ⟪gw s, gw t⟫_ℂ := by
              rw [integral_integral_swap hg_swap_int]
        _ = (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ∫ p : ℝ × ℝ, ⟪gw p.1, gw p.2⟫_ℂ := by
              congr 1
              exact (integral_prod (fun p : ℝ × ℝ ↦ ⟪gw p.1, gw p.2⟫_ℂ) hg_prod_int).symm
        _ = ∫ p : ℝ × ℝ, (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ⟪gw p.1, gw p.2⟫_ℂ :=
              (integral_const_mul _ _).symm
        _ = ∫ p : ℝ × ℝ, Φ w p := by
              congr 1; ext p
              dsimp only [Φ, gw]
              rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← mul_assoc]
              congr 1
              change (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) *
                  starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * w * p.1)) *
                  Complex.exp (-2 * Real.pi * Complex.I * w * p.2) = _
              rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
              congr 1
              simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
              push_cast; ring
    have hLHS_int : Integrable (fun w : ℝ ↦ Real.exp (-(Real.pi * ε) * w ^ 2) * ‖F w‖ ^ 2) volume :=
      (hG_int.mul_const ((∫ t : ℝ, ‖f t‖) ^ 2)).mono'
        (((Real.continuous_exp.comp (by fun_prop)).mul (hF_cont.norm.pow 2)).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hF_bound w) 2) (Real.exp_pos _).le)
    have hLHS_eq : ∫ w : ℝ, Real.exp (-(Real.pi * ε) * w ^ 2) * ‖F w‖ ^ 2 =
        Complex.re (∫ p : ℝ × ℝ, (K (p.2 - p.1) : ℂ) * ⟪f p.1, f p.2⟫_ℂ) := by
      have h1 : ((∫ w : ℝ, Real.exp (-(Real.pi * ε) * w ^ 2) * ‖F w‖ ^ 2 : ℝ) : ℂ) =
          ∫ w : ℝ, (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ⟪F w, F w⟫_ℂ := by
        rw [show ((∫ w : ℝ, Real.exp (-(Real.pi * ε) * w ^ 2) * ‖F w‖ ^ 2 : ℝ) : ℂ) =
            Complex.ofRealCLM (∫ w : ℝ, Real.exp (-(Real.pi * ε) * w ^ 2) * ‖F w‖ ^ 2) from rfl,
          ← Complex.ofRealCLM.integral_comp_comm hLHS_int]
        congr 1; ext w
        change ((Real.exp (-(Real.pi * ε) * w ^ 2) * ‖F w‖ ^ 2 : ℝ) : ℂ) = _
        rw [inner_self_eq_norm_sq_to_K]
        simp [Complex.ofReal_mul, Complex.ofReal_pow]
      have h2 : ∫ w : ℝ, (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ⟪F w, F w⟫_ℂ =
          ∫ p : ℝ × ℝ, (K (p.2 - p.1) : ℂ) * ⟪f p.1, f p.2⟫_ℂ := by
        calc ∫ w : ℝ, (Real.exp (-(Real.pi * ε) * w ^ 2) : ℂ) * ⟪F w, F w⟫_ℂ
            = ∫ w : ℝ, ∫ p : ℝ × ℝ, Φ w p := by congr 1; ext w; exact hinner_w w
          _ = ∫ p : ℝ × ℝ, ∫ w : ℝ, Φ w p := integral_integral_swap hΦ_int
          _ = ∫ p : ℝ × ℝ, (K (p.2 - p.1) : ℂ) * ⟪f p.1, f p.2⟫_ℂ := by
              congr 1; ext p; dsimp only [Φ]
              rw [integral_mul_const, ← Complex.ofReal_sub, hG_fourier (p.2 - p.1)]
      rw [← h2, ← h1, Complex.ofReal_re]
    have h1_int : Integrable (fun p : ℝ × ℝ ↦ K (p.2 - p.1) * ‖f p.1‖ ^ 2)
        (volume.prod volume) := by
      have hmeas1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (p.2 - p.1) * ‖f p.1‖ ^ 2)
          (volume.prod volume) :=
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ K (p.2 - p.1)).aestronglyMeasurable).mul
          hf2.aestronglyMeasurable.comp_fst
      refine (integrable_prod_iff hmeas1).mpr
        ⟨Eventually.of_forall fun s ↦ by
          dsimp only; exact (hK_int.comp_sub_right s).mul_const _, ?_⟩
      refine hf2.congr (Eventually.of_forall fun s ↦ ?_)
      have hsimp : (fun t : ℝ ↦ ‖K (t - s) * ‖f s‖ ^ 2‖) =
          fun t : ℝ ↦ K (t - s) * ‖f s‖ ^ 2 := by
        ext t; exact Real.norm_of_nonneg (mul_nonneg (hK_nn _) (sq_nonneg _))
      dsimp only
      rw [hsimp, integral_mul_const, integral_sub_right_eq_self K s, hK_val, one_mul]
    have h2_int : Integrable (fun p : ℝ × ℝ ↦ K (p.2 - p.1) * ‖f p.2‖ ^ 2)
        (volume.prod volume) := by
      have hswap : Integrable (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * ‖f p.1‖ ^ 2) (volume.prod volume) :=
        h1_int.congr (Eventually.of_forall fun p ↦ by
          dsimp only [K]; rw [show p.1 - p.2 = -(p.2 - p.1) by ring, neg_sq])
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hswap
    have hRHS_int : Integrable (fun p : ℝ × ℝ ↦
        K (p.2 - p.1) * ((‖f p.1‖ ^ 2 + ‖f p.2‖ ^ 2) / 2)) (volume.prod volume) :=
      ((h1_int.add h2_int).div_const 2).congr (Eventually.of_forall fun p ↦ by
        dsimp only [Pi.add_apply]; ring)
    have hRHS_eq : ∫ p : ℝ × ℝ, K (p.2 - p.1) * ((‖f p.1‖ ^ 2 + ‖f p.2‖ ^ 2) / 2) =
        ∫ t : ℝ, ‖f t‖ ^ 2 := by
      have hsplit : (fun p : ℝ × ℝ ↦ K (p.2 - p.1) * ((‖f p.1‖ ^ 2 + ‖f p.2‖ ^ 2) / 2)) =
          fun p : ℝ × ℝ ↦ (K (p.2 - p.1) * ‖f p.1‖ ^ 2 + K (p.2 - p.1) * ‖f p.2‖ ^ 2) / 2 := by
        ext p; ring
      rw [hsplit, integral_div, show (∫ p : ℝ × ℝ,
          K (p.2 - p.1) * ‖f p.1‖ ^ 2 + K (p.2 - p.1) * ‖f p.2‖ ^ 2) =
          (∫ p : ℝ × ℝ, K (p.2 - p.1) * ‖f p.1‖ ^ 2) +
            (∫ p : ℝ × ℝ, K (p.2 - p.1) * ‖f p.2‖ ^ 2) from integral_add h1_int h2_int]
      have h1v : ∫ p : ℝ × ℝ, K (p.2 - p.1) * ‖f p.1‖ ^ 2 = ∫ s : ℝ, ‖f s‖ ^ 2 := by
        refine (integral_prod (fun p : ℝ × ℝ ↦ K (p.2 - p.1) * ‖f p.1‖ ^ 2) h1_int).trans ?_
        congr 1; ext s; dsimp only
        rw [integral_mul_const, integral_sub_right_eq_self K s, hK_val, one_mul]
      have h2v : ∫ p : ℝ × ℝ, K (p.2 - p.1) * ‖f p.2‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
        refine (integral_prod_symm (fun p : ℝ × ℝ ↦ K (p.2 - p.1) * ‖f p.2‖ ^ 2) h2_int).trans ?_
        congr 1; ext t; dsimp only
        rw [integral_mul_const, integral_sub_left_eq_self K volume t, hK_val, one_mul]
      rw [h1v, h2v]; ring
    have hker_bound : Complex.re (∫ p : ℝ × ℝ, (K (p.2 - p.1) : ℂ) * ⟪f p.1, f p.2⟫_ℂ) ≤
        ∫ p : ℝ × ℝ, K (p.2 - p.1) * ((‖f p.1‖ ^ 2 + ‖f p.2‖ ^ 2) / 2) := by
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hRHS_int
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn _)]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (hK_nn _)
      nlinarith only [sq_nonneg (‖f p.1‖ - ‖f p.2‖)]
    have hneg_eq : -(Real.pi * ε) = -Real.pi * ε := by ring
    simpa only [hneg_eq] using (hLHS_eq.trans_le (hker_bound.trans_eq hRHS_eq))
  -- Fatou's lemma as `ε = (n + 1)⁻¹ → 0`.
  have hliminf : ∀ w : ℝ, ENNReal.ofReal (‖F w‖ ^ 2) ≤
      liminf (fun n : ℕ ↦
        ENNReal.ofReal (Real.exp (-Real.pi * ((n + 1 : ℝ)⁻¹) * w ^ 2) * ‖F w‖ ^ 2)) atTop :=
    fun w ↦ by
      have ht : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (Real.exp (-Real.pi * ((n + 1 : ℝ)⁻¹) * w ^ 2) * ‖F w‖ ^ 2))
          atTop (𝓝 (ENNReal.ofReal (‖F w‖ ^ 2))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hstep : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have harg : Tendsto (fun n : ℕ ↦ -Real.pi * (n + 1 : ℝ)⁻¹ * w ^ 2) atTop (𝓝 0) := by
          simpa only [mul_zero, zero_mul] using (hstep.const_mul (-Real.pi)).mul_const (w ^ 2)
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-Real.pi * (n + 1 : ℝ)⁻¹ * w ^ 2))
            atTop (𝓝 1) := by
          have := (Real.continuous_exp.tendsto 0).comp harg
          simpa only [Function.comp_def, Real.exp_zero] using this
        simpa only [one_mul] using hexp.mul_const (‖F w‖ ^ 2)
      exact ht.liminf_eq.symm.le
  calc ∫⁻ w : ℝ, ENNReal.ofReal (‖F w‖ ^ 2)
      ≤ ∫⁻ w : ℝ, liminf (fun n : ℕ ↦
          ENNReal.ofReal (Real.exp (-Real.pi * ((n + 1 : ℝ)⁻¹) * w ^ 2) * ‖F w‖ ^ 2)) atTop :=
        lintegral_mono hliminf
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ w : ℝ,
          ENNReal.ofReal (Real.exp (-Real.pi * ((n + 1 : ℝ)⁻¹) * w ^ 2) * ‖F w‖ ^ 2)) atTop :=
        lintegral_liminf_le fun n ↦
          ((Real.continuous_exp.comp (by fun_prop)).mul
            (hF_cont.norm.pow 2)).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (∫ t : ℝ, ‖f t‖ ^ 2) := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
        have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        have hint_n : Integrable (fun w : ℝ ↦
            Real.exp (-Real.pi * ((n + 1 : ℝ)⁻¹) * w ^ 2) * ‖F w‖ ^ 2) volume := by
          have hg := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hpos)
          refine (hg.mul_const ((∫ t : ℝ, ‖f t‖) ^ 2)).mono'
            (((Real.continuous_exp.comp (by fun_prop)).mul
              (hF_cont.norm.pow 2)).aestronglyMeasurable)
            (Eventually.of_forall fun w ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              have heq : Real.exp (-(Real.pi * (n + 1 : ℝ)⁻¹) * w ^ 2) =
                  Real.exp (-Real.pi * (n + 1 : ℝ)⁻¹ * w ^ 2) := by congr 1; ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hF_bound w) 2) (Real.exp_pos _).le)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n
          (Eventually.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal (hreg _ hpos)

/-- Elementary weighted AM-GM inequality `a * b ≤ (s * a² + s⁻¹ * b²) / 2` for `s > 0`. -/
private lemma weighted_amgm {s a b : ℝ} (hs : 0 < s) :
    a * b ≤ (s * a ^ 2 + s⁻¹ * b ^ 2) / 2 := by
  have hsq : 0 ≤ (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b) ^ 2 := sq_nonneg _
  have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  have hss' : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by rw [← mul_inv, hss]
  have hc : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne'
  have hexp : (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b) ^ 2 =
      s * a ^ 2 - 2 * (a * b) + s⁻¹ * b ^ 2 := by
    calc (Real.sqrt s * a - (Real.sqrt s)⁻¹ * b) ^ 2
        = (Real.sqrt s * Real.sqrt s) * a ^ 2 -
            2 * ((Real.sqrt s * (Real.sqrt s)⁻¹) * (a * b)) +
            ((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹) * b ^ 2 := by ring
      _ = s * a ^ 2 - 2 * (a * b) + s⁻¹ * b ^ 2 := by rw [hss, hss', hc, one_mul]
  linarith

/-- Step 1 of Gearhart–Prüss: `L²` bound on `w ↦ R (b + 2π i w) x`. -/
private lemma gp_l2_resolvent (T : C0Semigroup ℂ H) {M a : ℝ}
    (hgrowth : T.HasGrowthBound M a) (_ha : 0 < a) (R : ℂ → H →L[ℂ] H)
    (hR_laplace : ∀ z : ℂ, a < z.re → ∀ x : H, R z x = laplaceResolvent T z x) (x : H) :
    let b : ℝ := a + 1
    ∫⁻ w : ℝ, ENNReal.ofReal (‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2) ≤
      ENNReal.ofReal ((M ^ 2 / 2) * ‖x‖ ^ 2) := by
  intro b
  have hb_gt : a < b := by dsimp [b]; linarith
  have hM : 0 < M := hgrowth.1
  have hIoi_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hIoi_exp2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hIoi_exp2_val : ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) = 1 / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
  let g : ℝ → H := (Ioi 0).indicator fun t ↦ (Real.exp (-b * t) : ℂ) • T.op t x
  have hg_meas : AEStronglyMeasurable g volume := by
    have hc : ContinuousOn (fun t : ℝ ↦ (Real.exp (-b * t) : ℂ) • T.op t x) (Ioi 0) :=
      ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (by fun_prop))).continuousOn).smul
        ((T.strong_continuous x).mono Ioi_subset_Ici_self)
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      (hc.aestronglyMeasurable measurableSet_Ioi)
  have hg_norm : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ M * Real.exp (-t) * ‖x‖ := fun t ht ↦ by
    dsimp only [g]
    rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-b * t) * ‖T.op t x‖
        ≤ Real.exp (-b * t) * (‖T.op t‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((T.op t).le_opNorm x) (Real.exp_pos _).le
      _ ≤ Real.exp (-b * t) * (M * Real.exp (a * t) * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hgrowth.2 t ht.le) (norm_nonneg x)) (Real.exp_pos _).le
      _ = M * (Real.exp (-b * t) * Real.exp (a * t)) * ‖x‖ := by ring
      _ = M * Real.exp (-t) * ‖x‖ := by
          rw [← Real.exp_add]; congr 2; dsimp [b]; ring
  have hg_int : Integrable g volume := by
    have hdom : Integrable ((Ioi 0).indicator fun t : ℝ ↦ M * Real.exp (-t) * ‖x‖) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr ((hIoi_exp1.const_mul M).mul_const ‖x‖)
    refine hdom.mono' hg_meas (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]; exact hg_norm t ht
    · simp [g, indicator_of_notMem ht]
  have hg_sq_int : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume := by
    have hdom : Integrable
        ((Ioi 0).indicator fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * t) * ‖x‖ ^ 2) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        ((hIoi_exp2.const_mul (M ^ 2)).mul_const (‖x‖ ^ 2))
    refine hdom.mono' (hg_meas.norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hg_norm t ht) 2
      refine h.trans_eq ?_
      have : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (M * Real.exp (-t) * ‖x‖) ^ 2 = M ^ 2 * Real.exp (-t) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = M ^ 2 * Real.exp (-2 * t) * ‖x‖ ^ 2 := by rw [this]
    · simp [g, indicator_of_notMem ht]
  have hFg_eq : ∀ w : ℝ,
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g w =
        R (b + 2 * Real.pi * Complex.I * w) x := fun w ↦ by
    rw [hR_laplace _ (by simp [hb_gt]) x, laplaceResolvent]
    rw [VectorFourier.fourierIntegral]
    have heq : (fun t : ℝ ↦ Real.fourierChar (-(innerₗ ℝ t w)) • g t) =
        (Ioi (0 : ℝ)).indicator fun t : ℝ ↦
          Complex.exp (-(b + 2 * Real.pi * Complex.I * w) * t) • T.op t x := by
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [g, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply,
          innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, smul_smul, Complex.ofReal_exp,
          ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp [g, indicator_of_notMem ht]
    rw [heq, integral_indicator measurableSet_Ioi]
  have hpl := lintegral_norm_sq_fourier_le hg_int hg_sq_int
  have hg_sq_le : ∫ t : ℝ, ‖g t‖ ^ 2 ≤ (M ^ 2 / 2) * ‖x‖ ^ 2 := by
    have hdom : Integrable
        ((Ioi 0).indicator fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * t) * ‖x‖ ^ 2) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        ((hIoi_exp2.const_mul (M ^ 2)).mul_const (‖x‖ ^ 2))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hdom
      (Eventually.of_forall fun t ↦ ?_)).trans_eq ?_
    · by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht]
        have h := pow_le_pow_left₀ (norm_nonneg _) (hg_norm t ht) 2
        refine h.trans_eq ?_
        have : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (M * Real.exp (-t) * ‖x‖) ^ 2 = M ^ 2 * Real.exp (-t) ^ 2 * ‖x‖ ^ 2 := by ring
          _ = M ^ 2 * Real.exp (-2 * t) * ‖x‖ ^ 2 := by rw [this]
      · simp [g, indicator_of_notMem ht]
    · rw [integral_indicator measurableSet_Ioi, integral_mul_const, integral_const_mul,
        hIoi_exp2_val]
      ring
  refine (le_trans ?_ (hpl.trans (ENNReal.ofReal_le_ofReal hg_sq_le)))
  refine lintegral_mono fun w ↦ ?_
  rw [hFg_eq w]

/-- Step 2 of Gearhart–Prüss: `L²` bound on `w ↦ (R (b + 2π i w)).adjoint y`
by duality, Fubini, Plancherel on compactly supported continuous truncations, and MCT. -/
private lemma gp_l2_adjoint_resolvent (T : C0Semigroup ℂ H) {M a K : ℝ}
    (hgrowth : T.HasGrowthBound M a) (ha : 0 < a) (hK : 0 < K) (R : ℂ → H →L[ℂ] H)
    (hR_laplace : ∀ z : ℂ, a < z.re → ∀ x : H, R z x = laplaceResolvent T z x)
    (hR_bound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hR_cont : ContinuousOn R {z : ℂ | 0 ≤ z.re}) (y : H) :
    let b : ℝ := a + 1
    ∫⁻ w : ℝ, ENNReal.ofReal (‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) ≤
      ENNReal.ofReal ((M ^ 2 / 2) * ‖y‖ ^ 2) := by
  intro b
  have hb_gt : a < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := lt_trans ha hb_gt
  have hM : 0 < M := hgrowth.1
  have hIoi_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hIoi_exp2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hIoi_exp2_val : ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) = 1 / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
  have hcont_adj : Continuous fun w : ℝ ↦ (R (b + 2 * Real.pi * Complex.I * w)).adjoint y := by
    have hRc : Continuous fun w : ℝ ↦ R (b + 2 * Real.pi * Complex.I * w) :=
      hR_cont.comp_continuous (by fun_prop) fun w ↦ by simp [hb_pos.le]
    have hRac : Continuous fun w : ℝ ↦ (R (b + 2 * Real.pi * Complex.I * w)).adjoint :=
      ContinuousLinearMap.adjoint.continuous.comp hRc
    exact hRac.clm_apply continuous_const
  have hfin : ∀ r : ℕ,
      ∫ w in Icc (-(r : ℝ)) (r : ℝ),
        ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2 ≤ (M ^ 2 / 2) * ‖y‖ ^ 2 := by
    intro r
    let u : ℝ → H := (Icc (-(r : ℝ)) (r : ℝ)).indicator fun w ↦
      (R (b + 2 * Real.pi * Complex.I * w)).adjoint y
    let I_r : ℝ := ∫ w in Icc (-(r : ℝ)) (r : ℝ),
      ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2
    have hIr_nn : 0 ≤ I_r := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hu_norm : ∀ w : ℝ, ‖u w‖ ≤ K * ‖y‖ := fun w ↦ by
      by_cases hw : w ∈ Icc (-(r : ℝ)) (r : ℝ)
      · dsimp only [u]; rw [indicator_of_mem hw]
        exact ((R _).adjoint.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right
            (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hR_bound _ (by simp [hb_pos.le]))
            (norm_nonneg y))
      · simp only [u, indicator_of_notMem hw, norm_zero]; positivity
    have hu_int : Integrable u volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (hcont_adj.continuousOn.integrableOn_Icc)
    have hu_sq_int : Integrable (fun w : ℝ ↦ ‖u w‖ ^ 2) volume := by
      have h : (fun w : ℝ ↦ ‖u w‖ ^ 2) =
          (Icc (-(r : ℝ)) (r : ℝ)).indicator fun w ↦
            ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2 := by
        ext w
        by_cases hw : w ∈ Icc (-(r : ℝ)) (r : ℝ)
        · simp [u, indicator_of_mem hw]
        · simp [u, indicator_of_notMem hw]
      rw [h, integrable_indicator_iff measurableSet_Icc]
      exact ((hcont_adj.norm.pow 2).continuousOn.integrableOn_Icc)
    have hu_sq_eq : ∫ w : ℝ, ‖u w‖ ^ 2 = I_r := by
      have h : (fun w : ℝ ↦ ‖u w‖ ^ 2) =
          (Icc (-(r : ℝ)) (r : ℝ)).indicator fun w ↦
            ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2 := by
        ext w
        by_cases hw : w ∈ Icc (-(r : ℝ)) (r : ℝ)
        · simp [u, indicator_of_mem hw]
        · simp [u, indicator_of_notMem hw]
      rw [h, integral_indicator measurableSet_Icc]
    let Fu : ℝ → H := fun t ↦
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) u t
    have hFu_cont : Continuous Fu :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hu_int
    have hFu_exp : ∀ t : ℝ, Fu t =
        ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * w * t) • u w := fun t ↦ by
      dsimp only [Fu, VectorFourier.fourierIntegral]
      congr 1; ext w
      rw [Circle.smul_def, Real.fourierChar_apply]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    let Ψ : ℝ → ℝ → ℂ := fun w t ↦
      Complex.exp (-(b + 2 * Real.pi * Complex.I * w) * t) * ⟪y, T.op t (u w)⟫_ℂ
    have hΨ_int : Integrable (Function.uncurry Ψ) (volume.prod (volume.restrict (Ioi 0))) := by
      have hdom_w : Integrable ((Icc (-(r : ℝ)) (r : ℝ)).indicator fun _ : ℝ ↦ K * ‖y‖) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
      have hdom_t : Integrable (fun t : ℝ ↦ M * Real.exp (-t) * ‖y‖) (volume.restrict (Ioi 0)) :=
        (hIoi_exp1.const_mul M).mul_const ‖y‖
      have hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ T.op p.2 (u p.1))
          (Icc (-(r : ℝ)) (r : ℝ) ×ˢ Ioi 0) := by
        intro p hp
        have hc1 : ContinuousOn (fun t : ℝ ↦ T.op t (u p.1)) (Ioi 0) :=
          (T.strong_continuous (u p.1)).mono Ioi_subset_Ici_self
        have hball_t : ∀ q : ℝ × ℝ, q.2 ∈ Ioi 0 → q.2 ≤ p.2 + 1 →
            ‖T.op q.2 (u q.1 - u p.1)‖ ≤ M * Real.exp (a * (p.2 + 1)) * ‖u q.1 - u p.1‖ :=
          fun q hq0 hq1 ↦
            ((T.op q.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              ((hgrowth.2 q.2 hq0.le).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq1 ha.le)) hM.le))
              (norm_nonneg _))
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        intro ε hε
        have ht1 : ∀ᶠ t in 𝓝[Ioi 0] p.2, ‖T.op t (u p.1) - T.op p.2 (u p.1)‖ < ε / 2 := by
          have := (Metric.tendsto_nhds.mp (hc1 p.2 hp.2)) (ε / 2) (by linarith)
          exact this.mono fun t ht ↦ by simpa only [dist_eq_norm] using ht
        have ht2 : ∀ᶠ t in 𝓝[Ioi 0] p.2, t ≤ p.2 + 1 :=
          nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))
        let B : ℝ := M * Real.exp (a * (p.2 + 1)) + 1
        have hB : 0 < B := by positivity
        have hw1 : ∀ᶠ w in 𝓝[Icc (-(r : ℝ)) (r : ℝ)] p.1, ‖u w - u p.1‖ < ε / (2 * B) := by
          have hc_u : ContinuousWithinAt u (Icc (-(r : ℝ)) (r : ℝ)) p.1 :=
            (hcont_adj.continuousOn.congr fun w hw ↦ indicator_of_mem hw _) p.1 hp.1
          have := (Metric.tendsto_nhds.mp hc_u) (ε / (2 * B)) (by positivity)
          exact this.mono fun w hw ↦ by simpa only [dist_eq_norm] using hw
        have hprod_ev : ∀ᶠ q in 𝓝[Icc (-(r : ℝ)) (r : ℝ) ×ˢ Ioi 0] p,
            ‖u q.1 - u p.1‖ < ε / (2 * B) ∧
            q.2 ∈ Ioi 0 ∧ ‖T.op q.2 (u p.1) - T.op p.2 (u p.1)‖ < ε / 2 ∧ q.2 ≤ p.2 + 1 := by
          rw [nhdsWithin_prod_eq]
          exact hw1.prod_mk (Filter.Eventually.and self_mem_nhdsWithin (ht1.and ht2))
        refine hprod_ev.mono fun q hq ↦ ?_
        rw [dist_eq_norm]
        have hsplit : T.op q.2 (u q.1) - T.op p.2 (u p.1) =
            T.op q.2 (u q.1 - u p.1) + (T.op q.2 (u p.1) - T.op p.2 (u p.1)) := by
          rw [map_sub]; abel
        rw [hsplit]
        exact lt_of_le_of_lt (norm_add_le _ _) (by
          have h1 := hball_t q hq.2.1 hq.2.2.2
          have h2 : M * Real.exp (a * (p.2 + 1)) * ‖u q.1 - u p.1‖ < ε / 2 := by
            calc M * Real.exp (a * (p.2 + 1)) * ‖u q.1 - u p.1‖
                ≤ B * ‖u q.1 - u p.1‖ := by
                  gcongr; dsimp [B]; linarith
              _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hq.1 hB
              _ = ε / 2 := by field_simp [hB.ne']
          linarith [h1, h2, hq.2.2.1])
      have hΨ_meas : AEStronglyMeasurable (Function.uncurry Ψ)
          (volume.prod (volume.restrict (Ioi 0))) := by
        have hΨ_cont_on : ContinuousOn (Function.uncurry Ψ)
            (Icc (-(r : ℝ)) (r : ℝ) ×ˢ Ioi 0) :=
          ((Complex.continuous_exp.comp (by fun_prop)).continuousOn).mul
            (continuous_inner.comp_continuousOn (continuousOn_const.prodMk hT_cont))
        have hS : MeasurableSet (Icc (-(r : ℝ)) (r : ℝ) ×ˢ Ioi (0 : ℝ)) :=
          measurableSet_Icc.prod measurableSet_Ioi
        have hmem_t : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi 0))), p.2 ∈ Ioi (0 : ℝ) :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).mpr
            (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi)
        have hmeas_ind : AEStronglyMeasurable
            ((Icc (-(r : ℝ)) (r : ℝ) ×ˢ Ioi 0).indicator (Function.uncurry Ψ))
            (volume.prod (volume.restrict (Ioi 0))) :=
          ((aestronglyMeasurable_indicator_iff hS).mpr
            (hΨ_cont_on.aestronglyMeasurable hS)).mono_measure
            (by
              rw [show (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) =
                ((volume : Measure ℝ).restrict (univ : Set ℝ)).prod
                  ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) by
                  rw [Measure.restrict_univ], Measure.prod_restrict])
        refine hmeas_ind.congr ?_
        filter_upwards [hmem_t] with p hp
        by_cases hw : p.1 ∈ Icc (-(r : ℝ)) (r : ℝ)
        · exact indicator_of_mem (show p ∈ Icc (-(r : ℝ)) (r : ℝ) ×ˢ Ioi 0 from ⟨hw, hp⟩) _
        · rw [indicator_of_notMem (fun h ↦ hw h.1)]
          simp [Function.uncurry, Ψ, u, indicator_of_notMem hw]
      refine (hdom_w.mul_prod hdom_t).mono' hΨ_meas ?_
      have hmem_t : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi 0))), p.2 ∈ Ioi (0 : ℝ) :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).mpr
          (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hmem_t] with p hp
      dsimp only [Function.uncurry, Ψ]
      by_cases hw : p.1 ∈ Icc (-(r : ℝ)) (r : ℝ)
      · rw [indicator_of_mem hw, norm_mul, Complex.norm_exp]
        have hre : (-(b + 2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)).re =
            -b * p.2 := by simp [Complex.mul_re]
        rw [hre]
        calc Real.exp (-b * p.2) * ‖⟪y, T.op p.2 (u p.1)⟫_ℂ‖
            ≤ Real.exp (-b * p.2) * (‖y‖ * ‖T.op p.2 (u p.1)‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.exp_pos _).le
          _ ≤ Real.exp (-b * p.2) * (‖y‖ * (M * Real.exp (a * p.2) * ‖u p.1‖)) := by
              gcongr
              exact ((T.op p.2).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hgrowth.2 p.2 hp.le) (norm_nonneg _))
          _ ≤ Real.exp (-b * p.2) * (‖y‖ * (M * Real.exp (a * p.2) * (K * ‖y‖))) := by
              gcongr; exact hu_norm p.1
          _ = (K * ‖y‖) * (M * (Real.exp (-b * p.2) * Real.exp (a * p.2)) * ‖y‖) := by ring
          _ = (K * ‖y‖) * (M * Real.exp (-p.2) * ‖y‖) := by
              rw [← Real.exp_add]; congr 3; dsimp [b]; ring
      · simp [u, indicator_of_notMem hw]
    have hIr_eq : (I_r : ℂ) =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-b * t) : ℂ) * ⟪y, T.op t (Fu t)⟫_ℂ := by
      have h1 : (I_r : ℂ) = ∫ w : ℝ, ⟪y, R (b + 2 * Real.pi * Complex.I * w) (u w)⟫_ℂ := by
        have hrew : (fun w : ℝ ↦ ⟪y, R (b + 2 * Real.pi * Complex.I * w) (u w)⟫_ℂ) =
            (Icc (-(r : ℝ)) (r : ℝ)).indicator fun w ↦
              ((‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2 : ℝ) : ℂ) := by
          ext w
          by_cases hw : w ∈ Icc (-(r : ℝ)) (r : ℝ)
          · simp only [u, indicator_of_mem hw]
            rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
            norm_cast
          · simp [u, indicator_of_notMem hw]
        rw [hrew, integral_indicator measurableSet_Icc]
        have hci : IntegrableOn (fun w : ℝ ↦
            ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) (Icc (-(r : ℝ)) r) volume :=
          ((hcont_adj.norm.pow 2).continuousOn.integrableOn_Icc)
        rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hci]
        rfl
      have h2 : ∀ w : ℝ, ⟪y, R (b + 2 * Real.pi * Complex.I * w) (u w)⟫_ℂ =
          ∫ t in Ioi (0 : ℝ), Ψ w t := fun w ↦ by
        rw [hR_laplace _ (by simp [hb_gt]) (u w), laplaceResolvent]
        have hint_t : IntegrableOn (fun t : ℝ ↦
            Complex.exp (-(b + 2 * Real.pi * Complex.I * w) * t) • T.op t (u w))
            (Ioi 0) volume := by
          have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-t) * ‖u w‖) (Ioi 0) volume :=
            (hIoi_exp1.const_mul M).mul_const ‖u w‖
          refine hdom.mono' (((Complex.continuous_exp.comp (by fun_prop)).continuousOn.smul
            ((T.strong_continuous (u w)).mono Ioi_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioi) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_smul, Complex.norm_exp]
          have hre : (-(b + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * (t : ℂ)).re =
              -b * t := by simp [Complex.mul_re]
          rw [hre]
          calc Real.exp (-b * t) * ‖T.op t (u w)‖
              ≤ Real.exp (-b * t) * (M * Real.exp (a * t) * ‖u w‖) :=
                mul_le_mul_of_nonneg_left (((T.op t).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hgrowth.2 t ht.le) (norm_nonneg _)))
                  (Real.exp_pos _).le
            _ = M * (Real.exp (-b * t) * Real.exp (a * t)) * ‖u w‖ := by ring
            _ = M * Real.exp (-t) * ‖u w‖ := by rw [← Real.exp_add]; congr 2; dsimp [b]; ring
        have hc := ((innerSL ℂ y).integral_comp_comm hint_t).symm
        simp only [innerSL_apply_apply] at hc
        rw [hc]; congr 1; ext t; dsimp only [Ψ]; rw [inner_smul_right]
      have h3 : ∀ t : ℝ, ∫ w : ℝ, Ψ w t =
          (Real.exp (-b * t) : ℂ) * ⟪y, T.op t (Fu t)⟫_ℂ := fun t ↦ by
        have hint_w : Integrable (fun w : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * w * t) • u w) volume := by
          refine hu_int.norm.mono'
            ((by fun_prop : Continuous fun w : ℝ ↦
              Complex.exp (-2 * Real.pi * Complex.I * w * t)).aestronglyMeasurable.smul
              hu_int.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
          rw [norm_smul, Complex.norm_exp]
          have : (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (t : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [this, Real.exp_zero, one_mul]
        have hc := (((innerSL ℂ y).comp (T.op t)).integral_comp_comm hint_w).symm
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hc
        rw [hFu_exp t, hc, ← integral_const_mul]
        congr 1; ext w; dsimp only [Ψ]
        rw [map_smul, inner_smul_right, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      calc (I_r : ℂ) = ∫ w : ℝ, ∫ t in Ioi (0 : ℝ), Ψ w t := by
            rw [h1]; congr 1; ext w; exact h2 w
        _ = ∫ t in Ioi (0 : ℝ), ∫ w : ℝ, Ψ w t := integral_integral_swap hΨ_int
        _ = ∫ t in Ioi (0 : ℝ), (Real.exp (-b * t) : ℂ) * ⟪y, T.op t (Fu t)⟫_ℂ := by
            congr 1; ext t; exact h3 t
    -- Cauchy–Schwarz on `[0, ∞)` + Plancherel inequality on `u`.
    have hFu_sq_int : Integrable (fun t : ℝ ↦ ‖Fu t‖ ^ 2) volume :=
      ⟨(hFu_cont.norm.pow 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
          ((lintegral_norm_sq_fourier_le hu_int hu_sq_int).trans_lt ENNReal.ofReal_lt_top)⟩
    have hFu_sq_le : ∫ t in Ioi (0 : ℝ), ‖Fu t‖ ^ 2 ≤ I_r := by
      have h1 : ∫ t in Ioi (0 : ℝ), ‖Fu t‖ ^ 2 ≤ ∫ t : ℝ, ‖Fu t‖ ^ 2 :=
        setIntegral_le_integral hFu_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hpl := lintegral_norm_sq_fourier_le hu_int hu_sq_int
      have hlhs : ∫⁻ t : ℝ, ENNReal.ofReal (‖Fu t‖ ^ 2) =
          ENNReal.ofReal (∫ t : ℝ, ‖Fu t‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hFu_sq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      rw [hlhs, hu_sq_eq] at hpl
      exact h1.trans ((ENNReal.ofReal_le_ofReal_iff hIr_nn).mp hpl)
    have hcs : I_r ≤ (M / Real.sqrt 2) * ‖y‖ * Real.sqrt I_r := by
      have hbound_int : I_r ≤
          ∫ t in Ioi (0 : ℝ), (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖ := by
        have hnorm := congrArg norm hIr_eq
        rw [Complex.norm_real, Real.norm_of_nonneg hIr_nn] at hnorm
        rw [hnorm]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_cs : IntegrableOn
            (fun t : ℝ ↦ (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖) (Ioi 0) volume := by
          have h1 : IntegrableOn (fun t : ℝ ↦ (M * Real.exp (-t) * ‖y‖) ^ 2) (Ioi 0) volume := by
            have hbase : IntegrableOn (fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * t) * ‖y‖ ^ 2)
                (Ioi 0) volume := (hIoi_exp2.const_mul (M ^ 2)).mul_const (‖y‖ ^ 2)
            refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
            have : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            calc M ^ 2 * Real.exp (-2 * t) * ‖y‖ ^ 2 = M ^ 2 * Real.exp (-t) ^ 2 * ‖y‖ ^ 2 := by
                  rw [this]
              _ = (M * Real.exp (-t) * ‖y‖) ^ 2 := by ring
          have h2 : IntegrableOn (fun t : ℝ ↦ ‖Fu t‖ ^ 2) (Ioi 0) volume :=
            hFu_sq_int.integrableOn
          refine ((h1.add h2).div_const 2).mono'
            (((by fun_prop : Continuous fun t : ℝ ↦ M * Real.exp (-t) * ‖y‖).mul
              hFu_cont.norm).aestronglyMeasurable.restrict)
            (Eventually.of_forall fun t ↦ by
              change ‖(M * Real.exp (-t) * ‖y‖) * ‖Fu t‖‖ ≤
                ((M * Real.exp (-t) * ‖y‖) ^ 2 + ‖Fu t‖ ^ 2) / 2
              rw [Real.norm_of_nonneg (by positivity)]
              nlinarith only [sq_nonneg (M * Real.exp (-t) * ‖y‖ - ‖Fu t‖)])
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_cs ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-b * t) * ‖⟪y, T.op t (Fu t)⟫_ℂ‖
            ≤ Real.exp (-b * t) * (‖y‖ * (M * Real.exp (a * t) * ‖Fu t‖)) := by
              gcongr
              exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                (((T.op t).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hgrowth.2 t ht.le) (norm_nonneg _)))
                (norm_nonneg _))
          _ = (M * (Real.exp (-b * t) * Real.exp (a * t)) * ‖y‖) * ‖Fu t‖ := by ring
          _ = (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖ := by
              rw [← Real.exp_add]; congr 3; dsimp [b]; ring
      -- Elementary AM-GM Cauchy–Schwarz: `∫ f g ≤ √(∫ f²) √(∫ g²)`.
      have hA_val : ∫ t in Ioi (0 : ℝ), (M * Real.exp (-t) * ‖y‖) ^ 2 =
          (M ^ 2 / 2) * ‖y‖ ^ 2 := by
        have : EqOn (fun t : ℝ ↦ (M * Real.exp (-t) * ‖y‖) ^ 2)
            (fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * t) * ‖y‖ ^ 2) (Ioi 0) := fun t _ ↦ by
          have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc (M * Real.exp (-t) * ‖y‖) ^ 2 = M ^ 2 * Real.exp (-t) ^ 2 * ‖y‖ ^ 2 := by ring
            _ = M ^ 2 * Real.exp (-2 * t) * ‖y‖ ^ 2 := by rw [he]
        rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, integral_const_mul,
          hIoi_exp2_val]
        ring
      have hcs_elem : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
          (∀ s : ℝ, 0 < s →
            ∫ t in Ioi (0 : ℝ), (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖ ≤ (s * A + s⁻¹ * B) / 2) →
          ∫ t in Ioi (0 : ℝ), (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖ ≤
            Real.sqrt A * Real.sqrt B := by
        intro A B hA hB hle
        set J : ℝ := ∫ t in Ioi (0 : ℝ), (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖
        by_cases hA0 : A = 0
        · subst hA0
          rw [Real.sqrt_zero, zero_mul]
          by_contra hgt; push Not at hgt
          have hs : 0 < (B + 1) / J := by positivity
          have h := hle _ hs
          simp only [mul_zero, zero_add, inv_div] at h
          have h1 : J * (2 * (B + 1)) ≤ B * J := by
            have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (B + 1) by linarith)
            calc J * (2 * (B + 1))
                ≤ (J / (B + 1) * B / 2) * (2 * (B + 1)) := hmul
              _ = B * J := by field_simp [(by linarith : B + 1 ≠ 0)]
          nlinarith only [h1, hgt, hB]
        · by_cases hB0 : B = 0
          · subst hB0
            rw [Real.sqrt_zero, mul_zero]
            by_contra hgt; push Not at hgt
            have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            have hs : 0 < J / A := div_pos hgt hAp
            have h := hle _ hs
            simp only [mul_zero, add_zero] at h
            have hc : J / A * A = J := div_mul_cancel₀ _ hA0
            linarith
          · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
            have hs : 0 < Real.sqrt B / Real.sqrt A := by positivity
            have h := hle _ hs
            refine h.trans_eq ?_
            have hAs : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
            have hBs : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
            field_simp [(Real.sqrt_pos.mpr hAp).ne', (Real.sqrt_pos.mpr hBp).ne']
            nlinarith only [hAs, hBs]
      have hsqrt_le := hcs_elem ((M ^ 2 / 2) * ‖y‖ ^ 2) I_r (by positivity) hIr_nn
        fun s hs ↦ by
          have h1 : IntegrableOn (fun t : ℝ ↦ (M * Real.exp (-t) * ‖y‖) ^ 2) (Ioi 0) volume := by
            have hbase : IntegrableOn (fun t : ℝ ↦ M ^ 2 * Real.exp (-2 * t) * ‖y‖ ^ 2)
                (Ioi 0) volume := (hIoi_exp2.const_mul (M ^ 2)).mul_const (‖y‖ ^ 2)
            refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
            have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            calc M ^ 2 * Real.exp (-2 * t) * ‖y‖ ^ 2 = M ^ 2 * Real.exp (-t) ^ 2 * ‖y‖ ^ 2 := by
                  rw [he]
              _ = (M * Real.exp (-t) * ‖y‖) ^ 2 := by ring
          have h2 : IntegrableOn (fun t : ℝ ↦ ‖Fu t‖ ^ 2) (Ioi 0) volume :=
            hFu_sq_int.integrableOn
          have hdom := ((h1.const_mul s).add (h2.const_mul s⁻¹)).div_const 2
          have hm : ∫ t in Ioi (0 : ℝ), (M * Real.exp (-t) * ‖y‖) * ‖Fu t‖ ≤
              ∫ t in Ioi (0 : ℝ),
                (s * (M * Real.exp (-t) * ‖y‖) ^ 2 + s⁻¹ * ‖Fu t‖ ^ 2) / 2 :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hdom
              (Eventually.of_forall fun _ ↦ weighted_amgm hs)
          refine hm.trans ?_
          have hadd := integral_add (h1.const_mul s) (h2.const_mul s⁻¹)
          rw [integral_div]
          rw [show (∫ t in Ioi (0 : ℝ),
              s * (M * Real.exp (-t) * ‖y‖) ^ 2 + s⁻¹ * ‖Fu t‖ ^ 2) =
              (∫ t in Ioi (0 : ℝ), s * (M * Real.exp (-t) * ‖y‖) ^ 2) +
              (∫ t in Ioi (0 : ℝ), s⁻¹ * ‖Fu t‖ ^ 2) from hadd]
          rw [integral_const_mul, integral_const_mul, hA_val]
          have := mul_le_mul_of_nonneg_left hFu_sq_le (inv_pos.mpr hs).le
          linarith
      refine hbound_int.trans (hsqrt_le.trans_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg y),
        Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le]
    -- Cancel `√I_r`.
    change I_r ≤ (M ^ 2 / 2) * ‖y‖ ^ 2
    have hsq_eq : Real.sqrt I_r * Real.sqrt I_r = I_r := Real.mul_self_sqrt hIr_nn
    by_cases h0 : Real.sqrt I_r = 0
    · rw [← hsq_eq, h0, zero_mul]; positivity
    · have hp : 0 < Real.sqrt I_r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have h1 : Real.sqrt I_r ≤ (M / Real.sqrt 2) * ‖y‖ := by nlinarith only [hcs, hsq_eq, hp]
      calc I_r = Real.sqrt I_r ^ 2 := (Real.sq_sqrt hIr_nn).symm
        _ ≤ ((M / Real.sqrt 2) * ‖y‖) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        _ = (M ^ 2 / 2) * ‖y‖ ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  -- Monotone convergence as `r : ℕ → ∞`.
  have hsup : ∀ w : ℝ,
      ENNReal.ofReal (‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) =
        ⨆ r : ℕ, (Icc (-(r : ℝ)) (r : ℝ)).indicator
          (fun w ↦ ENNReal.ofReal (‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2)) w := by
    intro w
    apply le_antisymm
    · obtain ⟨r, hr⟩ := exists_nat_ge |w|
      have hw : w ∈ Icc (-(r : ℝ)) (r : ℝ) := abs_le.mp hr
      exact le_iSup_of_le r (by rw [indicator_of_mem hw])
    · exact iSup_le fun r ↦ by
        by_cases hw : w ∈ Icc (-(r : ℝ)) (r : ℝ)
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw]; exact bot_le
  rw [show (fun w : ℝ ↦
      ENNReal.ofReal (‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2)) =
      fun w : ℝ ↦ ⨆ r : ℕ, (Icc (-(r : ℝ)) (r : ℝ)).indicator
        (fun w ↦ ENNReal.ofReal (‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2)) w
      from funext hsup]
  rw [lintegral_iSup]
  · refine iSup_le fun r ↦ ?_
    rw [lintegral_indicator measurableSet_Icc]
    have hci : IntegrableOn (fun w : ℝ ↦
        ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) (Icc (-(r : ℝ)) r) volume :=
      (hcont_adj.norm.pow 2).continuousOn.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hci (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfin r)
  · intro r
    exact ((hcont_adj.norm.pow 2).measurable.ennreal_ofReal).indicator measurableSet_Icc
  · intro r₁ r₂ hr w
    have hsub : Icc (-(r₁ : ℝ)) (r₁ : ℝ) ⊆ Icc (-(r₂ : ℝ)) (r₂ : ℝ) := fun s hs ↦
      ⟨by linarith [hs.1, Nat.cast_le (α := ℝ).mpr hr],
        by linarith [hs.2, Nat.cast_le (α := ℝ).mpr hr]⟩
    exact Set.indicator_le_indicator_of_subset hsub (fun _ ↦ bot_le) w

/-- Step 3 of Gearhart–Prüss: `L¹` bound on `‖R(b+2πiw) x‖ * ‖R(b+2πiw)† y‖`. -/
private lemma gp_l1_prod (T : C0Semigroup ℂ H) {M a K : ℝ}
    (hgrowth : T.HasGrowthBound M a) (ha : 0 < a) (hK : 0 < K) (R : ℂ → H →L[ℂ] H)
    (hR_laplace : ∀ z : ℂ, a < z.re → ∀ x : H, R z x = laplaceResolvent T z x)
    (hR_bound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hR_cont : ContinuousOn R {z : ℂ | 0 ≤ z.re}) (x y : H) :
    let b : ℝ := a + 1
    Integrable (fun w : ℝ ↦
      ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
        ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) volume ∧
    ∫ w : ℝ, ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
      ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ≤ (M ^ 2 / 2) * ‖x‖ * ‖y‖ := by
  intro b
  have hb_gt : a < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := lt_trans ha hb_gt
  have hM : 0 < M := hgrowth.1
  have hL2_R : ∀ u : H,
      ∫⁻ w : ℝ, ENNReal.ofReal (‖R (b + 2 * Real.pi * Complex.I * w) u‖ ^ 2) ≤
        ENNReal.ofReal ((M ^ 2 / 2) * ‖u‖ ^ 2) :=
    gp_l2_resolvent T hgrowth ha R hR_laplace
  have hL2_Radj : ∀ v : H,
      ∫⁻ w : ℝ, ENNReal.ofReal (‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint v‖ ^ 2) ≤
        ENNReal.ofReal ((M ^ 2 / 2) * ‖v‖ ^ 2) :=
    gp_l2_adjoint_resolvent T hgrowth ha hK R hR_laplace hR_bound hR_cont
  have hcont_x : Continuous fun w : ℝ ↦ ‖R (b + 2 * Real.pi * Complex.I * w) x‖ :=
    ((hR_cont.comp_continuous (by fun_prop) fun w ↦ by simp [hb_pos.le]).clm_apply
      continuous_const).norm
  have hcont_y : Continuous fun w : ℝ ↦ ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ :=
    ((ContinuousLinearMap.adjoint.continuous.comp
      (hR_cont.comp_continuous (by fun_prop) fun w ↦ by simp [hb_pos.le])).clm_apply
      continuous_const).norm
  have hx_int : Integrable (fun w : ℝ ↦ ‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2) volume :=
    ⟨(hcont_x.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
        ((hL2_R x).trans_lt ENNReal.ofReal_lt_top)⟩
  have hy_int : Integrable (fun w : ℝ ↦
      ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) volume :=
    ⟨(hcont_y.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
        ((hL2_Radj y).trans_lt ENNReal.ofReal_lt_top)⟩
  have hprod_int : Integrable (fun w : ℝ ↦
      ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
        ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) volume :=
    ((hx_int.add hy_int).div_const 2).mono' (hcont_x.mul hcont_y).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        change ‖‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
          ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖‖ ≤
          (‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2 +
            ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) / 2
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith only [sq_nonneg (‖R (b + 2 * Real.pi * Complex.I * w) x‖ -
          ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖)])
  have hx_le : ∫ w : ℝ, ‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2 ≤
      (M ^ 2 / 2) * ‖x‖ ^ 2 := by
    have h := hL2_R x
    rw [← ofReal_integral_eq_lintegral_ofReal hx_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hy_le : ∫ w : ℝ, ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2 ≤
      (M ^ 2 / 2) * ‖y‖ ^ 2 := by
    have h := hL2_Radj y
    rw [← ofReal_integral_eq_lintegral_ofReal hy_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  refine ⟨hprod_int, ?_⟩
  by_cases hx0 : ‖x‖ = 0
  · have : x = 0 := norm_eq_zero.mp hx0; simp [this]
  · by_cases hy0 : ‖y‖ = 0
    · have : y = 0 := norm_eq_zero.mp hy0; simp [this]
    · have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hyp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      let s : ℝ := ‖y‖ / ‖x‖
      have hdom := ((hx_int.const_mul s).add (hy_int.const_mul s⁻¹)).div_const 2
      have hm : ∫ w : ℝ, ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
            ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ≤
          ∫ w : ℝ, (s * ‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2 +
            s⁻¹ * ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) / 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hdom
          (Eventually.of_forall fun _ ↦ weighted_amgm (div_pos hyp hxp))
      refine hm.trans ?_
      have hadd := integral_add (hx_int.const_mul s) (hy_int.const_mul s⁻¹)
      rw [integral_div]
      rw [show (∫ w : ℝ, s * ‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2 +
          s⁻¹ * ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) =
          (∫ w : ℝ, s * ‖R (b + 2 * Real.pi * Complex.I * w) x‖ ^ 2) +
          (∫ w : ℝ, s⁻¹ * ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ^ 2) from hadd]
      rw [integral_const_mul, integral_const_mul]
      have hs_nn : 0 ≤ s := by positivity
      have h1 := mul_le_mul_of_nonneg_left hx_le hs_nn
      have h2 := mul_le_mul_of_nonneg_left hy_le (by positivity : 0 ≤ s⁻¹)
      have heq : (s * ((M ^ 2 / 2) * ‖x‖ ^ 2) + s⁻¹ * ((M ^ 2 / 2) * ‖y‖ ^ 2)) / 2 =
          (M ^ 2 / 2) * ‖x‖ * ‖y‖ := by
        dsimp [s]; field_simp [hx0, hy0]; ring
      linarith

/-- Step 4 of Gearhart–Prüss: convolution identity `R(z)² x = ∫₀^∞ s e^{-z s} T(s) x ds`. -/
private lemma gp_resolvent_sq_laplace (T : C0Semigroup ℂ H) {M a : ℝ}
    (hgrowth : T.HasGrowthBound M a) (R : ℂ → H →L[ℂ] H)
    (hR_laplace : ∀ z : ℂ, a < z.re → ∀ x : H, R z x = laplaceResolvent T z x)
    {z : ℂ} (hz : a < z.re) (x : H) :
    R z (R z x) = ∫ s in Ioi (0 : ℝ), ((s : ℂ) * Complex.exp (-z * s)) • T.op s x := by
  have hM : 0 < M := hgrowth.1
  have hpos : 0 < z.re - a := sub_pos.mpr hz
  have he_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(z.re - a) * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hpos) 0
  have hint_t : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) • T.op t x) (Ioi 0) volume := by
    refine ((he_int.const_mul M).mul_const ‖x‖).mono'
      (((Complex.continuous_exp.comp (by fun_prop)).continuousOn.smul
        ((T.strong_continuous x).mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
    rw [hre]
    calc Real.exp (-z.re * t) * ‖T.op t x‖
        ≤ Real.exp (-z.re * t) * (M * Real.exp (a * t) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (((T.op t).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hgrowth.2 t ht.le) (norm_nonneg x)))
            (Real.exp_pos _).le
      _ = M * (Real.exp (-z.re * t) * Real.exp (a * t)) * ‖x‖ := by ring
      _ = M * Real.exp (-(z.re - a) * t) * ‖x‖ := by rw [← Real.exp_add]; congr 2; ring
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.1 + p.2)) • T.op (p.1 + p.2) x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hdom := ((he_int.const_mul M).mul_prod (he_int.mul_const ‖x‖))
    have hcont_p : ContinuousOn
        (fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.1 + p.2)) • T.op (p.1 + p.2) x)
        (Ioi 0 ×ˢ Ioi 0) :=
      ((Complex.continuous_exp.comp (by fun_prop)).continuousOn).smul
        ((T.strong_continuous x).comp (continuous_fst.add continuous_snd).continuousOn
          fun p hp ↦ (add_pos hp.1 hp.2).le)
    refine hdom.mono'
      (hcont_p.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
        |>.mono_measure (by rw [Measure.prod_restrict])) ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))),
        p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with p hp
    rw [norm_smul, Complex.norm_exp]
    have hre : (-z * ((p.1 : ℂ) + (p.2 : ℂ))).re = -z.re * (p.1 + p.2) := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hre]
    calc Real.exp (-z.re * (p.1 + p.2)) * ‖T.op (p.1 + p.2) x‖
        ≤ Real.exp (-z.re * (p.1 + p.2)) * (M * Real.exp (a * (p.1 + p.2)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (((T.op _).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hgrowth.2 _ (add_pos hp.1 hp.2).le) (norm_nonneg x)))
            (Real.exp_pos _).le
      _ = (M * Real.exp (-(z.re - a) * p.1)) * (Real.exp (-(z.re - a) * p.2) * ‖x‖) := by
          have : Real.exp (-z.re * (p.1 + p.2)) * Real.exp (a * (p.1 + p.2)) =
              Real.exp (-(z.re - a) * p.1) * Real.exp (-(z.re - a) * p.2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-z.re * (p.1 + p.2)) * (M * Real.exp (a * (p.1 + p.2)) * ‖x‖)
              = M * (Real.exp (-z.re * (p.1 + p.2)) * Real.exp (a * (p.1 + p.2))) * ‖x‖ := by ring
            _ = M * (Real.exp (-(z.re - a) * p.1) * Real.exp (-(z.re - a) * p.2)) * ‖x‖ := by
                rw [this]
            _ = (M * Real.exp (-(z.re - a) * p.1)) * (Real.exp (-(z.re - a) * p.2) * ‖x‖) := by
                ring
  have hstep1 : R z (R z x) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        Complex.exp (-z * (u + v)) • T.op (u + v) x := by
    rw [hR_laplace z hz (R z x), laplaceResolvent]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [hR_laplace z hz x, laplaceResolvent]
    have hc := ((T.op u).integral_comp_comm hint_t).symm
    rw [hc, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [map_smul, smul_smul, ← Complex.exp_add, T.op_add u v hu.le hv.le,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    congr 2; ring
  have hstep2 : ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      Complex.exp (-z * (u + v)) • T.op (u + v) x =
      ∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        (Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have heq_all : (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦
        (Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u) =
        (Ioi u).indicator fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x := by
      ext s
      by_cases hs : u < s
      · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from lt_trans hu hs),
          indicator_of_mem (show u ∈ Ioo (0 : ℝ) s from ⟨hu, hs⟩),
          indicator_of_mem (show s ∈ Ioi u from hs)]
      · by_cases hs0 : 0 < s
        · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0),
            indicator_of_notMem (fun h : u ∈ Ioo (0 : ℝ) s ↦ hs h.2),
            indicator_of_notMem (show s ∉ Ioi u from hs)]
        · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
            indicator_of_notMem (show s ∉ Ioi u from hs)]
    have h1 := integral_indicator (μ := volume) (s := Ioi (0 : ℝ))
      (f := fun s : ℝ ↦ (Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u)
      measurableSet_Ioi
    symm
    rw [← h1, heq_all]
    rw [← integral_add_left_eq_self
      (f := (Ioi u).indicator fun s : ℝ ↦ Complex.exp (-z * s) • T.op s x) u]
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext v
    by_cases hv : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv),
        indicator_of_mem (show u + v ∈ Ioi u by change u < u + v; linarith)]
      push_cast; rfl
    · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv),
        indicator_of_notMem (show u + v ∉ Ioi u by change ¬ u < u + v; linarith)]
  have htri_int : Integrable (Function.uncurry fun u s : ℝ ↦
      (Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hdom_s : IntegrableOn (fun s : ℝ ↦ s * (M * Real.exp (-(z.re - a) * s) * ‖x‖))
        (Ioi 0) volume := by
      have h1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-(z.re - a) * s)) (Ioi 0) volume := by
        have hh := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hpos)) 0
        refine (hh.const_mul (2 / (z.re - a))).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)]
        have hlin : (z.re - a) / 2 * s ≤ Real.exp ((z.re - a) / 2 * s) := by
          linarith [Real.add_one_le_exp ((z.re - a) / 2 * s)]
        have hs_le : s ≤ (2 / (z.re - a)) * Real.exp ((z.re - a) / 2 * s) := by
          calc s = (2 / (z.re - a)) * ((z.re - a) / 2 * s) := by field_simp [hpos.ne']
            _ ≤ (2 / (z.re - a)) * Real.exp ((z.re - a) / 2 * s) := by gcongr
        calc s * Real.exp (-(z.re - a) * s)
            ≤ (2 / (z.re - a)) * Real.exp ((z.re - a) / 2 * s) * Real.exp (-(z.re - a) * s) := by
              gcongr
          _ = (2 / (z.re - a)) * Real.exp (-((z.re - a) / 2) * s) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hbase : IntegrableOn (fun s : ℝ ↦ M * (s * Real.exp (-(z.re - a) * s)) * ‖x‖)
          (Ioi 0) volume := (h1.const_mul M).mul_const ‖x‖
      exact hbase.congr_fun (fun s _ ↦ by ring) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (Function.uncurry fun u s : ℝ ↦
        (Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd)
      have hfun_eq : (Function.uncurry fun u s : ℝ ↦
          (Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u) =
          {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
            (fun p : ℝ × ℝ ↦ Complex.exp (-z * p.2) • T.op p.2 x) := by
        ext p; dsimp only [Function.uncurry]
        by_cases hp : 0 < p.1 ∧ p.1 < p.2
        · rw [indicator_of_mem (show p.1 ∈ Ioo 0 p.2 from hp),
            indicator_of_mem (show p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from hp)]
        · rw [indicator_of_notMem (show p.1 ∉ Ioo 0 p.2 from hp),
            indicator_of_notMem (show p ∉ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} from hp)]
      rw [hfun_eq]
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (-z * p.2) • T.op p.2 x)
          (univ ×ˢ Ioi 0) :=
        ((Complex.continuous_exp.comp (by fun_prop)).continuousOn).smul
          ((T.strong_continuous x).comp continuous_snd.continuousOn fun p hp ↦ hp.2.le)
      have hmono : ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) ≤
          (volume.prod volume).restrict (univ ×ˢ Ioi 0) := by
        rw [Measure.prod_restrict]
        exact Measure.restrict_mono (Set.prod_mono (subset_univ _) Subset.rfl) le_rfl
      have hm0 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Complex.exp (-z * p.2) • T.op p.2 x)
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
        (hc.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)).mono_measure hmono
      exact (aestronglyMeasurable_indicator_iff hset).mpr hm0.restrict
    refine (integrable_prod_iff' hmeas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      exact ((integrableOn_const (μ := volume) (s := Ioo (0 : ℝ) s)
        (C := Complex.exp (-z * s) • T.op s x) (hs := measure_Ioo_lt_top.ne)).integrable_indicator
        measurableSet_Ioo).integrableOn
    · refine hdom_s.mono' (hmeas.norm.prod_swap.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
      have hconst : ∫ u in Ioi (0 : ℝ),
          ‖(Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u‖ =
          s * ‖Complex.exp (-z * s) • T.op s x‖ := by
        have hrew : (fun u : ℝ ↦
            ‖(Ioo (0 : ℝ) s).indicator (fun _ ↦ Complex.exp (-z * s) • T.op s x) u‖) =
            (Ioo (0 : ℝ) s).indicator fun _ ↦ ‖Complex.exp (-z * s) • T.op s x‖ := by
          ext u; by_cases hu : u ∈ Ioo 0 s <;> simp [indicator_of_mem, indicator_of_notMem, hu]
        rw [hrew, setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr Ioo_subset_Ioi_self, setIntegral_const,
          Real.volume_real_Ioo_of_le hs.le, sub_zero, smul_eq_mul]
      dsimp only [Function.uncurry]
      rw [hconst]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      rw [norm_smul, Complex.norm_exp]
      have hre : (-z * (s : ℂ)).re = -z.re * s := by simp [Complex.mul_re]
      rw [hre]
      calc Real.exp (-z.re * s) * ‖T.op s x‖
          ≤ Real.exp (-z.re * s) * (M * Real.exp (a * s) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (((T.op s).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hgrowth.2 s hs.le) (norm_nonneg x)))
              (Real.exp_pos _).le
        _ = M * (Real.exp (-z.re * s) * Real.exp (a * s)) * ‖x‖ := by ring
        _ = M * Real.exp (-(z.re - a) * s) * ‖x‖ := by rw [← Real.exp_add]; congr 2; ring
  rw [hstep1, hstep2, integral_integral_swap htri_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioo_of_le hs.le, sub_zero]
  rw [← Complex.coe_smul, smul_smul]

/-- **Boundedness half of Gearhart–Prüss**: if a `C₀`-semigroup on a complex Hilbert space has
growth bound `‖T(t)‖ ≤ M e^{a t}` (`a > 0`) and admits a uniformly bounded resolvent family `R` on
`{z | 0 ≤ z.re}` satisfying the Laplace representation for `z.re > a`, the resolvent identity,
and `HasDerivAt R (-(R z * R z)) z` on `{z | 0 ≤ z.re}`, then `sup_{t≥0} ‖T(t)‖ < ∞`. -/
private theorem gearhart_pruss_bounded (T : C0Semigroup ℂ H) {M a K : ℝ}
    (hgrowth : T.HasGrowthBound M a) (ha : 0 < a) (hK : 0 < K)
    (R : ℂ → H →L[ℂ] H)
    (hR_laplace : ∀ z : ℂ, a < z.re → ∀ x : H, R z x = laplaceResolvent T z x)
    (hR_bound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hR_id : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → R z - R w = (w - z) • (R z * R w))
    (hR_diff : ∀ z : ℂ, 0 ≤ z.re → HasDerivAt R (-(R z * R z)) z) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ C := by
  let b : ℝ := a + 1
  have hb_gt : a < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := lt_trans ha hb_gt
  have hM : 0 < M := hgrowth.1
  have hR_cont : ContinuousOn R {z : ℂ | 0 ≤ z.re} :=
    fun z hz ↦ (hR_diff z hz).continuousAt.continuousWithinAt
  have hR_compare : ∀ (γ s : ℝ), 0 ≤ γ → γ ≤ b → ∀ x : H,
      ‖R (γ + Complex.I * s) x‖ ≤ (1 + b * K) * ‖R (b + Complex.I * s) x‖ := by
    intro γ s hγ hγb x
    have hid := hR_id (γ + Complex.I * s) (b + Complex.I * s)
      (by simp [hγ]) (by simp [hb_pos.le])
    have happ := congrArg (fun L : H →L[ℂ] H ↦ L x) hid
    simp only [sub_apply, smul_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply] at happ
    have hdiff : (b + Complex.I * s) - (γ + Complex.I * s) = (b - γ : ℂ) := by ring
    rw [hdiff] at happ
    have heq : R (γ + Complex.I * s) x =
        R (b + Complex.I * s) x +
          (b - γ : ℂ) • R (γ + Complex.I * s) (R (b + Complex.I * s) x) :=
      eq_add_of_sub_eq' happ
    rw [heq]
    calc ‖R (b + Complex.I * s) x +
            (b - γ : ℂ) • R (γ + Complex.I * s) (R (b + Complex.I * s) x)‖
        ≤ ‖R (b + Complex.I * s) x‖ +
            ‖(b - γ : ℂ) • R (γ + Complex.I * s) (R (b + Complex.I * s) x)‖ := norm_add_le _ _
      _ = ‖R (b + Complex.I * s) x‖ +
            (b - γ) * ‖R (γ + Complex.I * s) (R (b + Complex.I * s) x)‖ := by
          rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hγb)]
      _ ≤ ‖R (b + Complex.I * s) x‖ + b * (K * ‖R (b + Complex.I * s) x‖) := by
          gcongr
          · linarith
          · exact (R (γ + Complex.I * s)).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right (hR_bound _ (by simp [hγ])) (norm_nonneg _))
      _ = (1 + b * K) * ‖R (b + Complex.I * s) x‖ := by ring
  have hRadj_compare : ∀ (γ s : ℝ), 0 ≤ γ → γ ≤ b → ∀ y : H,
      ‖(R (γ + Complex.I * s)).adjoint y‖ ≤
        (1 + b * K) * ‖(R (b + Complex.I * s)).adjoint y‖ := by
    intro γ s hγ hγb y
    have hid := hR_id (b + Complex.I * s) (γ + Complex.I * s)
      (by simp [hb_pos.le]) (by simp [hγ])
    have hdiff : (γ + Complex.I * s) - (b + Complex.I * s) = -((b - γ : ℝ) : ℂ) := by
      push_cast; ring
    have heq : (R (γ + Complex.I * s)).adjoint y =
        (R (b + Complex.I * s)).adjoint y +
          (b - γ : ℝ) • (R (γ + Complex.I * s)).adjoint
            ((R (b + Complex.I * s)).adjoint y) := by
      have h1 : (R (b + Complex.I * s)).adjoint y - (R (γ + Complex.I * s)).adjoint y =
          -((b - γ : ℝ) • (R (γ + Complex.I * s)).adjoint
            ((R (b + Complex.I * s)).adjoint y)) := by
        refine ext_inner_right ℂ fun x ↦ ?_
        rw [inner_sub_left, inner_neg_left,
          show (b - γ : ℝ) • (R (γ + Complex.I * s)).adjoint
              ((R (b + Complex.I * s)).adjoint y) =
            ((b - γ : ℝ) : ℂ) • (R (γ + Complex.I * s)).adjoint
              ((R (b + Complex.I * s)).adjoint y) from (Complex.coe_smul _ _).symm,
          inner_smul_left, Complex.conj_ofReal,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          ← inner_sub_right]
        have happ := congrArg (fun L : H →L[ℂ] H ↦ L x) hid
        rw [hdiff] at happ
        simp only [sub_apply, neg_smul, neg_apply, smul_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply] at happ
        rw [happ, inner_neg_right, inner_smul_right]
      exact eq_add_of_sub_eq' (by
        have := congrArg Neg.neg h1
        simpa only [neg_sub, neg_neg] using this)
    rw [heq]
    calc ‖(R (b + Complex.I * s)).adjoint y +
            (b - γ : ℝ) • (R (γ + Complex.I * s)).adjoint
              ((R (b + Complex.I * s)).adjoint y)‖
        ≤ ‖(R (b + Complex.I * s)).adjoint y‖ +
            (b - γ) * ‖(R (γ + Complex.I * s)).adjoint
              ((R (b + Complex.I * s)).adjoint y)‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hγb)]
      _ ≤ ‖(R (b + Complex.I * s)).adjoint y‖ +
            b * (K * ‖(R (b + Complex.I * s)).adjoint y‖) := by
          gcongr
          · linarith
          · exact ((R (γ + Complex.I * s)).adjoint).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right
                (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hR_bound _ (by simp [hγ]))
                (norm_nonneg _))
      _ = (1 + b * K) * ‖(R (b + Complex.I * s)).adjoint y‖ := by ring
  have hL1_prod : ∀ x y : H,
      Integrable (fun w : ℝ ↦
        ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
          ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) volume ∧
      ∫ w : ℝ, ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
        ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖ ≤ (M ^ 2 / 2) * ‖x‖ * ‖y‖ :=
    gp_l1_prod T hgrowth ha hK R hR_laplace hR_bound hR_cont
  have hR2_laplace : ∀ z : ℂ, a < z.re → ∀ x : H,
      R z (R z x) = ∫ s in Ioi (0 : ℝ), ((s : ℂ) * Complex.exp (-z * s)) • T.op s x :=
    fun z hz x ↦ gp_resolvent_sq_laplace T hgrowth R hR_laplace hz x
  -- Step 5: Fourier inversion + Cauchy rectangle shifting from `σ = b` to `σ = 0`.
  let C₁ : ℝ := (1 + b * K) ^ 2 * (M ^ 2 / 2)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨max (M * Real.exp a) C₁, lt_of_lt_of_le hC₁_pos (le_max_right _ _), fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · calc ‖T.op t‖ ≤ M * Real.exp (a * t) := hgrowth.2 t ht
      _ ≤ M * Real.exp a := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith only [ha, ht1])) hM.le
      _ ≤ max (M * Real.exp a) C₁ := le_max_left _ _
  · push Not at ht1
    refine le_trans ?_ (le_max_right _ _)
    refine (T.op t).opNorm_le_bound hC₁_pos.le fun x ↦ ?_
    let y : H := T.op t x
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]; positivity
    have hyp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    -- `f(s) = 1_{s ≥ 0} s e^{-b s} ⟪y, T(s) x⟫` is continuous and `L¹`.
    let f : ℝ → ℂ := fun s ↦
      if 0 ≤ s then (s : ℂ) * (Real.exp (-b * s) : ℂ) * ⟪y, T.op s x⟫_ℂ else 0
    have hf_cont : Continuous f := by
      have hpos_c : ContinuousOn
          (fun s : ℝ ↦ (s : ℂ) * (Real.exp (-b * s) : ℂ) * ⟪y, T.op s x⟫_ℂ) (Ici 0) :=
        ((Complex.continuous_ofReal.mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop)))).continuousOn)
          |>.mul (continuous_inner.comp_continuousOn
            (continuousOn_const.prodMk (T.strong_continuous x)))
      have hneg_c : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Iic 0) := continuousOn_const
      refine continuousOn_univ.mp ?_
      rw [← Iic_union_Ici (a := (0 : ℝ))]
      refine (hneg_c.congr fun s hs ↦ ?_).union_of_isClosed (hpos_c.congr fun s hs ↦ ?_)
        isClosed_Iic isClosed_Ici
      · by_cases hs0 : s = 0
        · simp [f, hs0]
        · have : ¬ 0 ≤ s := not_le.mpr (lt_of_le_of_ne hs hs0)
          simp [f, this]
      · exact ite_eq_left (show 0 ≤ s from hs)
    have hf_int : Integrable f volume := by
      have h1 : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Ioi 0) volume := by
        have hh := integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0
        refine (hh.const_mul 2).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)]
        have hlin : s / 2 ≤ Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
        calc s * Real.exp (-s) ≤ (2 * Real.exp (s / 2)) * Real.exp (-s) := by
              gcongr; linarith
          _ = 2 * Real.exp (-(1 / 2 : ℝ) * s) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hdom : Integrable
          ((Ioi 0).indicator fun s : ℝ ↦ M * ‖y‖ * ‖x‖ * (s * Real.exp (-s))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr (h1.const_mul (M * ‖y‖ * ‖x‖))
      refine hdom.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : 0 < s
      · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
        simp only [f, ite_eq_left hs.le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc s * Real.exp (-b * s) * ‖⟪y, T.op s x⟫_ℂ‖
            ≤ s * Real.exp (-b * s) * (‖y‖ * (M * Real.exp (a * s) * ‖x‖)) := by
              gcongr
              exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                (((T.op s).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right (hgrowth.2 s hs.le) (norm_nonneg x)))
                (norm_nonneg y))
          _ = M * ‖y‖ * ‖x‖ * (s * (Real.exp (-b * s) * Real.exp (a * s))) := by ring
          _ = M * ‖y‖ * ‖x‖ * (s * Real.exp (-s)) := by
              rw [← Real.exp_add]; congr 3; dsimp [b]; ring
      · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
        by_cases hs0 : s = 0
        · simp [f, hs0]
        · have : ¬ 0 ≤ s := not_le.mpr (lt_of_le_of_ne (not_lt.mp hs) hs0)
          simp [f, this]
    let G : ℂ → ℂ := fun z ↦ Complex.exp (z * t) * ⟪y, R z (R z x)⟫_ℂ
    have hFf_eq : ∀ w : ℝ, 𝓕 f w =
        ⟪y, R (b + 2 * Real.pi * Complex.I * w) (R (b + 2 * Real.pi * Complex.I * w) x)⟫_ℂ := by
      intro w
      rw [hR2_laplace _ (by simp [hb_gt]) x]
      have h1 : IntegrableOn (fun s : ℝ ↦
          ((s : ℂ) * Complex.exp (-(b + 2 * Real.pi * Complex.I * w) * s)) • T.op s x)
          (Ioi 0) volume := by
        have hdom_s : IntegrableOn (fun s : ℝ ↦ M * ‖x‖ * (s * Real.exp (-s))) (Ioi 0) volume := by
          have h1' : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Ioi 0) volume := by
            have hh := integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0
            refine (hh.const_mul 2).mono' (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            rw [Real.norm_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)]
            have hlin : s / 2 ≤ Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
            calc s * Real.exp (-s) ≤ (2 * Real.exp (s / 2)) * Real.exp (-s) := by
                  gcongr; linarith
              _ = 2 * Real.exp (-(1 / 2 : ℝ) * s) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          exact h1'.const_mul (M * ‖x‖)
        refine hdom_s.mono'
          (((Complex.continuous_ofReal.mul
            (Complex.continuous_exp.comp (by fun_prop))).continuousOn.smul
            ((T.strong_continuous x).mono Ioi_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp]
        have hre : (-(b + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * (s : ℂ)).re =
            -b * s := by simp [Complex.mul_re]
        rw [hre]
        calc s * Real.exp (-b * s) * ‖T.op s x‖
            ≤ s * Real.exp (-b * s) * (M * Real.exp (a * s) * ‖x‖) :=
              mul_le_mul_of_nonneg_left
                (((T.op s).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right (hgrowth.2 s hs.le) (norm_nonneg x)))
                (mul_nonneg hs.le (Real.exp_pos _).le)
          _ = M * ‖x‖ * (s * (Real.exp (-b * s) * Real.exp (a * s))) := by ring
          _ = M * ‖x‖ * (s * Real.exp (-s)) := by rw [← Real.exp_add]; congr 3; dsimp [b]; ring
      have hc := ((innerSL ℂ y).integral_comp_comm h1).symm
      simp only [innerSL_apply_apply] at hc
      rw [hc, Real.fourier_real_eq_integral_exp_smul,
        ← integral_indicator measurableSet_Ioi (f := fun s ↦ _)]
      congr 1; ext s
      by_cases hs : 0 < s
      · simp only [f, ite_eq_left hs.le, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs),
          smul_eq_mul, inner_smul_right, ← mul_assoc]
        congr 1
        rw [Complex.ofReal_exp]
        calc Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) * (s : ℂ) *
                Complex.exp ((-b * s : ℝ) : ℂ)
            = (s : ℂ) * (Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
                Complex.exp ((-b * s : ℝ) : ℂ)) := by ring
          _ = (s : ℂ) * Complex.exp (-(b + 2 * Real.pi * Complex.I * w) * s) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
        dsimp only [f]
        split_ifs with h0
        · have : s = 0 := le_antisymm (not_lt.mp hs) h0; simp [this]
        · simp
    have hFf_int : Integrable (𝓕 f) volume := by
      have hFc : Continuous (𝓕 f) := by
        rw [show 𝓕 f = fun w ↦ VectorFourier.fourierIntegral Real.fourierChar volume
            (innerₗ ℝ) f w from funext (Real.fourier_eq f)]
        exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (by fun_prop) hf_int
      refine (hL1_prod x y).1.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
      rw [hFf_eq w, ← ContinuousLinearMap.adjoint_inner_left]
      exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
    have hinv_t : (t : ℂ) * ⟪y, T.op t x⟫_ℂ =
        ∫ w : ℝ, G (b + 2 * Real.pi * Complex.I * w) := by
      have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
      simp only [f, ite_eq_left (by linarith : (0 : ℝ) ≤ t)] at hinv
      have hmul := congrArg (fun c : ℂ ↦ (Real.exp (b * t) : ℂ) * c) hinv
      have hL : (Real.exp (b * t) : ℂ) *
          ((t : ℂ) * (Real.exp (-b * t) : ℂ) * ⟪y, T.op t x⟫_ℂ) = (t : ℂ) * ⟪y, T.op t x⟫_ℂ := by
        have he : (Real.exp (b * t) : ℂ) * (Real.exp (-b * t) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
        calc (Real.exp (b * t) : ℂ) * ((t : ℂ) * (Real.exp (-b * t) : ℂ) * ⟪y, T.op t x⟫_ℂ)
            = (t : ℂ) * ((Real.exp (b * t) : ℂ) * (Real.exp (-b * t) : ℂ)) * ⟪y, T.op t x⟫_ℂ := by
              ring
          _ = (t : ℂ) * ⟪y, T.op t x⟫_ℂ := by rw [he, mul_one]
      rw [hL, ← integral_const_mul] at hmul
      rw [← hmul]
      congr 1; ext w
      rw [smul_eq_mul, hFf_eq w]
      dsimp only [G]
      rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    -- Holomorphicity of `G` on `{z | 0 ≤ z.re}`.
    have hG_diff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ G z := fun z hz ↦ by
      have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (w * t)) z :=
        (Complex.differentiableAt_exp).comp z (differentiableAt_id.mul_const (t : ℂ))
      have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ R w (R w x)) z :=
        ((hR_diff z hz).differentiableAt).clm_apply
          (((hR_diff z hz).differentiableAt).clm_apply (differentiableAt_const x))
      have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ ⟪y, R w (R w x)⟫_ℂ) z :=
        (innerSL ℂ y).differentiableAt.comp z h2
      exact h1.mul h3
    -- Sequence `r_n ≥ n` where the horizontal-edge integrands vanish.
    let ψ : ℝ → ℝ := fun w ↦
      ‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
        ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖
    have hψ_int : Integrable ψ volume := (hL1_prod x y).1
    have hexists_r' : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ ψ r + ψ (-r) ≤ ((n + 1 : ℝ)⁻¹) := by
      intro n
      by_contra hnone
      push Not at hnone
      have hint_pos : IntegrableOn (fun r : ℝ ↦ ψ r + ψ (-r)) (Ioi (n : ℝ)) volume :=
        (hψ_int.add hψ_int.comp_neg).integrableOn
      have h1 : ∫⁻ r in Ioi (n : ℝ), ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤
          ∫⁻ r in Ioi (n : ℝ), ENNReal.ofReal (ψ r + ψ (-r)) :=
        lintegral_mono_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          exact ENNReal.ofReal_le_ofReal (hnone r hr.le).le)
      rw [setLIntegral_const, Real.volume_Ioi,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h1
      have h3 : ∫⁻ r in Ioi (n : ℝ), ENNReal.ofReal (ψ r + ψ (-r)) < ∞ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_pos
          (Eventually.of_forall fun r ↦ by dsimp [ψ]; positivity)]
        exact ENNReal.ofReal_lt_top
      exact not_lt_of_ge h1 h3
    choose r hr_ge hr_small using hexists_r'
    have hr_top : Tendsto r atTop atTop :=
      tendsto_atTop_mono hr_ge tendsto_natCast_atTop_atTop
    have hG_rect_bound : ∀ u ∈ Icc (0 : ℝ) b, ∀ w : ℝ,
        ‖G (u + 2 * Real.pi * Complex.I * w)‖ ≤
          Real.exp (b * t) * ((1 + b * K) ^ 2 * ψ w) := fun u hu w ↦ by
      dsimp only [G, ψ]
      rw [norm_mul, Complex.norm_exp, ← ContinuousLinearMap.adjoint_inner_left]
      have hre : (((u : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * (t : ℂ)).re = u * t := by
        simp [Complex.mul_re, Complex.add_re]
      rw [hre]
      refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hu.2, ht1])) ?_ (norm_nonneg _)
        (Real.exp_pos _).le
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 := hR_compare u (2 * Real.pi * w) hu.1 hu.2 x
      have h2 := hRadj_compare u (2 * Real.pi * w) hu.1 hu.2 y
      have heq_arg : (u : ℂ) + Complex.I * (2 * Real.pi * w : ℝ) =
          (u : ℂ) + 2 * Real.pi * Complex.I * w := by push_cast; ring
      have heq_arg_b : (b : ℂ) + Complex.I * (2 * Real.pi * w : ℝ) =
          (b : ℂ) + 2 * Real.pi * Complex.I * w := by push_cast; ring
      rw [heq_arg, heq_arg_b] at h1 h2
      calc ‖(R (u + 2 * Real.pi * Complex.I * w)).adjoint y‖ *
              ‖R (u + 2 * Real.pi * Complex.I * w) x‖
          ≤ ((1 + b * K) * ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) *
              ((1 + b * K) * ‖R (b + 2 * Real.pi * Complex.I * w) x‖) :=
            mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = (1 + b * K) ^ 2 *
              (‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
                ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) := by ring
    -- Apply Cauchy's rectangle theorem on `[0, b] × [-2π r_n, 2π r_n]`.
    have hrect_est : ∀ n : ℕ,
        ‖∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)‖ ≤
          C₁ * ‖x‖ * ‖y‖ +
            (b * Real.exp (b * t) * (1 + b * K) ^ 2 / (2 * Real.pi)) * (n + 1 : ℝ)⁻¹ := by
      intro n
      have hre_le : (0 - 2 * Real.pi * Complex.I * (r n : ℂ)).re ≤
          ((b : ℂ) + 2 * Real.pi * Complex.I * (r n : ℂ)).re := by simp [hb_pos.le]
      have hre_zero : (0 - 2 * Real.pi * Complex.I * (r n : ℂ)).re = 0 := by simp
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G
        (0 - 2 * Real.pi * Complex.I * r n) (b + 2 * Real.pi * Complex.I * r n)
        (fun z hz ↦ (hG_diff z (by
          rw [uIcc_of_le hre_le] at hz
          have := hz.1.1; rwa [hre_zero] at this)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hG_diff z (by
          rw [min_eq_left hre_le, max_eq_right hre_le] at hz
          have := hz.1.1.le; rwa [hre_zero] at this)).differentiableWithinAt)
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, sub_zero, add_zero, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
        Complex.mul_im, mul_one, neg_zero, zero_mul, zero_add, zero_sub] at hcauchy
      have hchange : ∀ (γ : ℝ),
          ∫ v in (-(2 * Real.pi * r n))..(2 * Real.pi * r n), G ((γ : ℂ) + v * Complex.I) =
            (2 * Real.pi : ℂ) *
              ∫ w in (-r n)..(r n), G ((γ : ℂ) + 2 * Real.pi * Complex.I * w) := fun γ ↦ by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h := intervalIntegral.integral_comp_mul_left
          (f := fun v : ℝ ↦ G ((γ : ℂ) + v * Complex.I))
          (a := -r n) (b := r n) (c := 2 * Real.pi)
        have h' := h (by positivity)
        have heq_f : (fun w : ℝ ↦ G ((γ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I)) =
            fun w : ℝ ↦ G ((γ : ℂ) + 2 * Real.pi * Complex.I * w) := by
          ext w; congr 2; push_cast; ring
        rw [show 2 * Real.pi * -r n = -(2 * Real.pi * r n) by ring, heq_f] at h'
        have h'' := congrArg (fun c : ℂ ↦ (2 * Real.pi : ℂ) * c) h'
        rw [show (2 * Real.pi : ℂ) * ((2 * Real.pi)⁻¹ •
            ∫ v in (-(2 * Real.pi * r n))..(2 * Real.pi * r n),
              G ((γ : ℂ) + v * Complex.I)) =
            ∫ v in (-(2 * Real.pi * r n))..(2 * Real.pi * r n),
              G ((γ : ℂ) + v * Complex.I) by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            ← smul_eq_mul, Complex.coe_smul, smul_smul, mul_inv_cancel₀ hpi, one_smul]]
          at h''
        exact h''.symm
      have hrearr :
          ((2 * Real.pi : ℂ) * Complex.I *
              ∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)) =
            ((2 * Real.pi : ℂ) * Complex.I *
                ∫ w in (-r n)..(r n), G (2 * Real.pi * Complex.I * w)) -
              (∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n))) +
              (∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n)) := by
        have h0 := hchange 0
        have hb' := hchange b
        simp only [Complex.ofReal_zero, zero_add] at h0 hcauchy
        have hbot_eq : (∫ u in (0 : ℝ)..b, G ((u : ℂ) + (-(2 * Real.pi * r n)) * Complex.I)) =
            ∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n)) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          congr 2; ring
        have htop_eq : (∫ u in (0 : ℝ)..b,
            G ((u : ℂ) + ((2 * Real.pi * r n : ℝ) : ℂ) * Complex.I)) =
            ∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          congr 2; push_cast; ring
        have hc' :
            ((∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n))) -
              (∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n)) +
              Complex.I * ((2 * Real.pi : ℂ) *
                ∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)) -
              Complex.I * ((2 * Real.pi : ℂ) *
                ∫ w in (-r n)..(r n), G (2 * Real.pi * Complex.I * w))) = 0 := by
          rw [← h0, ← hb', ← htop_eq, ← hbot_eq]
          simp only [Complex.ofReal_neg, neg_mul, smul_eq_mul, Complex.ofReal_mul,
            Complex.ofReal_ofNat] at hcauchy ⊢
          exact hcauchy
        linear_combination hc'
      have hnorm_eq :
          2 * Real.pi * ‖∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)‖ ≤
            2 * Real.pi * ‖∫ w in (-r n)..(r n), G (2 * Real.pi * Complex.I * w)‖ +
              ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n)‖ +
              ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n))‖ := by
        have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
        have hci : ‖(2 * Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
          rw [norm_mul, Complex.norm_I, mul_one]; exact_mod_cast (abs_of_nonneg hpi_nn)
        let Vb : ℂ := (2 * Real.pi : ℂ) * Complex.I *
          ∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)
        let V0 : ℂ := (2 * Real.pi : ℂ) * Complex.I *
          ∫ w in (-r n)..(r n), G (2 * Real.pi * Complex.I * w)
        let Hm : ℂ := ∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n))
        let Hp : ℂ := ∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n)
        have heq_v : Vb = V0 - Hm + Hp := hrearr
        have hn : ‖Vb‖ ≤ ‖V0‖ + ‖Hm‖ + ‖Hp‖ := by
          rw [heq_v]
          exact (norm_add_le (V0 - Hm) Hp).trans (add_le_add (norm_sub_le V0 Hm) le_rfl)
        have hVb : ‖Vb‖ = 2 * Real.pi * ‖∫ w in (-r n)..(r n),
            G (b + 2 * Real.pi * Complex.I * w)‖ := by dsimp [Vb]; rw [norm_mul, hci]
        have hV0 : ‖V0‖ = 2 * Real.pi * ‖∫ w in (-r n)..(r n),
            G (2 * Real.pi * Complex.I * w)‖ := by dsimp [V0]; rw [norm_mul, hci]
        linarith [hn, hVb, hV0]
      have hvert : ‖∫ w in (-r n)..(r n), G (2 * Real.pi * Complex.I * w)‖ ≤ C₁ * ‖x‖ * ‖y‖ := by
        have hle : -r n ≤ r n := by linarith [hr_ge n, Nat.cast_nonneg (α := ℝ) n]
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        have hfi : IntervalIntegrable (fun w : ℝ ↦ (1 + b * K) ^ 2 * ψ w) volume (-r n) (r n) :=
          (hψ_int.const_mul _).intervalIntegrable
        have hgi : IntervalIntegrable (fun w : ℝ ↦ ‖G (2 * Real.pi * Complex.I * w)‖)
            volume (-r n) (r n) := by
          have hc : Continuous fun w : ℝ ↦ G (2 * Real.pi * Complex.I * w) :=
            continuous_iff_continuousAt.mpr fun w ↦
              ((hG_diff _ (by simp)).continuousAt).comp
                ((by fun_prop : Continuous fun s : ℝ ↦ 2 * Real.pi * Complex.I * s).continuousAt)
          exact hc.norm.intervalIntegrable _ _
        refine (intervalIntegral.integral_mono_on hle hgi hfi fun w _ ↦ ?_).trans ?_
        · dsimp only [G, ψ]
          rw [norm_mul, Complex.norm_exp, ← ContinuousLinearMap.adjoint_inner_left]
          have hre : ((2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * (t : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [hre, Real.exp_zero, one_mul]
          have h1 := hR_compare 0 (2 * Real.pi * w) le_rfl hb_pos.le x
          have h2 := hRadj_compare 0 (2 * Real.pi * w) le_rfl hb_pos.le y
          have heq1 : ((0 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) =
              2 * Real.pi * Complex.I * w := by push_cast; ring
          have heq2 : (b : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) =
              (b : ℂ) + 2 * Real.pi * Complex.I * w := by push_cast; ring
          rw [heq1, heq2] at h1 h2
          exact (norm_inner_le_norm _ _).trans (by
            calc ‖(R (2 * Real.pi * Complex.I * w)).adjoint y‖ *
                    ‖R (2 * Real.pi * Complex.I * w) x‖
                ≤ ((1 + b * K) * ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) *
                    ((1 + b * K) * ‖R (b + 2 * Real.pi * Complex.I * w) x‖) :=
                  mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
              _ = (1 + b * K) ^ 2 *
                    (‖R (b + 2 * Real.pi * Complex.I * w) x‖ *
                      ‖(R (b + 2 * Real.pi * Complex.I * w)).adjoint y‖) := by ring)
        · rw [intervalIntegral.integral_of_le hle]
          refine (setIntegral_le_integral (hψ_int.const_mul _)
            (Eventually.of_forall fun _ ↦ by dsimp [ψ]; positivity)).trans ?_
          rw [integral_const_mul]
          calc (1 + b * K) ^ 2 * ∫ w : ℝ, ψ w
              ≤ (1 + b * K) ^ 2 * ((M ^ 2 / 2) * ‖x‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left (hL1_prod x y).2 (by positivity)
            _ = C₁ * ‖x‖ * ‖y‖ := by dsimp [C₁]; ring
      have hhor : ∀ w : ℝ,
          ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * w)‖ ≤
            b * Real.exp (b * t) * (1 + b * K) ^ 2 * ψ w := fun w ↦ by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := b) (f := fun u : ℝ ↦ G (u + 2 * Real.pi * Complex.I * w))
          (C := Real.exp (b * t) * (1 + b * K) ^ 2 * ψ w) fun u hu ↦ by
            rw [uIoc_of_le hb_pos.le] at hu
            exact (hG_rect_bound u ⟨hu.1.le, hu.2⟩ w).trans_eq (by ring)
        refine h.trans_eq ?_
        rw [sub_zero, abs_of_pos hb_pos]; ring
      have hsum_hor :
          ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n)‖ +
            ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n))‖ ≤
          b * Real.exp (b * t) * (1 + b * K) ^ 2 * (n + 1 : ℝ)⁻¹ := by
        have h1 := hhor (r n)
        have h2 := hhor (-r n)
        have h3 := mul_le_mul_of_nonneg_left (hr_small n)
          (show 0 ≤ b * Real.exp (b * t) * (1 + b * K) ^ 2 by positivity)
        have hadd := add_le_add h1 h2
        rw [← mul_add] at hadd
        have hadd' :
            ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * r n)‖ +
              ‖∫ u in (0 : ℝ)..b, G (u + 2 * Real.pi * Complex.I * (-r n))‖ ≤
            b * Real.exp (b * t) * (1 + b * K) ^ 2 * (ψ (r n) + ψ (-r n)) := by
          simpa only [Complex.ofReal_neg] using hadd
        exact hadd'.trans h3
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      have hdiv : ‖∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)‖ ≤
          (2 * Real.pi * (C₁ * ‖x‖ * ‖y‖) +
            b * Real.exp (b * t) * (1 + b * K) ^ 2 * (n + 1 : ℝ)⁻¹) / (2 * Real.pi) := by
        rw [le_div_iff₀' hpi_pos]
        have := mul_le_mul_of_nonneg_left hvert hpi_pos.le
        linarith [hnorm_eq, hsum_hor]
      refine hdiv.trans_eq ?_
      field_simp [hpi_pos.ne']
    -- Let `n → ∞`.
    have htend_vert : Tendsto
        (fun n : ℕ ↦ ‖∫ w in (-r n)..(r n), G (b + 2 * Real.pi * Complex.I * w)‖)
        atTop (𝓝 ‖∫ w : ℝ, G (b + 2 * Real.pi * Complex.I * w)‖) := by
      refine Tendsto.norm ?_
      have hGi : Integrable (fun w : ℝ ↦ G (b + 2 * Real.pi * Complex.I * w)) volume := by
        refine ((hL1_prod x y).1.const_mul (Real.exp (b * t))).mono' ?_
          (Eventually.of_forall fun w ↦ ?_)
        · have hc : Continuous fun w : ℝ ↦ G (b + 2 * Real.pi * Complex.I * w) := by
            have hd : ∀ w : ℝ, ContinuousAt (fun s : ℝ ↦ G (b + 2 * Real.pi * Complex.I * s)) w :=
              fun w ↦ ((hG_diff _ (by simp [hb_pos.le])).continuousAt).comp
                ((by fun_prop : Continuous fun s : ℝ ↦ (b : ℂ) + 2 * Real.pi * Complex.I * s)
                  |>.continuousAt)
            exact continuous_iff_continuousAt.mpr hd
          exact hc.aestronglyMeasurable
        · dsimp only [G]
          rw [norm_mul, Complex.norm_exp, ← ContinuousLinearMap.adjoint_inner_left]
          have hre : (((b : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * (t : ℂ)).re =
              b * t := by simp [Complex.mul_re, Complex.add_re]
          rw [hre]
          exact mul_le_mul_of_nonneg_left
            ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _)) (Real.exp_pos _).le
      exact intervalIntegral_tendsto_integral hGi (tendsto_neg_atBot_iff.mpr hr_top) hr_top
    have htend_rhs : Tendsto (fun n : ℕ ↦ C₁ * ‖x‖ * ‖y‖ +
        (b * Real.exp (b * t) * (1 + b * K) ^ 2 / (2 * Real.pi)) * (n + 1 : ℝ)⁻¹)
        atTop (𝓝 (C₁ * ‖x‖ * ‖y‖)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (h0.const_mul _)
    have hfinal : ‖∫ w : ℝ, G (b + 2 * Real.pi * Complex.I * w)‖ ≤ C₁ * ‖x‖ * ‖y‖ :=
      le_of_tendsto_of_tendsto htend_vert htend_rhs (Eventually.of_forall hrect_est)
    rw [← hinv_t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hfinal
    have hinner_yy : ‖⟪y, T.op t x⟫_ℂ‖ = ‖y‖ ^ 2 := by
      change ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]
      simp [Complex.norm_real, sq]
    rw [hinner_yy] at hfinal
    nlinarith only [hfinal, ht1, hyp, hC₁_pos, norm_nonneg x]

/-- **Gearhart–Prüss–Huang exponential stability theorem** on arbitrary complex Hilbert spaces.
Suppose a `C₀`-semigroup `(T(t))_{t≥0}` has growth bound `‖T(t)‖ ≤ M e^{a t}` and admits a
uniformly bounded resolvent family `R : ℂ → H →L[ℂ] H` on the closed right half-plane
`{z : ℂ | 0 ≤ z.re}` that agrees with the Laplace transform for `z.re > a` and satisfies the
resolvent identity `R(z) - R(w) = (w - z) R(z) R(w)`. Then `T` is exponentially stable:
there exist `M' > 0` and `ω > 0` such that `‖T(t)‖ ≤ M' e^{-ω t}` for all `t ≥ 0`
([gearhart1978]). -/
@[main_result, cite gearhart1978 "Gearhart-Pruss spectral stability theorem on Hilbert spaces"
  (relation := exact)]
theorem gearhart_pruss_exp_stable (T : C0Semigroup ℂ H) {M a K : ℝ}
    (hgrowth : T.HasGrowthBound M a) (ha : 0 < a) (hK : 0 < K)
    (R : ℂ → H →L[ℂ] H)
    (hR_laplace : ∀ z : ℂ, a < z.re → ∀ x : H, R z x = laplaceResolvent T z x)
    (hR_bound : ∀ z : ℂ, 0 ≤ z.re → ‖R z‖ ≤ K)
    (hR_id : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → R z - R w = (w - z) • (R z * R w)) :
    ∃ ω : ℝ, 0 < ω ∧ T.IsExpStable ω := by
  by_cases hsub : Subsingleton H
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t _ ↦ ?_⟩
    have h0 : T.op t = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]; positivity
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  have : NormOneClass (H →L[ℂ] H) := inferInstance
  let ω₀ : ℝ := (2 * K)⁻¹
  let ω : ℝ := (4 * K)⁻¹
  have hω₀ : 0 < ω₀ := inv_pos.mpr (by linarith)
  have hω : 0 < ω := inv_pos.mpr (by linarith)
  have hω_lt : ω < ω₀ := by dsimp [ω, ω₀]; gcongr; norm_num
  -- Basepoint on the closed right half-plane: `z` if `0 ≤ z.re`, else `i * z.im`.
  let base : ℂ → ℂ := fun z ↦ if 0 ≤ z.re then z else Complex.I * z.im
  have hbase_re : ∀ z : ℂ, 0 ≤ (base z).re := fun z ↦ by
    dsimp [base]; split_ifs with h <;> simp [h]
  have hbase_diff_norm : ∀ z : ℂ, -ω₀ ≤ z.re → ‖(base z - z) • R (base z)‖ ≤ 1 / 2 := by
    intro z hz
    dsimp [base]
    split_ifs with h
    · simp
    · have hsub : Complex.I * (z.im : ℂ) - z = ((-z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hK_le := hR_bound (Complex.I * z.im) (by simp)
      calc (-z.re) * ‖R (Complex.I * z.im)‖
          ≤ ω₀ * K := mul_le_mul (by linarith) hK_le (norm_nonneg _) hω₀.le
        _ = 1 / 2 := by dsimp [ω₀]; field_simp [hK.ne']
  -- Neumann series inverse `(1 - u)⁻¹` for `‖u‖ ≤ 1 / 2`.
  have hunit_of_half : ∀ u : H →L[ℂ] H, ‖u‖ ≤ 1 / 2 →
      ∃ U : (H →L[ℂ] H)ˣ, (U : H →L[ℂ] H) = 1 - u ∧ ‖(↑U⁻¹ : H →L[ℂ] H)‖ ≤ 2 := by
    intro u hu
    have hlt : ‖u‖ < 1 := by linarith
    refine ⟨Units.oneSub u hlt, rfl, ?_⟩
    have hsum : Summable (fun n : ℕ ↦ u ^ n) :=
      Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖u‖ ^ n)
        (summable_geometric_of_lt_one (norm_nonneg u) hlt) (fun n ↦ norm_pow_le u n)
    have hinv_eq : (↑(Units.oneSub u hlt)⁻¹ : H →L[ℂ] H) = ∑' n : ℕ, u ^ n := by
      have hmul : (1 - u) * ∑' n : ℕ, u ^ n = 1 := by
        rw [sub_mul, one_mul, ← hsum.tsum_mul_left, hsum.tsum_eq_zero_add]
        simp only [pow_zero]
        have hshift : (∑' n : ℕ, u * u ^ n) = ∑' n : ℕ, u ^ (n + 1) := by
          congr 1; ext n; rw [pow_succ']
        rw [hshift, add_sub_cancel_right]
      have hu_mul : (Units.oneSub u hlt : H →L[ℂ] H) * ∑' n : ℕ, u ^ n = 1 := hmul
      calc (↑(Units.oneSub u hlt)⁻¹ : H →L[ℂ] H)
          = (↑(Units.oneSub u hlt)⁻¹ : H →L[ℂ] H) * 1 := (mul_one _).symm
        _ = (↑(Units.oneSub u hlt)⁻¹ : H →L[ℂ] H) *
              ((Units.oneSub u hlt : H →L[ℂ] H) * ∑' n : ℕ, u ^ n) := by rw [hu_mul]
        _ = ((↑(Units.oneSub u hlt)⁻¹ : H →L[ℂ] H) *
              (Units.oneSub u hlt : H →L[ℂ] H)) * ∑' n : ℕ, u ^ n := (mul_assoc _ _ _).symm
        _ = ∑' n : ℕ, u ^ n := by rw [Units.inv_mul, one_mul]
    rw [hinv_eq]
    have hsum_norm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_n : Summable (fun n : ℕ ↦ ‖u ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_pow_le u n).trans (pow_le_pow_left₀ (norm_nonneg u) hu n)) hsum_norm
    refine (norm_tsum_le_tsum_norm hsum_n).trans ?_
    refine (hsum_n.tsum_le_tsum (fun n ↦ (norm_pow_le u n).trans
      (pow_le_pow_left₀ (norm_nonneg u) hu n)) hsum_norm).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  -- Extended resolvent on `{z | -ω₀ ≤ z.re}`.
  let invFac : ℂ → H →L[ℂ] H := fun z ↦
    if hz : -ω₀ ≤ z.re then (↑(hunit_of_half _ (hbase_diff_norm z hz)).choose⁻¹ : H →L[ℂ] H) else 1
  let R_ext : ℂ → H →L[ℂ] H := fun z ↦ R (base z) * invFac z
  have hinv_spec : ∀ z : ℂ, -ω₀ ≤ z.re →
      (1 - (base z - z) • R (base z)) * invFac z = 1 ∧
      invFac z * (1 - (base z - z) • R (base z)) = 1 ∧
      ‖invFac z‖ ≤ 2 := fun z hz ↦ by
    simp only [invFac, dite_eq_left hz]
    set U : (H →L[ℂ] H)ˣ := (hunit_of_half _ (hbase_diff_norm z hz)).choose
    obtain ⟨hval, hnb⟩ := (hunit_of_half _ (hbase_diff_norm z hz)).choose_spec
    rw [← hval]
    exact ⟨U.mul_inv, U.inv_mul, hnb⟩
  have hinv_comm : ∀ z : ℂ, -ω₀ ≤ z.re → R (base z) * invFac z = invFac z * R (base z) := by
    intro z hz
    obtain ⟨hR, hL, _⟩ := hinv_spec z hz
    have hc : R (base z) * (1 - (base z - z) • R (base z)) =
        (1 - (base z - z) • R (base z)) * R (base z) := by
      simp [mul_sub, sub_mul]
    calc R (base z) * invFac z
        = invFac z * (1 - (base z - z) • R (base z)) * (R (base z) * invFac z) := by
          rw [hL, one_mul]
      _ = invFac z * (R (base z) * ((1 - (base z - z) • R (base z)) * invFac z)) := by
          rw [mul_assoc, ← mul_assoc _ (R (base z)), ← hc, mul_assoc]
      _ = invFac z * R (base z) := by rw [hR, mul_one]
  have hR_ext_agree : ∀ z : ℂ, 0 ≤ z.re → R_ext z = R z := fun z hz ↦ by
    have hz' : -ω₀ ≤ z.re := by linarith
    have hb : base z = z := ite_eq_left hz
    obtain ⟨_, hL, _⟩ := hinv_spec z hz'
    simp only [hb, sub_self, zero_smul, sub_zero, mul_one] at hL
    dsimp only [R_ext]
    rw [hb, hL, mul_one]
  have hR_ext_bound : ∀ z : ℂ, -ω₀ ≤ z.re → ‖R_ext z‖ ≤ 2 * K := fun z hz ↦ by
    calc ‖R_ext z‖ ≤ ‖R (base z)‖ * ‖invFac z‖ := norm_mul_le _ _
      _ ≤ K * 2 := mul_le_mul (hR_bound _ (hbase_re z)) (hinv_spec z hz).2.2 (norm_nonneg _) hK.le
      _ = 2 * K := mul_comm K 2
  have hR_ext_id : ∀ z w : ℂ, -ω₀ ≤ z.re → -ω₀ ≤ w.re →
      R_ext z - R_ext w = (w - z) • (R_ext z * R_ext w) := fun z w hz hw ↦ by
    have hz_eq : invFac z * R (base z) = R_ext z := (hinv_comm z hz).symm
    have hinv_z : invFac z = 1 + (base z - z) • R_ext z := by
      have hL := (hinv_spec z hz).2.1
      rw [mul_sub, mul_one, mul_smul_comm, hz_eq] at hL
      exact eq_add_of_sub_eq hL
    have hinv_w : invFac w = 1 + (base w - w) • R_ext w := by
      have hR := (hinv_spec w hw).1
      rw [sub_mul, one_mul, smul_mul_assoc] at hR
      exact eq_add_of_sub_eq hR
    have hbase_id := hR_id (base z) (base w) (hbase_re z) (hbase_re w)
    have hmul := congrArg (fun L : H →L[ℂ] H ↦ invFac z * L * invFac w) hbase_id
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at hmul
    have hlhs : invFac z * R (base z) * invFac w - invFac z * R (base w) * invFac w =
        R_ext z - R_ext w + ((base w - w) - (base z - z)) • (R_ext z * R_ext w) := by
      have h1 : invFac z * R (base z) * invFac w = R_ext z * invFac w := by rw [hz_eq]
      have h2 : invFac z * R (base w) * invFac w = invFac z * R_ext w := by rw [mul_assoc]
      calc invFac z * R (base z) * invFac w - invFac z * R (base w) * invFac w
          = R_ext z * (1 + (base w - w) • R_ext w) - (1 + (base z - z) • R_ext z) * R_ext w := by
            rw [h1, h2, hinv_w, hinv_z]
        _ = (R_ext z + (base w - w) • (R_ext z * R_ext w)) -
              (R_ext w + (base z - z) • (R_ext z * R_ext w)) := by
            rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
        _ = R_ext z - R_ext w +
              ((base w - w) • (R_ext z * R_ext w) - (base z - z) • (R_ext z * R_ext w)) := by
            abel
        _ = R_ext z - R_ext w + ((base w - w) - (base z - z)) • (R_ext z * R_ext w) := by
            rw [← sub_smul]
    have hrhs : invFac z * (R (base z) * R (base w)) * invFac w = R_ext z * R_ext w := by
      calc invFac z * (R (base z) * R (base w)) * invFac w
          = (invFac z * R (base z)) * (R (base w) * invFac w) := by simp only [mul_assoc]
        _ = R_ext z * R_ext w := by rw [hz_eq]
    rw [hlhs, hrhs] at hmul
    have heq_s : (base w - base z) - ((base w - w) - (base z - z)) = w - z := by ring
    have hsub := eq_sub_of_add_eq hmul
    rw [hsub, ← sub_smul, heq_s]
  -- Shift by `ω = (4 * K)⁻¹`.
  let Tω : C0Semigroup ℂ H :=
    { op := fun t ↦ (Real.exp (ω * t) : ℂ) • T.op t
      op_zero := by simp [T.op_zero]
      op_add := fun s t hs ht ↦ by
        rw [T.op_add s t hs ht, smul_mul_smul_comm, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
      strong_continuous := fun x ↦
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (by fun_prop))).continuousOn.smul (T.strong_continuous x) }
  have hTω_growth : Tω.HasGrowthBound M (a + ω) :=
    ⟨hgrowth.1, fun t ht ↦ by
      change ‖(Real.exp (ω * t) : ℂ) • T.op t‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (ω * t) * ‖T.op t‖
          ≤ Real.exp (ω * t) * (M * Real.exp (a * t)) :=
            mul_le_mul_of_nonneg_left (hgrowth.2 t ht) (Real.exp_pos _).le
        _ = M * (Real.exp (ω * t) * Real.exp (a * t)) := by ring
        _ = M * Real.exp ((a + ω) * t) := by rw [← Real.exp_add]; congr 2; ring⟩
  let Rω : ℂ → H →L[ℂ] H := fun z ↦ R_ext (z - ω)
  have hRω_id : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → Rω z - Rω w = (w - z) • (Rω z * Rω w) := by
    intro z w hz hw
    have h := hR_ext_id (z - ω) (w - ω) (by simp; linarith) (by simp; linarith)
    simpa only [Rω, sub_sub_sub_cancel_right] using h
  have hRω_bound : ∀ z : ℂ, 0 ≤ z.re → ‖Rω z‖ ≤ 2 * K :=
    fun z hz ↦ hR_ext_bound (z - ω) (by simp; linarith)
  have hRω_diff : ∀ z : ℂ, 0 ≤ z.re → HasDerivAt Rω (-(Rω z * Rω z)) z := by
    intro z hz
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ : ℝ := min (ω₀ - ω) (ε / ((2 * K) ^ 3 + 1))
    have hδ : 0 < δ := lt_min (sub_pos.mpr hω_lt) (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
      with h hh hne
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh_re : -ω₀ ≤ (z + h - ω).re := by
      have h1 : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
      have h2 : ‖h‖ < ω₀ - ω := hh.trans_le (min_le_left _ _)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      linarith [(abs_le.mp h1).1, hz, h2]
    have hz_re : -ω₀ ≤ (z - ω).re := by simp; linarith
    have hid := hR_ext_id (z + h - ω) (z - ω) hh_re hz_re
    have hdiff_h : (z - ω) - (z + h - ω) = -h := by ring
    rw [hdiff_h] at hid
    have hslope : h⁻¹ • (Rω (z + h) - Rω z) - -(Rω z * Rω z) =
        -((Rω (z + h) - Rω z) * Rω z) := by
      calc h⁻¹ • (Rω (z + h) - Rω z) - -(Rω z * Rω z)
          = h⁻¹ • (-h • (R_ext (z + h - ω) * R_ext (z - ω))) + R_ext (z - ω) * R_ext (z - ω) := by
            change h⁻¹ • (R_ext (z + h - ω) - R_ext (z - ω)) - -(R_ext (z - ω) * R_ext (z - ω)) = _
            rw [hid, sub_neg_eq_add]
        _ = -(R_ext (z + h - ω) * R_ext (z - ω)) + R_ext (z - ω) * R_ext (z - ω) := by
            rw [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = -((R_ext (z + h - ω) - R_ext (z - ω)) * R_ext (z - ω)) := by
            rw [sub_mul]; abel
    rw [dist_eq_norm, hslope, norm_neg]
    have hnorm_diff : ‖Rω (z + h) - Rω z‖ ≤ ‖h‖ * (2 * K) ^ 2 := by
      dsimp only [Rω]; rw [hid, norm_smul, norm_neg]
      have h1 := norm_mul_le (R_ext (z + h - ω)) (R_ext (z - ω))
      have hb1 := hR_ext_bound (z + h - ω) hh_re
      have hb2 := hR_ext_bound (z - ω) hz_re
      have h2 : ‖R_ext (z + h - ω) * R_ext (z - ω)‖ ≤ (2 * K) ^ 2 := by
        calc ‖R_ext (z + h - ω) * R_ext (z - ω)‖
            ≤ ‖R_ext (z + h - ω)‖ * ‖R_ext (z - ω)‖ := h1
          _ ≤ (2 * K) * (2 * K) := mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
          _ = (2 * K) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg h)
    calc ‖(Rω (z + h) - Rω z) * Rω z‖
        ≤ ‖Rω (z + h) - Rω z‖ * ‖Rω z‖ := norm_mul_le _ _
      _ ≤ (‖h‖ * (2 * K) ^ 2) * (2 * K) :=
          mul_le_mul hnorm_diff (hRω_bound z hz) (norm_nonneg _) (by positivity)
      _ = ‖h‖ * (2 * K) ^ 3 := by ring
      _ < (ε / ((2 * K) ^ 3 + 1)) * ((2 * K) ^ 3 + 1) := by
          gcongr
          · exact hh.trans_le (min_le_right _ _)
          · linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hRω_laplace : ∀ z : ℂ, a + ω < z.re → ∀ x : H, Rω z x = laplaceResolvent Tω z x := by
    intro z hz x
    dsimp only [Rω]
    rw [hR_ext_agree (z - ω) (by simp; linarith),
      hR_laplace (z - ω) (by simp; linarith) x, laplaceResolvent, laplaceResolvent]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [Tω]
    rw [smul_apply, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  obtain ⟨C, hC, hbdd⟩ := gearhart_pruss_bounded Tω hTω_growth (by linarith) (by linarith)
    Rω hRω_laplace hRω_bound hRω_id hRω_diff
  refine ⟨ω, hω, C, hC, fun t ht ↦ ?_⟩
  have h := hbdd t ht
  dsimp only [Tω] at h
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-ω * t)).le
  have hc : Real.exp (-ω * t) * (Real.exp (ω * t) * ‖T.op t‖) = ‖T.op t‖ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  linarith [hm, hc]

end GearhartPruss

end OptimizationDynamics
