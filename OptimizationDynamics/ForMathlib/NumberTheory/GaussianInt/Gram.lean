/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import OptimizationDynamics.ForMathlib.NumberTheory.GaussianInt.Content

/-!
# Integral signed Gram products and squared-distance content

The Gaussian norm-content identity implies that the full finite content,
not just its half, divides every Hermitian product of planar integer offsets.
This supplies integral signed-Gram coordinates using a single reference.
Content scales by the Gaussian norm under common multiplication.

These are algebraic consequences of the norm-content theorem and classical
gcd/norm calculus. No mathematical originality is claimed for this calculus.
The planar assumption matters: integer vectors in three dimensions can have
squared-distance content two and mutual inner product one.
-/

@[expose] public section

namespace GaussianInt

private theorem nat_norm_cast (z : GaussianInt) :
    (normNat z : GaussianInt) = (z.norm : GaussianInt) := by
  have h : (normNat z : ℤ) = z.norm := by
    simp only [normNat, Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg z)]
  exact_mod_cast h

private theorem triangleContent_dvd_product (z w : GaussianInt) :
    (triangleContent z w : GaussianInt) ∣ z * star w := by
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left z w
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right z w
  use a * star b
  calc
    z * star w = (EuclideanDomain.gcd z w * a) * star (EuclideanDomain.gcd z w * b) :=
      congrArg₂ (fun x y : GaussianInt ↦ x * star y) ha hb
    _ = _ := by
      rw [← norm_gcd_eq_triangle_content, nat_norm_cast, Zsqrtd.norm_eq_mul_conj]
      simp only [star_mul]
      ring

/-- The full squared-distance content divides every signed planar Gram product. -/
@[main_result, folklore]
theorem pointContent_dvd_mul_star (s : Finset GaussianInt) {z w : GaussianInt}
    (hz : z ∈ s) (hw : w ∈ s) :
    (pointContent s : GaussianInt) ∣ z * star w := by
  have hzn : pointContent s ∣ normNat z :=
    (Finset.gcd_dvd (f := fun x : GaussianInt ↦ Nat.gcd (normNat x)
      (s.gcd fun y ↦ normNat (x - y))) hz).trans (Nat.gcd_dvd_left _ _)
  have hwn : pointContent s ∣ normNat w :=
    (Finset.gcd_dvd (f := fun x : GaussianInt ↦ Nat.gcd (normNat x)
      (s.gcd fun y ↦ normNat (x - y))) hw).trans (Nat.gcd_dvd_left _ _)
  have hdiff : pointContent s ∣ normNat (z - w) :=
    ((Finset.gcd_dvd (f := fun x : GaussianInt ↦ Nat.gcd (normNat x)
      (s.gcd fun y ↦ normNat (x - y))) hz).trans (Nat.gcd_dvd_right _ _)).trans
        (Finset.gcd_dvd (f := fun y : GaussianInt ↦ normNat (z - y)) hw)
  have ht : pointContent s ∣ triangleContent z w := Nat.dvd_gcd hzn (Nat.dvd_gcd hwn hdiff)
  have hc : (pointContent s : GaussianInt) ∣ (triangleContent z w : GaussianInt) := by
    obtain ⟨d, hd⟩ := ht
    use d
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : GaussianInt)) hd
  exact hc.trans (triangleContent_dvd_product z w)

private theorem normNat_mul (a z : GaussianInt) : normNat (a * z) = normNat a * normNat z := by
  simp [normNat, Zsqrtd.norm_mul, Int.natAbs_mul]

/-- Common Gaussian multiplication scales all squared-distance content by its norm. -/
@[main_result, folklore]
theorem pointContent_image_mul (s : Finset GaussianInt) (a : GaussianInt) :
    pointContent (s.image fun z ↦ a * z) = normNat a * pointContent s := by
  have hsub (z w : GaussianInt) : a * z - a * w = a * (z - w) := by ring
  simp only [pointContent, Finset.gcd_image, Function.comp_def]
  simp_rw [hsub, normNat_mul, Finset.gcd_mul_left]
  simp [Nat.gcd_mul_left, Finset.gcd_mul_left]

end GaussianInt
