/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Gaussian norm content of planar integer configurations

The squared-distance content of a finite anchored configuration equals the
norm of its Gaussian gcd. The proof propagates integer divisibility through
quadratic polarization and the existing Euclidean/Bézout calculus.

These are locally derived identities whose exact external priority remains
unresolved. The Gaussian Euclidean-domain construction is imported from
mathlib. Related software [ju2026a] computes normalized distance signatures;
that reference supplies computational context, not the proofs below.
-/

@[expose] public section

namespace GaussianInt

/-- Nonnegative Gaussian norm, used as the squared Euclidean length. -/
def normNat (z : GaussianInt) : ℕ := z.norm.natAbs

/-- Gcd of the three squared distances from the anchored triangle. -/
def triangleContent (z w : GaussianInt) : ℕ :=
  Nat.gcd (normNat z) (Nat.gcd (normNat w) (normNat (z - w)))

private theorem norm_sub_comm (z w : GaussianInt) : (z - w).norm = (w - z).norm := by
  rw [show z - w = -(w - z) by ring, Zsqrtd.norm_neg]

private theorem twice_dot_dvd {d : ℤ} {z w : GaussianInt}
    (hz : d ∣ z.norm) (hw : d ∣ w.norm) (hdiff : d ∣ (z - w).norm) :
    d ∣ 2 * (z.re * w.re + z.im * w.im) := by
  have h : 2 * (z.re * w.re + z.im * w.im) = z.norm + w.norm - (z - w).norm := by
    simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring
  rw [h]
  exact dvd_sub (dvd_add hz hw) hdiff

private theorem twice_det_dvd {d : ℤ} {z w : GaussianInt}
    (hz : d ∣ z.norm) (hw : d ∣ w.norm) (hdiff : d ∣ (z - w).norm) :
    d ∣ 2 * (z.re * w.im - z.im * w.re) := by
  have hdot := twice_dot_dvd hz hw hdiff
  have hp : d ^ 2 ∣ 4 * (z.norm * w.norm) := by
    exact dvd_mul_of_dvd_right (by simpa [pow_two] using mul_dvd_mul hz hw) 4
  have h : (2 * (z.re * w.im - z.im * w.re)) ^ 2 =
      4 * (z.norm * w.norm) - (2 * (z.re * w.re + z.im * w.im)) ^ 2 := by
    simp only [Zsqrtd.norm]
    ring
  apply (Int.pow_dvd_pow_iff two_ne_zero).mp
  rw [h]
  exact dvd_sub hp (pow_dvd_pow_of_dvd hdot 2)

private theorem norm_sub_mul_dvd {d : ℤ} (z w q : GaussianInt)
    (hz : d ∣ z.norm) (hw : d ∣ w.norm) (hdiff : d ∣ (z - w).norm) :
    d ∣ (z - q * w).norm := by
  have hdot := twice_dot_dvd hz hw hdiff
  have hdet := twice_det_dvd hz hw hdiff
  have h : (z - q * w).norm = z.norm + q.norm * w.norm -
      q.re * (2 * (z.re * w.re + z.im * w.im)) +
      q.im * (2 * (z.re * w.im - z.im * w.re)) := by
    simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [h]
  exact dvd_add (dvd_sub (dvd_add hz (dvd_mul_of_dvd_right hw _))
    (dvd_mul_of_dvd_right hdot _)) (dvd_mul_of_dvd_right hdet _)

private theorem dvd_norm_gcd (d : ℤ) (z w : GaussianInt) :
    d ∣ z.norm → d ∣ w.norm → d ∣ (z - w).norm →
      d ∣ (EuclideanDomain.gcd z w).norm := by
  induction z, w using EuclideanDomain.GCD.induction with
  | H0 w =>
    intro _ hw _
    simpa using hw
  | H1 z w _ ih =>
    intro hz hw hdiff
    rw [EuclideanDomain.gcd_val]
    have hrev : d ∣ (w - z).norm := by rw [norm_sub_comm]; exact hdiff
    have hmod : d ∣ (w % z).norm := by
      simpa only [GaussianInt.mod_def, mul_comm z] using
        norm_sub_mul_dvd w z (w / z) hw hz hrev
    have hnext : d ∣ ((w % z) - z).norm := by
      have h := norm_sub_mul_dvd w z (w / z + 1) hw hz hrev
      convert h using 1
      simp only [GaussianInt.mod_def]
      congr 1
      ring
    exact ih hmod hz hnext

/-- The norm of a Gaussian gcd is the gcd of the anchored squared distances.
This identity does not require integral pairwise distances. -/
@[main_result, original "Gaussian norm-content identity; exact prior occurrence unresolved"]
theorem norm_gcd_eq_triangle_content (z w : GaussianInt) :
    normNat (EuclideanDomain.gcd z w) = triangleContent z w := by
  apply Nat.dvd_antisymm
  · have hn : ∀ a b : GaussianInt, a ∣ b → normNat a ∣ normNat b := by
      intro a b hab
      apply Int.natAbs_dvd_natAbs.mpr
      rcases hab with ⟨c, rfl⟩
      rw [Zsqrtd.norm_mul]
      exact dvd_mul_right _ _
    apply Nat.dvd_gcd
    · exact hn _ _ (EuclideanDomain.gcd_dvd_left z w)
    · apply Nat.dvd_gcd
      · exact hn _ _ (EuclideanDomain.gcd_dvd_right z w)
      · exact hn _ _ (dvd_sub (EuclideanDomain.gcd_dvd_left z w)
          (EuclideanDomain.gcd_dvd_right z w))
  · apply Int.natCast_dvd.mp
    apply dvd_norm_gcd
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))

private theorem norm_sub_linear_dvd {d : ℤ} (a b c q r : GaussianInt)
    (ha : d ∣ a.norm) (hb : d ∣ b.norm) (hc : d ∣ c.norm)
    (hab : d ∣ (a - b).norm) (hac : d ∣ (a - c).norm)
    (hbc : d ∣ (b - c).norm) : d ∣ (q * a + r * b - c).norm := by
  have hqa : d ∣ (q * a).norm := by
    rw [Zsqrtd.norm_mul]
    exact dvd_mul_of_dvd_right ha _
  have hrb : d ∣ (r * b).norm := by
    rw [Zsqrtd.norm_mul]
    exact dvd_mul_of_dvd_right hb _
  have hqab : d ∣ (q * a - b).norm := by
    rw [norm_sub_comm]
    exact norm_sub_mul_dvd b a q hb ha (by rw [norm_sub_comm]; exact hab)
  have hsum : d ∣ (q * a + r * b).norm := by
    simpa only [neg_mul, sub_neg_eq_add] using norm_sub_mul_dvd (q * a) b (-r) hqa hb hqab
  have hqac : d ∣ (q * a - c).norm := by
    rw [norm_sub_comm]
    exact norm_sub_mul_dvd c a q hc ha (by rw [norm_sub_comm]; exact hac)
  have hrbc : d ∣ (r * b - c).norm := by
    rw [norm_sub_comm]
    exact norm_sub_mul_dvd c b r hc hb (by rw [norm_sub_comm]; exact hbc)
  have hid : (q * a + r * b - c).norm =
      (q * a - c).norm + (r * b - c).norm + (q * a + r * b).norm -
        (q * a).norm - (r * b).norm - c.norm := by
    simp only [Zsqrtd.norm, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring
  rw [hid]
  exact dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add hqac hrbc) hsum) hqa) hrb) hc

private theorem norm_sub_gcd_dvd {d : ℤ} (a b c : GaussianInt)
    (ha : d ∣ a.norm) (hb : d ∣ b.norm) (hc : d ∣ c.norm)
    (hab : d ∣ (a - b).norm) (hac : d ∣ (a - c).norm)
    (hbc : d ∣ (b - c).norm) : d ∣ (EuclideanDomain.gcd a b - c).norm := by
  have h := norm_sub_linear_dvd a b c (EuclideanDomain.gcdA a b)
    (EuclideanDomain.gcdB a b) ha hb hc hab hac hbc
  convert h using 1
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  congr 1
  ring

private theorem dvd_norm_fold (d : ℤ) (xs : List GaussianInt) (g : GaussianInt)
    (hg : d ∣ g.norm) (hz : ∀ z ∈ xs, d ∣ z.norm)
    (hp : ∀ z ∈ xs, ∀ w ∈ xs, d ∣ (z - w).norm)
    (hc : ∀ z ∈ xs, d ∣ (g - z).norm) :
    d ∣ (xs.foldl EuclideanDomain.gcd g).norm := by
  induction xs generalizing g with
  | nil => simpa using hg
  | cons z xs ih =>
    have hzn := hz z (by simp)
    have hgz := hc z (by simp)
    simp only [List.foldl_cons]
    apply ih (EuclideanDomain.gcd g z) (dvd_norm_gcd d g z hg hzn hgz)
    · intro w hw
      exact hz w (by simp [hw])
    · intro u hu v hv
      exact hp u (by simp [hu]) v (by simp [hv])
    · intro w hw
      exact norm_sub_gcd_dvd g z w hg hzn (hz w (by simp [hw])) hgz
        (hc w (by simp [hw])) (hp z (by simp) w (by simp [hw]))

private theorem fold_gcd_dvd (xs : List GaussianInt) (g : GaussianInt) :
    xs.foldl EuclideanDomain.gcd g ∣ g ∧
      ∀ z ∈ xs, xs.foldl EuclideanDomain.gcd g ∣ z := by
  induction xs generalizing g with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨hstart, hmem⟩ := ih (EuclideanDomain.gcd g z)
    simp only [List.foldl_cons]
    constructor
    · exact hstart.trans (EuclideanDomain.gcd_dvd_left g z)
    · intro w hw
      rcases List.mem_cons.mp hw with heq | hw
      · rw [heq]
        exact hstart.trans (EuclideanDomain.gcd_dvd_right g z)
      · exact hmem w hw

/-- Squared-distance content, including distances from the origin to every point. -/
def pointContent (points : Finset GaussianInt) : ℕ :=
  points.gcd fun z ↦ Nat.gcd (normNat z) (points.gcd fun w ↦ normNat (z - w))

private theorem normNat_dvd_normNat_of_dvd {a b : GaussianInt} (h : a ∣ b) :
    normNat a ∣ normNat b := by
  apply Int.natAbs_dvd_natAbs.mpr
  rcases h with ⟨c, rfl⟩
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

/-- Gaussian gcd normalization computes the squared-distance content of every
finite integer configuration, including repeated or zero offsets. -/
@[main_result, original "Finite Gaussian norm-content identity; external priority unresolved"]
theorem norm_fold_gcd_eq_content (xs : List GaussianInt) :
    normNat (xs.foldl EuclideanDomain.gcd 0) = pointContent xs.toFinset := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro z hz
    apply Nat.dvd_gcd
    · exact normNat_dvd_normNat_of_dvd ((fold_gcd_dvd xs 0).2 z (List.mem_toFinset.mp hz))
    · apply Finset.dvd_gcd
      intro w hw
      exact normNat_dvd_normNat_of_dvd (dvd_sub
        ((fold_gcd_dvd xs 0).2 z (List.mem_toFinset.mp hz))
        ((fold_gcd_dvd xs 0).2 w (List.mem_toFinset.mp hw)))
  · have hz : ∀ z ∈ xs, pointContent xs.toFinset ∣ normNat z := by
      intro z hmem
      exact (Finset.gcd_dvd (List.mem_toFinset.mpr hmem)).trans (Nat.gcd_dvd_left _ _)
    have hp : ∀ z ∈ xs, ∀ w ∈ xs, pointContent xs.toFinset ∣ normNat (z - w) := by
      intro z hmem w hw
      exact ((Finset.gcd_dvd (List.mem_toFinset.mpr hmem)).trans (Nat.gcd_dvd_right _ _)).trans
        (Finset.gcd_dvd (f := fun v : GaussianInt ↦ normNat (z - v))
          (List.mem_toFinset.mpr hw))
    apply Int.natCast_dvd.mp
    apply dvd_norm_fold _ xs 0
    · simp
    · intro z hmem
      exact Int.natCast_dvd.mpr (hz z hmem)
    · intro z hmem w hw
      exact Int.natCast_dvd.mpr (hp z hmem w hw)
    · intro z hmem
      simpa only [zero_sub, Zsqrtd.norm_neg] using Int.natCast_dvd.mpr (hz z hmem)

end GaussianInt
