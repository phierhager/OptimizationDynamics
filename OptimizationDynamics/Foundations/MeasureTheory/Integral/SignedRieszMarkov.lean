/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import OptimizationDynamics.Meta.Provenance

/-!
# Signed Riesz–Markov–Kakutani Representation Theorem (Jordan–Riesz–Kakutani)

On an arbitrary compact Hausdorff Borel space `[CompactSpace K] [T2Space K] [MeasurableSpace K]
[BorelSpace K]` (with **no** metrizability or separability assumptions), every continuous linear
functional `Λ : StrongDual ℝ C(K, ℝ)` is uniquely represented by a pair of mutually singular
regular finite Borel measures `ν⁺, ν⁻ : Measure K`:

1. **Riesz–Kantorovich Decomposition (`rkPos`, `rkNeg`)**:
   For `0 ≤ f`, define `rkPosFun Λ f := ⨆ (g : C(K, ℝ)) (_ : 0 ≤ g ∧ g ≤ f), Λ g`, extend linearly
   to all `f : C(K, ℝ)` via `rkPos Λ f := rkPosFun Λ f⁺ - rkPosFun Λ f⁻`, and set
   `rkNeg Λ := rkPos Λ - Λ`. Both are positive linear maps `C(K, ℝ) →ₚ[ℝ] ℝ` with exact
   total-variation norm `rkPos Λ 1 + rkNeg Λ 1 = ‖Λ‖`.
2. **Existence (`signed_riesz_markov_kakutani`)**:
   Apply Mathlib's `RealRMK.rieszMeasure` to `rkPos Λ` and `rkNeg Λ` to get regular finite Borel
   measures `ν⁺, ν⁻`. Minimal total variation combined with `SignedMeasure.toJordanDecomposition`
   implies `ν⁺ ⟂ₘ ν⁻` automatically while preserving `Regular ν⁺ ∧ Regular ν⁻`,
   `Λ f = ∫ f dν⁺ - ∫ f dν⁻`, and exact total variation `(ν⁺ univ + ν⁻ univ).toReal = ‖Λ‖`.
3. **Uniqueness (`signed_riesz_markov_unique`)**:
   If `(μ₁⁺, μ₁⁻)` and `(μ₂⁺, μ₂⁻)` are mutually singular regular finite Borel measures
   representing the same `Λ`, then `μ₁⁺ = μ₂⁺ ∧ μ₁⁻ = μ₂⁻` (proved via `Measure.Regular`
   additivity, `Measure.ext_of_integral_eq_on_compactlySupported`, and mutual singularity).
4. **Positive-Cone Corollary (`pos_strongDual_riesz_measure`)**:
   If `∀ f ≥ 0, 0 ≤ Λ f`, then there exists a unique regular finite Borel measure `μ` representing
   `Λ` with `(μ univ).toReal = ‖Λ‖`.

## References
* Standard textbook statement: W. Rudin, *Real and Complex Analysis*, Theorem 6.19, and
  G. B. Folland, *Real Analysis*, Theorem 7.17 (not yet listed in `docs/references.bib`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal CompactlySupported

namespace OptimizationDynamics.Foundations.MeasureTheory.SignedRieszMarkov

/-! ### Part 1: Lattice & Positive/Negative Parts on `C(K, ℝ)` -/

section Lattice

variable {K : Type*} [TopologicalSpace K]

/-- Pointwise positive part `f⁺(x) = max (f x) 0` of a continuous real function. -/
def posPartC (f : C(K, ℝ)) : C(K, ℝ) := f ⊔ 0

/-- Pointwise negative part `f⁻(x) = max (-f x) 0` of a continuous real function. -/
def negPartC (f : C(K, ℝ)) : C(K, ℝ) := (-f) ⊔ 0

lemma posPartC_apply (f : C(K, ℝ)) (x : K) : posPartC f x = max (f x) 0 := rfl
lemma negPartC_apply (f : C(K, ℝ)) (x : K) : negPartC f x = max (-f x) 0 := rfl

lemma posPartC_nonneg (f : C(K, ℝ)) : 0 ≤ posPartC f := fun x ↦ le_max_right (f x) 0
lemma negPartC_nonneg (f : C(K, ℝ)) : 0 ≤ negPartC f := fun x ↦ le_max_right (-f x) 0

lemma posPartC_sub_negPartC (f : C(K, ℝ)) : posPartC f - negPartC f = f := by
  ext x; change max (f x) 0 - max (-f x) 0 = f x
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Pointwise absolute value `f⁺ + f⁻` in `C(K, ℝ)`. -/
def absC (f : C(K, ℝ)) : C(K, ℝ) := posPartC f + negPartC f

lemma absC_apply (f : C(K, ℝ)) (x : K) : absC f x = |f x| := by
  change max (f x) 0 + max (-f x) 0 = |f x|
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

lemma posPartC_of_nonneg {f : C(K, ℝ)} (hf : 0 ≤ f) : posPartC f = f := by
  ext x; exact max_eq_left (hf x)

lemma negPartC_of_nonneg {f : C(K, ℝ)} (hf : 0 ≤ f) : negPartC f = 0 := by
  ext x; exact max_eq_right (neg_nonpos.mpr (hf x))

lemma absC_le_norm_const [CompactSpace K] (f : C(K, ℝ)) :
    absC f ≤ ‖f‖ • (1 : C(K, ℝ)) := fun x ↦ by
  change absC f x ≤ ‖f‖ * 1
  rw [absC_apply, mul_one]; exact f.norm_coe_le_norm x

/-- Riesz decomposition lemma in `C(K, ℝ)`: if `0 ≤ g ≤ f₁ + f₂` with `f₁, f₂ ≥ 0`, then
`g = g₁ + g₂` with `0 ≤ g₁ ≤ f₁` and `0 ≤ g₂ ≤ f₂`. -/
lemma riesz_decomp_continuous {f₁ f₂ g : C(K, ℝ)}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hg0 : 0 ≤ g) (hg : g ≤ f₁ + f₂) :
    ∃ g₁ g₂ : C(K, ℝ), 0 ≤ g₁ ∧ g₁ ≤ f₁ ∧ 0 ≤ g₂ ∧ g₂ ≤ f₂ ∧ g = g₁ + g₂ := by
  let g₁ : C(K, ℝ) := g ⊓ f₁
  let g₂ : C(K, ℝ) := g - g₁
  refine ⟨g₁, g₂, fun x ↦ le_min (hg0 x) (hf₁ x), fun x ↦ min_le_right _ _,
    fun x ↦ sub_nonneg.mpr (min_le_left _ _), fun x ↦ ?_, by ext x; simp [g₂]⟩
  change g x - min (g x) (f₁ x) ≤ f₂ x
  rcases le_total (g x) (f₁ x) with h | h
  · rw [min_eq_left h, sub_self]; exact hf₂ x
  · rw [min_eq_right h]; have hgx : g x ≤ f₁ x + f₂ x := hg x; linarith

end Lattice

/-! ### Part 2: Riesz–Kantorovich Decomposition of `StrongDual ℝ C(K, ℝ)` -/

section RieszKantorovich

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Supremum defining `Λ⁺(f)` on the positive cone `f ≥ 0` in `C(K, ℝ)`. -/
noncomputable def rkPosFun (Λ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ Λ g = r}

omit [CompactSpace K] in
private lemma rkSet_nonempty (Λ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ Λ g = r}.Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero Λ⟩

private lemma rkSet_bddAbove (Λ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (_hf : 0 ≤ f) :
    BddAbove {r : ℝ | ∃ g : C(K, ℝ), 0 ≤ g ∧ g ≤ f ∧ Λ g = r} := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hnorm : ‖g‖ ≤ ‖f‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
      have h0 : 0 ≤ g x := hg0 x; have hf' : g x ≤ f x := hgf x
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hf'.trans ((le_abs_self (f x)).trans (f.norm_coe_le_norm x))
  exact (le_abs_self (Λ g)).trans
    ((Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg Λ)))

lemma rkPosFun_nonneg (Λ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    0 ≤ rkPosFun Λ f :=
  le_csSup (rkSet_bddAbove Λ hf) ⟨0, le_rfl, hf, map_zero Λ⟩

lemma le_rkPosFun (Λ : StrongDual ℝ C(K, ℝ)) {f g : C(K, ℝ)}
    (hg0 : 0 ≤ g) (hgf : g ≤ f) : Λ g ≤ rkPosFun Λ f :=
  le_csSup (rkSet_bddAbove Λ (hg0.trans hgf)) ⟨g, hg0, hgf, rfl⟩

lemma rkPosFun_le_norm (Λ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    rkPosFun Λ f ≤ ‖Λ‖ * ‖f‖ := by
  refine csSup_le (rkSet_nonempty Λ hf) ?_
  rintro _ ⟨g, hg0, hgf, rfl⟩
  have hnorm : ‖g‖ ≤ ‖f‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
      have h0 : 0 ≤ g x := hg0 x; have hf' : g x ≤ f x := hgf x
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hf'.trans ((le_abs_self (f x)).trans (f.norm_coe_le_norm x))
  exact (le_abs_self (Λ g)).trans
    ((Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg Λ)))

lemma rkPosFun_zero (Λ : StrongDual ℝ C(K, ℝ)) : rkPosFun Λ 0 = 0 :=
  le_antisymm (by simpa using rkPosFun_le_norm Λ le_rfl) (rkPosFun_nonneg Λ le_rfl)

lemma rkPosFun_add (Λ : StrongDual ℝ C(K, ℝ)) {f₁ f₂ : C(K, ℝ)}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    rkPosFun Λ (f₁ + f₂) = rkPosFun Λ f₁ + rkPosFun Λ f₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (rkSet_nonempty Λ ((fun x ↦ add_nonneg (hf₁ x) (hf₂ x)))) ?_
    rintro _ ⟨g, hg0, hg, rfl⟩
    obtain ⟨g₁, g₂, h10, h1f, h20, h2f, rfl⟩ := riesz_decomp_continuous hf₁ hf₂ hg0 hg
    rw [map_add]
    exact add_le_add (le_rkPosFun Λ h10 h1f) (le_rkPosFun Λ h20 h2f)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨g₁, h10, h1f, rfl⟩, hgt₁⟩ :=
      exists_lt_of_lt_csSup (rkSet_nonempty Λ hf₁)
        (show rkPosFun Λ f₁ - ε / 2 < rkPosFun Λ f₁ by
        linarith)
    obtain ⟨_, ⟨g₂, h20, h2f, rfl⟩, hgt₂⟩ :=
      exists_lt_of_lt_csSup (rkSet_nonempty Λ hf₂)
        (show rkPosFun Λ f₂ - ε / 2 < rkPosFun Λ f₂ by
        linarith)
    have hle : Λ g₁ + Λ g₂ ≤ rkPosFun Λ (f₁ + f₂) := by
      rw [← map_add]
      exact le_rkPosFun Λ (fun x ↦ add_nonneg (h10 x) (h20 x))
        (fun x ↦ add_le_add (h1f x) (h2f x))
    linarith

lemma rkPosFun_smul (Λ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C(K, ℝ)} (hf : 0 ≤ f) :
    rkPosFun Λ (c • f) = c * rkPosFun Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [rkPosFun_zero]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (rkSet_nonempty Λ ((fun x ↦ mul_nonneg hc (hf x)))) ?_
      rintro _ ⟨g, hg0, hgf, rfl⟩
      have h1 : 0 ≤ c⁻¹ • g := (fun x ↦ mul_nonneg (inv_nonneg.mpr hc) (hg0 x))
      have h2 : c⁻¹ • g ≤ f := fun x ↦ by
        change c⁻¹ * g x ≤ f x
        have := mul_le_mul_of_nonneg_left (hgf x) (inv_nonneg.mpr hc)
        change c⁻¹ * g x ≤ c⁻¹ * (c * f x) at this
        rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
      have hle := mul_le_mul_of_nonneg_left (le_rkPosFun Λ h1 h2) hc
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hle
      exact hle
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨g, hg0, hgf, rfl⟩, hgt⟩ :=
        exists_lt_of_lt_csSup (rkSet_nonempty Λ hf)
          (show rkPosFun Λ f - ε / c < rkPosFun Λ f by linarith [div_pos hε hc_pos])
      have hle : c * Λ g ≤ rkPosFun Λ (c • f) := by
        rw [← smul_eq_mul, ← map_smul]
        exact le_rkPosFun Λ (fun x ↦ mul_nonneg hc (hg0 x))
          (fun x ↦ mul_le_mul_of_nonneg_left (hgf x) hc)
      have hmul : c * (rkPosFun Λ f - ε / c) < c * Λ g :=
        mul_lt_mul_of_pos_left hgt hc_pos
      rw [mul_sub, mul_div_cancel₀ _ hc_pos.ne'] at hmul
      linarith

/-- Riesz–Kantorovich positive part `Λ⁺ : C(K, ℝ) →ₚ[ℝ] ℝ` of `Λ : StrongDual ℝ C(K, ℝ)`. -/
noncomputable def rkPos (Λ : StrongDual ℝ C(K, ℝ)) : C(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := rkPosFun Λ (posPartC f) - rkPosFun Λ (negPartC f)
  map_add' f₁ f₂ := by
    have hsplit : ∀ a b c d : C(K, ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        a - b = c - d → rkPosFun Λ a - rkPosFun Λ b = rkPosFun Λ c - rkPosFun Λ d :=
      fun a b c d ha hb hc hd heq ↦ by
        have hsum : a + d = c + b := by
          ext x; have h := congrFun (congrArg DFunLike.coe heq) x
          change a x - b x = c x - d x at h; change a x + d x = c x + b x; linarith
        have := congrArg (rkPosFun Λ) hsum
        rw [rkPosFun_add Λ ha hd, rkPosFun_add Λ hc hb] at this; linarith
    have heq : posPartC (f₁ + f₂) - negPartC (f₁ + f₂) =
        (posPartC f₁ + posPartC f₂) - (negPartC f₁ + negPartC f₂) := by
      rw [posPartC_sub_negPartC, eq_sub_iff_add_eq]
      ext x
      have h1 := congrFun (congrArg DFunLike.coe (posPartC_sub_negPartC f₁)) x
      have h2 := congrFun (congrArg DFunLike.coe (posPartC_sub_negPartC f₂)) x
      change posPartC f₁ x - negPartC f₁ x = f₁ x at h1
      change posPartC f₂ x - negPartC f₂ x = f₂ x at h2
      change (f₁ x + f₂ x) + (negPartC f₁ x + negPartC f₂ x) = (posPartC f₁ x + posPartC f₂ x)
      linarith
    have := hsplit _ _ _ _ (posPartC_nonneg _) (negPartC_nonneg _)
      (show 0 ≤ posPartC f₁ + posPartC f₂ from fun x ↦
        add_nonneg (posPartC_nonneg f₁ x) (posPartC_nonneg f₂ x))
      (show 0 ≤ negPartC f₁ + negPartC f₂ from fun x ↦
        add_nonneg (negPartC_nonneg f₁ x) (negPartC_nonneg f₂ x)) heq
    rw [this, rkPosFun_add Λ (posPartC_nonneg _) (posPartC_nonneg _),
        rkPosFun_add Λ (negPartC_nonneg _) (negPartC_nonneg _)]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · have hp : posPartC (c • f) = c • posPartC f := by
        ext x; change max (c * f x) 0 = c * max (f x) 0
        rw [mul_max_of_nonneg (f x) 0 hc, mul_zero]
      have hn : negPartC (c • f) = c • negPartC f := by
        ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
        rw [show -(c * f x) = c * (-f x) by ring]
        rw [mul_max_of_nonneg (-f x) 0 hc, mul_zero]
      rw [hp, hn, rkPosFun_smul Λ hc (posPartC_nonneg f),
          rkPosFun_smul Λ hc (negPartC_nonneg f)]; ring
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have hp : posPartC (c • f) = (-c) • negPartC f := by
        ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
        rw [show c * f x = (-c) * (-f x) by ring]
        rw [mul_max_of_nonneg (-f x) 0 hnc, mul_zero]
      have hn : negPartC (c • f) = (-c) • posPartC f := by
        ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
        rw [show -(c * f x) = (-c) * f x by ring]
        rw [mul_max_of_nonneg (f x) 0 hnc, mul_zero]
      rw [hp, hn, rkPosFun_smul Λ hnc (negPartC_nonneg f),
          rkPosFun_smul Λ hnc (posPartC_nonneg f)]; ring
  monotone' f₁ f₂ hle := by
    have hdiff : 0 ≤ f₂ - f₁ := fun x ↦ sub_nonneg.mpr (hle x)
    have hsub : rkPosFun Λ (posPartC f₂) - rkPosFun Λ (negPartC f₂) -
        (rkPosFun Λ (posPartC f₁) - rkPosFun Λ (negPartC f₁)) = rkPosFun Λ (f₂ - f₁) := by
      have heq : posPartC f₂ + negPartC f₁ = (f₂ - f₁) + (posPartC f₁ + negPartC f₂) := by
        ext x
        have h1 := congrFun (congrArg DFunLike.coe (posPartC_sub_negPartC f₁)) x
        have h2 := congrFun (congrArg DFunLike.coe (posPartC_sub_negPartC f₂)) x
        change posPartC f₁ x - negPartC f₁ x = f₁ x at h1
        change posPartC f₂ x - negPartC f₂ x = f₂ x at h2
        change posPartC f₂ x + negPartC f₁ x = (f₂ x - f₁ x) + (posPartC f₁ x + negPartC f₂ x)
        linarith
      have := congrArg (rkPosFun Λ) heq
      rw [rkPosFun_add Λ (posPartC_nonneg _) (negPartC_nonneg _),
          rkPosFun_add Λ hdiff (show 0 ≤ posPartC f₁ + negPartC f₂ from fun x ↦
            add_nonneg (posPartC_nonneg f₁ x) (negPartC_nonneg f₂ x)),
          rkPosFun_add Λ (posPartC_nonneg _) (negPartC_nonneg _)] at this
      linarith
    linarith [rkPosFun_nonneg Λ hdiff]

lemma rkPos_of_nonneg (Λ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    rkPos Λ f = rkPosFun Λ f := by
  change rkPosFun Λ (posPartC f) - rkPosFun Λ (negPartC f) = rkPosFun Λ f
  rw [posPartC_of_nonneg hf, negPartC_of_nonneg hf, rkPosFun_zero, sub_zero]

lemma le_rkPos (Λ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    Λ f ≤ rkPos Λ f := by
  rw [rkPos_of_nonneg Λ hf]; exact le_rkPosFun Λ hf le_rfl

/-- Riesz–Kantorovich negative part `Λ⁻ := Λ⁺ - Λ : C(K, ℝ) →ₚ[ℝ] ℝ`. -/
noncomputable def rkNeg (Λ : StrongDual ℝ C(K, ℝ)) : C(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := rkPos Λ f - Λ f
  map_add' f₁ f₂ := by rw [map_add, map_add]; ring
  map_smul' c f := by simp only [RingHom.id_apply, map_smul, smul_eq_mul]; ring
  monotone' f₁ f₂ hle := by
    have h := le_rkPos Λ (show 0 ≤ f₂ - f₁ from fun x ↦ sub_nonneg.mpr (hle x))
    rw [map_sub, map_sub] at h; linarith

lemma rkPos_sub_rkNeg (Λ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    Λ f = rkPos Λ f - rkNeg Λ f := by
  change Λ f = rkPos Λ f - (rkPos Λ f - Λ f); ring

/-- Exact total-variation norm identity for the Riesz–Kantorovich decomposition:
`Λ⁺ 1 + Λ⁻ 1 = ‖Λ‖`. -/
theorem rkPos_add_rkNeg_one_eq_norm (Λ : StrongDual ℝ C(K, ℝ)) :
    rkPos Λ 1 + rkNeg Λ 1 = ‖Λ‖ := by
  refine le_antisymm ?_ ?_
  · -- Lower bound on `‖Λ‖`: given `ε > 0`, pick `g ∈ [0, 1]` with `Λ g > Λ⁺ 1 - ε`, test `2g - 1`.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨g, hg0, hg1, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (rkSet_nonempty Λ (show (0 : C(K, ℝ)) ≤ 1 from fun _ ↦ zero_le_one))
        (show rkPosFun Λ 1 - ε / 2 < rkPosFun Λ 1 by linarith)
    let h : C(K, ℝ) := (2 : ℝ) • g - 1
    have hh_norm : ‖h‖ ≤ 1 := (ContinuousMap.norm_le h zero_le_one).mpr fun x ↦ by
      change |2 * g x - 1| ≤ 1
      have h0 : 0 ≤ g x := hg0 x; have h1 : g x ≤ 1 := hg1 x
      rw [abs_le]; constructor <;> linarith
    have hval : Λ h = 2 * Λ g - Λ 1 := by
      dsimp [h]; rw [map_sub, map_smul, smul_eq_mul]
    have hbd : Λ h ≤ ‖Λ‖ :=
      (le_abs_self (Λ h)).trans ((Λ.le_opNorm h).trans (by
        calc ‖Λ‖ * ‖h‖ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hh_norm (norm_nonneg Λ)
          _ = ‖Λ‖ := mul_one _))
    have h1eq : rkPos Λ 1 + rkNeg Λ 1 = 2 * rkPosFun Λ 1 - Λ 1 := by
      change rkPos Λ 1 + (rkPos Λ 1 - Λ 1) = _
      rw [rkPos_of_nonneg Λ (fun _ ↦ zero_le_one)]; ring
    linarith
  · -- Upper bound on `‖Λ‖`: `|Λ f| ≤ Λ⁺ |f| + Λ⁻ |f| ≤ (Λ⁺ 1 + Λ⁻ 1) * ‖f‖`.
    have hnn : 0 ≤ rkPos Λ 1 + rkNeg Λ 1 :=
      add_nonneg (map_nonneg (rkPos Λ) (fun _ ↦ zero_le_one))
        (map_nonneg (rkNeg Λ) (fun _ ↦ zero_le_one))
    refine ContinuousLinearMap.opNorm_le_bound Λ hnn fun f ↦ ?_
    rw [Real.norm_eq_abs, rkPos_sub_rkNeg Λ f]
    have hp_le : |rkPos Λ f| ≤ rkPos Λ (absC f) := by
      rw [abs_le]; constructor
      · have h : rkPos Λ (-absC f) ≤ rkPos Λ f :=
          (rkPos Λ).monotone' (show -absC f ≤ f from fun x ↦ by
            change -absC f x ≤ f x; rw [absC_apply]; exact neg_abs_le (f x))
        rw [map_neg] at h; exact h
      · exact (rkPos Λ).monotone' (show f ≤ absC f from fun x ↦ by
          change f x ≤ absC f x; rw [absC_apply]; exact le_abs_self (f x))
    have hn_le : |rkNeg Λ f| ≤ rkNeg Λ (absC f) := by
      rw [abs_le]; constructor
      · have h : rkNeg Λ (-absC f) ≤ rkNeg Λ f :=
          (rkNeg Λ).monotone' (show -absC f ≤ f from fun x ↦ by
            change -absC f x ≤ f x; rw [absC_apply]; exact neg_abs_le (f x))
        rw [map_neg] at h; exact h
      · exact (rkNeg Λ).monotone' (show f ≤ absC f from fun x ↦ by
          change f x ≤ absC f x; rw [absC_apply]; exact le_abs_self (f x))
    have h1 : rkPos Λ (absC f) ≤ rkPos Λ 1 * ‖f‖ := by
      have h : rkPos Λ (absC f) ≤ rkPos Λ (‖f‖ • (1 : C(K, ℝ))) :=
        (rkPos Λ).monotone' (absC_le_norm_const f)
      rw [map_smul, smul_eq_mul, mul_comm] at h; exact h
    have h2 : rkNeg Λ (absC f) ≤ rkNeg Λ 1 * ‖f‖ := by
      have h : rkNeg Λ (absC f) ≤ rkNeg Λ (‖f‖ • (1 : C(K, ℝ))) :=
        (rkNeg Λ).monotone' (absC_le_norm_const f)
      rw [map_smul, smul_eq_mul, mul_comm] at h; exact h
    linarith [abs_sub (rkPos Λ f) (rkNeg Λ f)]

end RieszKantorovich

/-! ### Part 3: Regularity Helpers and Signed Riesz–Markov–Kakutani Theorem -/

section SignedRMK

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-- On a compact space, view `C(K, ℝ) →ₚ[ℝ] ℝ` as `C_c(K, ℝ) →ₚ[ℝ] ℝ`. -/
private def toCompactlySupportedPos (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) : C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := Λ f.toContinuousMap
  map_add' f g := map_add Λ f.toContinuousMap g.toContinuousMap
  map_smul' c f := map_smul Λ c f.toContinuousMap
  monotone' _ _ h := Λ.monotone h

/-- On a compact space, every continuous function has compact support. -/
private def ofContinuous (f : C(K, ℝ)) : C_c(K, ℝ) :=
  ⟨f, HasCompactSupport.of_compactSpace f⟩

/-- A finite sum of two regular Borel measures is regular. -/
private lemma regular_add {μ ν : Measure K} [μ.Regular] [ν.Regular] :
    (μ + ν).Regular := by
  have hfin_comp : IsFiniteMeasureOnCompacts (μ + ν) := inferInstance
  have houter : (μ + ν).OuterRegular := ⟨fun A hA r hr ↦ by
    have hlt : μ A + ν A < r := hr
    have hr_ne : μ A + ν A ≠ ⊤ := ne_top_of_lt hlt
    have hμ_nt : μ A ≠ ⊤ := ne_top_of_le_ne_top hr_ne le_self_add
    have hν_nt : ν A ≠ ⊤ := ne_top_of_le_ne_top hr_ne le_add_self
    have hε : 0 < (r - (μ A + ν A)) / 2 :=
      ENNReal.div_pos (tsub_pos_of_lt hlt).ne' (by norm_num)
    obtain ⟨U₁, hAU₁, hU₁_o, hU₁_lt⟩ :=
      Measure.OuterRegular.outerRegular hA (μ A + (r - (μ A + ν A)) / 2)
        (ENNReal.lt_add_right hμ_nt hε.ne')
    obtain ⟨U₂, hAU₂, hU₂_o, hU₂_lt⟩ :=
      Measure.OuterRegular.outerRegular hA (ν A + (r - (μ A + ν A)) / 2)
        (ENNReal.lt_add_right hν_nt hε.ne')
    refine ⟨U₁ ∩ U₂, subset_inter hAU₁ hAU₂, hU₁_o.inter hU₂_o, ?_⟩
    rw [Measure.add_apply]
    calc μ (U₁ ∩ U₂) + ν (U₁ ∩ U₂)
        ≤ μ U₁ + ν U₂ := add_le_add (measure_mono inter_subset_left)
            (measure_mono inter_subset_right)
      _ < (μ A + (r - (μ A + ν A)) / 2) + (ν A + (r - (μ A + ν A)) / 2) :=
            ENNReal.add_lt_add hU₁_lt hU₂_lt
      _ = (μ A + ν A) + (r - (μ A + ν A)) := by
            rw [show (μ A + (r - (μ A + ν A)) / 2) + (ν A + (r - (μ A + ν A)) / 2) =
              (μ A + ν A) + ((r - (μ A + ν A)) / 2 + (r - (μ A + ν A)) / 2) by ring]
            congr 1; exact ENNReal.add_halves _
      _ = r := add_tsub_cancel_of_le hlt.le⟩
  have hinner : Measure.InnerRegularWRT (μ + ν) IsCompact IsOpen := fun U hU r hr ↦ by
    have hlt : r < μ U + ν U := hr
    have h1 : ∃ a ≤ μ U, ∃ b ≤ ν U, r < a + b ∧ (0 < μ U → a < μ U) ∧ (0 < ν U → b < ν U) := by
      by_cases hμ0 : μ U = 0
      · by_cases hν0 : ν U = 0
        · simp [hμ0, hν0] at hlt
        · rw [hμ0, zero_add] at hlt
          obtain ⟨b, hrb, hbν⟩ := exists_between hlt
          exact ⟨0, zero_le, b, hbν.le, by rwa [zero_add], fun h ↦ absurd h (by simp [hμ0]),
            fun _ ↦ hbν⟩
      · by_cases hν0 : ν U = 0
        · rw [hν0, add_zero] at hlt
          obtain ⟨a, hra, haμ⟩ := exists_between hlt
          exact ⟨a, haμ.le, 0, zero_le, by rwa [add_zero], fun _ ↦ haμ,
            fun h ↦ absurd h (by simp [hν0])⟩
        · have hμp : 0 < μ U := pos_iff_ne_zero.mpr hμ0
          have hνp : 0 < ν U := pos_iff_ne_zero.mpr hν0
          have hμs : μ U = ⨆ (a : {x : ℝ≥0∞ // x < μ U}), a.1 :=
            le_antisymm (le_of_forall_lt fun x hx ↦ by
              obtain ⟨y, hxy, hyμ⟩ := exists_between hx
              exact hxy.trans_le (le_iSup (fun a : {z : ℝ≥0∞ // z < μ U} ↦ a.1) ⟨y, hyμ⟩))
              (iSup_le fun a ↦ a.2.le)
          have hνs : ν U = ⨆ (b : {y : ℝ≥0∞ // y < ν U}), b.1 :=
            le_antisymm (le_of_forall_lt fun y hy ↦ by
              obtain ⟨z, hyz, hzν⟩ := exists_between hy
              exact hyz.trans_le (le_iSup (fun b : {w : ℝ≥0∞ // w < ν U} ↦ b.1) ⟨z, hzν⟩))
              (iSup_le fun b ↦ b.2.le)
          have : Nonempty {x : ℝ≥0∞ // x < μ U} := ⟨⟨0, hμp⟩⟩
          have : Nonempty {y : ℝ≥0∞ // y < ν U} := ⟨⟨0, hνp⟩⟩
          by_contra hnone; push Not at hnone
          have hle : μ U + ν U ≤ r := by
            rw [hμs, hνs, ENNReal.iSup_add]
            refine iSup_le fun a ↦ ?_
            rw [ENNReal.add_iSup]
            exact iSup_le fun b ↦ le_of_not_gt fun hgt ↦
              not_lt_of_ge (hnone a.1 a.2.le b.1 b.2.le hgt (fun _ ↦ a.2)).2 b.2
          exact not_lt_of_ge hle hlt
    obtain ⟨a, _, b, _, hab, ha_lt, hb_lt⟩ := h1
    have hex1 : ∃ K₁ ⊆ U, IsCompact K₁ ∧ a ≤ μ K₁ := by
      by_cases hμ0 : μ U = 0
      · have ha0 : a = 0 := nonpos_iff_eq_zero.mp (by rwa [← hμ0])
        exact ⟨∅, empty_subset _, isCompact_empty, by simp [ha0]⟩
      · obtain ⟨K₁, hK₁U, hK₁c, hK₁gt⟩ :=
          Measure.Regular.innerRegular hU a (ha_lt (pos_iff_ne_zero.mpr hμ0))
        exact ⟨K₁, hK₁U, hK₁c, hK₁gt.le⟩
    have hex2 : ∃ K₂ ⊆ U, IsCompact K₂ ∧ b ≤ ν K₂ := by
      by_cases hν0 : ν U = 0
      · have hb0 : b = 0 := nonpos_iff_eq_zero.mp (by rwa [← hν0])
        exact ⟨∅, empty_subset _, isCompact_empty, by simp [hb0]⟩
      · obtain ⟨K₂, hK₂U, hK₂c, hK₂gt⟩ :=
          Measure.Regular.innerRegular hU b (hb_lt (pos_iff_ne_zero.mpr hν0))
        exact ⟨K₂, hK₂U, hK₂c, hK₂gt.le⟩
    obtain ⟨K₁, hK₁U, hK₁c, hK₁ge⟩ := hex1
    obtain ⟨K₂, hK₂U, hK₂c, hK₂ge⟩ := hex2
    refine ⟨K₁ ∪ K₂, union_subset hK₁U hK₂U, hK₁c.union hK₂c, ?_⟩
    rw [Measure.add_apply]
    exact lt_of_lt_of_le hab (add_le_add
      (hK₁ge.trans (measure_mono subset_union_left))
      (hK₂ge.trans (measure_mono subset_union_right)))
  exact { toIsFiniteMeasureOnCompacts := hfin_comp
          toOuterRegular := houter
          innerRegular := hinner }

/-- **Uniqueness for Signed Riesz–Markov–Kakutani**: if `(μ₁⁺, μ₁⁻)` and `(μ₂⁺, μ₂⁻)` are
mutually singular regular finite Borel measures representing the same linear functional on
`C(K, ℝ)`, then `μ₁⁺ = μ₂⁺ ∧ μ₁⁻ = μ₂⁻` ([rudin1987]). This differs from the complex statement
by specializing to real-valued functionals represented as `ν⁺ - ν⁻`. -/
@[main_result, cite rudin1987 "Theorem 6.19 (Uniqueness)" (relation := adapted)]
theorem signed_riesz_markov_unique
    {μ₁p μ₁m μ₂p μ₂m : Measure K}
    [IsFiniteMeasure μ₁p] [IsFiniteMeasure μ₁m] [IsFiniteMeasure μ₂p] [IsFiniteMeasure μ₂m]
    [μ₁p.Regular] [μ₁m.Regular] [μ₂p.Regular] [μ₂m.Regular]
    (h1 : μ₁p ⟂ₘ μ₁m) (h2 : μ₂p ⟂ₘ μ₂m)
    (heq : ∀ f : C(K, ℝ),
      ∫ x, f x ∂μ₁p - ∫ x, f x ∂μ₁m = ∫ x, f x ∂μ₂p - ∫ x, f x ∂μ₂m) :
    μ₁p = μ₂p ∧ μ₁m = μ₂m := by
  have : (μ₁p + μ₂m).Regular := regular_add
  have : (μ₂p + μ₁m).Regular := regular_add
  have hsum_eq : μ₁p + μ₂m = μ₂p + μ₁m := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have hi : ∀ (ν : Measure K) [IsFiniteMeasure ν],
        Integrable (f : K → ℝ) ν := fun ν _ ↦
      f.toContinuousMap.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add_measure (hi μ₁p) (hi μ₂m), integral_add_measure (hi μ₂p) (hi μ₁m)]
    have hf := heq f.toContinuousMap
    change ∫ x, f x ∂μ₁p - ∫ x, f x ∂μ₁m = ∫ x, f x ∂μ₂p - ∫ x, f x ∂μ₂m at hf
    linarith
  -- Deduce `μ₁p = μ₂p` and `μ₁m = μ₂m` from mutual singularity!
  obtain ⟨A, hAm, h1p_A, h1m_Ac⟩ := h1
  obtain ⟨B, hBm, h2p_B, h2m_Bc⟩ := h2
  have hle_p' : ∀ s : Set K, MeasurableSet s → μ₁p s ≤ μ₂p s := fun s _ ↦ by
    have h0 : μ₁p (s ∩ A) = 0 := measure_mono_null inter_subset_right h1p_A
    have hsplit : μ₁p (s ∩ A) + μ₁p (s \ A) = μ₁p s := measure_inter_add_sdiff s hAm
    calc μ₁p s = μ₁p (s \ A) := by rw [h0, zero_add] at hsplit; exact hsplit.symm
      _ ≤ (μ₁p + μ₂m) (s \ A) := by rw [Measure.add_apply]; exact le_self_add
      _ = (μ₂p + μ₁m) (s \ A) := by rw [hsum_eq]
      _ = μ₂p (s \ A) := by
          rw [Measure.add_apply, measure_mono_null (fun _ (hx : _ ∈ s \ A) ↦ hx.2) h1m_Ac, add_zero]
      _ ≤ μ₂p s := measure_mono Set.sdiff_subset
  have hge_p' : ∀ s : Set K, MeasurableSet s → μ₂p s ≤ μ₁p s := fun s _ ↦ by
    have h0 : μ₂p (s ∩ B) = 0 := measure_mono_null inter_subset_right h2p_B
    have hsplit : μ₂p (s ∩ B) + μ₂p (s \ B) = μ₂p s := measure_inter_add_sdiff s hBm
    calc μ₂p s = μ₂p (s \ B) := by rw [h0, zero_add] at hsplit; exact hsplit.symm
      _ ≤ (μ₂p + μ₁m) (s \ B) := by rw [Measure.add_apply]; exact le_self_add
      _ = (μ₁p + μ₂m) (s \ B) := by rw [← hsum_eq]
      _ = μ₁p (s \ B) := by
          rw [Measure.add_apply, measure_mono_null (fun _ (hx : _ ∈ s \ B) ↦ hx.2) h2m_Bc, add_zero]
      _ ≤ μ₁p s := measure_mono Set.sdiff_subset
  have hp_eq : μ₁p = μ₂p := Measure.ext fun s hs ↦ le_antisymm (hle_p' s hs) (hge_p' s hs)
  have hm_eq : μ₁m = μ₂m := Measure.ext fun s hs ↦ by
    have := congrArg (fun m : Measure K ↦ m s) hsum_eq
    rw [hp_eq, Measure.add_apply, Measure.add_apply] at this
    exact (ENNReal.add_right_inj (measure_ne_top μ₂p s)).mp this.symm
  exact ⟨hp_eq, hm_eq⟩

/-- **Signed Riesz–Markov–Kakutani Representation Theorem (Jordan–Riesz–Kakutani)**:
on any compact Hausdorff Borel space `K` (no metrizability or separability assumed), every
`Λ : StrongDual ℝ C(K, ℝ)` is uniquely represented by a pair of mutually singular regular finite
Borel measures `ν⁺, ν⁻ : Measure K` with exact total-variation norm
`(ν⁺ univ + ν⁻ univ).toReal = ‖Λ‖` ([rudin1987]). This differs from the complex statement by
representing real functionals as Jordan differences `ν⁺ - ν⁻` with `ν⁺ ⟂ₘ ν⁻`. -/
@[main_result, cite rudin1987 "Theorem 6.19 (Signed Riesz–Markov–Kakutani)" (relation := adapted)]
theorem signed_riesz_markov_kakutani (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ (νp νm : Measure K),
      IsFiniteMeasure νp ∧ IsFiniteMeasure νm ∧
      νp.Regular ∧ νm.Regular ∧
      νp ⟂ₘ νm ∧
      (∀ f : C(K, ℝ), Λ f = ∫ x, f x ∂νp - ∫ x, f x ∂νm) ∧
      (νp univ + νm univ).toReal = ‖Λ‖ := by
  let Λp : C_c(K, ℝ) →ₚ[ℝ] ℝ := toCompactlySupportedPos (rkPos Λ)
  let Λm : C_c(K, ℝ) →ₚ[ℝ] ℝ := toCompactlySupportedPos (rkNeg Λ)
  let νp : Measure K := RealRMK.rieszMeasure Λp
  let νm : Measure K := RealRMK.rieszMeasure Λm
  have hreg_p : νp.Regular := RealRMK.regular_rieszMeasure Λp
  have hreg_m : νm.Regular := RealRMK.regular_rieszMeasure Λm
  have hfin_p : IsFiniteMeasure νp :=
    ⟨by have := hreg_p.toIsFiniteMeasureOnCompacts; exact isCompact_univ.measure_lt_top⟩
  have hfin_m : IsFiniteMeasure νm :=
    ⟨by have := hreg_m.toIsFiniteMeasureOnCompacts; exact isCompact_univ.measure_lt_top⟩
  have hrep_p : ∀ f : C(K, ℝ), ∫ x, f x ∂νp = rkPos Λ f := fun f ↦
    RealRMK.integral_rieszMeasure Λp (ofContinuous f)
  have hrep_m : ∀ f : C(K, ℝ), ∫ x, f x ∂νm = rkNeg Λ f := fun f ↦
    RealRMK.integral_rieszMeasure Λm (ofContinuous f)
  have hrep : ∀ f : C(K, ℝ), Λ f = ∫ x, f x ∂νp - ∫ x, f x ∂νm := fun f ↦ by
    rw [hrep_p f, hrep_m f]; exact rkPos_sub_rkNeg Λ f
  have htv : (νp univ + νm univ).toReal = ‖Λ‖ := by
    have hp1 : (νp univ).toReal = rkPos Λ 1 := by
      have := hrep_p 1; simpa [Measure.real] using this
    have hm1 : (νm univ).toReal = rkNeg Λ 1 := by
      have := hrep_m 1; simpa [Measure.real] using this
    rw [ENNReal.toReal_add (measure_ne_top νp univ) (measure_ne_top νm univ), hp1, hm1]
    exact rkPos_add_rkNeg_one_eq_norm Λ
  -- Prove mutual singularity `νp ⟂ₘ νm` via Jordan decomposition + minimal total variation!
  have hms : νp ⟂ₘ νm := by
    let s : SignedMeasure K := νp.toSignedMeasure - νm.toSignedMeasure
    let j : JordanDecomposition K := s.toJordanDecomposition
    have hj_spec : j.toSignedMeasure = s :=
      SignedMeasure.toSignedMeasure_toJordanDecomposition s
    obtain ⟨A, hAm, hjp_A, hjm_Ac⟩ := j.mutuallySingular
    have hj_eq_int : ∀ f : C(K, ℝ),
        ∫ x, f x ∂νp - ∫ x, f x ∂νm = ∫ x, f x ∂j.posPart - ∫ x, f x ∂j.negPart := fun f ↦ by
      have hpos : j.posPart + νm = νp + j.negPart := by
        ext B hB
        have hsB := congrArg (fun m : SignedMeasure K ↦ m B) hj_spec
        rw [JordanDecomposition.toSignedMeasure, sub_apply,
            Measure.toSignedMeasure_apply_measurable hB,
            Measure.toSignedMeasure_apply_measurable hB,
            sub_apply, Measure.toSignedMeasure_apply_measurable hB,
            Measure.toSignedMeasure_apply_measurable hB] at hsB
        simp only [Measure.real] at hsB
        have hsum_r : (j.posPart B).toReal + (νm B).toReal =
            (νp B).toReal + (j.negPart B).toReal := by linarith
        rw [Measure.add_apply, Measure.add_apply,
            ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
              ⟨measure_ne_top j.posPart B, measure_ne_top νm B⟩),
            ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
              ⟨measure_ne_top νp B, measure_ne_top j.negPart B⟩),
            ENNReal.toReal_add (measure_ne_top j.posPart B) (measure_ne_top νm B),
            ENNReal.toReal_add (measure_ne_top νp B) (measure_ne_top j.negPart B), hsum_r]
      have hi : ∀ (ν : Measure K) [IsFiniteMeasure ν], Integrable (f : K → ℝ) ν := fun ν _ ↦
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1 := congrArg (fun m : Measure K ↦ ∫ x, f x ∂m) hpos
      rw [integral_add_measure (hi j.posPart) (hi νm),
          integral_add_measure (hi νp) (hi j.negPart)] at h1
      linarith
    have hjp_le : j.posPart ≤ νp := Measure.le_intro fun B hB _ ↦ by
      have h0 : j.posPart (B ∩ A) = 0 := measure_mono_null inter_subset_right hjp_A
      have hsp : j.posPart (B ∩ A) + j.posPart (B \ A) = j.posPart B :=
        measure_inter_add_sdiff B hAm
      have hBA_m : MeasurableSet (B \ A) := hB.diff hAm
      have hsB := congrArg (fun m : SignedMeasure K ↦ m (B \ A)) hj_spec
      rw [JordanDecomposition.toSignedMeasure, sub_apply,
          Measure.toSignedMeasure_apply_measurable hBA_m,
          Measure.toSignedMeasure_apply_measurable hBA_m,
          sub_apply, Measure.toSignedMeasure_apply_measurable hBA_m,
          Measure.toSignedMeasure_apply_measurable hBA_m] at hsB
      simp only [Measure.real] at hsB
      have hneg0 : j.negPart (B \ A) = 0 :=
        measure_mono_null (fun _ (hx : _ ∈ B \ A) ↦ hx.2) hjm_Ac
      rw [hneg0, ENNReal.toReal_zero, sub_zero] at hsB
      have htr : (j.posPart B).toReal ≤ (νp B).toReal := by
        rw [show j.posPart B = j.posPart (B \ A) by
              rw [h0, zero_add] at hsp; exact hsp.symm, hsB]
        have hle1 : (νp (B \ A)).toReal ≤ (νp B).toReal :=
          ENNReal.toReal_mono (measure_ne_top νp B) (measure_mono Set.sdiff_subset)
        linarith [ENNReal.toReal_nonneg (a := νm (B \ A))]
      rwa [← ENNReal.ofReal_toReal (measure_ne_top j.posPart B),
           ← ENNReal.ofReal_toReal (measure_ne_top νp B),
           ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    have hjm_le : j.negPart ≤ νm := Measure.le_intro fun B hB _ ↦ by
      have h0 : j.negPart (B \ A) = 0 := measure_mono_null (fun _ (hx : _ ∈ B \ A) ↦ hx.2) hjm_Ac
      have hsp : j.negPart (B ∩ A) + j.negPart (B \ A) = j.negPart B :=
        measure_inter_add_sdiff B hAm
      have hBA_m : MeasurableSet (B ∩ A) := hB.inter hAm
      have hsB := congrArg (fun m : SignedMeasure K ↦ m (B ∩ A)) hj_spec
      rw [JordanDecomposition.toSignedMeasure, sub_apply,
          Measure.toSignedMeasure_apply_measurable hBA_m,
          Measure.toSignedMeasure_apply_measurable hBA_m,
          sub_apply, Measure.toSignedMeasure_apply_measurable hBA_m,
          Measure.toSignedMeasure_apply_measurable hBA_m] at hsB
      simp only [Measure.real] at hsB
      have hpos0 : j.posPart (B ∩ A) = 0 :=
        measure_mono_null inter_subset_right hjp_A
      rw [hpos0, ENNReal.toReal_zero, zero_sub] at hsB
      have htr : (j.negPart B).toReal ≤ (νm B).toReal := by
        rw [show j.negPart B = j.negPart (B ∩ A) by
              rw [h0, add_zero] at hsp; exact hsp.symm]
        have hle1 : (νm (B ∩ A)).toReal ≤ (νm B).toReal :=
          ENNReal.toReal_mono (measure_ne_top νm B) (measure_mono inter_subset_left)
        linarith [ENNReal.toReal_nonneg (a := νp (B ∩ A))]
      rwa [← ENNReal.ofReal_toReal (measure_ne_top j.negPart B),
           ← ENNReal.ofReal_toReal (measure_ne_top νm B),
           ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    have hnorm_le_j : ‖Λ‖ ≤ (j.posPart univ + j.negPart univ).toReal := by
      refine ContinuousLinearMap.opNorm_le_bound Λ ENNReal.toReal_nonneg fun f ↦ ?_
      rw [Real.norm_eq_abs, hrep f, hj_eq_int f]
      have hbd : ∀ (ν : Measure K) [IsFiniteMeasure ν],
          |∫ x, f x ∂ν| ≤ (ν univ).toReal * ‖f‖ := fun ν _ ↦
        (abs_integral_le_integral_abs).trans
          ((integral_mono (f.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).abs (integrable_const ‖f‖)
            (fun x ↦ f.norm_coe_le_norm x)).trans_eq (by simp [Measure.real, mul_comm]))
      rw [ENNReal.toReal_add (measure_ne_top j.posPart univ) (measure_ne_top j.negPart univ),
          add_mul]
      linarith [abs_sub (∫ x, f x ∂j.posPart) (∫ x, f x ∂j.negPart),
        hbd j.posPart, hbd j.negPart]
    have hjp_u : j.posPart univ = νp univ := by
      have h1 : (j.posPart univ).toReal ≤ (νp univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top νp univ) (hjp_le univ)
      have h2 : (j.negPart univ).toReal ≤ (νm univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top νm univ) (hjm_le univ)
      rw [ENNReal.toReal_add (measure_ne_top j.posPart univ) (measure_ne_top j.negPart univ)]
        at hnorm_le_j
      rw [ENNReal.toReal_add (measure_ne_top νp univ) (measure_ne_top νm univ)] at htv
      have heq_r : (j.posPart univ).toReal = (νp univ).toReal := by linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top j.posPart univ),
          ← ENNReal.ofReal_toReal (measure_ne_top νp univ), heq_r]
    have hjm_u : j.negPart univ = νm univ := by
      have h1 : (j.posPart univ).toReal ≤ (νp univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top νp univ) (hjp_le univ)
      have h2 : (j.negPart univ).toReal ≤ (νm univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top νm univ) (hjm_le univ)
      rw [ENNReal.toReal_add (measure_ne_top j.posPart univ) (measure_ne_top j.negPart univ)]
        at hnorm_le_j
      rw [ENNReal.toReal_add (measure_ne_top νp univ) (measure_ne_top νm univ)] at htv
      have heq_r : (j.negPart univ).toReal = (νm univ).toReal := by linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top j.negPart univ),
          ← ENNReal.ofReal_toReal (measure_ne_top νm univ), heq_r]
    have hjp_eq : j.posPart = νp := Measure.ext fun B hB ↦ by
      refine le_antisymm (hjp_le B) (le_of_not_gt fun hlt ↦ ?_)
      have hc := hjp_le Bᶜ
      have hs1 := measure_add_measure_compl hB (μ := j.posPart)
      have hs2 := measure_add_measure_compl hB (μ := νp)
      have hlt_u : j.posPart univ < νp univ := by
        rw [← hs1, ← hs2]; exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hc
      exact (ne_of_lt hlt_u) hjp_u
    have hjm_eq : j.negPart = νm := Measure.ext fun B hB ↦ by
      refine le_antisymm (hjm_le B) (le_of_not_gt fun hlt ↦ ?_)
      have hc := hjm_le Bᶜ
      have hs1 := measure_add_measure_compl hB (μ := j.negPart)
      have hs2 := measure_add_measure_compl hB (μ := νm)
      have hlt_u : j.negPart univ < νm univ := by
        rw [← hs1, ← hs2]; exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hc
      exact (ne_of_lt hlt_u) hjm_u
    exact hjp_eq ▸ hjm_eq ▸ j.mutuallySingular
  exact ⟨νp, νm, hfin_p, hfin_m, hreg_p, hreg_m, hms, hrep, htv⟩

/-- **Positive-Cone Riesz–Markov–Kakutani Corollary**:
if `Λ : StrongDual ℝ C(K, ℝ)` is positive (`∀ f ≥ 0, 0 ≤ Λ f`), then there exists a unique
regular finite Borel measure `μ` representing `Λ`, with exact mass `(μ univ).toReal = ‖Λ‖`
([rudin1987]). This differs from the signed statement by specializing to positive functionals. -/
@[main_result, cite rudin1987 "Theorem 2.14 (Positive Riesz–Markov–Kakutani)"
  (relation := adapted)]
theorem pos_strongDual_riesz_measure (Λ : StrongDual ℝ C(K, ℝ))
    (hpos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ Λ f) :
    ∃! μ : Measure K,
      IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ f : C(K, ℝ), Λ f = ∫ x, f x ∂μ) ∧
      (μ univ).toReal = ‖Λ‖ := by
  let Λp : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ Λ f.toContinuousMap
      map_add' := fun f g ↦ map_add Λ f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f ↦ map_smul Λ c f.toContinuousMap
      monotone' := fun f g h ↦ by
        have := hpos (g.toContinuousMap - f.toContinuousMap) (fun x ↦ sub_nonneg.mpr (h x))
        rw [map_sub] at this; linarith }
  let μ : Measure K := RealRMK.rieszMeasure Λp
  have hreg : μ.Regular := RealRMK.regular_rieszMeasure Λp
  have hfin : IsFiniteMeasure μ :=
    ⟨by have := hreg.toIsFiniteMeasureOnCompacts; exact isCompact_univ.measure_lt_top⟩
  have hrep : ∀ f : C(K, ℝ), Λ f = ∫ x, f x ∂μ := fun f ↦
    (RealRMK.integral_rieszMeasure Λp (ofContinuous f)).symm
  have hmass : (μ univ).toReal = ‖Λ‖ := by
    have h1 : (μ univ).toReal = Λ 1 := by
      have := hrep 1; simpa [Measure.real] using this.symm
    rw [h1]
    refine le_antisymm ?_ ?_
    · exact (le_abs_self (Λ 1)).trans ((Λ.le_opNorm 1).trans (by
        have h1n : ‖(1 : C(K, ℝ))‖ ≤ 1 :=
          (ContinuousMap.norm_le 1 zero_le_one).mpr fun _ ↦ by simp
        calc ‖Λ‖ * ‖(1 : C(K, ℝ))‖ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left h1n (norm_nonneg Λ)
          _ = ‖Λ‖ := mul_one _))
    · refine ContinuousLinearMap.opNorm_le_bound Λ (hpos 1 (fun _ ↦ zero_le_one)) fun f ↦ ?_
      rw [Real.norm_eq_abs, abs_le]; constructor
      · have h := hpos (‖f‖ • (1 : C(K, ℝ)) + f) fun x ↦ by
          change 0 ≤ ‖f‖ * 1 + f x; linarith [neg_le_of_abs_le (f.norm_coe_le_norm x)]
        rw [map_add, map_smul, smul_eq_mul] at h; linarith
      · have h := hpos (‖f‖ • (1 : C(K, ℝ)) - f) fun x ↦ by
          change 0 ≤ ‖f‖ * 1 - f x; linarith [le_of_abs_le (f.norm_coe_le_norm x)]
        rw [map_sub, map_smul, smul_eq_mul] at h; linarith
  refine ⟨μ, ⟨hfin, hreg, hrep, hmass⟩, fun ν ⟨hνf, hνr, hνrep, _⟩ ↦ ?_⟩
  have huniq := signed_riesz_markov_unique (μ₁p := ν) (μ₁m := 0) (μ₂p := μ) (μ₂m := 0)
    (by simp) (by simp) fun f ↦ by simp [← hνrep f, ← hrep f]
  exact huniq.1

end SignedRMK

end OptimizationDynamics.Foundations.MeasureTheory.SignedRieszMarkov
