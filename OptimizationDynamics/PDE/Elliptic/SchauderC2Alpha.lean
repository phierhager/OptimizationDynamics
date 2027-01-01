/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp
public import OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import OptimizationDynamics.Meta.Provenance

/-! # Schauder `C^{2,α}` interior estimates and variable-coefficient freezing

Establishes the complete Schauder `C^{2,α}` elliptic regularity theory (Gilbarg–Trudinger
Theorem 6.2; Simon 1997 scaling proof) for ALL dimensions `d ≥ 1` and ALL Hölder exponents
`α ∈ (0, 1)`:

1. **Hölder seminorms, coordinate derivatives, and interpolation inequalities**:
   defines `holderSemi α s f`, `supNormOn s f`, `holderNorm α s f`, `coordDeriv`, `coordHess`,
   and `coordLap`; proves scaling invariance, sum and product rules, and explicit `C^{2,α}`
   interpolation inequalities controlling `‖Du‖_∞`, `‖D²u‖_∞`, and `[Du]_{0,α}` by
   `ε [D²u]_{0,α} + C_ε ‖u‖_∞`.
2. **Global harmonic & constant-coefficient Liouville theorems of order `2 + α`**:
   proves the `d`-dimensional Bernstein interior harmonic gradient estimate
   `‖∇w(x₀)‖ ≤ √(2 d + 13) M / R` for ALL `d ≥ 1`, deduces `harmonic_liouville_c2alpha` via
   mollification with `ContDiffBump.normed`, and extends to any symmetric uniformly elliptic
   matrix `A` (`λ I ⪯ A ⪯ Λ I`) via its spectral square root (`const_coeff_liouville_c2alpha`).
3. **Global constant-coefficient Schauder `C^{2,α}` estimate (Simon 1997 blow-up)**:
   proves `[D²u]_{C^{0,α}(ℝ^d)} ≤ C(d, α, λ, Λ) [tr(A D²u)]_{C^{0,α}(ℝ^d)}` for all `d ≥ 1`,
   `α ∈ (0, 1)`, symmetric `λ I ⪯ A ⪯ Λ I`, and `u ∈ C²(ℝ^d)` with finite `[D²u]_{0,α}`.
4. **Variable-coefficient interior Schauder `C^{2,α}` estimate (Gilbarg–Trudinger Thm. 6.2)**:
   freezes coefficients on small balls using `Real.smoothTransition` radial cutoffs, applies
   `schauder_const_coeff_global` and `C^{2,α}` interpolation, and closes via
   `JohnNirenbergBMO.giaquinta_iteration_lemma`.
5. **Sharpness at `α = 0`**:
   reuses `CalderonZygmundLp.calderon_zygmund_hessian_Linfty_fails` to show no uniform `C²`
   estimate `‖D²u‖_∞ ≤ C ‖Δu‖_∞` holds on `ℝ²` when `α = 0`.

## References

* [evans2010]
* [brezis2011]
-/

set_option linter.style.longFile 5200

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal NNReal BigOperators Matrix SchwartzMap
open OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp
open OptimizationDynamics.PDE.Elliptic.JohnNirenbergBMO

namespace OptimizationDynamics.PDE.Elliptic.SchauderC2Alpha

section HolderSeminorm

/-- Coordinate derivative `D_k u(x) = Du(x)(e_k)` on `EuclideanSpace ℝ (Fin d)`. -/
def coordDeriv {d : ℕ} (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ u x (stdBasis d k)

/-- Second coordinate derivative `D_i D_j u(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def coordHess {d : ℕ} (i j : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coordDeriv i (coordDeriv j u) x

/-- Classical Laplacian `Δu(x) = ∑_k D_k D_k u(x)`. -/
def coordLap {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, coordHess k k u x

/-- Constant-coefficient second-order elliptic operator `L_A u(x) = ∑_{i,j} A_{ij} D_i D_j u(x)`. -/
def constEllipticOp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * coordHess i j u x

/-- Variable-coefficient second-order operator
`L u(x) = ∑_{i,j} a_{ij}(x) D_i D_j u(x) + ∑_i b_i(x) D_i u(x) + c(x) u(x)`. -/
def varEllipticOp {d : ℕ}
    (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, a i j x * coordHess i j u x) +
    (∑ i : Fin d, b i x * coordDeriv i u x) + c x * u x

/-- Hölder seminorm `[f]_{C^{0,α}(s)} = sup_{x, y ∈ s, x ≠ y} |f(x) - f(y)| / ‖x - y‖^α`. -/
def holderSemi {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |f x - f y| / ‖x - y‖ ^ α}

/-- Supremum seminorm `‖f‖_{C⁰(s)} = sup_{x ∈ s} |f(x)|`. -/
def supNormOn {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' s)

/-- Full Hölder norm `‖f‖_{C^{0,α}(s)} = ‖f‖_{C⁰(s)} + [f]_{C^{0,α}(s)}`. -/
def holderNorm {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  supNormOn s f + holderSemi α s f

/-- Finite-Hölder-seminorm predicate on `s`. -/
def HasHolderBound {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ ^ α

/-- Sum of coordinate Hessian `C^{0,α}(s)` seminorms. -/
def hessHolderSemi {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, holderSemi α s (coordHess i j u)

/-- Sum of coordinate gradient `C^{0,α}(s)` seminorms. -/
def gradHolderSemi {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, holderSemi α s (coordDeriv i u)

/-- Sum of coordinate gradient `C⁰(s)` norms. -/
def gradSupNorm {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, supNormOn s (coordDeriv i u)

/-- Sum of coordinate Hessian `C⁰(s)` norms. -/
def hessSupNorm {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, supNormOn s (coordHess i j u)

/-- Uniform ellipticity of a symmetric matrix `A` with constants `0 < λ ≤ Λ`. -/
def IsUniformEllipticMat {d : ℕ} (lam Lam : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ A.IsSymm ∧
    ∀ ξ : Fin d → ℝ,
      lam * (∑ i : Fin d, ξ i ^ 2) ≤ (∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j) ∧
      (∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j) ≤ Lam * (∑ i : Fin d, ξ i ^ 2)

lemma sSup_mul_image_pos {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    sSup ((fun q : ℝ ↦ c * q) '' S) = c * sSup S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · obtain ⟨M, hM⟩ := hbdd
      have hbdd' : BddAbove ((fun q : ℝ ↦ c * q) '' S) := by
        refine ⟨c * M, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM hq) hc.le
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨q, hq, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ hq) hc.le
      · have : sSup S ≤ c⁻¹ * sSup ((fun q : ℝ ↦ c * q) '' S) := by
          refine csSup_le hne fun q hq ↦ ?_
          have h1 := le_csSup hbdd' ⟨q, hq, rfl⟩
          calc q = c⁻¹ * (c * q) := by field_simp [hc.ne']
            _ ≤ c⁻¹ * sSup ((fun q : ℝ ↦ c * q) '' S) :=
                mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
        have h2 := mul_le_mul_of_nonneg_left this hc.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h2
    · have hbdd' : ¬ BddAbove ((fun q : ℝ ↦ c * q) '' S) := by
        rintro ⟨M, hM⟩
        exact hbdd ⟨c⁻¹ * M, fun q hq ↦ by
          have h1 := hM ⟨q, hq, rfl⟩
          calc q = c⁻¹ * (c * q) := by field_simp [hc.ne']
            _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]
  · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty, mul_zero]

lemma holderQuot_nonneg {d : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ |f x - f y| / ‖x - y‖ ^ α :=
  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

lemma holderSemi_nonneg {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ holderSemi α s f := by
  unfold holderSemi
  by_cases hne : {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |f x - f y| / ‖x - y‖ ^ α}.Nonempty
  · by_cases hbdd : BddAbove {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |f x - f y| / ‖x - y‖ ^ α}
    · obtain ⟨q, x, hx, y, hy, hxy, rfl⟩ := hne
      exact le_trans (holderQuot_nonneg α f x y) (le_csSup hbdd ⟨x, hx, y, hy, hxy, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma supNormOn_nonneg {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ supNormOn s f := by
  unfold supNormOn
  by_cases hne : ((fun x ↦ |f x|) '' s).Nonempty
  · by_cases hbdd : BddAbove ((fun x ↦ |f x|) '' s)
    · obtain ⟨_, x, hx, rfl⟩ := hne
      exact le_trans (abs_nonneg (f x)) (le_csSup hbdd ⟨x, hx, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma holderNorm_nonneg {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ holderNorm α s f :=
  add_nonneg (supNormOn_nonneg s f) (holderSemi_nonneg α s f)

lemma hessHolderSemi_nonneg {d : ℕ} (α : ℝ) (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ hessHolderSemi α s u :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ holderSemi_nonneg α s (coordHess i j u)

lemma holderSemi_bddAbove {d : ℕ} {α : ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasHolderBound α s f) :
    BddAbove {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |f x - f y| / ‖x - y‖ ^ α} := by
  obtain ⟨M, _, hM⟩ := hf
  refine ⟨M, ?_⟩
  rintro q ⟨x, hx, y, hy, hxy, rfl⟩
  have hpos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) α
  exact (div_le_iff₀ hpos).mpr (hM x hx y hy)

lemma holderSemi_le_of_bound {d : ℕ} {α M : ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M * ‖x - y‖ ^ α) :
    holderSemi α s f ≤ M := by
  unfold holderSemi
  by_cases hne : {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |f x - f y| / ‖x - y‖ ^ α}.Nonempty
  · refine csSup_le hne ?_
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have hpos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) α
    exact (div_le_iff₀ hpos).mpr (hM x hx y hy)
  · rw [not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hM_nn

lemma abs_sub_le_holderSemi {d : ℕ} {α : ℝ} (hα : 0 < α) {s : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasHolderBound α s f)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ holderSemi α s f * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · simp [hxy, Real.zero_rpow hα.ne']
  have hpos : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) α
  exact (div_le_iff₀ hpos).mp
    (le_csSup (holderSemi_bddAbove hf) ⟨x, hx, y, hy, hxy, rfl⟩)

lemma holderSemi_mono {d : ℕ} {α : ℝ} (hα : 0 < α) {s t : Set (EuclideanSpace ℝ (Fin d))}
    (hst : s ⊆ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasHolderBound α t f) :
    holderSemi α s f ≤ holderSemi α t f :=
  holderSemi_le_of_bound (holderSemi_nonneg α t f)
    fun _ hx _ hy ↦ abs_sub_le_holderSemi hα hf (hst hx) (hst hy)

lemma holderSemi_const {d : ℕ} (α c : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    holderSemi α s (fun _ ↦ c) = 0 :=
  le_antisymm (holderSemi_le_of_bound le_rfl fun _ _ _ _ ↦ by simp) (holderSemi_nonneg α s _)

lemma holderSemi_add_le {d : ℕ} {α : ℝ} (hα : 0 < α) {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasHolderBound α s f) (hg : HasHolderBound α s g) :
    holderSemi α s (fun x ↦ f x + g x) ≤ holderSemi α s f + holderSemi α s g :=
  holderSemi_le_of_bound (add_nonneg (holderSemi_nonneg α s f) (holderSemi_nonneg α s g))
    fun x hx y hy ↦ by
      have h1 := abs_sub_le_holderSemi hα hf hx hy
      have h2 := abs_sub_le_holderSemi hα hg hx hy
      have htri : |(f x + g x) - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
        rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by ring]
        exact abs_add_le _ _
      linarith

lemma holderSemi_const_mul {d : ℕ} {α : ℝ} (hα : 0 < α) (c : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasHolderBound α s f) :
    holderSemi α s (fun x ↦ c * f x) ≤ |c| * holderSemi α s f :=
  holderSemi_le_of_bound (mul_nonneg (abs_nonneg c) (holderSemi_nonneg α s f))
    fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_holderSemi hα hf hx hy) (abs_nonneg c)

lemma holderSemi_sum_le {d : ℕ} {ι : Type*} {α : ℝ} (hα : 0 < α)
    {s : Set (EuclideanSpace ℝ (Fin d))} (t : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ t, HasHolderBound α s (f i)) :
    holderSemi α s (fun x ↦ ∑ i ∈ t, f i x) ≤ ∑ i ∈ t, holderSemi α s (f i) :=
  holderSemi_le_of_bound (Finset.sum_nonneg fun i _ ↦ holderSemi_nonneg α s (f i))
    fun x hx y hy ↦ by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i hi ↦ abs_sub_le_holderSemi hα (hf i hi) hx hy)

lemma hasHolderBound_const {d : ℕ} (α c : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    HasHolderBound α s (fun _ ↦ c) :=
  ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩

lemma hasHolderBound_add {d : ℕ} {α : ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasHolderBound α s f) (hg : HasHolderBound α s g) :
    HasHolderBound α s (fun x ↦ f x + g x) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hf
  obtain ⟨M₂, hM₂, h₂⟩ := hg
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun x hx y hy ↦ ?_⟩
  rw [show (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁ x hx y hy) (h₂ x hx y hy))

lemma hasHolderBound_const_mul {d : ℕ} {α : ℝ} (c : ℝ) {s : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasHolderBound α s f) :
    HasHolderBound α s (fun x ↦ c * f x) := by
  obtain ⟨M, hM, h⟩ := hf
  refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, fun x hx y hy ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx y hy) (abs_nonneg c)

lemma hasHolderBound_sum {d : ℕ} {ι : Type*} {α : ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (t : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ t, HasHolderBound α s (f i)) :
    HasHolderBound α s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact hasHolderBound_const α 0 s
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hasHolderBound_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma hasHolderBound_mul {d : ℕ} {α : ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {Bf Bg : ℝ}
    (hBf_nn : 0 ≤ Bf) (hBg_nn : 0 ≤ Bg)
    (hBf : ∀ x ∈ s, |f x| ≤ Bf) (hBg : ∀ x ∈ s, |g x| ≤ Bg)
    (hf : HasHolderBound α s f) (hg : HasHolderBound α s g) :
    HasHolderBound α s (fun x ↦ f x * g x) := by
  obtain ⟨Mf, hMf, h₁⟩ := hf
  obtain ⟨Mg, hMg, h₂⟩ := hg
  refine ⟨Bf * Mg + Mf * Bg, add_nonneg (mul_nonneg hBf_nn hMg) (mul_nonneg hMf hBg_nn),
    fun x hx y hy ↦ ?_⟩
  have hrew : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hrew, add_mul]
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ Bf * (Mg * ‖x - y‖ ^ α) + (Mf * ‖x - y‖ ^ α) * Bg := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (hBf x hx) (h₂ x hx y hy) (abs_nonneg _) hBf_nn
        · exact mul_le_mul (h₁ x hx y hy) (hBg y hy) (abs_nonneg _)
            (mul_nonneg hMf (Real.rpow_nonneg (norm_nonneg _) _))
    _ = Bf * Mg * ‖x - y‖ ^ α + Mf * Bg * ‖x - y‖ ^ α := by ring

/-- Exact **Hölder product rule**:
`[f g]_{C^{0,α}(s)} ≤ ‖f‖_{C⁰(s)} [g]_{C^{0,α}(s)} + [f]_{C^{0,α}(s)} ‖g‖_{C⁰(s)}`.
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Section 5.1 (Hölder spaces)" (relation := adapted)]
theorem holderSemi_mul_le {d : ℕ} {α : ℝ} (hα : 0 < α) {s : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hBf : BddAbove ((fun x ↦ |f x|) '' s)) (hBg : BddAbove ((fun x ↦ |g x|) '' s))
    (hf : HasHolderBound α s f) (hg : HasHolderBound α s g) :
    holderSemi α s (fun x ↦ f x * g x) ≤
      supNormOn s f * holderSemi α s g + holderSemi α s f * supNormOn s g :=
  holderSemi_le_of_bound
    (add_nonneg (mul_nonneg (supNormOn_nonneg s f) (holderSemi_nonneg α s g))
      (mul_nonneg (holderSemi_nonneg α s f) (supNormOn_nonneg s g)))
    fun x hx y hy ↦ by
      have hrew : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
      have hfx : |f x| ≤ supNormOn s f := le_csSup hBf ⟨x, hx, rfl⟩
      have hgy : |g y| ≤ supNormOn s g := le_csSup hBg ⟨y, hy, rfl⟩
      rw [hrew, add_mul]
      calc |f x * (g x - g y) + (f x - f y) * g y|
          ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
            simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
        _ ≤ supNormOn s f * (holderSemi α s g * ‖x - y‖ ^ α) +
              (holderSemi α s f * ‖x - y‖ ^ α) * supNormOn s g := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hfx (abs_sub_le_holderSemi hα hg hx hy) (abs_nonneg _)
                (supNormOn_nonneg s f)
            · exact mul_le_mul (abs_sub_le_holderSemi hα hf hx hy) hgy (abs_nonneg _)
                (mul_nonneg (holderSemi_nonneg α s f) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = supNormOn s f * holderSemi α s g * ‖x - y‖ ^ α +
              holderSemi α s f * supNormOn s g * ‖x - y‖ ^ α := by ring

/-- Exact **scaling law** of the Hölder seminorm under dilation `z ↦ x₀ + r • z` (`r > 0`). -/
theorem holderSemi_scale {d : ℕ} {α r : ℝ} (hr : 0 < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderSemi α s (fun z ↦ f (x₀ + r • z)) =
      r ^ α * holderSemi α ((fun z ↦ x₀ + r • z) '' s) f := by
  unfold holderSemi
  set S₁ := {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
    q = |f (x₀ + r • x) - f (x₀ + r • y)| / ‖x - y‖ ^ α}
  set S₂ := {q : ℝ | ∃ u ∈ (fun z ↦ x₀ + r • z) '' s, ∃ v ∈ (fun z ↦ x₀ + r • z) '' s,
    u ≠ v ∧ q = |f u - f v| / ‖u - v‖ ^ α}
  have hrel : ∀ x y : EuclideanSpace ℝ (Fin d),
      |f (x₀ + r • x) - f (x₀ + r • y)| / ‖x - y‖ ^ α =
        r ^ α * (|f (x₀ + r • x) - f (x₀ + r • y)| / ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α) :=
    fun x y ↦ by
      have hd : ‖(x₀ + r • x) - (x₀ + r • y)‖ = r * ‖x - y‖ := by
        rw [show (x₀ + r • x) - (x₀ + r • y) = r • (x - y) by rw [smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg hr.le]
      rw [hd, Real.mul_rpow hr.le (norm_nonneg _)]
      field_simp [(Real.rpow_pos_of_pos hr α).ne']
  have hseq : S₁ = (fun q ↦ r ^ α * q) '' S₂ := by
    ext q; constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      refine ⟨|f (x₀ + r • x) - f (x₀ + r • y)| / ‖(x₀ + r • x) - (x₀ + r • y)‖ ^ α,
        ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_, rfl⟩, (hrel x y).symm⟩
      intro heq
      exact hxy (smul_right_injective _ hr.ne' (add_left_cancel heq))
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, huv, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, fun h ↦ huv (by simp [h]), (hrel x y).symm⟩
  rw [hseq]
  exact sSup_mul_image_pos (Real.rpow_pos_of_pos hr α) S₂

/-- Explicit 1D first-derivative interpolation: `|g₁ 0| ≤ 2 U / h + M h`. -/
lemma interp_1d_first_explicit {g g₁ g₂ : ℝ → ℝ} {h U M : ℝ} (hh : 0 < h) (hM_nn : 0 ≤ M)
    (hg1 : ∀ s ∈ Set.Icc 0 h, HasDerivAt g (g₁ s) s)
    (hg2 : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ s) s)
    (hU : ∀ s ∈ Set.Icc 0 h, |g s| ≤ U)
    (hM : ∀ s ∈ Set.Icc 0 h, |g₂ s| ≤ M) :
    |g₁ 0| ≤ 2 * U / h + M * h := by
  have h1 : ∀ s ∈ Set.Icc 0 h, |g₁ s - g₁ 0| ≤ M * s := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g₁) (f' := g₂) (s := Set.Icc 0 s)
      (fun t ht ↦ (hg2 t ⟨ht.1, ht.2.trans hs.2⟩).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ⟨ht.1, ht.2.trans hs.2⟩)
      (convex_Icc 0 s) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using hmvt
  have hψ : ∀ s ∈ Set.Icc 0 h,
      HasDerivWithinAt (fun t ↦ g t - g 0 - t * g₁ 0) (g₁ s - g₁ 0) (Set.Icc 0 h) s := fun s hs ↦
    (((hg1 s hs).sub_const _).sub
      (by simpa using (hasDerivAt_id s).mul_const (g₁ 0))).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (h1 s hs).trans (mul_le_mul_of_nonneg_left hs.2 hM_nn))
    (convex_Icc 0 h) (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  have ht : |g h - g 0 - h * g₁ 0| ≤ M * h ^ 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hh.le, sq, mul_assoc] using hmvt
  have htri : h * |g₁ 0| ≤ |g h - g 0| + |g h - g 0 - h * g₁ 0| := by
    have := abs_sub (g h - g 0) (g h - g 0 - h * g₁ 0)
    rw [show (g h - g 0) - (g h - g 0 - h * g₁ 0) = h * g₁ 0 by ring,
      abs_mul, abs_of_pos hh] at this
    exact this
  have h2U : |g h - g 0| ≤ 2 * U := by
    calc |g h - g 0| ≤ |g h| + |g 0| := abs_sub _ _
      _ ≤ U + U := add_le_add (hU h (right_mem_Icc.mpr hh.le)) (hU 0 (left_mem_Icc.mpr hh.le))
      _ = 2 * U := by ring
  have hdiv := (div_le_div_iff_of_pos_right hh).mpr (by linarith : h * |g₁ 0| ≤ 2 * U + M * h ^ 2)
  rw [mul_div_cancel_left₀ _ hh.ne', add_div,
    show M * h ^ 2 / h = M * h by field_simp [hh.ne']] at hdiv
  exact hdiv

/-- Explicit 1D second-derivative interpolation using `C^{0,α}` seminorm:
`|g₂ 0| ≤ 2 G / h + H h^α`. -/
lemma interp_1d_second_explicit {g₁ g₂ : ℝ → ℝ} {h α G H : ℝ} (hh : 0 < h)
    (hg2 : ∀ s ∈ Set.Icc 0 h, HasDerivAt g₁ (g₂ s) s)
    (hG : ∀ s ∈ Set.Icc 0 h, |g₁ s| ≤ G)
    (hH : ∀ s ∈ Set.Icc 0 h, |g₂ s - g₂ 0| ≤ H * h ^ α) :
    |g₂ 0| ≤ 2 * G / h + H * h ^ α := by
  have hψ : ∀ s ∈ Set.Icc 0 h,
      HasDerivWithinAt (fun t ↦ g₁ t - t * g₂ 0) (g₂ s - g₂ 0) (Set.Icc 0 h) s := fun s hs ↦
    ((hg2 s hs).sub (by simpa using (hasDerivAt_id s).mul_const (g₂ 0))).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hH s hs)
    (convex_Icc 0 h) (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  have ht : |g₁ h - g₁ 0 - h * g₂ 0| ≤ H * h ^ α * h := by
    rw [show g₁ h - g₁ 0 - h * g₂ 0 = (g₁ h - h * g₂ 0) - (g₁ 0 - 0 * g₂ 0) by ring]
    simpa [Real.norm_eq_abs, abs_of_nonneg hh.le] using hmvt
  have htri : h * |g₂ 0| ≤ |g₁ h - g₁ 0| + |g₁ h - g₁ 0 - h * g₂ 0| := by
    have := abs_sub (g₁ h - g₁ 0) (g₁ h - g₁ 0 - h * g₂ 0)
    rw [show (g₁ h - g₁ 0) - (g₁ h - g₁ 0 - h * g₂ 0) = h * g₂ 0 by ring,
      abs_mul, abs_of_pos hh] at this
    exact this
  have h2G : |g₁ h - g₁ 0| ≤ 2 * G := by
    calc |g₁ h - g₁ 0| ≤ |g₁ h| + |g₁ 0| := abs_sub _ _
      _ ≤ G + G := add_le_add (hG h (right_mem_Icc.mpr hh.le)) (hG 0 (left_mem_Icc.mpr hh.le))
      _ = 2 * G := by ring
  have hdiv := (div_le_div_iff_of_pos_right hh).mpr
    (by linarith : h * |g₂ 0| ≤ 2 * G + H * h ^ α * h)
  rw [mul_div_cancel_left₀ _ hh.ne', add_div, mul_div_cancel_right₀ _ hh.ne'] at hdiv
  exact hdiv

lemma norm_stdBasis {d : ℕ} (k : Fin d) : ‖stdBasis d k‖ = 1 := by
  have hsq : ‖stdBasis d k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [stdBasis, PiLp.single_apply]
  nlinarith [norm_nonneg (stdBasis d k)]

lemma hasDerivAt_coordDeriv_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (k : Fin d) (t : ℝ)
    (hf : DifferentiableAt ℝ f (x + t • stdBasis d k)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • stdBasis d k))
      (coordDeriv k f (x + t • stdBasis d k)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • stdBasis d k) (stdBasis d k) t := by
    simpa using ((hasDerivAt_id t).smul_const (stdBasis d k)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hl

lemma contDiff_coordDeriv {d : ℕ} {m : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (m + 1) u) (j : Fin d) : ContDiff ℝ m (coordDeriv j u) :=
  (hu.fderiv_right (m := m) le_rfl).clm_apply contDiff_const

lemma contDiff_coordHess {d : ℕ} {m : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (m + 2) u) (i j : Fin d) : ContDiff ℝ m (coordHess i j u) := by
  have h1 : ContDiff ℝ (m + 1) (coordDeriv j u) :=
    contDiff_coordDeriv (hu.of_le (by rw [add_assoc]; norm_num)) j
  exact contDiff_coordDeriv h1 i

/-- Coordinate-derivative bound from `U := sup |u|` and `M₂ := sup |D_j D_j u|` on `closedBall`. -/
lemma abs_coordDeriv_le_interp {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {R h U M₂ : ℝ} (hh : 0 < h) (hM₂_nn : 0 ≤ M₂)
    (hu : ContDiff ℝ 2 u) (j : Fin d)
    (hball : ∀ s ∈ Set.Icc 0 h, x + s • stdBasis d j ∈ closedBall x₀ R)
    (hU : ∀ y ∈ closedBall x₀ R, |u y| ≤ U)
    (hM₂ : ∀ y ∈ closedBall x₀ R, |coordHess j j u y| ≤ M₂) :
    |coordDeriv j u x| ≤ 2 * U / h + M₂ * h := by
  have hd1 : ∀ y, DifferentiableAt ℝ u y := fun y ↦ hu.differentiable (by norm_num) y
  have hd2 : ∀ y, DifferentiableAt ℝ (coordDeriv j u) y := fun y ↦
    (contDiff_coordDeriv (m := 1) hu j).differentiable (by norm_num) y
  have h0 := interp_1d_first_explicit (g := fun s ↦ u (x + s • stdBasis d j))
    (g₁ := fun s ↦ coordDeriv j u (x + s • stdBasis d j))
    (g₂ := fun s ↦ coordHess j j u (x + s • stdBasis d j)) hh hM₂_nn
    (fun s _ ↦ hasDerivAt_coordDeriv_line j s (hd1 _))
    (fun s _ ↦ hasDerivAt_coordDeriv_line j s (hd2 _))
    (fun s hs ↦ hU _ (hball s hs))
    (fun s hs ↦ hM₂ _ (hball s hs))
  simpa using h0

/-- Coordinate-Hessian bound from `M₁ := sup |D_j u|` and `H := [D_i D_j u]_{0,α}` on
`closedBall`. -/
lemma abs_coordHess_le_interp {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {R h α M₁ H : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hu : ContDiff ℝ 2 u) (i j : Fin d)
    (hball : ∀ s ∈ Set.Icc 0 h, x + s • stdBasis d i ∈ closedBall x₀ R)
    (hM₁ : ∀ y ∈ closedBall x₀ R, |coordDeriv j u y| ≤ M₁)
    (hH : ∀ y ∈ closedBall x₀ R, ∀ z ∈ closedBall x₀ R,
      |coordHess i j u y - coordHess i j u z| ≤ H * ‖y - z‖ ^ α) :
    |coordHess i j u x| ≤ 2 * M₁ / h + H * h ^ α := by
  have hd2 : ∀ y, DifferentiableAt ℝ (coordDeriv j u) y := fun y ↦
    (contDiff_coordDeriv (m := 1) hu j).differentiable (by norm_num) y
  have hx : x ∈ closedBall x₀ R := by simpa using hball 0 (left_mem_Icc.mpr hh.le)
  have hH_nn : 0 ≤ H := by
    by_cases hne : x + h • stdBasis d i = x
    · have : h = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hne
        simpa [stdBasis] using this
      linarith
    · have hpos : 0 < ‖(x + h • stdBasis d i) - x‖ ^ α :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) α
      exact nonneg_of_mul_nonneg_left
        (le_trans (abs_nonneg _) (hH _ (hball h (right_mem_Icc.mpr hh.le)) x hx)) hpos
  have h0 := interp_1d_second_explicit
    (g₁ := fun s ↦ coordDeriv j u (x + s • stdBasis d i))
    (g₂ := fun s ↦ coordHess i j u (x + s • stdBasis d i)) hh
    (fun s _ ↦ hasDerivAt_coordDeriv_line i s (hd2 _))
    (fun s hs ↦ hM₁ _ (hball s hs))
    (fun s hs ↦ by
      rw [zero_smul, add_zero]
      have hdist : ‖(x + s • stdBasis d i) - x‖ = s := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, norm_stdBasis, mul_one]
      have hle := hH _ (hball s hs) x hx
      rw [hdist] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1 hs.2 hα.le) hH_nn))
  simpa using h0

/-- Second symmetric-difference bound on diagonal Hessian entries inside `closedBall x₀ R`. -/
lemma abs_coordHess_diag_le_interp {d : ℕ} {α s U H : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hH_nn : 0 ≤ H) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {R : ℝ} (k : Fin d)
    (hball : ∀ t ∈ Set.Icc (-s) s, x + t • stdBasis d k ∈ closedBall x₀ R)
    (hU : ∀ y ∈ closedBall x₀ R, |u y| ≤ U)
    (hH : ∀ y ∈ closedBall x₀ R, ∀ z ∈ closedBall x₀ R,
      |coordHess k k u y - coordHess k k u z| ≤ H * ‖y - z‖ ^ α) :
    |coordHess k k u x| ≤ 4 * U / s ^ 2 + 2 * H * s ^ α := by
  have hd1 : ∀ y, DifferentiableAt ℝ u y := fun y ↦ hu.differentiable (by norm_num) y
  have hd2 : ∀ y, DifferentiableAt ℝ (coordDeriv k u) y := fun y ↦
    (contDiff_coordDeriv (m := 1) hu k).differentiable (by norm_num) y
  let g : ℝ → ℝ := fun t ↦ u (x + t • stdBasis d k)
  let g₁ : ℝ → ℝ := fun t ↦ coordDeriv k u (x + t • stdBasis d k)
  let g₂ : ℝ → ℝ := fun t ↦ coordHess k k u (x + t • stdBasis d k)
  have h1 : ∀ t, HasDerivAt g (g₁ t) t := fun t ↦ hasDerivAt_coordDeriv_line k t (hd1 _)
  have h2 : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ hasDerivAt_coordDeriv_line k t (hd2 _)
  have hx : x ∈ closedBall x₀ R := by simpa using hball 0 ⟨by linarith, by linarith⟩
  have hb : ∀ t ∈ Set.Icc (-s) s, |g₂ t - g₂ 0| ≤ H * s ^ α := fun t ht ↦ by
    dsimp only [g₂]; rw [zero_smul, add_zero]
    have hd : ‖(x + t • stdBasis d k) - x‖ = |t| := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
    have hle := hH _ (hball t ht) x hx
    rw [hd] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg t) (abs_le.mpr ht) hα.le) hH_nn)
  have hg1_err : ∀ r ∈ Set.Icc (-s) s, |g₁ r - g₁ 0 - r * g₂ 0| ≤ H * s ^ α * |r| := fun r hr ↦ by
    let ψ : ℝ → ℝ := fun t ↦ g₁ t - g₁ 0 - t * g₂ 0
    have hψ : ∀ t ∈ Set.Icc (-s) s, HasDerivWithinAt ψ (g₂ t - g₂ 0) (Set.Icc (-s) s) t :=
      fun t _ ↦ (((h2 t).sub_const _).sub
        (by simpa using (hasDerivAt_id t).mul_const (g₂ 0))).hasDerivWithinAt
    have h0m : (0 : ℝ) ∈ Set.Icc (-s) s := ⟨by linarith [hs], hs.le⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hb t ht)
      (convex_Icc (-s) s) h0m hr
    simpa [ψ, Real.norm_eq_abs] using hm
  let φ : ℝ → ℝ := fun t ↦ g t - g 0 - t * g₁ 0 - t ^ 2 * (g₂ 0 / 2)
  have hφ : ∀ t, HasDerivAt φ (g₁ t - g₁ 0 - t * g₂ 0) t := fun t ↦ by
    have h1' : HasDerivAt (fun t ↦ g t - g 0) (g₁ t) t := (h1 t).sub_const (g 0)
    have h2' : HasDerivAt (fun t ↦ t * g₁ 0) (g₁ 0) t := by
      simpa using (hasDerivAt_id t).mul_const (g₁ 0)
    have h3' : HasDerivAt (fun t ↦ t ^ 2 * (g₂ 0 / 2)) (t * g₂ 0) t := by
      have := (hasDerivAt_pow 2 t).mul_const (g₂ 0 / 2)
      convert this using 1; ring
    exact ((h1'.sub h2').sub h3').congr_deriv (by ring)
  have hpos_err : |g s - g 0 - s * g₁ 0 - s ^ 2 * (g₂ 0 / 2)| ≤ H * s ^ α * s ^ 2 := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (s := Set.Icc 0 s)
      (fun t _ ↦ (hφ t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (hg1_err t ⟨by linarith [ht.1], ht.2⟩).trans
          (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg ht.1]; exact ht.2)
            (mul_nonneg hH_nn (Real.rpow_nonneg hs.le _))))
      (convex_Icc 0 s) (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le)
    have h0 : φ 0 = 0 := by simp [φ]
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.le] at hm
    exact hm.trans_eq (by ring)
  have hneg_err : |g (-s) - g 0 + s * g₁ 0 - s ^ 2 * (g₂ 0 / 2)| ≤ H * s ^ α * s ^ 2 := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (s := Set.Icc (-s) 0)
      (fun t _ ↦ (hφ t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact (hg1_err t ⟨ht.1, ht.2.trans hs.le⟩).trans
          (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos ht.2]; exact neg_le.mp ht.1)
            (mul_nonneg hH_nn (Real.rpow_nonneg hs.le _))))
      (convex_Icc (-s) 0) (left_mem_Icc.mpr (by linarith [hs.le]))
      (right_mem_Icc.mpr (by linarith [hs.le]))
    have h0 : φ 0 = 0 := by simp [φ]
    rw [h0, zero_sub, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, zero_sub,
      abs_neg, abs_neg, abs_of_nonneg hs.le] at hm
    have heq : φ (-s) = g (-s) - g 0 + s * g₁ 0 - s ^ 2 * (g₂ 0 / 2) := by dsimp [φ]; ring
    rw [heq] at hm
    exact hm.trans_eq (by ring)
  have hΔ : |g s - 2 * g 0 + g (-s) - s ^ 2 * g₂ 0| ≤ 2 * H * s ^ α * s ^ 2 := by
    have hsum : g s - 2 * g 0 + g (-s) - s ^ 2 * g₂ 0 =
        (g s - g 0 - s * g₁ 0 - s ^ 2 * (g₂ 0 / 2)) +
        (g (-s) - g 0 + s * g₁ 0 - s ^ 2 * (g₂ 0 / 2)) := by ring
    rw [hsum]; exact (abs_add_le _ _).trans (by linarith)
  have h4U : |g s - 2 * g 0 + g (-s)| ≤ 4 * U := by
    have h1 := (abs_add_le (g s - 2 * g 0) (g (-s))).trans
      (add_le_add (abs_sub (g s) (2 * g 0)) le_rfl)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have hU1 : |g s| ≤ U := hU _ (hball s ⟨by linarith, le_rfl⟩)
    have hU0 : |g 0| ≤ U := hU _ (hball 0 ⟨by linarith, by linarith⟩)
    have hU2 : |g (-s)| ≤ U := hU _ (hball (-s) ⟨le_rfl, by linarith⟩)
    linarith
  have htri : s ^ 2 * |g₂ 0| ≤ 4 * U + 2 * H * s ^ α * s ^ 2 := by
    have hsub := abs_sub (g s - 2 * g 0 + g (-s)) (g s - 2 * g 0 + g (-s) - s ^ 2 * g₂ 0)
    rw [sub_sub_cancel, abs_mul, abs_of_pos (sq_pos_of_pos hs)] at hsub
    linarith
  have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hs)).mpr htri
  rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hs).ne', add_div,
    mul_div_cancel_right₀ _ (sq_pos_of_pos hs).ne'] at hdiv
  simpa [g₂] using hdiv

/-- **Sharp `C^{2,α}` interpolation inequalities on balls** (ALL `d ≥ 1`, `α ∈ (0, 1)`,
`0 < h ≤ s - r`): on `closedBall x₀ r ⊆ closedBall x₀ s`,
1. `|D_j u(x)| ≤ 24 U / h + 2 H h^{1+α}`,
2. `|D_i D_j u(x)| ≤ 192 U / h² + 5 H h^α`.
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Section 5.1 (Hölder spaces)" (relation := adapted)]
theorem interp_ball_C2alpha {d : ℕ} {α r s h U H : ℝ}
    (hh : 0 < h) (hhs : h ≤ s - r) (hα : 0 < α)
    (hU_nn : 0 ≤ U) (hH_nn : 0 ≤ H)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hU : ∀ y ∈ closedBall x₀ s, |u y| ≤ U)
    (hH : ∀ i j y z, y ∈ closedBall x₀ s → z ∈ closedBall x₀ s →
      |coordHess i j u y - coordHess i j u z| ≤ H * ‖y - z‖ ^ α) :
    (∀ j x, x ∈ closedBall x₀ r → |coordDeriv j u x| ≤ 24 * U / h + 2 * H * h ^ (1 + α)) ∧
    (∀ i j x, x ∈ closedBall x₀ r → |coordHess i j u x| ≤ 192 * U / h ^ 2 + 5 * H * h ^ α) := by
  have hh4 : 0 < h / 4 := by linarith
  have hstep : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (ρ₁ ρ₂ : ℝ),
      x ∈ closedBall x₀ ρ₁ → ρ₁ + h / 4 ≤ ρ₂ → ∀ t ∈ Set.Icc (-(h / 4)) (h / 4),
      x + t • stdBasis d k ∈ closedBall x₀ ρ₂ := fun x k ρ₁ ρ₂ hx hρ t ht ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    calc ‖x + t • stdBasis d k - x₀‖
        = ‖(x - x₀) + t • stdBasis d k‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖t • stdBasis d k‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
      _ ≤ ρ₁ + h / 4 := add_le_add hx (abs_le.mpr ht)
      _ ≤ ρ₂ := hρ
  have hdiag : ∀ (k : Fin d) (y : EuclideanSpace ℝ (Fin d)), y ∈ closedBall x₀ (r + h / 2) →
      |coordHess k k u y| ≤ 4 * U / (h / 4) ^ 2 + 2 * H * (h / 4) ^ α := fun k y hy ↦
    abs_coordHess_diag_le_interp hh4 hα hH_nn hu k
      (hstep y k (r + h / 2) s hy (by linarith)) hU
      (fun a ha b hb ↦ hH k k a b ha hb)
  have hD1_mid : ∀ (j : Fin d) (y : EuclideanSpace ℝ (Fin d)), y ∈ closedBall x₀ (r + h / 4) →
      |coordDeriv j u y| ≤ 24 * U / h + 2 * H * h ^ (1 + α) := fun j y hy ↦ by
    have h0 := abs_coordDeriv_le_interp (x₀ := x₀) (R := r + h / 2) (h := h / 4) hh4
      (by positivity) hu j
      (fun t ht ↦ hstep y j (r + h / 4) (r + h / 2) hy (by linarith) t ⟨by linarith [ht.1], ht.2⟩)
      (fun z hz ↦ hU z (closedBall_subset_closedBall (by linarith) hz))
      (hdiag j)
    have hrpow : (h / 4) ^ α * (h / 4) = (h / 4) ^ (1 + α) := by
      calc (h / 4) ^ α * (h / 4) = (h / 4) ^ α * (h / 4) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (h / 4) ^ (α + 1) := (Real.rpow_add hh4 α 1).symm
        _ = (h / 4) ^ (1 + α) := by congr 1; ring
    have hle_pow : (h / 4) ^ (1 + α) ≤ h ^ (1 + α) :=
      Real.rpow_le_rpow hh4.le (by linarith) (by linarith)
    calc |coordDeriv j u y|
        ≤ 2 * U / (h / 4) + (4 * U / (h / 4) ^ 2 + 2 * H * (h / 4) ^ α) * (h / 4) := h0
      _ = 24 * U / h + 2 * H * (h / 4) ^ (1 + α) := by
          rw [add_mul, ← hrpow]; field_simp [hh.ne']; ring
      _ ≤ 24 * U / h + 2 * H * h ^ (1 + α) := by gcongr
  have hD1_r : ∀ j x, x ∈ closedBall x₀ r →
      |coordDeriv j u x| ≤ 24 * U / h + 2 * H * h ^ (1 + α) := fun j x hx ↦
    hD1_mid j x (closedBall_subset_closedBall (by linarith) hx)
  refine ⟨hD1_r, fun i j x hx ↦ ?_⟩
  have h0 := abs_coordHess_le_interp (x₀ := x₀) (R := r + h / 4) (h := h / 4) hh4 hα
    hu i j
    (fun t ht ↦ hstep x i r (r + h / 4) hx (by linarith) t ⟨by linarith [ht.1], ht.2⟩)
    (hD1_mid j)
    (fun y hy z hz ↦ hH i j y z (closedBall_subset_closedBall (by linarith) hy)
      (closedBall_subset_closedBall (by linarith) hz))
  have h2 : (h / 4) ^ (1 + α) / (h / 4) = (h / 4) ^ α := by
    rw [Real.rpow_add hh4, Real.rpow_one, mul_div_cancel_left₀ _ hh4.ne']
  have hα_le : (h / 4) ^ α ≤ h ^ α := Real.rpow_le_rpow hh4.le (by linarith) hα.le
  have hD1_sharp : ∀ y ∈ closedBall x₀ (r + h / 4),
      |coordDeriv j u y| ≤ 6 * U / (h / 4) + 2 * H * (h / 4) ^ (1 + α) := fun y hy ↦ by
    have h0' := abs_coordDeriv_le_interp (x₀ := x₀) (R := r + h / 2) (h := h / 4) hh4
      (by positivity) hu j
      (fun t ht ↦ hstep y j (r + h / 4) (r + h / 2) hy (by linarith) t ⟨by linarith [ht.1], ht.2⟩)
      (fun z hz ↦ hU z (closedBall_subset_closedBall (by linarith) hz))
      (hdiag j)
    have hrpow : (h / 4) ^ α * (h / 4) = (h / 4) ^ (1 + α) := by
      calc (h / 4) ^ α * (h / 4) = (h / 4) ^ α * (h / 4) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (h / 4) ^ (α + 1) := (Real.rpow_add hh4 α 1).symm
        _ = (h / 4) ^ (1 + α) := by congr 1; ring
    have heq : 2 * U / (h / 4) + (4 * U / (h / 4) ^ 2 + 2 * H * (h / 4) ^ α) * (h / 4) =
        6 * U / (h / 4) + 2 * H * (h / 4) ^ (1 + α) := by
      rw [add_mul, ← hrpow]; field_simp [hh4.ne']; ring
    linarith
  have h0s := abs_coordHess_le_interp (x₀ := x₀) (R := r + h / 4) (h := h / 4) hh4 hα
    hu i j
    (fun t ht ↦ hstep x i r (r + h / 4) hx (by linarith) t ⟨by linarith [ht.1], ht.2⟩)
    hD1_sharp
    (fun y hy z hz ↦ hH i j y z (closedBall_subset_closedBall (by linarith) hy)
      (closedBall_subset_closedBall (by linarith) hz))
  calc |coordHess i j u x|
      ≤ 2 * (6 * U / (h / 4) + 2 * H * (h / 4) ^ (1 + α)) / (h / 4) + H * (h / 4) ^ α := h0s
    _ = 192 * U / h ^ 2 + 5 * H * (h / 4) ^ α := by
        rw [mul_add, add_div,
          show 2 * (2 * H * (h / 4) ^ (1 + α)) / (h / 4) =
            4 * H * ((h / 4) ^ (1 + α) / (h / 4)) by ring, h2]
        field_simp [hh.ne']; ring
    _ ≤ 192 * U / h ^ 2 + 5 * H * h ^ α := by gcongr

/-- **Sharp `C^{2,α}` global interpolation inequalities on `ℝ^d`** (ALL `d ≥ 1`, `α ∈ (0, 1)`,
`h > 0`, zero compact support required).
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Section 5.1 (Hölder spaces)" (relation := adapted)]
theorem interp_global_C2alpha {d : ℕ} {α h U H : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hU_nn : 0 ≤ U) (hH_nn : 0 ≤ H)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hU : ∀ x, |u x| ≤ U)
    (hH : ∀ i j x y, |coordHess i j u x - coordHess i j u y| ≤ H * ‖x - y‖ ^ α) :
    (∀ j x, |coordDeriv j u x| ≤ 6 * U / h + 2 * H * h ^ (1 + α)) ∧
    (∀ i j x, |coordHess i j u x| ≤ 12 * U / h ^ 2 + 5 * H * h ^ α) := by
  have hdiag : ∀ k x, |coordHess k k u x| ≤ 4 * U / h ^ 2 + 2 * H * h ^ α := fun k x ↦
    abs_coordHess_diag_le_interp (x₀ := x) (R := h) hh hα hH_nn hu k
      (fun t ht ↦ by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, norm_stdBasis, mul_one]; exact abs_le.mpr ht)
      (fun y _ ↦ hU y) (fun y _ z _ ↦ hH k k y z)
  have hD1 : ∀ j x, |coordDeriv j u x| ≤ 6 * U / h + 2 * H * h ^ (1 + α) := fun j x ↦ by
    have h0 := abs_coordDeriv_le_interp (x₀ := x) (R := h) (h := h) hh
      (by positivity) hu j
      (fun t ht ↦ by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1, norm_stdBasis, mul_one]; exact ht.2)
      (fun y _ ↦ hU y) (fun y _ ↦ hdiag j y)
    have hrpow : h ^ α * h = h ^ (1 + α) := by
      calc h ^ α * h = h ^ α * h ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = h ^ (α + 1) := (Real.rpow_add hh α 1).symm
        _ = h ^ (1 + α) := by congr 1; ring
    have heq : 2 * U / h + (4 * U / h ^ 2 + 2 * H * h ^ α) * h =
        6 * U / h + 2 * H * h ^ (1 + α) := by
      rw [add_mul, ← hrpow]; field_simp [hh.ne']; ring
    linarith
  refine ⟨hD1, fun i j x ↦ ?_⟩
  have h0 := abs_coordHess_le_interp (x₀ := x) (R := h) (h := h) hh hα hu i j
    (fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1, norm_stdBasis, mul_one]; exact ht.2)
    (fun y _ ↦ hD1 j y) (fun y _ z _ ↦ hH i j y z)
  have hrpow : h ^ (1 + α) / h = h ^ α := by
    rw [Real.rpow_add hh, Real.rpow_one, mul_div_cancel_left₀ _ hh.ne']
  calc |coordHess i j u x|
      ≤ 2 * (6 * U / h + 2 * H * h ^ (1 + α)) / h + H * h ^ α := h0
    _ = 12 * U / h ^ 2 + 5 * H * h ^ α := by
        rw [mul_add, add_div,
          show 2 * (2 * H * h ^ (1 + α)) / h = 4 * H * (h ^ (1 + α) / h) by ring, hrpow]
        field_simp [hh.ne']; ring

end HolderSeminorm

section HarmonicLiouville

/-- **Bernstein interior gradient estimate for harmonic functions** (ALL `d ≥ 1`, `R > 0`):
for any `w ∈ C³(ℝ^d)` with `Δw = 0` on `B_R(x₀)` and `|w| ≤ M` on `closedBall x₀ R`,
`∑_j (D_j w(x₀))² ≤ (2 d + 13) M² / R²`.
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Section 2.2 (Harmonic functions)" (relation := adapted)]
theorem harmonic_gradient_estimate {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (hw : ContDiff ℝ 3 w)
    (hharm : ∀ x ∈ ball x₀ R, coordLap w x = 0)
    (hbd : ∀ x ∈ closedBall x₀ R, |w x| ≤ M) :
    ∑ j : Fin d, (coordDeriv j w x₀) ^ 2 ≤ (2 * (d : ℝ) + 13) * M ^ 2 / R ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let η : E → ℝ := fun x ↦ R ^ 2 - ‖x - x₀‖ ^ 2
  let ψ : E → ℝ := fun x ↦ ∑ j : Fin d, (coordDeriv j w x) ^ 2
  let lam : ℝ := (2 * (d : ℝ) + 13) * R ^ 2
  let φ : E → ℝ := fun x ↦ (η x) ^ 2 * ψ x + lam * (w x) ^ 2
  have hd_w : ∀ x, DifferentiableAt ℝ w x := fun x ↦ hw.differentiable (by norm_num) x
  have hcw1 : ∀ j, ContDiff ℝ 2 (coordDeriv j w) := fun j ↦
    contDiff_coordDeriv (m := 2) (hw.of_le (by norm_num : ((2 : WithTop ℕ∞) + 1) ≤ 3)) j
  have hd_w1 : ∀ j x, DifferentiableAt ℝ (coordDeriv j w) x := fun j x ↦
    (hcw1 j).differentiable (by norm_num) x
  have hcw2 : ∀ k j, ContDiff ℝ 1 (coordHess k j w) := fun k j ↦
    contDiff_coordDeriv (m := 1) ((hcw1 j).of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ 2)) k
  have hd_w2 : ∀ k j x, DifferentiableAt ℝ (coordHess k j w) x := fun k j x ↦
    (hcw2 k j).differentiable (by norm_num) x
  have hη_c2 : ContDiff ℝ 2 η :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hψ_c2 : ContDiff ℝ 2 ψ := ContDiff.sum fun j _ ↦ (hcw1 j).pow 2
  have hφ_c2 : ContDiff ℝ 2 φ :=
    ((hη_c2.pow 2).mul hψ_c2).add (contDiff_const.mul ((hw.of_le (by norm_num)).pow 2))
  obtain ⟨xm, hxm_mem, hxm_max⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hR.le⟩ hφ_c2.continuous.continuousOn
  have hφ_xm_le : φ xm ≤ lam * M ^ 2 := by
    by_cases hbdry : ‖xm - x₀‖ = R
    · have hη0 : η xm = 0 := by dsimp [η]; rw [hbdry, sub_self]
      dsimp only [φ]; rw [hη0]
      rw [show (0 : ℝ) ^ 2 * ψ xm + lam * w xm ^ 2 = lam * w xm ^ 2 by ring]
      have hsq : (w xm) ^ 2 ≤ M ^ 2 := by
        have := abs_le.mp (hbd xm hxm_mem); nlinarith
      have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
      exact mul_le_mul_of_nonneg_left hsq hlam_nn
    · have hlt : ‖xm - x₀‖ < R :=
        lt_of_le_of_ne (by simpa [mem_closedBall, dist_eq_norm] using hxm_mem) hbdry
      have hxm_ball : xm ∈ ball x₀ R := by simpa [mem_ball, dist_eq_norm] using hlt
      -- At interior max `xm`, `coordHess k k φ xm ≤ 0` for all `k`, hence `coordLap φ xm ≤ 0`
      have h1d_max : ∀ k : Fin d, coordHess k k φ xm ≤ 0 := fun k ↦ by
        let g : ℝ → ℝ := fun t ↦ φ (xm + t • stdBasis d k)
        have hloc : IsLocalMax g 0 := by
          have hb : ball x₀ R ∈ 𝓝 xm := isOpen_ball.mem_nhds hxm_ball
          have hcont_l : Continuous (fun t : ℝ ↦ xm + t • stdBasis d k) :=
            continuous_const.add (continuous_id.smul continuous_const)
          filter_upwards [hcont_l.continuousAt.preimage_mem_nhds (by simpa using hb)] with t ht
          simpa [g] using isMaxOn_iff.mp hxm_max _ (ball_subset_closedBall ht)
        have hg1 : ∀ t, HasDerivAt g (coordDeriv k φ (xm + t • stdBasis d k)) t := fun t ↦
          hasDerivAt_coordDeriv_line k t (hφ_c2.differentiable (by norm_num) _)
        have hφ1_c1 : ContDiff ℝ 1 (coordDeriv k φ) :=
          contDiff_coordDeriv (m := (1 : WithTop ℕ∞))
            (hφ_c2.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ 2)) k
        have hd_φ1 : DifferentiableAt ℝ (coordDeriv k φ) (xm + (0 : ℝ) • stdBasis d k) := by
          simpa using hφ1_c1.differentiable (by norm_num) xm
        have hg2 : HasDerivAt (fun t : ℝ ↦ coordDeriv k φ (xm + t • stdBasis d k))
            (coordHess k k φ xm) 0 := by
          simpa [coordHess] using hasDerivAt_coordDeriv_line k 0 hd_φ1
        refine le_of_not_gt fun hpos ↦ ?_
        have h0_d : coordDeriv k φ xm = 0 := by simpa using hloc.hasDerivAt_eq_zero (hg1 0)
        have hgt_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < coordDeriv k φ (xm + t • stdBasis d k) := by
          have hslope : Tendsto (fun t : ℝ ↦ (coordDeriv k φ (xm + t • stdBasis d k)) / t)
              (𝓝[Ioi 0] 0) (𝓝 (coordHess k k φ xm)) := by
            have h1 := hg2.tendsto_slope_zero.mono_left
              (nhdsWithin_mono (0 : ℝ) (fun (_ : ℝ) (ht : _ ∈ Set.Ioi 0) ↦ ne_of_gt ht))
            simpa [h0_d, slope_def_field, div_eq_inv_mul] using h1
          filter_upwards [hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht0
          exact (div_pos_iff_of_pos_right ht0).mp ht
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hgt_ev
        obtain ⟨ε, hε, hmax⟩ := Metric.eventually_nhds_iff.mp hloc
        set t₀ : ℝ := min δ ε / 2
        have ht₀_pos : 0 < t₀ := by positivity
        obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g
          (fun t ↦ coordDeriv k φ (xm + t • stdBasis d k)) ht₀_pos
          (fun t _ ↦ (hg1 t).continuousAt.continuousWithinAt)
          (fun t _ ↦ hg1 t)
        have hc_pos : 0 < coordDeriv k φ (xm + c • stdBasis d k) :=
          hsub ⟨by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
            have h1 := hc.2
            have h2 := min_le_left δ ε
            dsimp [t₀] at h1; linarith, hc.1⟩
        have hg_le : g t₀ ≤ g 0 :=
          hmax (by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
            have h2 := min_le_right δ ε
            dsimp [t₀]; linarith)
        have hnonpos : (g t₀ - g 0) / t₀ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) ht₀_pos.le
        have heq' : coordDeriv k φ (xm + c • stdBasis d k) = (g t₀ - g 0) / t₀ := by
          simpa [sub_zero] using heq
        linarith
      have hΔ_le : coordLap φ xm ≤ 0 := Finset.sum_nonpos fun k _ ↦ h1d_max k
      -- Exact Bernstein identity: `Δφ(xm) ≥ 2 R² ψ(xm)`
      have hψ_zero : ψ xm = 0 := by
        have hΔ_ge : 2 * R ^ 2 * ψ xm ≤ coordLap φ xm := by
          have hη_d : ∀ k x, coordDeriv k η x = -2 * (x - x₀).ofLp k := fun k x ↦ by
            have hns : HasFDerivAt η (-(2 : ℝ) • innerSL ℝ (x - x₀)) x := by
              have h1 := ((hasFDerivAt_id x).sub_const x₀).norm_sq
              refine ((hasFDerivAt_const (R ^ 2) x).sub h1).congr_fderiv ?_
              ext v; simp
            change fderiv ℝ η x (stdBasis d k) = _
            rw [hns.fderiv]
            simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left,
              PiLp.sub_apply]
            rw [inner_stdBasis x k, inner_stdBasis x₀ k]
          have hη_dd : ∀ k x, coordHess k k η x = -2 := fun k x ↦ by
            have hfn : coordDeriv k η = fun y ↦ -2 * innerSL ℝ (stdBasis d k) (y - x₀) :=
              funext fun y ↦ by rw [hη_d k y, innerSL_apply_apply, real_inner_comm, inner_stdBasis]
            change fderiv ℝ (coordDeriv k η) x (stdBasis d k) = -2
            rw [hfn]
            have hfd : HasFDerivAt (fun y : E ↦ -2 * innerSL ℝ (stdBasis d k) (y - x₀)) _ x :=
              (((innerSL ℝ (stdBasis d k)).hasFDerivAt (x := x - x₀)).comp x
                ((hasFDerivAt_id x).sub_const x₀)).const_mul (-2)
            rw [hfd.fderiv]; simp [stdBasis]
          have hw2_dd : ∀ k, coordHess k k (fun x ↦ (w x) ^ 2) xm =
              2 * (coordDeriv k w xm) ^ 2 + 2 * w xm * coordHess k k w xm := fun k ↦ by
            have h1 : coordDeriv k (fun x ↦ (w x) ^ 2) = fun y ↦ 2 * w y * coordDeriv k w y :=
              funext fun y ↦ by
                change fderiv ℝ (fun z ↦ (w z) ^ 2) y (stdBasis d k) = _
                rw [((hd_w y).hasFDerivAt.pow 2).fderiv]; simp [coordDeriv]
            change fderiv ℝ (coordDeriv k (fun x ↦ (w x) ^ 2)) xm (stdBasis d k) = _
            rw [h1]
            have hfd' : HasFDerivAt (fun y ↦ 2 * w y * coordDeriv k w y) _ xm :=
              (((hd_w xm).hasFDerivAt.const_mul 2).mul (hd_w1 k xm).hasFDerivAt
                ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            rw [hfd'.fderiv]
            simp only [add_apply, smul_apply, smul_eq_mul]
            change 2 * w xm * coordHess k k w xm + coordDeriv k w xm * (2 * coordDeriv k w xm) = _
            ring
          have hψ_d : ∀ k x, coordDeriv k ψ x =
              2 * ∑ j : Fin d, coordDeriv j w x * coordHess k j w x := fun k x ↦ by
            have hfd' : HasFDerivAt ψ _ x :=
              (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
                ((hd_w1 j x).hasFDerivAt.pow 2)).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ by simp [ψ])
            change fderiv ℝ ψ x (stdBasis d k) = _
            rw [hfd'.fderiv, _root_.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
            change 2 * coordDeriv j w x ^ (2 - 1) * coordHess k j w x = _
            norm_num; ring
          have hψ_dd : ∀ k, coordHess k k ψ xm =
              2 * ∑ j : Fin d, (coordHess k j w xm) ^ 2 +
              2 * ∑ j : Fin d, coordDeriv j w xm * coordDeriv k (coordHess k j w) xm := fun k ↦ by
            change fderiv ℝ (coordDeriv k ψ) xm (stdBasis d k) = _
            rw [show coordDeriv k ψ = fun y ↦ 2 * ∑ j : Fin d, coordDeriv j w y * coordHess k j w y
              from funext (hψ_d k)]
            have hfd : HasFDerivAt (fun y ↦ 2 * ∑ j : Fin d, coordDeriv j w y * coordHess k j w y)
                _ xm :=
              ((HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
                ((hd_w1 j xm).hasFDerivAt.mul (hd_w2 k j xm).hasFDerivAt)).const_mul 2
              ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply])
            rw [hfd.fderiv]
            simp only [smul_apply, _root_.sum_apply, smul_eq_mul, add_apply]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change 2 * (coordDeriv j w xm * coordDeriv k (coordHess k j w) xm +
                coordHess k j w xm * coordHess k j w xm) = _
            ring
          have hschwarz : ∀ j : Fin d,
              ∑ k : Fin d, coordDeriv k (coordHess k j w) xm = 0 := fun j ↦ by
            have hzero : coordLap w =ᶠ[𝓝 xm] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_ball.mem_nhds hxm_ball] with y hy; exact hharm y hy
            have hdΔ : coordDeriv j (coordLap w) xm = 0 := by
              change fderiv ℝ (coordLap w) xm (stdBasis d j) = 0
              rw [hzero.fderiv_eq, fderiv_const_apply]; simp
            have hsum_d : coordDeriv j (coordLap w) xm =
                ∑ k : Fin d, coordDeriv j (coordHess k k w) xm := by
              change fderiv ℝ (fun y ↦ ∑ k : Fin d, coordHess k k w y) xm (stdBasis d j) = _
              have hfd : HasFDerivAt (fun y ↦ ∑ k : Fin d, coordHess k k w y) _ xm :=
                (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
                  (hd_w2 k k xm).hasFDerivAt).congr_of_eventuallyEq
                  (Eventually.of_forall fun _ ↦ by simp)
              rw [hfd.fderiv, _root_.sum_apply]
              rfl
            have hcomm : ∀ k : Fin d,
                coordDeriv k (coordHess k j w) xm = coordDeriv j (coordHess k k w) xm := fun k ↦ by
              have hsym1 : coordHess k j w = coordHess j k w := funext fun y ↦ by
                have hs := ContDiffAt.isSymmSndFDerivAt (n := 2)
                  ((hw.of_le (by norm_num)).contDiffAt (x := y)) (by simp)
                have h1 := hs.eq (stdBasis d k) (stdBasis d j)
                have h2 : ∀ a b : Fin d, fderiv ℝ (fderiv ℝ w) y (stdBasis d a) (stdBasis d b) =
                    coordHess a b w y := fun a b ↦ by
                  have hfd := ((hw.fderiv_right (m := 2) (by norm_num)).differentiable
                    (by norm_num) y).hasFDerivAt
                  change fderiv ℝ (fderiv ℝ w) y (stdBasis d a) (stdBasis d b) =
                    fderiv ℝ (fun z ↦ fderiv ℝ w z (stdBasis d b)) y (stdBasis d a)
                  have hc : HasFDerivAt (fun z ↦ fderiv ℝ w z (stdBasis d b)) _ y :=
                    ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d b)).hasFDerivAt.comp
                      y hfd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
                  rw [hc.fderiv]; rfl
                rwa [h2 k j, h2 j k] at h1
              rw [hsym1]
              have hs2 := ContDiffAt.isSymmSndFDerivAt (n := 2)
                ((hcw1 k).contDiffAt (x := xm)) (by simp)
              have h1 := hs2.eq (stdBasis d k) (stdBasis d j)
              have h2 : ∀ a b : Fin d,
                  fderiv ℝ (fderiv ℝ (coordDeriv k w)) xm (stdBasis d a) (stdBasis d b) =
                  coordDeriv a (coordHess b k w) xm := fun a b ↦ by
                have hfd := (((hcw1 k).fderiv_right (m := 1) (by norm_num)).differentiable
                  (by norm_num) xm).hasFDerivAt
                change fderiv ℝ (fderiv ℝ (coordDeriv k w)) xm (stdBasis d a) (stdBasis d b) =
                  fderiv ℝ (fun z ↦ fderiv ℝ (coordDeriv k w) z (stdBasis d b)) xm (stdBasis d a)
                have hc : HasFDerivAt (fun z ↦ fderiv ℝ (coordDeriv k w) z (stdBasis d b)) _ xm :=
                  ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d b)).hasFDerivAt.comp
                    xm hfd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
                rw [hc.fderiv]; rfl
              rwa [h2 k j, h2 j k] at h1
            simp_rw [hcomm]; linarith [hdΔ, hsum_d]
          have hΔψ : coordLap ψ xm = 2 * ∑ k : Fin d, ∑ j : Fin d, (coordHess k j w xm) ^ 2 := by
            unfold coordLap; simp_rw [hψ_dd, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h0 : ∑ k : Fin d, ∑ j : Fin d,
                coordDeriv j w xm * coordDeriv k (coordHess k j w) xm = 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [← Finset.mul_sum, hschwarz j, mul_zero]
            rw [h0, mul_zero, add_zero]
          have hη2_d : ∀ k x, coordDeriv k (fun y ↦ (η y) ^ 2) x = 2 * η x * coordDeriv k η x :=
            fun k x ↦ by
              change fderiv ℝ (fun y ↦ (η y) ^ 2) x (stdBasis d k) = _
              rw [((hη_c2.differentiable (by norm_num) x).hasFDerivAt.pow 2).fderiv]
              simp [coordDeriv]
          have hη2_dd : ∀ k, coordHess k k (fun y ↦ (η y) ^ 2) xm =
              2 * (coordDeriv k η xm) ^ 2 - 4 * η xm := fun k ↦ by
            have hd_ηk : DifferentiableAt ℝ (coordDeriv k η) xm :=
              (contDiff_coordDeriv (m := 1)
                (hη_c2.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ 2)) k).differentiable
                (by norm_num) xm
            change fderiv ℝ (coordDeriv k (fun y ↦ (η y) ^ 2)) xm (stdBasis d k) = _
            rw [show coordDeriv k (fun y ↦ (η y) ^ 2) = fun y ↦ 2 * η y * coordDeriv k η y from
              funext (hη2_d k)]
            have hfd : HasFDerivAt (fun y ↦ 2 * η y * coordDeriv k η y) _ xm :=
              (((hη_c2.differentiable (by norm_num) xm).hasFDerivAt.const_mul 2).mul
                hd_ηk.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            rw [hfd.fderiv]
            simp only [add_apply, smul_apply, smul_eq_mul]
            have hdd : fderiv ℝ (coordDeriv k η) xm (stdBasis d k) = -2 := hη_dd k xm
            change 2 * η xm * fderiv ℝ (coordDeriv k η) xm (stdBasis d k) +
              coordDeriv k η xm * (2 * coordDeriv k η xm) = _
            rw [hdd]; ring
          have hφ_dd : ∀ k, coordHess k k φ xm =
              coordHess k k (fun y ↦ (η y) ^ 2) xm * ψ xm +
              2 * coordDeriv k (fun y ↦ (η y) ^ 2) xm * coordDeriv k ψ xm +
              (η xm) ^ 2 * coordHess k k ψ xm +
              lam * coordHess k k (fun y ↦ (w y) ^ 2) xm := fun k ↦ by
            have hη2_c2 : ContDiff ℝ 2 (fun y ↦ (η y) ^ 2) := hη_c2.pow 2
            have hfd_p : ∀ y, coordDeriv k φ y =
                coordDeriv k (fun z ↦ (η z) ^ 2) y * ψ y + (η y) ^ 2 * coordDeriv k ψ y +
                lam * coordDeriv k (fun z ↦ (w z) ^ 2) y := fun y ↦ by
              have h1 := (hη2_c2.differentiable (by norm_num) y).hasFDerivAt.mul
                (hψ_c2.differentiable (by norm_num) y).hasFDerivAt
              have h2 := ((hd_w y).hasFDerivAt.pow 2).const_mul lam
              have hf : HasFDerivAt φ _ y :=
                (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [φ])
              change fderiv ℝ φ y (stdBasis d k) = _
              rw [hf.fderiv]
              have hw2d : fderiv ℝ (fun z ↦ (w z) ^ 2) y (stdBasis d k) =
                  2 * w y * fderiv ℝ w y (stdBasis d k) := by
                rw [((hd_w y).hasFDerivAt.pow 2).fderiv]; simp
              simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
                coordDeriv, hw2d]
              norm_num; ring
            change fderiv ℝ (coordDeriv k φ) xm (stdBasis d k) = _
            rw [show coordDeriv k φ = _ from funext hfd_p]
            have h1 := ((contDiff_coordDeriv (m := 1)
              (hη2_c2.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ 2)) k).differentiable
              (by norm_num) xm).hasFDerivAt.mul (hψ_c2.differentiable (by norm_num) xm).hasFDerivAt
            have h2 := (hη2_c2.differentiable (by norm_num) xm).hasFDerivAt.mul
              ((contDiff_coordDeriv (m := 1)
                (hψ_c2.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ 2)) k).differentiable
                (by norm_num) xm).hasFDerivAt
            have h3 := ((contDiff_coordDeriv (m := 1)
              (by simpa using (hw.of_le (by norm_num)).pow 2) k
              ).differentiable (by norm_num) xm).hasFDerivAt.const_mul lam
            have hf : HasFDerivAt (fun y ↦
                coordDeriv k (fun z ↦ (η z) ^ 2) y * ψ y + (η y) ^ 2 * coordDeriv k ψ y +
                lam * coordDeriv k (fun z ↦ (w z) ^ 2) y) _ xm :=
              ((h1.add h2).add h3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            rw [hf.fderiv]; simp [coordHess, coordDeriv]; ring
          have hΔφ : coordLap φ xm =
              (2 * (∑ k : Fin d, (coordDeriv k η xm) ^ 2) - 4 * (d : ℝ) * η xm) * ψ xm +
              (8 * η xm * ∑ k : Fin d, ∑ j : Fin d,
                coordDeriv k η xm * coordDeriv j w xm * coordHess k j w xm) +
              (η xm) ^ 2 * (2 * ∑ k : Fin d, ∑ j : Fin d, (coordHess k j w xm) ^ 2) +
              2 * lam * ψ xm := by
            unfold coordLap; simp_rw [hφ_dd, Finset.sum_add_distrib]
            have ht1 : ∑ k : Fin d, coordHess k k (fun y ↦ (η y) ^ 2) xm * ψ xm =
                (2 * (∑ k : Fin d, (coordDeriv k η xm) ^ 2) - 4 * (d : ℝ) * η xm) * ψ xm := by
              rw [← Finset.sum_mul]; congr 1
              simp_rw [hη2_dd, Finset.sum_sub_distrib, ← Finset.mul_sum]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            have ht2 : ∑ k : Fin d, 2 * coordDeriv k (fun y ↦ (η y) ^ 2) xm * coordDeriv k ψ xm =
                8 * η xm * ∑ k : Fin d, ∑ j : Fin d,
                  coordDeriv k η xm * coordDeriv j w xm * coordHess k j w xm := by
              simp_rw [hη2_d, hψ_d, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            have ht3 : ∑ k : Fin d, (η xm) ^ 2 * coordHess k k ψ xm =
                (η xm) ^ 2 * (2 * ∑ k : Fin d, ∑ j : Fin d, (coordHess k j w xm) ^ 2) := by
              rw [← Finset.mul_sum]; exact congrArg ((η xm) ^ 2 * ·) hΔψ
            have ht4 : ∑ k : Fin d, lam * coordHess k k (fun y ↦ (w y) ^ 2) xm =
                2 * lam * ψ xm := by
              rw [← Finset.mul_sum]; simp_rw [hw2_dd, Finset.sum_add_distrib, ← Finset.mul_sum,
                show ∑ k : Fin d, coordHess k k w xm = 0 from hharm xm hxm_ball]
              dsimp [ψ]; ring
            rw [ht1, ht2, ht3, ht4]
          have hcross : -(2 * (η xm) ^ 2 * ∑ k : Fin d, ∑ j : Fin d, (coordHess k j w xm) ^ 2) -
              8 * (∑ k : Fin d, (coordDeriv k η xm) ^ 2) * ψ xm ≤
              8 * η xm * ∑ k : Fin d, ∑ j : Fin d,
                coordDeriv k η xm * coordDeriv j w xm * coordHess k j w xm := by
            have hpt : ∀ k j : Fin d,
                -(2 * (η xm) ^ 2 * (coordHess k j w xm) ^ 2) -
                8 * (coordDeriv k η xm) ^ 2 * (coordDeriv j w xm) ^ 2 ≤
                8 * η xm * (coordDeriv k η xm * coordDeriv j w xm * coordHess k j w xm) :=
              fun k j ↦ by
                nlinarith [sq_nonneg (η xm * coordHess k j w xm +
                  2 * coordDeriv k η xm * coordDeriv j w xm)]
            have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
              Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt k j
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
            have hr : ∑ k : Fin d, ∑ j : Fin d,
                8 * (coordDeriv k η xm) ^ 2 * (coordDeriv j w xm) ^ 2 =
                8 * (∑ k : Fin d, (coordDeriv k η xm) ^ 2) * ψ xm := by
              dsimp [ψ]
              have h1 : ∀ k : Fin d, ∑ j : Fin d,
                  8 * (coordDeriv k η xm) ^ 2 * (coordDeriv j w xm) ^ 2 =
                  8 * (coordDeriv k η xm) ^ 2 * ∑ j : Fin d, (coordDeriv j w xm) ^ 2 :=
                fun k ↦ (Finset.mul_sum _ _ _).symm
              simp_rw [h1]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            have hsum' : -(2 * (η xm) ^ 2 * ∑ k : Fin d, ∑ j : Fin d, (coordHess k j w xm) ^ 2) -
                ∑ k : Fin d, ∑ j : Fin d,
                  8 * (coordDeriv k η xm) ^ 2 * (coordDeriv j w xm) ^ 2 ≤
                8 * η xm * ∑ k : Fin d, ∑ j : Fin d,
                  coordDeriv k η xm * coordDeriv j w xm * coordHess k j w xm := by
              simpa [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib] using hsum
            rw [hr] at hsum'; exact hsum'
          have hgradη_le : ∑ k : Fin d, (coordDeriv k η xm) ^ 2 ≤ 4 * R ^ 2 := by
            simp_rw [hη_d]
            have hns : ∑ k : Fin d, (-2 * (xm - x₀).ofLp k) ^ 2 = 4 * ‖xm - x₀‖ ^ 2 := by
              have := EuclideanSpace.norm_sq_eq (xm - x₀)
              rw [show 4 * ‖xm - x₀‖ ^ 2 = 4 * ∑ k : Fin d, (xm - x₀).ofLp k ^ 2 by
                rw [this]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
                  simp [Real.norm_eq_abs, sq_abs]]
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hns]; nlinarith [hlt, norm_nonneg (xm - x₀)]
          have hη_nn : 0 ≤ η xm := by dsimp [η]; nlinarith [hlt, norm_nonneg (xm - x₀)]
          have hη_le : η xm ≤ R ^ 2 := by dsimp [η]; nlinarith [sq_nonneg ‖xm - x₀‖]
          have hψ_nn : 0 ≤ ψ xm := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          rw [hΔφ]; dsimp [lam]
          have h1 : 0 ≤ η xm * ψ xm := mul_nonneg hη_nn hψ_nn
          have h2 : η xm * ψ xm ≤ R ^ 2 * ψ xm := mul_le_mul_of_nonneg_right hη_le hψ_nn
          have h3 : (∑ k : Fin d, (coordDeriv k η xm) ^ 2) * ψ xm ≤ 4 * R ^ 2 * ψ xm :=
            mul_le_mul_of_nonneg_right hgradη_le hψ_nn
          have h4 : 0 ≤ (∑ k : Fin d, (coordDeriv k η xm) ^ 2) * ψ xm :=
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hψ_nn
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith [hcross]
        have hψ_nn : 0 ≤ ψ xm := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        nlinarith [sq_pos_of_pos hR]
      dsimp only [φ]; rw [hψ_zero, mul_zero, zero_add]
      have hsq : (w xm) ^ 2 ≤ M ^ 2 := by
        have := abs_le.mp (hbd xm hxm_mem); nlinarith
      have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
      exact mul_le_mul_of_nonneg_left hsq hlam_nn
  have h0_le : R ^ 4 * ψ x₀ ≤ φ xm := by
    have h1 : φ x₀ ≤ φ xm := isMaxOn_iff.mp hxm_max _ (mem_closedBall_self hR.le)
    have hη0 : (η x₀) ^ 2 = R ^ 4 := by dsimp [η]; simp; ring
    have hnn : 0 ≤ lam * (w x₀) ^ 2 := mul_nonneg (by dsimp [lam]; positivity) (sq_nonneg _)
    dsimp only [φ] at h1; rw [hη0] at h1; linarith
  have htot : R ^ 4 * ψ x₀ ≤ (2 * (d : ℝ) + 13) * R ^ 2 * M ^ 2 := h0_le.trans hφ_xm_le
  have hdiv := (div_le_div_iff_of_pos_right (pow_pos hR 4)).mpr htot
  rw [mul_div_cancel_left₀ _ (pow_pos hR 4).ne'] at hdiv
  calc ψ x₀ ≤ (2 * (d : ℝ) + 13) * R ^ 2 * M ^ 2 / R ^ 4 := hdiv
    _ = (2 * (d : ℝ) + 13) * M ^ 2 / R ^ 2 := by field_simp [hR.ne']

/-- Mollification `u_ε(x) = ∫ y, ρ_ε(y) * u(x - y)` using Mathlib's `ContDiffBump.normed`. -/
def mollify {d : ℕ} (ε : ℝ) (hε : 0 < ε) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d),
    (⟨ε / 2, ε, by linarith, by linarith⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed
      volume y * u (x - y)

lemma mollify_contDiff_top {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε hε u) := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨ε / 2, ε, by linarith, by linarith⟩
  have heq : mollify ε hε u = MeasureTheory.convolution (φ.normed volume) u
      (ContinuousLinearMap.mul ℝ ℝ) volume := funext fun x ↦ by
    unfold mollify MeasureTheory.convolution
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [φ])
  rw [heq]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff_normed (hu.locallyIntegrable)

lemma mollify_coordDeriv {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (k : Fin d) :
    coordDeriv k (mollify ε hε u) = mollify ε hε (coordDeriv k u) := by
  ext x
  let E := EuclideanSpace ℝ (Fin d)
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, by linarith, by linarith⟩
  have hcomp : IsCompact (closedBall x (ε + 1)) := isCompact_closedBall x (ε + 1)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hu.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _)
    (hB x (mem_closedBall_self (by linarith)))
  have hF_fd : ∀ z ∈ ball x 1, ∀ y : E,
      HasFDerivAt (fun w : E ↦ φ.normed volume y * u (w - y))
        (φ.normed volume y • fderiv ℝ u (z - y)) z := fun z _ y ↦ by
    have h1 := ((hu.differentiable (by norm_num) (z - y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const y)).const_mul (φ.normed volume y)
    exact h1.congr_fderiv (by ext v; simp)
  have hbound : ∀ y : E, ∀ z ∈ ball x 1,
      ‖φ.normed volume y • fderiv ℝ u (z - y)‖ ≤ φ.normed volume y * B := fun y z hz ↦ by
    by_cases hy : y ∈ closedBall (0 : E) ε
    · have hzy : z - y ∈ closedBall x (ε + 1) := by
        rw [mem_closedBall, dist_eq_norm] at hy ⊢
        rw [mem_ball, dist_eq_norm] at hz
        calc ‖z - y - x‖ = ‖(z - x) - y‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 1 + ε := add_le_add hz.le (by simpa using hy)
          _ = ε + 1 := by ring
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hB (z - y) hzy) (φ.nonneg_normed y)
    · have h0 : φ.normed volume y = 0 := by
        have hnot : y ∉ ball (0 : E) ε := fun hm ↦ hy (ball_subset_closedBall hm)
        exact φ.normed_def (μ := volume) y ▸ by
          rw [φ.zero_of_le_dist (by rw [Metric.mem_ball, not_lt] at hnot; exact hnot), zero_div]
      simp [h0]
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w y ↦ φ.normed volume y * u (w - y))
    (F' := fun w y ↦ φ.normed volume y • fderiv ℝ u (w - y))
    (bound := fun y ↦ φ.normed volume y * B)
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    (Eventually.of_forall fun z ↦
      (φ.continuous_normed.mul (hu.continuous.comp (continuous_const.sub continuous_id))
        ).aestronglyMeasurable)
    ((φ.continuous_normed.mul (hu.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right)
    ((φ.continuous_normed.smul ((hu.fderiv_right (m := 0) (by norm_num)).continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall hbound)
    (φ.integrable_normed.mul_const B)
    (Eventually.of_forall fun y z hz ↦ hF_fd z hz y)
  have hf_eq : mollify ε hε u = fun w ↦ ∫ y, φ.normed volume y * u (w - y) := rfl
  change fderiv ℝ (mollify ε hε u) x (stdBasis d k) = _
  rw [hf_eq, hres.fderiv, ContinuousLinearMap.integral_apply]
  · unfold mollify coordDeriv
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [smul_apply, φ])
  · exact (φ.continuous_normed.smul ((hu.fderiv_right (m := 0) (by norm_num)).continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right

lemma mollify_coordHess {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (i j : Fin d) :
    coordHess i j (mollify ε hε u) = mollify ε hε (coordHess i j u) := by
  unfold coordHess
  rw [mollify_coordDeriv hε (hu.of_le (by norm_num)) j,
    mollify_coordDeriv hε (contDiff_coordDeriv (m := 1) hu j) i]

lemma mollify_coordLap {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    coordLap (mollify ε hε u) x = mollify ε hε (coordLap u) x := by
  unfold coordLap
  simp_rw [mollify_coordHess hε hu]
  unfold mollify
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Finset.mul_sum])
  · intro k _
    let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨ε / 2, ε, by linarith, by linarith⟩
    exact (φ.continuous_normed.mul
      ((contDiff_coordHess (m := 0) (by simpa using hu) k k).continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right

lemma mollify_holder_le {d : ℕ} {ε α H : ℝ} (hε : 0 < ε) (_hH_nn : 0 ≤ H)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hH : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : EuclideanSpace ℝ (Fin d)) :
    |mollify ε hε f x - mollify ε hε f y| ≤ H * ‖x - y‖ ^ α := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨ε / 2, ε, by linarith, by linarith⟩
  have h1 : Integrable (fun z ↦ φ.normed volume z * f (x - z)) volume :=
    (φ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
  have h2 : Integrable (fun z ↦ φ.normed volume z * f (y - z)) volume :=
    (φ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
  have hφ_int : ∫ z, φ.normed volume z = 1 := φ.integral_normed
  unfold mollify
  rw [← integral_sub h1 h2]
  calc |∫ z, φ.normed volume z * f (x - z) - φ.normed volume z * f (y - z)|
      ≤ ∫ z, |φ.normed volume z * f (x - z) - φ.normed volume z * f (y - z)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, φ.normed volume z * (H * ‖x - y‖ ^ α) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (φ.integrable_normed.mul_const _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed z)]
        refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed z)
        have h := hH (x - z) (y - z)
        rwa [show (x - z) - (y - z) = x - y by abel] at h
    _ = (∫ z, φ.normed volume z) * (H * ‖x - y‖ ^ α) := integral_mul_const _ _
    _ = H * ‖x - y‖ ^ α := by rw [hφ_int, one_mul]

/-- **Global Harmonic Liouville Theorem of Order `2 + α`** (ALL `d ≥ 1`, `α ∈ (0, 1)`):
any entire `C²(ℝ^d)` harmonic function (`Δu = 0`) with globally bounded `[D²u]_{C^{0,α}(ℝ^d)}`
has **constant Hessian** `∀ x y, D_i D_j u x = D_i D_j u y`.
Adapted from [simon1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite simon1997 "Section 2.2 (Harmonic functions)" (relation := adapted)]
theorem harmonic_liouville_c2alpha {d : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hharm : ∀ x, coordLap u x = 0)
    (hH : ∀ i j, HasHolderBound α Set.univ (coordHess i j u)) :
    ∀ i j x y, coordHess i j u x = coordHess i j u y := by
  intro i j x y
  obtain ⟨H, hH_nn, hH_bd⟩ := hH i j
  have hconst_ε : ∀ (ε : ℝ) (hε : 0 < ε),
      coordHess i j (mollify ε hε u) x = coordHess i j (mollify ε hε u) y := fun ε hε ↦ by
    let uε := mollify ε hε u
    have huε_c : ContDiff ℝ (⊤ : ℕ∞) uε := mollify_contDiff_top hε hu.continuous
    let w := coordHess i j uε
    have hw_c : ContDiff ℝ 3 w :=
      contDiff_coordHess (m := 3) (huε_c.of_le (by simp)) i j
    have hw_harm : ∀ z, coordLap w z = 0 := fun z ↦ by
      have hΔ0 : coordLap uε = fun _ ↦ (0 : ℝ) := funext fun p ↦ by
        rw [mollify_coordLap hε hu p]
        simp [mollify, hharm]
      -- Schwarz symmetry on `C^∞` function `uε`: `Δ(D_i D_j uε) = D_i D_j (Δ uε) = 0`!
      have hcomm : ∀ a b : Fin d, coordHess a b uε = coordHess b a uε := fun a b ↦
        funext fun p ↦ by
          have hs := ContDiffAt.isSymmSndFDerivAt (n := 2)
            ((huε_c.of_le (by simp)).contDiffAt (x := p)) (by simp)
          have h1 := hs.eq (stdBasis d a) (stdBasis d b)
          have h2 : ∀ r t : Fin d, fderiv ℝ (fderiv ℝ uε) p (stdBasis d r) (stdBasis d t) =
              coordHess r t uε p := fun r t ↦ by
            have hfd := ((huε_c.fderiv_right (m := 2) (by simp)).differentiable
              (by norm_num) p).hasFDerivAt
            have hc : HasFDerivAt (fun q ↦ fderiv ℝ uε q (stdBasis d t)) _ p :=
              ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d t)).hasFDerivAt.comp p hfd
                ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            change fderiv ℝ (fderiv ℝ uε) p (stdBasis d r) (stdBasis d t) =
              fderiv ℝ (fun q ↦ fderiv ℝ uε q (stdBasis d t)) p (stdBasis d r)
            rw [hc.fderiv]; rfl
          rwa [h2 a b, h2 b a] at h1
      have hcomm3 : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 3 f →
          ∀ a b c : Fin d,
          coordDeriv a (coordHess b c f) = coordDeriv b (coordHess a c f) := fun f hf a b c ↦
        funext fun p ↦ by
          have hfc : ContDiff ℝ 2 (coordDeriv c f) :=
            contDiff_coordDeriv (m := 2) (hf.of_le (by norm_num)) c
          have hs := ContDiffAt.isSymmSndFDerivAt (n := 2) (hfc.contDiffAt (x := p)) (by simp)
          have h1 := hs.eq (stdBasis d a) (stdBasis d b)
          have h2 : ∀ r t : Fin d,
              fderiv ℝ (fderiv ℝ (coordDeriv c f)) p (stdBasis d r) (stdBasis d t) =
              coordDeriv r (coordHess t c f) p := fun r t ↦ by
            have hfd := ((hfc.fderiv_right (m := 1) (by norm_num)).differentiable
              (by norm_num) p).hasFDerivAt
            have hc : HasFDerivAt (fun q ↦ fderiv ℝ (coordDeriv c f) q (stdBasis d t)) _ p :=
              ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d t)).hasFDerivAt.comp p hfd
                ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            change fderiv ℝ (fderiv ℝ (coordDeriv c f)) p (stdBasis d r) (stdBasis d t) =
              fderiv ℝ (fun q ↦ fderiv ℝ (coordDeriv c f) q (stdBasis d t)) p (stdBasis d r)
            rw [hc.fderiv]; rfl
          rwa [h2 a b, h2 b a] at h1
      have h4 : ∀ k : Fin d, coordHess k k w z = coordHess i j (coordHess k k uε) z := fun k ↦ by
        have hc1 : ∀ a b : Fin d,
            coordDeriv a (coordHess k b uε) = coordDeriv b (coordHess k a uε) := fun a b ↦ by
            calc coordDeriv a (coordHess k b uε)
                = coordDeriv a (coordHess b k uε) := by rw [hcomm k b]
              _ = coordDeriv b (coordHess a k uε) :=
                  hcomm3 uε (huε_c.of_le (by simp)) a b k
              _ = coordDeriv b (coordHess k a uε) := by rw [hcomm a k]
        unfold w
        change coordDeriv k (coordDeriv k (coordHess i j uε)) z =
          coordDeriv i (coordDeriv j (coordHess k k uε)) z
        rw [show coordDeriv k (coordHess i j uε) = coordDeriv i (coordHess k j uε) from
          hcomm3 uε (huε_c.of_le (by simp)) k i j]
        rw [show coordDeriv k (coordDeriv i (coordHess k j uε)) =
            coordDeriv i (coordDeriv k (coordHess k j uε)) from
          hcomm3 (coordDeriv j uε) (contDiff_coordDeriv (m := 3) (huε_c.of_le (by simp)) j) k i k]
        rw [show coordDeriv k (coordHess k j uε) = coordDeriv j (coordHess k k uε) from hc1 k j]
      have hsum_comm : coordLap w z = coordHess i j (coordLap uε) z := by
        unfold coordLap; simp_rw [h4]
        have h1 : coordDeriv j (fun q ↦ ∑ k : Fin d, coordHess k k uε q) =
            fun q ↦ ∑ k : Fin d, coordDeriv j (coordHess k k uε) q := funext fun q ↦ by
          have hfd : HasFDerivAt (fun p ↦ ∑ k : Fin d, coordHess k k uε p) _ q :=
            (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
              ((contDiff_coordHess (m := 2) (huε_c.of_le (by simp)) k k).differentiable
                (by norm_num) q).hasFDerivAt).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ by simp)
          change fderiv ℝ _ q (stdBasis d j) = _
          rw [hfd.fderiv, _root_.sum_apply]; rfl
        change ∑ k : Fin d, coordDeriv i (coordDeriv j (coordHess k k uε)) z =
          coordDeriv i (coordDeriv j (fun q ↦ ∑ k : Fin d, coordHess k k uε q)) z
        rw [h1]
        have hfd : HasFDerivAt (fun q ↦ ∑ k : Fin d, coordDeriv j (coordHess k k uε) q) _ z :=
          (HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
            ((contDiff_coordDeriv (m := 1)
              (contDiff_coordHess (m := 2) (huε_c.of_le (by simp)) k k) j).differentiable
              (by norm_num) z).hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by simp)
        change _ = fderiv ℝ _ z (stdBasis d i)
        rw [hfd.fderiv, _root_.sum_apply]; rfl
      rw [hsum_comm, hΔ0]
      change fderiv ℝ (fun q ↦ fderiv ℝ (fun _ ↦ (0 : ℝ)) q (stdBasis d j)) z (stdBasis d i) = 0
      simp
    have hgrad_zero : ∀ z k, coordDeriv k w z = 0 := fun z k ↦ by
      have hsq_le : ∀ R : ℝ, 0 < R →
          (coordDeriv k w z) ^ 2 ≤ (2 * (d : ℝ) + 13) * H ^ 2 * R ^ (2 * (α - 1)) := fun R hR ↦ by
        let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ w p - w z
        have hw₀_c : ContDiff ℝ 3 w₀ := hw_c.sub contDiff_const
        have hw₀_harm : ∀ p ∈ ball z R, coordLap w₀ p = 0 := fun p _ ↦ by
          have hd_eq : ∀ a : Fin d, coordDeriv a w₀ = coordDeriv a w := fun a ↦
            funext fun q ↦ by
              change fderiv ℝ (fun r ↦ w r - w z) q (stdBasis d a) = _
              rw [fderiv_sub_const]; rfl
          unfold coordLap coordHess; simp_rw [hd_eq]; exact hw_harm p
        have hw₀_bd : ∀ p ∈ closedBall z R, |w₀ p| ≤ H * R ^ α := fun p hp ↦ by
          dsimp only [w₀, w]; rw [mollify_coordHess hε hu i j]
          have hc_ij : Continuous (coordHess i j u) :=
            contDiff_coordHess (m := 0) (by simpa using hu) i j |>.continuous
          have h1 := mollify_holder_le hε hH_nn hc_ij
            (fun a b ↦ hH_bd a (mem_univ _) b (mem_univ _)) p z
          have hd : ‖p - z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hp
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hd hα.le) hH_nn)
        have hg := harmonic_gradient_estimate hR (mul_nonneg hH_nn (Real.rpow_nonneg hR.le _))
          hw₀_c hw₀_harm hw₀_bd
        have hterm : (coordDeriv k w z) ^ 2 ≤ ∑ a : Fin d, (coordDeriv a w₀ z) ^ 2 := by
          have heq : coordDeriv k w₀ z = coordDeriv k w z := by
            change fderiv ℝ (fun r ↦ w r - w z) z (stdBasis d k) = _
            rw [fderiv_sub_const]; rfl
          rw [← heq]
          exact Finset.single_le_sum (fun a _ ↦ sq_nonneg (coordDeriv a w₀ z)) (Finset.mem_univ k)
        refine hterm.trans (hg.trans_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast (R ^ α) 2, ← Real.rpow_mul hR.le]
        have hr : R ^ (α * (2 : ℕ)) / R ^ 2 = R ^ (2 * (α - 1)) := by
          rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hR]; congr 1; push_cast; ring
        rw [mul_div_assoc, mul_div_assoc, hr]; ring
      have htend : Tendsto (fun R : ℝ ↦ (2 * (d : ℝ) + 13) * H ^ 2 * R ^ (2 * (α - 1)))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun R : ℝ ↦ R ^ (-(2 * (1 - α)))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith)
        have h1 := h0.const_mul ((2 * (d : ℝ) + 13) * H ^ 2)
        rw [mul_zero] at h1
        exact h1.congr fun R ↦ by congr 2; ring
      have hle0 : (coordDeriv k w z) ^ 2 ≤ 0 :=
        ge_of_tendsto htend (eventually_atTop.mpr ⟨(1 : ℝ), fun R hR ↦
          hsq_le R (lt_of_lt_of_le zero_lt_one hR)⟩)
      nlinarith [sq_nonneg (coordDeriv k w z)]
    have hfderiv_zero : ∀ z, fderiv ℝ w z = 0 := fun z ↦ by
      ext v
      have hrep : v = ∑ k : Fin d, v.ofLp k • stdBasis d k := by
        ext k; simp [stdBasis, Pi.single_apply]
      rw [hrep, map_sum, zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, smul_eq_mul, show fderiv ℝ w z (stdBasis d k) = coordDeriv k w z from rfl,
          hgrad_zero z k, mul_zero]
    exact is_const_of_fderiv_eq_zero (hw_c.differentiable (by norm_num)) hfderiv_zero x y
  -- Let `ε = (m + 1)⁻¹ → 0⁺` via `ContDiffBump.convolution_tendsto_right_of_continuous`
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun m ↦
    ⟨((m : ℝ) + 1)⁻¹ / 2, ((m : ℝ) + 1)⁻¹, by positivity,
      by linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]⟩
  have hlim_pt : ∀ z, Tendsto (fun m : ℕ ↦ mollify ((m : ℝ) + 1)⁻¹ (by positivity)
      (coordHess i j u) z) atTop (𝓝 (coordHess i j u z)) := fun z ↦ by
    have hrOut : Tendsto (fun m : ℕ ↦ (φ m).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ by simp [φ, one_div]
    have hc_ij : Continuous (coordHess i j u) :=
      (contDiff_coordHess (m := 0) (by simpa using hu) i j).continuous
    have ht := ContDiffBump.convolution_tendsto_right_of_continuous (φ := φ) (μ := volume)
      hrOut hc_ij z
    exact ht.congr fun m ↦ by
      unfold mollify MeasureTheory.convolution
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [φ])
  have hεp : ∀ m : ℕ, 0 < (((m : ℝ) + 1)⁻¹ : ℝ) := fun m ↦ by positivity
  have hx_lim := (hlim_pt x).congr fun m ↦
    congrFun (mollify_coordHess (hεp m) hu i j).symm x
  have hy_lim := (hlim_pt y).congr fun m ↦
    congrFun (mollify_coordHess (hεp m) hu i j).symm y
  have heq_seq : (fun m : ℕ ↦ coordHess i j (mollify ((m : ℝ) + 1)⁻¹ (by positivity) u) x) =
      fun m : ℕ ↦ coordHess i j (mollify ((m : ℝ) + 1)⁻¹ (by positivity) u) y :=
    funext fun m ↦ hconst_ε _ (by positivity)
  rw [heq_seq] at hx_lim
  exact tendsto_nhds_unique hx_lim hy_lim

/-- **Global constant-coefficient Liouville theorem of order `2 + α`** (ALL `d ≥ 1`, `α ∈ (0, 1)`,
symmetric uniformly elliptic matrix `λ I ⪯ A ⪯ Λ I`):
if `u ∈ C²(ℝ^d)` solves `L_A u = 0` everywhere with globally bounded `[D²u]_{C^{0,α}(ℝ^d)}`,
then every coordinate Hessian entry `D_i D_j u` is constant on `ℝ^d`.
Adapted from [simon1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite simon1997 "Section 2.2 (Harmonic functions)" (relation := adapted)]
theorem const_coeff_liouville_c2alpha {d : ℕ} {α lam Lam : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUniformEllipticMat lam Lam A)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hLu : ∀ x, constEllipticOp A u x = 0)
    (hH : ∀ i j, HasHolderBound α Set.univ (coordHess i j u)) :
    ∀ i j x y, coordHess i j u x = coordHess i j u y := by
  obtain ⟨hlam, _, hsymm, hquad⟩ := hA
  have hH_mat : A.IsHermitian := hsymm
  let U : Matrix (Fin d) (Fin d) ℝ := (hH_mat.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hH_mat.eigenvalues
  have hev_pos : ∀ k : Fin d, 0 < ev k := fun k ↦ by
    let ξ : Fin d → ℝ := fun i ↦ U i k
    have hspec := (hquad ξ).1
    have hnorm : ∑ i : Fin d, ξ i ^ 2 = 1 := by
      have huu : (Uᵀ * U) k k = 1 := by
        have := Matrix.mem_unitaryGroup_iff'.mp hH_mat.eigenvectorUnitary.prop
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          congrFun (congrFun this k) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, ξ, sq] using huu
    have hval : ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j = ev k := by
      have hst := hH_mat.spectral_theorem
      have hUA : A *ᵥ ξ = ev k • ξ := by
        simpa [U, ev, ξ] using hH_mat.mulVec_eigenvectorBasis k
      calc ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j
          = ∑ i : Fin d, ξ i * (A *ᵥ ξ) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin d, ξ i * (ev k * ξ i) := by rw [hUA]; simp [Pi.smul_apply]
        _ = ev k * ∑ i : Fin d, ξ i ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ev k := by rw [hnorm, mul_one]
    rw [hnorm, mul_one, hval] at hspec; linarith
  let S : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun k ↦ Real.sqrt (ev k)) * Uᵀ
  let Sinv : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun k ↦ (Real.sqrt (ev k))⁻¹) * Uᵀ
  have hU_mul : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hH_mat.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUU_mul : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hH_mat.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hS_symm : Sᵀ = S := by
    simp [S, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * Sᵀ = A := by
    rw [hS_symm]
    calc S * S
        = U * Matrix.diagonal (fun k ↦ Real.sqrt (ev k)) * (Uᵀ * U) *
            Matrix.diagonal (fun k ↦ Real.sqrt (ev k)) * Uᵀ := by simp [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ Real.sqrt (ev k)) *
            Matrix.diagonal (fun k ↦ Real.sqrt (ev k))) * Uᵀ := by
            rw [hU_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext k; exact Real.mul_self_sqrt (hev_pos k).le
      _ = A := by
            have hst := hH_mat.spectral_theorem
            simpa [U, ev, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_eq_transpose_of_trivial, Unitary.conjStarAlgAut_apply,
              Matrix.mul_assoc] using hst.symm
  have hS_inv : S * Sinv = 1 := by
    calc S * Sinv
        = U * Matrix.diagonal (fun k ↦ Real.sqrt (ev k)) * (Uᵀ * U) *
            Matrix.diagonal (fun k ↦ (Real.sqrt (ev k))⁻¹) * Uᵀ := by
            simp [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ Real.sqrt (ev k)) *
            Matrix.diagonal (fun k ↦ (Real.sqrt (ev k))⁻¹)) * Uᵀ := by
            rw [hU_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have : (fun k : Fin d ↦ Real.sqrt (ev k) * (Real.sqrt (ev k))⁻¹) = fun _ ↦ (1 : ℝ) :=
              funext fun k ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos k)).ne'
            rw [this, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := hUU_mul
  let linMap (M : Matrix (Fin d) (Fin d) ℝ) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap.comp
      (M.mulVecLin.comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap)).toContinuousLinearMap
  let LS := linMap S
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u (LS y)
  have hv_c2 : ContDiff ℝ 2 v := hu.comp LS.contDiff
  have hchain1 : ∀ k y, coordDeriv k v y = ∑ a : Fin d, S a k * coordDeriv a u (LS y) :=
    fun k y ↦ by
      have hfd : HasFDerivAt v _ y :=
        ((hu.differentiable (by norm_num) (LS y)).hasFDerivAt.comp y LS.hasFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      change fderiv ℝ v y (stdBasis d k) = _
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
      have hSe : LS (stdBasis d k) = ∑ a : Fin d, S a k • stdBasis d a := by
        ext a; simp [LS, linMap, stdBasis, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hSe, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [map_smul, smul_eq_mul]; rfl
  have hchain2 : ∀ m k y, coordHess m k v y =
      ∑ a : Fin d, ∑ b : Fin d, S a k * S b m * coordHess b a u (LS y) := fun m k y ↦ by
    unfold coordHess; rw [show coordDeriv k v = _ from funext (hchain1 k)]
    have hfd : HasFDerivAt (fun z ↦ ∑ a : Fin d, S a k * coordDeriv a u (LS z)) _ y :=
      (HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
        (((contDiff_coordDeriv (m := 1) hu a).differentiable (by norm_num) (LS y)
          ).hasFDerivAt.comp y LS.hasFDerivAt).const_mul (S a k)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)
    change fderiv ℝ _ y (stdBasis d m) = _
    rw [hfd.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hSe : LS (stdBasis d m) = ∑ b : Fin d, S b m • stdBasis d b := by
      ext b; simp [LS, linMap, stdBasis, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hSe, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change S a k * (S b m * coordHess b a u (LS y)) = S a k * S b m * coordHess b a u (LS y)
    ring
  have hv_harm : ∀ y, coordLap v y = 0 := fun y ↦ by
    unfold coordLap; simp_rw [hchain2]
    have hrew : ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, S a k * S b k * coordHess b a u (LS y) =
        ∑ b : Fin d, ∑ a : Fin d, A b a * coordHess b a u (LS y) := by
      calc ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d, S a k * S b k * coordHess b a u (LS y)
          = ∑ a : Fin d, ∑ b : Fin d, (∑ k : Fin d, S b k * S a k) * coordHess b a u (LS y) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ b : Fin d, ∑ a : Fin d, (S * Sᵀ) b a * coordHess b a u (LS y) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ b : Fin d, ∑ a : Fin d, A b a * coordHess b a u (LS y) := by rw [hSS]
    rw [hrew]; exact hLu (LS y)
  have hv_H : ∀ m k, HasHolderBound α Set.univ (coordHess m k v) := fun m k ↦ by
    have hfn : coordHess m k v =
        fun y ↦ ∑ a : Fin d, ∑ b : Fin d, S a k * S b m * coordHess b a u (LS y) :=
      funext (hchain2 m k)
    rw [hfn]
    refine hasHolderBound_sum Finset.univ fun a _ ↦ hasHolderBound_sum Finset.univ fun b _ ↦ ?_
    obtain ⟨M, hM, hbd⟩ := hH b a
    refine ⟨|S a k * S b m| * (M * ‖LS‖ ^ α),
      mul_nonneg (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)),
      fun y _ z _ ↦ ?_⟩
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |coordHess b a u (LS y) - coordHess b a u (LS z)|
        ≤ M * ‖LS y - LS z‖ ^ α := hbd (LS y) (mem_univ _) (LS z) (mem_univ _)
      _ = M * ‖LS (y - z)‖ ^ α := by rw [map_sub]
      _ ≤ M * (‖LS‖ * ‖y - z‖) ^ α := by
          gcongr; exact LS.le_opNorm (y - z)
      _ = M * ‖LS‖ ^ α * ‖y - z‖ ^ α := by
          rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]
  have hv_const := harmonic_liouville_c2alpha hα hα1 hv_c2 hv_harm hv_H
  have hLS_inv : ∀ x, LS (linMap Sinv x) = x := fun x ↦ by
    ext i
    change (S *ᵥ (Sinv *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, hS_inv, Matrix.one_mulVec]
  intro i j x y
  have hrec : ∀ z : EuclideanSpace ℝ (Fin d),
      coordHess i j u z = ∑ m : Fin d, ∑ k : Fin d,
        Sinv m i * Sinv k j * coordHess m k v (linMap Sinv z) := fun z ↦ by
    simp_rw [hchain2, hLS_inv z]
    have hSSinv_id : ∀ p q : Fin d, ∑ k : Fin d, S p k * Sinv k q = if p = q then 1 else 0 :=
      fun p q ↦ by
        have := congrFun (congrFun hS_inv p) q
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
    calc coordHess i j u z
        = ∑ a : Fin d, ∑ b : Fin d,
            (if a = j then (1 : ℝ) else 0) * (if b = i then (1 : ℝ) else 0) *
              coordHess b a u z := by
          simp
      _ = ∑ a : Fin d, ∑ b : Fin d,
            (∑ k : Fin d, S a k * Sinv k j) * (∑ m : Fin d, S b m * Sinv m i) *
              coordHess b a u z := by
          simp_rw [hSSinv_id]
      _ = ∑ m : Fin d, ∑ k : Fin d, Sinv m i * Sinv k j *
            ∑ a : Fin d, ∑ b : Fin d, S a k * S b m * coordHess b a u z := by
          have hL : ∀ a b : Fin d,
              (∑ k : Fin d, S a k * Sinv k j) * (∑ m : Fin d, S b m * Sinv m i) *
                coordHess b a u z =
              ∑ m : Fin d, ∑ k : Fin d,
                Sinv m i * Sinv k j * (S a k * S b m * coordHess b a u z) := fun a b ↦ by
            rw [Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          simp_rw [hL]
          calc ∑ a : Fin d, ∑ b : Fin d, ∑ m : Fin d, ∑ k : Fin d,
                  Sinv m i * Sinv k j * (S a k * S b m * coordHess b a u z)
              = ∑ a : Fin d, ∑ m : Fin d, ∑ b : Fin d, ∑ k : Fin d,
                  Sinv m i * Sinv k j * (S a k * S b m * coordHess b a u z) :=
                Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            _ = ∑ m : Fin d, ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin d,
                  Sinv m i * Sinv k j * (S a k * S b m * coordHess b a u z) := Finset.sum_comm
            _ = ∑ m : Fin d, ∑ a : Fin d, ∑ k : Fin d, ∑ b : Fin d,
                  Sinv m i * Sinv k j * (S a k * S b m * coordHess b a u z) :=
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            _ = ∑ m : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d,
                  Sinv m i * Sinv k j * (S a k * S b m * coordHess b a u z) :=
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
            _ = ∑ m : Fin d, ∑ k : Fin d, Sinv m i * Sinv k j *
                  ∑ a : Fin d, ∑ b : Fin d, S a k * S b m * coordHess b a u z :=
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
                  simp_rw [← Finset.mul_sum]
  rw [hrec x, hrec y]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hv_const m k (linMap Sinv x) (linMap Sinv y)]

end HarmonicLiouville

section GlobalSchauder

/-- One-dimensional FTC limit: if `f_m` are differentiable with `f_m → f` pointwise and
`D_k f_m → g` uniformly on `closedBall 0 R`, with `g` continuous, then for every `x ∈ ball 0 R`,
`HasDerivAt (fun t ↦ f (x + t • e_k)) (g x) 0`. -/
lemma hasDerivAt_of_tendsto_coord {d : ℕ} {fseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (k : Fin d)
    (hdiff : ∀ m, ContDiff ℝ 1 (fseq m))
    (hf_pt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      Tendsto (fun m ↦ fseq m x) atTop (𝓝 (f x)))
    (hg_unif : TendstoUniformlyOn (fun m ↦ coordDeriv k (fseq m)) g atTop (closedBall 0 R))
    (hg_cont : ContinuousOn g (closedBall 0 R))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 R) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • stdBasis d k)) (g x) 0 := by
  have hrad : 0 < R - ‖x‖ := by
    rw [mem_ball, dist_zero_right] at hx; linarith
  set δ : ℝ := (R - ‖x‖) / 2
  have hδ : 0 < δ := by positivity
  have hmem : ∀ s : ℝ, |s| ≤ δ →
      x + s • stdBasis d k ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      calc ‖x + s • stdBasis d k‖ ≤ ‖x‖ + ‖s • stdBasis d k‖ := norm_add_le _ _
        _ = ‖x‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
        _ ≤ ‖x‖ + δ := add_le_add_right hs _
        _ ≤ R := by dsimp [δ]; linarith
  have hftc : ∀ t : ℝ, |t| ≤ δ →
      f (x + t • stdBasis d k) - f x = ∫ s in (0 : ℝ)..t, g (x + s • stdBasis d k) :=
    fun t ht ↦ by
      have hL : Tendsto (fun m ↦ fseq m (x + t • stdBasis d k) - fseq m x) atTop
          (𝓝 (f (x + t • stdBasis d k) - f x)) :=
        (hf_pt _ (hmem t ht)).sub (hf_pt x (by simpa using hmem 0 (by simpa using hδ.le)))
      have hstep : ∀ m, fseq m (x + t • stdBasis d k) - fseq m x =
          ∫ s in (0 : ℝ)..t, coordDeriv k (fseq m) (x + s • stdBasis d k) := fun m ↦ by
        symm
        have h0 : fseq m (x + (0 : ℝ) • stdBasis d k) = fseq m x := by simp
        rw [← h0]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ fseq m (x + s • stdBasis d k)) (fun s _ ↦ ?_) ?_
        · exact hasDerivAt_coordDeriv_line k s ((hdiff m).differentiable (by norm_num) _)
        · exact ((contDiff_coordDeriv (m := 0) (by simpa using hdiff m) k).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 t
      have hR : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t, coordDeriv k (fseq m) (x + s • stdBasis d k))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, g (x + s • stdBasis d k))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ supNormOn (closedBall 0 R) g + 1) ?_ ?_ ?_ ?_
        · refine Eventually.of_forall fun m ↦
            ((contDiff_coordDeriv (m := 0) (by simpa using hdiff m) k).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
        · have hev := Metric.tendstoUniformlyOn_iff.mp hg_unif 1 zero_lt_one
          filter_upwards [hev] with m hm
          refine Eventually.of_forall fun s hs ↦ ?_
          have habs : |s| ≤ δ := by
            rw [uIoc_eq_union] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_pos h1]; exact h2.trans (le_of_abs_le ht)
            · rw [abs_of_nonpos h2]; linarith [neg_abs_le t]
          have h1 := hm _ (hmem s habs)
          rw [Real.dist_eq, abs_sub_comm] at h1
          have hbg : BddAbove ((fun p ↦ |g p|) '' closedBall 0 R) :=
            (isCompact_closedBall 0 R).image_of_continuousOn hg_cont.abs |>.bddAbove
          have h2 : |g (x + s • stdBasis d k)| ≤ supNormOn (closedBall 0 R) g :=
            le_csSup hbg ⟨_, hmem s habs, rfl⟩
          rw [Real.norm_eq_abs]
          linarith [abs_sub_abs_le_abs_sub
            (coordDeriv k (fseq m) (x + s • stdBasis d k)) (g (x + s • stdBasis d k))]
        · exact intervalIntegrable_const
        · refine Eventually.of_forall fun s hs ↦ ?_
          have habs : |s| ≤ δ := by
            rw [uIoc_eq_union] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_pos h1]; exact h2.trans (le_of_abs_le ht)
            · rw [abs_of_nonpos h2]; linarith [neg_abs_le t]
          exact hg_unif.tendsto_at (hmem s habs)
      have hL' := hL.congr fun m ↦ hstep m
      exact tendsto_nhds_unique hL' hR
  have hcont_l : ContinuousOn (fun s : ℝ ↦ g (x + s • stdBasis d k)) (Set.Icc (-δ) δ) :=
    hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun s hs ↦ hmem s (abs_le.mpr hs)
  have hint_d : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g (x + s • stdBasis d k)) (g x) 0 := by
    have hct_on : ContinuousOn (fun s : ℝ ↦ g (x + s • stdBasis d k)) (ball 0 δ) :=
      hcont_l.mono fun s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact abs_le.mp hs.le
    have h1 := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := (0 : ℝ))
      (IntervalIntegrable.refl (μ := volume) (f := fun s : ℝ ↦ g (x + s • stdBasis d k)))
      (hct_on.stronglyMeasurableAtFilter isOpen_ball 0 (Metric.mem_ball_self hδ))
      (by simpa using hcont_l.continuousAt (Icc_mem_nhds (by linarith [hδ] : -δ < 0) hδ))
    simpa using h1
  have hev : (fun t : ℝ ↦ f (x + t • stdBasis d k) - f x) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g (x + s • stdBasis d k) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact hftc t (by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le)
  have hfinal := (hint_d.congr_of_eventuallyEq hev).add_const (f x)
  simpa using hfinal

/-- If `f : E → ℝ` has continuous coordinate directional derivatives `g_k : E → ℝ` everywhere,
then `f` is `C¹` with `coordDeriv k f = g_k`. -/
lemma contDiff_one_of_coord_cont {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ∀ k, Continuous (g k))
    (hdir : ∀ x k, HasDerivAt (fun t : ℝ ↦ f (x + t • stdBasis d k)) (g k x) 0) :
    ContDiff ℝ 1 f ∧ ∀ k, coordDeriv k f = g k := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfd : ∀ x : E, HasFDerivAt f (∑ k : Fin d, g k x • innerSL ℝ (stdBasis d k)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hε' : 0 < ε / ((d : ℝ) + 1) := by positivity
    have hδ_k : ∀ k : Fin d, ∃ δ > 0, ∀ y : E, ‖y - x‖ < δ → |g k y - g k x| < ε / ((d : ℝ) + 1) :=
      fun k ↦ by
        obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hg_cont k).continuousAt _ hε'
        exact ⟨δ, hδ, fun y hy ↦ by simpa [Real.dist_eq] using hb (by rwa [dist_eq_norm])⟩
    choose δ hδ_pos hδ_bd using hδ_k
    set δ₀ : ℝ := if hd0 : d = 0 then 1 else Finset.univ.inf' (by
      exact ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩) δ
    have hδ₀_pos : 0 < δ₀ := by
      dsimp [δ₀]; split_ifs with hd0
      · exact zero_lt_one
      · exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ₀_pos] with h hh
    have hh_lt : ‖h‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    -- Telescoping sum over coordinates `p_m := x + ∑_{k < m} h_k • e_k`!
    let pm : ℕ → E := fun m ↦ x + ∑ k : Fin d, if k.val < m then h.ofLp k • stdBasis d k else 0
    have hpm0 : pm 0 = x := by simp [pm]
    have hpmd : pm d = x + h := by
      dsimp [pm]; congr 1
      have : (∑ k : Fin d, if k.val < d then h.ofLp k • stdBasis d k else 0) =
          ∑ k : Fin d, h.ofLp k • stdBasis d k :=
        Finset.sum_congr rfl fun k _ ↦ ite_eq_left k.isLt
      rw [this]; ext k; simp [stdBasis, Pi.single_apply]
    have hstep_eq : ∀ k : Fin d, pm (k.val + 1) = pm k.val + h.ofLp k • stdBasis d k := fun k ↦ by
      dsimp [pm]; rw [add_assoc]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _
          (fun j : Fin d ↦ if j.val < k.val then h.ofLp j • stdBasis d j else 0)
          (Finset.mem_univ k)]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ k.val := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      simp [le_iff_lt_or_eq, hne]
    have hstep_bd : ∀ k : Fin d,
        |f (pm (k.val + 1)) - f (pm k.val) - g k x * h.ofLp k| ≤
        (ε / ((d : ℝ) + 1)) * ‖h‖ := fun k ↦ by
      rw [hstep_eq k]
      have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (pm k.val + s • stdBasis d k) - g k x * s)
          (g k (pm k.val + t • stdBasis d k) - g k x) t := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ f (pm k.val + s • stdBasis d k))
            (g k (pm k.val + t • stdBasis d k)) t := by
          have := hdir (pm k.val + t • stdBasis d k) k
          have hsh : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
          have h0 : HasDerivAt (fun r : ℝ ↦ f (pm k.val + t • stdBasis d k + r • stdBasis d k))
              (g k (pm k.val + t • stdBasis d k)) ((fun s : ℝ ↦ s - t) t) := by
            change HasDerivAt _ _ (t - t); rw [sub_self]; exact hdir (pm k.val + t • stdBasis d k) k
          have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t h0 hsh
          refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            dsimp only [Function.comp_apply]
            congr 1; dsimp only [pm]
            rw [add_assoc (x + _), ← add_smul, add_sub_cancel])).congr_deriv (by ring)
        have h2 : HasDerivAt (fun s : ℝ ↦ g k x * s) (g k x) t := by
          simpa using (hasDerivAt_id t).const_mul (g k x)
        exact h1.sub h2
      have hnorm_in : ∀ s ∈ Set.uIcc (0 : ℝ) (h.ofLp k),
          ‖pm k.val + s • stdBasis d k - x‖ < δ k := fun s hs ↦ by
        have hsub : pm k.val + s • stdBasis d k - x =
            (∑ j : Fin d, if j.val < k.val then h.ofLp j • stdBasis d j else 0) +
              s • stdBasis d k := by dsimp [pm]; abel
        have hsq : ‖pm k.val + s • stdBasis d k - x‖ ^ 2 ≤ ‖h‖ ^ 2 := by
          rw [hsub, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Real.norm_eq_abs, sq_abs]
          have hval : (∑ i : Fin d, if i.val < k.val then h.ofLp i • stdBasis d i else 0).ofLp j +
              s * (stdBasis d k).ofLp j =
              if j.val < k.val then h.ofLp j else if j = k then s else 0 := by
            have hsum_j :
                (∑ i : Fin d, if i.val < k.val then h.ofLp i • stdBasis d i else 0).ofLp j =
                if j.val < k.val then h.ofLp j else 0 := by
              change (EuclideanSpace.equiv (Fin d) ℝ)
                (∑ i : Fin d, if i.val < k.val then h.ofLp i • stdBasis d i else 0) j = _
              rw [map_sum, Finset.sum_apply]
              have hpt : ∀ i : Fin d,
                  (EuclideanSpace.equiv (Fin d) ℝ)
                    (if i.val < k.val then h.ofLp i • stdBasis d i else 0) j =
                  if i = j then (if j.val < k.val then h.ofLp j else 0) else 0 := fun i ↦ by
                by_cases h1 : i.val < k.val <;> by_cases h2 : i = j
                · subst h2; simp [h1, stdBasis]
                · simp [h1, h2, stdBasis]
                · subst h2; simp [h1]
                · simp [h1, h2]
              simp_rw [hpt]
              have hpt : ∀ i : Fin d,
                  (if i.val < k.val then h.ofLp i • stdBasis d i else 0).ofLp j =
                  if i = j then (if j.val < k.val then h.ofLp j else 0) else 0 := fun i ↦ by
                by_cases h1 : i.val < k.val <;> by_cases h2 : i = j
                · subst h2; simp [h1, stdBasis]
                · simp [h1, h2, stdBasis]
                · subst h2; simp [h1]
                · simp [h1, h2]
              rw [Finset.sum_ite_eq']; simp
            rw [hsum_j]
            have hsk : (stdBasis d k).ofLp j = if j = k then 1 else 0 := by
              simp [stdBasis]
            rw [hsk]
            by_cases h1 : j.val < k.val
            · have h2 : j ≠ k := fun heq ↦ by subst heq; exact lt_irrefl _ h1
              simp [h1, h2]
            · by_cases h2 : j = k
              · simp [h2]
              · simp [h1, h2]
          change ((∑ i : Fin d, if i.val < k.val then h.ofLp i • stdBasis d i else 0).ofLp j +
            s * (stdBasis d k).ofLp j) ^ 2 ≤ h.ofLp j ^ 2
          rw [hval]
          split_ifs with h1 h2
          · exact le_rfl
          · subst h2
            rw [Set.uIcc_eq_union] at hs
            have habs_le : |s| ≤ |h.ofLp j| := by
              rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hb)]; exact hb
              · rw [abs_of_nonpos hb, abs_of_nonpos (ha.trans hb)]; linarith
            have : |s| ^ 2 ≤ |h.ofLp j| ^ 2 := by nlinarith [abs_nonneg s, abs_nonneg (h.ofLp j)]
            simpa [sq_abs] using this
          · simp [sq_nonneg]
        have hle_h : ‖pm k.val + s • stdBasis d k - x‖ ≤ ‖h‖ := by
          nlinarith [norm_nonneg (pm k.val + s • stdBasis d k - x), norm_nonneg h]
        have hδ_le : δ₀ ≤ δ k := by
          have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
          dsimp [δ₀]; rw [dite_eq_right hd0]
          exact Finset.inf'_le _ (Finset.mem_univ k)
        exact lt_of_le_of_lt hle_h (lt_of_lt_of_le hh_lt hδ_le)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ f (pm k.val + s • stdBasis d k) - g k x * s)
        (s := Set.uIcc 0 (h.ofLp k))
        (fun s _ ↦ (hline s).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact (hδ_bd k _ (hnorm_in s hs)).le)
        (convex_uIcc 0 (h.ofLp k)) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
      have hsub_eq : (f (pm k.val + h.ofLp k • stdBasis d k) - g k x * h.ofLp k) -
          (f (pm k.val + (0 : ℝ) • stdBasis d k) - g k x * 0) =
          f (pm k.val + h.ofLp k • stdBasis d k) - f (pm k.val) - g k x * h.ofLp k := by
        simp; ring
      rw [hsub_eq] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_ofLp_le_norm h k) hε'.le)
    have htele : f (x + h) - f x - (∑ k : Fin d, g k x • innerSL ℝ (stdBasis d k)) h =
        ∑ k : Fin d, (f (pm (k.val + 1)) - f (pm k.val) - g k x * h.ofLp k) := by
      have h1 : ∑ k : Fin d, (f (pm (k.val + 1)) - f (pm k.val)) = f (pm d) - f (pm 0) := by
        have := Finset.sum_range_sub (fun m ↦ f (pm m)) d
        rwa [← Fin.sum_univ_eq_sum_range] at this
      rw [Finset.sum_sub_distrib, h1, hpmd, hpm0]
      simp only [_root_.sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm h (stdBasis d k), inner_stdBasis]
    rw [Real.norm_eq_abs, htele]
    calc |∑ k : Fin d, (f (pm (k.val + 1)) - f (pm k.val) - g k x * h.ofLp k)|
        ≤ ∑ k : Fin d, |f (pm (k.val + 1)) - f (pm k.val) - g k x * h.ofLp k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (ε / ((d : ℝ) + 1)) * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hstep_bd k
      _ = ((d : ℝ) / ((d : ℝ) + 1)) * ε * ‖h‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ε * ‖h‖ := by
          have h1 : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h2 : ((d : ℝ) / ((d : ℝ) + 1)) * ε ≤ 1 * ε :=
            mul_le_mul_of_nonneg_right h1 hε.le
          rw [one_mul] at h2
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
  have hcont_fd : Continuous (fderiv ℝ f) := by
    have heq : fderiv ℝ f = fun x ↦ ∑ k : Fin d, g k x • innerSL ℝ (stdBasis d k) :=
      funext fun x ↦ (hfd x).fderiv
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦ (hg_cont k).smul continuous_const
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfd x).differentiableAt, hcont_fd⟩, fun k ↦ ?_⟩
  ext x
  change fderiv ℝ f x (stdBasis d k) = g k x
  rw [(hfd x).fderiv, _root_.sum_apply]
  have hpt : ∀ i : Fin d, inner ℝ (stdBasis d i) (stdBasis d k) = if i = k then 1 else 0 :=
    fun i ↦ by rw [inner_stdBasis]; simp [stdBasis, eq_comm]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, hpt]
  simp

/-- Compactness in `C(closedBall 0 R, ℝ)` from uniform sup + uniform `β`-Hölder bounds via
`BoundedContinuousFunction.arzela_ascoli`. -/
lemma exists_subseq_unif_holder {d : ℕ} {ι : Type*} [Finite ι]
    {R β B M : ℝ} (hβ : 0 < β) (_hB : 0 ≤ B) (hM : 0 ≤ M)
    {F : ℕ → ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbd : ∀ m i x, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → |F m i x| ≤ B)
    (hhol : ∀ m i x y, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
      |F m i x - F m i y| ≤ M * ‖x - y‖ ^ β)
    (hcont : ∀ m i, Continuous (F m i)) :
    ∃ (φ : ℕ → ℕ) (G : ι → EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono φ ∧
      (∀ i, ContinuousOn (G i) (closedBall 0 R)) ∧
      (∀ i, TendstoUniformlyOn (fun m ↦ F (φ m) i) (G i) atTop (closedBall 0 R)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let αK := closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have : CompactSpace αK := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  let seq : ℕ → BoundedContinuousFunction αK (ι → ℝ) := fun m ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x i ↦ F m i x.val, continuous_pi fun i ↦ (hcont m i).comp continuous_subtype_val⟩
  let S : Set (BoundedContinuousFunction αK (ι → ℝ)) :=
    {g | (∀ x i, |g x i| ≤ B) ∧ (∀ x y i, |g x i - g y i| ≤ M * ‖x.val - y.val‖ ^ β)}
  have hS_closed : IsClosed S := by
    have hev_c : ∀ x : αK, Continuous (fun g : BoundedContinuousFunction αK (ι → ℝ) ↦ g x) :=
      fun x ↦ continuous_eval.comp (continuous_id.prodMk continuous_const)
    have h1 : IsClosed {g : BoundedContinuousFunction αK (ι → ℝ) | ∀ x i, |g x i| ≤ B} := by
      rw [show {g : BoundedContinuousFunction αK (ι → ℝ) | ∀ x i, |g x i| ≤ B} =
          ⋂ x : αK, ⋂ i : ι, {g | |g x i| ≤ B} by ext g; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦
        isClosed_le ((continuous_apply i).comp (hev_c x)).abs continuous_const
    have h2 : IsClosed {g : BoundedContinuousFunction αK (ι → ℝ) |
        ∀ x y i, |g x i - g y i| ≤ M * ‖x.val - y.val‖ ^ β} := by
      rw [show {g : BoundedContinuousFunction αK (ι → ℝ) |
          ∀ x y i, |g x i - g y i| ≤ M * ‖x.val - y.val‖ ^ β} =
          ⋂ x : αK, ⋂ y : αK, ⋂ i : ι, {g | |g x i - g y i| ≤ M * ‖x.val - y.val‖ ^ β} by
        ext g; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun i ↦
        isClosed_le (((continuous_apply i).comp (hev_c x)).sub
          ((continuous_apply i).comp (hev_c y))).abs continuous_const
    exact h1.inter h2
  have hS_compact : IsCompact S := by
    let Kbox : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-B) B
    have hK_comp : IsCompact Kbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcomp_cl := BoundedContinuousFunction.arzela_ascoli Kbox hK_comp S
      (fun g x hg i _ ↦ abs_le.mp (hg.1 x i)) ?_
    · rwa [hS_closed.closure_eq] at hcomp_cl
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      have hδ : 0 < (ε / (M + 1)) ^ (1 / β) := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨(ε / (M + 1)) ^ (1 / β), hδ, fun y hy g ↦ ?_⟩
      have hdist : ‖y.val - x.val‖ < (ε / (M + 1)) ^ (1 / β) := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hy
      have hpow : ‖y.val - x.val‖ ^ β < ε / (M + 1) := by
        have h1 := Real.rpow_lt_rpow (norm_nonneg _) hdist hβ
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      calc |g.1 x i - g.1 y i| ≤ M * ‖x.val - y.val‖ ^ β := g.2.2 x y i
        _ = M * ‖y.val - x.val‖ ^ β := by rw [norm_sub_rev]
        _ ≤ (M + 1) * ‖y.val - x.val‖ ^ β :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hpow (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
  have hmem : ∀ m, seq m ∈ S := fun m ↦
    ⟨fun x i ↦ hbd m i x.val x.prop, fun x y i ↦ hhol m i x.val y.val x.prop y.prop⟩
  obtain ⟨glim, _, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hmem
  let G : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    if hx : x ∈ αK then glim ⟨x, hx⟩ i else 0
  refine ⟨φ, G, hφ_mono, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : αK.domRestrict (G i) = fun x : αK ↦ glim x i :=
      funext fun x ↦ dite_eq_left x.prop
    rw [heq]; exact (continuous_apply i).comp glim.continuous
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm x hx ↦ ?_⟩
    have hm := hN m hm
    have h1 := BoundedContinuousFunction.dist_coe_le_dist
      (x := ⟨x, hx⟩) (f := seq (φ m)) (g := glim)
    have h2 : dist (seq (φ m) ⟨x, hx⟩ i) (glim ⟨x, hx⟩ i) ≤
        dist (seq (φ m) ⟨x, hx⟩) (glim ⟨x, hx⟩) :=
      dist_le_pi_dist _ _ i
    rw [Real.dist_eq, show G i x = glim ⟨x, hx⟩ i from dite_eq_left hx, abs_sub_comm]
    have h12 : |seq (φ m) ⟨x, hx⟩ i - glim ⟨x, hx⟩ i| ≤ dist (seq (φ m)) glim := by
      simpa [Real.dist_eq] using h2.trans h1
    exact lt_of_le_of_lt h12 (by simpa [dist_comm] using hm)

/-- **Global constant-coefficient Schauder `C^{2,α}` estimate (Simon 1997 blow-up proof)**,
**uniform over ALL symmetric matrices `A` satisfying `λ I ⪯ A ⪯ Λ I`**:
for ALL `d ≥ 1`, ALL `α ∈ (0, 1)`, and ALL `0 < λ ≤ Λ`, there exists `C = C(d, α, λ, Λ) > 0`
such that for every uniformly elliptic symmetric matrix `A` and every `u ∈ C²(ℝ^d)` with
globally bounded `[D²u]_{C^{0,α}(ℝ^d)}`,
`hessHolderSemi α univ u ≤ C * holderSemi α univ (constEllipticOp A u)`.
Adapted from [simon1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite simon1997 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem schauder_const_coeff_global {d : ℕ} (hd : 0 < d) {α lam Lam : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, IsUniformEllipticMat lam Lam A →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      (∀ i j, HasHolderBound α Set.univ (coordHess i j u)) →
      hessHolderSemi α Set.univ u ≤ C * holderSemi α Set.univ (constEllipticOp A u) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_contra hneg
  push Not at hneg
  -- Extract blow-up sequence `(A_k, u_k)` with `H_k > (k + 1) [L_{A_k} u_k]_{0,α}`
  have hex : ∀ k : ℕ, ∃ (A : Matrix (Fin d) (Fin d) ℝ) (u : E → ℝ),
      IsUniformEllipticMat lam Lam A ∧ ContDiff ℝ 2 u ∧
      (∀ i j, HasHolderBound α Set.univ (coordHess i j u)) ∧
      ((k : ℝ) + 1) * holderSemi α Set.univ (constEllipticOp A u) < hessHolderSemi α Set.univ u :=
    fun k ↦ by
      obtain ⟨A, hA, u, hu, hH, hlt⟩ := hneg ((k : ℝ) + 1) (by positivity)
      exact ⟨A, u, hA, hu, hH, hlt⟩
  choose Aseq useq hA_ell hu_c2 hu_H hblow using hex
  have hH_pos : ∀ k : ℕ, 0 < hessHolderSemi α Set.univ (useq k) := fun k ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (holderSemi_nonneg α _ _)) (hblow k)
  -- Pick `(i_k, j_k)` and `x_k ≠ y_k` realizing at least `1 / (2 d²)` of `H_k`
  have hpick : ∀ k : ℕ, ∃ (i j : Fin d) (x y : E), x ≠ y ∧
      hessHolderSemi α Set.univ (useq k) / (2 * (d : ℝ) ^ 2) ≤
      |coordHess i j (useq k) x - coordHess i j (useq k) y| / ‖x - y‖ ^ α := fun k ↦ by
    set Hk := hessHolderSemi α Set.univ (useq k)
    have hmax : ∃ i j : Fin d,
        Hk / ((d : ℝ) ^ 2) ≤ holderSemi α Set.univ (coordHess i j (useq k)) := by
      by_contra hnot; push Not at hnot
      have hsum : Hk < ∑ _i : Fin d, ∑ _j : Fin d, Hk / ((d : ℝ) ^ 2) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ ↦
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦ hnot i j
      have hr : (∑ _i : Fin d, ∑ _j : Fin d, Hk / ((d : ℝ) ^ 2)) = Hk := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        field_simp [hd0]
      linarith
    obtain ⟨i, j, hij⟩ := hmax
    have hpos_ij : 0 < Hk / (2 * (d : ℝ) ^ 2) := div_pos (hH_pos k) (by positivity)
    have hlt_s : Hk / (2 * (d : ℝ) ^ 2) < holderSemi α Set.univ (coordHess i j (useq k)) := by
      have : Hk / (2 * (d : ℝ) ^ 2) < Hk / ((d : ℝ) ^ 2) := by
        rw [show Hk / (2 * (d : ℝ) ^ 2) = (Hk / ((d : ℝ) ^ 2)) / 2 by ring]
        linarith [div_pos (hH_pos k) (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)]
      linarith
    have hne : {q : ℝ | ∃ x ∈ (Set.univ : Set E), ∃ y ∈ (Set.univ : Set E), x ≠ y ∧
        q = |coordHess i j (useq k) x - coordHess i j (useq k) y| / ‖x - y‖ ^ α}.Nonempty := by
      by_contra hempty
      rw [holderSemi, not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hlt_s
      linarith
    obtain ⟨q, ⟨x, _, y, _, hxy, rfl⟩, hq⟩ := exists_lt_of_lt_csSup hne hlt_s
    exact ⟨i, j, x, y, hxy, hq.le⟩
  choose ik jk xk yk hxy_k hreal_k using hpick
  -- Rescaled functions `v_k` with `v_k(0) = 0, Dv_k(0) = 0, D²v_k(0) = 0`, `[D²v_k]_{0,α} = 1`
  let rk : ℕ → ℝ := fun k ↦ ‖xk k - yk k‖
  have hrk_pos : ∀ k, 0 < rk k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hxy_k k))
  let ek : ℕ → E := fun k ↦ (rk k)⁻¹ • (yk k - xk k)
  have hek_norm : ∀ k, ‖ek k‖ = 1 := fun k ↦ by
    dsimp [ek]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hrk_pos k)).le, norm_sub_rev]
    exact inv_mul_cancel₀ (hrk_pos k).ne'
  let vseq : ℕ → E → ℝ := fun k z ↦
    (useq k (xk k + rk k • z) - useq k (xk k) -
      rk k * (∑ m : Fin d, coordDeriv m (useq k) (xk k) * z.ofLp m) -
      (1 / 2 : ℝ) * (rk k) ^ 2 *
        (∑ m : Fin d, ∑ l : Fin d, coordHess m l (useq k) (xk k) * z.ofLp m * z.ofLp l)) /
    (hessHolderSemi α Set.univ (useq k) * (rk k) ^ (2 + α))
  have hsymm_k : ∀ k m l, coordHess m l (useq k) (xk k) = coordHess l m (useq k) (xk k) :=
    fun k m l ↦ by
      have hs := ContDiffAt.isSymmSndFDerivAt (n := 2)
        ((hu_c2 k).contDiffAt (x := xk k)) (by simp)
      have h1 := hs.eq (stdBasis d m) (stdBasis d l)
      have h2 : ∀ a b : Fin d, fderiv ℝ (fderiv ℝ (useq k)) (xk k) (stdBasis d a) (stdBasis d b) =
          coordHess a b (useq k) (xk k) := fun a b ↦ by
        have hfd := (((hu_c2 k).fderiv_right (m := 1) (by norm_num)).differentiable
          (by norm_num) (xk k)).hasFDerivAt
        have hc : HasFDerivAt (fun q ↦ fderiv ℝ (useq k) q (stdBasis d b)) _ (xk k) :=
          ((ContinuousLinearMap.apply ℝ ℝ (stdBasis d b)).hasFDerivAt.comp (xk k) hfd
            ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        change fderiv ℝ (fderiv ℝ (useq k)) (xk k) (stdBasis d a) (stdBasis d b) =
          fderiv ℝ (fun q ↦ fderiv ℝ (useq k) q (stdBasis d b)) (xk k) (stdBasis d a)
        rw [hc.fderiv]; rfl
      rwa [h2 m l, h2 l m] at h1
  have hcoord_fd : ∀ (m : Fin d) (z : E),
      HasFDerivAt (fun w : E ↦ w.ofLp m) (innerSL ℝ (stdBasis d m)) z := fun m z ↦
    ((innerSL ℝ (stdBasis d m)).hasFDerivAt (x := z)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by rw [innerSL_apply_apply, real_inner_comm, inner_stdBasis])
  have hv_c2 : ∀ k, ContDiff ℝ 2 (vseq k) := fun k ↦ by
    have h1 : ContDiff ℝ 2 (fun z : E ↦ useq k (xk k + rk k • z)) :=
      (hu_c2 k).comp (contDiff_const.add (contDiff_id.const_smul (rk k)))
    have hcd : ∀ m : Fin d, ContDiff ℝ 2 (fun z : E ↦ z.ofLp m) := fun m ↦ by
      have heq : (fun z : E ↦ z.ofLp m) = fun z ↦ innerSL ℝ (stdBasis d m) z :=
        funext fun z ↦ by rw [innerSL_apply_apply, real_inner_comm, inner_stdBasis]
      rw [heq]; exact (innerSL ℝ (stdBasis d m)).contDiff
    have h2 : ContDiff ℝ 2 (fun z : E ↦ ∑ m : Fin d, coordDeriv m (useq k) (xk k) * z.ofLp m) :=
      ContDiff.sum fun m _ ↦ contDiff_const.mul (hcd m)
    have h3 : ContDiff ℝ 2 (fun z : E ↦
        ∑ m : Fin d, ∑ l : Fin d, coordHess m l (useq k) (xk k) * z.ofLp m * z.ofLp l) :=
      ContDiff.sum fun m _ ↦ ContDiff.sum fun l _ ↦ (contDiff_const.mul (hcd m)).mul (hcd l)
    exact (((h1.sub contDiff_const).sub (contDiff_const.mul h2)).sub
      (contDiff_const.mul h3)).div_const _
  have hv_d1 : ∀ k a z, coordDeriv a (vseq k) z =
      (coordDeriv a (useq k) (xk k + rk k • z) - coordDeriv a (useq k) (xk k) -
        rk k * ∑ l : Fin d, coordHess a l (useq k) (xk k) * z.ofLp l) /
      (hessHolderSemi α Set.univ (useq k) * (rk k) ^ (1 + α)) := fun k a z ↦ by
    have h1 := ((hu_c2 k).differentiable (by norm_num) (xk k + rk k • z)).hasFDerivAt.comp z
      (((hasFDerivAt_id z).const_smul (rk k)).const_add (xk k))
    have h2 := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      (hcoord_fd m z).const_mul (coordDeriv m (useq k) (xk k))).const_mul (rk k)
    have h3 := (HasFDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
      HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦
        ((hcoord_fd m z).const_mul (coordHess m l (useq k) (xk k))).mul (hcoord_fd l z)
      ).const_mul ((1 / 2 : ℝ) * (rk k) ^ 2)
    have htot := (((h1.sub_const (useq k (xk k))).sub h2).sub h3).mul_const
      (hessHolderSemi α Set.univ (useq k) * (rk k) ^ (2 + α))⁻¹
    have htot' : HasFDerivAt (vseq k) _ z :=
      htot.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [vseq, div_eq_mul_inv])
    change fderiv ℝ (vseq k) z (stdBasis d a) = _
    rw [htot'.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply,
      smul_eq_mul, innerSL_apply_apply, stdBasis]
    have hsum_q : (∑ m : Fin d, ∑ l : Fin d,
        coordHess m l (useq k) (xk k) * z.ofLp m * (if l = a then 1 else 0) +
        ∑ m : Fin d, ∑ l : Fin d,
        (if m = a then 1 else 0) * coordHess m l (useq k) (xk k) * z.ofLp l) =
        2 * ∑ l : Fin d, coordHess a l (useq k) (xk k) * z.ofLp l := by
      have s1 : ∑ m : Fin d, ∑ l : Fin d,
          coordHess m l (useq k) (xk k) * z.ofLp m * (if l = a then 1 else 0) =
          ∑ m : Fin d, coordHess a m (useq k) (xk k) * z.ofLp m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [hsymm_k k m a]
      have s2 : ∑ m : Fin d, ∑ l : Fin d,
          (if m = a then 1 else 0) * coordHess m l (useq k) (xk k) * z.ofLp l =
          ∑ l : Fin d, coordHess a l (useq k) (xk k) * z.ofLp l := by
        simp
      rw [s1, s2]; ring
    have hrp : (rk k) ^ (2 + α) = rk k * (rk k) ^ (1 + α) := by
      rw [show (2 : ℝ) + α = 1 + (1 + α) by ring, Real.rpow_add (hrk_pos k), Real.rpow_one]
    have hHk_ne : hessHolderSemi α Set.univ (useq k) ≠ 0 := (hH_pos k).ne'
    have hrk_ne : rk k ≠ 0 := (hrk_pos k).ne'
    have hfd1 : (fderiv ℝ (useq k) (xk k + rk k • z)) (rk k • stdBasis d a) =
        rk k * coordDeriv a (useq k) (xk k + rk k • z) := by
      rw [map_smul, smul_eq_mul]; rfl
    have hfd1' : (fderiv ℝ (useq k) (xk k + rk k • z)) (rk k • stdBasis d a) =
        rk k * coordDeriv a (useq k) (xk k + rk k • z) := hfd1
    have hstd_in : ∀ p : Fin d, inner ℝ (stdBasis d p) (stdBasis d a) = if p = a then 1 else 0 :=
      fun p ↦ by
        rw [inner_stdBasis]; simp [stdBasis, eq_comm]
    have hterm1 : (∑ m : Fin d,
        coordDeriv m (useq k) (xk k) * inner ℝ (stdBasis d m) (stdBasis d a)) =
        coordDeriv a (useq k) (xk k) := by
      simp_rw [hstd_in]; simp
    have hterm2 : (∑ m : Fin d, ∑ l : Fin d,
        (coordHess m l (useq k) (xk k) * z.ofLp m * inner ℝ (stdBasis d l) (stdBasis d a) +
         z.ofLp l * (coordHess m l (useq k) (xk k) * inner ℝ (stdBasis d m) (stdBasis d a)))) =
        2 * ∑ l : Fin d, coordHess a l (useq k) (xk k) * z.ofLp l := by
      simp_rw [hstd_in, Finset.sum_add_distrib]
      have s1 : (∑ m : Fin d, ∑ l : Fin d,
          coordHess m l (useq k) (xk k) * z.ofLp m * if l = a then 1 else 0) =
          ∑ m : Fin d, coordHess a m (useq k) (xk k) * z.ofLp m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_; simp [hsymm_k k m a]
      have s2 : (∑ m : Fin d, ∑ l : Fin d,
          z.ofLp l * (coordHess m l (useq k) (xk k) * if m = a then 1 else 0)) =
          ∑ l : Fin d, coordHess a l (useq k) (xk k) * z.ofLp l := by
        simp [mul_comm]
      rw [s1, s2]; ring
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (EuclideanSpace.single a 1) =
      stdBasis d a from rfl]
    change (hessHolderSemi α Set.univ (useq k) * rk k ^ (2 + α))⁻¹ *
        ((fderiv ℝ (useq k) (xk k + rk k • z)) (rk k • stdBasis d a) -
         rk k * (∑ m : Fin d,
           coordDeriv m (useq k) (xk k) * inner ℝ (stdBasis d m) (stdBasis d a)) -
         1 / 2 * rk k ^ 2 *
           (∑ m : Fin d, ∑ l : Fin d,
             (coordHess m l (useq k) (xk k) * z.ofLp m * inner ℝ (stdBasis d l) (stdBasis d a) +
              z.ofLp l * (coordHess m l (useq k) (xk k) *
                inner ℝ (stdBasis d m) (stdBasis d a))))) = _
    rw [hfd1, hterm1, hterm2, hrp]
    field_simp [hHk_ne, hrk_ne, (Real.rpow_pos_of_pos (hrk_pos k) (1 + α)).ne']
  have hv_d2 : ∀ k a b z, coordHess a b (vseq k) z =
      (coordHess a b (useq k) (xk k + rk k • z) - coordHess a b (useq k) (xk k)) /
      (hessHolderSemi α Set.univ (useq k) * (rk k) ^ α) := fun k a b z ↦ by
    unfold coordHess; rw [show coordDeriv b (vseq k) = _ from funext (hv_d1 k b)]
    have h1 := ((contDiff_coordDeriv (m := 1) (hu_c2 k) b).differentiable (by norm_num)
      (xk k + rk k • z)).hasFDerivAt.comp z
        (((hasFDerivAt_id z).const_smul (rk k)).const_add (xk k))
    have h2 := (HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦
      (hcoord_fd l z).const_mul (coordHess b l (useq k) (xk k))).const_mul (rk k)
    have htot := ((h1.sub_const (coordDeriv b (useq k) (xk k))).sub h2).mul_const
      (hessHolderSemi α Set.univ (useq k) * (rk k) ^ (1 + α))⁻¹
    have htot' : HasFDerivAt (fun w : E ↦
        (coordDeriv b (useq k) (xk k + rk k • w) - coordDeriv b (useq k) (xk k) -
          rk k * ∑ l : Fin d, coordHess b l (useq k) (xk k) * w.ofLp l) /
        (hessHolderSemi α Set.univ (useq k) * (rk k) ^ (1 + α))) _ z :=
      htot.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv])
    change fderiv ℝ _ z (stdBasis d a) = _
    rw [htot'.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply,
      smul_eq_mul, innerSL_apply_apply]
    have hrp : (rk k) ^ (1 + α) = rk k * (rk k) ^ α := by
      rw [Real.rpow_add (hrk_pos k), Real.rpow_one]
    have hHk_ne : hessHolderSemi α Set.univ (useq k) ≠ 0 := (hH_pos k).ne'
    have hrk_ne : rk k ≠ 0 := (hrk_pos k).ne'
    have hfd2 : (fderiv ℝ (coordDeriv b (useq k)) (xk k + rk k • z)) (rk k • stdBasis d a) =
        rk k * coordHess a b (useq k) (xk k + rk k • z) := by
      rw [map_smul, smul_eq_mul]; rfl
    have hs2 : (∑ l : Fin d,
        coordHess b l (useq k) (xk k) * inner ℝ (stdBasis d l) (stdBasis d a)) =
        coordHess a b (useq k) (xk k) := by
      have hstd_in : ∀ l : Fin d, inner ℝ (stdBasis d l) (stdBasis d a) = if l = a then 1 else 0 :=
        fun l ↦ by rw [inner_stdBasis]; simp [stdBasis, eq_comm]
      simp_rw [hstd_in]; simp [hsymm_k k b a]
    simp only [ContinuousLinearMap.id_apply]
    rw [hfd2, hs2, hrp]
    field_simp [hHk_ne, hrk_ne, (Real.rpow_pos_of_pos (hrk_pos k) α).ne']; rfl
  -- Uniform global Hölder bound `|D_a D_b v_k z₁ - D_a D_b v_k z₂| ≤ ‖z₁ - z₂‖^α`
  have hv_hol2 : ∀ k a b z₁ z₂,
      |coordHess a b (vseq k) z₁ - coordHess a b (vseq k) z₂| ≤ ‖z₁ - z₂‖ ^ α :=
    fun k a b z₁ z₂ ↦ by
    rw [hv_d2 k a b z₁, hv_d2 k a b z₂, ← sub_div, sub_sub_sub_cancel_right, abs_div,
      abs_of_pos (mul_pos (hH_pos k) (Real.rpow_pos_of_pos (hrk_pos k) α)),
      div_le_iff₀ (mul_pos (hH_pos k) (Real.rpow_pos_of_pos (hrk_pos k) α))]
    have h1 := abs_sub_le_holderSemi hα (hu_H k a b) (mem_univ (xk k + rk k • z₁))
      (mem_univ (xk k + rk k • z₂))
    have h2 : holderSemi α Set.univ (coordHess a b (useq k)) ≤ hessHolderSemi α Set.univ (useq k) :=
      (Finset.single_le_sum (f := fun j ↦ holderSemi α Set.univ (coordHess a j (useq k)))
        (fun j _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum
        (f := fun i ↦ ∑ j : Fin d, holderSemi α Set.univ (coordHess i j (useq k)))
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ a))
    have hd : ‖(xk k + rk k • z₁) - (xk k + rk k • z₂)‖ = rk k * ‖z₁ - z₂‖ := by
      rw [show (xk k + rk k • z₁) - (xk k + rk k • z₂) = rk k • (z₁ - z₂) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (hrk_pos k).le]
    rw [hd, Real.mul_rpow (hrk_pos k).le (norm_nonneg _)] at h1
    exact h1.trans (by
      rw [mul_comm (‖z₁ - z₂‖ ^ α), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (hrk_pos k).le _))
        (Real.rpow_nonneg (norm_nonneg _) _))
  -- Uniform `C⁰` bounds on `v_k`, `D_a v_k`, `D_a D_b v_k` on every ball `closedBall 0 R`
  have hv_bd2 : ∀ k a b z, |coordHess a b (vseq k) z| ≤ ‖z‖ ^ α := fun k a b z ↦ by
    have h0 : coordHess a b (vseq k) 0 = 0 := by simp [hv_d2]
    simpa [h0] using hv_hol2 k a b z 0
  have hv_bd1 : ∀ k a z, |coordDeriv a (vseq k) z| ≤ (d : ℝ) * ‖z‖ ^ (1 + α) := fun k a z ↦ by
    have h0 : coordDeriv a (vseq k) 0 = 0 := by simp [hv_d1]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (C := (d : ℝ) * ‖z‖ ^ α)
      (f := coordDeriv a (vseq k)) (s := closedBall 0 ‖z‖)
      (fun w _ ↦ (contDiff_coordDeriv (m := 1) (hv_c2 k) a).differentiable (by norm_num) w)
      (fun w hw ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        have hrep : u = ∑ b : Fin d, u.ofLp b • stdBasis d b := by
          ext b; simp [stdBasis, Pi.single_apply]
        conv_lhs => rw [hrep, map_sum]
        calc ‖∑ b : Fin d, fderiv ℝ (coordDeriv a (vseq k)) w (u.ofLp b • stdBasis d b)‖
            ≤ ∑ b : Fin d, |u.ofLp b| * |coordHess b a (vseq k) w| := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
              rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]; rfl
          _ ≤ ∑ _b : Fin d, ‖u‖ * ‖z‖ ^ α := Finset.sum_le_sum fun b _ ↦
              mul_le_mul (abs_ofLp_le_norm u b)
                ((hv_bd2 k b a w).trans (Real.rpow_le_rpow (norm_nonneg w)
                  (by simpa [mem_closedBall, dist_zero_right] using hw) hα.le))
                (abs_nonneg _) (norm_nonneg u)
          _ = (d : ℝ) * ‖z‖ ^ α * ‖u‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      (convex_closedBall 0 ‖z‖) (x := (0 : E)) (y := z) (mem_closedBall_self (norm_nonneg z))
      (by simp [mem_closedBall, dist_zero_right])
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    refine hmvt.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add_one' (norm_nonneg z) (by linarith)]
    congr 2; ring
  have hv_bd0 : ∀ k z, |vseq k z| ≤ (d : ℝ) ^ 2 * ‖z‖ ^ (2 + α) := fun k z ↦ by
    have h0 : vseq k 0 = 0 := by simp [vseq]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (C := (d : ℝ) ^ 2 * ‖z‖ ^ (1 + α))
      (f := vseq k) (s := closedBall 0 ‖z‖)
      (fun w _ ↦ (hv_c2 k).differentiable (by norm_num) w)
      (fun w hw ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        have hrep : u = ∑ a : Fin d, u.ofLp a • stdBasis d a := by
          ext a; simp [stdBasis, Pi.single_apply]
        conv_lhs => rw [hrep, map_sum]
        calc ‖∑ a : Fin d, fderiv ℝ (vseq k) w (u.ofLp a • stdBasis d a)‖
            ≤ ∑ a : Fin d, |u.ofLp a| * |coordDeriv a (vseq k) w| := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
              rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]; rfl
          _ ≤ ∑ _a : Fin d, ‖u‖ * ((d : ℝ) * ‖z‖ ^ (1 + α)) := Finset.sum_le_sum fun a _ ↦
              mul_le_mul (abs_ofLp_le_norm u a)
                ((hv_bd1 k a w).trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg w)
                    (by simpa [mem_closedBall, dist_zero_right] using hw) (by linarith))
                  (Nat.cast_nonneg d)))
                (abs_nonneg _) (norm_nonneg u)
          _ = (d : ℝ) ^ 2 * ‖z‖ ^ (1 + α) * ‖u‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      (convex_closedBall 0 ‖z‖) (x := (0 : E)) (y := z) (mem_closedBall_self (norm_nonneg z))
      (by simp [mem_closedBall, dist_zero_right])
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    refine hmvt.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add_one' (norm_nonneg z) (by linarith)]
    congr 2; ring
  -- Nondetegeneracy at `e_k`: `|D_{i_k} D_{j_k} v_k (e_k)| ≥ 1 / (2 d²)`
  have hv_nondeg : ∀ k, (1 : ℝ) / (2 * (d : ℝ) ^ 2) ≤ |coordHess (ik k) (jk k) (vseq k) (ek k)| :=
    fun k ↦ by
      rw [hv_d2 k (ik k) (jk k) (ek k)]
      have harg : xk k + rk k • ek k = yk k := by
        dsimp [ek]; rw [smul_smul, mul_inv_cancel₀ (hrk_pos k).ne', one_smul]; abel
      rw [harg, abs_div, abs_of_pos (mul_pos (hH_pos k) (Real.rpow_pos_of_pos (hrk_pos k) α)),
        abs_sub_comm, div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ) ^ 2)
          (mul_pos (hH_pos k) (Real.rpow_pos_of_pos (hrk_pos k) α))]
      have h1 := hreal_k k
      rw [show ‖xk k - yk k‖ = rk k from rfl,
        div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ) ^ 2)
          (Real.rpow_pos_of_pos (hrk_pos k) α)] at h1
      linarith
  -- Operator Hölder seminorm vanishes: `[L_{A_k} v_k]_{0,α} < 1 / (k + 1)`
  have hv_op : ∀ k z₁ z₂,
      |constEllipticOp (Aseq k) (vseq k) z₁ - constEllipticOp (Aseq k) (vseq k) z₂| ≤
      ‖z₁ - z₂‖ ^ α / ((k : ℝ) + 1) := fun k z₁ z₂ ↦ by
    have hrew : ∀ z, constEllipticOp (Aseq k) (vseq k) z =
        (constEllipticOp (Aseq k) (useq k) (xk k + rk k • z) -
          constEllipticOp (Aseq k) (useq k) (xk k)) /
        (hessHolderSemi α Set.univ (useq k) * (rk k) ^ α) := fun z ↦ by
      unfold constEllipticOp
      have hpt : ∀ a b : Fin d,
          Aseq k a b * coordHess a b (vseq k) z =
            (Aseq k a b * coordHess a b (useq k) (xk k + rk k • z) -
              Aseq k a b * coordHess a b (useq k) (xk k)) /
            (hessHolderSemi α Set.univ (useq k) * (rk k) ^ α) :=
        fun a b ↦ by rw [hv_d2 k a b z]; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hrew z₁, hrew z₂, ← sub_div, sub_sub_sub_cancel_right, abs_div,
      abs_of_pos (mul_pos (hH_pos k) (Real.rpow_pos_of_pos (hrk_pos k) α))]
    have hL_H : HasHolderBound α Set.univ (constEllipticOp (Aseq k) (useq k)) := by
      unfold constEllipticOp
      exact hasHolderBound_sum Finset.univ fun i _ ↦
        hasHolderBound_sum Finset.univ fun j _ ↦ hasHolderBound_const_mul _ (hu_H k i j)
    have h1 := abs_sub_le_holderSemi hα hL_H (mem_univ (xk k + rk k • z₁))
      (mem_univ (xk k + rk k • z₂))
    have hd : ‖(xk k + rk k • z₁) - (xk k + rk k • z₂)‖ = rk k * ‖z₁ - z₂‖ := by
      rw [show (xk k + rk k • z₁) - (xk k + rk k • z₂) = rk k • (z₁ - z₂) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (hrk_pos k).le]
    rw [hd, Real.mul_rpow (hrk_pos k).le (norm_nonneg _)] at h1
    rw [div_le_div_iff₀ (mul_pos (hH_pos k) (Real.rpow_pos_of_pos (hrk_pos k) α))
      (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hb := hblow k
    nlinarith [mul_nonneg (Real.rpow_nonneg (hrk_pos k).le α)
      (Real.rpow_nonneg (norm_nonneg (z₁ - z₂)) α)]
  -- Pigeonhole on `(i_k, j_k) ∈ Fin d × Fin d`
  have hfreq : ∃ p : Fin d × Fin d, Set.Infinite {k : ℕ | (ik k, jk k) = p} := by
    by_contra hnot; push Not at hnot
    have hfin : (Set.univ : Set ℕ).Finite := by
      have : (Set.univ : Set ℕ) = ⋃ p : Fin d × Fin d, {k : ℕ | (ik k, jk k) = p} := by
        ext k; simp
      rw [this]; exact Set.finite_iUnion fun p ↦ hnot p
    exact Set.infinite_univ hfin
  obtain ⟨⟨i₀, j₀⟩, hinf⟩ := hfreq
  let φ0 : ℕ → ℕ :=
    Nat.rec hinf.nonempty.choose fun _ prev ↦ (hinf.exists_gt prev).choose
  have hφ0_mono : StrictMono φ0 := strictMono_nat_of_lt_succ fun m ↦
    (hinf.exists_gt (φ0 m)).choose_spec.2
  have hφ0_ij : ∀ m, ik (φ0 m) = i₀ ∧ jk (φ0 m) = j₀ := fun m ↦ by
    have hmem : (ik (φ0 m), jk (φ0 m)) = (i₀, j₀) := by
      cases m with
      | zero => exact hinf.nonempty.choose_spec
      | succ m => exact (hinf.exists_gt (φ0 m)).choose_spec.1
    exact ⟨congrArg Prod.fst hmem, congrArg Prod.snd hmem⟩
  -- Compactness of symmetric matrices `λ I ⪯ A ⪯ Λ I` (as `Fin d → Fin d → ℝ`) and unit sphere
  let SMat : Set (Fin d → Fin d → ℝ) := {A | IsUniformEllipticMat lam Lam A}
  have hSMat_comp : IsCompact SMat := by
    have hbd_box : SMat ⊆ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-Lam) Lam := by
      intro A hA i _ j _
      obtain ⟨_, _, hsym, hquad⟩ := hA
      have hdiag : ∀ a : Fin d, 0 ≤ A a a ∧ A a a ≤ Lam := fun a ↦ by
        let ea : Fin d → ℝ := Pi.single a 1
        have hq := hquad ea
        have hnorm : ∑ p : Fin d, (ea p) ^ 2 = 1 := by simp [ea, Pi.single_apply]
        have hval : ∑ p : Fin d, ∑ q : Fin d, A p q * ea p * ea q = A a a := by
          simp [ea, Pi.single_apply]
        have h1 : lam ≤ A a a := by
          have := hq.1; rw [hnorm, mul_one, hval] at this; exact this
        have h2 : A a a ≤ Lam := by
          have := hq.2; rw [hnorm, mul_one, hval] at this; exact this
        exact ⟨by linarith, h2⟩
      by_cases hij : i = j
      · subst hij; exact abs_le.mp (by rw [abs_of_nonneg (hdiag i).1]; exact (hdiag i).2)
      · have hquad2 : ∀ t : ℝ, 0 ≤ A i i + 2 * t * A i j + t ^ 2 * A j j := fun t ↦ by
          let v : Fin d → ℝ := fun p ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) p +
            t * (Pi.single j (1 : ℝ) : Fin d → ℝ) p
          have h := le_trans (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (hquad v).1
          have hsym_ij : A j i = A i j := by
            have := congrFun (congrFun hsym i) j
            exact this
          have heval : ∑ p : Fin d, ∑ q : Fin d, A p q * v p * v q =
              A i i + 2 * t * A i j + t ^ 2 * A j j := by
            dsimp only [v]
            simp only [mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply]
            simp [hsym_ij]
            ring
          linarith
        have hdisc : A i j ^ 2 ≤ A i i * A j j := by
          by_cases hjj : A j j = 0
          · have : A i j = 0 := by
              by_contra hne
              have hq := hquad2 (-(A i i + 1) / (2 * A i j))
              rw [hjj, mul_zero, add_zero] at hq
              have heq : 2 * (-(A i i + 1) / (2 * A i j)) * A i j = -(A i i + 1) := by
                field_simp [hne]
              linarith
            simp [this, hjj]
          · have hpos : 0 < A j j := lt_of_le_of_ne (hdiag j).1 (Ne.symm hjj)
            have h1 := hquad2 (-A i j / A j j)
            have h2 : 0 ≤ (A i i * A j j - A i j ^ 2) / A j j := by
              calc 0 ≤ A i i + 2 * (-A i j / A j j) * A i j + (-A i j / A j j) ^ 2 * A j j := h1
                _ = (A i i * A j j - A i j ^ 2) / A j j := by field_simp [hpos.ne']; ring
            have h3 := (div_nonneg_iff.mp h2).resolve_right (by intro ⟨_, h⟩; linarith)
            linarith [h3.1]
        have hle : |A i j| ≤ Lam := by
          nlinarith [(hdiag i).1, (hdiag i).2, (hdiag j).1, (hdiag j).2, sq_abs (A i j)]
        exact abs_le.mp hle
    have hcl : IsClosed SMat := by
      have h1 : IsClosed {A : Fin d → Fin d → ℝ | Matrix.IsSymm A} := by
        have heq : {A : Fin d → Fin d → ℝ | Matrix.IsSymm A} =
            ⋂ i : Fin d, ⋂ j : Fin d, {A : Fin d → Fin d → ℝ | A j i = A i j} := by
          ext A; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · intro hs i j; exact congrFun (congrFun hs i) j
          · intro hs; ext i j; exact hs i j
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq ((continuous_apply i).comp (continuous_apply j))
            ((continuous_apply j).comp (continuous_apply i))
      have h2 : IsClosed {A : Fin d → Fin d → ℝ | ∀ ξ : Fin d → ℝ,
          lam * ∑ i : Fin d, ξ i ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j ∧
          ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j ≤ Lam * ∑ i : Fin d, ξ i ^ 2} := by
        rw [show {A : Fin d → Fin d → ℝ | ∀ ξ : Fin d → ℝ,
            lam * ∑ i : Fin d, ξ i ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j ∧
            ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j ≤ Lam * ∑ i : Fin d, ξ i ^ 2} =
            ⋂ ξ : Fin d → ℝ, {A : Fin d → Fin d → ℝ |
              lam * ∑ i : Fin d, ξ i ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j ∧
              ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * ξ j ≤ Lam * ∑ i : Fin d, ξ i ^ 2} by
          ext A; simp]
        have hent_c : ∀ i j : Fin d, Continuous (fun A : Fin d → Fin d → ℝ ↦ A i j) :=
          fun i j ↦ (continuous_apply j).comp (continuous_apply i)
        refine isClosed_iInter fun ξ ↦ IsClosed.inter ?_ ?_
        · exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ ↦
            continuous_finsetSum _ fun j _ ↦
              ((hent_c i j).mul continuous_const).mul continuous_const)
        · exact isClosed_le (continuous_finsetSum _ fun i _ ↦
            continuous_finsetSum _ fun j _ ↦
              ((hent_c i j).mul continuous_const).mul continuous_const) continuous_const
      exact isClosed_const.inter (isClosed_const.inter (h1.inter h2))
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hcl hbd_box
  have hA_mem : ∀ m, (Aseq (φ0 m) : Fin d → Fin d → ℝ) ∈ SMat := fun m ↦ hA_ell (φ0 m)
  obtain ⟨Ainf, hAinf, φ1, hφ1_mono, hA_lim⟩ := hSMat_comp.tendsto_subseq hA_mem
  obtain ⟨einf, heinf_mem, φ2, hφ2_mono, he_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun m ↦ ek (φ0 (φ1 m)))
    (fun m ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hek_norm (φ0 (φ1 m)))
  let ψ0 : ℕ → ℕ := φ0 ∘ φ1 ∘ φ2
  have hψ0_mono : StrictMono ψ0 := hφ0_mono.comp (hφ1_mono.comp hφ2_mono)
  -- Arzelà–Ascoli diagonal extraction of a `C²_{loc}` limit `v` on every `closedBall 0 (n + 1)`
  let idx := Unit ⊕ Fin d ⊕ (Fin d × Fin d)
  let bundle : ℕ → idx → E → ℝ := fun k i z ↦
    match i with
    | Sum.inl () => vseq k z
    | Sum.inr (Sum.inl a) => coordDeriv a (vseq k) z
    | Sum.inr (Sum.inr (a, b)) => coordHess a b (vseq k) z
  have hstep_sub : ∀ (n : ℕ) (sub : ℕ → ℕ), StrictMono sub →
      ∃ (sub' : ℕ → ℕ) (G : idx → E → ℝ), StrictMono sub' ∧
        (∀ i, ContinuousOn (G i) (closedBall 0 ((n : ℝ) + 1))) ∧
        (∀ i, TendstoUniformlyOn (fun m ↦ bundle (sub (sub' m)) i) (G i) atTop
          (closedBall 0 ((n : ℝ) + 1))) := fun n sub _ ↦ by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    set B : ℝ := max (max ((d : ℝ) ^ 2 * R ^ (2 + α)) ((d : ℝ) * R ^ (1 + α))) (R ^ α)
    set M : ℝ := max (max ((d : ℝ) ^ 2 * R ^ (1 + α) * (2 * R) ^ (1 - α))
      ((d : ℝ) * R ^ α * (2 * R) ^ (1 - α))) 1
    have hB_nn : 0 ≤ B := le_trans (Real.rpow_nonneg hR.le _) (le_max_right _ _)
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
    refine exists_subseq_unif_holder (β := α) (F := fun m ↦ bundle (sub m)) hα hB_nn hM_nn ?_ ?_ ?_
    · intro m i z hz
      have hzn : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
      cases i with
      | inl _ =>
        exact (hv_bd0 (sub m) z).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg z) hzn (by linarith)) (sq_nonneg _)).trans
          (le_trans (le_max_left _ _) (le_max_left _ _)))
      | inr p =>
        cases p with
        | inl a =>
          exact (hv_bd1 (sub m) a z).trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg z) hzn (by linarith)) (Nat.cast_nonneg d)).trans
            (le_trans (le_max_right _ _) (le_max_left _ _)))
        | inr ab =>
          exact (hv_bd2 (sub m) ab.1 ab.2 z).trans
            ((Real.rpow_le_rpow (norm_nonneg z) hzn hα.le).trans (le_max_right _ _))
    · intro m i x y hx hy
      have hxn : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
      have hyn : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hy
      have hxy_le : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
      have hlin_to_hol : ‖x - y‖ ≤ (2 * R) ^ (1 - α) * ‖x - y‖ ^ α := by
        calc ‖x - y‖ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by
              rw [← Real.rpow_add' (norm_nonneg _) (by linarith)]; norm_num
          _ ≤ (2 * R) ^ (1 - α) * ‖x - y‖ ^ α :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) hxy_le (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _)
      cases i with
      | inl _ =>
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (C := (d : ℝ) ^ 2 * R ^ (1 + α))
          (f := vseq (sub m)) (s := closedBall 0 R)
          (fun w _ ↦ (hv_c2 (sub m)).differentiable (by norm_num) w)
          (fun w hw ↦ by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
            have hrep : u = ∑ a : Fin d, u.ofLp a • stdBasis d a := by
              ext a; simp [stdBasis, Pi.single_apply]
            conv_lhs => rw [hrep, map_sum]
            calc ‖∑ a : Fin d, fderiv ℝ (vseq (sub m)) w (u.ofLp a • stdBasis d a)‖
                ≤ ∑ a : Fin d, |u.ofLp a| * |coordDeriv a (vseq (sub m)) w| := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
                  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]; rfl
              _ ≤ ∑ _a : Fin d, ‖u‖ * ((d : ℝ) * R ^ (1 + α)) := Finset.sum_le_sum fun a _ ↦
                  mul_le_mul (abs_ofLp_le_norm u a)
                    ((hv_bd1 (sub m) a w).trans (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (norm_nonneg w)
                        (by simpa [mem_closedBall, dist_zero_right] using hw) (by linarith))
                      (Nat.cast_nonneg d)))
                    (abs_nonneg _) (norm_nonneg u)
              _ = (d : ℝ) ^ 2 * R ^ (1 + α) * ‖u‖ := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring)
          (convex_closedBall 0 R) hy hx
        rw [Real.norm_eq_abs] at hmvt
        calc |vseq (sub m) x - vseq (sub m) y|
            ≤ (d : ℝ) ^ 2 * R ^ (1 + α) * ‖x - y‖ := hmvt
          _ ≤ (d : ℝ) ^ 2 * R ^ (1 + α) * ((2 * R) ^ (1 - α) * ‖x - y‖ ^ α) :=
              mul_le_mul_of_nonneg_left hlin_to_hol (by positivity)
          _ = (d : ℝ) ^ 2 * R ^ (1 + α) * (2 * R) ^ (1 - α) * ‖x - y‖ ^ α := by ring
          _ ≤ M * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (le_max_left _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
      | inr p =>
        cases p with
        | inl a =>
          have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (C := (d : ℝ) * R ^ α)
            (f := coordDeriv a (vseq (sub m))) (s := closedBall 0 R)
            (fun w _ ↦ (contDiff_coordDeriv (m := 1) (hv_c2 (sub m)) a).differentiable
              (by norm_num) w)
            (fun w hw ↦ by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
              have hrep : u = ∑ b : Fin d, u.ofLp b • stdBasis d b := by
                ext b; simp [stdBasis, Pi.single_apply]
              conv_lhs => rw [hrep, map_sum]
              calc ‖∑ b : Fin d, fderiv ℝ (coordDeriv a (vseq (sub m))) w
                      (u.ofLp b • stdBasis d b)‖
                  ≤ ∑ b : Fin d, |u.ofLp b| * |coordHess b a (vseq (sub m)) w| := by
                    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
                    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]; rfl
                _ ≤ ∑ _b : Fin d, ‖u‖ * R ^ α := Finset.sum_le_sum fun b _ ↦
                    mul_le_mul (abs_ofLp_le_norm u b)
                      ((hv_bd2 (sub m) b a w).trans (Real.rpow_le_rpow (norm_nonneg w)
                        (by simpa [mem_closedBall, dist_zero_right] using hw) hα.le))
                      (abs_nonneg _) (norm_nonneg u)
                _ = (d : ℝ) * R ^ α * ‖u‖ := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    ring)
            (convex_closedBall 0 R) hy hx
          rw [Real.norm_eq_abs] at hmvt
          calc |coordDeriv a (vseq (sub m)) x - coordDeriv a (vseq (sub m)) y|
              ≤ (d : ℝ) * R ^ α * ‖x - y‖ := hmvt
            _ ≤ (d : ℝ) * R ^ α * ((2 * R) ^ (1 - α) * ‖x - y‖ ^ α) :=
                mul_le_mul_of_nonneg_left hlin_to_hol (by positivity)
            _ = (d : ℝ) * R ^ α * (2 * R) ^ (1 - α) * ‖x - y‖ ^ α := by ring
            _ ≤ M * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right
                (le_trans (le_max_right _ _) (le_max_left _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
        | inr ab =>
          calc |coordHess ab.1 ab.2 (vseq (sub m)) x - coordHess ab.1 ab.2 (vseq (sub m)) y|
              ≤ 1 * ‖x - y‖ ^ α := by simpa using hv_hol2 (sub m) ab.1 ab.2 x y
            _ ≤ M * ‖x - y‖ ^ α :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    · intro m i
      cases i with
      | inl _ => exact (hv_c2 (sub m)).continuous
      | inr p =>
        cases p with
        | inl a => exact (contDiff_coordDeriv (m := 1) (hv_c2 (sub m)) a).continuous
        | inr ab =>
          exact (contDiff_coordHess (m := 0) (by simpa using hv_c2 (sub m)) ab.1 ab.2).continuous
  -- Nested subsequence chain `diag n` converging uniformly on `closedBall 0 n`
  let diagPack : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨ψ0, hψ0_mono⟩ fun n prev ↦
      let h := hstep_sub n prev.1 prev.2
      ⟨prev.1 ∘ h.choose, prev.2.comp h.choose_spec.choose_spec.1⟩
  let δ : ℕ → ℕ := fun m ↦ (diagPack (m + 1)).1 m
  have hdiag_sub : ∀ n k : ℕ, n ≤ k →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (diagPack k).1 = (diagPack n).1 ∘ τ := fun n k hnk ↦ by
      induction k with
      | zero =>
        have : n = 0 := Nat.eq_zero_of_le_zero hnk
        subst this; exact ⟨id, strictMono_id, rfl⟩
      | succ k ih =>
        by_cases h : n = k + 1
        · subst h; exact ⟨id, strictMono_id, rfl⟩
        · obtain ⟨τ, hτ, heq⟩ := ih (Nat.lt_succ_iff.mp (lt_of_le_of_ne hnk h))
          let hstep := hstep_sub k (diagPack k).1 (diagPack k).2
          exact ⟨τ ∘ hstep.choose, hτ.comp hstep.choose_spec.choose_spec.1,
            funext fun m ↦ congrFun heq (hstep.choose m)⟩
  have hδ_mono : StrictMono δ := fun a b hab ↦ by
    obtain ⟨τ, hτ, heq⟩ := hdiag_sub (a + 1) (b + 1) (by omega)
    change (diagPack (a + 1)).1 a < (diagPack (b + 1)).1 b
    rw [heq, Function.comp_apply]
    exact (diagPack (a + 1)).2 (lt_of_lt_of_le hab (hτ.id_le b))
  have hδ_sub_of_ge : ∀ n : ℕ,
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ m, δ (m + n) = (diagPack (n + 1)).1 (τ m) := fun n ↦ by
      have hval : ∀ m : ℕ, ∃ k : ℕ, (diagPack (n + 1)).1 k = δ (m + n) := fun m ↦ by
        obtain ⟨τ, _, heq⟩ := hdiag_sub (n + 1) (m + n + 1) (by omega)
        exact ⟨τ (m + n), by change _ = (diagPack (m + n + 1)).1 (m + n); rw [heq]; rfl⟩
      choose τ hτ_eq using hval
      refine ⟨τ, fun a b hab ↦ ?_, fun m ↦ (hτ_eq m).symm⟩
      by_contra hnot; push Not at hnot
      have hle := (diagPack (n + 1)).2.monotone hnot
      rw [hτ_eq a, hτ_eq b] at hle
      exact not_lt_of_ge hle (hδ_mono (by omega))
  -- Limit bundle on every ball `closedBall 0 (n + 1)`
  have hlim_ball : ∀ n : ℕ, ∃ G : idx → E → ℝ,
      (∀ i, ContinuousOn (G i) (closedBall 0 ((n : ℝ) + 1))) ∧
      (∀ i, TendstoUniformlyOn (fun m ↦ bundle (δ m) i) (G i) atTop
        (closedBall 0 ((n : ℝ) + 1))) := fun n ↦ by
    let hstep := hstep_sub n (diagPack n).1 (diagPack n).2
    let G := hstep.choose_spec.choose
    refine ⟨G, hstep.choose_spec.choose_spec.2.1, fun i ↦ ?_⟩
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hδ_sub_of_ge n
    have hunif := hstep.choose_spec.choose_spec.2.2 i
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif ε hε)
    refine Filter.eventually_atTop.mpr ⟨N + n, fun m hm z hz ↦ ?_⟩
    have hmn : m - n + n = m := Nat.sub_add_cancel (by omega)
    have hge : N ≤ τ (m - n) := le_trans (by omega : N ≤ m - n) (hτ_mono.id_le (m - n))
    have hval := hN (τ (m - n)) hge z hz
    have hδeq : (diagPack (n + 1)).1 (τ (m - n)) = δ m := by rw [← hτ_eq (m - n), hmn]
    rw [show (diagPack n).1 (hstep.choose (τ (m - n))) = δ m from hδeq] at hval
    exact hval
  choose Gball hG_cont hG_unif using hlim_ball
  let Gglob : idx → E → ℝ := fun i z ↦ Gball ⌊‖z‖⌋₊ i z
  have hG_agree : ∀ (n : ℕ) (i : idx) (z : E), z ∈ closedBall 0 ((n : ℝ) + 1) →
      Gglob i z = Gball n i z := fun n i z hz ↦ by
    have h1 : Tendsto (fun m ↦ bundle (δ m) i z) atTop (𝓝 (Gball n i z)) :=
      (hG_unif n i).tendsto_at hz
    have hzm : z ∈ closedBall 0 ((⌊‖z‖⌋₊ : ℝ) + 1) := by
      rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖z‖).le
    have h2 : Tendsto (fun m ↦ bundle (δ m) i z) atTop (𝓝 (Gglob i z)) :=
      (hG_unif ⌊‖z‖⌋₊ i).tendsto_at hzm
    exact tendsto_nhds_unique h2 h1
  have hG_cont_all : ∀ i : idx, Continuous (Gglob i) := fun i ↦
    continuous_iff_continuousAt.mpr fun z ↦ by
      set n := ⌊‖z‖⌋₊ + 1
      have hzb : z ∈ ball (0 : E) ((n : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]; dsimp [n]; push_cast
        linarith [Nat.lt_floor_add_one ‖z‖]
      have hev : Gglob i =ᶠ[𝓝 z] Gball n i := by
        filter_upwards [isOpen_ball.mem_nhds hzb] with p hp
        exact hG_agree n i p (ball_subset_closedBall hp)
      exact ((hG_cont n i).continuousAt (closedBall_mem_nhds_of_mem hzb)).congr hev.symm
  let vlim : E → ℝ := Gglob (Sum.inl ())
  let g1 : Fin d → E → ℝ := fun a ↦ Gglob (Sum.inr (Sum.inl a))
  let g2 : Fin d → Fin d → E → ℝ := fun a b ↦ Gglob (Sum.inr (Sum.inr (a, b)))
  have hv_dir : ∀ z a, HasDerivAt (fun t : ℝ ↦ vlim (z + t • stdBasis d a)) (g1 a z) 0 :=
    fun z a ↦ by
      set n := ⌊‖z‖⌋₊ + 1
      have hzb : z ∈ ball (0 : E) ((n : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]; dsimp [n]; push_cast; linarith [Nat.lt_floor_add_one ‖z‖]
      have h1 := hasDerivAt_of_tendsto_coord (f := vlim) a
        (fun m ↦ (hv_c2 (δ m)).of_le (by norm_num))
        (fun p hp ↦ by
          change Tendsto (fun m ↦ bundle (δ m) (Sum.inl ()) p) atTop (𝓝 (Gglob (Sum.inl ()) p))
          rw [hG_agree n (Sum.inl ()) p hp]
          exact (hG_unif n (Sum.inl ())).tendsto_at hp)
        (hG_unif n (Sum.inr (Sum.inl a))) (hG_cont n (Sum.inr (Sum.inl a))) hzb
      rwa [← hG_agree n (Sum.inr (Sum.inl a)) z (ball_subset_closedBall hzb)] at h1
  obtain ⟨hvlim_c1, hvlim_d1⟩ := contDiff_one_of_coord_cont (fun a ↦ hG_cont_all _) hv_dir
  have hg1_dir : ∀ b z a, HasDerivAt (fun t : ℝ ↦ g1 b (z + t • stdBasis d a)) (g2 a b z) 0 :=
    fun b z a ↦ by
      set n := ⌊‖z‖⌋₊ + 1
      have hzb : z ∈ ball (0 : E) ((n : ℝ) + 1) := by
        rw [mem_ball, dist_zero_right]; dsimp [n]; push_cast; linarith [Nat.lt_floor_add_one ‖z‖]
      have h1 := hasDerivAt_of_tendsto_coord (f := g1 b) a
        (fun m ↦ contDiff_coordDeriv (m := 1) (hv_c2 (δ m)) b)
        (fun p hp ↦ by
          change Tendsto (fun m ↦ bundle (δ m) (Sum.inr (Sum.inl b)) p) atTop
            (𝓝 (Gglob (Sum.inr (Sum.inl b)) p))
          rw [hG_agree n (Sum.inr (Sum.inl b)) p hp]
          exact (hG_unif n (Sum.inr (Sum.inl b))).tendsto_at hp)
        (hG_unif n (Sum.inr (Sum.inr (a, b)))) (hG_cont n (Sum.inr (Sum.inr (a, b)))) hzb
      rwa [← hG_agree n (Sum.inr (Sum.inr (a, b))) z (ball_subset_closedBall hzb)] at h1
  have hg1_c1 : ∀ b, ContDiff ℝ 1 (g1 b) ∧ ∀ a, coordDeriv a (g1 b) = g2 a b := fun b ↦
    contDiff_one_of_coord_cont (fun a ↦ hG_cont_all _) (hg1_dir b)
  have hvlim_c2 : ContDiff ℝ 2 vlim := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hvlim_c1.differentiable (by norm_num), by simp, ?_⟩
    have hfd_eq : fderiv ℝ vlim = fun z ↦ ∑ a : Fin d, g1 a z • innerSL ℝ (stdBasis d a) :=
      funext fun z ↦ by
        ext v
        have hrep : v = ∑ a : Fin d, v.ofLp a • stdBasis d a := by
          ext a; simp [stdBasis, Pi.single_apply]
        rw [hrep, map_sum, _root_.sum_apply]
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, map_smul,
          show ∀ a, fderiv ℝ vlim z (stdBasis d a) = g1 a z from
            fun a ↦ congrFun (hvlim_d1 a) z,
          real_inner_comm _ (stdBasis d _), inner_stdBasis]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [stdBasis, Pi.single_apply, mul_comm]
    rw [hfd_eq]
    exact ContDiff.sum fun a _ ↦ (hg1_c1 a).1.smul contDiff_const
  have hvlim_h2 : ∀ a b, coordHess a b vlim = g2 a b := fun a b ↦ by
    unfold coordHess; rw [hvlim_d1 b, (hg1_c1 b).2 a]
  -- Pass `hv_hol2`, `hv_bd2 0`, `hv_nondeg`, `hv_op` to the limit along `δ`!
  have hlim_pt : ∀ i z, Tendsto (fun m ↦ bundle (δ m) i z) atTop (𝓝 (Gglob i z)) := fun i z ↦ by
    have hzm : z ∈ closedBall 0 ((⌊‖z‖⌋₊ : ℝ) + 1) := by
      rw [mem_closedBall, dist_zero_right]; exact (Nat.lt_floor_add_one ‖z‖).le
    exact (hG_unif ⌊‖z‖⌋₊ i).tendsto_at hzm
  have hvlim_H : ∀ a b, HasHolderBound α Set.univ (coordHess a b vlim) := fun a b ↦
    ⟨1, zero_le_one, fun z₁ _ z₂ _ ↦ by
      rw [hvlim_h2 a b, one_mul]
      have ht := ((hlim_pt (Sum.inr (Sum.inr (a, b))) z₁).sub
        (hlim_pt (Sum.inr (Sum.inr (a, b))) z₂)).abs
      exact le_of_tendsto ht (Eventually.of_forall fun m ↦ hv_hol2 (δ m) a b z₁ z₂)⟩
  have hvlim_zero : coordHess i₀ j₀ vlim 0 = 0 := by
    rw [hvlim_h2 i₀ j₀]
    have ht := hlim_pt (Sum.inr (Sum.inr (i₀, j₀))) 0
    have h0 : (fun m ↦ bundle (δ m) (Sum.inr (Sum.inr (i₀, j₀))) 0) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦ by simp [bundle, hv_d2]
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hvlim_nondeg : (1 : ℝ) / (2 * (d : ℝ) ^ 2) ≤ |coordHess i₀ j₀ vlim einf| := by
    rw [hvlim_h2 i₀ j₀]
    have hδ_in_ψ0 : ∀ m, ∃ r : ℕ, δ m = ψ0 r := fun m ↦ by
      obtain ⟨τ, _, heq⟩ := hdiag_sub 0 (m + 1) (Nat.zero_le _)
      exact ⟨τ m, by change (diagPack (m + 1)).1 m = _; rw [heq]; rfl⟩
    choose ρ hρ_eq using hδ_in_ψ0
    have hρ_mono : StrictMono ρ := fun a b hab ↦ by
      by_contra hnot; push Not at hnot
      have hle := hψ0_mono.monotone hnot
      rw [← hρ_eq a, ← hρ_eq b] at hle
      exact not_lt_of_ge hle (hδ_mono hab)
    have hρ_lim : Tendsto (fun m ↦ ek (δ m)) atTop (𝓝 einf) := by
      have := he_lim.comp hρ_mono.tendsto_atTop
      exact this.congr fun m ↦ by
        change ek (φ0 (φ1 (φ2 (ρ m)))) = ek (δ m)
        exact congrArg ek (hρ_eq m).symm
    have ht_val : Tendsto (fun m ↦ |coordHess i₀ j₀ (vseq (δ m)) (ek (δ m))|) atTop
        (𝓝 |g2 i₀ j₀ einf|) := by
      have hsub_lim : Tendsto (fun m ↦ |coordHess i₀ j₀ (vseq (δ m)) (ek (δ m)) -
          g2 i₀ j₀ einf|) atTop (𝓝 0) := by
        refine squeeze_zero
          (g := fun m ↦ ‖ek (δ m) - einf‖ ^ α +
            |coordHess i₀ j₀ (vseq (δ m)) einf - g2 i₀ j₀ einf|)
          (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) ?_
        · calc |coordHess i₀ j₀ (vseq (δ m)) (ek (δ m)) - g2 i₀ j₀ einf|
              ≤ |coordHess i₀ j₀ (vseq (δ m)) (ek (δ m)) - coordHess i₀ j₀ (vseq (δ m)) einf| +
                |coordHess i₀ j₀ (vseq (δ m)) einf - g2 i₀ j₀ einf| := abs_sub_le _ _ _
            _ ≤ ‖ek (δ m) - einf‖ ^ α +
                |coordHess i₀ j₀ (vseq (δ m)) einf - g2 i₀ j₀ einf| :=
                add_le_add (hv_hol2 (δ m) i₀ j₀ (ek (δ m)) einf) le_rfl
        · have h1 : Tendsto (fun m ↦ ‖ek (δ m) - einf‖ ^ α) atTop (𝓝 0) := by
            have := (tendsto_iff_norm_sub_tendsto_zero.mp hρ_lim).rpow_const
              (p := α) (Or.inr hα.le)
            simpa [Real.zero_rpow hα.ne'] using this
          have h2 : Tendsto (fun m ↦ |coordHess i₀ j₀ (vseq (δ m)) einf - g2 i₀ j₀ einf|)
              atTop (𝓝 0) := by
            have h := ((hlim_pt (Sum.inr (Sum.inr (i₀, j₀))) einf).sub
              (tendsto_const_nhds (x := g2 i₀ j₀ einf))).abs
            change Tendsto (fun m ↦ |coordHess i₀ j₀ (vseq (δ m)) einf - g2 i₀ j₀ einf|)
              atTop (𝓝 |g2 i₀ j₀ einf - g2 i₀ j₀ einf|) at h
            rwa [sub_self, abs_zero] at h
          simpa using h1.add h2
      rw [Metric.tendsto_atTop] at hsub_lim ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hsub_lim ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _)
        (by simpa [Real.dist_eq] using hN m hm)
    refine ge_of_tendsto ht_val (Eventually.of_forall fun m ↦ ?_)
    have hij := hφ0_ij (φ1 (φ2 (ρ m)))
    have h1 := hv_nondeg (δ m)
    have hi_eq : ik (δ m) = i₀ := by rw [hρ_eq m]; exact hij.1
    have hj_eq : jk (δ m) = j₀ := by rw [hρ_eq m]; exact hij.2
    rwa [hi_eq, hj_eq] at h1
  have hA_δ_lim : ∀ a b, Tendsto (fun m ↦ Aseq (δ m) a b) atTop (𝓝 (Ainf a b)) := fun a b ↦ by
    have hδ_in_ψ0 : ∀ m, ∃ r : ℕ, δ m = ψ0 r := fun m ↦ by
      obtain ⟨τ, _, heq⟩ := hdiag_sub 0 (m + 1) (Nat.zero_le _)
      exact ⟨τ m, by change (diagPack (m + 1)).1 m = _; rw [heq]; rfl⟩
    choose ρ hρ_eq using hδ_in_ψ0
    have hρ_mono : StrictMono ρ := fun p q hpq ↦ by
      by_contra hnot; push Not at hnot
      have hle := hψ0_mono.monotone hnot
      rw [← hρ_eq p, ← hρ_eq q] at hle
      exact not_lt_of_ge hle (hδ_mono hpq)
    have hmat := hA_lim.comp (hφ2_mono.comp hρ_mono).tendsto_atTop
    have hent := ((continuous_apply b).comp (continuous_apply a)).continuousAt.tendsto.comp hmat
    exact hent.congr fun m ↦ by
      change Aseq (φ0 (φ1 (φ2 (ρ m)))) a b = Aseq (δ m) a b
      exact congrFun (congrFun (congrArg (fun k ↦ Aseq k) (hρ_eq m).symm) a) b
  have hvlim_op_const : ∀ z, constEllipticOp Ainf vlim z = constEllipticOp Ainf vlim 0 := fun z ↦ by
    have hpt_op : ∀ p, Tendsto (fun m ↦ constEllipticOp (Aseq (δ m)) (vseq (δ m)) p)
        atTop (𝓝 (constEllipticOp Ainf vlim p)) := fun p ↦ by
      unfold constEllipticOp; simp_rw [hvlim_h2]
      exact tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
        (hA_δ_lim a b).mul (hlim_pt (Sum.inr (Sum.inr (a, b))) p)
    have hdiff := ((hpt_op z).sub (hpt_op 0)).abs
    have hle0 : |constEllipticOp Ainf vlim z - constEllipticOp Ainf vlim 0| ≤ 0 := by
      have ht0 : Tendsto (fun m : ℕ ↦ ‖z‖ ^ α / ((δ m : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ by simp [one_div]
        have h2 := (h1.comp hδ_mono.tendsto_atTop).const_mul (‖z‖ ^ α)
        simpa [div_eq_mul_inv] using h2
      exact le_of_tendsto_of_tendsto hdiff ht0 (Eventually.of_forall fun m ↦ by
        simpa using hv_op (δ m) z 0)
    have heq0 : |constEllipticOp Ainf vlim z - constEllipticOp Ainf vlim 0| = 0 :=
      le_antisymm hle0 (abs_nonneg _)
    linarith [abs_eq_zero.mp heq0]
  -- Subtract quadratic function to make `L_{Ainf} w = 0`, apply `const_coeff_liouville_c2alpha`!
  let i1 : Fin d := ⟨0, hd⟩
  have hA00_pos : 0 < Ainf i1 i1 := by
    let e0 : Fin d → ℝ := Pi.single i1 1
    have hq := (hAinf.2.2.2 e0).1
    have hnorm : ∑ p : Fin d, (e0 p) ^ 2 = 1 := by simp [e0, Pi.single_apply]
    have hval : ∑ p : Fin d, ∑ q : Fin d, Ainf p q * e0 p * e0 q = Ainf i1 i1 := by
      simp [e0, Pi.single_apply]
    rw [hnorm, mul_one, hval] at hq; linarith
  set c0 : ℝ := constEllipticOp Ainf vlim 0 / (2 * Ainf i1 i1)
  let wlim : E → ℝ := fun z ↦ vlim z - c0 * (z.ofLp i1) ^ 2
  have hwlim_c2 : ContDiff ℝ 2 wlim := by
    have hci : ContDiff ℝ 2 (fun z : E ↦ z.ofLp i1) := by
      have heq : (fun z : E ↦ z.ofLp i1) = fun z ↦ innerSL ℝ (stdBasis d i1) z :=
        funext fun z ↦ by rw [innerSL_apply_apply, real_inner_comm, inner_stdBasis]
      rw [heq]; exact (innerSL ℝ (stdBasis d i1)).contDiff
    exact hvlim_c2.sub (contDiff_const.mul (hci.pow 2))
  have hwlim_d2 : ∀ a b z, coordHess a b wlim z =
      coordHess a b vlim z - if a = i1 ∧ b = i1 then 2 * c0 else 0 := fun a b z ↦ by
    have hd1 : ∀ p, coordDeriv b wlim p =
        coordDeriv b vlim p - (if b = i1 then 2 * c0 * p.ofLp i1 else 0) := fun p ↦ by
      have hfd := (hvlim_c2.differentiable (by norm_num) p).hasFDerivAt.sub
        (((hcoord_fd i1 p).pow 2).const_mul c0)
      have hfd' : HasFDerivAt wlim _ p :=
        hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      change fderiv ℝ wlim p (stdBasis d b) = _
      rw [hfd'.fderiv]
      simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply, stdBasis]
      by_cases hb : b = i1
      · rw [hb]
        have h11 : inner ℝ (EuclideanSpace.single i1 (1 : ℝ) : E)
            (EuclideanSpace.single i1 (1 : ℝ) : E) = 1 := by
          change inner ℝ (stdBasis d i1) (stdBasis d i1) = 1
          rw [inner_stdBasis]; simp [stdBasis]
        simp only [↓reduceIte, h11, mul_one]
        change coordDeriv i1 vlim p - c0 * (2 * p.ofLp i1 ^ 1) =
          coordDeriv i1 vlim p - 2 * c0 * p.ofLp i1
        ring
      · have h0 : inner ℝ (stdBasis d b) (stdBasis d i1) = 0 := by
          rw [inner_stdBasis]; simp [stdBasis, Ne.symm hb]
        simp only [hb, ↓reduceIte, sub_zero]
        have h0' : inner ℝ (EuclideanSpace.single i1 (1 : ℝ) : E)
            (EuclideanSpace.single b (1 : ℝ) : E) = 0 := by
          rw [real_inner_comm]; exact h0
        rw [h0']; simp only [mul_zero, sub_zero]; rfl
    unfold coordHess; rw [show coordDeriv b wlim = _ from funext hd1]
    by_cases hb : b = i1
    · simp only [hb, ↓reduceIte]
      have hfd := ((contDiff_coordDeriv (m := 1) hvlim_c2 i1).differentiable (by norm_num) z
        ).hasFDerivAt.sub ((hcoord_fd i1 z).const_mul (2 * c0))
      have hfd' : HasFDerivAt (fun p ↦ coordDeriv i1 vlim p - 2 * c0 * p.ofLp i1) _ z :=
        hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      change fderiv ℝ _ z (stdBasis d a) = _
      rw [hfd'.fderiv]
      simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, stdBasis]
      by_cases ha : a = i1
      · rw [ha]
        have h1 : inner ℝ (stdBasis d i1) (stdBasis d i1) = 1 := by
          rw [inner_stdBasis]; simp [stdBasis]
        have h1' : inner ℝ (EuclideanSpace.single i1 (1 : ℝ) : E)
            (EuclideanSpace.single i1 (1 : ℝ) : E) = 1 := h1
        rw [h1']
        change coordHess i1 i1 vlim z - 2 * c0 * 1 = coordHess i1 i1 vlim z - 2 * c0
        ring
      · have h0 : inner ℝ (stdBasis d i1) (stdBasis d a) = 0 := by
          rw [inner_stdBasis]; simp [stdBasis, ha]
        simp only [ha]
        have h0' : inner ℝ (EuclideanSpace.single i1 (1 : ℝ) : E)
            (EuclideanSpace.single a (1 : ℝ) : E) = 0 := h0
        rw [h0']; simp only [false_and, ↓reduceIte, mul_zero, sub_zero]; rfl
    · simp only [hb, ↓reduceIte, and_false, sub_zero]
  have hwlim_op : ∀ z, constEllipticOp Ainf wlim z = 0 := fun z ↦ by
    unfold constEllipticOp; simp_rw [hwlim_d2, mul_sub, Finset.sum_sub_distrib]
    have hsub : ∑ a : Fin d, ∑ b : Fin d, Ainf a b * (if a = i1 ∧ b = i1 then 2 * c0 else 0) =
        constEllipticOp Ainf vlim 0 := by
      have heval : ∀ a b : Fin d, Ainf a b * (if a = i1 ∧ b = i1 then 2 * c0 else 0) =
          if a = i1 then (if b = i1 then Ainf i1 i1 * (2 * c0) else 0) else 0 := fun a b ↦ by
        by_cases ha : a = i1 <;> by_cases hb : b = i1 <;> simp [ha, hb]
      simp_rw [heval]; simp [c0]; field_simp [hA00_pos.ne']
    rw [hsub]; change constEllipticOp Ainf vlim z - constEllipticOp Ainf vlim 0 = 0
    rw [hvlim_op_const z, sub_self]
  have hwlim_H : ∀ a b, HasHolderBound α Set.univ (coordHess a b wlim) := fun a b ↦ by
    obtain ⟨M, hM, hbd⟩ := hvlim_H a b
    refine ⟨M, hM, fun z₁ _ z₂ _ ↦ ?_⟩
    rw [hwlim_d2 a b z₁, hwlim_d2 a b z₂, sub_sub_sub_cancel_right]
    exact hbd z₁ (mem_univ _) z₂ (mem_univ _)
  have hwlim_const := const_coeff_liouville_c2alpha hα hα1 hAinf hwlim_c2 hwlim_op hwlim_H
  have hcontra : coordHess i₀ j₀ vlim einf = coordHess i₀ j₀ vlim 0 := by
    have := hwlim_const i₀ j₀ einf 0
    rw [hwlim_d2 i₀ j₀ einf, hwlim_d2 i₀ j₀ 0] at this
    linarith
  rw [hcontra, hvlim_zero, abs_zero] at hvlim_nondeg
  have hpos : (0 : ℝ) < 1 / (2 * (d : ℝ) ^ 2) := by positivity
  linarith

end GlobalSchauder

section VariableCoeffSchauder

/-- Smooth radial cutoff `η(x) = smoothTransition((s² - ‖x - x₁‖²) / (s² - r²))`:
equals `1` on `closedBall x₁ r`, `0` outside `ball x₁ s`, and `0 ≤ η ≤ 1` everywhere. -/
def radialCutoff {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition ((s ^ 2 - ‖x - x₁‖ ^ 2) / (s ^ 2 - r ^ 2))

lemma radialCutoff_eq_one {d : ℕ} {x₁ x : EuclideanSpace ℝ (Fin d)} {r s : ℝ}
    (hrs : 0 ≤ r ∧ r < s) (hx : x ∈ closedBall x₁ r) :
    radialCutoff x₁ r s x = 1 := by
  unfold radialCutoff
  apply Real.smoothTransition.one_of_one_le
  have hd : ‖x - x₁‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hden : 0 < s ^ 2 - r ^ 2 := by nlinarith [hrs.1, hrs.2]
  rw [one_le_div hden]; nlinarith [norm_nonneg (x - x₁), hrs.1]

lemma radialCutoff_eq_zero {d : ℕ} {x₁ x : EuclideanSpace ℝ (Fin d)} {r s : ℝ}
    (hrs : 0 ≤ r ∧ r < s) (hx : s ≤ ‖x - x₁‖) :
    radialCutoff x₁ r s x = 0 := by
  unfold radialCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hden : 0 < s ^ 2 - r ^ 2 := by nlinarith [hrs.1, hrs.2]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - x₁), hrs.1, hrs.2]) hden.le

lemma radialCutoff_contDiff {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (r s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff x₁ r s) := by
  unfold radialCutoff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)

lemma radialCutoff_mem_Icc {d : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (r s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialCutoff x₁ r s x ∧ radialCutoff x₁ r s x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma radialCutoff_scale {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x₁ x : EuclideanSpace ℝ (Fin d)) :
    radialCutoff x₁ δ (2 * δ) x = radialCutoff 0 1 2 (δ⁻¹ • (x - x₁)) := by
  unfold radialCutoff
  congr 1
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le, mul_pow]
  field_simp [hδ.ne']

/-- Exact universal `C^{2,α}` derivative bounds for the scaled radial cutoff
`η(x) = radialCutoff x₁ δ (2 * δ) x`:
there exists `M = M(d, α) ≥ 1` independent of `x₁` and `δ > 0` such that
- `|η x| ≤ 1`, `[η]_{0,α; ℝ^d} ≤ M / δ^α`,
- `|D_i η x| ≤ M / δ`, `[D_i η]_{0,α; ℝ^d} ≤ M / δ^{1+α}`,
- `|D_i D_j η x| ≤ M / δ²`, `[D_i D_j η]_{0,α; ℝ^d} ≤ M / δ^{2+α}`. -/
lemma radialCutoff_deriv_bounds {d : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (x₁ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (_hδ : 0 < δ),
      let η := radialCutoff x₁ δ (2 * δ)
      (∀ x, |η x| ≤ 1) ∧
      HasHolderBound α Set.univ η ∧
      holderSemi α Set.univ η ≤ M / δ ^ α ∧
      (∀ i x, |coordDeriv i η x| ≤ M / δ) ∧
      (∀ i, HasHolderBound α Set.univ (coordDeriv i η)) ∧
      (∀ i, holderSemi α Set.univ (coordDeriv i η) ≤ M / δ ^ (1 + α)) ∧
      (∀ i j x, |coordHess i j η x| ≤ M / δ ^ 2) ∧
      (∀ i j, HasHolderBound α Set.univ (coordHess i j η)) ∧
      (∀ i j, holderSemi α Set.univ (coordHess i j η) ≤ M / δ ^ (2 + α)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ζ : E → ℝ := radialCutoff 0 1 2
  have hζ_c : ContDiff ℝ (⊤ : ℕ∞) ζ := radialCutoff_contDiff 0 1 2
  have hζ_zero : ∀ z : E, 2 ≤ ‖z‖ → ζ z = 0 := fun z hz ↦
    radialCutoff_eq_zero ⟨by norm_num, by norm_num⟩ (by simpa using hz)
  have hζ_d1_zero : ∀ i (z : E), 2 < ‖z‖ → coordDeriv i ζ z = 0 := fun i z hz ↦ by
    have hev : ζ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with p hp
      exact hζ_zero p hp.le
    change fderiv ℝ ζ z (stdBasis d i) = 0
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hζ_d2_zero : ∀ i j (z : E), 2 < ‖z‖ → coordHess i j ζ z = 0 := fun i j z hz ↦ by
    have hev : coordDeriv j ζ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with p hp
      exact hζ_d1_zero j p hp
    change fderiv ℝ (coordDeriv j ζ) z (stdBasis d i) = 0
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hK : IsCompact (closedBall (0 : E) 3) := isCompact_closedBall 0 3
  -- Uniform sup bounds on `D^m ζ` (`m = 0, 1, 2, 3`) over all of `E`
  have hb_f : ∀ f : E → ℝ, Continuous f → (∀ z, 2 < ‖z‖ → f z = 0) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z : E, |f z| ≤ B := fun f hf h0 ↦ by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ ≤ 3
    · have h1 : |f z| ≤ B := by
        simpa [Real.norm_eq_abs] using hB z (by simpa [mem_closedBall, dist_zero_right] using hz)
      exact h1.trans (le_max_left _ _)
    · rw [h0 z (by linarith), abs_zero]; exact le_max_right _ _
  have hB1 : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |coordDeriv i ζ z| ≤ B := fun i ↦
    hb_f _ (contDiff_coordDeriv (m := 3) (hζ_c.of_le (by simp)) i).continuous (hζ_d1_zero i)
  have hB2 : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |coordHess i j ζ z| ≤ B := fun i j ↦
    hb_f _ (contDiff_coordHess (m := 2) (hζ_c.of_le (by simp)) i j).continuous (hζ_d2_zero i j)
  have hB3 : ∀ k i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |coordDeriv k (coordHess i j ζ) z| ≤ B :=
    fun k i j ↦ hb_f _
      (contDiff_coordDeriv (m := 1)
        (contDiff_coordHess (m := 2) (hζ_c.of_le (by simp)) i j) k).continuous
      fun z hz ↦ by
        have hev : coordHess i j ζ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with p hp
          exact hζ_d2_zero i j p hp
        change fderiv ℝ (coordHess i j ζ) z (stdBasis d k) = 0
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
  choose B1 hB1_nn hB1_bd using hB1
  choose B2 hB2_nn hB2_bd using hB2
  choose B3 hB3_nn hB3_bd using hB3
  -- Global Lipschitz + sup bound implies global `α`-Hölder bound:
  -- `|f x - f y| ≤ (2 B)^{1-α} L^α ‖x - y‖^α ≤ (2 B + L) ‖x - y‖^α`!
  have hlip_to_hol : ∀ {f : E → ℝ} {B L : ℝ}, 0 ≤ B → 0 ≤ L →
      (∀ z, |f z| ≤ B) → (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
      ∀ x y, |f x - f y| ≤ (2 * B + L) * ‖x - y‖ ^ α := fun {f B L} hB hL hsup hlip x y ↦ by
    by_cases h1 : ‖x - y‖ ≤ 1
    · have hp : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
        by_cases h0 : ‖x - y‖ = 0
        · simp [h0, Real.zero_rpow hα.ne']
        · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hα1.le
      calc |f x - f y| ≤ L * ‖x - y‖ := hlip x y
        _ ≤ L * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hp hL
        _ ≤ (2 * B + L) * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    · push Not at h1
      have hp : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow h1.le hα.le
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ B + B := add_le_add (hsup x) (hsup y)
        _ = 2 * B * 1 := by ring
        _ ≤ (2 * B + L) * ‖x - y‖ ^ α :=
            mul_le_mul (by linarith) hp zero_le_one (by linarith)
  have hlip_of_coord : ∀ {f : E → ℝ} {G : ℝ}, ContDiff ℝ 1 f → 0 ≤ G →
      (∀ k z, |coordDeriv k f z| ≤ G) → ∀ x y, |f x - f y| ≤ (d : ℝ) * G * ‖x - y‖ :=
    fun {f G} hf hG hbd x y ↦ by
      have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (C := (d : ℝ) * G)
        (f := f) (s := Set.univ) (fun w _ ↦ hf.differentiable (by norm_num) w)
        (fun w _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
          have hrep : u = ∑ k : Fin d, u.ofLp k • stdBasis d k := by
            ext k; simp [stdBasis, Pi.single_apply]
          conv_lhs => rw [hrep, map_sum]
          calc ‖∑ k : Fin d, fderiv ℝ f w (u.ofLp k • stdBasis d k)‖
              ≤ ∑ k : Fin d, |u.ofLp k| * |coordDeriv k f w| := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]; rfl
            _ ≤ ∑ _k : Fin d, ‖u‖ * G := Finset.sum_le_sum fun k _ ↦
                mul_le_mul (abs_ofLp_le_norm u k) (hbd k w) (abs_nonneg _) (norm_nonneg u)
            _ = (d : ℝ) * G * ‖u‖ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring)
        convex_univ (mem_univ y) (mem_univ x)
      simpa [Real.norm_eq_abs] using hm
  set S1 : ℝ := ∑ i : Fin d, B1 i
  set S2 : ℝ := ∑ i : Fin d, ∑ j : Fin d, B2 i j
  set S3 : ℝ := ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, B3 k i j
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun i _ ↦ hB1_nn i
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB2_nn i j
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hB3_nn k i j
  set M : ℝ := max 1 (max (2 + (d : ℝ) * S1)
    (max (2 * S1 + (d : ℝ) * S2) (2 * S2 + (d : ℝ) * S3)))
  refine ⟨M, le_max_left _ _, fun x₁ δ hδ ↦ ?_⟩
  let η : E → ℝ := radialCutoff x₁ δ (2 * δ)
  have hη_eq : ∀ x, η x = ζ (δ⁻¹ • (x - x₁)) := radialCutoff_scale hδ x₁
  have hη_d1 : ∀ i x, coordDeriv i η x = δ⁻¹ * coordDeriv i ζ (δ⁻¹ • (x - x₁)) := fun i x ↦ by
    have hfd := ((hζ_c.differentiable (by simp) (δ⁻¹ • (x - x₁))).hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const x₁).const_smul δ⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall hη_eq)
    change fderiv ℝ η x (stdBasis d i) = _
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, map_smul]; rfl
  have hη_d2 : ∀ i j x, coordHess i j η x = δ⁻¹ ^ 2 * coordHess i j ζ (δ⁻¹ • (x - x₁)) :=
    fun i j x ↦ by
      unfold coordHess; rw [show coordDeriv j η = _ from funext (hη_d1 j)]
      have hfd : HasFDerivAt (fun w : E ↦ δ⁻¹ * coordDeriv j ζ (δ⁻¹ • (w - x₁))) _ x :=
        ((((contDiff_coordDeriv (m := 3) (hζ_c.of_le (by simp)) j).differentiable
          (by norm_num) (δ⁻¹ • (x - x₁))).hasFDerivAt.comp x
          (((hasFDerivAt_id x).sub_const x₁).const_smul δ⁻¹)).const_mul δ⁻¹
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      change fderiv ℝ (fun w : E ↦ δ⁻¹ * coordDeriv j ζ (δ⁻¹ • (w - x₁))) x (stdBasis d i) = _
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        smul_eq_mul, map_smul, sq, mul_assoc]; rfl
  have hdist_sc : ∀ x y : E, ‖δ⁻¹ • (x - x₁) - δ⁻¹ • (y - x₁)‖ ^ α = ‖x - y‖ ^ α / δ ^ α :=
    fun x y ↦ by
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hδ).le,
        Real.mul_rpow (inv_pos.mpr hδ).le (norm_nonneg _), Real.inv_rpow hδ.le,
        inv_mul_eq_div]
  have hB1_le : ∀ i, B1 i ≤ S1 := fun i ↦
    Finset.single_le_sum (fun p _ ↦ hB1_nn p) (Finset.mem_univ i)
  have hB2_le : ∀ i j, B2 i j ≤ S2 := fun i j ↦
    (Finset.single_le_sum (f := fun q ↦ B2 i q) (fun q _ ↦ hB2_nn i q) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun p ↦ ∑ q, B2 p q)
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hB2_nn p q) (Finset.mem_univ i))
  have hB3_le : ∀ k i j, B3 k i j ≤ S3 := fun k i j ↦
    (Finset.single_le_sum (f := fun q ↦ B3 k i q)
      (fun q _ ↦ hB3_nn k i q) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum (f := fun p ↦ ∑ q, B3 k p q)
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hB3_nn k p q) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun r ↦ ∑ p, ∑ q, B3 r p q)
      (fun r _ ↦ Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hB3_nn r p q)
      (Finset.mem_univ k)))
  have hM0 : 2 + (d : ℝ) * S1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM1 : 2 * S1 + (d : ℝ) * S2 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM2 : 2 * S2 + (d : ℝ) * S3 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hη_sup : ∀ x, |η x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (radialCutoff_mem_Icc x₁ δ (2 * δ) x).1]
    exact (radialCutoff_mem_Icc x₁ δ (2 * δ) x).2
  have hη_hol_pt : ∀ x y, |η x - η y| ≤ M / δ ^ α * ‖x - y‖ ^ α := fun x y ↦ by
    rw [hη_eq x, hη_eq y]
    have h1 := hlip_to_hol zero_le_one (mul_nonneg (Nat.cast_nonneg d) hS1_nn)
      (fun z ↦ by
        rw [abs_of_nonneg (radialCutoff_mem_Icc 0 1 2 z).1]
        exact (radialCutoff_mem_Icc 0 1 2 z).2)
      (hlip_of_coord (hζ_c.of_le (by simp)) hS1_nn fun k z ↦ (hB1_bd k z).trans (hB1_le k))
      (δ⁻¹ • (x - x₁)) (δ⁻¹ • (y - x₁))
    rw [hdist_sc x y] at h1
    refine h1.trans ?_
    rw [mul_one, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM0 (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg hδ.le _)
  have hη1_hol_pt : ∀ i x y, |coordDeriv i η x - coordDeriv i η y| ≤
      M / δ ^ (1 + α) * ‖x - y‖ ^ α := fun i x y ↦ by
    rw [hη_d1 i x, hη_d1 i y, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    have h1 := hlip_to_hol hS1_nn (mul_nonneg (Nat.cast_nonneg d) hS2_nn)
      (fun z ↦ (hB1_bd i z).trans (hB1_le i))
      (hlip_of_coord (contDiff_coordDeriv (m := 3) (hζ_c.of_le (by simp)) i |>.of_le (by norm_num))
        hS2_nn fun k z ↦ (hB2_bd k i z).trans (hB2_le k i))
      (δ⁻¹ • (x - x₁)) (δ⁻¹ • (y - x₁))
    rw [hdist_sc x y] at h1
    have hrp : δ * δ ^ α = δ ^ (1 + α) := by
      rw [Real.rpow_add hδ, Real.rpow_one]
    calc δ⁻¹ * |coordDeriv i ζ (δ⁻¹ • (x - x₁)) - coordDeriv i ζ (δ⁻¹ • (y - x₁))|
        ≤ δ⁻¹ * ((2 * S1 + (d : ℝ) * S2) * (‖x - y‖ ^ α / δ ^ α)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hδ).le
      _ = (2 * S1 + (d : ℝ) * S2) / δ ^ (1 + α) * ‖x - y‖ ^ α := by
          rw [← hrp]; field_simp [hδ.ne', (Real.rpow_pos_of_pos hδ α).ne']
      _ ≤ M / δ ^ (1 + α) * ‖x - y‖ ^ α := by
          gcongr
  have hη2_hol_pt : ∀ i j x y, |coordHess i j η x - coordHess i j η y| ≤
      M / δ ^ (2 + α) * ‖x - y‖ ^ α := fun i j x y ↦ by
    rw [hη_d2 i j x, hη_d2 i j y, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hδ))]
    have h1 := hlip_to_hol hS2_nn (mul_nonneg (Nat.cast_nonneg d) hS3_nn)
      (fun z ↦ (hB2_bd i j z).trans (hB2_le i j))
      (hlip_of_coord (contDiff_coordHess (m := 2) (hζ_c.of_le (by simp)) i j |>.of_le (by norm_num))
        hS3_nn fun k z ↦ (hB3_bd k i j z).trans (hB3_le k i j))
      (δ⁻¹ • (x - x₁)) (δ⁻¹ • (y - x₁))
    rw [hdist_sc x y] at h1
    have hrp : δ ^ 2 * δ ^ α = δ ^ (2 + α) := by
      rw [Real.rpow_add hδ, Real.rpow_two]
    calc δ⁻¹ ^ 2 * |coordHess i j ζ (δ⁻¹ • (x - x₁)) - coordHess i j ζ (δ⁻¹ • (y - x₁))|
        ≤ δ⁻¹ ^ 2 * ((2 * S2 + (d : ℝ) * S3) * (‖x - y‖ ^ α / δ ^ α)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (2 * S2 + (d : ℝ) * S3) / δ ^ (2 + α) * ‖x - y‖ ^ α := by
          rw [← hrp]; field_simp [hδ.ne', (Real.rpow_pos_of_pos hδ α).ne']
      _ ≤ M / δ ^ (2 + α) * ‖x - y‖ ^ α := by
          gcongr
  refine ⟨hη_sup, ⟨M / δ ^ α, by positivity, fun x _ y _ ↦ hη_hol_pt x y⟩,
    holderSemi_le_of_bound (by positivity) fun x _ y _ ↦ hη_hol_pt x y,
    fun i x ↦ ?_,
    fun i ↦ ⟨M / δ ^ (1 + α), by positivity, fun x _ y _ ↦ hη1_hol_pt i x y⟩,
    fun i ↦ holderSemi_le_of_bound (by positivity) fun x _ y _ ↦ hη1_hol_pt i x y,
    fun i j x ↦ ?_,
    fun i j ↦ ⟨M / δ ^ (2 + α), by positivity, fun x _ y _ ↦ hη2_hol_pt i j x y⟩,
    fun i j ↦ holderSemi_le_of_bound (by positivity) fun x _ y _ ↦ hη2_hol_pt i j x y⟩
  · rw [hη_d1 i x, abs_mul, abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul]
    calc δ⁻¹ * |coordDeriv i ζ (δ⁻¹ • (x - x₁))| ≤ δ⁻¹ * S1 :=
          mul_le_mul_of_nonneg_left ((hB1_bd i _).trans (hB1_le i)) (inv_pos.mpr hδ).le
      _ ≤ δ⁻¹ * M :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS1_nn, hS2_nn, hM1]) (inv_pos.mpr hδ).le
  · rw [hη_d2 i j x, abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hδ)), div_eq_inv_mul]
    calc δ⁻¹ ^ 2 * |coordHess i j ζ (δ⁻¹ • (x - x₁))| ≤ δ⁻¹ ^ 2 * S2 :=
          mul_le_mul_of_nonneg_left ((hB2_bd i j _).trans (hB2_le i j)) (sq_nonneg _)
      _ ≤ (δ ^ 2)⁻¹ * M := by
          rw [inv_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hS2_nn, hS3_nn, hM2]) (by positivity)

/-- **Support-localized Hölder product rule** using the intermediate value theorem:
if `h : ℝ^d → ℝ` is continuous, vanishes outside `ball x₁ ρ`, and has global `C^{0,α}` seminorm,
and `g` is bounded and `C^{0,α}` on `closedBall x₁ ρ` (`|g| ≤ Bg`, `[g]_{0,α} ≤ Hg`),
then globally on `ℝ^d`:
`[g · h]_{C^{0,α}(ℝ^d)} ≤ Bg * [h]_{C^{0,α}(ℝ^d)} + Hg * sup_{closedBall x₁ ρ} |h|`. -/
lemma holderSemi_mul_supp_closedBall_le {d : ℕ} {α ρ Bg Hg Bh : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hBg_nn : 0 ≤ Bg) (hHg_nn : 0 ≤ Hg) (hBh_nn : 0 ≤ Bh)
    {x₁ : EuclideanSpace ℝ (Fin d)} {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : Continuous h)
    (hh_zero : ∀ x, ρ < ‖x - x₁‖ → h x = 0)
    (hh_sup : ∀ x ∈ closedBall x₁ ρ, |h x| ≤ Bh)
    (hh_H : HasHolderBound α Set.univ h)
    (hg_sup : ∀ x ∈ closedBall x₁ ρ, |g x| ≤ Bg)
    (hg_hol : ∀ x ∈ closedBall x₁ ρ, ∀ y ∈ closedBall x₁ ρ, |g x - g y| ≤ Hg * ‖x - y‖ ^ α) :
    HasHolderBound α Set.univ (fun x ↦ g x * h x) ∧
    holderSemi α Set.univ (fun x ↦ g x * h x) ≤
      Bg * holderSemi α Set.univ h + Hg * Bh := by
  have hh_cl_zero : ∀ x, ρ ≤ ‖x - x₁‖ → h x = 0 := fun x hx ↦ by
    by_cases hgt : ρ < ‖x - x₁‖
    · exact hh_zero x hgt
    · have heq : ‖x - x₁‖ = ρ := le_antisymm (not_lt.mp hgt) hx
      have hseq : Tendsto (fun m : ℕ ↦ x₁ + (1 + ((m : ℝ) + 1)⁻¹) • (x - x₁)) atTop (𝓝 x) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          have hi : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div _
          have ha := (tendsto_const_nhds (x := (1 : ℝ))).add hi
          rwa [add_zero] at ha
        have hsm := (tendsto_const_nhds (x := x₁)).add (h1.smul (tendsto_const_nhds (x := x - x₁)))
        rwa [one_smul, add_sub_cancel] at hsm
      have ht := (hh_cont.tendsto x).comp hseq
      have h0s : (fun m : ℕ ↦ h (x₁ + (1 + ((m : ℝ) + 1)⁻¹) • (x - x₁))) = fun _ ↦ (0 : ℝ) :=
        funext fun m ↦ hh_zero _ (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), heq]
          nlinarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity])
      rw [show (h ∘ fun m : ℕ ↦ x₁ + (1 + ((m : ℝ) + 1)⁻¹) • (x - x₁)) = _ from h0s] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  have hpt : ∀ x y, |g x * h x - g y * h y| ≤
      (Bg * holderSemi α Set.univ h + Hg * Bh) * ‖x - y‖ ^ α := fun x y ↦ by
    have hbd_cross : ∀ u v, ‖u - x₁‖ < ρ → ρ ≤ ‖v - x₁‖ →
        |g u * h u - g v * h v| ≤ Bg * holderSemi α Set.univ h * ‖u - v‖ ^ α :=
      fun u v hu hv ↦ by
        rw [hh_cl_zero v hv, mul_zero, sub_zero, abs_mul]
        -- Intermediate value theorem finds `z` on `[u, v]` with `‖z - x₁‖ = ρ`
        have hcont_t : ContinuousOn (fun t : ℝ ↦ ‖u + t • (v - u) - x₁‖) (Set.Icc 0 1) :=
          ((continuous_const.add (continuous_id.smul continuous_const)).sub
            continuous_const).norm.continuousOn
        have hmem_iv : ρ ∈ Set.Icc ‖u + (0 : ℝ) • (v - u) - x₁‖ ‖u + (1 : ℝ) • (v - u) - x₁‖ :=
          ⟨by simpa using hu.le, by simpa using hv⟩
        obtain ⟨t₀, ht₀, htz⟩ := intermediate_value_Icc zero_le_one hcont_t hmem_iv
        let z := u + t₀ • (v - u)
        have hz_eq : h z = 0 := hh_cl_zero z (by simpa [z] using htz.ge)
        have hdist : ‖u - z‖ ≤ ‖u - v‖ := by
          have : u - z = (-t₀) • (v - u) := by dsimp [z]; rw [neg_smul]; abel
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht₀.1, norm_sub_rev]
          exact mul_le_of_le_one_left (norm_nonneg _) ht₀.2
        have hgu : |g u| ≤ Bg := hg_sup u (by simpa [mem_closedBall, dist_eq_norm] using hu.le)
        have hhu : |h u| ≤ holderSemi α Set.univ h * ‖u - v‖ ^ α := by
          rw [← sub_zero (h u), ← hz_eq]
          exact (abs_sub_le_holderSemi hα hh_H (mem_univ u) (mem_univ z)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le)
              (holderSemi_nonneg α _ _))
        calc |g u| * |h u| ≤ Bg * (holderSemi α Set.univ h * ‖u - v‖ ^ α) :=
              mul_le_mul hgu hhu (abs_nonneg _) hBg_nn
          _ = Bg * holderSemi α Set.univ h * ‖u - v‖ ^ α := by ring
    by_cases hx : ‖x - x₁‖ < ρ <;> by_cases hy : ‖y - x₁‖ < ρ
    · have hxm : x ∈ closedBall x₁ ρ := by simpa [mem_closedBall, dist_eq_norm] using hx.le
      have hym : y ∈ closedBall x₁ ρ := by simpa [mem_closedBall, dist_eq_norm] using hy.le
      have hrew : g x * h x - g y * h y = g x * (h x - h y) + (g x - g y) * h y := by ring
      rw [hrew, add_mul]
      calc |g x * (h x - h y) + (g x - g y) * h y|
          ≤ |g x| * |h x - h y| + |g x - g y| * |h y| := by
            simpa only [abs_mul] using abs_add_le (g x * (h x - h y)) ((g x - g y) * h y)
        _ ≤ Bg * (holderSemi α Set.univ h * ‖x - y‖ ^ α) +
              (Hg * ‖x - y‖ ^ α) * Bh := add_le_add
            (mul_le_mul (hg_sup x hxm) (abs_sub_le_holderSemi hα hh_H (mem_univ x) (mem_univ y))
              (abs_nonneg _) hBg_nn)
            (mul_le_mul (hg_hol x hxm y hym) (hh_sup y hym) (abs_nonneg _)
              (mul_nonneg hHg_nn (Real.rpow_nonneg (norm_nonneg _) _)))
        _ = Bg * holderSemi α Set.univ h * ‖x - y‖ ^ α + Hg * Bh * ‖x - y‖ ^ α := by ring
    · exact (hbd_cross x y hx (not_lt.mp hy)).trans
        (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hHg_nn hBh_nn])
          (Real.rpow_nonneg (norm_nonneg _) _))
    · rw [abs_sub_comm, norm_sub_rev]
      exact (hbd_cross y x hy (not_lt.mp hx)).trans
        (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hHg_nn hBh_nn])
          (Real.rpow_nonneg (norm_nonneg _) _))
    · rw [hh_cl_zero x (not_lt.mp hx), hh_cl_zero y (not_lt.mp hy)]
      simp only [mul_zero, sub_self, abs_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg hBg_nn (holderSemi_nonneg α _ _))
        (mul_nonneg hHg_nn hBh_nn)) (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨⟨_, add_nonneg (mul_nonneg hBg_nn (holderSemi_nonneg α _ _)) (mul_nonneg hHg_nn hBh_nn),
      fun x _ y _ ↦ hpt x y⟩,
    holderSemi_le_of_bound (add_nonneg (mul_nonneg hBg_nn (holderSemi_nonneg α _ _))
      (mul_nonneg hHg_nn hBh_nn)) fun x _ y _ ↦ hpt x y⟩

private lemma schauder_local_cutoff_alg {d : ℕ} (hd : 0 < d)
    {α K R C₀ Mζ δ U F M₁ M₂ G₀ G₁ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hR : 0 < R)
    (hC₀_pos : 0 < C₀) (hMζ_ge1 : 1 ≤ Mζ) (hMζ_pos : 0 < Mζ)
    (hδ_pos : 0 < δ) (hδ_le_R : δ ≤ R)
    (hU_nn : 0 ≤ U) (hF_nn : 0 ≤ F) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hG₀_nn : 0 ≤ G₀) (hG₁_nn : 0 ≤ G₁) :
    let C₁ : ℝ := 2 * C₀ * (1 + Mζ) * (1 + R) ^ 2
    let C₂ : ℝ := 24 * C₀ * (d : ℝ) ^ 2 * (K + 1) * Mζ * (1 + R) ^ 4
    let Qrhs : ℝ := (C₁ * F / δ ^ α) +
      C₂ * (U / δ ^ (2 + α) + G₀ / δ ^ 2 + M₁ / δ ^ (1 + α) + G₁ / δ + M₂ / δ ^ α)
    F * (Mζ / δ ^ α) + F +
      (d : ℝ) ^ 2 * K * (M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U) +
      (d : ℝ) ^ 2 * (K * (2 * (Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ)) +
        (Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2))) +
        K * (2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U)) +
      (d : ℝ) * (K * (Mζ / δ ^ α * M₁ + G₁) + K * M₁) +
      (K * (Mζ / δ ^ α * U + G₀) + K * U) ≤
    (3 / 4 : ℝ) / C₀ * Qrhs := by
  intro C₁ C₂ Qrhs
  have hδ_pow : ∀ {p q : ℝ}, p ≤ q → 1 / δ ^ p ≤ (1 + R) ^ (q - p) / δ ^ q :=
    fun {p q} hpq ↦ by
      have : δ ^ (q - p) ≤ (1 + R) ^ (q - p) :=
        Real.rpow_le_rpow hδ_pos.le (by linarith only [hδ_le_R, hR]) (by linarith only [hpq])
      calc 1 / δ ^ p = δ ^ (q - p) / δ ^ q := by
            rw [div_eq_div_iff (Real.rpow_pos_of_pos hδ_pos p).ne'
              (Real.rpow_pos_of_pos hδ_pos q).ne', one_mul, ← Real.rpow_add hδ_pos]
            congr 1; ring
        _ ≤ (1 + R) ^ (q - p) / δ ^ q := by gcongr
  have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [this]
  have h1_le_d2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [this]
  have hR_le : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 → (1 + R) ^ p ≤ (1 + R) ^ 2 := fun {p} _ hp2 ↦ by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR] : (1 : ℝ) ≤ 1 + R) hp2
  -- Bound every lower power of `δ` by the top power using `δ ≤ R`
  have h1_le_dα : 1 ≤ (1 + R) / δ ^ α := by
    have := hδ_pow (p := 0) (q := α) hα.le
    have hR1 : (1 + R) ^ α ≤ 1 + R := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le
    rw [Real.rpow_zero, div_one, sub_zero] at this
    exact this.trans (div_le_div_of_nonneg_right hR1 (Real.rpow_nonneg hδ_pos.le _))
  have hF_term : F * (Mζ / δ ^ α) + F ≤ (1 + Mζ) * (1 + R) ^ 2 * (F / δ ^ α) := by
    have h1 : F ≤ (1 + R) / δ ^ α * F := by
      simpa using mul_le_mul_of_nonneg_right h1_le_dα hF_nn
    have h2 : F * (Mζ / δ ^ α) = Mζ * (F / δ ^ α) := by ring
    have h3 : 1 + R ≤ (1 + R) ^ 2 := by nlinarith only [hR]
    have h4 : Mζ ≤ Mζ * (1 + R) ^ 2 :=
      le_mul_of_one_le_right hMζ_pos.le (by nlinarith only [hR])
    have hF_d_nn : 0 ≤ F / δ ^ α := div_nonneg hF_nn (Real.rpow_nonneg hδ_pos.le α)
    calc F * (Mζ / δ ^ α) + F
        ≤ Mζ * (F / δ ^ α) + (1 + R) * (F / δ ^ α) := by
          have : (1 + R) / δ ^ α * F = (1 + R) * (F / δ ^ α) := by ring
          linarith only [h1, h2, this]
      _ ≤ Mζ * (1 + R) ^ 2 * (F / δ ^ α) + (1 + R) ^ 2 * (F / δ ^ α) :=
          add_le_add (mul_le_mul_of_nonneg_right h4 hF_d_nn)
            (mul_le_mul_of_nonneg_right h3 hF_d_nn)
      _ = (1 + Mζ) * (1 + R) ^ 2 * (F / δ ^ α) := by ring
  have hM2_le : M₂ ≤ (1 + R) ^ 2 * (M₂ / δ ^ α) := by
    have h1 := mul_le_mul_of_nonneg_right h1_le_dα hM₂_nn
    have h3 : 1 + R ≤ (1 + R) ^ 2 := by nlinarith only [hR]
    have hM2_d_nn : 0 ≤ M₂ / δ ^ α := div_nonneg hM₂_nn (Real.rpow_nonneg hδ_pos.le α)
    calc M₂ ≤ (1 + R) / δ ^ α * M₂ := by linarith only [h1]
      _ = (1 + R) * (M₂ / δ ^ α) := by ring
      _ ≤ (1 + R) ^ 2 * (M₂ / δ ^ α) := mul_le_mul_of_nonneg_right h3 hM2_d_nn
  have hM1_d1 : M₁ / δ ≤ (1 + R) * (M₁ / δ ^ (1 + α)) := by
    have h := hδ_pow (p := 1) (q := 1 + α) (by linarith)
    rw [Real.rpow_one, show (1 + α) - 1 = α by ring] at h
    have hR1 : (1 + R) ^ α ≤ 1 + R := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le
    calc M₁ / δ = M₁ * (1 / δ) := by ring
      _ ≤ M₁ * ((1 + R) ^ α / δ ^ (1 + α)) := mul_le_mul_of_nonneg_left h hM₁_nn
      _ ≤ M₁ * ((1 + R) / δ ^ (1 + α)) := by gcongr
      _ = (1 + R) * (M₁ / δ ^ (1 + α)) := by ring
  have hM1_dα : M₁ / δ ^ α ≤ (1 + R) * (M₁ / δ ^ (1 + α)) := by
    have h := hδ_pow (p := α) (q := 1 + α) (by linarith)
    rw [show (1 + α) - α = 1 by ring, Real.rpow_one] at h
    calc M₁ / δ ^ α = M₁ * (1 / δ ^ α) := by ring
      _ ≤ M₁ * ((1 + R) / δ ^ (1 + α)) := mul_le_mul_of_nonneg_left h hM₁_nn
      _ = (1 + R) * (M₁ / δ ^ (1 + α)) := by ring
  have hM1_0 : M₁ ≤ (1 + R) ^ 2 * (M₁ / δ ^ (1 + α)) := by
    have h := hδ_pow (p := 0) (q := 1 + α) (by linarith)
    rw [Real.rpow_zero, div_one, sub_zero] at h
    have hR1 : (1 + R) ^ (1 + α) ≤ (1 + R) ^ 2 :=
      hR_le (by linarith only [hα]) (by linarith only [hα1])
    calc M₁ = M₁ * 1 := by ring
      _ ≤ M₁ * ((1 + R) ^ (1 + α) / δ ^ (1 + α)) := mul_le_mul_of_nonneg_left h hM₁_nn
      _ ≤ M₁ * ((1 + R) ^ 2 / δ ^ (1 + α)) := by gcongr
      _ = (1 + R) ^ 2 * (M₁ / δ ^ (1 + α)) := by ring
  have hG1_0 : G₁ ≤ (1 + R) * (G₁ / δ) := by
    have h := hδ_pow (p := 0) (q := 1) zero_le_one
    rw [Real.rpow_zero, div_one, sub_zero, Real.rpow_one, Real.rpow_one] at h
    calc G₁ = G₁ * 1 := by ring
      _ ≤ G₁ * ((1 + R) / δ) := mul_le_mul_of_nonneg_left h hG₁_nn
      _ = (1 + R) * (G₁ / δ) := by ring
  have hU_d2 : U / δ ^ 2 ≤ (1 + R) * (U / δ ^ (2 + α)) := by
    have h := hδ_pow (p := 2) (q := 2 + α) (by linarith only [hα])
    rw [Real.rpow_two, show (2 + α) - 2 = α by ring] at h
    have hR1 : (1 + R) ^ α ≤ 1 + R := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hR]) hα1.le
    calc U / δ ^ 2 = U * (1 / δ ^ 2) := by ring
      _ ≤ U * ((1 + R) ^ α / δ ^ (2 + α)) := mul_le_mul_of_nonneg_left h hU_nn
      _ ≤ U * ((1 + R) / δ ^ (2 + α)) := by gcongr
      _ = (1 + R) * (U / δ ^ (2 + α)) := by ring
  have hU_dα : U / δ ^ α ≤ (1 + R) ^ 2 * (U / δ ^ (2 + α)) := by
    have h := hδ_pow (p := α) (q := 2 + α) (by linarith only [hα])
    rw [show (2 + α) - α = 2 by ring, Real.rpow_two] at h
    calc U / δ ^ α = U * (1 / δ ^ α) := by ring
      _ ≤ U * ((1 + R) ^ 2 / δ ^ (2 + α)) := mul_le_mul_of_nonneg_left h hU_nn
      _ = (1 + R) ^ 2 * (U / δ ^ (2 + α)) := by ring
  have hU_0 : U ≤ (1 + R) ^ 3 * (U / δ ^ (2 + α)) := by
    have h := hδ_pow (p := 0) (q := 2 + α) (by linarith only [hα])
    rw [Real.rpow_zero, div_one, sub_zero] at h
    have hR1 : (1 + R) ^ (2 + α) ≤ (1 + R) ^ 3 := by
      calc (1 + R) ^ (2 + α) ≤ (1 + R) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hR]) (by linarith only [hα1])
        _ = (1 + R) ^ 3 := by norm_cast
    calc U = U * 1 := by ring
      _ ≤ U * ((1 + R) ^ (2 + α) / δ ^ (2 + α)) := mul_le_mul_of_nonneg_left h hU_nn
      _ ≤ U * ((1 + R) ^ 3 / δ ^ (2 + α)) := by gcongr
      _ = (1 + R) ^ 3 * (U / δ ^ (2 + α)) := by ring
  -- Power bounds on `1 + R`
  have hR1_ge1 : (1 : ℝ) ≤ 1 + R := by linarith only [hR]
  have hR2_le : (1 + R) ^ 2 ≤ (1 + R) ^ 4 := pow_le_pow_right₀ hR1_ge1 (by norm_num)
  have hR3_le : (1 + R) ^ 3 ≤ (1 + R) ^ 4 := pow_le_pow_right₀ hR1_ge1 (by norm_num)
  have hR1_le4 : (1 + R) ≤ (1 + R) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hR1_ge1 (by norm_num : 1 ≤ 4)
  have h1_le_R4 : 1 ≤ (1 + R) ^ 4 := one_le_pow₀ hR1_ge1
  have hMζ_d2_U : (Mζ / δ ^ 2) * U = Mζ * (U / δ ^ 2) := by ring
  have hMζ_d2α_U : (Mζ / δ ^ (2 + α)) * U = Mζ * (U / δ ^ (2 + α)) := by ring
  have hMζ_d1_M1 : (Mζ / δ) * M₁ = Mζ * (M₁ / δ) := by ring
  have hMζ_d1α_M1 : (Mζ / δ ^ (1 + α)) * M₁ = Mζ * (M₁ / δ ^ (1 + α)) := by ring
  have hMζ_dα_M1 : (Mζ / δ ^ α) * M₁ = Mζ * (M₁ / δ ^ α) := by ring
  have hMζ_dα_U : (Mζ / δ ^ α) * U = Mζ * (U / δ ^ α) := by ring
  have hG0_d2 : G₀ * (Mζ / δ ^ 2) = Mζ * (G₀ / δ ^ 2) := by ring
  have hG1_d1 : G₁ * (Mζ / δ) = Mζ * (G₁ / δ) := by ring
  have hbound_inner :
      F * (Mζ / δ ^ α) + F +
        (d : ℝ) ^ 2 * K * (M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U) +
        (d : ℝ) ^ 2 * (K * (2 * (Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ)) +
          (Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2))) +
          K * (2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U)) +
        (d : ℝ) * (K * (Mζ / δ ^ α * M₁ + G₁) + K * M₁) +
        (K * (Mζ / δ ^ α * U + G₀) + K * U) ≤
      (3 / 4 : ℝ) / C₀ * Qrhs := by
    have hQ_rw : (3 / 4 : ℝ) / C₀ * Qrhs =
        (3 / 2 : ℝ) * (1 + Mζ) * (1 + R) ^ 2 * (F / δ ^ α) +
        (18 : ℝ) * (d : ℝ) ^ 2 * (K + 1) * Mζ * (1 + R) ^ 4 *
          (U / δ ^ (2 + α) + G₀ / δ ^ 2 + M₁ / δ ^ (1 + α) + G₁ / δ + M₂ / δ ^ α) := by
      dsimp only [Qrhs, C₁, C₂]; field_simp [hC₀_pos.ne']; ring
    rw [hQ_rw]
    have hd2K : (d : ℝ) ^ 2 * K * Mζ ≤ (d : ℝ) ^ 2 * (K + 1) * Mζ := by
      have : (d : ℝ) ^ 2 * K ≤ (d : ℝ) ^ 2 * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only []) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right this hMζ_pos.le
    have hG0_d0 : G₀ ≤ (1 + R) ^ 2 * (G₀ / δ ^ 2) := by
      have h := hδ_pow (p := 0) (q := 2) (by norm_num)
      rw [Real.rpow_zero, div_one, sub_zero, Real.rpow_two, Real.rpow_two] at h
      calc G₀ = G₀ * 1 := by ring
        _ ≤ G₀ * ((1 + R) ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left h hG₀_nn
        _ = (1 + R) ^ 2 * (G₀ / δ ^ 2) := by ring
    have hM1_s1 : 0 ≤ M₁ / δ ^ (1 + α) := by positivity
    have hG1_s1 : 0 ≤ G₁ / δ := by positivity
    have hG0_s1 : 0 ≤ G₀ / δ ^ 2 := by positivity
    have hU_s1 : 0 ≤ U / δ ^ (2 + α) := by positivity
    have hM2_s1 : 0 ≤ M₂ / δ ^ α := by positivity
    have hF_s1 : 0 ≤ F / δ ^ α := by positivity
    set S := (d : ℝ) ^ 2 * (K + 1) * Mζ * (1 + R) ^ 4
    have hS_nn : 0 ≤ S := by positivity
    have hd2KM_R : ∀ {p : ℝ}, 0 ≤ p → p ≤ (1 + R) ^ 4 → (d : ℝ) ^ 2 * K * Mζ * p ≤ S :=
      fun hp0 hp ↦ mul_le_mul hd2K hp hp0 (by positivity)
    have hK_le_d2K : K ≤ (d : ℝ) ^ 2 * K := le_mul_of_one_le_left hK h1_le_d2
    have hdK_le_d2K : (d : ℝ) * K ≤ (d : ℝ) ^ 2 * K :=
      mul_le_mul_of_nonneg_right hd_le_d2 hK
    have hKMζ_le : K * Mζ ≤ (d : ℝ) ^ 2 * K * Mζ :=
      mul_le_mul_of_nonneg_right hK_le_d2K hMζ_pos.le
    have hK_le_d2KMζ : K ≤ (d : ℝ) ^ 2 * K * Mζ :=
      hK_le_d2K.trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hK) hMζ_ge1)
    have hdKMζ_le : (d : ℝ) * K * Mζ ≤ (d : ℝ) ^ 2 * K * Mζ :=
      mul_le_mul_of_nonneg_right hdK_le_d2K hMζ_pos.le
    have hdK_le_d2KMζ : (d : ℝ) * K ≤ (d : ℝ) ^ 2 * K * Mζ :=
      hdK_le_d2K.trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hK) hMζ_ge1)
    have hd2K_le_rhs : (d : ℝ) ^ 2 * K ≤ (d : ℝ) ^ 2 * (K + 1) * Mζ :=
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hK) hMζ_ge1).trans hd2K
    have htF : F * (Mζ / δ ^ α) + F ≤ (3 / 2 : ℝ) * (1 + Mζ) * (1 + R) ^ 2 * (F / δ ^ α) :=
      hF_term.trans (by
        have hpos : 0 ≤ (1 + Mζ) * (1 + R) ^ 2 * (F / δ ^ α) :=
          mul_nonneg (mul_nonneg (by linarith only [hMζ_pos]) (sq_nonneg _)) hF_s1
        linarith only [hpos])
    have hU_term1 : (d : ℝ) ^ 2 * K * ((Mζ / δ ^ 2) * U) ≤ S * (U / δ ^ (2 + α)) := by
      rw [hMζ_d2_U]
      calc (d : ℝ) ^ 2 * K * (Mζ * (U / δ ^ 2))
          = (d : ℝ) ^ 2 * K * Mζ * (U / δ ^ 2) := by ring
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) * (U / δ ^ (2 + α))) :=
            mul_le_mul_of_nonneg_left hU_d2 (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R)) * (U / δ ^ (2 + α)) := by ring
        _ ≤ S * (U / δ ^ (2 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by linarith) hR1_le4) hU_s1
    have hU_term2 : (d : ℝ) ^ 2 * K * (Mζ / δ ^ (2 + α) * U) ≤ S * (U / δ ^ (2 + α)) := by
      rw [hMζ_d2α_U]
      calc (d : ℝ) ^ 2 * K * (Mζ * (U / δ ^ (2 + α)))
          = ((d : ℝ) ^ 2 * K * Mζ * 1) * (U / δ ^ (2 + α)) := by ring
        _ ≤ S * (U / δ ^ (2 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R zero_le_one h1_le_R4) hU_s1
    have hU_term3 : K * (Mζ / δ ^ α * U) ≤ S * (U / δ ^ (2 + α)) := by
      rw [hMζ_dα_U]
      calc K * (Mζ * (U / δ ^ α))
          ≤ (d : ℝ) ^ 2 * K * Mζ * (U / δ ^ α) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hKMζ_le
              (div_nonneg hU_nn (Real.rpow_nonneg hδ_pos.le α))
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) ^ 2 * (U / δ ^ (2 + α))) :=
            mul_le_mul_of_nonneg_left hU_dα (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R) ^ 2) * (U / δ ^ (2 + α)) := by ring
        _ ≤ S * (U / δ ^ (2 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by positivity) hR2_le) hU_s1
    have hU_term4 : K * U ≤ S * (U / δ ^ (2 + α)) := by
      calc K * U ≤ (d : ℝ) ^ 2 * K * Mζ * U := mul_le_mul_of_nonneg_right hK_le_d2KMζ hU_nn
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) ^ 3 * (U / δ ^ (2 + α))) :=
            mul_le_mul_of_nonneg_left hU_0 (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R) ^ 3) * (U / δ ^ (2 + α)) := by ring
        _ ≤ S * (U / δ ^ (2 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by positivity) hR3_le) hU_s1
    have hM1_term1 : (d : ℝ) ^ 2 * K * ((Mζ / δ) * M₁) ≤ S * (M₁ / δ ^ (1 + α)) := by
      rw [hMζ_d1_M1]
      calc (d : ℝ) ^ 2 * K * (Mζ * (M₁ / δ))
          = (d : ℝ) ^ 2 * K * Mζ * (M₁ / δ) := by ring
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) * (M₁ / δ ^ (1 + α))) :=
            mul_le_mul_of_nonneg_left hM1_d1 (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R)) * (M₁ / δ ^ (1 + α)) := by ring
        _ ≤ S * (M₁ / δ ^ (1 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by linarith) hR1_le4) hM1_s1
    have hM1_term2 : (d : ℝ) ^ 2 * K * (Mζ / δ ^ (1 + α) * M₁) ≤ S * (M₁ / δ ^ (1 + α)) := by
      rw [hMζ_d1α_M1]
      calc (d : ℝ) ^ 2 * K * (Mζ * (M₁ / δ ^ (1 + α)))
          = ((d : ℝ) ^ 2 * K * Mζ * 1) * (M₁ / δ ^ (1 + α)) := by ring
        _ ≤ S * (M₁ / δ ^ (1 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R zero_le_one h1_le_R4) hM1_s1
    have hM1_term3 : (d : ℝ) * K * (Mζ / δ ^ α * M₁) ≤ S * (M₁ / δ ^ (1 + α)) := by
      rw [hMζ_dα_M1]
      calc (d : ℝ) * K * (Mζ * (M₁ / δ ^ α))
          ≤ (d : ℝ) ^ 2 * K * Mζ * (M₁ / δ ^ α) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hdKMζ_le
              (div_nonneg hM₁_nn (Real.rpow_nonneg hδ_pos.le α))
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) * (M₁ / δ ^ (1 + α))) :=
            mul_le_mul_of_nonneg_left hM1_dα (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R)) * (M₁ / δ ^ (1 + α)) := by ring
        _ ≤ S * (M₁ / δ ^ (1 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by linarith) hR1_le4) hM1_s1
    have hM1_term4 : (d : ℝ) * K * M₁ ≤ S * (M₁ / δ ^ (1 + α)) := by
      calc (d : ℝ) * K * M₁ ≤ (d : ℝ) ^ 2 * K * Mζ * M₁ :=
            mul_le_mul_of_nonneg_right hdK_le_d2KMζ hM₁_nn
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) ^ 2 * (M₁ / δ ^ (1 + α))) :=
            mul_le_mul_of_nonneg_left hM1_0 (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R) ^ 2) * (M₁ / δ ^ (1 + α)) := by ring
        _ ≤ S * (M₁ / δ ^ (1 + α)) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by positivity) hR2_le) hM1_s1
    have hG1_term1 : (d : ℝ) ^ 2 * K * (G₁ * (Mζ / δ)) ≤ S * (G₁ / δ) := by
      rw [hG1_d1]
      calc (d : ℝ) ^ 2 * K * (Mζ * (G₁ / δ))
          = ((d : ℝ) ^ 2 * K * Mζ * 1) * (G₁ / δ) := by ring
        _ ≤ S * (G₁ / δ) :=
            mul_le_mul_of_nonneg_right (hd2KM_R zero_le_one h1_le_R4) hG1_s1
    have hG1_term2 : (d : ℝ) * K * G₁ ≤ S * (G₁ / δ) := by
      calc (d : ℝ) * K * G₁ ≤ (d : ℝ) ^ 2 * K * Mζ * G₁ :=
            mul_le_mul_of_nonneg_right hdK_le_d2KMζ hG₁_nn
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) * (G₁ / δ)) :=
            mul_le_mul_of_nonneg_left hG1_0 (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R)) * (G₁ / δ) := by ring
        _ ≤ S * (G₁ / δ) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by linarith) hR1_le4) hG1_s1
    have hG0_term1 : (d : ℝ) ^ 2 * K * (G₀ * (Mζ / δ ^ 2)) ≤ S * (G₀ / δ ^ 2) := by
      rw [hG0_d2]
      calc (d : ℝ) ^ 2 * K * (Mζ * (G₀ / δ ^ 2))
          = ((d : ℝ) ^ 2 * K * Mζ * 1) * (G₀ / δ ^ 2) := by ring
        _ ≤ S * (G₀ / δ ^ 2) :=
            mul_le_mul_of_nonneg_right (hd2KM_R zero_le_one h1_le_R4) hG0_s1
    have hG0_term2 : K * G₀ ≤ S * (G₀ / δ ^ 2) := by
      calc K * G₀ ≤ (d : ℝ) ^ 2 * K * Mζ * G₀ := mul_le_mul_of_nonneg_right hK_le_d2KMζ hG₀_nn
        _ ≤ (d : ℝ) ^ 2 * K * Mζ * ((1 + R) ^ 2 * (G₀ / δ ^ 2)) :=
            mul_le_mul_of_nonneg_left hG0_d0 (by positivity)
        _ = ((d : ℝ) ^ 2 * K * Mζ * (1 + R) ^ 2) * (G₀ / δ ^ 2) := by ring
        _ ≤ S * (G₀ / δ ^ 2) :=
            mul_le_mul_of_nonneg_right (hd2KM_R (by positivity) hR2_le) hG0_s1
    have hM2_term1 : (d : ℝ) ^ 2 * K * M₂ ≤ S * (M₂ / δ ^ α) := by
      calc (d : ℝ) ^ 2 * K * M₂
          ≤ (d : ℝ) ^ 2 * K * ((1 + R) ^ 2 * (M₂ / δ ^ α)) :=
            mul_le_mul_of_nonneg_left hM2_le (by positivity)
        _ = ((d : ℝ) ^ 2 * K * (1 + R) ^ 2) * (M₂ / δ ^ α) := by ring
        _ ≤ S * (M₂ / δ ^ α) := mul_le_mul_of_nonneg_right (by
            exact mul_le_mul hd2K_le_rhs hR2_le (by positivity) (by positivity)) hM2_s1
    have hU_nn' := mul_nonneg hS_nn hU_s1
    have hG0_nn' := mul_nonneg hS_nn hG0_s1
    have hM1_nn' := mul_nonneg hS_nn hM1_s1
    have hG1_nn' := mul_nonneg hS_nn hG1_s1
    have hM2_nn' := mul_nonneg hS_nn hM2_s1
    have hG0_t2 := hG0_term2
    have hM2_t1 := hM2_term1
    linarith only [htF, hU_term1, hU_term2, hU_term3, hU_term4,
      hM1_term1, hM1_term2, hM1_term3, hM1_term4,
      hG1_term1, hG1_term2, hG0_term1, hG0_t2, hM2_t1,
      hU_nn', hG0_nn', hM1_nn', hG1_nn', hM2_nn']
  exact hbound_inner

private lemma schauder_local_cutoff_bound {d : ℕ} (hd : 0 < d)
    {α lam Lam K R C₀ Mζ ρ₀ δ U F M₁ M₂ G₀ G₁ φs m s : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hR : 0 < R)
    (hC₀_pos : 0 < C₀) (hMζ_ge1 : 1 ≤ Mζ) (hMζ_pos : 0 < Mζ)
    (hρ₀_pos : 0 < ρ₀) (hδ_pos : 0 < δ) (hδ_le_ρ₀ : δ ≤ ρ₀) (hδ_le_R : δ ≤ R)
    (hU_nn : 0 ≤ U) (hF_nn : 0 ≤ F) (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hG₀_nn : 0 ≤ G₀) (hG₁_nn : 0 ≤ G₁) (hφs_nn : 0 ≤ φs)
    (hρ₀_small : C₀ * (d : ℝ) ^ 2 * K * (2 * ρ₀) ^ α ≤ 1 / 4)
    (hglobal : ∀ A : Matrix (Fin d) (Fin d) ℝ, IsUniformEllipticMat lam Lam A →
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 v →
      (∀ i j, HasHolderBound α Set.univ (coordHess i j v)) →
      hessHolderSemi α Set.univ v ≤ C₀ * holderSemi α Set.univ (constEllipticOp A v))
    (hcutoff : ∀ (x₁ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (_hδ : 0 < δ),
      let η := radialCutoff x₁ δ (2 * δ)
      (∀ x, |η x| ≤ 1) ∧
      HasHolderBound α Set.univ η ∧
      holderSemi α Set.univ η ≤ Mζ / δ ^ α ∧
      (∀ i x, |coordDeriv i η x| ≤ Mζ / δ) ∧
      (∀ i, HasHolderBound α Set.univ (coordDeriv i η)) ∧
      (∀ i, holderSemi α Set.univ (coordDeriv i η) ≤ Mζ / δ ^ (1 + α)) ∧
      (∀ i j x, |coordHess i j η x| ≤ Mζ / δ ^ 2) ∧
      (∀ i j, HasHolderBound α Set.univ (coordHess i j η)) ∧
      (∀ i j, holderSemi α Set.univ (coordHess i j η) ≤ Mζ / δ ^ (2 + α)))
    {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {c u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u)
    (hu_H : ∀ i j, HasHolderBound α (closedBall x₀ R) (coordHess i j u))
    (ha_ell : ∀ x ∈ closedBall x₀ R, IsUniformEllipticMat lam Lam (fun i j ↦ a i j x))
    (ha_sup : ∀ i j x, x ∈ closedBall x₀ R → |a i j x| ≤ K)
    (ha_h : ∀ i j x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |a i j x - a i j y| ≤ K * ‖x - y‖ ^ α)
    (hb_sup : ∀ i x, x ∈ closedBall x₀ R → |b i x| ≤ K)
    (hb_h : ∀ i x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |b i x - b i y| ≤ K * ‖x - y‖ ^ α)
    (hc_sup : ∀ x, x ∈ closedBall x₀ R → |c x| ≤ K)
    (hc_h : ∀ x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |c x - c y| ≤ K * ‖x - y‖ ^ α)
    (hLu_sup : ∀ x ∈ closedBall x₀ R, |varEllipticOp a b c u x| ≤ F)
    (hLu_h : ∀ x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |varEllipticOp a b c u x - varEllipticOp a b c u y| ≤ F * ‖x - y‖ ^ α)
    (hU_bd : ∀ y ∈ closedBall x₀ R, |u y| ≤ U)
    (hD1_m : ∀ j x, x ∈ closedBall x₀ m → |coordDeriv j u x| ≤ M₁)
    (hD2_m : ∀ i j x, x ∈ closedBall x₀ m → |coordHess i j u x| ≤ M₂)
    (hD1_hol_m : ∀ j x y, x ∈ closedBall x₀ m → y ∈ closedBall x₀ m →
      |coordDeriv j u x - coordDeriv j u y| ≤ G₁ * ‖x - y‖ ^ α)
    (hu_hol_m : ∀ x y, x ∈ closedBall x₀ m → y ∈ closedBall x₀ m →
      |u x - u y| ≤ G₀ * ‖x - y‖ ^ α)
    (hφs_eq : hessHolderSemi α (closedBall x₀ s) u = φs)
    (hsub_mR : closedBall x₀ m ⊆ closedBall x₀ R)
    (hsub_sR : closedBall x₀ s ⊆ closedBall x₀ R)
    (hsub_ms : closedBall x₀ m ⊆ closedBall x₀ s)
    (hx₁_R : x₁ ∈ closedBall x₀ R)
    (hball_sub_in : closedBall x₁ (2 * δ) ⊆ closedBall x₀ m) :
    let C₁ : ℝ := 2 * C₀ * (1 + Mζ) * (1 + R) ^ 2
    let C₂ : ℝ := 24 * C₀ * (d : ℝ) ^ 2 * (K + 1) * Mζ * (1 + R) ^ 4
    let Qrhs : ℝ := (C₁ * F / δ ^ α) +
      C₂ * (U / δ ^ (2 + α) + G₀ / δ ^ 2 + M₁ / δ ^ (1 + α) + G₁ / δ + M₂ / δ ^ α)
    hessHolderSemi α Set.univ (fun z ↦ radialCutoff x₁ δ (2 * δ) z * u z) ≤ Qrhs ∧
    ∀ i j, HasHolderBound α Set.univ
      (coordHess i j (fun z ↦ radialCutoff x₁ δ (2 * δ) z * u z)) := by
  intro C₁ C₂ Qrhs
  let E := EuclideanSpace ℝ (Fin d)
  have hφs_def : ∀ i j, holderSemi α (closedBall x₀ s) (coordHess i j u) ≤ φs := fun i j ↦ by
    rw [← hφs_eq]; unfold hessHolderSemi
    exact (Finset.single_le_sum (f := fun q ↦ holderSemi α (closedBall x₀ s) (coordHess i q u))
      (fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ q, holderSemi α (closedBall x₀ s) (coordHess p q u))
        (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ i))
  let η := radialCutoff x₁ δ (2 * δ)
  let w : E → ℝ := fun z ↦ η z * u z
  obtain ⟨hη_sup, hη_H, hη_h, hη1_sup, hη1_H, hη1_h, hη2_sup, hη2_H, hη2_h⟩ :=
    hcutoff x₁ hδ_pos
  have hη_c : ContDiff ℝ (⊤ : ℕ∞) η := radialCutoff_contDiff x₁ δ (2 * δ)
  have hw_c2 : ContDiff ℝ 2 w :=
    (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).mul hu
  have hball_sub : closedBall x₁ (2 * δ) ⊆ closedBall x₀ m := hball_sub_in
  have hη_zero : ∀ z, 2 * δ < ‖z - x₁‖ → η z = 0 := fun z hz ↦
    radialCutoff_eq_zero ⟨hδ_pos.le, by linarith⟩ hz.le
  have hη1_zero : ∀ i z, 2 * δ < ‖z - x₁‖ → coordDeriv i η z = 0 := fun i z hz ↦ by
    have hev : η =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).mem_nhds hz] with p hp
      exact hη_zero p hp
    change fderiv ℝ η z (stdBasis d i) = 0
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hη2_zero : ∀ i j z, 2 * δ < ‖z - x₁‖ → coordHess i j η z = 0 := fun i j z hz ↦ by
    have hev : coordDeriv j η =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).mem_nhds hz] with p hp
      exact hη1_zero j p hp
    change fderiv ℝ (coordDeriv j η) z (stdBasis d i) = 0
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  -- Exact product rule for `D_j w` and `D_i D_j w`
  have hw_d1 : ∀ j z, coordDeriv j w z =
      η z * coordDeriv j u z + coordDeriv j η z * u z := fun j z ↦ by
    have hfd : HasFDerivAt w _ z :=
      ((hη_c.differentiable (by simp) z).hasFDerivAt.mul
        (hu.differentiable (by norm_num) z).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ w z (stdBasis d j) = _
    rw [hfd.fderiv]; simp [coordDeriv]; ring
  have hw_d2 : ∀ i j z, coordHess i j w z =
      η z * coordHess i j u z + coordDeriv i η z * coordDeriv j u z +
      coordDeriv j η z * coordDeriv i u z + coordHess i j η z * u z := fun i j z ↦ by
    unfold coordHess; rw [show coordDeriv j w = _ from funext (hw_d1 j)]
    have h1 := ((hη_c.differentiable (by simp) z).hasFDerivAt.mul
      ((contDiff_coordDeriv (m := 1) hu j).differentiable (by norm_num) z).hasFDerivAt)
    have h2 := ((contDiff_coordDeriv (m := 2)
      (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) j).differentiable
      (by norm_num) z).hasFDerivAt.mul (hu.differentiable (by norm_num) z).hasFDerivAt
    have hfd : HasFDerivAt (fun x ↦ η x * coordDeriv j u x + coordDeriv j η x * u x) _ z :=
      (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ _ z (stdBasis d i) = _
    rw [hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordDeriv]
    ring
  have hw_d2_zero : ∀ i j z, 2 * δ < ‖z - x₁‖ → coordHess i j w z = 0 := fun i j z hz ↦ by
    rw [hw_d2, hη_zero z hz, hη1_zero i z hz, hη1_zero j z hz, hη2_zero i j z hz]; ring
  have hw_d2_sup : ∀ i j z, z ∈ closedBall x₁ (2 * δ) →
      |coordHess i j w z| ≤ M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U := fun i j z hz ↦ by
    have hm : z ∈ closedBall x₀ m := hball_sub hz
    rw [hw_d2]
    calc |η z * coordHess i j u z + coordDeriv i η z * coordDeriv j u z +
          coordDeriv j η z * coordDeriv i u z + coordHess i j η z * u z|
        ≤ |η z| * |coordHess i j u z| + |coordDeriv i η z| * |coordDeriv j u z| +
          |coordDeriv j η z| * |coordDeriv i u z| + |coordHess i j η z| * |u z| := by
            have h1 := abs_add_le (η z * coordHess i j u z +
              coordDeriv i η z * coordDeriv j u z + coordDeriv j η z * coordDeriv i u z)
              (coordHess i j η z * u z)
            have h2 := abs_add_le (η z * coordHess i j u z +
              coordDeriv i η z * coordDeriv j u z) (coordDeriv j η z * coordDeriv i u z)
            have h3 := abs_add_le (η z * coordHess i j u z)
              (coordDeriv i η z * coordDeriv j u z)
            simp only [abs_mul] at h1 h2 h3
            linarith
      _ ≤ 1 * M₂ + (Mζ / δ) * M₁ + (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul (hη_sup z) (hD2_m i j z hm) (abs_nonneg _) zero_le_one
          · exact mul_le_mul (hη1_sup i z) (hD1_m j z hm) (abs_nonneg _) (by positivity)
          · exact mul_le_mul (hη1_sup j z) (hD1_m i z hm) (abs_nonneg _) (by positivity)
          · exact mul_le_mul (hη2_sup i j z) (hU_bd z (hsub_mR hm)) (abs_nonneg _) (by positivity)
      _ = M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U := by ring
  -- Helper: product of `f` (bounded on `B_{2δ}(x₁)`) and `g` (`u` or `D u` or `D² u`)
  have hηu_H : HasHolderBound α Set.univ w ∧
      holderSemi α Set.univ w ≤ Mζ / δ ^ α * U + G₀ := by
    obtain ⟨⟨Mw, hMw, hwb⟩, hsemi⟩ :=
      holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hU_nn hG₀_nn zero_le_one
      hη_c.continuous hη_zero (fun z _ ↦ hη_sup z) hη_H
      (fun z hz ↦ hU_bd z (hsub_mR (hball_sub hz)))
      (fun z hz p hp ↦ hu_hol_m z p (hball_sub hz) (hball_sub hp))
    refine ⟨⟨Mw, hMw, fun x _ y _ ↦ by
      simpa [w, mul_comm] using hwb x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : w = fun z ↦ u z * η z := funext fun z ↦ mul_comm _ _
    have h1 : holderSemi α Set.univ w ≤ U * holderSemi α Set.univ η + G₀ * 1 := by
      rw [heq]; exact hsemi
    calc holderSemi α Set.univ w ≤ U * holderSemi α Set.univ η + G₀ := by linarith
      _ ≤ U * (Mζ / δ ^ α) + G₀ := by gcongr
      _ = Mζ / δ ^ α * U + G₀ := by ring
  have hη1u_H : ∀ i, HasHolderBound α Set.univ (fun z ↦ coordDeriv i η z * u z) ∧
      holderSemi α Set.univ (fun z ↦ coordDeriv i η z * u z) ≤
        Mζ / δ ^ (1 + α) * U + G₀ * (Mζ / δ) := fun i ↦ by
    obtain ⟨⟨Mw, hMw, hwb⟩, hsemi⟩ :=
      holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hU_nn
        hG₀_nn (div_nonneg hMζ_pos.le hδ_pos.le)
      (contDiff_coordDeriv (m := 2)
        (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) i).continuous (hη1_zero i)
      (fun z _ ↦ hη1_sup i z) (hη1_H i)
      (fun z hz ↦ hU_bd z (hsub_mR (hball_sub hz)))
      (fun z hz p hp ↦ hu_hol_m z p (hball_sub hz) (hball_sub hp))
    refine ⟨⟨Mw, hMw, fun x _ y _ ↦ by
      simpa [mul_comm] using hwb x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : (fun z ↦ coordDeriv i η z * u z) = fun z ↦ u z * coordDeriv i η z :=
      funext fun z ↦ mul_comm _ _
    rw [heq]
    exact hsemi.trans (by linarith [mul_le_mul_of_nonneg_left (hη1_h i) hU_nn])
  have hη2u_H : ∀ i j, HasHolderBound α Set.univ (fun z ↦ coordHess i j η z * u z) ∧
      holderSemi α Set.univ (fun z ↦ coordHess i j η z * u z) ≤
        Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2) := fun i j ↦ by
    obtain ⟨⟨Mw, hMw, hwb⟩, hsemi⟩ :=
      holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hU_nn
        hG₀_nn (div_nonneg hMζ_pos.le (sq_nonneg δ))
      (contDiff_coordHess (m := 1)
        (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) i j).continuous
        (hη2_zero i j)
      (fun z _ ↦ hη2_sup i j z) (hη2_H i j)
      (fun z hz ↦ hU_bd z (hsub_mR (hball_sub hz)))
      (fun z hz p hp ↦ hu_hol_m z p (hball_sub hz) (hball_sub hp))
    refine ⟨⟨Mw, hMw, fun x _ y _ ↦ by
      simpa [mul_comm] using hwb x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : (fun z ↦ coordHess i j η z * u z) = fun z ↦ u z * coordHess i j η z :=
      funext fun z ↦ mul_comm _ _
    rw [heq]
    exact hsemi.trans (by linarith [mul_le_mul_of_nonneg_left (hη2_h i j) hU_nn])
  have hηd1_H : ∀ j, HasHolderBound α Set.univ (fun z ↦ η z * coordDeriv j u z) ∧
      holderSemi α Set.univ (fun z ↦ η z * coordDeriv j u z) ≤
        Mζ / δ ^ α * M₁ + G₁ := fun j ↦ by
    obtain ⟨⟨Mw, hMw, hwb⟩, hsemi⟩ :=
      holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hM₁_nn hG₁_nn zero_le_one
      hη_c.continuous hη_zero (fun z _ ↦ hη_sup z) hη_H
      (fun z hz ↦ hD1_m j z (hball_sub hz))
      (fun z hz p hp ↦ hD1_hol_m j z p (hball_sub hz) (hball_sub hp))
    refine ⟨⟨Mw, hMw, fun x _ y _ ↦ by
      simpa [mul_comm] using hwb x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : (fun z ↦ η z * coordDeriv j u z) = fun z ↦ coordDeriv j u z * η z :=
      funext fun z ↦ mul_comm _ _
    rw [heq]
    exact hsemi.trans (by linarith [mul_le_mul_of_nonneg_left hη_h hM₁_nn])
  have hη1d1_H : ∀ i j, HasHolderBound α Set.univ (fun z ↦ coordDeriv i η z * coordDeriv j u z) ∧
      holderSemi α Set.univ (fun z ↦ coordDeriv i η z * coordDeriv j u z) ≤
        Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ) := fun i j ↦ by
    obtain ⟨⟨Mw, hMw, hwb⟩, hsemi⟩ :=
      holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hM₁_nn
        hG₁_nn (div_nonneg hMζ_pos.le hδ_pos.le)
      (contDiff_coordDeriv (m := 2)
        (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) i).continuous (hη1_zero i)
      (fun z _ ↦ hη1_sup i z) (hη1_H i)
      (fun z hz ↦ hD1_m j z (hball_sub hz))
      (fun z hz p hp ↦ hD1_hol_m j z p (hball_sub hz) (hball_sub hp))
    refine ⟨⟨Mw, hMw, fun x _ y _ ↦ by
      simpa [mul_comm] using hwb x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : (fun z ↦ coordDeriv i η z * coordDeriv j u z) =
        fun z ↦ coordDeriv j u z * coordDeriv i η z := funext fun z ↦ mul_comm _ _
    rw [heq]
    exact hsemi.trans (by linarith [mul_le_mul_of_nonneg_left (hη1_h i) hM₁_nn])
  have hηd2_H : ∀ i j, HasHolderBound α Set.univ (fun z ↦ η z * coordHess i j u z) :=
    fun i j ↦ (holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hM₂_nn hφs_nn
      zero_le_one
      hη_c.continuous hη_zero (fun z _ ↦ hη_sup z) hη_H
      (fun z hz ↦ hD2_m i j z (hball_sub hz))
      (fun z hz p hp ↦
        (abs_sub_le_holderSemi hα
          ⟨_, (hu_H i j).choose_spec.1, fun q hq t ht ↦
            (hu_H i j).choose_spec.2 q (hsub_sR hq) t (hsub_sR ht)⟩
          (hsub_ms (hball_sub hz))
          (hsub_ms (hball_sub hp))).trans
        (mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (f := fun q ↦ holderSemi α (closedBall x₀ s) (coordHess i q u))
            (fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ j)).trans
          ((Finset.single_le_sum
              (f := fun p ↦ ∑ q, holderSemi α (closedBall x₀ s) (coordHess p q u))
              (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ holderSemi_nonneg α _ _)
              (Finset.mem_univ i)).trans_eq hφs_eq))
          (Real.rpow_nonneg (norm_nonneg _) _)))).1 |> fun ⟨M, hM, hb⟩ ↦
      ⟨M, hM, fun x _ y _ ↦ by simpa [mul_comm] using hb x (mem_univ _) y (mem_univ _)⟩
  have hw_H : ∀ i j, HasHolderBound α Set.univ (coordHess i j w) := fun i j ↦ by
    have heq : coordHess i j w = fun z ↦
        ((η z * coordHess i j u z + coordDeriv i η z * coordDeriv j u z) +
         coordDeriv j η z * coordDeriv i u z) + coordHess i j η z * u z := funext (hw_d2 i j)
    rw [heq]
    exact hasHolderBound_add (hasHolderBound_add (hasHolderBound_add
      (hηd2_H i j) (hη1d1_H i j).1) (hη1d1_H j i).1) (hη2u_H i j).1
  -- Apply `schauder_const_coeff_global` to `w` with frozen matrix `A₁ = a(x₁)`!
  let A₁ : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ a i j x₁
  have hA₁_ell : IsUniformEllipticMat lam Lam A₁ :=
    ha_ell x₁ (hx₁_R)
  have hgl := hglobal A₁ hA₁_ell w hw_c2 hw_H
  -- Decompose `L_{A₁} w = (η * L u) + ∑ (a_{ij}(x₁) - a_{ij}) D_i D_j w +
  --   ∑ a_{ij} (D_i η D_j u + D_j η D_i u + D_i D_j η u) - ∑ b_i (η D_i u) - c (η u)`!
  let t0 : E → ℝ := fun z ↦ η z * varEllipticOp a b c u z
  let t1 : Fin d → Fin d → E → ℝ := fun i j z ↦ (a i j x₁ - a i j z) * coordHess i j w z
  let t2 : Fin d → Fin d → E → ℝ := fun i j z ↦
    a i j z * (coordDeriv i η z * coordDeriv j u z +
      coordDeriv j η z * coordDeriv i u z + coordHess i j η z * u z)
  let t3 : Fin d → E → ℝ := fun i z ↦ -(b i z * (η z * coordDeriv i u z))
  let t4 : E → ℝ := fun z ↦ -(c z * w z)
  have hdecomp : constEllipticOp A₁ w = fun z ↦
      t0 z + (∑ i : Fin d, ∑ j : Fin d, t1 i j z) +
      (∑ i : Fin d, ∑ j : Fin d, t2 i j z) +
      (∑ i : Fin d, t3 i z) + t4 z := funext fun z ↦ by
    unfold constEllipticOp
    dsimp only [A₁, t0, t1, t2, t3, t4]
    unfold varEllipticOp
    have hsub1 : (∑ i : Fin d, ∑ j : Fin d, (a i j x₁ - a i j z) * coordHess i j w z) =
        (∑ i : Fin d, ∑ j : Fin d, a i j x₁ * coordHess i j w z) -
        (∑ i : Fin d, ∑ j : Fin d, a i j z * coordHess i j w z) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hsplit : (∑ i : Fin d, ∑ j : Fin d, a i j z * coordHess i j w z) =
        (∑ i : Fin d, ∑ j : Fin d, η z * (a i j z * coordHess i j u z)) +
        (∑ i : Fin d, ∑ j : Fin d, a i j z *
          (coordDeriv i η z * coordDeriv j u z +
            coordDeriv j η z * coordDeriv i u z + coordHess i j η z * u z)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw_d2 i j z]; ring
    rw [hsub1, hsplit]
    have hmul0 : η z * ((∑ i : Fin d, ∑ j : Fin d, a i j z * coordHess i j u z) +
        (∑ i : Fin d, b i z * coordDeriv i u z) + c z * u z) =
        (∑ i : Fin d, ∑ j : Fin d, η z * (a i j z * coordHess i j u z)) +
        (∑ i : Fin d, b i z * (η z * coordDeriv i u z)) + c z * (η z * u z) := by
      simp_rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (by ring)
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul0]
    simp_rw [Finset.sum_neg_distrib]
    dsimp only [w]
    ring
  have ht0_bd := holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hF_nn hF_nn
    zero_le_one
    hη_c.continuous hη_zero (fun z _ ↦ hη_sup z) hη_H
    (fun z hz ↦ hLu_sup z (hsub_mR (hball_sub hz)))
    (fun z hz p hp ↦ hLu_h z p (hsub_mR (hball_sub hz)) (hsub_mR (hball_sub hp)))
  have ht1_bd : ∀ i j, HasHolderBound α Set.univ (t1 i j) ∧
      holderSemi α Set.univ (t1 i j) ≤
        K * (2 * δ) ^ α * holderSemi α Set.univ (coordHess i j w) +
        K * (M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U) := fun i j ↦
    holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos)
      (mul_nonneg hK (Real.rpow_nonneg (by linarith) _)) hK
      (by positivity)
      (contDiff_coordHess (m := 0) (by simpa using hw_c2) i j).continuous
      (hw_d2_zero i j) (hw_d2_sup i j) (hw_H i j)
      (fun z hz ↦ (ha_h i j x₁ z (hx₁_R)
        (hsub_mR (hball_sub hz))).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _)
            (by rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hz) hα.le) hK))
      (fun z hz p hp ↦ by
        rw [show (a i j x₁ - a i j z) - (a i j x₁ - a i j p) = a i j p - a i j z by ring,
          abs_sub_comm]
        exact ha_h i j z p (hsub_mR (hball_sub hz)) (hsub_mR (hball_sub hp)))
  have ht2_bd : ∀ i j, HasHolderBound α Set.univ (t2 i j) ∧
      holderSemi α Set.univ (t2 i j) ≤
        K * (2 * (Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ)) +
             (Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2))) +
        K * (2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U) := fun i j ↦ by
    let g : E → ℝ := fun z ↦
      coordDeriv i η z * coordDeriv j u z +
      coordDeriv j η z * coordDeriv i u z + coordHess i j η z * u z
    have hg_H : HasHolderBound α Set.univ g :=
      hasHolderBound_add (hasHolderBound_add (hη1d1_H i j).1 (hη1d1_H j i).1) (hη2u_H i j).1
    have hg_semi : holderSemi α Set.univ g ≤
        2 * (Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ)) +
        (Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2)) := by
      have h1 := holderSemi_add_le hα
        (hasHolderBound_add (hη1d1_H i j).1 (hη1d1_H j i).1) (hη2u_H i j).1
      have h2 := holderSemi_add_le hα (hη1d1_H i j).1 (hη1d1_H j i).1
      linarith [(hη1d1_H i j).2, (hη1d1_H j i).2, (hη2u_H i j).2]
    have hg_sup : ∀ z ∈ closedBall x₁ (2 * δ),
        |g z| ≤ 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U := fun z hz ↦ by
      have hm := hball_sub hz
      calc |g z| ≤ |coordDeriv i η z| * |coordDeriv j u z| +
            |coordDeriv j η z| * |coordDeriv i u z| + |coordHess i j η z| * |u z| := by
              dsimp only [g]
              have h1 := abs_add_le
                (coordDeriv i η z * coordDeriv j u z + coordDeriv j η z * coordDeriv i u z)
                (coordHess i j η z * u z)
              have h2 := abs_add_le
                (coordDeriv i η z * coordDeriv j u z) (coordDeriv j η z * coordDeriv i u z)
              calc |coordDeriv i η z * coordDeriv j u z + coordDeriv j η z * coordDeriv i u z +
                      coordHess i j η z * u z|
                  ≤ |coordDeriv i η z * coordDeriv j u z + coordDeriv j η z * coordDeriv i u z| +
                      |coordHess i j η z * u z| := h1
                _ ≤ (|coordDeriv i η z * coordDeriv j u z| +
                      |coordDeriv j η z * coordDeriv i u z|) + |coordHess i j η z * u z| :=
                    add_le_add h2 le_rfl
                _ = |coordDeriv i η z| * |coordDeriv j u z| +
                      |coordDeriv j η z| * |coordDeriv i u z| + |coordHess i j η z| * |u z| := by
                    simp only [abs_mul]
        _ ≤ (Mζ / δ) * M₁ + (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U :=
            add_le_add (add_le_add
              (mul_le_mul (hη1_sup i z) (hD1_m j z hm) (abs_nonneg _) (by positivity))
              (mul_le_mul (hη1_sup j z) (hD1_m i z hm) (abs_nonneg _) (by positivity)))
              (mul_le_mul (hη2_sup i j z) (hU_bd z (hsub_mR hm)) (abs_nonneg _) (by positivity))
        _ = 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U := by ring
    have hg_c : Continuous g :=
      (((contDiff_coordDeriv (m := 2)
          (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) i).continuous.mul
        (contDiff_coordDeriv (m := 1) hu j).continuous).add
       ((contDiff_coordDeriv (m := 2)
          (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) j).continuous.mul
        (contDiff_coordDeriv (m := 1) hu i).continuous)).add
      ((contDiff_coordHess (m := 1)
        (hη_c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3 : ℕ∞))))) i j).continuous.mul
        hu.continuous)
    have hres := holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hK hK
      (by positivity : 0 ≤ 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U)
      hg_c (fun z hz ↦ by dsimp [g]; rw [hη1_zero i z hz, hη1_zero j z hz, hη2_zero i j z hz]; ring)
      hg_sup hg_H (fun z hz ↦ ha_sup i j z (hsub_mR (hball_sub hz)))
      (fun z hz p hp ↦ ha_h i j z p (hsub_mR (hball_sub hz)) (hsub_mR (hball_sub hp)))
    exact ⟨hres.1, hres.2.trans (add_le_add (mul_le_mul_of_nonneg_left hg_semi hK) le_rfl)⟩
  have ht3_bd : ∀ i, HasHolderBound α Set.univ (t3 i) ∧
      holderSemi α Set.univ (t3 i) ≤ K * (Mζ / δ ^ α * M₁ + G₁) + K * M₁ := fun i ↦ by
    have hres := holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hK hK hM₁_nn
      (hη_c.continuous.mul (contDiff_coordDeriv (m := 1) hu i).continuous)
      (fun z hz ↦ by change η z * coordDeriv i u z = 0; rw [hη_zero z hz, zero_mul])
      (fun z hz ↦ by
        change |η z * coordDeriv i u z| ≤ M₁
        rw [abs_mul]; exact (mul_le_mul (hη_sup z) (hD1_m i z (hball_sub hz))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (hηd1_H i).1 (fun z hz ↦ hb_sup i z (hsub_mR (hball_sub hz)))
      (fun z hz p hp ↦ hb_h i z p (hsub_mR (hball_sub hz)) (hsub_mR (hball_sub hp)))
    refine ⟨⟨_, hres.1.choose_spec.1, fun x _ y _ ↦ by
      dsimp [t3]; rw [show -(b i x * (η x * coordDeriv i u x)) -
        -(b i y * (η y * coordDeriv i u y)) =
        -(b i x * (η x * coordDeriv i u x) - b i y * (η y * coordDeriv i u y)) by ring,
        abs_neg]
      exact hres.1.choose_spec.2 x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : holderSemi α Set.univ (t3 i) ≤
        holderSemi α Set.univ (fun z ↦ b i z * (η z * coordDeriv i u z)) :=
      holderSemi_le_of_bound (holderSemi_nonneg α _ _) fun x _ y _ ↦ by
        dsimp [t3]; rw [show -(b i x * (η x * coordDeriv i u x)) -
          -(b i y * (η y * coordDeriv i u y)) =
          -(b i x * (η x * coordDeriv i u x) - b i y * (η y * coordDeriv i u y)) by ring,
          abs_neg]
        exact abs_sub_le_holderSemi hα hres.1 (mem_univ x) (mem_univ y)
    exact heq.trans (hres.2.trans (add_le_add (mul_le_mul_of_nonneg_left (hηd1_H i).2 hK) le_rfl))
  have ht4_bd : HasHolderBound α Set.univ t4 ∧
      holderSemi α Set.univ t4 ≤ K * (Mζ / δ ^ α * U + G₀) + K * U := by
    have hres := holderSemi_mul_supp_closedBall_le hα (mul_pos two_pos hδ_pos) hK hK hU_nn
      (hη_c.continuous.mul hu.continuous)
      (fun z hz ↦ by dsimp [w]; rw [hη_zero z hz, zero_mul])
      (fun z hz ↦ by
        dsimp [w]; rw [abs_mul]; exact (mul_le_mul (hη_sup z)
          (hU_bd z (hsub_mR (hball_sub hz))) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      hηu_H.1 (fun z hz ↦ hc_sup z (hsub_mR (hball_sub hz)))
      (fun z hz p hp ↦ hc_h z p (hsub_mR (hball_sub hz)) (hsub_mR (hball_sub hp)))
    refine ⟨⟨_, hres.1.choose_spec.1, fun x _ y _ ↦ by
      dsimp [t4]; rw [show -(c x * w x) - -(c y * w y) = -(c x * w x - c y * w y) by ring, abs_neg]
      exact hres.1.choose_spec.2 x (mem_univ _) y (mem_univ _)⟩, ?_⟩
    have heq : holderSemi α Set.univ t4 ≤ holderSemi α Set.univ (fun z ↦ c z * w z) :=
      holderSemi_le_of_bound (holderSemi_nonneg α _ _) fun x _ y _ ↦ by
        dsimp [t4]
        rw [show -(c x * w x) - -(c y * w y) = -(c x * w x - c y * w y) by ring, abs_neg]
        exact abs_sub_le_holderSemi hα hres.1 (mem_univ x) (mem_univ y)
    exact heq.trans (hres.2.trans (add_le_add (mul_le_mul_of_nonneg_left hηu_H.2 hK) le_rfl))
  -- Sum all 5 terms and absorb `C₀ * d² * K * (2 δ)^α * [D² w] ≤ (1 / 4) * [D² w]`!
  have ht0_H : HasHolderBound α Set.univ t0 := by
    obtain ⟨M, hM, hb⟩ := ht0_bd.1
    exact ⟨M, hM, fun x _ y _ ↦ by simpa [t0, mul_comm] using hb x (mem_univ _) y (mem_univ _)⟩
  have ht0_semi : holderSemi α Set.univ t0 ≤ F * (Mζ / δ ^ α) + F := by
    have heq : t0 = fun z ↦ varEllipticOp a b c u z * η z := funext fun z ↦ mul_comm _ _
    rw [heq]; exact ht0_bd.2.trans (by
      have := mul_le_mul_of_nonneg_left hη_h hF_nn; linarith)
  have hsum_op : holderSemi α Set.univ (constEllipticOp A₁ w) ≤
      holderSemi α Set.univ t0 +
      (∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t1 i j)) +
      (∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t2 i j)) +
      (∑ i : Fin d, holderSemi α Set.univ (t3 i)) +
      holderSemi α Set.univ t4 := by
    rw [hdecomp]
    have h1H := hasHolderBound_sum Finset.univ fun i _ ↦
      hasHolderBound_sum Finset.univ fun j _ ↦ (ht1_bd i j).1
    have h2H := hasHolderBound_sum Finset.univ fun i _ ↦
      hasHolderBound_sum Finset.univ fun j _ ↦ (ht2_bd i j).1
    have h3H := hasHolderBound_sum Finset.univ fun i _ ↦ (ht3_bd i).1
    have a4 := holderSemi_add_le hα
      (hasHolderBound_add (hasHolderBound_add (hasHolderBound_add ht0_H h1H) h2H) h3H)
      ht4_bd.1
    have a3 := holderSemi_add_le hα
      (hasHolderBound_add (hasHolderBound_add ht0_H h1H) h2H) h3H
    have a2 := holderSemi_add_le hα (hasHolderBound_add ht0_H h1H) h2H
    have a1 := holderSemi_add_le hα ht0_H h1H
    have s1 : holderSemi α Set.univ (fun z ↦ ∑ i : Fin d, ∑ j : Fin d, t1 i j z) ≤
        ∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t1 i j) :=
      (holderSemi_sum_le hα Finset.univ fun i _ ↦
        hasHolderBound_sum Finset.univ fun j _ ↦ (ht1_bd i j).1).trans
      (Finset.sum_le_sum fun i _ ↦ holderSemi_sum_le hα Finset.univ fun j _ ↦ (ht1_bd i j).1)
    have s2 : holderSemi α Set.univ (fun z ↦ ∑ i : Fin d, ∑ j : Fin d, t2 i j z) ≤
        ∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t2 i j) :=
      (holderSemi_sum_le hα Finset.univ fun i _ ↦
        hasHolderBound_sum Finset.univ fun j _ ↦ (ht2_bd i j).1).trans
      (Finset.sum_le_sum fun i _ ↦ holderSemi_sum_le hα Finset.univ fun j _ ↦ (ht2_bd i j).1)
    have s3 : holderSemi α Set.univ (fun z ↦ ∑ i : Fin d, t3 i z) ≤
        ∑ i : Fin d, holderSemi α Set.univ (t3 i) :=
      holderSemi_sum_le hα Finset.univ fun i _ ↦ (ht3_bd i).1
    linarith
  have hpert : C₀ * (∑ i : Fin d, ∑ j : Fin d,
      K * (2 * δ) ^ α * holderSemi α Set.univ (coordHess i j w)) ≤
      (1 / 4 : ℝ) * hessHolderSemi α Set.univ w := by
    have h1 : (∑ i : Fin d, ∑ j : Fin d,
        K * (2 * δ) ^ α * holderSemi α Set.univ (coordHess i j w)) =
        K * (2 * δ) ^ α * hessHolderSemi α Set.univ w := by
      unfold hessHolderSemi; simp_rw [← Finset.mul_sum]
    rw [h1, ← mul_assoc]
    have hle_coeff : C₀ * (K * (2 * δ) ^ α) ≤ 1 / 4 := by
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have hpow : (2 * δ) ^ α ≤ (2 * ρ₀) ^ α :=
        Real.rpow_le_rpow (by linarith) (by linarith) hα.le
      calc C₀ * (K * (2 * δ) ^ α)
          ≤ C₀ * (1 * K * (2 * ρ₀) ^ α) := by
            have := mul_le_mul_of_nonneg_left hpow hK
            exact mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le
        _ ≤ C₀ * ((d : ℝ) ^ 2 * K * (2 * ρ₀) ^ α) := by
            gcongr
        _ = C₀ * (d : ℝ) ^ 2 * K * (2 * ρ₀) ^ α := by ring
        _ ≤ 1 / 4 := hρ₀_small
    exact mul_le_mul_of_nonneg_right hle_coeff (hessHolderSemi_nonneg α _ _)
  -- Combine and absorb `(1/4) [D² w]`!
  have hδ_pow : ∀ {p q : ℝ}, p ≤ q → 1 / δ ^ p ≤ (1 + R) ^ (q - p) / δ ^ q :=
    fun {p q} hpq ↦ by
      have : δ ^ (q - p) ≤ (1 + R) ^ (q - p) :=
        Real.rpow_le_rpow hδ_pos.le (by linarith) (by linarith)
      calc 1 / δ ^ p = δ ^ (q - p) / δ ^ q := by
            rw [div_eq_div_iff (Real.rpow_pos_of_pos hδ_pos p).ne'
              (Real.rpow_pos_of_pos hδ_pos q).ne', one_mul, ← Real.rpow_add hδ_pos]; congr 1; ring
        _ ≤ (1 + R) ^ (q - p) / δ ^ q := by gcongr
  have h1_dR : ∀ {t : ℝ}, 0 ≤ t → t ≤ 2 → 1 ≤ (1 + R) ^ t := fun {t} ht _ ↦
    Real.one_le_rpow (by linarith) ht
  have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have h1_le_d2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hR_le : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 → (1 + R) ^ p ≤ (1 + R) ^ 2 := fun {p} _ hp2 ↦ by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + R) hp2
  have htot_w : (3 / 4 : ℝ) * hessHolderSemi α Set.univ w ≤
      C₀ * (F * (Mζ / δ ^ α) + F +
        (d : ℝ) ^ 2 * K * (M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U) +
        (d : ℝ) ^ 2 * (K * (2 * (Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ)) +
          (Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2))) +
          K * (2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U)) +
        (d : ℝ) * (K * (Mζ / δ ^ α * M₁ + G₁) + K * M₁) +
        (K * (Mζ / δ ^ α * U + G₀) + K * U)) := by
    have hS1_sum : ∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t1 i j) ≤
        K * (2 * δ) ^ α * hessHolderSemi α Set.univ w +
        (d : ℝ) ^ 2 * K * (M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U) := by
      calc ∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t1 i j)
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              (K * (2 * δ) ^ α * holderSemi α Set.univ (coordHess i j w) +
               K * (M₂ + 2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (ht1_bd i j).2
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            unfold hessHolderSemi; ring
    have hS2_sum : ∑ i : Fin d, ∑ j : Fin d, holderSemi α Set.univ (t2 i j) ≤
        (d : ℝ) ^ 2 * (K * (2 * (Mζ / δ ^ (1 + α) * M₁ + G₁ * (Mζ / δ)) +
          (Mζ / δ ^ (2 + α) * U + G₀ * (Mζ / δ ^ 2))) +
          K * (2 * (Mζ / δ) * M₁ + (Mζ / δ ^ 2) * U)) := by
      calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, _ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (ht2_bd i j).2
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hS3_sum : ∑ i : Fin d, holderSemi α Set.univ (t3 i) ≤
        (d : ℝ) * (K * (Mζ / δ ^ α * M₁ + G₁) + K * M₁) := by
      calc _ ≤ ∑ _i : Fin d, _ := Finset.sum_le_sum fun i _ ↦ (ht3_bd i).2
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcomb := hgl.trans (mul_le_mul_of_nonneg_left hsum_op hC₀_pos.le)
    have hpert' : C₀ * (K * (2 * δ) ^ α * hessHolderSemi α Set.univ w) ≤
        (1 / 4 : ℝ) * hessHolderSemi α Set.univ w := by
      have := hpert
      have heq : (∑ i : Fin d, ∑ j : Fin d,
          K * (2 * δ) ^ α * holderSemi α Set.univ (coordHess i j w)) =
          K * (2 * δ) ^ α * hessHolderSemi α Set.univ w := by
        unfold hessHolderSemi; simp_rw [← Finset.mul_sum]
      rwa [heq] at this
    have hsum_le := add_le_add
      (add_le_add (add_le_add (add_le_add ht0_semi hS1_sum) hS2_sum) hS3_sum) ht4_bd.2
    have hcomb' := hcomb.trans (mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le)
    linarith [hcomb', hpert']
  have hbound_inner :=
    schauder_local_cutoff_alg hd hα hα1 hK hR hC₀_pos hMζ_ge1 hMζ_pos
      hδ_pos hδ_le_R hU_nn hF_nn hM₁_nn hM₂_nn hG₀_nn hG₁_nn
  have h34 : (3 / 4 : ℝ) * hessHolderSemi α Set.univ w ≤ (3 / 4 : ℝ) * Qrhs := by
    calc (3 / 4 : ℝ) * hessHolderSemi α Set.univ w
        ≤ C₀ * ((3 / 4 : ℝ) / C₀ * Qrhs) :=
          htot_w.trans (mul_le_mul_of_nonneg_left hbound_inner hC₀_pos.le)
      _ = (3 / 4 : ℝ) * Qrhs := by field_simp [hC₀_pos.ne']
  exact ⟨by linarith, hw_H⟩

private lemma coordHess_eq_cutoff_closedBall {d : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x - y‖ ≤ δ) (i j : Fin d) :
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ radialCutoff x δ (2 * δ) z * u z
    coordHess i j u x = coordHess i j w x ∧ coordHess i j u y = coordHess i j w y := by
  intro w
  have hw_eq : ∀ z ∈ ball x δ, w z = u z := fun z hz ↦ by
    dsimp [w]
    rw [radialCutoff_eq_one ⟨hδ_pos.le, by linarith only [hδ_pos]⟩
      (ball_subset_closedBall hz), one_mul]
  have hpt_eq : ∀ z ∈ ball x δ, coordHess i j w z = coordHess i j u z := fun z hz ↦ by
    have h1 : coordDeriv j w =ᶠ[𝓝 z] coordDeriv j u := by
      filter_upwards [isOpen_ball.mem_nhds hz] with p hp
      have hev : w =ᶠ[𝓝 p] u := by
        filter_upwards [isOpen_ball.mem_nhds hp] with q hq; exact hw_eq q hq
      change fderiv ℝ w p (stdBasis d j) = fderiv ℝ u p (stdBasis d j)
      rw [hev.fderiv_eq]
    change fderiv ℝ (coordDeriv j w) z (stdBasis d i) = _
    rw [h1.fderiv_eq]; rfl
  refine ⟨(hpt_eq x (mem_ball_self hδ_pos)).symm, ?_⟩
  by_cases hlt : ‖x - y‖ < δ
  · exact (hpt_eq y (by rwa [mem_ball, dist_eq_norm, norm_sub_rev])).symm
  · have hη_c2 : ContDiff ℝ 2 (radialCutoff x δ (2 * δ)) :=
      (radialCutoff_contDiff x δ (2 * δ)).of_le (by simp)
    have hcont_w : Continuous (coordHess i j w) :=
      (contDiff_coordHess (m := 0) (by simpa using hη_c2.mul hu) i j).continuous
    have hcont_u : Continuous (coordHess i j u) :=
      (contDiff_coordHess (m := 0) (by simpa using hu) i j).continuous
    have hseq : Tendsto (fun n : ℕ ↦ x + (1 - ((n : ℝ) + 2)⁻¹) • (y - x))
        atTop (𝓝 y) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              simp only [Function.comp_apply, one_div]; push_cast; ring_nf
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simpa using (tendsto_const_nhds (x := x)).add (h1.smul (tendsto_const_nhds (x := y - x)))
    have hmem_s : ∀ n : ℕ,
        x + (1 - ((n : ℝ) + 2)⁻¹) • (y - x) ∈ ball x δ := fun n ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by
          have hle1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith),
        norm_sub_rev]
      have hpos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      nlinarith [hxy, hδ_pos]
    exact tendsto_nhds_unique ((hcont_u.tendsto y).comp hseq)
      (((hcont_w.tendsto y).comp hseq).congr fun n ↦ hpt_eq _ (hmem_s n))

private lemma continuousOn_of_hasHolderBound {d : ℕ} {α : ℝ} (hα : 0 < α)
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasHolderBound α s f) : ContinuousOn f s := by
  obtain ⟨M, hM, hbd⟩ := hf
  rw [Metric.continuousOn_iff]
  intro y hy η hη
  refine ⟨(η / (M + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun z hz hdz ↦ ?_⟩
  rw [Real.dist_eq]
  have h2 : ‖z - y‖ ^ α < η / (M + 1) := by
    have hlt := Real.rpow_lt_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hdz) hα
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hlt
    exact hlt
  calc |f z - f y| ≤ M * ‖z - y‖ ^ α := hbd z hz y hy
    _ ≤ (M + 1) * ‖z - y‖ ^ α :=
        mul_le_mul_of_nonneg_right (by linarith only []) (Real.rpow_nonneg (norm_nonneg _) _)
    _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left h2 (by linarith only [hM])
    _ = η := mul_div_cancel₀ η (by linarith only [hM])

private lemma abs_sub_le_coordDeriv_bound_ball {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {r G : ℝ} (hG_nn : 0 ≤ G) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f)
    (hD : ∀ k, ∀ w ∈ closedBall x₀ r, |coordDeriv k f w| ≤ G)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r) :
    |f x - f y| ≤ (d : ℝ) * G * ‖x - y‖ := by
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (C := (d : ℝ) * G)
    (f := f) (s := closedBall x₀ r) (fun w _ ↦ hf w)
    (fun w hw ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      have hrep : v = ∑ k : Fin d, v.ofLp k • stdBasis d k := by
        ext k; simp [stdBasis, Pi.single_apply]
      conv_lhs => rw [hrep, map_sum]
      calc ‖∑ k : Fin d, fderiv ℝ f w (v.ofLp k • stdBasis d k)‖
          ≤ ∑ k : Fin d, |v.ofLp k| * |coordDeriv k f w| := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]; rfl
        _ ≤ ∑ _k : Fin d, ‖v‖ * G := Finset.sum_le_sum fun k _ ↦
            mul_le_mul (abs_ofLp_le_norm v k) (hD k w hw) (abs_nonneg _) (norm_nonneg v)
        _ = (d : ℝ) * G * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring)
    (convex_closedBall x₀ r) hy hx
  simpa [Real.norm_eq_abs] using hm

private lemma holder_le_interp_ball {d : ℕ} {α h B G : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hh : 0 < h) (hB : 0 ≤ B) (hG : 0 ≤ G)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f)
    (hf_bd : ∀ x ∈ closedBall x₀ r, |f x| ≤ B)
    (hD_bd : ∀ k, ∀ w ∈ closedBall x₀ r, |coordDeriv k f w| ≤ G)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r) :
    |f x - f y| ≤ (2 * B / h ^ α + (d : ℝ) * G * h ^ (1 - α)) * ‖x - y‖ ^ α := by
  by_cases hxy : ‖x - y‖ ≤ h
  · have hl : ‖x - y‖ ≤ h ^ (1 - α) * ‖x - y‖ ^ α := by
      calc ‖x - y‖ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by
            rw [← Real.rpow_add' (norm_nonneg _) (by linarith only [])]; norm_num
        _ ≤ h ^ (1 - α) * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hxy (by linarith only [hα1]))
              (Real.rpow_nonneg (norm_nonneg _) _)
    calc |f x - f y| ≤ (d : ℝ) * G * ‖x - y‖ :=
          abs_sub_le_coordDeriv_bound_ball hG hf hD_bd hx hy
      _ ≤ (d : ℝ) * G * (h ^ (1 - α) * ‖x - y‖ ^ α) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (d : ℝ) * G * h ^ (1 - α) * ‖x - y‖ ^ α := by ring
      _ ≤ (2 * B / h ^ α + (d : ℝ) * G * h ^ (1 - α)) * ‖x - y‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (Real.rpow_nonneg (norm_nonneg _) _)
  · push Not at hxy
    have hp : h ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hh.le hxy.le hα.le
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 * B := by linarith only [hf_bd x hx, hf_bd y hy]
      _ = 2 * B / h ^ α * h ^ α := by field_simp [(Real.rpow_pos_of_pos hh α).ne']
      _ ≤ (2 * B / h ^ α + (d : ℝ) * G * h ^ (1 - α)) * ‖x - y‖ ^ α :=
          mul_le_mul (le_add_of_nonneg_right (by positivity)) hp
            (Real.rpow_nonneg hh.le _) (by positivity)

private lemma schauder_combine_step {d : ℕ} (hd : 0 < d)
    {α K R C₀ Mζ ε δ F U φr φs : ℝ}
    (_hα : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hR : 0 < R)
    (hC₀_pos : 0 < C₀) (hMζ_pos : 0 < Mζ)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hδ_pos : 0 < δ) (hδ_le_R : δ ≤ R)
    (hF_nn : 0 ≤ F) (hU_nn : 0 ≤ U) (hφs_nn : 0 ≤ φs) :
    let C₁ : ℝ := 2 * C₀ * (1 + Mζ) * (1 + R) ^ 2
    let C₂ : ℝ := 24 * C₀ * (d : ℝ) ^ 2 * (K + 1) * Mζ * (1 + R) ^ 4
    let C_tot : ℝ := max 1 ((d : ℝ) ^ 2 * (C₁ * (1 + R) ^ 2 +
      C₂ * (267 + 216 * (d : ℝ)) + 384))
    let γ : ℝ := 2 + α
    let h : ℝ := ε * δ
    let M₁ : ℝ := 24 * U / h + 2 * φs * h ^ (1 + α)
    let M₂ : ℝ := 192 * U / h ^ 2 + 5 * φs * h ^ α
    let G₁ : ℝ := 2 * M₁ / h ^ α + (d : ℝ) * M₂ * h ^ (1 - α)
    let G₀ : ℝ := 2 * U / h ^ α + (d : ℝ) * M₁ * h ^ (1 - α)
    let Qrhs : ℝ := (C₁ * F / δ ^ α) +
      C₂ * (U / δ ^ (2 + α) + G₀ / δ ^ 2 + M₁ / δ ^ (1 + α) + G₁ / δ + M₂ / δ ^ α)
    φr ≤ (d : ℝ) ^ 2 * (Qrhs + 2 * M₂ / δ ^ α) →
    φr ≤ C_tot * (ε ^ α * φs + (F + U) / (ε ^ 2 * δ ^ γ)) := by
  intro C₁ C₂ C_tot γ h M₁ M₂ G₁ G₀ Qrhs hφ_le_Q
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM2_s : M₂ / δ ^ α = 192 * U / (ε ^ 2 * δ ^ γ) + 5 * ε ^ α * φs := by
    dsimp [M₂, h, γ]
    rw [mul_pow, Real.mul_rpow hε_pos.le hδ_pos.le, Real.rpow_add hδ_pos, Real.rpow_two]
    field_simp [hε_pos.ne', hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos α).ne']
  have hM1_s : M₁ / δ ^ (1 + α) = 24 * U / (ε * δ ^ γ) + 2 * ε ^ (1 + α) * φs := by
    dsimp [M₁, h, γ]
    simp only [Real.mul_rpow hε_pos.le hδ_pos.le, Real.rpow_add hδ_pos,
      Real.rpow_one, Real.rpow_two]
    field_simp [hε_pos.ne', hδ_pos.ne', (Real.rpow_pos_of_pos hδ_pos α).ne']
  have hG1_s : G₁ / δ =
      (48 + 192 * (d : ℝ)) * U / (ε ^ (1 + α) * δ ^ γ) + (4 + 5 * (d : ℝ)) * ε * φs := by
    dsimp [G₁, M₁, M₂, h, γ]
    simp only [mul_pow, Real.mul_rpow hε_pos.le hδ_pos.le, Real.rpow_add hδ_pos,
      Real.rpow_two, Real.rpow_one, Real.rpow_sub hδ_pos, Real.rpow_add hε_pos,
      Real.rpow_sub hε_pos]
    field_simp [hε_pos.ne', hδ_pos.ne', (Real.rpow_pos_of_pos hε_pos α).ne',
      (Real.rpow_pos_of_pos hδ_pos α).ne']; ring
  have hG0_s : G₀ / δ ^ 2 =
      (2 / ε ^ α + 24 * (d : ℝ) / ε ^ α) * U / δ ^ γ + 2 * (d : ℝ) * ε ^ 2 * φs := by
    dsimp [G₀, M₁, h, γ]
    simp only [Real.mul_rpow hε_pos.le hδ_pos.le, Real.rpow_add hδ_pos,
      Real.rpow_two, Real.rpow_one, Real.rpow_sub hδ_pos, Real.rpow_add hε_pos,
      Real.rpow_sub hε_pos]
    field_simp [hε_pos.ne', hδ_pos.ne', (Real.rpow_pos_of_pos hε_pos α).ne',
      (Real.rpow_pos_of_pos hδ_pos α).ne']; ring
  have hε_a1 : ε ^ (1 + α) ≤ ε ^ α := by
    rw [Real.rpow_add hε_pos, Real.rpow_one]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hε_pos.le _) hε_le1
  have hε_1 : ε ≤ ε ^ α := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ α := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hα1.le
  have hε_2 : ε ^ 2 ≤ ε ^ α := by
    calc ε ^ 2 = ε ^ (2 : ℝ) := (Real.rpow_two ε).symm
      _ ≤ ε ^ α := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith only [hα1])
  have hε_inv1 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le1]
  have hε_inv1a : ε ^ 2 ≤ ε ^ (1 + α) := by
    calc ε ^ 2 = ε ^ (2 : ℝ) := (Real.rpow_two ε).symm
      _ ≤ ε ^ (1 + α) := Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (by linarith only [hα1])
  have hF_d : F / δ ^ α ≤ (1 + R) ^ 2 * (F / (ε ^ 2 * δ ^ γ)) := by
    have h1 : 1 / δ ^ α ≤ (1 + R) ^ 2 / δ ^ γ := by
      have hsq : δ ^ 2 ≤ (1 + R) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le (by linarith only [hδ_le_R, hR]) 2
      calc 1 / δ ^ α = δ ^ 2 / δ ^ γ := by
            rw [div_eq_div_iff (Real.rpow_pos_of_pos hδ_pos α).ne'
              (Real.rpow_pos_of_pos hδ_pos γ).ne', one_mul, ← Real.rpow_two,
              ← Real.rpow_add hδ_pos]
        _ ≤ (1 + R) ^ 2 / δ ^ γ := by gcongr
    calc F / δ ^ α = F * (1 / δ ^ α) := by ring
      _ ≤ F * ((1 + R) ^ 2 / δ ^ γ) := mul_le_mul_of_nonneg_left h1 hF_nn
      _ ≤ F * ((1 + R) ^ 2 / (ε ^ 2 * δ ^ γ)) := by
          gcongr
          exact mul_le_of_le_one_left (Real.rpow_nonneg hδ_pos.le _)
            (by nlinarith only [hε_pos, hε_le1])
      _ = (1 + R) ^ 2 * (F / (ε ^ 2 * δ ^ γ)) := by ring
  calc φr ≤ (d : ℝ) ^ 2 * (Qrhs + 2 * M₂ / δ ^ α) := hφ_le_Q
    _ ≤ C_tot * (ε ^ α * φs + (F + U) / (ε ^ 2 * δ ^ γ)) := by
        rw [show 2 * M₂ / δ ^ α = 2 * (M₂ / δ ^ α) by ring]
        have hU_e : 0 ≤ U / (ε ^ 2 * δ ^ γ) := by positivity
        have hF_e : 0 ≤ F / (ε ^ 2 * δ ^ γ) := by positivity
        have h1 : U / δ ^ γ ≤ U / (ε ^ 2 * δ ^ γ) := by
          gcongr
          exact mul_le_of_le_one_left (Real.rpow_nonneg hδ_pos.le _)
            (by nlinarith only [hε_pos, hε_le1])
        have h2 : U / (ε * δ ^ γ) ≤ U / (ε ^ 2 * δ ^ γ) := by gcongr
        have h3 : U / (ε ^ (1 + α) * δ ^ γ) ≤ U / (ε ^ 2 * δ ^ γ) := by gcongr
        have h4 : U / (ε ^ α * δ ^ γ) ≤ U / (ε ^ 2 * δ ^ γ) := by gcongr
        have hM2_bd : M₂ / δ ^ α ≤ 192 * (U / (ε ^ 2 * δ ^ γ)) + 5 * (ε ^ α * φs) := by
          rw [hM2_s]; ring_nf; exact le_rfl
        have hM1_bd : M₁ / δ ^ (1 + α) ≤ 24 * (U / (ε ^ 2 * δ ^ γ)) + 2 * (ε ^ α * φs) := by
          rw [hM1_s, show 24 * U / (ε * δ ^ γ) = 24 * (U / (ε * δ ^ γ)) by ring,
            show 2 * ε ^ (1 + α) * φs = 2 * (ε ^ (1 + α) * φs) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_a1 hφs_nn) (by norm_num))
        have hG1_bd : G₁ / δ ≤ (48 + 192 * (d : ℝ)) * (U / (ε ^ 2 * δ ^ γ)) +
            (4 + 5 * (d : ℝ)) * (ε ^ α * φs) := by
          rw [hG1_s,
            show (48 + 192 * (d : ℝ)) * U / (ε ^ (1 + α) * δ ^ γ) =
              (48 + 192 * (d : ℝ)) * (U / (ε ^ (1 + α) * δ ^ γ)) by ring,
            show (4 + 5 * (d : ℝ)) * ε * φs = (4 + 5 * (d : ℝ)) * (ε * φs) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_1 hφs_nn) (by positivity))
        have hG0_bd : G₀ / δ ^ 2 ≤ (2 + 24 * (d : ℝ)) * (U / (ε ^ 2 * δ ^ γ)) +
            2 * (d : ℝ) * (ε ^ α * φs) := by
          rw [hG0_s,
            show (2 / ε ^ α + 24 * (d : ℝ) / ε ^ α) * U / δ ^ γ =
              (2 + 24 * (d : ℝ)) * (U / (ε ^ α * δ ^ γ)) by ring,
            show 2 * (d : ℝ) * ε ^ 2 * φs = 2 * (d : ℝ) * (ε ^ 2 * φs) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_2 hφs_nn) (by positivity))
        have hQ_bd : Qrhs ≤ C₁ * (1 + R) ^ 2 * (F / (ε ^ 2 * δ ^ γ)) +
            C₂ * (267 + 216 * (d : ℝ)) * (U / (ε ^ 2 * δ ^ γ)) +
            C₂ * (11 + 7 * (d : ℝ)) * (ε ^ α * φs) := by
          dsimp only [Qrhs]
          have hC₁_nn : 0 ≤ C₁ := by positivity
          have hC₂_nn : 0 ≤ C₂ := by positivity
          have hF_t : C₁ * F / δ ^ α ≤ C₁ * (1 + R) ^ 2 * (F / (ε ^ 2 * δ ^ γ)) := by
            rw [mul_div_assoc]; nlinarith only [hF_d, hC₁_nn]
          have hsum_t : U / δ ^ γ + G₀ / δ ^ 2 + M₁ / δ ^ (1 + α) + G₁ / δ + M₂ / δ ^ α ≤
              (267 + 216 * (d : ℝ)) * (U / (ε ^ 2 * δ ^ γ)) +
              (11 + 7 * (d : ℝ)) * (ε ^ α * φs) := by
            linarith only [h1, hG0_bd, hM1_bd, hG1_bd, hM2_bd]
          have hC₂_t := mul_le_mul_of_nonneg_left hsum_t hC₂_nn
          dsimp only [γ] at hF_t hC₂_t
          linarith only [hF_t, hC₂_t]
        have hC_ge : (d : ℝ) ^ 2 * (C₁ * (1 + R) ^ 2 +
            C₂ * (267 + 216 * (d : ℝ)) + 384) ≤ C_tot :=
          le_max_right _ _
        have hC_ge2 : (d : ℝ) ^ 2 * (C₂ * (11 + 7 * (d : ℝ)) + 10) ≤ C_tot := by
          refine le_trans ?_ (le_max_right (1 : ℝ) _)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hC₁_nn : 0 ≤ C₁ * (1 + R) ^ 2 := by positivity
          have hC₂_nn : 0 ≤ C₂ := by positivity
          nlinarith only [hd_pos, hC₁_nn, hC₂_nn]
        have htot_sum : Qrhs + 2 * (M₂ / δ ^ α) ≤
            (C₁ * (1 + R) ^ 2 + C₂ * (267 + 216 * (d : ℝ)) + 384) *
              ((F + U) / (ε ^ 2 * δ ^ γ)) +
            (C₂ * (11 + 7 * (d : ℝ)) + 10) * (ε ^ α * φs) := by
          have hC₁R_nn : 0 ≤ C₁ * (1 + R) ^ 2 := by positivity
          have hC₂d_nn : 0 ≤ C₂ * (267 + 216 * (d : ℝ)) := by positivity
          have hadd_FU : (F + U) / (ε ^ 2 * δ ^ γ) =
              F / (ε ^ 2 * δ ^ γ) + U / (ε ^ 2 * δ ^ γ) := add_div _ _ _
          rw [hadd_FU]
          nlinarith only [hQ_bd, hM2_bd, hC₁R_nn, hC₂d_nn, hF_e, hU_e]
        have hd2_t := mul_le_mul_of_nonneg_left htot_sum (sq_nonneg (d : ℝ))
        have hεφ_nn : 0 ≤ ε ^ α * φs := mul_nonneg (Real.rpow_nonneg hε_pos.le α) hφs_nn
        have hFU_e : 0 ≤ (F + U) / (ε ^ 2 * δ ^ γ) :=
          div_nonneg (add_nonneg hF_nn hU_nn) (by positivity)
        have h1' := mul_le_mul_of_nonneg_right hC_ge hFU_e
        have h2' := mul_le_mul_of_nonneg_right hC_ge2 hεφ_nn
        linarith only [hd2_t, h1', h2']

/-- **Variable-coefficient interior Schauder `C^{2,α}` estimate (Gilbarg–Trudinger Theorem 6.2)**
for ALL `d ≥ 1`, ALL `α ∈ (0, 1)`, ALL uniformly elliptic `C^{0,α}` operators
`L u = ∑ a_{ij} D_i D_j u + ∑ b_i D_i u + c u` on `closedBall x₀ R` (`R > 0`), and ALL
`u ∈ C²(ℝ^d)` with finite `C^{2,α}(closedBall x₀ R)` seminorm:
`hessHolderSemi α (closedBall x₀ (R / 2)) u ≤
  C(d, α, λ, Λ, K, R) * (‖Lu‖_{C^{0,α}(B_R)} + ‖u‖_{C⁰(B_R)})`.
Adapted from [schauder1934]; differs from the cited statement in formalization scope. -/
@[main_result, cite schauder1934 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem schauder_interior_variable_coeff {d : ℕ} (hd : 0 < d) {α lam Lam K R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hK : 0 ≤ K) (hR : 0 < R)
    {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (ha_ell : ∀ x ∈ closedBall x₀ R, IsUniformEllipticMat lam Lam (fun i j ↦ a i j x))
    (ha_hol : ∀ i j, HasHolderBound α (closedBall x₀ R) (a i j) ∧
      holderNorm α (closedBall x₀ R) (a i j) ≤ K)
    (hb_hol : ∀ i, HasHolderBound α (closedBall x₀ R) (b i) ∧
      holderNorm α (closedBall x₀ R) (b i) ≤ K)
    (hc_hol : HasHolderBound α (closedBall x₀ R) c ∧
      holderNorm α (closedBall x₀ R) c ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 u →
      (∀ i j, HasHolderBound α (closedBall x₀ R) (coordHess i j u)) →
      hessHolderSemi α (closedBall x₀ (R / 2)) u ≤
        C * (holderNorm α (closedBall x₀ R) (varEllipticOp a b c u) +
          supNormOn (closedBall x₀ R) u) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₀, hC₀_pos, hglobal⟩ := schauder_const_coeff_global hd hα hα1 hlam hlamLam
  obtain ⟨Mζ, hMζ_ge1, hcutoff⟩ := radialCutoff_deriv_bounds (d := d) hα hα1
  have hMζ_pos : 0 < Mζ := lt_of_lt_of_le zero_lt_one hMζ_ge1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- Small freezing radius `ρ₀` so that `C₀ * d² * K * (2 ρ₀)^α ≤ 1 / 4`
  set ρ₀ : ℝ := ((4 * C₀ * (d : ℝ) ^ 2 * K + 1)⁻¹) ^ (1 / α) / 2
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ₀_small : C₀ * (d : ℝ) ^ 2 * K * (2 * ρ₀) ^ α ≤ 1 / 4 := by
    have h2ρ : (2 * ρ₀) ^ α = (4 * C₀ * (d : ℝ) ^ 2 * K + 1)⁻¹ := by
      dsimp [ρ₀]
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [h2ρ]
    have hden : 0 < 4 * C₀ * (d : ℝ) ^ 2 * K + 1 := by positivity
    rw [mul_inv_le_iff₀ hden]; linarith
  -- Universal constant `C_tot` controlling `φ(r) ≤ C_tot * (ε^α * φ(s) + (F + U) / (ε² * δ^{2+α}))`
  set C₁ : ℝ := 2 * C₀ * (1 + Mζ) * (1 + R) ^ 2
  set C₂ : ℝ := 24 * C₀ * (d : ℝ) ^ 2 * (K + 1) * Mζ * (1 + R) ^ 4
  set C_tot : ℝ := max 1 ((d : ℝ) ^ 2 * (C₁ * (1 + R) ^ 2 +
    C₂ * (267 + 216 * (d : ℝ)) + 384))
  have hCtot_ge1 : 1 ≤ C_tot := le_max_left _ _
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one hCtot_ge1
  set ε : ℝ := min 1 ((1 / (2 * C_tot)) ^ (1 / α))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_small : C_tot * ε ^ α ≤ 1 / 2 := by
    have hle : ε ^ α ≤ 1 / (2 * C_tot) := by
      calc ε ^ α ≤ ((1 / (2 * C_tot)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hα.le
        _ = 1 / (2 * C_tot) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    calc C_tot * ε ^ α ≤ C_tot * (1 / (2 * C_tot)) := mul_le_mul_of_nonneg_left hle hCtot_pos.le
      _ = 1 / 2 := by field_simp [hCtot_pos.ne']
  -- Giaquinta iteration constants with `θ = 1 / 2` and `γ = 2 + α`
  set γ : ℝ := 2 + α
  have hγ_pos : 0 < γ := by positivity
  set τ : ℝ := (((1 / 2 : ℝ) + 1) / 2) ^ γ⁻¹
  set C_G : ℝ := (((1 / 2 : ℝ) + 1) / (1 - (1 / 2 : ℝ))) * (1 - τ) ^ (-γ)
  set C_A : ℝ := C_tot / ε ^ 2 * (2 ^ γ * 4 ^ γ)
  set C_B : ℝ := C_tot / ε ^ 2 * (2 ^ γ / ρ₀ ^ γ)
  set C_fin : ℝ := max 1 (C_G * (C_A * (R / 2) ^ (-γ) + C_B))
  refine ⟨C_fin, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu hu_H ↦ ?_⟩
  set U : ℝ := supNormOn (closedBall x₀ R) u
  set F : ℝ := holderNorm α (closedBall x₀ R) (varEllipticOp a b c u)
  have hU_nn : 0 ≤ U := supNormOn_nonneg _ _
  have hF_nn : 0 ≤ F := holderNorm_nonneg _ _ _
  have hU_bd : ∀ y ∈ closedBall x₀ R, |u y| ≤ U := fun y hy ↦
    le_csSup ((isCompact_closedBall x₀ R).image_of_continuousOn hu.continuous.abs.continuousOn
      |>.bddAbove) ⟨y, hy, rfl⟩
  let φ : ℝ → ℝ := fun r ↦ hessHolderSemi α (closedBall x₀ r) u
  have hφ_bd : ∃ M : ℝ, ∀ t ∈ Set.Icc (R / 2) R, 0 ≤ φ t ∧ φ t ≤ M :=
    ⟨φ R, fun t ht ↦ ⟨hessHolderSemi_nonneg α _ _,
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        holderSemi_mono hα (closedBall_subset_closedBall ht.2) (hu_H i j)⟩⟩
  -- Coefficient sup & Hölder bounds extracted from `holderNorm ≤ K`
  have ha_sup : ∀ i j x, x ∈ closedBall x₀ R → |a i j x| ≤ K := fun i j x hx ↦
    (le_csSup ((isCompact_closedBall x₀ R).image_of_continuousOn
      (continuousOn_of_hasHolderBound hα (ha_hol i j).1).abs |>.bddAbove) ⟨x, hx, rfl⟩).trans
      (le_trans (le_add_of_nonneg_right (holderSemi_nonneg α _ _)) (ha_hol i j).2)
  have ha_h : ∀ i j x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |a i j x - a i j y| ≤ K * ‖x - y‖ ^ α := fun i j x y hx hy ↦
    (abs_sub_le_holderSemi hα (ha_hol i j).1 hx hy).trans
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (supNormOn_nonneg _ _)).trans (ha_hol i j).2)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hb_sup : ∀ i x, x ∈ closedBall x₀ R → |b i x| ≤ K := fun i x hx ↦
    (le_csSup ((isCompact_closedBall x₀ R).image_of_continuousOn
      (continuousOn_of_hasHolderBound hα (hb_hol i).1).abs |>.bddAbove) ⟨x, hx, rfl⟩).trans
      (le_trans (le_add_of_nonneg_right (holderSemi_nonneg α _ _)) (hb_hol i).2)
  have hb_h : ∀ i x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |b i x - b i y| ≤ K * ‖x - y‖ ^ α := fun i x y hx hy ↦
    (abs_sub_le_holderSemi hα (hb_hol i).1 hx hy).trans
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (supNormOn_nonneg _ _)).trans (hb_hol i).2)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hc_sup : ∀ x, x ∈ closedBall x₀ R → |c x| ≤ K := fun x hx ↦
    (le_csSup ((isCompact_closedBall x₀ R).image_of_continuousOn
      (continuousOn_of_hasHolderBound hα hc_hol.1).abs |>.bddAbove) ⟨x, hx, rfl⟩).trans
      (le_trans (le_add_of_nonneg_right (holderSemi_nonneg α _ _)) hc_hol.2)
  have hc_h : ∀ x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |c x - c y| ≤ K * ‖x - y‖ ^ α := fun x y hx hy ↦
    (abs_sub_le_holderSemi hα hc_hol.1 hx hy).trans
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (supNormOn_nonneg _ _)).trans hc_hol.2)
        (Real.rpow_nonneg (norm_nonneg _) _))
  -- `Lu` has `HasHolderBound α (closedBall x₀ R)`
  have hLu_H : HasHolderBound α (closedBall x₀ R) (varEllipticOp a b c u) := by
    have hD1_bd : ∀ i, ∃ B, 0 ≤ B ∧ ∀ x ∈ closedBall x₀ R, |coordDeriv i u x| ≤ B := fun i ↦ by
      obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
        (contDiff_coordDeriv (m := 1) hu i).continuous.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun x hx ↦ by
        have h1 : |coordDeriv i u x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
        exact h1.trans (le_max_left _ _)⟩
    have hD2_bd : ∀ i j, ∃ B, 0 ≤ B ∧ ∀ x ∈ closedBall x₀ R, |coordHess i j u x| ≤ B :=
      fun i j ↦ by
        obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
          (contDiff_coordHess (m := 0) (by simpa using hu) i j).continuous.continuousOn
        exact ⟨max B 0, le_max_right _ _, fun x hx ↦ by
          have h1 : |coordHess i j u x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
          exact h1.trans (le_max_left _ _)⟩
    have hD1_h : ∀ i, HasHolderBound α (closedBall x₀ R) (coordDeriv i u) := fun i ↦ by
      choose B2 hB2_nn hB2_bd using hD2_bd
      set G := ∑ k : Fin d, B2 k i
      have hG_nn : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ hB2_nn k i
      obtain ⟨B, hB_nn, hB_bd⟩ := hD1_bd i
      exact ⟨2 * B / (2 * R) ^ α + (d : ℝ) * G * (2 * R) ^ (1 - α), by positivity,
        fun x hx y hy ↦ holder_le_interp_ball hα hα1 (by positivity) hB_nn hG_nn
          ((contDiff_coordDeriv (m := 1) hu i).differentiable (by norm_num)) hB_bd
          (fun k w hw ↦ (hB2_bd k i w hw).trans
            (Finset.single_le_sum (fun p _ ↦ hB2_nn p i) (Finset.mem_univ k))) hx hy⟩
    have hu_h : HasHolderBound α (closedBall x₀ R) u := by
      choose B1 hB1_nn hB1_bd using hD1_bd
      set G := ∑ i : Fin d, B1 i
      have hG_nn : 0 ≤ G := Finset.sum_nonneg fun i _ ↦ hB1_nn i
      exact ⟨2 * U / (2 * R) ^ α + (d : ℝ) * G * (2 * R) ^ (1 - α), by positivity,
        fun x hx y hy ↦ holder_le_interp_ball hα hα1 (by positivity) hU_nn hG_nn
          (hu.differentiable (by norm_num)) hU_bd
          (fun k w hw ↦ (hB1_bd k w hw).trans
            (Finset.single_le_sum (fun p _ ↦ hB1_nn p) (Finset.mem_univ k))) hx hy⟩
    unfold varEllipticOp
    refine hasHolderBound_add (hasHolderBound_add ?_ ?_) ?_
    · refine hasHolderBound_sum Finset.univ fun i _ ↦ hasHolderBound_sum Finset.univ fun j _ ↦ ?_
      obtain ⟨B, hB_nn, hB_bd⟩ := hD2_bd i j
      exact hasHolderBound_mul hK hB_nn (ha_sup i j) hB_bd (ha_hol i j).1 (hu_H i j)
    · refine hasHolderBound_sum Finset.univ fun i _ ↦ ?_
      obtain ⟨B, hB_nn, hB_bd⟩ := hD1_bd i
      exact hasHolderBound_mul hK hB_nn (hb_sup i) hB_bd (hb_hol i).1 (hD1_h i)
    · exact hasHolderBound_mul hK hU_nn hc_sup hU_bd hc_hol.1 hu_h
  have hLu_sup : ∀ x ∈ closedBall x₀ R, |varEllipticOp a b c u x| ≤ F := fun x hx ↦
    (le_csSup ((isCompact_closedBall x₀ R).image_of_continuousOn
      (continuousOn_of_hasHolderBound hα hLu_H).abs |>.bddAbove) ⟨x, hx, rfl⟩).trans
      (le_add_of_nonneg_right (holderSemi_nonneg α _ _))
  have hLu_h : ∀ x y, x ∈ closedBall x₀ R → y ∈ closedBall x₀ R →
      |varEllipticOp a b c u x - varEllipticOp a b c u y| ≤ F * ‖x - y‖ ^ α := fun x y hx hy ↦
    (abs_sub_le_holderSemi hα hLu_H hx hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (supNormOn_nonneg _ _))
        (Real.rpow_nonneg (norm_nonneg _) _))
  -- Core Giaquinta step: `φ(r) ≤ (1 / 2) * φ(s) + A * (s - r)^{-γ} + B` for `R / 2 ≤ r < s ≤ R`
  have hstep : ∀ r s : ℝ, R / 2 ≤ r → r < s → s ≤ R →
      φ r ≤ (1 / 2 : ℝ) * φ s + (C_A * (F + U)) * (s - r) ^ (-γ) + C_B * (F + U) :=
    fun r s hr hrs hs ↦ by
      set δ : ℝ := min ρ₀ ((s - r) / 4)
      have hδ_pos : 0 < δ := lt_min hρ₀_pos (by linarith)
      have hδ_le_ρ₀ : δ ≤ ρ₀ := min_le_left _ _
      have hδ_le_sr : δ ≤ (s - r) / 4 := min_le_right _ _
      have hδ_le_R : δ ≤ R := by linarith
      set m : ℝ := (r + s) / 2
      have hsub_mR : closedBall x₀ m ⊆ closedBall x₀ R :=
        closedBall_subset_closedBall (by dsimp [m]; linarith [hrs, hs])
      have hsub_sR : closedBall x₀ s ⊆ closedBall x₀ R := closedBall_subset_closedBall hs
      -- Interpolation bounds on `closedBall x₀ m` using step `h := ε * δ ≤ s - m`
      set h : ℝ := ε * δ
      have hh_pos : 0 < h := mul_pos hε_pos hδ_pos
      have hh_le : h ≤ s - m := by
        dsimp [h, m]; nlinarith [hε_le1, hδ_le_sr]
      have hφs_nn : 0 ≤ φ s := hessHolderSemi_nonneg α _ _
      have hinterp := interp_ball_C2alpha hh_pos hh_le hα hU_nn hφs_nn hu
        (fun y hy ↦ hU_bd y (hsub_sR hy))
        (fun i j y z hy hz ↦
          (abs_sub_le_holderSemi hα
            ⟨_, (hu_H i j).choose_spec.1, fun p hp q hq ↦
              (hu_H i j).choose_spec.2 p (hsub_sR hp) q (hsub_sR hq)⟩ hy hz).trans
          (mul_le_mul_of_nonneg_right
            ((Finset.single_le_sum (f := fun q ↦ holderSemi α (closedBall x₀ s) (coordHess i q u))
              (fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum
              (f := fun p ↦ ∑ q, holderSemi α (closedBall x₀ s) (coordHess p q u))
              (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ i)))
            (Real.rpow_nonneg (norm_nonneg _) _)))
      set M₁ : ℝ := 24 * U / h + 2 * φ s * h ^ (1 + α)
      set M₂ : ℝ := 192 * U / h ^ 2 + 5 * φ s * h ^ α
      have hM₁_nn : 0 ≤ M₁ := by positivity
      have hM₂_nn : 0 ≤ M₂ := by positivity
      have hD1_m : ∀ j x, x ∈ closedBall x₀ m → |coordDeriv j u x| ≤ M₁ := hinterp.1
      have hD2_m : ∀ i j x, x ∈ closedBall x₀ m → |coordHess i j u x| ≤ M₂ := hinterp.2
      set G₁ : ℝ := 2 * M₁ / h ^ α + (d : ℝ) * M₂ * h ^ (1 - α)
      set G₀ : ℝ := 2 * U / h ^ α + (d : ℝ) * M₁ * h ^ (1 - α)
      have hG₁_nn : 0 ≤ G₁ := add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hM₁_nn) (Real.rpow_nonneg hh_pos.le _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM₂_nn) (Real.rpow_nonneg hh_pos.le _))
      have hG₀_nn : 0 ≤ G₀ := add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hU_nn) (Real.rpow_nonneg hh_pos.le _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM₁_nn) (Real.rpow_nonneg hh_pos.le _))
      have hD1_hol_m : ∀ j x y, x ∈ closedBall x₀ m → y ∈ closedBall x₀ m →
          |coordDeriv j u x - coordDeriv j u y| ≤ G₁ * ‖x - y‖ ^ α := fun j x y hx hy ↦
        holder_le_interp_ball hα hα1 hh_pos hM₁_nn hM₂_nn
          ((contDiff_coordDeriv (m := 1) hu j).differentiable (by norm_num))
          (hD1_m j) (fun k w hw ↦ hD2_m k j w hw) hx hy
      have hu_hol_m : ∀ x y, x ∈ closedBall x₀ m → y ∈ closedBall x₀ m →
          |u x - u y| ≤ G₀ * ‖x - y‖ ^ α := fun x y hx hy ↦
        holder_le_interp_ball hα hα1 hh_pos hU_nn hM₁_nn
          (hu.differentiable (by norm_num))
          (fun w hw ↦ hU_bd w (hsub_mR hw)) hD1_m hx hy
      -- Local frozen-coefficient bound for every `x₁ ∈ closedBall x₀ r`
      set Qrhs : ℝ := (C₁ * F / δ ^ α) +
        C₂ * (U / δ ^ (2 + α) + G₀ / δ ^ 2 + M₁ / δ ^ (1 + α) + G₁ / δ + M₂ / δ ^ α)
      have hloc_w : ∀ x₁ ∈ closedBall x₀ r,
          let η := radialCutoff x₁ δ (2 * δ)
          hessHolderSemi α Set.univ (fun z ↦ η z * u z) ≤ Qrhs ∧
          ∀ i j, HasHolderBound α Set.univ (coordHess i j (fun z ↦ η z * u z)) :=
        fun x₁ hx₁ ↦ schauder_local_cutoff_bound hd hα hα1 hK hR hC₀_pos hMζ_ge1 hMζ_pos
          hρ₀_pos hδ_pos hδ_le_ρ₀ hδ_le_R hU_nn hF_nn hM₁_nn hM₂_nn hG₀_nn hG₁_nn hφs_nn
          hρ₀_small hglobal hcutoff hu hu_H ha_ell ha_sup ha_h hb_sup hb_h hc_sup hc_h
          hLu_sup hLu_h hU_bd hD1_m hD2_m hD1_hol_m hu_hol_m rfl hsub_mR hsub_sR
          (closedBall_subset_closedBall (by dsimp [m]; linarith [hrs]))
          (closedBall_subset_closedBall (by linarith) hx₁)
          (fun z hz ↦ by
            rw [mem_closedBall, dist_eq_norm] at hx₁ hz ⊢
            calc ‖z - x₀‖ = ‖(z - x₁) + (x₁ - x₀)‖ := by congr 1; abel
              _ ≤ ‖z - x₁‖ + ‖x₁ - x₀‖ := norm_add_le _ _
              _ ≤ 2 * δ + r := add_le_add hz hx₁
              _ ≤ m := by dsimp [m]; linarith [hδ_le_sr])
      -- Bound `φ(r)` by splitting `‖x - y‖ ≤ δ` (Case 1) vs `‖x - y‖ > δ` (Case 2)
      have hQ_nn : 0 ≤ Qrhs := by dsimp only [Qrhs]; positivity
      have hQM_nn : 0 ≤ Qrhs + 2 * M₂ / δ ^ α :=
        add_nonneg hQ_nn
          (div_nonneg (mul_nonneg (by norm_num) hM₂_nn) (Real.rpow_nonneg hδ_pos.le α))
      have hbound_pt : ∀ i j : Fin d,
          holderSemi α (closedBall x₀ r) (coordHess i j u) ≤ Qrhs + 2 * M₂ / δ ^ α :=
        fun i j ↦ holderSemi_le_of_bound hQM_nn fun x hx y hy ↦ by
          by_cases hxy : ‖x - y‖ ≤ δ
          · let η := radialCutoff x δ (2 * δ)
            let w : E → ℝ := fun z ↦ η z * u z
            obtain ⟨hux, huy⟩ := coordHess_eq_cutoff_closedBall hδ_pos hu hxy i j
            rw [hux, huy]
            have hw_H : HasHolderBound α Set.univ (coordHess i j w) := (hloc_w x hx).2 i j
            have hle_Q : holderSemi α Set.univ (coordHess i j w) ≤ Qrhs :=
              ((Finset.single_le_sum (f := fun q ↦ holderSemi α Set.univ (coordHess i q w))
                (fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (f := fun p ↦ ∑ q, holderSemi α Set.univ (coordHess p q w))
                (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ holderSemi_nonneg α _ _)
                (Finset.mem_univ i))).trans (hloc_w x hx).1
            calc |coordHess i j w x - coordHess i j w y|
                ≤ holderSemi α Set.univ (coordHess i j w) * ‖x - y‖ ^ α :=
                  abs_sub_le_holderSemi hα hw_H (mem_univ x) (mem_univ y)
              _ ≤ (Qrhs + 2 * M₂ / δ ^ α) * ‖x - y‖ ^ α :=
                  mul_le_mul_of_nonneg_right
                    (hle_Q.trans (le_add_of_nonneg_right
                      (div_nonneg (mul_nonneg (by norm_num) hM₂_nn)
                        (Real.rpow_nonneg hδ_pos.le α))))
                    (Real.rpow_nonneg (norm_nonneg _) _)
          · push Not at hxy
            have hp : δ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hδ_pos.le hxy.le hα.le
            have hxm : x ∈ closedBall x₀ m :=
              closedBall_subset_closedBall (by dsimp [m]; linarith only [hrs]) hx
            have hym : y ∈ closedBall x₀ m :=
              closedBall_subset_closedBall (by dsimp [m]; linarith only [hrs]) hy
            calc |coordHess i j u x - coordHess i j u y|
                ≤ |coordHess i j u x| + |coordHess i j u y| := abs_sub _ _
              _ ≤ 2 * M₂ := by linarith only [hD2_m i j x hxm, hD2_m i j y hym]
              _ = 2 * M₂ / δ ^ α * δ ^ α := by field_simp [(Real.rpow_pos_of_pos hδ_pos α).ne']
              _ ≤ (Qrhs + 2 * M₂ / δ ^ α) * ‖x - y‖ ^ α :=
                  mul_le_mul (le_add_of_nonneg_left hQ_nn) hp
                    (Real.rpow_nonneg hδ_pos.le _) hQM_nn
      have hφ_le_Q : φ r ≤ (d : ℝ) ^ 2 * (Qrhs + 2 * M₂ / δ ^ α) := by
        unfold φ hessHolderSemi
        calc ∑ i : Fin d, ∑ j : Fin d, holderSemi α (closedBall x₀ r) (coordHess i j u)
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, (Qrhs + 2 * M₂ / δ ^ α) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbound_pt i j
          _ = (d : ℝ) ^ 2 * (Qrhs + 2 * M₂ / δ ^ α) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      -- Substitute `M₁, M₂, G₁, G₀` in terms of `h = ε * δ` and apply `C_tot * ε^α ≤ 1/2`!
      have hδ_inv_pow : 1 / δ ^ γ ≤ 2 ^ γ * (1 / ρ₀ ^ γ + 4 ^ γ * (s - r) ^ (-γ)) := by
        have h1 : 1 / δ ≤ 1 / ρ₀ + 4 / (s - r) := by
          dsimp [δ]
          rcases min_cases ρ₀ ((s - r) / 4) with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]; linarith [show 0 ≤ 4 / (s - r) by positivity]
          · rw [heq, show 1 / ((s - r) / 4) = 4 / (s - r) by
              have hne : s - r ≠ 0 := by linarith only [hrs]
              field_simp [hne]]
            linarith [show 0 ≤ 1 / ρ₀ by positivity]
        have hm_le : 1 / δ ≤ 2 * max (1 / ρ₀) (4 / (s - r)) := by
          linarith [le_max_left (1 / ρ₀) (4 / (s - r)), le_max_right (1 / ρ₀) (4 / (s - r))]
        have h2 : (1 / δ) ^ γ ≤ (2 * max (1 / ρ₀) (4 / (s - r))) ^ γ :=
          Real.rpow_le_rpow (by positivity) hm_le hγ_pos.le
        rw [Real.div_rpow zero_le_one hδ_pos.le, Real.one_rpow,
          Real.mul_rpow (by norm_num) (by positivity)] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rcases max_cases (1 / ρ₀) (4 / (s - r)) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq, Real.div_rpow zero_le_one hρ₀_pos.le, Real.one_rpow]
          linarith [show 0 ≤ 4 ^ γ * (s - r) ^ (-γ) by positivity]
        · rw [heq, Real.div_rpow (by norm_num) (by linarith : 0 ≤ s - r),
            Real.rpow_neg (by linarith : 0 ≤ s - r), div_eq_mul_inv]
          linarith [show 0 ≤ 1 / ρ₀ ^ γ by positivity]
      -- Combine into `φ r ≤ (1 / 2) * φ s + C_A (F + U) (s - r)^{-γ} + C_B (F + U)`
      have hfin_step :=
        schauder_combine_step hd hα hα1 hK hR hC₀_pos hMζ_pos
          hε_pos hε_le1 hδ_pos hδ_le_R hF_nn hU_nn hφs_nn hφ_le_Q
      calc φ r ≤ C_tot * ε ^ α * φ s + C_tot / ε ^ 2 * (F + U) * (1 / δ ^ γ) :=
            hfin_step.trans_eq (by dsimp only [C_tot, γ]; ring)
        _ ≤ (1 / 2 : ℝ) * φ s + C_tot / ε ^ 2 * (F + U) *
              (2 ^ γ * (1 / ρ₀ ^ γ + 4 ^ γ * (s - r) ^ (-γ))) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hε_small hφs_nn)
              (mul_le_mul_of_nonneg_left hδ_inv_pow (by positivity))
        _ = (1 / 2 : ℝ) * φ s + (C_A * (F + U)) * (s - r) ^ (-γ) + C_B * (F + U) := by
            dsimp only [C_A, C_B]; ring
  -- Apply `JohnNirenbergBMO.giaquinta_iteration_lemma`!
  have hg := giaquinta_iteration_lemma (θ := (1 / 2 : ℝ)) (γ := γ)
    (A := C_A * (F + U)) (B := C_B * (F + U)) (r₀ := R / 2) (R₀ := R)
    (by norm_num) (by norm_num) hγ_pos (by positivity) (by positivity) hφ_bd hstep
    (R / 2) ⟨le_rfl, by linarith⟩
  rw [show R - R / 2 = R / 2 by ring] at hg
  calc φ (R / 2)
      ≤ C_G * (C_A * (F + U) * (R / 2) ^ (-γ) + C_B * (F + U)) := hg
    _ = C_G * (C_A * (R / 2) ^ (-γ) + C_B) * (F + U) := by ring
    _ ≤ C_fin * (F + U) := mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hF_nn hU_nn)

/-- **Local variable-coefficient interior Schauder `C^{2,α}` estimate** assuming only
`ContDiffOn ℝ 2 u (ball x₀ R)` (no global smoothness on `ℝ^d`): extends `u` smoothly to `ℝ^d`
via `radialCutoff x₀ (3 * R / 4) (7 * R / 8)` and applies `schauder_interior_variable_coeff`
on `closedBall x₀ (2 * R / 3) ⊆ ball x₀ (3 * R / 4)`.
Adapted from [schauder1934]; differs from the cited statement in formalization scope. -/
@[main_result, cite schauder1934 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem schauder_interior_variable_coeff_local {d : ℕ} (hd : 0 < d) {α lam Lam K R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hK : 0 ≤ K) (hR : 0 < R)
    {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (ha_ell : ∀ x ∈ closedBall x₀ R, IsUniformEllipticMat lam Lam (fun i j ↦ a i j x))
    (ha_hol : ∀ i j, HasHolderBound α (closedBall x₀ R) (a i j) ∧
      holderNorm α (closedBall x₀ R) (a i j) ≤ K)
    (hb_hol : ∀ i, HasHolderBound α (closedBall x₀ R) (b i) ∧
      holderNorm α (closedBall x₀ R) (b i) ≤ K)
    (hc_hol : HasHolderBound α (closedBall x₀ R) c ∧
      holderNorm α (closedBall x₀ R) c ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 2 u (ball x₀ R) →
      (∀ i j, HasHolderBound α (closedBall x₀ (2 * R / 3)) (coordHess i j u)) →
      hessHolderSemi α (closedBall x₀ (R / 3)) u ≤
        C * (holderNorm α (closedBall x₀ (2 * R / 3)) (varEllipticOp a b c u) +
          supNormOn (closedBall x₀ (2 * R / 3)) u) := by
  set R₁ : ℝ := 2 * R / 3
  set R₂ : ℝ := 3 * R / 4
  set R₃ : ℝ := 7 * R / 8
  have hsub1 : closedBall x₀ R₁ ⊆ closedBall x₀ R :=
    closedBall_subset_closedBall (by dsimp [R₁]; linarith)
  have hnorm_sub : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      HasHolderBound α (closedBall x₀ R) f →
      HasHolderBound α (closedBall x₀ R₁) f ∧
      holderNorm α (closedBall x₀ R₁) f ≤ holderNorm α (closedBall x₀ R) f := fun {f} hf ↦ by
    obtain ⟨M, hM, hbd⟩ := hf
    have hf1 : HasHolderBound α (closedBall x₀ R₁) f :=
      ⟨M, hM, fun x hx y hy ↦ hbd x (hsub1 hx) y (hsub1 hy)⟩
    have hcont : ContinuousOn f (closedBall x₀ R) := continuousOn_of_hasHolderBound hα ⟨M, hM, hbd⟩
    have hsup_le : supNormOn (closedBall x₀ R₁) f ≤ supNormOn (closedBall x₀ R) f := by
      unfold supNormOn
      refine csSup_le_csSup
        ((isCompact_closedBall x₀ R).image_of_continuousOn hcont.abs).bddAbove
        ⟨|f x₀|, x₀, mem_closedBall_self (by dsimp [R₁]; linarith), rfl⟩
        (Set.image_mono hsub1)
    have hsemi_le : holderSemi α (closedBall x₀ R₁) f ≤ holderSemi α (closedBall x₀ R) f :=
      holderSemi_mono hα hsub1 ⟨M, hM, hbd⟩
    exact ⟨hf1, add_le_add hsup_le hsemi_le⟩
  obtain ⟨C, hC_pos, hmain⟩ := schauder_interior_variable_coeff hd hα hα1 hlam hlamLam hK
    (show 0 < R₁ by dsimp [R₁]; linarith)
    (fun x hx ↦ ha_ell x (hsub1 hx))
    (fun i j ↦ ⟨(hnorm_sub (ha_hol i j).1).1,
      (hnorm_sub (ha_hol i j).1).2.trans (ha_hol i j).2⟩)
    (fun i ↦ ⟨(hnorm_sub (hb_hol i).1).1,
      (hnorm_sub (hb_hol i).1).2.trans (hb_hol i).2⟩)
    ⟨(hnorm_sub hc_hol.1).1, (hnorm_sub hc_hol.1).2.trans hc_hol.2⟩
  refine ⟨C, hC_pos, fun u hu hu_H ↦ ?_⟩
  let η := radialCutoff x₀ R₂ R₃
  let uExt : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ η z * u z
  have hη_c2 : ContDiff ℝ 2 η := (radialCutoff_contDiff x₀ R₂ R₃).of_le (by simp)
  have huExt_c2 : ContDiff ℝ 2 uExt := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball x₀ R
    · exact hη_c2.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hgt : R₃ < ‖z - x₀‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hz
        dsimp [R₃]; linarith
      have hopen : IsOpen {p : EuclideanSpace ℝ (Fin d) | R₃ < ‖p - x₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : uExt =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with p hp
        dsimp [uExt, η]
        rw [radialCutoff_eq_zero ⟨by dsimp [R₂]; linarith, by dsimp [R₂, R₃]; linarith⟩
          hp.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have heq_ball : ∀ z ∈ ball x₀ R₂, uExt z = u z := fun z hz ↦ by
    dsimp [uExt, η]
    rw [radialCutoff_eq_one ⟨by dsimp [R₂]; linarith, by dsimp [R₂, R₃]; linarith⟩
      (ball_subset_closedBall hz), one_mul]
  have hd1_eq : ∀ j z, z ∈ ball x₀ R₂ → coordDeriv j uExt z = coordDeriv j u z := fun j z hz ↦ by
    have hev : uExt =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds hz] with p hp; exact heq_ball p hp
    change fderiv ℝ uExt z (stdBasis d j) = fderiv ℝ u z (stdBasis d j)
    rw [hev.fderiv_eq]
  have hd2_eq : ∀ i j z, z ∈ ball x₀ R₂ → coordHess i j uExt z = coordHess i j u z :=
    fun i j z hz ↦ by
      have hev : coordDeriv j uExt =ᶠ[𝓝 z] coordDeriv j u := by
        filter_upwards [isOpen_ball.mem_nhds hz] with p hp; exact hd1_eq j p hp
      change fderiv ℝ (coordDeriv j uExt) z (stdBasis d i) = _
      rw [hev.fderiv_eq]; rfl
  have hsub12 : closedBall x₀ R₁ ⊆ ball x₀ R₂ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    dsimp [R₁, R₂] at hz ⊢; linarith
  have huExt_H : ∀ i j, HasHolderBound α (closedBall x₀ R₁) (coordHess i j uExt) := fun i j ↦ by
    obtain ⟨M, hM, hbd⟩ := hu_H i j
    refine ⟨M, hM, fun x hx y hy ↦ ?_⟩
    rw [hd2_eq i j x (hsub12 hx), hd2_eq i j y (hsub12 hy)]
    exact hbd x hx y hy
  have hres := hmain uExt huExt_c2 huExt_H
  have hR_half : R₁ / 2 = R / 3 := by dsimp [R₁]; ring
  rw [hR_half] at hres
  have hsub_h2 : closedBall x₀ (R / 3) ⊆ ball x₀ R₂ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    dsimp [R₂]; linarith
  have hlhs_eq : hessHolderSemi α (closedBall x₀ (R / 3)) u =
      hessHolderSemi α (closedBall x₀ (R / 3)) uExt := by
    unfold hessHolderSemi holderSemi
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext q; constructor <;>
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      refine ⟨x, hx, y, hy, hxy, ?_⟩
      simp [hd2_eq i j x (hsub_h2 hx), hd2_eq i j y (hsub_h2 hy)]
  have hsup_eq : supNormOn (closedBall x₀ R₁) uExt = supNormOn (closedBall x₀ R₁) u := by
    unfold supNormOn; congr 1; ext t; constructor <;>
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [heq_ball x (hsub12 hx)]⟩
  have hLop_eq : ∀ x ∈ closedBall x₀ R₁,
      varEllipticOp a b c uExt x = varEllipticOp a b c u x := fun x hx ↦ by
    unfold varEllipticOp
    simp_rw [hd2_eq _ _ x (hsub12 hx), hd1_eq _ x (hsub12 hx), heq_ball x (hsub12 hx)]
  have hnorm_eq : holderNorm α (closedBall x₀ R₁) (varEllipticOp a b c uExt) =
      holderNorm α (closedBall x₀ R₁) (varEllipticOp a b c u) := by
    unfold holderNorm supNormOn holderSemi
    congr 1
    · congr 1; ext t; constructor <;>
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [hLop_eq x hx]⟩
    · congr 1; ext q; constructor <;>
      · rintro ⟨x, hx, y, hy, hxy, rfl⟩
        exact ⟨x, hx, y, hy, hxy, by simp [hLop_eq x hx, hLop_eq y hy]⟩
  rwa [hlhs_eq, ← hsup_eq, ← hnorm_eq]

/-- **Full interior `C^{2,α}` Schauder norm estimate (local `ContDiffOn` version)**:
bounds `‖u‖_{C⁰} + ‖Du‖_{C⁰} + [Du]_{C^{0,α}} + ‖D²u‖_{C⁰} + [D²u]_{C^{0,α}}` on
`closedBall x₀ (R / 4)` by `C * (‖Lu‖_{C^{0,α}(B_{2R/3})} + ‖u‖_{C⁰(B_{2R/3})})`,
combining `schauder_interior_variable_coeff_local` with `interp_ball_C2alpha`.
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem schauder_interior_variable_coeff_full {d : ℕ} (hd : 0 < d) {α lam Lam K R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hK : 0 ≤ K) (hR : 0 < R)
    {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (ha_ell : ∀ x ∈ closedBall x₀ R, IsUniformEllipticMat lam Lam (fun i j ↦ a i j x))
    (ha_hol : ∀ i j, HasHolderBound α (closedBall x₀ R) (a i j) ∧
      holderNorm α (closedBall x₀ R) (a i j) ≤ K)
    (hb_hol : ∀ i, HasHolderBound α (closedBall x₀ R) (b i) ∧
      holderNorm α (closedBall x₀ R) (b i) ≤ K)
    (hc_hol : HasHolderBound α (closedBall x₀ R) c ∧
      holderNorm α (closedBall x₀ R) c ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 2 u (ball x₀ R) →
      (∀ i j, HasHolderBound α (closedBall x₀ (2 * R / 3)) (coordHess i j u)) →
      supNormOn (closedBall x₀ (R / 4)) u +
        gradSupNorm (closedBall x₀ (R / 4)) u +
        gradHolderSemi α (closedBall x₀ (R / 4)) u +
        hessSupNorm (closedBall x₀ (R / 4)) u +
        hessHolderSemi α (closedBall x₀ (R / 4)) u ≤
        C * (holderNorm α (closedBall x₀ (2 * R / 3)) (varEllipticOp a b c u) +
          supNormOn (closedBall x₀ (2 * R / 3)) u) := by
  obtain ⟨C₀, hC₀_pos, hloc⟩ :=
    schauder_interior_variable_coeff_local hd hα hα1 hlam hlamLam hK hR
      ha_ell ha_hol hb_hol hc_hol
  set h : ℝ := R / 12
  have hh_pos : 0 < h := by dsimp [h]; linarith
  set C₁ : ℝ := 24 / h
  set C₂ : ℝ := 2 * h ^ (1 + α)
  set C₃ : ℝ := 192 / h ^ 2
  set C₄ : ℝ := 5 * h ^ α
  set C₅ : ℝ := 2 / h ^ α * C₁ + (d : ℝ) * h ^ (1 - α) * C₃
  set C₆ : ℝ := 2 / h ^ α * C₂ + (d : ℝ) * h ^ (1 - α) * C₄
  set C_tot : ℝ := max 1 (1 + (d : ℝ) * C₁ + (d : ℝ) * C₅ + (d : ℝ) ^ 2 * C₃ +
    ((d : ℝ) * C₂ + (d : ℝ) * C₆ + (d : ℝ) ^ 2 * C₄ + 1) * C₀)
  refine ⟨C_tot, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu hu_H ↦ ?_⟩
  set U : ℝ := supNormOn (closedBall x₀ (2 * R / 3)) u
  set F : ℝ := holderNorm α (closedBall x₀ (2 * R / 3)) (varEllipticOp a b c u)
  set H₀ : ℝ := hessHolderSemi α (closedBall x₀ (R / 3)) u
  have hU_nn : 0 ≤ U := supNormOn_nonneg _ _
  have hF_nn : 0 ≤ F := holderNorm_nonneg _ _ _
  have hH₀_nn : 0 ≤ H₀ := hessHolderSemi_nonneg _ _ _
  have hH₀_le : H₀ ≤ C₀ * (F + U) := hloc u hu hu_H
  -- Smooth cutoff extension agreeing with `u` on `ball x₀ (R / 2) ⊇ closedBall x₀ (R / 3)`
  let η := radialCutoff x₀ (R / 2) (2 * R / 3)
  let uExt : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ η z * u z
  have hη_c2 : ContDiff ℝ 2 η := (radialCutoff_contDiff x₀ (R / 2) (2 * R / 3)).of_le (by simp)
  have huExt_c2 : ContDiff ℝ 2 uExt := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball x₀ R
    · exact hη_c2.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hgt : 2 * R / 3 < ‖z - x₀‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hz; linarith
      have hopen : IsOpen {p : EuclideanSpace ℝ (Fin d) | 2 * R / 3 < ‖p - x₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : uExt =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with p hp
        dsimp [uExt, η]
        rw [radialCutoff_eq_zero ⟨by linarith, by linarith⟩ hp.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have heq_b : ∀ z ∈ ball x₀ (R / 2), uExt z = u z := fun z hz ↦ by
    dsimp [uExt, η]
    rw [radialCutoff_eq_one ⟨by linarith, by linarith⟩ (ball_subset_closedBall hz), one_mul]
  have hd1_eq : ∀ j z, z ∈ ball x₀ (R / 2) → coordDeriv j uExt z = coordDeriv j u z :=
    fun j z hz ↦ by
      have hev : uExt =ᶠ[𝓝 z] u := by
        filter_upwards [isOpen_ball.mem_nhds hz] with p hp; exact heq_b p hp
      change fderiv ℝ uExt z (stdBasis d j) = fderiv ℝ u z (stdBasis d j)
      rw [hev.fderiv_eq]
  have hd2_eq : ∀ i j z, z ∈ ball x₀ (R / 2) → coordHess i j uExt z = coordHess i j u z :=
    fun i j z hz ↦ by
      have hev : coordDeriv j uExt =ᶠ[𝓝 z] coordDeriv j u := by
        filter_upwards [isOpen_ball.mem_nhds hz] with p hp; exact hd1_eq j p hp
      change fderiv ℝ (coordDeriv j uExt) z (stdBasis d i) = _
      rw [hev.fderiv_eq]; rfl
  have hsub3 : closedBall x₀ (R / 3) ⊆ ball x₀ (R / 2) := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]; linarith
  have hsub43 : closedBall x₀ (R / 4) ⊆ closedBall x₀ (R / 3) :=
    closedBall_subset_closedBall (by linarith)
  have hsub32 : closedBall x₀ (R / 3) ⊆ closedBall x₀ (2 * R / 3) :=
    closedBall_subset_closedBall (by linarith)
  have hsub42 : closedBall x₀ (R / 4) ⊆ closedBall x₀ (2 * R / 3) :=
    hsub43.trans hsub32
  have hu_cont2 : ContinuousOn u (closedBall x₀ (2 * R / 3)) :=
    (hu.continuousOn).mono fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm]; linarith
  have hU_bd : ∀ y ∈ closedBall x₀ (R / 3), |uExt y| ≤ U := fun y hy ↦ by
    rw [heq_b y (hsub3 hy)]
    exact le_csSup ((isCompact_closedBall x₀ (2 * R / 3)).image_of_continuousOn
      hu_cont2.abs).bddAbove ⟨y, hsub32 hy, rfl⟩
  have hH_bd : ∀ i j y z, y ∈ closedBall x₀ (R / 3) → z ∈ closedBall x₀ (R / 3) →
      |coordHess i j uExt y - coordHess i j uExt z| ≤ H₀ * ‖y - z‖ ^ α := fun i j y z hy hz ↦ by
    rw [hd2_eq i j y (hsub3 hy), hd2_eq i j z (hsub3 hz)]
    have hbij : HasHolderBound α (closedBall x₀ (R / 3)) (coordHess i j u) := by
      obtain ⟨M, hM, hbd⟩ := hu_H i j
      exact ⟨M, hM, fun p hp q hq ↦ hbd p (hsub32 hp) q (hsub32 hq)⟩
    have hle : holderSemi α (closedBall x₀ (R / 3)) (coordHess i j u) ≤ H₀ :=
      (Finset.single_le_sum (f := fun q ↦ holderSemi α (closedBall x₀ (R / 3)) (coordHess i q u))
        (fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun p ↦ ∑ q, holderSemi α (closedBall x₀ (R / 3)) (coordHess p q u))
        (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ holderSemi_nonneg α _ _) (Finset.mem_univ i))
    exact (abs_sub_le_holderSemi hα hbij hy hz).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))
  have hinterp := interp_ball_C2alpha (x₀ := x₀) (r := R / 4) (s := R / 3) hh_pos
    (by dsimp [h]; linarith) hα hU_nn hH₀_nn huExt_c2 hU_bd hH_bd
  set M₁ : ℝ := C₁ * U + C₂ * H₀
  set M₂ : ℝ := C₃ * U + C₄ * H₀
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hD1_pt : ∀ j x, x ∈ closedBall x₀ (R / 4) → |coordDeriv j u x| ≤ M₁ := fun j x hx ↦ by
    rw [← hd1_eq j x (hsub3 (hsub43 hx))]
    exact (hinterp.1 j x hx).trans_eq (by dsimp [M₁, C₁, C₂]; ring)
  have hD2_pt : ∀ i j x, x ∈ closedBall x₀ (R / 4) → |coordHess i j u x| ≤ M₂ := fun i j x hx ↦ by
    rw [← hd2_eq i j x (hsub3 (hsub43 hx))]
    exact (hinterp.2 i j x hx).trans_eq (by dsimp [M₂, C₃, C₄]; ring)
  have hsup_u : supNormOn (closedBall x₀ (R / 4)) u ≤ U :=
    csSup_le_csSup
      ((isCompact_closedBall x₀ (2 * R / 3)).image_of_continuousOn hu_cont2.abs).bddAbove
      ⟨|u x₀|, x₀, mem_closedBall_self (by linarith), rfl⟩ (Set.image_mono hsub42)
  have hgsup : gradSupNorm (closedBall x₀ (R / 4)) u ≤ (d : ℝ) * M₁ := by
    unfold gradSupNorm
    calc ∑ j : Fin d, supNormOn (closedBall x₀ (R / 4)) (coordDeriv j u)
        ≤ ∑ _j : Fin d, M₁ := Finset.sum_le_sum fun j _ ↦
          csSup_le ⟨|coordDeriv j u x₀|, x₀, mem_closedBall_self (by linarith), rfl⟩
            fun _ ⟨x, hx, he⟩ ↦ he ▸ hD1_pt j x hx
      _ = (d : ℝ) * M₁ := by simp
  have hhsup : hessSupNorm (closedBall x₀ (R / 4)) u ≤ (d : ℝ) ^ 2 * M₂ := by
    unfold hessSupNorm
    calc ∑ i : Fin d, ∑ j : Fin d, supNormOn (closedBall x₀ (R / 4)) (coordHess i j u)
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, M₂ := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦
            csSup_le ⟨|coordHess i j u x₀|, x₀, mem_closedBall_self (by linarith), rfl⟩
              fun _ ⟨x, hx, he⟩ ↦ he ▸ hD2_pt i j x hx
      _ = (d : ℝ) ^ 2 * M₂ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hghol : gradHolderSemi α (closedBall x₀ (R / 4)) u ≤
      (d : ℝ) * (C₅ * U + C₆ * H₀) := by
    unfold gradHolderSemi
    have hpt_bd : ∀ j : Fin d, holderSemi α (closedBall x₀ (R / 4)) (coordDeriv j u) ≤
        C₅ * U + C₆ * H₀ := fun j ↦ by
      refine holderSemi_le_of_bound (by positivity) fun x hx y hy ↦ ?_
      rw [← hd1_eq j x (hsub3 (hsub43 hx)), ← hd1_eq j y (hsub3 (hsub43 hy))]
      have h0 := holder_le_interp_ball hα hα1 hh_pos hM₁_nn hM₂_nn
        ((contDiff_coordDeriv (m := 1) huExt_c2 j).differentiable (by norm_num))
        (fun w hw ↦ by rw [hd1_eq j w (hsub3 (hsub43 hw))]; exact hD1_pt j w hw)
        (fun k w hw ↦ by
          change |coordHess k j uExt w| ≤ M₂
          rw [hd2_eq k j w (hsub3 (hsub43 hw))]; exact hD2_pt k j w hw)
        hx hy
      exact h0.trans_eq (by dsimp [M₁, M₂, C₅, C₆]; ring)
    calc ∑ j : Fin d, holderSemi α (closedBall x₀ (R / 4)) (coordDeriv j u)
        ≤ ∑ _j : Fin d, (C₅ * U + C₆ * H₀) := Finset.sum_le_sum fun j _ ↦ hpt_bd j
      _ = (d : ℝ) * (C₅ * U + C₆ * H₀) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhhol : hessHolderSemi α (closedBall x₀ (R / 4)) u ≤ H₀ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      holderSemi_mono hα hsub43 (by
        obtain ⟨M, hM, hbd⟩ := hu_H i j
        exact ⟨M, hM, fun p hp q hq ↦ hbd p (hsub32 hp) q (hsub32 hq)⟩)
  have hsum_le : supNormOn (closedBall x₀ (R / 4)) u +
      gradSupNorm (closedBall x₀ (R / 4)) u +
      gradHolderSemi α (closedBall x₀ (R / 4)) u +
      hessSupNorm (closedBall x₀ (R / 4)) u +
      hessHolderSemi α (closedBall x₀ (R / 4)) u ≤
      (1 + (d : ℝ) * C₁ + (d : ℝ) * C₅ + (d : ℝ) ^ 2 * C₃) * U +
      ((d : ℝ) * C₂ + (d : ℝ) * C₆ + (d : ℝ) ^ 2 * C₄ + 1) * H₀ := by
    dsimp [M₁, M₂] at hgsup hhsup
    linarith only [hsup_u, hgsup, hghol, hhsup, hhhol]
  have hcoeff_nn : 0 ≤ (d : ℝ) * C₂ + (d : ℝ) * C₆ + (d : ℝ) ^ 2 * C₄ + 1 := by positivity
  have hcoeffU_nn : 0 ≤ 1 + (d : ℝ) * C₁ + (d : ℝ) * C₅ + (d : ℝ) ^ 2 * C₃ := by positivity
  calc supNormOn (closedBall x₀ (R / 4)) u +
        gradSupNorm (closedBall x₀ (R / 4)) u +
        gradHolderSemi α (closedBall x₀ (R / 4)) u +
        hessSupNorm (closedBall x₀ (R / 4)) u +
        hessHolderSemi α (closedBall x₀ (R / 4)) u
      ≤ (1 + (d : ℝ) * C₁ + (d : ℝ) * C₅ + (d : ℝ) ^ 2 * C₃) * (F + U) +
        ((d : ℝ) * C₂ + (d : ℝ) * C₆ + (d : ℝ) ^ 2 * C₄ + 1) * (C₀ * (F + U)) := by
          refine hsum_le.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hH₀_le hcoeff_nn))
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hF_nn) hcoeffU_nn
    _ = (1 + (d : ℝ) * C₁ + (d : ℝ) * C₅ + (d : ℝ) ^ 2 * C₃ +
          ((d : ℝ) * C₂ + (d : ℝ) * C₆ + (d : ℝ) ^ 2 * C₄ + 1) * C₀) * (F + U) := by ring
    _ ≤ C_tot * (F + U) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hF_nn hU_nn)

end VariableCoeffSchauder

section AlphaZeroSharpness

/-- **Sharpness of Schauder estimates at `α = 0`**:
for every constant `C : ℝ`, there exists `u ∈ 𝓢(ℝ², ℝ)` with finite `‖Δu‖_{L^∞}` such that
`C * ‖Δu‖_{L^∞} < ‖D₀ D₁ u‖_{L^∞}` (reusing `calderon_zygmund_hessian_Linfty_fails`).
Adapted from [gilbargtrudinger2001]; differs from the cited statement in formalization scope. -/
@[main_result, cite gilbargtrudinger2001 "Section 6.3 (Energy estimates)" (relation := adapted)]
theorem schauder_alpha_zero_fails :
    ∀ C : ℝ, ∃ u : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
      eLpNorm (schwartzLaplacianReal u) ⊤ volume < ⊤ ∧
      ENNReal.ofReal C * eLpNorm (schwartzLaplacianReal u) ⊤ volume <
        eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume :=
  calderon_zygmund_hessian_Linfty_fails

end AlphaZeroSharpness

end OptimizationDynamics.PDE.Elliptic.SchauderC2Alpha
