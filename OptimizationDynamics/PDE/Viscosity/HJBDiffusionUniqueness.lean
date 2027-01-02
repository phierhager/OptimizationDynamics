/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.Viscosity.AlexandrovCrandallIshii
public import OptimizationDynamics.PDE.Viscosity.SecondOrderParabolic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.PDE.Viscosity.GeneralParabolicCrandallIshii

/-!
# Unconditional `d`-D Controlled-Diffusion HJB & Isaacs PDE Comparison and Uniqueness

This module applies `GeneralParabolicCrandallIshii.parabolic_comparison_no_hCI_usc` to prove
**completely unconditional** (zero `hCI`, zero `C^{1,1}`, zero semiconvexity, zero strict
properness `γ > 0`!) comparison and uniqueness theorems for:

1. **Exact CIL Eq. (3.17) Frobenius trace inequality (`cil_frobenius_trace_le`):**
   - For any `X, Y : Matrix (Fin n) (Fin n) ℝ` satisfying
     `fromBlocks X 0 0 (-Y) ⪯
       fromBlocks ((2 * α) • 1) (-((2 * α) • 1)) (-((2 * α) • 1)) ((2 * α) • 1)`
     and any rectangular diffusion matrices `σ₁, σ₂ : Matrix (Fin n) (Fin m) ℝ`:
     `trace(σ₁ * σ₁ᵀ * X) - trace(σ₂ * σ₂ᵀ * Y) ≤ (2 * α) * frobSq (σ₁ - σ₂)`.
2. **Controlled-Diffusion Hamilton–Jacobi–Bellman PDE (Fleming–Soner 2006 Ch. V; CIL 1992 §9):**
   - `hjbDiffOp σ b ℓ t x _ p X := - sSup { ½ tr(σ σᵀ X) + ⟨b, p⟩ + ℓ | a : A }`.
   - `hjbDiffOp_isProper`, `hjbDiffOp_isDegenerateElliptic`, `hjbDiffOp_continuous`,
     `diffTerm_cil_diff_le`, **`hjb_diffusion_comparison_uncond`**, and
     **`hjb_diffusion_uniqueness_uncond`**.
3. **Second-Order Zero-Sum Stochastic Differential Game Isaacs PDEs (Fleming–Souganidis 1989):**
   - Lower Isaacs operator `isaacsLowerOp` (`- inf_b sup_a { ... }`) and upper Isaacs operator
     `isaacsUpperOp` (`- sup_a inf_b { ... }`).
   - **`isaacs_lower_comparison_uncond`**, **`isaacs_upper_comparison_uncond`**, and
     **`isaacs_diffusion_uniqueness_uncond`**.

## References

* [crandallishii1992], Section 3 (Eq. (3.17)) and Sections 8–9.
* [flemingsoner2006], Chapter V (Controlled diffusions and viscosity solutions).
* [evans2010], Chapter 10.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset
open scoped BigOperators

section FrobeniusAndCIL

variable {n m : ℕ}

/-- Squared Frobenius norm `∑_{i, j} A_{i, j}²` of an `n × m` real matrix. -/
def frobSq (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2

theorem frobSq_nonneg (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobSq_sub_comm (A B : Matrix (Fin n) (Fin m) ℝ) : frobSq (A - B) = frobSq (B - A) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.sub_apply]; ring

/-- Trace identity: `trace (σ * σᵀ * X) = ∑_k (col k σ) ⬝ᵥ X.mulVec (col k σ)`. -/
theorem trace_mul_transpose_mul (σ : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (σ * σᵀ * X) =
      ∑ k : Fin m, dotProduct (fun i : Fin n ↦ σ i k) (X.mulVec (fun i : Fin n ↦ σ i k)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, σ i k * σ j k * X j i
      = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n, σ i k * σ j k * X j i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, σ i k * σ j k * X j i := Finset.sum_comm
    _ = ∑ k : Fin m, ∑ j : Fin n, ∑ i : Fin n, σ i k * σ j k * X j i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, ∑ j : Fin n, ∑ i : Fin n, σ j k * (X j i * σ i k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Crandall–Ishii–Lions Eq. (3.17) Frobenius trace inequality:**
for any `α : ℝ`, any symmetric-block-dominated pair `X, Y : Matrix (Fin n) (Fin n) ℝ`, and any
rectangular diffusion matrices `σ₁, σ₂ : Matrix (Fin n) (Fin m) ℝ`,
`trace (σ₁ * σ₁ᵀ * X) - trace (σ₂ * σ₂ᵀ * Y) ≤ (2 * α) * frobSq (σ₁ - σ₂)`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Equation (3.17), Frobenius trace bound from the Crandall–Ishii matrix inequality"
  (relation := adapted)]
theorem cil_frobenius_trace_le {α : ℝ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (σ₁ σ₂ : Matrix (Fin n) (Fin m) ℝ)
    (hblk : (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-((2 * α) • 1))
        (-((2 * α) • 1)) ((2 * α) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef) :
    Matrix.trace (σ₁ * σ₁ᵀ * X) - Matrix.trace (σ₂ * σ₂ᵀ * Y) ≤ (2 * α) * frobSq (σ₁ - σ₂) := by
  rw [trace_mul_transpose_mul, trace_mul_transpose_mul, ← Finset.sum_sub_distrib]
  have hfrob : frobSq (σ₁ - σ₂) = ∑ k : Fin m, euclSq (fun i ↦ σ₁ i k - σ₂ i k) := by
    unfold frobSq euclSq dotProduct; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.sub_apply]; ring
  rw [hfrob, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let ξ : Fin n → ℝ := fun i ↦ σ₁ i k
  let η : Fin n → ℝ := fun i ↦ σ₂ i k
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim ξ η)
  have hbeval : ∀ (P Q R S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
      dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
      dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
        dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S a b ↦ by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mulVec,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      mul_add, Finset.sum_add_distrib]; ring
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hbeval, hbeval] at h
  simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul] at h
  have hsq : euclSq (ξ - η) = dotProduct ξ ξ - 2 * dotProduct ξ η + dotProduct η η := by
    simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : dotProduct η ξ = dotProduct ξ η := dotProduct_comm _ _
  have hdiff : dotProduct ξ (X.mulVec ξ) - dotProduct η (Y.mulVec η) ≤
      (2 * α) * euclSq (ξ - η) := by
    rw [hsq]; rw [hc] at h; linarith
  exact hdiff

/-- **Degenerate ellipticity of `trace (σ * σᵀ * X)`** (for any `n × m` matrix `σ`). -/
theorem trace_mul_transpose_mul_mono (σ : Matrix (Fin n) (Fin m) ℝ)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hXY : (Y - X).PosSemidef) :
    Matrix.trace (σ * σᵀ * X) ≤ Matrix.trace (σ * σᵀ * Y) := by
  rw [trace_mul_transpose_mul, trace_mul_transpose_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXY).2 (fun i ↦ σ i k)
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h; linarith

private theorem sSup_sub_sSup_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {C : ℝ}
    (_hf : BddAbove (range f)) (hg : BddAbove (range g)) (hfg : ∀ i, f i - g i ≤ C) :
    sSup (range f) - sSup (range g) ≤ C := by
  have h1 : sSup (range f) ≤ sSup (range g) + C := by
    refine csSup_le (range_nonempty f) ?_
    rintro _ ⟨i, rfl⟩
    linarith [hfg i, le_csSup hg ⟨i, rfl⟩]
  linarith

private theorem abs_sSup_sub_sSup_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {C : ℝ}
    (hf : BddAbove (range f)) (hg : BddAbove (range g)) (hfg : ∀ i, |f i - g i| ≤ C) :
    |sSup (range f) - sSup (range g)| ≤ C :=
  abs_le.mpr ⟨by
      have := sSup_sub_sSup_le hg hf fun i ↦ by linarith [(abs_le.mp (hfg i)).1]
      linarith,
    sSup_sub_sSup_le hf hg fun i ↦ (abs_le.mp (hfg i)).2⟩

private theorem sInf_sub_sInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {C : ℝ}
    (hf : BddBelow (range f)) (_hg : BddBelow (range g)) (hfg : ∀ i, f i - g i ≤ C) :
    sInf (range f) - sInf (range g) ≤ C := by
  have h1 : sInf (range f) - C ≤ sInf (range g) :=
    le_csInf (range_nonempty g) (by rintro _ ⟨i, rfl⟩; linarith [hfg i, csInf_le hf ⟨i, rfl⟩])
  linarith

private theorem abs_sInf_sub_sInf_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {C : ℝ}
    (hf : BddBelow (range f)) (hg : BddBelow (range g)) (hfg : ∀ i, |f i - g i| ≤ C) :
    |sInf (range f) - sInf (range g)| ≤ C :=
  abs_le.mpr ⟨by
      have := sInf_sub_sInf_le hg hf fun i ↦ by linarith [(abs_le.mp (hfg i)).1]
      linarith,
    sInf_sub_sInf_le hf hg fun i ↦ (abs_le.mp (hfg i)).2⟩

/-- Helper converting a bound in terms of `|t - t₀| + ‖x - x₀‖₂ + ‖p - p₀‖₂ + ‖X - X₀‖_F` into
`ContinuousAt` on the product topology `ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix`. -/
private theorem continuousAt_of_modulus_bound
    {F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {q₀ : ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ} (_hK : 0 < K)
    (hbd : ∀ q : ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ,
      |F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 -
        F q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2.1 q₀.2.2.2.2| ≤
      K * (|q.1 - q₀.1| + euclNorm (q.2.1 - q₀.2.1) + euclNorm (q.2.2.2.1 - q₀.2.2.2.1) +
        Real.sqrt (frobSq (q.2.2.2.2 - q₀.2.2.2.2)))) :
    ContinuousAt
      (fun q : ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) q₀ := by
  have hcont_d : Continuous
      fun q : ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
      |q.1 - q₀.1| + euclNorm (q.2.1 - q₀.2.1) + euclNorm (q.2.2.2.1 - q₀.2.2.2.1) +
        Real.sqrt (frobSq (q.2.2.2.2 - q₀.2.2.2.2)) := by
    unfold euclNorm euclSq dotProduct frobSq; fun_prop
  have h0 : |q₀.1 - q₀.1| + euclNorm (q₀.2.1 - q₀.2.1) + euclNorm (q₀.2.2.2.1 - q₀.2.2.2.1) +
      Real.sqrt (frobSq (q₀.2.2.2.2 - q₀.2.2.2.2)) = 0 := by simp [euclNorm, euclSq, frobSq]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun q ↦ hbd q) ?_
  have ht := (hcont_d.tendsto q₀).const_mul K
  rw [h0, mul_zero] at ht
  exact ht

end FrobeniusAndCIL

section ControlledDiffusionHJB

variable {n m : ℕ} {A : Type*}

/-- Uniform space-time boundedness and Lipschitz regularity for controlled-diffusion data. -/
structure DiffusionData (σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → ℝ) : Type where
  /-- Uniform bound on the diffusion coefficient `σ`. -/
  Mσ : ℝ
  /-- Uniform bound on the drift coefficient `b`. -/
  Mb : ℝ
  /-- Uniform bound on the running cost `ℓ`. -/
  Mℓ : ℝ
  /-- Lipschitz constant of the diffusion coefficient `σ`. -/
  Lσ : ℝ
  /-- Lipschitz constant of the drift coefficient `b`. -/
  Lb : ℝ
  /-- Lipschitz constant of the running cost `ℓ`. -/
  Lℓ : ℝ
  hMσ : 0 ≤ Mσ
  hMb : 0 ≤ Mb
  hMℓ : 0 ≤ Mℓ
  hLσ : 0 ≤ Lσ
  hLb : 0 ≤ Lb
  hLℓ : 0 ≤ Lℓ
  σ_bd : ∀ t x a, frobSq (σ t x a) ≤ Mσ ^ 2
  b_bd : ∀ t x a, euclNorm (b t x a) ≤ Mb
  ℓ_bd : ∀ t x a, |ℓ t x a| ≤ Mℓ
  σ_lip : ∀ t s x y a, frobSq (σ t x a - σ s y a) ≤ Lσ ^ 2 * (|t - s| + euclNorm (x - y)) ^ 2
  b_lip : ∀ t s x y a, euclNorm (b t x a - b s y a) ≤ Lb * (|t - s| + euclNorm (x - y))
  ℓ_lip : ∀ t s x y a, |ℓ t x a - ℓ s y a| ≤ Lℓ * (|t - s| + euclNorm (x - y))

/-- Controlled-diffusion pointwise Hamiltonian term
`½ tr(σ(t, x, a) σ(t, x, a)ᵀ X) + ⟨b(t, x, a), p⟩ + ℓ(t, x, a)`. -/
noncomputable def diffTerm (σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (a : A) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (σ t x a * (σ t x a)ᵀ * X) +
    dotProduct (b t x a) p + ℓ t x a

/-- Controlled-diffusion HJB operator in CIL convention `u_t + hjbDiffOp ... = 0`, i.e.,
`hjbDiffOp t x r p X = - sup_{a ∈ A} { ½ tr(σ σᵀ X) + ⟨b, p⟩ + ℓ }`. -/
noncomputable def hjbDiffOp (σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (_r : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -sSup (range (diffTerm σ b ℓ t x p X))

private theorem quadForm_abs_le_frob (X : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    |dotProduct u (X.mulVec v)| ≤ euclNorm u * euclNorm v * Real.sqrt (frobSq X) := by
  have h1 := abs_dotProduct_le_euclNorm u (X.mulVec v)
  have h2 : euclSq (X.mulVec v) ≤ frobSq X * euclSq v := by
    unfold euclSq dotProduct mulVec frobSq; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j ↦ X i j) v
    calc (∑ j : Fin n, X i j * v j) * (∑ j : Fin n, X i j * v j)
        = (∑ j : Fin n, X i j * v j) ^ 2 := by ring
      _ ≤ (∑ j : Fin n, (X i j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := hcs
      _ = (∑ j : Fin n, (X i j) ^ 2) * (∑ j : Fin n, v j * v j) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : euclNorm (X.mulVec v) ≤ Real.sqrt (frobSq X) * euclNorm v := by
    unfold euclNorm; exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_mul (frobSq_nonneg X) _)
  nlinarith [euclNorm_nonneg u, euclNorm_nonneg v, Real.sqrt_nonneg (frobSq X)]

private theorem trace_mul_transpose_mul_abs_le {σ : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} {Mσ : ℝ} (hσ : frobSq σ ≤ Mσ ^ 2) :
    |Matrix.trace (σ * σᵀ * X)| ≤ Mσ ^ 2 * Real.sqrt (frobSq X) := by
  rw [trace_mul_transpose_mul]
  calc |∑ k : Fin m, dotProduct (fun i ↦ σ i k) (X.mulVec fun i ↦ σ i k)|
      ≤ ∑ k : Fin m, |dotProduct (fun i ↦ σ i k) (X.mulVec fun i ↦ σ i k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin m, euclSq (fun i ↦ σ i k) * Real.sqrt (frobSq X) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h := quadForm_abs_le_frob X (fun i ↦ σ i k) (fun i ↦ σ i k)
          rw [← euclNorm_sq]; nlinarith
    _ = frobSq σ * Real.sqrt (frobSq X) := by
        rw [← Finset.sum_mul]; congr 1
        unfold frobSq euclSq dotProduct; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Mσ ^ 2 * Real.sqrt (frobSq X) := mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg _)

private theorem diffTerm_bdd {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ) (t : ℝ) (x p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (range (diffTerm σ b ℓ t x p X)) ∧ BddBelow (range (diffTerm σ b ℓ t x p X)) := by
  set B := (1 / 2 : ℝ) * (hD.Mσ ^ 2 * Real.sqrt (frobSq X)) + hD.Mb * euclNorm p + hD.Mℓ
  have hbd : ∀ a, |diffTerm σ b ℓ t x p X a| ≤ B := fun a ↦ by
    dsimp [diffTerm]
    have h1 : |(1 / 2 : ℝ) * Matrix.trace (σ t x a * (σ t x a)ᵀ * X)| ≤
        (1 / 2 : ℝ) * (hD.Mσ ^ 2 * Real.sqrt (frobSq X)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (trace_mul_transpose_mul_abs_le (hD.σ_bd t x a))
        (by norm_num)
    have h2 : |dotProduct (b t x a) p| ≤ hD.Mb * euclNorm p :=
      (abs_dotProduct_le_euclNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hD.b_bd t x a) (euclNorm_nonneg _))
    have h3 := hD.ℓ_bd t x a
    dsimp [B]
    linarith [abs_add_le ((1 / 2 : ℝ) * Matrix.trace (σ t x a * (σ t x a)ᵀ * X) +
        dotProduct (b t x a) p) (ℓ t x a),
      abs_add_le ((1 / 2 : ℝ) * Matrix.trace (σ t x a * (σ t x a)ᵀ * X))
        (dotProduct (b t x a) p)]
  exact ⟨⟨B, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (hbd a)).2⟩,
    ⟨-B, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (hbd a)).1⟩⟩

private theorem diffTerm_diff_abs_le {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ) (t s : ℝ) (x y p q : Fin n → ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (a : A) :
    |diffTerm σ b ℓ t x p X a - diffTerm σ b ℓ s y q Y a| ≤
      (1 / 2 : ℝ) * (hD.Mσ ^ 2 * Real.sqrt (frobSq (X - Y)) +
        2 * hD.Mσ * (hD.Lσ * (|t - s| + euclNorm (x - y))) * Real.sqrt (frobSq Y)) +
      hD.Mb * euclNorm (p - q) + hD.Lb * (|t - s| + euclNorm (x - y)) * euclNorm q +
      hD.Lℓ * (|t - s| + euclNorm (x - y)) := by
  set d := |t - s| + euclNorm (x - y)
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (euclNorm_nonneg _)
  have htr_id : Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
      Matrix.trace (σ s y a * (σ s y a)ᵀ * Y) =
      Matrix.trace (σ t x a * (σ t x a)ᵀ * (X - Y)) +
      ∑ k : Fin m,
        (dotProduct ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k))
          (Y.mulVec fun i ↦ σ t x a i k) +
         dotProduct (fun i ↦ σ s y a i k)
          (Y.mulVec ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)))) := by
    rw [trace_mul_transpose_mul, trace_mul_transpose_mul, trace_mul_transpose_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.sub_mulVec, dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub]; ring
  have htr1 : |Matrix.trace (σ t x a * (σ t x a)ᵀ * (X - Y))| ≤
      hD.Mσ ^ 2 * Real.sqrt (frobSq (X - Y)) := trace_mul_transpose_mul_abs_le (hD.σ_bd t x a)
  have htr2 : |∑ k : Fin m,
      (dotProduct ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k))
        (Y.mulVec fun i ↦ σ t x a i k) +
       dotProduct (fun i ↦ σ s y a i k)
        (Y.mulVec ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k))))| ≤
      2 * hD.Mσ * (hD.Lσ * d) * Real.sqrt (frobSq Y) := by
    have hsum_cs : ∀ f g : Fin m → ℝ,
        ∑ k : Fin m, f k * g k ≤ Real.sqrt (∑ k : Fin m, (f k) ^ 2) *
          Real.sqrt (∑ k : Fin m, (g k) ^ 2) := fun f g ↦ by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq univ f g))
    have hfs_eq : ∀ M : Matrix (Fin n) (Fin m) ℝ,
        ∑ k : Fin m, euclNorm (fun i ↦ M i k) ^ 2 = frobSq M := fun M ↦ by
      simp_rw [euclNorm_sq]; unfold frobSq euclSq dotProduct; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfs1 : Real.sqrt (∑ k : Fin m, euclNorm (fun i ↦ σ t x a i k) ^ 2) ≤ hD.Mσ := by
      rw [hfs_eq]; exact Real.sqrt_le_iff.mpr ⟨hD.hMσ, hD.σ_bd t x a⟩
    have hfs2 : Real.sqrt (∑ k : Fin m, euclNorm (fun i ↦ σ s y a i k) ^ 2) ≤ hD.Mσ := by
      rw [hfs_eq]; exact Real.sqrt_le_iff.mpr ⟨hD.hMσ, hD.σ_bd s y a⟩
    have hfd : Real.sqrt (∑ k : Fin m,
        euclNorm ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)) ^ 2) ≤ hD.Lσ * d := by
      rw [show (fun k ↦ euclNorm ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)) ^ 2) =
          fun k ↦ euclNorm (fun i ↦ (σ t x a - σ s y a) i k) ^ 2 from rfl, hfs_eq]
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hD.hLσ hd_nn, (hD.σ_lip t s x y a).trans_eq (by ring)⟩
    calc |∑ k : Fin m,
            (dotProduct ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k))
              (Y.mulVec fun i ↦ σ t x a i k) +
             dotProduct (fun i ↦ σ s y a i k)
              (Y.mulVec ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k))))|
        ≤ ∑ k : Fin m,
            (|dotProduct ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k))
              (Y.mulVec fun i ↦ σ t x a i k)| +
             |dotProduct (fun i ↦ σ s y a i k)
              (Y.mulVec ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)))|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _)
      _ ≤ ∑ k : Fin m,
            (euclNorm ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)) *
              euclNorm (fun i ↦ σ t x a i k) * Real.sqrt (frobSq Y) +
             euclNorm (fun i ↦ σ s y a i k) *
              euclNorm ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)) * Real.sqrt (frobSq Y)) :=
          Finset.sum_le_sum fun _ _ ↦ add_le_add (quadForm_abs_le_frob Y _ _)
            (quadForm_abs_le_frob Y _ _)
      _ = ((∑ k : Fin m, euclNorm ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)) *
              euclNorm (fun i ↦ σ t x a i k)) +
           (∑ k : Fin m, euclNorm (fun i ↦ σ s y a i k) *
              euclNorm ((fun i ↦ σ t x a i k) - (fun i ↦ σ s y a i k)))) *
            Real.sqrt (frobSq Y) := by
          rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      _ ≤ (hD.Lσ * d * hD.Mσ + hD.Mσ * (hD.Lσ * d)) * Real.sqrt (frobSq Y) := by
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Real.sqrt_nonneg _)
          · exact (hsum_cs _ _).trans (mul_le_mul hfd hfs1 (Real.sqrt_nonneg _)
              (mul_nonneg hD.hLσ hd_nn))
          · exact (hsum_cs _ _).trans (mul_le_mul hfs2 hfd (Real.sqrt_nonneg _) hD.hMσ)
      _ = 2 * hD.Mσ * (hD.Lσ * d) * Real.sqrt (frobSq Y) := by ring
  have hbp : |dotProduct (b t x a) p - dotProduct (b s y a) q| ≤
      hD.Mb * euclNorm (p - q) + hD.Lb * d * euclNorm q := by
    have he : dotProduct (b t x a) p - dotProduct (b s y a) q =
        dotProduct (b t x a) (p - q) + dotProduct (b t x a - b s y a) q := by
      rw [dotProduct_sub, sub_dotProduct]; ring
    rw [he]
    have h1 := (abs_dotProduct_le_euclNorm (b t x a) (p - q)).trans
      (mul_le_mul_of_nonneg_right (hD.b_bd t x a) (euclNorm_nonneg _))
    have h2 := (abs_dotProduct_le_euclNorm (b t x a - b s y a) q).trans
      (mul_le_mul_of_nonneg_right (hD.b_lip t s x y a) (euclNorm_nonneg _))
    linarith [abs_add_le (dotProduct (b t x a) (p - q)) (dotProduct (b t x a - b s y a) q)]
  have hℓd := hD.ℓ_lip t s x y a
  have hsplit : diffTerm σ b ℓ t x p X a - diffTerm σ b ℓ s y q Y a =
      (1 / 2 : ℝ) * (Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
        Matrix.trace (σ s y a * (σ s y a)ᵀ * Y)) +
      (dotProduct (b t x a) p - dotProduct (b s y a) q) +
      (ℓ t x a - ℓ s y a) := by dsimp [diffTerm]; ring
  rw [hsplit]
  have htr_tot : |(1 / 2 : ℝ) * (Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
      Matrix.trace (σ s y a * (σ s y a)ᵀ * Y))| ≤
      (1 / 2 : ℝ) * (hD.Mσ ^ 2 * Real.sqrt (frobSq (X - Y)) +
        2 * hD.Mσ * (hD.Lσ * d) * Real.sqrt (frobSq Y)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), htr_id]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add htr1 htr2)) (by norm_num)
  linarith [abs_add_le ((1 / 2 : ℝ) * (Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
      Matrix.trace (σ s y a * (σ s y a)ᵀ * Y)) +
      (dotProduct (b t x a) p - dotProduct (b s y a) q)) (ℓ t x a - ℓ s y a),
    abs_add_le ((1 / 2 : ℝ) * (Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
      Matrix.trace (σ s y a * (σ s y a)ᵀ * Y)))
      (dotProduct (b t x a) p - dotProduct (b s y a) q)]

/-- **Joint continuity** of `hjbDiffOp` in `(t, x, r, p, X)`. -/
theorem hjbDiffOp_continuous [Nonempty A]
    {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ) :
    Continuous fun q : ℝ × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
      hjbDiffOp σ b ℓ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
  set K := (1 / 2 : ℝ) * (hD.Mσ ^ 2 + 2 * hD.Mσ * hD.Lσ * Real.sqrt (frobSq q₀.2.2.2.2)) +
    hD.Mb + hD.Lb * euclNorm q₀.2.2.2.1 + hD.Lℓ + 1
  have hK : 0 < K := by
    have := hD.hMσ; have := hD.hMb; have := hD.hLσ; have := hD.hLb; have := hD.hLℓ
    have := euclNorm_nonneg q₀.2.2.2.1; have := Real.sqrt_nonneg (frobSq q₀.2.2.2.2); positivity
  refine continuousAt_of_modulus_bound (F := hjbDiffOp σ b ℓ) hK fun q ↦ ?_
  dsimp [hjbDiffOp]
  rw [show -sSup (range (diffTerm σ b ℓ q.1 q.2.1 q.2.2.2.1 q.2.2.2.2)) -
      -sSup (range (diffTerm σ b ℓ q₀.1 q₀.2.1 q₀.2.2.2.1 q₀.2.2.2.2)) =
      -(sSup (range (diffTerm σ b ℓ q.1 q.2.1 q.2.2.2.1 q.2.2.2.2)) -
        sSup (range (diffTerm σ b ℓ q₀.1 q₀.2.1 q₀.2.2.2.1 q₀.2.2.2.2))) by ring, abs_neg]
  refine abs_sSup_sub_sSup_le (diffTerm_bdd hD _ _ _ _).1 (diffTerm_bdd hD _ _ _ _).1 fun a ↦ ?_
  have hd := diffTerm_diff_abs_le hD q.1 q₀.1 q.2.1 q₀.2.1 q.2.2.2.1 q₀.2.2.2.1
    q.2.2.2.2 q₀.2.2.2.2 a
  set d := |q.1 - q₀.1| + euclNorm (q.2.1 - q₀.2.1)
  set e := euclNorm (q.2.2.2.1 - q₀.2.2.2.1)
  set f := Real.sqrt (frobSq (q.2.2.2.2 - q₀.2.2.2.2))
  have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (euclNorm_nonneg _)
  have he_nn : 0 ≤ e := euclNorm_nonneg _
  have hf_nn : 0 ≤ f := Real.sqrt_nonneg _
  have hterm1 : 0 ≤ hD.Mσ * hD.Lσ * Real.sqrt (frobSq q₀.2.2.2.2) := by
    have := hD.hMσ; have := hD.hLσ; positivity
  have hterm2 : 0 ≤ hD.Lb * euclNorm q₀.2.2.2.1 :=
    mul_nonneg hD.hLb (euclNorm_nonneg _)
  have hc1 : (1 / 2 : ℝ) * hD.Mσ ^ 2 ≤ K := by
    dsimp [K]; linarith [hD.hMb, hD.hLℓ, hterm1, hterm2]
  have hc2 : hD.Mσ * hD.Lσ * Real.sqrt (frobSq q₀.2.2.2.2) +
      hD.Lb * euclNorm q₀.2.2.2.1 + hD.Lℓ ≤ K := by
    dsimp [K]; linarith [sq_nonneg hD.Mσ, hD.hMb, hterm1, hterm2]
  have hc3 : hD.Mb ≤ K := by
    dsimp [K]; linarith [sq_nonneg hD.Mσ, hD.hLℓ, hterm1, hterm2]
  exact hd.trans (by
    change (1 / 2 : ℝ) * (hD.Mσ ^ 2 * f + 2 * hD.Mσ * (hD.Lσ * d) *
      Real.sqrt (frobSq q₀.2.2.2.2)) + hD.Mb * e + hD.Lb * d * euclNorm q₀.2.2.2.1 +
      hD.Lℓ * d ≤ K * (d + e + f)
    nlinarith [mul_le_mul_of_nonneg_right hc1 hf_nn,
      mul_le_mul_of_nonneg_right hc2 hd_nn,
      mul_le_mul_of_nonneg_right hc3 he_nn])

/-- `hjbDiffOp` is proper (constant in `r`). -/
theorem hjbDiffOp_isProper (σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → ℝ) (t : ℝ) :
    IsProper (hjbDiffOp σ b ℓ t) := fun _ _ _ _ _ _ ↦ le_rfl

/-- `hjbDiffOp` is degenerate elliptic unconditionally. -/
theorem hjbDiffOp_isDegenerateElliptic [Nonempty A]
    {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ) (t : ℝ) :
    IsDegenerateElliptic (hjbDiffOp σ b ℓ t) := fun x _ p X Y hXY ↦ by
  dsimp [hjbDiffOp]; refine neg_le_neg ?_
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  have htr := trace_mul_transpose_mul_mono (σ t x a) hXY
  exact (by dsimp [diffTerm]; linarith :
    diffTerm σ b ℓ t x p X a ≤ diffTerm σ b ℓ t x p Y a).trans
    (le_csSup (diffTerm_bdd hD t x p Y).1 ⟨a, rfl⟩)

/-- **Exact CIL (3.14) structural bound for `diffTerm`** via `cil_frobenius_trace_le`! -/
theorem diffTerm_cil_diff_le {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ) {α t s : ℝ} {x y : Fin n → ℝ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 < α)
    (hblk : (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-((2 * α) • 1))
        (-((2 * α) • 1)) ((2 * α) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef) (a : A) :
    diffTerm σ b ℓ t x (α • (x - y)) X a - diffTerm σ b ℓ s y (α • (x - y)) Y a ≤
      (2 * hD.Lσ ^ 2 + 2 * hD.Lb + hD.Lℓ) *
        (α * ((t - s) ^ 2 + euclSq (x - y)) + |t - s| + euclNorm (x - y)) := by
  have htr : (1 / 2 : ℝ) * (Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
      Matrix.trace (σ s y a * (σ s y a)ᵀ * Y)) ≤
      2 * hD.Lσ ^ 2 * α * ((t - s) ^ 2 + euclSq (x - y)) := by
    have h1 := cil_frobenius_trace_le (σ t x a) (σ s y a) hblk
    have h2 := hD.σ_lip t s x y a
    have h3 : (|t - s| + euclNorm (x - y)) ^ 2 ≤ 2 * ((t - s) ^ 2 + euclSq (x - y)) := by
      have hs : |t - s| ^ 2 = (t - s) ^ 2 := sq_abs _
      rw [← euclNorm_sq]; nlinarith [sq_nonneg (|t - s| - euclNorm (x - y))]
    have h4 : frobSq (σ t x a - σ s y a) ≤ 2 * hD.Lσ ^ 2 * ((t - s) ^ 2 + euclSq (x - y)) := by
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg hD.Lσ); linarith
    have h5 : (2 * α) * frobSq (σ t x a - σ s y a) ≤
        (2 * α) * (2 * hD.Lσ ^ 2 * ((t - s) ^ 2 + euclSq (x - y))) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hdrift : dotProduct (b t x a - b s y a) (α • (x - y)) ≤
      2 * hD.Lb * α * ((t - s) ^ 2 + euclSq (x - y)) := by
    have h1 := abs_dotProduct_le_euclNorm (b t x a - b s y a) (α • (x - y))
    have h2 : euclNorm (α • (x - y)) = α * euclNorm (x - y) := by
      unfold euclNorm euclSq dotProduct
      have hsum : ∑ i : Fin n, α * (x i - y i) * (α * (x i - y i)) =
          α ^ 2 * ∑ i : Fin n, (x i - y i) * (x i - y i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have heq_f : (∑ i : Fin n, (α • (x - y)) i * (α • (x - y)) i) =
          ∑ i : Fin n, α * (x i - y i) * (α * (x i - y i)) := rfl
      rw [heq_f, hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]; rfl
    have h3 := hD.b_lip t s x y a
    have ham : |t - s| * euclNorm (x - y) ≤ (t - s) ^ 2 + euclSq (x - y) := by
      rw [← euclNorm_sq]; nlinarith [sq_nonneg (|t - s| - euclNorm (x - y)), sq_abs (t - s)]
    have heu : euclNorm (x - y) ^ 2 = euclSq (x - y) := euclNorm_sq _
    have htot : (|t - s| + euclNorm (x - y)) * euclNorm (x - y) ≤
        2 * ((t - s) ^ 2 + euclSq (x - y)) := by
      nlinarith [sq_nonneg (t - s), euclSq_nonneg (x - y)]
    rw [h2] at h1
    have hdp := (le_abs_self _).trans h1
    have h4 : euclNorm (b t x a - b s y a) * (α * euclNorm (x - y)) ≤
        hD.Lb * (|t - s| + euclNorm (x - y)) * (α * euclNorm (x - y)) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg hα.le (euclNorm_nonneg _))
    have h5 : hD.Lb * (|t - s| + euclNorm (x - y)) * (α * euclNorm (x - y)) ≤
        2 * hD.Lb * α * ((t - s) ^ 2 + euclSq (x - y)) := by
      have := mul_le_mul_of_nonneg_left htot (mul_nonneg hD.hLb hα.le); linarith
    exact hdp.trans (h4.trans h5)
  have hcost : ℓ t x a - ℓ s y a ≤ hD.Lℓ * (|t - s| + euclNorm (x - y)) :=
    (le_abs_self _).trans (hD.ℓ_lip t s x y a)
  have hlin : dotProduct (b t x a) (α • (x - y)) - dotProduct (b s y a) (α • (x - y)) =
      dotProduct (b t x a - b s y a) (α • (x - y)) := (sub_dotProduct _ _ _).symm
  have hsplit : diffTerm σ b ℓ t x (α • (x - y)) X a - diffTerm σ b ℓ s y (α • (x - y)) Y a =
      (1 / 2 : ℝ) * (Matrix.trace (σ t x a * (σ t x a)ᵀ * X) -
        Matrix.trace (σ s y a * (σ s y a)ᵀ * Y)) +
      dotProduct (b t x a - b s y a) (α • (x - y)) + (ℓ t x a - ℓ s y a) := by
    dsimp [diffTerm]; rw [← hlin]; ring
  rw [hsplit]
  set Q := α * ((t - s) ^ 2 + euclSq (x - y))
  set R := |t - s| + euclNorm (x - y)
  have hQ : 0 ≤ Q := mul_nonneg hα.le (add_nonneg (sq_nonneg _) (euclSq_nonneg _))
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (euclNorm_nonneg _)
  have h1' : (2 * hD.Lσ ^ 2 + 2 * hD.Lb) * Q ≤ (2 * hD.Lσ ^ 2 + 2 * hD.Lb + hD.Lℓ) * Q :=
    mul_le_mul_of_nonneg_right (by linarith [hD.hLℓ]) hQ
  have h2' : hD.Lℓ * R ≤ (2 * hD.Lσ ^ 2 + 2 * hD.Lb + hD.Lℓ) * R :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg hD.Lσ, hD.hLb]) hR
  have hQR : α * ((t - s) ^ 2 + euclSq (x - y)) + |t - s| + euclNorm (x - y) = Q + R := by
    dsimp [Q, R]; ring
  rw [hQR]; linarith [htr, hdrift, hcost, h1', h2']

/-- **Unconditional Controlled-Diffusion HJB Comparison Principle
(Fleming–Soner 2006 Ch. V / CIL 1992 §9):**
ZERO `hCI`, ZERO `C^{1,1}`, ZERO semiconvexity, ZERO strict properness `γ > 0`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Section 9, Unconditional comparison principle for controlled-diffusion HJB equations"
  (relation := adapted)]
theorem hjb_diffusion_comparison_uncond [Nonempty A]
    {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution (hjbDiffOp σ b ℓ) T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution (hjbDiffOp σ b ℓ) T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ v t x := by
  set C := 2 * hD.Lσ ^ 2 + 2 * hD.Lb + hD.Lℓ
  refine parabolic_comparison_no_hCI_usc (ω := fun r ↦ C * r)
    (hjbDiffOp_isProper σ b ℓ) (hjbDiffOp_continuous hD)
    (continuous_const.mul continuous_id).continuousAt (mul_zero C) ?_
    hT hK hopen hM hu_bd hv_bd hu_usc hv_lsc hinit hbdy hsub hsup
  intro α t s x y _ X Y hα hblk
  dsimp [hjbDiffOp]
  rw [show -sSup (range (diffTerm σ b ℓ s y (α • (x - y)) Y)) -
      -sSup (range (diffTerm σ b ℓ t x (α • (x - y)) X)) =
      sSup (range (diffTerm σ b ℓ t x (α • (x - y)) X)) -
      sSup (range (diffTerm σ b ℓ s y (α • (x - y)) Y)) by ring]
  exact sSup_sub_sSup_le (diffTerm_bdd hD _ _ _ _).1 (diffTerm_bdd hD _ _ _ _).1 fun a ↦
    diffTerm_cil_diff_le hD hα hblk a

/-- **Unconditional Controlled-Diffusion HJB Uniqueness** on `[0, T) × K`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Section 9, Unconditional uniqueness of bounded continuous HJB viscosity solutions"
  (relation := adapted)]
theorem hjb_diffusion_uniqueness_uncond [Nonempty A]
    {σ : ℝ → (Fin n → ℝ) → A → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → ℝ}
    (hD : DiffusionData σ b ℓ)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_cont : Continuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_cont : Continuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x = v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x = v t x)
    (hu_sol : IsParaVisc2Solution (hjbDiffOp σ b ℓ) T (K \ Γ) u)
    (hv_sol : IsParaVisc2Solution (hjbDiffOp σ b ℓ) T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x = v t x := fun t ht x hx ↦
  le_antisymm
    (hjb_diffusion_comparison_uncond hD hT hM hK hopen hu_bd hv_bd
      hu_cont.upperSemicontinuous hv_cont.lowerSemicontinuous
      (fun y hy ↦ (hinit y hy).le) (fun s hs y hy ↦ (hbdy s hs y hy).le)
      hu_sol.1 hv_sol.2 t ht x hx)
    (hjb_diffusion_comparison_uncond hD hT hM hK hopen hv_bd hu_bd
      hv_cont.upperSemicontinuous hu_cont.lowerSemicontinuous
      (fun y hy ↦ (hinit y hy).ge) (fun s hs y hy ↦ (hbdy s hs y hy).ge)
      hv_sol.1 hu_sol.2 t ht x hx)

end ControlledDiffusionHJB

section StochasticIsaacs

variable {n m : ℕ} {A B : Type*}

/-- Uniform boundedness and Lipschitz regularity for zero-sum stochastic game data. -/
structure IsaacsData (σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ) : Type where
  /-- Uniform bound on the diffusion coefficient `σ`. -/
  Mσ : ℝ
  /-- Uniform bound on the drift coefficient `b`. -/
  Mb : ℝ
  /-- Uniform bound on the running cost `ℓ`. -/
  Mℓ : ℝ
  /-- Lipschitz constant of the diffusion coefficient `σ`. -/
  Lσ : ℝ
  /-- Lipschitz constant of the drift coefficient `b`. -/
  Lb : ℝ
  /-- Lipschitz constant of the running cost `ℓ`. -/
  Lℓ : ℝ
  hMσ : 0 ≤ Mσ
  hMb : 0 ≤ Mb
  hMℓ : 0 ≤ Mℓ
  hLσ : 0 ≤ Lσ
  hLb : 0 ≤ Lb
  hLℓ : 0 ≤ Lℓ
  σ_bd : ∀ t x a b', frobSq (σ t x a b') ≤ Mσ ^ 2
  b_bd : ∀ t x a b', euclNorm (b t x a b') ≤ Mb
  ℓ_bd : ∀ t x a b', |ℓ t x a b'| ≤ Mℓ
  σ_lip : ∀ t s x y a b', frobSq (σ t x a b' - σ s y a b') ≤
    Lσ ^ 2 * (|t - s| + euclNorm (x - y)) ^ 2
  b_lip : ∀ t s x y a b', euclNorm (b t x a b' - b s y a b') ≤
    Lb * (|t - s| + euclNorm (x - y))
  ℓ_lip : ∀ t s x y a b', |ℓ t x a b' - ℓ s y a b'| ≤ Lℓ * (|t - s| + euclNorm (x - y))

/-- Slice `DiffusionData` obtained by fixing `b' : B` in `IsaacsData`. -/
private def IsaacsData.sliceB {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ) (b' : B) :
    DiffusionData (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b') (fun t x a ↦ ℓ t x a b') :=
  { Mσ := hI.Mσ, Mb := hI.Mb, Mℓ := hI.Mℓ, Lσ := hI.Lσ, Lb := hI.Lb, Lℓ := hI.Lℓ
    hMσ := hI.hMσ, hMb := hI.hMb, hMℓ := hI.hMℓ, hLσ := hI.hLσ, hLb := hI.hLb, hLℓ := hI.hLℓ
    σ_bd := fun t x a ↦ hI.σ_bd t x a b'
    b_bd := fun t x a ↦ hI.b_bd t x a b'
    ℓ_bd := fun t x a ↦ hI.ℓ_bd t x a b'
    σ_lip := fun t s x y a ↦ hI.σ_lip t s x y a b'
    b_lip := fun t s x y a ↦ hI.b_lip t s x y a b'
    ℓ_lip := fun t s x y a ↦ hI.ℓ_lip t s x y a b' }

/-- Lower Isaacs operator `u_t + isaacsLowerOp ... = 0`,
`isaacsLowerOp t x r p X = - inf_{b' ∈ B} sup_{a ∈ A} { ½ tr(σ σᵀ X) + ⟨b, p⟩ + ℓ }`. -/
noncomputable def isaacsLowerOp (σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (_r : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -sInf (range fun b' : B ↦ sSup (range fun a : A ↦
    diffTerm (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b') (fun t x a ↦ ℓ t x a b')
      t x p X a))

/-- Upper Isaacs operator `u_t + isaacsUpperOp ... = 0`,
`isaacsUpperOp t x r p X = - sup_{a ∈ A} inf_{b' ∈ B} { ½ tr(σ σᵀ X) + ⟨b, p⟩ + ℓ }`. -/
noncomputable def isaacsUpperOp (σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ)
    (b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)) (ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (_r : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -sSup (range fun a : A ↦ sInf (range fun b' : B ↦
    diffTerm (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b') (fun t x a ↦ ℓ t x a b')
      t x p X a))

private theorem isaacs_inner_b_bddBelow
    {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ) (t : ℝ) (x p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (a : A) :
    BddBelow (range fun b' : B ↦
      diffTerm (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b') (fun t x a ↦ ℓ t x a b')
        t x p X a) := by
  set K := (1 / 2 : ℝ) * (hI.Mσ ^ 2 * Real.sqrt (frobSq X)) + hI.Mb * euclNorm p + hI.Mℓ
  refine ⟨-K, ?_⟩
  rintro _ ⟨b', rfl⟩
  dsimp [diffTerm]
  have h1 := trace_mul_transpose_mul_abs_le (X := X) (hI.σ_bd t x a b')
  have h2 := (abs_dotProduct_le_euclNorm (b t x a b') p).trans
    (mul_le_mul_of_nonneg_right (hI.b_bd t x a b') (euclNorm_nonneg _))
  have h3 := hI.ℓ_bd t x a b'
  dsimp [K]; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]

private theorem isaacs_inner_bdd [Nonempty A]
    {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ) (t : ℝ) (x p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (range fun b' : B ↦ sSup (range fun a : A ↦
      diffTerm (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b') (fun t x a ↦ ℓ t x a b')
        t x p X a)) := by
  set K := (1 / 2 : ℝ) * (hI.Mσ ^ 2 * Real.sqrt (frobSq X)) + hI.Mb * euclNorm p + hI.Mℓ
  refine ⟨-K, ?_⟩
  rintro _ ⟨b', rfl⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hlo : -K ≤ diffTerm (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b')
      (fun t x a ↦ ℓ t x a b') t x p X a₀ := by
    dsimp [diffTerm]
    have h1 := trace_mul_transpose_mul_abs_le (X := X) (hI.σ_bd t x a₀ b')
    have h2 := (abs_dotProduct_le_euclNorm (b t x a₀ b') p).trans
      (mul_le_mul_of_nonneg_right (hI.b_bd t x a₀ b') (euclNorm_nonneg _))
    have h3 := hI.ℓ_bd t x a₀ b'
    dsimp [K]; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]
  exact hlo.trans (le_csSup (diffTerm_bdd (hI.sliceB b') t x p X).1 ⟨a₀, rfl⟩)

private theorem isaacs_outer_bdd [Nonempty B]
    {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ) (t : ℝ) (x p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (range fun a : A ↦ sInf (range fun b' : B ↦
      diffTerm (fun t x a ↦ σ t x a b') (fun t x a ↦ b t x a b') (fun t x a ↦ ℓ t x a b')
        t x p X a)) := by
  set K := (1 / 2 : ℝ) * (hI.Mσ ^ 2 * Real.sqrt (frobSq X)) + hI.Mb * euclNorm p + hI.Mℓ
  refine ⟨K, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hhi : diffTerm (fun t x a ↦ σ t x a b₀) (fun t x a ↦ b t x a b₀)
      (fun t x a ↦ ℓ t x a b₀) t x p X a ≤ K := by
    dsimp [diffTerm]
    have h1 := trace_mul_transpose_mul_abs_le (X := X) (hI.σ_bd t x a b₀)
    have h2 := (abs_dotProduct_le_euclNorm (b t x a b₀) p).trans
      (mul_le_mul_of_nonneg_right (hI.b_bd t x a b₀) (euclNorm_nonneg _))
    have h3 := hI.ℓ_bd t x a b₀
    dsimp [K]; linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2]
  exact (csInf_le (isaacs_inner_b_bddBelow hI t x p X a) ⟨b₀, rfl⟩).trans hhi

/-- **Unconditional Lower Isaacs Comparison Principle (Fleming–Souganidis 1989 Thm. 2.1):**
ZERO `hCI`, ZERO `C^{1,1}`, ZERO semiconvexity, ZERO strict properness `γ > 0`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Section 9, Unconditional comparison principle for lower stochastic Isaacs PDEs"
  (relation := adapted)]
theorem isaacs_lower_comparison_uncond [Nonempty A] [Nonempty B]
    {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution (isaacsLowerOp σ b ℓ) T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution (isaacsLowerOp σ b ℓ) T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ v t x := by
  set C := 2 * hI.Lσ ^ 2 + 2 * hI.Lb + hI.Lℓ
  refine parabolic_comparison_no_hCI_usc (ω := fun r ↦ C * r)
    (fun _ _ _ _ _ _ _ ↦ le_rfl) ?_
    (continuous_const.mul continuous_id).continuousAt (mul_zero C) ?_
    hT hK hopen hM hu_bd hv_bd hu_usc hv_lsc hinit hbdy hsub hsup
  · refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    set Kc := (1 / 2 : ℝ) * (hI.Mσ ^ 2 + 2 * hI.Mσ * hI.Lσ * Real.sqrt (frobSq q₀.2.2.2.2)) +
      hI.Mb + hI.Lb * euclNorm q₀.2.2.2.1 + hI.Lℓ + 1
    have hKc : 0 < Kc := by
      have := hI.hMσ; have := hI.hMb; have := hI.hLσ; have := hI.hLb; have := hI.hLℓ
      have := euclNorm_nonneg q₀.2.2.2.1; have := Real.sqrt_nonneg (frobSq q₀.2.2.2.2); positivity
    refine continuousAt_of_modulus_bound (F := isaacsLowerOp σ b ℓ) hKc fun q ↦ ?_
    dsimp [isaacsLowerOp]
    rw [neg_sub_neg, abs_sub_comm]
    refine abs_sInf_sub_sInf_le (isaacs_inner_bdd hI _ _ _ _) (isaacs_inner_bdd hI _ _ _ _)
      fun b' ↦ abs_sSup_sub_sSup_le
        (diffTerm_bdd (hI.sliceB b') _ _ _ _).1 (diffTerm_bdd (hI.sliceB b') _ _ _ _).1
        fun a ↦ ?_
    have hd := diffTerm_diff_abs_le (hI.sliceB b') q.1 q₀.1 q.2.1 q₀.2.1 q.2.2.2.1 q₀.2.2.2.1
      q.2.2.2.2 q₀.2.2.2.2 a
    dsimp only [IsaacsData.sliceB] at hd
    set d := |q.1 - q₀.1| + euclNorm (q.2.1 - q₀.2.1)
    set e := euclNorm (q.2.2.2.1 - q₀.2.2.2.1)
    set f := Real.sqrt (frobSq (q.2.2.2.2 - q₀.2.2.2.2))
    have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (euclNorm_nonneg _)
    have he_nn : 0 ≤ e := euclNorm_nonneg _
    have hf_nn : 0 ≤ f := Real.sqrt_nonneg _
    have hterm1 : 0 ≤ hI.Mσ * hI.Lσ * Real.sqrt (frobSq q₀.2.2.2.2) := by
      have := hI.hMσ; have := hI.hLσ; positivity
    have hterm2 : 0 ≤ hI.Lb * euclNorm q₀.2.2.2.1 :=
      mul_nonneg hI.hLb (euclNorm_nonneg _)
    have hc1 : (1 / 2 : ℝ) * hI.Mσ ^ 2 ≤ Kc := by
      dsimp [Kc]; linarith [hI.hMb, hI.hLℓ, hterm1, hterm2]
    have hc2 : hI.Mσ * hI.Lσ * Real.sqrt (frobSq q₀.2.2.2.2) +
        hI.Lb * euclNorm q₀.2.2.2.1 + hI.Lℓ ≤ Kc := by
      dsimp [Kc]; linarith [sq_nonneg hI.Mσ, hI.hMb, hterm1, hterm2]
    have hc3 : hI.Mb ≤ Kc := by
      dsimp [Kc]; linarith [sq_nonneg hI.Mσ, hI.hLℓ, hterm1, hterm2]
    exact hd.trans (by
      change (1 / 2 : ℝ) * (hI.Mσ ^ 2 * f + 2 * hI.Mσ * (hI.Lσ * d) *
        Real.sqrt (frobSq q₀.2.2.2.2)) + hI.Mb * e + hI.Lb * d * euclNorm q₀.2.2.2.1 +
        hI.Lℓ * d ≤ Kc * (d + e + f)
      nlinarith [mul_le_mul_of_nonneg_right hc1 hf_nn,
        mul_le_mul_of_nonneg_right hc2 hd_nn,
        mul_le_mul_of_nonneg_right hc3 he_nn])
  · intro α t s x y _ X Y hα hblk
    dsimp [isaacsLowerOp]
    rw [neg_sub_neg]
    exact sInf_sub_sInf_le (isaacs_inner_bdd hI _ _ _ _) (isaacs_inner_bdd hI _ _ _ _) fun b' ↦
      sSup_sub_sSup_le
        (diffTerm_bdd (hI.sliceB b') _ _ _ _).1 (diffTerm_bdd (hI.sliceB b') _ _ _ _).1 fun a ↦
        diffTerm_cil_diff_le (hI.sliceB b') hα hblk a

/-- **Unconditional Upper Isaacs Comparison Principle (Fleming–Souganidis 1989 Thm. 2.1):**
ZERO `hCI`, ZERO `C^{1,1}`, ZERO semiconvexity, ZERO strict properness `γ > 0`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Section 9, Unconditional comparison principle for upper stochastic Isaacs PDEs"
  (relation := adapted)]
theorem isaacs_upper_comparison_uncond [Nonempty A] [Nonempty B]
    {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_usc : UpperSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2)
    (hv_lsc : LowerSemicontinuous fun z : ℝ × (Fin n → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution (isaacsUpperOp σ b ℓ) T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution (isaacsUpperOp σ b ℓ) T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ v t x := by
  set C := 2 * hI.Lσ ^ 2 + 2 * hI.Lb + hI.Lℓ
  refine parabolic_comparison_no_hCI_usc (ω := fun r ↦ C * r)
    (fun _ _ _ _ _ _ _ ↦ le_rfl) ?_
    (continuous_const.mul continuous_id).continuousAt (mul_zero C) ?_
    hT hK hopen hM hu_bd hv_bd hu_usc hv_lsc hinit hbdy hsub hsup
  · refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    set Kc := (1 / 2 : ℝ) * (hI.Mσ ^ 2 + 2 * hI.Mσ * hI.Lσ * Real.sqrt (frobSq q₀.2.2.2.2)) +
      hI.Mb + hI.Lb * euclNorm q₀.2.2.2.1 + hI.Lℓ + 1
    have hKc : 0 < Kc := by
      have := hI.hMσ; have := hI.hMb; have := hI.hLσ; have := hI.hLb; have := hI.hLℓ
      have := euclNorm_nonneg q₀.2.2.2.1; have := Real.sqrt_nonneg (frobSq q₀.2.2.2.2); positivity
    refine continuousAt_of_modulus_bound (F := isaacsUpperOp σ b ℓ) hKc fun q ↦ ?_
    dsimp [isaacsUpperOp]
    rw [neg_sub_neg, abs_sub_comm]
    refine abs_sSup_sub_sSup_le (isaacs_outer_bdd hI _ _ _ _) (isaacs_outer_bdd hI _ _ _ _)
      fun a ↦ abs_sInf_sub_sInf_le
        (isaacs_inner_b_bddBelow hI _ _ _ _ a) (isaacs_inner_b_bddBelow hI _ _ _ _ a)
        fun b' ↦ ?_
    have hd := diffTerm_diff_abs_le (hI.sliceB b') q.1 q₀.1 q.2.1 q₀.2.1 q.2.2.2.1 q₀.2.2.2.1
      q.2.2.2.2 q₀.2.2.2.2 a
    dsimp only [IsaacsData.sliceB] at hd
    set d := |q.1 - q₀.1| + euclNorm (q.2.1 - q₀.2.1)
    set e := euclNorm (q.2.2.2.1 - q₀.2.2.2.1)
    set f := Real.sqrt (frobSq (q.2.2.2.2 - q₀.2.2.2.2))
    have hd_nn : 0 ≤ d := add_nonneg (abs_nonneg _) (euclNorm_nonneg _)
    have he_nn : 0 ≤ e := euclNorm_nonneg _
    have hf_nn : 0 ≤ f := Real.sqrt_nonneg _
    have hterm1 : 0 ≤ hI.Mσ * hI.Lσ * Real.sqrt (frobSq q₀.2.2.2.2) := by
      have := hI.hMσ; have := hI.hLσ; positivity
    have hterm2 : 0 ≤ hI.Lb * euclNorm q₀.2.2.2.1 :=
      mul_nonneg hI.hLb (euclNorm_nonneg _)
    have hc1 : (1 / 2 : ℝ) * hI.Mσ ^ 2 ≤ Kc := by
      dsimp [Kc]; linarith [hI.hMb, hI.hLℓ, hterm1, hterm2]
    have hc2 : hI.Mσ * hI.Lσ * Real.sqrt (frobSq q₀.2.2.2.2) +
        hI.Lb * euclNorm q₀.2.2.2.1 + hI.Lℓ ≤ Kc := by
      dsimp [Kc]; linarith [sq_nonneg hI.Mσ, hI.hMb, hterm1, hterm2]
    have hc3 : hI.Mb ≤ Kc := by
      dsimp [Kc]; linarith [sq_nonneg hI.Mσ, hI.hLℓ, hterm1, hterm2]
    exact hd.trans (by
      change (1 / 2 : ℝ) * (hI.Mσ ^ 2 * f + 2 * hI.Mσ * (hI.Lσ * d) *
        Real.sqrt (frobSq q₀.2.2.2.2)) + hI.Mb * e + hI.Lb * d * euclNorm q₀.2.2.2.1 +
        hI.Lℓ * d ≤ Kc * (d + e + f)
      nlinarith [mul_le_mul_of_nonneg_right hc1 hf_nn,
        mul_le_mul_of_nonneg_right hc2 hd_nn,
        mul_le_mul_of_nonneg_right hc3 he_nn])
  · intro α t s x y _ X Y hα hblk
    dsimp [isaacsUpperOp]
    rw [neg_sub_neg]
    exact sSup_sub_sSup_le (isaacs_outer_bdd hI _ _ _ _) (isaacs_outer_bdd hI _ _ _ _) fun a ↦
      sInf_sub_sInf_le
        (isaacs_inner_b_bddBelow hI _ _ _ _ a) (isaacs_inner_b_bddBelow hI _ _ _ _ a) fun b' ↦
        diffTerm_cil_diff_le (hI.sliceB b') hα hblk a

/-- **Unconditional Uniqueness for Lower & Upper Stochastic Isaacs Viscosity Solutions.**
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Section 9, Unconditional uniqueness of lower and upper stochastic Isaacs viscosity solutions"
  (relation := adapted)]
theorem isaacs_diffusion_uniqueness_uncond [Nonempty A] [Nonempty B]
    {σ : ℝ → (Fin n → ℝ) → A → B → Matrix (Fin n) (Fin m) ℝ}
    {b : ℝ → (Fin n → ℝ) → A → B → (Fin n → ℝ)} {ℓ : ℝ → (Fin n → ℝ) → A → B → ℝ}
    (hI : IsaacsData σ b ℓ)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u₁ v₁ u₂ v₂ : ℝ → (Fin n → ℝ) → ℝ}
    (hbd₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u₁ t x| ≤ M)
    (hbd₁' : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v₁ t x| ≤ M)
    (hbd₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u₂ t x| ≤ M)
    (hbd₂' : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v₂ t x| ≤ M)
    (hc₁ : Continuous fun z : ℝ × (Fin n → ℝ) ↦ u₁ z.1 z.2)
    (hc₁' : Continuous fun z : ℝ × (Fin n → ℝ) ↦ v₁ z.1 z.2)
    (hc₂ : Continuous fun z : ℝ × (Fin n → ℝ) ↦ u₂ z.1 z.2)
    (hc₂' : Continuous fun z : ℝ × (Fin n → ℝ) ↦ v₂ z.1 z.2)
    (hi₁ : ∀ x ∈ K, u₁ 0 x = v₁ 0 x) (hb₁ : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u₁ t x = v₁ t x)
    (hi₂ : ∀ x ∈ K, u₂ 0 x = v₂ 0 x) (hb₂ : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u₂ t x = v₂ t x)
    (hs₁ : IsParaVisc2Solution (isaacsLowerOp σ b ℓ) T (K \ Γ) u₁)
    (hs₁' : IsParaVisc2Solution (isaacsLowerOp σ b ℓ) T (K \ Γ) v₁)
    (hs₂ : IsParaVisc2Solution (isaacsUpperOp σ b ℓ) T (K \ Γ) u₂)
    (hs₂' : IsParaVisc2Solution (isaacsUpperOp σ b ℓ) T (K \ Γ) v₂) :
    (∀ t ∈ Ico 0 T, ∀ x ∈ K, u₁ t x = v₁ t x) ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ K, u₂ t x = v₂ t x) :=
  ⟨fun t ht x hx ↦ le_antisymm
      (isaacs_lower_comparison_uncond hI hT hM hK hopen hbd₁ hbd₁'
        hc₁.upperSemicontinuous hc₁'.lowerSemicontinuous
        (fun y hy ↦ (hi₁ y hy).le) (fun s hs y hy ↦ (hb₁ s hs y hy).le)
        hs₁.1 hs₁'.2 t ht x hx)
      (isaacs_lower_comparison_uncond hI hT hM hK hopen hbd₁' hbd₁
        hc₁'.upperSemicontinuous hc₁.lowerSemicontinuous
        (fun y hy ↦ (hi₁ y hy).ge) (fun s hs y hy ↦ (hb₁ s hs y hy).ge)
        hs₁'.1 hs₁.2 t ht x hx),
   fun t ht x hx ↦ le_antisymm
      (isaacs_upper_comparison_uncond hI hT hM hK hopen hbd₂ hbd₂'
        hc₂.upperSemicontinuous hc₂'.lowerSemicontinuous
        (fun y hy ↦ (hi₂ y hy).le) (fun s hs y hy ↦ (hb₂ s hs y hy).le)
        hs₂.1 hs₂'.2 t ht x hx)
      (isaacs_upper_comparison_uncond hI hT hM hK hopen hbd₂' hbd₂
        hc₂'.upperSemicontinuous hc₂.lowerSemicontinuous
        (fun y hy ↦ (hi₂ y hy).ge) (fun s hs y hy ↦ (hb₂ s hs y hy).ge)
        hs₂'.1 hs₂.2 t ht x hx)⟩

end StochasticIsaacs

end OptimizationDynamics.PDE.Viscosity
