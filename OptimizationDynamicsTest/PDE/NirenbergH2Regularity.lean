/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.NirenbergH2Regularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regression tests for Nirenberg difference-quotient H² regularity

Tests on a **genuinely non-constant, variable-coefficient** uniformly elliptic matrix
`A(x) = (2 + sin(x₀)) · I_d` (`θ = 1`, `Λ = 3`, `M_A = 1`, `∀ d ≥ 1`), verifying:
1. Exact uniform ellipticity `1 · ‖ξ‖₂² ≤ ⟨A(x) ξ, ξ⟩`, boundedness `|⟨A(x) ξ, η⟩| ≤ 3 ‖ξ‖₂ ‖η‖₂`,
   and Lipschitz commutator bound `|⟨(A(x + h e_k) - A(x)) ξ, η⟩| ≤ |h| ‖ξ‖₂ ‖η‖₂`,
2. Concrete `d = 2` and `d = 3` global `H²` estimates (`nirenberg_h2_global_le`,
   `nirenberg_h2_limit_global_le`),
3. Concrete `d = 2` **interior cutoff `H²` regularity with zero-order term** `c(x) = cos(x₁)`
   and **no compact support on `u`** (`nirenberg_h2_limit_interior_with_c_le`),
4. Concrete Banach-space vector-valued `dirDiffQuot_lp_le` (`E = Fin 2 → ℝ`, `F = ℂ`, `p = 3`).
-/

open MeasureTheory Set
open scoped BigOperators
open OptimizationDynamics.PDE.Elliptic.NirenbergH2Regularity

section NirenbergH2Tests

/-- Variable, non-constant uniformly elliptic matrix `A(x) = (2 + sin(x₀)) · I_d`. -/
noncomputable def varEllipticMat (d : ℕ) (hd : 0 < d) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun _ ↦ 2 + Real.sin (x ⟨0, hd⟩)

lemma varEllipticMat_cont {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    Continuous (fun x : Fin d → ℝ ↦ varEllipticMat d hd x i j) := by
  unfold varEllipticMat Matrix.diagonal
  by_cases hij : i = j
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    exact continuous_const.add (Real.continuous_sin.comp (continuous_apply _))
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    exact continuous_const

lemma varEllipticMat_elliptic {d : ℕ} (hd : 0 < d) (x ξ : Fin d → ℝ) :
    1 * ∑ j : Fin d, ξ j ^ 2 ≤ matBilin (varEllipticMat d hd) x ξ ξ := by
  unfold matBilin varEllipticMat
  have hdiag : ∀ i : Fin d,
      ∑ j : Fin d, Matrix.diagonal (fun _ : Fin d ↦ 2 + Real.sin (x ⟨0, hd⟩)) i j * ξ j * ξ i =
        (2 + Real.sin (x ⟨0, hd⟩)) * ξ i ^ 2 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ← Finset.mul_sum]
  have hs : -1 ≤ Real.sin (x ⟨0, hd⟩) := Real.neg_one_le_sin _
  nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin d ↦ ξ j ^ 2)
    fun _ _ ↦ sq_nonneg _]

lemma varEllipticMat_bdd {d : ℕ} (hd : 0 < d) (x ξ η : Fin d → ℝ) :
    |matBilin (varEllipticMat d hd) x ξ η| ≤
      3 * Real.sqrt (∑ j : Fin d, ξ j ^ 2) * Real.sqrt (∑ i : Fin d, η i ^ 2) := by
  unfold matBilin varEllipticMat
  have hdiag : ∀ i : Fin d,
      ∑ j : Fin d, Matrix.diagonal (fun _ : Fin d ↦ 2 + Real.sin (x ⟨0, hd⟩)) i j * ξ j * η i =
        (2 + Real.sin (x ⟨0, hd⟩)) * (ξ i * η i) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ← Finset.mul_sum, abs_mul]
  have ha : |2 + Real.sin (x ⟨0, hd⟩)| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_sin (x ⟨0, hd⟩),
      Real.sin_le_one (x ⟨0, hd⟩)]
  have hcs := (Finset.abs_sum_le_sum_abs (fun i : Fin d ↦ ξ i * η i) Finset.univ).trans (by
    simpa [abs_mul, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |ξ i|) (fun i ↦ |η i|))
  calc |2 + Real.sin (x ⟨0, hd⟩)| * |∑ i, ξ i * η i|
      ≤ 3 * (Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2)) :=
        mul_le_mul ha hcs (abs_nonneg _) (by norm_num)
    _ = 3 * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2) := by ring

lemma varEllipticMat_lip {d : ℕ} (hd : 0 < d) (k : Fin d) (h : ℝ) (x ξ η : Fin d → ℝ) :
    |∑ i : Fin d, ∑ j : Fin d,
      (varEllipticMat d hd (shiftDir k h x) i j - varEllipticMat d hd x i j) * ξ j * η i| ≤
      1 * |h| * Real.sqrt (∑ j : Fin d, ξ j ^ 2) * Real.sqrt (∑ i : Fin d, η i ^ 2) := by
  set α : ℝ := Real.sin (shiftDir k h x ⟨0, hd⟩) - Real.sin (x ⟨0, hd⟩)
  have hdiag : ∀ i : Fin d,
      ∑ j : Fin d,
        (varEllipticMat d hd (shiftDir k h x) i j - varEllipticMat d hd x i j) * ξ j * η i =
        α * (ξ i * η i) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · unfold varEllipticMat; simp [Matrix.diagonal, α]; ring
    · intro j _ hji; unfold varEllipticMat; simp [Matrix.diagonal, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ← Finset.mul_sum, abs_mul]
  have hsin_lip : |α| ≤ |h| := by
    have h1 : |α| ≤ |shiftDir k h x ⟨0, hd⟩ - x ⟨0, hd⟩| := by
      set a := shiftDir k h x ⟨0, hd⟩
      set b := x ⟨0, hd⟩
      have heq : α = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) := by
        dsimp [α]; exact Real.sin_sub_sin a b
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
          ≤ 2 * |(a - b) / 2| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = |a - b| := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have h2 : |shiftDir k h x ⟨0, hd⟩ - x ⟨0, hd⟩| ≤ |h| := by
      unfold shiftDir
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      by_cases hk0 : (⟨0, hd⟩ : Fin d) = k
      · simp [hk0, Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hk0]
    exact h1.trans h2
  have hcs := Finset.abs_sum_le_sum_abs (fun i : Fin d ↦ ξ i * η i) Finset.univ
  have hcs2 : ∑ i : Fin d, |ξ i * η i| ≤
      Real.sqrt (∑ j : Fin d, ξ j ^ 2) * Real.sqrt (∑ i : Fin d, η i ^ 2) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |ξ i|) (fun i ↦ |η i|)
    simpa [abs_mul, sq_abs] using this
  calc |α| * |∑ i, ξ i * η i|
      ≤ |h| * (Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2)) :=
        mul_le_mul hsin_lip (hcs.trans hcs2) (abs_nonneg _) (abs_nonneg h)
    _ = 1 * |h| * Real.sqrt (∑ j, ξ j ^ 2) * Real.sqrt (∑ i, η i ^ 2) := by ring

/-- Concrete `d = 2` non-constant variable-coefficient Nirenberg `H²` bound
(`A(x) = (2 + sin x₀) I₂`). -/
example (k : Fin 2) {u g : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hcs : HasCompactSupport u)
    (hg : Continuous g) (hg_int : Integrable (fun x ↦ g x ^ 2) volume)
    (hweak : ∀ v : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin (varEllipticMat 2 (by decide)) x
        (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x) :
    ∫ x, ∑ j : Fin 2, (pDeriv k (pDeriv j u) x) ^ 2 ≤
      2 * ((∫ x, gradNormSq u x) + 2 * (∫ x, g x ^ 2)) := by
  have h := nirenberg_h2_limit_global_le k (θ := 1) (M_A := 1) one_pos zero_le_one
    (varEllipticMat_cont (by decide))
    (varEllipticMat_elliptic (by decide))
    (fun h _ ↦ varEllipticMat_lip (by decide) k h)
    hu hcs hg hg_int hweak
  norm_num at h ⊢
  exact h

/-- Concrete `d = 3` non-constant variable-coefficient Nirenberg `H²` bound
(`A(x) = (2 + sin x₀) I₃`). -/
example (k : Fin 3) {h : ℝ} (hh : h ≠ 0) {u g : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u)
    (hg : Continuous g) (hg_int : Integrable (fun x ↦ g x ^ 2) volume)
    (hweak : ∀ v : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, matBilin (varEllipticMat 3 (by decide)) x
        (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) = ∫ x, g x * v x) :
    ∫ x, ∑ j : Fin 3, (diffQuot k h (pDeriv j u) x) ^ 2 ≤
      2 * ((∫ x, gradNormSq u x) + 2 * (∫ x, g x ^ 2)) := by
  have hres := nirenberg_h2_global_le k (θ := 1) (M_A := 1) hh one_pos zero_le_one
    (varEllipticMat_cont (by decide))
    (varEllipticMat_elliptic (by decide))
    (varEllipticMat_lip (by decide) k h)
    hu hcs hg hg_int hweak
  norm_num at hres ⊢
  exact hres

/-- Concrete `d = 2` **interior cutoff** Evans §6.3.1 Theorem 1 with variable matrix
`A(x) = (2 + sin x₀) I₂`, zero-order term `c(x) = cos x₁`, and **no compact support on `u`**. -/
example (k : Fin 2) {M_ζ : ℝ} (hMζ : 0 ≤ M_ζ)
    {Ω V : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hV : MeasurableSet V)
    {ζ : (Fin 2 → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) (hζ_one : ∀ x ∈ V, ζ x = 1)
    {u f : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hf : Continuous f)
    (hu_l2 : IntegrableOn (fun x ↦ u x ^ 2) Ω volume)
    (hgu_int : IntegrableOn (gradNormSq u) Ω volume)
    (hf_l2 : IntegrableOn (fun x ↦ f x ^ 2) Ω volume)
    (hweak : ∀ v : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      ∫ x, (matBilin (varEllipticMat 2 (by decide)) x
        (fun j ↦ pDeriv j u x) (fun i ↦ pDeriv i v x) + Real.cos (x 1) * u x * v x) =
        ∫ x, f x * v x) :
    ∫ x in V, ∑ j : Fin 2, (pDeriv k (pDeriv j u) x) ^ 2 ≤
      2 * (nirenbergInteriorConst 1 3 1 M_ζ * (∫ x in Ω, gradNormSq u x) +
        6 * ((∫ x in Ω, f x ^ 2) + (∫ x in Ω, u x ^ 2))) := by
  have h := nirenberg_h2_limit_interior_with_c_le k (θ := 1) (Λ := 3) (M_A := 1) (M_c := 1)
    one_pos (by norm_num) zero_le_one hMζ hΩ hV
    (varEllipticMat_cont (by decide))
    (varEllipticMat_elliptic (by decide))
    (varEllipticMat_bdd (by decide))
    (fun h _ ↦ varEllipticMat_lip (by decide) k h)
    hζ hζ_cs hζ_nn hζ_le hζ_grad hζ_sub hζ_one hu
    (Real.continuous_cos.comp (continuous_apply 1))
    (fun x _ ↦ Real.abs_cos_le_one (x 1)) hf hu_l2 hgu_int hf_l2 hweak
  norm_num at h ⊢
  exact h

/-- Concrete complex-valued Banach-space `dirDiffQuot_lp_le` (`E = Fin 2 → ℝ`, `F = ℂ`, `p = 3`). -/
example (e : Fin 2 → ℝ) {h : ℝ} (hh : h ≠ 0) {u : (Fin 2 → ℝ) → ℂ}
    (hu : ContDiff ℝ 1 u)
    (hpd_int : Integrable (fun x : Fin 2 → ℝ ↦ ‖fderiv ℝ u x e‖ ^ (3 : ℝ)) volume) :
    ∫ x : Fin 2 → ℝ, ‖dirDiffQuot e h u x‖ ^ (3 : ℝ) ≤
      ∫ x : Fin 2 → ℝ, ‖fderiv ℝ u x e‖ ^ (3 : ℝ) :=
  dirDiffQuot_lp_le e hh (by norm_num) hu hpd_int

/-- Concrete weak `H¹_loc → H²_loc` interior Nirenberg test (`d = 2`, `A = (2 + sin x₀) I₂`,
`c = cos x₁`, NO `ContDiff` on `u` or `f`, NO compact support on `u`). -/
example {M_ζ : ℝ} (hMζ : 0 ≤ M_ζ)
    {Ω V : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hV : MeasurableSet V)
    (hV_sub : V ⊆ Ω) (hV_fin : volume V < ⊤) (hV_open : IsOpen V)
    {ζ : (Fin 2 → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (hζ_le : ∀ x, ζ x ≤ 1)
    (hζ_grad : ∀ x, Real.sqrt (gradNormSq ζ x) ≤ M_ζ)
    (hζ_sub : tsupport ζ ⊆ Ω) (hζ_one : ∀ x ∈ V, ζ x = 1)
    {u f : (Fin 2 → ℝ) → ℝ} {g : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hu_mem : MemLp u 2 (volume.restrict Ω))
    (hg_mem : ∀ j, MemLp (g j) 2 (volume.restrict Ω))
    (hu_weak : ∀ j, HasWeakPartialOn Ω j u (g j))
    (hf_mem : MemLp f 2 (volume.restrict Ω))
    (hweak : ∀ ψ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x, (matBilin (varEllipticMat 2 (by decide)) x (fun j ↦ g j x) (fun i ↦ pDeriv i ψ x) +
        Real.cos (x 1) * u x * ψ x) = ∫ x, f x * ψ x) :
    ∃ H : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ,
      (∀ j k, MemLp (H j k) 2 (volume.restrict V) ∧ HasWeakPartialOn V k (g j) (H j k)) ∧
      ∀ k : Fin 2, ∫ x in V, ∑ j : Fin 2, (H j k x) ^ 2 ≤
        2 * (nirenbergInteriorConst 1 3 1 M_ζ * (∫ x in Ω, ∑ j : Fin 2, g j x ^ 2) +
          6 * ((∫ x in Ω, f x ^ 2) + (∫ x in Ω, u x ^ 2))) := by
  have h := nirenberg_h2_weak_interior (θ := 1) (Λ := 3) (M_A := 1) (M_c := 1)
    one_pos (by norm_num) zero_le_one hMζ hΩ hV hV_sub hV_fin hV_open
    (fun i j ↦ (varEllipticMat_cont (by decide) i j).aestronglyMeasurable)
    (fun x _ ξ ↦ varEllipticMat_elliptic (by decide) x ξ)
    (fun x _ ξ η ↦ varEllipticMat_bdd (by decide) x ξ η)
    (fun k h _ x _ _ ξ η ↦ varEllipticMat_lip (by decide) k h x ξ η)
    hζ hζ_cs hζ_nn hζ_le hζ_grad hζ_sub hζ_one
    hu_mem hg_mem hu_weak
    (Real.continuous_cos.comp (continuous_apply 1)).aestronglyMeasurable
    (fun x _ ↦ Real.abs_cos_le_one (x 1)) hf_mem hweak
  norm_num at h ⊢
  exact h

end NirenbergH2Tests
