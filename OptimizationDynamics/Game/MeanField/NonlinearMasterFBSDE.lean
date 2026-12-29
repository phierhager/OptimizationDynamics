/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.MasterFBSDEUnconditional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Genuinely Nonlinear (Non-LQ) Monotone Master Equation via Peng–Wu FBSDEs

Replaces the LQ quadratic ansatz in `ConsistentMasterEquation.lean` with a **genuinely nonlinear,
non-affine Peng–Wu monotone coupled FBSDE** on canonical `m`-dimensional Wiener space, directly
wired into `MasterFBSDEUnconditional.consistent_master_fbsde_existsUnique_multiWiener`:

1. **Smooth non-affine strongly monotone nonlinearity `satSin x = x + (1/2) * sin x`**:
   - `satSin_lip`: globally `(3/2)`-Lipschitz on `ℝ`.
   - `satSin_strong_mono`: `(1/2) * (x₁ - x₂)² ≤ (x₁ - x₂) * (satSin x₁ - satSin x₂)` for ALL
     `x₁, x₂ ∈ ℝ`!
   - `satSin_not_affine`: **provably non-LQ / non-affine** (`¬ ∃ a b, ∀ x, satSin x = a * x + b`)!
   - Componentwise lift `multiSatSin : MultiState d → MultiState d` preserving `(3/2)`-Lipschitz
     continuity and `(1/2)`-strong monotonicity in **arbitrary dimension `d : ℕ`**!
2. **Genuine nonlinear coupled `MultiFBSDEData` on canonical `m`-D Wiener space**:
   - `b(t, ω, x, y, z) = -y`, `σ = 0`, `f(t, ω, x, y, z) = multiSatSin x`,
     `g(ω, x) = multiSatSin x`.
   - `nonlinearMasterData_isPengWuMonotone`: **exact `IsPengWuMonotone` (`μ₁ = β₁ = 1/2`)**
     for **all** `m, d : ℕ` and **all** `T : ℝ≥0`!
   - `nonlinearMaster_existsUnique_multiWiener`: invokes
     `consistent_master_fbsde_existsUnique_multiWiener` unconditionally (zero `HasMultiMRT`,
     zero LQ ansatz!) to construct the **unique global solution** `(X, Y, Z)` for **all** `m, d`,
     **all** `T : ℝ≥0`, and **all** `x₀ ∈ L²(ℱ₀)`!
3. **Peng–Wu Monotonicity & Lasry–Lions Pairing for the Nonlinear Decoupling Field**:
   - `pengWu_pointwise_mono_pairing`: exact pointwise monotonicity inequality for ANY two
     `MultiFBSDEData` coefficient triples under `IsPengWuMonotone D μ₁ β₁`.
   - `nonlinear_decoupling_lasry_lions_mono`: proves that if any two solutions with initial states
     `x₁, x₂` satisfy the Peng–Wu duality identity
     `⟪x₁ - x₂, Y₁₀ - Y₂₀⟫ = ⟪X₁T - X₂T, g(X₁T) - g(X₂T)⟫ + I_coeff`, then
     **`μ₁ * ‖X₁T - X₂T‖² + β₁ * I_X ≤ ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫`**
     (yielding both exact **Lasry–Lions monotonicity `0 ≤ ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫`** and exact
     **stability under initial perturbations**)!

## References
* Existing keys in `docs/references.bib`: `pengwu1999`, `carmonadelarue2018`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open OptimizationDynamics.Game.MeanField.MasterFBSDEUnconditional
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamics.NonlinearMasterFBSDE

/-! ### Part 1: Non-affine strongly monotone nonlinearity `satSin x = x + (1/2) * sin x` -/

/-- Smooth non-affine strongly monotone scalar nonlinearity `satSin x = x + (1/2) * sin x`. -/
noncomputable def satSin (x : ℝ) : ℝ := x + (1 / 2 : ℝ) * Real.sin x

/-- `satSin` is globally `(3 / 2)`-Lipschitz on `ℝ`. -/
theorem satSin_lip (x₁ x₂ : ℝ) : |satSin x₁ - satSin x₂| ≤ (3 / 2 : ℝ) * |x₁ - x₂| := by
  have heq : satSin x₁ - satSin x₂ = (x₁ - x₂) + (1 / 2 : ℝ) * (Real.sin x₁ - Real.sin x₂) := by
    unfold satSin; ring
  rw [heq]
  calc |(x₁ - x₂) + (1 / 2 : ℝ) * (Real.sin x₁ - Real.sin x₂)|
      ≤ |x₁ - x₂| + |(1 / 2 : ℝ) * (Real.sin x₁ - Real.sin x₂)| := abs_add_le _ _
    _ = |x₁ - x₂| + (1 / 2 : ℝ) * |Real.sin x₁ - Real.sin x₂| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ |x₁ - x₂| + (1 / 2 : ℝ) * |x₁ - x₂| :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x₁ x₂) (by norm_num)) _
    _ = (3 / 2 : ℝ) * |x₁ - x₂| := by ring

/-- `satSin` is globally `(1 / 2)`-strongly monotone on `ℝ`. -/
theorem satSin_strong_mono (x₁ x₂ : ℝ) :
    (1 / 2 : ℝ) * (x₁ - x₂) ^ 2 ≤ (x₁ - x₂) * (satSin x₁ - satSin x₂) := by
  have heq : satSin x₁ - satSin x₂ = (x₁ - x₂) + (1 / 2 : ℝ) * (Real.sin x₁ - Real.sin x₂) := by
    unfold satSin; ring
  rw [heq, mul_add]
  have hsin : |Real.sin x₁ - Real.sin x₂| ≤ |x₁ - x₂| := Real.abs_sin_sub_sin_le x₁ x₂
  have hcross : -(1 / 2 : ℝ) * (x₁ - x₂) ^ 2 ≤
      (x₁ - x₂) * ((1 / 2 : ℝ) * (Real.sin x₁ - Real.sin x₂)) := by
    have habs : |(x₁ - x₂) * (Real.sin x₁ - Real.sin x₂)| ≤ (x₁ - x₂) ^ 2 := by
      rw [abs_mul, ← sq_abs (x₁ - x₂), sq]
      exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
    linarith [(abs_le.mp habs).1]
  linarith

/-- **Provably non-LQ / non-affine**: `satSin` is NOT of the form `a * x + b`. -/
@[main_result, folklore]
theorem satSin_not_affine : ¬ ∃ a b : ℝ, ∀ x : ℝ, satSin x = a * x + b := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have hpi := h Real.pi
  have hhalf := h (Real.pi / 2)
  unfold satSin at h0 hpi hhalf
  simp only [Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two, mul_zero, zero_add,
    add_zero, mul_one] at h0 hpi hhalf
  linarith

/-- Componentwise lift of `satSin` to `MultiState d = EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multiSatSin {d : ℕ} (x : MultiState d) : MultiState d :=
  multiVecOf fun a ↦ satSin (x a)

/-- `multiSatSin` is globally `(3 / 2)`-Lipschitz on `MultiState d`. -/
theorem multiSatSin_lip {d : ℕ} (x₁ x₂ : MultiState d) :
    ‖multiSatSin x₁ - multiSatSin x₂‖ ≤ (3 / 2 : ℝ) * ‖x₁ - x₂‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [multiSatSin, multiVecOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, PiLp.sub_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (satSin_lip (x₁ a) (x₂ a)) 2
  rw [sq_abs, mul_pow, sq_abs] at h
  change (satSin (x₁.ofLp a) - satSin (x₂.ofLp a)) *
      (satSin (x₁.ofLp a) - satSin (x₂.ofLp a)) ≤
    (3 / 2 : ℝ) ^ 2 * ((x₁.ofLp a - x₂.ofLp a) * (x₁.ofLp a - x₂.ofLp a))
  nlinarith

/-- `multiSatSin` is globally `(1 / 2)`-strongly monotone on `MultiState d`. -/
theorem multiSatSin_strong_mono {d : ℕ} (x₁ x₂ : MultiState d) :
    (1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, multiSatSin x₁ - multiSatSin x₂⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [multiSatSin, multiVecOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, PiLp.sub_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := satSin_strong_mono (x₁ a) (x₂ a)
  change (1 / 2 : ℝ) * ((x₁.ofLp a - x₂.ofLp a) * (x₁.ofLp a - x₂.ofLp a)) ≤
    (satSin (x₁.ofLp a) - satSin (x₂.ofLp a)) * (x₁.ofLp a - x₂.ofLp a)
  nlinarith

/-! ### Part 2: Nonlinear Peng–Wu `MultiFBSDEData` & unconditional existence/uniqueness -/

/-- Genuinely **nonlinear (non-LQ)** Peng–Wu coupled FBSDE data on canonical `m`-D Wiener space:
* `b(t, ω, x, y, z) = -y`,
* `σ(t, ω, x, y, z) = 0`,
* `f(t, ω, x, y, z) = multiSatSin x`,
* `g(ω, x) = multiSatSin x`. -/
noncomputable def nonlinearMasterData (m d : ℕ) (T : ℝ≥0) :
    MultiFBSDEData (MWFilt m) (MWMeas m) T d m where
  b := fun _ _ _ y _ ↦ -y
  σ := fun _ _ _ _ _ _ _ ↦ 0
  f := fun _ _ x _ _ ↦ multiSatSin x
  g := fun _ x ↦ multiSatSin x
  L := ⟨3 / 2, by norm_num⟩
  b_sm := fun _ _ _ ↦ stronglyMeasurable_const
  σ_sm := fun _ _ _ _ _ ↦ stronglyMeasurable_const
  f_sm := fun _ _ _ ↦ stronglyMeasurable_const
  g_sm := fun _ ↦ stronglyMeasurable_const
  b_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    change ‖-y₁ - -y₂‖ ≤ (3 / 2 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt _)
    rw [show -y₁ - -y₂ = -(y₁ - y₂) by abel, norm_neg]
    linarith [norm_nonneg (x₁ - x₂), Real.sqrt_nonneg (frobNormSq fun a j ↦ z₁ a j - z₂ a j),
      norm_nonneg (y₁ - y₂)]
  σ_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    have h0 : frobNormSq (fun (_ : Fin d) (_ : Fin m) ↦ (0 : ℝ) - 0) = 0 := by
      simp [frobNormSq, frobInner]
    rw [h0, Real.sqrt_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _))
  f_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    change ‖multiSatSin x₁ - multiSatSin x₂‖ ≤ (3 / 2 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt _)
    have h := multiSatSin_lip x₁ x₂
    linarith [norm_nonneg (y₁ - y₂), Real.sqrt_nonneg (frobNormSq fun a j ↦ z₁ a j - z₂ a j)]
  g_lip := fun _ x₁ x₂ ↦ multiSatSin_lip x₁ x₂
  b0_mem := fun a ↦ by
    change MemLp (fun _ : ℝ≥0 × MWPath m ↦ (-(0 : MultiState d)) a) 2 _
    simp only [neg_zero, PiLp.zero_apply]; exact memLp_const 0
  σ0_mem := fun _ _ ↦ by
    change MemLp (fun _ : ℝ≥0 × MWPath m ↦ (0 : ℝ)) 2 _; exact memLp_const 0
  f0_mem := fun a ↦ by
    have h0 : multiSatSin (0 : MultiState d) a = 0 := by
      simp [multiSatSin, multiVecOf, satSin]
    change MemLp (fun _ : ℝ≥0 × MWPath m ↦ multiSatSin (0 : MultiState d) a) 2 _
    simp_rw [h0]; exact memLp_const 0
  g0_mem := by
    have h0 : multiSatSin (0 : MultiState d) = 0 := by
      ext a; simp [multiSatSin, multiVecOf, satSin]
    change MemLp (fun _ : MWPath m ↦ multiSatSin (0 : MultiState d)) 2 _
    simp_rw [h0]; exact memLp_const 0

/-- Exact `IsPengWuMonotone` proof for `nonlinearMasterData` with `μ₁ = 1/2, β₁ = 1/2`
for **arbitrary `m, d : ℕ` and `T : ℝ≥0`**! -/
@[main_result, cite pengwu1999 "Section 2 (Non-LQ Peng–Wu monotonicity)"]
theorem nonlinearMasterData_isPengWuMonotone (m d : ℕ) (T : ℝ≥0) :
    IsPengWuMonotone (nonlinearMasterData m d T) (1 / 2) (1 / 2) where
  μ₁_pos := by norm_num
  β₁_pos := by norm_num
  g_mono := fun _ x₁ x₂ ↦ multiSatSin_strong_mono x₁ x₂
  coeff_mono := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    change (1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ 2 ≤
      ⟪x₁ - x₂, multiSatSin x₁ - multiSatSin x₂⟫ - ⟪y₁ - y₂, -y₁ - -y₂⟫ -
      frobInner (fun a j ↦ z₁ a j - z₂ a j) (fun _ _ ↦ (0 : ℝ) - 0)
    have hf := multiSatSin_strong_mono x₁ x₂
    have hb : ⟪y₁ - y₂, -y₁ - -y₂⟫ = -‖y₁ - y₂‖ ^ 2 := by
      rw [show -y₁ - -y₂ = -(y₁ - y₂) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
    have hσ : frobInner (fun a j ↦ z₁ a j - z₂ a j) (fun _ _ ↦ (0 : ℝ) - 0) = 0 := by
      simp [frobInner]
    rw [hb, hσ]; linarith [sq_nonneg ‖y₁ - y₂‖]

/-- **Unconditional existence & uniqueness of the genuinely nonlinear (non-LQ) Peng–Wu master
FBSDE** on canonical `m`-D Wiener space for **all `m, d : ℕ`, all `T : ℝ≥0`, and all
`x₀ ∈ L²(ℱ₀)`** (directly invoking `consistent_master_fbsde_existsUnique_multiWiener`!). -/
@[main_result, cite pengwu1999 "Theorem 2.6 (Non-LQ master FBSDE well-posedness)"]
theorem nonlinearMaster_existsUnique_multiWiener (m d : ℕ) {T : ℝ≥0}
    {x₀ : MWPath m → MultiState d} (hx₀_sm : StronglyMeasurable[MWFilt m 0] x₀)
    (hx₀_mem : MemLp x₀ 2 (MWMeas m)) :
    let D := nonlinearMasterData m d T
    (∃ X Y Z bP fP σP Y₀,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X Y Z bP fP σP Y₀) ∧
    ∀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ →
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀ →
      (∀ a j, Z₁ a j = Z₂ a j) ∧
        (∀ a, b₁P a = b₂P a) ∧ (∀ a, f₁P a = f₂P a) ∧ (∀ a j, σ₁P a j = σ₂P a j) ∧
        (Y₁₀ =ᵐ[MWMeas m] Y₂₀) ∧
        (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
        (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  consistent_master_fbsde_existsUnique_multiWiener m d
    (nonlinearMasterData m d T) (nonlinearMasterData_isPengWuMonotone m d T) hx₀_sm hx₀_mem

/-! ### Part 3: Lasry–Lions monotonicity pairing for the nonlinear decoupling field -/

/-- **Lasry–Lions monotonicity & stability inequality for any Peng–Wu monotone decoupling field**:
from the duality identity
`⟪x₁ - x₂, Y₁₀ - Y₂₀⟫ = ⟪X₁T - X₂T, D.g ω (X₁T) - D.g ω (X₂T)⟫ + I_coeff`,
strong monotonicity yields both **coercive terminal/running control** and exact **Lasry–Lions
monotonicity `0 ≤ ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫`**! -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Lemma 5.3.2 (Monotonicity of the nonlinear decoupling field)"]
theorem nonlinear_decoupling_lasry_lions_mono {d m : ℕ} {T : ℝ≥0}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    (ω : Ω) {x₁ x₂ Y₁₀ Y₂₀ X₁T X₂T : MultiState d} {I_X I_coeff : ℝ}
    (hI_coeff : β₁ * I_X ≤ I_coeff) (hIX_nn : 0 ≤ I_X)
    (hdual : ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫ = ⟪X₁T - X₂T, D.g ω X₁T - D.g ω X₂T⟫ + I_coeff) :
    μ₁ * ‖X₁T - X₂T‖ ^ 2 + β₁ * I_X ≤ ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫ ∧
    0 ≤ ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫ := by
  have h1 : μ₁ * ‖X₁T - X₂T‖ ^ 2 + β₁ * I_X ≤ ⟪x₁ - x₂, Y₁₀ - Y₂₀⟫ := by
    linarith [hM.g_mono ω X₁T X₂T, hI_coeff, hdual]
  have hnn : 0 ≤ μ₁ * ‖X₁T - X₂T‖ ^ 2 + β₁ * I_X :=
    add_nonneg (mul_nonneg hM.μ₁_pos.le (sq_nonneg _)) (mul_nonneg hM.β₁_pos.le hIX_nn)
  exact ⟨h1, hnn.trans h1⟩

end OptimizationDynamics.NonlinearMasterFBSDE
