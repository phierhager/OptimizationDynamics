/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.MasterFBSDEUnconditional
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiItoProduct
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDE
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEEnergy
public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Genuinely Nonlinear (Non-LQ) Monotone Master Equation via Peng–Wu FBSDEs

Formalizes the **general nonlinear Peng–Wu monotone master FBSDE class** on canonical
`m`-dimensional Wiener space and on arbitrary filtered Brownian spaces, **eliminating `hdual`
completely** by deriving the exact Itô duality identity directly from
`multiItoProduct_expected_eq`:

1. **General class of smooth non-affine strongly monotone nonlinearities**:
   - `genNonlin c φ x := x + c * φ x` for ANY `L`-Lipschitz `φ : ℝ → ℝ` with `|c| * L < 1`:
     globally `(1 + |c| * L)`-Lipschitz, `(1 - |c| * L)`-strongly monotone, and provably
     non-affine whenever `φ` is non-affine!
   - Coordinatewise lift `multiGenNonlin c φ : MultiState d → MultiState d` in arbitrary `d : ℕ`.
   - Concrete benchmark `satSin x = x + (1 / 2) * sin x` (`satSin_lip`, `satSin_strong_mono`,
     `satSin_not_affine`).
2. **General nonlinear Peng–Wu master FBSDE solution map (`masterDecouplingY0`)**:
   - `genNonlinMasterData`: builds a valid `MultiFBSDEData` with `IsPengWuMonotone` for ANY
     coordinatewise `L`-Lipschitz nonlinearities `φ_a` with `|c| * L < 1` (and optional linear
     drift coupling `κ > 0`) on canonical `m`-D Wiener space for all `m, d : ℕ`, `T : ℝ≥0`.
   - `general_nonlinear_master_fbsde_existsUnique`: unconditional global existence & uniqueness
     for **ANY** `IsPengWuMonotone` `MultiFBSDEData` `D` on canonical `m`-D Wiener space, directly
     constructing the unique decoupling map `masterDecouplingY0 D hM`.
3. **Unconditional Peng–Wu Itô Duality, Lasry–Lions Monotonicity & Global `L²` Lipschitz Stability
   (ZERO `hdual` hypothesis!)**:
   - `pengWu_ito_duality_identity`: derives the exact `L²` duality identity directly from
     `multiItoProduct_expected_eq` for ANY two solutions starting at ANY `x₁, x₂ ∈ L²(ℱ₀)`.
   - `nonlinear_decoupling_lasry_lions_mono`: proves unconditional coercive terminal/running
     control AND exact Lasry–Lions monotonicity `0 ≤ 𝔼⟪x₁ - x₂, Y₁₀ - Y₂₀⟫` (zero `hdual`!).
   - `master_decoupling_lipschitz_L2`: proves **unconditional global `L²` Lipschitz continuity**
     of the constructed decoupling field `x₀ ↦ Y₀(x₀)` and state/adjoint triple `(X, Y, Z, X_T)`
     on arbitrary finite horizon `T : ℝ≥0`, combining `pengWu_ito_duality_identity` with
     `multi_bsde_stability_le` and Young's inequality!

## References
* Existing keys in `docs/references.bib`: `pengwu1999`, `carmonadelarue2018`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open OptimizationDynamics.Game.MeanField.MasterFBSDEUnconditional
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamics.NonlinearMasterFBSDE

/-! ### Part 1: General non-affine strongly monotone nonlinearities & `satSin` benchmark -/

/-- General strongly monotone nonlinear perturbation `genNonlin c φ x = x + c * φ x`. -/
noncomputable def genNonlin (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := x + c * φ x

/-- `genNonlin c φ` is globally `(1 + |c| * L)`-Lipschitz whenever `φ` is `L`-Lipschitz. -/
theorem genNonlin_lip {c L : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x₁ x₂, |φ x₁ - φ x₂| ≤ L * |x₁ - x₂|) (x₁ x₂ : ℝ) :
    |genNonlin c φ x₁ - genNonlin c φ x₂| ≤ (1 + |c| * L) * |x₁ - x₂| := by
  have heq : genNonlin c φ x₁ - genNonlin c φ x₂ =
      (x₁ - x₂) + c * (φ x₁ - φ x₂) := by unfold genNonlin; ring
  rw [heq]
  calc |(x₁ - x₂) + c * (φ x₁ - φ x₂)|
      ≤ |x₁ - x₂| + |c * (φ x₁ - φ x₂)| := abs_add_le _ _
    _ = |x₁ - x₂| + |c| * |φ x₁ - φ x₂| := by rw [abs_mul]
    _ ≤ |x₁ - x₂| + |c| * (L * |x₁ - x₂|) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hφ x₁ x₂) (abs_nonneg c)) _
    _ = (1 + |c| * L) * |x₁ - x₂| := by ring

/-- `genNonlin c φ` is globally `(1 - |c| * L)`-strongly monotone whenever `φ` is `L`-Lipschitz. -/
theorem genNonlin_strong_mono {c L : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x₁ x₂, |φ x₁ - φ x₂| ≤ L * |x₁ - x₂|) (x₁ x₂ : ℝ) :
    (1 - |c| * L) * (x₁ - x₂) ^ 2 ≤
      (x₁ - x₂) * (genNonlin c φ x₁ - genNonlin c φ x₂) := by
  have heq : genNonlin c φ x₁ - genNonlin c φ x₂ =
      (x₁ - x₂) + c * (φ x₁ - φ x₂) := by unfold genNonlin; ring
  rw [heq, mul_add]
  have habs : |(x₁ - x₂) * (c * (φ x₁ - φ x₂))| ≤ |c| * L * (x₁ - x₂) ^ 2 := by
    rw [abs_mul, abs_mul, ← sq_abs (x₁ - x₂)]
    calc |x₁ - x₂| * (|c| * |φ x₁ - φ x₂|)
        ≤ |x₁ - x₂| * (|c| * (L * |x₁ - x₂|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hφ x₁ x₂) (abs_nonneg c)) (abs_nonneg _)
      _ = |c| * L * |x₁ - x₂| ^ 2 := by ring
  linarith [(abs_le.mp habs).1]

/-- If `c ≠ 0` and `φ` is non-affine, then `genNonlin c φ` is provably non-affine (non-LQ). -/
theorem genNonlin_not_affine {c : ℝ} (hc : c ≠ 0) {φ : ℝ → ℝ}
    (hφ : ¬ ∃ a b : ℝ, ∀ x : ℝ, φ x = a * x + b) :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, genNonlin c φ x = a * x + b := by
  rintro ⟨a, b, h⟩
  refine hφ ⟨(a - 1) / c, b / c, fun x ↦ ?_⟩
  have hx := h x
  unfold genNonlin at hx
  field_simp [hc]
  linarith

/-- Coordinatewise lift of a family of scalar nonlinearities to `MultiState d`. -/
noncomputable def multiGenNonlin {d : ℕ} (c : ℝ) (φ : Fin d → ℝ → ℝ)
    (x : MultiState d) : MultiState d :=
  multiVecOf fun a ↦ genNonlin c (φ a) (x a)

/-- `multiGenNonlin c φ` is globally `(1 + |c| * L)`-Lipschitz on `MultiState d`. -/
theorem multiGenNonlin_lip {d : ℕ} {c L : ℝ} (hL : 0 ≤ L) {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ a x₁ x₂, |φ a x₁ - φ a x₂| ≤ L * |x₁ - x₂|) (x₁ x₂ : MultiState d) :
    ‖multiGenNonlin c φ x₁ - multiGenNonlin c φ x₂‖ ≤ (1 + |c| * L) * ‖x₁ - x₂‖ := by
  have h1cL : 0 ≤ 1 + |c| * L := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg h1cL (norm_nonneg _))
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [multiGenNonlin, multiVecOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, PiLp.sub_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (genNonlin_lip (c := c) (hφ a) (x₁.ofLp a) (x₂.ofLp a)) 2
  rw [sq_abs, mul_pow, sq_abs] at h
  change (genNonlin c (φ a) (x₁.ofLp a) - genNonlin c (φ a) (x₂.ofLp a)) *
      (genNonlin c (φ a) (x₁.ofLp a) - genNonlin c (φ a) (x₂.ofLp a)) ≤
    (1 + |c| * L) ^ 2 * ((x₁.ofLp a - x₂.ofLp a) * (x₁.ofLp a - x₂.ofLp a))
  nlinarith

/-- `multiGenNonlin c φ` is globally `(1 - |c| * L)`-strongly monotone on `MultiState d`. -/
theorem multiGenNonlin_strong_mono {d : ℕ} {c L : ℝ} {φ : Fin d → ℝ → ℝ}
    (hφ : ∀ a x₁ x₂, |φ a x₁ - φ a x₂| ≤ L * |x₁ - x₂|) (x₁ x₂ : MultiState d) :
    (1 - |c| * L) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, multiGenNonlin c φ x₁ - multiGenNonlin c φ x₂⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [multiGenNonlin, multiVecOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, PiLp.sub_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := genNonlin_strong_mono (c := c) (hφ a) (x₁.ofLp a) (x₂.ofLp a)
  change (1 - |c| * L) * ((x₁.ofLp a - x₂.ofLp a) * (x₁.ofLp a - x₂.ofLp a)) ≤
    (genNonlin c (φ a) (x₁.ofLp a) - genNonlin c (φ a) (x₂.ofLp a)) *
      (x₁.ofLp a - x₂.ofLp a)
  nlinarith

/-- Smooth non-affine strongly monotone scalar nonlinearity `satSin x = x + (1/2) * sin x`. -/
noncomputable def satSin (x : ℝ) : ℝ := genNonlin (1 / 2) Real.sin x

/-- `satSin` is globally `(3 / 2)`-Lipschitz on `ℝ`. -/
theorem satSin_lip (x₁ x₂ : ℝ) : |satSin x₁ - satSin x₂| ≤ (3 / 2 : ℝ) * |x₁ - x₂| := by
  have h := genNonlin_lip (c := (1 / 2 : ℝ)) (L := 1)
    (fun a b ↦ by simpa using Real.abs_sin_sub_sin_le a b) x₁ x₂
  norm_num at h
  exact h

/-- `satSin` is globally `(1 / 2)`-strongly monotone on `ℝ`. -/
theorem satSin_strong_mono (x₁ x₂ : ℝ) :
    (1 / 2 : ℝ) * (x₁ - x₂) ^ 2 ≤ (x₁ - x₂) * (satSin x₁ - satSin x₂) := by
  have h := genNonlin_strong_mono (c := (1 / 2 : ℝ)) (L := 1)
    (fun a b ↦ by simpa using Real.abs_sin_sub_sin_le a b) x₁ x₂
  norm_num at h
  exact h

/-- **Provably non-LQ / non-affine**: `satSin` is NOT of the form `a * x + b`. -/
@[main_result, folklore]
theorem satSin_not_affine : ¬ ∃ a b : ℝ, ∀ x : ℝ, satSin x = a * x + b := by
  refine genNonlin_not_affine (by norm_num) ?_
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have hpi := h Real.pi
  have hhalf := h (Real.pi / 2)
  simp only [Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two, mul_zero, zero_add] at h0 hpi hhalf
  linarith

/-- Componentwise lift of `satSin` to `MultiState d = EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multiSatSin {d : ℕ} (x : MultiState d) : MultiState d :=
  multiGenNonlin (1 / 2) (fun _ ↦ Real.sin) x

/-- `multiSatSin` is globally `(3 / 2)`-Lipschitz on `MultiState d`. -/
theorem multiSatSin_lip {d : ℕ} (x₁ x₂ : MultiState d) :
    ‖multiSatSin x₁ - multiSatSin x₂‖ ≤ (3 / 2 : ℝ) * ‖x₁ - x₂‖ := by
  have h := multiGenNonlin_lip (c := (1 / 2 : ℝ)) (L := 1) zero_le_one
    (fun _ a b ↦ by simpa using Real.abs_sin_sub_sin_le a b) x₁ x₂
  norm_num at h
  exact h

/-- `multiSatSin` is globally `(1 / 2)`-strongly monotone on `MultiState d`. -/
theorem multiSatSin_strong_mono {d : ℕ} (x₁ x₂ : MultiState d) :
    (1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, multiSatSin x₁ - multiSatSin x₂⟫ := by
  have h := multiGenNonlin_strong_mono (c := (1 / 2 : ℝ)) (L := 1)
    (fun _ a b ↦ by simpa using Real.abs_sin_sub_sin_le a b) x₁ x₂
  norm_num at h
  exact h

/-! ### Part 2: General nonlinear Peng–Wu `MultiFBSDEData` & decoupling field map -/

/-- **General nonlinear (non-LQ) Peng–Wu coupled FBSDE data** on canonical `m`-D Wiener space
for ANY family of `L_φ`-Lipschitz nonlinearities `φ : Fin d → ℝ → ℝ`, coupling strength `c`,
and drift coupling `κ ≥ 0` (with optional constant diffusion `σ₀`):
* `b(t, ω, x, y, z) = -κ • y`,
* `σ(t, ω, x, y, z) = σ₀`,
* `f(t, ω, x, y, z) = multiGenNonlin c φ x`,
* `g(ω, x) = multiGenNonlin c φ x`. -/
noncomputable def genNonlinMasterData (m d : ℕ) (T : ℝ≥0)
    (κ c L_φ : ℝ) (hκ : 0 ≤ κ) (hL : 0 ≤ L_φ)
    (φ : Fin d → ℝ → ℝ) (hφ : ∀ a x₁ x₂, |φ a x₁ - φ a x₂| ≤ L_φ * |x₁ - x₂|)
    (σ₀ : Fin d → Fin m → ℝ) :
    MultiFBSDEData (MWFilt m) (MWMeas m) T d m where
  b := fun _ _ _ y _ ↦ (-κ) • y
  σ := fun _ _ _ _ _ ↦ σ₀
  f := fun _ _ x _ _ ↦ multiGenNonlin c φ x
  g := fun _ x ↦ multiGenNonlin c φ x
  L := ⟨max κ (1 + |c| * L_φ), le_trans hκ (le_max_left _ _)⟩
  b_sm := fun _ _ _ ↦ stronglyMeasurable_const
  σ_sm := fun _ _ _ _ _ ↦ stronglyMeasurable_const
  f_sm := fun _ _ _ ↦ stronglyMeasurable_const
  g_sm := fun _ ↦ stronglyMeasurable_const
  b_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    change ‖(-κ) • y₁ - (-κ) • y₂‖ ≤
      max κ (1 + |c| * L_φ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt _)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hκ]
    have h1 : κ ≤ max κ (1 + |c| * L_φ) := le_max_left _ _
    have hnn : 0 ≤ max κ (1 + |c| * L_φ) := le_trans hκ h1
    calc κ * ‖y₁ - y₂‖
        ≤ max κ (1 + |c| * L_φ) * ‖y₁ - y₂‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ max κ (1 + |c| * L_φ) *
            (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [norm_nonneg (x₁ - x₂),
              Real.sqrt_nonneg (frobNormSq fun a j ↦ z₁ a j - z₂ a j)]) hnn
  σ_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    have h0 : frobNormSq (fun a j ↦ σ₀ a j - σ₀ a j) = 0 := by simp [frobNormSq, frobInner]
    rw [h0, Real.sqrt_zero]
    exact mul_nonneg (le_trans hκ (le_max_left _ _))
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _))
  f_lip := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    change ‖multiGenNonlin c φ x₁ - multiGenNonlin c φ x₂‖ ≤
      max κ (1 + |c| * L_φ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt _)
    have h1 : 1 + |c| * L_φ ≤ max κ (1 + |c| * L_φ) := le_max_right _ _
    have hnn : 0 ≤ max κ (1 + |c| * L_φ) := le_trans hκ (le_max_left _ _)
    calc ‖multiGenNonlin c φ x₁ - multiGenNonlin c φ x₂‖
        ≤ (1 + |c| * L_φ) * ‖x₁ - x₂‖ := multiGenNonlin_lip hL hφ x₁ x₂
      _ ≤ max κ (1 + |c| * L_φ) * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ max κ (1 + |c| * L_φ) *
            (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [norm_nonneg (y₁ - y₂),
              Real.sqrt_nonneg (frobNormSq fun a j ↦ z₁ a j - z₂ a j)]) hnn
  g_lip := fun _ x₁ x₂ ↦
    (multiGenNonlin_lip hL hφ x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  b0_mem := fun a ↦ by
    change MemLp (fun _ : ℝ≥0 × MWPath m ↦ ((-κ) • (0 : MultiState d)) a) 2 _
    simp only [smul_zero, PiLp.zero_apply]; exact memLp_const 0
  σ0_mem := fun a j ↦ by
    change MemLp (fun _ : ℝ≥0 × MWPath m ↦ σ₀ a j) 2 _; exact memLp_const (σ₀ a j)
  f0_mem := fun a ↦ by
    change MemLp (fun _ : ℝ≥0 × MWPath m ↦ multiGenNonlin c φ 0 a) 2 _
    exact memLp_const _
  g0_mem := by
    change MemLp (fun _ : MWPath m ↦ multiGenNonlin c φ 0) 2 _
    exact memLp_const _

/-- Exact `IsPengWuMonotone` proof for the general nonlinear family `genNonlinMasterData`
with monotonicity constant `1 - |c| * L_φ > 0` for **arbitrary `m, d : ℕ`, `T : ℝ≥0`, `σ₀`**!
Ref: [pengwu1999]. -/
@[main_result, cite pengwu1999 "Section 2 (General non-LQ Peng–Wu monotonicity)"]
theorem genNonlinMasterData_isPengWuMonotone (m d : ℕ) (T : ℝ≥0)
    (κ c L_φ : ℝ) (hκ : 0 ≤ κ) (hL : 0 ≤ L_φ) (hstrict : |c| * L_φ < 1)
    (φ : Fin d → ℝ → ℝ) (hφ : ∀ a x₁ x₂, |φ a x₁ - φ a x₂| ≤ L_φ * |x₁ - x₂|)
    (σ₀ : Fin d → Fin m → ℝ) :
    IsPengWuMonotone (genNonlinMasterData m d T κ c L_φ hκ hL φ hφ σ₀)
      (1 - |c| * L_φ) (1 - |c| * L_φ) where
  μ₁_pos := sub_pos.mpr hstrict
  β₁_pos := sub_pos.mpr hstrict
  g_mono := fun _ x₁ x₂ ↦ multiGenNonlin_strong_mono hφ x₁ x₂
  coeff_mono := fun _ _ x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
    change (1 - |c| * L_φ) * ‖x₁ - x₂‖ ^ 2 ≤
      ⟪x₁ - x₂, multiGenNonlin c φ x₁ - multiGenNonlin c φ x₂⟫ -
      ⟪y₁ - y₂, (-κ) • y₁ - (-κ) • y₂⟫ -
      frobInner (fun a j ↦ z₁ a j - z₂ a j) (fun a j ↦ σ₀ a j - σ₀ a j)
    have hf := multiGenNonlin_strong_mono (c := c) hφ x₁ x₂
    have hb : ⟪y₁ - y₂, (-κ) • y₁ - (-κ) • y₂⟫ = -κ * ‖y₁ - y₂‖ ^ 2 := by
      rw [← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hσ : frobInner (fun a j ↦ z₁ a j - z₂ a j) (fun a j ↦ σ₀ a j - σ₀ a j) = 0 := by
      simp [frobInner]
    rw [hb, hσ]
    linarith [mul_nonneg hκ (sq_nonneg ‖y₁ - y₂‖)]

/-- Benchmark instantiation `nonlinearMasterData` (`satSin`, `κ = 1`, `σ₀ = 0`). -/
noncomputable def nonlinearMasterData (m d : ℕ) (T : ℝ≥0) :
    MultiFBSDEData (MWFilt m) (MWMeas m) T d m :=
  genNonlinMasterData m d T 1 (1 / 2) 1 zero_le_one zero_le_one
    (fun _ ↦ Real.sin) (fun _ a b ↦ by simpa using Real.abs_sin_sub_sin_le a b) (fun _ _ ↦ 0)

/-- Exact `IsPengWuMonotone` proof for `nonlinearMasterData` with `μ₁ = 1/2, β₁ = 1/2`.
Ref: [pengwu1999]. -/
@[main_result, cite pengwu1999 "Section 2 (Non-LQ Peng–Wu monotonicity)"]
theorem nonlinearMasterData_isPengWuMonotone (m d : ℕ) (T : ℝ≥0) :
    IsPengWuMonotone (nonlinearMasterData m d T) (1 / 2) (1 / 2) := by
  have h := genNonlinMasterData_isPengWuMonotone m d T 1 (1 / 2) 1 zero_le_one zero_le_one
    (by norm_num) (fun _ ↦ Real.sin) (fun _ a b ↦ by simpa using Real.abs_sin_sub_sin_le a b)
    (fun _ _ ↦ 0)
  norm_num at h
  exact h

/-- **Genuinely constructed decoupling field `x₀ ↦ Y₀(x₀)`** for ANY Peng–Wu monotone nonlinear
`MultiFBSDEData` on canonical `m`-dimensional Wiener space, defined via
`consistent_master_fbsde_existsUnique_multiWiener` (zero `HasMultiMRT`, zero LQ ansatz!). -/
noncomputable def masterDecouplingY0 {m d : ℕ} {T : ℝ≥0}
    (D : MultiFBSDEData (MWFilt m) (MWMeas m) T d m) {μ₁ β₁ : ℝ}
    (hM : IsPengWuMonotone D μ₁ β₁)
    (x₀ : MWPath m → MultiState d) (hx₀_sm : StronglyMeasurable[MWFilt m 0] x₀)
    (hx₀_mem : MemLp x₀ 2 (MWMeas m)) : MWPath m → MultiState d :=
  Classical.choose
    (Classical.choose_spec
      (Classical.choose_spec
        (Classical.choose_spec
          (Classical.choose_spec
            (Classical.choose_spec
              (Classical.choose_spec
                (consistent_master_fbsde_existsUnique_multiWiener m d D hM hx₀_sm hx₀_mem).1))))))

/-- The constructed `masterDecouplingY0` is genuinely the initial value `Y₀` of the unique
global solution of the nonlinear Peng–Wu master FBSDE. -/
theorem masterDecouplingY0_spec {m d : ℕ} {T : ℝ≥0}
    (D : MultiFBSDEData (MWFilt m) (MWMeas m) T d m) {μ₁ β₁ : ℝ}
    (hM : IsPengWuMonotone D μ₁ β₁)
    {x₀ : MWPath m → MultiState d} (hx₀_sm : StronglyMeasurable[MWFilt m 0] x₀)
    (hx₀_mem : MemLp x₀ 2 (MWMeas m)) :
    ∃ X Y Z bP fP σP,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X Y Z bP fP σP
        (masterDecouplingY0 D hM x₀ hx₀_sm hx₀_mem) := by
  have hex := (consistent_master_fbsde_existsUnique_multiWiener m d D hM hx₀_sm hx₀_mem).1
  unfold masterDecouplingY0
  set h1 := Classical.choose_spec hex
  set h2 := Classical.choose_spec h1
  set h3 := Classical.choose_spec h2
  set h4 := Classical.choose_spec h3
  set h5 := Classical.choose_spec h4
  set h6 := Classical.choose_spec h5
  exact ⟨_, _, _, _, _, _, Classical.choose_spec h6⟩

/-- **Unconditional existence & uniqueness for the `nonlinearMasterData` benchmark**.
Ref: [pengwu1999]. -/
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

/-- **Unconditional existence & uniqueness for the general nonlinear family `genNonlinMasterData`**
(all `m, d : ℕ`, `T : ℝ≥0`, `κ ≥ 0`, `σ₀`, and any `L_φ`-Lipschitz `φ` with `|c| * L_φ < 1`).
Ref: [pengwu1999]. -/
@[main_result, cite pengwu1999 "Theorem 2.6 (General non-LQ master FBSDE well-posedness)"]
theorem genNonlinMaster_existsUnique_multiWiener (m d : ℕ) {T : ℝ≥0}
    (κ c L_φ : ℝ) (hκ : 0 ≤ κ) (hL : 0 ≤ L_φ) (hstrict : |c| * L_φ < 1)
    (φ : Fin d → ℝ → ℝ) (hφ : ∀ a x₁ x₂, |φ a x₁ - φ a x₂| ≤ L_φ * |x₁ - x₂|)
    (σ₀ : Fin d → Fin m → ℝ)
    {x₀ : MWPath m → MultiState d} (hx₀_sm : StronglyMeasurable[MWFilt m 0] x₀)
    (hx₀_mem : MemLp x₀ 2 (MWMeas m)) :
    let D := genNonlinMasterData m d T κ c L_φ hκ hL φ hφ σ₀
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
    (genNonlinMasterData m d T κ c L_φ hκ hL φ hφ σ₀)
    (genNonlinMasterData_isPengWuMonotone m d T κ c L_φ hκ hL hstrict φ hφ σ₀)
    hx₀_sm hx₀_mem

/-! ### Part 3: Unconditional Itô duality, Lasry–Lions monotonicity & `L²` Lipschitz stability -/

section UnconditionalDuality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

private lemma scalarDriftMod_sub_ae {T : ℝ≥0}
    (u₁ u₂ : Fin d → PredictableL2 μ ℱ T) (a : Fin d) :
    ∀ᵐ ω ∂μ, ∀ r ≤ T,
      scalarDriftMod T ℱ (u₁ a) r ω - scalarDriftMod T ℱ (u₂ a) r ω =
        scalarDriftMod T ℱ (u₁ a - u₂ a) r ω := by
  have hprod := ae_prod_of_ae_trim
    ((Lp.stronglyMeasurable (u₁ a)).sub (Lp.stronglyMeasurable (u₂ a)))
    (Lp.stronglyMeasurable (u₁ a - u₂ a)) (Lp.coeFn_sub (u₁ a) (u₂ a)).symm
  have hsw := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
      |>.quasiMeasurePreserving.ae hprod)
  filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (u₁ a),
    scalarDriftMod_eq_setIntegral_all T ℱ (u₂ a),
    scalarDriftMod_eq_setIntegral_all T ℱ (u₁ a - u₂ a),
    memLp_time_slice_of_predictableL2 (u₁ a),
    memLp_time_slice_of_predictableL2 (u₂ a), hsw] with ω h1 h2 h3 hm1 hm2 hda r hr
  rw [h1 r hr, h2 r hr, h3 r hr,
    ← integral_sub ((hm1.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))
      ((hm2.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))]
  exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
    (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl) hda))

private lemma scalarDriftMod_neg_sub_ae {T : ℝ≥0}
    (f₁ f₂ : Fin d → PredictableL2 μ ℱ T) (a : Fin d) :
    ∀ᵐ ω ∂μ, ∀ r ≤ T,
      scalarDriftMod T ℱ (-f₁ a) r ω - scalarDriftMod T ℱ (-f₂ a) r ω =
        scalarDriftMod T ℱ (-(f₁ a - f₂ a)) r ω := by
  have htrim : (fun p : ℝ≥0 × Ω ↦ ⇑(-f₁ a) p - ⇑(-f₂ a) p) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      fun p ↦ ⇑(-(f₁ a - f₂ a)) p := by
    filter_upwards [Lp.coeFn_neg (f₁ a), Lp.coeFn_neg (f₂ a),
      Lp.coeFn_neg (f₁ a - f₂ a), Lp.coeFn_sub (f₁ a) (f₂ a)] with p h1 h2 h3 h4
    dsimp only [Pi.neg_apply, Pi.sub_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  have hprod := ae_prod_of_ae_trim
    ((Lp.stronglyMeasurable (-f₁ a)).sub (Lp.stronglyMeasurable (-f₂ a)))
    (Lp.stronglyMeasurable (-(f₁ a - f₂ a))) htrim
  have hsw := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
      |>.quasiMeasurePreserving.ae hprod)
  filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (-f₁ a),
    scalarDriftMod_eq_setIntegral_all T ℱ (-f₂ a),
    scalarDriftMod_eq_setIntegral_all T ℱ (-(f₁ a - f₂ a)),
    memLp_time_slice_of_predictableL2 (-f₁ a),
    memLp_time_slice_of_predictableL2 (-f₂ a), hsw] with ω h1 h2 h3 hm1 hm2 hda r hr
  rw [h1 r hr, h2 r hr, h3 r hr,
    ← integral_sub ((hm1.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))
      ((hm2.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))]
  exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
    (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl) hda))

private lemma diff_process_ae_eq (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {x₁₀ x₂₀ : Ω → MultiState d}
    (u₁ u₂ : Fin d → PredictableL2 μ ℱ T) (v₁ v₂ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (P₁ P₂ : ℝ≥0 → Ω → MultiState d)
    (hP₁ : ∀ᵐ ω ∂μ, ∀ t ≤ T, P₁ t ω = multiItoProcess hW T x₁₀ u₁ v₁ t ω)
    (hP₂ : ∀ᵐ ω ∂μ, ∀ t ≤ T, P₂ t ω = multiItoProcess hW T x₂₀ u₂ v₂ t ω) :
    ∀ᵐ ω ∂μ, ∀ r ≤ T,
      P₁ r ω - P₂ r ω =
        multiItoProcess hW T (x₁₀ - x₂₀) (fun a ↦ u₁ a - u₂ a) (fun a j ↦ v₁ a j - v₂ a j) r ω := by
  filter_upwards [hP₁, hP₂, ae_all_iff.mpr (scalarDriftMod_sub_ae u₁ u₂),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
      itoContinuousMod_sub_all hW T j (v₁ a j) (v₂ a j)] with ω h1 h2 hD hM r hr
  ext a
  rw [h1 r hr, h2 r hr]
  simp only [multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
    PiLp.sub_apply, PiLp.add_apply, Pi.sub_apply]
  have hma : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (v₁ a j) r ω) -
      (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (v₂ a j) r ω) =
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (v₁ a j - v₂ a j) r ω := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hM a j r hr
  linarith [hD a r hr]

private lemma diff_backward_ae_eq (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {y₁₀ y₂₀ : Ω → MultiState d}
    (f₁ f₂ : Fin d → PredictableL2 μ ℱ T) (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (Y₁ Y₂ : ℝ≥0 → Ω → MultiState d)
    (hY₁ : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = multiItoProcess hW T y₁₀ (fun a ↦ -f₁ a) Z₁ t ω)
    (hY₂ : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₂ t ω = multiItoProcess hW T y₂₀ (fun a ↦ -f₂ a) Z₂ t ω) :
    ∀ᵐ ω ∂μ, ∀ r ≤ T,
      Y₁ r ω - Y₂ r ω =
        multiItoProcess hW T (y₁₀ - y₂₀) (fun a ↦ -(f₁ a - f₂ a))
          (fun a j ↦ Z₁ a j - Z₂ a j) r ω := by
  filter_upwards [hY₁, hY₂, ae_all_iff.mpr (scalarDriftMod_neg_sub_ae f₁ f₂),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
      itoContinuousMod_sub_all hW T j (Z₁ a j) (Z₂ a j)] with ω h1 h2 hD hM r hr
  ext a
  rw [h1 r hr, h2 r hr]
  simp only [multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
    PiLp.sub_apply, PiLp.add_apply, Pi.sub_apply]
  have hma : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₁ a j) r ω) -
      (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₂ a j) r ω) =
      ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₁ a j - Z₂ a j) r ω := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hM a j r hr
  linarith [hD a r hr]

/-- **Unconditional Peng–Wu Itô duality identity (ZERO `hdual` hypothesis!)**:
derived directly from `multiItoProduct_expected_eq` for ANY coupled FBSDE data `D` and ANY two
strong predictable `L²` solutions starting at arbitrary `x₁, x₂ ∈ L²(ℱ₀)`. Ref: [pengwu1999]. -/
@[main_result, cite pengwu1999 "Section 2 (Itô duality identity for coupled FBSDEs)"]
theorem pengWu_ito_duality_identity
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m)
    {x₁ x₂ : Ω → MultiState d}
    (hx₁_sm : StronglyMeasurable[ℱ 0] x₁) (hx₂_sm : StronglyMeasurable[ℱ 0] x₂)
    (hx₁_mem : MemLp x₁ 2 μ) (hx₂_mem : MemLp x₂ 2 μ)
    {X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T}
    {σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₁ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₂ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀) :
    (∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ) =
      (∫ ω, ⟪X₁ T ω - X₂ T ω, D.g ω (X₁ T ω) - D.g ω (X₂ T ω)⟫ ∂μ) +
      ∫ r in Set.Ioc 0 T,
        (∫ ω,
          ⟪X₁ r ω - X₂ r ω,
            D.f r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.f r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          ⟪Y₁ r ω - Y₂ r ω,
            D.b r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.b r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          frobInner (fun a j ↦ ⇑(Z₁ a j) (r, ω) - ⇑(Z₂ a j) (r, ω))
            (fun a j ↦ D.σ r ω (X₁ r ω) (Y₁ r ω) (fun c k ↦ ⇑(Z₁ c k) (r, ω)) a j -
                       D.σ r ω (X₂ r ω) (Y₂ r ω) (fun c k ↦ ⇑(Z₂ c k) (r, ω)) a j) ∂μ)
        ∂timeMeasure := by
  let ΔX := multiItoProcess hW T (x₁ - x₂) (fun a ↦ b₁P a - b₂P a)
    (fun a j ↦ σ₁P a j - σ₂P a j)
  let ΔY := multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
    (fun a j ↦ Z₁ a j - Z₂ a j)
  have hdual := multiItoProduct_expected_eq hW le_rfl
    (hx₁_sm.sub hx₂_sm) (hS₁.Y₀_sm.sub hS₂.Y₀_sm)
    (hx₁_mem.sub hx₂_mem) (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
    (fun a ↦ b₁P a - b₂P a) (fun a ↦ -(f₁P a - f₂P a))
    (fun a j ↦ σ₁P a j - σ₂P a j) (fun a j ↦ Z₁ a j - Z₂ a j)
  dsimp only at hdual
  have hΔX_eq := diff_process_ae_eq hW b₁P b₂P σ₁P σ₂P X₁ X₂ hS₁.X_eq hS₂.X_eq
  have hΔY_eq := diff_backward_ae_eq hW f₁P f₂P Z₁ Z₂ Y₁ Y₂ hS₁.Y_eq hS₂.Y_eq
  have hterm_eq : ∫ ω, ⟪ΔX T ω, ΔY T ω⟫ ∂μ =
      ∫ ω, ⟪X₁ T ω - X₂ T ω, D.g ω (X₁ T ω) - D.g ω (X₂ T ω)⟫ ∂μ :=
    integral_congr_ae (by
      filter_upwards [hΔX_eq, hΔY_eq, hS₁.Y_term, hS₂.Y_term] with ω hdx hdy ht1 ht2
      dsimp only [ΔX, ΔY]
      rw [← hdx T le_rfl, ← hdy T le_rfl, ht1, ht2])
  set μr : Measure ℝ≥0 := timeMeasureT T
  have hΔX_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔX p.1 p.2 a) 2 (μr.prod μ) :=
    fun a ↦ multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hx₁_sm.sub hx₂_sm) (hx₁_mem.sub hx₂_mem) (fun c ↦ b₁P c - b₂P c)
      (fun c j ↦ σ₁P c j - σ₂P c j) a
  have hΔY_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔY p.1 p.2 a) 2 (μr.prod μ) :=
    fun a ↦ multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hS₁.Y₀_sm.sub hS₂.Y₀_sm) (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
      (fun c ↦ -(f₁P c - f₂P c)) (fun c j ↦ Z₁ c j - Z₂ c j) a
  have h_lhs_p : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫ +
      ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫ +
      frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))
      (μr.prod μ) := by
    have i1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul (hΔX_mem_prod a) (predictableL2_memLp_prod (-(f₁P a - f₂P a)))).congr
        (ae_of_all _ fun p ↦ by
          change ∑ a : Fin d, ΔX p.1 p.2 a * ⇑(-(f₁P a - f₂P a)) p =
            ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
    have i2 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul (predictableL2_memLp_prod (b₁P a - b₂P a)) (hΔY_mem_prod a)).congr
        (ae_of_all _ fun p ↦ by
          change ∑ a : Fin d, ⇑(b₁P a - b₂P a) p * ΔY p.1 p.2 a =
            ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
    have i3 : Integrable (fun p : ℝ≥0 × Ω ↦
        frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))
        (μr.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (σ₁P a j - σ₂P a j) (Z₁ a j - Z₂ a j)
    exact (i1.add i2).add i3
  have h_b_diff : ∀ a : Fin d, ⇑(b₁P a - b₂P a) =ᵐ[μr.prod μ]
      fun p ↦ D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) a -
        D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) a := fun a ↦ by
    filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (b₁P a - b₂P a))
        ((Lp.stronglyMeasurable (b₁P a)).sub (Lp.stronglyMeasurable (b₂P a)))
        (Lp.coeFn_sub (b₁P a) (b₂P a)),
      hS₁.b_ae_prod a, hS₂.b_ae_prod a] with p hs h1 h2
    dsimp only [Pi.sub_apply] at hs; rw [hs, h1, h2]
  have h_σ_diff : ∀ a j, ⇑(σ₁P a j - σ₂P a j) =ᵐ[μr.prod μ]
      fun p ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
        D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j := fun a j ↦ by
    filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (σ₁P a j - σ₂P a j))
        ((Lp.stronglyMeasurable (σ₁P a j)).sub (Lp.stronglyMeasurable (σ₂P a j)))
        (Lp.coeFn_sub (σ₁P a j) (σ₂P a j)),
      hS₁.σ_ae_prod a j, hS₂.σ_ae_prod a j] with p hs h1 h2
    dsimp only [Pi.sub_apply] at hs; rw [hs, h1, h2]
  have h_f_diff : ∀ a : Fin d, ⇑(-(f₁P a - f₂P a)) =ᵐ[μr.prod μ]
      fun p ↦ -(D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) a -
        D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) a) := fun a ↦ by
    have htrim : ⇑(-(f₁P a - f₂P a)) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun p ↦ -(⇑(f₁P a) p - ⇑(f₂P a) p) := by
      filter_upwards [Lp.coeFn_neg (f₁P a - f₂P a), Lp.coeFn_sub (f₁P a) (f₂P a)]
        with p h1 h2
      dsimp only [Pi.neg_apply, Pi.sub_apply] at h1 h2; rw [h1, h2]
    filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (-(f₁P a - f₂P a)))
        ((Lp.stronglyMeasurable (f₁P a)).sub (Lp.stronglyMeasurable (f₂P a))).neg htrim,
      hS₁.f_ae_prod a, hS₂.f_ae_prod a] with p hs h1 h2
    dsimp only [Pi.neg_apply, Pi.sub_apply] at hs; rw [hs, h1, h2]
  have h_Z_sub : ∀ a j, ⇑(Z₁ a j - Z₂ a j) =ᵐ[μr.prod μ]
      fun p ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p := fun a j ↦
    ae_prod_of_ae_trim (Lp.stronglyMeasurable (Z₁ a j - Z₂ a j))
      ((Lp.stronglyMeasurable (Z₁ a j)).sub (Lp.stronglyMeasurable (Z₂ a j)))
      (Lp.coeFn_sub (Z₁ a j) (Z₂ a j))
  have hae_eq : (fun p : ℝ≥0 × Ω ↦
      -(⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫ +
        ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫ +
        frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p)
          (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))) =ᵐ[μr.prod μ]
      fun p : ℝ≥0 × Ω ↦
        ⟪X₁ p.1 p.2 - X₂ p.1 p.2,
          D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
          D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
        ⟪Y₁ p.1 p.2 - Y₂ p.1 p.2,
          D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
          D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
        frobInner (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
          (fun a j ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
                     D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j) := by
    filter_upwards [ae_all_iff.mpr h_b_diff,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ h_σ_diff a j,
      ae_all_iff.mpr h_f_diff,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ h_Z_sub a j,
      Measure.quasiMeasurePreserving_snd.ae hΔX_eq,
      Measure.quasiMeasurePreserving_snd.ae hΔY_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hb hσ hf hZ hdx hdy hrt
    dsimp only [ΔX, ΔY]
    rw [← hdx p.1 hrt.2, ← hdy p.1 hrt.2]
    have hf_vec : (multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p) =
        -(D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
          D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)) := by
      ext a; simp only [multiVecOf_apply, PiLp.neg_apply, PiLp.sub_apply]; exact hf a
    have hb_vec : (multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p) =
        D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
        D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) := by
      ext a; simp only [multiVecOf_apply, PiLp.sub_apply]; exact hb a
    have hσZ : frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p) =
        frobInner (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
          (fun a j ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
                     D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j) := by
      dsimp only [frobInner]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hσ a j, hZ a j, mul_comm]
    rw [hf_vec, hb_vec, hσZ, inner_neg_right, real_inner_comm (D.b _ _ _ _ _ - D.b _ _ _ _ _)]
    ring
  have hrun_eq :
      -(∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪ΔX r ω, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) (r, ω)⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) (r, ω), ΔY r ω⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) (r, ω))
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure) =
      ∫ r in Set.Ioc 0 T,
        (∫ ω,
          ⟪X₁ r ω - X₂ r ω,
            D.f r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.f r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          ⟪Y₁ r ω - Y₂ r ω,
            D.b r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.b r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          frobInner (fun a j ↦ ⇑(Z₁ a j) (r, ω) - ⇑(Z₂ a j) (r, ω))
            (fun a j ↦ D.σ r ω (X₁ r ω) (Y₁ r ω) (fun c k ↦ ⇑(Z₁ c k) (r, ω)) a j -
                       D.σ r ω (X₂ r ω) (Y₂ r ω) (fun c k ↦ ⇑(Z₂ c k) (r, ω)) a j) ∂μ)
        ∂timeMeasure := by
    rw [← integral_neg]
    have h1 : (∫ r in Set.Ioc 0 T,
        -(∫ ω, ⟪ΔX r ω, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) (r, ω)⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) (r, ω), ΔY r ω⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) (r, ω))
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure) =
        ∫ p, -(⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p)
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p)) ∂(μr.prod μ) := by
      have hneg_int : Integrable (fun p : ℝ≥0 × Ω ↦
          -(⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫ +
            ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫ +
            frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p)
              (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))) (μr.prod μ) := h_lhs_p.neg
      rw [integral_prod _ hneg_int]
      exact integral_congr_ae (ae_of_all _ fun r ↦ (integral_neg _).symm)
    rw [h1, integral_congr_ae hae_eq]
    exact integral_prod _ (h_lhs_p.neg.congr hae_eq)
  have hL : (∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ) =
      (∫ ω, ⟪ΔX T ω, ΔY T ω⟫ ∂μ) -
      ∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪ΔX r ω, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) (r, ω)⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) (r, ω), ΔY r ω⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) (r, ω))
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure := by
    change ∫ ω, ⟪ΔX T ω, ΔY T ω⟫ ∂μ - ∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ =
      ∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪ΔX r ω, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) (r, ω)⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) (r, ω), ΔY r ω⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) (r, ω))
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure at hdual
    linarith
  rw [hL, hterm_eq, sub_eq_add_neg, hrun_eq]

/-- **Unconditional Lasry–Lions monotonicity & coercive control for ANY Peng–Wu monotone
decoupling field (ZERO `hdual` hypothesis!)**:
directly applies `pengWu_ito_duality_identity` and `IsPengWuMonotone`! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Lemma 5.3.2 (Unconditional monotonicity of the nonlinear decoupling field)"]
theorem nonlinear_decoupling_lasry_lions_mono
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₁ x₂ : Ω → MultiState d}
    (hx₁_sm : StronglyMeasurable[ℱ 0] x₁) (hx₂_sm : StronglyMeasurable[ℱ 0] x₂)
    (hx₁_mem : MemLp x₁ 2 μ) (hx₂_mem : MemLp x₂ 2 μ)
    {X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T}
    {σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₁ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₂ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀) :
    μ₁ * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) +
      β₁ * (∫ r in Set.Ioc 0 T, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) ≤
        ∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ ∧
    0 ≤ ∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ := by
  have hdual := pengWu_ito_duality_identity hW D hx₁_sm hx₂_sm hx₁_mem hx₂_mem hS₁ hS₂
  have hΔX_eq := diff_process_ae_eq hW b₁P b₂P σ₁P σ₂P X₁ X₂ hS₁.X_eq hS₂.X_eq
  have hΔY_eq := diff_backward_ae_eq hW f₁P f₂P Z₁ Z₂ Y₁ Y₂ hS₁.Y_eq hS₂.Y_eq
  set μr : Measure ℝ≥0 := timeMeasureT T
  have hX1T_mem : MemLp (X₁ T) 2 μ :=
    (multiItoProcess_memLp hW T hx₁_mem b₁P σ₁P le_rfl).ae_eq
      (hS₁.X_eq.mono fun ω hω ↦ (hω T le_rfl).symm)
  have hX2T_mem : MemLp (X₂ T) 2 μ :=
    (multiItoProcess_memLp hW T hx₂_mem b₂P σ₂P le_rfl).ae_eq
      (hS₂.X_eq.mono fun ω hω ↦ (hω T le_rfl).symm)
  have hΔXT_sq : Integrable (fun ω ↦ ‖X₁ T ω - X₂ T ω‖ ^ 2) μ :=
    (hX1T_mem.sub hX2T_mem).norm.integrable_sq
  have hterm_int : Integrable (fun ω ↦ ⟪X₁ T ω - X₂ T ω, D.g ω (X₁ T ω) - D.g ω (X₂ T ω)⟫) μ :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      memLp_int_mul (multiState_memLp_coord (hX1T_mem.sub hX2T_mem) a)
        (multiState_memLp_coord (((multiItoProcess_memLp hW T hS₁.Y₀_mem (fun c ↦ -f₁P c) Z₁
          le_rfl).ae_eq (hS₁.Y_eq.mono fun ω hω ↦ (hω T le_rfl).symm)).sub
          ((multiItoProcess_memLp hW T hS₂.Y₀_mem (fun c ↦ -f₂P c) Z₂ le_rfl).ae_eq
            (hS₂.Y_eq.mono fun ω hω ↦ (hω T le_rfl).symm))) a)).congr
      (by
        filter_upwards [hS₁.Y_term, hS₂.Y_term] with ω h1 h2
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        change ∑ a : Fin d, (X₁ T ω - X₂ T ω).ofLp a * (Y₁ T ω - Y₂ T ω).ofLp a =
          ∑ a : Fin d, (D.g ω (X₁ T ω) - D.g ω (X₂ T ω)).ofLp a * (X₁ T ω - X₂ T ω).ofLp a
        rw [h1, h2]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
  have hterm_le : μ₁ * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) ≤
      ∫ ω, ⟪X₁ T ω - X₂ T ω, D.g ω (X₁ T ω) - D.g ω (X₂ T ω)⟫ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hΔXT_sq.const_mul μ₁) hterm_int fun ω ↦ hM.g_mono ω (X₁ T ω) (X₂ T ω)
  let ΔX := multiItoProcess hW T (x₁ - x₂) (fun a ↦ b₁P a - b₂P a) (fun a j ↦ σ₁P a j - σ₂P a j)
  let ΔY := multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a)) (fun a j ↦ Z₁ a j - Z₂ a j)
  have hΔX_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔX p.1 p.2 a) 2 (μr.prod μ) :=
    fun a ↦ multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hx₁_sm.sub hx₂_sm) (hx₁_mem.sub hx₂_mem) (fun c ↦ b₁P c - b₂P c)
      (fun c j ↦ σ₁P c j - σ₂P c j) a
  have hΔY_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔY p.1 p.2 a) 2 (μr.prod μ) :=
    fun a ↦ multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hS₁.Y₀_sm.sub hS₂.Y₀_sm) (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
      (fun c ↦ -(f₁P c - f₂P c)) (fun c j ↦ Z₁ c j - Z₂ c j) a
  have hXsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ΔX p.1 p.2‖ ^ 2) (μr.prod μ) :=
    (integrable_finsetSum Finset.univ fun a _ ↦ (hΔX_mem_prod a).integrable_sq).congr
      (ae_of_all _ fun p ↦ by
        change ∑ a : Fin d, (ΔX p.1 p.2 a) ^ 2 = ‖ΔX p.1 p.2‖ ^ 2
        rw [EuclideanSpace.real_norm_sq_eq])
  have h_coeff_int_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪X₁ p.1 p.2 - X₂ p.1 p.2,
        D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
        D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
      ⟪Y₁ p.1 p.2 - Y₂ p.1 p.2,
        D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
        D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
      frobInner (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
        (fun a j ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
                   D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j))
      (μr.prod μ) := by
    have i1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul (hΔX_mem_prod a) (predictableL2_memLp_prod (-(f₁P a - f₂P a)))).congr
        (ae_of_all _ fun p ↦ by
          change ∑ a : Fin d, ΔX p.1 p.2 a * ⇑(-(f₁P a - f₂P a)) p =
            ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
    have i2 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul (predictableL2_memLp_prod (b₁P a - b₂P a)) (hΔY_mem_prod a)).congr
        (ae_of_all _ fun p ↦ by
          change ∑ a : Fin d, ⇑(b₁P a - b₂P a) p * ΔY p.1 p.2 a =
            ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
    have i3 : Integrable (fun p : ℝ≥0 × Ω ↦
        frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))
        (μr.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (σ₁P a j - σ₂P a j) (Z₁ a j - Z₂ a j)
    have h_b_diff : ∀ a : Fin d, ⇑(b₁P a - b₂P a) =ᵐ[μr.prod μ]
        fun p ↦ D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) a -
          D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) a := fun a ↦ by
      filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (b₁P a - b₂P a))
          ((Lp.stronglyMeasurable (b₁P a)).sub (Lp.stronglyMeasurable (b₂P a)))
          (Lp.coeFn_sub (b₁P a) (b₂P a)),
        hS₁.b_ae_prod a, hS₂.b_ae_prod a] with p hs h1 h2
      dsimp only [Pi.sub_apply] at hs; rw [hs, h1, h2]
    have h_σ_diff : ∀ a j, ⇑(σ₁P a j - σ₂P a j) =ᵐ[μr.prod μ]
        fun p ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
          D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j := fun a j ↦ by
      filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (σ₁P a j - σ₂P a j))
          ((Lp.stronglyMeasurable (σ₁P a j)).sub (Lp.stronglyMeasurable (σ₂P a j)))
          (Lp.coeFn_sub (σ₁P a j) (σ₂P a j)),
        hS₁.σ_ae_prod a j, hS₂.σ_ae_prod a j] with p hs h1 h2
      dsimp only [Pi.sub_apply] at hs; rw [hs, h1, h2]
    have h_f_diff : ∀ a : Fin d, ⇑(-(f₁P a - f₂P a)) =ᵐ[μr.prod μ]
        fun p ↦ -(D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) a -
          D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) a) := fun a ↦ by
      have htrim : ⇑(-(f₁P a - f₂P a)) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun p ↦ -(⇑(f₁P a) p - ⇑(f₂P a) p) := by
        filter_upwards [Lp.coeFn_neg (f₁P a - f₂P a), Lp.coeFn_sub (f₁P a) (f₂P a)]
          with p h1 h2
        dsimp only [Pi.neg_apply, Pi.sub_apply] at h1 h2; rw [h1, h2]
      filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (-(f₁P a - f₂P a)))
          ((Lp.stronglyMeasurable (f₁P a)).sub (Lp.stronglyMeasurable (f₂P a))).neg htrim,
        hS₁.f_ae_prod a, hS₂.f_ae_prod a] with p hs h1 h2
      dsimp only [Pi.neg_apply, Pi.sub_apply] at hs; rw [hs, h1, h2]
    have h_Z_sub : ∀ a j, ⇑(Z₁ a j - Z₂ a j) =ᵐ[μr.prod μ]
        fun p ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p := fun a j ↦
      ae_prod_of_ae_trim (Lp.stronglyMeasurable (Z₁ a j - Z₂ a j))
        ((Lp.stronglyMeasurable (Z₁ a j)).sub (Lp.stronglyMeasurable (Z₂ a j)))
        (Lp.coeFn_sub (Z₁ a j) (Z₂ a j))
    refine ((i1.add i2).add i3).neg.congr ?_
    filter_upwards [ae_all_iff.mpr h_b_diff,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ h_σ_diff a j,
      ae_all_iff.mpr h_f_diff,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ h_Z_sub a j,
      Measure.quasiMeasurePreserving_snd.ae hΔX_eq,
      Measure.quasiMeasurePreserving_snd.ae hΔY_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hb hσ hf hZ hdx hdy hrt
    dsimp only [ΔX, ΔY, Pi.neg_apply, Pi.add_apply]
    rw [← hdx p.1 hrt.2, ← hdy p.1 hrt.2]
    have hf_vec : (multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p) =
        -(D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
          D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)) := by
      ext a; simp only [multiVecOf_apply, PiLp.neg_apply, PiLp.sub_apply]; exact hf a
    have hb_vec : (multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p) =
        D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
        D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) := by
      ext a; simp only [multiVecOf_apply, PiLp.sub_apply]; exact hb a
    have hσZ : frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p) =
        frobInner (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
          (fun a j ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
                     D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j) := by
      dsimp only [frobInner]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hσ a j, hZ a j, mul_comm]
    rw [hf_vec, hb_vec, hσZ, inner_neg_right, real_inner_comm (D.b _ _ _ _ _ - D.b _ _ _ _ _)]
    ring
  have hXsq_real : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2) (μr.prod μ) :=
    hXsq_prod.congr (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hΔX_eq,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hdx hrt
      rw [hdx p.1 hrt.2])
  have hrun_le : β₁ * (∫ r in Set.Ioc 0 T, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) ≤
      ∫ r in Set.Ioc 0 T,
        (∫ ω,
          ⟪X₁ r ω - X₂ r ω,
            D.f r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.f r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          ⟪Y₁ r ω - Y₂ r ω,
            D.b r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.b r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          frobInner (fun a j ↦ ⇑(Z₁ a j) (r, ω) - ⇑(Z₂ a j) (r, ω))
            (fun a j ↦ D.σ r ω (X₁ r ω) (Y₁ r ω) (fun c k ↦ ⇑(Z₁ c k) (r, ω)) a j -
                       D.σ r ω (X₂ r ω) (Y₂ r ω) (fun c k ↦ ⇑(Z₂ c k) (r, ω)) a j) ∂μ)
        ∂timeMeasure := by
    rw [← integral_const_mul]
    have hL_eq : ∫ r in Set.Ioc 0 T, (β₁ * ∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure =
        ∫ p, β₁ * ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 ∂(μr.prod μ) := by
      rw [integral_prod _ (hXsq_real.const_mul β₁)]
      exact integral_congr_ae (ae_of_all _ fun r ↦ (integral_const_mul _ _).symm)
    have hR_eq : ∫ r in Set.Ioc 0 T,
        (∫ ω,
          ⟪X₁ r ω - X₂ r ω,
            D.f r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.f r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          ⟪Y₁ r ω - Y₂ r ω,
            D.b r ω (X₁ r ω) (Y₁ r ω) (fun c j ↦ ⇑(Z₁ c j) (r, ω)) -
            D.b r ω (X₂ r ω) (Y₂ r ω) (fun c j ↦ ⇑(Z₂ c j) (r, ω))⟫ -
          frobInner (fun a j ↦ ⇑(Z₁ a j) (r, ω) - ⇑(Z₂ a j) (r, ω))
            (fun a j ↦ D.σ r ω (X₁ r ω) (Y₁ r ω) (fun c k ↦ ⇑(Z₁ c k) (r, ω)) a j -
                       D.σ r ω (X₂ r ω) (Y₂ r ω) (fun c k ↦ ⇑(Z₂ c k) (r, ω)) a j) ∂μ)
        ∂timeMeasure =
      ∫ p, (⟪X₁ p.1 p.2 - X₂ p.1 p.2,
          D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
          D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
        ⟪Y₁ p.1 p.2 - Y₂ p.1 p.2,
          D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
          D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
        frobInner (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
          (fun a j ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
                     D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j))
        ∂(μr.prod μ) :=
      (integral_prod _ h_coeff_int_prod).symm
    rw [hL_eq, hR_eq]
    exact integral_mono (hXsq_real.const_mul β₁) h_coeff_int_prod fun p ↦
      hM.coeff_mono p.1 p.2 (X₁ p.1 p.2) (X₂ p.1 p.2) (Y₁ p.1 p.2) (Y₂ p.1 p.2)
        (fun c j ↦ ⇑(Z₁ c j) p) (fun c j ↦ ⇑(Z₂ c j) p)
  have h1 : μ₁ * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) +
      β₁ * (∫ r in Set.Ioc 0 T, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) ≤
        ∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ := by linarith
  have hnn : 0 ≤ μ₁ * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) +
      β₁ * (∫ r in Set.Ioc 0 T, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) :=
    add_nonneg
      (mul_nonneg hM.μ₁_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hM.β₁_pos.le (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
  exact ⟨h1, hnn.trans h1⟩

/-- **Unconditional global `L²` Lipschitz stability of `x₀ ↦ Y₀(x₀)`**
for ANY Peng–Wu monotone coupled FBSDE on ANY finite horizon `T : ℝ≥0` (zero `hdual`, zero small-
horizon restriction!): combines `nonlinear_decoupling_lasry_lions_mono` with
`multi_bsde_stability_le` and Young's inequality. Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Section 5.3 (Global L² Lipschitz continuity of the nonlinear decoupling field)"]
theorem master_decoupling_lipschitz_L2
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₁ x₂ : Ω → MultiState d}
    (hx₁_sm : StronglyMeasurable[ℱ 0] x₁) (hx₂_sm : StronglyMeasurable[ℱ 0] x₂)
    (hx₁_mem : MemLp x₁ 2 μ) (hx₂_mem : MemLp x₂ 2 μ)
    {X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T}
    {σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₁ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₂ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀) :
    let L : ℝ := D.L
    let ρ : ℝ := 2 + 2 * L + 2 * L ^ 2
    let γ : ℝ := min μ₁ β₁
    let C_b : ℝ := 2 * Real.exp (ρ * (T : ℝ)) * L ^ 2 + 1
    (∫ ω, ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2 ∂μ) + (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) +
      (∫ r in Set.Ioc 0 T, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure) +
      (∫ r in Set.Ioc 0 T,
        ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
         ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure) ≤
      (C_b * (1 + C_b) / γ ^ 2) * (∫ ω, ‖x₁ ω - x₂ ω‖ ^ 2 ∂μ) := by
  intro L ρ γ C_b
  have hγ_pos : 0 < γ := lt_min hM.μ₁_pos hM.β₁_pos
  have hCb_pos : 0 < C_b := by positivity
  have hmono := (nonlinear_decoupling_lasry_lions_mono hW D hM hx₁_sm hx₂_sm hx₁_mem hx₂_mem
    hS₁ hS₂).1
  set EX_T : ℝ := ∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ
  set EX : ℝ := ∫ r in Set.Ioc 0 T, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂timeMeasure
  set EY0 : ℝ := ∫ ω, ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2 ∂μ
  set EYZ : ℝ := ∫ r in Set.Ioc 0 T,
    ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
     ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure
  set Ex0 : ℝ := ∫ ω, ‖x₁ ω - x₂ ω‖ ^ 2 ∂μ
  have hEX_T_nn : 0 ≤ EX_T := integral_nonneg fun _ ↦ sq_nonneg _
  have hEX_nn : 0 ≤ EX := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hmono' : γ * (EX_T + EX) ≤ ∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ := by
    calc γ * (EX_T + EX) = γ * EX_T + γ * EX := mul_add _ _ _
      _ ≤ μ₁ * EX_T + β₁ * EX :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hEX_T_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hEX_nn)
      _ ≤ _ := hmono
  -- Backward BSDE stability estimate on `(ΔY, ΔZ)` in terms of `(ΔX_T, ΔX)`.
  let ΔX := multiItoProcess hW T (x₁ - x₂) (fun a ↦ b₁P a - b₂P a) (fun a j ↦ σ₁P a j - σ₂P a j)
  let ΔY := multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a)) (fun a j ↦ Z₁ a j - Z₂ a j)
  have hΔX_eq := diff_process_ae_eq hW b₁P b₂P σ₁P σ₂P X₁ X₂ hS₁.X_eq hS₂.X_eq
  have hΔY_eq := diff_backward_ae_eq hW f₁P f₂P Z₁ Z₂ Y₁ Y₂ hS₁.Y_eq hS₂.Y_eq
  set μr : Measure ℝ≥0 := timeMeasureT T
  have hΔX_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔX p.1 p.2 a) 2 (μr.prod μ) :=
    fun a ↦ multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hx₁_sm.sub hx₂_sm) (hx₁_mem.sub hx₂_mem) (fun c ↦ b₁P c - b₂P c)
      (fun c j ↦ σ₁P c j - σ₂P c j) a
  have hΔY_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔY p.1 p.2 a) 2 (μr.prod μ) :=
    fun a ↦ multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hS₁.Y₀_sm.sub hS₂.Y₀_sm) (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
      (fun c ↦ -(f₁P c - f₂P c)) (fun c j ↦ Z₁ c j - Z₂ c j) a
  have hXsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ΔX p.1 p.2‖ ^ 2) (μr.prod μ) :=
    (integrable_finsetSum Finset.univ fun a _ ↦ (hΔX_mem_prod a).integrable_sq).congr
      (ae_of_all _ fun p ↦ by
        change ∑ a : Fin d, (ΔX p.1 p.2 a) ^ 2 = ‖ΔX p.1 p.2‖ ^ 2
        rw [EuclideanSpace.real_norm_sq_eq])
  have hXsq_real : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2) (μr.prod μ) :=
    hXsq_prod.congr (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hΔX_eq,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hdx hrt
      rw [hdx p.1 hrt.2])
  have hB1 : IsMultiBSDESolution hW T
      (fun s ω y z ↦ D.f s ω (X₁ s ω) y z) (fun ω ↦ D.g ω (X₁ T ω)) Y₁ Z₁ f₁P Y₁₀ :=
    ⟨hS₁.Y₀_sm, hS₁.Y₀_mem, hS₁.Y_eq, hS₁.Y_term, hS₁.f_ae_trim, hS₁.f_ae_prod⟩
  have hB2 : IsMultiBSDESolution hW T
      (fun s ω y z ↦ D.f s ω (X₂ s ω) y z) (fun ω ↦ D.g ω (X₂ T ω)) Y₂ Z₂ f₂P Y₂₀ :=
    ⟨hS₂.Y₀_sm, hS₂.Y₀_mem, hS₂.Y_eq, hS₂.Y_term, hS₂.f_ae_trim, hS₂.f_ae_prod⟩
  have hf1_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖D.f s ω (X₁ s ω) y₁ z₁ - D.f s ω (X₁ s ω) y₂ z₂‖ ≤
        (D.L : ℝ) * ‖y₁ - y₂‖ + (D.L : ℝ) * Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j) :=
    fun s ω y₁ y₂ z₁ z₂ ↦ by
      have h := D.f_lip s ω (X₁ s ω) (X₁ s ω) y₁ y₂ z₁ z₂
      simp only [sub_self, norm_zero, zero_add] at h
      linarith
  have hδf_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖D.f p.1 p.2 (X₁ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
        D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)‖ ^ 2)
      ((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) := by
    have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        ‖D.f p.1 p.2 (X₁ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
          D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)‖ ^ 2) (μr.prod μ) := by
      have hf_sm_p : ∀ (x₀ : Ω → MultiState d) (_hx₀_sm : StronglyMeasurable[ℱ 0] x₀)
          (X : ℝ≥0 → Ω → MultiState d) (bP : Fin d → PredictableL2 μ ℱ T)
          (σP : Fin d → Fin m → PredictableL2 μ ℱ T),
          (∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiItoProcess hW T x₀ bP σP t ω) →
          AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
            D.f p.1 p.2 (X p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)) (μr.prod μ) := by
        intro x₀ hx₀_sm X bP σP hXeq
        let E := MultiState d × MultiState d × (Fin d → Fin m → ℝ)
        let Φ : ℝ≥0 × Ω → E := fun p ↦
          (multiItoProcess hW T x₀ bP σP p.1 p.2,
           multiItoProcess hW T Y₂₀ (fun c ↦ -f₂P c) Z₂ p.1 p.2,
           fun b j ↦ ⇑(Z₂ b j) p)
        have hΦ_m : Measurable[ℱ.predictable] Φ := by
          let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact (multiItoProcess_isStronglyPredictable hW T hx₀_sm bP σP).measurable.prodMk
            ((multiItoProcess_isStronglyPredictable hW T hS₂.Y₀_sm
              (fun c ↦ -f₂P c) Z₂).measurable.prodMk
              (Measurable.of_eval fun b ↦ Measurable.of_eval fun j ↦
                (Lp.stronglyMeasurable (Z₂ b j)).measurable))
        have hsm_c : StronglyMeasurable[ℱ.predictable]
            (fun p : ℝ≥0 × Ω ↦ D.f p.1 p.2 (Φ p).1 (Φ p).2.1 (Φ p).2.2) :=
          caratheodory_lip_stronglyMeasurable (E := E)
            (show 0 ≤ (D.L : ℝ) * (1 + 1 + Real.sqrt ((d * m : ℕ) : ℝ)) by positivity)
            (fun q : E ↦ D.f_sm q.1 q.2.1 q.2.2)
            (fun p (q₁ q₂ : E) ↦ by
              have hl := D.f_lip p.1 p.2 q₁.1 q₂.1 q₁.2.1 q₂.2.1 q₁.2.2 q₂.2.2
              have h1 : ‖q₁.1 - q₂.1‖ ≤ dist q₁ q₂ :=
                (dist_eq_norm q₁.1 q₂.1).symm.le.trans
                  (le_max_left (dist q₁.1 q₂.1) (dist q₁.2 q₂.2))
              have h2 : ‖q₁.2.1 - q₂.2.1‖ ≤ dist q₁ q₂ :=
                (dist_eq_norm q₁.2.1 q₂.2.1).symm.le.trans
                  ((le_max_left (dist q₁.2.1 q₂.2.1) (dist q₁.2.2 q₂.2.2)).trans
                    (le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)))
              have h3 : Real.sqrt (frobNormSq fun a j ↦ q₁.2.2 a j - q₂.2.2 a j) ≤
                  Real.sqrt ((d * m : ℕ) : ℝ) * dist q₁ q₂ := by
                rw [frobNormSq_eq_sum_sq]
                have hsum : ∑ a : Fin d, ∑ j : Fin m, (q₁.2.2 a j - q₂.2.2 a j) ^ 2 ≤
                    ((d * m : ℕ) : ℝ) * (dist q₁ q₂) ^ 2 := by
                  calc ∑ a : Fin d, ∑ j : Fin m, (q₁.2.2 a j - q₂.2.2 a j) ^ 2
                      ≤ ∑ _a : Fin d, ∑ _j : Fin m, (dist q₁ q₂) ^ 2 :=
                        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ by
                          have hd : |q₁.2.2 a j - q₂.2.2 a j| ≤ dist q₁ q₂ :=
                            ((dist_le_pi_dist (q₁.2.2 a) (q₂.2.2 a) j).trans
                              (dist_le_pi_dist q₁.2.2 q₂.2.2 a)).trans
                              ((le_max_right _ _).trans (le_max_right _ _))
                          have h := abs_le.mp hd
                          exact sq_le_sq' (by linarith) h.2
                    _ = ((d * m : ℕ) : ℝ) * (dist q₁ q₂) ^ 2 := by simp [Nat.cast_mul]; ring
                calc Real.sqrt _ ≤ Real.sqrt (((d * m : ℕ) : ℝ) * (dist q₁ q₂) ^ 2) :=
                      Real.sqrt_le_sqrt hsum
                  _ = Real.sqrt ((d * m : ℕ) : ℝ) * dist q₁ q₂ := by
                      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]
              nlinarith [D.L.coe_nonneg])
            hΦ_m
        refine (hsm_c.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hXeq,
          Measure.quasiMeasurePreserving_snd.ae hS₂.Y_eq,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
          with p hx hy hr
        dsimp only [Φ]; rw [← hx p.1 hr.2, ← hy p.1 hr.2]
      exact ((hf_sm_p x₁ hx₁_sm X₁ b₁P σ₁P hS₁.X_eq).sub
        (hf_sm_p x₂ hx₂_sm X₂ b₂P σ₂P hS₂.X_eq)).norm.pow 2
    refine (hXsq_real.const_mul (L ^ 2)).mono' hsm (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := D.f_lip p.1 p.2 (X₁ p.1 p.2) (X₂ p.1 p.2) (Y₂ p.1 p.2) (Y₂ p.1 p.2)
      (fun b j ↦ ⇑(Z₂ b j) p) (fun b j ↦ ⇑(Z₂ b j) p)
    simp only [sub_self, norm_zero, add_zero, frobNormSq, frobInner, mul_zero,
      Finset.sum_const_zero, Real.sqrt_zero] at h
    have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow] at hp
  have hst := multi_bsde_stability_le hW (zero_le : (0 : ℝ≥0) ≤ T) (Ly := D.L) (Lz := D.L)
    (ρ := ρ) le_rfl hf1_lip hB1 hB2 hδf_int
  have hY0_ae : Y₁ 0 =ᵐ[μ] Y₁₀ :=
    hS₁.Y_eq.mono fun ω hω ↦ by simpa [multiItoProcess_zero] using hω 0 bot_le
  have hY20_ae : Y₂ 0 =ᵐ[μ] Y₂₀ :=
    hS₂.Y_eq.mono fun ω hω ↦ by simpa [multiItoProcess_zero] using hω 0 bot_le
  have hEY0_eq : ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ = EY0 :=
    integral_congr_ae (by filter_upwards [hY0_ae, hY20_ae] with ω h1 h2; rw [h1, h2])
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hYsq : Integrable (fun r ↦ ∫ ω, ‖ΔY r ω‖ ^ 2 ∂μ) μr :=
    ((integrable_finsetSum Finset.univ fun a _ ↦ (hΔY_mem_prod a).integrable_sq).congr
      (ae_of_all _ fun p ↦ by
        change ∑ a : Fin d, (ΔY p.1 p.2 a) ^ 2 = ‖ΔY p.1 p.2‖ ^ 2
        rw [EuclideanSpace.real_norm_sq_eq])).integral_prod_left
  have hZsq : Integrable (fun r ↦ ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) μr :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        predictableL2_mul_integrable_Ioc (s := 0) le_rfl (Z₁ a j - Z₂ a j) (Z₁ a j - Z₂ a j))
      |>.integral_prod_left
  have hL_bsde : (1 / 2 : ℝ) * (EY0 + EYZ) ≤
      Real.exp (ρ * (0 : ℝ)) * (∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ) +
      ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
         (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure := by
    have hYeq_r : ∀ r ≤ T, ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ = ∫ ω, ‖ΔY r ω‖ ^ 2 ∂μ :=
      fun r hr ↦ integral_congr_ae
        (hΔY_eq.mono fun ω hω ↦ congrArg (fun v : MultiState d ↦ ‖v‖ ^ 2) (hω r hr))
    have h0 : (1 / 2 : ℝ) * EY0 ≤ Real.exp (ρ * (0 : ℝ)) * ∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ := by
      rw [hEY0_eq, mul_zero, Real.exp_zero, one_mul]
      linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Y₁₀ ω - Y₂₀ ω‖]
    have hrun : (1 / 2 : ℝ) * EYZ ≤
        ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
           (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          ∂timeMeasure := by
      rw [show EYZ = ∫ r, ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
        ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂μr from rfl,
        ← integral_const_mul]
      have hL_i : Integrable (fun r ↦ (1 / 2 : ℝ) * ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
          ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)) μr :=
        ((hYsq.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
          (hYeq_r r hr.2).symm)).add hZsq).const_mul (1 / 2)
      have hR_i : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
          ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
           (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)) μr := by
        have htot : Integrable (fun r : ℝ≥0 ↦ (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
            (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) μr :=
          (hYsq.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
            (hYeq_r r hr.2).symm)).add (hZsq.const_mul (1 / 2))
        refine (htot.norm.const_mul (Real.exp (ρ * (T : ℝ)))).mono'
          (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
            |>.aestronglyMeasurable).mul htot.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) hρ_nn))
              (norm_nonneg _))
      refine integral_mono_ae hL_i hR_i (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      have h1 : (1 : ℝ) ≤ Real.exp (ρ * (r : ℝ)) :=
        Real.one_le_exp (mul_nonneg hρ_nn r.coe_nonneg)
      have hy_nn : 0 ≤ ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hz_nn : 0 ≤ ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ :=
        integral_nonneg fun _ ↦ by
          unfold frobNormSq frobInner
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith
    linarith
  have hR_bsde :
      Real.exp (ρ * (T : ℝ)) * (∫ ω, ‖D.g ω (X₁ T ω) - D.g ω (X₂ T ω)‖ ^ 2 ∂μ) +
      ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, ‖D.f r ω (X₁ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
          D.f r ω (X₂ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure ≤
      Real.exp (ρ * (T : ℝ)) * L ^ 2 * (EX_T + EX) := by
    have hX1T_mem : MemLp (X₁ T) 2 μ :=
      (multiItoProcess_memLp hW T hx₁_mem b₁P σ₁P le_rfl).ae_eq
        (hS₁.X_eq.mono fun ω hω ↦ (hω T le_rfl).symm)
    have hX2T_mem : MemLp (X₂ T) 2 μ :=
      (multiItoProcess_memLp hW T hx₂_mem b₂P σ₂P le_rfl).ae_eq
        (hS₂.X_eq.mono fun ω hω ↦ (hω T le_rfl).symm)
    have hg_sq : Integrable (fun ω ↦ ‖D.g ω (X₁ T ω) - D.g ω (X₂ T ω)‖ ^ 2) μ :=
      (((multiItoProcess_memLp hW T hS₁.Y₀_mem (fun c ↦ -f₁P c) Z₁ le_rfl).ae_eq
        (hS₁.Y_eq.mono fun ω hω ↦ (hω T le_rfl).symm)).sub
       ((multiItoProcess_memLp hW T hS₂.Y₀_mem (fun c ↦ -f₂P c) Z₂ le_rfl).ae_eq
        (hS₂.Y_eq.mono fun ω hω ↦ (hω T le_rfl).symm))).norm.integrable_sq.congr (by
        filter_upwards [hS₁.Y_term, hS₂.Y_term] with ω h1 h2
        change ‖Y₁ T ω - Y₂ T ω‖ ^ 2 = ‖D.g ω (X₁ T ω) - D.g ω (X₂ T ω)‖ ^ 2
        rw [h1, h2])
    have ht_le : ∫ ω, ‖D.g ω (X₁ T ω) - D.g ω (X₂ T ω)‖ ^ 2 ∂μ ≤ L ^ 2 * EX_T := by
      rw [← integral_const_mul]
      exact integral_mono hg_sq ((hX1T_mem.sub hX2T_mem).norm.integrable_sq.const_mul (L ^ 2))
        fun ω ↦ by
          have hp := pow_le_pow_left₀ (norm_nonneg _) (D.g_lip ω (X₁ T ω) (X₂ T ω)) 2
          rwa [mul_pow] at hp
    have hr_le : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, ‖D.f r ω (X₁ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
          D.f r ω (X₂ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure ≤
        Real.exp (ρ * (T : ℝ)) * L ^ 2 * EX := by
      rw [show EX = ∫ r, (∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) ∂μr from rfl, ← integral_const_mul]
      have hX_r_int : Integrable (fun r ↦ ∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ) μr :=
        hXsq_real.integral_prod_left
      have h_ae_pt : ∀ᵐ r : ℝ≥0 ∂μr,
          Real.exp (ρ * (r : ℝ)) *
            (∫ ω, ‖D.f r ω (X₁ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
              D.f r ω (X₂ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ≤
          Real.exp (ρ * (T : ℝ)) * L ^ 2 * ∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hδf_int.prod_right_ae,
          hXsq_real.prod_right_ae] with r hr hfi hxi
        calc Real.exp (ρ * (r : ℝ)) * _
            ≤ Real.exp (ρ * (T : ℝ)) * ∫ ω, L ^ 2 * ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ := by
              refine mul_le_mul (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) hρ_nn))
                (integral_mono hfi (hxi.const_mul (L ^ 2)) fun ω ↦ by
                  have h := D.f_lip r ω (X₁ r ω) (X₂ r ω) (Y₂ r ω) (Y₂ r ω)
                    (fun b j ↦ ⇑(Z₂ b j) (r, ω)) (fun b j ↦ ⇑(Z₂ b j) (r, ω))
                  simp only [sub_self, norm_zero, add_zero, frobNormSq, frobInner, mul_zero,
                    Finset.sum_const_zero, Real.sqrt_zero] at h
                  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
                  rwa [mul_pow] at hp)
                (integral_nonneg fun _ ↦ sq_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (ρ * (T : ℝ)) * L ^ 2 * ∫ ω, ‖X₁ r ω - X₂ r ω‖ ^ 2 ∂μ := by
              rw [integral_const_mul]; ring
      have h_int_l : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ‖D.f r ω (X₁ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            D.f r ω (X₂ r ω) (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ)) μr :=
        (hX_r_int.const_mul (Real.exp (ρ * (T : ℝ)) * L ^ 2)).mono'
          (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
            |>.aestronglyMeasurable).mul hδf_int.integral_prod_left.aestronglyMeasurable)
          (h_ae_pt.mono fun r hr ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
              (integral_nonneg fun _ ↦ sq_nonneg _))]
            exact hr)
      exact integral_mono_ae h_int_l (hX_r_int.const_mul _) h_ae_pt
    linarith [mul_le_mul_of_nonneg_left ht_le (Real.exp_pos (ρ * (T : ℝ))).le]
  have hbsde : EY0 + EYZ ≤ C_b * (EX_T + EX) := by
    have h1 : (1 / 2 : ℝ) * (EY0 + EYZ) ≤ Real.exp (ρ * (T : ℝ)) * L ^ 2 * (EX_T + EX) :=
      (hL_bsde.trans hst).trans hR_bsde
    dsimp [C_b]
    linarith
  -- Young's inequality on `𝔼⟪x₁ - x₂, Y₁₀ - Y₂₀⟫`:
  have hyoung : ∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ ≤
      (γ / (2 * C_b)) * EY0 + (C_b / (2 * γ)) * Ex0 := by
    have h_pt : ∀ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ≤
        (γ / (2 * C_b)) * ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2 + (C_b / (2 * γ)) * ‖x₁ ω - x₂ ω‖ ^ 2 := fun ω ↦ by
      have hcs := real_inner_le_norm (x₁ ω - x₂ ω) (Y₁₀ ω - Y₂₀ ω)
      set s := Real.sqrt (γ / C_b)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hγ_pos hCb_pos)
      have hs2 : s ^ 2 = γ / C_b := Real.sq_sqrt (div_pos hγ_pos hCb_pos).le
      have hsi2 : s⁻¹ ^ 2 = C_b / γ := by rw [inv_pow, hs2, inv_div]
      have hsq : 0 ≤ (s * ‖Y₁₀ ω - Y₂₀ ω‖ - s⁻¹ * ‖x₁ ω - x₂ ω‖) ^ 2 := sq_nonneg _
      have hexp : (s * ‖Y₁₀ ω - Y₂₀ ω‖ - s⁻¹ * ‖x₁ ω - x₂ ω‖) ^ 2 =
          s ^ 2 * ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2 - 2 * ‖x₁ ω - x₂ ω‖ * ‖Y₁₀ ω - Y₂₀ ω‖ +
          s⁻¹ ^ 2 * ‖x₁ ω - x₂ ω‖ ^ 2 := by
        calc _ = s ^ 2 * ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2 -
              2 * (s * s⁻¹) * ‖x₁ ω - x₂ ω‖ * ‖Y₁₀ ω - Y₂₀ ω‖ +
              s⁻¹ ^ 2 * ‖x₁ ω - x₂ ω‖ ^ 2 := by ring
          _ = _ := by rw [mul_inv_cancel₀ hs_pos.ne']; ring
      rw [hs2, hsi2] at hexp
      have hd1 : γ / (2 * C_b) = (1 / 2 : ℝ) * (γ / C_b) := by field_simp [hCb_pos.ne']
      have hd2 : C_b / (2 * γ) = (1 / 2 : ℝ) * (C_b / γ) := by field_simp [hγ_pos.ne']
      rw [hd1, hd2]
      linarith
    have hi_lhs : Integrable (fun ω ↦ ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫) μ :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul (multiState_memLp_coord (hx₁_mem.sub hx₂_mem) a)
          (multiState_memLp_coord (hS₁.Y₀_mem.sub hS₂.Y₀_mem) a)).congr
        (ae_of_all _ fun ω ↦ by
          dsimp only; rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
    have hi_r1 : Integrable (fun ω ↦ (γ / (2 * C_b)) * ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2) μ :=
      (hS₁.Y₀_mem.sub hS₂.Y₀_mem).norm.integrable_sq.const_mul _
    have hi_r2 : Integrable (fun ω ↦ (C_b / (2 * γ)) * ‖x₁ ω - x₂ ω‖ ^ 2) μ :=
      (hx₁_mem.sub hx₂_mem).norm.integrable_sq.const_mul _
    have hm := integral_mono hi_lhs (hi_r1.add hi_r2) h_pt
    change (∫ ω, ⟪x₁ ω - x₂ ω, Y₁₀ ω - Y₂₀ ω⟫ ∂μ) ≤
      ∫ ω, (γ / (2 * C_b)) * ‖Y₁₀ ω - Y₂₀ ω‖ ^ 2 + (C_b / (2 * γ)) * ‖x₁ ω - x₂ ω‖ ^ 2 ∂μ at hm
    rwa [integral_add hi_r1 hi_r2, integral_const_mul, integral_const_mul] at hm
  have hEYZ_nn : 0 ≤ EYZ := integral_nonneg fun _ ↦
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ by
        unfold frobNormSq frobInner
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have habs : (γ / (2 * C_b)) * EY0 ≤ (γ / 2) * (EX_T + EX) := by
    have h1 : EY0 ≤ C_b * (EX_T + EX) := by linarith
    calc (γ / (2 * C_b)) * EY0
        ≤ (γ / (2 * C_b)) * (C_b * (EX_T + EX)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (γ / 2) * (EX_T + EX) := by field_simp [hCb_pos.ne']
  have hX_bd : EX_T + EX ≤ (C_b / γ ^ 2) * Ex0 := by
    have hhalf : (γ / 2) * (EX_T + EX) ≤ (C_b / (2 * γ)) * Ex0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / γ by positivity)
    calc EX_T + EX = (2 / γ) * ((γ / 2) * (EX_T + EX)) := by field_simp [hγ_pos.ne']
      _ ≤ (2 / γ) * ((C_b / (2 * γ)) * Ex0) := hmul
      _ = (C_b / γ ^ 2) * Ex0 := by field_simp [hγ_pos.ne']
  have htot : EY0 + EX_T + EX + EYZ ≤ (1 + C_b) * (EX_T + EX) := by linarith
  calc EY0 + EX_T + EX + EYZ
      ≤ (1 + C_b) * (EX_T + EX) := htot
    _ ≤ (1 + C_b) * ((C_b / γ ^ 2) * Ex0) :=
        mul_le_mul_of_nonneg_left hX_bd (by positivity)
    _ = (C_b * (1 + C_b) / γ ^ 2) * Ex0 := by ring

end UnconditionalDuality

end OptimizationDynamics.NonlinearMasterFBSDE
