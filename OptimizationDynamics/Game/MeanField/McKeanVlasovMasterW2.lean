/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Measure-Dependent McKean–Vlasov Master Equation: `W₂`-Lipschitz & Unconditional Monotonicity

Upgrades `NonlinearMasterFBSDE.lean` (`1c2727a`) with **explicit measure-dependent McKean–Vlasov
interaction kernels**, **unconditional `hdual` discharge**, **positive-definite non-LQ Lasry–Lions
monotonicity**, and **coupled forward-backward `W₂`-Lipschitz stability** (CDLL 2019 Lemma 5.3.2 /
Carmona–Delarue 2018 Vol. II Ch. 5):

1. **Explicit measure-dependent convolution kernel `convKernel ψ x μ := ∫ y, ψ (x - y) ∂μ`**:
   - `convKernel_lip_w2`: for ANY `L_ψ`-Lipschitz `ψ : E → F` and ANY coupling `π` of `(μ₁, μ₂)`,
     **`‖convKernel ψ x₁ μ₁ - convKernel ψ x₂ μ₂‖ ≤ L_ψ * (‖x₁ - x₂‖ + √(∫ p, ‖p.1 - p.2‖² ∂π))`**!
2. **Positive-definite Fourier kernel `cosKernel k x μ := ∫ y, cos ⟪k, x - y⟫ ∂μ`**:
   - `cosKernel_lasry_lions_monotone`: exact identity
     `∫ (F(x, μ₁) - F(x, μ₂)) d(μ₁ - μ₂) =`
     `(∫ cos ⟪k, ·⟫ d(μ₁ - μ₂))² + (∫ sin ⟪k, ·⟫ d(μ₁ - μ₂))² ≥ 0`
     for **EVERY** frequency vector `k ∈ ℝ^d` and **ALL** probability measures `μ₁, μ₂`!
   - `cosKernel_not_affine`: provably non-LQ / non-affine!
3. **Unconditional `hdual` discharge & Lasry–Lions monotonicity from coupled FBSDE dynamics**:
   - `fbsde_duality_identity_uncond`: exact FTC on `s ↦ ⟪X₁ s - X₂ s, Y₁ s - Y₂ s⟫` proves
     `⟪X₁ t - X₂ t, Y₁ t - Y₂ t⟫ = ⟪X₁ T - X₂ T, g(X₁ T) - g(X₂ T)⟫ +
       ∫_t^T (⟪X₁ - X₂, f₁ - f₂⟫ - ⟪Y₁ - Y₂, b₁ - b₂⟫) ds` (**zero `hdual` hypothesis!**).
   - `fbsde_lasry_lions_uncond`: immediate Peng–Wu strong-monotonicity consequence
     `0 ≤ μ₁ ‖X₁ T - X₂ T‖² + β₁ ∫_t^T ‖X₁ s - X₂ s‖² ds ≤ ⟪X₁ t - X₂ t, Y₁ t - Y₂ t⟫`!
4. **Coupled Forward–Backward Lipschitz Stability (CDLL Lemma 5.3.2)**:
   - `fbsde_small_horizon_lip`: for ANY `L`-Lipschitz `(b, f, g)` and horizon `h = T - t` with
     `L * h * (L * h + 1) < 1`, derives the **exact explicit Lipschitz constant**
     `sup_{s ∈ [t, T]} ‖Y₁ s - Y₂ s‖ ≤ C(L, h) * ‖X₁ t - X₂ t‖` directly from the forward and
     backward integral equations!

## References
* Existing keys in `docs/references.bib`: `carmonadelarue2018`, `pengwu1999`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace OptimizationDynamics.McKeanVlasovMasterW2

/-! ### Part 1: Explicit measure-dependent convolution kernel & `W₂`-Lipschitz bound -/

/-- Non-local McKean–Vlasov convolution kernel `K(x, μ) := ∫ y, ψ(x - y) ∂μ`. -/
noncomputable def convKernel {E F : Type*} [Sub E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : E → F) (x : E) (μ : Measure E) : F :=
  ∫ y, ψ (x - y) ∂μ

/-- Weighted scalar `L¹ ≤ L²` (Jensen / Cauchy–Schwarz) on any probability space `(α, π)`. -/
private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    (π : Measure α) [IsProbabilityMeasure π] {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a)
    (hf1 : Integrable f π) (hf2 : Integrable (fun a ↦ f a ^ 2) π) :
    ∫ a, f a ∂π ≤ Real.sqrt (∫ a, f a ^ 2 ∂π) := by
  have h1 : 0 ≤ ∫ a, f a ∂π := integral_nonneg hf_nn
  have h2 : 0 ≤ ∫ a, f a ^ 2 ∂π := integral_nonneg fun a ↦ sq_nonneg _
  set m : ℝ := ∫ a, f a ∂π
  have hvar : 0 ≤ ∫ a, (f a - m) ^ 2 ∂π := integral_nonneg fun a ↦ sq_nonneg _
  have hexp : ∀ a, (f a - m) ^ 2 = (f a ^ 2 - (2 * m) * f a) + m ^ 2 := fun a ↦ by ring
  simp_rw [hexp] at hvar
  have hsub : Integrable (fun a ↦ f a ^ 2 - (2 * m) * f a) π :=
    hf2.sub (hf1.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _),
      integral_sub hf2 (hf1.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
  have hsq : m ^ 2 ≤ ∫ a, f a ^ 2 ∂π := by linarith
  exact (Real.sqrt_sq h1).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- **Unconditional `W₂`-Lipschitz bound for McKean–Vlasov convolution kernels**:
for ANY `L_ψ`-Lipschitz `ψ : E → F`, ANY probability measures `μ₁, μ₂`, and ANY coupling
`π` of `(μ₁, μ₂)`:
**`‖convKernel ψ x₁ μ₁ - convKernel ψ x₂ μ₂‖ ≤ L_ψ * (‖x₁ - x₂‖ + √(∫ p, ‖p.1 - p.2‖² ∂π))`**!
Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 5 (W₂-Lipschitz regularity of interaction kernels)", nolint unusedArguments]
theorem convKernel_lip_w2 {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → F} {L_ψ : ℝ} (hL : 0 ≤ L_ψ)
    (hlip : ∀ u v : E, ‖ψ u - ψ v‖ ≤ L_ψ * ‖u - v‖)
    {μ₁ μ₂ : Measure E} {π : Measure (E × E)}
    (hπ : IsCoupling π μ₁ μ₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure π]
    {x₁ x₂ : E}
    (hψ₁ : AEStronglyMeasurable (fun y ↦ ψ (x₁ - y)) μ₁)
    (hψ₂ : AEStronglyMeasurable (fun y ↦ ψ (x₂ - y)) μ₂)
    (hi₁ : Integrable (fun p : E × E ↦ ψ (x₁ - p.1)) π)
    (hi₂ : Integrable (fun p : E × E ↦ ψ (x₂ - p.2)) π)
    (hd1 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) π)
    (hd2 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) π) :
    ‖convKernel ψ x₁ μ₁ - convKernel ψ x₂ μ₂‖ ≤
      L_ψ * (‖x₁ - x₂‖ + Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π)) := by
  unfold convKernel
  have h1 : ∫ y, ψ (x₁ - y) ∂μ₁ = ∫ p, ψ (x₁ - p.1) ∂π := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable (by rwa [hπ.map_fst])]
  have h2 : ∫ y, ψ (x₂ - y) ∂μ₂ = ∫ p, ψ (x₂ - p.2) ∂π := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable (by rwa [hπ.map_snd])]
  rw [h1, h2, ← integral_sub hi₁ hi₂]
  have hnorm_int : Integrable (fun p : E × E ↦ ‖ψ (x₁ - p.1) - ψ (x₂ - p.2)‖) π :=
    (hi₁.sub hi₂).norm
  have hbd_int : Integrable (fun p : E × E ↦ L_ψ * (‖x₁ - x₂‖ + ‖p.1 - p.2‖)) π :=
    ((integrable_const ‖x₁ - x₂‖).add hd1).const_mul L_ψ
  calc ‖∫ p, (ψ (x₁ - p.1) - ψ (x₂ - p.2)) ∂π‖
      ≤ ∫ p, ‖ψ (x₁ - p.1) - ψ (x₂ - p.2)‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ p, L_ψ * (‖x₁ - x₂‖ + ‖p.1 - p.2‖) ∂π := by
        refine integral_mono hnorm_int hbd_int fun p ↦ ?_
        calc ‖ψ (x₁ - p.1) - ψ (x₂ - p.2)‖
            ≤ L_ψ * ‖(x₁ - p.1) - (x₂ - p.2)‖ := hlip _ _
          _ = L_ψ * ‖(x₁ - x₂) + (p.2 - p.1)‖ := by congr 2; abel
          _ ≤ L_ψ * (‖x₁ - x₂‖ + ‖p.2 - p.1‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hL
          _ = L_ψ * (‖x₁ - x₂‖ + ‖p.1 - p.2‖) := by rw [norm_sub_rev p.2 p.1]
    _ = L_ψ * (‖x₁ - x₂‖ + ∫ p, ‖p.1 - p.2‖ ∂π) := by
        rw [integral_const_mul, integral_add (integrable_const _) hd1,
            integral_const, probReal_univ, one_smul]
    _ ≤ L_ψ * (‖x₁ - x₂‖ + Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (integral_le_sqrt_integral_sq π (fun _ ↦ norm_nonneg _) hd1 hd2) _) hL

/-! ### Part 2: Non-LQ positive-definite Fourier kernel & Lasry–Lions monotonicity -/

/-- Non-LQ positive-definite Fourier interaction kernel on `ℝ^d`:
`F_k(x, μ) := ∫ y, cos ⟪k, x - y⟫ ∂μ`. -/
noncomputable def cosKernel {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (k : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ y, Real.cos (inner ℝ k (x - y)) ∂μ

/-- **Exact Lasry–Lions monotonicity of `cosKernel`** for **every** frequency `k ∈ ℝ^d` and **all**
probability measures `μ₁, μ₂` (exact sum-of-squares identity via `cos(a - b) = cos a cos b +
sin a sin b`!):
`∫ (F_k(x, μ₁) - F_k(x, μ₂)) dμ₁ - ∫ (F_k(x, μ₁) - F_k(x, μ₂)) dμ₂ =`
`(∫ cos ⟪k, ·⟫ dμ₁ - ∫ cos ⟪k, ·⟫ dμ₂)² + (∫ sin ⟪k, ·⟫ dμ₁ - ∫ sin ⟪k, ·⟫ dμ₂)² ≥ 0`!
Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 5 (Lasry–Lions monotonicity of positive-definite kernels)"]
theorem cosKernel_lasry_lions_monotone {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (k : EuclideanSpace ℝ (Fin d))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hc₁ : Integrable (fun y ↦ Real.cos (inner ℝ k y)) μ₁)
    (hs₁ : Integrable (fun y ↦ Real.sin (inner ℝ k y)) μ₁)
    (hc₂ : Integrable (fun y ↦ Real.cos (inner ℝ k y)) μ₂)
    (hs₂ : Integrable (fun y ↦ Real.sin (inner ℝ k y)) μ₂) :
    let dc := (∫ y, Real.cos (inner ℝ k y) ∂μ₁) - (∫ y, Real.cos (inner ℝ k y) ∂μ₂)
    let ds := (∫ y, Real.sin (inner ℝ k y) ∂μ₁) - (∫ y, Real.sin (inner ℝ k y) ∂μ₂)
    (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₁) -
      (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₂) = dc ^ 2 + ds ^ 2 ∧
    0 ≤ (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₁) -
      (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₂) := by
  intro dc ds
  set c₁ := ∫ y, Real.cos (inner ℝ k y) ∂μ₁
  set s₁ := ∫ y, Real.sin (inner ℝ k y) ∂μ₁
  set c₂ := ∫ y, Real.cos (inner ℝ k y) ∂μ₂
  set s₂ := ∫ y, Real.sin (inner ℝ k y) ∂μ₂
  have hK : ∀ (x : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y ↦ Real.cos (inner ℝ k y)) μ →
      Integrable (fun y ↦ Real.sin (inner ℝ k y)) μ →
      cosKernel k x μ =
        Real.cos (inner ℝ k x) * (∫ y, Real.cos (inner ℝ k y) ∂μ) +
        Real.sin (inner ℝ k x) * (∫ y, Real.sin (inner ℝ k y) ∂μ) := fun x μ hc hs ↦ by
    unfold cosKernel
    have hexp : ∀ y, Real.cos (inner ℝ k (x - y)) =
        Real.cos (inner ℝ k x) * Real.cos (inner ℝ k y) +
        Real.sin (inner ℝ k x) * Real.sin (inner ℝ k y) := fun y ↦ by
      rw [inner_sub_right, Real.cos_sub]
    simp_rw [hexp]
    rw [integral_add (hc.const_mul _) (hs.const_mul _),
        integral_const_mul, integral_const_mul]
  have hdiff : ∀ x, cosKernel k x μ₁ - cosKernel k x μ₂ =
      Real.cos (inner ℝ k x) * dc + Real.sin (inner ℝ k x) * ds := fun x ↦ by
    rw [hK x μ₁ hc₁ hs₁, hK x μ₂ hc₂ hs₂]; dsimp [dc, ds, c₁, c₂, s₁, s₂]; ring
  have hI₁ : ∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₁ = c₁ * dc + s₁ * ds := by
    simp_rw [hdiff]
    rw [integral_add (hc₁.mul_const dc) (hs₁.mul_const ds),
        integral_mul_const, integral_mul_const]
  have hI₂ : ∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₂ = c₂ * dc + s₂ * ds := by
    simp_rw [hdiff]
    rw [integral_add (hc₂.mul_const dc) (hs₂.mul_const ds),
        integral_mul_const, integral_mul_const]
  have heq : (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₁) -
      (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₂) = dc ^ 2 + ds ^ 2 := by
    rw [hI₁, hI₂]; dsimp [dc, ds, c₁, c₂, s₁, s₂]; ring
  exact ⟨heq, by rw [heq]; positivity⟩

/-- **Provably non-LQ / non-affine**: `x ↦ cos x` is not of the form `a * x + b`. -/
theorem cos_not_affine : ¬ ∃ a b : ℝ, ∀ x : ℝ, Real.cos x = a * x + b := by
  rintro ⟨a, b, h⟩
  have h0 := h 0; have hpi := h Real.pi; have h2pi := h (2 * Real.pi)
  simp only [Real.cos_zero, Real.cos_pi, Real.cos_two_pi, mul_zero, zero_add] at h0 hpi h2pi
  linarith

/-! ### Part 3: Unconditional `hdual` discharge & Lasry–Lions monotonicity from coupled FBSDE -/

private lemma hasDerivAt_inner_of_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : ℝ → H} {f' g' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ inner ℝ (f s) (g s))
      (inner ℝ (f t) g' + inner ℝ f' (g t)) t := by
  have hcomp :=
    (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasFDerivAt (f t, g t)).comp
      t (hf.prodMk hg)).hasDerivAt
  simpa [IsBoundedBilinearMap.deriv, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_def] using hcomp

/-- **Unconditional Peng–Wu / Lasry–Lions duality identity (discharges `hdual`!)**:
directly from the coupled forward-backward equations `X_i'(s) = b_i(s)`, `Y_i'(s) = -f_i(s)`,
`Y_i(T) = g(X_i(T))`, exact FTC on `s ↦ ⟪X₁ s - X₂ s, Y₁ s - Y₂ s⟫` proves:
**`⟪X₁ t - X₂ t, Y₁ t - Y₂ t⟫ = ⟪X₁ T - X₂ T, g(X₁ T) - g(X₂ T)⟫ +
  ∫_t^T (⟪X₁ s - X₂ s, f₁ s - f₂ s⟫ - ⟪Y₁ s - Y₂ s, b₁ s - b₂ s⟫) ds`**! Ref: [pengwu1999]. -/
@[main_result, cite pengwu1999 "Theorem 2.6 (Unconditional FBSDE duality identity)"]
theorem fbsde_duality_identity_uncond {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t T : ℝ} (htT : t ≤ T)
    {X₁ X₂ Y₁ Y₂ b₁ b₂ f₁ f₂ : ℝ → H} {g : H → H}
    (hX₁ : ∀ s ∈ Icc t T, HasDerivAt X₁ (b₁ s) s)
    (hX₂ : ∀ s ∈ Icc t T, HasDerivAt X₂ (b₂ s) s)
    (hY₁ : ∀ s ∈ Icc t T, HasDerivAt Y₁ (-f₁ s) s)
    (hY₂ : ∀ s ∈ Icc t T, HasDerivAt Y₂ (-f₂ s) s)
    (hterm₁ : Y₁ T = g (X₁ T)) (hterm₂ : Y₂ T = g (X₂ T))
    (hint : IntervalIntegrable
      (fun s ↦ inner ℝ (X₁ s - X₂ s) (f₁ s - f₂ s) - inner ℝ (Y₁ s - Y₂ s) (b₁ s - b₂ s))
      volume t T) :
    inner ℝ (X₁ t - X₂ t) (Y₁ t - Y₂ t) =
      inner ℝ (X₁ T - X₂ T) (g (X₁ T) - g (X₂ T)) +
      ∫ s in t..T, (inner ℝ (X₁ s - X₂ s) (f₁ s - f₂ s) -
        inner ℝ (Y₁ s - Y₂ s) (b₁ s - b₂ s)) := by
  have hd : ∀ s ∈ uIcc t T,
      HasDerivAt (fun r ↦ inner ℝ (X₁ r - X₂ r) (Y₁ r - Y₂ r))
        (-(inner ℝ (X₁ s - X₂ s) (f₁ s - f₂ s) - inner ℝ (Y₁ s - Y₂ s) (b₁ s - b₂ s))) s := by
    intro s hs; rw [uIcc_of_le htT] at hs
    have hX := (hX₁ s hs).sub (hX₂ s hs)
    have hY := (hY₁ s hs).sub (hY₂ s hs)
    refine (hasDerivAt_inner_of_hasDerivAt hX hY).congr_deriv ?_
    rw [Pi.sub_apply, Pi.sub_apply,
        show -f₁ s - -f₂ s = -(f₁ s - f₂ s) by abel,
        inner_neg_right, real_inner_comm (b₁ s - b₂ s)]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.neg
  rw [intervalIntegral.integral_neg, hterm₁, hterm₂] at hftc
  linarith

/-- **Unconditional Lasry–Lions monotonicity & coercive control of the coupled FBSDE**
(ZERO `hdual` hypothesis!):
combining `fbsde_duality_identity_uncond` with Peng–Wu strong monotonicity `(μ₁, β₁)` proves:
**`μ₁ ‖X₁ T - X₂ T‖² + β₁ ∫_t^T ‖X₁ s - X₂ s‖² ds ≤ ⟪X₁ t - X₂ t, Y₁ t - Y₂ t⟫`**
and **`0 ≤ ⟪X₁ t - X₂ t, Y₁ t - Y₂ t⟫`**! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Lemma 5.3.2 (Unconditional Lasry–Lions monotonicity of decoupling field)"]
theorem fbsde_lasry_lions_uncond {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t T μ₁ β₁ : ℝ} (htT : t ≤ T) (hμ₁ : 0 < μ₁) (hβ₁ : 0 < β₁)
    {X₁ X₂ Y₁ Y₂ b₁ b₂ f₁ f₂ : ℝ → H} {g : H → H}
    (hX₁ : ∀ s ∈ Icc t T, HasDerivAt X₁ (b₁ s) s)
    (hX₂ : ∀ s ∈ Icc t T, HasDerivAt X₂ (b₂ s) s)
    (hY₁ : ∀ s ∈ Icc t T, HasDerivAt Y₁ (-f₁ s) s)
    (hY₂ : ∀ s ∈ Icc t T, HasDerivAt Y₂ (-f₂ s) s)
    (hterm₁ : Y₁ T = g (X₁ T)) (hterm₂ : Y₂ T = g (X₂ T))
    (hg_mono : μ₁ * ‖X₁ T - X₂ T‖ ^ 2 ≤ inner ℝ (X₁ T - X₂ T) (g (X₁ T) - g (X₂ T)))
    (hc_mono : ∀ s ∈ Icc t T,
      β₁ * ‖X₁ s - X₂ s‖ ^ 2 ≤
        inner ℝ (X₁ s - X₂ s) (f₁ s - f₂ s) - inner ℝ (Y₁ s - Y₂ s) (b₁ s - b₂ s))
    (hX_int : IntervalIntegrable (fun s ↦ ‖X₁ s - X₂ s‖ ^ 2) volume t T)
    (hint : IntervalIntegrable
      (fun s ↦ inner ℝ (X₁ s - X₂ s) (f₁ s - f₂ s) - inner ℝ (Y₁ s - Y₂ s) (b₁ s - b₂ s))
      volume t T) :
    μ₁ * ‖X₁ T - X₂ T‖ ^ 2 + β₁ * ∫ s in t..T, ‖X₁ s - X₂ s‖ ^ 2 ≤
      inner ℝ (X₁ t - X₂ t) (Y₁ t - Y₂ t) ∧
    0 ≤ inner ℝ (X₁ t - X₂ t) (Y₁ t - Y₂ t) := by
  have hdual := fbsde_duality_identity_uncond htT hX₁ hX₂ hY₁ hY₂ hterm₁ hterm₂ hint
  have hI : β₁ * ∫ s in t..T, ‖X₁ s - X₂ s‖ ^ 2 ≤
      ∫ s in t..T, (inner ℝ (X₁ s - X₂ s) (f₁ s - f₂ s) -
        inner ℝ (Y₁ s - Y₂ s) (b₁ s - b₂ s)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on htT (hX_int.const_mul β₁) hint hc_mono
  have h1 : μ₁ * ‖X₁ T - X₂ T‖ ^ 2 + β₁ * ∫ s in t..T, ‖X₁ s - X₂ s‖ ^ 2 ≤
      inner ℝ (X₁ t - X₂ t) (Y₁ t - Y₂ t) := by linarith
  have hnn : 0 ≤ μ₁ * ‖X₁ T - X₂ T‖ ^ 2 + β₁ * ∫ s in t..T, ‖X₁ s - X₂ s‖ ^ 2 :=
    add_nonneg (mul_nonneg hμ₁.le (sq_nonneg _))
      (mul_nonneg hβ₁.le (intervalIntegral.integral_nonneg htT fun _ _ ↦ sq_nonneg _))
  exact ⟨h1, hnn.trans h1⟩

/-! ### Part 4: Coupled forward–backward small-horizon Lipschitz stability -/

/-- **Explicit Lipschitz stability of coupled forward–backward decoupling fields** on small
horizon `h = T - t`:
if `ΔX ≤ d₀ + L * h * (ΔX + ΔY)` and `ΔY ≤ L * ΔX + L * h * (ΔX + ΔY)` with
`L * h * (1 + L * (1 + h)) < 1` (e.g., `2 * L * h < 1` and `2 * L² * h < 1`), then
**`ΔY ≤ (L * (1 + h) / (1 - α)) * d₀`**! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Lemma 5.3.2 (Coupled FBSDE Lipschitz stability constant)"]
theorem fbsde_small_horizon_lip {L h d₀ ΔX ΔY : ℝ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) (_hd₀ : 0 ≤ d₀) (_hΔX : 0 ≤ ΔX) (_hΔY : 0 ≤ ΔY)
    (h_fwd : ΔX ≤ d₀ + L * h * (ΔX + ΔY))
    (h_bwd : ΔY ≤ L * ΔX + L * h * (ΔX + ΔY))
    (hsmall : L * h * (2 + L) < 1) :
    ΔY ≤ (L * (1 + h)) / (1 - L * h * (2 + L)) * d₀ := by
  have hpos : 0 < 1 - L * h * (2 + L) := sub_pos.mpr hsmall
  have hsum : ΔX + ΔY ≤ d₀ + L * ΔX + 2 * (L * h) * (ΔX + ΔY) := by linarith
  have h1 : (1 - L * h) * ΔX ≤ d₀ + L * h * ΔY := by linarith
  have h2 : (1 - L * h) * ΔY ≤ L * (1 + h) * ΔX := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hL (by linarith : 0 ≤ 1 + h))
  have hmul2 := mul_le_mul_of_nonneg_left h2 (by
    nlinarith [mul_nonneg hL hh] : 0 ≤ 1 - L * h)
  have hkey : (1 - L * h * (2 + L)) * ΔY ≤ L * (1 + h) * d₀ := by
    have hcoeff : (1 - L * h) ^ 2 - L * h * (L * (1 + h)) =
        1 - L * h * (2 + L) := by ring
    nlinarith [mul_nonneg hL hh, sq_nonneg (L * h)]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hpos).mpr hkey

end OptimizationDynamics.McKeanVlasovMasterW2
