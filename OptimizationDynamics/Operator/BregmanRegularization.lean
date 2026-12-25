/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Variational and Bregman Regularization (Burger–Osher Theory)

This module formalizes nonsmooth variational regularization
`min_x (1 / 2) ‖K x - y^δ‖² + α R(x)` and Bregman iteration on general real normed/Banach spaces
`X` with Hilbert data space `Y`, following Burger & Osher (2004) and Osher, Burger, Goldfarb, Xu,
& Yin (2005):

- **Generalized nonsmooth Bregman divergence**: `InSubdiff`, `genBregman`, `symBregman`,
  nonnegativity (`genBregman_nonneg`), symmetry (`symBregman_eq_dual_sub`), and the three-point
  identity (`genBregman_three_point`).
- **Regularization trade-off & monotonicity**: `varRegFunctional`, `IsVarRegMin`,
  `varReg_residual_le`, `varReg_regularizer_le`, `varReg_discrepancy_mono`, and
  `varReg_regularizer_anti`.
- **Burger–Osher subgradient source condition (`K^* w = p† ∈ ∂R(x†)`)**:
  `HasSourceCond`, `hasSourceCond_of_adjoint`, `burgerOsher_fundamental_ineq`,
  `burgerOsher_bregman_bound`, `burgerOsher_residual_bound`,
  `burgerOsher_bregman_rate_delta` (`O(δ)` Bregman rate for `α = c δ`),
  `burgerOsher_data_fidelity_rate_delta` (`O(δ)` data error),
  `burgerOsher_exact_data_bregman_le`, and the parameter-free
  `burgerOsher_morozov_bregman_rate` (`O(δ)` under the Morozov discrepancy rule).
- **Bregman iteration (Osher et al. 2005)**: `IsBregmanIterStep`,
  `bregmanIter_residual_mono`, `bregmanIter_bregman_descent`,
  `bregmanIter_telescope_residual_sum`, and `bregmanIter_discrepancy_stop_descent`.
- **Concrete `ℓ¹` sparsity illustration** on `Fin n → ℝ`: `l1Reg`, `inSubdiff_l1_iff`,
  `genBregman_l1_eq`, and `l1_off_support_rate`.

Standard background references include [bauschke2017] and [brezis2011], together with
Burger & Osher (2004), Osher–Burger–Goldfarb–Xu–Yin (2005), and Scherzer et al. (2009).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace OptimizationDynamics.InverseProblems.Bregman

section GeneralizedBregman

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Membership in the convex subdifferential `∂R(x)` as a continuous linear functional
`p ∈ X*`: `∀ z, R x + p (z - x) ≤ R z`. -/
def InSubdiff (R : X → ℝ) (x : X) (p : StrongDual ℝ X) : Prop :=
  ∀ z : X, R x + p (z - x) ≤ R z

/-- Generalized nonsmooth Bregman divergence `D_R^p(x, y) = R(x) - R(y) - p(x - y)`. -/
def genBregman (R : X → ℝ) (p : StrongDual ℝ X) (x y : X) : ℝ :=
  R x - R y - p (x - y)

/-- Symmetric Bregman distance `D_R^{p, q}(x, y) = D_R^p(x, y) + D_R^q(y, x)`. -/
def symBregman (R : X → ℝ) (p q : StrongDual ℝ X) (x y : X) : ℝ :=
  genBregman R p x y + genBregman R q y x

lemma genBregman_nonneg {R : X → ℝ} {y : X} {p : StrongDual ℝ X}
    (hp : InSubdiff R y p) (x : X) :
    0 ≤ genBregman R p x y := by
  unfold genBregman
  linarith [hp x]

lemma genBregman_self (R : X → ℝ) (p : StrongDual ℝ X) (x : X) :
    genBregman R p x x = 0 := by
  simp [genBregman]

lemma symBregman_eq_dual_sub (R : X → ℝ) (p q : StrongDual ℝ X) (x y : X) :
    symBregman R p q x y = (q - p) (x - y) := by
  unfold symBregman genBregman
  rw [sub_apply, show y - x = -(x - y) by abel, map_neg]
  ring

lemma symBregman_nonneg {R : X → ℝ} {x y : X} {p q : StrongDual ℝ X}
    (hp : InSubdiff R y p) (hq : InSubdiff R x q) :
    0 ≤ symBregman R p q x y :=
  add_nonneg (genBregman_nonneg hp x) (genBregman_nonneg hq y)

/-- Exact three-point identity for generalized Bregman divergences:
`D_R^p(x, y) + D_R^q(y, z) - D_R^q(x, z) = (q - p)(x - y)`. -/
lemma genBregman_three_point (R : X → ℝ) (p q : StrongDual ℝ X) (x y z : X) :
    genBregman R p x y + genBregman R q y z - genBregman R q x z = (q - p) (x - y) := by
  unfold genBregman
  rw [sub_apply, show x - z = (x - y) + (y - z) by abel, map_add]
  ring

end GeneralizedBregman

section VariationalRegularization

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Variational regularization objective `J_α(x; y) = (1 / 2) ‖K x - y‖² + α R(x)`. -/
def varRegFunctional (K : X →L[ℝ] Y) (R : X → ℝ) (α : ℝ) (y : Y) (x : X) : ℝ :=
  (1 / 2) * ‖K x - y‖ ^ 2 + α * R x

/-- Predicate asserting that `x` is a global minimizer of `varRegFunctional K R α y`. -/
def IsVarRegMin (K : X →L[ℝ] Y) (R : X → ℝ) (α : ℝ) (y : Y) (x : X) : Prop :=
  ∀ z : X, varRegFunctional K R α y x ≤ varRegFunctional K R α y z

/-- Basic energy comparison against any reference point `xDag`. -/
lemma varReg_energy_le {K : X →L[ℝ] Y} {R : X → ℝ} {α : ℝ} {y : Y} {x : X}
    (hmin : IsVarRegMin K R α y x) (xDag : X) :
    (1 / 2) * ‖K x - y‖ ^ 2 + α * R x ≤ (1 / 2) * ‖K xDag - y‖ ^ 2 + α * R xDag :=
  hmin xDag

/-- Residual bound `‖K x_α^δ - y^δ‖ ≤ δ + √(2 α R(x†))` when `R ≥ 0` and `‖y^δ - K x†‖ ≤ δ`. -/
theorem varReg_residual_le {K : X →L[ℝ] Y} {R : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) (hR_nn : ∀ z, 0 ≤ R z)
    {yδ : Y} {x xDag : X}
    (hmin : IsVarRegMin K R α yδ x) (hnoise : ‖K xDag - yδ‖ ≤ δ) :
    ‖K x - yδ‖ ≤ δ + Real.sqrt (2 * α * R xDag) := by
  have hE := varReg_energy_le hmin xDag
  have hnsq : ‖K xDag - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have hsq : ‖K x - yδ‖ ^ 2 ≤ δ ^ 2 + 2 * α * R xDag := by
    nlinarith [hR_nn x]
  have hR_dag : 0 ≤ 2 * α * R xDag := by
    have := hR_nn xDag; positivity
  have hsq' : ‖K x - yδ‖ ^ 2 ≤ (δ + Real.sqrt (2 * α * R xDag)) ^ 2 := by
    have hs2 : Real.sqrt (2 * α * R xDag) ^ 2 = 2 * α * R xDag := Real.sq_sqrt hR_dag
    nlinarith [Real.sqrt_nonneg (2 * α * R xDag)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'

/-- Regularizer bound `R(x_α^δ) ≤ R(x†) + δ² / (2 α)` when `‖y^δ - K x†‖ ≤ δ`. -/
theorem varReg_regularizer_le {K : X →L[ℝ] Y} {R : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) {yδ : Y} {x xDag : X}
    (hnoise : ‖K xDag - yδ‖ ≤ δ) (hmin : IsVarRegMin K R α yδ x) :
    R x ≤ R xDag + δ ^ 2 / (2 * α) := by
  have hE := varReg_energy_le hmin xDag
  have hnsq : ‖K xDag - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have h2α : 0 < 2 * α := by positivity
  rw [show R xDag + δ ^ 2 / (2 * α) = (2 * α * R xDag + δ ^ 2) / (2 * α) by
    field_simp [h2α.ne']]
  rw [le_div_iff₀ h2α]
  nlinarith [sq_nonneg ‖K x - yδ‖]

/-- **Trade-off monotonicity of variational regularization**: for `0 < α₁ ≤ α₂`,
`R(x_{α₂}) ≤ R(x_{α₁})` and `‖K x_{α₁} - y‖ ≤ ‖K x_{α₂} - y‖`. -/
theorem varReg_tradeoff_mono {K : X →L[ℝ] Y} {R : X → ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (_hα₂ : 0 < α₂) (hα : α₁ < α₂)
    {y : Y} {x₁ x₂ : X}
    (hm₁ : IsVarRegMin K R α₁ y x₁) (hm₂ : IsVarRegMin K R α₂ y x₂) :
    R x₂ ≤ R x₁ ∧ ‖K x₁ - y‖ ≤ ‖K x₂ - y‖ := by
  have h1 := varReg_energy_le hm₁ x₂
  have h2 := varReg_energy_le hm₂ x₁
  have hR : R x₂ ≤ R x₁ := by nlinarith
  have hsq : ‖K x₁ - y‖ ^ 2 ≤ ‖K x₂ - y‖ ^ 2 := by nlinarith
  exact ⟨hR, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq⟩

end VariationalRegularization

section BurgerOsherRates

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Banach-space **Burger–Osher subgradient source condition** `p† ∈ ∂R(x†) ∩ range(K^*)`:
there exists `w ∈ Y` such that `p†(z) = ⟪w, K z⟫_ℝ` for all `z ∈ X`. -/
def HasSourceCond (K : X →L[ℝ] Y) (R : X → ℝ) (xDag : X) (pDag : StrongDual ℝ X) (w : Y) : Prop :=
  InSubdiff R xDag pDag ∧ ∀ z : X, pDag z = ⟪w, K z⟫_ℝ

/-- In a complete real Hilbert space `X`, `p†(z) = ⟪K^* w, z⟫_ℝ` satisfies `HasSourceCond`. -/
lemma hasSourceCond_of_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [CompleteSpace Y]
    (K : H →L[ℝ] Y) (R : H → ℝ) (xDag : H) (w : Y)
    (hp : InSubdiff R xDag (innerSL ℝ (K.adjoint w))) :
    HasSourceCond K R xDag (innerSL ℝ (K.adjoint w)) w :=
  ⟨hp, fun z ↦ by
    simp only [innerSL_apply_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]⟩

/-- **Burger–Osher fundamental inequality** (2004):
under `HasSourceCond K R xDag pDag w` and `‖K xDag - y^δ‖ ≤ δ`, any minimizer `x` of
`(1 / 2) ‖K x - y^δ‖² + α R(x)` satisfies
`‖K x - y^δ‖² + 2 α D_R^{p†}(x, x†) ≤ δ² + 2 α ‖w‖ (δ + ‖K x - y^δ‖)`,
and by completing the square,
`(‖K x - y^δ‖ - α ‖w‖)² + 2 α D_R^{p†}(x, x†) ≤ (δ + α ‖w‖)²`. -/
@[main_result, folklore]
theorem burgerOsher_fundamental_ineq {K : X →L[ℝ] Y} {R : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) {yδ : Y} {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R α yδ x)
    (hsrc : HasSourceCond K R xDag pDag w)
    (hnoise : ‖K xDag - yδ‖ ≤ δ) :
    (‖K x - yδ‖ - α * ‖w‖) ^ 2 + 2 * α * genBregman R pDag x xDag ≤
      (δ + α * ‖w‖) ^ 2 := by
  have hE := varReg_energy_le hmin xDag
  have hnsq : ‖K xDag - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have hp_eq : pDag (x - xDag) = ⟪w, K x - K xDag⟫_ℝ := by
    rw [hsrc.2 (x - xDag), map_sub]
  have hsplit : -⟪w, K x - K xDag⟫_ℝ = ⟪w, K xDag - yδ⟫_ℝ + ⟪w, yδ - K x⟫_ℝ := by
    rw [← inner_add_right, ← inner_neg_right]
    congr 1; abel
  have hcs1 : ⟪w, K xDag - yδ⟫_ℝ ≤ ‖w‖ * δ :=
    (real_inner_le_norm w (K xDag - yδ)).trans
      (mul_le_mul_of_nonneg_left hnoise (norm_nonneg w))
  have hcs2 : ⟪w, yδ - K x⟫_ℝ ≤ ‖w‖ * ‖K x - yδ‖ := by
    rw [norm_sub_rev (K x) yδ]
    exact real_inner_le_norm w (yδ - K x)
  have hB : (1 / 2) * ‖K x - yδ‖ ^ 2 + α * genBregman R pDag x xDag ≤
      (1 / 2) * δ ^ 2 + α * ‖w‖ * δ + α * ‖w‖ * ‖K x - yδ‖ := by
    unfold genBregman
    rw [hp_eq]
    have hmul : -α * ⟪w, K x - K xDag⟫_ℝ =
        α * ⟪w, K xDag - yδ⟫_ℝ + α * ⟪w, yδ - K x⟫_ℝ := by
      rw [show -α * ⟪w, K x - K xDag⟫_ℝ = α * (-⟪w, K x - K xDag⟫_ℝ) by ring, hsplit]; ring
    nlinarith [hE, hnsq, hcs1, hcs2, hmul, hα]
  nlinarith [hB]

/-- **Sharp Burger–Osher Bregman divergence bound**:
`D_R^{p†}(x_α^δ, x†) ≤ (δ + α ‖w‖)² / (2 α)`. -/
@[main_result, folklore]
theorem burgerOsher_bregman_bound {K : X →L[ℝ] Y} {R : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) {yδ : Y} {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R α yδ x)
    (hsrc : HasSourceCond K R xDag pDag w)
    (hnoise : ‖K xDag - yδ‖ ≤ δ) :
    genBregman R pDag x xDag ≤ (δ + α * ‖w‖) ^ 2 / (2 * α) := by
  have hF := burgerOsher_fundamental_ineq hα hmin hsrc hnoise
  rw [le_div_iff₀ (by positivity : 0 < 2 * α)]
  nlinarith [sq_nonneg (‖K x - yδ‖ - α * ‖w‖)]

/-- **Sharp Burger–Osher residual bound**: `‖K x_α^δ - y^δ‖ ≤ δ + 2 α ‖w‖`. -/
theorem burgerOsher_residual_bound {K : X →L[ℝ] Y} {R : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) {yδ : Y} {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R α yδ x)
    (hsrc : HasSourceCond K R xDag pDag w)
    (hnoise : ‖K xDag - yδ‖ ≤ δ) :
    ‖K x - yδ‖ ≤ δ + 2 * α * ‖w‖ := by
  have hF := burgerOsher_fundamental_ineq hα hmin hsrc hnoise
  have hnn : 0 ≤ genBregman R pDag x xDag := genBregman_nonneg hsrc.1 x
  have hsq : (‖K x - yδ‖ - α * ‖w‖) ^ 2 ≤ (δ + α * ‖w‖) ^ 2 := by nlinarith
  have hle : ‖K x - yδ‖ - α * ‖w‖ ≤ δ + α * ‖w‖ :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

/-- **Optimal `O(δ)` Bregman divergence convergence rate** with `α = c δ` (`c > 0`):
`D_R^{p†}(x_{c δ}^δ, x†) ≤ ((1 + c ‖w‖)² / (2 c)) * δ`. -/
@[main_result, folklore]
theorem burgerOsher_bregman_rate_delta {K : X →L[ℝ] Y} {R : X → ℝ} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) {yδ : Y} {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R (c * δ) yδ x)
    (hsrc : HasSourceCond K R xDag pDag w)
    (hnoise : ‖K xDag - yδ‖ ≤ δ) :
    genBregman R pDag x xDag ≤ ((1 + c * ‖w‖) ^ 2 / (2 * c)) * δ := by
  have h := burgerOsher_bregman_bound (mul_pos hc hδ) hmin hsrc hnoise
  refine h.trans_eq ?_
  field_simp [hc.ne', hδ.ne']

/-- **Optimal `O(δ)` forward-data error rate** with `α = c δ` (`c > 0`):
`‖K x_{c δ}^δ - K x†‖ ≤ 2 (1 + c ‖w‖) * δ`. -/
theorem burgerOsher_data_fidelity_rate_delta {K : X →L[ℝ] Y} {R : X → ℝ} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) {yδ : Y} {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R (c * δ) yδ x)
    (hsrc : HasSourceCond K R xDag pDag w)
    (hnoise : ‖K xDag - yδ‖ ≤ δ) :
    ‖K x - K xDag‖ ≤ 2 * (1 + c * ‖w‖) * δ := by
  have hres := burgerOsher_residual_bound (mul_pos hc hδ) hδ.le hmin hsrc hnoise
  calc ‖K x - K xDag‖
      = ‖(K x - yδ) - (K xDag - yδ)‖ := by congr 1; abel
    _ ≤ ‖K x - yδ‖ + ‖K xDag - yδ‖ := norm_sub_le _ _
    _ ≤ (δ + 2 * (c * δ) * ‖w‖) + δ := add_le_add hres hnoise
    _ = 2 * (1 + c * ‖w‖) * δ := by ring

/-- Exact-data (`δ = 0`) linear Bregman rate: `D_R^{p†}(x_α, x†) ≤ (α / 2) ‖w‖²`. -/
theorem burgerOsher_exact_data_bregman_le {K : X →L[ℝ] Y} {R : X → ℝ} {α : ℝ}
    (hα : 0 < α) {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R α (K xDag) x)
    (hsrc : HasSourceCond K R xDag pDag w) :
    genBregman R pDag x xDag ≤ (α / 2) * ‖w‖ ^ 2 := by
  have h := burgerOsher_bregman_bound hα hmin hsrc (by simp : ‖K xDag - K xDag‖ ≤ 0)
  refine h.trans_eq ?_
  field_simp [hα.ne']; ring

/-- **Parameter-free `O(δ)` Morozov discrepancy Bregman rate**:
for ANY `α > 0` satisfying `δ ≤ ‖K x_α^δ - y^δ‖ ≤ τ δ`,
`D_R^{p†}(x_α^δ, x†) ≤ (τ + 1) ‖w‖ * δ` and `‖K x_α^δ - K x†‖ ≤ (τ + 1) * δ`. -/
@[main_result, folklore]
theorem burgerOsher_morozov_bregman_rate {K : X →L[ℝ] Y} {R : X → ℝ} {α δ τ : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ) {yδ : Y} {x xDag : X} {pDag : StrongDual ℝ X} {w : Y}
    (hmin : IsVarRegMin K R α yδ x)
    (hsrc : HasSourceCond K R xDag pDag w)
    (hnoise : ‖K xDag - yδ‖ ≤ δ)
    (hmor_lo : δ ≤ ‖K x - yδ‖)
    (hmor_hi : ‖K x - yδ‖ ≤ τ * δ) :
    genBregman R pDag x xDag ≤ (τ + 1) * ‖w‖ * δ ∧ ‖K x - K xDag‖ ≤ (τ + 1) * δ := by
  have hE := varReg_energy_le hmin xDag
  have hnsq : ‖K xDag - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have hres_sq : δ ^ 2 ≤ ‖K x - yδ‖ ^ 2 := pow_le_pow_left₀ hδ hmor_lo 2
  have hp_eq : pDag (x - xDag) = ⟪w, K x - K xDag⟫_ℝ := by
    rw [hsrc.2 (x - xDag), map_sub]
  have hdata_bd : ‖K x - K xDag‖ ≤ (τ + 1) * δ := by
    calc ‖K x - K xDag‖
        = ‖(K x - yδ) - (K xDag - yδ)‖ := by congr 1; abel
      _ ≤ ‖K x - yδ‖ + ‖K xDag - yδ‖ := norm_sub_le _ _
      _ ≤ τ * δ + δ := add_le_add hmor_hi hnoise
      _ = (τ + 1) * δ := by ring
  have hcs : -⟪w, K x - K xDag⟫_ℝ ≤ ‖w‖ * ‖K x - K xDag‖ := by
    rw [← inner_neg_right, ← norm_neg (K x - K xDag)]
    exact real_inner_le_norm w (-(K x - K xDag))
  have hb : α * genBregman R pDag x xDag ≤ α * ((τ + 1) * ‖w‖ * δ) := by
    unfold genBregman
    rw [hp_eq]
    have h1 : α * (R x - R xDag) ≤ 0 := by nlinarith
    have h2 : -⟪w, K x - K xDag⟫_ℝ ≤ (τ + 1) * ‖w‖ * δ := by
      nlinarith [norm_nonneg w, hcs, hdata_bd]
    nlinarith
  exact ⟨le_of_mul_le_mul_left hb hα, hdata_bd⟩

end BurgerOsherRates

section BregmanIteration

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- One step of **Osher–Burger–Goldfarb–Xu–Yin Bregman iteration** (2005):
`xNext` minimizes `(1 / 2) ‖K x - y‖² + α D_R^{pPrev}(x, xPrev)` and the updated subgradient
satisfies `(pNext - pPrev)(z) = α⁻¹ ⟪y - K xNext, K z⟫_ℝ`. -/
structure IsBregmanIterStep (K : X →L[ℝ] Y) (R : X → ℝ) (α : ℝ) (y : Y)
    (xPrev : X) (pPrev : StrongDual ℝ X)
    (xNext : X) (pNext : StrongDual ℝ X) : Prop where
  /-- Previous subgradient lies in `∂R(xPrev)`. -/
  subdiff_prev : InSubdiff R xPrev pPrev
  /-- Updated subgradient lies in `∂R(xNext)`. -/
  subdiff_next : InSubdiff R xNext pNext
  /-- Subproblem global optimality. -/
  is_min : ∀ z : X,
    (1 / 2) * ‖K xNext - y‖ ^ 2 + α * genBregman R pPrev xNext xPrev ≤
      (1 / 2) * ‖K z - y‖ ^ 2 + α * genBregman R pPrev z xPrev
  /-- Dual optimality / subgradient update identity `α (pNext - pPrev) = K^*(y - K xNext)`. -/
  subgrad_update : ∀ z : X, α * (pNext - pPrev) z = ⟪y - K xNext, K z⟫_ℝ

/-- Monotone residual decrease along Bregman iteration: `‖K x_{k+1} - y‖ ≤ ‖K x_k - y‖`. -/
theorem bregmanIter_residual_mono {K : X →L[ℝ] Y} {R : X → ℝ} {α : ℝ} (hα : 0 < α)
    {y : Y} {xPrev xNext : X} {pPrev pNext : StrongDual ℝ X}
    (hstep : IsBregmanIterStep K R α y xPrev pPrev xNext pNext) :
    ‖K xNext - y‖ ≤ ‖K xPrev - y‖ := by
  have hm := hstep.is_min xPrev
  rw [genBregman_self, mul_zero, add_zero] at hm
  have hnn : 0 ≤ genBregman R pPrev xNext xPrev := genBregman_nonneg hstep.subdiff_prev xNext
  have hsq : ‖K xNext - y‖ ^ 2 ≤ ‖K xPrev - y‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Exact Bregman descent identity/inequality** (Osher et al. 2005):
for any reference point `xDag`,
`α (D_R^{p_{k+1}}(x†, x_{k+1}) - D_R^{p_k}(x†, x_k) + D_R^{p_k}(x_{k+1}, x_k))
  = ⟪y - K x_{k+1}, K x_{k+1} - K x†⟫_ℝ`,
yielding strict descent whenever `‖K x† - y‖ ≤ ‖K x_{k+1} - y‖`. -/
@[main_result, folklore]
theorem bregmanIter_bregman_descent {K : X →L[ℝ] Y} {R : X → ℝ} {α : ℝ} (_hα : 0 < α)
    {y : Y} {xPrev xNext xDag : X} {pPrev pNext : StrongDual ℝ X}
    (hstep : IsBregmanIterStep K R α y xPrev pPrev xNext pNext) :
    α * (genBregman R pNext xDag xNext + genBregman R pPrev xNext xPrev -
        genBregman R pPrev xDag xPrev) =
      (1 / 2) * ‖K xDag - y‖ ^ 2 - (1 / 2) * ‖K xNext - y‖ ^ 2 -
        (1 / 2) * ‖K xDag - K xNext‖ ^ 2 := by
  have h3 := genBregman_three_point R pNext pPrev xDag xNext xPrev
  have hupd := hstep.subgrad_update (xDag - xNext)
  have hdual : (pNext - pPrev) (xDag - xNext) = -((pPrev - pNext) (xDag - xNext)) := by
    simp only [sub_apply]; ring
  have hlin : α * (genBregman R pNext xDag xNext + genBregman R pPrev xNext xPrev -
      genBregman R pPrev xDag xPrev) = ⟪K xNext - y, K xDag - K xNext⟫_ℝ := by
    have hmul : α * (pPrev - pNext) (xDag - xNext) = -⟪y - K xNext, K (xDag - xNext)⟫_ℝ := by
      rw [← hupd, hdual]; ring
    rw [show genBregman R pNext xDag xNext + genBregman R pPrev xNext xPrev -
        genBregman R pPrev xDag xPrev = (pPrev - pNext) (xDag - xNext) by linarith [h3], hmul,
      map_sub, ← inner_neg_left, neg_sub]
  rw [hlin]
  have hpol : ‖K xDag - y‖ ^ 2 = ‖(K xDag - K xNext) + (K xNext - y)‖ ^ 2 := by
    congr 1; abel_nf
  rw [hpol, norm_add_sq_real, real_inner_comm (K xDag - K xNext) (K xNext - y)]
  ring

/-- **Strict Bregman descent under Morozov stopping rule**:
as long as `‖K xDag - y^δ‖ ≤ δ ≤ ‖K x_{k+1} - y^δ‖`,
`D_R^{p_{k+1}}(x†, x_{k+1}) ≤ D_R^{p_k}(x†, x_k)`. -/
theorem bregmanIter_discrepancy_stop_descent {K : X →L[ℝ] Y} {R : X → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 ≤ δ)
    {yδ : Y} {xPrev xNext xDag : X} {pPrev pNext : StrongDual ℝ X}
    (hstep : IsBregmanIterStep K R α yδ xPrev pPrev xNext pNext)
    (hnoise : ‖K xDag - yδ‖ ≤ δ) (hnotstop : δ ≤ ‖K xNext - yδ‖) :
    genBregman R pNext xDag xNext ≤ genBregman R pPrev xDag xPrev := by
  have hd := bregmanIter_bregman_descent hα (xDag := xDag) hstep
  have h1 : ‖K xDag - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have h2 : δ ^ 2 ≤ ‖K xNext - yδ‖ ^ 2 := pow_le_pow_left₀ hδ hnotstop 2
  have hnn : 0 ≤ genBregman R pPrev xNext xPrev := genBregman_nonneg hstep.subdiff_prev xNext
  nlinarith [sq_nonneg ‖K xDag - K xNext‖]

/-- **Telescoping residual sum for exact-data Bregman iteration** (`K x† = y`):
`∑_{k < N} ‖K x_{k+1} - y‖² ≤ 2 α D_R^{p_0}(x†, x_0)`. -/
theorem bregmanIter_telescope_residual_sum {K : X →L[ℝ] Y} {R : X → ℝ} {α : ℝ} (hα : 0 < α)
    {xDag : X} {x : ℕ → X} {p : ℕ → StrongDual ℝ X}
    (hsteps : ∀ k, IsBregmanIterStep K R α (K xDag) (x k) (p k) (x (k + 1)) (p (k + 1)))
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖K (x (k + 1)) - K xDag‖ ^ 2 ≤
      2 * α * genBregman R (p 0) xDag (x 0) := by
  have hstep_le : ∀ k, ‖K (x (k + 1)) - K xDag‖ ^ 2 ≤
      2 * α * (genBregman R (p k) xDag (x k) - genBregman R (p (k + 1)) xDag (x (k + 1))) :=
    fun k ↦ by
      have hd := bregmanIter_bregman_descent hα (xDag := xDag) (hsteps k)
      have hnn := genBregman_nonneg (hsteps k).subdiff_prev (x (k + 1))
      have hrev : ‖K xDag - K (x (k + 1))‖ = ‖K (x (k + 1)) - K xDag‖ := norm_sub_rev _ _
      rw [sub_self, norm_zero, hrev] at hd
      nlinarith
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m,
      (genBregman R (p k) xDag (x k) - genBregman R (p (k + 1)) xDag (x (k + 1))) =
      genBregman R (p 0) xDag (x 0) - genBregman R (p m) xDag (x m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ k ∈ Finset.range N, ‖K (x (k + 1)) - K xDag‖ ^ 2
      ≤ ∑ k ∈ Finset.range N,
          2 * α * (genBregman R (p k) xDag (x k) - genBregman R (p (k + 1)) xDag (x (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep_le k
    _ = 2 * α * (genBregman R (p 0) xDag (x 0) - genBregman R (p N) xDag (x N)) := by
        rw [← Finset.mul_sum, htele N]
    _ ≤ 2 * α * genBregman R (p 0) xDag (x 0) := by
        have hnn : 0 ≤ genBregman R (p N) xDag (x N) := by
          cases N with
          | zero => exact genBregman_nonneg (hsteps 0).subdiff_prev xDag
          | succ m => exact genBregman_nonneg (hsteps m).subdiff_next xDag
        nlinarith

end BregmanIteration

section L1SparsityIllustration

/-- Finite-dimensional `ℓ¹` sparsity regularizer `R(x) = ∑ i, |x i|` on `Fin n → ℝ`. -/
def l1Reg {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Coordinate dual pairing functional `x ↦ ∑ i, p i * x i` on `Fin n → ℝ`. -/
def l1Dual {n : ℕ} (p : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ i : Fin n, p i * x i
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }

/-- Exact subdifferential characterization of `‖·‖₁`:
`p ∈ ∂‖·‖₁(y)` iff `∀ i, |p i| ≤ 1 ∧ p i * y i = |y i|`. -/
theorem inSubdiff_l1_iff {n : ℕ} (y p : Fin n → ℝ) :
    InSubdiff l1Reg y (l1Dual p) ↔ ∀ i : Fin n, |p i| ≤ 1 ∧ p i * y i = |y i| := by
  constructor
  · intro hp i
    have htest : ∀ t : ℝ, |y i| + p i * (t - y i) ≤ |t| := fun t ↦ by
      have h := hp (Function.update y i t)
      simp only [l1Reg, l1Dual, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.sub_apply] at h
      have hdiff : ∑ j : Fin n, p j * (Function.update y i t j - y j) = p i * (t - y i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsum : ∑ j : Fin n, |Function.update y i t j| - ∑ j : Fin n, |y j| = |t| - |y i| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    have h0 := htest 0
    have hpi_le : |p i| ≤ 1 := by
      have hpos := htest (y i + 1)
      have hneg := htest (y i - 1)
      have ha1 : |y i + 1| ≤ |y i| + 1 := by simpa using abs_add_le (y i) 1
      have ha2 : |y i - 1| ≤ |y i| + 1 := by
        rw [show y i - 1 = y i + (-1) by ring]; simpa using abs_add_le (y i) (-1)
      rw [abs_le]; constructor <;> linarith
    have hpy_ge : |y i| ≤ p i * y i := by simpa using h0
    have hpy_le : p i * y i ≤ |y i| := by
      calc p i * y i ≤ |p i * y i| := le_abs_self _
        _ = |p i| * |y i| := abs_mul _ _
        _ ≤ 1 * |y i| := by gcongr
        _ = |y i| := one_mul _
    exact ⟨hpi_le, le_antisymm hpy_le hpy_ge⟩
  · intro hall z
    simp only [l1Reg, l1Dual, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Pi.sub_apply]
    have hterm : ∀ i : Fin n, |y i| + p i * (z i - y i) ≤ |z i| := fun i ↦ by
      obtain ⟨hbd, heq⟩ := hall i
      have h1 : p i * z i ≤ |z i| := by
        calc p i * z i ≤ |p i * z i| := le_abs_self _
          _ = |p i| * |z i| := abs_mul _ _
          _ ≤ 1 * |z i| := by gcongr
          _ = |z i| := one_mul _
      linarith
    calc ∑ i : Fin n, |y i| + ∑ i : Fin n, p i * (z i - y i)
        = ∑ i : Fin n, (|y i| + p i * (z i - y i)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ i : Fin n, |z i| := Finset.sum_le_sum fun i _ ↦ hterm i

/-- Exact `ℓ¹` generalized Bregman formula: `D_1^p(x, y) = ∑ i, (|x i| - p i * x i)`. -/
lemma genBregman_l1_eq {n : ℕ} {x y p : Fin n → ℝ}
    (hp : ∀ i : Fin n, |p i| ≤ 1 ∧ p i * y i = |y i|) :
    genBregman l1Reg (l1Dual p) x y = ∑ i : Fin n, (|x i| - p i * x i) := by
  simp only [genBregman, l1Reg, l1Dual, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq := (hp i).2
  linarith

/-- **Off-support `ℓ¹` recovery rate** under a strict dual certificate `|p i| ≤ 1 - γ` (`γ > 0`)
on the complement of `supp(x†)`: `γ * ∑_{i ∉ S} |x i| ≤ D_1^p(x, x†)`. -/
theorem l1_off_support_le_bregman {n : ℕ} {x xDag p : Fin n → ℝ} {S : Finset (Fin n)} {γ : ℝ}
    (hp : ∀ i : Fin n, |p i| ≤ 1 ∧ p i * xDag i = |xDag i|)
    (hcert : ∀ i ∉ S, |p i| ≤ 1 - γ) :
    γ * ∑ i ∈ Sᶜ, |x i| ≤ genBregman l1Reg (l1Dual p) x xDag := by
  rw [genBregman_l1_eq hp, Finset.mul_sum]
  have hnn : ∀ i : Fin n, 0 ≤ |x i| - p i * x i := fun i ↦ by
    have h1 : p i * x i ≤ |x i| := by
      calc p i * x i ≤ |p i * x i| := le_abs_self _
        _ = |p i| * |x i| := abs_mul _ _
        _ ≤ 1 * |x i| := by gcongr; exact (hp i).1
        _ = |x i| := one_mul _
    linarith
  have hsub : ∑ i ∈ Sᶜ, γ * |x i| ≤ ∑ i ∈ Sᶜ, (|x i| - p i * x i) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hc : |p i| ≤ 1 - γ := hcert i (Finset.mem_compl.mp hi)
      have h1 : p i * x i ≤ (1 - γ) * |x i| := by
        calc p i * x i ≤ |p i * x i| := le_abs_self _
          _ = |p i| * |x i| := abs_mul _ _
          _ ≤ (1 - γ) * |x i| := by gcongr
      linarith
  exact hsub.trans (Finset.sum_le_univ_sum_of_nonneg hnn)

end L1SparsityIllustration

end OptimizationDynamics.InverseProblems.Bregman
