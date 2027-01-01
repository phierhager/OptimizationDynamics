/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import OptimizationDynamics.Meta.Provenance

/-!
# Tikhonov Regularization, Hölder Source Conditions, and Morozov Discrepancy Principle

This module formalizes linear ill-posed inverse problems `K x = y^δ` for bounded linear operators
`K : X →L[ℝ] Y` between arbitrary complete real Hilbert spaces `X` and `Y` (without any
finite-dimensionality or compactness assumption):

- **Tikhonov functional & Lax–Milgram solution operator** (`tikhonovFunctional`, `tikhonovForm`,
  `tikhonovSol`): existence, uniqueness, normal equation
  `K^* K x_α^δ + α x_α^δ = K^* y^δ`, and strict global optimality characterization.
- **Sharp stability & noise propagation** (`tikhonovSol_stability`):
  `‖x_α^{δ₁} - x_α^{δ₂}‖ ≤ ‖y₁ - y₂‖ / (2 √α)`.
- **Exact-data convergence** (`tikhonov_exact_data_convergence`):
  strong convergence `x_α → x†` to the minimum-norm solution as `α → 0⁺`, and
  `‖K x_α - y‖ ≤ √α ‖x†‖`.
- **Noisy-data convergence & Hölder source conditions**:
  - `tikhonov_source_cond_half_rate` and `tikhonov_holder_rate_sqrt_delta`:
    under `x† = K^* w` (`ν = 1/2`), `‖x_α^δ - x†‖ ≤ δ / (2 √α) + (√α / 2) ‖w‖`, giving
    `O(√δ)` for `α = c δ`.
  - `tikhonov_source_cond_one_rate` and `tikhonov_holder_rate_delta_two_thirds`:
    under `x† = K^* K v` (`ν = 1`), `‖x_α^δ - x†‖ ≤ δ / (2 √α) + α ‖v‖`, giving
    `O(δ^{2/3})` for `α = c δ^{2/3}`.
- **Morozov discrepancy principle** (`morozov_existsUnique_param`,
  `morozov_convergence_rate_sqrt_delta`):
  for `τ > 1`, `δ > 0`, `‖y^δ - K x†‖ ≤ δ`, and `τ δ < ‖y^δ‖`, existence and uniqueness of
  `α* > 0` with `‖K x_{α*}^δ - y^δ‖ = τ δ`, and the optimal `O(√δ)` convergence rate under
  `x† = K^* w`.

Standard references include [bauschke2017] and [brezis2011] for Hilbert-space variational theory,
as well as classical regularization texts (Tikhonov & Arsenin, Morozov, Engl–Hanke–Neubauer).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace
open scoped InnerProductSpace

namespace OptimizationDynamics.InverseProblems

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

section CoreDefinitions

/-- The Tikhonov variational functional `J_{α, y}(x) = ‖K x - y‖² + α ‖x‖²`. -/
def tikhonovFunctional (K : X →L[ℝ] Y) (α : ℝ) (y : Y) (x : X) : ℝ :=
  ‖K x - y‖ ^ 2 + α * ‖x‖ ^ 2

/-- The symmetric continuous bilinear form `b_α(x, z) = ⟪K x, K z⟫ + α ⟪x, z⟫` associated with
the Tikhonov normal equation `(K^* K + α I) x = K^* y`. -/
def tikhonovForm (K : X →L[ℝ] Y) (α : ℝ) : X →L[ℝ] X →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun z ↦ ⟪K x, K z⟫_ℝ + α * ⟪x, z⟫_ℝ
          map_add' := fun z₁ z₂ ↦ by
            simp only [map_add, inner_add_right, mul_add]
            ring
          map_smul' := fun r z ↦ by
            simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          inner_add_left, mul_add]
        ring
      map_smul' := fun r x ↦ by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        ring }
    (‖K‖ ^ 2 + |α|)
    fun x z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : |⟪K x, K z⟫_ℝ| ≤ ‖K‖ ^ 2 * ‖x‖ * ‖z‖ := by
        calc |⟪K x, K z⟫_ℝ|
            ≤ ‖K x‖ * ‖K z‖ := abs_real_inner_le_norm (K x) (K z)
          _ ≤ (‖K‖ * ‖x‖) * (‖K‖ * ‖z‖) :=
              mul_le_mul (K.le_opNorm x) (K.le_opNorm z) (norm_nonneg _) (by positivity)
          _ = ‖K‖ ^ 2 * ‖x‖ * ‖z‖ := by ring
      have h2 : |α * ⟪x, z⟫_ℝ| ≤ |α| * ‖x‖ * ‖z‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x z) (abs_nonneg α)
      calc |⟪K x, K z⟫_ℝ + α * ⟪x, z⟫_ℝ|
          ≤ |⟪K x, K z⟫_ℝ| + |α * ⟪x, z⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖K‖ ^ 2 * ‖x‖ * ‖z‖ + |α| * ‖x‖ * ‖z‖ := add_le_add h1 h2
        _ = (‖K‖ ^ 2 + |α|) * ‖x‖ * ‖z‖ := by ring

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp]
lemma tikhonovForm_apply (K : X →L[ℝ] Y) (α : ℝ) (x z : X) :
    tikhonovForm K α x z = ⟪K x, K z⟫_ℝ + α * ⟪x, z⟫_ℝ := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
lemma tikhonovForm_symm (K : X →L[ℝ] Y) (α : ℝ) (x z : X) :
    tikhonovForm K α x z = tikhonovForm K α z x := by
  simp only [tikhonovForm_apply, real_inner_comm]

omit [CompleteSpace X] [CompleteSpace Y] in
lemma tikhonovForm_self (K : X →L[ℝ] Y) (α : ℝ) (x : X) :
    tikhonovForm K α x x = ‖K x‖ ^ 2 + α * ‖x‖ ^ 2 := by
  simp only [tikhonovForm_apply, real_inner_self_eq_norm_sq]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- For every `α > 0`, the Tikhonov bilinear form `b_α` is `α`-coercive. -/
lemma tikhonovForm_isCoercive (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) :
    IsCoercive (tikhonovForm K α) :=
  ⟨α, hα, fun x ↦ by
    rw [tikhonovForm_self, mul_assoc, ← sq]
    linarith [sq_nonneg ‖K x‖]⟩

/-- The unique Tikhonov regularized solution `x_α = (K^* K + α I)^{-1} K^* y` constructed via
Lax–Milgram on the symmetric coercive bilinear form `tikhonovForm K α`. -/
def tikhonovSol (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y : Y) : X :=
  (tikhonovForm_isCoercive K hα).continuousLinearEquivOfBilin.symm (K.adjoint y)

/-- The exact variational normal equation `⟪K x_α - y, K z⟫ + α ⟪x_α, z⟫ = 0` for all `z : X`. -/
theorem tikhonovSol_variational_eq (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y : Y) (z : X) :
    ⟪K (tikhonovSol K hα y) - y, K z⟫_ℝ + α * ⟪tikhonovSol K hα y, z⟫_ℝ = 0 := by
  have h := (tikhonovForm_isCoercive K hα).continuousLinearEquivOfBilin_apply
    (tikhonovSol K hα y) z
  have heq : (tikhonovForm_isCoercive K hα).continuousLinearEquivOfBilin (tikhonovSol K hα y) =
      K.adjoint y :=
    (tikhonovForm_isCoercive K hα).continuousLinearEquivOfBilin.apply_symm_apply (K.adjoint y)
  rw [heq, tikhonovForm_apply, ContinuousLinearMap.adjoint_inner_left] at h
  rw [inner_sub_left]
  linarith

/-- The Tikhonov normal equation `K^* (K x_α) + α x_α = K^* y`.
Adapted from [bauschke2017]; differs from the cited statement in formalization scope. -/
@[main_result, cite bauschke2017 "Section 27, Tikhonov normal equation" (relation := adapted)]
theorem tikhonovSol_normal_eq (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y : Y) :
    K.adjoint (K (tikhonovSol K hα y)) + α • tikhonovSol K hα y = K.adjoint y := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  have hv := tikhonovSol_variational_eq K hα y z
  rw [inner_sub_left] at hv
  linarith

/-- Exact quadratic expansion of the Tikhonov objective around `tikhonovSol K hα y`. -/
theorem tikhonovFunctional_eq_add_sq (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y : Y) (x : X) :
    tikhonovFunctional K α y x =
      tikhonovFunctional K α y (tikhonovSol K hα y) +
        ‖K (x - tikhonovSol K hα y)‖ ^ 2 + α * ‖x - tikhonovSol K hα y‖ ^ 2 := by
  set xα := tikhonovSol K hα y
  set e := x - xα
  have hx : x = xα + e := (add_sub_cancel xα x).symm
  have h1 : ‖K x - y‖ ^ 2 = ‖K xα - y‖ ^ 2 + 2 * ⟪K xα - y, K e⟫_ℝ + ‖K e‖ ^ 2 := by
    rw [hx, map_add, show K xα + K e - y = (K xα - y) + K e by abel, norm_add_sq_real]
  have h2 : ‖x‖ ^ 2 = ‖xα‖ ^ 2 + 2 * ⟪xα, e⟫_ℝ + ‖e‖ ^ 2 := by
    rw [hx, norm_add_sq_real]
  have hv := tikhonovSol_variational_eq K hα y e
  simp only [tikhonovFunctional, h1, h2]
  linarith

/-- Uniqueness and global optimality characterization of the Tikhonov minimizer.
Adapted from [bauschke2017]; differs from the cited statement in formalization scope. -/
@[main_result, cite bauschke2017 "Section 27, unique minimizer of Tikhonov functional"
  (relation := adapted)]
theorem tikhonovSol_isMin_unique (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y : Y) (x : X) :
    x = tikhonovSol K hα y ↔
      ∀ z : X, tikhonovFunctional K α y x ≤ tikhonovFunctional K α y z := by
  constructor
  · rintro rfl z
    rw [tikhonovFunctional_eq_add_sq K hα y z]
    linarith [sq_nonneg ‖K (z - tikhonovSol K hα y)‖,
      mul_nonneg hα.le (sq_nonneg ‖z - tikhonovSol K hα y‖)]
  · intro hmin
    have hle := hmin (tikhonovSol K hα y)
    rw [tikhonovFunctional_eq_add_sq K hα y x] at hle
    have h0 : ‖x - tikhonovSol K hα y‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖K (x - tikhonovSol K hα y)‖,
        sq_nonneg ‖x - tikhonovSol K hα y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- Linearity of `tikhonovSol K hα` in the data vector `y`. -/
lemma tikhonovSol_sub (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y₁ y₂ : Y) :
    tikhonovSol K hα (y₁ - y₂) = tikhonovSol K hα y₁ - tikhonovSol K hα y₂ := by
  simp only [tikhonovSol, map_sub]

/-- A minimum-norm exact solution `x†` of `K x = y`. -/
def IsMinNormSolution (K : X →L[ℝ] Y) (y : Y) (xDag : X) : Prop :=
  K xDag = y ∧ ∀ x : X, K x = y → ‖xDag‖ ≤ ‖x‖

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Minimum-norm characterization: `x†` is the minimum-norm solution of `K x = y` iff `K x† = y`
and `x†` is orthogonal to `ker K`. -/
lemma isMinNormSolution_iff_orth_ker (K : X →L[ℝ] Y) (y : Y) (xDag : X) :
    IsMinNormSolution K y xDag ↔ K xDag = y ∧ ∀ z : X, K z = 0 → ⟪xDag, z⟫_ℝ = 0 := by
  constructor
  · rintro ⟨hK, hmin⟩
    refine ⟨hK, fun z hz ↦ ?_⟩
    by_contra hne
    let t : ℝ := -⟪xDag, z⟫_ℝ / ‖z‖ ^ 2
    have hz_pos : 0 < ‖z‖ ^ 2 := by
      by_contra h0
      have hz0 : z = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (not_lt.mp h0) (sq_nonneg _)))
      exact hne (by simp [hz0])
    have hK' : K (xDag + t • z) = y := by rw [map_add, map_smul, hK, hz, smul_zero, add_zero]
    have hle : ‖xDag‖ ^ 2 ≤ ‖xDag + t • z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ hK') 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hle
    have hval : 2 * (t * ⟪xDag, z⟫_ℝ) + t ^ 2 * ‖z‖ ^ 2 = -(⟪xDag, z⟫_ℝ ^ 2 / ‖z‖ ^ 2) := by
      dsimp only [t]; field_simp [hz_pos.ne']; ring
    have hneg : 0 < ⟪xDag, z⟫_ℝ ^ 2 / ‖z‖ ^ 2 := div_pos (sq_pos_of_ne_zero hne) hz_pos
    linarith
  · rintro ⟨hK, horth⟩
    refine ⟨hK, fun x hx ↦ ?_⟩
    have hz : K (x - xDag) = 0 := by rw [map_sub, hx, hK, sub_self]
    have hsq : ‖xDag‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      calc ‖xDag‖ ^ 2
          ≤ ‖xDag‖ ^ 2 + ‖x - xDag‖ ^ 2 := by linarith [sq_nonneg ‖x - xDag‖]
        _ = ‖xDag‖ ^ 2 + 2 * ⟪xDag, x - xDag⟫_ℝ + ‖x - xDag‖ ^ 2 := by
            rw [horth _ hz]; ring
        _ = ‖xDag + (x - xDag)‖ ^ 2 := (norm_add_sq_real _ _).symm
        _ = ‖x‖ ^ 2 := by simp
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The discrepancy residual `d(α) = ‖K x_α - y‖`. -/
def discrepancy (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y : Y) : ℝ :=
  ‖K (tikhonovSol K hα y) - y‖

end CoreDefinitions

section StabilityAndConvergence

/-- Elementary completing-the-square inequality: if `a² + α b² ≤ a c` with `α > 0`, then
`b ≤ c / (2 √α)`. -/
private lemma le_div_two_sqrt_of_sq_add_le_mul {a b c α : ℝ} (hα : 0 < α)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 + α * b ^ 2 ≤ a * c) :
    b ≤ c / (2 * Real.sqrt α) := by
  have hsq : α * b ^ 2 ≤ (c / 2) ^ 2 := by
    have : 0 ≤ (a - c / 2) ^ 2 := sq_nonneg _
    linarith
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsq' : (Real.sqrt α * b) ^ 2 ≤ (c / 2) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hα.le]
  have hmul : Real.sqrt α * b ≤ c / 2 :=
    (sq_le_sq₀ (mul_nonneg hsα.le hb) (by linarith)).mp hsq'
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Sharp stability bound for Tikhonov regularization**:
`‖x_α(y₁) - x_α(y₂)‖ ≤ ‖y₁ - y₂‖ / (2 √α)` in arbitrary complete real Hilbert spaces
([bauschke2017], [brezis2011]). Adapted; differs from [bauschke2017] in formalization scope. -/
@[main_result, cite bauschke2017 "Section 27, stability of Tikhonov regularization"
  (relation := adapted)]
theorem tikhonovSol_stability (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α) (y₁ y₂ : Y) :
    ‖tikhonovSol K hα y₁ - tikhonovSol K hα y₂‖ ≤ ‖y₁ - y₂‖ / (2 * Real.sqrt α) := by
  set e := tikhonovSol K hα y₁ - tikhonovSol K hα y₂
  have h1 := tikhonovSol_variational_eq K hα y₁ e
  have h2 := tikhonovSol_variational_eq K hα y₂ e
  have hsub : ‖K e‖ ^ 2 + α * ‖e‖ ^ 2 = ⟪K e, y₁ - y₂⟫_ℝ := by
    have he_inner : ⟪e, e⟫_ℝ =
        ⟪tikhonovSol K hα y₁, e⟫_ℝ - ⟪tikhonovSol K hα y₂, e⟫_ℝ := by
      simp only [e, inner_sub_left]
    have hdiff : ⟪K e - (y₁ - y₂), K e⟫_ℝ + α * ⟪e, e⟫_ℝ = 0 := by
      have hKeq : K e - (y₁ - y₂) =
          (K (tikhonovSol K hα y₁) - y₁) - (K (tikhonovSol K hα y₂) - y₂) := by
        simp only [e, map_sub]; abel
      rw [hKeq, inner_sub_left, he_inner]
      linarith
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (K e) (y₁ - y₂)] at hdiff
    linarith
  have hcs : ‖K e‖ ^ 2 + α * ‖e‖ ^ 2 ≤ ‖K e‖ * ‖y₁ - y₂‖ :=
    hsub.le.trans (real_inner_le_norm (K e) (y₁ - y₂))
  exact le_div_two_sqrt_of_sq_add_le_mul hα (norm_nonneg e) (norm_nonneg (y₁ - y₂)) hcs

/-- Energy bound for exact data `K xDag = y`: `‖K x_α - y‖² + α ‖x_α‖² ≤ α ‖xDag‖²`. -/
lemma tikhonovSol_exact_energy_le (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {y : Y} {xDag : X} (hK : K xDag = y) :
    ‖K (tikhonovSol K hα y) - y‖ ^ 2 + α * ‖tikhonovSol K hα y‖ ^ 2 ≤ α * ‖xDag‖ ^ 2 := by
  have hmin := (tikhonovSol_isMin_unique K hα y (tikhonovSol K hα y)).mp rfl xDag
  simpa only [tikhonovFunctional, hK, sub_self, norm_zero, sq, mul_zero, zero_add] using hmin

/-- Norm bound for exact data: `‖x_α‖ ≤ ‖xDag‖`. -/
lemma tikhonovSol_norm_le_exact (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {y : Y} {xDag : X} (hK : K xDag = y) :
    ‖tikhonovSol K hα y‖ ≤ ‖xDag‖ := by
  have h := tikhonovSol_exact_energy_le K hα hK
  have hsq : ‖tikhonovSol K hα y‖ ^ 2 ≤ ‖xDag‖ ^ 2 := by
    nlinarith [sq_nonneg ‖K (tikhonovSol K hα y) - y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Residual bound for exact data: `‖K x_α - y‖ ≤ √α ‖xDag‖`. -/
theorem tikhonovSol_residual_le_exact (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {y : Y} {xDag : X} (hK : K xDag = y) :
    discrepancy K hα y ≤ Real.sqrt α * ‖xDag‖ := by
  have h := tikhonovSol_exact_energy_le K hα hK
  have hsq : discrepancy K hα y ^ 2 ≤ (Real.sqrt α * ‖xDag‖) ^ 2 := by
    rw [discrepancy, mul_pow, Real.sq_sqrt hα.le]
    nlinarith [sq_nonneg ‖tikhonovSol K hα y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

omit [CompleteSpace X] in
/-- For exact data `K xDag = y`, `‖x_α - xDag‖² ≤ 2 ⟪xDag, xDag - x_α⟫`. -/
private lemma norm_sub_sq_le_two_inner_of_norm_le {x xDag : X} (h : ‖x‖ ≤ ‖xDag‖) :
    ‖x - xDag‖ ^ 2 ≤ 2 * ⟪xDag, xDag - x⟫_ℝ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖xDag‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm xDag x]
  linarith

/-- **Strong convergence of Tikhonov regularization for exact data** as `α → 0⁺` to the
minimum-norm solution `x†` (arbitrary complete real Hilbert spaces; cf. [brezis2011]).
Adapted; differs from [brezis2011] in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 5, Tikhonov regularization convergence"
  (relation := adapted)]
theorem tikhonov_exact_data_convergence (K : X →L[ℝ] Y) {y : Y} {xDag : X}
    (hmin : IsMinNormSolution K y xDag) :
    Tendsto (fun α : ℝ ↦ if h : 0 < α then tikhonovSol K h y else 0) (𝓝[>] 0) (𝓝 xDag) := by
  -- Strong convergence `x_α → x†` from `‖x_α‖ ≤ ‖x†‖`, `K x_α → K x†`, and `x† ∈ (ker K)ᗮ`.
  have hker : ∀ z : X, K z = 0 → ⟪xDag, z⟫_ℝ = 0 :=
    ((isMinNormSolution_iff_orth_ker K y xDag).mp hmin).2
  -- Show `x† ∈ closure (range K^*)` using Riesz / orthogonal complement in Hilbert space.
  let S : Submodule ℝ X := (LinearMap.range K.adjoint.toLinearMap).topologicalClosure
  have hx_mem : xDag ∈ S := by
    have hcomp : xDag ∈ ((LinearMap.range K.adjoint.toLinearMap)ᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have hKz : K z = 0 := by
        refine ext_inner_left ℝ fun w ↦ ?_
        rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
        exact hz (K.adjoint w) ⟨w, rfl⟩
      exact real_inner_comm xDag z ▸ hker z hKz
    rwa [Submodule.orthogonal_orthogonal_eq_closure] at hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Approximate `x†` by `K^* w` in norm.
  have hdense : ∃ w : Y, ‖xDag - K.adjoint w‖ < ε ^ 2 / (8 * (‖xDag‖ + 1)) := by
    have hpos : 0 < ε ^ 2 / (8 * (‖xDag‖ + 1)) := by positivity
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx_mem
    obtain ⟨u, ⟨w, rfl⟩, hu⟩ := hx_mem (ε ^ 2 / (8 * (‖xDag‖ + 1))) hpos
    exact ⟨w, by simpa [dist_eq_norm] using hu⟩
  obtain ⟨w, hw⟩ := hdense
  have hbound_α : ∀ᶠ α : ℝ in 𝓝[>] 0,
      α ∈ Ioo 0 (ε ^ 4 / (16 * ((‖w‖ + 1) * (‖xDag‖ + 1)) ^ 2)) := by
    refine Ioo_mem_nhdsGT ?_
    positivity
  filter_upwards [hbound_α] with α hα
  simp only [dite_eq_left hα.1, dist_eq_norm]
  set xα := tikhonovSol K hα.1 y
  have hnorm : ‖xα‖ ≤ ‖xDag‖ := tikhonovSol_norm_le_exact K hα.1 hmin.1
  have hres : ‖K xα - y‖ ≤ Real.sqrt α * ‖xDag‖ := tikhonovSol_residual_le_exact K hα.1 hmin.1
  have hsq : ‖xα - xDag‖ ^ 2 < ε ^ 2 := by
    have hsplit_inner : ⟪xDag, xDag - xα⟫_ℝ =
        ⟪xDag - K.adjoint w, xDag - xα⟫_ℝ + ⟪w, y - K xα⟫_ℝ := by
      have h1 : ⟪xDag, xDag - xα⟫_ℝ =
          ⟪xDag - K.adjoint w, xDag - xα⟫_ℝ + ⟪K.adjoint w, xDag - xα⟫_ℝ := by
        rw [← inner_add_left, sub_add_cancel]
      rw [h1, ContinuousLinearMap.adjoint_inner_left, map_sub, hmin.1]
    calc ‖xα - xDag‖ ^ 2
        ≤ 2 * ⟪xDag, xDag - xα⟫_ℝ := norm_sub_sq_le_two_inner_of_norm_le hnorm
      _ = 2 * ⟪xDag - K.adjoint w, xDag - xα⟫_ℝ + 2 * ⟪w, y - K xα⟫_ℝ := by
          rw [hsplit_inner]; ring
      _ ≤ 2 * (‖xDag - K.adjoint w‖ * ‖xDag - xα‖) + 2 * (‖w‖ * ‖y - K xα‖) := by
          gcongr
          · exact real_inner_le_norm _ _
          · exact real_inner_le_norm _ _
      _ ≤ 2 * (‖xDag - K.adjoint w‖ * (2 * ‖xDag‖)) + 2 * (‖w‖ * (Real.sqrt α * ‖xDag‖)) := by
          have htri : ‖xDag - xα‖ ≤ 2 * ‖xDag‖ := by
            calc ‖xDag - xα‖ ≤ ‖xDag‖ + ‖xα‖ := norm_sub_le _ _
              _ ≤ ‖xDag‖ + ‖xDag‖ := by linarith
              _ = 2 * ‖xDag‖ := by ring
          have hcomm : ‖y - K xα‖ = ‖K xα - y‖ := norm_sub_rev y (K xα)
          gcongr
          rw [hcomm]; exact hres
      _ < ε ^ 2 / 2 + ε ^ 2 / 2 := by
          have ht1 : 4 * ‖xDag - K.adjoint w‖ * ‖xDag‖ < ε ^ 2 / 2 := by
            have h1 : ‖xDag - K.adjoint w‖ * (‖xDag‖ + 1) < ε ^ 2 / 8 := by
              have hpos : 0 < 8 * (‖xDag‖ + 1) := by positivity
              have := (lt_div_iff₀ hpos).mp hw
              linarith
            nlinarith [norm_nonneg (xDag - K.adjoint w), norm_nonneg xDag]
          have ht2 : 2 * ‖w‖ * (Real.sqrt α * ‖xDag‖) < ε ^ 2 / 2 := by
            have hsα : Real.sqrt α < ε ^ 2 / (4 * ((‖w‖ + 1) * (‖xDag‖ + 1))) := by
              rw [Real.sqrt_lt' (by positivity)]
              refine hα.2.trans_eq ?_
              rw [div_pow, mul_pow]
              ring
            have hle : ‖w‖ * ‖xDag‖ < (‖w‖ + 1) * (‖xDag‖ + 1) := by
              nlinarith [norm_nonneg w, norm_nonneg xDag]
            have hmul : Real.sqrt α * ((‖w‖ + 1) * (‖xDag‖ + 1)) < ε ^ 2 / 4 := by
              have hpos : 0 < 4 * ((‖w‖ + 1) * (‖xDag‖ + 1)) := by positivity
              have := (lt_div_iff₀ hpos).mp hsα
              linarith
            nlinarith [Real.sqrt_nonneg α]
          linarith
      _ = ε ^ 2 := by ring
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- **Tikhonov bias bound under the Hölder source condition `ν = 1/2`** (`x† = K^* w`):
`‖x_α(K x†) - x†‖ ≤ (√α / 2) ‖w‖`. -/
theorem tikhonov_bias_half_le (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {xDag : X} {w : Y} (hw : xDag = K.adjoint w) :
    ‖tikhonovSol K hα (K xDag) - xDag‖ ≤ Real.sqrt α * ‖w‖ / 2 := by
  set e := tikhonovSol K hα (K xDag) - xDag
  have hv := tikhonovSol_variational_eq K hα (K xDag) e
  have hsub : ‖K e‖ ^ 2 + α * ‖e‖ ^ 2 = α * ⟪K e, -w⟫_ℝ := by
    have h1 : ⟪K (tikhonovSol K hα (K xDag)) - K xDag, K e⟫_ℝ = ‖K e‖ ^ 2 := by
      rw [← map_sub, real_inner_self_eq_norm_sq]
    have h2 : ⟪tikhonovSol K hα (K xDag), e⟫_ℝ = ‖e‖ ^ 2 + ⟪xDag, e⟫_ℝ := by
      rw [show tikhonovSol K hα (K xDag) = e + xDag by simp [e], inner_add_left,
        real_inner_self_eq_norm_sq]
    have h3 : ⟪xDag, e⟫_ℝ = ⟪K e, w⟫_ℝ := by
      rw [hw, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [h1, h2, h3] at hv
    rw [inner_neg_right]
    linarith
  have hcs : ‖K e‖ ^ 2 + α * ‖e‖ ^ 2 ≤ ‖K e‖ * (α * ‖w‖) := by
    calc ‖K e‖ ^ 2 + α * ‖e‖ ^ 2
        = α * ⟪K e, -w⟫_ℝ := hsub
      _ ≤ α * (‖K e‖ * ‖-w‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hα.le
      _ = ‖K e‖ * (α * ‖w‖) := by rw [norm_neg]; ring
  have hb := le_div_two_sqrt_of_sq_add_le_mul hα (norm_nonneg e) (by positivity) hcs
  have hsimp : α * ‖w‖ / (2 * Real.sqrt α) = Real.sqrt α * ‖w‖ / 2 := by
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    field_simp [hsα]
    rw [hsq, mul_comm]
  exact hb.trans_eq hsimp

/-- **Total error bound under the Hölder source condition `ν = 1/2`** (`x† = K^* w`):
for noisy data `‖y^δ - K x†‖ ≤ δ`,
`‖x_α^δ - x†‖ ≤ δ / (2 √α) + √α ‖w‖ / 2`.
Adapted from [bauschke2017]; differs from the cited statement in formalization scope. -/
@[main_result, cite bauschke2017 "Section 27, Tikhonov convergence rate" (relation := adapted)]
theorem tikhonov_source_cond_half_rate (K : X →L[ℝ] Y) {α δ : ℝ} (hα : 0 < α)
    {xDag : X} {y yδ : Y} {w : Y}
    (hK : K xDag = y) (hw : xDag = K.adjoint w) (hnoise : ‖yδ - y‖ ≤ δ) :
    ‖tikhonovSol K hα yδ - xDag‖ ≤ δ / (2 * Real.sqrt α) + Real.sqrt α * ‖w‖ / 2 := by
  calc ‖tikhonovSol K hα yδ - xDag‖
      = ‖(tikhonovSol K hα yδ - tikhonovSol K hα y) + (tikhonovSol K hα y - xDag)‖ := by
        abel_nf
    _ ≤ ‖tikhonovSol K hα yδ - tikhonovSol K hα y‖ + ‖tikhonovSol K hα y - xDag‖ :=
        norm_add_le _ _
    _ ≤ ‖yδ - y‖ / (2 * Real.sqrt α) + Real.sqrt α * ‖w‖ / 2 := by
        refine add_le_add (tikhonovSol_stability K hα yδ y) ?_
        rw [← hK]
        exact tikhonov_bias_half_le K hα hw
    _ ≤ δ / (2 * Real.sqrt α) + Real.sqrt α * ‖w‖ / 2 := by
        gcongr

/-- **Exact `O(√δ)` Hölder convergence rate** with a priori parameter choice `α = c δ` (`c > 0`)
under `x† = K^* w`. -/
@[main_result, folklore]
theorem tikhonov_holder_rate_sqrt_delta (K : X →L[ℝ] Y) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {xDag : X} {y yδ : Y} {w : Y}
    (hK : K xDag = y) (hw : xDag = K.adjoint w) (hnoise : ‖yδ - y‖ ≤ δ) :
    ‖tikhonovSol K (mul_pos hc hδ) yδ - xDag‖ ≤
      (1 / (2 * Real.sqrt c) + Real.sqrt c * ‖w‖ / 2) * Real.sqrt δ := by
  have h := tikhonov_source_cond_half_rate K (mul_pos hc hδ) hK hw hnoise
  refine h.trans_eq ?_
  rw [Real.sqrt_mul hc.le δ]
  have hsδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  field_simp [hsδ, hsc]
  nlinarith

/-- **Tikhonov bias bound under the source condition `ν = 1`** (`x† = K^* K v`):
`‖x_α(K x†) - x†‖ ≤ α ‖v‖`. -/
theorem tikhonov_bias_one_le (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {xDag v : X} (hv : xDag = K.adjoint (K v)) :
    ‖tikhonovSol K hα (K xDag) - xDag‖ ≤ α * ‖v‖ := by
  set e := tikhonovSol K hα (K xDag) - xDag
  have hvar := tikhonovSol_variational_eq K hα (K xDag) (e + α • v)
  have h1 : ⟪K (tikhonovSol K hα (K xDag)) - K xDag, K (e + α • v)⟫_ℝ =
      ⟪K e, K (e + α • v)⟫_ℝ := by
    rw [← map_sub]
  have h2 : ⟪tikhonovSol K hα (K xDag), e + α • v⟫_ℝ =
      ⟪e, e + α • v⟫_ℝ + ⟪K v, K (e + α • v)⟫_ℝ := by
    rw [show tikhonovSol K hα (K xDag) = e + xDag by simp [e], inner_add_left,
      hv, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2] at hvar
  have hsum : ‖K (e + α • v)‖ ^ 2 + α * ⟪e, e + α • v⟫_ℝ = 0 := by
    have : ⟪K e, K (e + α • v)⟫_ℝ + α * ⟪K v, K (e + α • v)⟫_ℝ = ‖K (e + α • v)‖ ^ 2 := by
      rw [← real_inner_smul_left, ← inner_add_left, ← map_smul, ← map_add,
        real_inner_self_eq_norm_sq]
    linarith
  have hinner : α * ‖e‖ ^ 2 ≤ α ^ 2 * ⟪e, -v⟫_ℝ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right] at hsum
    rw [inner_neg_right]
    nlinarith [sq_nonneg ‖K (e + α • v)‖]
  have hcs : α * ‖e‖ ^ 2 ≤ α ^ 2 * (‖e‖ * ‖v‖) := by
    calc α * ‖e‖ ^ 2 ≤ α ^ 2 * ⟪e, -v⟫_ℝ := hinner
      _ ≤ α ^ 2 * (‖e‖ * ‖-v‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg α)
      _ = α ^ 2 * (‖e‖ * ‖v‖) := by rw [norm_neg]
  by_cases he : e = 0
  · simp only [he, norm_zero]; positivity
  · have hpos : 0 < α * ‖e‖ := mul_pos hα (norm_pos_iff.mpr he)
    nlinarith

/-- **Total error bound under the source condition `ν = 1`** (`x† = K^* K v`):
for noisy data `‖y^δ - K x†‖ ≤ δ`,
`‖x_α^δ - x†‖ ≤ δ / (2 √α) + α ‖v‖`. -/
theorem tikhonov_source_cond_one_rate (K : X →L[ℝ] Y) {α δ : ℝ} (hα : 0 < α)
    {xDag v : X} {y yδ : Y}
    (hK : K xDag = y) (hv : xDag = K.adjoint (K v)) (hnoise : ‖yδ - y‖ ≤ δ) :
    ‖tikhonovSol K hα yδ - xDag‖ ≤ δ / (2 * Real.sqrt α) + α * ‖v‖ := by
  calc ‖tikhonovSol K hα yδ - xDag‖
      = ‖(tikhonovSol K hα yδ - tikhonovSol K hα y) + (tikhonovSol K hα y - xDag)‖ := by
        abel_nf
    _ ≤ ‖tikhonovSol K hα yδ - tikhonovSol K hα y‖ + ‖tikhonovSol K hα y - xDag‖ :=
        norm_add_le _ _
    _ ≤ ‖yδ - y‖ / (2 * Real.sqrt α) + α * ‖v‖ := by
        refine add_le_add (tikhonovSol_stability K hα yδ y) ?_
        rw [← hK]
        exact tikhonov_bias_one_le K hα hv
    _ ≤ δ / (2 * Real.sqrt α) + α * ‖v‖ := by gcongr

/-- **Exact `O(δ^{2/3})` saturation rate** with `α = c δ^{2/3}` (`c > 0`) under `x† = K^* K v`. -/
@[main_result, folklore]
theorem tikhonov_holder_rate_delta_two_thirds (K : X →L[ℝ] Y) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {xDag v : X} {y yδ : Y}
    (hK : K xDag = y) (hv : xDag = K.adjoint (K v)) (hnoise : ‖yδ - y‖ ≤ δ) :
    ‖tikhonovSol K (mul_pos hc (Real.rpow_pos_of_pos hδ (2 / 3 : ℝ))) yδ - xDag‖ ≤
      (1 / (2 * Real.sqrt c) + c * ‖v‖) * δ ^ (2 / 3 : ℝ) := by
  have h := tikhonov_source_cond_one_rate K
    (mul_pos hc (Real.rpow_pos_of_pos hδ (2 / 3 : ℝ))) hK hv hnoise
  refine h.trans_eq ?_
  have hs : Real.sqrt (c * δ ^ (2 / 3 : ℝ)) = Real.sqrt c * δ ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_mul hc.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
    norm_num
  rw [hs]
  have hr : δ = δ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hδ]; norm_num
  have hpos1 : δ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  calc δ / (2 * (Real.sqrt c * δ ^ (1 / 3 : ℝ))) + c * δ ^ (2 / 3 : ℝ) * ‖v‖
      = (δ ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)) / (2 * (Real.sqrt c * δ ^ (1 / 3 : ℝ))) +
          c * ‖v‖ * δ ^ (2 / 3 : ℝ) := by rw [← hr]; ring
    _ = (1 / (2 * Real.sqrt c) + c * ‖v‖) * δ ^ (2 / 3 : ℝ) := by
        field_simp [hpos1, hsc]

end StabilityAndConvergence

section MorozovDiscrepancyPrinciple

/-- Monotonicity of the discrepancy function `α ↦ ‖K x_α - y‖` on `(0, ∞)` — direct consequence
of the optimality of `x_α` for the Tikhonov functional. -/
theorem discrepancy_mono (K : X →L[ℝ] Y) (y : Y) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) :
    discrepancy K hα y ≤ discrepancy K hβ y := by
  have h1 := (tikhonovSol_isMin_unique K hα y (tikhonovSol K hα y)).mp rfl (tikhonovSol K hβ y)
  have h2 := (tikhonovSol_isMin_unique K hβ y (tikhonovSol K hβ y)).mp rfl (tikhonovSol K hα y)
  simp only [tikhonovFunctional] at h1 h2
  have hnorm : ‖tikhonovSol K hβ y‖ ^ 2 ≤ ‖tikhonovSol K hα y‖ ^ 2 := by
    by_cases heq : α = β
    · subst heq; exact le_rfl
    · have hlt : 0 < β - α := sub_pos.mpr (lt_of_le_of_ne hαβ heq)
      nlinarith
  have hsq : ‖K (tikhonovSol K hα y) - y‖ ^ 2 ≤ ‖K (tikhonovSol K hβ y) - y‖ ^ 2 := by
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lipschitz continuity of `α ↦ x_α(y)` on `(0, ∞)`:
`‖x_α - x_β‖ ≤ (|α - β| / α) * ‖x_β‖`. -/
lemma tikhonovSol_param_lip (K : X →L[ℝ] Y) (y : Y) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ‖tikhonovSol K hα y - tikhonovSol K hβ y‖ ≤ |β - α| / α * ‖tikhonovSol K hβ y‖ := by
  set xα := tikhonovSol K hα y
  set xβ := tikhonovSol K hβ y
  set e := xα - xβ
  have h1 := tikhonovSol_variational_eq K hα y e
  have h2 := tikhonovSol_variational_eq K hβ y e
  have hsub : ‖K e‖ ^ 2 + α * ‖e‖ ^ 2 = (β - α) * ⟪xβ, e⟫_ℝ := by
    have hKeq : K e = (K xα - y) - (K xβ - y) := by simp only [e, map_sub]; abel
    have hinner1 : ⟪K e, K e⟫_ℝ = ⟪K xα - y, K e⟫_ℝ - ⟪K xβ - y, K e⟫_ℝ := by
      rw [hKeq, inner_sub_left]
    have hinner2 : ⟪e, e⟫_ℝ = ⟪xα, e⟫_ℝ - ⟪xβ, e⟫_ℝ := by simp only [e, inner_sub_left]
    rw [← real_inner_self_eq_norm_sq (K e), ← real_inner_self_eq_norm_sq e, hinner1, hinner2]
    linarith
  have hbound : α * ‖e‖ ^ 2 ≤ |β - α| * (‖xβ‖ * ‖e‖) := by
    calc α * ‖e‖ ^ 2
        ≤ ‖K e‖ ^ 2 + α * ‖e‖ ^ 2 := by linarith [sq_nonneg ‖K e‖]
      _ = (β - α) * ⟪xβ, e⟫_ℝ := hsub
      _ ≤ |(β - α) * ⟪xβ, e⟫_ℝ| := le_abs_self _
      _ = |β - α| * |⟪xβ, e⟫_ℝ| := abs_mul _ _
      _ ≤ |β - α| * (‖xβ‖ * ‖e‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm xβ e) (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  by_cases he : e = 0
  · simp only [he, norm_zero, zero_mul]; positivity
  · have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
    nlinarith

/-- Continuity of the discrepancy function `α ↦ ‖K x_α - y‖` on `(0, ∞)`. -/
theorem continuousOn_discrepancy (K : X →L[ℝ] Y) (y : Y) :
    ContinuousOn (fun α : ℝ ↦ if h : 0 < α then discrepancy K h y else 0) (Ioi 0) := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀ := hα₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set x₀ := tikhonovSol K hα₀_pos y
  have hdenom : 0 < (‖K‖ + 1) * (‖x₀‖ + 1) := by positivity
  let δ := min (α₀ / 2) (ε * (α₀ / 2) / ((‖K‖ + 1) * (‖x₀‖ + 1)))
  refine ⟨δ, lt_min (half_pos hα₀_pos) (by positivity), fun α _ hdist ↦ ?_⟩
  have hd' : |α - α₀| < δ := by simpa [Real.dist_eq] using hdist
  have hα_pos : 0 < α := by
    have hd : |α - α₀| < α₀ / 2 := hd'.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp hd).1]
  have hα_lb : α₀ / 2 ≤ α := by
    have hd : |α - α₀| < α₀ / 2 := hd'.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp hd).1]
  simp only [dite_eq_left hα_pos, dite_eq_left hα₀_pos, Real.dist_eq, discrepancy]
  calc |‖K (tikhonovSol K hα_pos y) - y‖ - ‖K x₀ - y‖|
      ≤ ‖(K (tikhonovSol K hα_pos y) - y) - (K x₀ - y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖K (tikhonovSol K hα_pos y - x₀)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖K‖ * ‖tikhonovSol K hα_pos y - x₀‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (|α₀ - α| / α * ‖x₀‖) :=
        mul_le_mul_of_nonneg_left (tikhonovSol_param_lip K y hα_pos hα₀_pos) (norm_nonneg K)
    _ ≤ (‖K‖ + 1) * (|α - α₀| / (α₀ / 2) * (‖x₀‖ + 1)) := by
        rw [abs_sub_comm α₀ α]
        have h1 : ‖K‖ ≤ ‖K‖ + 1 := by linarith
        have h2 : ‖x₀‖ ≤ ‖x₀‖ + 1 := by linarith
        have h3 : |α - α₀| / α ≤ |α - α₀| / (α₀ / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hα₀_pos) hα_lb
        gcongr
    _ < ε := by
        have hd : |α - α₀| < ε * (α₀ / 2) / ((‖K‖ + 1) * (‖x₀‖ + 1)) :=
          hd'.trans_le (min_le_right _ _)
        have hα2 : 0 < α₀ / 2 := half_pos hα₀_pos
        rw [lt_div_iff₀ hdenom] at hd
        have heq : (‖K‖ + 1) * (|α - α₀| / (α₀ / 2) * (‖x₀‖ + 1)) =
            |α - α₀| * ((‖K‖ + 1) * (‖x₀‖ + 1)) / (α₀ / 2) := by ring
        rw [heq, div_lt_iff₀ hα2]
        exact hd

/-- Upper bound `discrepancy K hα y ≤ ‖y‖` and limit `lim_{α → ∞} discrepancy K hα y = ‖y‖`. -/
theorem discrepancy_tendsto_atTop (K : X →L[ℝ] Y) (y : Y) :
    Tendsto (fun α : ℝ ↦ if h : 0 < α then discrepancy K h y else 0) atTop (𝓝 ‖y‖) := by
  have hub : ∀ α (hα : 0 < α), discrepancy K hα y ≤ ‖y‖ := fun α hα ↦ by
    have hmin := (tikhonovSol_isMin_unique K hα y (tikhonovSol K hα y)).mp rfl 0
    simp only [tikhonovFunctional, map_zero, zero_sub, norm_neg, norm_zero, sq, mul_zero,
      add_zero] at hmin
    have hsq : discrepancy K hα y ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [discrepancy]; nlinarith [sq_nonneg ‖tikhonovSol K hα y‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnorm_le : ∀ α (hα : 0 < α), ‖tikhonovSol K hα y‖ ≤ ‖y‖ / Real.sqrt α := fun α hα ↦ by
    have hmin := (tikhonovSol_isMin_unique K hα y (tikhonovSol K hα y)).mp rfl 0
    simp only [tikhonovFunctional, map_zero, zero_sub, norm_neg, norm_zero, sq, mul_zero,
      add_zero] at hmin
    have hsq : α * ‖tikhonovSol K hα y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg ‖K (tikhonovSol K hα y) - y‖]
    have hsq' : (Real.sqrt α * ‖tikhonovSol K hα y‖) ^ 2 ≤ ‖y‖ ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hα.le]
    have h1 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq'
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hα)]; linarith
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hpos : 0 < ‖y‖ - a := sub_pos.mpr ha
    filter_upwards [Filter.eventually_gt_atTop (max 1 ((‖K‖ * ‖y‖ / (‖y‖ - a)) ^ 2))] with α hα
    have hα_pos : 0 < α := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hα.le)
    simp only [dite_eq_left hα_pos]
    have hgt : ‖K‖ * ‖y‖ / (‖y‖ - a) < Real.sqrt α := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖K‖ * ‖y‖ / (‖y‖ - a))]
      exact Real.sqrt_lt_sqrt (by positivity) ((le_max_right _ _).trans_lt hα)
    have hsmall : ‖K (tikhonovSol K hα_pos y)‖ < ‖y‖ - a := by
      calc ‖K (tikhonovSol K hα_pos y)‖
          ≤ ‖K‖ * ‖tikhonovSol K hα_pos y‖ := K.le_opNorm _
        _ ≤ ‖K‖ * (‖y‖ / Real.sqrt α) :=
            mul_le_mul_of_nonneg_left (hnorm_le α hα_pos) (norm_nonneg _)
        _ = ‖K‖ * ‖y‖ / Real.sqrt α := by ring
        _ < ‖y‖ - a := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr hα_pos)]
            have := (div_lt_iff₀ hpos).mp hgt
            linarith
    have htri : ‖y‖ ≤ ‖K (tikhonovSol K hα_pos y) - y‖ + ‖K (tikhonovSol K hα_pos y)‖ := by
      calc ‖y‖ = ‖K (tikhonovSol K hα_pos y) - (K (tikhonovSol K hα_pos y) - y)‖ := by abel_nf
        _ ≤ ‖K (tikhonovSol K hα_pos y)‖ + ‖K (tikhonovSol K hα_pos y) - y‖ := norm_sub_le _ _
        _ = ‖K (tikhonovSol K hα_pos y) - y‖ + ‖K (tikhonovSol K hα_pos y)‖ := add_comm _ _
    dsimp only [discrepancy]; linarith
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    simp only [dite_eq_left hα]
    exact (hub α hα).trans_lt hb

/-- **Strict monotonicity of the discrepancy function** whenever `K^* y ≠ 0`. -/
theorem discrepancy_strictMono (K : X →L[ℝ] Y) {y : Y} (hKy : K.adjoint y ≠ 0) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α < β) :
    discrepancy K hα y < discrepancy K hβ y := by
  have hle := discrepancy_mono K y hα hβ hαβ.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := (tikhonovSol_isMin_unique K hα y (tikhonovSol K hα y)).mp rfl (tikhonovSol K hβ y)
  have h2 := (tikhonovSol_isMin_unique K hβ y (tikhonovSol K hβ y)).mp rfl (tikhonovSol K hα y)
  simp only [tikhonovFunctional] at h1 h2
  have hdeq : ‖K (tikhonovSol K hα y) - y‖ = ‖K (tikhonovSol K hβ y) - y‖ := heq
  rw [hdeq] at h1 h2
  have hneq : ‖tikhonovSol K hα y‖ = ‖tikhonovSol K hβ y‖ := by
    have hsq1 : ‖tikhonovSol K hα y‖ ^ 2 ≤ ‖tikhonovSol K hβ y‖ ^ 2 := by nlinarith
    have hsq2 : ‖tikhonovSol K hβ y‖ ^ 2 ≤ ‖tikhonovSol K hα y‖ ^ 2 := by nlinarith
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq1)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq2)
  have hsame : tikhonovSol K hα y = tikhonovSol K hβ y := by
    refine ((tikhonovSol_isMin_unique K hα y (tikhonovSol K hβ y)).mpr fun z ↦ ?_).symm
    have hz := (tikhonovSol_isMin_unique K hα y (tikhonovSol K hα y)).mp rfl z
    simp only [tikhonovFunctional, hdeq, hneq] at hz ⊢
    exact hz
  have hn1 := tikhonovSol_normal_eq K hα y
  have hn2 := tikhonovSol_normal_eq K hβ y
  rw [hsame] at hn1
  have hzero : (β - α) • tikhonovSol K hβ y = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel (hn2.trans hn1.symm))
  have hx0 : tikhonovSol K hβ y = 0 :=
    (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hαβ.ne')
  rw [hx0, map_zero, map_zero, smul_zero, add_zero] at hn2
  exact hKy hn2.symm

/-- **Existence and uniqueness of the Morozov discrepancy parameter** `α* > 0`:
if `τ > 1`, `δ > 0`, `‖y^δ - K x†‖ ≤ δ`, and `τ δ < ‖y^δ‖`, then there exists a unique `α* > 0`
satisfying `‖K x_{α*}^δ - y^δ‖ = τ δ` (arbitrary complete real Hilbert spaces). -/
@[main_result, folklore]
theorem morozov_existsUnique_param (K : X →L[ℝ] Y) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ)
    {xDag : X} {yδ : Y} (hnoise : ‖yδ - K xDag‖ ≤ δ) (hbig : τ * δ < ‖yδ‖) :
    ∃! α : ℝ, ∃ hα : 0 < α, discrepancy K hα yδ = τ * δ := by
  let d : ℝ → ℝ := fun α ↦ if h : 0 < α then discrepancy K h yδ else 0
  -- Find `α₁ > 0` with `d α₁ < τ δ` using `‖K x_α - y^δ‖ ≤ δ + √α ‖x†‖`.
  have hlow_bound : ∀ α (hα : 0 < α),
      discrepancy K hα yδ ≤ δ + Real.sqrt α * ‖xDag‖ := fun α hα ↦ by
    have hmin := (tikhonovSol_isMin_unique K hα yδ (tikhonovSol K hα yδ)).mp rfl xDag
    simp only [tikhonovFunctional] at hmin
    have hsq : discrepancy K hα yδ ^ 2 ≤ δ ^ 2 + α * ‖xDag‖ ^ 2 := by
      have hnsq : ‖K xDag - yδ‖ ^ 2 ≤ δ ^ 2 := by
        rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) hnoise 2
      rw [discrepancy]; nlinarith [sq_nonneg ‖tikhonovSol K hα yδ‖]
    have hsq' : discrepancy K hα yδ ^ 2 ≤ (δ + Real.sqrt α * ‖xDag‖) ^ 2 := by
      have hexp : (δ + Real.sqrt α * ‖xDag‖) ^ 2 =
          δ ^ 2 + 2 * δ * (Real.sqrt α * ‖xDag‖) + α * ‖xDag‖ ^ 2 := by
        have hs2 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
        nlinarith [hs2]
      have hnn : 0 ≤ 2 * δ * (Real.sqrt α * ‖xDag‖) := by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
  let gap : ℝ := (τ - 1) * δ
  have hgap : 0 < gap := mul_pos (sub_pos.mpr hτ) hδ
  let α₁ : ℝ := (gap / (2 * (‖xDag‖ + 1))) ^ 2
  have hα₁ : 0 < α₁ := by positivity
  have hd1 : d α₁ < τ * δ := by
    simp only [d, dite_eq_left hα₁]
    have hs : Real.sqrt α₁ = gap / (2 * (‖xDag‖ + 1)) := Real.sqrt_sq (by positivity)
    have hle := hlow_bound α₁ hα₁
    rw [hs] at hle
    have : gap / (2 * (‖xDag‖ + 1)) * ‖xDag‖ < gap := by
      have hpos : 0 < ‖xDag‖ + 1 := by positivity
      calc gap / (2 * (‖xDag‖ + 1)) * ‖xDag‖
          < gap / (2 * (‖xDag‖ + 1)) * (2 * (‖xDag‖ + 1)) := by
            gcongr; linarith
        _ = gap := div_mul_cancel₀ _ (by positivity)
    dsimp only [gap] at this hle
    linarith
  -- Find `α₂ > α₁` with `τ δ < d α₂`.
  have hev : ∀ᶠ α in atTop, τ * δ < d α :=
    (discrepancy_tendsto_atTop K yδ).eventually (lt_mem_nhds hbig)
  obtain ⟨α₂, hd2, hα₂_gt⟩ := (hev.and (Filter.eventually_gt_atTop α₁)).exists
  -- Apply IVT on `[α₁, α₂]`.
  have hcont : ContinuousOn d (Icc α₁ α₂) :=
    (continuousOn_discrepancy K yδ).mono fun x hx ↦ lt_of_lt_of_le hα₁ hx.1
  obtain ⟨αStar, hmem, hval⟩ := intermediate_value_Icc hα₂_gt.le hcont ⟨hd1.le, hd2.le⟩
  have hαStar : 0 < αStar := lt_of_lt_of_le hα₁ hmem.1
  refine ⟨αStar, ⟨hαStar, by simpa only [d, dite_eq_left hαStar] using hval⟩, ?_⟩
  rintro α ⟨hα, hαval⟩
  -- Uniqueness: `K^* y^δ ≠ 0` because `‖K x_{α₁} - y^δ‖ < ‖y^δ‖`.
  have hKy : K.adjoint yδ ≠ 0 := by
    intro h0
    have hsol : tikhonovSol K hα₁ yδ = 0 := by
      refine ((tikhonovSol_isMin_unique K hα₁ yδ 0).mpr fun z ↦ ?_).symm
      have horth : ⟪K z, yδ⟫_ℝ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right]
      simp only [tikhonovFunctional, map_zero, zero_sub, norm_neg, norm_zero]
      have hsub : ‖K z - yδ‖ ^ 2 = ‖K z‖ ^ 2 + ‖yδ‖ ^ 2 := by
        rw [norm_sub_sq_real, horth]; ring
      nlinarith [sq_nonneg ‖K z‖, sq_nonneg ‖z‖, hsub]
    have hd_eq : d α₁ = ‖yδ‖ := by
      simp only [d, dite_eq_left hα₁, discrepancy, hsol, map_zero, zero_sub, norm_neg]
    linarith
  rcases lt_trichotomy α αStar with hlt | rfl | hgt
  · exfalso; linarith [discrepancy_strictMono K hKy hα hαStar hlt,
      (by simpa only [d, dite_eq_left hαStar] using hval : discrepancy K hαStar yδ = τ * δ)]
  · rfl
  · exfalso; linarith [discrepancy_strictMono K hKy hαStar hα hgt,
      (by simpa only [d, dite_eq_left hαStar] using hval : discrepancy K hαStar yδ = τ * δ)]

/-- **Morozov discrepancy principle `O(√δ)` convergence rate** under `x† = K^* w`:
if `τ > 1`, `‖y^δ - K x†‖ ≤ δ`, and `α* > 0` satisfies `‖K x_{α*}^δ - y^δ‖ = τ δ`, then
`‖x_{α*}^δ - x†‖ ≤ √(2 (τ + 1) ‖w‖) * √δ`. -/
@[main_result, folklore]
theorem morozov_convergence_rate_sqrt_delta (K : X →L[ℝ] Y) {τ δ αStar : ℝ}
    (hτ : 1 ≤ τ) (hδ : 0 ≤ δ) (hα : 0 < αStar)
    {xDag : X} {yδ : Y} {w : Y}
    (hw : xDag = K.adjoint w) (hnoise : ‖yδ - K xDag‖ ≤ δ)
    (hdisc : discrepancy K hα yδ = τ * δ) :
    ‖tikhonovSol K hα yδ - xDag‖ ≤ Real.sqrt (2 * (τ + 1) * ‖w‖) * Real.sqrt δ := by
  set xα := tikhonovSol K hα yδ
  have hmin := (tikhonovSol_isMin_unique K hα yδ xα).mp rfl xDag
  simp only [tikhonovFunctional] at hmin
  have hnorm_le : ‖xα‖ ≤ ‖xDag‖ := by
    have hnsq : ‖K xDag - yδ‖ ^ 2 ≤ (τ * δ) ^ 2 := by
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnoise.trans (by nlinarith)) 2
    have hdsq : ‖K xα - yδ‖ ^ 2 = (τ * δ) ^ 2 := by
      simpa only [discrepancy] using congrArg (· ^ 2) hdisc
    have hsq : ‖xα‖ ^ 2 ≤ ‖xDag‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hKdiff : ‖K (xDag - xα)‖ ≤ (τ + 1) * δ := by
    calc ‖K (xDag - xα)‖
        = ‖(K xDag - yδ) + (yδ - K xα)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖K xDag - yδ‖ + ‖yδ - K xα‖ := norm_add_le _ _
      _ = ‖yδ - K xDag‖ + discrepancy K hα yδ := by
          rw [norm_sub_rev (K xDag) yδ, norm_sub_rev yδ (K xα)]; rfl
      _ ≤ δ + τ * δ := by rw [hdisc]; linarith
      _ = (τ + 1) * δ := by ring
  have hsq : ‖xα - xDag‖ ^ 2 ≤ (Real.sqrt (2 * (τ + 1) * ‖w‖) * Real.sqrt δ) ^ 2 := by
    calc ‖xα - xDag‖ ^ 2
        ≤ 2 * ⟪xDag, xDag - xα⟫_ℝ := norm_sub_sq_le_two_inner_of_norm_le hnorm_le
      _ = 2 * ⟪w, K (xDag - xα)⟫_ℝ := by
          rw [hw, ContinuousLinearMap.adjoint_inner_left]
      _ ≤ 2 * (‖w‖ * ‖K (xDag - xα)‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (‖w‖ * ((τ + 1) * δ)) := by gcongr
      _ = (2 * (τ + 1) * ‖w‖) * δ := by ring
      _ = (Real.sqrt (2 * (τ + 1) * ‖w‖) * Real.sqrt δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end MorozovDiscrepancyPrinciple

end OptimizationDynamics.InverseProblems
