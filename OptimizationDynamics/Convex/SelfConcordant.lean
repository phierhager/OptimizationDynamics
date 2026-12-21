/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-concordant barriers, Newton methods, and central paths

This module formalizes Nesterov–Nemirovskii self-concordance theory, Newton step convergence,
self-concordant barrier calculus, and primal–dual central paths:

* **1D self-concordant calculus (`5.06`)**: `IsSelfConcordant1D`, exact Hessian sandwich bounds
  `selfConcordant1D_hessian_sandwich`, and Nesterov's lower and upper self-concordance
  inequalities `selfConcordant1D_lower` and `selfConcordant1D_upper` via `scOmega` (`ω(t)`)
  and `scOmegaDual` (`ω_*(t)`).
* **Multidimensional self-concordant Newton convergence (`5.05`, `5.06`)**: Damped Newton
  function decrease `selfConcordant_dampedNewton_decrease`, Dikin-ball Hessian sandwich
  `selfConcordant_hessian_sandwich`, and quadratic Newton decrement contraction
  `selfConcordant_newton_quadratic` (`λ⁺ ≤ (λ / (1 - λ))²`).
* **Self-concordant barrier calculus (`5.06`)**: `IsSelfConcordantBarrier`, explicit `1`-barrier
  `-Real.log` (`negLog_isSelfConcordantBarrier`), barrier additivity
  (`add_isSelfConcordantBarrier`, `sum_negLog_isSelfConcordantBarrier`), and the Minkowski/gradient
  bound `barrier_gradient_bound`.
* **Primal and dual central paths (`5.07`, `5.05`)**: Central-path duality gap
  `centralPath_duality_gap`, explicit nonnegative-orthant primal–dual central path optimality
  `orthantLP_primalDual_centralPath`, and polynomial short-step complexity
  `shortStep_pathFollowing_complexity`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace

namespace OptimizationDynamics

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx))

section SelfConcordant1D

/-- Nesterov's lower barrier function `ω(t) = t - ln(1 + t)` for `t > -1`. -/
noncomputable def scOmega (t : ℝ) : ℝ :=
  t - Real.log (1 + t)

/-- Nesterov's dual barrier function `ω_*(t) = -t - ln(1 - t)` for `t < 1`. -/
noncomputable def scOmegaDual (t : ℝ) : ℝ :=
  -t - Real.log (1 - t)

@[simp]
lemma scOmega_zero : scOmega 0 = 0 := by
  simp [scOmega]

@[simp]
lemma scOmegaDual_zero : scOmegaDual 0 = 0 := by
  simp [scOmegaDual]

lemma scOmega_nonneg {t : ℝ} (ht : -1 < t) : 0 ≤ scOmega t := by
  have h1t : 0 < 1 + t := by linarith
  have hlog : Real.log (1 + t) ≤ t := Real.log_le_sub_one_of_pos h1t |>.trans (by linarith)
  dsimp [scOmega]
  linarith

lemma scOmega_strict_pos {t : ℝ} (ht : 0 < t) : 0 < scOmega t := by
  have h1t : 0 < 1 + t := by linarith
  have hne : 1 + t ≠ 1 := by linarith
  have hlog : Real.log (1 + t) < t := (Real.log_lt_sub_one_of_pos h1t hne).trans_le (by linarith)
  dsimp [scOmega]
  linarith

lemma scOmega_quadratic_lower {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t)) ≤ scOmega t := by
  let h : ℝ → ℝ := fun u ↦ scOmega u - u ^ 2 / (2 * (1 + u))
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt h (u ^ 2 / (2 * (1 + u) ^ 2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have h1u : 0 < 1 + u := by linarith
    have h1u_ne : 1 + u ≠ 0 := h1u.ne'
    have h2u_ne : 2 * (1 + u) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun x ↦ x - Real.log (1 + x)) (1 - 1 / (1 + u)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
        refine ((hasDerivAt_const u 1).fun_add (hasDerivAt_id u)).congr_deriv ?_; ring
      refine ((hasDerivAt_id u).fun_sub (hlin.log h1u_ne)).congr_deriv ?_
      field_simp [h1u_ne]
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      refine ((hasDerivAt_id u).fun_pow 2).congr_deriv ?_; simp
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) 2 u := by
      refine ((hasDerivAt_const u 2).fun_mul
        ((hasDerivAt_const u 1).fun_add (hasDerivAt_id u))).congr_deriv ?_; ring
    have hquo : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * (1 + x)))
        ((2 * u * (2 * (1 + u)) - u ^ 2 * 2) / (2 * (1 + u)) ^ 2) u :=
      hnum.fun_div hden h2u_ne
    refine (hlog.fun_sub hquo).congr_deriv ?_
    field_simp [h1u_ne]
    ring
  have hmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) hderiv
      (fun u _ ↦ div_nonneg (sq_nonneg u) (by positivity))
  have h0 : h 0 = 0 := by simp [h]
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [h0] at hle
  dsimp [h] at hle
  linarith

lemma scOmegaDual_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ scOmegaDual t := by
  have h1t : 0 < 1 - t := by linarith
  have hlog : Real.log (1 - t) ≤ -t := Real.log_le_sub_one_of_pos h1t |>.trans (by linarith)
  dsimp [scOmegaDual]
  linarith

/-- A 1D function `φ` on an interval `I` is self-concordant (with curvature witnesses `φ'`,
`φ''`, `φ'''`) if `φ'' > 0` on `I` and `|φ'''(t)| ≤ 2 * φ''(t) * √(φ''(t))` (equivalently
`2 * (φ''(t))^(3/2)`) for all `t ∈ I`. -/
def IsSelfConcordant1D (I : Set ℝ) (φ φ' φ'' φ''' : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧ HasDerivAt φ'' (φ''' t) t) ∧
  (∀ t ∈ I, 0 < φ'' t) ∧
  (∀ t ∈ I, |φ''' t| ≤ 2 * φ'' t * Real.sqrt (φ'' t))

lemma selfConcordant1D_bound_iff_rpow {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (|c| ≤ 2 * a * Real.sqrt a) ↔ (|c| ≤ 2 * a ^ ((3 : ℝ) / 2)) := by
  have hr : a * Real.sqrt a = a ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    calc a * a ^ (1 / 2 : ℝ)
        = a ^ (1 : ℝ) * a ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add ha 1 (1 / 2)).symm
      _ = a ^ ((3 : ℝ) / 2) := by norm_num
  rw [mul_assoc, hr]

/-- **Self-concordant 1D Hessian sandwich ([nesterov1994], Theorem 2.1.1).**
For any 1D self-concordant function on `[0, T]` with `0 ≤ t ≤ T` and `s₀ = √(φ'' 0)`:
1. `φ'' 0 / (1 + t * s₀)^2 ≤ φ'' t` for all `t ∈ [0, T]`, and
2. `φ'' t ≤ φ'' 0 / (1 - t * s₀)^2` whenever `t * s₀ < 1`. -/
@[main_result, cite nesterov1994 "Theorem 2.1.1, self-concordant Hessian bounds"
  (relation := exact)]
theorem selfConcordant1D_hessian_sandwich {φ φ' φ'' φ''' : ℝ → ℝ} {T : ℝ}
    (hsc : IsSelfConcordant1D (Icc 0 T) φ φ' φ'' φ''') {t : ℝ} (ht : t ∈ Icc 0 T) :
    let s₀ := Real.sqrt (φ'' 0)
    φ'' 0 / (1 + t * s₀) ^ 2 ≤ φ'' t ∧
      (t * s₀ < 1 → φ'' t ≤ φ'' 0 / (1 - t * s₀) ^ 2) := by
  dsimp only
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT_nn⟩
  let ψ : ℝ → ℝ := fun u ↦ (Real.sqrt (φ'' u))⁻¹
  have hψ_deriv : ∀ u ∈ Icc 0 T,
      HasDerivAt ψ (-φ''' u / (2 * φ'' u * Real.sqrt (φ'' u))) u := by
    intro u hu
    have hφ2 := hsc.2.1 u hu
    have hφ2_ne : φ'' u ≠ 0 := hφ2.ne'
    have hsr_pos : 0 < Real.sqrt (φ'' u) := Real.sqrt_pos.mpr hφ2
    have hsr_ne : Real.sqrt (φ'' u) ≠ 0 := hsr_pos.ne'
    have hs := (hsc.1 u hu).2.2.sqrt hφ2_ne
    refine (hs.inv hsr_ne).congr_deriv ?_
    rw [Real.sq_sqrt hφ2.le]
    field_simp [hsr_ne, hφ2_ne]
  have hψ_bd : ∀ u ∈ Icc 0 T, |(-φ''' u / (2 * φ'' u * Real.sqrt (φ'' u)))| ≤ 1 := by
    intro u hu
    have hφ2 := hsc.2.1 u hu
    have hden_pos : 0 < 2 * φ'' u * Real.sqrt (φ'' u) := by
      exact mul_pos (mul_pos two_pos hφ2) (Real.sqrt_pos.mpr hφ2)
    rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_one hden_pos]
    exact hsc.2.2 u hu
  have hmono_add : MonotoneOn (fun u ↦ ψ u + u) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 T)
      (fun u hu ↦ (hψ_deriv u hu).fun_add (hasDerivAt_id u)) fun u hu ↦ ?_
    have := (abs_le.mp (hψ_bd u hu)).1
    linarith
  have hmono_sub : MonotoneOn (fun u ↦ u - ψ u) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 T)
      (fun u hu ↦ (hasDerivAt_id u).fun_sub (hψ_deriv u hu)) fun u hu ↦ ?_
    have := (abs_le.mp (hψ_bd u hu)).2
    linarith
  have hlo : ψ 0 - t ≤ ψ t := by
    have hle := hmono_add h0 ht ht.1
    change ψ 0 + 0 ≤ ψ t + t at hle
    linarith
  have hhi : ψ t ≤ ψ 0 + t := by
    have hle := hmono_sub h0 ht ht.1
    change 0 - ψ 0 ≤ t - ψ t at hle
    linarith
  have hφ0 : 0 < φ'' 0 := hsc.2.1 0 h0
  have hφt : 0 < φ'' t := hsc.2.1 t ht
  have hs₀ : 0 < Real.sqrt (φ'' 0) := Real.sqrt_pos.mpr hφ0
  have hst : 0 < Real.sqrt (φ'' t) := Real.sqrt_pos.mpr hφt
  have hlower : φ'' 0 / (1 + t * Real.sqrt (φ'' 0)) ^ 2 ≤ φ'' t := by
    have h1 : (Real.sqrt (φ'' t))⁻¹ ≤ (1 + t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0) := by
      dsimp [ψ] at hhi
      have heq : (Real.sqrt (φ'' 0))⁻¹ + t = (1 + t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0) := by
        field_simp [hs₀.ne']
      linarith
    have h2 : Real.sqrt (φ'' 0) / (1 + t * Real.sqrt (φ'' 0)) ≤ Real.sqrt (φ'' t) := by
      have hpos1 : 0 < (Real.sqrt (φ'' t))⁻¹ := inv_pos.mpr hst
      have hpos2 : 0 < (1 + t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0) := by
        have h1t : 0 < 1 + t * Real.sqrt (φ'' 0) := by
          have := mul_nonneg ht.1 hs₀.le; linarith
        exact div_pos h1t hs₀
      calc Real.sqrt (φ'' 0) / (1 + t * Real.sqrt (φ'' 0))
          = ((1 + t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0))⁻¹ := by
              field_simp [hs₀.ne']
        _ ≤ ((Real.sqrt (φ'' t))⁻¹)⁻¹ := (inv_le_inv₀ hpos2 hpos1).mpr h1
        _ = Real.sqrt (φ'' t) := inv_inv _
    have hsq := sq_le_sq' (by linarith [div_nonneg hs₀.le (by
      have := mul_nonneg ht.1 hs₀.le; linarith : 0 ≤ 1 + t * Real.sqrt (φ'' 0))]) h2
    rw [div_pow, Real.sq_sqrt hφ0.le, Real.sq_sqrt hφt.le] at hsq
    exact hsq
  refine ⟨hlower, fun hlt ↦ ?_⟩
  have h1ts : 0 < 1 - t * Real.sqrt (φ'' 0) := sub_pos.mpr hlt
  have h1 : (1 - t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0) ≤ (Real.sqrt (φ'' t))⁻¹ := by
    dsimp [ψ] at hlo
    have heq : (Real.sqrt (φ'' 0))⁻¹ - t = (1 - t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0) := by
      field_simp [hs₀.ne']
    linarith
  have h2 : Real.sqrt (φ'' t) ≤ Real.sqrt (φ'' 0) / (1 - t * Real.sqrt (φ'' 0)) := by
    have hpos1 : 0 < (1 - t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0) := div_pos h1ts hs₀
    calc Real.sqrt (φ'' t)
        = ((Real.sqrt (φ'' t))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ ((1 - t * Real.sqrt (φ'' 0)) / Real.sqrt (φ'' 0))⁻¹ :=
          (inv_le_inv₀ (inv_pos.mpr hst) hpos1).mpr h1
      _ = Real.sqrt (φ'' 0) / (1 - t * Real.sqrt (φ'' 0)) := by
          field_simp [hs₀.ne']
  have hsq := sq_le_sq' (by linarith [hst.le, div_nonneg hs₀.le h1ts.le]) h2
  rw [div_pow, Real.sq_sqrt hφt.le, Real.sq_sqrt hφ0.le] at hsq
  exact hsq

/-- **1D self-concordant lower bound (`φ(1) ≥ φ(0) + φ'(0) + ω(√(φ''(0)))`, [nesterov1994]).** -/
@[main_result, cite nesterov1994 "Theorem 2.1.1 / Lemma 4.1.5, lower self-concordant bound"
  (relation := exact)]
theorem selfConcordant1D_lower {φ φ' φ'' φ''' : ℝ → ℝ}
    (hsc : IsSelfConcordant1D (Icc 0 1) φ φ' φ'' φ''') :
    φ 0 + φ' 0 + scOmega (Real.sqrt (φ'' 0)) ≤ φ 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hφ0 : 0 < φ'' 0 := hsc.2.1 0 h0
  set s₀ := Real.sqrt (φ'' 0)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hφ0
  have hs₀_sq : s₀ ^ 2 = φ'' 0 := Real.sq_sqrt hφ0.le
  let g₁ : ℝ → ℝ := fun u ↦ φ' 0 + φ'' 0 * u / (1 + u * s₀)
  have hg₁_le : ∀ u ∈ Icc (0 : ℝ) 1, g₁ u ≤ φ' u := by
    have hdiff_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ φ' x - g₁ x) (φ'' u - φ'' 0 / (1 + u * s₀) ^ 2) u := by
      intro u hu
      have h1u : 0 < 1 + u * s₀ := by
        have := mul_nonneg hu.1 hs₀.le; linarith
      have h1u_ne : 1 + u * s₀ ≠ 0 := h1u.ne'
      have hnum : HasDerivAt (fun x : ℝ ↦ φ'' 0 * x) (φ'' 0) u := by
        refine ((hasDerivAt_const u (φ'' 0)).fun_mul (hasDerivAt_id u)).congr_deriv ?_; ring
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + x * s₀) s₀ u := by
        refine ((hasDerivAt_const u 1).fun_add
          ((hasDerivAt_id u).fun_mul (hasDerivAt_const u s₀))).congr_deriv ?_; ring
      have hq : HasDerivAt g₁ (φ'' 0 / (1 + u * s₀) ^ 2) u := by
        refine ((hasDerivAt_const u (φ' 0)).fun_add (hnum.fun_div hden h1u_ne)).congr_deriv ?_
        field_simp [h1u_ne]; ring
      exact (hsc.1 u hu).2.1.fun_sub hq
    have hmono : MonotoneOn (fun x ↦ φ' x - g₁ x) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1) hdiff_deriv fun u hu ↦ ?_
      have hs := (selfConcordant1D_hessian_sandwich hsc hu).1
      linarith
    intro u hu
    have hle := hmono h0 hu hu.1
    simp only [g₁, mul_zero, zero_div, add_zero, sub_self] at hle
    linarith
  let G₁ : ℝ → ℝ := fun u ↦ φ 0 + φ' 0 * u + scOmega (u * s₀)
  have hG₁_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt G₁ (g₁ u) u := by
    intro u hu
    have h1u : 0 < 1 + u * s₀ := by
      have := mul_nonneg hu.1 hs₀.le; linarith
    have h1u_ne : 1 + u * s₀ ≠ 0 := h1u.ne'
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x * s₀) s₀ u := by
      refine ((hasDerivAt_const u 1).fun_add
        ((hasDerivAt_id u).fun_mul (hasDerivAt_const u s₀))).congr_deriv ?_; ring
    have hω : HasDerivAt (fun x : ℝ ↦ scOmega (x * s₀)) (s₀ - s₀ / (1 + u * s₀)) u := by
      dsimp [scOmega]
      refine (((hasDerivAt_id u).fun_mul (hasDerivAt_const u s₀)).fun_sub
        (hlin.log h1u_ne)).congr_deriv ?_; simp
    have hphi : HasDerivAt (fun x : ℝ ↦ φ 0 + φ' 0 * x) (φ' 0) u := by
      refine ((hasDerivAt_const u (φ 0)).fun_add
        ((hasDerivAt_const u (φ' 0)).fun_mul (hasDerivAt_id u))).congr_deriv ?_; ring
    have h1u_ne' : 1 + s₀ * u ≠ 0 := by linarith
    refine (hphi.fun_add hω).congr_deriv ?_
    dsimp [g₁]
    rw [← hs₀_sq]
    field_simp [h1u_ne']
    ring
  have hmono2 : MonotoneOn (fun x ↦ φ x - G₁ x) (Icc 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
      (fun u hu ↦ (hsc.1 u hu).1.fun_sub (hG₁_deriv u hu))
      fun u hu ↦ sub_nonneg.mpr (hg₁_le u hu)
  have hle := hmono2 h0 ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [G₁, zero_mul, scOmega_zero, add_zero, one_mul] at hle
  linarith

/-- **1D self-concordant upper bound (`φ(1) ≤ φ(0) + φ'(0) + ω_*(√(φ''(0)))`, [nesterov1994]).** -/
@[main_result, cite nesterov1994 "Theorem 2.1.1 / Lemma 4.1.5, upper self-concordant bound"
  (relation := exact)]
theorem selfConcordant1D_upper {φ φ' φ'' φ''' : ℝ → ℝ}
    (hsc : IsSelfConcordant1D (Icc 0 1) φ φ' φ'' φ''') (hlt : Real.sqrt (φ'' 0) < 1) :
    φ 1 ≤ φ 0 + φ' 0 + scOmegaDual (Real.sqrt (φ'' 0)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hφ0 : 0 < φ'' 0 := hsc.2.1 0 h0
  set s₀ := Real.sqrt (φ'' 0)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hφ0
  have hs₀_sq : s₀ ^ 2 = φ'' 0 := Real.sq_sqrt hφ0.le
  let g₂ : ℝ → ℝ := fun u ↦ φ' 0 + φ'' 0 * u / (1 - u * s₀)
  have hg₂_ge : ∀ u ∈ Icc (0 : ℝ) 1, φ' u ≤ g₂ u := by
    have hdiff_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ g₂ x - φ' x) (φ'' 0 / (1 - u * s₀) ^ 2 - φ'' u) u := by
      intro u hu
      have h1u : 0 < 1 - u * s₀ := by
        have : u * s₀ ≤ 1 * s₀ := mul_le_mul_of_nonneg_right hu.2 hs₀.le
        linarith
      have h1u_ne : 1 - u * s₀ ≠ 0 := h1u.ne'
      have hnum : HasDerivAt (fun x : ℝ ↦ φ'' 0 * x) (φ'' 0) u := by
        refine ((hasDerivAt_const u (φ'' 0)).fun_mul (hasDerivAt_id u)).congr_deriv ?_; ring
      have hden : HasDerivAt (fun x : ℝ ↦ 1 - x * s₀) (-s₀) u := by
        refine ((hasDerivAt_const u 1).fun_sub
          ((hasDerivAt_id u).fun_mul (hasDerivAt_const u s₀))).congr_deriv ?_; ring
      have hq : HasDerivAt g₂ (φ'' 0 / (1 - u * s₀) ^ 2) u := by
        refine ((hasDerivAt_const u (φ' 0)).fun_add (hnum.fun_div hden h1u_ne)).congr_deriv ?_
        field_simp [h1u_ne]; ring
      exact hq.fun_sub (hsc.1 u hu).2.1
    have hmono : MonotoneOn (fun x ↦ g₂ x - φ' x) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1) hdiff_deriv fun u hu ↦ ?_
      have hlt_u : u * s₀ < 1 := by
        have : u * s₀ ≤ 1 * s₀ := mul_le_mul_of_nonneg_right hu.2 hs₀.le
        linarith
      have hs := (selfConcordant1D_hessian_sandwich hsc hu).2 hlt_u
      linarith
    intro u hu
    have hle := hmono h0 hu hu.1
    simp only [g₂, mul_zero, zero_div, add_zero, sub_self] at hle
    linarith
  let G₂ : ℝ → ℝ := fun u ↦ φ 0 + φ' 0 * u + scOmegaDual (u * s₀)
  have hG₂_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt G₂ (g₂ u) u := by
    intro u hu
    have h1u : 0 < 1 - u * s₀ := by
      have : u * s₀ ≤ 1 * s₀ := mul_le_mul_of_nonneg_right hu.2 hs₀.le
      linarith
    have h1u_ne : 1 - u * s₀ ≠ 0 := h1u.ne'
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * s₀) (-s₀) u := by
      refine ((hasDerivAt_const u 1).fun_sub
        ((hasDerivAt_id u).fun_mul (hasDerivAt_const u s₀))).congr_deriv ?_; ring
    have hω : HasDerivAt (fun x : ℝ ↦ scOmegaDual (x * s₀))
        (-s₀ - (-s₀) / (1 - u * s₀)) u := by
      dsimp [scOmegaDual]
      refine ((((hasDerivAt_id u).fun_mul (hasDerivAt_const u s₀)).fun_neg).fun_sub
        (hlin.log h1u_ne)).congr_deriv ?_; simp
    have hphi : HasDerivAt (fun x : ℝ ↦ φ 0 + φ' 0 * x) (φ' 0) u := by
      refine ((hasDerivAt_const u (φ 0)).fun_add
        ((hasDerivAt_const u (φ' 0)).fun_mul (hasDerivAt_id u))).congr_deriv ?_; ring
    have h1u_ne' : 1 - s₀ * u ≠ 0 := by linarith
    refine (hphi.fun_add hω).congr_deriv ?_
    dsimp [g₂]
    rw [← hs₀_sq]
    field_simp [h1u_ne']
    ring
  have hmono2 : MonotoneOn (fun x ↦ G₂ x - φ x) (Icc 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
      (fun u hu ↦ (hG₂_deriv u hu).fun_sub (hsc.1 u hu).1)
      fun u hu ↦ sub_nonneg.mpr (hg₂_ge u hu)
  have hle := hmono2 h0 ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [G₂, zero_mul, scOmegaDual_zero, add_zero, one_mul] at hle
  linarith

end SelfConcordant1D

section SelfConcordantMulti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local quadratic seminorm `‖v‖_x² = ⟪H v, v⟫` induced by Hessian `H`. -/
def localNormSq (H : E →L[ℝ] E) (v : E) : ℝ :=
  ⟪H v, v⟫_ℝ

/-- Local Hessian norm `‖v‖_x = √⟪H v, v⟫`. -/
noncomputable def localNorm (H : E →L[ℝ] E) (v : E) : ℝ :=
  Real.sqrt (localNormSq H v)

/-- Open unit Dikin ellipsoid `W⁰(x; 1) = {y | √⟪H(x)(y - x), y - x⟫ < 1}`. -/
def dikinOpenBall (H : E → E →L[ℝ] E) (x : E) : Set E :=
  {y | localNorm (H x) (y - x) < 1}

/-- A function `F : E → ℝ` on a convex domain `dom` with gradient `g`, self-adjoint positive-
definite Hessian `H`, and directional third derivative `D3` is **self-concordant** if for all
`x ∈ dom` and directions `h, v`, directional derivatives up to order 3 agree with `(g, H, D3)`
and `|D3 x h v v| ≤ 2 * ‖h‖_x * ‖v‖_x²`. -/
def IsSelfConcordantOn (dom : Set E) (F : E → ℝ) (g : E → E)
    (H : E → E →L[ℝ] E) (D3 : E → E → E → E → ℝ) : Prop :=
  Convex ℝ dom ∧
  (∀ x ∈ dom, ∀ u v, ⟪H x u, v⟫_ℝ = ⟪u, H x v⟫_ℝ) ∧
  (∀ x ∈ dom, ∀ v, 0 ≤ ⟪H x v, v⟫_ℝ) ∧
  (∀ x ∈ dom, ∀ v ≠ 0, 0 < ⟪H x v, v⟫_ℝ) ∧
  (∀ x ∈ dom, ∀ h : E, ∀ t : ℝ, x + t • h ∈ dom →
    HasDerivAt (fun s : ℝ ↦ F (x + s • h)) ⟪g (x + t • h), h⟫_ℝ t ∧
    HasDerivAt (fun s : ℝ ↦ g (x + s • h)) (H (x + t • h) h) t) ∧
  (∀ x ∈ dom, ∀ h v : E, ∀ t : ℝ, x + t • h ∈ dom →
    HasDerivAt (fun s : ℝ ↦ ⟪H (x + s • h) v, v⟫_ℝ) (D3 (x + t • h) h v v) t) ∧
  (∀ x ∈ dom, ∀ h v, |D3 x h v v| ≤ 2 * localNorm (H x) h * localNormSq (H x) v)

lemma IsSelfConcordantOn.line_isSelfConcordant1D {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3)
    {x h : E} (hh : h ≠ 0) {T : ℝ} (hx : x ∈ dom) (hxT : x + T • h ∈ dom) (hT : 0 ≤ T) :
    IsSelfConcordant1D (Icc 0 T)
      (fun t ↦ F (x + t • h))
      (fun t ↦ ⟪g (x + t • h), h⟫_ℝ)
      (fun t ↦ ⟪H (x + t • h) h, h⟫_ℝ)
      (fun t ↦ D3 (x + t • h) h h h) := by
  have hseg : ∀ t ∈ Icc 0 T, x + t • h ∈ dom := by
    intro t ht
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have : t = 0 := le_antisymm ht.2 ht.1; subst this; simpa using hx
    · have hconv : x + t • h = (1 - t / T) • x + (t / T) • (x + T • h) := by
        have hTne : T ≠ 0 := hTpos.ne'
        have hdiv : (t / T) • (T • h) = t • h := by rw [smul_smul, div_mul_cancel₀ t hTne]
        rw [smul_add, hdiv, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      rw [hconv]
      exact hsc.1 hx hxT (sub_nonneg.mpr ((div_le_one hTpos).mpr ht.2))
        (div_nonneg ht.1 hTpos.le) (by ring)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ hsc.2.2.2.1 _ (hseg t ht) h hh, fun t ht ↦ ?_⟩
  · have h12 := hsc.2.2.2.2.1 x hx h t (hseg t ht)
    have h3 := hsc.2.2.2.2.2.1 x hx h h t (hseg t ht)
    have hd2 : HasDerivAt (fun s : ℝ ↦ ⟪g (x + s • h), h⟫_ℝ) ⟪H (x + t • h) h, h⟫_ℝ t := by
      have hf : (fun s : ℝ ↦ ⟪g (x + s • h), h⟫_ℝ) = (fun s : ℝ ↦ ⟪h, g (x + s • h)⟫_ℝ) := by
        ext s; exact real_inner_comm _ _
      have hrhs : ⟪H (x + t • h) h, h⟫_ℝ = ⟪h, H (x + t • h) h⟫_ℝ := real_inner_comm _ _
      rw [hf, hrhs]
      exact (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt t h12.2
    exact ⟨h12.1, hd2, h3⟩
  · have hbd := hsc.2.2.2.2.2.2 _ (hseg t ht) h h
    dsimp [localNorm, localNormSq] at hbd
    linarith [hbd, show 2 * Real.sqrt ⟪H (x + t • h) h, h⟫_ℝ * ⟪H (x + t • h) h, h⟫_ℝ =
      2 * ⟪H (x + t • h) h, h⟫_ℝ * Real.sqrt ⟪H (x + t • h) h, h⟫_ℝ by ring]

/-- **Damped Newton decrease ([nesterov1994], Theorem 2.2.1).**
If `d` solves the Newton system `H(x) d = - g(x)` with local decrement `λ = ‖d‖_x` and the
damped iterate `x⁺ = x + (1 / (1 + λ)) • d` lies in `dom`, then `F(x⁺) ≤ F(x) - ω(λ)`. -/
@[main_result, cite nesterov1994 "Theorem 2.2.1, damped Newton function decrease"
  (relation := exact)]
theorem selfConcordant_dampedNewton_decrease {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) {x d : E} (hx : x ∈ dom)
    (hnewton : H x d = -g x)
    (hd : x + (1 / (1 + localNorm (H x) d)) • d ∈ dom) :
    let lam := localNorm (H x) d
    F (x + (1 / (1 + lam)) • d) ≤ F x - scOmega lam := by
  dsimp only
  set lam := localNorm (H x) d
  by_cases hdz : d = 0
  · subst hdz
    have hlam0 : lam = 0 := by simp [lam, localNorm, localNormSq]
    simp [hlam0]
  · set α : ℝ := 1 / (1 + lam)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (hsc.2.2.2.1 x hx d hdz)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hx_step : x + (1 : ℝ) • (α • d) ∈ dom := by
      simpa [one_smul] using hd
    have h1d := hsc.line_isSelfConcordant1D (smul_ne_zero hα_pos.ne' hdz) hx hx_step zero_le_one
    have hs0 : Real.sqrt (⟪H x (α • d), α • d⟫_ℝ) = α * lam := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      have : α * (α * ⟪H x d, d⟫_ℝ) = α ^ 2 * ⟪H x d, d⟫_ℝ := by ring
      rw [this, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le]
      rfl
    have hlt1 : α * lam < 1 := by
      dsimp [α]
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
      linarith
    have hup := selfConcordant1D_upper h1d (by simpa only [zero_smul, add_zero, hs0] using hlt1)
    have hgrad : ⟪g x, α • d⟫_ℝ = -α * lam ^ 2 := by
      have hneg : -g x = H x d := hnewton.symm
      calc ⟪g x, α • d⟫_ℝ
          = α * ⟪g x, d⟫_ℝ := real_inner_smul_right _ _ _
        _ = -α * ⟪-g x, d⟫_ℝ := by rw [inner_neg_left]; ring
        _ = -α * ⟪H x d, d⟫_ℝ := by rw [hneg]
        _ = -α * lam ^ 2 := by
            rw [show ⟪H x d, d⟫_ℝ = lam ^ 2 from
              (Real.sq_sqrt (hsc.2.2.1 x hx d)).symm]
    simp only [zero_smul, add_zero, one_smul, hs0, hgrad] at hup
    have hcal : -α * lam ^ 2 + scOmegaDual (α * lam) = -scOmega lam := by
      dsimp [α, scOmegaDual, scOmega]
      have h1lam : 1 + lam ≠ 0 := by linarith
      have h1m : 1 - 1 / (1 + lam) * lam = (1 + lam)⁻¹ := by
        field_simp [h1lam]; ring
      rw [h1m, Real.log_inv]
      field_simp [h1lam]
      ring
    linarith

/-- **Multidimensional self-concordant Hessian sandwich ([nesterov1994], Theorem 2.1.1).**
For any `x ∈ dom` and `y ∈ W⁰(x; 1) ∩ dom`, letting `r = ‖y - x‖_x < 1`, for every `v : E`:
`(1 - r)² ⟪H(x) v, v⟫ ≤ ⟪H(y) v, v⟫ ≤ (1 - r)⁻² ⟪H(x) v, v⟫`. -/
@[main_result, cite nesterov1994 "Theorem 2.1.1, multidimensional Hessian sandwich on Dikin ball"
  (relation := exact)]
theorem selfConcordant_hessian_sandwich {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) {x y : E} (hx : x ∈ dom) (hy : y ∈ dom)
    (hdikin : y ∈ dikinOpenBall H x) (v : E) :
    let r := localNorm (H x) (y - x)
    (1 - r) ^ 2 * ⟪H x v, v⟫_ℝ ≤ ⟪H y v, v⟫_ℝ ∧
      ⟪H y v, v⟫_ℝ ≤ ⟪H x v, v⟫_ℝ / (1 - r) ^ 2 := by
  dsimp only
  set h := y - x
  set r := localNorm (H x) h
  have hr_lt : r < 1 := hdikin
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  by_cases hv : v = 0
  · subst hv; simp
  · by_cases hh : h = 0
    · have hxy : y = x := sub_eq_zero.mp hh
      have hr0 : r = 0 := by
        dsimp [r, localNorm, localNormSq]
        rw [hh, map_zero, inner_zero_left, Real.sqrt_zero]
      rw [hxy, hr0]
      norm_num
    · have hxT : x + (1 : ℝ) • h ∈ dom := by simpa [h] using hy
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ dom := by
        intro t ht
        have : x + t • h = (1 - t) • x + t • y := by
          dsimp [h]; module
        rw [this]
        exact hsc.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have h1d := hsc.line_isSelfConcordant1D hh hx hxT zero_le_one
      let φ₂ : ℝ → ℝ := fun t ↦ ⟪H (x + t • h) v, v⟫_ℝ
      have hφ₂_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < φ₂ t :=
        fun t ht ↦ hsc.2.2.2.1 _ (hseg t ht) v hv
      have hφ₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ Real.log (φ₂ s)) (D3 (x + t • h) h v v / φ₂ t) t :=
        fun t ht ↦ (hsc.2.2.2.2.2.1 x hx h v t (hseg t ht)).log (hφ₂_pos t ht).ne'
      have hnorm_h : ∀ t ∈ Icc (0 : ℝ) 1, localNorm (H (x + t • h)) h ≤ r / (1 - t * r) := by
        intro t ht
        have ht_r : t * r < 1 := by
          have : t * r ≤ 1 * r := mul_le_mul_of_nonneg_right ht.2 hr_nn
          linarith
        have hsand := (selfConcordant1D_hessian_sandwich h1d ht).2
        simp only [zero_smul, add_zero] at hsand
        have hsand' := hsand (by simpa [r, localNorm, localNormSq] using ht_r)
        have hr_sq : r ^ 2 = ⟪H x h, h⟫_ℝ := Real.sq_sqrt (hsc.2.2.1 x hx h)
        have h1tr : 0 < 1 - t * r := sub_pos.mpr ht_r
        have hgoal : localNorm (H (x + t • h)) h ^ 2 ≤ (r / (1 - t * r)) ^ 2 := by
          dsimp [localNorm, localNormSq]
          rw [Real.sq_sqrt (hsc.2.2.1 _ (hseg t ht) h), div_pow, hr_sq]
          exact hsand'
        have hnonneg : 0 ≤ r / (1 - t * r) := div_nonneg hr_nn h1tr.le
        exact le_of_sq_le_sq hgoal hnonneg
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1, |D3 (x + t • h) h v v / φ₂ t| ≤ 2 * r / (1 - t * r) := by
        intro t ht
        have hp := hφ₂_pos t ht
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
        have h3 := hsc.2.2.2.2.2.2 _ (hseg t ht) h v
        have hh_le := hnorm_h t ht
        have hrew : (2 * r / (1 - t * r)) * φ₂ t = 2 * (r / (1 - t * r)) * φ₂ t := by ring
        rw [hrew]
        exact h3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh_le zero_le_two) hp.le)
      have hlog_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ 2 * Real.log (1 - s * r)) (-(2 * r / (1 - t * r))) t := by
        intro t ht
        have h1tr : 0 < 1 - t * r := by
          have : t * r ≤ 1 * r := mul_le_mul_of_nonneg_right ht.2 hr_nn
          linarith
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
          refine ((hasDerivAt_const t 1).fun_sub
            ((hasDerivAt_id t).fun_mul (hasDerivAt_const t r))).congr_deriv ?_; ring
        refine ((hasDerivAt_const t (2 : ℝ)).fun_mul (hlin.log h1tr.ne')).congr_deriv ?_
        simp
        ring
      have hmono_lo :
          MonotoneOn (fun s ↦ Real.log (φ₂ s) - 2 * Real.log (1 - s * r)) (Icc 0 1) := by
        refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
          (fun t ht ↦ (hφ₂_deriv t ht).fun_sub (hlog_deriv t ht)) fun t ht ↦ ?_
        have := (abs_le.mp (hbd t ht)).1
        linarith
      have hmono_hi :
          MonotoneOn (fun s ↦ -Real.log (φ₂ s) - 2 * Real.log (1 - s * r)) (Icc 0 1) := by
        refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
          (fun t ht ↦ (hφ₂_deriv t ht).fun_neg.fun_sub (hlog_deriv t ht)) fun t ht ↦ ?_
        have := (abs_le.mp (hbd t ht)).2
        linarith
      have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      have hlo_log := hmono_lo h0 h1 zero_le_one
      have hhi_log := hmono_hi h0 h1 zero_le_one
      have hlog0 : 2 * Real.log (1 - (0 : ℝ) * r) = 0 := by simp
      dsimp only at hlo_log hhi_log
      simp only [hlog0, sub_zero, one_mul] at hlo_log hhi_log
      have hφ0 := hφ₂_pos 0 h0
      have hφ1 := hφ₂_pos 1 h1
      have hrew1 : x + (1 : ℝ) • h = y := by rw [one_smul]; dsimp [h]; abel
      have hφ0_eq : φ₂ 0 = ⟪H x v, v⟫_ℝ := by simp [φ₂]
      have hφ1_eq : φ₂ 1 = ⟪H y v, v⟫_ℝ := by
        dsimp [φ₂]
        rw [hrew1]
      have hlow : (1 - r) ^ 2 * ⟪H x v, v⟫_ℝ ≤ ⟪H y v, v⟫_ℝ := by
        have h1log : Real.log ((1 - r) ^ 2 * ⟪H x v, v⟫_ℝ) ≤ Real.log (⟪H y v, v⟫_ℝ) := by
          rw [Real.log_mul (pow_pos h1mr 2).ne' (by simpa [hφ0_eq] using hφ0.ne'),
            Real.log_pow, Nat.cast_ofNat]
          rw [← hφ0_eq, ← hφ1_eq]
          linarith
        exact (Real.log_le_log_iff (mul_pos (pow_pos h1mr 2) (by simpa [hφ0_eq] using hφ0))
          (by simpa [hφ1_eq] using hφ1)).mp h1log
      have hupp : ⟪H y v, v⟫_ℝ ≤ ⟪H x v, v⟫_ℝ / (1 - r) ^ 2 := by
        have h2log : Real.log (⟪H y v, v⟫_ℝ) ≤ Real.log (⟪H x v, v⟫_ℝ / (1 - r) ^ 2) := by
          rw [Real.log_div (by simpa [hφ0_eq] using hφ0.ne') (pow_pos h1mr 2).ne',
            Real.log_pow, Nat.cast_ofNat]
          rw [← hφ0_eq, ← hφ1_eq]
          linarith
        exact (Real.log_le_log_iff (by simpa [hφ1_eq] using hφ1)
          (div_pos (by simpa [hφ0_eq] using hφ0) (pow_pos h1mr 2))).mp h2log
      exact ⟨hlow, hupp⟩

/-- **Quadratic convergence of pure Newton step ([nesterov1994], Theorem 2.2.2).**
If `d` solves `H(x) d = - g(x)` with decrement `λ = ‖d‖_x < 1`, the pure Newton iterate
`x⁺ = x + d` lies in `dom`, and `d⁺` solves `H(x⁺) d⁺ = - g(x⁺)`, then
`‖d⁺‖_{x⁺} ≤ (λ / (1 - λ))²`. -/
@[main_result, cite nesterov1994 "Theorem 2.2.2, pure Newton quadratic decrement convergence"
  (relation := exact)]
theorem selfConcordant_newton_quadratic {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hsc : IsSelfConcordantOn dom F g H D3) {x d d_next : E} (hx : x ∈ dom)
    (hnewton : H x d = -g x)
    (hlam_lt : localNorm (H x) d < 1)
    (hx_next : x + d ∈ dom)
    (hnewton_next : H (x + d) d_next = -g (x + d)) :
    localNorm (H (x + d)) d_next ≤ (localNorm (H x) d / (1 - localNorm (H x) d)) ^ 2 := by
  set lam := localNorm (H x) d
  set x' := x + d
  set lam' := localNorm (H x') d_next
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam'_nn : 0 ≤ lam' := Real.sqrt_nonneg _
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam_lt
  by_cases hd_next : d_next = 0
  · subst hd_next
    have h0 : lam' = 0 := by simp [lam', localNorm, localNormSq]
    rw [h0]
    exact sq_nonneg _
  by_cases hd : d = 0
  · have hg0 : g x = 0 := by
      have := hnewton.symm; rw [hd, map_zero] at this
      exact neg_eq_zero.mp this
    have hH_eq : H x' d_next = 0 := by
      have hx' : x' = x := by simp [x', hd]
      rw [hnewton_next, hx', hg0, neg_zero]
    have hpos : 0 < ⟪H x' d_next, d_next⟫_ℝ := hsc.2.2.2.1 x' hx_next d_next hd_next
    rw [hH_eq, inner_zero_left] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (hsc.2.2.2.1 x hx d hd)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ dom := by
      intro t ht
      have : x + t • d = (1 - t) • x + t • x' := by dsimp [x']; module
      rw [this]
      exact hsc.1 hx hx_next (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hdikin_t : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ dikinOpenBall H x := by
      intro t ht
      dsimp [dikinOpenBall, localNorm, localNormSq]
      rw [show x + t • d - x = t • d by abel, map_smul, real_inner_smul_left, real_inner_smul_right,
        show t * (t * ⟪H x d, d⟫_ℝ) = t ^ 2 * ⟪H x d, d⟫_ℝ by ring,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
      have : t * lam ≤ lam := by nlinarith [ht.2, hlam_nn]
      exact this.trans_lt hlam_lt
    set nd := localNorm (H x) d_next
    have hnd_pos : 0 < nd := Real.sqrt_pos.mpr (hsc.2.2.2.1 x hx d_next hd_next)
    have hnd_sq : nd ^ 2 = ⟪H x d_next, d_next⟫_ℝ := Real.sq_sqrt (hsc.2.2.1 x hx d_next)
    have hlam_sq : lam ^ 2 = ⟪H x d, d⟫_ℝ := Real.sq_sqrt (hsc.2.2.1 x hx d)
    have hsand_diff : ∀ t ∈ Icc (0 : ℝ) 1,
        |⟪(H (x + t • d) - H x) d, d_next⟫_ℝ| ≤
          ((1 - t * lam)⁻¹ ^ 2 - 1) * lam * nd := by
      intro t ht
      have h1tlam : 0 < 1 - t * lam := by
        have : t * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right ht.2 hlam_nn
        linarith
      let u : E := lam⁻¹ • d
      let v : E := nd⁻¹ • d_next
      have hu_norm : ⟪H x u, u⟫_ℝ = 1 := by
        simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
        rw [← hlam_sq]; field_simp [hlam_pos.ne']
      have hv_norm : ⟪H x v, v⟫_ℝ = 1 := by
        simp only [v, map_smul, real_inner_smul_left, real_inner_smul_right]
        rw [← hnd_sq]; field_simp [hnd_pos.ne']
      let c : ℝ := (1 - t * lam)⁻¹ ^ 2 - 1
      have hsub_op (A B : E →L[ℝ] E) (w : E) : (A - B) w = A w - B w := rfl
      have hquad_bd : ∀ z : E, |⟪(H (x + t • d) - H x) z, z⟫_ℝ| ≤ c * ⟪H x z, z⟫_ℝ := by
        intro z
        have hsand := selfConcordant_hessian_sandwich hsc hx (hseg t ht) (hdikin_t t ht) z
        dsimp only at hsand
        have hr_eq : localNorm (H x) (x + t • d - x) = t * lam := by
          dsimp [localNorm, localNormSq]
          rw [show x + t • d - x = t • d by abel, map_smul, real_inner_smul_left,
            real_inner_smul_right,
            show t * (t * ⟪H x d, d⟫_ℝ) = t ^ 2 * ⟪H x d, d⟫_ℝ by ring,
            ← hlam_sq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1, Real.sqrt_sq hlam_nn]
        rw [hr_eq] at hsand
        have hrew_div : ⟪H x z, z⟫_ℝ / (1 - t * lam) ^ 2 = (1 - t * lam)⁻¹ ^ 2 * ⟪H x z, z⟫_ℝ := by
          rw [inv_pow, div_eq_mul_inv, mul_comm]
        rw [hrew_div] at hsand
        have hsub_le : ⟪(H (x + t • d) - H x) z, z⟫_ℝ ≤ c * ⟪H x z, z⟫_ℝ := by
          rw [hsub_op, inner_sub_left]
          dsimp [c]
          linarith [hsand.2]
        have hneg_le : -⟪(H (x + t • d) - H x) z, z⟫_ℝ ≤ c * ⟪H x z, z⟫_ℝ := by
          have hz_nn : 0 ≤ ⟪H x z, z⟫_ℝ := hsc.2.2.1 x hx z
          have hc_nn : 0 ≤ c := by
            have hinv_ge : 1 ≤ (1 - t * lam)⁻¹ := by
              rw [one_le_inv₀ h1tlam]
              have := mul_nonneg ht.1 hlam_nn
              linarith
            dsimp [c]
            nlinarith
          have hgap_coeff : 1 - (1 - t * lam) ^ 2 ≤ c := by
            have h1 : 1 - (1 - t * lam) ^ 2 = c * (1 - t * lam) ^ 2 := by
              dsimp [c]
              field_simp [h1tlam.ne']
            have hs_nn : 0 ≤ t * lam := mul_nonneg ht.1 hlam_nn
            have h2 : (1 - t * lam) ^ 2 ≤ 1 := by
              nlinarith
            rw [h1]
            exact mul_le_of_le_one_right hc_nn h2
          have hlo : -⟪(H (x + t • d) - H x) z, z⟫_ℝ ≤ (1 - (1 - t * lam) ^ 2) * ⟪H x z, z⟫_ℝ := by
            rw [hsub_op, inner_sub_left]
            linarith [hsand.1]
          exact hlo.trans (mul_le_mul_of_nonneg_right hgap_coeff hz_nn)
        exact abs_le.mpr ⟨by linarith, hsub_le⟩
      have hsym_A : ⟪(H (x + t • d) - H x) u, v⟫_ℝ = ⟪(H (x + t • d) - H x) v, u⟫_ℝ := by
        rw [hsub_op, hsub_op, inner_sub_left, inner_sub_left]
        rw [hsc.2.1 _ (hseg t ht) u v, hsc.2.1 x hx u v,
          real_inner_comm u ((H (x + t • d)) v), real_inner_comm u ((H x) v)]
      have hpol : 4 * ⟪(H (x + t • d) - H x) u, v⟫_ℝ =
          ⟪(H (x + t • d) - H x) (u + v), u + v⟫_ℝ -
            ⟪(H (x + t • d) - H x) (u - v), u - v⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right]
        rw [hsym_A]
        ring
      have hpol_H : ⟪H x (u + v), u + v⟫_ℝ + ⟪H x (u - v), u - v⟫_ℝ = 4 := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right]
        rw [hsc.2.1 x hx u v, hu_norm, hv_norm]
        ring
      have huv_bd : |⟪(H (x + t • d) - H x) u, v⟫_ℝ| ≤ c := by
        have h4 : 4 * |⟪(H (x + t • d) - H x) u, v⟫_ℝ| ≤ 4 * c := by
          calc 4 * |⟪(H (x + t • d) - H x) u, v⟫_ℝ|
              = |4 * ⟪(H (x + t • d) - H x) u, v⟫_ℝ| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            _ ≤ |⟪(H (x + t • d) - H x) (u + v), u + v⟫_ℝ| +
                  |⟪(H (x + t • d) - H x) (u - v), u - v⟫_ℝ| := by
                  rw [hpol]; exact abs_sub _ _
            _ ≤ c * ⟪H x (u + v), u + v⟫_ℝ + c * ⟪H x (u - v), u - v⟫_ℝ :=
                  add_le_add (hquad_bd (u + v)) (hquad_bd (u - v))
            _ = 4 * c := by rw [← mul_add, hpol_H, mul_comm]
        linarith
      have hscale : ⟪(H (x + t • d) - H x) d, d_next⟫_ℝ =
          (lam * nd) * ⟪(H (x + t • d) - H x) u, v⟫_ℝ := by
        simp only [u, v, map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hlam_pos.ne', hnd_pos.ne']
      rw [hscale, abs_mul, abs_of_pos (mul_pos hlam_pos hnd_pos)]
      have hres := mul_le_mul_of_nonneg_left huv_bd (mul_nonneg hlam_nn hnd_pos.le)
      linarith
    let ψ : ℝ → ℝ := fun t ↦ ⟪g (x + t • d) - g x - t • H x d, d_next⟫_ℝ
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ ⟪(H (x + t • d) - H x) d, d_next⟫_ℝ t := by
      intro t ht
      have hg_d := (hsc.2.2.2.2.1 x hx d t (hseg t ht)).2
      have hlin : HasDerivAt (fun s : ℝ ↦ g (x + s • d) - g x - s • H x d)
          (H (x + t • d) d - H x d) t := by
        refine ((hg_d.fun_sub (hasDerivAt_const t (g x))).fun_sub
          ((hasDerivAt_id t).smul_const (H x d))).congr_deriv ?_
        simp
      have hf : ψ = fun s ↦ ⟪d_next, g (x + s • d) - g x - s • H x d⟫_ℝ := by
        ext s; exact real_inner_comm _ _
      have hrhs : ⟪(H (x + t • d) - H x) d, d_next⟫_ℝ =
          ⟪d_next, (H (x + t • d) - H x) d⟫_ℝ := real_inner_comm _ _
      rw [hf, hrhs]
      exact (innerSL ℝ d_next).hasFDerivAt.comp_hasDerivAt t hlin
    let Φ : ℝ → ℝ := fun t ↦ (lam⁻¹ * (1 - t * lam)⁻¹ - t) * (lam * nd)
    have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt Φ (((1 - t * lam)⁻¹ ^ 2 - 1) * lam * nd) t := by
      intro t ht
      have h1tlam : 0 < 1 - t * lam := by
        have : t * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right ht.2 hlam_nn
        linarith
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * lam) (-lam) t := by
        refine ((hasDerivAt_const t 1).fun_sub
          ((hasDerivAt_id t).fun_mul (hasDerivAt_const t lam))).congr_deriv ?_; ring
      have hinv := ((hasDerivAt_const t lam⁻¹).fun_mul
        (hlin.inv h1tlam.ne')).fun_sub (hasDerivAt_id t)
      refine (hinv.fun_mul (hasDerivAt_const t (lam * nd))).congr_deriv ?_
      field_simp [hlam_pos.ne', h1tlam.ne']; ring
    have hmono2 : MonotoneOn (fun t ↦ Φ t + ψ t) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hΦ_deriv t ht).fun_add (hψ_deriv t ht)) fun t ht ↦ ?_
      have := (abs_le.mp (hsand_diff t ht)).1
      linarith
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hle2 := hmono2 h0 h1 zero_le_one
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ 1 = ⟪g x', d_next⟫_ℝ := by
      dsimp [ψ, x']
      simp [one_smul, hnewton]
    have hΦ_diff : Φ 1 - Φ 0 = lam ^ 2 / (1 - lam) * nd := by
      dsimp [Φ]
      field_simp [hlam_pos.ne', h1mlam.ne']
      ring
    have hg_bd : -⟪g x', d_next⟫_ℝ ≤ lam ^ 2 / (1 - lam) * nd := by
      rw [← hψ1]
      dsimp only at hle2
      linarith [hle2, hψ0, hΦ_diff]
    have hlam'_sq : lam' ^ 2 = -⟪g x', d_next⟫_ℝ := by
      dsimp [lam', localNorm, localNormSq]
      rw [Real.sq_sqrt (hsc.2.2.1 x' hx_next d_next), hnewton_next, inner_neg_left]
    have hdikin1 : x' ∈ dikinOpenBall H x := by
      simpa [x', one_smul] using hdikin_t 1 h1
    have hlow_x' := (selfConcordant_hessian_sandwich hsc hx hx_next hdikin1 d_next).1
    have hx'_r : localNorm (H x) (x' - x) = lam := by
      simp [x', lam]
    rw [hx'_r] at hlow_x'
    have hnd_le : (1 - lam) * nd ≤ lam' := by
      have hsq : ((1 - lam) * nd) ^ 2 ≤ lam' ^ 2 := by
        rw [mul_pow, hnd_sq]
        dsimp [lam', localNorm, localNormSq]
        rw [Real.sq_sqrt (hsc.2.2.1 x' hx_next d_next)]
        exact hlow_x'
      exact le_of_sq_le_sq hsq hlam'_nn
    have hnd_div : nd ≤ lam' / (1 - lam) := (le_div_iff₀ h1mlam).mpr (by linarith)
    have hlam'_sq_le : lam' ^ 2 ≤ (lam / (1 - lam)) ^ 2 * lam' := by
      calc lam' ^ 2
          = -⟪g x', d_next⟫_ℝ := hlam'_sq
        _ ≤ lam ^ 2 / (1 - lam) * nd := hg_bd
        _ ≤ lam ^ 2 / (1 - lam) * (lam' / (1 - lam)) :=
            mul_le_mul_of_nonneg_left hnd_div (div_nonneg (sq_nonneg lam) h1mlam.le)
        _ = (lam / (1 - lam)) ^ 2 * lam' := by ring
    have hlam'_pos : 0 < lam' := Real.sqrt_pos.mpr (hsc.2.2.2.1 x' hx_next d_next hd_next)
    nlinarith [hlam'_pos]

end SelfConcordantMulti

section BarriersAndCentralPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A self-concordant function `(F, g, H, D3)` on `dom` is a **`ν`-self-concordant barrier**
(`ν ≥ 0`) if `⟪g x, v⟫^2 ≤ ν * ⟪H x v, v⟫` for all `x ∈ dom` and `v : E`. -/
def IsSelfConcordantBarrier (ν : ℝ) (dom : Set E) (F : E → ℝ) (g : E → E)
    (H : E → E →L[ℝ] E) (D3 : E → E → E → E → ℝ) : Prop :=
  0 ≤ ν ∧ IsSelfConcordantOn dom F g H D3 ∧
    ∀ x ∈ dom, ∀ v : E, ⟪g x, v⟫_ℝ ^ 2 ≤ ν * ⟪H x v, v⟫_ℝ

/-- **The logarithmic barrier `-Real.log` is a `1`-self-concordant barrier on `(0, ∞)`
([nesterov1994], Proposition 2.3.1).** -/
@[main_result, cite nesterov1994 "Proposition 2.3.1, 1-self-concordant barrier -log x"
  (relation := exact)]
theorem negLog_isSelfConcordantBarrier :
    IsSelfConcordantBarrier 1 (Ioi (0 : ℝ)) (fun x ↦ -Real.log x) (fun x ↦ -x⁻¹)
      (fun x ↦ (x ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x h v _ ↦ (-2 * x⁻¹ ^ 3) * (h * v ^ 2)) := by
  refine ⟨zero_le_one, ?_, ?_⟩
  · refine ⟨convex_Ioi 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ u v
      simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    · intro x hx v
      have hx0 : 0 < x := hx
      simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [show v * ((x ^ 2)⁻¹ * v) = (x⁻¹ * v) ^ 2 by ring]
      exact sq_nonneg _
    · intro x hx v hv
      have hx0 : 0 < x := hx
      simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have : v * ((x ^ 2)⁻¹ * v) = (x⁻¹ * v) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero hx0.ne') hv)
    · intro x hx h t hxt
      have hxt_pos : 0 < x + t * h := hxt
      have hxt_ne : x + t * h ≠ 0 := hxt_pos.ne'
      have hlin : HasDerivAt (fun s : ℝ ↦ x + s * h) h t := by
        refine ((hasDerivAt_const t x).fun_add
          ((hasDerivAt_id t).fun_mul (hasDerivAt_const t h))).congr_deriv ?_; ring
      refine ⟨?_, ?_⟩
      · refine ((hlin.log hxt_ne).fun_neg).congr_deriv ?_
        simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
      · refine ((hlin.inv hxt_ne).fun_neg).congr_deriv ?_
        simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
          smul_eq_mul]
        field_simp [hxt_ne]
    · intro x hx h v t hxt
      have hxt_pos : 0 < x + t * h := hxt
      have hxt_ne : x + t * h ≠ 0 := hxt_pos.ne'
      have hlin : HasDerivAt (fun s : ℝ ↦ x + s * h) h t := by
        refine ((hasDerivAt_const t x).fun_add
          ((hasDerivAt_id t).fun_mul (hasDerivAt_const t h))).congr_deriv ?_; ring
      have hsq : HasDerivAt (fun s : ℝ ↦ (x + s * h) ^ 2) (2 * (x + t * h) * h) t := by
        refine (hlin.fun_pow 2).congr_deriv ?_; ring
      have hinv2 : HasDerivAt (fun s : ℝ ↦ ((x + s * h) ^ 2)⁻¹)
          (-(2 * (x + t * h) * h) / ((x + t * h) ^ 2) ^ 2) t :=
        hsq.inv (pow_ne_zero 2 hxt_ne)
      have hrew : (fun s : ℝ ↦ ⟪(((x + s * h) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ) v, v⟫_ℝ) =
          (fun s : ℝ ↦ ((x + s * h) ^ 2)⁻¹ * (v * v)) := by
        ext s
        simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
          smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      simpa only [smul_eq_mul] using
        (by rw [hrew]
            refine (hinv2.fun_mul (hasDerivAt_const t (v * v))).congr_deriv ?_
            field_simp [hxt_ne]; ring :
          HasDerivAt (fun s : ℝ ↦ ⟪(((x + s * h) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ) v, v⟫_ℝ)
            ((-2 * (x + t * h)⁻¹ ^ 3) * (h * v ^ 2)) t)
    · intro x hx h v
      have hx0 : 0 < x := hx
      dsimp [localNorm, localNormSq]
      simp only [FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, conj_trivial]
      rw [show h * ((x ^ 2)⁻¹ * h) = (x⁻¹ * h) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos (inv_pos.mpr hx0) 3), abs_mul, abs_sq]
      have hrew : 2 * x⁻¹ ^ 3 * (|h| * v ^ 2) = 2 * |x⁻¹ * h| * (v * ((x ^ 2)⁻¹ * v)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hx0)]
        ring
      exact hrew.le
  · intro x hx v
    have hx0 : 0 < x := hx
    simp only [one_mul, FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring_nf
    exact le_rfl

/-- **Sum of self-concordant barriers ([nesterov1994], Proposition 2.3.1).**
If `(F₁, g₁, H₁, D3₁)` is a `ν₁`-barrier on `dom₁` and `(F₂, g₂, H₂, D3₂)` is a `ν₂`-barrier on
`dom₂`, then `F₁ + F₂` is a `(ν₁ + ν₂)`-self-concordant barrier on `dom₁ ∩ dom₂`. -/
@[main_result, cite nesterov1994 "Proposition 2.3.1, conic combination of self-concordant barriers"
  (relation := exact)]
theorem add_isSelfConcordantBarrier {ν₁ ν₂ : ℝ} {dom₁ dom₂ : Set E}
    {F₁ F₂ : E → ℝ} {g₁ g₂ : E → E} {H₁ H₂ : E → E →L[ℝ] E}
    {D3₁ D3₂ : E → E → E → E → ℝ}
    (hb₁ : IsSelfConcordantBarrier ν₁ dom₁ F₁ g₁ H₁ D3₁)
    (hb₂ : IsSelfConcordantBarrier ν₂ dom₂ F₂ g₂ H₂ D3₂) :
    IsSelfConcordantBarrier (ν₁ + ν₂) (dom₁ ∩ dom₂)
      (fun x ↦ F₁ x + F₂ x) (fun x ↦ g₁ x + g₂ x)
      (fun x ↦ H₁ x + H₂ x) (fun x h v w ↦ D3₁ x h v w + D3₂ x h v w) := by
  have hadd_op (A B : E →L[ℝ] E) (w : E) : (A + B) w = A w + B w := rfl
  refine ⟨add_nonneg hb₁.1 hb₂.1, ?_, ?_⟩
  · refine ⟨hb₁.2.1.1.inter hb₂.2.1.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx u v
      rw [hadd_op, hadd_op, inner_add_left, inner_add_right,
        hb₁.2.1.2.1 x hx.1 u v, hb₂.2.1.2.1 x hx.2 u v]
    · intro x hx v
      rw [hadd_op, inner_add_left]
      exact add_nonneg (hb₁.2.1.2.2.1 x hx.1 v) (hb₂.2.1.2.2.1 x hx.2 v)
    · intro x hx v hv
      rw [hadd_op, inner_add_left]
      exact add_pos (hb₁.2.1.2.2.2.1 x hx.1 v hv) (hb₂.2.1.2.2.2.1 x hx.2 v hv)
    · intro x hx h t hxt
      have hd1 := hb₁.2.1.2.2.2.2.1 x hx.1 h t hxt.1
      have hd2 := hb₂.2.1.2.2.2.2.1 x hx.2 h t hxt.2
      refine ⟨?_, ?_⟩
      · refine (hd1.1.fun_add hd2.1).congr_deriv ?_; simp [inner_add_left]
      · exact hd1.2.fun_add hd2.2
    · intro x hx h v t hxt
      have hd1 := hb₁.2.1.2.2.2.2.2.1 x hx.1 h v t hxt.1
      have hd2 := hb₂.2.1.2.2.2.2.2.1 x hx.2 h v t hxt.2
      have hrew : (fun s : ℝ ↦ ⟪(H₁ (x + s • h) + H₂ (x + s • h)) v, v⟫_ℝ) =
          (fun s : ℝ ↦ ⟪H₁ (x + s • h) v, v⟫_ℝ + ⟪H₂ (x + s • h) v, v⟫_ℝ) := by
        ext s; rw [hadd_op, inner_add_left]
      rw [hrew]
      exact hd1.fun_add hd2
    · intro x hx h v
      dsimp [localNorm, localNormSq]
      rw [hadd_op, inner_add_left]
      have hnn1 : 0 ≤ ⟪H₁ x h, h⟫_ℝ := hb₁.2.1.2.2.1 x hx.1 h
      have hnn2 : 0 ≤ ⟪H₂ x h, h⟫_ℝ := hb₂.2.1.2.2.1 x hx.2 h
      have hsq1 : Real.sqrt ⟪H₁ x h, h⟫_ℝ ≤ Real.sqrt (⟪H₁ x h, h⟫_ℝ + ⟪H₂ x h, h⟫_ℝ) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right hnn2)
      have hsq2 : Real.sqrt ⟪H₂ x h, h⟫_ℝ ≤ Real.sqrt (⟪H₁ x h, h⟫_ℝ + ⟪H₂ x h, h⟫_ℝ) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left hnn1)
      have hb1 := hb₁.2.1.2.2.2.2.2.2 x hx.1 h v
      have hb2 := hb₂.2.1.2.2.2.2.2.2 x hx.2 h v
      dsimp [localNorm, localNormSq] at hb1 hb2
      have hnnv1 : 0 ≤ ⟪H₁ x v, v⟫_ℝ := hb₁.2.1.2.2.1 x hx.1 v
      have hnnv2 : 0 ≤ ⟪H₂ x v, v⟫_ℝ := hb₂.2.1.2.2.1 x hx.2 v
      calc |D3₁ x h v v + D3₂ x h v v|
          ≤ |D3₁ x h v v| + |D3₂ x h v v| := abs_add_le _ _
        _ ≤ 2 * Real.sqrt ⟪H₁ x h, h⟫_ℝ * ⟪H₁ x v, v⟫_ℝ +
              2 * Real.sqrt ⟪H₂ x h, h⟫_ℝ * ⟪H₂ x v, v⟫_ℝ := add_le_add hb1 hb2
        _ ≤ 2 * Real.sqrt (⟪H₁ x h, h⟫_ℝ + ⟪H₂ x h, h⟫_ℝ) * ⟪H₁ x v, v⟫_ℝ +
              2 * Real.sqrt (⟪H₁ x h, h⟫_ℝ + ⟪H₂ x h, h⟫_ℝ) * ⟪H₂ x v, v⟫_ℝ :=
              add_le_add
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 zero_le_two) hnnv1)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 zero_le_two) hnnv2)
        _ = 2 * Real.sqrt (⟪H₁ x h, h⟫_ℝ + ⟪H₂ x h, h⟫_ℝ) *
              (⟪H₁ x v, v⟫_ℝ + ⟪H₂ x v, v⟫_ℝ) := by
              ring
        _ = 2 * Real.sqrt (⟪H₁ x h, h⟫_ℝ + ⟪H₂ x h, h⟫_ℝ) *
              ⟪(H₁ x + H₂ x) v, v⟫_ℝ := by
              rw [hadd_op, inner_add_left]
  · intro x hx v
    rw [inner_add_left, hadd_op, inner_add_left]
    have hb1 := hb₁.2.2 x hx.1 v
    have hb2 := hb₂.2.2 x hx.2 v
    have hnn1 : 0 ≤ ⟪H₁ x v, v⟫_ℝ := hb₁.2.1.2.2.1 x hx.1 v
    have hnn2 : 0 ≤ ⟪H₂ x v, v⟫_ℝ := hb₂.2.1.2.2.1 x hx.2 v
    rcases hb₁.1.eq_or_lt with h1z | h1p
    · have hg1 : ⟪g₁ x, v⟫_ℝ = 0 := by nlinarith [h1z]
      rw [hg1, zero_add, ← h1z, zero_add, mul_add]
      exact hb2.trans (le_add_of_nonneg_left (mul_nonneg hb₂.1 hnn1))
    · rcases hb₂.1.eq_or_lt with h2z | h2p
      · have hg2 : ⟪g₂ x, v⟫_ℝ = 0 := by nlinarith [h2z]
        rw [hg2, add_zero, ← h2z, add_zero, mul_add]
        exact hb1.trans (le_add_of_nonneg_right (mul_nonneg hb₁.1 hnn2))
      · have hsq : 0 ≤ (ν₂ * ⟪g₁ x, v⟫_ℝ - ν₁ * ⟪g₂ x, v⟫_ℝ) ^ 2 := sq_nonneg _
        have hb1s : ν₂ ^ 2 * ⟪g₁ x, v⟫_ℝ ^ 2 ≤ ν₂ ^ 2 * (ν₁ * ⟪H₁ x v, v⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hb1 (sq_nonneg ν₂)
        have hb2s : ν₁ ^ 2 * ⟪g₂ x, v⟫_ℝ ^ 2 ≤ ν₁ ^ 2 * (ν₂ * ⟪H₂ x v, v⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hb2 (sq_nonneg ν₁)
        have hcross : (ν₁ * ν₂) * (2 * (⟪g₁ x, v⟫_ℝ * ⟪g₂ x, v⟫_ℝ)) ≤
            (ν₁ * ν₂) * (ν₂ * ⟪H₁ x v, v⟫_ℝ + ν₁ * ⟪H₂ x v, v⟫_ℝ) := by
          linarith
        have hcross' : 2 * (⟪g₁ x, v⟫_ℝ * ⟪g₂ x, v⟫_ℝ) ≤
            ν₂ * ⟪H₁ x v, v⟫_ℝ + ν₁ * ⟪H₂ x v, v⟫_ℝ :=
          le_of_mul_le_mul_left hcross (mul_pos h1p h2p)
        nlinarith [hb1, hb2, hcross']

/-- Diagonal Hessian operator for the `m`-dimensional orthant logarithmic barrier. -/
noncomputable def orthantBarrierHess (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (x i ^ 2)⁻¹ * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp [mul_left_comm] }

private lemma orthantBarrierHess_apply {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (orthantBarrierHess m x v) i = (x i ^ 2)⁻¹ * v i := rfl

private lemma orthantBarrierHess_inner {m : ℕ} (x u v : EuclideanSpace ℝ (Fin m)) :
    ⟪orthantBarrierHess m x u, v⟫_ℝ = ∑ i : Fin m, ((x i ^ 2)⁻¹ * u i) * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [orthantBarrierHess_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- **Standard logarithmic barrier for the `m`-dimensional positive orthant
([nesterov1994], Section 2.3.1).**
`F(x) = - ∑ i : Fin m, Real.log (x i)` is an `m`-self-concordant barrier on `{x | ∀ i, 0 < x i}`. -/
@[main_result, cite nesterov1994 "Proposition 2.3.1, m-self-concordant barrier on R^m_+"
  (relation := exact)]
theorem sum_negLog_isSelfConcordantBarrier (m : ℕ) :
    IsSelfConcordantBarrier (m : ℝ)
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < x i}
      (fun x ↦ -∑ i : Fin m, Real.log (x i))
      (fun x ↦ WithLp.toLp 2 (fun i ↦ -(x i)⁻¹))
      (orthantBarrierHess m)
      (fun x h v _ ↦ ∑ i : Fin m, (-2 * (x i)⁻¹ ^ 3) * (h i * v i ^ 2)) := by
  let dom : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ i, 0 < x i}
  have hconv : Convex ℝ dom := by
    intro x hx y hy a b ha hb hab i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy i
    · have h1 := mul_pos ha_pos (hx i)
      have h2 := mul_nonneg hb (hy i).le
      simpa using add_pos_of_pos_of_nonneg h1 h2
  refine ⟨Nat.cast_nonneg m, ?_, ?_⟩
  · refine ⟨hconv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ u v
      nth_rw 2 [real_inner_comm]
      rw [orthantBarrierHess_inner, orthantBarrierHess_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro x hx v
      rw [orthantBarrierHess_inner]
      exact Finset.sum_nonneg fun i _ ↦ by
        have : ((x i ^ 2)⁻¹ * v i) * v i = ((x i)⁻¹ * v i) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    · intro x hx v hv
      rw [orthantBarrierHess_inner]
      have hex : ∃ i, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (PiLp.ext h)
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have : ((x i ^ 2)⁻¹ * v i) * v i = ((x i)⁻¹ * v i) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      · have hsq_pos : 0 < ((x i₀)⁻¹ * v i₀) ^ 2 := by
          have : (x i₀)⁻¹ * v i₀ ≠ 0 := mul_ne_zero (inv_ne_zero (hx i₀).ne') hi₀
          exact sq_pos_of_ne_zero this
        have hrew : ((x i₀ ^ 2)⁻¹ * v i₀) * v i₀ = ((x i₀)⁻¹ * v i₀) ^ 2 := by ring
        rwa [hrew]
    · intro x hx h t hxt
      have hxt_pos : ∀ i, 0 < x i + t * h i := fun i ↦ hxt i
      have hlin : ∀ i : Fin m, HasDerivAt (fun s : ℝ ↦ x i + s * h i) (h i) t := fun i ↦ by
        refine ((hasDerivAt_const t (x i)).fun_add
          ((hasDerivAt_id t).fun_mul (hasDerivAt_const t (h i)))).congr_deriv ?_; ring
      refine ⟨?_, ?_⟩
      · have hlog : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            HasDerivAt (fun s : ℝ ↦ Real.log (x i + s * h i)) ((x i + t * h i)⁻¹ * h i) t := by
          intro i _
          refine ((hlin i).log (hxt_pos i).ne').congr_deriv ?_; ring
        have hrew_F : (fun s : ℝ ↦ -∑ i : Fin m, Real.log ((x + s • h) i)) =
            (fun s : ℝ ↦ -∑ i : Fin m, Real.log (x i + s * h i)) := by
          funext s; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hrew_F]
        refine ((HasDerivAt.fun_sum hlog).fun_neg).congr_deriv ?_
        rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      · let e : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
        have he_eq : ∀ w : Fin m → ℝ,
            (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m)) = ∑ i : Fin m, w i • e i := by
          intro w
          ext j
          simp [e, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            HasDerivAt (fun s : ℝ ↦ (-(x i + s * h i)⁻¹) • e i)
              ((((x i + t * h i) ^ 2)⁻¹ * h i) • e i) t := by
          intro i _
          have hinv : HasDerivAt (fun s : ℝ ↦ -(x i + s * h i)⁻¹)
              (((x i + t * h i) ^ 2)⁻¹ * h i) t := by
            refine ((hlin i).inv (hxt_pos i).ne').fun_neg.congr_deriv ?_
            field_simp [(hxt_pos i).ne']
          exact hinv.smul_const (e i)
        have hrew_g : (fun s : ℝ ↦ WithLp.toLp 2 fun i ↦ -((x + s • h) i)⁻¹) =
            (fun s : ℝ ↦ ∑ i : Fin m, (-(x i + s * h i)⁻¹) • e i) := by
          funext s; rw [he_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hrew_g]
        refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
        rw [show orthantBarrierHess m (x + t • h) h =
            ∑ i : Fin m, (((x i + t * h i) ^ 2)⁻¹ * h i) • e i by
          ext j
          rw [orthantBarrierHess_apply, ← he_eq]
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]]
    · intro x hx h v t hxt
      have hxt_pos : ∀ i, 0 < x i + t * h i := fun i ↦ hxt i
      have hlin : ∀ i : Fin m, HasDerivAt (fun s : ℝ ↦ x i + s * h i) (h i) t := fun i ↦ by
        refine ((hasDerivAt_const t (x i)).fun_add
          ((hasDerivAt_id t).fun_mul (hasDerivAt_const t (h i)))).congr_deriv ?_; ring
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          HasDerivAt (fun s : ℝ ↦ ((x i + s * h i) ^ 2)⁻¹ * v i * v i)
            ((-2 * (x i + t * h i)⁻¹ ^ 3) * (h i * v i ^ 2)) t := by
        intro i _
        have hsq : HasDerivAt (fun s : ℝ ↦ (x i + s * h i) ^ 2) (2 * (x i + t * h i) * h i) t := by
          refine ((hlin i).fun_pow 2).congr_deriv ?_; simp
        have hinv := hsq.inv (pow_ne_zero 2 (hxt_pos i).ne')
        refine ((hinv.fun_mul (hasDerivAt_const t (v i))).fun_mul
          (hasDerivAt_const t (v i))).congr_deriv ?_
        field_simp [(hxt_pos i).ne']; ring
      have hrew_H : (fun s : ℝ ↦ ⟪orthantBarrierHess m (x + s • h) v, v⟫_ℝ) =
          (fun s : ℝ ↦ ∑ i : Fin m, ((x i + s * h i) ^ 2)⁻¹ * v i * v i) := by
        funext s
        rw [orthantBarrierHess_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
      rw [hrew_H]
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · intro x hx h v
      dsimp only [localNorm, localNormSq]
      rw [orthantBarrierHess_inner, orthantBarrierHess_inner]
      have hi_le : ∀ i : Fin m, |(x i)⁻¹ * h i| ≤
          Real.sqrt (∑ j : Fin m, ((x j ^ 2)⁻¹ * h j) * h j) := by
        intro i
        have hsq_le : ((x i)⁻¹ * h i) ^ 2 ≤ ∑ j : Fin m, ((x j ^ 2)⁻¹ * h j) * h j := by
          calc ((x i)⁻¹ * h i) ^ 2
              = ((x i ^ 2)⁻¹ * h i) * h i := by ring
            _ ≤ ∑ j : Fin m, ((x j ^ 2)⁻¹ * h j) * h j :=
                Finset.single_le_sum (f := fun j ↦ ((x j ^ 2)⁻¹ * h j) * h j)
                  (fun j _ ↦ by
                    have : ((x j ^ 2)⁻¹ * h j) * h j = ((x j)⁻¹ * h j) ^ 2 := by ring
                    rw [this]; exact sq_nonneg _) (Finset.mem_univ i)
        exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
      calc |∑ i : Fin m, (-2 * (x i)⁻¹ ^ 3) * (h i * v i ^ 2)|
          ≤ ∑ i : Fin m, |(-2 * (x i)⁻¹ ^ 3) * (h i * v i ^ 2)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, 2 * |(x i)⁻¹ * h i| * (((x i ^ 2)⁻¹ * v i) * v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hxi : 0 < x i := hx i
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (pow_pos (inv_pos.mpr hxi) 3), abs_mul, abs_sq,
                abs_mul (x i)⁻¹ (h i), abs_of_pos (inv_pos.mpr hxi)]
              ring
        _ ≤ ∑ i : Fin m,
              2 * Real.sqrt (∑ j : Fin m, ((x j ^ 2)⁻¹ * h j) * h j) *
                (((x i ^ 2)⁻¹ * v i) * v i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hv_nn : 0 ≤ ((x i ^ 2)⁻¹ * v i) * v i := by
                have : ((x i ^ 2)⁻¹ * v i) * v i = ((x i)⁻¹ * v i) ^ 2 := by ring
                rw [this]; exact sq_nonneg _
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hi_le i) zero_le_two) hv_nn
        _ = 2 * Real.sqrt (∑ j : Fin m, ((x j ^ 2)⁻¹ * h j) * h j) *
              ∑ i : Fin m, ((x i ^ 2)⁻¹ * v i) * v i := by
              rw [← Finset.mul_sum]
  · intro x hx v
    dsimp only
    rw [PiLp.inner_apply, orthantBarrierHess_inner]
    simp only [RCLike.inner_apply, conj_trivial]
    have hrew1 : ∑ i : Fin m, v i * -(x i)⁻¹ = ∑ i : Fin m, (-(x i)⁻¹ * v i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew1]
    have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun i ↦ -(x i)⁻¹ * v i)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    refine hcs.trans_eq ?_
    refine congrArg ((m : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring

/-- **Barrier gradient bound ([nesterov1994], Proposition 2.3.2).**
For any `ν`-self-concordant barrier `(F, g, H, D3)` on `dom` and any two domain points `x, y ∈ dom`,
`⟪g x, y - x⟫_ℝ ≤ ν`. -/
@[main_result, cite nesterov1994 "Proposition 2.3.2, Minkowski / gradient bound <= nu"
  (relation := exact)]
theorem barrier_gradient_bound {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) {x y : E} (hx : x ∈ dom) (hy : y ∈ dom) :
    ⟪g x, y - x⟫_ℝ ≤ ν := by
  set v := y - x
  by_cases hle : ⟪g x, v⟫_ℝ ≤ 0
  · exact hle.trans hb.1
  · push Not at hle
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0, inner_zero_right] at hle
      exact lt_irrefl 0 hle
    have hν_pos : 0 < ν := by
      have hbd := hb.2.2 x hx v
      have hpos_v : 0 < ⟪H x v, v⟫_ℝ := hb.2.1.2.2.2.1 x hx v hv_ne
      by_contra hν0
      have hν_eq : ν = 0 := le_antisymm (le_of_not_gt hν0) hb.1
      rw [hν_eq, zero_mul] at hbd
      nlinarith [sq_pos_of_pos hle]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ dom := by
      intro t ht
      have : x + t • v = (1 - t) • x + t • y := by dsimp [v]; module
      rw [this]
      exact hb.2.1.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • v), v⟫_ℝ
    let φ'' : ℝ → ℝ := fun t ↦ ⟪H (x + t • v) v, v⟫_ℝ
    have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := by
      intro t ht
      have hf : φ' = fun s ↦ ⟪v, g (x + s • v)⟫_ℝ := by ext s; exact real_inner_comm _ _
      dsimp only [φ'']
      have hrhs : ⟪(H (x + t • v)) v, v⟫_ℝ = ⟪v, (H (x + t • v)) v⟫_ℝ := real_inner_comm _ _
      rw [hf, hrhs]
      exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hb.2.1.2.2.2.2.1 x hx v t (hseg t ht)).2
    have hφ''_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < φ'' t := fun t ht ↦
      hb.2.1.2.2.2.1 _ (hseg t ht) v hv_ne
    have hφ'_mono : MonotoneOn φ' (Icc 0 1) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1) hφ'_deriv
        (fun t ht ↦ (hφ''_pos t ht).le)
    have hφ'_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < φ' t := by
      intro t ht
      have h0 : φ' 0 = ⟪g x, v⟫_ℝ := by simp [φ']
      exact hle.trans_le (by simpa [h0] using hφ'_mono ⟨le_rfl, zero_le_one⟩ ht ht.1)
    let ψ : ℝ → ℝ := fun t ↦ -(φ' t)⁻¹ - t / ν
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (φ'' t / φ' t ^ 2 - 1 / ν) t := by
      intro t ht
      have hinv := ((hφ'_deriv t ht).inv (hφ'_pos t ht).ne').fun_neg
      have hrew : -(-φ'' t / φ' t ^ 2) = φ'' t / φ' t ^ 2 := by ring
      rw [hrew] at hinv
      exact hinv.fun_sub (by simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const ν)
    have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
      refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc 0 1) hψ_deriv fun t ht ↦ ?_
      have hbar := hb.2.2 _ (hseg t ht) v
      have hfp : 0 < φ' t ^ 2 := sq_pos_of_pos (hφ'_pos t ht)
      have hratio : 1 / ν ≤ φ'' t / φ' t ^ 2 := by
        rw [div_le_div_iff₀ hν_pos hfp]
        linarith
      linarith
    have hle_end := hψ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [ψ] at hle_end
    simp only [zero_div, sub_zero] at hle_end
    have h1_pos : 0 < φ' 1 := hφ'_pos 1 ⟨zero_le_one, le_rfl⟩
    have h0_pos : 0 < φ' 0 := hφ'_pos 0 ⟨le_rfl, zero_le_one⟩
    have hlt_0 : -(φ' 0)⁻¹ < -(1 / ν) := by
      have : -(φ' 1)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr h1_pos)
      linarith
    have hinv_gt : 1 / ν < (φ' 0)⁻¹ := by linarith
    have hres : φ' 0 < ν := (one_div_lt_one_div hν_pos h0_pos).mp
      (by simpa [one_div] using hinv_gt)
    have h0_eq : φ' 0 = ⟪g x, v⟫_ℝ := by simp [φ']
    exact (h0_eq ▸ hres).le

/-- **Central-path duality gap bound ([nesterov1994], Section 3.1).**
For any `ν`-self-concordant barrier `(F, g, H, D3)` on `dom`, if `t > 0` and `xStar ∈ dom`
satisfies the barrier optimality condition `t • c + g xStar = 0`, then for every feasible
`y ∈ dom`, `⟪c, xStar - y⟫_ℝ ≤ ν / t`. -/
@[main_result, cite nesterov1994 "Section 3.1 / Proposition 3.1.1, central-path duality gap <= nu/t"
  (relation := exact)]
theorem centralPath_duality_gap {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) {t : ℝ} (ht : 0 < t)
    {c xStar y : E} (hx : xStar ∈ dom) (hy : y ∈ dom) (hcp : t • c + g xStar = 0) :
    ⟪c, xStar - y⟫_ℝ ≤ ν / t := by
  have hc_eq : t • c = -g xStar := eq_neg_of_add_eq_zero_left hcp
  have hscaled : t * ⟪c, xStar - y⟫_ℝ = ⟪g xStar, y - xStar⟫_ℝ := by
    calc t * ⟪c, xStar - y⟫_ℝ
        = ⟪t • c, xStar - y⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ = ⟪-g xStar, xStar - y⟫_ℝ := by rw [hc_eq]
      _ = ⟪g xStar, -(xStar - y)⟫_ℝ := by rw [inner_neg_left, inner_neg_right]
      _ = ⟪g xStar, y - xStar⟫_ℝ := by rw [neg_sub]
  rw [le_div_iff₀ ht, mul_comm, hscaled]
  exact barrier_gradient_bound hb hx hy

/-- **Primal and dual central paths for standard-form orthant LP ([nesterov1994], Section 3.1).**
For `A : EuclideanSpace ℝ (Fin m) →L[ℝ] Y` with primal feasibility `A x = b`, dual feasibility
`A.adjoint y + s = c`, and central-path condition `t • c - A.adjoint (t • y) + g x = 0` where
`g(x)_i = -(x_i)⁻¹` is the gradient of the `m`-log barrier, the pair `(x, s)` satisfies the
perturbed complementary slackness law `x i * s i = 1 / t` and exact duality gap
`⟪c, x⟫_ℝ - ⟪b, y⟫_ℝ = (m : ℝ) / t`. -/
@[main_result, cite nesterov1994 "Section 3.1, primal-dual central path x_i s_i = 1/t"
  (relation := exact)]
theorem orthantLP_primalDual_centralPath {m : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] Y) (b : Y) (c : EuclideanSpace ℝ (Fin m))
    {t : ℝ} (ht : 0 < t) {x s : EuclideanSpace ℝ (Fin m)} {y : Y}
    (hx_pos : ∀ i, 0 < x i) (hprimal : A x = b) (hdual : A.adjoint y + s = c)
    (hcp : t • c - A.adjoint (t • y) + WithLp.toLp 2 (fun i ↦ -(x i)⁻¹) = 0) :
    (∀ i, x i * s i = 1 / t) ∧ ⟪c, x⟫_ℝ - ⟪b, y⟫_ℝ = (m : ℝ) / t := by
  have hs_eq : t • s = WithLp.toLp 2 (fun i ↦ (x i)⁻¹) := by
    have h1 : t • (c - A.adjoint y) = t • s := by
      have : c - A.adjoint y = s := sub_eq_of_eq_add' hdual.symm
      rw [this]
    have h2 : t • (c - A.adjoint y) = t • c - A.adjoint (t • y) := by
      rw [smul_sub, map_smul]
    have h3 : t • c - A.adjoint (t • y) = -WithLp.toLp 2 (fun i ↦ -(x i)⁻¹) :=
      eq_neg_of_add_eq_zero_left hcp
    ext i
    have hi := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ (z : Fin m → ℝ))
      (h1.symm.trans (h2.trans h3))) i
    simpa [PiLp.smul_apply, smul_eq_mul] using hi
  have hxs : ∀ i, x i * s i = 1 / t := by
    intro i
    have hi := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ (z : Fin m → ℝ)) hs_eq) i
    simp only [PiLp.smul_apply, smul_eq_mul] at hi
    have hmul : t * (x i * s i) = t * (1 / t) := by
      calc t * (x i * s i)
          = x i * (t * s i) := by ring
        _ = x i * (x i)⁻¹ := by rw [hi]
        _ = 1 := mul_inv_cancel₀ (hx_pos i).ne'
        _ = t * (1 / t) := by field_simp [ht.ne']
    exact mul_left_cancel₀ ht.ne' hmul
  refine ⟨hxs, ?_⟩
  have hgap : ⟪c, x⟫_ℝ - ⟪b, y⟫_ℝ = ⟪s, x⟫_ℝ := by
    calc ⟪c, x⟫_ℝ - ⟪b, y⟫_ℝ
        = ⟪A.adjoint y + s, x⟫_ℝ - ⟪A x, y⟫_ℝ := by rw [hdual, hprimal]
      _ = ⟪A.adjoint y, x⟫_ℝ + ⟪s, x⟫_ℝ - ⟪A x, y⟫_ℝ := by rw [inner_add_left]
      _ = ⟪y, A x⟫_ℝ + ⟪s, x⟫_ℝ - ⟪A x, y⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪s, x⟫_ℝ := by rw [real_inner_comm y (A x)]; ring
  rw [hgap, PiLp.inner_apply]
  calc ∑ i : Fin m, ⟪s i, x i⟫_ℝ
      = ∑ i : Fin m, (x i * s i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [RCLike.inner_apply, conj_trivial]
    _ = ∑ _i : Fin m, (1 / t) := Finset.sum_congr rfl fun i _ ↦ hxs i
    _ = (m : ℝ) / t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **Short-step path-following iteration complexity ([nesterov1994], Theorem 3.2.1).**
Increasing the barrier parameter geometrically as `t k = (1 + θ / √ν)^k * t₀` (`θ > 0`) achieves
duality gap `ν / t k ≤ ε` whenever `k ≥ (1 + √ν / θ) * Real.log (ν / (t₀ * ε))`, establishing
the `O(√ν log(ν / (t₀ ε)))` polynomial iteration complexity of interior-point methods. -/
@[main_result, cite nesterov1994 "Theorem 3.2.1, short-step path-following complexity"
  (relation := exact)]
theorem shortStep_pathFollowing_complexity {ν θ t₀ ε : ℝ}
    (hν : 0 < ν) (hθ : 0 < θ) (ht₀ : 0 < t₀) (hε : 0 < ε) (hgap0 : t₀ * ε ≤ ν) {k : ℕ}
    (hk : (1 + Real.sqrt ν / θ) * Real.log (ν / (t₀ * ε)) ≤ k) :
    ν / ((1 + θ / Real.sqrt ν) ^ k * t₀) ≤ ε := by
  set r : ℝ := θ / Real.sqrt ν
  have hr_pos : 0 < r := div_pos hθ (Real.sqrt_pos.mpr hν)
  have h1r_pos : 0 < 1 + r := by linarith
  have hlog_lb : r / (1 + r) ≤ Real.log (1 + r) := by
    have h1 : Real.log ((1 + r)⁻¹) ≤ (1 + r)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
    rw [Real.log_inv] at h1
    have hrew : -((1 + r)⁻¹ - 1) = r / (1 + r) := by
      field_simp [h1r_pos.ne']; ring
    linarith
  have hlog_pos : 0 < Real.log (1 + r) := (div_pos hr_pos h1r_pos).trans_le hlog_lb
  have hinv_le : (Real.log (1 + r))⁻¹ ≤ 1 + Real.sqrt ν / θ := by
    calc (Real.log (1 + r))⁻¹
        ≤ (r / (1 + r))⁻¹ := (inv_le_inv₀ hlog_pos (div_pos hr_pos h1r_pos)).mpr hlog_lb
      _ = 1 + r⁻¹ := by field_simp [hr_pos.ne', h1r_pos.ne']; ring
      _ = 1 + Real.sqrt ν / θ := by dsimp [r]; rw [inv_div]
  have htarget_nn : 0 ≤ Real.log (ν / (t₀ * ε)) :=
    Real.log_nonneg ((one_le_div (mul_pos ht₀ hε)).mpr hgap0)
  have hk_log : Real.log (ν / (t₀ * ε)) ≤ (k : ℝ) * Real.log (1 + r) := by
    have h1 : Real.log (ν / (t₀ * ε)) / Real.log (1 + r) ≤ k := by
      calc Real.log (ν / (t₀ * ε)) / Real.log (1 + r)
          = (Real.log (1 + r))⁻¹ * Real.log (ν / (t₀ * ε)) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ (1 + Real.sqrt ν / θ) * Real.log (ν / (t₀ * ε)) :=
            mul_le_mul_of_nonneg_right hinv_le htarget_nn
        _ ≤ k := hk
    exact (div_le_iff₀ hlog_pos).mp h1
  have hexp_le : ν / (t₀ * ε) ≤ (1 + r) ^ k := by
    have hlog_pow : Real.log (ν / (t₀ * ε)) ≤ Real.log ((1 + r) ^ k) := by
      simpa [Real.log_pow] using hk_log
    exact (Real.log_le_log_iff (div_pos hν (mul_pos ht₀ hε)) (pow_pos h1r_pos k)).mp hlog_pow
  rw [div_le_iff₀ (mul_pos (pow_pos h1r_pos k) ht₀)]
  have h1 : ν ≤ (1 + r) ^ k * (t₀ * ε) := (div_le_iff₀ (mul_pos ht₀ hε)).mp hexp_le
  linarith

end BarriersAndCentralPath

end OptimizationDynamics

