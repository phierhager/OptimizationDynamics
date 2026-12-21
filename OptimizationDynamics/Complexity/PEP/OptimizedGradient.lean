/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Sharp acceleration rates via PEP (Optimized Gradient Method)

This module formalizes the Kim–Fessler Optimized Gradient Method (OGM) on an arbitrary real inner
product space `H` with no finite-dimension or completeness hypothesis.

Using the exact telescoping PEP potential
`V_k = 2 θ_{k-1}² (f(x_{k-1}) - f(p) - ‖F(x_{k-1})‖² / (2L)) + (L / 2) ‖z_k - p‖²`,
we prove:
* The exact worst-case objective-gap bound
  `f(x_N) - f(p) ≤ L ‖x₀ - p‖² / (2 Θ_N²)`, where `Θ_N² - Θ_N = 2 θ_{N-1}²`.
* The explicit `L ‖x₀ - p‖² / (N + 1)²` rate (twice as fast as standard Nesterov FGM).
* The accelerated last-iterate gradient-norm bound
  `‖F(x_N)‖² ≤ L² ‖x₀ - p‖² / Θ_N²`.
* An exact one-dimensional tightness witness attaining `L R² / (2 Θ_1²) = L R² / 8`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

section OGMParameters

/-- The standard OGM momentum sequence: `θ_0 = 1` and `θ_{k+1} = (1 + √(1 + 4 θ_k²)) / 2`,
satisfying `θ_{k+1}² - θ_{k+1} = θ_k²`. -/
noncomputable def ogmTheta : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * ogmTheta k ^ 2)) / 2

/-- The final-step OGM parameter: `Θ_0 = 1` and `Θ_{N+1} = (1 + √(1 + 8 θ_N²)) / 2`,
satisfying `Θ_{N+1}² - Θ_{N+1} = 2 θ_N²`. -/
noncomputable def ogmLastTheta : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 8 * ogmTheta k ^ 2)) / 2

theorem ogmTheta_pos (k : ℕ) : 0 < ogmTheta k := by
  induction k with
  | zero => norm_num [ogmTheta]
  | succ k ih =>
    unfold ogmTheta
    have hsq : 0 ≤ Real.sqrt (1 + 4 * ogmTheta k ^ 2) := Real.sqrt_nonneg _
    linarith

theorem ogmTheta_ge_one (k : ℕ) : 1 ≤ ogmTheta k := by
  induction k with
  | zero => norm_num [ogmTheta]
  | succ k ih =>
    unfold ogmTheta
    have h1 : (1 : ℝ) ≤ 1 + 4 * ogmTheta k ^ 2 := by nlinarith
    have hsq : 1 ≤ Real.sqrt (1 + 4 * ogmTheta k ^ 2) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    linarith

theorem ogmTheta_sq_sub_self (k : ℕ) :
    ogmTheta (k + 1) ^ 2 - ogmTheta (k + 1) = ogmTheta k ^ 2 := by
  have hnn : 0 ≤ 1 + 4 * ogmTheta k ^ 2 := by positivity
  have hsq : Real.sqrt (1 + 4 * ogmTheta k ^ 2) ^ 2 = 1 + 4 * ogmTheta k ^ 2 :=
    Real.sq_sqrt hnn
  have hdef : ogmTheta (k + 1) = (1 + Real.sqrt (1 + 4 * ogmTheta k ^ 2)) / 2 := rfl
  rw [hdef]
  nlinarith only [hsq]

theorem ogmTheta_lower_bound (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ ogmTheta k := by
  induction k with
  | zero => norm_num [ogmTheta]
  | succ k ih =>
    have hdef : ogmTheta (k + 1) = (1 + Real.sqrt (1 + 4 * ogmTheta k ^ 2)) / 2 := rfl
    have hk_nn : 0 ≤ (k : ℝ) + 2 := by positivity
    have hsq : ((k : ℝ) + 2) ^ 2 ≤ 1 + 4 * ogmTheta k ^ 2 := by nlinarith only [ih, hk_nn]
    have hroot : (k : ℝ) + 2 ≤ Real.sqrt (1 + 4 * ogmTheta k ^ 2) := by
      rw [← Real.sqrt_sq hk_nn]
      exact Real.sqrt_le_sqrt hsq
    rw [hdef]
    push_cast
    linarith only [hroot]

theorem ogmLastTheta_pos (N : ℕ) : 0 < ogmLastTheta N := by
  cases N with
  | zero => norm_num [ogmLastTheta]
  | succ k =>
    unfold ogmLastTheta
    have hsq : 0 ≤ Real.sqrt (1 + 8 * ogmTheta k ^ 2) := Real.sqrt_nonneg _
    linarith

theorem ogmLastTheta_ge_one (N : ℕ) : 1 ≤ ogmLastTheta N := by
  cases N with
  | zero => norm_num [ogmLastTheta]
  | succ k =>
    have hdef : ogmLastTheta (k + 1) = (1 + Real.sqrt (1 + 8 * ogmTheta k ^ 2)) / 2 := rfl
    have h1 : (1 : ℝ) ≤ 1 + 8 * ogmTheta k ^ 2 := by nlinarith only [sq_nonneg (ogmTheta k)]
    have hsq : 1 ≤ Real.sqrt (1 + 8 * ogmTheta k ^ 2) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    rw [hdef]
    linarith

theorem ogmLastTheta_sq_sub_self (k : ℕ) :
    ogmLastTheta (k + 1) ^ 2 - ogmLastTheta (k + 1) = 2 * ogmTheta k ^ 2 := by
  have hnn : 0 ≤ 1 + 8 * ogmTheta k ^ 2 := by positivity
  have hsq : Real.sqrt (1 + 8 * ogmTheta k ^ 2) ^ 2 = 1 + 8 * ogmTheta k ^ 2 :=
    Real.sq_sqrt hnn
  have hdef : ogmLastTheta (k + 1) = (1 + Real.sqrt (1 + 8 * ogmTheta k ^ 2)) / 2 := rfl
  rw [hdef]
  nlinarith only [hsq]

theorem two_mul_ogmLastTheta_sq_ge (N : ℕ) :
    ((N : ℝ) + 1) ^ 2 ≤ 2 * ogmLastTheta N ^ 2 := by
  cases N with
  | zero => norm_num [ogmLastTheta]
  | succ k =>
    have hθ := ogmTheta_lower_bound k
    have hrel := ogmLastTheta_sq_sub_self k
    have hge1 := ogmLastTheta_ge_one (k + 1)
    have hθ_sq : ((k : ℝ) + 2) ^ 2 ≤ 4 * ogmTheta k ^ 2 := by
      nlinarith only [hθ, (show 0 ≤ (k : ℝ) + 2 by positivity)]
    push_cast
    nlinarith only [hθ_sq, hrel, hge1]

end OGMParameters

section OGMIteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- State `(x_k, y_k, z_k)` of the Kim–Fessler Optimized Gradient Method in its equivalent
estimate-sequence form. -/
structure OGMState (H : Type*) where
  /-- Query point `x_k` where the gradient is evaluated. -/
  x : H
  /-- Gradient-step point `y_k = x_{k-1} - (1/L) F(x_{k-1})`. -/
  y : H
  /-- Mirror/estimate-sequence point `z_k = θ_k x_k - (θ_k - 1) y_k`. -/
  z : H

/-- One inner OGM transition from index `k` to `k + 1` using parameter `θ = ogmTheta (k + 1)`. -/
noncomputable def ogmStep (L : ℝ) (F : H → H) (k : ℕ) (s : OGMState H) : OGMState H :=
  let θ := ogmTheta k
  let θ' := ogmTheta (k + 1)
  let y' := s.x - L⁻¹ • F s.x
  let z' := s.z - (2 * θ * L⁻¹) • F s.x
  ⟨(1 - θ'⁻¹) • y' + θ'⁻¹ • z', y', z'⟩

/-- The `k`-th inner OGM state starting from `(x₀, x₀, x₀)`. -/
noncomputable def ogmIterate (L : ℝ) (F : H → H) (x₀ : H) : ℕ → OGMState H
  | 0 => ⟨x₀, x₀, x₀⟩
  | k + 1 => ogmStep L F k (ogmIterate L F x₀ k)

/-- The final OGM output point `x_N` after `N` gradient evaluations, using the sharpened terminal
weight `ogmLastTheta N`. For `N = 0` it returns `x₀`. -/
noncomputable def ogmFinalPoint (L : ℝ) (F : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let s := ogmIterate L F x₀ k
    let θ := ogmTheta k
    let Θ := ogmLastTheta (k + 1)
    let y' := s.x - L⁻¹ • F s.x
    let z' := s.z - (2 * θ * L⁻¹) • F s.x
    (1 - Θ⁻¹) • y' + Θ⁻¹ • z'

private theorem ogmIterate_z_eq (L : ℝ) (F : H → H) (x₀ : H) (k : ℕ) :
    let s := ogmIterate L F x₀ k
    s.z = ogmTheta k • s.x - (ogmTheta k - 1) • s.y := by
  cases k with
  | zero =>
    simp [ogmIterate, ogmTheta]
  | succ k =>
    simp only [ogmIterate, ogmStep]
    set θ' := ogmTheta (k + 1)
    have hθ' : θ' ≠ 0 := (ogmTheta_pos (k + 1)).ne'
    set y' := (ogmIterate L F x₀ k).x - L⁻¹ • F (ogmIterate L F x₀ k).x
    set z' := (ogmIterate L F x₀ k).z - (2 * ogmTheta k * L⁻¹) • F (ogmIterate L F x₀ k).x
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hθ', one_smul]
    have hc : θ' * (1 - θ'⁻¹) = θ' - 1 := by field_simp [hθ']
    rw [hc]
    abel

/-- One-step exact OGM Lyapunov descent identity on an arbitrary real inner product space. -/
private theorem ogm_lyapunov_step
    {f : H → ℝ} {F : H → H} {L : NNReal} (hL : 0 < (L : ℝ))
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hLip : LipschitzWith L F) {p : H} (hp : F p = 0) (x₀ : H) (k : ℕ) :
    let V (j : ℕ) :=
      2 * ogmTheta j ^ 2 * (f (ogmIterate (L : ℝ) F x₀ j).x - f p -
        (L : ℝ)⁻¹ * ‖F (ogmIterate (L : ℝ) F x₀ j).x‖ ^ 2 / 2) +
      (L : ℝ) / 2 * ‖(ogmIterate (L : ℝ) F x₀ (j + 1)).z - p‖ ^ 2
    V k ≤ (if k = 0 then (L : ℝ) / 2 * ‖x₀ - p‖ ^ 2 else V (k - 1)) := by
  have hLinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL
  have hLmul : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  set sk := ogmIterate (L : ℝ) F x₀ k
  set θ := ogmTheta k
  have hθ_ge : 1 ≤ θ := ogmTheta_ge_one k
  have hz_next :
      (ogmIterate (L : ℝ) F x₀ (k + 1)).z = sk.z - (2 * θ * (L : ℝ)⁻¹) • F sk.x := rfl
  have hnorm_step :
      (L : ℝ) / 2 * ‖(ogmIterate (L : ℝ) F x₀ (k + 1)).z - p‖ ^ 2 -
        (L : ℝ) / 2 * ‖sk.z - p‖ ^ 2 =
      -2 * θ * ⟪F sk.x, sk.z - p⟫_ℝ + 2 * θ ^ 2 * (L : ℝ)⁻¹ * ‖F sk.x‖ ^ 2 := by
    rw [hz_next, show sk.z - (2 * θ * (L : ℝ)⁻¹) • F sk.x - p =
        (sk.z - p) - (2 * θ * (L : ℝ)⁻¹) • F sk.x by abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (sk.z - p) (F sk.x),
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * θ * (L : ℝ)⁻¹), mul_pow]
    field_simp [hL.ne']
    ring
  have hopt :
      f p ≥ f sk.x + ⟪F sk.x, p - sk.x⟫_ℝ + (L : ℝ)⁻¹ * ‖F sk.x‖ ^ 2 / 2 := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL sk.x p
    rw [hp, zero_sub, norm_neg] at h
    linarith only [h]
  cases k with
  | zero =>
    simp only [↓reduceIte]
    have hz0 : sk.z = x₀ := rfl
    have hx0 : sk.x = x₀ := rfl
    have hθ0 : θ = 1 := rfl
    have hopt' :
        -⟪F x₀, x₀ - p⟫_ℝ ≤ f p - f x₀ - (L : ℝ)⁻¹ * ‖F x₀‖ ^ 2 / 2 := by
      rw [hx0, show p - x₀ = -(x₀ - p) by abel, inner_neg_right] at hopt
      linarith only [hopt]
    rw [hz0, hx0, hθ0] at hnorm_step
    change 2 * (1 : ℝ) ^ 2 * (f x₀ - f p - (L : ℝ)⁻¹ * ‖F x₀‖ ^ 2 / 2) +
        (L : ℝ) / 2 * ‖(ogmIterate (L : ℝ) F x₀ 1).z - p‖ ^ 2 ≤
      (L : ℝ) / 2 * ‖x₀ - p‖ ^ 2
    linarith only [hnorm_step, hopt']
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    set sm := ogmIterate (L : ℝ) F x₀ m
    have hyk : sk.y = sm.x - (L : ℝ)⁻¹ • F sm.x := rfl
    have hzk : sk.z - p = θ • (sk.x - p) - (θ - 1) • (sk.y - p) := by
      have hz := ogmIterate_z_eq (L : ℝ) F x₀ (m + 1)
      change sk.z = θ • sk.x - (θ - 1) • sk.y at hz
      rw [hz]
      module
    have hinterp_prev :
        f sm.x ≥ f sk.x + ⟪F sk.x, sm.x - sk.x⟫_ℝ +
          (L : ℝ)⁻¹ * ‖F sm.x - F sk.x‖ ^ 2 / 2 := by
      have h := smoothConvex_interpolationInequality hf hF hLip hL sk.x sm.x
      linarith only [h]
    have hopt_neg :
        -⟪F sk.x, sk.x - p⟫_ℝ ≤ f p - f sk.x - (L : ℝ)⁻¹ * ‖F sk.x‖ ^ 2 / 2 := by
      rw [show p - sk.x = -(sk.x - p) by abel, inner_neg_right] at hopt
      linarith only [hopt]
    have hinner_prev :
        ⟪F sk.x, sk.y - sk.x⟫_ℝ ≤
          f sm.x - f sk.x - (L : ℝ)⁻¹ * (‖F sk.x‖ ^ 2 + ‖F sm.x‖ ^ 2) / 2 := by
      rw [hyk,
        show sm.x - (L : ℝ)⁻¹ • F sm.x - sk.x =
          (sm.x - sk.x) - (L : ℝ)⁻¹ • F sm.x by abel,
        inner_sub_right, real_inner_smul_right]
      rw [norm_sub_sq_real] at hinterp_prev
      rw [real_inner_comm (F sk.x) (F sm.x)] at hinterp_prev
      linarith only [hinterp_prev]
    have hzk_inner :
        -2 * θ * ⟪F sk.x, sk.z - p⟫_ℝ =
          -2 * θ * ⟪F sk.x, sk.x - p⟫_ℝ +
            2 * θ * (θ - 1) * ⟪F sk.x, sk.y - sk.x⟫_ℝ := by
      have hdecomp : sk.z - p = (sk.x - p) - (θ - 1) • (sk.y - sk.x) := by
        rw [hzk]
        module
      rw [hdecomp, inner_sub_right, real_inner_smul_right]
      ring
    have hθ_rel : θ * (θ - 1) = ogmTheta m ^ 2 := by
      have h := ogmTheta_sq_sub_self m
      dsimp only [θ]
      linarith only [h]
    have h1 := mul_le_mul_of_nonneg_left hopt_neg (show 0 ≤ 2 * θ by linarith)
    have h2 := mul_le_mul_of_nonneg_left hinner_prev (show 0 ≤ 2 * θ * (θ - 1) by nlinarith)
    have hcomb := add_le_add h1 h2
    have hcomb' : -2 * θ * ⟪F sk.x, sk.z - p⟫_ℝ ≤
        2 * θ * (f p - f sk.x - (L : ℝ)⁻¹ * ‖F sk.x‖ ^ 2 / 2) +
          2 * θ * (θ - 1) * (f sm.x - f sk.x -
            (L : ℝ)⁻¹ * (‖F sk.x‖ ^ 2 + ‖F sm.x‖ ^ 2) / 2) := by
      rw [hzk_inner]
      linarith only [hcomb]
    have hstep := hnorm_step.le.trans (add_le_add hcomb' le_rfl)
    change 2 * θ ^ 2 * (f sk.x - f p - (L : ℝ)⁻¹ * ‖F sk.x‖ ^ 2 / 2) +
        (L : ℝ) / 2 * ‖(ogmIterate (L : ℝ) F x₀ (m + 2)).z - p‖ ^ 2 ≤
      2 * ogmTheta m ^ 2 * (f sm.x - f p - (L : ℝ)⁻¹ * ‖F sm.x‖ ^ 2 / 2) +
        (L : ℝ) / 2 * ‖sk.z - p‖ ^ 2
    nlinarith only [hstep,
      congrArg (fun t ↦ t * (f sm.x - f p)) hθ_rel,
      congrArg (fun t ↦ t * ((L : ℝ)⁻¹ * ‖F sm.x‖ ^ 2)) hθ_rel]

/-- **Sharp worst-case objective-gap bound for OGM.** On any real inner product space `H`,
the Kim–Fessler Optimized Gradient Method achieves
`f(ogmFinalPoint L F x₀ N) - f p ≤ L ‖x₀ - p‖² / (2 Θ_N²)` for every horizon `N : ℕ`.

This theorem differs from [taylor2017] Section 4.2 by proving the exact OGM rate via an explicit
estimate-sequence potential on arbitrary real inner product spaces without finite-dimension or
completeness assumptions. -/
@[main_result, cite taylor2017 "Section 4.2, Optimized Gradient Method worst-case bound"
  (relation := adapted)]
theorem ogm_worst_case_objective_gap_le
    {f : H → ℝ} {F : H → H} {L : NNReal} (hL : 0 < (L : ℝ))
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hLip : LipschitzWith L F) {p : H} (hp : F p = 0) (x₀ : H) (N : ℕ) :
    f (ogmFinalPoint (L : ℝ) F x₀ N) - f p ≤
      (L : ℝ) * ‖x₀ - p‖ ^ 2 / (2 * ogmLastTheta N ^ 2) := by
  have hLinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL
  have hLmul : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  cases N with
  | zero =>
    simp only [ogmFinalPoint, ogmLastTheta, one_pow, mul_one]
    have h := descentLemma convex_univ (mem_univ p) (mem_univ x₀)
      (fun z _ ↦ hF z) hLip.lipschitzOnWith
    rw [hp, inner_zero_left, add_zero] at h
    linarith only [h]
  | succ m =>
    have htel :
        2 * ogmTheta m ^ 2 * (f (ogmIterate (L : ℝ) F x₀ m).x - f p -
          (L : ℝ)⁻¹ * ‖F (ogmIterate (L : ℝ) F x₀ m).x‖ ^ 2 / 2) +
        (L : ℝ) / 2 * ‖(ogmIterate (L : ℝ) F x₀ (m + 1)).z - p‖ ^ 2 ≤
        (L : ℝ) / 2 * ‖x₀ - p‖ ^ 2 := by
      induction m with
      | zero =>
        simpa only [↓reduceIte] using ogm_lyapunov_step hL hf hF hLip hp x₀ 0
      | succ k ih =>
        have hstep := ogm_lyapunov_step hL hf hF hLip hp x₀ (k + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hstep
        exact hstep.trans ih
    set sm := ogmIterate (L : ℝ) F x₀ m
    set xN := ogmFinalPoint (L : ℝ) F x₀ (m + 1)
    set Θ := ogmLastTheta (m + 1)
    have hΘ_pos : 0 < Θ := ogmLastTheta_pos (m + 1)
    have hΘ_ge : 1 ≤ Θ := ogmLastTheta_ge_one (m + 1)
    have hΘ_rel : Θ * (Θ - 1) = 2 * ogmTheta m ^ 2 := by
      have h := ogmLastTheta_sq_sub_self m
      dsimp only [Θ]
      linarith only [h]
    set yN := sm.x - (L : ℝ)⁻¹ • F sm.x
    set zN := (ogmIterate (L : ℝ) F x₀ (m + 1)).z
    have hzN_eq : zN = Θ • xN - (Θ - 1) • yN := by
      have hxN : xN = (1 - Θ⁻¹) • yN + Θ⁻¹ • zN := rfl
      rw [hxN, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hΘ_pos.ne', one_smul]
      have hc : Θ * (1 - Θ⁻¹) = Θ - 1 := by field_simp [hΘ_pos.ne']
      rw [hc]
      abel
    have hopt : f p ≥ f xN + ⟪F xN, p - xN⟫_ℝ + (L : ℝ)⁻¹ * ‖F xN‖ ^ 2 / 2 := by
      have h := smoothConvex_interpolationInequality hf hF hLip hL xN p
      rw [hp, zero_sub, norm_neg] at h
      linarith only [h]
    have hopt_neg :
        -⟪F xN, xN - p⟫_ℝ ≤ f p - f xN - (L : ℝ)⁻¹ * ‖F xN‖ ^ 2 / 2 := by
      rw [show p - xN = -(xN - p) by abel, inner_neg_right] at hopt
      linarith only [hopt]
    have hinterp_prev :
        f sm.x ≥ f xN + ⟪F xN, sm.x - xN⟫_ℝ +
          (L : ℝ)⁻¹ * ‖F sm.x - F xN‖ ^ 2 / 2 := by
      have h := smoothConvex_interpolationInequality hf hF hLip hL xN sm.x
      linarith only [h]
    have hinner_prev :
        ⟪F xN, yN - xN⟫_ℝ ≤
          f sm.x - f xN - (L : ℝ)⁻¹ * (‖F xN‖ ^ 2 + ‖F sm.x‖ ^ 2) / 2 := by
      rw [show yN - xN = (sm.x - xN) - (L : ℝ)⁻¹ • F sm.x by dsimp [yN]; abel,
        inner_sub_right, real_inner_smul_right]
      rw [norm_sub_sq_real] at hinterp_prev
      rw [real_inner_comm (F xN) (F sm.x)] at hinterp_prev
      linarith only [hinterp_prev]
    have hsq_final :
        (L : ℝ) / 2 * ‖zN - (Θ * (L : ℝ)⁻¹) • F xN - p‖ ^ 2 -
          (L : ℝ) / 2 * ‖zN - p‖ ^ 2 =
        -Θ * ⟪F xN, zN - p⟫_ℝ + Θ ^ 2 * (L : ℝ)⁻¹ * ‖F xN‖ ^ 2 / 2 := by
      rw [show zN - (Θ * (L : ℝ)⁻¹) • F xN - p =
          (zN - p) - (Θ * (L : ℝ)⁻¹) • F xN by abel,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm (zN - p) (F xN),
        norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ Θ * (L : ℝ)⁻¹), mul_pow]
      field_simp [hL.ne']
      ring
    have hz_inner :
        -Θ * ⟪F xN, zN - p⟫_ℝ =
          -Θ * ⟪F xN, xN - p⟫_ℝ + Θ * (Θ - 1) * ⟪F xN, yN - xN⟫_ℝ := by
      have hdecomp : zN - p = (xN - p) - (Θ - 1) • (yN - xN) := by
        rw [hzN_eq]
        module
      rw [hdecomp, inner_sub_right, real_inner_smul_right]
      ring
    have h1 := mul_le_mul_of_nonneg_left hopt_neg hΘ_pos.le
    have h2 := mul_le_mul_of_nonneg_left hinner_prev (show 0 ≤ Θ * (Θ - 1) by nlinarith)
    have hcomb := add_le_add h1 h2
    have hcomb' : -Θ * ⟪F xN, zN - p⟫_ℝ ≤
        Θ * (f p - f xN - (L : ℝ)⁻¹ * ‖F xN‖ ^ 2 / 2) +
          Θ * (Θ - 1) * (f sm.x - f xN -
            (L : ℝ)⁻¹ * (‖F xN‖ ^ 2 + ‖F sm.x‖ ^ 2) / 2) := by
      rw [hz_inner]
      linarith only [hcomb]
    have hnn :
        0 ≤ (L : ℝ) / 2 * ‖zN - (Θ * (L : ℝ)⁻¹) • F xN - p‖ ^ 2 := by positivity
    have hfinal : Θ ^ 2 * (f xN - f p) ≤
        2 * ogmTheta m ^ 2 * (f sm.x - f p - (L : ℝ)⁻¹ * ‖F sm.x‖ ^ 2 / 2) +
        (L : ℝ) / 2 * ‖zN - p‖ ^ 2 := by
      nlinarith only [hsq_final, hcomb', hnn,
        congrArg (fun t ↦ t * (f sm.x - f p)) hΘ_rel,
        congrArg (fun t ↦ t * ((L : ℝ)⁻¹ * ‖F sm.x‖ ^ 2)) hΘ_rel]
    have hbound : Θ ^ 2 * (f xN - f p) ≤ (L : ℝ) / 2 * ‖x₀ - p‖ ^ 2 := hfinal.trans htel
    apply (le_div_iff₀ (by positivity : 0 < 2 * Θ ^ 2)).mpr
    linarith only [hbound]

/-- **Explicit `L R² / (N + 1)²` OGM objective-gap rate** (twice as fast as standard Nesterov
FGM) on any real inner product space `H`. -/
@[main_result, folklore]
theorem ogm_inv_sq_rate
    {f : H → ℝ} {F : H → H} {L : NNReal} (hL : 0 < (L : ℝ))
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hLip : LipschitzWith L F) {p : H} (hp : F p = 0) (x₀ : H) (N : ℕ) :
    f (ogmFinalPoint (L : ℝ) F x₀ N) - f p ≤
      (L : ℝ) * ‖x₀ - p‖ ^ 2 / ((N : ℝ) + 1) ^ 2 := by
  have h1 := ogm_worst_case_objective_gap_le hL hf hF hLip hp x₀ N
  have hgap_nn : 0 ≤ (L : ℝ) * ‖x₀ - p‖ ^ 2 := by positivity
  have hden := two_mul_ogmLastTheta_sq_ge N
  exact h1.trans (div_le_div_of_nonneg_left hgap_nn (by positivity) hden)

/-- **Accelerated last-iterate gradient-norm bound for OGM.** Combining the exact OGM
objective-gap bound with `‖F(x)‖² ≤ 2 L (f(x) - f p)` gives
`‖F(x_N)‖² ≤ L² ‖x₀ - p‖² / Θ_N²` on any real inner product space `H`. -/
@[main_result, folklore]
theorem ogm_last_iterate_grad_norm_sq_le
    {f : H → ℝ} {F : H → H} {L : NNReal} (hL : 0 < (L : ℝ))
    (hf : ConvexOn ℝ univ f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hLip : LipschitzWith L F) {p : H} (hp : F p = 0) (x₀ : H) (N : ℕ) :
    ‖F (ogmFinalPoint (L : ℝ) F x₀ N)‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ‖x₀ - p‖ ^ 2 / ogmLastTheta N ^ 2 := by
  set xN := ogmFinalPoint (L : ℝ) F x₀ N
  have hinterp := smoothConvex_interpolationInequality hf hF hLip hL p xN
  rw [hp, inner_zero_left, sub_zero] at hinterp
  have hgrad : ‖F xN‖ ^ 2 ≤ 2 * (L : ℝ) * (f xN - f p) := by
    have hm := mul_le_mul_of_nonneg_left hinterp (show 0 ≤ 2 * (L : ℝ) by positivity)
    have hmul : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    nlinarith only [hm, congrArg (fun t ↦ t * ‖F xN‖ ^ 2) hmul]
  have hobj := ogm_worst_case_objective_gap_le hL hf hF hLip hp x₀ N
  have hmul_obj := mul_le_mul_of_nonneg_left hobj (show 0 ≤ 2 * (L : ℝ) by positivity)
  have hΘ_pos : 0 < ogmLastTheta N := ogmLastTheta_pos N
  have hsimpl :
      2 * (L : ℝ) * ((L : ℝ) * ‖x₀ - p‖ ^ 2 / (2 * ogmLastTheta N ^ 2)) =
        (L : ℝ) ^ 2 * ‖x₀ - p‖ ^ 2 / ogmLastTheta N ^ 2 := by
    field_simp [hΘ_pos.ne']
  rw [hsimpl] at hmul_obj
  exact hgrad.trans hmul_obj

/-- **Exact one-step tightness witness for OGM.** The one-dimensional quadratic
`f(x) = (L / 2) x²` attains `f(x_1) - f(0) = L R² / (2 Θ_1²) = L R² / 8` and
`‖F(x_1)‖² = L² R² / Θ_1² = L² R² / 4` identically. -/
@[main_result, folklore]
theorem ogm_one_step_exact_worst_case {L : NNReal} (hL : 0 < (L : ℝ)) (R : ℝ) :
    let f : ℝ → ℝ := fun z ↦ (L : ℝ) / 2 * z ^ 2
    let F : ℝ → ℝ := fun z ↦ (L : ℝ) * z
    ConvexOn ℝ univ f ∧
    (∀ z, HasFDerivAt f (innerSL ℝ (F z)) z) ∧
    LipschitzWith L F ∧ F 0 = 0 ∧
    f (ogmFinalPoint (L : ℝ) F R 1) - f 0 =
      (L : ℝ) * ‖R - 0‖ ^ 2 / (2 * ogmLastTheta 1 ^ 2) ∧
    ‖F (ogmFinalPoint (L : ℝ) F R 1)‖ ^ 2 =
      (L : ℝ) ^ 2 * ‖R - 0‖ ^ 2 / ogmLastTheta 1 ^ 2 := by
  dsimp only
  have hΘ1 : ogmLastTheta 1 = 2 := by
    have hdef : ogmLastTheta 1 = (1 + Real.sqrt (1 + 8 * ogmTheta 0 ^ 2)) / 2 := rfl
    have hθ0 : ogmTheta 0 = 1 := rfl
    rw [hdef, hθ0, show (1 : ℝ) + 8 * 1 ^ 2 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hx1 : ogmFinalPoint (L : ℝ) (fun z ↦ (L : ℝ) * z) R 1 = -R / 2 := by
    simp only [ogmFinalPoint, ogmIterate, ogmTheta, hΘ1, smul_eq_mul]
    field_simp [hL.ne']
    ring
  refine ⟨⟨convex_univ, ?_⟩, ?_, ?_, by simp, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    have hb_eq : b = 1 - a := by linarith only [hab]
    subst hb_eq
    simp only [smul_eq_mul]
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hL.le (sq_nonneg (x - y)))]
  · intro z
    have hd := (hasDerivAt_pow 2 z).const_mul ((L : ℝ) / 2)
    exact (hd.congr_deriv (by norm_num; ring)).hasFDerivAt
  · intro x y
    simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hL.le,
      ENNReal.ofReal_mul hL.le, ENNReal.ofReal_coe_nnreal, le_refl]
  · rw [hx1, hΘ1]
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  · rw [hx1, hΘ1]
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]
    ring

end OGMIteration

end OptimizationDynamics
