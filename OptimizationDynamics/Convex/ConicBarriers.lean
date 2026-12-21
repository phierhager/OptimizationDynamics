/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.SelfConcordant
public import OptimizationDynamics.Convex.Semidefinite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Meta.Provenance

/-!
# Self-concordant barriers for second-order and semidefinite cones (`5.06`)

Proves self-concordance and exact barrier parameters `ν` in the repository's native
`IsSelfConcordantBarrier` interface (`SelfConcordant.lean`):

* **Hilbert Lorentz (SOCP) barrier (`ν = 2`)**: for any real inner product space `H`
  (including infinite-dimensional Hilbert spaces), `F(t, x) = -log(t² - ‖x‖²)` is a
  `2`-self-concordant barrier on `interior (secondOrderCone H) = {(t, x) | ‖x‖ < t}`
  (`lorentzBarrier_isSelfConcordantBarrier`). The proof uses an explicit isometric Lorentz boost
  reducing any interior point to `(1, 0)` without finite dimensionality.
* **Symmetric PSD (SDP) log-det barrier (`ν = |n|`)**: on the Frobenius Hilbert space
  `SymMatrix n` (`[Fintype n] [DecidableEq n]`), `F(X) = -log(det X)` is a
  `(Fintype.card n)`-self-concordant barrier on `{X | X.val.PosDef}`
  (`logDetBarrier_isSelfConcordantBarrier`). Derivative identities use an elementary
  factorization Jacobi formula and inverse differentiation; self-concordance and the `ν = |n|`
  bound follow directly from spectral square-root congruence and Frobenius submultiplicativity.
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace OptimizationDynamics.ConvexDuality

section LorentzBarrier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Minkowski bilinear form `⟨(t₁, x₁), (t₂, x₂)⟩_J = t₁ t₂ - ⟪x₁, x₂⟫` on
`WithLp 2 (ℝ × H)`. -/
def lorentzInner (z w : WithLp 2 (ℝ × H)) : ℝ :=
  (WithLp.ofLp z).1 * (WithLp.ofLp w).1 - ⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫_ℝ

/-- The Lorentz reflection involution `J (t, x) = (t, -x)` on `WithLp 2 (ℝ × H)`. -/
def lorentzFlip (z : WithLp 2 (ℝ × H)) : WithLp 2 (ℝ × H) :=
  WithLp.toLp 2 ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)

/-- Open interior of the second-order cone `{(t, x) ∈ ℝ × H | ‖x‖ < t}`. -/
def lorentzOpenCone (H : Type*) [NormedAddCommGroup H] :
    Set (WithLp 2 (ℝ × H)) :=
  {z | ‖(WithLp.ofLp z).2‖ < (WithLp.ofLp z).1}

lemma inner_lorentzFlip (z w : WithLp 2 (ℝ × H)) :
    ⟪lorentzFlip z, w⟫_ℝ = lorentzInner z w := by
  rw [WithLp.prod_inner_apply]
  simp only [lorentzFlip, lorentzInner, RCLike.inner_apply, conj_trivial, inner_neg_left]
  ring

lemma lorentzInner_comm (z w : WithLp 2 (ℝ × H)) :
    lorentzInner z w = lorentzInner w z := by
  simp only [lorentzInner, mul_comm, real_inner_comm]

lemma lorentzInner_self (z : WithLp 2 (ℝ × H)) :
    lorentzInner z z = (WithLp.ofLp z).1 ^ 2 - ‖(WithLp.ofLp z).2‖ ^ 2 := by
  simp only [lorentzInner, sq, real_inner_self_eq_norm_mul_norm]

lemma lorentzInner_pos_of_mem {z : WithLp 2 (ℝ × H)} (hz : z ∈ lorentzOpenCone H) :
    0 < lorentzInner z z := by
  rw [lorentzInner_self]
  have hz' : ‖(WithLp.ofLp z).2‖ < (WithLp.ofLp z).1 := hz
  have ht : 0 < (WithLp.ofLp z).1 := (norm_nonneg _).trans_lt hz'
  nlinarith [norm_nonneg (WithLp.ofLp z).2]

lemma convex_lorentzOpenCone : Convex ℝ (lorentzOpenCone H) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change ‖a • (WithLp.ofLp z₁).2 + b • (WithLp.ofLp z₂).2‖ <
    a * (WithLp.ofLp z₁).1 + b * (WithLp.ofLp z₂).1
  calc ‖a • (WithLp.ofLp z₁).2 + b • (WithLp.ofLp z₂).2‖
      ≤ ‖a • (WithLp.ofLp z₁).2‖ + ‖b • (WithLp.ofLp z₂).2‖ := norm_add_le _ _
    _ = a * ‖(WithLp.ofLp z₁).2‖ + b * ‖(WithLp.ofLp z₂).2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * (WithLp.ofLp z₁).1 + b * (WithLp.ofLp z₂).1 := by
        rcases ha.eq_or_lt with rfl | ha0
        · have hb1 : b = 1 := by linarith
          simpa [lorentzOpenCone, hb1] using hz₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha0)
            (mul_le_mul_of_nonneg_left hz₂.le hb)

lemma lorentzInner_add_left (z₁ z₂ w : WithLp 2 (ℝ × H)) :
    lorentzInner (z₁ + z₂) w = lorentzInner z₁ w + lorentzInner z₂ w := by
  simp only [lorentzInner, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

lemma lorentzInner_add_right (z w₁ w₂ : WithLp 2 (ℝ × H)) :
    lorentzInner z (w₁ + w₂) = lorentzInner z w₁ + lorentzInner z w₂ := by
  rw [lorentzInner_comm, lorentzInner_add_left, lorentzInner_comm, lorentzInner_comm w₂ z]

lemma lorentzInner_smul_left (a : ℝ) (z w : WithLp 2 (ℝ × H)) :
    lorentzInner (a • z) w = a * lorentzInner z w := by
  simp only [lorentzInner, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_left]
  ring

lemma lorentzInner_smul_right (a : ℝ) (z w : WithLp 2 (ℝ × H)) :
    lorentzInner z (a • w) = a * lorentzInner z w := by
  rw [lorentzInner_comm, lorentzInner_smul_left, lorentzInner_comm]

/-- Key Lorentz Cauchy–Schwarz inequality: for `z` in the open Lorentz cone and any `w`,
`lorentzInner z w ^ 2 ≥ lorentzInner z z * lorentzInner w w`. -/
lemma lorentz_discriminant_nonneg {z : WithLp 2 (ℝ × H)} (hz : z ∈ lorentzOpenCone H)
    (w : WithLp 2 (ℝ × H)) :
    0 ≤ lorentzInner z w ^ 2 - lorentzInner z z * lorentzInner w w := by
  dsimp only [lorentzInner]
  set t := (WithLp.ofLp z).1
  set x := (WithLp.ofLp z).2
  set τ := (WithLp.ofLp w).1
  set v := (WithLp.ofLp w).2
  have hz' : ‖x‖ < t := hz
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    rw [hx0, inner_zero_left, inner_zero_left]
    nlinarith [sq_nonneg (t * ‖v‖), real_inner_self_eq_norm_sq v]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hcs : 0 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 := by
      have h1 : |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2
      linarith
    have hs : 0 < t ^ 2 - ‖x‖ ^ 2 := by
      have ht : 0 < t := (norm_nonneg x).trans_lt hz'
      nlinarith [norm_nonneg x]
    have hid : ‖x‖ ^ 2 * ((t * τ - ⟪x, v⟫_ℝ) ^ 2 - (t ^ 2 - ‖x‖ ^ 2) * (τ ^ 2 - ‖v‖ ^ 2)) =
        (‖x‖ ^ 2 * τ - t * ⟪x, v⟫_ℝ) ^ 2 +
          (t ^ 2 - ‖x‖ ^ 2) * (‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2) := by
      ring
    have hrhs : 0 ≤ (‖x‖ ^ 2 * τ - t * ⟪x, v⟫_ℝ) ^ 2 +
        (t ^ 2 - ‖x‖ ^ 2) * (‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg hs.le hcs)
    have hgoal : 0 ≤ (t * τ - ⟪x, v⟫_ℝ) ^ 2 - (t ^ 2 - ‖x‖ ^ 2) * (τ ^ 2 - ‖v‖ ^ 2) :=
      nonneg_of_mul_nonneg_right (hid ▸ hrhs) (sq_pos_of_pos hx_pos)
    simpa only [sq, real_inner_self_eq_norm_mul_norm] using hgoal

/-- Explicit Lorentz boost mapping `(1, 0)` to `u = (a, p)` when `a² - ‖p‖² = 1` and `a > 0`. -/
private noncomputable def lorentzBoost (a : ℝ) (p : H) (w : WithLp 2 (ℝ × H)) :
    WithLp 2 (ℝ × H) :=
  let τ := (WithLp.ofLp w).1
  let y := (WithLp.ofLp w).2
  WithLp.toLp 2 (a * τ + ⟪p, y⟫_ℝ, τ • p + y + (⟪p, y⟫_ℝ / (a + 1)) • p)

private lemma lorentzBoost_isometry {a : ℝ} {p : H} (ha : 0 < a) (hunit : a ^ 2 - ‖p‖ ^ 2 = 1)
    (w₁ w₂ : WithLp 2 (ℝ × H)) :
    lorentzInner (lorentzBoost a p w₁) (lorentzBoost a p w₂) = lorentzInner w₁ w₂ := by
  set τ₁ := (WithLp.ofLp w₁).1
  set y₁ := (WithLp.ofLp w₁).2
  set τ₂ := (WithLp.ofLp w₂).1
  set y₂ := (WithLp.ofLp w₂).2
  have ha1 : a + 1 ≠ 0 := by linarith
  have hpp : ⟪p, p⟫_ℝ = a ^ 2 - 1 := by
    rw [real_inner_self_eq_norm_sq]; linarith
  simp only [lorentzInner, lorentzBoost, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hpp]
  rw [real_inner_comm (WithLp.ofLp w₁).2 p, real_inner_comm (WithLp.ofLp w₂).2 p]
  field_simp [ha1]
  ring

private lemma lorentzBoost_inv_apply {a : ℝ} {p : H} (ha : 0 < a) (hunit : a ^ 2 - ‖p‖ ^ 2 = 1)
    (w : WithLp 2 (ℝ × H)) :
    lorentzBoost a p (lorentzBoost a (-p) w) = w := by
  set τ := (WithLp.ofLp w).1
  set y := (WithLp.ofLp w).2
  have ha1 : a + 1 ≠ 0 := by linarith
  have hpp : ⟪p, p⟫_ℝ = a ^ 2 - 1 := by
    rw [real_inner_self_eq_norm_sq]; linarith
  apply WithLp.ofLp_injective
  ext
  · simp only [lorentzBoost, inner_neg_left, inner_add_right, real_inner_smul_right, hpp,
      smul_neg, inner_neg_right]
    field_simp [ha1]
    ring
  · simp only [lorentzBoost, inner_neg_left, inner_add_right, real_inner_smul_right, hpp,
      smul_neg, inner_neg_right]
    have hcoef1 : (a * (WithLp.ofLp w).1 + -⟪p, (WithLp.ofLp w).2⟫_ℝ) - (WithLp.ofLp w).1 -
        (-(⟪p, (WithLp.ofLp w).2⟫_ℝ) / (a + 1)) +
        (-((WithLp.ofLp w).1 * (a ^ 2 - 1)) + ⟪p, (WithLp.ofLp w).2⟫_ℝ +
          -(-(⟪p, (WithLp.ofLp w).2⟫_ℝ) / (a + 1) * (a ^ 2 - 1))) / (a + 1) = 0 := by
      field_simp [ha1]; ring
    calc (a * (WithLp.ofLp w).1 + -⟪p, (WithLp.ofLp w).2⟫_ℝ) • p +
          (-((WithLp.ofLp w).1 • p) + (WithLp.ofLp w).2 +
            -((-(⟪p, (WithLp.ofLp w).2⟫_ℝ) / (a + 1)) • p)) +
          ((-((WithLp.ofLp w).1 * (a ^ 2 - 1)) + ⟪p, (WithLp.ofLp w).2⟫_ℝ +
            -(-(⟪p, (WithLp.ofLp w).2⟫_ℝ) / (a + 1) * (a ^ 2 - 1))) / (a + 1)) • p
        = (WithLp.ofLp w).2 + ((a * (WithLp.ofLp w).1 + -⟪p, (WithLp.ofLp w).2⟫_ℝ) -
            (WithLp.ofLp w).1 - (-(⟪p, (WithLp.ofLp w).2⟫_ℝ) / (a + 1)) +
            (-((WithLp.ofLp w).1 * (a ^ 2 - 1)) + ⟪p, (WithLp.ofLp w).2⟫_ℝ +
              -(-(⟪p, (WithLp.ofLp w).2⟫_ℝ) / (a + 1) * (a ^ 2 - 1))) / (a + 1)) • p := by
          module
      _ = (WithLp.ofLp w).2 := by rw [hcoef1, zero_smul, add_zero]

/-- Barrier function `F(t, x) = -log(t² - ‖x‖²)` on the open Lorentz cone. -/
noncomputable def lorentzBarrier (z : WithLp 2 (ℝ × H)) : ℝ :=
  -Real.log (lorentzInner z z)

/-- Gradient of `lorentzBarrier` in `WithLp 2 (ℝ × H)`. -/
noncomputable def lorentzBarrierGrad (z : WithLp 2 (ℝ × H)) : WithLp 2 (ℝ × H) :=
  (-(2 / lorentzInner z z)) • lorentzFlip z

/-- Hessian operator of `lorentzBarrier` at `z`. -/
noncomputable def lorentzBarrierHess (z : WithLp 2 (ℝ × H)) :
    WithLp 2 (ℝ × H) →L[ℝ] WithLp 2 (ℝ × H) :=
  let s := lorentzInner z z
  let flipL : WithLp 2 (ℝ × H) →L[ℝ] WithLp 2 (ℝ × H) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × H)).symm.toLinearMap.comp
      ((LinearMap.fst ℝ ℝ H).prod (-(LinearMap.snd ℝ ℝ H))) |>.comp
        (WithLp.linearEquiv 2 ℝ (ℝ × H)).toLinearMap |>.mkContinuous 1 fun w ↦ by
          rw [one_mul]
          have hsq : ‖WithLp.toLp 2 ((WithLp.ofLp w).1, -(WithLp.ofLp w).2)‖ ^ 2 = ‖w‖ ^ 2 := by
            simp [WithLp.prod_norm_sq_eq_of_L2]
          exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le
  let lzL : WithLp 2 (ℝ × H) →L[ℝ] ℝ := innerSL ℝ (lorentzFlip z)
  (4 / s ^ 2) • (lzL.smulRight (lorentzFlip z)) - (2 / s) • flipL

/-- Third directional derivative of `lorentzBarrier` at `z`. -/
noncomputable def lorentzBarrierD3 (z h v _w : WithLp 2 (ℝ × H)) : ℝ :=
  let s := lorentzInner z z
  let bh := lorentzInner z h
  let bv := lorentzInner z v
  let chv := lorentzInner h v
  let cv := lorentzInner v v
  (-16 * bh * bv ^ 2 + 8 * s * bv * chv + 4 * s * bh * cv) / s ^ 3

lemma lorentzBarrierHess_apply (z w : WithLp 2 (ℝ × H)) :
    lorentzBarrierHess z w =
      (4 * lorentzInner z w / lorentzInner z z ^ 2) • lorentzFlip z -
        (2 / lorentzInner z z) • lorentzFlip w := by
  simp only [lorentzBarrierHess, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_lorentzFlip]
  have hflip : ((WithLp.linearEquiv 2 ℝ (ℝ × H)).symm.toLinearMap.comp
      ((LinearMap.fst ℝ ℝ H).prod (-(LinearMap.snd ℝ ℝ H))) |>.comp
        (WithLp.linearEquiv 2 ℝ (ℝ × H)).toLinearMap |>.mkContinuous 1 fun u ↦ by
          rw [one_mul]
          have hsq : ‖WithLp.toLp 2 ((WithLp.ofLp u).1, -(WithLp.ofLp u).2)‖ ^ 2 = ‖u‖ ^ 2 := by
            simp [WithLp.prod_norm_sq_eq_of_L2]
          exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le) w = lorentzFlip w := rfl
  rw [hflip, smul_smul, show (4 / lorentzInner z z ^ 2) * lorentzInner z w =
    4 * lorentzInner z w / lorentzInner z z ^ 2 by ring]

lemma lorentzBarrierHess_inner (z w v : WithLp 2 (ℝ × H)) :
    ⟪lorentzBarrierHess z w, v⟫_ℝ =
      (4 * lorentzInner z w * lorentzInner z v - 2 * lorentzInner z z * lorentzInner w v) /
        lorentzInner z z ^ 2 := by
  rw [lorentzBarrierHess_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_lorentzFlip, inner_lorentzFlip]
  by_cases h0 : lorentzInner z z = 0
  · simp [h0]
  · field_simp [h0]

/-- Third-derivative self-concordance bound for the Lorentz barrier, proved via an explicit
isometric Lorentz boost reducing `z` to `r • (1, 0)`. -/
private lemma lorentzBarrier_d3_bound {z : WithLp 2 (ℝ × H)} (hz : z ∈ lorentzOpenCone H)
    (h v : WithLp 2 (ℝ × H)) :
    |lorentzBarrierD3 z h v v| ≤
      2 * localNorm (lorentzBarrierHess z) h * localNormSq (lorentzBarrierHess z) v := by
  have hs_pos : 0 < lorentzInner z z := lorentzInner_pos_of_mem hz
  set r := Real.sqrt (lorentzInner z z)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = lorentzInner z z := Real.sq_sqrt hs_pos.le
  set a := (WithLp.ofLp z).1 / r
  set p := r⁻¹ • (WithLp.ofLp z).2
  have ha_pos : 0 < a := div_pos ((norm_nonneg _).trans_lt hz) hr_pos
  have hunit : a ^ 2 - ‖p‖ ^ 2 = 1 := by
    simp only [a, p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have : lorentzInner z z = (WithLp.ofLp z).1 ^ 2 - ‖(WithLp.ofLp z).2‖ ^ 2 :=
      lorentzInner_self z
    field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  set h' := lorentzBoost a (-p) h
  set v' := lorentzBoost a (-p) v
  have hB_h : lorentzBoost a p h' = h := lorentzBoost_inv_apply ha_pos hunit h
  have hB_v : lorentzBoost a p v' = v := lorentzBoost_inv_apply ha_pos hunit v
  have hz_eq : z = r • lorentzBoost a p (WithLp.toLp 2 (1, (0 : H))) := by
    apply WithLp.ofLp_injective
    ext
    · simp [lorentzBoost, a, mul_div_cancel₀ _ hr_pos.ne']
    · simp [lorentzBoost, p, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  have hbh : lorentzInner z h = r * (WithLp.ofLp h').1 := by
    conv_lhs => rw [hz_eq, ← hB_h]
    rw [lorentzInner_smul_left, lorentzBoost_isometry ha_pos hunit]
    simp [lorentzInner]
  have hbv : lorentzInner z v = r * (WithLp.ofLp v').1 := by
    conv_lhs => rw [hz_eq, ← hB_v]
    rw [lorentzInner_smul_left, lorentzBoost_isometry ha_pos hunit]
    simp [lorentzInner]
  have hchh : lorentzInner h h = (WithLp.ofLp h').1 ^ 2 - ‖(WithLp.ofLp h').2‖ ^ 2 := by
    conv_lhs => rw [← hB_h]
    rw [lorentzBoost_isometry ha_pos hunit, lorentzInner_self]
  have hcvv : lorentzInner v v = (WithLp.ofLp v').1 ^ 2 - ‖(WithLp.ofLp v').2‖ ^ 2 := by
    conv_lhs => rw [← hB_v]
    rw [lorentzBoost_isometry ha_pos hunit, lorentzInner_self]
  have hchv : lorentzInner h v =
      (WithLp.ofLp h').1 * (WithLp.ofLp v').1 -
        ⟪(WithLp.ofLp h').2, (WithLp.ofLp v').2⟫_ℝ := by
    conv_lhs => rw [← hB_h, ← hB_v]
    rw [lorentzBoost_isometry ha_pos hunit]; rfl
  set τh := (WithLp.ofLp h').1
  set yh := (WithLp.ofLp h').2
  set τv := (WithLp.ofLp v').1
  set yv := (WithLp.ofLp v').2
  have hNh_sq : localNormSq (lorentzBarrierHess z) h = 2 * (τh ^ 2 + ‖yh‖ ^ 2) / r ^ 2 := by
    change ⟪lorentzBarrierHess z h, h⟫_ℝ = _
    rw [lorentzBarrierHess_inner, hbh, hchh, ← hr_sq]
    field_simp [hr_pos.ne']; ring
  have hNv_sq : localNormSq (lorentzBarrierHess z) v = 2 * (τv ^ 2 + ‖yv‖ ^ 2) / r ^ 2 := by
    change ⟪lorentzBarrierHess z v, v⟫_ℝ = _
    rw [lorentzBarrierHess_inner, hbv, hcvv, ← hr_sq]
    field_simp [hr_pos.ne']; ring
  have hD3_eq : lorentzBarrierD3 z h v v =
      -4 * (τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ) / r ^ 3 := by
    dsimp [lorentzBarrierD3]
    rw [hbh, hbv, hchv, hcvv, ← hr_sq]
    field_simp [hr_pos.ne']; ring
  rw [hD3_eq, abs_div, abs_of_pos (pow_pos hr_pos 3), abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hcore : |τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ| ≤
      Real.sqrt (2 * (τh ^ 2 + ‖yh‖ ^ 2)) * (τv ^ 2 + ‖yv‖ ^ 2) := by
    have hsq : |τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ| ^ 2 ≤
        (Real.sqrt (2 * (τh ^ 2 + ‖yh‖ ^ 2)) * (τv ^ 2 + ‖yv‖ ^ 2)) ^ 2 := by
      have hrt : Real.sqrt (2 * (τh ^ 2 + ‖yh‖ ^ 2)) ^ 2 = 2 * (τh ^ 2 + ‖yh‖ ^ 2) :=
        Real.sq_sqrt (by positivity)
      rw [mul_pow, hrt]
      have htri : |τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ| ≤
          |τh| * (τv ^ 2 + ‖yv‖ ^ 2) + ‖yh‖ * (2 * |τv| * ‖yv‖) := by
        calc |τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ|
            ≤ |τh * (τv ^ 2 + ‖yv‖ ^ 2)| + |2 * τv * ⟪yh, yv⟫_ℝ| := abs_add_le _ _
          _ = |τh| * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * |τv| * |⟪yh, yv⟫_ℝ| := by
              have hnn : 0 ≤ τv ^ 2 + ‖yv‖ ^ 2 := by positivity
              simp only [abs_mul, abs_of_nonneg hnn,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |τh| * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * |τv| * (‖yh‖ * ‖yv‖) := by
              gcongr; exact abs_real_inner_le_norm yh yv
          _ = |τh| * (τv ^ 2 + ‖yv‖ ^ 2) + ‖yh‖ * (2 * |τv| * ‖yv‖) := by ring
      have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hcs : (|τh| * (τv ^ 2 + ‖yv‖ ^ 2) + ‖yh‖ * (2 * |τv| * ‖yv‖)) ^ 2 ≤
          (|τh| ^ 2 + ‖yh‖ ^ 2) * ((τv ^ 2 + ‖yv‖ ^ 2) ^ 2 + (2 * |τv| * ‖yv‖) ^ 2) := by
        nlinarith [sq_nonneg (|τh| * (2 * |τv| * ‖yv‖) - ‖yh‖ * (τv ^ 2 + ‖yv‖ ^ 2))]
      have hamgm : (2 * |τv| * ‖yv‖) ^ 2 ≤ (τv ^ 2 + ‖yv‖ ^ 2) ^ 2 := by
        have h1 : 2 * |τv| * ‖yv‖ ≤ τv ^ 2 + ‖yv‖ ^ 2 := by
          nlinarith [sq_nonneg (|τv| - ‖yv‖), sq_abs τv]
        exact pow_le_pow_left₀ (by positivity) h1 2
      rw [sq_abs] at hcs
      calc |τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ| ^ 2
          ≤ (τh ^ 2 + ‖yh‖ ^ 2) * ((τv ^ 2 + ‖yv‖ ^ 2) ^ 2 + (2 * |τv| * ‖yv‖) ^ 2) :=
            hpow.trans hcs
        _ ≤ (τh ^ 2 + ‖yh‖ ^ 2) * ((τv ^ 2 + ‖yv‖ ^ 2) ^ 2 + (τv ^ 2 + ‖yv‖ ^ 2) ^ 2) := by
            gcongr
        _ = 2 * (τh ^ 2 + ‖yh‖ ^ 2) * (τv ^ 2 + ‖yv‖ ^ 2) ^ 2 := by ring
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hNh_eq : localNorm (lorentzBarrierHess z) h =
      Real.sqrt (2 * (τh ^ 2 + ‖yh‖ ^ 2)) / r := by
    change Real.sqrt (localNormSq (lorentzBarrierHess z) h) = _
    rw [hNh_sq, Real.sqrt_div (by positivity), Real.sqrt_sq hr_pos.le]
  rw [hNh_eq, hNv_sq]
  calc 4 * |τh * (τv ^ 2 + ‖yv‖ ^ 2) + 2 * τv * ⟪yh, yv⟫_ℝ| / r ^ 3
      ≤ 4 * (Real.sqrt (2 * (τh ^ 2 + ‖yh‖ ^ 2)) * (τv ^ 2 + ‖yv‖ ^ 2)) / r ^ 3 := by
        gcongr
    _ = 2 * (Real.sqrt (2 * (τh ^ 2 + ‖yh‖ ^ 2)) / r) * (2 * (τv ^ 2 + ‖yv‖ ^ 2) / r ^ 2) := by
        field_simp [hr_pos.ne']; ring

/-- **The Lorentz barrier `-log(t² - ‖x‖²)` is a `2`-self-concordant barrier on the open
second-order cone `{(t, x) ∈ ℝ × H | ‖x‖ < t}` in any real inner product space `H` (`5.06`,
[nesterov1994], Proposition 5.4.3).** -/
@[main_result, cite nesterov1994 "Proposition 5.4.3, 2-self-concordant Lorentz cone barrier"
  (relation := exact)]
theorem lorentzBarrier_isSelfConcordantBarrier :
    IsSelfConcordantBarrier 2 (lorentzOpenCone H)
      lorentzBarrier lorentzBarrierGrad lorentzBarrierHess lorentzBarrierD3 := by
  have hhess_quad (z : WithLp 2 (ℝ × H)) (hz : z ∈ lorentzOpenCone H) (w : WithLp 2 (ℝ × H)) :
      ⟪lorentzBarrierHess z w, w⟫_ℝ =
        2 * (lorentzInner z w ^ 2 +
          (lorentzInner z w ^ 2 - lorentzInner z z * lorentzInner w w)) /
          lorentzInner z z ^ 2 := by
    rw [lorentzBarrierHess_inner]; ring
  refine ⟨by norm_num, ?_, ?_⟩
  · refine ⟨convex_lorentzOpenCone, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z _ u v
      rw [lorentzBarrierHess_inner, real_inner_comm, lorentzBarrierHess_inner,
        lorentzInner_comm v u]
      ring
    · intro z hz w
      rw [hhess_quad z hz w]
      have hs := lorentzInner_pos_of_mem hz
      have hd := lorentz_discriminant_nonneg hz w
      exact div_nonneg (by nlinarith [sq_nonneg (lorentzInner z w)]) (sq_nonneg _)
    · intro z hz w hw
      rw [hhess_quad z hz w]
      have hs := lorentzInner_pos_of_mem hz
      have hd := lorentz_discriminant_nonneg hz w
      refine div_pos ?_ (sq_pos_of_pos hs)
      by_contra hle
      push Not at hle
      have hb0 : lorentzInner z w = 0 := by nlinarith [sq_nonneg (lorentzInner z w)]
      have hd0 : lorentzInner z w ^ 2 - lorentzInner z z * lorentzInner w w = 0 := by
        nlinarith [sq_nonneg (lorentzInner z w)]
      rw [hb0] at hd0
      have hc0 : lorentzInner w w = 0 := by nlinarith
      rw [lorentzInner_self] at hc0
      have hτv : (WithLp.ofLp w).1 ^ 2 = ‖(WithLp.ofLp w).2‖ ^ 2 := by linarith
      have hτ_eq : |(WithLp.ofLp w).1| = ‖(WithLp.ofLp w).2‖ := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hτv]
      have hinner_eq : (WithLp.ofLp z).1 * (WithLp.ofLp w).1 =
          ⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫_ℝ :=
        sub_eq_zero.mp hb0
      have hz' : ‖(WithLp.ofLp z).2‖ < (WithLp.ofLp z).1 := hz
      have ht_pos : 0 < (WithLp.ofLp z).1 := (norm_nonneg _).trans_lt hz'
      have hbound : (WithLp.ofLp z).1 * |(WithLp.ofLp w).1| ≤
          ‖(WithLp.ofLp z).2‖ * |(WithLp.ofLp w).1| := by
        calc (WithLp.ofLp z).1 * |(WithLp.ofLp w).1|
            = |(WithLp.ofLp z).1 * (WithLp.ofLp w).1| := by
              rw [abs_mul, abs_of_pos ht_pos]
          _ = |⟪(WithLp.ofLp z).2, (WithLp.ofLp w).2⟫_ℝ| := by rw [hinner_eq]
          _ ≤ ‖(WithLp.ofLp z).2‖ * ‖(WithLp.ofLp w).2‖ := abs_real_inner_le_norm _ _
          _ = ‖(WithLp.ofLp z).2‖ * |(WithLp.ofLp w).1| := by rw [hτ_eq]
      have hτ0 : (WithLp.ofLp w).1 = 0 := by
        by_contra hne
        have hpos : 0 < |(WithLp.ofLp w).1| := abs_pos.mpr hne
        have hle' := le_of_mul_le_mul_right hbound hpos
        linarith
      have hv0 : (WithLp.ofLp w).2 = 0 := by
        rw [hτ0, abs_zero] at hτ_eq
        exact norm_eq_zero.mp hτ_eq.symm
      exact hw (WithLp.ofLp_injective 2 (Prod.ext hτ0 hv0))
    · intro z _ h t hzt
      have hs_pos : 0 < lorentzInner (z + t • h) (z + t • h) := lorentzInner_pos_of_mem hzt
      have hs_ne : lorentzInner (z + t • h) (z + t • h) ≠ 0 := hs_pos.ne'
      have hq_eq (u : ℝ) : lorentzInner (z + u • h) (z + u • h) =
          lorentzInner z z + 2 * u * lorentzInner z h + u ^ 2 * lorentzInner h h := by
        rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
          lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
          lorentzInner_smul_right, lorentzInner_comm h z]
        ring
      have hq_deriv : HasDerivAt (fun u : ℝ ↦ lorentzInner (z + u • h) (z + u • h))
          (2 * lorentzInner (z + t • h) h) t := by
        simp_rw [hq_eq]
        have hd : HasDerivAt
            (fun u : ℝ ↦ lorentzInner z z + 2 * u * lorentzInner z h + u ^ 2 * lorentzInner h h)
            (0 + 2 * 1 * lorentzInner z h + (2 * t) * lorentzInner h h) t :=
          (((hasDerivAt_const t _).fun_add
            (((hasDerivAt_const t 2).fun_mul (hasDerivAt_id t)).fun_mul
              (hasDerivAt_const t _))).fun_add
            (((hasDerivAt_id t).fun_pow 2).fun_mul (hasDerivAt_const t _))).congr_deriv
            (by dsimp; ring)
        refine hd.congr_deriv ?_
        rw [lorentzInner_add_left, lorentzInner_smul_left]
        ring
      refine ⟨?_, ?_⟩
      · refine (hq_deriv.log hs_ne).fun_neg.congr_deriv ?_
        have hg_ip : ⟪lorentzBarrierGrad (z + t • h), h⟫_ℝ =
            -(2 / lorentzInner (z + t • h) (z + t • h)) * lorentzInner (z + t • h) h := by
          dsimp only [lorentzBarrierGrad]
          rw [real_inner_smul_left, inner_lorentzFlip]
        rw [hg_ip]
        field_simp [hs_ne]
      · have hcoef : HasDerivAt (fun u : ℝ ↦ -(2 / lorentzInner (z + u • h) (z + u • h)))
            (4 * lorentzInner (z + t • h) h / lorentzInner (z + t • h) (z + t • h) ^ 2) t := by
          refine (((hasDerivAt_const t (2 : ℝ)).fun_div hq_deriv hs_ne).fun_neg).congr_deriv ?_
          field_simp [hs_ne]; ring
        have hflip : HasDerivAt (fun u : ℝ ↦ lorentzFlip (z + u • h)) (lorentzFlip h) t := by
          have heq (u : ℝ) : lorentzFlip (z + u • h) = lorentzFlip z + u • lorentzFlip h := by
            apply WithLp.ofLp_injective 2; ext
            · simp [lorentzFlip]
            · simp [lorentzFlip]; abel
          simp_rw [heq]
          exact ((hasDerivAt_const t (lorentzFlip z)).add
            ((hasDerivAt_id t).smul_const (lorentzFlip h))).congr_deriv (by simp)
        refine (hcoef.smul hflip).congr_deriv ?_
        rw [lorentzBarrierHess_apply, neg_smul, sub_eq_add_neg, add_comm]
    · intro z _ h v t hzt
      have hs_pos : 0 < lorentzInner (z + t • h) (z + t • h) := lorentzInner_pos_of_mem hzt
      have hs_ne : lorentzInner (z + t • h) (z + t • h) ≠ 0 := hs_pos.ne'
      have hs_deriv : HasDerivAt (fun u : ℝ ↦ lorentzInner (z + u • h) (z + u • h))
          (2 * lorentzInner (z + t • h) h) t := by
        have hq (u : ℝ) : lorentzInner (z + u • h) (z + u • h) =
            lorentzInner z z + 2 * u * lorentzInner z h + u ^ 2 * lorentzInner h h := by
          rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
            lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
            lorentzInner_smul_right, lorentzInner_comm h z]
          ring
        simp_rw [hq]
        refine (((hasDerivAt_const t _).fun_add
          (((hasDerivAt_const t 2).fun_mul (hasDerivAt_id t)).fun_mul
            (hasDerivAt_const t _))).fun_add
          (((hasDerivAt_id t).fun_pow 2).fun_mul (hasDerivAt_const t _))).congr_deriv ?_
        rw [lorentzInner_add_left, lorentzInner_smul_left]; dsimp; ring
      have hbv_deriv : HasDerivAt (fun u : ℝ ↦ lorentzInner (z + u • h) v)
          (lorentzInner h v) t := by
        have hlin (u : ℝ) : lorentzInner (z + u • h) v =
            lorentzInner z v + u * lorentzInner h v := by
          rw [lorentzInner_add_left, lorentzInner_smul_left]
        simp_rw [hlin]
        exact ((hasDerivAt_const t (lorentzInner z v)).fun_add
          ((hasDerivAt_id t).fun_mul (hasDerivAt_const t (lorentzInner h v)))).congr_deriv (by ring)
      have heq_fun (u : ℝ) : ⟪lorentzBarrierHess (z + u • h) v, v⟫_ℝ =
          (4 * lorentzInner (z + u • h) v ^ 2 -
            2 * lorentzInner (z + u • h) (z + u • h) * lorentzInner v v) /
            lorentzInner (z + u • h) (z + u • h) ^ 2 := by
        rw [lorentzBarrierHess_inner]; ring
      simp_rw [heq_fun]
      have hnum : HasDerivAt
          (fun u : ℝ ↦ 4 * lorentzInner (z + u • h) v ^ 2 -
            2 * lorentzInner (z + u • h) (z + u • h) * lorentzInner v v)
          (8 * lorentzInner (z + t • h) v * lorentzInner h v -
            4 * lorentzInner (z + t • h) h * lorentzInner v v) t := by
        refine (((hasDerivAt_const t 4).fun_mul (hbv_deriv.fun_pow 2)).fun_sub
          (((hasDerivAt_const t 2).fun_mul hs_deriv).fun_mul (hasDerivAt_const t _))).congr_deriv ?_
        ring
      have hden : HasDerivAt (fun u : ℝ ↦ lorentzInner (z + u • h) (z + u • h) ^ 2)
          (4 * lorentzInner (z + t • h) (z + t • h) * lorentzInner (z + t • h) h) t := by
        refine (hs_deriv.fun_pow 2).congr_deriv ?_; ring
      refine (hnum.fun_div hden (pow_ne_zero 2 hs_ne)).congr_deriv ?_
      dsimp [lorentzBarrierD3]
      field_simp [hs_ne]; ring
    · intro _ hz h v
      exact lorentzBarrier_d3_bound hz h v
  · intro z hz w
    have hs := lorentzInner_pos_of_mem hz
    have hd := lorentz_discriminant_nonneg hz w
    rw [hhess_quad z hz w]
    dsimp only [lorentzBarrierGrad]
    rw [real_inner_smul_left, inner_lorentzFlip]
    have hlhs : (-(2 / lorentzInner z z) * lorentzInner z w) ^ 2 =
        4 * lorentzInner z w ^ 2 / lorentzInner z z ^ 2 := by
      field_simp [hs.ne']; ring
    rw [hlhs]
    rw [show 2 * (2 * (lorentzInner z w ^ 2 + (lorentzInner z w ^ 2 -
        lorentzInner z z * lorentzInner w w)) / lorentzInner z z ^ 2) =
      (4 * lorentzInner z w ^ 2 + 4 * (lorentzInner z w ^ 2 -
        lorentzInner z z * lorentzInner w w)) / lorentzInner z z ^ 2 by ring]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hs)).mpr (by linarith)

end LorentzBarrier

section LogDetBarrier

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The open positive definite cone `{X ∈ SymMatrix n | X.val.PosDef}`. -/
def pdOpenCone (n : Type*) : Set (SymMatrix n) :=
  {X | X.val.PosDef}

omit [Fintype n] [DecidableEq n] in
lemma convex_pdOpenCone [Finite n] : Convex ℝ (pdOpenCone n) := by
  let _ := Fintype.ofFinite n
  intro A hA B hB a b ha hb hab
  rw [pdOpenCone, Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨(hA.1.smul (IsSelfAdjoint.all a)).add (hB.1.smul (IsSelfAdjoint.all b)), fun x hx ↦ ?_⟩
  simp only [SymMatrix.add_val, SymMatrix.smul_val, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial]
  have h1 := hA.2 hx
  have h2 := hB.2 hx
  simp only [star_trivial] at h1 h2
  rcases ha.eq_or_lt with rfl | ha0
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha0 h1) (mul_nonneg hb h2.le)

omit [DecidableEq n] in
/-- Frobenius norm submultiplicativity on real square matrices. -/
private lemma frob_norm_sq_mul_le (A B : Matrix n n ℝ) :
    (∑ i : n, ∑ j : n, (A * B) i j ^ 2) ≤
      (∑ i : n, ∑ k : n, A i k ^ 2) * (∑ k : n, ∑ j : n, B k j ^ 2) := by
  calc ∑ i : n, ∑ j : n, (A * B) i j ^ 2
      = ∑ i : n, ∑ j : n, (∑ k : n, A i k * B k j) ^ 2 := by
        simp only [Matrix.mul_apply]
    _ ≤ ∑ i : n, ∑ j : n, (∑ k : n, A i k ^ 2) * (∑ k : n, B k j ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = ∑ i : n, (∑ k : n, A i k ^ 2) * (∑ j : n, ∑ k : n, B k j ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    _ = (∑ i : n, ∑ k : n, A i k ^ 2) * (∑ k : n, ∑ j : n, B k j ^ 2) := by
        rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_comm

omit [DecidableEq n] in
/-- Cauchy–Schwarz inequality for Frobenius trace inner product. -/
private lemma abs_trace_mul_le_frob (A B : Matrix n n ℝ) :
    |(A * B).trace| ≤
      Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2) *
        Real.sqrt (∑ i : n, ∑ j : n, B i j ^ 2) := by
  have hsq : (A * B).trace ^ 2 ≤
      (∑ i : n, ∑ j : n, A i j ^ 2) * (∑ i : n, ∑ j : n, B i j ^ 2) := by
    have htr : (A * B).trace = ∑ p : n × n, A p.1 p.2 * B p.2 p.1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [htr]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun p : n × n ↦ A p.1 p.2) (fun p : n × n ↦ B p.2 p.1)
    have hA : ∑ p : n × n, A p.1 p.2 ^ 2 = ∑ i : n, ∑ j : n, A i j ^ 2 := by
      rw [Fintype.sum_prod_type]
    have hB : ∑ p : n × n, B p.2 p.1 ^ 2 = ∑ i : n, ∑ j : n, B i j ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rwa [hA, hB] at hcs
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2) *
      Real.sqrt (∑ i : n, ∑ j : n, B i j ^ 2) := by positivity
  have hsqA : Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2) ^ 2 = ∑ i : n, ∑ j : n, A i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsqB : Real.sqrt (∑ i : n, ∑ j : n, B i j ^ 2) ^ 2 = ∑ i : n, ∑ j : n, B i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp (by
    rw [sq_abs, mul_pow, hsqA, hsqB]
    exact hsq)

/-- The inverse of a real symmetric matrix is symmetric. -/
lemma isSymm_inv {X : Matrix n n ℝ} (hX : X.IsSymm) : X⁻¹.IsSymm := by
  change X⁻¹ᵀ = X⁻¹
  rw [Matrix.transpose_nonsing_inv, hX.eq]

/-- Symmetrized inverse map `X⁻¹` on `SymMatrix n`. -/
noncomputable def symInv (X : SymMatrix n) : SymMatrix n :=
  ⟨X.val⁻¹, isSymm_inv X.symm⟩

/-- Log-determinant barrier `F(X) = -log(det X)` on `SymMatrix n`. -/
noncomputable def logDetBarrier (X : SymMatrix n) : ℝ :=
  -Real.log X.val.det

/-- Gradient `g(X) = -X⁻¹` of `logDetBarrier` on `SymMatrix n`. -/
noncomputable def logDetBarrierGrad (X : SymMatrix n) : SymMatrix n :=
  -symInv X

/-- Hessian operator `H(X)(V) = X⁻¹ V X⁻¹` of `logDetBarrier` on `SymMatrix n`. -/
noncomputable def logDetBarrierHess (X : SymMatrix n) : SymMatrix n →L[ℝ] SymMatrix n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ ⟨X.val⁻¹ * V.val * X.val⁻¹, by
        change (X.val⁻¹ * V.val * X.val⁻¹)ᵀ = X.val⁻¹ * V.val * X.val⁻¹
        rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_inv X.symm).eq, V.symm.eq,
          Matrix.mul_assoc]⟩
      map_add' := fun V W ↦ SymMatrix.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r V ↦ SymMatrix.ext (by simp) }

/-- Third directional derivative `D3(X)(H, V, W) = -2 tr(X⁻¹ H X⁻¹ V X⁻¹ W)`. -/
noncomputable def logDetBarrierD3 (X H V W : SymMatrix n) : ℝ :=
  -2 * (X.val⁻¹ * H.val * X.val⁻¹ * V.val * X.val⁻¹ * W.val).trace

/-- Derivative of `u ↦ det (1 + u • B)` at `0` equals `B.trace`. -/
private lemma hasDerivAt_det_one_add_smul_zero (B : Matrix n n ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + u • B).det) B.trace 0 := by
  have hleib (u : ℝ) : (1 + u • B).det =
      ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i : n, (1 + u • B) (σ i) i := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hleib]
  have hterm (σ : Equiv.Perm n) :
      HasDerivAt (fun u : ℝ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : n, (1 + u • B) (σ i) i)
        (if σ = 1 then B.trace else 0) 0 := by
    have hent (i : n) : HasDerivAt (fun u : ℝ ↦ (1 + u • B) (σ i) i) (B (σ i) i) 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using (hasDerivAt_const (0 : ℝ) ((1 : Matrix n n ℝ) (σ i) i)).fun_add
        ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_const (0 : ℝ) (B (σ i) i)))
    have hprod : HasDerivAt (fun u : ℝ ↦ ∏ i : n, (1 + u • B) (σ i) i)
        (∑ i : n, (∏ j ∈ univ.erase i, (1 : Matrix n n ℝ) (σ j) j) * B (σ i) i) 0 := by
      simpa using HasDerivAt.fun_finsetProd (u := univ) (fun i _ ↦ hent i)
    have hmul := (hasDerivAt_const (0 : ℝ) (Equiv.Perm.sign σ : ℝ)).fun_mul hprod
    refine hmul.congr_deriv ?_
    simp only [zero_mul, zero_add]
    by_cases hσ : σ = 1
    · subst hσ
      simp only [map_one, Units.val_one, Int.cast_one, one_mul, ↓reduceIte,
        Equiv.Perm.coe_one, id_eq, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∏ j ∈ univ.erase i, (1 : Matrix n n ℝ) j j = 1 :=
        Finset.prod_eq_one fun j _ ↦ Matrix.one_apply_eq j
      change (∏ j ∈ univ.erase i, (1 : Matrix n n ℝ) j j) * B i i = B i i
      rw [h1, one_mul]
    · simp only [hσ, ↓reduceIte]
      have hsum0 : ∑ i : n, (∏ j ∈ univ.erase i, (1 : Matrix n n ℝ) (σ j) j) * B (σ i) i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hex : ∃ j : n, j ≠ i ∧ σ j ≠ j := by
          by_contra hno
          push Not at hno
          apply hσ
          ext k
          by_cases hki : k = i
          · subst hki
            by_contra hne
            have h1 : σ (σ k) = σ k := hno (σ k) hne
            exact hne (σ.injective h1)
          · exact hno k hki
        obtain ⟨j, hji, hσj⟩ := hex
        have hzero : ∏ j' ∈ univ.erase i, (1 : Matrix n n ℝ) (σ j') j' = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, mem_univ j⟩)
            (Matrix.one_apply_ne hσj)
        rw [hzero, zero_mul]
      rw [hsum0, mul_zero]
  refine (HasDerivAt.fun_sum fun σ _ ↦ hterm σ).congr_deriv ?_
  simp

/-- Jacobi's formula along an affine line `u ↦ M + u • H` at an invertible point. -/
private lemma hasDerivAt_det_line {M H : Matrix n n ℝ} {t : ℝ}
    (hdet : (M + t • H).det ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (M + u • H).det)
      ((M + t • H).det * ((M + t • H)⁻¹ * H).trace) t := by
  let A := M + t • H
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  let B := A⁻¹ * H
  have hfact (u : ℝ) : (M + u • H).det = A.det * (1 + (u - t) • B).det := by
    have hm : M + u • H = A * (1 + (u - t) • B) := by
      simp only [A, B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mul]
      rw [sub_smul]
      abel
    rw [hm, Matrix.det_mul]
  simp_rw [hfact]
  have hshift : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := by
    simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t t)
  have hcomp : HasDerivAt (fun u : ℝ ↦ (1 + (u - t) • B).det) B.trace t := by
    have hshift : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := by
      simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t t)
    have hcomp' := HasDerivAt.comp (h₂ := fun s : ℝ ↦ (1 + s • B).det) t
      (by simpa [sub_self] using hasDerivAt_det_one_add_smul_zero B) hshift
    exact hcomp'.congr_deriv (mul_one _)
  simpa using (hasDerivAt_const t A.det).fun_mul hcomp

/-- Derivative of each entry of `u ↦ (M + u • H)⁻¹` along a line at an invertible point. -/
private lemma hasDerivAt_matrix_inv_entry {M H : Matrix n n ℝ} {t : ℝ}
    (hdet : (M + t • H).det ≠ 0) (i j : n) :
    HasDerivAt (fun u : ℝ ↦ (M + u • H)⁻¹ i j)
      ((-(M + t • H)⁻¹ * H * (M + t • H)⁻¹) i j) t := by
  let A := M + t • H
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  let invF (u : ℝ) : Matrix n n ℝ := (M + u • H)⁻¹
  have hcont_det : Continuous (fun u : ℝ ↦ (M + u • H).det) := by
    have hleib (u : ℝ) : (M + u • H).det =
        ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ k : n, (M + u • H) (σ k) k := by
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    simp_rw [hleib]
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
    exact continuous_finsetProd _ fun k _ ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
  have hnhd_det : ∀ᶠ u in 𝓝 t, (M + u • H).det ≠ 0 :=
    hcont_det.continuousAt.eventually_ne hdet
  have hcont_inv (a b : n) : ContinuousAt (fun u : ℝ ↦ invF u a b) t := by
    have hform (u : ℝ) : invF u a b = ((M + u • H).det)⁻¹ * (M + u • H).adjugate a b := by
      change (M + u • H)⁻¹ a b = _
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    simp_rw [hform]
    have hadj : Continuous (fun u : ℝ ↦ (M + u • H).adjugate a b) := by
      simp only [Matrix.adjugate_apply]
      have hupd (u : ℝ) : ((M + u • H).updateRow b (Pi.single a 1)).det =
          ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) *
            ∏ k : n, ((M + u • H).updateRow b (Pi.single a 1)) (σ k) k := by
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      simp_rw [hupd]
      refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
      refine continuous_finsetProd _ fun k _ ↦ ?_
      by_cases hkb : σ k = b
      · simp only [Matrix.updateRow_apply, hkb, ↓reduceIte]
        exact continuous_const
      · simp only [Matrix.updateRow_apply, hkb, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        exact continuous_const.add (continuous_id.mul continuous_const)
    exact (hcont_det.continuousAt.inv₀ hdet).mul hadj.continuousAt
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ u in 𝓝[≠] t,
      slope (fun s ↦ invF s i j) t u = (-(invF u * H * invF t)) i j := by
    filter_upwards [nhdsWithin_le_nhds hnhd_det, self_mem_nhdsWithin] with u hu hne
    have hne' : u - t ≠ 0 := sub_ne_zero.mpr hne
    have hdiff : invF u - invF t = -(u - t) • (invF u * H * invF t) := by
      have hu_unit : IsUnit (M + u • H).det := isUnit_iff_ne_zero.mpr hu
      have hMdiff : (M + u • H) - (M + t • H) = (u - t) • H := by
        rw [sub_smul]; abel
      calc invF u - invF t
          = invF u * 1 - 1 * invF t := by rw [Matrix.mul_one, Matrix.one_mul]
        _ = invF u * ((M + t • H) * invF t) - (invF u * (M + u • H)) * invF t := by
            rw [Matrix.mul_nonsing_inv (M + t • H) hA_unit,
              Matrix.nonsing_inv_mul (M + u • H) hu_unit]
        _ = invF u * ((M + t • H) - (M + u • H)) * invF t := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = invF u * (-((u - t) • H)) * invF t := by
            rw [show (M + t • H) - (M + u • H) = -((M + u • H) - (M + t • H)) by abel, hMdiff]
        _ = -(u - t) • (invF u * H * invF t) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul]
    rw [slope_def_field]
    have hij := congrFun (congrFun hdiff i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
    rw [hij]
    field_simp [hne']
    simp [Matrix.neg_apply]
  have hlim : Tendsto (fun u : ℝ ↦ (-(invF u * H * invF t)) i j)
      (𝓝[≠] t) (𝓝 ((-(invF t * H * invF t)) i j)) := by
    have hc : ContinuousAt (fun u : ℝ ↦ (-(invF u * H * invF t)) i j) t := by
      simp only [Matrix.neg_apply, Matrix.mul_apply]
      refine ContinuousAt.neg ?_
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      refine Tendsto.mul ?_ tendsto_const_nhds
      refine tendsto_finsetSum _ fun l _ ↦ ?_
      exact (hcont_inv i l).mul tendsto_const_nhds
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (hlim.congr' (hslope_eq.mono fun u hu ↦ hu.symm)).trans_eq ?_
  simp [invF]

omit [Fintype n] [DecidableEq n] in
private lemma symMatrix_val_sum {ι : Type*} (s : Finset ι) (f : ι → SymMatrix n) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  let φ : SymMatrix n →+ Matrix n n ℝ :=
    { toFun := SymMatrix.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact map_sum φ f s

private lemma hasDerivAt_symInv_line {X H : SymMatrix n} {t : ℝ}
    (hdet : (X.val + t • H.val).det ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ symInv (X + u • H))
      (-(logDetBarrierHess (X + t • H) H)) t := by
  let E (i j : n) : SymMatrix n :=
    ⟨(1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)), by
      ext a b
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
        smul_eq_mul]
      simp only [eq_comm (a := i), eq_comm (a := j)]
      ring_nf
      rw [show (if b = i ∧ a = j then (1 : ℝ) else 0) = if a = j ∧ b = i then 1 else 0 by
        simp [and_comm],
        show (if b = j ∧ a = i then (1 : ℝ) else 0) = if a = i ∧ b = j then 1 else 0 by
        simp [and_comm]]
      ring⟩
  have hdecomp (M : SymMatrix n) :
      M = ∑ i : n, ∑ j : n, M.val i j • E i j := by
    apply SymMatrix.ext
    ext a b
    have hsum : (∑ i : n, ∑ j : n, M.val i j • E i j).val a b =
        ∑ i : n, ∑ j : n, M.val i j * (1 / 2 : ℝ) *
          ((if i = a ∧ j = b then (1 : ℝ) else 0) + (if j = a ∧ i = b then (1 : ℝ) else 0)) := by
      simp only [symMatrix_val_sum, Matrix.sum_apply, SymMatrix.smul_val, Matrix.smul_apply,
        E, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change M.val a b = (∑ i : n, ∑ j : n, M.val i j • E i j).val a b
    rw [hsum]
    have h1 : ∑ i : n, ∑ j : n, M.val i j * (1 / 2 : ℝ) *
        (if i = a ∧ j = b then (1 : ℝ) else 0) = M.val a b * (1 / 2 : ℝ) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have h2 : ∑ i : n, ∑ j : n, M.val i j * (1 / 2 : ℝ) *
        (if j = a ∧ i = b then (1 : ℝ) else 0) = M.val b a * (1 / 2 : ℝ) := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro i _ hib; exact Finset.sum_eq_zero fun j _ ↦ by simp [hib]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2, M.symm.apply a b]
    ring
  have hfn : (fun u : ℝ ↦ symInv (X + u • H)) =
      fun u : ℝ ↦ ∑ i : n, ∑ j : n, (X.val + u • H.val)⁻¹ i j • E i j :=
    funext fun u ↦ hdecomp (symInv (X + u • H))
  have hd : HasDerivAt (fun u : ℝ ↦ ∑ i : n, ∑ j : n, (X.val + u • H.val)⁻¹ i j • E i j)
      (∑ i : n, ∑ j : n, (-(X.val + t • H.val)⁻¹ * H.val * (X.val + t • H.val)⁻¹) i j • E i j)
      t :=
    HasDerivAt.fun_sum (u := univ) fun i _ ↦
      HasDerivAt.fun_sum (u := univ) fun j _ ↦
        (hasDerivAt_matrix_inv_entry hdet i j).smul_const (E i j)
  rw [hfn]
  have hrhs_eq :
      (∑ i : n, ∑ j : n, (-(X.val + t • H.val)⁻¹ * H.val * (X.val + t • H.val)⁻¹) i j • E i j) =
        -(logDetBarrierHess (X + t • H) H) := by
    conv_rhs => rw [hdecomp (-(logDetBarrierHess (X + t • H) H))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp [logDetBarrierHess]
  exact hd.congr_deriv hrhs_eq

/-- **The log-det barrier `-log det(X)` is a `|n|`-self-concordant barrier on the open positive
definite cone in `SymMatrix n` (`5.06`, [nesterov1994], Proposition 5.4.5).** -/
@[main_result, cite nesterov1994 "Proposition 5.4.5, n-self-concordant log-det barrier"
  (relation := exact)]
theorem logDetBarrier_isSelfConcordantBarrier :
    IsSelfConcordantBarrier (Fintype.card n : ℝ) (pdOpenCone n)
      logDetBarrier logDetBarrierGrad logDetBarrierHess logDetBarrierD3 := by
  have hsqrt_conj (X : SymMatrix n) (hX : X.val.PosDef) :
      ∃ S : Matrix n n ℝ, S.IsSymm ∧ S * S = X.val⁻¹ := by
    let hH : X.val.IsHermitian := hX.isHermitian
    let U : Matrix n n ℝ := hH.eigenvectorUnitary
    let ev : n → ℝ := hH.eigenvalues
    have hev_pos (i : n) : 0 < ev i := hX.eigenvalues_pos i
    let D : Matrix n n ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (ev i))⁻¹
    let S : Matrix n n ℝ := U * D * Uᵀ
    have hUtU : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hUUt : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hspec : X.val = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_assoc] using hH.spectral_theorem
    have hS_symm : S.IsSymm := by
      change (U * D * Uᵀ)ᵀ = U * D * Uᵀ
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hSS_mul_X : (S * S) * X.val = 1 := by
      have hDD : D * D = Matrix.diagonal fun i ↦ (ev i)⁻¹ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        rw [← mul_inv, Real.mul_self_sqrt (hev_pos i).le]
      have hSS : S * S = U * (D * D) * Uᵀ := by
        simp only [S, Matrix.mul_assoc]
        congr 2; rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      rw [hSS, hDD, hspec]
      calc U * Matrix.diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ * (U * Matrix.diagonal ev * Uᵀ)
          = U * (Matrix.diagonal (fun i ↦ (ev i)⁻¹) * ((Uᵀ * U) * Matrix.diagonal ev)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (ev i)⁻¹) * Matrix.diagonal ev) * Uᵀ := by
            rw [hUtU, Matrix.one_mul]
        _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have : (fun i ↦ (ev i)⁻¹ * ev i) = fun _ ↦ (1 : ℝ) :=
              funext fun i ↦ inv_mul_cancel₀ (hev_pos i).ne'
            rw [this, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    have hinv : X.val⁻¹ = S * S := Matrix.inv_eq_left_inv hSS_mul_X
    exact ⟨S, hS_symm, hinv.symm⟩
  have hhess_frob (X : SymMatrix n) (S : Matrix n n ℝ) (hS : S.IsSymm) (hSS : S * S = X.val⁻¹)
      (V : SymMatrix n) :
      ⟪logDetBarrierHess X V, V⟫_ℝ =
        ∑ i : n, ∑ j : n, (S * V.val * S) i j ^ 2 := by
    rw [SymMatrix.inner_eq_trace]
    change (X.val⁻¹ * V.val * X.val⁻¹ * V.val).trace = _
    set A := S * V.val * S
    have hA_symm : A.IsSymm := by
      change (S * V.val * S)ᵀ = S * V.val * S
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hS.eq, V.symm.eq, Matrix.mul_assoc]
    have htr_eq : (X.val⁻¹ * V.val * X.val⁻¹ * V.val).trace = (A * A).trace := by
      rw [← hSS]
      calc (S * S * V.val * (S * S) * V.val).trace
          = (S * (S * V.val * S * (S * V.val))).trace := by simp only [Matrix.mul_assoc]
        _ = (S * V.val * S * (S * V.val) * S).trace := Matrix.trace_mul_comm _ _
        _ = (A * A).trace := by simp only [A, Matrix.mul_assoc]
    rw [htr_eq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA_symm.apply j i, sq]
  refine ⟨Nat.cast_nonneg _, ?_, ?_⟩
  · refine ⟨convex_pdOpenCone, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X _ U V
      rw [SymMatrix.inner_eq_trace, SymMatrix.inner_eq_trace]
      change (X.val⁻¹ * U.val * X.val⁻¹ * V.val).trace =
        (U.val * (X.val⁻¹ * V.val * X.val⁻¹)).trace
      rw [show X.val⁻¹ * U.val * X.val⁻¹ * V.val = (X.val⁻¹ * U.val) * (X.val⁻¹ * V.val) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      calc (X.val⁻¹ * V.val * (X.val⁻¹ * U.val)).trace
          = ((X.val⁻¹ * V.val * X.val⁻¹) * U.val).trace := by simp only [Matrix.mul_assoc]
        _ = (U.val * (X.val⁻¹ * V.val * X.val⁻¹)).trace := Matrix.trace_mul_comm _ _
    · intro X hX V
      obtain ⟨S, hS, hSS⟩ := hsqrt_conj X hX
      rw [hhess_frob X S hS hSS V]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · intro X hX V hV
      obtain ⟨S, hS, hSS⟩ := hsqrt_conj X hX
      rw [hhess_frob X S hS hSS V]
      have hS_unit : IsUnit S.det := by
        have hmul : S.det * S.det = X.val⁻¹.det := by rw [← Matrix.det_mul, hSS]
        have hinv_ne : X.val⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          exact inv_ne_zero (hX.det_pos).ne'
        exact isUnit_iff_ne_zero.mpr fun h0 ↦ hinv_ne (by rw [← hmul, h0, zero_mul])
      have hA_ne : S * V.val * S ≠ 0 := by
        intro h0
        apply hV
        apply SymMatrix.ext
        have h1 : S⁻¹ * (S * V.val * S) * S⁻¹ = 0 := by simp [h0]
        rw [show S⁻¹ * (S * V.val * S) * S⁻¹ = (S⁻¹ * S) * V.val * (S * S⁻¹) by
          simp only [Matrix.mul_assoc],
          Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_nonsing_inv S hS_unit,
          Matrix.one_mul, Matrix.mul_one] at h1
        exact h1
      have hex : ∃ i j : n, (S * V.val * S) i j ≠ 0 := by
        by_contra hno; push Not at hno
        exact hA_ne (Matrix.ext fun i j ↦ hno i j)
      obtain ⟨i, j, hij⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hij)
        ((Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (mem_univ j)).trans
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (mem_univ i)))
    · intro X _ H t hXt
      have hdet_pos : 0 < (X.val + t • H.val).det := hXt.det_pos
      have hdet_ne : (X.val + t • H.val).det ≠ 0 := hdet_pos.ne'
      refine ⟨?_, ?_⟩
      · have hd := ((hasDerivAt_det_line (M := X.val) (H := H.val) hdet_ne).log hdet_ne).fun_neg
        refine hd.congr_deriv ?_
        rw [SymMatrix.inner_eq_trace]
        change -( ((X.val + t • H.val).det * ((X.val + t • H.val)⁻¹ * H.val).trace) /
            (X.val + t • H.val).det ) = (-(X.val + t • H.val)⁻¹ * H.val).trace
        rw [mul_div_cancel_left₀ _ hdet_ne, Matrix.neg_mul, Matrix.trace_neg]
      · exact (hasDerivAt_symInv_line hdet_ne).fun_neg.congr_deriv (neg_neg _)
    · intro X _ H V t hXt
      have hdet_ne : (X.val + t • H.val).det ≠ 0 := hXt.det_pos.ne'
      have hinv := hasDerivAt_symInv_line hdet_ne
      let invFn (u : ℝ) : SymMatrix n := symInv (X + u • H)
      have hquad (u : ℝ) : ⟪logDetBarrierHess (X + u • H) V, V⟫_ℝ =
          ⟪invFn u, ⟨V.val * (invFn u).val * V.val, by
            change (V.val * (invFn u).val * V.val)ᵀ = V.val * (invFn u).val * V.val
            rw [Matrix.transpose_mul, Matrix.transpose_mul, V.symm.eq, (invFn u).symm.eq,
              Matrix.mul_assoc]⟩⟫_ℝ := by
        rw [SymMatrix.inner_eq_trace, SymMatrix.inner_eq_trace]
        simp only [logDetBarrierHess, invFn, symInv, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
      have htr_fun (u : ℝ) : ⟪logDetBarrierHess (X + u • H) V, V⟫_ℝ =
          ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
            (invFn u).val i j * V.val j k * (invFn u).val k l * V.val l i := by
        rw [SymMatrix.inner_eq_trace, Matrix.trace]
        simp only [logDetBarrierHess, invFn, symInv, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.diag_apply, Matrix.mul_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ l : n, ∑ k : n, ∑ j : n,
                (X + u • H).val⁻¹ i j * V.val j k * (X + u • H).val⁻¹ k l * V.val l i
            = ∑ k : n, ∑ l : n, ∑ j : n,
                (X + u • H).val⁻¹ i j * V.val j k * (X + u • H).val⁻¹ k l * V.val l i :=
              Finset.sum_comm
          _ = ∑ k : n, ∑ j : n, ∑ l : n,
                (X + u • H).val⁻¹ i j * V.val j k * (X + u • H).val⁻¹ k l * V.val l i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ j : n, ∑ k : n, ∑ l : n,
                (X + u • H).val⁻¹ i j * V.val j k * (X + u • H).val⁻¹ k l * V.val l i :=
              Finset.sum_comm
      simp_rw [htr_fun]
      have hderiv_entry (i j k l : n) :
          HasDerivAt
            (fun u : ℝ ↦ (invFn u).val i j * V.val j k * (invFn u).val k l * V.val l i)
            (((-(X.val + t • H.val)⁻¹ * H.val * (X.val + t • H.val)⁻¹) i j) * V.val j k *
                (invFn t).val k l * V.val l i +
              (invFn t).val i j * V.val j k *
                ((-(X.val + t • H.val)⁻¹ * H.val * (X.val + t • H.val)⁻¹) k l) * V.val l i) t := by
        have h1 := hasDerivAt_matrix_inv_entry (M := X.val) (H := H.val) hdet_ne i j
        have h2 := hasDerivAt_matrix_inv_entry (M := X.val) (H := H.val) hdet_ne k l
        refine (((h1.fun_mul (hasDerivAt_const t _)).fun_mul h2).fun_mul
          (hasDerivAt_const t _)).congr_deriv ?_
        dsimp only [invFn, symInv, SymMatrix.add_val, SymMatrix.smul_val]
        ring
      have hsum_d := HasDerivAt.fun_sum (u := univ) fun i _ ↦
        HasDerivAt.fun_sum (u := univ) fun j _ ↦
          HasDerivAt.fun_sum (u := univ) fun k _ ↦
            HasDerivAt.fun_sum (u := univ) fun l _ ↦ hderiv_entry i j k l
      refine hsum_d.congr_deriv ?_
      set P := (X.val + t • H.val)⁻¹
      set D := -P * H.val * P
      have hP_eq : (invFn t).val = P := rfl
      simp_rw [hP_eq, Finset.sum_add_distrib]
      have ht1 : ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          D i j * V.val j k * P k l * V.val l i = (D * V.val * P * V.val).trace := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ j : n, ∑ k : n, ∑ l : n, D i j * V.val j k * P k l * V.val l i
            = ∑ j : n, ∑ l : n, ∑ k : n, D i j * V.val j k * P k l * V.val l i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : n, ∑ j : n, ∑ k : n, D i j * V.val j k * P k l * V.val l i :=
              Finset.sum_comm
          _ = ∑ l : n, ∑ k : n, ∑ j : n, D i j * V.val j k * P k l * V.val l i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have ht2 : ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          P i j * V.val j k * D k l * V.val l i = (P * V.val * D * V.val).trace := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ j : n, ∑ k : n, ∑ l : n, P i j * V.val j k * D k l * V.val l i
            = ∑ j : n, ∑ l : n, ∑ k : n, P i j * V.val j k * D k l * V.val l i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : n, ∑ j : n, ∑ k : n, P i j * V.val j k * D k l * V.val l i :=
              Finset.sum_comm
          _ = ∑ l : n, ∑ k : n, ∑ j : n, P i j * V.val j k * D k l * V.val l i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [ht1, ht2]
      have hcyc : (P * V.val * D * V.val).trace = (D * V.val * P * V.val).trace := by
        calc (P * V.val * D * V.val).trace
            = (P * V.val * (D * V.val)).trace := by simp only [Matrix.mul_assoc]
          _ = (D * V.val * (P * V.val)).trace := Matrix.trace_mul_comm _ _
          _ = (D * V.val * P * V.val).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc]
      dsimp [logDetBarrierD3, D, P]
      rw [show (-P * H.val * P * V.val * P * V.val).trace =
          -(P * H.val * P * V.val * P * V.val).trace by
        simp [Matrix.trace_neg]]
      ring
    · intro X hX H V
      obtain ⟨S, hS, hSS⟩ := hsqrt_conj X hX
      set Ah := S * H.val * S
      set Av := S * V.val * S
      have htr_eq : (X.val⁻¹ * H.val * X.val⁻¹ * V.val * X.val⁻¹ * V.val).trace =
          (Ah * (Av * Av)).trace := by
        rw [← hSS]
        calc (S * S * H.val * (S * S) * V.val * (S * S) * V.val).trace
            = (S * (S * H.val * S * (S * V.val * S * (S * V.val)))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (S * H.val * S * (S * V.val * S * (S * V.val)) * S).trace :=
              Matrix.trace_mul_comm _ _
          _ = (Ah * (Av * Av)).trace := by simp only [Ah, Av, Matrix.mul_assoc]
      dsimp [logDetBarrierD3, localNorm, localNormSq]
      rw [htr_eq, hhess_frob X S hS hSS H, hhess_frob X S hS hSS V,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_trace_mul_le_frob Ah (Av * Av)
      have h2 : Real.sqrt (∑ i : n, ∑ j : n, (Av * Av) i j ^ 2) ≤
          ∑ i : n, ∑ j : n, Av i j ^ 2 := by
        have hAv_nn : 0 ≤ ∑ i : n, ∑ j : n, Av i j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        calc Real.sqrt (∑ i : n, ∑ j : n, (Av * Av) i j ^ 2)
            ≤ Real.sqrt ((∑ i : n, ∑ j : n, Av i j ^ 2) * (∑ i : n, ∑ j : n, Av i j ^ 2)) :=
              Real.sqrt_le_sqrt (frob_norm_sq_mul_le Av Av)
          _ = ∑ i : n, ∑ j : n, Av i j ^ 2 := Real.sqrt_mul_self hAv_nn
      calc 2 * |(Ah * (Av * Av)).trace|
          ≤ 2 * (Real.sqrt (∑ i : n, ∑ j : n, Ah i j ^ 2) *
              Real.sqrt (∑ i : n, ∑ j : n, (Av * Av) i j ^ 2)) := by gcongr
        _ ≤ 2 * (Real.sqrt (∑ i : n, ∑ j : n, Ah i j ^ 2) *
              (∑ i : n, ∑ j : n, Av i j ^ 2)) := by gcongr
        _ = 2 * Real.sqrt (∑ i : n, ∑ j : n, Ah i j ^ 2) *
              (∑ i : n, ∑ j : n, Av i j ^ 2) := by ring
  · intro X hX V
    obtain ⟨S, hS, hSS⟩ := hsqrt_conj X hX
    set Av := S * V.val * S
    have hg_eq : ⟪logDetBarrierGrad X, V⟫_ℝ = -Av.trace := by
      rw [SymMatrix.inner_eq_trace]
      change (-X.val⁻¹ * V.val).trace = -(S * V.val * S).trace
      rw [Matrix.neg_mul, Matrix.trace_neg, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hg_eq, neg_sq, hhess_frob X S hS hSS V]
    have hdiag_cs : Av.trace ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i : n, Av i i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset n) (fun _ ↦ (1 : ℝ)) (fun i ↦ Av i i)
      simpa [Matrix.trace, Matrix.diag_apply] using h
    have hdiag_le : ∑ i : n, Av i i ^ 2 ≤ ∑ i : n, ∑ j : n, Av i j ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (mem_univ i)
    exact hdiag_cs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _))

end LogDetBarrier

end OptimizationDynamics.ConvexDuality
