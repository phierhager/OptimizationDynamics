/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Complexity.Interpolation.Smooth
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Exact performance of fixed-step gradient descent

Smooth convex interpolation gives a sharp objective-gap certificate for every
horizon at step size `1/L`. Finite interpolation data on the real line attain
the bound.
-/

public section

open Set Function
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {F : H → H} {L : NNReal}

/-- The exact objective bound at any horizon for the gradient method with
step `1/L`, as in [taylor2017], Section 4.1. Smooth convex interpolation,
monotone gradient norms, and a final scalar square certify the bound. -/
@[main_result, cite taylor2017 "Section 4.1, the gradient method with unit normalized step"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Sharp objective gap L R² / (4n+2)")]
theorem gradientDescent_worst_case_objective_gap_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hLip : LipschitzWith L F) (hL : 0 < (L : ℝ)) {p : H} (hp : F p = 0)
    (x : H) (n : ℕ) :
    f ((gradientStep (L : ℝ)⁻¹ F)^[n] x) - f p ≤ (L : ℝ) * ‖x - p‖ ^ 2 / (4 * (n : ℝ) + 2) := by
  let η : ℝ := (L : ℝ)⁻¹
  let T := gradientStep η F
  let X (k : ℕ) := T^[k] x
  let d := ‖F (X n)‖
  let G := f (X n) - f p
  let V (k : ℕ) := ‖X k - p‖ ^ 2
  have hη : 0 < η := inv_pos.mpr hL
  have hT (q : H) : q - T q = η • F q := sub_sub_cancel _ _
  have hX (k : ℕ) : X (k + 1) = T (X k) := iterate_succ_apply' T k x
  have hOpt (q : H) : f q - f p ≤ ⟪F q, q - p⟫_ℝ - η * ‖F q‖ ^ 2 / 2 := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL q p
    rw [hp, zero_sub, norm_neg, ← neg_sub q p, inner_neg_right] at h
    linarith only [h]
  have hInterp (q : H) :
      η * (‖F q‖ ^ 2 - 2 * ⟪F q, F (T q)⟫_ℝ + ‖F (T q)‖ ^ 2) / 2 ≤
        f q - f (T q) - η * ⟪F q, F (T q)⟫_ℝ := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL (T q) q
    rwa [hT, real_inner_smul_right, norm_sub_sq_real,
      real_inner_comm (F q) (F (T q))] at h
  have hStep (q : H) : η * (‖F q‖ ^ 2 + ‖F (T q)‖ ^ 2) / 2 ≤ f q - f (T q) := by
    linarith only [hInterp q]
  have hNorm (q : H) : ‖F (T q)‖ ≤ ‖F q‖ := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL q (T q)
    rw [← neg_sub q (T q), hT, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, sub_neg_eq_add] at h
    change η * (‖F (T q)‖ ^ 2 - 2 * ⟪F (T q), F q⟫_ℝ + ‖F q‖ ^ 2) / 2 ≤
      f (T q) - f q + η * ‖F q‖ ^ 2 at h
    rw [real_inner_comm (F q) (F (T q))] at h
    have hraw : η * ‖F (T q)‖ ^ 2 ≤ η * ⟪F q, F (T q)⟫_ℝ := by
      linarith only [h, hInterp q]
    rcases (norm_nonneg (F (T q))).eq_or_lt with hz | hz
    · rw [← hz]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ hz
    simpa only [pow_two] using (le_of_mul_le_mul_left hraw hη).trans (real_inner_le_norm _ _)
  have hMono : Antitone (fun k ↦ ‖F (X k)‖ ^ 2) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [hX, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hNorm (X k)
  have hDist (k : ℕ) : V (k + 1) + 2 * η * (f (X k) - f p) ≤ V k := by
    have hx : X (k + 1) - p = (X k - p) - η • F (X k) := by
      rw [hX, ← hT]
      abel
    dsimp only [V]
    rw [hx, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F (X k)) (X k - p),
      norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (hOpt (X k)) (show 0 ≤ 2 * η by positivity)]
  have hBack (k : ℕ) (hk : k ≤ n) :
      f (X n) + η * (k : ℝ) * d ^ 2 ≤ f (X (n - k)) ∧
        V n + 2 * η * (k : ℝ) * G + η ^ 2 * (k : ℝ) * ((k : ℝ) + 1) * d ^ 2 ≤ V (n - k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i := n - (k + 1)
      have hi : i + 1 = n - k := by dsimp [i]; omega
      obtain ⟨hfi, hVi⟩ := ih (Nat.le_of_succ_le hk)
      have hDi := hDist i
      have hsi := hStep (X i)
      rw [← hX, hi] at hsi
      rw [hi] at hDi
      have hgi : d ^ 2 ≤ ‖F (X i)‖ ^ 2 := hMono (Nat.sub_le _ _)
      have hgi' : d ^ 2 ≤ ‖F (X (n - k))‖ ^ 2 := hMono (Nat.sub_le _ _)
      have hstep : η * d ^ 2 ≤ f (X i) - f (X (n - k)) := by
        nlinarith only [hsi, mul_le_mul_of_nonneg_left (add_le_add hgi hgi') hη.le]
      have hfg : η * (k : ℝ) * d ^ 2 + G ≤ f (X (n - k)) - f p := by
        linarith only [hfi, show G = f (X n) - f p from rfl]
      have hfj : η * ((k : ℝ) + 1) * d ^ 2 + G ≤ f (X i) - f p := by
        linarith only [hfg, hstep]
      rw [Nat.cast_succ]
      exact ⟨by linarith only [hfi, hstep],
        by nlinarith only [hVi, hDi,
          mul_le_mul_of_nonneg_left hfj (show 0 ≤ 2 * η by positivity)]⟩
  have hb := (hBack n le_rfl).2
  rw [Nat.sub_self] at hb
  have hfinal : G ≤ d * ‖X n - p‖ - η * d ^ 2 / 2 :=
    (hOpt (X n)).trans (sub_le_sub_right (real_inner_le_norm _ _) _)
  have hcert := sq_nonneg (‖X n - p‖ - ((n : ℝ) + 1) * η * d)
  have htotal : η * (4 * (n : ℝ) + 2) * G ≤ ‖x - p‖ ^ 2 := by
    change ‖X n - p‖ ^ 2 + 2 * η * (n : ℝ) * G +
      η ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * d ^ 2 ≤ ‖x - p‖ ^ 2 at hb
    nlinarith only [hb, hcert, mul_le_mul_of_nonneg_left hfinal
      (show 0 ≤ 2 * ((n : ℝ) + 1) * η by positivity)]
  change G ≤ _
  apply (le_div_iff₀ (by positivity)).mpr
  have he : (L : ℝ) * η = 1 := mul_inv_cancel₀ hL.ne'
  nlinarith only [mul_le_mul_of_nonneg_left htotal hL.le,
    congrArg (fun s : ℝ ↦ s * ((4 * (n : ℝ) + 2) * G)) he]

/-- The piecewise linear-quadratic worst-case instance in [taylor2017],
Section 4.1, gives the objective gap `L R²/(4n+2)` after any prescribed
number of unit-normalized gradient steps. The data are one-dimensional. -/
@[main_result, cite taylor2017 "Section 4.1, piecewise linear-quadratic worst-case instance"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lowerBound)
    (rate := "Objective gap L R² / (4n+2) attained for every horizon")]
theorem gradientDescent_exact_worst_case {R : ℝ} (n : ℕ)
    (hR : 0 ≤ R) (hL : 0 < (L : ℝ)) :
    ∃ (f g : ℝ → ℝ), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      f ((gradientStep (L : ℝ)⁻¹ g)^[n] R) - f 0 = (L : ℝ) * R ^ 2 / (4 * (n : ℝ) + 2) := by
  let D := 2 * (n : ℝ) + 1
  let ρ := R / D
  let p (i : ℕ) := R - (i : ℝ) * ρ
  let q := (L : ℝ) * ρ
  let I := Option (Fin (n + 1))
  let pts : I → ℝ := fun i ↦ i.elim 0 (fun j ↦ p j)
  let grads : I → ℝ := fun i ↦ i.elim 0 (fun _ ↦ q)
  let values : I → ℝ := fun i ↦ i.elim 0 (fun j ↦ q * (p j - ρ / 2))
  have hD : 0 < D := by dsimp [D]; positivity
  have hρ : 0 ≤ ρ := div_nonneg hR hD.le
  have hq : 0 ≤ q := mul_nonneg hL.le hρ
  have hr : R = D * ρ := by dsimp [ρ]; field_simp
  have hscale : (L : ℝ)⁻¹ * q = ρ := by
    dsimp only [q]
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hsq : (L : ℝ)⁻¹ * q ^ 2 / 2 = q * ρ / 2 := by
    linear_combination q / 2 * hscale
  have hp (i : Fin (n + 1)) : ρ ≤ p i := by
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    have hi' : (i : ℕ) ≤ 2 * n := by omega
    nlinarith only [hr, mul_le_mul_of_nonneg_right (show (i : ℕ) ≤ 2 * (n : ℝ) by
      exact_mod_cast hi') hρ, show D = 2 * (n : ℝ) + 1 from rfl,
      show p i = R - (i : ℕ) * ρ from rfl]
  have hdata : ∀ i j, values j ≥ values i + ⟪grads i, pts j - pts i⟫_ℝ +
      (L : ℝ)⁻¹ * ‖grads j - grads i‖ ^ 2 / 2 := by
    intro i j
    cases i <;> cases j <;>
      simp only [values, grads, pts, Option.elim, sub_zero, zero_sub, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_add, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
        add_zero, Real.norm_eq_abs, sq_abs, neg_sq, hsq, le_refl]
    · rename_i j
      nlinarith only [mul_le_mul_of_nonneg_left (hp j) hq]
    · nlinarith only
    · nlinarith only
  obtain ⟨f, g, hf, hg, hLip, hi⟩ :=
    (smoothConvex_interpolation_iff hL pts grads values).mpr hdata
  have hmin : f 0 = 0 ∧ g 0 = 0 := hi none
  let T := gradientStep (L : ℝ)⁻¹ g
  have hstep (i : ℕ) (hin : i < n) : T (p i) = p (i + 1) := by
    have hgi : g (p i) = q := (hi (some ⟨i, by omega⟩)).2
    change p i - (L : ℝ)⁻¹ • g (p i) = p (i + 1)
    rw [hgi, smul_eq_mul, hscale]
    simp only [p, Nat.cast_add, Nat.cast_one]
    ring
  have hit (i : ℕ) (hin : i ≤ n) : T^[i] R = p i := by
    induction i with
    | zero => simp [p]
    | succ i ih => rw [iterate_succ_apply', ih (Nat.le_of_succ_le hin), hstep i hin]
  refine ⟨f, g, hf, hg, hLip, hmin.2, ?_⟩
  have hv : f (p n) = q * (p n - ρ / 2) := (hi (some ⟨n, Nat.lt_succ_self n⟩)).1
  change f (T^[n] R) - f 0 = _
  rw [hit n le_rfl, hv, hmin.1, sub_zero]
  dsimp only [q, p, ρ, D]
  field_simp
  ring

@[deprecated (since := "2026-12-13")]
alias exists_gradientStep_iterate_sub_objective_eq :=
  gradientDescent_exact_worst_case

@[deprecated (since := "2026-12-13")]
alias gradientStep_iterate_sub_objective_le :=
  OptimizationDynamics.gradientDescent_worst_case_objective_gap_le

@[deprecated (since := "2026-12-13")]
alias gradientDescent_exactWorstCase := OptimizationDynamics.gradientDescent_exact_worst_case

@[deprecated (since := "2026-12-13")]
alias gradientDescent_worstCase_objectiveGap_le :=
  OptimizationDynamics.gradientDescent_worst_case_objective_gap_le

end OptimizationDynamics
