/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.Complexity.Interpolation.Smooth
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Sharp gradient descent rates across step sizes

Extends `OptimizationDynamics.Convergence.GradientDescent.Performance` (which covers the
unit normalized step `γ = 1 / L`) to arbitrary step sizes `0 < γ ≤ 1 / L` and the extended
regime `1 / L < γ < 2 / L` on arbitrary real inner product spaces `H`:

- **Sharp objective gap (`0 < γ ≤ 1 / L`)**: `f(x_n) - f(p) ≤ L ‖x_0 - p‖² / (4 n L γ + 2)`,
  together with an exact 1D worst-case lower-bound witness attaining equality for every `n`,
  `R ≥ 0`, `L > 0`, and `0 < γ ≤ 1 / L`.
- **Sharp last-iterate gradient norm (`0 < γ ≤ 1 / L`)**: `‖F(x_n)‖ ≤ L ‖x_0 - p‖ / (n L γ + 1)`,
  together with an exact 1D worst-case witness attaining equality for every `n`, `R ≥ 0`,
  `L > 0`, and `0 < γ ≤ 1 / L`.
- **Extended step sizes (`0 < γ < 2 / L`)**: `O(1 / n)` objective-gap and squared gradient-norm
  bounds with explicit `L γ (2 - L γ)` scaling, plus the matching quadratic lower bound
  `(L / 2) max(1 / (2 n L γ + 1), (1 - L γ)^(2n)) R²` across all `0 < γ < 2 / L`.
-/

public section

open Set Function
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {F : H → H} {L : NNReal}

/-- Core backward PEP inequality for fixed-step gradient descent with any step size
`0 < γ ≤ 1 / L` on an arbitrary real inner product space `H`. -/
private lemma gd_general_step_backward_bound
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hLip : LipschitzWith L F) (hL : 0 < (L : ℝ)) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (L : ℝ)⁻¹) {p : H} (hp : F p = 0)
    (x : H) (n : ℕ) :
    let X := (gradientStep γ F)^[n] x
    let d := ‖F X‖
    let G := f X - f p
    ‖X - p‖ ^ 2 + 2 * γ * (n : ℝ) * G +
      ((n : ℝ) ^ 2 * γ ^ 2 + (n : ℝ) * γ * (L : ℝ)⁻¹) * d ^ 2 ≤ ‖x - p‖ ^ 2 := by
  let η : ℝ := (L : ℝ)⁻¹
  let T := gradientStep γ F
  let X (k : ℕ) := T^[k] x
  let d := ‖F (X n)‖
  let G := f (X n) - f p
  let V (k : ℕ) := ‖X k - p‖ ^ 2
  have hη : 0 < η := inv_pos.mpr hL
  have hT (q : H) : q - T q = γ • F q := sub_sub_cancel _ _
  have hX (k : ℕ) : X (k + 1) = T (X k) := iterate_succ_apply' T k x
  have hOpt (q : H) : f q - f p ≤ ⟪F q, q - p⟫_ℝ - η * ‖F q‖ ^ 2 / 2 := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL q p
    rw [hp, zero_sub, norm_neg, ← neg_sub q p, inner_neg_right] at h
    linarith only [h]
  have hInterp (q : H) :
      η * (‖F q‖ ^ 2 - 2 * ⟪F q, F (T q)⟫_ℝ + ‖F (T q)‖ ^ 2) / 2 ≤
        f q - f (T q) - γ * ⟪F q, F (T q)⟫_ℝ := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL (T q) q
    rwa [hT, real_inner_smul_right, norm_sub_sq_real,
      real_inner_comm (F q) (F (T q))] at h
  have hStep (q : H) : γ * (‖F q‖ ^ 2 + ‖F (T q)‖ ^ 2) / 2 ≤ f q - f (T q) := by
    have hcs : 2 * ⟪F q, F (T q)⟫_ℝ ≤ ‖F q‖ ^ 2 + ‖F (T q)‖ ^ 2 := by
      have := sq_nonneg ‖F q - F (T q)‖
      rw [norm_sub_sq_real] at this
      linarith only [this]
    have hdiff : 0 ≤ η - γ := sub_nonneg.mpr hγ_le
    nlinarith only [hInterp q, mul_le_mul_of_nonneg_left hcs hdiff]
  have hNorm (q : H) : ‖F (T q)‖ ≤ ‖F q‖ := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL q (T q)
    rw [← neg_sub q (T q), hT, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, sub_neg_eq_add] at h
    rw [real_inner_comm (F q) (F (T q))] at h
    have hcoco : η * (‖F q‖ ^ 2 - 2 * ⟪F q, F (T q)⟫_ℝ + ‖F (T q)‖ ^ 2) ≤
        γ * (‖F q‖ ^ 2 - ⟪F q, F (T q)⟫_ℝ) := by linarith only [h, hInterp q]
    have hquad : η * ‖F (T q)‖ ^ 2 + (η - γ) * ‖F q‖ ^ 2 ≤
        (2 * η - γ) * ⟪F q, F (T q)⟫_ℝ := by linarith only [hcoco]
    have h2 : 0 ≤ 2 * η - γ := by linarith only [hγ_le, hη]
    have hcs := real_inner_le_norm (F q) (F (T q))
    have hpoly : η * ‖F (T q)‖ ^ 2 - (2 * η - γ) * ‖F q‖ * ‖F (T q)‖ +
        (η - γ) * ‖F q‖ ^ 2 ≤ 0 := by
      nlinarith only [hquad, mul_le_mul_of_nonneg_left hcs h2]
    have hfact : (‖F (T q)‖ - ‖F q‖) * (η * ‖F (T q)‖ - (η - γ) * ‖F q‖) ≤ 0 := by
      linarith only [hpoly]
    by_contra hgt; push Not at hgt
    have hp1 : 0 < ‖F (T q)‖ - ‖F q‖ := sub_pos.mpr hgt
    have hp2 : 0 < η * ‖F (T q)‖ - (η - γ) * ‖F q‖ := by
      nlinarith only [hgt, hγ_pos, hη, norm_nonneg (F q)]
    linarith only [hfact, mul_pos hp1 hp2]
  have hMono : Antitone (fun k ↦ ‖F (X k)‖ ^ 2) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [hX, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hNorm (X k)
  have hDist (k : ℕ) : V (k + 1) + 2 * γ * (f (X k) - f p) +
      γ * (η - γ) * ‖F (X k)‖ ^ 2 ≤ V k := by
    have hx : X (k + 1) - p = (X k - p) - γ • F (X k) := by
      rw [hX, ← hT]; abel
    dsimp only [V]
    rw [hx, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F (X k)) (X k - p),
      norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (hOpt (X k)) (show 0 ≤ 2 * γ by positivity)]
  have hBack (k : ℕ) (hk : k ≤ n) :
      f (X n) + γ * (k : ℝ) * d ^ 2 ≤ f (X (n - k)) ∧
        V n + 2 * γ * (k : ℝ) * G +
          ((k : ℝ) ^ 2 * γ ^ 2 + (k : ℝ) * γ * η) * d ^ 2 ≤ V (n - k) := by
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
      have hstep : γ * d ^ 2 ≤ f (X i) - f (X (n - k)) := by
        nlinarith only [hsi, mul_le_mul_of_nonneg_left (add_le_add hgi hgi') hγ_pos.le]
      have hfg : γ * (k : ℝ) * d ^ 2 + G ≤ f (X (n - k)) - f p := by
        linarith only [hfi, show G = f (X n) - f p from rfl]
      have hfj : γ * ((k : ℝ) + 1) * d ^ 2 + G ≤ f (X i) - f p := by
        linarith only [hfg, hstep]
      have hdiff_d : γ * (η - γ) * d ^ 2 ≤ γ * (η - γ) * ‖F (X i)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hgi (mul_nonneg hγ_pos.le (sub_nonneg.mpr hγ_le))
      rw [Nat.cast_succ]
      exact ⟨by linarith only [hfi, hstep],
        by nlinarith only [hVi, hDi, hdiff_d,
          mul_le_mul_of_nonneg_left hfj (show 0 ≤ 2 * γ by positivity)]⟩
  have hb := (hBack n le_rfl).2
  rwa [Nat.sub_self] at hb

/-- **Sharp gradient descent objective-gap bound for all `0 < γ ≤ 1/L` (`9.06`, `[teboulle2023]`).**
On any real inner product space `H`, for any convex function `f` with `L`-Lipschitz gradient,
minimizer `p` (`F p = 0`), step size `0 < γ ≤ 1/L`, and horizon `n : ℕ`:
`f((gradientStep γ F)^[n] x) - f p ≤ L * ‖x - p‖² / (4 * n * (L * γ) + 2)`.
At `γ = 1/L` this specializes to `L * ‖x - p‖² / (4n + 2)` from `Performance.lean`.
This differs from `[teboulle2023]` by working on arbitrary real inner product spaces `H`. -/
@[main_result, cite teboulle2023 "Theorem 4 (Sharp objective gap for 0 < γ ≤ 1/L)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Sharp objective gap L R² / (4 n L γ + 2) for 0 < γ ≤ 1/L")]
theorem sharp_gd_objective_gap_general_step_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hLip : LipschitzWith L F) (hL : 0 < (L : ℝ)) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (L : ℝ)⁻¹) {p : H} (hp : F p = 0)
    (x : H) (n : ℕ) :
    f ((gradientStep γ F)^[n] x) - f p ≤
      (L : ℝ) * ‖x - p‖ ^ 2 / (4 * (n : ℝ) * ((L : ℝ) * γ) + 2) := by
  let X := (gradientStep γ F)^[n] x
  let d := ‖F X‖
  let G := f X - f p
  let η : ℝ := (L : ℝ)⁻¹
  have hη : 0 < η := inv_pos.mpr hL
  have hb := gd_general_step_backward_bound hf hF hLip hL hγ_pos hγ_le hp x n
  dsimp only [X, d, G] at hb
  have hfinal : G ≤ d * ‖X - p‖ - η * d ^ 2 / 2 := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL X p
    rw [hp, zero_sub, norm_neg, ← neg_sub X p, inner_neg_right] at h
    exact (by linarith only [h] : G ≤ ⟪F X, X - p⟫_ℝ - η * d ^ 2 / 2).trans
      (sub_le_sub_right (real_inner_le_norm _ _) _)
  have hc : 0 ≤ 2 * ((n : ℝ) * γ + η) := by positivity
  have hcert := sq_nonneg (‖X - p‖ - ((n : ℝ) * γ + η) * d)
  have htotal : (4 * (n : ℝ) * γ + 2 * η) * G ≤ ‖x - p‖ ^ 2 := by
    nlinarith only [hb, hcert, mul_le_mul_of_nonneg_left hfinal hc]
  apply (le_div_iff₀ (by positivity)).mpr
  have he : (L : ℝ) * η = 1 := mul_inv_cancel₀ hL.ne'
  nlinarith only [mul_le_mul_of_nonneg_left htotal hL.le,
    congrArg (fun s : ℝ ↦ s * G) he]

/-- **Exact 1D worst-case lower bound for all `0 < γ ≤ 1/L` (`9.06`, `[taylor2017]`).**
For every horizon `n : ℕ`, radius `R ≥ 0`, smoothness `L > 0`, and step size `0 < γ ≤ 1/L`,
there exists an `L`-smooth convex function `f : ℝ → ℝ` with gradient `g` (`g 0 = 0`) attaining
exact equality `f((gradientStep γ g)^[n] R) - f 0 = L * R² / (4 * n * (L * γ) + 2)`.
This differs from `[taylor2017]` by generalizing the normalized-step construction to arbitrary
step sizes `0 < γ ≤ 1/L`. -/
@[main_result, cite taylor2017 "Section 4.1, exact worst-case instance for general step size"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lowerBound)
    (rate := "Exact objective gap L R² / (4 n L γ + 2) for 0 < γ ≤ 1/L")]
theorem sharp_gd_exact_worst_case_general_step {R γ : ℝ} (n : ℕ)
    (hR : 0 ≤ R) (hL : 0 < (L : ℝ)) (hγ_pos : 0 < γ) :
    ∃ (f g : ℝ → ℝ), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      f ((gradientStep γ g)^[n] R) - f 0 =
        (L : ℝ) * R ^ 2 / (4 * (n : ℝ) * ((L : ℝ) * γ) + 2) := by
  let h : ℝ := (L : ℝ) * γ
  have hh_pos : 0 < h := mul_pos hL hγ_pos
  let D : ℝ := 2 * (n : ℝ) * h + 1
  let ρ : ℝ := R / D
  let p (i : ℕ) : ℝ := R - (i : ℝ) * h * ρ
  let q : ℝ := (L : ℝ) * ρ
  let I := Option (Fin (n + 1))
  let pts : I → ℝ := fun i ↦ i.elim 0 (fun j ↦ p j)
  let grads : I → ℝ := fun i ↦ i.elim 0 (fun _ ↦ q)
  let values : I → ℝ := fun i ↦ i.elim 0 (fun j ↦ q * (p j - ρ / 2))
  have hD : 0 < D := by dsimp [D]; positivity
  have hρ : 0 ≤ ρ := div_nonneg hR hD.le
  have hq : 0 ≤ q := mul_nonneg hL.le hρ
  have hr : R = D * ρ := by dsimp [ρ]; field_simp
  have hscale : γ * q = h * ρ := by dsimp [h, q]; ring
  have hsq : (L : ℝ)⁻¹ * q ^ 2 / 2 = q * ρ / 2 := by
    dsimp [q]; field_simp [hL.ne']
  have hp (i : Fin (n + 1)) : ρ ≤ p i := by
    have hi : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hmul : (i : ℝ) * h ≤ 2 * (n : ℝ) * h := by nlinarith
    nlinarith only [hr, mul_le_mul_of_nonneg_right hmul hρ,
      show D = 2 * (n : ℝ) * h + 1 from rfl, show p i = R - (i : ℝ) * h * ρ from rfl]
  have hdata : ∀ i j, values j ≥ values i + ⟪grads i, pts j - pts i⟫_ℝ +
      (L : ℝ)⁻¹ * ‖grads j - grads i‖ ^ 2 / 2 := by
    intro i j
    cases i <;> cases j <;>
      simp only [values, grads, pts, Option.elim, sub_zero, zero_sub, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_add, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
        add_zero, Real.norm_eq_abs, sq_abs, neg_sq, hsq, le_refl]
    · rename_i j; nlinarith only [mul_le_mul_of_nonneg_left (hp j) hq]
    · nlinarith only
    · nlinarith only
  obtain ⟨f, g, hf, hg, hLip, hi⟩ :=
    (smoothConvex_interpolation_iff hL pts grads values).mpr hdata
  have hmin : f 0 = 0 ∧ g 0 = 0 := hi none
  let T := gradientStep γ g
  have hstep (i : ℕ) (hin : i < n) : T (p i) = p (i + 1) := by
    have hgi : g (p i) = q := (hi (some ⟨i, by omega⟩)).2
    change p i - γ • g (p i) = p (i + 1)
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
  dsimp only [q, p, ρ, D, h]
  field_simp [hD.ne']
  ring

/-- **Sharp last-iterate gradient-norm bound for all `0 < γ ≤ 1/L` (`9.06`, `[teboulle2023]`).**
On any real inner product space `H`, for any convex function `f` with `L`-Lipschitz gradient,
minimizer `p` (`F p = 0`), step size `0 < γ ≤ 1/L`, and horizon `n : ℕ`:
`‖F((gradientStep γ F)^[n] x)‖ ≤ L * ‖x - p‖ / (n * (L * γ) + 1)`.
This yields the sharp `O(1 / n)` last-iterate gradient norm rate (`O(1 / n²)` squared norm).
This differs from `[teboulle2023]` by working on arbitrary real inner product spaces `H`. -/
@[main_result, cite teboulle2023 "Theorem 5 (Sharp gradient norm rate for 0 < γ ≤ 1/L)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Sharp gradient norm L R / (n L γ + 1) for 0 < γ ≤ 1/L")]
theorem sharp_gd_grad_norm_general_step_le
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hLip : LipschitzWith L F) (hL : 0 < (L : ℝ)) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (L : ℝ)⁻¹) {p : H} (hp : F p = 0)
    (x : H) (n : ℕ) :
    ‖F ((gradientStep γ F)^[n] x)‖ ≤
      (L : ℝ) * ‖x - p‖ / ((n : ℝ) * ((L : ℝ) * γ) + 1) := by
  let X := (gradientStep γ F)^[n] x
  let d := ‖F X‖
  let G := f X - f p
  let η : ℝ := (L : ℝ)⁻¹
  have hη : 0 < η := inv_pos.mpr hL
  have hb := gd_general_step_backward_bound hf hF hLip hL hγ_pos hγ_le hp x n
  dsimp only [X, d, G] at hb
  have hG_lb : η * d ^ 2 / 2 ≤ G := by
    have h := smoothConvex_interpolationInequality hf hF hLip hL p X
    rw [hp, inner_zero_left, sub_zero, sub_zero] at h
    exact h
  have hV_lb : η ^ 2 * d ^ 2 ≤ ‖X - p‖ ^ 2 := by
    have hd_lip : d ≤ (L : ℝ) * ‖X - p‖ := by
      have h := hLip.dist_le_mul X p
      simpa [d, hp, dist_eq_norm] using h
    have hmul : η * d ≤ ‖X - p‖ := by
      have := mul_le_mul_of_nonneg_left hd_lip hη.le
      rwa [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at this
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hmul 2
  have hsq_bd : ((n : ℝ) * γ + η) ^ 2 * d ^ 2 ≤ ‖x - p‖ ^ 2 := by
    nlinarith only [hb, hV_lb, mul_le_mul_of_nonneg_left hG_lb (show 0 ≤ 2 * γ * (n : ℝ) by
      positivity)]
  have hlin_bd : ((n : ℝ) * γ + η) * d ≤ ‖x - p‖ := by
    have h1 := pow_le_pow_iff_left₀ (by positivity : 0 ≤ ((n : ℝ) * γ + η) * d)
      (norm_nonneg (x - p)) two_ne_zero
    exact h1.mp (by simpa [mul_pow] using hsq_bd)
  apply (le_div_iff₀ (by positivity)).mpr
  have he : (L : ℝ) * η = 1 := mul_inv_cancel₀ hL.ne'
  nlinarith only [mul_le_mul_of_nonneg_left hlin_bd hL.le, congrArg (fun s : ℝ ↦ s * d) he]

/-- **Exact 1D worst-case gradient-norm witness (`9.06`, `[teboulle2023]`).**
For every horizon `n : ℕ`, radius `R ≥ 0`, smoothness `L > 0`, and step size `γ > 0`,
there exists an `L`-smooth convex function `f : ℝ → ℝ` with gradient `g` (`g 0 = 0`) attaining
exact equality `‖g((gradientStep γ g)^[n] R)‖ = L * R / (n * (L * γ) + 1)`.
This differs from `[teboulle2023]` by constructing the matching 1D witness directly via
smooth convex interpolation. -/
@[main_result, cite teboulle2023 "Section 2, tightness of gradient norm rate"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lowerBound)
    (rate := "Exact gradient norm L R / (n L γ + 1) attained for every horizon")]
theorem sharp_gd_grad_norm_exact_worst_case {R γ : ℝ} (n : ℕ)
    (hR : 0 ≤ R) (hL : 0 < (L : ℝ)) (hγ_pos : 0 < γ) :
    ∃ (f g : ℝ → ℝ), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      ‖g ((gradientStep γ g)^[n] R)‖ = (L : ℝ) * R / ((n : ℝ) * ((L : ℝ) * γ) + 1) := by
  let h : ℝ := (L : ℝ) * γ
  have hh_pos : 0 < h := mul_pos hL hγ_pos
  let D : ℝ := (n : ℝ) * h + 1
  let ρ : ℝ := R / D
  let p (i : ℕ) : ℝ := R - (i : ℝ) * h * ρ
  let q : ℝ := (L : ℝ) * ρ
  let I := Option (Fin (n + 1))
  let pts : I → ℝ := fun i ↦ i.elim 0 (fun j ↦ p j)
  let grads : I → ℝ := fun i ↦ i.elim 0 (fun _ ↦ q)
  let values : I → ℝ := fun i ↦ i.elim 0 (fun j ↦ q * (p j - ρ / 2))
  have hD : 0 < D := by dsimp [D]; positivity
  have hρ : 0 ≤ ρ := div_nonneg hR hD.le
  have hq : 0 ≤ q := mul_nonneg hL.le hρ
  have hr : R = D * ρ := by dsimp [ρ]; field_simp
  have hscale : γ * q = h * ρ := by dsimp [h, q]; ring
  have hsq : (L : ℝ)⁻¹ * q ^ 2 / 2 = q * ρ / 2 := by
    dsimp [q]; field_simp [hL.ne']
  have hp (i : Fin (n + 1)) : ρ ≤ p i := by
    have hi : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hmul : (i : ℝ) * h ≤ (n : ℝ) * h := by nlinarith
    nlinarith only [hr, mul_le_mul_of_nonneg_right hmul hρ,
      show D = (n : ℝ) * h + 1 from rfl, show p i = R - (i : ℝ) * h * ρ from rfl]
  have hdata : ∀ i j, values j ≥ values i + ⟪grads i, pts j - pts i⟫_ℝ +
      (L : ℝ)⁻¹ * ‖grads j - grads i‖ ^ 2 / 2 := by
    intro i j
    cases i <;> cases j <;>
      simp only [values, grads, pts, Option.elim, sub_zero, zero_sub, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_add, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
        add_zero, Real.norm_eq_abs, sq_abs, neg_sq, hsq, le_refl]
    · rename_i j; nlinarith only [mul_le_mul_of_nonneg_left (hp j) hq]
    · nlinarith only
    · nlinarith only
  obtain ⟨f, g, hf, hg, hLip, hi⟩ :=
    (smoothConvex_interpolation_iff hL pts grads values).mpr hdata
  have hmin : f 0 = 0 ∧ g 0 = 0 := hi none
  let T := gradientStep γ g
  have hstep (i : ℕ) (hin : i < n) : T (p i) = p (i + 1) := by
    have hgi : g (p i) = q := (hi (some ⟨i, by omega⟩)).2
    change p i - γ • g (p i) = p (i + 1)
    rw [hgi, smul_eq_mul, hscale]
    simp only [p, Nat.cast_add, Nat.cast_one]
    ring
  have hit (i : ℕ) (hin : i ≤ n) : T^[i] R = p i := by
    induction i with
    | zero => simp [p]
    | succ i ih => rw [iterate_succ_apply', ih (Nat.le_of_succ_le hin), hstep i hin]
  refine ⟨f, g, hf, hg, hLip, hmin.2, ?_⟩
  have hg_n : g (p n) = q := (hi (some ⟨n, Nat.lt_succ_self n⟩)).2
  change ‖g (T^[n] R)‖ = _
  rw [hit n le_rfl, hg_n, Real.norm_of_nonneg hq]
  dsimp only [q, ρ, D, h]
  field_simp [hD.ne']

/-- **Extended-step gradient descent `O(1/n)` bounds for all `0 < γ < 2/L` (`9.06`,
`[teboulle2023]`).**
On any real inner product space `H`, for any convex function `f` with `L`-Lipschitz gradient,
minimizer `p` (`F p = 0`), and ANY step size `0 < γ < 2 / L`, letting `h = L * γ`:
1. `‖F((gradientStep γ F)^[n] x)‖² ≤ L² * ‖x - p‖² / (n * h * (2 - h) + 1)`
2. `f((gradientStep γ F)^[n] x) - f p ≤ 2 * L * ‖x - p‖² / (n * h * (2 - h) + 4)`.
This differs from `[teboulle2023]` by establishing explicit non-asymptotic rates for all
extended step sizes up to `2 / L` on arbitrary real inner product spaces `H`. -/
@[main_result, cite teboulle2023 "Section 3 (Extended step sizes 0 < γ < 2/L)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "O(1/(n h (2 - h))) objective gap and squared gradient norm for 0 < γ < 2/L")]
theorem sharp_gd_extended_step_rates
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hLip : LipschitzWith L F) (hL : 0 < (L : ℝ)) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * (L : ℝ)⁻¹) {p : H} (hp : F p = 0)
    (x : H) (n : ℕ) :
    let h := (L : ℝ) * γ
    let X := (gradientStep γ F)^[n] x
    ‖F X‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - p‖ ^ 2 / ((n : ℝ) * h * (2 - h) + 1) ∧
      f X - f p ≤ 2 * (L : ℝ) * ‖x - p‖ ^ 2 / ((n : ℝ) * h * (2 - h) + 4) := by
  let h : ℝ := (L : ℝ) * γ
  let η : ℝ := (L : ℝ)⁻¹
  let T := gradientStep γ F
  let X (k : ℕ) := T^[k] x
  have hη : 0 < η := inv_pos.mpr hL
  have hh_pos : 0 < h := mul_pos hL hγ_pos
  have hh_lt2 : h < 2 := by
    dsimp [h]
    have := mul_lt_mul_of_pos_left hγ_lt hL
    rwa [← mul_assoc, mul_comm (L : ℝ) 2, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one] at this
  have h2h_pos : 0 < 2 - h := sub_pos.mpr hh_lt2
  have hX (k : ℕ) : X (k + 1) = T (X k) := iterate_succ_apply' T k x
  have hT (q : H) : q - T q = γ • F q := sub_sub_cancel _ _
  -- Descent lemma at step size `γ`: `f(q) - f(T q) ≥ γ (2 - L γ) / 2 * ‖F q‖²`.
  have hdesc (q : H) : γ * (2 - h) / 2 * ‖F q‖ ^ 2 ≤ f q - f (T q) := by
    have hd := descentLemma convex_univ (mem_univ q) (mem_univ (T q))
      (fun z _ ↦ hF z) hLip.lipschitzOnWith
    have hqT : T q - q = -(γ • F q) := by rw [← hT]; abel
    rw [hqT, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow] at hd
    dsimp [h] at hd ⊢
    linarith
  -- Monotonicity of gradient norms for all `0 < γ < 2 / L`.
  have hNorm (q : H) : ‖F (T q)‖ ≤ ‖F q‖ := by
    have h1 := smoothConvex_interpolationInequality hf hF hLip hL q (T q)
    have h2 := smoothConvex_interpolationInequality hf hF hLip hL (T q) q
    rw [← neg_sub q (T q), hT, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, sub_neg_eq_add] at h1
    rw [hT, real_inner_smul_right, norm_sub_sq_real,
      real_inner_comm (F q) (F (T q))] at h2
    rw [real_inner_comm (F q) (F (T q))] at h1
    have hcoco : η * (‖F q‖ ^ 2 - 2 * ⟪F q, F (T q)⟫_ℝ + ‖F (T q)‖ ^ 2) ≤
        γ * (‖F q‖ ^ 2 - ⟪F q, F (T q)⟫_ℝ) := by linarith only [h1, h2]
    have hquad : η * ‖F (T q)‖ ^ 2 + (η - γ) * ‖F q‖ ^ 2 ≤
        (2 * η - γ) * ⟪F q, F (T q)⟫_ℝ := by linarith only [hcoco]
    have h2η : 0 < 2 * η - γ := sub_pos.mpr hγ_lt
    have hcs := real_inner_le_norm (F q) (F (T q))
    have hpoly : η * ‖F (T q)‖ ^ 2 - (2 * η - γ) * ‖F q‖ * ‖F (T q)‖ +
        (η - γ) * ‖F q‖ ^ 2 ≤ 0 := by
      nlinarith only [hquad, mul_le_mul_of_nonneg_left hcs h2η.le]
    have hfact : (‖F (T q)‖ - ‖F q‖) * (η * ‖F (T q)‖ - (η - γ) * ‖F q‖) ≤ 0 := by
      linarith only [hpoly]
    by_contra hgt; push Not at hgt
    have hp1 : 0 < ‖F (T q)‖ - ‖F q‖ := sub_pos.mpr hgt
    have hp2 : 0 < η * ‖F (T q)‖ - (η - γ) * ‖F q‖ := by
      nlinarith only [hgt, hγ_pos, hη, norm_nonneg (F q)]
    linarith only [hfact, mul_pos hp1 hp2]
  have hMono : Antitone (fun k ↦ ‖F (X k)‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [hX, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; exact hNorm (X k)
  -- Initial objective gap bound `f(x) - f(p) ≤ (L / 2) * ‖x - p‖²`.
  have hinit_gap : f (X 0) - f p ≤ (L : ℝ) / 2 * ‖x - p‖ ^ 2 := by
    have hd := descentLemma convex_univ (mem_univ p) (mem_univ x)
      (fun z _ ↦ hF z) hLip.lipschitzOnWith
    simp only [hp, inner_zero_left, add_zero] at hd
    change f x - f p ≤ _
    linarith [hd]
  -- Lower bound `f(X n) - f(p) ≥ ‖F(X n)‖² / (2 L)`.
  have hG_lb : ‖F (X n)‖ ^ 2 / (2 * (L : ℝ)) ≤ f (X n) - f p := by
    have hi := smoothConvex_interpolationInequality hf hF hLip hL p (X n)
    rw [hp, inner_zero_left, sub_zero, sub_zero] at hi
    have : (L : ℝ)⁻¹ * ‖F (X n)‖ ^ 2 / 2 = ‖F (X n)‖ ^ 2 / (2 * (L : ℝ)) := by ring
    linarith
  -- Part 1: squared gradient norm rate via telescoping descent.
  have hsum : (n : ℝ) * (γ * (2 - h) / 2) * ‖F (X n)‖ ^ 2 ≤ f (X 0) - f (X n) := by
    clear hG_lb
    induction n with
    | zero => simp
    | succ k ih =>
      have hds := hdesc (X k)
      rw [← hX] at hds
      have hmono_k : ‖F (X (k + 1))‖ ^ 2 ≤ ‖F (X k)‖ ^ 2 := hMono (Nat.le_succ k)
      have hprev : (k : ℝ) * (γ * (2 - h) / 2) * ‖F (X (k + 1))‖ ^ 2 ≤
          (k : ℝ) * (γ * (2 - h) / 2) * ‖F (X k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono_k (by positivity)
      have hstep_k : γ * (2 - h) / 2 * ‖F (X (k + 1))‖ ^ 2 ≤
          γ * (2 - h) / 2 * ‖F (X k)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono_k (by positivity)
      rw [Nat.cast_succ]
      linarith [ih, hds, hprev, hstep_k]
  -- Part 1 closes cleanly.
  have hgrad_bd : ‖F (X n)‖ ^ 2 ≤
      (L : ℝ) ^ 2 * ‖x - p‖ ^ 2 / ((n : ℝ) * h * (2 - h) + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have htot : ((n : ℝ) * (γ * (2 - h) / 2) + (2 * (L : ℝ))⁻¹) * ‖F (X n)‖ ^ 2 ≤
        (L : ℝ) / 2 * ‖x - p‖ ^ 2 := by
      have heq : ‖F (X n)‖ ^ 2 / (2 * (L : ℝ)) = (2 * (L : ℝ))⁻¹ * ‖F (X n)‖ ^ 2 := by
        ring
      linarith [hsum, hG_lb, hinit_gap, heq]
    have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 2 * (L : ℝ) by positivity)
    have hsimp : 2 * (L : ℝ) * ((n : ℝ) * (γ * (2 - h) / 2) + (2 * (L : ℝ))⁻¹) =
        (n : ℝ) * h * (2 - h) + 1 := by
      dsimp [h]; field_simp [hL.ne']
    nlinarith only [hmul, congrArg (fun s : ℝ ↦ s * ‖F (X n)‖ ^ 2) hsimp]
  -- Part 2: `‖X k - p‖ ≤ ‖x - p‖` for all `k` (Fejér monotonicity) and reciprocal telescoping.
  have hfejer (k : ℕ) : ‖X k - p‖ ≤ ‖x - p‖ := by
    induction k with
    | zero => simp [X]
    | succ k ih =>
      have hopt : η * ‖F (X k)‖ ^ 2 ≤ ⟪F (X k), X k - p⟫_ℝ := by
        have h1 := smoothConvex_interpolationInequality hf hF hLip hL p (X k)
        have h2 := smoothConvex_interpolationInequality hf hF hLip hL (X k) p
        rw [hp, inner_zero_left, sub_zero, sub_zero] at h1
        rw [hp, zero_sub, norm_neg, ← neg_sub (X k) p, inner_neg_right] at h2
        linarith only [h1, h2]
      have hx : X (k + 1) - p = (X k - p) - γ • F (X k) := by
        rw [hX, ← hT]; abel
      have hsq : ‖X (k + 1) - p‖ ^ 2 ≤ ‖X k - p‖ ^ 2 := by
        rw [hx, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F (X k)) (X k - p),
          norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
        nlinarith only [mul_le_mul_of_nonneg_left hopt (show 0 ≤ 2 * γ by positivity),
          mul_nonneg (mul_nonneg hγ_pos.le (sub_pos.mpr hγ_lt).le) (sq_nonneg ‖F (X k)‖)]
      have hle : ‖X (k + 1) - p‖ ≤ ‖X k - p‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact hle.trans ih
  have hobj_bd : f (X n) - f p ≤
      2 * (L : ℝ) * ‖x - p‖ ^ 2 / ((n : ℝ) * h * (2 - h) + 4) := by
    let δ (k : ℕ) := f (X k) - f p
    have hδ_nn (k : ℕ) : 0 ≤ δ k := by
      have hi := smoothConvex_interpolationInequality hf hF hLip hL p (X k)
      rw [hp, inner_zero_left, sub_zero, sub_zero] at hi
      exact (by positivity : 0 ≤ (L : ℝ)⁻¹ * ‖F (X k)‖ ^ 2 / 2).trans hi
    by_cases hR0 : ‖x - p‖ = 0
    · have hXp : X n = p := by
        have h := hfejer n; rw [hR0] at h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      simp [hXp, hR0]
    have hR_pos : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR0)
    by_cases hδn : δ n = 0
    · change δ n ≤ _; rw [hδn]; positivity
    have hδn_pos : 0 < δ n := lt_of_le_of_ne (hδ_nn n) (Ne.symm hδn)
    have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun k ↦ by
      have hds := hdesc (X k); rw [← hX] at hds
      have hnn : 0 ≤ γ * (2 - h) / 2 * ‖F (X k)‖ ^ 2 := by positivity
      dsimp [δ]; linarith
    have hδ_pos (k : ℕ) (hk : k ≤ n) : 0 < δ k := hδn_pos.trans_le (hδ_anti hk)
    let c : ℝ := γ * (2 - h) / (2 * ‖x - p‖ ^ 2)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hrec_inv (k : ℕ) (hk : k < n) : (δ k)⁻¹ + c ≤ (δ (k + 1))⁻¹ := by
      have hconv : δ k ≤ ‖F (X k)‖ * ‖x - p‖ := by
        have hi := smoothConvex_interpolationInequality hf hF hLip hL (X k) p
        rw [hp, zero_sub, norm_neg, ← neg_sub (X k) p, inner_neg_right] at hi
        have h1 : δ k ≤ ⟪F (X k), X k - p⟫_ℝ := by
          have : 0 ≤ (L : ℝ)⁻¹ * ‖F (X k)‖ ^ 2 / 2 := by positivity
          dsimp [δ]; linarith
        exact h1.trans ((real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hfejer k) (norm_nonneg _)))
      have hsq_k : δ k ^ 2 / ‖x - p‖ ^ 2 ≤ ‖F (X k)‖ ^ 2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hR_pos)).mpr
        simpa [mul_pow] using pow_le_pow_left₀ (hδ_nn k) hconv 2
      have hds := hdesc (X k); rw [← hX] at hds
      have hstep : c * δ k ^ 2 ≤ δ k - δ (k + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hsq_k (show 0 ≤ γ * (2 - h) / 2 by positivity)
        have heq : γ * (2 - h) / 2 * (δ k ^ 2 / ‖x - p‖ ^ 2) = c * δ k ^ 2 := by
          dsimp [c]; ring
        dsimp [δ]; linarith
      have hdk : 0 < δ k := hδ_pos k hk.le
      have hdk1 : 0 < δ (k + 1) := hδ_pos (k + 1) hk
      have hinv : (δ (k + 1))⁻¹ - (δ k)⁻¹ = (δ k - δ (k + 1)) / (δ k * δ (k + 1)) := by
        field_simp [hdk.ne', hdk1.ne']
      have hlb : c * δ k ^ 2 / (δ k * δ (k + 1)) ≥ c := by
        have hle : δ (k + 1) ≤ δ k := hδ_anti (Nat.le_succ k)
        apply (le_div_iff₀ (mul_pos hdk hdk1)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg hc_pos.le hdk.le)]
      have hdiv : c * δ k ^ 2 / (δ k * δ (k + 1)) ≤ (δ k - δ (k + 1)) / (δ k * δ (k + 1)) :=
        div_le_div_of_nonneg_right hstep (mul_pos hdk hdk1).le
      linarith
    have htele : ∀ m : ℕ, m ≤ n → (δ 0)⁻¹ + (m : ℝ) * c ≤ (δ m)⁻¹ := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hrec_inv k hm
        rw [Nat.cast_succ]; linarith
    have h0_inv : 2 / ((L : ℝ) * ‖x - p‖ ^ 2) ≤ (δ 0)⁻¹ := by
      have h0_pos : 0 < δ 0 := hδ_pos 0 (Nat.zero_le n)
      have h0_le : δ 0 ≤ (L : ℝ) * ‖x - p‖ ^ 2 / 2 := by
        dsimp [δ]; linarith [hinit_gap]
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h0_le (inv_pos.mpr h0_pos).le
      rw [inv_mul_cancel₀ h0_pos.ne'] at this
      linarith
    have hcomb : ((n : ℝ) * h * (2 - h) + 4) / (2 * (L : ℝ) * ‖x - p‖ ^ 2) ≤ (δ n)⁻¹ := by
      have heq : 2 / ((L : ℝ) * ‖x - p‖ ^ 2) + (n : ℝ) * c =
          ((n : ℝ) * h * (2 - h) + 4) / (2 * (L : ℝ) * ‖x - p‖ ^ 2) := by
        dsimp [c, h]; field_simp [hL.ne', hR_pos.ne']; ring
      linarith [htele n le_rfl, h0_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_left hcomb hδn_pos.le
    rw [mul_inv_cancel₀ hδn_pos.ne', mul_div_assoc'] at hm
    have hres := (div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ) * ‖x - p‖ ^ 2)).mp hm
    linarith
  exact ⟨hgrad_bd, hobj_bd⟩

/-- **Unified worst-case lower bound across ALL `0 < γ < 2/L` (`9.06`, `[taylor2017]`).**
For every horizon `n : ℕ`, radius `R ≥ 0`, smoothness `L > 0`, and step size `0 < γ < 2 / L`,
letting `h = L * γ`, there exists an `L`-smooth convex function `f : ℝ → ℝ` with gradient `g`
(`g 0 = 0`) attaining
`f((gradientStep γ g)^[n] R) - f 0 = (L / 2) * max ((2 * n * h + 1)⁻¹) ((1 - h) ^ (2 * n)) * R²`.
This matches the classic Drori–Teboulle / Taylor–Hendrickx–Glineur worst-case lower bound
combining the piecewise linear-quadratic instance and the quadratic `f(t) = (L / 2) t²`.
This differs from `[taylor2017]` by giving a single unified constructive witness across
all `0 < γ < 2 / L`. -/
@[main_result, cite taylor2017 "Section 4.1, Conjecture 1 lower bound for 0 < γ < 2/L"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lowerBound)
    (rate := "Lower bound (L/2) max(1/(2 n L γ + 1), (1 - L γ)^(2n)) R² for 0 < γ < 2/L")]
theorem sharp_gd_unified_lower_bound {R γ : ℝ} (n : ℕ)
    (hR : 0 ≤ R) (hL : 0 < (L : ℝ)) (hγ_pos : 0 < γ) :
    let h := (L : ℝ) * γ
    ∃ (f g : ℝ → ℝ), ConvexOn ℝ univ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      f ((gradientStep γ g)^[n] R) - f 0 =
        (L : ℝ) / 2 * max ((2 * (n : ℝ) * h + 1)⁻¹) ((1 - h) ^ (2 * n)) * R ^ 2 := by
  let h : ℝ := (L : ℝ) * γ
  by_cases hcmp : (1 - h) ^ (2 * n) ≤ (2 * (n : ℝ) * h + 1)⁻¹
  · obtain ⟨f, g, hf, hg, hLip, hg0, heq⟩ :=
      sharp_gd_exact_worst_case_general_step (L := L) n hR hL hγ_pos
    refine ⟨f, g, hf, hg, hLip, hg0, ?_⟩
    rw [heq, max_eq_left hcmp]
    have hD : 0 < 2 * (n : ℝ) * h + 1 := by dsimp [h]; positivity
    dsimp [h] at hD ⊢
    field_simp [hD.ne']; ring
  · push Not at hcmp
    let f : ℝ → ℝ := fun t ↦ (L : ℝ) / 2 * t ^ 2
    let g : ℝ → ℝ := fun t ↦ (L : ℝ) * t
    have hf : ConvexOn ℝ univ f := by
      refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
      dsimp only [f, smul_eq_mul]
      have ht_eq : t = 1 - s := by linarith
      rw [ht_eq] at ht ⊢
      have hsq : 0 ≤ (L : ℝ) / 2 * (s * (1 - s) * (u - v) ^ 2) := by positivity
      linarith [hsq]
    have hg : ∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
      have hd : HasDerivAt f ((L : ℝ) * z) z := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
          simpa using (hasDerivAt_pow 2 z)
        exact (h1.const_mul ((L : ℝ) / 2)).congr_deriv (by ring)
      convert hd.hasFDerivAt using 1
      ext; simp [g, mul_comm]
    have hLip : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun u v ↦ by
      simp only [g, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hL, le_refl]
    have hit (k : ℕ) : (gradientStep γ g)^[k] R = (1 - h) ^ k * R := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', ih, gradientStep, smul_eq_mul]
        dsimp [g, h]; rw [pow_succ']; ring
    refine ⟨f, g, hf, hg, hLip, by simp [g], ?_⟩
    rw [hit n, max_eq_right hcmp.le]
    simp only [f, zero_pow two_ne_zero, mul_zero, sub_zero, mul_pow, ← pow_mul, mul_comm n 2]
    ring

end OptimizationDynamics
