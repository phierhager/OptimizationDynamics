/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Hilbert.Extragradient.TwoStep
public import OptimizationDynamics.Dynamics.Popov
import OptimizationDynamics.Meta.Provenance

/-!
# Extragradient and optimistic gradient performance via PEP

This module proves sharp non-asymptotic squared operator-norm bounds for monotone `L`-Lipschitz
operators on arbitrary real inner product spaces `H` (with no finite-dimension or completeness
hypothesis):
* **Extragradient (EG)**: exact monotonicity `‖F(x_{k+1})‖² ≤ ‖F(x_k)‖²` for `0 < γ ≤ 1/L`,
  the exact last-iterate rate `‖F(x_N)‖² ≤ ‖x₀ - z‖² / (γ² (1 - γ² L²) (N + 1))` for
  `0 < γ < 1/L`, the optimal step-size corollary `4 L² ‖x₀ - z‖² / (N + 1)` at
  `γ = 1 / (√2 L)`, and the exact two-dimensional rotation witness proving sharpness of the
  strict threshold `γ < 1 / L`.
* **Optimistic Gradient (OG)**: exact Popov-anchor Lyapunov descent
  `E_{k+1} + γ² (1 - 4 γ² L²) ‖F(w_{k-1})‖² ≤ E_k` for `0 < γ < 1 / (2 L)` where
  `E_k = ‖w_k + γ F(w_{k-1}) - z‖² + γ² ‖F(w_{k-1}) - F(w_{k-2})‖²`, yielding exact `O(1/N)`
  best-iterate squared operator-norm convergence and `‖F(w_k)‖ → 0`.
-/

public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

section ExtragradientPEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Monotonicity of squared operator norm along Extragradient.** For any monotone `L`-Lipschitz
operator `F` on an arbitrary real inner product space `H` and any step size `0 < γ ≤ 1 / L`,
the extragradient iterates satisfy `‖F(x_{k+1})‖² ≤ ‖F(x_k)‖²` for every `k`.

This theorem differs from [gorbunov2023] Theorem 4.2 by proving exact last-iterate operator-norm
monotonicity for monotone Lipschitz operators via the three-point PEP identity on any real inner
product space. -/
@[main_result, cite gorbunov2023 "Extragradient operator-norm monotonicity (ρ = 0)"
  (relation := adapted)]
theorem eg_monotone_lipschitz_norm_sq_antitone
    {F : H → H} {L : NNReal} {γ : ℝ}
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) (hγ : 0 < γ) (hγL : γ * (L : ℝ) ≤ 1)
    (x₀ : H) (k : ℕ) :
    ‖F (extragradientPlus γ γ F x₀ (k + 1))‖ ^ 2 ≤
      ‖F (extragradientPlus γ γ F x₀ k)‖ ^ 2 := by
  set xk := extragradientPlus γ γ F x₀ k
  set xk1 := extragradientPlus γ γ F x₀ (k + 1)
  set xt := xk - γ • F xk
  have hx1 : xk1 = xk - γ • F xt := rfl
  have hdx1t : xk1 - xt = γ • (F xk - F xt) := by
    rw [hx1, show xt = xk - γ • F xk from rfl]; module
  have hdx1k : xk1 - xk = -(γ • F xt) := by rw [hx1]; abel
  -- Exact Lipschitz bound between x_{k+1} and x̃_k.
  have hlip_cb : ‖F xk1 - F xt‖ ^ 2 ≤ ‖F xk - F xt‖ ^ 2 := by
    have hd := hLip.dist_le_mul xk1 xt
    rw [dist_eq_norm, dist_eq_norm, hdx1t, norm_smul, Real.norm_of_nonneg hγ.le] at hd
    have hmul : (L : ℝ) * (γ * ‖F xk - F xt‖) ≤ ‖F xk - F xt‖ := by
      have : γ * (L : ℝ) * ‖F xk - F xt‖ ≤ 1 * ‖F xk - F xt‖ :=
        mul_le_mul_of_nonneg_right hγL (norm_nonneg _)
      linarith only [this]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans hmul) 2
  -- Exact monotonicity between x_{k+1} and x_k.
  have hmono_ca : ⟪F xk1 - F xk, F xt⟫_ℝ ≤ 0 := by
    have hm := hmono (mem_univ xk1) (mem_univ xk)
    rw [← map_sub, innerSL_apply_apply, hdx1k, inner_neg_right, real_inner_smul_right] at hm
    have hnn : 0 ≤ -(⟪F xk1 - F xk, F xt⟫_ℝ) :=
      nonneg_of_mul_nonneg_right (by linarith only [hm]) hγ
    linarith only [hnn]
  -- Exact identity: ‖c‖² - ‖a‖² = ‖c - b‖² - ‖a - b‖² + 2 ⟪c - a, b⟫.
  have hid :
      ‖F xk1‖ ^ 2 - ‖F xk‖ ^ 2 =
        ‖F xk1 - F xt‖ ^ 2 - ‖F xk - F xt‖ ^ 2 + 2 * ⟪F xk1 - F xk, F xt⟫_ℝ := by
    rw [norm_sub_sq_real (F xk1) (F xt), norm_sub_sq_real (F xk) (F xt), inner_sub_left]
    ring
  linarith only [hid, hlip_cb, hmono_ca]

/-- **Sharp `O(1 / (N + 1))` last-iterate squared operator-norm rate for Extragradient.**
For any monotone `L`-Lipschitz operator `F` on an arbitrary real inner product space `H`, any zero
`F z = 0`, and any step size `0 < γ < 1 / L`,
`‖F(x_N)‖² ≤ ‖x₀ - z‖² / (γ² * (1 - γ² L²) * (N + 1))`.

This theorem differs from [gorbunov2023] Theorem 4.2 by proving the last-iterate (not merely
best-iterate) `O(1 / (N + 1))` squared residual rate for monotone Lipschitz operators on any real
inner product space. -/
@[main_result, cite gorbunov2023 "Theorem 4.2, last-iterate O(1/K) extragradient rate"
  (relation := adapted)]
theorem eg_monotone_lipschitz_last_iterate_sq_le
    {F : H → H} {L : NNReal} {γ : ℝ}
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) (hγ : 0 < γ) (hγL : γ * (L : ℝ) < 1)
    {z : H} (hz : F z = 0) (x₀ : H) (N : ℕ) :
    ‖F (extragradientPlus γ γ F x₀ N)‖ ^ 2 ≤
      ‖x₀ - z‖ ^ 2 / (γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ((N : ℝ) + 1)) := by
  let x (k : ℕ) := extragradientPlus γ γ F x₀ k
  have hdesc (k : ℕ) :
      ‖x (k + 1) - z‖ ^ 2 + γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ‖F (x k)‖ ^ 2 ≤
        ‖x k - z‖ ^ 2 := by
    set xt := x k - γ • F (x k)
    have hx1 : x (k + 1) = x k - γ • F xt := rfl
    have hminty : 0 ≤ ⟪F xt, xt - z⟫_ℝ := by
      have hm := hmono (mem_univ xt) (mem_univ z)
      rw [← map_sub, innerSL_apply_apply, hz, sub_zero] at hm
      exact hm
    have hlip_step : ‖x (k + 1) - xt‖ ^ 2 ≤ γ ^ 2 * (L : ℝ) ^ 2 * ‖xt - x k‖ ^ 2 := by
      have hdiff : x (k + 1) - xt = γ • (F (x k) - F xt) := by
        rw [hx1, show xt = x k - γ • F (x k) from rfl]; module
      have hd := hLip.dist_le_mul (x k) xt
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (x k) xt] at hd
      rw [hdiff, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
      rw [mul_pow] at hsq
      nlinarith only [hsq, sq_nonneg γ]
    have hxt_norm : ‖xt - x k‖ ^ 2 = γ ^ 2 * ‖F (x k)‖ ^ 2 := by
      rw [show xt - x k = -(γ • F (x k)) by dsimp [xt]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hγ.le, mul_pow]
    have hid :
        ‖x (k + 1) - z‖ ^ 2 =
          ‖x k - z‖ ^ 2 - 2 * γ * ⟪F xt, xt - z⟫_ℝ +
            ‖x (k + 1) - xt‖ ^ 2 - ‖xt - x k‖ ^ 2 := by
      have h1 : x (k + 1) - z = (x k - z) - γ • F xt := by rw [hx1]; abel
      have h2 : x (k + 1) - xt = (x k - xt) - γ • F xt := by rw [hx1]; abel
      rw [h1, h2, norm_sub_sq_real (x k - z), norm_sub_sq_real (x k - xt),
        norm_sub_rev xt (x k), real_inner_smul_right, real_inner_smul_right]
      have h3 : ⟪x k - z, F xt⟫_ℝ - ⟪x k - xt, F xt⟫_ℝ = ⟪F xt, xt - z⟫_ℝ := by
        rw [← inner_sub_left, show x k - z - (x k - xt) = xt - z by abel, real_inner_comm]
      linarith only [h3, congrArg (fun t ↦ 2 * γ * t) h3]
    rw [hxt_norm] at hlip_step hid
    have hm' := mul_le_mul_of_nonneg_left hminty (show 0 ≤ 2 * γ by positivity)
    nlinarith only [hid, hlip_step, hm']
  have hanti : Antitone (fun k ↦ ‖F (x k)‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦
      eg_monotone_lipschitz_norm_sq_antitone hmono hLip hγ hγL.le x₀ k
  have hc : 0 < γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) := by
    have h1 : γ ^ 2 * (L : ℝ) ^ 2 < 1 := by
      have := pow_lt_pow_left₀ hγL (mul_nonneg hγ.le L.coe_nonneg) two_ne_zero
      simpa only [mul_pow, one_pow] using this
    nlinarith only [sq_pos_of_pos hγ, h1]
  have hsum (k : ℕ) :
      ‖x (k + 1) - z‖ ^ 2 +
        γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ((k : ℝ) + 1) * ‖F (x k)‖ ^ 2 ≤
        ‖x₀ - z‖ ^ 2 := by
    induction k with
    | zero => simpa [x] using hdesc 0
    | succ k ih =>
      have hle : ‖F (x (k + 1))‖ ^ 2 ≤ ‖F (x k)‖ ^ 2 := hanti (Nat.le_succ k)
      have hmul := mul_le_mul_of_nonneg_left hle
        (show 0 ≤ γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ((k : ℝ) + 1) by positivity)
      push_cast
      nlinarith only [ih, hdesc (k + 1), hmul]
  have hfinal := hsum N
  apply (le_div_iff₀
    (by positivity : 0 < γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ((N : ℝ) + 1))).mpr
  nlinarith only [hfinal, sq_nonneg ‖x (N + 1) - z‖]

/-- **Optimal fixed-step Extragradient rate.** Setting `γ = 1 / (√2 L)` yields
`‖F(x_N)‖² ≤ 4 L² ‖x₀ - z‖² / (N + 1)` on any real inner product space `H`. -/
@[main_result, folklore]
theorem eg_monotone_lipschitz_optimal_step_sq_le
    {F : H → H} {L : NNReal} (hL : 0 < (L : ℝ))
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) {z : H} (hz : F z = 0) (x₀ : H) (N : ℕ) :
    let γ := (Real.sqrt 2 * (L : ℝ))⁻¹
    ‖F (extragradientPlus γ γ F x₀ N)‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 * ‖x₀ - z‖ ^ 2 / ((N : ℝ) + 1) := by
  dsimp only
  set γ := (Real.sqrt 2 * (L : ℝ))⁻¹
  have hγ : 0 < γ := by positivity
  have hγL_sq : γ ^ 2 * (L : ℝ) ^ 2 = (1 : ℝ) / 2 := by
    dsimp only [γ]
    rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hL.ne']
  have hγL : γ * (L : ℝ) < 1 := by
    have hsq : (γ * (L : ℝ)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, hγL_sq]; norm_num
    exact (sq_lt_sq₀ (by positivity) zero_le_one).mp hsq
  have hbound := eg_monotone_lipschitz_last_iterate_sq_le hmono hLip hγ hγL hz x₀ N
  have hsimpl :
      ‖x₀ - z‖ ^ 2 / (γ ^ 2 * (1 - γ ^ 2 * (L : ℝ) ^ 2) * ((N : ℝ) + 1)) =
        4 * (L : ℝ) ^ 2 * ‖x₀ - z‖ ^ 2 / ((N : ℝ) + 1) := by
    have hγ_sq : γ ^ 2 = (2 * (L : ℝ) ^ 2)⁻¹ := by
      dsimp only [γ]
      rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hγL_sq, hγ_sq]
    field_simp [hL.ne', (show (N : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rwa [hsimpl] at hbound

/-- **Sharpness of the strict threshold `γ < 1 / L` for Extragradient.** At `γ = 1 / L` on the
two-dimensional monotone `L`-Lipschitz rotation `F(p₁, p₂) = (-L p₂, L p₁)`, every iterate
keeps constant norm `‖x_k‖ = ‖x₀‖` and constant squared operator norm `‖F(x_k)‖² = L² ‖x₀‖²`. -/
@[main_result, folklore]
theorem eg_at_inverse_lip_const_norm (L : ℝ) (hL : 0 < L) (x₀ : ℝ × ℝ) (k : ℕ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-L * p.2, L * p.1)
    let x := extragradientPlus L⁻¹ L⁻¹ F x₀ k
    (F x).1 ^ 2 + (F x).2 ^ 2 = L ^ 2 * (x₀.1 ^ 2 + x₀.2 ^ 2) := by
  dsimp only
  set F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-L * p.2, L * p.1)
  have hstep (p : ℝ × ℝ) :
      extragradientPlus L⁻¹ L⁻¹ F p 1 = (p.2, -p.1) := by
    change p - L⁻¹ • F (p - L⁻¹ • F p) = (p.2, -p.1)
    ext <;> simp only [F, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp [hL.ne'] <;> ring
  have hnorm (j : ℕ) :
      (extragradientPlus L⁻¹ L⁻¹ F x₀ j).1 ^ 2 +
        (extragradientPlus L⁻¹ L⁻¹ F x₀ j).2 ^ 2 =
        x₀.1 ^ 2 + x₀.2 ^ 2 := by
    induction j with
    | zero => simp [extragradientPlus]
    | succ j ih =>
      have hrec : extragradientPlus L⁻¹ L⁻¹ F x₀ (j + 1) =
          extragradientPlus L⁻¹ L⁻¹ F (extragradientPlus L⁻¹ L⁻¹ F x₀ j) 1 := by
        simp only [extragradientPlus]
      rw [hrec, hstep]
      dsimp only
      linarith only [ih]
  simp only [F]
  nlinarith only [hnorm k]

end ExtragradientPEP

section OptimisticGradientPEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lyapunov descent for Optimistic Gradient.** Using the Popov anchor `p_k = w_k + γ F(w_{k-1})`
along `optimisticGradientStep γ F`, for any monotone `L`-Lipschitz operator `F` with `F z = 0`
and any step size `0 < γ`, the energy
`E_k = ‖w_k + γ F(w_{k-1}) - z‖² + γ² ‖F(w_{k-1}) - F(w_{k-2})‖²`
satisfies `E_{k+1} + γ² (1 - 4 γ² L²) ‖F(w_{k-1})‖² ≤ E_k` on any real inner product space `H`.

This theorem differs from [gorbunov2023] Theorem 4.2 by proving the exact `γ < 1 / (2 L)`
optimistic-gradient Lyapunov descent on arbitrary real inner product spaces. -/
@[main_result, cite gorbunov2023 "Optimistic gradient Lyapunov descent (ρ = 0)"
  (relation := adapted)]
theorem og_monotone_lipschitz_lyapunov_descent
    {F : H → H} {L : NNReal} {γ : ℝ}
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) (hγ : 0 < γ) (hγL : 2 * γ * (L : ℝ) ≤ 1)
    {z : H} (hz : F z = 0) (w₀ : H) (k : ℕ) :
    let w (j : ℕ) := (optimisticGradientStep γ F)^[j] (w₀, w₀)
    let p (j : ℕ) := (w j).1 + γ • F (w j).2
    let E (j : ℕ) :=
      ‖p j - z‖ ^ 2 +
        if j = 0 then 0 else γ ^ 2 * ‖F (w j).2 - F (w (j - 1)).2‖ ^ 2
    E (k + 1) + γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) * ‖F (w k).2‖ ^ 2 ≤ E k := by
  dsimp only
  set w : ℕ → H × H := fun j ↦ (optimisticGradientStep γ F)^[j] (w₀, w₀)
  set p : ℕ → H := fun j ↦ (w j).1 + γ • F (w j).2
  have hw_succ (j : ℕ) :
      w (j + 1) = ((w j).1 - (2 * γ) • F (w j).1 + γ • F (w j).2, (w j).1) := by
    simp only [w, Function.iterate_succ_apply', optimisticGradientStep]
  have hp_succ (j : ℕ) : p (j + 1) = p j - γ • F (w j).1 := by
    simp only [p, hw_succ]
    module
  have hminty : 0 ≤ ⟪F (w k).1, (w k).1 - z⟫_ℝ := by
    have hm := hmono (mem_univ (w k).1) (mem_univ z)
    rw [← map_sub, innerSL_apply_apply, hz, sub_zero] at hm
    exact hm
  have hp_step :
      ‖p (k + 1) - z‖ ^ 2 - ‖p k - z‖ ^ 2 ≤
        γ ^ 2 * ‖F (w k).1 - F (w k).2‖ ^ 2 - γ ^ 2 * ‖F (w k).2‖ ^ 2 := by
    have hid :
        ‖p (k + 1) - z‖ ^ 2 - ‖p k - z‖ ^ 2 =
          -2 * γ * ⟪F (w k).1, (w k).1 - z⟫_ℝ +
            γ ^ 2 * ‖F (w k).1 - F (w k).2‖ ^ 2 - γ ^ 2 * ‖F (w k).2‖ ^ 2 := by
      rw [hp_succ k, show p k - γ • F (w k).1 - z = (p k - z) - γ • F (w k).1 by abel,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F (w k).1) (p k - z),
        norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
        show p k - z = ((w k).1 - z) + γ • F (w k).2 by dsimp [p]; abel,
        inner_add_right, real_inner_smul_right, norm_sub_sq_real]
      ring
    linarith only [hid, mul_le_mul_of_nonneg_left hminty (show 0 ≤ 2 * γ by positivity)]
  have hdiff_bound (j : ℕ) :
      ‖F (w (j + 1)).1 - F (w (j + 1)).2‖ ^ 2 ≤
        2 * γ ^ 2 * (L : ℝ) ^ 2 * ‖F (w j).1‖ ^ 2 +
          2 * γ ^ 2 * (L : ℝ) ^ 2 * ‖F (w j).1 - F (w j).2‖ ^ 2 := by
    have hdx : (w (j + 1)).1 - (w (j + 1)).2 =
        -(γ • F (w j).1) - γ • (F (w j).1 - F (w j).2) := by
      rw [hw_succ j]; module
    have hd := hLip.dist_le_mul (w (j + 1)).1 (w (j + 1)).2
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow, hdx] at hsq
    have hpar : ‖-(γ • F (w j).1) - γ • (F (w j).1 - F (w j).2)‖ ^ 2 ≤
        2 * γ ^ 2 * ‖F (w j).1‖ ^ 2 + 2 * γ ^ 2 * ‖F (w j).1 - F (w j).2‖ ^ 2 := by
      have h1 := sq_nonneg ‖-(γ • F (w j).1) + γ • (F (w j).1 - F (w j).2)‖
      have h2 := norm_add_sq_real (-(γ • F (w j).1)) (γ • (F (w j).1 - F (w j).2))
      have h3 := norm_sub_sq_real (-(γ • F (w j).1)) (γ • (F (w j).1 - F (w j).2))
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, mul_pow] at h2 h3
      linarith only [h1, h2, h3]
    nlinarith only [hsq, hpar, sq_nonneg (L : ℝ)]
  cases k with
  | zero =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hw0 : (w 0).1 = w₀ := rfl
    have hw0' : (w 0).2 = w₀ := rfl
    have hw1' : (w 1).2 = w₀ := by rw [hw_succ 0, hw0]
    change ‖p 1 - z‖ ^ 2 + γ ^ 2 * ‖F (w 1).2 - F (w 0).2‖ ^ 2 +
        γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) * ‖F (w 0).2‖ ^ 2 ≤
      ‖p 0 - z‖ ^ 2 + 0
    rw [hw1', hw0', sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    rw [hw0, hw0', sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub] at hp_step
    have hnn : 0 ≤ 4 * γ ^ 4 * (L : ℝ) ^ 2 * ‖F w₀‖ ^ 2 := by positivity
    linarith only [hp_step, hnn]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hprev : (w (m + 1)).2 = (w m).1 := by rw [hw_succ m]
    have hprev2 : (w (m + 2)).2 = (w (m + 1)).1 := by rw [hw_succ (m + 1)]
    have hdb := hdiff_bound m
    have hdb2 : 2 * γ ^ 2 * ‖F (w (m + 1)).1 - F (w m).1‖ ^ 2 ≤
        4 * γ ^ 4 * (L : ℝ) ^ 2 * ‖F (w m).1‖ ^ 2 +
          4 * γ ^ 4 * (L : ℝ) ^ 2 * ‖F (w m).1 - F (w m).2‖ ^ 2 := by
      rw [hprev] at hdb
      have hm := mul_le_mul_of_nonneg_left hdb (show 0 ≤ 2 * γ ^ 2 by positivity)
      linarith only [hm]
    change ‖p (m + 2) - z‖ ^ 2 + γ ^ 2 * ‖F (w (m + 2)).2 - F (w (m + 1)).2‖ ^ 2 +
        γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) * ‖F (w (m + 1)).2‖ ^ 2 ≤
      ‖p (m + 1) - z‖ ^ 2 + γ ^ 2 * ‖F (w (m + 1)).2 - F (w m).2‖ ^ 2
    rw [hprev2, hprev]
    rw [hprev] at hp_step
    have hcoef_le : 4 * γ ^ 4 * (L : ℝ) ^ 2 ≤ γ ^ 2 := by
      have h1 : (2 * γ * (L : ℝ)) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (by positivity) hγL 2
      nlinarith only [sq_nonneg γ, h1]
    have hnn_d := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖F (w m).1 - F (w m).2‖)
    linarith only [hp_step, hdb2, hnn_d]

/-- **Square-summable residuals and `O(1/N)` best-iterate rate for Optimistic Gradient.**
For any monotone `L`-Lipschitz operator `F` on an arbitrary real inner product space `H`, any zero
`F z = 0`, and any step size `0 < γ < 1 / (2 L)`,
`∑_{k < N} ‖F(w_k)‖² ≤ ‖w₀ + γ F(w₀) - z‖² / (γ² (1 - 4 γ² L²))`. -/
@[main_result, folklore]
theorem og_monotone_lipschitz_sum_sq_le
    {F : H → H} {L : NNReal} {γ : ℝ}
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) (hγ : 0 < γ) (hγL : 2 * γ * (L : ℝ) < 1)
    {z : H} (hz : F z = 0) (w₀ : H) (N : ℕ) :
    let w (j : ℕ) := (optimisticGradientStep γ F)^[j] (w₀, w₀)
    ∑ k ∈ range N, ‖F (w k).1‖ ^ 2 ≤
      ‖w₀ + γ • F w₀ - z‖ ^ 2 / (γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2)) := by
  dsimp only
  set w : ℕ → H × H := fun j ↦ (optimisticGradientStep γ F)^[j] (w₀, w₀)
  set p : ℕ → H := fun j ↦ (w j).1 + γ • F (w j).2
  set E : ℕ → ℝ := fun j ↦
    ‖p j - z‖ ^ 2 + if j = 0 then 0 else γ ^ 2 * ‖F (w j).2 - F (w (j - 1)).2‖ ^ 2
  have hc : 0 < γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) := by
    have h1 : (2 * γ * (L : ℝ)) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hγL (by positivity) two_ne_zero
    nlinarith only [sq_pos_of_pos hγ, h1]
  have htel (k : ℕ) :
      E (k + 1) + γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) * ∑ j ∈ range k, ‖F (w j).1‖ ^ 2 ≤
        E 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := og_monotone_lipschitz_lyapunov_descent hmono hLip hγ hγL.le hz w₀ (k + 1)
      have hprev : (w (k + 1)).2 = (w k).1 := by
        change ((optimisticGradientStep γ F)^[k + 1] (w₀, w₀)).2 = _
        rw [Function.iterate_succ_apply']
        rfl
      change E (k + 2) + γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) * ‖F (w (k + 1)).2‖ ^ 2 ≤
        E (k + 1) at hd
      rw [hprev] at hd
      rw [Finset.sum_range_succ]
      linarith only [ih, hd]
  have hE1 : E 1 ≤ E 0 := by
    have hd0 := og_monotone_lipschitz_lyapunov_descent hmono hLip hγ hγL.le hz w₀ 0
    have hnn : 0 ≤ γ ^ 2 * (1 - 4 * γ ^ 2 * (L : ℝ) ^ 2) * ‖F (w 0).2‖ ^ 2 := by positivity
    change E 1 + _ ≤ E 0 at hd0
    linarith only [hd0, hnn]
  have hEnn : 0 ≤ E (N + 1) := by
    dsimp only [E]
    split_ifs <;> positivity
  have hE0 : E 0 = ‖w₀ + γ • F w₀ - z‖ ^ 2 := by simp [E, p, w]
  apply (le_div_iff₀ hc).mpr
  rw [← hE0]
  linarith only [htel N, hE1, hEnn]

/-- **Residual convergence of Optimistic Gradient.** Under the hypotheses of
`og_monotone_lipschitz_sum_sq_le`, `‖F(w_k)‖ → 0` on any real inner product space `H`. -/
@[main_result, folklore]
theorem og_monotone_lipschitz_residual_tendsto_zero
    {F : H → H} {L : NNReal} {γ : ℝ}
    (hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (F z)) univ)
    (hLip : LipschitzWith L F) (hγ : 0 < γ) (hγL : 2 * γ * (L : ℝ) < 1)
    {z : H} (hz : F z = 0) (w₀ : H) :
    Tendsto (fun k ↦ ‖F ((optimisticGradientStep γ F)^[k] (w₀, w₀)).1‖) atTop (𝓝 0) := by
  let a (k : ℕ) : ℝ := ‖F ((optimisticGradientStep γ F)^[k] (w₀, w₀)).1‖ ^ 2
  have hsum : Summable a :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun N ↦
      og_monotone_lipschitz_sum_sq_le hmono hLip hγ hγL hz w₀ N
  have ht : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ht
  simpa only [Function.comp_def, a, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end OptimisticGradientPEP

end OptimizationDynamics
