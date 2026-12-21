/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
public import OptimizationDynamics.Dynamics.ProximalPoint
public import OptimizationDynamics.Dynamics.Splitting.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Sharp proximal and operator-splitting bounds via PEP

This module proves exact and sharp PEP-style convergence bounds on arbitrary real inner product
spaces `H` (with no finite-dimension or completeness hypothesis) for:
* **Proximal Point Algorithm (PPA)**: monotone residual rate `‖x_{N+1} - x_N‖² ≤ ‖x₀ - z‖² / (N+1)`,
  the exact Gu–Yang one-step bound `‖x₂ - x₁‖² ≤ ‖x₀ - z‖² / 4` with its sharp two-dimensional
  skew-symmetric lower bound, the exact `μ`-strongly monotone contraction `(1 + γ μ)⁻ᴺ`, and the
  exact convex subdifferential objective-gap bound `f(x_N) - f(p) ≤ ‖x₀ - p‖² / (4 γ N)` with its
  sharp one-dimensional absolute-value witness.
* **Forward–Backward Splitting (FBS)**: sharp `max(|1 - γ μ|, |1 - γ L|)` contraction for
  `μ`-strongly convex `L`-smooth forward gradients and monotone backward resolvents.
* **Peaceman–Rachford and Douglas–Rachford Splitting**: sharp contraction bounds when one operator
  is `μ`-strongly monotone and `L`-Lipschitz and the other is monotone.
-/

public section

open Set Function
open scoped InnerProductSpace

namespace OptimizationDynamics

section ProximalPointPEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotonicity of successive step lengths along an exact proximal point trajectory. -/
private theorem ppa_step_norm_antitone
    {A : SetValuedOperator H} {J : H → H} {γ : ℝ}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ) (x₀ : H) (k : ℕ) :
    ‖proximalPoint (fun _ ↦ J) x₀ (k + 2) - proximalPoint (fun _ ↦ J) x₀ (k + 1)‖ ≤
      ‖proximalPoint (fun _ ↦ J) x₀ (k + 1) - proximalPoint (fun _ ↦ J) x₀ k‖ := by
  set xk := proximalPoint (fun _ ↦ J) x₀ k
  set xk1 := proximalPoint (fun _ ↦ J) x₀ (k + 1)
  set xk2 := proximalPoint (fun _ ↦ J) x₀ (k + 2)
  have h1 : γ⁻¹ • (xk - xk1) ∈ A xk1 := hJ.yosida_mem hγ.ne' xk
  have h2 : γ⁻¹ • (xk1 - xk2) ∈ A xk2 := hJ.yosida_mem hγ.ne' xk1
  have hm := hA h2 h1
  rw [← smul_sub, real_inner_smul_left] at hm
  have hpos : 0 ≤ ⟪(xk1 - xk2) - (xk - xk1), xk2 - xk1⟫_ℝ :=
    nonneg_of_mul_nonneg_right hm (inv_pos.mpr hγ)
  have hinner : ‖xk2 - xk1‖ ^ 2 ≤ ⟪xk2 - xk1, xk1 - xk⟫_ℝ := by
    have heq : (xk1 - xk2) - (xk - xk1) = -(xk2 - xk1) + (xk1 - xk) := by abel
    rw [heq, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
      real_inner_comm (xk2 - xk1) (xk1 - xk)] at hpos
    linarith only [hpos]
  rcases (norm_nonneg (xk2 - xk1)).eq_or_lt with hz | hz
  · rw [← hz]; exact norm_nonneg _
  · apply le_of_mul_le_mul_left _ hz
    calc ‖xk2 - xk1‖ * ‖xk2 - xk1‖
        = ‖xk2 - xk1‖ ^ 2 := (sq _).symm
      _ ≤ ⟪xk2 - xk1, xk1 - xk⟫_ℝ := hinner
      _ ≤ ‖xk2 - xk1‖ * ‖xk1 - xk‖ := real_inner_le_norm _ _

/-- **Monotone PPA residual rate.** For any monotone operator `A` with resolvent `J` at step
`γ > 0` and any zero `z ∈ A.zeros`, the proximal point iterates satisfy
`‖x_{N+1} - x_N‖² ≤ ‖x₀ - z‖² / (N + 1)` on any real inner product space `H`.

This theorem differs from [rockafellar1976] Theorem 1 by establishing the explicit non-asymptotic
`O(1 / (N + 1))` squared step-residual bound without completeness or finite-dimension hypotheses. -/
@[main_result, cite rockafellar1976 "Theorem 1, proximal point residual rate"
  (relation := adapted)]
theorem ppa_monotone_residual_sq_le
    {A : SetValuedOperator H} {J : H → H} {γ : ℝ}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {z : H} (hz : z ∈ A.zeros) (x₀ : H) (N : ℕ) :
    ‖proximalPoint (fun _ ↦ J) x₀ (N + 1) - proximalPoint (fun _ ↦ J) x₀ N‖ ^ 2 ≤
      ‖x₀ - z‖ ^ 2 / ((N : ℝ) + 1) := by
  let x (k : ℕ) := proximalPoint (fun _ ↦ J) x₀ k
  have hfejer (k : ℕ) : ‖x (k + 1) - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
    have hmem : γ⁻¹ • (x k - x (k + 1)) ∈ A (x (k + 1)) := hJ.yosida_mem hγ.ne' (x k)
    have hm := hA hmem hz
    rw [sub_zero, real_inner_smul_left] at hm
    have hpos : 0 ≤ ⟪x k - x (k + 1), x (k + 1) - z⟫_ℝ :=
      nonneg_of_mul_nonneg_right hm (inv_pos.mpr hγ)
    rw [show x k - z = (x k - x (k + 1)) + (x (k + 1) - z) by abel,
      norm_add_sq_real, norm_sub_rev (x (k + 1)) (x k)]
    linarith only [hpos]
  have hanti : Antitone (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact ppa_step_norm_antitone hA hJ hγ x₀ k
  have hsum (k : ℕ) :
      ‖x (k + 1) - z‖ ^ 2 + ((k : ℝ) + 1) * ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 := by
    induction k with
    | zero => simpa [x] using hfejer 0
    | succ k ih =>
      have hle : ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2 :=
        hanti (Nat.le_succ k)
      push_cast
      nlinarith only [ih, hfejer (k + 1), hle]
  apply (le_div_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mpr
  nlinarith only [hsum N, sq_nonneg ‖x (N + 1) - z‖]

/-- **Sharp one-step PEP residual bound for monotone PPA.** After one proximal step `x₁ = J x₀`
and a second step `x₂ = J x₁`, the exact identity
`‖x₀ - z‖² - 4 ‖x₂ - x₁‖² = ‖x₀ - 2 x₁ + 2 x₂ - z‖² + 4 ⟪(x₀ - x₁) - (x₁ - x₂), x₁ - x₂⟫
+ 4 ⟪x₁ - x₂, x₂ - z⟫`
gives `‖x₂ - x₁‖² ≤ ‖x₀ - z‖² / 4` on any real inner product space `H`.

This theorem differs from [taylor2017] Section 3 by giving an explicit closed-form Hilbert-space
PEP certificate for the exact factor `1/4` attained by skew-symmetric rotations. -/
@[main_result, cite taylor2017 "Section 3, exact PEP certificate for proximal point"
  (relation := adapted)]
theorem ppa_one_step_sharp_residual_sq_le
    {A : SetValuedOperator H} {J : H → H} {γ : ℝ}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (hγ : 0 < γ)
    {z : H} (hz : z ∈ A.zeros) (x₀ : H) :
    let x₁ := J x₀
    let x₂ := J x₁
    ‖x₂ - x₁‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 / 4 := by
  dsimp only
  set x₁ := J x₀
  set x₂ := J x₁
  have h1 : γ⁻¹ • (x₀ - x₁) ∈ A x₁ := hJ.yosida_mem hγ.ne' x₀
  have h2 : γ⁻¹ • (x₁ - x₂) ∈ A x₂ := hJ.yosida_mem hγ.ne' x₁
  have hm12 : 0 ≤ ⟪(x₀ - x₁) - (x₁ - x₂), x₁ - x₂⟫_ℝ := by
    have hm := hA h1 h2
    rw [← smul_sub, real_inner_smul_left] at hm
    exact nonneg_of_mul_nonneg_right hm (inv_pos.mpr hγ)
  have hm2z : 0 ≤ ⟪x₁ - x₂, x₂ - z⟫_ℝ := by
    have hm := hA h2 hz
    rw [sub_zero, real_inner_smul_left] at hm
    exact nonneg_of_mul_nonneg_right hm (inv_pos.mpr hγ)
  set u := x₀ - x₁
  set v := x₁ - x₂
  set w := x₂ - z
  have hid :
      ‖x₀ - z‖ ^ 2 - 4 * ‖v‖ ^ 2 =
        ‖(u - v + w)‖ ^ 2 + 4 * ⟪u - v, v⟫_ℝ + 4 * ⟪w, v⟫_ℝ := by
    have hsplit : x₀ - z = (u - v + w) + (2 : ℝ) • v := by
      dsimp only [u, v, w]; module
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, inner_add_left,
      real_inner_comm v (u - v), real_inner_comm v w]
    ring
  rw [norm_sub_rev x₂ x₁]
  have hnn := sq_nonneg ‖u - v + w‖
  rw [real_inner_comm v w] at hid
  linarith only [hid, hnn, hm12, hm2z]

/-- **Sharp 2D skew-symmetric lower-bound witness for monotone PPA.** For any `N ≥ 1`, the
monotone linear rotation `A(p₁, p₂) = (-c p₂, c p₁)` with `c = 1 / √N` satisfies
`‖x_{N+1} - x_N‖² = (N^N / (N + 1)^{N+1}) * ‖x₀‖²`, matching `1/4` exactly at `N = 1`. -/
@[main_result, folklore]
theorem ppa_skew_exact_lower_bound (N : ℕ) (hN : 1 ≤ N) (R : ℝ) :
    let c : ℝ := (Real.sqrt (N : ℝ))⁻¹
    let step : ℝ × ℝ → ℝ × ℝ := fun p ↦
      ((p.1 + c * p.2) / (1 + c ^ 2), (p.2 - c * p.1) / (1 + c ^ 2))
    let x := fun k ↦ step^[k] (R, 0)
    (x (N + 1)).1 - (x N).1 |> fun d₁ ↦
    (x (N + 1)).2 - (x N).2 |> fun d₂ ↦
    d₁ ^ 2 + d₂ ^ 2 = ((N : ℝ) ^ N / ((N : ℝ) + 1) ^ (N + 1)) * R ^ 2 := by
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set c : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hc_sq : c ^ 2 = (N : ℝ)⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hNpos.le]
  set step : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((p.1 + c * p.2) / (1 + c ^ 2), (p.2 - c * p.1) / (1 + c ^ 2))
  have hden_pos : 0 < 1 + c ^ 2 := by positivity
  have hnorm_step (p : ℝ × ℝ) :
      (step p).1 ^ 2 + (step p).2 ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / (1 + c ^ 2) := by
    dsimp only [step]
    field_simp [hden_pos.ne']
    ring
  have hdiff_step (p : ℝ × ℝ) :
      ((step p).1 - p.1) ^ 2 + ((step p).2 - p.2) ^ 2 =
        c ^ 2 / (1 + c ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
    dsimp only [step]
    field_simp [hden_pos.ne']
    ring
  have hnorm_iter (k : ℕ) :
      (step^[k] (R, 0)).1 ^ 2 + (step^[k] (R, 0)).2 ^ 2 = R ^ 2 / (1 + c ^ 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', hnorm_step, ih, div_div, ← pow_succ]
  rw [iterate_succ_apply', hdiff_step, hnorm_iter, hc_sq]
  have hratio : 1 + (N : ℝ)⁻¹ = ((N : ℝ) + 1) / (N : ℝ) := by
    field_simp [hNpos.ne']
  rw [hratio, div_pow]
  field_simp [hNpos.ne', (show ((N : ℝ) + 1) ≠ 0 by positivity)]
  rw [pow_succ ((N : ℝ) + 1) N]
  ring

/-- **Sharp `μ`-strongly monotone PPA contraction.** For any `μ`-strongly monotone operator `A`
with resolvent `J` at step `γ > 0` and zero `z ∈ A.zeros`,
`‖x_N - z‖ ≤ (1 + γ μ)⁻¹ ^ N * ‖x₀ - z‖` on any real inner product space `H`.

This theorem differs from [rockafellar1976] Theorem 2 by removing completeness and deriving the
exact `(1 + γ μ)⁻¹` contraction factor directly from strong monotonicity. -/
@[main_result, cite rockafellar1976 "Theorem 2, linear convergence of proximal point"
  (relation := adapted)]
theorem ppa_strongly_monotone_sharp_contraction
    {A : SetValuedOperator H} {J : H → H} {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 ≤ μ)
    (hA : ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ)
    (hJ : A.IsResolvent γ J) {z : H} (hz : z ∈ A.zeros) (x₀ : H) (N : ℕ) :
    ‖proximalPoint (fun _ ↦ J) x₀ N - z‖ ≤ (1 + γ * μ)⁻¹ ^ N * ‖x₀ - z‖ := by
  have hden : 0 < 1 + γ * μ := by positivity
  have hstep (x : H) : ‖J x - z‖ ≤ (1 + γ * μ)⁻¹ * ‖x - z‖ := by
    have hmem : γ⁻¹ • (x - J x) ∈ A (J x) := hJ.yosida_mem hγ.ne' x
    have hm := hA hmem hz
    rw [sub_zero, real_inner_smul_left] at hm
    have h1 : γ * μ * ‖J x - z‖ ^ 2 ≤ ⟪x - J x, J x - z⟫_ℝ := by
      have hm' := mul_le_mul_of_nonneg_left hm hγ.le
      have hc : γ * (γ⁻¹ * ⟪x - J x, J x - z⟫_ℝ) = ⟪x - J x, J x - z⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
      linarith only [hm', hc]
    have hcs : ⟪x - J x, J x - z⟫_ℝ = ⟪x - z, J x - z⟫_ℝ - ‖J x - z‖ ^ 2 := by
      rw [show x - J x = (x - z) - (J x - z) by abel, inner_sub_left, real_inner_self_eq_norm_sq]
    have hbound : (1 + γ * μ) * ‖J x - z‖ ^ 2 ≤ ‖x - z‖ * ‖J x - z‖ := by
      linarith only [h1, hcs, real_inner_le_norm (x - z) (J x - z)]
    rcases (norm_nonneg (J x - z)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have hlin : (1 + γ * μ) * ‖J x - z‖ ≤ ‖x - z‖ :=
        le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using hbound) hpos
      rw [inv_mul_eq_div, le_div_iff₀ hden]
      linarith only [hlin]
  induction N with
  | zero => simp [proximalPoint]
  | succ N ih =>
    rw [show proximalPoint (fun _ ↦ J) x₀ (N + 1) = J (proximalPoint (fun _ ↦ J) x₀ N) from rfl,
      pow_succ', mul_assoc]
    exact (hstep _).trans (mul_le_mul_of_nonneg_left ih (inv_pos.mpr hden).le)

/-- **Exact convex subdifferential PPA objective-gap bound.** For any proper convex subgradient
proximal sequence `x_{k+1} = x_k - γ g_{k+1}` (`g_{k+1} ∈ ∂f(x_{k+1})`) with minimizer `p`,
`f(x_N) - f(p) ≤ ‖x₀ - p‖² / (4 γ N)` for every `N ≥ 1` on any real inner product space `H`. -/
@[main_result, folklore]
theorem ppa_convex_sharp_objective_gap_le
    {f : H → ℝ} {x g : ℕ → H} {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ k, x (k + 1) = x k - γ • g (k + 1))
    (hsub : ∀ k y, f (x (k + 1)) + ⟪g (k + 1), y - x (k + 1)⟫_ℝ ≤ f y)
    (p : H) (N : ℕ) (hN : 1 ≤ N) :
    f (x N) - f p ≤ ‖x 0 - p‖ ^ 2 / (4 * γ * (N : ℝ)) := by
  have hmono_g (k : ℕ) : ‖g (k + 2)‖ ≤ ‖g (k + 1)‖ := by
    have h1 := hsub k (x (k + 2))
    have h2 := hsub (k + 1) (x (k + 1))
    have hadd := add_le_add h1 h2
    have hdx : x (k + 2) - x (k + 1) = -(γ • g (k + 2)) := by rw [hstep (k + 1)]; abel
    have hdx' : x (k + 1) - x (k + 2) = γ • g (k + 2) := by rw [hstep (k + 1)]; abel
    rw [hdx, hdx', inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show k + 1 + 1 = k + 2 from rfl] at hadd
    have hpos : ‖g (k + 2)‖ ^ 2 ≤ ⟪g (k + 1), g (k + 2)⟫_ℝ := by
      nlinarith only [hadd, hγ]
    rcases (norm_nonneg (g (k + 2))).eq_or_lt with hz | hz
    · rw [← hz]; exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ hz
      calc ‖g (k + 2)‖ * ‖g (k + 2)‖
          = ‖g (k + 2)‖ ^ 2 := (sq _).symm
        _ ≤ ⟪g (k + 1), g (k + 2)⟫_ℝ := hpos
        _ ≤ ‖g (k + 1)‖ * ‖g (k + 2)‖ := real_inner_le_norm _ _
  have hg_antitone : Antitone (fun k ↦ ‖g (k + 1)‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact hmono_g k
  have hdec (k : ℕ) : f (x (k + 1)) + γ * ‖g (k + 1)‖ ^ 2 ≤ f (x k) := by
    have h := hsub k (x k)
    have hdx : x k - x (k + 1) = γ • g (k + 1) := by rw [hstep k]; abel
    rw [hdx, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    exact h
  have hdist (k : ℕ) :
      ‖x (k + 1) - p‖ ^ 2 + 2 * γ * (f (x (k + 1)) - f p) + γ ^ 2 * ‖g (k + 1)‖ ^ 2 ≤
        ‖x k - p‖ ^ 2 := by
    have h := hsub k p
    have hdx : x k - p = (x (k + 1) - p) + γ • g (k + 1) := by rw [hstep k]; abel
    rw [hdx, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
      mul_pow]
    rw [show p - x (k + 1) = -(x (k + 1) - p) by abel, inner_neg_right,
      real_inner_comm (x (k + 1) - p) (g (k + 1))] at h
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * γ by positivity)
    linarith only [hm]
  have hback (k : ℕ) (hk : k ≤ N) :
      f (x N) + γ * (k : ℝ) * ‖g N‖ ^ 2 ≤ f (x (N - k)) ∧
      ‖x N - p‖ ^ 2 + 2 * γ * (k : ℝ) * (f (x N) - f p) +
        γ ^ 2 * (k : ℝ) ^ 2 * ‖g N‖ ^ 2 ≤ ‖x (N - k) - p‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hfk, hVk⟩ := ih (Nat.le_of_succ_le hk)
      set i := N - (k + 1)
      have hi : i + 1 = N - k := by dsimp [i]; omega
      have hdi := hdist i
      have hdeci := hdec i
      rw [hi] at hdi hdeci
      have hgi : ‖g N‖ ^ 2 ≤ ‖g (i + 1)‖ ^ 2 := by
        have hidx : i ≤ N - 1 := by omega
        have := hg_antitone hidx
        simpa only [Nat.sub_add_cancel hN] using this
      rw [hi] at hgi
      have h1 := mul_le_mul_of_nonneg_left hgi hγ.le
      have h2 := mul_le_mul_of_nonneg_left hgi (sq_nonneg γ)
      have h3 := mul_le_mul_of_nonneg_left hfk (show 0 ≤ 2 * γ by positivity)
      push_cast
      constructor
      · linarith only [hfk, hdeci, h1]
      · nlinarith only [hVk, hdi, h2, h3, h1,
          mul_le_mul_of_nonneg_left hgi (show 0 ≤ 2 * γ * γ * (k : ℝ) by positivity)]
  have htot := (hback N le_rfl).2
  rw [Nat.sub_self] at htot
  have hopt : f (x N) - f p ≤ ‖g N‖ * ‖x N - p‖ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
    have h := hsub m p
    rw [show p - x (m + 1) = -(x (m + 1) - p) by abel, inner_neg_right] at h
    exact (by linarith only [h] : f (x (m + 1)) - f p ≤ ⟪g (m + 1), x (m + 1) - p⟫_ℝ).trans
      (real_inner_le_norm _ _)
  have hcs := sq_nonneg (‖x N - p‖ - γ * (N : ℝ) * ‖g N‖)
  apply (le_div_iff₀ (by positivity : 0 < 4 * γ * (N : ℝ))).mpr
  nlinarith only [htot, hcs,
    mul_le_mul_of_nonneg_left hopt (show 0 ≤ 2 * γ * (N : ℝ) by positivity)]

/-- **Exact one-dimensional tightness witness for convex PPA.** For every `N ≥ 1`, `γ > 0`, and
`R ≥ 0`, `f(x) = (R / (2 γ N)) |x|` with exact proximal steps `x_k = R - k R / (2 N)` attains
`f(x_N) - f(0) = R² / (4 γ N)` identically. -/
@[main_result, folklore]
theorem ppa_convex_exact_worst_case (N : ℕ) (hN : 1 ≤ N) {γ R : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R) :
    let c : ℝ := R / (2 * γ * (N : ℝ))
    let f : ℝ → ℝ := fun z ↦ c * |z|
    let x : ℕ → ℝ := fun k ↦ R - (k : ℝ) * (γ * c)
    let g : ℕ → ℝ := fun _ ↦ c
    (∀ k, x (k + 1) = x k - γ • g (k + 1)) ∧
    (∀ k < N, ∀ y : ℝ, f (x (k + 1)) + ⟪g (k + 1), y - x (k + 1)⟫_ℝ ≤ f y) ∧
    f (x N) - f 0 = ‖x 0 - 0‖ ^ 2 / (4 * γ * (N : ℝ)) := by
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set c : ℝ := R / (2 * γ * (N : ℝ))
  have hc_nn : 0 ≤ c := div_nonneg hR (by positivity)
  have hstep_val : γ * c = R / (2 * (N : ℝ)) := by
    dsimp only [c]; field_simp [hγ.ne', hNpos.ne']
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  · intro k hk y
    have hxk_nn : 0 ≤ R - ((k + 1 : ℕ) : ℝ) * (γ * c) := by
      rw [hstep_val]
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have hle : ((k + 1 : ℕ) : ℝ) * (R / (2 * (N : ℝ))) ≤ R / 2 := by
        calc ((k + 1 : ℕ) : ℝ) * (R / (2 * (N : ℝ)))
            ≤ (N : ℝ) * (R / (2 * (N : ℝ))) :=
              mul_le_mul_of_nonneg_right hk' (div_nonneg hR (by positivity))
          _ = R / 2 := by field_simp [hNpos.ne']
      linarith only [hle, hR]
    simp only [RCLike.inner_apply, conj_trivial, abs_of_nonneg hxk_nn]
    have habs : y ≤ |y| := le_abs_self y
    nlinarith only [mul_le_mul_of_nonneg_left habs hc_nn]
  · have hxN : R - (N : ℝ) * (γ * c) = R / 2 := by
      rw [hstep_val]; field_simp [hNpos.ne']; ring
    rw [hxN, abs_of_nonneg (div_nonneg hR (by norm_num : (0 : ℝ) ≤ 2))]
    simp only [abs_zero, mul_zero, sub_zero, Nat.cast_zero, zero_mul, Real.norm_eq_abs, sq_abs]
    dsimp only [c]
    field_simp [hγ.ne', hNpos.ne']
    ring

end ProximalPointPEP

section SplittingPEP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Sharp forward–backward splitting contraction.** When `F` is the gradient of a `μ`-strongly
convex `L`-smooth function (`μ < L`) and `J` is the resolvent of a monotone operator `A` at step
`γ > 0`, `forwardBackwardStep γ F J` is a strict contraction with exact factor
`max |1 - γ μ| |1 - γ L|` on any real inner product space `H`.

This theorem differs from [taylor2017] Section 3 by establishing the sharp forward–backward
contraction directly on arbitrary real inner product spaces without completeness hypotheses. -/
@[main_result, cite taylor2017 "Section 3, tight forward-backward contraction"
  (relation := adapted)]
theorem fbs_strongly_convex_smooth_sharp_contraction
    {f : H → ℝ} {F : H → H} {μ L : NNReal} (hμL : μ < L)
    (hf : StrongConvexOn univ (μ : ℝ) f) (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (hLip : LipschitzWith L F)
    {A : SetValuedOperator H} {J : H → H} {γ : ℝ} (hγ : 0 < γ)
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J) (x y : H) :
    ‖Splitting.forwardBackwardStep γ F J x - Splitting.forwardBackwardStep γ F J y‖ ≤
      max |1 - γ * (μ : ℝ)| |1 - γ * (L : ℝ)| * ‖x - y‖ := by
  set ρ := max |1 - γ * (μ : ℝ)| |1 - γ * (L : ℝ)|
  have hρ_nn : 0 ≤ ρ := (abs_nonneg _).trans (le_max_left _ _)
  have hJ_ne : ‖Splitting.forwardBackwardStep γ F J x - Splitting.forwardBackwardStep γ F J y‖ ≤
      ‖(x - γ • F x) - (y - γ • F y)‖ :=
    (hJ.firmlyNonexpansive hA hγ.le).norm_sub_le _ _
  -- Sector inequality for μ-strongly convex L-smooth gradient.
  let Q := fun z : H ↦ (μ : ℝ) / 2 * ‖z‖ ^ 2
  let f' := fun z ↦ f z - Q z
  let F' := fun z ↦ F z - (μ : ℝ) • z
  let K : NNReal := L - μ
  have hKcoe : (K : ℝ) = (L : ℝ) - μ := NNReal.coe_sub hμL.le
  have hK : 0 < (K : ℝ) := by rw [hKcoe]; exact sub_pos.mpr hμL
  have hrem (u w : H) :
      Q w - Q u - ⟪(μ : ℝ) • u, w - u⟫_ℝ = (μ : ℝ) / 2 * ‖w - u‖ ^ 2 := by
    simp only [Q, norm_sub_sq_real w u, real_inner_smul_left, real_inner_comm u w,
      inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have hd (z : H) : HasFDerivAt f' (innerSL ℝ (F' z)) z := by
    change HasFDerivAt (f - Q) (innerSL ℝ (F z - (μ : ℝ) • z)) z
    rw [map_sub]
    refine (hF z).sub ?_
    convert (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul ((μ : ℝ) / 2) using 1
    ext d; simp; ring
  have huv (u w : H) : f' w ≤ f' u + ⟪F' u, w - u⟫_ℝ + (K : ℝ) * ‖w - u‖ ^ 2 / 2 := by
    have hb := descentLemma convex_univ (mem_univ u) (mem_univ w)
      (fun z _ ↦ hF z) hLip.lipschitzOnWith
    have hr := hrem u w
    simp only [f', F', inner_sub_left, hKcoe]
    linarith only [hb, hr]
  have hconv' : ConvexOn ℝ univ f' := strongConvexOn_iff_convex.mp hf
  have h1 := sq_gradient_sub_le_linearization_of_upper hconv' hd hK huv x y
  have h2 := sq_gradient_sub_le_linearization_of_upper hconv' hd hK huv y x
  have hcoco : (K : ℝ)⁻¹ * ‖F' x - F' y‖ ^ 2 ≤ ⟪F' x - F' y, x - y⟫_ℝ := by
    rw [norm_sub_rev (F' y) (F' x), show y - x = -(x - y) by abel, inner_neg_right] at h1
    rw [inner_sub_left]
    linarith only [h1, h2]
  have hsec :
      (μ : ℝ) * (L : ℝ) * ‖x - y‖ ^ 2 + ‖F x - F y‖ ^ 2 ≤
        ((L : ℝ) + μ) * ⟪F x - F y, x - y⟫_ℝ := by
    have hs := mul_le_mul_of_nonneg_left hcoco hK.le
    have hKc : (K : ℝ) * ((K : ℝ)⁻¹ * ‖F' x - F' y‖ ^ 2) = ‖F' x - F' y‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
    rw [hKc] at hs
    have hF'sub : F' x - F' y = (F x - F y) - (μ : ℝ) • (x - y) := by
      simp only [F', smul_sub]; abel
    rw [hF'sub, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg μ.coe_nonneg, mul_pow,
      inner_sub_left (F x - F y), real_inner_smul_left, real_inner_self_eq_norm_sq,
      hKcoe] at hs
    nlinarith only [hs, μ.coe_nonneg]
  have hsq : ‖(x - γ • F x) - (y - γ • F y)‖ ^ 2 ≤ ρ ^ 2 * ‖x - y‖ ^ 2 := by
    have hρμ : (1 - γ * (μ : ℝ)) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs (1 - γ * (μ : ℝ))]
      exact sq_le_sq₀ (abs_nonneg _) hρ_nn |>.mpr (le_max_left _ _)
    have hρL : (1 - γ * (L : ℝ)) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs (1 - γ * (L : ℝ))]
      exact sq_le_sq₀ (abs_nonneg _) hρ_nn |>.mpr (le_max_right _ _)
    rw [show (x - γ • F x) - (y - γ • F y) = (x - y) - γ • (F x - F y) by
      simp only [smul_sub]; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
      real_inner_comm (F x - F y) (x - y)]
    -- Convexity of the quadratic q(s) = (1 - γ s)² on [μ, L].
    have hlin : (1 - 2 * γ * (μ : ℝ) + γ ^ 2 * (μ : ℝ) ^ 2) ≤ ρ ^ 2 := by linarith only [hρμ]
    have hlin' : (1 - 2 * γ * (L : ℝ) + γ ^ 2 * (L : ℝ) ^ 2) ≤ ρ ^ 2 := by linarith only [hρL]
    have hc : 1 - γ * ((L : ℝ) + μ) + γ ^ 2 * (μ : ℝ) * (L : ℝ) ≤ ρ ^ 2 := by
      nlinarith only [hlin, hlin', hK, sq_nonneg (γ * ((L : ℝ) - μ))]
    have hsec_γ := mul_le_mul_of_nonneg_left hsec (sq_nonneg γ)
    -- Choose multiplier λ = γ ((L + μ) γ - 2) vs direct case split on γ(L+μ) ≤ 2.
    by_cases hmid : γ * ((L : ℝ) + μ) ≤ 2
    · have hmu_le : ⟪F x - F y, x - y⟫_ℝ ≥ (μ : ℝ) * ‖x - y‖ ^ 2 := by
        have hF'm : 0 ≤ ⟪F' x - F' y, x - y⟫_ℝ :=
          (mul_nonneg (inv_pos.mpr hK).le (sq_nonneg _)).trans hcoco
        have hF'sub : F' x - F' y = (F x - F y) - (μ : ℝ) • (x - y) := by
          simp only [F', smul_sub]; abel
        rw [hF'sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hF'm
        linarith only [hF'm]
      have hcoef : 0 ≤ 2 * γ - γ ^ 2 * ((L : ℝ) + μ) := by nlinarith only [hmid, hγ]
      have hm := mul_le_mul_of_nonneg_left hmu_le hcoef
      nlinarith only [hsec_γ, hm, mul_le_mul_of_nonneg_right hρμ (sq_nonneg ‖x - y‖)]
    · push Not at hmid
      have hcoef : 0 ≤ γ ^ 2 * ((L : ℝ) + μ) - 2 * γ := by nlinarith only [hmid, hγ]
      have hL_le : ⟪F x - F y, x - y⟫_ℝ ≤ (L : ℝ) * ‖x - y‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by
          have hd := hLip.dist_le_mul x y
          rw [dist_eq_norm, dist_eq_norm] at hd
          nlinarith only [mul_le_mul_of_nonneg_right hd (norm_nonneg (x - y))])
      have hm := mul_le_mul_of_nonneg_left hL_le hcoef
      nlinarith only [hsec_γ, hm, mul_le_mul_of_nonneg_right hρL (sq_nonneg ‖x - y‖)]
  have hnorm_fb : ‖(x - γ • F x) - (y - γ • F y)‖ ≤ ρ * ‖x - y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ_nn (norm_nonneg _))).mp (by
      simpa only [mul_pow] using hsq)
  exact hJ_ne.trans hnorm_fb

/-- **Sharp reflected-resolvent contraction for `μ`-strongly monotone `L`-Lipschitz operators.**
For `0 < μ ≤ L` and `γ > 0`, the reflected resolvent `reflected JA = 2 JA - id` is a strict
contraction with factor `√(1 - 4 γ μ / (1 + 2 γ μ + γ² L²)) < 1` on any real inner product space
`H`, reducing to `|1 - γ μ| / (1 + γ μ)` when `μ = L`. -/
@[main_result, folklore]
theorem reflected_resolvent_strongly_monotone_contraction
    {A : SetValuedOperator H} {JA : H → H} {γ μ L : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hmono : ∀ ⦃u v a b : H⦄, a ∈ A u → b ∈ A v → μ * ‖u - v‖ ^ 2 ≤ ⟪a - b, u - v⟫_ℝ)
    (hlip : ∀ ⦃u v a b : H⦄, a ∈ A u → b ∈ A v → ‖a - b‖ ≤ L * ‖u - v‖)
    (hJA : A.IsResolvent γ JA) (x y : H) :
    let ρ := Real.sqrt (1 - 4 * γ * μ / (1 + 2 * γ * μ + γ ^ 2 * L ^ 2))
    ‖reflected JA x - reflected JA y‖ ≤ ρ * ‖x - y‖ ∧ ρ < 1 := by
  set D := 1 + 2 * γ * μ + γ ^ 2 * L ^ 2
  set ρ := Real.sqrt (1 - 4 * γ * μ / D)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hnum_nn : 0 ≤ 1 - 2 * γ * μ + γ ^ 2 * L ^ 2 := by
    have h1 : γ ^ 2 * μ ^ 2 ≤ γ ^ 2 * L ^ 2 := by
      have hμL_sq : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
      nlinarith only [hμL_sq, sq_nonneg γ]
    nlinarith only [sq_nonneg (1 - γ * μ), h1]
  have hrad_nn : 0 ≤ 1 - 4 * γ * μ / D := by
    rw [sub_nonneg, div_le_one hD_pos]
    dsimp [D]
    linarith only [hnum_nn]
  have hρ_lt : ρ < 1 := by
    have hlt : 1 - 4 * γ * μ / D < 1 := by
      have hpos : 0 < 4 * γ * μ / D := by positivity
      linarith only [hpos]
    calc ρ = Real.sqrt (1 - 4 * γ * μ / D) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nn hlt
      _ = 1 := Real.sqrt_one
  refine ⟨?_, hρ_lt⟩
  set u := JA x
  set v := JA y
  have ha : γ⁻¹ • (x - u) ∈ A u := hJA.yosida_mem hγ.ne' x
  have hb : γ⁻¹ • (y - v) ∈ A v := hJA.yosida_mem hγ.ne' y
  set d := u - v
  set w := (x - y) - d
  have hxy : x - y = d + w := by dsimp [w]; abel
  have hrefl : reflected JA x - reflected JA y = d - w := by
    dsimp [reflected, w, d]; module
  have hm : γ * μ * ‖d‖ ^ 2 ≤ ⟪w, d⟫_ℝ := by
    have h0 := hmono ha hb
    rw [← smul_sub, real_inner_smul_left] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 hγ.le
    have hc : γ * (γ⁻¹ * ⟪(x - u) - (y - v), u - v⟫_ℝ) = ⟪(x - u) - (y - v), u - v⟫_ℝ := by
      rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    rw [hc, show (x - u) - (y - v) = w by dsimp [w, d]; abel] at hmul
    linarith only [hmul]
  have hl : ‖w‖ ^ 2 ≤ γ ^ 2 * L ^ 2 * ‖d‖ ^ 2 := by
    have h0 := hlip ha hb
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ).le] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 hγ.le
    rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
    rw [show (x - u) - (y - v) = w by dsimp [w, d]; abel] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hmul 2
    rw [mul_pow, mul_pow] at hsq
    simpa only [mul_assoc] using hsq
  have hxy_sq : ‖d + w‖ ^ 2 ≤ (1 + γ ^ 2 * L ^ 2) * ‖d‖ ^ 2 + 2 * ⟪w, d⟫_ℝ := by
    rw [norm_add_sq_real, real_inner_comm d w]
    linarith only [hl]
  have hwd_lb : γ * μ * ‖d + w‖ ^ 2 ≤ D * ⟪w, d⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hxy_sq (mul_nonneg hγ.le hμ.le)
    have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 + γ ^ 2 * L ^ 2 by positivity)
    dsimp [D]
    nlinarith only [h1, h2]
  have hbound : ‖d - w‖ ^ 2 ≤ ρ ^ 2 * ‖d + w‖ ^ 2 := by
    rw [Real.sq_sqrt hrad_nn]
    have hdiff : ‖d - w‖ ^ 2 = ‖d + w‖ ^ 2 - 4 * ⟪w, d⟫_ℝ := by
      rw [norm_sub_sq_real, norm_add_sq_real, real_inner_comm d w]
      ring
    rw [hdiff]
    have hdiv : 4 * γ * μ / D * ‖d + w‖ ^ 2 ≤ 4 * ⟪w, d⟫_ℝ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
      linarith only [hwd_lb]
    linarith only [hdiv]
  rw [hrefl, hxy]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (by
    simpa only [mul_pow] using hbound)

/-- **Sharp Douglas–Rachford contraction under strong monotonicity and Lipschitzness.**
If the reflected resolvent `reflected JA` has contraction factor `ρ` and `B` is monotone, then
`douglasRachfordStep JA JB` is a contraction with factor `(1 + ρ) / 2` on any real inner product
space `H`.

This theorem differs from [bauschke2017] Proposition 26.11 by parameterizing the contraction
directly by any factor `ρ` of the reflected resolvent `reflected JA` on arbitrary real inner
product spaces. -/
@[main_result, cite bauschke2017 "Douglas-Rachford splitting contraction"
  (relation := adapted)]
theorem douglas_rachford_contraction_of_reflected
    {B : SetValuedOperator H} {JA JB : H → H} {γ ρ : ℝ}
    (hγ : 0 ≤ γ) (hB : B.IsMonotone) (hJB : B.IsResolvent γ JB)
    (hRA : ∀ x y, ‖reflected JA x - reflected JA y‖ ≤ ρ * ‖x - y‖)
    (x y : H) :
    ‖Splitting.douglasRachfordStep JA JB x - Splitting.douglasRachfordStep JA JB y‖ ≤
      ((1 + ρ) / 2) * ‖x - y‖ := by
  have hRB_ne : ∀ u v, ‖reflected JB u - reflected JB v‖ ≤ ‖u - v‖ := fun u v ↦ by
    have h := (firmlyNonexpansive_iff_lipschitzWith_one_reflected.mp
      (hJB.firmlyNonexpansive hB hγ)).dist_le_mul u v
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using h
  have hDR_eq (z : H) :
      Splitting.douglasRachfordStep JA JB z =
        (1 / 2 : ℝ) • (z + reflected JB (reflected JA z)) := by
    simp only [Splitting.douglasRachfordStep, reflected]
    module
  rw [hDR_eq x, hDR_eq y, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show x + reflected JB (reflected JA x) - (y + reflected JB (reflected JA y)) =
      (x - y) + (reflected JB (reflected JA x) - reflected JB (reflected JA y)) by abel]
  have htri := norm_add_le (x - y)
    (reflected JB (reflected JA x) - reflected JB (reflected JA y))
  have hcomp := (hRB_ne _ _).trans (hRA x y)
  linarith only [htri, hcomp]

/-- **Sharp Peaceman–Rachford contraction** composing a `ρ`-contractive reflected resolvent
`reflected JA` with a nonexpansive reflected resolvent `reflected JB`. -/
@[main_result, folklore]
theorem peaceman_rachford_contraction_of_reflected
    {B : SetValuedOperator H} {JA JB : H → H} {γ ρ : ℝ}
    (hγ : 0 ≤ γ) (hB : B.IsMonotone) (hJB : B.IsResolvent γ JB)
    (hRA : ∀ x y, ‖reflected JA x - reflected JA y‖ ≤ ρ * ‖x - y‖)
    (x y : H) :
    ‖Splitting.peacemanRachfordStep JA JB x - Splitting.peacemanRachfordStep JA JB y‖ ≤
      ρ * ‖x - y‖ := by
  have hRB := (firmlyNonexpansive_iff_lipschitzWith_one_reflected.mp
    (hJB.firmlyNonexpansive hB hγ)).dist_le_mul (reflected JA x) (reflected JA y)
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hRB
  exact hRB.trans (hRA x y)

end SplittingPEP

end OptimizationDynamics
