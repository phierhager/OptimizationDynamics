/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.AlgorithmIQCCertificates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Extragradient and stochastic algorithm stability certificates

Formalizes stability certificates for extragradient methods (`25.17`) and stochastic optimization
algorithms (`25.18`) on arbitrary complete real Hilbert spaces `H` and probability spaces
`(Ω, mΩ, μ)` (zero finite-dimensionality caps):

- **`25.17` Extragradient stability certificates (`[korpelevich1976]`, `[mokhtari2020]`)**:
  - `extragradient_strongly_monotone_linear_rate`: exact Korpelevich one-step identity yielding
    sharp linear convergence `‖x_k - x*‖² ≤ (1 - η)^k ‖x_0 - x*‖²` for any `0 < α < 1 / L` on
    arbitrary real inner product spaces `H`.
  - `extragradient_monotone_ergodic_and_fejer`: exact Fejér monotonicity, summable step energy,
    and `O(1 / N)` best-iterate residual decay for merely monotone `L`-Lipschitz operators.
  - `extragradient_iqc_lmi_certificate`: `WithLp 2 (H × H)` state-space IQC/LMI certificate for
    two-step optimistic/extragradient algorithms with sector-bounded operators.
- **`25.18` Stochastic algorithm stability certificates (`[robbins1951]`, `[polyak1992]`)**:
  - `stochastic_gd_mean_square_constant_step`: exact mean-square linear convergence to the
    `α σ² / (2 μ - α L²)` noise ball on arbitrary probability spaces.
  - `stochastic_gd_robbins_monro_supermartingale`: Robbins–Monro supermartingale expectation
    telescoping, uniform `L²`-boundedness, and weighted descent summability.
  - `stochastic_algorithm_iss_mean_square_cert`: mean-square input-to-state stability (ISS)
    envelope and Cesàro steady-state bound for contractive stochastic iterations.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics.Systems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### `25.17` Extragradient stability certificates -/

omit [CompleteSpace H] in
/-- **Exact Korpelevich extragradient identity.**
For `y = x - α • F x` and `x' = x - α • F y`,
`‖x' - x*‖² = ‖x - x*‖² - ‖y - x‖² + α² ‖F y - F x‖² - 2 α ⟪F y, y - x*⟫`. -/
private lemma extragradient_identity {F : H → H} {α : ℝ} {x x' y xStar : H}
    (hy : y = x - α • F x) (hx' : x' = x - α • F y) :
    ‖x' - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - ‖y - x‖ ^ 2 + α ^ 2 * ‖F y - F x‖ ^ 2 -
        2 * α * ⟪F y, y - xStar⟫_ℝ := by
  have h1 : x' - y = (-α) • (F y - F x) := by rw [hx', hy]; module
  have h2 : x - x' = α • F y := by rw [hx']; abel
  have hnorm_diff : ‖x' - y‖ ^ 2 = α ^ 2 * ‖F y - F x‖ ^ 2 := by
    rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hsq1 : ‖x' - y‖ ^ 2 =
      ‖x' - xStar‖ ^ 2 - 2 * ⟪x' - xStar, y - xStar⟫_ℝ + ‖y - xStar‖ ^ 2 := by
    rw [show x' - y = (x' - xStar) - (y - xStar) by abel, norm_sub_sq_real]
  have hsq2 : ‖y - x‖ ^ 2 =
      ‖y - xStar‖ ^ 2 - 2 * ⟪y - xStar, x - xStar⟫_ℝ + ‖x - xStar‖ ^ 2 := by
    rw [show y - x = (y - xStar) - (x - xStar) by abel, norm_sub_sq_real]
  have hinner : α * ⟪F y, y - xStar⟫_ℝ =
      ⟪x - xStar, y - xStar⟫_ℝ - ⟪x' - xStar, y - xStar⟫_ℝ := by
    rw [← real_inner_smul_left, ← h2,
      show x - x' = (x - xStar) - (x' - xStar) by abel, inner_sub_left]
  rw [real_inner_comm (x - xStar) (y - xStar)] at hsq2
  linarith

omit [CompleteSpace H] in
/-- **Extragradient linear convergence for strongly monotone operators (`25.17`,
`[korpelevich1976]`).**
Let `F : H → H` on an arbitrary real inner product space `H` be `μ`-strongly monotone and
`L`-Lipschitz (`0 < μ`, `0 < L`) with equilibrium `F xStar = 0`. For Korpelevich's extragradient
iteration `y_k = x_k - α • F (x_k)`, `x_{k+1} = x_k - α • F (y_k)` with any step size
`0 < α < 1 / L`, setting `η = min (α * μ) ((1 - α² * L²) / 2)` gives `0 < η < 1` and
`‖x_k - xStar‖² ≤ (1 - η)^k * ‖x_0 - xStar‖²` for all `k : ℕ`.
This differs from `[korpelevich1976]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite korpelevich1976 "Theorem 1 (Extragradient method)" (relation := adapted)]
theorem extragradient_strongly_monotone_linear_rate {F : H → H} {μ L α : ℝ} {xStar : H}
    (hμ : 0 < μ) (hL : 0 < L) (hα0 : 0 < α) (hαL : α < 1 / L)
    (hmono : ∀ x y : H, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hlip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hzero : F xStar = 0)
    {x y : ℕ → H}
    (hy : ∀ k : ℕ, y k = x k - α • F (x k))
    (hx : ∀ k : ℕ, x (k + 1) = x k - α • F (y k)) :
    let η : ℝ := min (α * μ) ((1 - α ^ 2 * L ^ 2) / 2)
    0 < η ∧ η < 1 ∧
      ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤ (1 - η) ^ k * ‖x 0 - xStar‖ ^ 2 := by
  intro η
  have hαL1 : α * L < 1 := (lt_div_iff₀ hL).mp hαL
  have hαL2 : α ^ 2 * L ^ 2 < 1 := by nlinarith [mul_pos hα0 hL]
  have hη0 : 0 < η := lt_min (mul_pos hα0 hμ) (by linarith)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [sq_nonneg (α * L)])
  refine ⟨hη0, hη1, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hid := extragradient_identity (hy k) (hx k) (xStar := xStar)
    have hlip_k : α ^ 2 * ‖F (y k) - F (x k)‖ ^ 2 ≤ α ^ 2 * L ^ 2 * ‖y k - x k‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip (y k) (x k)) 2
      rw [mul_pow] at hsq
      nlinarith [sq_nonneg α]
    have hmono_k : μ * ‖y k - xStar‖ ^ 2 ≤ ⟪F (y k), y k - xStar⟫_ℝ := by
      have := hmono (y k) xStar
      rwa [hzero, sub_zero] at this
    have htri_sq : ‖x k - xStar‖ ^ 2 ≤ 2 * ‖y k - xStar‖ ^ 2 + 2 * ‖y k - x k‖ ^ 2 := by
      have htri : ‖x k - xStar‖ ≤ ‖y k - xStar‖ + ‖y k - x k‖ := by
        calc ‖x k - xStar‖ = ‖(y k - xStar) - (y k - x k)‖ := by congr 1; abel
          _ ≤ ‖y k - xStar‖ + ‖y k - x k‖ := norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖y k - xStar‖ - ‖y k - x k‖)]
    have hη_l : η ≤ α * μ := min_le_left _ _
    have hη_r : 2 * η ≤ 1 - α ^ 2 * L ^ 2 := by
      linarith [min_le_right (α * μ) ((1 - α ^ 2 * L ^ 2) / 2)]
    have hdec : ‖x (k + 1) - xStar‖ ^ 2 ≤ (1 - η) * ‖x k - xStar‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y k - xStar‖, sq_nonneg ‖y k - x k‖]
    calc ‖x (k + 1) - xStar‖ ^ 2
        ≤ (1 - η) * ‖x k - xStar‖ ^ 2 := hdec
      _ ≤ (1 - η) * ((1 - η) ^ k * ‖x 0 - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - η) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2 := by rw [pow_succ']; ring

omit [CompleteSpace H] in
/-- **Extragradient Fejér monotonicity and `O(1 / N)` residual rate (`25.17`,
`[korpelevich1976]`).**
Let `F : H → H` on an arbitrary real inner product space `H` be merely monotone
(`0 ≤ ⟪F x - F y, x - y⟫`) and `L`-Lipschitz (`0 < L`) with equilibrium `F xStar = 0`.
For any `0 < α < 1 / L`, Korpelevich's extragradient iteration satisfies:
1. Fejér monotonicity: `‖x_{k+1} - xStar‖ ≤ ‖x_k - xStar‖` for all `k : ℕ`.
2. Summable step energy: `(1 - α² L²) * ∑_{k < N} ‖y_k - x_k‖² ≤ ‖x_0 - xStar‖²`.
3. `O(1 / N)` best-iterate step residual: for every `N ≥ 1`, there exists `k < N` with
   `‖y_k - x_k‖² ≤ ‖x_0 - xStar‖² / (N * (1 - α² L²))`.
This differs from `[korpelevich1976]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite korpelevich1976 "Theorem 1 (Monotone extragradient stability)"
    (relation := adapted)]
theorem extragradient_monotone_ergodic_and_fejer {F : H → H} {L α : ℝ} {xStar : H}
    (hL : 0 < L) (hα0 : 0 < α) (hαL : α < 1 / L)
    (hmono : ∀ x y : H, 0 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hlip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hzero : F xStar = 0)
    {x y : ℕ → H}
    (hy : ∀ k : ℕ, y k = x k - α • F (x k))
    (hx : ∀ k : ℕ, x (k + 1) = x k - α • F (y k)) :
    (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖) ∧
    (∀ N : ℕ, (1 - α ^ 2 * L ^ 2) * ∑ k ∈ Finset.range N, ‖y k - x k‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2) ∧
    (∀ N : ℕ, 0 < N → ∃ k ∈ Finset.range N,
      ‖y k - x k‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / (N * (1 - α ^ 2 * L ^ 2))) := by
  have hαL1 : α * L < 1 := (lt_div_iff₀ hL).mp hαL
  have hgap : 0 < 1 - α ^ 2 * L ^ 2 := by nlinarith [mul_pos hα0 hL]
  have hstep_sq (k : ℕ) :
      ‖x (k + 1) - xStar‖ ^ 2 + (1 - α ^ 2 * L ^ 2) * ‖y k - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 := by
    have hid := extragradient_identity (hy k) (hx k) (xStar := xStar)
    have hlip_k : α ^ 2 * ‖F (y k) - F (x k)‖ ^ 2 ≤ α ^ 2 * L ^ 2 * ‖y k - x k‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip (y k) (x k)) 2
      rw [mul_pow] at hsq
      nlinarith [sq_nonneg α]
    have hmono_k : 0 ≤ ⟪F (y k), y k - xStar⟫_ℝ := by
      have := hmono (y k) xStar
      rwa [hzero, sub_zero] at this
    nlinarith
  have hsum (N : ℕ) :
      ‖x N - xStar‖ ^ 2 + (1 - α ^ 2 * L ^ 2) * ∑ k ∈ Finset.range N, ‖y k - x k‖ ^ 2 ≤
        ‖x 0 - xStar‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep_sq N]
  refine ⟨fun k ↦ ?_, fun N ↦ ?_, fun N hN ↦ ?_⟩
  · have h := hstep_sq k
    have hnn : 0 ≤ (1 - α ^ 2 * L ^ 2) * ‖y k - x k‖ ^ 2 := by positivity
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  · linarith [hsum N, sq_nonneg ‖x N - xStar‖]
  · have hmin_ex : ∃ k ∈ Finset.range N,
        ∀ j ∈ Finset.range N, ‖y k - x k‖ ^ 2 ≤ ‖y j - x j‖ ^ 2 :=
      Finset.exists_min_image (Finset.range N) (fun j ↦ ‖y j - x j‖ ^ 2)
        ⟨0, Finset.mem_range.mpr hN⟩
    obtain ⟨k, hk_mem, hk_min⟩ := hmin_ex
    refine ⟨k, hk_mem, ?_⟩
    have hle_sum : (N : ℝ) * ‖y k - x k‖ ^ 2 ≤ ∑ j ∈ Finset.range N, ‖y j - x j‖ ^ 2 := by
      have h := Finset.sum_le_sum hk_min
      simpa using h
    rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hN) hgap)]
    have h1 := hsum N
    have h2 := mul_le_mul_of_nonneg_left hle_sum hgap.le
    nlinarith [sq_nonneg ‖x N - xStar‖]

omit [CompleteSpace H] in
/-- **Optimistic / extragradient state-space IQC LMI certificate (`25.17`, `[mokhtari2020]`).**
Represents optimistic gradient descent `x_{k+1} = x_k - 2 α F(x_k) + α F(x_{k-1})` as a
state-space system on `WithLp 2 (H × H)` with state `ξ_k = (x_k - x*, F(x_{k-1}))`.
If a coercive operator `P : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)` (`c ‖ξ‖² ≤ ⟪ξ, P ξ⟫`,
`c > 0`), rate `ρ ∈ (0, 1)`, and sector multiplier `τ ≥ 0` satisfy the optimistic-gradient IQC LMI
`⟪ξ', P ξ'⟫ - ρ² ⟪ξ, P ξ⟫ + τ ⟪u - m e₁, L e₁ - u⟫ ≤ 0`, then every trajectory with
`IsSectorGrad F m L xStar` satisfies `‖x_k - xStar‖ ≤ √(‖P‖ / c) * ρ^k * ‖ξ_0‖`.
This differs from `[mokhtari2020]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite mokhtari2020 "Theorem 1 (Optimistic gradient and extragradient unification)"
    (relation := adapted)]
theorem extragradient_iqc_lmi_certificate {F : H → H} {m L α c ρ τ : ℝ} {xStar : H}
    (hsec : IsSectorGrad F m L xStar)
    {P : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hc : 0 < c) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (hcoer : ∀ ξ : WithLp 2 (H × H), c * ‖ξ‖ ^ 2 ≤ ⟪ξ, P ξ⟫_ℝ)
    (hlmi : ∀ (ξ : WithLp 2 (H × H)) (u : H),
      let ξ' : WithLp 2 (H × H) :=
        WithLp.toLp 2 (ξ.ofLp.1 - (2 * α) • u + α • ξ.ofLp.2, u)
      ⟪ξ', P ξ'⟫_ℝ - ρ ^ 2 * ⟪ξ, P ξ⟫_ℝ +
        τ * ⟪u - m • ξ.ofLp.1, L • ξ.ofLp.1 - u⟫_ℝ ≤ 0)
    {x : ℕ → H}
    (hstep : ∀ k : ℕ, x (k + 2) = x (k + 1) - (2 * α) • F (x (k + 1)) + α • F (x k)) :
    ∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ≤
        Real.sqrt (‖P‖ / c) * ρ ^ k * ‖(WithLp.toLp 2 (x 1 - xStar, F (x 0)) :
          WithLp 2 (H × H))‖ := by
  let ξ : ℕ → WithLp 2 (H × H) := fun k ↦ WithLp.toLp 2 (x (k + 1) - xStar, F (x k))
  have hP_le (v : WithLp 2 (H × H)) : ⟪v, P v⟫_ℝ ≤ ‖P‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg v)
      linarith)
  have hiter (k : ℕ) : ⟪ξ k, P (ξ k)⟫_ℝ ≤ (ρ ^ 2) ^ k * ⟪ξ 0, P (ξ 0)⟫_ℝ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := hlmi (ξ k) (F (x (k + 1)))
      have hξ_next : WithLp.toLp 2 ((ξ k).ofLp.1 - (2 * α) • F (x (k + 1)) +
          α • (ξ k).ofLp.2, F (x (k + 1))) = ξ (k + 1) := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ rfl
        dsimp only [ξ]
        rw [hstep k]
        abel
      have hsnn : 0 ≤ τ * ⟪F (x (k + 1)) - m • (ξ k).ofLp.1,
          L • (ξ k).ofLp.1 - F (x (k + 1))⟫_ℝ :=
        mul_nonneg hτ (hsec.2 (x (k + 1)))
      dsimp only at hl
      rw [hξ_next] at hl
      have hdec : ⟪ξ (k + 1), P (ξ (k + 1))⟫_ℝ ≤ ρ ^ 2 * ⟪ξ k, P (ξ k)⟫_ℝ := by linarith
      calc ⟪ξ (k + 1), P (ξ (k + 1))⟫_ℝ
          ≤ ρ ^ 2 * ⟪ξ k, P (ξ k)⟫_ℝ := hdec
        _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ k * ⟪ξ 0, P (ξ 0)⟫_ℝ) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
        _ = (ρ ^ 2) ^ (k + 1) * ⟪ξ 0, P (ξ 0)⟫_ℝ := by rw [pow_succ']; ring
  intro k
  have hfst : ‖x (k + 1) - xStar‖ ≤ ‖ξ k‖ := by
    have hsq : ‖(ξ k).ofLp.1‖ ^ 2 + ‖(ξ k).ofLp.2‖ ^ 2 = ‖ξ k‖ ^ 2 := by
      simpa [sq] using (WithLp.prod_norm_sq_eq_of_L2 (ξ k)).symm
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(ξ k).ofLp.2‖]) (norm_nonneg _)
  have hsq : ‖ξ k‖ ^ 2 ≤ (‖P‖ / c) * (ρ ^ k) ^ 2 * ‖ξ 0‖ ^ 2 := by
    have hρ2 : (ρ ^ 2) ^ k = (ρ ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]
    have h1 : c * ‖ξ k‖ ^ 2 ≤ (ρ ^ k) ^ 2 * (‖P‖ * ‖ξ 0‖ ^ 2) := by
      rw [← hρ2]
      exact (hcoer _).trans ((hiter k).trans (mul_le_mul_of_nonneg_left (hP_le _)
        (pow_nonneg (sq_nonneg ρ) k)))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    linarith [show c⁻¹ * ((ρ ^ k) ^ 2 * (‖P‖ * ‖ξ 0‖ ^ 2)) =
      (‖P‖ / c) * (ρ ^ k) ^ 2 * ‖ξ 0‖ ^ 2 by ring]
  have hrhs : (Real.sqrt (‖P‖ / c) * ρ ^ k * ‖ξ 0‖) ^ 2 =
      (‖P‖ / c) * (ρ ^ k) ^ 2 * ‖ξ 0‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hc.le)]
  exact hfst.trans (le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity))

/-! ### `25.18` Stochastic algorithm stability certificates -/

omit [CompleteSpace H] in
/-- **Mean-square stability of constant-step stochastic gradient descent (`25.18`,
`[robbins1951]`).**
Let `g : H → H` on an arbitrary real inner product space `H` be `μ`-strongly monotone and
`L`-Lipschitz (`0 < μ`, `0 < L`, `g xStar = 0`) on a probability space `(Ω, mΩ, μ_prob)`.
Consider noisy iterations `x_{k+1} ω = x_k ω - α (g (x_k ω) + ξ_k ω)` with orthogonal
zero-mean noise `∫ ω, ⟪x_k ω - xStar - α g (x_k ω), ξ_k ω⟫ ∂μ_prob = 0` and bounded variance
`∫ ω, ‖ξ_k ω‖² ∂μ_prob ≤ σ²`. For any step size `0 < α < 2 μ / L²`, letting
`ρ = 1 - 2 α μ + α² L² ∈ [0, 1)`, every iterate satisfies
`∫ ω, ‖x_k ω - xStar‖² ∂μ_prob ≤ ρ^k * ∫ ω, ‖x_0 ω - xStar‖² ∂μ_prob + α * σ² / (2 μ - α L²)`.
This differs from `[robbins1951]` by operating on arbitrary real inner product spaces `H` and
probability spaces `(Ω, mΩ, μ_prob)` (in fact, arbitrary measure spaces). -/
@[main_result, cite robbins1951 "Theorem 1 (Stochastic approximation mean-square stability)"
    (relation := adapted)]
theorem stochastic_gd_mean_square_constant_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μp : Measure Ω}
    {g : H → H} {μ L α σ : ℝ} {xStar : H}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hα0 : 0 < α) (hαL : α < 2 * μ / L ^ 2)
    (hmono : ∀ x : H, μ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ)
    (hlip : ∀ x : H, ‖g x‖ ≤ L * ‖x - xStar‖)
    {x ξ : ℕ → Ω → H}
    (hstep : ∀ (k : ℕ) (ω : Ω), x (k + 1) ω = x k ω - α • (g (x k ω) + ξ k ω))
    (hx_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μp)
    (hξ_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μp)
    (hcross_int : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ) μp)
    (horth : ∀ k : ℕ, ∫ ω, ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ ∂μp = 0)
    (hvar : ∀ k : ℕ, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μp ≤ σ ^ 2) :
    let ρ : ℝ := 1 - 2 * α * μ + α ^ 2 * L ^ 2
    0 ≤ ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μp ≤
          ρ ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μp) + α * σ ^ 2 / (2 * μ - α * L ^ 2) := by
  intro ρ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hden : 0 < 2 * μ - α * L ^ 2 := by
    have h1 : α * L ^ 2 < 2 * μ := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hαL
    linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith [sq_nonneg (α * L - 1)]
  have hdec (k : ℕ) :
      ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μp ≤
        ρ * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μp) + α ^ 2 * σ ^ 2 := by
    have hpt (ω : Ω) :
        ‖x (k + 1) ω - xStar‖ ^ 2 ≤
          ρ * ‖x k ω - xStar‖ ^ 2 -
            2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ +
            α ^ 2 * ‖ξ k ω‖ ^ 2 := by
      have heq : x (k + 1) ω - xStar = (x k ω - xStar - α • g (x k ω)) - α • ξ k ω := by
        rw [hstep k ω]; module
      have hdet : ‖x k ω - xStar - α • g (x k ω)‖ ^ 2 ≤ ρ * ‖x k ω - xStar‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0.le,
          real_inner_smul_right, real_inner_comm (g (x k ω)) (x k ω - xStar)]
        have hg_sq : ‖g (x k ω)‖ ^ 2 ≤ L ^ 2 * ‖x k ω - xStar‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hlip (x k ω)) 2
          rwa [mul_pow] at this
        have hmo := hmono (x k ω)
        dsimp only [ρ]; nlinarith
      rw [heq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0.le, real_inner_smul_right]
      linarith
    have hint_rhs : Integrable (fun ω ↦
        ρ * ‖x k ω - xStar‖ ^ 2 -
          2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ +
          α ^ 2 * ‖ξ k ω‖ ^ 2) μp :=
      (((hx_int k).const_mul ρ).sub ((hcross_int k).const_mul (2 * α))).add
        ((hξ_int k).const_mul (α ^ 2))
    have hle := integral_mono (hx_int (k + 1)) hint_rhs hpt
    have hsplit : (∫ ω, ρ * ‖x k ω - xStar‖ ^ 2 -
          2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ + α ^ 2 * ‖ξ k ω‖ ^ 2 ∂μp) =
        ρ * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μp) -
          2 * α * (∫ ω, ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ ∂μp) +
          α ^ 2 * (∫ ω, ‖ξ k ω‖ ^ 2 ∂μp) := by
      have h1 : (∫ ω, (ρ * ‖x k ω - xStar‖ ^ 2 -
            2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ) +
            α ^ 2 * ‖ξ k ω‖ ^ 2 ∂μp) =
          (∫ ω, ρ * ‖x k ω - xStar‖ ^ 2 -
            2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ ∂μp) +
          (∫ ω, α ^ 2 * ‖ξ k ω‖ ^ 2 ∂μp) :=
        integral_add (((hx_int k).const_mul ρ).sub ((hcross_int k).const_mul (2 * α)))
          ((hξ_int k).const_mul (α ^ 2))
      have h2 : (∫ ω, ρ * ‖x k ω - xStar‖ ^ 2 -
            2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ ∂μp) =
          (∫ ω, ρ * ‖x k ω - xStar‖ ^ 2 ∂μp) -
          (∫ ω, 2 * α * ⟪x k ω - xStar - α • g (x k ω), ξ k ω⟫_ℝ ∂μp) :=
        integral_sub ((hx_int k).const_mul ρ) ((hcross_int k).const_mul (2 * α))
      rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit, horth k, mul_zero, sub_zero] at hle
    exact hle.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hvar k) (sq_nonneg α)) _)
  refine ⟨hρ0, hρ1, fun k ↦ ?_⟩
  have h1ρ : 1 - ρ = α * (2 * μ - α * L ^ 2) := by dsimp [ρ]; ring
  have hball : α ^ 2 * σ ^ 2 / (1 - ρ) = α * σ ^ 2 / (2 * μ - α * L ^ 2) := by
    rw [h1ρ]; field_simp [hα0.ne', hden.ne']
  rw [← hball]
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
    exact div_nonneg (by positivity) h1ρ_pos.le
  | succ k ih =>
    calc ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μp
        ≤ ρ * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μp) + α ^ 2 * σ ^ 2 := hdec k
      _ ≤ ρ * (ρ ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μp) + α ^ 2 * σ ^ 2 / (1 - ρ)) +
            α ^ 2 * σ ^ 2 := by linarith [mul_le_mul_of_nonneg_left ih hρ0]
      _ = ρ ^ (k + 1) * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μp) + α ^ 2 * σ ^ 2 / (1 - ρ) := by
          rw [pow_succ']; field_simp [h1ρ_pos.ne']; ring

/-- **Robbins–Monro almost-supermartingale expectation certificate (`25.18`, `[robbins1951]`).**
Let `V, D : ℕ → Ω → ℝ` be nonnegative integrable processes on a probability space `(Ω, mΩ, μp)`
satisfying the Robbins–Siegmund expectation recursion
`𝔼[V (k + 1)] ≤ (1 + b_k) 𝔼[V k] - α_k 𝔼[D k] + c_k` with `b_k, c_k, α_k ≥ 0`.
Then for every `N : ℕ`:
1. Uniform `L¹` Lyapunov bound:
   `𝔼[V N] ≤ exp (∑_{k < N} b_k) * (𝔼[V 0] + ∑_{k < N} c_k)`.
2. Weighted descent summability:
   `∑_{k < N} α_k * 𝔼[D k] ≤ exp (∑_{k < N} b_k) * (𝔼[V 0] + ∑_{k < N} c_k)`.
This differs from `[robbins1951]` by holding on arbitrary measure spaces `(Ω, mΩ, μp)`. -/
@[main_result, cite robbins1951 "Theorem 2 (Robbins-Monro diminishing-step stability)"
    (relation := adapted)]
theorem stochastic_gd_robbins_monro_supermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μp : Measure Ω}
    {V D : ℕ → Ω → ℝ} {α b c : ℕ → ℝ}
    (hV_nn : ∀ k ω, 0 ≤ V k ω) (hD_nn : ∀ k ω, 0 ≤ D k ω)
    (hα_nn : ∀ k, 0 ≤ α k) (hb_nn : ∀ k, 0 ≤ b k) (hc_nn : ∀ k, 0 ≤ c k)
    (hrec : ∀ k : ℕ,
      (∫ ω, V (k + 1) ω ∂μp) ≤
        (1 + b k) * (∫ ω, V k ω ∂μp) - α k * (∫ ω, D k ω ∂μp) + c k) :
    ∀ N : ℕ,
      (∫ ω, V N ω ∂μp) ≤
        Real.exp (∑ k ∈ Finset.range N, b k) *
          ((∫ ω, V 0 ω ∂μp) + ∑ k ∈ Finset.range N, c k) ∧
      ∑ k ∈ Finset.range N, α k * (∫ ω, D k ω ∂μp) ≤
        Real.exp (∑ k ∈ Finset.range N, b k) *
          ((∫ ω, V 0 ω ∂μp) + ∑ k ∈ Finset.range N, c k) := by
  have hEV_nn (k : ℕ) : 0 ≤ ∫ ω, V k ω ∂μp := integral_nonneg (hV_nn k)
  have hED_nn (k : ℕ) : 0 ≤ ∫ ω, D k ω ∂μp := integral_nonneg (hD_nn k)
  have hjoint (N : ℕ) :
      (∫ ω, V N ω ∂μp) + ∑ k ∈ Finset.range N, α k * (∫ ω, D k ω ∂μp) ≤
        Real.exp (∑ k ∈ Finset.range N, b k) *
          ((∫ ω, V 0 ω ∂μp) + ∑ k ∈ Finset.range N, c k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h1b : 1 + b N ≤ Real.exp (b N) := by linarith [Real.add_one_le_exp (b N)]
      have h1exp : 1 ≤ Real.exp (∑ k ∈ Finset.range N, b k) :=
        Real.one_le_exp (Finset.sum_nonneg fun k _ ↦ hb_nn k)
      have h2exp : 1 ≤ Real.exp (b N) := Real.one_le_exp (hb_nn N)
      have hr := hrec N
      have hS_nn : 0 ≤ ∑ k ∈ Finset.range N, α k * (∫ ω, D k ω ∂μp) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα_nn k) (hED_nn k)
      have hc_term : c N ≤ Real.exp (∑ k ∈ Finset.range N, b k) * Real.exp (b N) * c N := by
        have hmul : 1 ≤ Real.exp (∑ k ∈ Finset.range N, b k) * Real.exp (b N) := by nlinarith
        nlinarith [hc_nn N]
      have hmul_ih : (1 + b N) * ((∫ ω, V N ω ∂μp) +
            ∑ k ∈ Finset.range N, α k * (∫ ω, D k ω ∂μp)) ≤
          Real.exp (b N) * (Real.exp (∑ k ∈ Finset.range N, b k) *
            ((∫ ω, V 0 ω ∂μp) + ∑ k ∈ Finset.range N, c k)) :=
        mul_le_mul h1b ih (add_nonneg (hEV_nn N) hS_nn) (Real.exp_pos _).le
      have hD_extra : 0 ≤ b N * ∑ k ∈ Finset.range N, α k * (∫ ω, D k ω ∂μp) :=
        mul_nonneg (hb_nn N) hS_nn
      linarith
  intro N
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range N, α k * (∫ ω, D k ω ∂μp) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα_nn k) (hED_nn k)
  exact ⟨by linarith [hjoint N], by linarith [hjoint N, hEV_nn N]⟩

/-- **Mean-square input-to-state stability (ISS) certificate (`25.18`, `[polyak1992]`).**
Let `V : ℕ → Ω → ℝ` be a nonnegative process on a probability space `(Ω, mΩ, μp)` satisfying
the contractive stochastic Lyapunov inequality `𝔼[V (k + 1)] ≤ ρ 𝔼[V k] + b 𝔼[‖w k‖²]` with
`0 ≤ ρ < 1`, `b ≥ 0`, and `𝔼[‖w k‖²] ≤ σ²`. Then:
1. Pointwise ISS envelope: `𝔼[V k] ≤ ρ^k 𝔼[V 0] + (b / (1 - ρ)) * σ²`.
2. Cesàro average steady-state bound: for every `N ≥ 1`,
   `(1 / N) * ∑_{k < N} 𝔼[V k] ≤ 𝔼[V 0] / (N * (1 - ρ)) + (b / (1 - ρ)) * σ²`.
This differs from `[polyak1992]` by holding on arbitrary measure spaces `(Ω, mΩ, μp)` and
arbitrary real normed noise spaces `E`. -/
@[main_result, cite polyak1992 "Theorem 1 (Stochastic input-to-state stability)"
    (relation := adapted)]
theorem stochastic_algorithm_iss_mean_square_cert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μp : Measure Ω}
    [NormedAddCommGroup E]
    {V : ℕ → Ω → ℝ} {w : ℕ → Ω → E} {ρ b σ : ℝ}
    (hV_nn : ∀ k ω, 0 ≤ V k ω) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hrec : ∀ k : ℕ, (∫ ω, V (k + 1) ω ∂μp) ≤ ρ * (∫ ω, V k ω ∂μp) + b * (∫ ω, ‖w k ω‖ ^ 2 ∂μp))
    (hnoise : ∀ k : ℕ, ∫ ω, ‖w k ω‖ ^ 2 ∂μp ≤ σ ^ 2) :
    (∀ k : ℕ, (∫ ω, V k ω ∂μp) ≤ ρ ^ k * (∫ ω, V 0 ω ∂μp) + b * σ ^ 2 / (1 - ρ)) ∧
    (∀ N : ℕ, 0 < N →
      (∑ k ∈ Finset.range N, ∫ ω, V k ω ∂μp) / N ≤
        (∫ ω, V 0 ω ∂μp) / (N * (1 - ρ)) + b * σ ^ 2 / (1 - ρ)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hstep (k : ℕ) : (∫ ω, V (k + 1) ω ∂μp) ≤ ρ * (∫ ω, V k ω ∂μp) + b * σ ^ 2 := by
    linarith [hrec k, mul_le_mul_of_nonneg_left (hnoise k) hb]
  have hpt (k : ℕ) : (∫ ω, V k ω ∂μp) ≤ ρ ^ k * (∫ ω, V 0 ω ∂μp) + b * σ ^ 2 / (1 - ρ) := by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
      exact div_nonneg (mul_nonneg hb (sq_nonneg σ)) h1ρ.le
    | succ k ih =>
      calc ∫ ω, V (k + 1) ω ∂μp
          ≤ ρ * (∫ ω, V k ω ∂μp) + b * σ ^ 2 := hstep k
        _ ≤ ρ * (ρ ^ k * (∫ ω, V 0 ω ∂μp) + b * σ ^ 2 / (1 - ρ)) + b * σ ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left ih hρ0]
        _ = ρ ^ (k + 1) * (∫ ω, V 0 ω ∂μp) + b * σ ^ 2 / (1 - ρ) := by
            rw [pow_succ']; field_simp [h1ρ.ne']; ring
  refine ⟨hpt, fun N hN ↦ ?_⟩
  have hsum_le : ∑ k ∈ Finset.range N, (∫ ω, V k ω ∂μp) ≤
      (∫ ω, V 0 ω ∂μp) / (1 - ρ) + N * (b * σ ^ 2 / (1 - ρ)) := by
    have htele : (1 - ρ) * ∑ k ∈ Finset.range N, (∫ ω, V k ω ∂μp) ≤
        (∫ ω, V 0 ω ∂μp) + N * (b * σ ^ 2) := by
      have hEVN : 0 ≤ ∫ ω, V N ω ∂μp := integral_nonneg (hV_nn N)
      have hsum_r : ∑ k ∈ Finset.range N, (∫ ω, V (k + 1) ω ∂μp) ≤
          ρ * ∑ k ∈ Finset.range N, (∫ ω, V k ω ∂μp) + N * (b * σ ^ 2) := by
        have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
        simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
      have hshift : (∑ k ∈ Finset.range N, ∫ ω, V (k + 1) ω ∂μp) + ∫ ω, V 0 ω ∂μp =
          (∑ k ∈ Finset.range N, ∫ ω, V k ω ∂μp) + ∫ ω, V N ω ∂μp := by
        have h1 := Finset.sum_range_succ' (fun k ↦ ∫ ω, V k ω ∂μp) N
        have h2 := Finset.sum_range_succ (fun k ↦ ∫ ω, V k ω ∂μp) N
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left htele (inv_pos.mpr h1ρ).le
    rw [← mul_assoc, inv_mul_cancel₀ h1ρ.ne', one_mul] at this
    linarith [show (1 - ρ)⁻¹ * ((∫ ω, V 0 ω ∂μp) + N * (b * σ ^ 2)) =
      (∫ ω, V 0 ω ∂μp) / (1 - ρ) + N * (b * σ ^ 2 / (1 - ρ)) by ring]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hN_pos]
  calc ∑ k ∈ Finset.range N, ∫ ω, V k ω ∂μp
      ≤ (∫ ω, V 0 ω ∂μp) / (1 - ρ) + N * (b * σ ^ 2 / (1 - ρ)) := hsum_le
    _ = ((∫ ω, V 0 ω ∂μp) / (N * (1 - ρ)) + b * σ ^ 2 / (1 - ρ)) * N := by
        field_simp [hN_pos.ne', h1ρ.ne']

end OptimizationDynamics.Systems
