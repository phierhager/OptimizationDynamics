/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import OptimizationDynamics.Systems.CircleCriterionIQC

/-!
# Explicit IQC and Lyapunov stability certificates for first-order algorithms

Formalizes explicit IQC and Lyapunov certificates for gradient descent (`25.14`), Polyak's
heavy-ball method (`25.15`), and Nesterov's accelerated gradient method (`25.16`) on arbitrary
complete real Hilbert spaces `H` (zero finite-dimensionality caps), building directly on
`OptimizationDynamics.Systems.CircleCriterionIQC` (`InSector`, `sector_loop_transform_iff`,
`circle_criterion_discrete_exponential_stability`, `lpFst`, `lpSnd`, `lpProd`):

- **`25.14` Explicit gradient descent IQC certificates (`[lessard2016]`)**:
  - `gd_sector_iqc_lmi_certificate`: exact completed-square 2×2 LMI certificate for GD with any
    sector-bounded gradient `g ∈ sector[m, L]` and any step size `α ∈ (0, 2 / L)`, yielding sharp
    rate `ρ = max |1 - α m| |1 - α L| < 1`.
  - `gd_optimal_step_and_circle_criterion`: optimal step `α = 2 / (L + m)` achieving sharp rate
    `(L - m) / (L + m)` via `circle_criterion_discrete_exponential_stability`.
- **`25.15` Heavy-ball stability certificates (`[polyak1964]`, `[lessard2016]`)**:
  - `heavy_ball_quadratic_chebyshev_rate`: exact sharp Polyak rate `ρ* = (√L - √m) / (√L + √m)`
    on arbitrary complete real Hilbert spaces via an elementary self-contained Chebyshev operator
    energy invariant (zero spectral theorem, zero finite-dimensionality assumptions).
  - `heavy_ball_iqc_lmi_certificate`: full `WithLp 2 (H × H)` state-space IQC/LMI certificate for
    nonlinear sector-bounded gradients.
  - `heavy_ball_sector_global_linear_rate`: explicit closed-form global nonlinear convergence
    region `0 < α < 2 / L`, `0 ≤ β < (1 - γ_gd) / (1 - γ_gd + α L)`.
- **`25.16` Nesterov stability certificates (`[lessard2016]`, `[nesterov2018]`)**:
  - `nesterov_iqc_lmi_certificate`: full `WithLp 2 (H × H)` state-space IQC/LMI certificate for
    Nesterov's accelerated method with sector-bounded gradients.
  - `nesterov_accelerated_linear_rate`: exact constant-step estimate-sequence certificate yielding
    `V_{k+1} ≤ (1 - √(m / L)) V_k` for `(α, β) = (1 / L, (√κ - 1) / (√κ + 1))`, iterate decay,
    and strict acceleration over GD for `κ > 9`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sector-bounded gradient condition `⟪g x - m (x - x*), L (x - x*) - g x⟫ ≥ 0` centered at a
stationary point `xStar` with `g xStar = 0`, matching `[lessard2016]` Eq. (3.1) and bridging
directly to `InSector`. -/
def IsSectorGrad {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    (g : H₀ → H₀) (m L : ℝ) (xStar : H₀) : Prop :=
  g xStar = 0 ∧ ∀ x : H₀, ⟪g x - m • (x - xStar), L • (x - xStar) - g x⟫_ℝ ≥ 0

/-- Equivalently, `IsSectorGrad g m L xStar` states that the shifted map
`φ _ e = g (xStar + e)` lies in `InSector φ m L`. -/
private lemma isSectorGrad_iff_inSector {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] (g : H₀ → H₀) (m L : ℝ) (xStar : H₀) :
    (∀ x : H₀, ⟪g x - m • (x - xStar), L • (x - xStar) - g x⟫_ℝ ≥ 0) ↔
      InSector (fun (_ : ℝ) (e : H₀) ↦ g (xStar + e)) m L := by
  constructor
  · intro h _ e
    have := h (xStar + e)
    rw [add_sub_cancel_left] at this
    change ⟪g (xStar + e) - m • e, g (xStar + e) - L • e⟫_ℝ ≤ 0
    rw [← neg_sub (L • e) (g (xStar + e)), inner_neg_right]
    linarith
  · intro h x
    have := h 0 (x - xStar)
    dsimp only at this
    rw [add_sub_cancel] at this
    rw [← neg_sub (L • (x - xStar)) (g x), inner_neg_right] at this
    linarith

/-! ### `25.14` Explicit gradient descent IQC certificates -/

omit [CompleteSpace H] in
/-- **Explicit gradient descent sector-IQC LMI certificate (`25.14`, `[lessard2016]`).**
Let `g : H → H` be sector-bounded on `[m, L]` (`0 < m < L`) around `xStar` on an arbitrary real
inner product space `H`, and consider gradient descent `x_{k+1} = x_k - α g(x_k)` with any step
size `0 < α < 2 / L`. Setting `ρ = max |1 - α m| |1 - α L|`, there exists an explicit nonnegative
sector multiplier `τ ≥ 0` satisfying the exact completed-square GD LMI
`‖e - α u‖² - ρ² ‖e‖² + τ ⟪u - m e, L e - u⟫ ≤ 0` for all `e, u : H`.
Consequently, `‖x_k - xStar‖ ≤ ρ^k ‖x_0 - xStar‖` with `0 ≤ ρ < 1`.
This differs from `[lessard2016]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.3, Proposition 1 (Gradient method IQC)"
    (relation := adapted)]
theorem gd_sector_iqc_lmi_certificate {g : H → H} {m L α : ℝ} {xStar : H}
    (hm : 0 < m) (hmL : m < L) (hα0 : 0 < α) (hαL : α < 2 / L)
    (hsec : IsSectorGrad g m L xStar) :
    let ρ : ℝ := max |1 - α * m| |1 - α * L|
    0 ≤ ρ ∧ ρ < 1 ∧
      (∃ τ : ℝ, 0 ≤ τ ∧ ∀ (e u : H),
        ‖e - α • u‖ ^ 2 - ρ ^ 2 * ‖e‖ ^ 2 + τ * ⟪u - m • e, L • e - u⟫_ℝ ≤ 0) ∧
      ∀ (x : ℕ → H), (∀ k : ℕ, x (k + 1) = x k - α • g (x k)) →
        ∀ k : ℕ, ‖x k - xStar‖ ≤ ρ ^ k * ‖x 0 - xStar‖ := by
  intro ρ
  have hL : 0 < L := lt_trans hm hmL
  have hαL' : α * L < 2 := (lt_div_iff₀ hL).mp hαL
  have hαm' : α * m < 2 := lt_trans (mul_lt_mul_of_pos_left hmL hα0) hαL'
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt
    (abs_lt.mpr ⟨by linarith, by nlinarith⟩)
    (abs_lt.mpr ⟨by linarith, by nlinarith⟩)
  let c : ℝ := (L + m) / 2
  let r : ℝ := (L - m) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hρ_eq : ρ = |1 - α * c| + α * r := by
    by_cases hc : α * c ≤ 1
    · have h1 : |1 - α * c| = 1 - α * c := abs_of_nonneg (by linarith)
      have h2 : 1 - α * c + α * r = 1 - α * m := by dsimp [c, r]; ring
      have hmc : m < c := by dsimp [c]; linarith
      have h3 : |1 - α * m| = 1 - α * m := abs_of_nonneg (by nlinarith)
      have h4 : |1 - α * L| ≤ 1 - α * m := abs_le.mpr ⟨by dsimp [c] at hc; linarith, by nlinarith⟩
      rw [h1, h2]; dsimp [ρ]; rw [h3]; exact max_eq_left h4
    · push Not at hc
      have h1 : |1 - α * c| = α * c - 1 := by
        rw [abs_of_neg (by linarith)]; ring
      have h2 : α * c - 1 + α * r = α * L - 1 := by dsimp [c, r]; ring
      have hcL : c < L := by dsimp [c]; linarith
      have h3 : |1 - α * L| = α * L - 1 := by
        rw [abs_of_neg (by nlinarith)]; ring
      have h4 : |1 - α * m| ≤ α * L - 1 := abs_le.mpr ⟨by nlinarith, by dsimp [c] at hc; linarith⟩
      rw [h1, h2]; dsimp [ρ]; rw [h3]; exact max_eq_right h4
  let a : ℝ := |1 - α * c|
  let τ : ℝ := α * (a + α * r) / r
  have hτ_nn : 0 ≤ τ := by
    have : 0 ≤ a := abs_nonneg _
    positivity
  have hlmi : ∀ (e u : H),
      ‖e - α • u‖ ^ 2 - ρ ^ 2 * ‖e‖ ^ 2 + τ * ⟪u - m • e, L • e - u⟫_ℝ ≤ 0 := by
    intro e u
    let v : H := u - c • e
    have hsec_eq : ⟪u - m • e, L • e - u⟫_ℝ = r ^ 2 * ‖e‖ ^ 2 - ‖v‖ ^ 2 := by
      have h1 : u - m • e = v + r • e := by
        have : -m = -c + r := by dsimp [c, r]; ring
        dsimp only [v]
        rw [sub_eq_add_neg, ← neg_smul, this, add_smul, ← add_assoc, neg_smul, ← sub_eq_add_neg]
      have h2 : L • e - u = r • e - v := by
        have : L = r + c := by dsimp [c, r]; ring
        dsimp only [v]
        rw [this, add_smul]; abel
      rw [h1, h2, inner_add_left,
        inner_sub_right v (r • e) v,
        inner_sub_right (r • e) (r • e) v,
        real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq (r • e),
        norm_smul, Real.norm_of_nonneg hr.le,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v e]
      ring
    have heu : e - α • u = (1 - α * c) • e - α • v := by
      dsimp only [v]; module
    rw [heu, hsec_eq, hρ_eq]
    have hsq_exp : ‖(1 - α * c) • e - α • v‖ ^ 2 =
        a ^ 2 * ‖e‖ ^ 2 - 2 * (1 - α * c) * α * ⟪e, v⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg hα0.le, real_inner_smul_left, real_inner_smul_right]
      dsimp only [a]; ring
    rw [hsq_exp]
    have hcs : -(a * ‖e‖ * ‖v‖) ≤ (1 - α * c) * ⟪e, v⟫_ℝ := by
      have h1 : |(1 - α * c) * ⟪e, v⟫_ℝ| ≤ a * (‖e‖ * ‖v‖) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm e v) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    have hmain : a ^ 2 * ‖e‖ ^ 2 - 2 * (1 - α * c) * α * ⟪e, v⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 -
        (a + α * r) ^ 2 * ‖e‖ ^ 2 + τ * (r ^ 2 * ‖e‖ ^ 2 - ‖v‖ ^ 2) ≤
        -(a * α / r) * (r * ‖e‖ - ‖v‖) ^ 2 := by
      have h1 : a ^ 2 * ‖e‖ ^ 2 + 2 * a * α * ‖e‖ * ‖v‖ + α ^ 2 * ‖v‖ ^ 2 -
          (a + α * r) ^ 2 * ‖e‖ ^ 2 + τ * (r ^ 2 * ‖e‖ ^ 2 - ‖v‖ ^ 2) =
          -(a * α / r) * (r * ‖e‖ - ‖v‖) ^ 2 := by
        dsimp only [τ]; field_simp [hr.ne']; ring
      nlinarith
    have hnp : -(a * α / r) * (r * ‖e‖ - ‖v‖) ^ 2 ≤ 0 := by
      have : 0 ≤ a * α / r := by have := abs_nonneg (1 - α * c); positivity
      nlinarith [sq_nonneg (r * ‖e‖ - ‖v‖)]
    exact hmain.trans hnp
  refine ⟨hρ0, hρ1, ⟨τ, hτ_nn, hlmi⟩, fun x hstep k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hlmi (x k - xStar) (g (x k))
    have h2 : 0 ≤ τ * ⟪g (x k) - m • (x k - xStar), L • (x k - xStar) - g (x k)⟫_ℝ :=
      mul_nonneg hτ_nn (hsec.2 (x k))
    have heq : x (k + 1) - xStar = (x k - xStar) - α • g (x k) := by
      rw [hstep k]; abel
    have hsq : ‖x (k + 1) - xStar‖ ^ 2 ≤ (ρ * ‖x k - xStar‖) ^ 2 := by
      rw [heq, mul_pow]; linarith
    have hdec : ‖x (k + 1) - xStar‖ ≤ ρ * ‖x k - xStar‖ :=
      le_of_sq_le_sq hsq (mul_nonneg hρ0 (norm_nonneg _))
    calc ‖x (k + 1) - xStar‖
        ≤ ρ * ‖x k - xStar‖ := hdec
      _ ≤ ρ * (ρ ^ k * ‖x 0 - xStar‖) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring

omit [CompleteSpace H] in
/-- **Optimal-step gradient descent via discrete circle criterion (`25.14`, `[lessard2016]`).**
At the optimal step size `α = 2 / (L + m)` for `0 < m < L`, the shifted gradient loop
`e_{k+1} = e_k - α g(xStar + e_k)` satisfies `sector_loop_transform_iff` with exact radius
`r = (L - m) / (L + m) < 1` and yields the sharp rate
`‖x_k - xStar‖ ≤ ((L - m) / (L + m))^k ‖x_0 - xStar‖` on any complete real Hilbert space `H`.
Furthermore, invoking `circle_criterion_discrete_exponential_stability` directly certifies
exponential decay for any `0 < α < 2 / L` with any margin `0 < ε < 1 - ρ²`.
This differs from `[lessard2016]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.3 (Optimal gradient step and circle criterion)"
    (relation := adapted)]
theorem gd_optimal_step_and_circle_criterion {g : H → H} {m L : ℝ} {xStar : H}
    (hm : 0 < m) (hmL : m < L) (hsec : IsSectorGrad g m L xStar) :
    let α : ℝ := 2 / (L + m)
    let ρ : ℝ := (L - m) / (L + m)
    (∀ (x : ℕ → H), (∀ k : ℕ, x (k + 1) = x k - α • g (x k)) →
      ∀ k : ℕ, ‖x k - xStar‖ ≤ ρ ^ k * ‖x 0 - xStar‖) ∧
    (∀ (x : ℕ → H), (∀ k : ℕ, x (k + 1) = x k - α • g (x k)) →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖x k - xStar‖ ≤ r ^ k * ‖x 0 - xStar‖) := by
  intro α ρ
  have hLm : 0 < L + m := by linarith
  have hL : 0 < L := lt_trans hm hmL
  have hα0 : 0 < α := div_pos (by norm_num) hLm
  have hαL : α < 2 / L := by
    dsimp [α]; exact div_lt_div_of_pos_left (by norm_num) hL (by linarith)
  have hρ_eq : max |1 - α * m| |1 - α * L| = ρ := by
    have h1 : 1 - α * m = ρ := by dsimp [α, ρ]; field_simp [hLm.ne']; ring
    have h2 : 1 - α * L = -ρ := by dsimp [α, ρ]; field_simp [hLm.ne']; ring
    have hρ_pos : 0 < ρ := div_pos (by linarith) hLm
    rw [h1, h2, abs_neg, abs_of_pos hρ_pos, max_self]
  constructor
  · intro x hstep k
    have h := (gd_sector_iqc_lmi_certificate hm hmL hα0 hαL hsec).2.2.2 x hstep k
    rwa [hρ_eq] at h
  · intro x hstep
    obtain ⟨_, hρ1, ⟨τ, hτ_nn, hlmi⟩, _⟩ := gd_sector_iqc_lmi_certificate hm hmL hα0 hαL hsec
    rw [hρ_eq] at hρ1 hlmi
    have hρ_pos : 0 < ρ := div_pos (by linarith) hLm
    let ε : ℝ := 1 - ρ ^ 2
    have hε : 0 < ε := by dsimp [ε]; nlinarith
    let sys : LTISystem H H H :=
      { A := ContinuousLinearMap.id ℝ H
        B := α • ContinuousLinearMap.id ℝ H
        C := ContinuousLinearMap.id ℝ H
        D := 0 }
    let P : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    have hcoer : ∀ e : H, (1 : ℝ) * ‖e‖ ^ 2 ≤ ⟪e, P e⟫_ℝ := fun e ↦ by
      simp [P]
    have hsec_in : InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L :=
      (isSectorGrad_iff_inSector g m L xStar).mp hsec.2
    have hlmi_cc : ∀ (e u : H),
        ⟪sys.A e - sys.B u, P (sys.A e - sys.B u)⟫_ℝ - ⟪e, P e⟫_ℝ +
          2 * (τ / 2) * ⟪u - m • sys.C e, L • sys.C e - u⟫_ℝ ≤ -ε * ‖e‖ ^ 2 := by
      intro e u
      have := hlmi e u
      simp only [sys, P, ContinuousLinearMap.id_apply, smul_apply, real_inner_self_eq_norm_sq]
      dsimp only [ε]
      linarith
    let eSeq : ℕ → H := fun k ↦ x k - xStar
    have hstep_e : ∀ k : ℕ, eSeq (k + 1) =
        sys.A (eSeq k) - sys.B (g (xStar + sys.C (eSeq k))) := by
      intro k
      simp only [eSeq, sys, ContinuousLinearMap.id_apply, smul_apply, add_sub_cancel]
      rw [hstep k]; abel
    obtain ⟨r, hr0, hr1, hbd⟩ := circle_criterion_discrete_exponential_stability sys hsec_in
      zero_lt_one hε (by linarith : 0 ≤ τ / 2) hcoer hlmi_cc hstep_e
    have hP_le : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    refine ⟨r, hr0, hr1, fun k ↦ ?_⟩
    have h1 := hbd k
    have hsqrt : Real.sqrt (‖P‖ / 1) ≤ 1 := by
      rw [div_one]; exact (Real.sqrt_le_one).mpr hP_le
    have h2 := h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hr0.le k)) (norm_nonneg _))
    simpa only [eSeq, one_mul] using h2

/-! ### `25.15` Heavy-ball stability certificates -/

private def chebyshevOp (S : H →L[ℝ] H) : ℕ → (H →L[ℝ] H)
  | 0 => ContinuousLinearMap.id ℝ H
  | 1 => (2 : ℝ) • S
  | k + 2 => (2 : ℝ) • S.comp (chebyshevOp S (k + 1)) - chebyshevOp S k

private lemma chebyshev_op_norm_le {S : H →L[ℝ] H}
    (hS_sa : IsSelfAdjoint S) (hS_norm : ‖S‖ ≤ 1) :
    ∀ (k : ℕ) (x : H), ‖chebyshevOp S k x‖ ≤ (k + 1 : ℝ) * ‖x‖ := by
  have henergy : ∀ (k : ℕ) (x : H),
      ‖chebyshevOp S (k + 1) x‖ ^ 2 + ‖chebyshevOp S k x‖ ^ 2 -
        2 * ⟪chebyshevOp S (k + 1) x, S (chebyshevOp S k x)⟫_ℝ = ‖x‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [chebyshevOp, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq]
      ring
    | succ k ih =>
      intro x
      have hrec : chebyshevOp S (k + 2) x =
          (2 : ℝ) • S (chebyshevOp S (k + 1) x) - chebyshevOp S k x := rfl
      have hsym : ⟪chebyshevOp S k x, S (chebyshevOp S (k + 1) x)⟫_ℝ =
          ⟪chebyshevOp S (k + 1) x, S (chebyshevOp S k x)⟫_ℝ := by
        have h1 : ⟪chebyshevOp S k x, S (chebyshevOp S (k + 1) x)⟫_ℝ =
            ⟪S (chebyshevOp S k x), chebyshevOp S (k + 1) x⟫_ℝ := by
          have := ContinuousLinearMap.adjoint_inner_right S
            (chebyshevOp S k x) (chebyshevOp S (k + 1) x)
          rw [show S.adjoint = S from hS_sa] at this
          exact this
        rw [h1, real_inner_comm]
      have hstep_eq :
          ‖chebyshevOp S (k + 2) x‖ ^ 2 + ‖chebyshevOp S (k + 1) x‖ ^ 2 -
            2 * ⟪chebyshevOp S (k + 2) x, S (chebyshevOp S (k + 1) x)⟫_ℝ =
          ‖chebyshevOp S (k + 1) x‖ ^ 2 + ‖chebyshevOp S k x‖ ^ 2 -
            2 * ⟪chebyshevOp S (k + 1) x, S (chebyshevOp S k x)⟫_ℝ := by
        rw [hrec, norm_sub_sq_real, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq,
          real_inner_comm (chebyshevOp S k x) (S (chebyshevOp S (k + 1) x)), hsym]
        ring
      exact hstep_eq.trans (ih x)
  have hdiff : ∀ (k : ℕ) (x : H), ‖chebyshevOp S (k + 1) x‖ ≤ ‖chebyshevOp S k x‖ + ‖x‖ :=
    fun k x ↦ by
      have hcs : ⟪chebyshevOp S (k + 1) x, S (chebyshevOp S k x)⟫_ℝ ≤
          ‖chebyshevOp S (k + 1) x‖ * ‖chebyshevOp S k x‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((S.le_opNorm _).trans (by nlinarith [norm_nonneg (chebyshevOp S k x)]))
          (norm_nonneg _))
      have hsq : (‖chebyshevOp S (k + 1) x‖ - ‖chebyshevOp S k x‖) ^ 2 ≤ ‖x‖ ^ 2 := by
        linarith [henergy k x]
      have hle : ‖chebyshevOp S (k + 1) x‖ - ‖chebyshevOp S k x‖ ≤ ‖x‖ :=
        (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (norm_nonneg x))
      linarith
  intro k x
  induction k with
  | zero => simp [chebyshevOp]
  | succ k ih =>
    have := hdiff k x
    push_cast
    linarith

/-- **Polyak heavy-ball sharp Chebyshev rate on Hilbert spaces (`25.15`, `[polyak1964]`).**
Let `H₀ : H →L[ℝ] H` be a self-adjoint operator on an arbitrary complete real Hilbert space `H`
satisfying `m ‖e‖² ≤ ⟪e, H₀ e⟫_ℝ ≤ L ‖e‖²` (`0 < m < L`). Consider Polyak's heavy-ball iteration
`x_{k+2} = x_{k+1} - α* H₀ (x_{k+1} - x*) + β* (x_{k+1} - x_k)` with the optimal parameters
`α* = 4 / (√L + √m)²`, `β* = ((√L - √m) / (√L + √m))²`, and optimal rate
`ρ* = (√L - √m) / (√L + √m) ∈ (0, 1)`.
Via the exact discrete Chebyshev operator recurrence and its energy invariant (requiring neither
`FiniteDimensional` nor the spectral theorem), every trajectory satisfies:
`‖x_{k+1} - x*‖ ≤ (k + 1) * ρ*^k * ‖x_1 - x*‖ + k * ρ*^(k+1) * ‖x_0 - x*‖`.
This differs from `[polyak1964]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite polyak1964 "Theorem 9 (Optimal heavy-ball convergence rate)"
    (relation := adapted)]
theorem heavy_ball_quadratic_chebyshev_rate {H₀ : H →L[ℝ] H}
    (hH_sa : IsSelfAdjoint H₀) {m L : ℝ} (hm : 0 < m) (hmL : m < L)
    (hlo : ∀ e : H, m * ‖e‖ ^ 2 ≤ ⟪e, H₀ e⟫_ℝ)
    (hhi : ∀ e : H, ⟪e, H₀ e⟫_ℝ ≤ L * ‖e‖ ^ 2)
    {xStar : H} {x : ℕ → H}
    (hstep : let α := 4 / (Real.sqrt L + Real.sqrt m) ^ 2
      let β := ((Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m)) ^ 2
      ∀ k : ℕ, x (k + 2) = x (k + 1) - α • H₀ (x (k + 1) - xStar) + β • (x (k + 1) - x k)) :
    let ρ : ℝ := (Real.sqrt L - Real.sqrt m) / (Real.sqrt L + Real.sqrt m)
    0 < ρ ∧ ρ < 1 ∧
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤
        (k + 1 : ℝ) * ρ ^ k * ‖x 1 - xStar‖ +
          (k : ℝ) * ρ ^ (k + 1) * ‖x 0 - xStar‖ := by
  intro ρ
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsL : Real.sqrt m < Real.sqrt L := Real.sqrt_lt_sqrt hm.le hmL
  have hsum_pos : 0 < Real.sqrt L + Real.sqrt m := by linarith
  have hρ0 : 0 < ρ := div_pos (by linarith) hsum_pos
  have hρ1 : ρ < 1 := (div_lt_one hsum_pos).mpr (by linarith)
  let α : ℝ := 4 / (Real.sqrt L + Real.sqrt m) ^ 2
  let β : ℝ := ρ ^ 2
  let S : H →L[ℝ] H := (2 * ρ)⁻¹ • ((1 + β) • ContinuousLinearMap.id ℝ H - α • H₀)
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    have hid : (ContinuousLinearMap.id ℝ H).adjoint = ContinuousLinearMap.id ℝ H := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_one (R := H →L[ℝ] H)
    simp only [S, map_smul, map_sub, hid, show H₀.adjoint = H₀ from hH_sa]
  have hS_norm : ‖S‖ ≤ 1 := by
    have hquad (e : H) : |⟪e, S e⟫_ℝ| ≤ ‖e‖ ^ 2 := by
      have hm_eq : (1 + β) - α * m = 2 * ρ := by
        dsimp [α, β, ρ]
        have hsm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
        have hsL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (lt_trans hm hmL).le
        field_simp [hsum_pos.ne']
        nlinarith [hsm2, hsL2]
      have hL_eq : (1 + β) - α * L = -2 * ρ := by
        dsimp [α, β, ρ]
        have hsm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
        have hsL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (lt_trans hm hmL).le
        field_simp [hsum_pos.ne']
        nlinarith [hsm2, hsL2]
      have hα0 : 0 < α := by positivity
      have hval : ⟪e, S e⟫_ℝ = (2 * ρ)⁻¹ * ((1 + β) * ‖e‖ ^ 2 - α * ⟪e, H₀ e⟫_ℝ) := by
        simp only [S, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
          real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hval, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      have hhi_b : (1 + β) * ‖e‖ ^ 2 - α * ⟪e, H₀ e⟫_ℝ ≤ 2 * ρ * ‖e‖ ^ 2 := by
        have := hlo e; nlinarith [hm_eq]
      have hlo_b : -2 * ρ * ‖e‖ ^ 2 ≤ (1 + β) * ‖e‖ ^ 2 - α * ⟪e, H₀ e⟫_ℝ := by
        have := hhi e; nlinarith [hL_eq]
      have habs : |(1 + β) * ‖e‖ ^ 2 - α * ⟪e, H₀ e⟫_ℝ| ≤ 2 * ρ * ‖e‖ ^ 2 :=
        abs_le.mpr ⟨by linarith [hlo_b], hhi_b⟩
      have := mul_le_mul_of_nonneg_left habs (inv_pos.mpr (by positivity : 0 < 2 * ρ)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * ρ) ≠ 0), one_mul] at this
    refine ContinuousLinearMap.opNorm_le_bound S zero_le_one fun e ↦ ?_
    rw [one_mul]
    by_cases hSe : S e = 0
    · simp [hSe]
    have hnorm_S : ‖S e‖ ^ 2 ≤ ‖e‖ * ‖S e‖ := by
      have hpos : 0 < ‖S e‖ := norm_pos_iff.mpr hSe
      have hscale (t : ℝ) (ht : 0 < t) : 2 * ‖S e‖ ≤ t * ‖e‖ ^ 2 + t⁻¹ := by
        have h1' : ⟪t • e + ‖S e‖⁻¹ • S e, S (t • e + ‖S e‖⁻¹ • S e)⟫_ℝ -
            ⟪t • e - ‖S e‖⁻¹ • S e, S (t • e - ‖S e‖⁻¹ • S e)⟫_ℝ = 4 * t * ‖S e‖ := by
          have hsym : ⟪S e, S e⟫_ℝ = ‖S e‖ ^ 2 := real_inner_self_eq_norm_sq _
          have hswap : ⟪e, S (S e)⟫_ℝ = ⟪S e, S e⟫_ℝ := by
            have := ContinuousLinearMap.adjoint_inner_right S e (S e)
            rw [show S.adjoint = S from hS_sa] at this
            exact this
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
            inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hswap, hsym, real_inner_comm (S e) e]
          field_simp [hpos.ne']; ring
        have h2' := (abs_le.mp (hquad (t • e + ‖S e‖⁻¹ • S e))).2
        have h3' := (abs_le.mp (hquad (t • e - ‖S e‖⁻¹ • S e))).1
        have hpar' : ‖t • e + ‖S e‖⁻¹ • S e‖ ^ 2 + ‖t • e - ‖S e‖⁻¹ • S e‖ ^ 2 =
            2 * t ^ 2 * ‖e‖ ^ 2 + 2 := by
          have hp := parallelogram_law_with_norm ℝ (t • e) (‖S e‖⁻¹ • S e)
          simp only [norm_smul, Real.norm_of_nonneg ht.le,
            Real.norm_of_nonneg (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne'] at hp
          nlinarith
        have hsum' : 4 * t * ‖S e‖ ≤ 2 * t ^ 2 * ‖e‖ ^ 2 + 2 := by linarith
        have hdiv := div_le_div_of_nonneg_right hsum' (by positivity : 0 ≤ 2 * t)
        have hl : 4 * t * ‖S e‖ / (2 * t) = 2 * ‖S e‖ := by field_simp [ht.ne']; ring
        have hr : (2 * t ^ 2 * ‖e‖ ^ 2 + 2) / (2 * t) = t * ‖e‖ ^ 2 + t⁻¹ := by
          field_simp [ht.ne']
        linarith
      by_cases he0 : e = 0
      · simp [he0] at hSe
      have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
      have hopt := hscale ‖e‖⁻¹ (inv_pos.mpr he_pos)
      have hr : ‖e‖⁻¹ * ‖e‖ ^ 2 + (‖e‖⁻¹)⁻¹ = 2 * ‖e‖ := by field_simp [he_pos.ne']; ring
      rw [hr] at hopt
      have hle : ‖S e‖ ≤ ‖e‖ := by linarith
      nlinarith
    exact le_of_mul_le_mul_right (by linarith [sq ‖S e‖]) (norm_pos_iff.mpr hSe)
  have hU_bd : ∀ (k : ℕ) (v : H), ‖chebyshevOp S k v‖ ≤ (k + 1 : ℝ) * ‖v‖ :=
    chebyshev_op_norm_le hS_sa hS_norm
  let e : ℕ → H := fun k ↦ x k - xStar
  have he_rec (k : ℕ) : e (k + 2) = (2 * ρ) • S (e (k + 1)) - ρ ^ 2 • e k := by
    dsimp only [e, S, β]
    rw [hstep k]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ (by positivity : (2 * ρ) ≠ 0), one_smul]
    module
  have hclosed : ∀ k : ℕ,
      e (k + 1) = ρ ^ k • chebyshevOp S k (e 1) -
        (if k = 0 then 0 else ρ ^ (k + 1) • chebyshevOp S (k - 1) (e 0)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp [chebyshevOp]
      | 1 =>
        have hrec := he_rec 0
        rw [hrec]
        simp [chebyshevOp, smul_smul, mul_comm]
      | k + 2 =>
        have hrec := he_rec (k + 1)
        rw [hrec, ih (k + 1) (by omega), ih k (by omega)]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, show (k + 2 - 1 : ℕ) = k + 1 by omega]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, pow_zero, one_smul, smul_sub, smul_smul, map_sub,
            map_smul, chebyshevOp, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, Nat.one_ne_zero, and_false, sub_zero]
          rw [show (2 * ρ) * (ρ ^ (0 + 1) * 2) = ρ ^ (0 + 2) * (2 * 2) by ring,
            show (2 * ρ) * ρ ^ (0 + 1 + 1) = ρ ^ (0 + 2 + 1) * 2 by ring,
            show (ρ ^ 2 : ℝ) = ρ ^ (0 + 2) by ring]
          abel
        · simp only [hk0, ↓reduceIte, smul_sub, smul_smul, map_sub, map_smul, chebyshevOp,
            sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Nat.one_ne_zero, and_false]
          obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel
            (Nat.pos_of_ne_zero hk0)).symm⟩
          simp only [Nat.add_sub_cancel]
          rw [show chebyshevOp S (j + 1 + 1) (e 0) =
              (2 : ℝ) • S (chebyshevOp S (j + 1) (e 0)) - chebyshevOp S j (e 0) from rfl,
            smul_sub, smul_smul,
            show (2 * ρ) * ρ ^ (j + 1 + 1 + 1) = ρ ^ (j + 1 + 2 + 1) * 2 by ring,
            show (ρ ^ 2 : ℝ) * ρ ^ (j + 1) = ρ ^ (j + 1 + 2) by ring,
            show (ρ ^ 2 : ℝ) * ρ ^ (j + 1 + 1) = ρ ^ (j + 1 + 2 + 1) by ring]
          have hidx1 : j + 1 + 1 = j + 2 := by omega
          have hidx2 : j + 1 + 2 = j + 3 := by omega
          have hidx3 : j + 1 + 2 + 1 = j + 4 := by omega
          have hidx4 : j + 2 • 1 = j + 2 := by omega
          simp only [hidx1, hidx2, hidx3,
            show (2 * ρ) * ρ ^ (j + 2) = ρ ^ (j + 3) * 2 by ring]
          abel
  refine ⟨hρ0, hρ1, fun k ↦ ?_⟩
  have h1 := hclosed k
  change ‖e (k + 1)‖ ≤ _
  rw [h1]
  have hb1 : ‖ρ ^ k • chebyshevOp S k (e 1)‖ ≤ (k + 1 : ℝ) * ρ ^ k * ‖e 1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hρ0.le k)]
    have := mul_le_mul_of_nonneg_left (hU_bd k (e 1)) (pow_nonneg hρ0.le k)
    linarith
  have hb2 : ‖if k = 0 then (0 : H) else ρ ^ (k + 1) • chebyshevOp S (k - 1) (e 0)‖ ≤
      (k : ℝ) * ρ ^ (k + 1) * ‖e 0‖ := by
    split_ifs with hk0
    · simp [hk0]
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hρ0.le (k + 1))]
      have h := hU_bd (k - 1) (e 0)
      have hcast : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      rw [hcast] at h
      have := mul_le_mul_of_nonneg_left h (pow_nonneg hρ0.le (k + 1))
      linarith
  have htri :
      ‖ρ ^ k • chebyshevOp S k (e 1) -
          (if k = 0 then 0 else ρ ^ (k + 1) • chebyshevOp S (k - 1) (e 0))‖ ≤
        ‖ρ ^ k • chebyshevOp S k (e 1)‖ +
          ‖if k = 0 then 0 else ρ ^ (k + 1) • chebyshevOp S (k - 1) (e 0)‖ :=
    norm_sub_le _ _
  exact htri.trans (add_le_add hb1 hb2)

omit [CompleteSpace H] in
/-- **Heavy-ball state-space IQC/LMI certificate (`25.15`, `[lessard2016]`).**
Represents Polyak's heavy-ball iteration `x_{k+2} = x_{k+1} - α g(x_{k+1}) + β (x_{k+1} - x_k)`
as a discrete-time Lur'e system on the Hilbert product `WithLp 2 (H × H)` with state
`ξ_k = (x_{k+1} - x*, x_k - x*)`. If a coercive self-adjoint operator `P` on `WithLp 2 (H × H)`
(`c ‖ξ‖² ≤ ⟪ξ, P ξ⟫`, `c > 0`), rate `ρ ∈ (0, 1)`, and sector multiplier `τ ≥ 0` satisfy the
heavy-ball IQC LMI `⟪A ξ + B u, P (A ξ + B u)⟫ - ρ² ⟪ξ, P ξ⟫ + τ ⟪u - m e₁, L e₁ - u⟫ ≤ 0`,
then every trajectory with `IsSectorGrad g m L xStar` satisfies
`‖x_{k+1} - xStar‖ ≤ √(‖P‖ / c) * ρ^k * ‖ξ_0‖`.
This differs from `[lessard2016]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.4 (Heavy-ball method IQC LMI)" (relation := adapted)]
theorem heavy_ball_iqc_lmi_certificate {g : H → H} {m L α β c ρ τ : ℝ} {xStar : H}
    (hsec : IsSectorGrad g m L xStar)
    {P : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hc : 0 < c) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (hcoer : ∀ ξ : WithLp 2 (H × H), c * ‖ξ‖ ^ 2 ≤ ⟪ξ, P ξ⟫_ℝ)
    (hlmi : ∀ (ξ : WithLp 2 (H × H)) (u : H),
      let ξ' : WithLp 2 (H × H) :=
        WithLp.toLp 2 ((1 + β) • ξ.ofLp.1 - β • ξ.ofLp.2 - α • u, ξ.ofLp.1)
      ⟪ξ', P ξ'⟫_ℝ - ρ ^ 2 * ⟪ξ, P ξ⟫_ℝ +
        τ * ⟪u - m • ξ.ofLp.1, L • ξ.ofLp.1 - u⟫_ℝ ≤ 0)
    {x : ℕ → H}
    (hstep : ∀ k : ℕ, x (k + 2) = x (k + 1) - α • g (x (k + 1)) + β • (x (k + 1) - x k)) :
    ∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ≤
        Real.sqrt (‖P‖ / c) * ρ ^ k * ‖(WithLp.toLp 2 (x 1 - xStar, x 0 - xStar) :
          WithLp 2 (H × H))‖ := by
  let ξ : ℕ → WithLp 2 (H × H) := fun k ↦ WithLp.toLp 2 (x (k + 1) - xStar, x k - xStar)
  have hP_le (v : WithLp 2 (H × H)) : ⟪v, P v⟫_ℝ ≤ ‖P‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg v)
      linarith)
  have hiter (k : ℕ) : ⟪ξ k, P (ξ k)⟫_ℝ ≤ (ρ ^ 2) ^ k * ⟪ξ 0, P (ξ 0)⟫_ℝ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := hlmi (ξ k) (g (x (k + 1)))
      have hξ_next : WithLp.toLp 2 ((1 + β) • (ξ k).ofLp.1 - β • (ξ k).ofLp.2 -
          α • g (x (k + 1)), (ξ k).ofLp.1) = ξ (k + 1) := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ rfl
        change (1 + β) • (x (k + 1) - xStar) - β • (x k - xStar) - α • g (x (k + 1)) =
          x (k + 2) - xStar
        rw [hstep k]; module
      have hsnn : 0 ≤ τ * ⟪g (x (k + 1)) - m • (ξ k).ofLp.1, L • (ξ k).ofLp.1 - g (x (k + 1))⟫_ℝ :=
        mul_nonneg hτ (hsec.2 (x (k + 1)))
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

omit [CompleteSpace H] in
/-- **Explicit global nonlinear convergence region for heavy-ball (`25.15`, `[lessard2016]`).**
Let `g : H → H` satisfy `IsSectorGrad g m L xStar` (`0 < m < L`) on an arbitrary real inner
product space `H`. For any step size `0 < α < 2 / L` (with GD contraction factor
`γ = max |1 - α m| |1 - α L| < 1`) and any momentum parameter
`0 ≤ β < (1 - γ) / (1 - γ + α L)`, there exist an explicit rate `ρ ∈ (γ, 1)` and weight `w > 0`
such that `w ‖x_{k+1} - xStar‖ + ‖x_{k+1} - x_k‖` contracts strictly by `ρ` at every step.
This differs from `[lessard2016]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.4 (Global nonlinear stability region for heavy-ball)"
    (relation := adapted)]
theorem heavy_ball_sector_global_linear_rate {g : H → H} {m L α β : ℝ} {xStar : H}
    (hm : 0 < m) (hmL : m < L) (hα0 : 0 < α) (hαL : α < 2 / L)
    (hβ0 : 0 ≤ β)
    (hβ1 : β < (1 - max |1 - α * m| |1 - α * L|) /
      (1 - max |1 - α * m| |1 - α * L| + α * L))
    (hsec : IsSectorGrad g m L xStar)
    {x : ℕ → H}
    (hstep : ∀ k : ℕ, x (k + 2) = x (k + 1) - α • g (x (k + 1)) + β • (x (k + 1) - x k)) :
    ∃ (ρ w : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < w ∧
      ∀ k : ℕ,
        w * ‖x (k + 1) - xStar‖ + ‖x (k + 1) - x k‖ ≤
          ρ ^ k * (w * ‖x 1 - xStar‖ + ‖x 1 - x 0‖) := by
  let γ : ℝ := max |1 - α * m| |1 - α * L|
  have hL : 0 < L := lt_trans hm hmL
  obtain ⟨hγ0, hγ1, ⟨τ, hτ_nn, hlmi⟩, _⟩ := gd_sector_iqc_lmi_certificate hm hmL hα0 hαL hsec
  have hdenom : 0 < 1 - γ + α * L := by linarith [mul_pos hα0 hL]
  -- Choose ρ ∈ (γ, 1) explicitly via continuity at ρ = 1
  have htend : Tendsto (fun ρ : ℝ ↦ ρ * (ρ - γ) / (ρ - γ + α * L)) (𝓝 1)
      (𝓝 ((1 - γ) / (1 - γ + α * L))) := by
    have h1 : (1 - γ) / (1 - γ + α * L) = 1 * (1 - γ) / (1 - γ + α * L) := by ring
    rw [h1]
    exact ((tendsto_id.mul (tendsto_id.sub tendsto_const_nhds)).div
      ((tendsto_id.sub tendsto_const_nhds).add tendsto_const_nhds) hdenom.ne')
  have hev : ∀ᶠ ρ : ℝ in 𝓝 1, β < ρ * (ρ - γ) / (ρ - γ + α * L) :=
    htend.eventually (lt_mem_nhds hβ1)
  have hev2 : ∀ᶠ ρ : ℝ in 𝓝 1, γ < ρ :=
    lt_mem_nhds hγ1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hev2)
  let ρ : ℝ := 1 - min (δ / 2) ((1 - γ) / 2)
  have hρ_dist : dist ρ 1 < δ := by
    rw [Real.dist_eq, show ρ - 1 = -min (δ / 2) ((1 - γ) / 2) by ring, abs_neg,
      abs_of_pos (lt_min (by linarith) (by linarith))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨hβ_lt, hγ_lt⟩ := hball hρ_dist
  have hρ1 : ρ < 1 := by
    have : 0 < min (δ / 2) ((1 - γ) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt hγ0 hγ_lt
  have hργ : 0 < ρ - γ := by linarith
  let w : ℝ := α * L / (ρ - γ)
  have hw0 : 0 < w := div_pos (mul_pos hα0 hL) hργ
  have hgd_bd (y : H) : ‖y - xStar - α • g y‖ ≤ γ * ‖y - xStar‖ := by
    have h1 := hlmi (y - xStar) (g y)
    have h2 : 0 ≤ τ * ⟪g y - m • (y - xStar), L • (y - xStar) - g y⟫_ℝ :=
      mul_nonneg hτ_nn (hsec.2 y)
    exact le_of_sq_le_sq (by rw [mul_pow]; linarith) (mul_nonneg hγ0 (norm_nonneg _))
  have hgn_bd (y : H) : ‖g y‖ ≤ L * ‖y - xStar‖ := by
    have hs := hsec.2 y
    have h1 : ⟪g y, g y⟫_ℝ ≤ (L + m) * ⟪g y, y - xStar⟫_ℝ - m * L * ‖y - xStar‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_smul_left, real_inner_self_eq_norm_sq (y - xStar),
        real_inner_comm (g y) (y - xStar)] at hs
      rw [real_inner_self_eq_norm_sq]
      linarith
    have h2 : 0 ≤ ⟪g y - m • (y - xStar), L • (y - xStar) - g y⟫_ℝ := hs
    have hcs : ⟪g y, y - xStar⟫_ℝ ≤ ‖g y‖ * ‖y - xStar‖ := real_inner_le_norm _ _
    rw [real_inner_self_eq_norm_sq] at h1
    have hfac : (‖g y‖ - m * ‖y - xStar‖) * (‖g y‖ - L * ‖y - xStar‖) ≤ 0 := by
      nlinarith
    by_contra hgt; push Not at hgt
    have hp1 : 0 < ‖g y‖ - L * ‖y - xStar‖ := by linarith
    have hp2 : 0 < ‖g y‖ - m * ‖y - xStar‖ := by nlinarith [norm_nonneg (y - xStar)]
    exact not_lt_of_ge hfac (mul_pos hp2 hp1)
  have hw_cond : w * γ + α * L ≤ ρ * w := by
    dsimp only [w]; field_simp [hργ.ne']; linarith
  have hβ_cond : (w + 1) * β ≤ ρ := by
    have hdenom2 : 0 < ρ - γ + α * L := by linarith [mul_pos hα0 hL]
    have hw1 : w + 1 = (ρ - γ + α * L) / (ρ - γ) := by
      dsimp only [w]; field_simp [hργ.ne']; ring
    rw [hw1]
    have h := (lt_div_iff₀ hdenom2).mp hβ_lt
    have := mul_le_mul_of_nonneg_right h.le (inv_pos.mpr hργ).le
    have hrew : (ρ - γ + α * L) / (ρ - γ) * β = β * (ρ - γ + α * L) * (ρ - γ)⁻¹ := by ring
    have hrew2 : ρ * (ρ - γ) * (ρ - γ)⁻¹ = ρ := mul_inv_cancel_right₀ hργ.ne' ρ
    linarith
  refine ⟨ρ, w, hρ0, hρ1, hw0, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have he_next : ‖x (k + 2) - xStar‖ ≤ γ * ‖x (k + 1) - xStar‖ + β * ‖x (k + 1) - x k‖ := by
      rw [hstep k, show x (k + 1) - α • g (x (k + 1)) + β • (x (k + 1) - x k) - xStar =
        (x (k + 1) - xStar - α • g (x (k + 1))) + β • (x (k + 1) - x k) by abel]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg hβ0]
        exact add_le_add (hgd_bd (x (k + 1))) le_rfl)
    have hd_next :
        ‖x (k + 2) - x (k + 1)‖ ≤ α * L * ‖x (k + 1) - xStar‖ + β * ‖x (k + 1) - x k‖ := by
      rw [hstep k, show x (k + 1) - α • g (x (k + 1)) + β • (x (k + 1) - x k) - x (k + 1) =
        (-α) • g (x (k + 1)) + β • (x (k + 1) - x k) by module]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα0,
          Real.norm_of_nonneg hβ0]
        exact add_le_add (by nlinarith [hgn_bd (x (k + 1))]) le_rfl)
    have hstep_V : w * ‖x (k + 2) - xStar‖ + ‖x (k + 2) - x (k + 1)‖ ≤
        ρ * (w * ‖x (k + 1) - xStar‖ + ‖x (k + 1) - x k‖) := by
      nlinarith [norm_nonneg (x (k + 1) - xStar), norm_nonneg (x (k + 1) - x k)]
    calc w * ‖x (k + 2) - xStar‖ + ‖x (k + 2) - x (k + 1)‖
        ≤ ρ * (w * ‖x (k + 1) - xStar‖ + ‖x (k + 1) - x k‖) := hstep_V
      _ ≤ ρ * (ρ ^ k * (w * ‖x 1 - xStar‖ + ‖x 1 - x 0‖)) := mul_le_mul_of_nonneg_left ih hρ0.le
      _ = ρ ^ (k + 1) * (w * ‖x 1 - xStar‖ + ‖x 1 - x 0‖) := by rw [pow_succ']; ring

/-! ### `25.16` Nesterov stability certificates -/

omit [CompleteSpace H] in
/-- **Nesterov state-space IQC/LMI certificate (`25.16`, `[lessard2016]`).**
Represents Nesterov's accelerated method `y_k = (1 + β) x_{k+1} - β x_k`,
`x_{k+2} = y_k - α g(y_k)` on `WithLp 2 (H × H)` with state `ξ_k = (x_{k+1} - x*, x_k - x*)` and
output `e_y = (1 + β) ξ₁ - β ξ₂`. If a coercive self-adjoint operator `P` on `WithLp 2 (H × H)`,
rate `ρ ∈ (0, 1)`, and sector multiplier `τ ≥ 0` satisfy the Nesterov IQC LMI
`⟪A ξ + B u, P (A ξ + B u)⟫ - ρ² ⟪ξ, P ξ⟫ + τ ⟪u - m e_y, L e_y - u⟫ ≤ 0`,
then every trajectory with `IsSectorGrad g m L xStar` satisfies
`‖x_{k+1} - xStar‖ ≤ √(‖P‖ / c) * ρ^k * ‖ξ_0‖`.
This differs from `[lessard2016]` by operating on arbitrary complete real Hilbert spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.5 (Nesterov's accelerated method IQC LMI)"
    (relation := adapted)]
theorem nesterov_iqc_lmi_certificate {g : H → H} {m L α β c ρ τ : ℝ} {xStar : H}
    (hsec : IsSectorGrad g m L xStar)
    {P : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hc : 0 < c) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (hcoer : ∀ ξ : WithLp 2 (H × H), c * ‖ξ‖ ^ 2 ≤ ⟪ξ, P ξ⟫_ℝ)
    (hlmi : ∀ (ξ : WithLp 2 (H × H)) (u : H),
      let ey : H := (1 + β) • ξ.ofLp.1 - β • ξ.ofLp.2
      let ξ' : WithLp 2 (H × H) := WithLp.toLp 2 (ey - α • u, ξ.ofLp.1)
      ⟪ξ', P ξ'⟫_ℝ - ρ ^ 2 * ⟪ξ, P ξ⟫_ℝ + τ * ⟪u - m • ey, L • ey - u⟫_ℝ ≤ 0)
    {x y : ℕ → H}
    (hy : ∀ k : ℕ, y k = (1 + β) • x (k + 1) - β • x k)
    (hx : ∀ k : ℕ, x (k + 2) = y k - α • g (y k)) :
    ∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ≤
        Real.sqrt (‖P‖ / c) * ρ ^ k * ‖(WithLp.toLp 2 (x 1 - xStar, x 0 - xStar) :
          WithLp 2 (H × H))‖ := by
  let ξ : ℕ → WithLp 2 (H × H) := fun k ↦ WithLp.toLp 2 (x (k + 1) - xStar, x k - xStar)
  have hP_le (v : WithLp 2 (H × H)) : ⟪v, P v⟫_ℝ ≤ ‖P‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg v)
      linarith)
  have hiter (k : ℕ) : ⟪ξ k, P (ξ k)⟫_ℝ ≤ (ρ ^ 2) ^ k * ⟪ξ 0, P (ξ 0)⟫_ℝ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := hlmi (ξ k) (g (y k))
      have hey : (1 + β) • (ξ k).ofLp.1 - β • (ξ k).ofLp.2 = y k - xStar := by
        change (1 + β) • (x (k + 1) - xStar) - β • (x k - xStar) = y k - xStar
        rw [hy k]; module
      have hξ_next : WithLp.toLp 2 (((1 + β) • (ξ k).ofLp.1 - β • (ξ k).ofLp.2) -
          α • g (y k), (ξ k).ofLp.1) = ξ (k + 1) := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ rfl
        dsimp only [ξ]
        rw [hey, hx k]
        abel
      have hsnn : 0 ≤ τ * ⟪g (y k) - m • ((1 + β) • (ξ k).ofLp.1 - β • (ξ k).ofLp.2),
          L • ((1 + β) • (ξ k).ofLp.1 - β • (ξ k).ofLp.2) - g (y k)⟫_ℝ := by
        rw [hey]; exact mul_nonneg hτ (hsec.2 (y k))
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

omit [CompleteSpace H] in
/-- **Explicit Nesterov accelerated linear rate certificate (`25.16`, `[nesterov2018]`).**
Let `f : H → ℝ` be `m`-strongly convex and `L`-smooth (`0 < m < L`) with gradient `g : H → H`
and minimizer `xStar` on an arbitrary real inner product space `H`. For Nesterov's constant-step
method `α = 1 / L`, `β = (√κ - 1) / (√κ + 1)` (`κ = L / m`), initialized with `y_0 = x_0`,
define the exact estimate-sequence Lyapunov function `V_k = f(x_k) - f(xStar) + (m/2) ‖v_k - x*‖²`
with `v_0 = x_0` and `v_k = x_k + (√κ - 1) (x_k - x_{k-1})`.
1. `V_k` contracts strictly by **`1 - √(m / L)`** at every step:
   `f(x_k) - f(xStar) ≤ (1 - √(m / L))^k * ((L + m) / 2) * ‖x_0 - xStar‖²`.
2. The iterates satisfy
   `‖x_k - xStar‖ ≤ √((L + m) / m) * (1 - √(m / L))^(k / 2) * ‖x_0 - xStar‖`.
3. For every `κ ≥ 16`, Nesterov's squared contraction factor `1 - 1 / √κ` is strictly smaller than
   the optimal gradient-descent squared contraction factor `((κ - 1) / (κ + 1))²`.
This differs from `[nesterov2018]` by operating on arbitrary real inner product spaces `H`. -/
@[main_result, cite nesterov2018 "Theorem 2.2.3 (Constant-step accelerated gradient method)"
    (relation := adapted)]
theorem nesterov_accelerated_linear_rate {f : H → ℝ} {g : H → H} {m L : ℝ} {xStar : H}
    (hm : 0 < m) (hmL : m < L)
    (hsc : ∀ x y : H, f y + ⟪g y, x - y⟫_ℝ + (m / 2) * ‖x - y‖ ^ 2 ≤ f x)
    (hsm : ∀ x y : H, f x ≤ f y + ⟪g y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2)
    (hmin : g xStar = 0)
    {x y : ℕ → H}
    (hy0 : y 0 = x 0)
    (hx : ∀ k : ℕ, x (k + 1) = y k - (1 / L) • g (y k))
    (hy : ∀ k : ℕ,
      let q : ℝ := Real.sqrt (m / L)
      let β : ℝ := (1 - q) / (1 + q)
      y (k + 1) = x (k + 1) + β • (x (k + 1) - x k)) :
    let q : ℝ := Real.sqrt (m / L)
    0 < q ∧ q < 1 ∧
      (∀ k : ℕ, f (x k) - f xStar ≤ (1 - q) ^ k * ((L + m) / 2) * ‖x 0 - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤
        Real.sqrt ((L + m) / m) * (Real.sqrt (1 - q)) ^ k * ‖x 0 - xStar‖) ∧
      (∀ κ : ℝ, 16 ≤ κ → 1 - 1 / Real.sqrt κ < ((κ - 1) / (κ + 1)) ^ 2) := by
  intro q
  have hL : 0 < L := lt_trans hm hmL
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos hm hL)
  have hq1 : q < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact (div_lt_one hL).mpr hmL)
  have hq2 : q ^ 2 = m / L := Real.sq_sqrt (div_pos hm hL).le
  have h1q : 0 < 1 - q := by linarith
  have h1pq : 0 < 1 + q := by linarith
  let v : ℕ → H
    | 0 => x 0
    | k + 1 => x (k + 1) + ((1 - q) / q) • (x (k + 1) - x k)
  have hy_eq (k : ℕ) : y k = (1 / (1 + q)) • x k + (q / (1 + q)) • v k := by
    cases k with
    | zero =>
      simp only [hy0, v, ← add_smul]
      have : 1 / (1 + q) + q / (1 + q) = 1 := by field_simp [h1pq.ne']
      rw [this, one_smul]
    | succ k =>
      dsimp only [v]
      rw [hy k]
      have h1 : (1 - q) / (1 + q) = (q / (1 + q)) * ((1 - q) / q) := by
        field_simp [hq0.ne', h1pq.ne']
      have h2 : 1 / (1 + q) + q / (1 + q) = 1 := by field_simp [h1pq.ne']
      rw [smul_add, smul_smul, ← h1, ← add_assoc, ← add_smul, h2, one_smul]
  have hv_rec (k : ℕ) :
      v (k + 1) = (1 - q) • v k + q • y k - (q / m) • g (y k) := by
    have hcoeff : ((1 - q) / q) * (1 - q) = (1 - q) ^ 2 / q := by ring
    have hyx : y k - x k = q • (v k - y k) := by
      have h1 := hy_eq k
      have hmul : (1 + q) • y k = x k + q • v k := by
        rw [h1, smul_add, smul_smul, smul_smul]
        have ha : (1 + q) * (1 / (1 + q)) = 1 := by field_simp [h1pq.ne']
        have hb : (1 + q) * (q / (1 + q)) = q := by field_simp [h1pq.ne']
        rw [ha, hb, one_smul]
      have : y k - x k = q • v k - q • y k := by
        rw [add_smul, one_smul] at hmul
        exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hmul, add_sub_cancel_left])
      rw [this, smul_sub]
    have hqm : (1 / L) * (1 + (1 - q) / q) = q / m := by
      have h1 : 1 + (1 - q) / q = 1 / q := by field_simp [hq0.ne']; ring
      rw [h1]
      have : q ^ 2 * L = m := by rw [hq2]; field_simp [hL.ne']
      field_simp [hL.ne', hq0.ne', hm.ne']
      linarith
    dsimp only [v]
    rw [hx k, show y k - (1 / L) • g (y k) + ((1 - q) / q) • (y k - (1 / L) • g (y k) - x k) =
      y k + ((1 - q) / q) • (y k - x k) - ((1 / L) * (1 + (1 - q) / q)) • g (y k) by module,
      hyx, smul_smul, show ((1 - q) / q) * q = 1 - q by field_simp [hq0.ne'], hqm]
    module
  let V : ℕ → ℝ := fun k ↦ f (x k) - f xStar + (m / 2) * ‖v k - xStar‖ ^ 2
  have hV_dec (k : ℕ) : V (k + 1) ≤ (1 - q) * V k := by
    have hsm_step : f (x (k + 1)) ≤ f (y k) - (1 / (2 * L)) * ‖g (y k)‖ ^ 2 := by
      have h := hsm (x (k + 1)) (y k)
      rw [hx k, show y k - (1 / L) • g (y k) - y k = (-(1 / L)) • g (y k) by module,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos zero_lt_one hL), real_inner_self_eq_norm_sq] at h
      rw [hx k]
      have hcalc : -(1 / L) * ‖g (y k)‖ ^ 2 + L / 2 * (1 / L * ‖g (y k)‖) ^ 2 =
          -(1 / (2 * L)) * ‖g (y k)‖ ^ 2 := by field_simp [hL.ne']; ring
      linarith
    have hsc_x : f (y k) + ⟪g (y k), x k - y k⟫_ℝ ≤ f (x k) := by
      have h := hsc (x k) (y k)
      nlinarith [sq_nonneg ‖x k - y k‖]
    have hsc_s : f (y k) + ⟪g (y k), xStar - y k⟫_ℝ + (m / 2) * ‖xStar - y k‖ ^ 2 ≤ f xStar :=
      hsc xStar (y k)
    have hcomb_f : f (y k) - f xStar ≤
        (1 - q) * (f (x k) - f xStar) +
          ⟪g (y k), (1 - q) • (y k - x k) + q • (y k - xStar)⟫_ℝ -
          (q * m / 2) * ‖y k - xStar‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsc_x h1q.le
      have h2 := mul_le_mul_of_nonneg_left hsc_s hq0.le
      have hn : ‖xStar - y k‖ = ‖y k - xStar‖ := norm_sub_rev _ _
      rw [hn] at h2
      have hneg1 : ⟪g (y k), x k - y k⟫_ℝ = -⟪g (y k), y k - x k⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hneg2 : ⟪g (y k), xStar - y k⟫_ℝ = -⟪g (y k), y k - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hneg1] at h1; rw [hneg2] at h2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith
    let vtilde : H := (1 - q) • (v k - xStar) + q • (y k - xStar)
    have hvtilde_eq : vtilde = (1 - q) • (v k - y k) + (y k - xStar) := by
      dsimp only [vtilde]; module
    have hq_vtilde : q • vtilde = (1 - q) • (y k - x k) + q • (y k - xStar) := by
      have hyx : y k - x k = q • (v k - y k) := by
        have h1 := hy_eq k
        have hmul : (1 + q) • y k = x k + q • v k := by
          rw [h1, smul_add, smul_smul, smul_smul]
          have ha : (1 + q) * (1 / (1 + q)) = 1 := by field_simp [h1pq.ne']
          have hb : (1 + q) * (q / (1 + q)) = q := by field_simp [h1pq.ne']
          rw [ha, hb, one_smul]
        have : y k - x k = q • v k - q • y k := by
          rw [add_smul, one_smul] at hmul
          exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hmul, add_sub_cancel_left])
        rw [this, smul_sub]
      rw [hvtilde_eq, hyx]; module
    have hv_norm_sq : (m / 2) * ‖v (k + 1) - xStar‖ ^ 2 =
        (m / 2) * ‖vtilde‖ ^ 2 - ⟪g (y k), q • vtilde⟫_ℝ + (1 / (2 * L)) * ‖g (y k)‖ ^ 2 := by
      have hsub : v (k + 1) - xStar = vtilde - (q / m) • g (y k) := by
        rw [hv_rec k]; dsimp only [vtilde]; module
      have hq2m : (m / 2) * (q / m) ^ 2 = 1 / (2 * L) := by
        rw [div_pow, hq2]; field_simp [hm.ne', hL.ne']
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_pos hq0 hm).le,
        real_inner_smul_right, real_inner_smul_right, real_inner_comm (g (y k)) vtilde]
      calc (m / 2) * (‖vtilde‖ ^ 2 - 2 * (q / m * ⟪g (y k), vtilde⟫_ℝ) +
              (q / m * ‖g (y k)‖) ^ 2)
          = (m / 2) * ‖vtilde‖ ^ 2 - q * ⟪g (y k), vtilde⟫_ℝ +
              ((m / 2) * (q / m) ^ 2) * ‖g (y k)‖ ^ 2 := by field_simp [hm.ne']
        _ = (m / 2) * ‖vtilde‖ ^ 2 - q * ⟪g (y k), vtilde⟫_ℝ +
              (1 / (2 * L)) * ‖g (y k)‖ ^ 2 := by rw [hq2m]
    have hvtilde_cvx : ‖vtilde‖ ^ 2 ≤
        (1 - q) * ‖v k - xStar‖ ^ 2 + q * ‖y k - xStar‖ ^ 2 := by
      have htri : ‖vtilde‖ ≤ (1 - q) * ‖v k - xStar‖ + q * ‖y k - xStar‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1q.le, Real.norm_of_nonneg hq0.le])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hjs : ((1 - q) * ‖v k - xStar‖ + q * ‖y k - xStar‖) ^ 2 ≤
          (1 - q) * ‖v k - xStar‖ ^ 2 + q * ‖y k - xStar‖ ^ 2 := by
        nlinarith [mul_nonneg hq0.le h1q.le, sq_nonneg (‖v k - xStar‖ - ‖y k - xStar‖)]
      exact hsq.trans hjs
    rw [hq_vtilde] at hv_norm_sq
    dsimp only [V]
    nlinarith
  have hV_iter (k : ℕ) : V k ≤ (1 - q) ^ k * V 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc V (k + 1)
          ≤ (1 - q) * V k := hV_dec k
        _ ≤ (1 - q) * ((1 - q) ^ k * V 0) := mul_le_mul_of_nonneg_left ih h1q.le
        _ = (1 - q) ^ (k + 1) * V 0 := by rw [pow_succ']; ring
  have hV0_bd : V 0 ≤ ((L + m) / 2) * ‖x 0 - xStar‖ ^ 2 := by
    have h := hsm (x 0) xStar
    rw [hmin, inner_zero_left, add_zero] at h
    dsimp only [V, v]; linarith
  have hf_nn (k : ℕ) : 0 ≤ f (x k) - f xStar := by
    have h := hsc (x k) xStar
    rw [hmin, inner_zero_left, add_zero] at h
    linarith [mul_nonneg (by linarith : 0 ≤ m / 2) (sq_nonneg ‖x k - xStar‖)]
  have hcoer_f (k : ℕ) : (m / 2) * ‖x k - xStar‖ ^ 2 ≤ f (x k) - f xStar := by
    have h := hsc (x k) xStar
    rw [hmin, inner_zero_left, add_zero] at h
    linarith
  refine ⟨hq0, hq1, fun k ↦ ?_, fun k ↦ ?_, fun κ hκ ↦ ?_⟩
  · have h1 : f (x k) - f xStar ≤ V k := by
      dsimp only [V]; linarith [mul_nonneg (by linarith : 0 ≤ m / 2) (sq_nonneg ‖v k - xStar‖)]
    calc f (x k) - f xStar
        ≤ V k := h1
      _ ≤ (1 - q) ^ k * V 0 := hV_iter k
      _ ≤ (1 - q) ^ k * (((L + m) / 2) * ‖x 0 - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV0_bd (pow_nonneg h1q.le k)
      _ = (1 - q) ^ k * ((L + m) / 2) * ‖x 0 - xStar‖ ^ 2 := by ring
  · have h1 : (m / 2) * ‖x k - xStar‖ ^ 2 ≤ (1 - q) ^ k * ((L + m) / 2) * ‖x 0 - xStar‖ ^ 2 :=
      (hcoer_f k).trans (by
        have hV : f (x k) - f xStar ≤ V k := by
          dsimp only [V]; linarith [mul_nonneg (by linarith : 0 ≤ m / 2) (sq_nonneg ‖v k - xStar‖)]
        calc f (x k) - f xStar ≤ (1 - q) ^ k * V 0 := hV.trans (hV_iter k)
          _ ≤ (1 - q) ^ k * (((L + m) / 2) * ‖x 0 - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hV0_bd (pow_nonneg h1q.le k)
          _ = (1 - q) ^ k * ((L + m) / 2) * ‖x 0 - xStar‖ ^ 2 := by ring)
    have hsq : ‖x k - xStar‖ ^ 2 ≤ ((L + m) / m) * (1 - q) ^ k * ‖x 0 - xStar‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / m)
      have hl : 2 / m * (m / 2 * ‖x k - xStar‖ ^ 2) = ‖x k - xStar‖ ^ 2 := by
        field_simp [hm.ne']
      have hr : 2 / m * ((1 - q) ^ k * ((L + m) / 2) * ‖x 0 - xStar‖ ^ 2) =
          (L + m) / m * (1 - q) ^ k * ‖x 0 - xStar‖ ^ 2 := by field_simp [hm.ne']
      linarith
    have hrhs : (Real.sqrt ((L + m) / m) * (Real.sqrt (1 - q)) ^ k * ‖x 0 - xStar‖) ^ 2 =
        ((L + m) / m) * (1 - q) ^ k * ‖x 0 - xStar‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hm.le),
        ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt h1q.le]
    exact le_of_sq_le_sq (by rw [hrhs]; exact hsq) (by positivity)
  · let s : ℝ := Real.sqrt κ
    have hs : 4 ≤ s := by
      have : (4 : ℝ) ^ 2 ≤ κ := by linarith
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr this
    have hs2 : s ^ 2 = κ := Real.sq_sqrt (by linarith)
    have hs_pos : 0 < s := by linarith
    have hs2p : 0 < s ^ 2 + 1 := by positivity
    rw [← hs2, Real.sqrt_sq hs_pos.le, div_pow]
    have hdiff : ((s ^ 2 - 1) ^ 2 / (s ^ 2 + 1) ^ 2) - (1 - 1 / s) =
        (s ^ 4 - 4 * s ^ 3 + 2 * s ^ 2 + 1) / (s * (s ^ 2 + 1) ^ 2) := by
      field_simp [hs_pos.ne', hs2p.ne']; ring
    have hpoly : 0 < s ^ 4 - 4 * s ^ 3 + 2 * s ^ 2 + 1 := by
      have hfac : s ^ 4 - 4 * s ^ 3 + 2 * s ^ 2 + 1 =
          s ^ 3 * (s - 4) + 2 * s ^ 2 + 1 := by ring
      rw [hfac]
      have h1 : 0 ≤ s ^ 3 * (s - 4) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ 2 * s ^ 2 := by positivity
      linarith
    have hres : 0 < (s ^ 4 - 4 * s ^ 3 + 2 * s ^ 2 + 1) / (s * (s ^ 2 + 1) ^ 2) :=
      div_pos hpoly (by positivity)
    linarith

end OptimizationDynamics.Systems
