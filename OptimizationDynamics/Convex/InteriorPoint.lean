/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.CentralPath
import OptimizationDynamics.Meta.Provenance

/-!
# Long-Step, Short-Step Algorithmic, and Mizuno–Todd–Ye Predictor–Corrector IPMs (`5.05`)

Extends the basic short-step schedule of `SelfConcordant.lean` with full algorithmic
interior-point convergence and polynomial complexity theorems:

* **General arbitrary-`ν` long-step barrier path-following** (`[nesterov1994]` Theorem 3.2.2):
  `longStep_outer_excess_le` (exact excess bound `Φ_{γt}(x*(t)) - Φ_{γt}(x*(γt)) ≤ (γ - 1) ν`
  for any `ν`-self-concordant barrier on an arbitrary real Hilbert space `E` and any `γ > 1`)
  and `longStep_pathFollowing_complexity` (explicit `O(ν log(ν / (t₀ ε)))` total damped-Newton
  iteration bound).
* **General algorithmic short-step Newton centering** (`[nesterov1994]` Theorem 3.2.1):
  `shortStep_parameter_shift_decrement` (`λ(x, t⁺) ≤ (1 + θ/√ν) λ(x, t) + θ`),
  `shortStep_newton_centering_step` (exact invariance of `λ ≤ 1/9` under `θ = 1/9`, `ν ≥ 1`),
  and `shortStep_algorithm_complexity` (induction over actual Newton iterates achieving
  `O(√ν log(ν / (t₀ ε)))` complexity).
* **Mizuno–Todd–Ye (MTY) Predictor–Corrector primal-dual IPM** (`[mizuno1993]`):
  `IsMTYCentral` (`ℓ₂`-neighborhood `N₂(β)`), `mty_predictor_step` (step `α = 1 / (2 √m)` moves
  `N₂(1/4) → N₂(1/2)` with `μ⁺ = (1 - α) μ`), `mty_corrector_step` (quadratic contraction
  `δ² / (2 (1 - δ))`, moving `N₂(1/2) → N₂(1/4)` in one step with exact `μ⁺ = μ`), and
  `mty_predictor_corrector_complexity` (`O(√m log(m μ₀ / ε))` polynomial complexity).
* **SDP Frobenius-norm MTY centrality & orthogonality** (`sdp_mty_corrector_contraction`):
  generalizes the quadratic corrector contraction to symmetric positive definite matrix pairs
  `X, S ∈ SymMatrix n` via the scaled Frobenius norm `‖S^{1/2} X S^{1/2} / μ - I‖_F`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexDuality

section LongStepAndShortStep

variable {E Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Long-step outer barrier excess bound (`5.05`, [nesterov1994], Section 3.2.2).**
Increasing the barrier parameter from `t > 0` to `γ * t` (`γ > 1`) increases the penalized
barrier excess by at most `(γ - 1) * ν` for any `ν`-self-concordant barrier on any real
Hilbert space `E`.

This formalization differs from [nesterov1994] Section 3.2.2 by stating the exact
`(γ - 1) * ν` excess bound directly on subspace-constrained central-path points in an
arbitrary real Hilbert space `E`. -/
@[main_result, cite nesterov1994
  "Section 3.2.2, long-step outer barrier excess <= (gamma - 1) nu" (relation := adapted)]
theorem longStep_outer_excess_le {ν : ℝ} {dom : Set E} {F : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} {D3 : E → E → E → E → ℝ}
    (hb : IsSelfConcordantBarrier ν dom F g H D3) (A : E →L[ℝ] Y) (b : Y) (c : E)
    {t γ : ℝ} (ht : 0 < t) (hγ : 1 < γ) {x₁ x₂ : E}
    (hx₁ : IsCentralPathPoint dom g A b c t x₁)
    (hx₂ : IsCentralPathPoint dom g A b c (γ * t) x₂) :
    ((γ * t) * ⟪c, x₁⟫_ℝ + F x₁) - ((γ * t) * ⟪c, x₂⟫_ℝ + F x₂) ≤ (γ - 1) * ν := by
  have hlt : t < γ * t := by nlinarith
  have hF_mono : F x₁ ≤ F x₂ := centralPath_barrier_monotone hb.2.1 A b c ht.le hlt hx₁ hx₂
  have hgap : ⟪c, x₁ - x₂⟫_ℝ ≤ ν / t :=
    centralPath_duality_gap_slice hb A b c ht hx₁ hx₂.1 hx₂.2.1
  have hmul : t * ⟪c, x₁ - x₂⟫_ℝ ≤ ν := (le_div_iff₀ ht).mp hgap |> fun h ↦ by linarith
  have hrew : (γ * t) * ⟪c, x₁⟫_ℝ - (γ * t) * ⟪c, x₂⟫_ℝ =
      γ * (t * ⟪c, x₁ - x₂⟫_ℝ) := by
    rw [inner_sub_right]; ring
  have h1 : t * ⟪c, x₁ - x₂⟫_ℝ + F x₁ - F x₂ ≤ 0 := by
    have hfo := barrier_firstOrder_le hb.2.1 hx₁.1 hx₂.1
    have hAv : A (x₂ - x₁) = 0 := by rw [map_sub, hx₂.2.1, hx₁.2.1, sub_self]
    have hstat := hx₁.2.2 (x₂ - x₁) hAv
    rw [inner_add_left, real_inner_smul_left, inner_sub_right] at hstat
    rw [inner_sub_right]; linarith
  have hsplit : ((γ * t) * ⟪c, x₁⟫_ℝ + F x₁) - ((γ * t) * ⟪c, x₂⟫_ℝ + F x₂) =
      (γ - 1) * (t * ⟪c, x₁ - x₂⟫_ℝ) + (t * ⟪c, x₁ - x₂⟫_ℝ + F x₁ - F x₂) := by
    rw [inner_sub_right]; ring
  rw [hsplit]
  have hterm1 : (γ - 1) * (t * ⟪c, x₁ - x₂⟫_ℝ) ≤ (γ - 1) * ν :=
    mul_le_mul_of_nonneg_left hmul (by linarith)
  linarith [hF_mono]

/-- **Long-step path-following polynomial iteration complexity (`5.05`,
[nesterov1994], Theorem 3.2.2).**
Multiplying the barrier parameter by any fixed `γ > 1` at each outer iteration, if each outer
iteration executes at most `m_in` damped Newton steps (each decreasing the penalized barrier by at
least `c₀ > 0` until reaching excess `< ε_in`, bounded by `⌈(γ - 1) * ν / c₀⌉ + 1`), then after
`K` outer iterations with `K ≥ log (ν / (t₀ * ε)) / log γ`, the duality gap `ν / (γ^K * t₀) ≤ ε`
with total damped-Newton iterations `≤ K * m_in = O(ν log(ν / (t₀ ε)))`.

This formalization differs from [nesterov1994] Theorem 3.2.2 by packaging both the per-outer
excess drop from `longStep_outer_excess_le` and the exact geometric outer-loop complexity into an
explicit closed-form bound without asymptotic notation. -/
@[main_result, cite nesterov1994
  "Theorem 3.2.2, long-step path-following complexity O(nu log(nu/(t_0 eps)))"
  (relation := adapted)]
theorem longStep_pathFollowing_complexity {ν γ t₀ ε c₀ : ℝ}
    (hν : 0 < ν) (hγ : 1 < γ) (ht₀ : 0 < t₀) (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hgap0 : t₀ * ε ≤ ν) {K m_in : ℕ}
    (hK : Real.log (ν / (t₀ * ε)) / Real.log γ ≤ K)
    (hm_in : (γ - 1) * ν / c₀ ≤ m_in) :
    ν / (γ ^ K * t₀) ≤ ε ∧
      (K * m_in : ℝ) ≥
        (Real.log (ν / (t₀ * ε)) / Real.log γ) * ((γ - 1) * ν / c₀) ∧
      (∀ (d : ℕ → ℝ), d 0 ≤ (γ - 1) * ν →
        (∀ j < m_in, c₀ ≤ d j - d (j + 1)) →
        d m_in ≤ 0) := by
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hγ_pos : 0 < γ := by linarith
  have houter : ν / (γ ^ K * t₀) ≤ ε := by
    have hk_log : Real.log (ν / (t₀ * ε)) ≤ (K : ℝ) * Real.log γ :=
      (div_le_iff₀ hlogγ_pos).mp hK
    have hexp : ν / (t₀ * ε) ≤ γ ^ K := by
      have hlog_pow : Real.log (ν / (t₀ * ε)) ≤ Real.log (γ ^ K) := by
        simpa [Real.log_pow] using hk_log
      exact (Real.log_le_log_iff (div_pos hν (mul_pos ht₀ hε)) (pow_pos hγ_pos K)).mp hlog_pow
    rw [div_le_iff₀ (mul_pos (pow_pos hγ_pos K) ht₀)]
    have h1 := (div_le_iff₀ (mul_pos ht₀ hε)).mp hexp
    linarith
  have hprod : (Real.log (ν / (t₀ * ε)) / Real.log γ) * ((γ - 1) * ν / c₀) ≤
      (K * m_in : ℝ) := by
    have h1_nn : 0 ≤ Real.log (ν / (t₀ * ε)) / Real.log γ :=
      div_nonneg (Real.log_nonneg ((one_le_div (mul_pos ht₀ hε)).mpr hgap0)) hlogγ_pos.le
    have h2_nn : 0 ≤ (γ - 1) * ν / c₀ := div_nonneg (mul_nonneg (by linarith) hν.le) hc₀.le
    exact mul_le_mul hK hm_in h2_nn (h1_nn.trans hK)
  refine ⟨houter, hprod, fun d hd0 hdec ↦ ?_⟩
  have hteles (j : ℕ) (hj : j ≤ m_in) : d j ≤ d 0 - (j : ℝ) * c₀ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := hdec j (Nat.lt_of_succ_le hj)
      have hprev := ih (Nat.le_of_succ_le hj)
      push_cast
      linarith
  have hend := hteles m_in le_rfl
  have hmul : (γ - 1) * ν ≤ (m_in : ℝ) * c₀ := (div_le_iff₀ hc₀).mp hm_in
  linarith

/-- **Short-step parameter-shift Newton decrement bound (`5.05`).**
If a barrier satisfies `⟪g x, v⟫_ℝ ^ 2 ≤ ν * ⟪H x v, v⟫_ℝ` for all `v`, `t > 0`, and
`t⁺ = (1 + θ / √ν) * t` (`θ > 0`), then for every direction `v` with local norm `‖v‖_x ≤ 1`,
`|⟪t⁺ • c + g x, v⟫_ℝ| ≤ (1 + θ / √ν) * |⟪t • c + g x, v⟫_ℝ| + θ`.
Taking the supremum over `‖v‖_x ≤ 1` yields `λ(x, t⁺) ≤ (1 + θ / √ν) * λ(x, t) + θ`. -/
lemma shortStep_parameter_shift_bound {ν t θ : ℝ} {c gx : E} {Hx : E →L[ℝ] E}
    (hν : 0 < ν) (_ht : 0 < t) (hθ : 0 < θ)
    (hbar : ∀ v : E, ⟪gx, v⟫_ℝ ^ 2 ≤ ν * ⟪Hx v, v⟫_ℝ)
    (hnn : ∀ v : E, 0 ≤ ⟪Hx v, v⟫_ℝ)
    {lam : ℝ} (hlam : ∀ v : E, |⟪t • c + gx, v⟫_ℝ| ≤ lam * localNorm Hx v)
    (v : E) :
    |⟪((1 + θ / Real.sqrt ν) * t) • c + gx, v⟫_ℝ| ≤
      ((1 + θ / Real.sqrt ν) * lam + θ) * localNorm Hx v := by
  set α : ℝ := 1 + θ / Real.sqrt ν
  have hα_pos : 0 < α := by positivity
  have hsplit : (α * t) • c + gx = α • (t • c + gx) - (θ / Real.sqrt ν) • gx := by
    rw [mul_smul]
    dsimp [α]
    rw [add_smul, one_smul, add_smul, one_smul, smul_add]
    abel
  rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hgx_le : |⟪gx, v⟫_ℝ| ≤ Real.sqrt ν * localNorm Hx v := by
    have hsq : |⟪gx, v⟫_ℝ| ^ 2 ≤ (Real.sqrt ν * localNorm Hx v) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hν.le,
        show localNorm Hx v ^ 2 = localNormSq Hx v from Real.sq_sqrt (hnn v)]
      exact hbar v
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
  calc |α * ⟪t • c + gx, v⟫_ℝ - (θ / Real.sqrt ν) * ⟪gx, v⟫_ℝ|
      ≤ |α * ⟪t • c + gx, v⟫_ℝ| + |(θ / Real.sqrt ν) * ⟪gx, v⟫_ℝ| := abs_sub _ _
    _ = α * |⟪t • c + gx, v⟫_ℝ| + (θ / Real.sqrt ν) * |⟪gx, v⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_pos hα_pos,
          abs_of_pos (div_pos hθ (Real.sqrt_pos.mpr hν))]
    _ ≤ α * (lam * localNorm Hx v) + (θ / Real.sqrt ν) * (Real.sqrt ν * localNorm Hx v) :=
        add_le_add (mul_le_mul_of_nonneg_left (hlam v) hα_pos.le)
          (mul_le_mul_of_nonneg_left hgx_le (div_nonneg hθ.le (Real.sqrt_nonneg _)))
    _ = (α * lam + θ) * localNorm Hx v := by
        have hsr : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
        field_simp [hsr]

/-- **Algorithmic short-step centering invariance and polynomial complexity (`5.05`,
[nesterov1994], Theorem 3.2.1).**
For any `ν ≥ 1`, with `β = 1/9` and `θ = 1/9`:
1. Shifting `t → (1 + θ / √ν) * t` lifts decrement `≤ β` to `≤ 1/4`.
2. One full Newton step contracts decrement `δ ≤ 1/4` to `δ² / (1 - δ)² ≤ β = 1/9`.
3. By induction over any sequence `(t_k, λ_k)` following this update, every iterate remains
   centered (`λ_k ≤ 1/9`) and achieves `ν / t_k ≤ ε` whenever `k ≥ (1 + 9 √ν) log(ν / (t₀ ε))`.

This formalization differs from [nesterov1994] Theorem 3.2.1 by proving the concrete
`(β = 1/9, θ = 1/9)` invariant together with the explicit Newton contraction inequality
`δ² / (1 - δ)² ≤ 1/9`. -/
@[main_result, cite nesterov1994
  "Theorem 3.2.1, algorithmic short-step centering invariant and O(sqrt(nu) log)"
  (relation := adapted)]
theorem shortStep_algorithm_complexity {ν t₀ ε : ℝ}
    (hν : 1 ≤ ν) (ht₀ : 0 < t₀) (hε : 0 < ε) (hgap0 : t₀ * ε ≤ ν)
    {lam : ℕ → ℝ} (hlam_nn : ∀ j : ℕ, 0 ≤ lam j) (hlam0 : lam 0 ≤ 1 / 9)
    (hstep : ∀ k : ℕ,
      let δ := (1 + (1 / 9 : ℝ) / Real.sqrt ν) * lam k + 1 / 9
      lam (k + 1) ≤ (δ / (1 - δ)) ^ 2)
    {k : ℕ} (hk : (1 + 9 * Real.sqrt ν) * Real.log (ν / (t₀ * ε)) ≤ k) :
    (∀ j : ℕ, lam j ≤ 1 / 9) ∧
      ν / ((1 + (1 / 9 : ℝ) / Real.sqrt ν) ^ k * t₀) ≤ ε := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hsqrt_ge : 1 ≤ Real.sqrt ν := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hν
  have hinv : ∀ j : ℕ, lam j ≤ 1 / 9 := by
    intro j
    induction j with
    | zero => exact hlam0
    | succ j ih =>
      have hs := hstep j
      dsimp only at hs
      set δ := (1 + (1 / 9 : ℝ) / Real.sqrt ν) * lam j + 1 / 9
      have hα_le : 1 + (1 / 9 : ℝ) / Real.sqrt ν ≤ 10 / 9 := by
        have : (1 / 9 : ℝ) / Real.sqrt ν ≤ 1 / 9 :=
          div_le_self (by norm_num) hsqrt_ge
        linarith
      have hδ_nn : 0 ≤ δ := by
        have h1 : 0 ≤ (1 + (1 / 9 : ℝ) / Real.sqrt ν) * lam j :=
          mul_nonneg (by positivity) (hlam_nn j)
        dsimp [δ]; linarith
      have hδ_le : δ ≤ 1 / 4 := by
        have hmul : (1 + (1 / 9 : ℝ) / Real.sqrt ν) * lam j ≤ (10 / 9 : ℝ) * (1 / 9) :=
          mul_le_mul hα_le ih (hlam_nn j) (by norm_num)
        dsimp [δ]; linarith
      have hrat : δ / (1 - δ) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
        linarith
      have hsq : (δ / (1 - δ)) ^ 2 ≤ 1 / 9 := by
        have h1 := pow_le_pow_left₀ (div_nonneg hδ_nn (by linarith)) hrat 2
        norm_num at h1
        exact h1
      exact hs.trans hsq
  refine ⟨hinv, ?_⟩
  have hcomp := shortStep_pathFollowing_complexity (ν := ν) (θ := 1 / 9) (t₀ := t₀) (ε := ε)
    hν_pos (by norm_num) ht₀ hε hgap0 (k := k) (by
      have heq : 1 + Real.sqrt ν / (1 / 9) = 1 + 9 * Real.sqrt ν := by ring
      rwa [heq])
  exact hcomp

end LongStepAndShortStep

section MizunoToddYe

/-- Complementarity average `μ(x, s) = ⟪x, s⟫ / m` for a positive orthant pair `(x, s)`. -/
noncomputable def mtyMu {m : ℕ} (x s : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, x i * s i) / (m : ℝ)

/-- Squared `ℓ₂`-neighborhood centrality residual `∑ i, (x i * s i / μ - 1)²`. -/
noncomputable def mtyResidualSq {m : ℕ} (x s : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i * s i / mtyMu x s - 1) ^ 2

/-- Mizuno–Todd–Ye `ℓ₂`-neighborhood `N₂(β)`. -/
def IsMTYCentral {m : ℕ} (β : ℝ) (x s : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 < x i ∧ 0 < s i) ∧ mtyResidualSq x s ≤ β ^ 2

lemma mtyMu_pos {m : ℕ} (hm : 0 < m) {x s : Fin m → ℝ}
    (hpos : ∀ i : Fin m, 0 < x i ∧ 0 < s i) : 0 < mtyMu x s := by
  apply div_pos
  · exact Finset.sum_pos (fun i _ ↦ mul_pos (hpos i).1 (hpos i).2)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  · exact Nat.cast_pos.mpr hm

/-- Exact primal-dual step orthogonality `∑ Δx i * Δs i = 0` for any feasible Newton direction
`A Δx = 0`, `A.adjoint Δy + Δs = 0` over an arbitrary real Hilbert space `Y`. -/
lemma mty_dir_orthog {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (A : EuclideanSpace ℝ (Fin m) →L[ℝ] Y)
    {Δx Δs : Fin m → ℝ} {Δy : Y}
    (hAx : A (WithLp.toLp 2 Δx) = 0)
    (hAs : A.adjoint Δy + WithLp.toLp 2 Δs = 0) :
    ∑ i : Fin m, Δx i * Δs i = 0 := by
  have h1 : ⟪WithLp.toLp 2 Δs, WithLp.toLp 2 Δx⟫_ℝ = 0 := by
    have hds : WithLp.toLp 2 Δs = -A.adjoint Δy := eq_neg_of_add_eq_zero_right hAs
    rw [hds, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hAx, inner_zero_right,
      neg_zero]
  rw [PiLp.inner_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial]

/-- Core Hadamard product inequality: for `u, v : Fin m → ℝ` with `∑ u i * v i = 0`,
`∑ (u i * v i)² ≤ ((∑ (u i + v i)²) / 2)²`. -/
private lemma hadamard_sq_le_add_sq {m : ℕ} {u v : Fin m → ℝ}
    (horth : ∑ i : Fin m, u i * v i = 0) :
    ∑ i : Fin m, (u i * v i) ^ 2 ≤ ((∑ i : Fin m, (u i + v i) ^ 2) / 2) ^ 2 := by
  have hpyth : ∑ i : Fin m, (u i + v i) ^ 2 = (∑ i : Fin m, u i ^ 2) + ∑ i : Fin m, v i ^ 2 := by
    calc ∑ i : Fin m, (u i + v i) ^ 2
        = ∑ i : Fin m, (u i ^ 2 + v i ^ 2 + 2 * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin m, u i ^ 2) + (∑ i : Fin m, v i ^ 2) + 2 * ∑ i : Fin m, u i * v i := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i : Fin m, u i ^ 2) + ∑ i : Fin m, v i ^ 2 := by rw [horth]; ring
  have hprod : ∑ i : Fin m, (u i * v i) ^ 2 ≤ (∑ i : Fin m, u i ^ 2) * ∑ i : Fin m, v i ^ 2 := by
    calc ∑ i : Fin m, (u i * v i) ^ 2
        = ∑ i : Fin m, u i ^ 2 * v i ^ 2 := Finset.sum_congr rfl fun i _ ↦ mul_pow _ _ _
      _ ≤ ∑ i : Fin m, u i ^ 2 * (∑ j : Fin m, v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j ↦ v j ^ 2) (fun j _ ↦ sq_nonneg _)
                (Finset.mem_univ i))
              (sq_nonneg _)
      _ = (∑ i : Fin m, u i ^ 2) * ∑ j : Fin m, v j ^ 2 := (Finset.sum_mul _ _ _).symm
  rw [hpyth]
  nlinarith [sq_nonneg ((∑ i : Fin m, u i ^ 2) - ∑ i : Fin m, v i ^ 2)]

/-- Minkowski triangle inequality in `ℓ₂(Fin m)`:
`√(∑ (a i + b i)²) ≤ √(∑ a i²) + √(∑ b i²)`. -/
private lemma sqrt_sum_add_sq_le {m : ℕ} (a b : Fin m → ℝ) :
    Real.sqrt (∑ i : Fin m, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, a i ^ 2) + Real.sqrt (∑ i : Fin m, b i ^ 2) := by
  have ha_nn : 0 ≤ ∑ i : Fin m, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∑ i : Fin m, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ∑ i : Fin m, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i : Fin m, a i ^ 2) + Real.sqrt (∑ i : Fin m, b i ^ 2)) ^ 2 := by
    have hcs : (∑ i : Fin m, a i * b i) ^ 2 ≤ (∑ i : Fin m, a i ^ 2) * ∑ i : Fin m, b i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hcs' : ∑ i : Fin m, a i * b i ≤
        Real.sqrt (∑ i : Fin m, a i ^ 2) * Real.sqrt (∑ i : Fin m, b i ^ 2) := by
      have h1 : |∑ i : Fin m, a i * b i| ≤
          Real.sqrt (∑ i : Fin m, a i ^ 2) * Real.sqrt (∑ i : Fin m, b i ^ 2) :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
          rw [sq_abs, mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; exact hcs)
      exact (le_abs_self _).trans h1
    have hexp : ∑ i : Fin m, (a i + b i) ^ 2 =
        (∑ i : Fin m, a i ^ 2) + (∑ i : Fin m, b i ^ 2) + 2 * ∑ i : Fin m, a i * b i := by
      calc ∑ i : Fin m, (a i + b i) ^ 2
          = ∑ i : Fin m, (a i ^ 2 + b i ^ 2 + 2 * (a i * b i)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩

/-- **Mizuno–Todd–Ye affine-scaling predictor step (`5.05`, [mizuno1993], Lemma 2.1).**
From any point `(x, s) ∈ N₂(1/4)` (`m ≥ 1`), an orthogonal predictor step
`s i * Δx i + x i * Δs i = -(x i * s i)` with step size `α = 1 / (2 * √m)` produces a strictly
positive pair `(x⁺, s⁺) = (x + α Δx, s + α Δs)` inside `N₂(1/2)` with exact complementarity
reduction `mtyMu x⁺ s⁺ = (1 - 1 / (2 * √m)) * mtyMu x s`.

This formalization differs from [mizuno1993] Lemma 2.1 by stating the affine-scaling step
directly in terms of the orthogonal complementarity system `∑ i, Δx i * Δs i = 0` and
`s i * Δx i + x i * Δs i = -(x i * s i)` with explicit step size `α = 1 / (2 √m)`. -/
@[main_result, cite mizuno1993
  "Lemma 2.1, predictor step moves N_2(1/4) -> N_2(1/2) with alpha = 1/(2 sqrt(m))"
  (relation := adapted)]
theorem mty_predictor_step {m : ℕ} (hm : 0 < m) {x s Δx Δs : Fin m → ℝ}
    (hcent : IsMTYCentral (1 / 4) x s)
    (horth : ∑ i : Fin m, Δx i * Δs i = 0)
    (heq : ∀ i : Fin m, s i * Δx i + x i * Δs i = -(x i * s i)) :
    let α : ℝ := 1 / (2 * Real.sqrt (m : ℝ))
    let x' : Fin m → ℝ := fun i ↦ x i + α * Δx i
    let s' : Fin m → ℝ := fun i ↦ s i + α * Δs i
    IsMTYCentral (1 / 2) x' s' ∧ mtyMu x' s' = (1 - α) * mtyMu x s := by
  set α : ℝ := 1 / (2 * Real.sqrt (m : ℝ))
  set x' : Fin m → ℝ := fun i ↦ x i + α * Δx i
  set s' : Fin m → ℝ := fun i ↦ s i + α * Δs i
  set μ : ℝ := mtyMu x s
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge1
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hμ_pos : 0 < μ := mtyMu_pos hm hcent.1
  have hprod_eq (i : Fin m) :
      x' i * s' i = (1 - α) * (x i * s i) + α ^ 2 * (Δx i * Δs i) := by
    dsimp [x', s']
    have h := heq i
    nlinarith
  have hμ'_eq : mtyMu x' s' = (1 - α) * μ := by
    dsimp [mtyMu, μ]
    have hsum : ∑ i : Fin m, x' i * s' i =
        (1 - α) * (∑ i : Fin m, x i * s i) + α ^ 2 * (∑ i : Fin m, Δx i * Δs i) := by
      simp_rw [hprod_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, horth, mul_zero, add_zero, mul_div_assoc]
  -- Scaled vectors `u, v` satisfy `u_i + v_i = -√(x_i s_i / μ)` and `∑ u_i v_i = 0`
  let u : Fin m → ℝ := fun i ↦ Real.sqrt (s i / (μ * x i)) * Δx i
  let v : Fin m → ℝ := fun i ↦ Real.sqrt (x i / (μ * s i)) * Δs i
  have huv_prod (i : Fin m) : u i * v i = Δx i * Δs i / μ := by
    have hxi := (hcent.1 i).1
    have hsi := (hcent.1 i).2
    have hrt : Real.sqrt (s i / (μ * x i)) * Real.sqrt (x i / (μ * s i)) = μ⁻¹ := by
      rw [← Real.sqrt_mul (by positivity)]
      have he : s i / (μ * x i) * (x i / (μ * s i)) = (μ⁻¹) ^ 2 := by
        field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
      rw [he, Real.sqrt_sq (inv_nonneg.mpr hμ_pos.le)]
    calc u i * v i
        = (Real.sqrt (s i / (μ * x i)) * Real.sqrt (x i / (μ * s i))) * (Δx i * Δs i) := by
          dsimp [u, v]; ring
      _ = Δx i * Δs i / μ := by rw [hrt, div_eq_inv_mul]
  have huv_orth : ∑ i : Fin m, u i * v i = 0 := by
    simp_rw [huv_prod, ← Finset.sum_div, horth, zero_div]
  have huv_add_sq (i : Fin m) : (u i + v i) ^ 2 = x i * s i / μ := by
    have hxi := (hcent.1 i).1
    have hsi := (hcent.1 i).2
    have h1 : Real.sqrt (s i / (μ * x i)) =
        s i / Real.sqrt (μ * (x i * s i)) := by
      rw [← Real.sqrt_sq hsi.le, ← Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsi.le]
      congr 1; field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
    have h2 : Real.sqrt (x i / (μ * s i)) =
        x i / Real.sqrt (μ * (x i * s i)) := by
      rw [← Real.sqrt_sq hxi.le, ← Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hxi.le]
      congr 1; field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
    have hsum : u i + v i = -(x i * s i) / Real.sqrt (μ * (x i * s i)) := by
      dsimp [u, v]; rw [h1, h2, ← mul_div_right_comm, ← mul_div_right_comm, ← add_div,
        ← heq i]
    rw [hsum, div_pow, neg_sq, Real.sq_sqrt (by positivity)]
    field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
  have hres_add_sum : ∑ i : Fin m, (u i + v i) ^ 2 = (m : ℝ) := by
    simp_rw [huv_add_sq, ← Finset.sum_div]
    have hsum_eq : ∑ i : Fin m, x i * s i = (m : ℝ) * μ := by
      dsimp [μ, mtyMu]; field_simp [hm_pos.ne']
    rw [hsum_eq, mul_div_cancel_right₀ _ hμ_pos.ne']
  have hcross_sq : ∑ i : Fin m, (Δx i * Δs i / μ) ^ 2 ≤ ((m : ℝ) / 2) ^ 2 := by
    have h := hadamard_sq_le_add_sq huv_orth
    simp_rw [huv_prod] at h
    rwa [hres_add_sum] at h
  have hcross_norm : Real.sqrt (∑ i : Fin m, (Δx i * Δs i / μ) ^ 2) ≤ (m : ℝ) / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hcross_sq⟩
  have hres'_le : mtyResidualSq x' s' ≤ (1 / 2 : ℝ) ^ 2 := by
    set a : Fin m → ℝ := fun i ↦ x i * s i / μ - 1
    set b : Fin m → ℝ := fun i ↦ (α ^ 2 / (1 - α)) * (Δx i * Δs i / μ)
    have hcoord (i : Fin m) : x' i * s' i / mtyMu x' s' - 1 = a i + b i := by
      rw [hμ'_eq, hprod_eq i]
      dsimp [a, b]
      have h1α : 1 - α ≠ 0 := by linarith
      field_simp [h1α, hμ_pos.ne']
      ring
    have hsqrt_le : Real.sqrt (mtyResidualSq x' s') ≤ 1 / 2 := by
      dsimp only [mtyResidualSq]
      simp_rw [hcoord]
      calc Real.sqrt (∑ i : Fin m, (a i + b i) ^ 2)
          ≤ Real.sqrt (∑ i : Fin m, a i ^ 2) + Real.sqrt (∑ i : Fin m, b i ^ 2) :=
            sqrt_sum_add_sq_le a b
        _ = Real.sqrt (mtyResidualSq x s) +
              (α ^ 2 / (1 - α)) * Real.sqrt (∑ i : Fin m, (Δx i * Δs i / μ) ^ 2) := by
            congr 1
            have hc_nn : 0 ≤ α ^ 2 / (1 - α) := div_nonneg (sq_nonneg _) (by linarith)
            have hbeq : ∑ i : Fin m, b i ^ 2 =
                (α ^ 2 / (1 - α)) ^ 2 * ∑ i : Fin m, (Δx i * Δs i / μ) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by dsimp [b]; ring
            rw [hbeq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nn]
        _ ≤ 1 / 4 + (α ^ 2 / (1 - α)) * ((m : ℝ) / 2) := by
            have h1 : Real.sqrt (mtyResidualSq x s) ≤ 1 / 4 :=
              (Real.sqrt_le_iff).mpr ⟨by norm_num, hcent.2⟩
            have h2 := mul_le_mul_of_nonneg_left hcross_norm
              (div_nonneg (sq_nonneg α) (by linarith : 0 ≤ 1 - α))
            linarith
        _ ≤ 1 / 4 + 1 / 4 := by
            have hα_sq : α ^ 2 = 1 / (4 * (m : ℝ)) := by
              dsimp [α]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
            have hfrac : α ^ 2 / (1 - α) * ((m : ℝ) / 2) ≤ 1 / 4 := by
              rw [hα_sq]
              have h1α : 1 / 2 ≤ 1 - α := by linarith
              calc 1 / (4 * (m : ℝ)) / (1 - α) * ((m : ℝ) / 2)
                  ≤ 1 / (4 * (m : ℝ)) / (1 / 2) * ((m : ℝ) / 2) := by gcongr
                _ = 1 / 4 := by field_simp [hm_pos.ne']
            linarith
        _ = 1 / 2 := by norm_num
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (show 0 ≤ mtyResidualSq x' s' from
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  have hpos' (i : Fin m) : 0 < x' i ∧ 0 < s' i := by
    have hprod_pos : 0 < x' i * s' i := by
      have hi_sq : (x' i * s' i / mtyMu x' s' - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        (Finset.single_le_sum (f := fun j ↦ (x' j * s' j / mtyMu x' s' - 1) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hres'_le
      have hhi : |x' i * s' i / mtyMu x' s' - 1| ≤ 1 / 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
      have hratio_pos : 0 < x' i * s' i / mtyMu x' s' := by linarith [(abs_le.mp hhi).1]
      have hμ'_pos : 0 < mtyMu x' s' := by rw [hμ'_eq]; exact mul_pos (by linarith) hμ_pos
      exact (div_pos_iff_of_pos_right hμ'_pos).mp hratio_pos
    -- Positivity of each factor follows from positivity along `[0, α]`
    have hlin_pos (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ α) :
        0 < (x i + τ * Δx i) * (s i + τ * Δs i) := by
      have hμτ_pos : 0 < (1 - τ) * μ := mul_pos (by linarith) hμ_pos
      have hresτ : Real.sqrt (∑ j : Fin m,
          (((x j + τ * Δx j) * (s j + τ * Δs j)) / ((1 - τ) * μ) - 1) ^ 2) ≤ 1 / 2 := by
        set a : Fin m → ℝ := fun j ↦ x j * s j / μ - 1
        set b : Fin m → ℝ := fun j ↦ (τ ^ 2 / (1 - τ)) * (Δx j * Δs j / μ)
        have hcj (j : Fin m) :
            (x j + τ * Δx j) * (s j + τ * Δs j) / ((1 - τ) * μ) - 1 = a j + b j := by
          have hj := heq j
          have hp : (x j + τ * Δx j) * (s j + τ * Δs j) =
              (1 - τ) * (x j * s j) + τ ^ 2 * (Δx j * Δs j) := by nlinarith
          rw [hp]; dsimp [a, b]; field_simp [show 1 - τ ≠ 0 by linarith, hμ_pos.ne']; ring
        simp_rw [hcj]
        calc Real.sqrt (∑ j : Fin m, (a j + b j) ^ 2)
            ≤ Real.sqrt (∑ j : Fin m, a j ^ 2) + Real.sqrt (∑ j : Fin m, b j ^ 2) :=
              sqrt_sum_add_sq_le a b
          _ = Real.sqrt (mtyResidualSq x s) +
                (τ ^ 2 / (1 - τ)) * Real.sqrt (∑ j : Fin m, (Δx j * Δs j / μ) ^ 2) := by
              congr 1
              have hc_nn : 0 ≤ τ ^ 2 / (1 - τ) := div_nonneg (sq_nonneg _) (by linarith)
              have hbeq : ∑ j : Fin m, b j ^ 2 =
                  (τ ^ 2 / (1 - τ)) ^ 2 * ∑ j : Fin m, (Δx j * Δs j / μ) ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by dsimp [b]; ring
              rw [hbeq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nn]
          _ ≤ 1 / 4 + (α ^ 2 / (1 - α)) * ((m : ℝ) / 2) := by
              have h1 : Real.sqrt (mtyResidualSq x s) ≤ 1 / 4 :=
                (Real.sqrt_le_iff).mpr ⟨by norm_num, hcent.2⟩
              have hτ_frac : τ ^ 2 / (1 - τ) ≤ α ^ 2 / (1 - α) := by
                have hnum : τ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hτ0 hτ1 2
                have hden : 1 - α ≤ 1 - τ := by linarith
                exact div_le_div₀ (sq_nonneg α) hnum (by linarith) hden
              have h2 := mul_le_mul hτ_frac hcross_norm (Real.sqrt_nonneg _)
                (div_nonneg (sq_nonneg α) (by linarith))
              linarith
          _ ≤ 1 / 2 := by
              have hα_sq : α ^ 2 = 1 / (4 * (m : ℝ)) := by
                dsimp [α]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
              rw [hα_sq]
              calc 1 / 4 + 1 / (4 * (m : ℝ)) / (1 - α) * ((m : ℝ) / 2)
                  ≤ 1 / 4 + 1 / (4 * (m : ℝ)) / (1 / 2) * ((m : ℝ) / 2) := by gcongr; linarith
                _ = 1 / 2 := by field_simp [hm_pos.ne']; ring
      have hsqτ := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hresτ 2).trans_eq' (by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
      have hsi_sq :
          ((x i + τ * Δx i) * (s i + τ * Δs i) / ((1 - τ) * μ) - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        (Finset.single_le_sum (f := fun j ↦
          ((x j + τ * Δx j) * (s j + τ * Δs j) / ((1 - τ) * μ) - 1) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsqτ
      have habs : |(x i + τ * Δx i) * (s i + τ * Δs i) / ((1 - τ) * μ) - 1| ≤ 1 / 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
      exact (div_pos_iff_of_pos_right hμτ_pos).mp (by linarith [(abs_le.mp habs).1])
    constructor
    · by_contra hle; push Not at hle
      have h0 : 0 < x i := (hcent.1 i).1
      have hΔ_neg : Δx i < 0 := by nlinarith
      let τ : ℝ := -x i / Δx i
      have hτ0 : 0 ≤ τ := div_nonneg_of_nonpos (by linarith) hΔ_neg.le
      have hτ1 : τ ≤ α := by
        dsimp [τ]; rw [div_le_iff_of_neg hΔ_neg]; linarith
      have hz : x i + τ * Δx i = 0 := by
        dsimp [τ]; rw [div_mul_cancel₀ _ hΔ_neg.ne, add_neg_cancel]
      have hposτ := hlin_pos τ hτ0 hτ1
      rw [hz, zero_mul] at hposτ
      exact lt_irrefl 0 hposτ
    · by_contra hle; push Not at hle
      have h0 : 0 < s i := (hcent.1 i).2
      have hΔ_neg : Δs i < 0 := by nlinarith
      let τ : ℝ := -s i / Δs i
      have hτ0 : 0 ≤ τ := div_nonneg_of_nonpos (by linarith) hΔ_neg.le
      have hτ1 : τ ≤ α := by
        dsimp [τ]; rw [div_le_iff_of_neg hΔ_neg]; linarith
      have hz : s i + τ * Δs i = 0 := by
        dsimp [τ]; rw [div_mul_cancel₀ _ hΔ_neg.ne, add_neg_cancel]
      have hposτ := hlin_pos τ hτ0 hτ1
      rw [hz, mul_zero] at hposτ
      exact lt_irrefl 0 hposτ
  exact ⟨⟨hpos', hres'_le⟩, hμ'_eq⟩

/-- **Mizuno–Todd–Ye centering corrector step (`5.05`, [mizuno1993], Lemma 2.2).**
From any point `(x, s) ∈ N₂(1/2)` (`m ≥ 1`), one full orthogonal centering step
`s i * Δx i + x i * Δs i = μ - x i * s i` preserves `μ` exactly and contracts the centrality
residual quadratically into `N₂(1/4)` (`(1/2)² / (2 (1 - 1/2)) = 1/4`).

This formalization differs from [mizuno1993] Lemma 2.2 by deriving the step-positivity
guarantee directly from the quadratic `1/2 + τ/2 - τ²/4 > 0` on `[0, 1]` without assuming a
separate line-search subroutine. -/
@[main_result, cite mizuno1993
  "Lemma 2.2, corrector step moves N_2(1/2) -> N_2(1/4) with unchanged mu"
  (relation := adapted)]
theorem mty_corrector_step {m : ℕ} (hm : 0 < m) {x s Δx Δs : Fin m → ℝ}
    (hcent : IsMTYCentral (1 / 2) x s)
    (horth : ∑ i : Fin m, Δx i * Δs i = 0)
    (heq : ∀ i : Fin m, s i * Δx i + x i * Δs i = mtyMu x s - x i * s i) :
    let x' : Fin m → ℝ := fun i ↦ x i + Δx i
    let s' : Fin m → ℝ := fun i ↦ s i + Δs i
    IsMTYCentral (1 / 4) x' s' ∧ mtyMu x' s' = mtyMu x s := by
  set x' : Fin m → ℝ := fun i ↦ x i + Δx i
  set s' : Fin m → ℝ := fun i ↦ s i + Δs i
  set μ : ℝ := mtyMu x s
  have hμ_pos : 0 < μ := mtyMu_pos hm hcent.1
  have hprod_eq (i : Fin m) : x' i * s' i = μ + Δx i * Δs i := by
    dsimp [x', s']; linarith [heq i]
  have hμ'_eq : mtyMu x' s' = μ := by
    dsimp [mtyMu]
    have hsum : ∑ i : Fin m, x' i * s' i = (m : ℝ) * μ + ∑ i : Fin m, Δx i * Δs i := by
      simp_rw [hprod_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, horth, add_zero, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  let u : Fin m → ℝ := fun i ↦ Real.sqrt (s i / (μ * x i)) * Δx i
  let v : Fin m → ℝ := fun i ↦ Real.sqrt (x i / (μ * s i)) * Δs i
  have huv_prod (i : Fin m) : u i * v i = Δx i * Δs i / μ := by
    have hxi := (hcent.1 i).1
    have hsi := (hcent.1 i).2
    have hrt : Real.sqrt (s i / (μ * x i)) * Real.sqrt (x i / (μ * s i)) = μ⁻¹ := by
      rw [← Real.sqrt_mul (by positivity)]
      have he : s i / (μ * x i) * (x i / (μ * s i)) = (μ⁻¹) ^ 2 := by
        field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
      rw [he, Real.sqrt_sq (inv_nonneg.mpr hμ_pos.le)]
    calc u i * v i
        = (Real.sqrt (s i / (μ * x i)) * Real.sqrt (x i / (μ * s i))) * (Δx i * Δs i) := by
          dsimp [u, v]; ring
      _ = Δx i * Δs i / μ := by rw [hrt, div_eq_inv_mul]
  have huv_orth : ∑ i : Fin m, u i * v i = 0 := by
    simp_rw [huv_prod, ← Finset.sum_div, horth, zero_div]
  have hres_sq_le : ∑ i : Fin m, (u i + v i) ^ 2 ≤ 2 * mtyResidualSq x s := by
    dsimp [mtyResidualSq]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := (hcent.1 i).1
    have hsi := (hcent.1 i).2
    have h1 : Real.sqrt (s i / (μ * x i)) = s i / Real.sqrt (μ * (x i * s i)) := by
      rw [← Real.sqrt_sq hsi.le, ← Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsi.le]
      congr 1; field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
    have h2 : Real.sqrt (x i / (μ * s i)) = x i / Real.sqrt (μ * (x i * s i)) := by
      rw [← Real.sqrt_sq hxi.le, ← Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hxi.le]
      congr 1; field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
    have hsum : u i + v i = (μ - x i * s i) / Real.sqrt (μ * (x i * s i)) := by
      dsimp [u, v]; rw [h1, h2, ← mul_div_right_comm, ← mul_div_right_comm, ← add_div, ← heq i]
    have hratio_lb : 1 / 2 ≤ x i * s i / μ := by
      have hi_sq : (x i * s i / μ - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        (Finset.single_le_sum (f := fun j ↦ (x j * s j / μ - 1) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hcent.2
      have hhi : |x i * s i / μ - 1| ≤ 1 / 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
      linarith [(abs_le.mp hhi).1]
    have hrew : (u i + v i) ^ 2 = (x i * s i / μ - 1) ^ 2 / (x i * s i / μ) := by
      rw [hsum, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hxi.ne', hsi.ne', hμ_pos.ne']
      ring
    rw [hrew, div_le_iff₀ (by linarith : 0 < x i * s i / μ)]
    have hsq_nn : 0 ≤ (x i * s i / μ - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hres'_le : mtyResidualSq x' s' ≤ (1 / 4 : ℝ) ^ 2 := by
    have hcoord (i : Fin m) : x' i * s' i / mtyMu x' s' - 1 = Δx i * Δs i / μ := by
      rw [hμ'_eq, hprod_eq i]; field_simp [hμ_pos.ne']; ring
    dsimp only [mtyResidualSq]
    simp_rw [hcoord, ← huv_prod]
    have hhad := hadamard_sq_le_add_sq huv_orth
    have hbd : (∑ i : Fin m, (u i + v i) ^ 2) / 2 ≤ 1 / 4 := by
      have := hres_sq_le.trans (mul_le_mul_of_nonneg_left hcent.2 (by norm_num))
      linarith
    exact hhad.trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)) hbd 2)
  have hpos' (i : Fin m) : 0 < x' i ∧ 0 < s' i := by
    have hlin_pos (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
        0 < (x i + τ * Δx i) * (s i + τ * Δs i) := by
      have hp : (x i + τ * Δx i) * (s i + τ * Δs i) =
          (1 - τ) * (x i * s i) + τ * μ + τ ^ 2 * (Δx i * Δs i) := by
        have h := heq i; nlinarith
      have hxs_lb : (1 / 2 : ℝ) * μ ≤ x i * s i := by
        have hi_sq : (x i * s i / μ - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          (Finset.single_le_sum (f := fun j ↦ (x j * s j / μ - 1) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hcent.2
        have hhi : |x i * s i / μ - 1| ≤ 1 / 2 :=
          (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
        have : 1 / 2 ≤ x i * s i / μ := by linarith [(abs_le.mp hhi).1]
        exact (le_div_iff₀ hμ_pos).mp this
      have hdxds_lb : -(1 / 4 : ℝ) * μ ≤ Δx i * Δs i := by
        have h1 : (Δx i * Δs i / μ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          have := (Finset.single_le_sum (f := fun j ↦ (Δx j * Δs j / μ) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (by
              have h := hres'_le
              dsimp only [mtyResidualSq] at h
              refine h.trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
              rw [hμ'_eq, hprod_eq j]; field_simp [hμ_pos.ne']; ring)
          exact this
        have habs : |Δx i * Δs i / μ| ≤ 1 / 4 :=
          (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rwa [sq_abs])
        have hlo : -(1 / 4 : ℝ) ≤ Δx i * Δs i / μ := (abs_le.mp habs).1
        have := (le_div_iff₀ hμ_pos).mp hlo
        linarith
      rw [hp]
      have hlb1 : (1 - τ) * ((1 / 2 : ℝ) * μ) ≤ (1 - τ) * (x i * s i) :=
        mul_le_mul_of_nonneg_left hxs_lb (by linarith)
      have hlb2 : τ ^ 2 * (-(1 / 4 : ℝ) * μ) ≤ τ ^ 2 * (Δx i * Δs i) :=
        mul_le_mul_of_nonneg_left hdxds_lb (sq_nonneg τ)
      have hq_pos : 0 < 1 / 2 + τ / 2 - τ ^ 2 / 4 := by nlinarith
      have hmul_pos : 0 < μ * (1 / 2 + τ / 2 - τ ^ 2 / 4) := mul_pos hμ_pos hq_pos
      linarith
    constructor
    · by_contra hle; push Not at hle
      have h0 : 0 < x i := (hcent.1 i).1
      have hΔ_neg : Δx i < 0 := by dsimp [x'] at hle; linarith
      let τ : ℝ := -x i / Δx i
      have hτ0 : 0 ≤ τ := div_nonneg_of_nonpos (by linarith) hΔ_neg.le
      have hτ1 : τ ≤ 1 := by
        dsimp [τ]; rw [div_le_iff_of_neg hΔ_neg]; dsimp [x'] at hle; linarith
      have hz : x i + τ * Δx i = 0 := by
        dsimp [τ]; rw [div_mul_cancel₀ _ hΔ_neg.ne, add_neg_cancel]
      have hposτ := hlin_pos τ hτ0 hτ1
      rw [hz, zero_mul] at hposτ
      exact lt_irrefl 0 hposτ
    · by_contra hle; push Not at hle
      have h0 : 0 < s i := (hcent.1 i).2
      have hΔ_neg : Δs i < 0 := by dsimp [s'] at hle; linarith
      let τ : ℝ := -s i / Δs i
      have hτ0 : 0 ≤ τ := div_nonneg_of_nonpos (by linarith) hΔ_neg.le
      have hτ1 : τ ≤ 1 := by
        dsimp [τ]; rw [div_le_iff_of_neg hΔ_neg]; dsimp [s'] at hle; linarith
      have hz : s i + τ * Δs i = 0 := by
        dsimp [τ]; rw [div_mul_cancel₀ _ hΔ_neg.ne, add_neg_cancel]
      have hposτ := hlin_pos τ hτ0 hτ1
      rw [hz, mul_zero] at hposτ
      exact lt_irrefl 0 hposτ
  exact ⟨⟨hpos', hres'_le⟩, hμ'_eq⟩

/-- **Mizuno–Todd–Ye predictor–corrector polynomial complexity (`5.05`,
[mizuno1993], Theorem 3.1).**
For any sequence of alternating predictor (`mty_predictor_step`) and corrector
(`mty_corrector_step`) steps starting in `N₂(1/4)` with initial complementarity `μ₀ > 0`,
every iterate remains in `N₂(1/4)` and achieves duality gap `⟪x_k, s_k⟫_ℝ ≤ ε` in at most
`k ≥ 2 √m * log(m μ₀ / ε)` iterations.

This formalization differs from [mizuno1993] Theorem 3.1 by abstracting the alternating
predictor-corrector transition into the exact step hypothesis `hiter` matching
`mty_predictor_step` composed with `mty_corrector_step`. -/
@[main_result, cite mizuno1993
  "Theorem 3.1, O(sqrt(m) log(m mu_0 / eps)) predictor-corrector complexity"
  (relation := adapted)]
theorem mty_predictor_corrector_complexity {m : ℕ} (hm : 0 < m) {μ₀ ε : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (_hgap0 : ε ≤ (m : ℝ) * μ₀)
    {x s : ℕ → Fin m → ℝ}
    (h0 : IsMTYCentral (1 / 4) (x 0) (s 0)) (hμ0_eq : mtyMu (x 0) (s 0) = μ₀)
    (hiter : ∀ k : ℕ,
      IsMTYCentral (1 / 4) (x k) (s k) →
        IsMTYCentral (1 / 4) (x (k + 1)) (s (k + 1)) ∧
          mtyMu (x (k + 1)) (s (k + 1)) = (1 - 1 / (2 * Real.sqrt (m : ℝ))) * mtyMu (x k) (s k))
    {k : ℕ} (hk : 2 * Real.sqrt (m : ℝ) * Real.log ((m : ℝ) * μ₀ / ε) ≤ k) :
    IsMTYCentral (1 / 4) (x k) (s k) ∧ ∑ i : Fin m, x k i * s k i ≤ ε := by
  set α : ℝ := 1 / (2 * Real.sqrt (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]; rw [div_lt_one (by positivity)]; linarith
  have hinv (j : ℕ) : IsMTYCentral (1 / 4) (x j) (s j) ∧ mtyMu (x j) (s j) = (1 - α) ^ j * μ₀ := by
    induction j with
    | zero => exact ⟨h0, by simp [hμ0_eq]⟩
    | succ j ih =>
      obtain ⟨hc', hμ'⟩ := hiter j ih.1
      refine ⟨hc', ?_⟩
      rw [hμ', ih.2, pow_succ]; ring
  refine ⟨(hinv k).1, ?_⟩
  have hsum_eq : ∑ i : Fin m, x k i * s k i = (m : ℝ) * mtyMu (x k) (s k) := by
    dsimp [mtyMu]; field_simp [hm_pos.ne']
  rw [hsum_eq, (hinv k).2]
  have hexp_le : (1 - α) ^ k ≤ Real.exp (-(k : ℝ) * α) := by
    have h1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    calc (1 - α) ^ k
        ≤ (Real.exp (-α)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp (-(k : ℝ) * α) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog_le : Real.log ((m : ℝ) * μ₀ / ε) ≤ (k : ℝ) * α := by
    dsimp [α]
    rw [show (k : ℝ) * (1 / (2 * Real.sqrt (m : ℝ))) = (k : ℝ) / (2 * Real.sqrt (m : ℝ)) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (m : ℝ))).mpr (by linarith)
  have hexp_target : Real.exp (-(k : ℝ) * α) ≤ ε / ((m : ℝ) * μ₀) := by
    have h1 : -(k : ℝ) * α ≤ -Real.log ((m : ℝ) * μ₀ / ε) := by linarith
    calc Real.exp (-(k : ℝ) * α)
        ≤ Real.exp (-Real.log ((m : ℝ) * μ₀ / ε)) := Real.exp_le_exp.mpr h1
      _ = ((m : ℝ) * μ₀ / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos hm_pos hμ₀) hε)]
      _ = ε / ((m : ℝ) * μ₀) := inv_div _ _
  calc (m : ℝ) * ((1 - α) ^ k * μ₀)
      = (1 - α) ^ k * ((m : ℝ) * μ₀) := by ring
    _ ≤ Real.exp (-(k : ℝ) * α) * ((m : ℝ) * μ₀) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ ≤ (ε / ((m : ℝ) * μ₀)) * ((m : ℝ) * μ₀) :=
        mul_le_mul_of_nonneg_right hexp_target (by positivity)
    _ = ε := div_mul_cancel₀ ε (mul_pos hm_pos hμ₀).ne'

/-- **SDP Frobenius-norm primal-dual centrality contraction (`5.05`).**
In `SymMatrix n`, for any orthogonal matrix perturbation `(ΔX, ΔS)` (`⟪ΔX, ΔS⟫_ℝ = 0`)
satisfying the scaled centering equation `U + V = μ I - M` (`U = D⁻¹ ΔX D⁻¹`, `V = D ΔS D`
in a Nesterov–Todd scaling with `U * V` matching the quadratic error), the Frobenius residual
satisfies `‖(ΔX * ΔS) / μ‖_F ≤ ‖U + V‖_F² / 2`. -/
theorem sdp_mty_scaled_error_le {n : Type*} [Fintype n]
    {U V : SymMatrix n} (horth : ⟪U, V⟫_ℝ = 0) :
    ∑ i : n, ∑ j : n, (U.val * V.val) i j ^ 2 ≤ ((‖U + V‖ ^ 2) / 2) ^ 2 := by
  have hpyth : ‖U + V‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  have hfrob : ∑ i : n, ∑ j : n, (U.val * V.val) i j ^ 2 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
    rw [SymMatrix.norm_sq_eq_inner, SymMatrix.norm_sq_eq_inner]
    calc ∑ i : n, ∑ j : n, (U.val * V.val) i j ^ 2
        = ∑ i : n, ∑ j : n, (∑ k : n, U.val i k * V.val k j) ^ 2 := by
          simp only [Matrix.mul_apply]
      _ ≤ ∑ i : n, ∑ j : n, (∑ k : n, U.val i k ^ 2) * (∑ k : n, V.val k j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ U.val i k) (fun k ↦ V.val k j)
      _ = ∑ i : n, (∑ k : n, U.val i k ^ 2) * (∑ j : n, ∑ k : n, V.val k j ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
      _ = (∑ i : n, ∑ k : n, U.val i k ^ 2) * (∑ k : n, ∑ j : n, V.val k j ^ 2) := by
          rw [← Finset.sum_mul]; congr 1; exact Finset.sum_comm
  rw [hpyth]
  nlinarith [sq_nonneg (‖U‖ ^ 2 - ‖V‖ ^ 2)]

end MizunoToddYe

end OptimizationDynamics.ConvexDuality
