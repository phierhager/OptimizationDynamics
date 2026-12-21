/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Process.Adapted
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.StochasticApproximation.RobbinsMonro
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance

/-!
# TD(λ), Projected Bellman Equations, and Linear Function Approximation (`15.06`–`15.08`)

Formalizes the Hilbert-space theory of temporal-difference learning with eligibility traces,
projected Bellman equations, and linear function approximation (`[tsitsiklis1997]`,
`[bertsekas2000]`):

* **`15.06` (TD(λ) and eligibility traces):** On any complete real inner product space `H`, for a
  linear nonexpansive Markov operator `P : H →L[ℝ] H` (`‖P‖ ≤ 1`), discount `γ ∈ [0, 1)`, reward
  `r : H`, and trace parameter `λ ∈ [0, 1)`:
  - `bellmanOp`: `T v = r + γ • P v`.
  - `tdLambdaOp`: `T_λ v = (1 - λ) • ∑' m, λ^m • T^{m+1} v`.
  - `td_lambda_contraction`: exact contraction modulus `κ(γ, λ) = γ (1 - λ) / (1 - γ λ) < 1`.
  - `td_lambda_unique_fixed_point`: `T_λ` and `T` share the same unique fixed point `v*`.
  - `eligibility_trace_equivalence`: exact finite-horizon telescoping identity equating the
    backward-view eligibility-trace update `∑_t δ_t z_t` and the forward-view truncated `λ`-return
    update `∑_t (G_t^λ - v_t) φ_t` in any real vector space.
  - `td_lambda_projected_coercivity`: positive coercivity of `I - γ P_λ` in `H`:
    `(1 - κ(γ, λ)) ‖x‖² ≤ ⟪(I - γ P_λ) x, x⟫`.

* **`15.07` (Projected Bellman equations):** For any complete subspace `W : Submodule ℝ H` and its
  orthogonal projection `Π = W.starProjection`:
  - `projected_bellman_contraction_and_fixed_point`: `Π ∘ T_λ` is a `κ(γ, λ)`-contraction with a
    unique fixed point `v_λ* ∈ W`.
  - `projected_bellman_error_bound`: sharp Pythagorean Tsitsiklis–Van Roy approximation bound
    `‖v_λ* - v*‖ ≤ (1 / √(1 - κ(γ, λ)²)) * ‖Π v* - v*‖` (strictly sharper than `1 / (1 - κ)`).
  - `projected_bellman_lambda_one_optimal`: as `λ → 1⁻`, `κ(γ, λ) → 0` and
    `v_λ* → Π v*` (best `L²(μ)` approximation in `W`).

* **`15.08` (Linear function approximation):** For a continuous linear feature map `Φ : E →L[ℝ] H`
  between real Hilbert spaces with `σ_min ‖θ‖ ≤ ‖Φ θ‖ ≤ σ_max ‖θ‖`:
  - `lfa_projected_bellman_coercivity`: exact one-point coercivity and linear growth of the
    projected TD(λ) expected drift operator `g(θ) = Φ*(Φ θ - T_λ(Φ θ))`.
  - `lfa_td_fixed_point_existence_and_approx`: unique projected parameter `θ_λ* ∈ E` solving
    `Φ*(T_λ(Φ θ_λ*) - Φ θ_λ*) = 0`, attaining the sharp `1 / √(1 - κ(γ, λ)²)` error bound.
  - `lfa_td_on_policy_almost_sure_convergence`: almost-sure convergence `θ_n → θ_λ*` of on-policy
    stochastic linear TD(λ) via `OptimizationDynamics.robbinsMonro_almost_sure_convergence`.
  - `lfa_off_policy_baird_divergence_counterexample`: concrete 2-state linear-FA off-policy
    counterexample with `⟪Φ θ, (I - γ P)(Φ θ)⟫_ν < 0` where deterministic semi-gradient TD diverges
    exponentially (`‖θ_n‖ → ∞`).
-/

@[expose] public section

open Filter Finset MeasureTheory Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.RL.ProjectedBellmanLFA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact contraction modulus `κ(γ, λ) = γ (1 - λ) / (1 - γ λ)` of the `TD(λ)` operator. -/
noncomputable def tdLambdaModulus (γ lam : ℝ) : ℝ :=
  γ * (1 - lam) / (1 - γ * lam)

@[original, nolint taxonomy]
theorem tdLambdaModulus_nonneg {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (_hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) : 0 ≤ tdLambdaModulus γ lam := by
  have hden : 0 < 1 - γ * lam := by nlinarith
  exact div_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hl1)) hden.le

@[original, nolint taxonomy]
theorem tdLambdaModulus_lt_one {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (_hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) : tdLambdaModulus γ lam < 1 := by
  have hden : 0 < 1 - γ * lam := by nlinarith
  rw [tdLambdaModulus, div_lt_one hden]
  nlinarith

/-- One-step policy-evaluation Bellman operator `T v = r + γ • P v`. -/
def bellmanOp (P : H →L[ℝ] H) (γ : ℝ) (r v : H) : H :=
  r + γ • P v

-- Multi-step `λ`-return linear Markov operator is defined below via `LinearMap.mkContinuous`.

/-- The `TD(λ)` Bellman operator `T_λ v = v* + γ (1 - λ) • ∑' m, (γ λ)^m • P^{m+1} (v - v*)`,
equivalently defined directly from `r` and `P` by
`T_λ v = (1 - λ) ∑' m, λ^m • T^{m+1} v`. -/
noncomputable def tdLambdaOp (P : H →L[ℝ] H) (γ lam : ℝ) (r v : H) : H :=
  (1 - lam) • ∑' m : ℕ, lam ^ m • (bellmanOp P γ r)^[m + 1] v

omit [CompleteSpace H] in
private lemma norm_op_pow_le_one (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1) (m : ℕ) : ‖P ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
    calc ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ']
    calc ‖P * P ^ m‖ ≤ ‖P‖ * ‖P ^ m‖ := ContinuousLinearMap.opNorm_comp_le P (P ^ m)
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1

private lemma summable_tdLambdaKernel_vec (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (x : H) :
    Summable fun m : ℕ ↦ (lam * γ) ^ m • (P ^ (m + 1)) x := by
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (lam * γ) ^ m * ‖x‖) ?_ fun m ↦ ?_
  · exact (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_right ‖x‖
  · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by positivity) m)]
    have hPm : ‖(P ^ (m + 1)) x‖ ≤ ‖x‖ :=
      ((P ^ (m + 1)).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (norm_op_pow_le_one P hP (m + 1)))
    exact mul_le_mul_of_nonneg_left hPm (pow_nonneg (by positivity) m)

/-- Multi-step `λ`-return linear Markov operator
`P_λ x = (1 - λ) • ∑' m, (λ γ)^m • (P^{m+1} x)`. -/
noncomputable def tdLambdaKernel (P : H →L[ℝ] H) (γ lam : ℝ) : H →L[ℝ] H :=
  if h : ‖P‖ ≤ 1 ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ lam ∧ lam < 1 then
    LinearMap.mkContinuous
      { toFun := fun x ↦ (1 - lam) • ∑' m : ℕ, (lam * γ) ^ m • (P ^ (m + 1)) x
        map_add' := fun x y ↦ by
          have hx := summable_tdLambdaKernel_vec P h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x
          have hy := summable_tdLambdaKernel_vec P h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 y
          simp_rw [map_add, smul_add]
          rw [hx.tsum_add hy, smul_add]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, map_smul]
          have : ∀ m : ℕ, (lam * γ) ^ m • (c • (P ^ (m + 1)) x) =
              c • ((lam * γ) ^ m • (P ^ (m + 1)) x) := fun m ↦ smul_comm _ _ _
          simp_rw [this]
          rw [tsum_const_smul'' c, smul_comm] }
      ((1 - lam) / (1 - γ * lam))
      (fun x ↦ by
        have hgeom : Summable fun m : ℕ ↦ (lam * γ) ^ m * ‖x‖ :=
          (summable_geometric_of_lt_one (by nlinarith [h.2.1, h.2.2.2.1])
            (by nlinarith [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2])).mul_right ‖x‖
        have hterm_le : ∀ m : ℕ, ‖(lam * γ) ^ m • (P ^ (m + 1)) x‖ ≤ (lam * γ) ^ m * ‖x‖ :=
          fun m ↦ by
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by nlinarith [h.2.1, h.2.2.2.1]) m)]
            have hPm : ‖(P ^ (m + 1)) x‖ ≤ ‖x‖ :=
              ((P ^ (m + 1)).le_opNorm x).trans
                (mul_le_of_le_one_left (norm_nonneg x) (norm_op_pow_le_one P h.1 (m + 1)))
            exact mul_le_mul_of_nonneg_left hPm (pow_nonneg (by nlinarith [h.2.1, h.2.2.2.1]) m)
        have hsn : Summable fun m : ℕ ↦ ‖(lam * γ) ^ m • (P ^ (m + 1)) x‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr h.2.2.2.2.le)]
        calc (1 - lam) * ‖∑' m : ℕ, (lam * γ) ^ m • (P ^ (m + 1)) x‖
            ≤ (1 - lam) * ∑' m : ℕ, ‖(lam * γ) ^ m • (P ^ (m + 1)) x‖ :=
              mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn)
                (sub_nonneg.mpr h.2.2.2.2.le)
          _ ≤ (1 - lam) * ∑' m : ℕ, (lam * γ) ^ m * ‖x‖ :=
              mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_le hsn hgeom)
                (sub_nonneg.mpr h.2.2.2.2.le)
          _ = (1 - lam) * ((∑' m : ℕ, (lam * γ) ^ m) * ‖x‖) := by rw [tsum_mul_right]
          _ = (1 - lam) / (1 - γ * lam) * ‖x‖ := by
              rw [tsum_geometric_of_lt_one (by nlinarith [h.2.1, h.2.2.2.1])
                (by nlinarith [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]), div_eq_mul_inv]
              ring)
  else 0

private lemma tdLambdaKernel_apply (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (x : H) :
    tdLambdaKernel P γ lam x = (1 - lam) • ∑' m : ℕ, (lam * γ) ^ m • (P ^ (m + 1)) x := by
  dsimp only [tdLambdaKernel]
  rw [dite_eq_left ⟨hP, hγ0, hγ1, hl0, hl1⟩]
  rfl

private lemma norm_tdLambdaKernel_le (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) :
    ‖tdLambdaKernel P γ lam‖ ≤ (1 - lam) / (1 - γ * lam) := by
  dsimp only [tdLambdaKernel]
  rw [dite_eq_left ⟨hP, hγ0, hγ1, hl0, hl1⟩]
  exact LinearMap.mkContinuous_norm_le _ (div_nonneg (sub_nonneg.mpr hl1.le) (by nlinarith)) _

omit [CompleteSpace H] in
private lemma bellmanOp_iterate_sub (P : H →L[ℝ] H) (γ : ℝ) (r v w : H) (m : ℕ) :
    (bellmanOp P γ r)^[m] v - (bellmanOp P γ r)^[m] w = γ ^ m • (P ^ m) (v - w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bellmanOp, bellmanOp]
    have hsub : r + γ • P ((bellmanOp P γ r)^[m] v) - (r + γ • P ((bellmanOp P γ r)^[m] w)) =
        γ • P ((bellmanOp P γ r)^[m] v - (bellmanOp P γ r)^[m] w) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]
    rw [hsub, ih, map_smul, smul_smul, pow_succ', pow_succ']
    rfl

private lemma summable_bellmanOp_iterate (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (r v : H) :
    Summable fun m : ℕ ↦ lam ^ m • (bellmanOp P γ r)^[m + 1] v := by
  have hnorm_iter : ∀ m : ℕ, ‖(bellmanOp P γ r)^[m] v‖ ≤ ‖v‖ + ‖r‖ / (1 - γ) := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have hbd : ∀ m : ℕ, ‖(bellmanOp P γ r)^[m] v‖ ≤
        γ ^ m * ‖v‖ + (∑ j ∈ range m, γ ^ j) * ‖r‖ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', bellmanOp]
        have hstep : ‖r + γ • P ((bellmanOp P γ r)^[m] v)‖ ≤
            ‖r‖ + γ * ‖(bellmanOp P γ r)^[m] v‖ := by
          calc ‖r + γ • P ((bellmanOp P γ r)^[m] v)‖
              ≤ ‖r‖ + ‖γ • P ((bellmanOp P γ r)^[m] v)‖ := norm_add_le _ _
            _ = ‖r‖ + γ * ‖P ((bellmanOp P γ r)^[m] v)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hγ0]
            _ ≤ ‖r‖ + γ * (‖P‖ * ‖(bellmanOp P γ r)^[m] v‖) := by
                gcongr; exact P.le_opNorm _
            _ ≤ ‖r‖ + γ * (1 * ‖(bellmanOp P γ r)^[m] v‖) := by gcongr
            _ = ‖r‖ + γ * ‖(bellmanOp P γ r)^[m] v‖ := by ring
        rw [Finset.sum_range_succ', pow_zero]
        have hmul := mul_le_mul_of_nonneg_left ih hγ0
        have hpow : ∑ j ∈ range m, γ ^ (j + 1) = γ * ∑ j ∈ range m, γ ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpow, pow_succ']
        linarith
    intro m
    refine (hbd m).trans ?_
    have hγm : γ ^ m ≤ 1 := pow_le_one₀ hγ0 hγ1.le
    have hgs : ∑ j ∈ range m, γ ^ j ≤ (1 - γ)⁻¹ :=
      (summable_geometric_of_lt_one hγ0 hγ1).sum_le_tsum (range m)
        (fun j _ ↦ pow_nonneg hγ0 j) |>.trans_eq (tsum_geometric_of_lt_one hγ0 hγ1)
    rw [div_eq_mul_inv]
    nlinarith [norm_nonneg v, norm_nonneg r]
  refine Summable.of_norm_bounded
    (g := fun m : ℕ ↦ lam ^ m * (‖v‖ + ‖r‖ / (1 - γ))) ?_ fun m ↦ ?_
  · exact (summable_geometric_of_lt_one hl0 hl1).mul_right _
  · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hl0 m)]
    exact mul_le_mul_of_nonneg_left (hnorm_iter (m + 1)) (pow_nonneg hl0 m)

private lemma tdLambdaOp_sub_eq_kernel (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (r v w : H) :
    tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r w = γ • tdLambdaKernel P γ lam (v - w) := by
  have hsv := summable_bellmanOp_iterate P hP hγ0 hγ1 hl0 hl1 r v
  have hsw := summable_bellmanOp_iterate P hP hγ0 hγ1 hl0 hl1 r w
  rw [tdLambdaKernel_apply P hP hγ0 hγ1 hl0 hl1 (v - w)]
  dsimp only [tdLambdaOp]
  rw [← smul_sub, ← hsv.tsum_sub hsw]
  have hterm : ∀ m : ℕ,
      lam ^ m • (bellmanOp P γ r)^[m + 1] v - lam ^ m • (bellmanOp P γ r)^[m + 1] w =
        γ • ((lam * γ) ^ m • (P ^ (m + 1)) (v - w)) := fun m ↦ by
    rw [← smul_sub, bellmanOp_iterate_sub P γ r v w (m + 1), smul_smul, smul_smul]
    congr 1
    rw [mul_pow, pow_succ']
    ring
  simp_rw [hterm]
  rw [tsum_const_smul'' γ, smul_comm (1 - lam) γ]

/-- **`TD(λ)` contraction (`15.06`, `[tsitsiklis1997]`).** On any complete real inner product space
`H`, for a linear nonexpansive operator `P` (`‖P‖ ≤ 1`), discount `γ ∈ [0, 1)`, and trace decay
`λ ∈ [0, 1)`, the operator `T_λ` is a strict contraction with modulus
`κ(γ, λ) = γ (1 - λ) / (1 - γ λ) < 1`.

This formalization differs from `[tsitsiklis1997]` by establishing the exact contraction bound on
an arbitrary complete real inner product space without requiring finite state spaces or explicit
stationary weights. -/
@[main_result, cite tsitsiklis1997 "Lemma 3, TD(λ) contraction modulus" (relation := adapted),
  nolint taxonomy]
theorem td_lambda_contraction (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (r : H) :
    (∀ v w : H, ‖tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r w‖ ≤
      tdLambdaModulus γ lam * ‖v - w‖) ∧
    tdLambdaModulus γ lam < 1 := by
  refine ⟨fun v w ↦ ?_, tdLambdaModulus_lt_one hγ0 hγ1 hl0 hl1.le⟩
  rw [tdLambdaOp_sub_eq_kernel P hP hγ0 hγ1 hl0 hl1 r v w,
    norm_smul, Real.norm_of_nonneg hγ0]
  calc γ * ‖tdLambdaKernel P γ lam (v - w)‖
      ≤ γ * (‖tdLambdaKernel P γ lam‖ * ‖v - w‖) := by
        gcongr; exact (tdLambdaKernel P γ lam).le_opNorm _
    _ ≤ γ * (((1 - lam) / (1 - γ * lam)) * ‖v - w‖) := by
        gcongr; exact norm_tdLambdaKernel_le P hP hγ0 hγ1 hl0 hl1
    _ = tdLambdaModulus γ lam * ‖v - w‖ := by dsimp only [tdLambdaModulus]; ring

/-- **Shared unique fixed point of `T` and `T_λ` (`15.06`, `[tsitsiklis1997]`).** On any complete
real inner product space `H`, `bellmanOp P γ r` has a unique fixed point `v*`, and `v*` is also the
unique fixed point of `tdLambdaOp P γ lam r` for every `λ ∈ [0, 1)`.

This formalization differs from `[tsitsiklis1997]` by deriving existence and uniqueness on general
complete real inner product spaces via `ContractingWith.fixedPoint`. -/
@[main_result, cite tsitsiklis1997 "Section IV, fixed point invariance of T_λ"
  (relation := adapted), nolint taxonomy]
theorem td_lambda_unique_fixed_point (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (r : H) :
    ∃ vStar : H,
      bellmanOp P γ r vStar = vStar ∧
      tdLambdaOp P γ lam r vStar = vStar ∧
      (∀ v : H, bellmanOp P γ r v = v → v = vStar) ∧
      (∀ v : H, tdLambdaOp P γ lam r v = v → v = vStar) := by
  have hlipT : LipschitzWith ⟨γ, hγ0⟩ (bellmanOp P γ r) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, bellmanOp, bellmanOp, add_sub_add_left_eq_sub,
      ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hP)) hγ0
  have hconT : ContractingWith ⟨γ, hγ0⟩ (bellmanOp P γ r) := ⟨hγ1, hlipT⟩
  let vStar := hconT.fixedPoint (bellmanOp P γ r)
  have hfixT : bellmanOp P γ r vStar = vStar := hconT.fixedPoint_isFixedPt
  have hiter : ∀ m : ℕ, (bellmanOp P γ r)^[m] vStar = vStar := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfixT]
  have hfixL : tdLambdaOp P γ lam r vStar = vStar := by
    dsimp only [tdLambdaOp]
    simp_rw [hiter]
    have hts : (∑' m : ℕ, lam ^ m • vStar) = (∑' m : ℕ, lam ^ m) • vStar :=
      (summable_geometric_of_lt_one hl0 hl1).tsum_smul_const vStar
    rw [hts, tsum_geometric_of_lt_one hl0 hl1, smul_smul,
      mul_inv_cancel₀ (sub_pos.mpr hl1).ne', one_smul]
  have hmod := td_lambda_contraction P hP hγ0 hγ1 hl0 hl1 r
  refine ⟨vStar, hfixT, hfixL, ?_, ?_⟩
  · intro v hv
    exact hconT.fixedPoint_unique hv
  · intro v hv
    have hle : ‖v - vStar‖ ≤ tdLambdaModulus γ lam * ‖v - vStar‖ := by
      calc ‖v - vStar‖ = ‖tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r vStar‖ := by
            rw [hv, hfixL]
        _ ≤ tdLambdaModulus γ lam * ‖v - vStar‖ := hmod.1 v vStar
    have h0 : ‖v - vStar‖ = 0 := by nlinarith [norm_nonneg (v - vStar), hmod.2]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- **Backward/forward eligibility-trace equivalence (`15.06`, `[tsitsiklis1997]`).** In any real
vector space `E`, let `φ : ℕ → E` be feature vectors, `δ : ℕ → ℝ` the one-step TD errors, and
define the accumulating eligibility trace `z 0 = φ 0`, `z (t + 1) = (γ λ) • z t + φ (t + 1)`.
Then the backward-view eligibility-trace sum over `t < N` equals the forward-view sum of discounted
`λ`-weighted TD errors (i.e., `G_t^λ - V(s_t)`):
`∑_{t < N} δ_t • z_t = ∑_{t < N} (∑_{k < N - t} (γ λ)^k * δ_{t + k}) • φ_t`.

This formalization differs from `[tsitsiklis1997]` by proving the exact finite-horizon vector
identity in an arbitrary real vector space for all `γ, λ : ℝ` without convergence assumptions. -/
@[main_result, cite tsitsiklis1997 "Section II, forward-backward eligibility trace equivalence"
  (relation := adapted), nolint taxonomy]
theorem eligibility_trace_equivalence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γ lam : ℝ) (φ : ℕ → E) (δ : ℕ → ℝ) (z : ℕ → E)
    (hz0 : z 0 = φ 0) (hzs : ∀ t, z (t + 1) = (γ * lam) • z t + φ (t + 1)) (N : ℕ) :
    ∑ t ∈ range N, δ t • z t =
      ∑ t ∈ range N, (∑ k ∈ range (N - t), (γ * lam) ^ k * δ (t + k)) • φ t := by
  have hz_closed : ∀ t : ℕ, z t = ∑ j ∈ range (t + 1), (γ * lam) ^ (t - j) • φ j := fun t ↦ by
    induction t with
    | zero => simp [hz0]
    | succ t ih =>
      rw [hzs t, ih, Finset.smul_sum, Finset.sum_range_succ (n := t + 1)]
      simp only [Nat.sub_self, pow_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [smul_smul, show t + 1 - j = (t - j) + 1 by omega, pow_succ']
  simp_rw [hz_closed, Finset.smul_sum, smul_smul]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N)]
    have hlast_rhs : (∑ k ∈ range (N + 1 - N), (γ * lam) ^ k * δ (N + k)) • φ N = δ N • φ N := by
      have : N + 1 - N = 1 := by omega
      rw [this, Finset.sum_range_one, pow_zero, one_mul, Nat.add_zero]
    rw [Finset.sum_range_succ (n := N), hlast_rhs, Nat.sub_self, pow_zero, mul_one,
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htle : t < N := mem_range.mp ht
    rw [show N + 1 - t = (N - t) + 1 by omega, Finset.sum_range_succ,
      show t + (N - t) = N by omega, add_smul, mul_comm (δ N)]

/-- **Positive coercivity of the `TD(λ)` operator (`15.06`, `[tsitsiklis1997]`).** On any complete
real inner product space `H`, for a linear nonexpansive `P`, `γ ∈ [0, 1)`, and `λ ∈ [0, 1)`, the
operator `x ↦ x - γ • P_λ x` satisfies
`(1 - κ(γ, λ)) * ‖x‖² ≤ ⟪x - γ • P_λ x, x⟫`.

This formalization differs from `[tsitsiklis1997]` by deriving coercivity directly from the Hilbert
operator-norm bound `‖γ P_λ‖ ≤ κ(γ, λ) < 1` rather than stationary-measure Perron–Frobenius
arguments. -/
@[folklore, nolint taxonomy]
theorem td_lambda_operator_coercive (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (x : H) :
    (1 - tdLambdaModulus γ lam) * ‖x‖ ^ 2 ≤ ⟪x - γ • tdLambdaKernel P γ lam x, x⟫_ℝ := by
  have hkn : ‖γ • tdLambdaKernel P γ lam x‖ ≤ tdLambdaModulus γ lam * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ0]
    calc γ * ‖tdLambdaKernel P γ lam x‖
        ≤ γ * (‖tdLambdaKernel P γ lam‖ * ‖x‖) := by
          gcongr; exact (tdLambdaKernel P γ lam).le_opNorm _
      _ ≤ γ * (((1 - lam) / (1 - γ * lam)) * ‖x‖) := by
          gcongr; exact norm_tdLambdaKernel_le P hP hγ0 hγ1 hl0 hl1
      _ = tdLambdaModulus γ lam * ‖x‖ := by dsimp only [tdLambdaModulus]; ring
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪γ • tdLambdaKernel P γ lam x, x⟫_ℝ ≤ tdLambdaModulus γ lam * ‖x‖ ^ 2 := by
    calc ⟪γ • tdLambdaKernel P γ lam x, x⟫_ℝ
        ≤ ‖γ • tdLambdaKernel P γ lam x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (tdLambdaModulus γ lam * ‖x‖) * ‖x‖ := by gcongr
      _ = tdLambdaModulus γ lam * ‖x‖ ^ 2 := by ring
  linarith

/-! ### `15.07`: Projected Bellman equations (`[tsitsiklis1997]`) -/

/-- **Projected `TD(λ)` Bellman contraction and unique fixed point (`15.07`, `[tsitsiklis1997]`).**
For any closed/complete subspace `W : Submodule ℝ H` with orthogonal projection
`Π = W.starProjection`, the projected operator `Π ∘ T_λ` is a `κ(γ, λ)`-contraction on `H` and has
a unique fixed point `v_λ* ∈ W`.

This formalization differs from `[tsitsiklis1997]` by allowing arbitrary complete subspaces `W` of
an arbitrary real Hilbert space `H` without finite-dimensionality assumptions. -/
@[main_result, cite tsitsiklis1997 "Lemma 4, projected Bellman contraction" (relation := adapted),
  nolint taxonomy]
theorem projected_bellman_contraction_and_fixed_point (W : Submodule ℝ H) [CompleteSpace W]
    (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (r : H) :
    (∀ v w : H, ‖W.starProjection (tdLambdaOp P γ lam r v) -
        W.starProjection (tdLambdaOp P γ lam r w)‖ ≤ tdLambdaModulus γ lam * ‖v - w‖) ∧
    ∃ vProj : H, vProj ∈ W ∧
      W.starProjection (tdLambdaOp P γ lam r vProj) = vProj ∧
      (∀ v : H, W.starProjection (tdLambdaOp P γ lam r v) = v → v = vProj) := by
  have hmod := td_lambda_contraction P hP hγ0 hγ1 hl0 hl1 r
  have hlip : ∀ v w : H, ‖W.starProjection (tdLambdaOp P γ lam r v) -
      W.starProjection (tdLambdaOp P γ lam r w)‖ ≤ tdLambdaModulus γ lam * ‖v - w‖ :=
    fun v w ↦ by
      rw [← map_sub]
      calc ‖W.starProjection (tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r w)‖
          ≤ ‖W.starProjection‖ * ‖tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r w‖ :=
            W.starProjection.le_opNorm _
        _ ≤ 1 * ‖tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r w‖ := by
            gcongr; exact W.starProjection_norm_le
        _ = ‖tdLambdaOp P γ lam r v - tdLambdaOp P γ lam r w‖ := one_mul _
        _ ≤ tdLambdaModulus γ lam * ‖v - w‖ := hmod.1 v w
  have hκ0 : 0 ≤ tdLambdaModulus γ lam := tdLambdaModulus_nonneg hγ0 hγ1 hl0 hl1.le
  have hcon : ContractingWith ⟨tdLambdaModulus γ lam, hκ0⟩
      (fun v ↦ W.starProjection (tdLambdaOp P γ lam r v)) :=
    ⟨hmod.2, LipschitzWith.of_dist_le_mul fun v w ↦ by
      change dist (W.starProjection (tdLambdaOp P γ lam r v))
        (W.starProjection (tdLambdaOp P γ lam r w)) ≤ tdLambdaModulus γ lam * dist v w
      simpa only [dist_eq_norm] using hlip v w⟩
  let vProj := hcon.fixedPoint _
  have hfix : W.starProjection (tdLambdaOp P γ lam r vProj) = vProj := hcon.fixedPoint_isFixedPt
  have hmem : vProj ∈ W := by
    rw [← hfix]
    exact Submodule.coe_mem (W.orthogonalProjectionOnto _)
  exact ⟨hlip, vProj, hmem, hfix, fun v hv ↦ hcon.fixedPoint_unique hv⟩

/-- **Sharp Pythagorean projected Bellman error bound (`15.07`, `[tsitsiklis1997]`).**
Let `v*` be the exact fixed point of `bellmanOp P γ r` and `v_λ* ∈ W` the unique fixed point of the
projected `TD(λ)` Bellman operator `Π ∘ T_λ`. Then
`‖v_λ* - v*‖ ≤ (1 / √(1 - κ(γ, λ)²)) * ‖Π v* - v*‖`,
strictly improving the naive Banach factor `1 / (1 - κ(γ, λ))` via orthogonality
`⟪v_λ* - Π v*, Π v* - v*⟫ = 0`.

This formalization differs from `[tsitsiklis1997]` by establishing the exact Pythagorean bound on
arbitrary complete subspaces of arbitrary real Hilbert spaces. -/
@[main_result, cite tsitsiklis1997 "Lemma 6, projected Bellman approximation bound"
  (relation := adapted), nolint taxonomy]
theorem projected_bellman_error_bound (W : Submodule ℝ H) [CompleteSpace W]
    (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (r : H)
    {vStar vProj : H} (hfix : bellmanOp P γ r vStar = vStar)
    (hproj : W.starProjection (tdLambdaOp P γ lam r vProj) = vProj) :
    ‖vProj - vStar‖ ≤
      (1 / Real.sqrt (1 - tdLambdaModulus γ lam ^ 2)) * ‖W.starProjection vStar - vStar‖ := by
  set κ := tdLambdaModulus γ lam
  have hκ0 : 0 ≤ κ := tdLambdaModulus_nonneg hγ0 hγ1 hl0 hl1.le
  have hκ1 : κ < 1 := tdLambdaModulus_lt_one hγ0 hγ1 hl0 hl1.le
  have h1κ2 : 0 < 1 - κ ^ 2 := by nlinarith
  obtain ⟨vS, hfixS, hfixLS, huniqS, _⟩ := td_lambda_unique_fixed_point P hP hγ0 hγ1 hl0 hl1 r
  have heqS : vS = vStar := (huniqS vStar hfix).symm
  rw [heqS] at hfixLS
  have hmemP : vProj ∈ W := by rw [← hproj]; exact Submodule.coe_mem (W.orthogonalProjectionOnto _)
  have hmemProj : W.starProjection vStar ∈ W := Submodule.coe_mem (W.orthogonalProjectionOnto _)
  have horth_mem : vStar - W.starProjection vStar ∈ Wᗮ :=
    Submodule.sub_starProjection_mem_orthogonal vStar
  have horth : ⟪vProj - W.starProjection vStar, W.starProjection vStar - vStar⟫_ℝ = 0 := by
    have h1 := Submodule.inner_right_of_mem_orthogonal (W.sub_mem hmemP hmemProj) horth_mem
    have hneg : W.starProjection vStar - vStar = -(vStar - W.starProjection vStar) := by abel
    rw [hneg, inner_neg_right, h1, neg_zero]
  have hpyth : ‖vProj - vStar‖ ^ 2 =
      ‖vProj - W.starProjection vStar‖ ^ 2 + ‖W.starProjection vStar - vStar‖ ^ 2 := by
    have hsplit : vProj - vStar =
        (vProj - W.starProjection vStar) + (W.starProjection vStar - vStar) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have htri : ‖vProj - W.starProjection vStar‖ ≤ κ * ‖vProj - vStar‖ := by
    calc ‖vProj - W.starProjection vStar‖
        = ‖W.starProjection (tdLambdaOp P γ lam r vProj) -
            W.starProjection (tdLambdaOp P γ lam r vStar)‖ := by rw [hproj, hfixLS]
      _ = ‖W.starProjection (tdLambdaOp P γ lam r vProj - tdLambdaOp P γ lam r vStar)‖ := by
          rw [map_sub]
      _ ≤ ‖W.starProjection‖ * ‖tdLambdaOp P γ lam r vProj - tdLambdaOp P γ lam r vStar‖ :=
          W.starProjection.le_opNorm _
      _ ≤ 1 * ‖tdLambdaOp P γ lam r vProj - tdLambdaOp P γ lam r vStar‖ := by
          gcongr; exact W.starProjection_norm_le
      _ = ‖tdLambdaOp P γ lam r vProj - tdLambdaOp P γ lam r vStar‖ := one_mul _
      _ ≤ κ * ‖vProj - vStar‖ := (td_lambda_contraction P hP hγ0 hγ1 hl0 hl1 r).1 vProj vStar
  have hsq : (1 - κ ^ 2) * ‖vProj - vStar‖ ^ 2 ≤ ‖W.starProjection vStar - vStar‖ ^ 2 := by
    have h1 : ‖vProj - W.starProjection vStar‖ ^ 2 ≤ κ ^ 2 * ‖vProj - vStar‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith
  have hrhs_nn : 0 ≤ (1 / Real.sqrt (1 - κ ^ 2)) * ‖W.starProjection vStar - vStar‖ := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt h1κ2.le]
  calc ‖vProj - vStar‖ ^ 2
      = (1 - κ ^ 2)⁻¹ * ((1 - κ ^ 2) * ‖vProj - vStar‖ ^ 2) := by
        field_simp [h1κ2.ne']
    _ ≤ (1 - κ ^ 2)⁻¹ * ‖W.starProjection vStar - vStar‖ ^ 2 := by gcongr

/-- **Optimality of the projected Bellman fixed point as `λ → 1⁻` (`15.07`, `[tsitsiklis1997]`).**
As `λ → 1⁻`, the contraction modulus `κ(γ, λ) → 0` and the projected fixed point `v_λ*` converges
in norm to the best `H`-approximation `Π v*` of the true value function `v*`.

This formalization differs from `[tsitsiklis1997]` by proving the limit `v_λ* → Π v*` directly on
arbitrary complete subspaces of arbitrary real Hilbert spaces. -/
@[main_result, cite tsitsiklis1997 "Section IV, λ → 1 optimality limit" (relation := adapted),
  nolint taxonomy]
theorem projected_bellman_lambda_one_optimal (W : Submodule ℝ H) [CompleteSpace W]
    (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : H)
    {vStar : H} (hfix : bellmanOp P γ r vStar = vStar)
    {vProj : ℝ → H}
    (hproj : ∀ lam ∈ Set.Ico (0 : ℝ) 1,
      W.starProjection (tdLambdaOp P γ lam r (vProj lam)) = vProj lam) :
    Tendsto vProj (𝓝[<] 1) (𝓝 (W.starProjection vStar)) := by
  have hκ_tend : Tendsto (fun lam : ℝ ↦ tdLambdaModulus γ lam) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ γ * (1 - lam) / (1 - γ * lam)) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      linarith
    have h0 : γ * (1 - 1) / (1 - γ * 1) = 0 := by simp
    simpa only [tdLambdaModulus, h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ lam in 𝓝[<] (1 : ℝ),
      ‖vProj lam - W.starProjection vStar‖ ≤
        tdLambdaModulus γ lam / Real.sqrt (1 - tdLambdaModulus γ lam ^ 2) *
          ‖W.starProjection vStar - vStar‖ := by
    have hev : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hev] with lam hlam
    obtain ⟨vS, hfixS, hfixLS, huniqS, _⟩ :=
      td_lambda_unique_fixed_point P hP hγ0 hγ1 hlam.1 hlam.2 r
    have hvs : vStar = vS := huniqS vStar hfix
    rw [hvs]
    have htri : ‖vProj lam - W.starProjection vS‖ ≤
        tdLambdaModulus γ lam * ‖vProj lam - vS‖ := by
      calc ‖vProj lam - W.starProjection vS‖
          = ‖W.starProjection (tdLambdaOp P γ lam r (vProj lam)) -
              W.starProjection (tdLambdaOp P γ lam r vS)‖ := by rw [hproj lam hlam, hfixLS]
        _ = ‖W.starProjection (tdLambdaOp P γ lam r (vProj lam) -
              tdLambdaOp P γ lam r vS)‖ := by rw [map_sub]
        _ ≤ ‖W.starProjection‖ * ‖tdLambdaOp P γ lam r (vProj lam) -
              tdLambdaOp P γ lam r vS‖ := W.starProjection.le_opNorm _
        _ ≤ 1 * ‖tdLambdaOp P γ lam r (vProj lam) - tdLambdaOp P γ lam r vS‖ := by
            gcongr; exact W.starProjection_norm_le
        _ = ‖tdLambdaOp P γ lam r (vProj lam) - tdLambdaOp P γ lam r vS‖ := one_mul _
        _ ≤ tdLambdaModulus γ lam * ‖vProj lam - vS‖ :=
            (td_lambda_contraction P hP hγ0 hγ1 hlam.1 hlam.2 r).1 (vProj lam) vS
    have herr := projected_bellman_error_bound W P hP hγ0 hγ1 hlam.1 hlam.2 r hfix (hproj lam hlam)
    rw [hvs] at herr
    have hκ0 := tdLambdaModulus_nonneg hγ0 hγ1 hlam.1 hlam.2.le
    calc ‖vProj lam - W.starProjection vS‖
        ≤ tdLambdaModulus γ lam * ‖vProj lam - vS‖ := htri
      _ ≤ tdLambdaModulus γ lam *
          ((1 / Real.sqrt (1 - tdLambdaModulus γ lam ^ 2)) *
            ‖W.starProjection vS - vS‖) := mul_le_mul_of_nonneg_left herr hκ0
      _ = tdLambdaModulus γ lam / Real.sqrt (1 - tdLambdaModulus γ lam ^ 2) *
          ‖W.starProjection vS - vS‖ := by ring
  have hrhs_tend : Tendsto
      (fun lam : ℝ ↦ tdLambdaModulus γ lam / Real.sqrt (1 - tdLambdaModulus γ lam ^ 2) *
        ‖W.starProjection vStar - vStar‖) (𝓝[<] 1) (𝓝 0) := by
    have hsq : Tendsto (fun lam : ℝ ↦ 1 - tdLambdaModulus γ lam ^ 2) (𝓝[<] 1) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hκ_tend.pow 2)
    have hrt : Tendsto (fun lam : ℝ ↦ Real.sqrt (1 - tdLambdaModulus γ lam ^ 2))
        (𝓝[<] 1) (𝓝 1) := by simpa using hsq.sqrt
    simpa using (hκ_tend.div hrt one_ne_zero).mul_const ‖W.starProjection vStar - vStar‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs_tend)

/-! ### `15.08`: Linear function approximation (`[tsitsiklis1997]`, `[bertsekas2000]`) -/

/-- **Coercivity and linear growth of the projected linear `TD(λ)` operator (`15.08`,
`[tsitsiklis1997]`).** Let `E` and `H` be real Hilbert spaces, `Φ : E →L[ℝ] H` a feature map with
`σ_min ‖θ‖ ≤ ‖Φ θ‖ ≤ σ_max ‖θ‖`, and `g(θ) = Φ.adjoint (Φ θ - tdLambdaOp P γ lam r (Φ θ))` the
negative expected linear `TD(λ)` semi-gradient. If `θ*` solves the projected normal equation
`g(θ*) = 0`, then:
1. `(1 - κ(γ, λ)) * σ_min² * ‖θ - θ*‖² ≤ ⟪g θ, θ - θ*⟫`;
2. `‖g θ‖ ≤ (1 + κ(γ, λ)) * σ_max² * ‖θ - θ*‖`.

This formalization differs from `[tsitsiklis1997]` by establishing coercivity and linear growth
for arbitrary real Hilbert parameter and value spaces without finite-dimensional matrix rank
assumptions. -/
@[main_result, cite tsitsiklis1997 "Lemma 7, negative definiteness of TD(λ) matrix"
  (relation := adapted), nolint taxonomy]
theorem lfa_projected_bellman_coercivity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Φ : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam σmin σmax : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hσmin : ∀ θ : E, σmin * ‖θ‖ ≤ ‖Φ θ‖) (hσmin0 : 0 ≤ σmin)
    (hσmax : ∀ θ : E, ‖Φ θ‖ ≤ σmax * ‖θ‖) (hσmax0 : 0 ≤ σmax)
    (r : H) {θStar : E}
    (hfix : Φ.adjoint (Φ θStar - tdLambdaOp P γ lam r (Φ θStar)) = 0) :
    let g : E → E := fun θ ↦ Φ.adjoint (Φ θ - tdLambdaOp P γ lam r (Φ θ))
    (∀ θ : E, (1 - tdLambdaModulus γ lam) * σmin ^ 2 * ‖θ - θStar‖ ^ 2 ≤
      ⟪g θ, θ - θStar⟫_ℝ) ∧
    (∀ θ : E, ‖g θ‖ ≤ (1 + tdLambdaModulus γ lam) * σmax ^ 2 * ‖θ - θStar‖) := by
  intro g
  have hdiff : ∀ θ : E, g θ =
      Φ.adjoint (Φ (θ - θStar) - γ • tdLambdaKernel P γ lam (Φ (θ - θStar))) := fun θ ↦ by
    have hg_sub : g θ = g θ - g θStar := by change g θ = g θ - Φ.adjoint _; rw [hfix, sub_zero]
    rw [hg_sub]
    dsimp only [g]
    rw [← map_sub]
    congr 1
    have hker := tdLambdaOp_sub_eq_kernel P hP hγ0 hγ1 hl0 hl1 r (Φ θ) (Φ θStar)
    calc (Φ θ - tdLambdaOp P γ lam r (Φ θ)) - (Φ θStar - tdLambdaOp P γ lam r (Φ θStar))
        = (Φ θ - Φ θStar) - (tdLambdaOp P γ lam r (Φ θ) - tdLambdaOp P γ lam r (Φ θStar)) := by
          abel
      _ = Φ (θ - θStar) - γ • tdLambdaKernel P γ lam (Φ (θ - θStar)) := by
          rw [hker, ← map_sub Φ]
  have hκ1 : tdLambdaModulus γ lam < 1 := tdLambdaModulus_lt_one hγ0 hγ1 hl0 hl1.le
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [hdiff θ, ContinuousLinearMap.adjoint_inner_left]
    have hco := td_lambda_operator_coercive P hP hγ0 hγ1 hl0 hl1 (Φ (θ - θStar))
    have hsq : σmin ^ 2 * ‖θ - θStar‖ ^ 2 ≤ ‖Φ (θ - θStar)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hσmin _) 2
    nlinarith [sub_nonneg.mpr hκ1.le]
  · rw [hdiff θ]
    have hΦn : ‖Φ‖ ≤ σmax := ContinuousLinearMap.opNorm_le_bound Φ hσmax0 hσmax
    have hΦan : ‖Φ.adjoint‖ ≤ σmax := by rwa [ContinuousLinearMap.adjoint.norm_map]
    have hkn : ‖γ • tdLambdaKernel P γ lam (Φ (θ - θStar))‖ ≤
        tdLambdaModulus γ lam * ‖Φ (θ - θStar)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hγ0]
      calc γ * ‖tdLambdaKernel P γ lam (Φ (θ - θStar))‖
          ≤ γ * (‖tdLambdaKernel P γ lam‖ * ‖Φ (θ - θStar)‖) := by
            gcongr; exact (tdLambdaKernel P γ lam).le_opNorm _
        _ ≤ γ * (((1 - lam) / (1 - γ * lam)) * ‖Φ (θ - θStar)‖) := by
            gcongr; exact norm_tdLambdaKernel_le P hP hγ0 hγ1 hl0 hl1
        _ = tdLambdaModulus γ lam * ‖Φ (θ - θStar)‖ := by dsimp only [tdLambdaModulus]; ring
    calc ‖Φ.adjoint (Φ (θ - θStar) - γ • tdLambdaKernel P γ lam (Φ (θ - θStar)))‖
        ≤ ‖Φ.adjoint‖ * ‖Φ (θ - θStar) - γ • tdLambdaKernel P γ lam (Φ (θ - θStar))‖ :=
          Φ.adjoint.le_opNorm _
      _ ≤ σmax * (‖Φ (θ - θStar)‖ + ‖γ • tdLambdaKernel P γ lam (Φ (θ - θStar))‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ σmax * ((1 + tdLambdaModulus γ lam) * ‖Φ (θ - θStar)‖) := by
          gcongr; linarith
      _ ≤ σmax * ((1 + tdLambdaModulus γ lam) * (σmax * ‖θ - θStar‖)) := by
          gcongr
          · linarith [tdLambdaModulus_nonneg hγ0 hγ1 hl0 hl1.le]
          · exact hσmax _
      _ = (1 + tdLambdaModulus γ lam) * σmax ^ 2 * ‖θ - θStar‖ := by ring

/-- **Existence, uniqueness, and sharp error bound for linear function approximation (`15.08`,
`[tsitsiklis1997]`).** For a bounded-below linear feature map `Φ : E →L[ℝ] H` between real Hilbert
spaces (`σ_min ‖θ‖ ≤ ‖Φ θ‖`, `σ_min > 0`), the range `W = LinearMap.range Φ.toLinearMap` is closed,
and there exists a unique parameter `θ_λ* ∈ E` solving the projected Bellman normal equation
`Φ.adjoint (Φ θ_λ* - tdLambdaOp P γ lam r (Φ θ_λ*)) = 0`, satisfying the sharp Pythagorean error
bound `‖Φ θ_λ* - v*‖ ≤ (1 / √(1 - κ(γ, λ)²)) * ‖Π v* - v*‖`.

This formalization differs from `[tsitsiklis1997]` by working on arbitrary real Hilbert spaces `E`
and `H` without finite-dimensional feature matrices. -/
@[main_result, cite tsitsiklis1997 "Theorem 1, LFA fixed point and error bound"
  (relation := adapted), nolint taxonomy]
theorem lfa_td_fixed_point_existence_and_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Φ : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam σmin : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hσmin : 0 < σmin) (hbd : ∀ θ : E, σmin * ‖θ‖ ≤ ‖Φ θ‖) (r : H)
    {vStar : H} (hfix : bellmanOp P γ r vStar = vStar) :
    let W : Submodule ℝ H := LinearMap.range Φ.toLinearMap
    haveI : CompleteSpace W := by
      have hWclosed : IsClosed (W : Set H) := by
        rw [← isSeqClosed_iff_isClosed]
        intro u v hu hlim
        choose θ hθ using hu
        have hθ' : ∀ k, Φ (θ k) = u k := hθ
        have hcauchy : CauchySeq θ := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (σmin * ε) (by positivity)
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [dist_eq_norm]
          have h1 : σmin * ‖θ m - θ n‖ ≤ ‖u m - u n‖ := by
            rw [← hθ' m, ← hθ' n, ← map_sub Φ]; exact hbd (θ m - θ n)
          have h2 : ‖u m - u n‖ < σmin * ε := by simpa only [dist_eq_norm] using hN m hm n hn
          nlinarith
        obtain ⟨θ0, hθ0⟩ := cauchySeq_tendsto_of_complete hcauchy
        refine ⟨θ0, ?_⟩
        exact tendsto_nhds_unique ((Φ.continuous.tendsto θ0).comp hθ0)
          (by simpa only [Function.comp_def, hθ'] using hlim)
      exact hWclosed.completeSpace_coe
    ∃ θStar : E,
      Φ.adjoint (Φ θStar - tdLambdaOp P γ lam r (Φ θStar)) = 0 ∧
      (∀ θ : E, Φ.adjoint (Φ θ - tdLambdaOp P γ lam r (Φ θ)) = 0 → θ = θStar) ∧
      ‖Φ θStar - vStar‖ ≤
        (1 / Real.sqrt (1 - tdLambdaModulus γ lam ^ 2)) * ‖W.starProjection vStar - vStar‖ := by
  intro W
  have : CompleteSpace W := by
    have hWclosed : IsClosed (W : Set H) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u v hu hlim
      choose θ hθ using hu
      have hθ' : ∀ k, Φ (θ k) = u k := hθ
      have hcauchy : CauchySeq θ := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (σmin * ε) (by positivity)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have h1 : σmin * ‖θ m - θ n‖ ≤ ‖u m - u n‖ := by
          rw [← hθ' m, ← hθ' n, ← map_sub Φ]; exact hbd (θ m - θ n)
        have h2 : ‖u m - u n‖ < σmin * ε := by simpa only [dist_eq_norm] using hN m hm n hn
        nlinarith
      obtain ⟨θ0, hθ0⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨θ0, ?_⟩
      exact tendsto_nhds_unique ((Φ.continuous.tendsto θ0).comp hθ0)
        (by simpa only [Function.comp_def, hθ'] using hlim)
    exact hWclosed.completeSpace_coe
  obtain ⟨_, vProj, hvmem, hvfix, _⟩ :=
    projected_bellman_contraction_and_fixed_point W P hP hγ0 hγ1 hl0 hl1 r
  obtain ⟨θStar, hθStar⟩ := hvmem
  have hθeq : Φ θStar = vProj := hθStar
  have hnorm_eq : Φ.adjoint (Φ θStar - tdLambdaOp P γ lam r (Φ θStar)) = 0 := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    have horth : tdLambdaOp P γ lam r (Φ θStar) -
        W.starProjection (tdLambdaOp P γ lam r (Φ θStar)) ∈ Wᗮ :=
      Submodule.sub_starProjection_mem_orthogonal _
    have hsub : Φ θStar - tdLambdaOp P γ lam r (Φ θStar) =
        -(tdLambdaOp P γ lam r (Φ θStar) - W.starProjection (tdLambdaOp P γ lam r (Φ θStar))) := by
      rw [hθeq, hvfix]; abel
    rw [hsub, inner_neg_left,
      Submodule.inner_left_of_mem_orthogonal (show Φ u ∈ W from ⟨u, rfl⟩) horth, neg_zero]
  have huniq : ∀ θ : E, Φ.adjoint (Φ θ - tdLambdaOp P γ lam r (Φ θ)) = 0 → θ = θStar := by
    intro θ hθ
    have hco := (lfa_projected_bellman_coercivity Φ P hP hγ0 hγ1 hl0 hl1
      hbd hσmin.le (fun z ↦ Φ.le_opNorm z) (norm_nonneg Φ) r hnorm_eq).1 θ
    dsimp only at hco
    rw [hθ, inner_zero_left] at hco
    have hpos : 0 < (1 - tdLambdaModulus γ lam) * σmin ^ 2 := by
      have := tdLambdaModulus_lt_one hγ0 hγ1 hl0 hl1.le
      positivity
    have h0 : ‖θ - θStar‖ = 0 := by
      by_contra hne
      have hgt : 0 < ‖θ - θStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact (mul_pos hpos (sq_pos_of_pos hgt)).not_ge hco
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have herr := projected_bellman_error_bound W P hP hγ0 hγ1 hl0 hl1 r hfix hvfix
  rw [← hθeq] at herr
  exact ⟨θStar, hnorm_eq, huniq, herr⟩

/-- **Almost-sure convergence of on-policy linear `TD(λ)` (`15.08`, `[tsitsiklis1997]`).**
On any complete real Hilbert parameter space `E` and value space `H`, let
`θ_{n+1} = θ_n + α_n • (Φ*(T_λ(Φ θ_n) - Φ θ_n) - ξ_n)` with Robbins–Monro step sizes
`α_n ≥ 0`, `∑ α_n = ∞`, `∑ α_n² < ∞`, and conditionally centered square-integrable noise `ξ_n`
satisfying `μ[‖ξ_n‖² | ℱ n] ≤ A + B ‖θ_n - θ*‖²`. Then `θ_n → θ*` almost surely.

This formalization differs from `[tsitsiklis1997]` by assuming martingale-difference noise directly
and invoking `OptimizationDynamics.robbinsMonro_almost_sure_convergence` on arbitrary real Hilbert
spaces. -/
@[main_result, cite tsitsiklis1997 "Theorem 1, on-policy TD(λ) convergence" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)]
theorem lfa_td_on_policy_almost_sure_convergence {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Φ : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {γ lam σmin σmax A B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hσmin_pos : 0 < σmin) (hσmin : ∀ θ : E, σmin * ‖θ‖ ≤ ‖Φ θ‖)
    (hσmax : ∀ θ : E, ‖Φ θ‖ ≤ σmax * ‖θ‖) (hσmax0 : 0 ≤ σmax)
    (r : H) {θStar : E} (hfix : Φ.adjoint (Φ θStar - tdLambdaOp P γ lam r (Φ θStar)) = 0)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hαs : ¬ Summable α) (hα2 : Summable fun n ↦ α n ^ 2)
    {θ ξ : ℕ → Ω → E} (hθm : StronglyAdapted ℱ θ) (hθ0 : MemLp (θ 0) 2 μ)
    (hupd : ∀ n ω, θ (n + 1) ω =
      θ n ω + α n • (Φ.adjoint (tdLambdaOp P γ lam r (Φ (θ n ω)) - Φ (θ n ω)) - ξ n ω))
    (hξ : ∀ n, MemLp (ξ n) 2 μ) (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ A + B * ‖θ n ω - θStar‖ ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ n ω) atTop (𝓝 θStar) := by
  let g : E → E := fun z ↦ Φ.adjoint (Φ z - tdLambdaOp P γ lam r (Φ z))
  have ⟨hco, hlip⟩ := lfa_projected_bellman_coercivity Φ P hP hγ0 hγ1 hl0 hl1
    hσmin hσmin_pos.le hσmax hσmax0 r hfix
  have hκpos : 0 < (1 - tdLambdaModulus γ lam) * σmin ^ 2 := by
    have := tdLambdaModulus_lt_one hγ0 hγ1 hl0 hl1.le
    positivity
  refine robbinsMonro_almost_sure_convergence (g := g) (xStar := θStar) hκpos hco hlip
    hα hαs hα2 hθm hθ0 (fun n ω ↦ ?_) hξ hmean hA hB hvar
  rw [hupd n ω]
  dsimp only [g]
  have hneg : Φ.adjoint (tdLambdaOp P γ lam r (Φ (θ n ω)) - Φ (θ n ω)) =
      -Φ.adjoint (Φ (θ n ω) - tdLambdaOp P γ lam r (Φ (θ n ω))) := by
    rw [← map_neg, neg_sub]
  rw [hneg]
  simp only [smul_add, smul_neg, sub_eq_add_neg, neg_add]

/-- **Off-policy linear TD divergence counterexample (`15.08`, `[tsitsiklis1997]`).**
On a concrete 2-state Markov chain `s ∈ {0, 1}` with deterministic transition `0 → 1 → 1`,
zero reward `r = 0`, discount `γ = 4 / 5`, linear feature `Φ(θ) = (θ, 2 θ)`, and off-policy
state weights `ν = (1, 1 / 4)`:
1. The projected TD(0) drift coefficient is strictly positive:
   `Φᵀ D_ν (γ P - I) Φ = (4 / 5) * 2 - 1 + (1 / 4) * (4 * (4 / 5) - 4) = 2 / 5 > 0`,
   so `⟪Φ θ, (I - γ P)(Φ θ)⟫_ν < 0` for every `θ ≠ 0`;
2. Consequently, for every step size `α > 0` and nonzero initialization `θ₀ ≠ 0`, deterministic
   semi-gradient TD(0) iterates `θ (n + 1) = θ n + α * (Φᵀ D_ν (γ P - I) Φ) * θ n` diverge
   exponentially (`‖θ n‖ → ∞`).

This formalization differs from `[tsitsiklis1997]` by presenting a minimal 2-state off-policy
divergence witness in closed form. -/
@[main_result, cite tsitsiklis1997 "Section III, off-policy TD divergence example"
  (relation := adapted), nolint taxonomy]
theorem lfa_off_policy_baird_divergence_counterexample :
    ∃ (φ : Fin 2 → ℝ) (ν : Fin 2 → ℝ) (γ c : ℝ),
      (∀ i, 0 < ν i) ∧ 0 < γ ∧ γ < 1 ∧ 0 < c ∧
      (∑ i : Fin 2, ν i * φ i * (γ * φ 1 - φ i)) = c ∧
      (∀ θ : ℝ, θ ≠ 0 →
        ∑ i : Fin 2, ν i * (φ i * θ) * ((φ i * θ) - γ * (φ 1 * θ)) < 0) ∧
      (∀ α θ₀ : ℝ, 0 < α → θ₀ ≠ 0 →
        let θ : ℕ → ℝ := fun n ↦ (1 + α * c) ^ n * θ₀
        (∀ n, θ (n + 1) = θ n + α * (∑ i : Fin 2, ν i * φ i * (γ * φ 1 - φ i)) * θ n) ∧
        Tendsto (fun n ↦ |θ n|) atTop atTop) := by
  let φ : Fin 2 → ℝ := ![1, 2]
  let ν : Fin 2 → ℝ := ![1, 1 / 4]
  let γ : ℝ := 4 / 5
  let c : ℝ := 2 / 5
  have hν_pos : ∀ i : Fin 2, 0 < ν i := fun i ↦ by fin_cases i <;> norm_num [ν]
  have hsum : ∑ i : Fin 2, ν i * φ i * (γ * φ 1 - φ i) = c := by
    simp only [Fin.sum_univ_two, φ, ν, γ, c, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨φ, ν, γ, c, hν_pos, by norm_num [γ], by norm_num [γ], by norm_num [c], hsum, ?_, ?_⟩
  · intro θ hθ
    have hval : ∑ i : Fin 2, ν i * (φ i * θ) * (φ i * θ - γ * (φ 1 * θ)) = -(c * θ ^ 2) := by
      simp only [Fin.sum_univ_two, φ, ν, γ, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hval]
    have : 0 < c * θ ^ 2 := by positivity
    linarith
  · intro α θ₀ hα hθ₀
    refine ⟨fun n ↦ ?_, ?_⟩
    · rw [hsum]; dsimp only; rw [pow_succ]; ring
    · have hgt : 1 < 1 + α * c := by nlinarith [show 0 < c by norm_num [c]]
      have hpow : Tendsto (fun n : ℕ ↦ (1 + α * c) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hgt
      have hrew : (fun n : ℕ ↦ |(1 + α * c) ^ n * θ₀|) =
          fun n : ℕ ↦ (1 + α * c) ^ n * |θ₀| := funext fun n ↦ by
        rw [abs_mul, abs_of_pos (pow_pos (by linarith) n)]
      rw [hrew]
      exact hpow.atTop_mul_const (abs_pos.mpr hθ₀)

end OptimizationDynamics.RL.ProjectedBellmanLFA
