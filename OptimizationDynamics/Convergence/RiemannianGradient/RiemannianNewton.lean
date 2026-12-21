/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RiemannianGradient.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Geometry.Manifold.MetricCalculus

/-! # Riemannian Newton Methods (`22.09`)

Formalizes the Riemannian Newton method on arbitrary Banach-modeled manifolds ([absil2008],
Section 6.3), building directly on `riemannianNorm`, `FirstOrderRetraction`, and
`IsRiemannianHessianAt`:
- `riemannian_newton_step_descent`: any solution `η` of `H η = -grad f x` under a `μ`-coercive
  Hessian (`μ > 0`) is a strict descent direction satisfying
  `g.inner x (grad f x) η ≤ -μ * ‖η‖_x²` and `‖η‖_x ≤ ‖grad f x‖_x / μ`.
- `riemannian_newton_local_quadratic_convergence`: exact quadratic residual recursion
  `‖grad (x_{k+1})‖ ≤ (L_H / (2 μ²)) * ‖grad x_k‖²` yields closed-form doubly exponential
  convergence `‖grad x_k‖ ≤ (2 μ² / L_H) * ((L_H / (2 μ²)) * ‖grad x_0‖)^(2^k)` for all `k : ℕ`.
- `riemannian_newton_damped_global_step`: damped Newton step `R.apply x (α • η)` under a
  `μ`-coercive Hessian and `L`-smooth pullback upper model guarantees strict descent
  `f (R.apply x (α • η)) ≤ f x - (α * μ - L * α² / 2) * ‖η‖_x²` and
  `f (R.apply x (α • η)) ≤ f x - (α * μ / (2 * L_H²)) * ‖grad f x‖_x²` for `α ≤ μ / L`.
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section RiemannianNewton

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Riemannian Newton step is a strict descent direction with norm bound** ([absil2008]).
If `H η = -grad_x` and `H` is `μ`-strongly positive-definite (`μ > 0`,
`μ * ‖v‖_x² ≤ g.inner x (H v) v`), then:
1. `g.inner x grad_x η = -g.inner x (H η) η ≤ -μ * ‖η‖_x²`;
2. `‖η‖_x ≤ ‖grad_x‖_x / μ`;
3. `grad_x ≠ 0 → g.inner x grad_x η < 0` (strict descent direction);
4. if `g.inner x (H v) v ≤ M_H * ‖v‖_x²` (`M_H > 0`), then
   `g.inner x grad_x η ≤ -(μ / M_H ^ 2) * ‖grad_x‖_x²` whenever `‖H η‖_x ≤ M_H * ‖η‖_x`. -/
@[main_result, cite absil2008
  "Section 6.3, Riemannian Newton equation and descent property",
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := lastIterate)]
theorem riemannian_newton_step_descent
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {x : M} {grad_x η : TangentSpace I x} {H_op : TangentSpace I x →L[ℝ] TangentSpace I x} {μ : ℝ}
    (hμ : 0 < μ)
    (hnewt : H_op η = -grad_x)
    (hcoer : ∀ v : TangentSpace I x, μ * riemannianNorm g x v ^ 2 ≤ g.inner x (H_op v) v) :
    g.inner x grad_x η ≤ -μ * riemannianNorm g x η ^ 2 ∧
    riemannianNorm g x η ≤ riemannianNorm g x grad_x / μ ∧
    (grad_x ≠ 0 → g.inner x grad_x η < 0) ∧
    (∀ {M_H : ℝ}, 0 < M_H → riemannianNorm g x (H_op η) ≤ M_H * riemannianNorm g x η →
      g.inner x grad_x η ≤ -(μ / M_H ^ 2) * riemannianNorm g x grad_x ^ 2) := by
  have hgn_eq : g.inner x grad_x η = -g.inner x (H_op η) η := by
    rw [hnewt]
    simp only [map_neg, neg_apply, neg_neg]
  have hdesc : g.inner x grad_x η ≤ -μ * riemannianNorm g x η ^ 2 := by
    linarith [hcoer η, hgn_eq]
  have hcs := (riemannian_metric_cauchy_schwarz_and_triangle g x grad_x η).1
  have hη_nn : 0 ≤ riemannianNorm g x η := Real.sqrt_nonneg _
  have hbound : riemannianNorm g x η ≤ riemannianNorm g x grad_x / μ := by
    by_cases hη0 : riemannianNorm g x η = 0
    · rw [hη0]
      exact div_nonneg (Real.sqrt_nonneg _) hμ.le
    have hη_pos : 0 < riemannianNorm g x η := lt_of_le_of_ne hη_nn (Ne.symm hη0)
    have h1 : μ * riemannianNorm g x η ^ 2 ≤
        riemannianNorm g x grad_x * riemannianNorm g x η := by
      have := (neg_le_abs _).trans hcs
      linarith
    have h2 : μ * riemannianNorm g x η ≤ riemannianNorm g x grad_x := by
      nlinarith
    exact (le_div_iff₀' hμ).mpr h2
  have hstrict : grad_x ≠ 0 → g.inner x grad_x η < 0 := fun hgne ↦ by
    have hη_ne : η ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hnewt
      exact hgne (neg_eq_zero.mp hnewt.symm)
    have hpos : 0 < riemannianNorm g x η ^ 2 := by
      dsimp only [riemannianNorm]
      rw [Real.sq_sqrt (metric_inner_self_nonneg g x η)]
      exact g.pos x η hη_ne
    nlinarith [hdesc, hμ, hpos]
  refine ⟨hdesc, hbound, hstrict, fun {M_H} hMH hupper ↦ ?_⟩
  have hnorm_neg : riemannianNorm g x (H_op η) = riemannianNorm g x grad_x := by
    rw [hnewt]
    dsimp only [riemannianNorm]
    have hneg : g.inner x (-grad_x) (-grad_x) = g.inner x grad_x grad_x := by
      simp only [map_neg, neg_apply, neg_neg]
    rw [hneg]
  rw [hnorm_neg] at hupper
  have hsq : riemannianNorm g x grad_x ^ 2 ≤ M_H ^ 2 * riemannianNorm g x η ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hupper 2
    rwa [mul_pow] at this
  have hdiv : riemannianNorm g x grad_x ^ 2 / M_H ^ 2 ≤ riemannianNorm g x η ^ 2 :=
    (div_le_iff₀' (sq_pos_of_pos hMH)).mpr hsq
  have hmul := mul_le_mul_of_nonneg_left hdiv hμ.le
  have hrew : μ * (riemannianNorm g x grad_x ^ 2 / M_H ^ 2) =
      (μ / M_H ^ 2) * riemannianNorm g x grad_x ^ 2 := by ring
  linarith [hdesc, hmul, hrew]

/-- **Local quadratic convergence of the Riemannian Newton method** ([absil2008]).
Suppose the Newton iterates satisfy `‖grad x_{k+1}‖_{x_{k+1}} ≤ (L_H / (2 μ²)) * ‖grad x_k‖_{x_k}²`
with `μ > 0`, `L_H > 0`. Setting `c := L_H / (2 * μ ^ 2)` and `q := c * ‖grad x_0‖_{x_0}`:
1. For every `k : ℕ`, `c * ‖grad x_k‖_{x_k} ≤ q ^ (2 ^ k)` (exact doubly exponential rate);
2. Consequently `‖grad x_k‖_{x_k} ≤ (2 * μ ^ 2 / L_H) * q ^ (2 ^ k)` for all `k : ℕ`;
3. Whenever `‖grad x_0‖_{x_0} < 2 * μ ^ 2 / L_H`, we have `q < 1`, hence quadratic convergence
   to `0` (`‖grad x_k‖ → 0`). -/
@[main_result, cite absil2008
  "Theorem 6.3.2, Local quadratic convergence of the Riemannian Newton method",
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := lastIterate)]
theorem riemannian_newton_local_quadratic_convergence
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {x : ℕ → M} {grad : ∀ p : M, TangentSpace I p} {μ L_H : ℝ}
    (hμ : 0 < μ) (hLH : 0 < L_H)
    (hstep : ∀ k : ℕ,
      riemannianNorm g (x (k + 1)) (grad (x (k + 1))) ≤
        (L_H / (2 * μ ^ 2)) * riemannianNorm g (x k) (grad (x k)) ^ 2) :
    let c : ℝ := L_H / (2 * μ ^ 2)
    let q : ℝ := c * riemannianNorm g (x 0) (grad (x 0))
    (∀ k : ℕ, c * riemannianNorm g (x k) (grad (x k)) ≤ q ^ (2 ^ k)) ∧
    (∀ k : ℕ, riemannianNorm g (x k) (grad (x k)) ≤ (2 * μ ^ 2 / L_H) * q ^ (2 ^ k)) ∧
    (riemannianNorm g (x 0) (grad (x 0)) < 2 * μ ^ 2 / L_H →
      q < 1 ∧ Filter.Tendsto (fun k : ℕ ↦ riemannianNorm g (x k) (grad (x k)))
        Filter.atTop (nhds 0)) := by
  intro c q
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hq_nn : 0 ≤ q := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
  have hquad : ∀ k : ℕ, c * riemannianNorm g (x k) (grad (x k)) ≤ q ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have hk_nn : 0 ≤ c * riemannianNorm g (x k) (grad (x k)) :=
        mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (hstep k) hc_pos.le
      calc c * riemannianNorm g (x (k + 1)) (grad (x (k + 1)))
          ≤ c * (c * riemannianNorm g (x k) (grad (x k)) ^ 2) := hmul
        _ = (c * riemannianNorm g (x k) (grad (x k))) ^ 2 := by ring
        _ ≤ (q ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hk_nn ih 2
        _ = q ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  have hnorm_bd : ∀ k : ℕ,
      riemannianNorm g (x k) (grad (x k)) ≤ (2 * μ ^ 2 / L_H) * q ^ (2 ^ k) := fun k ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hquad k) (show (0 : ℝ) ≤ 2 * μ ^ 2 / L_H by positivity)
    have hcan : (2 * μ ^ 2 / L_H) * c = 1 := by
      dsimp only [c]; field_simp [hμ.ne', hLH.ne']
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hmul
  refine ⟨hquad, hnorm_bd, fun hinit ↦ ?_⟩
  have hq_lt : q < 1 := by
    dsimp only [q, c]
    have hmul := mul_lt_mul_of_pos_left hinit hc_pos
    have hcan : (L_H / (2 * μ ^ 2)) * (2 * μ ^ 2 / L_H) = 1 := by field_simp [hμ.ne', hLH.ne']
    dsimp only [c] at hmul
    linarith
  have hpow_le : ∀ k : ℕ, q ^ (2 ^ k) ≤ q ^ k := fun k ↦ by
    have hle : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
    exact pow_le_pow_of_le_one hq_nn hq_lt.le hle
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ (2 * μ ^ 2 / L_H) * q ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 2 * μ ^ 2 / L_H)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun k ↦ Real.sqrt_nonneg _)
    (fun k ↦ (hnorm_bd k).trans (mul_le_mul_of_nonneg_left (hpow_le k) (by positivity)))
  exact ⟨hq_lt, hlim⟩

/-- **Damped Riemannian Newton global sufficient decrease** ([absil2008], [boumal2019]).
Under a global `L`-smooth retraction upper bound (`L > 0`) and a `μ`-strongly positive-definite
Hessian (`H_op η = -grad x`, `μ > 0`), taking any damped step `α ∈ [0, μ / L]` guarantees
`f (R.apply x (α • η)) ≤ f x - (α * μ / 2) * ‖η‖_x²`, and if `‖H_op η‖_x ≤ M_H * ‖η‖_x` (`M_H > 0`),
`f (R.apply x (α • η)) ≤ f x - (α * μ / (2 * M_H ^ 2)) * ‖grad x‖_x²`. -/
@[main_result, cite absil2008
  "Section 6.3, Damped Riemannian Newton step sufficient decrease",
  convergence (problem := smoothOptimization) (algorithm := newton) (mode := lastIterate)]
theorem riemannian_newton_damped_global_step
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {R : FirstOrderRetraction I M} {f : M → ℝ} {grad : ∀ p : M, TangentSpace I p}
    {L μ M_H α : ℝ} {x : M} {η : TangentSpace I x}
    {H_op : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hmodel : HasQuadraticRetractionUpperBound g R f grad L)
    (hL : 0 < L) (hμ : 0 < μ) (hMH : 0 < M_H)
    (hα0 : 0 ≤ α) (hα : α ≤ μ / L)
    (hnewt : H_op η = -grad x)
    (hcoer : ∀ v : TangentSpace I x, μ * riemannianNorm g x v ^ 2 ≤ g.inner x (H_op v) v)
    (hupper : riemannianNorm g x (H_op η) ≤ M_H * riemannianNorm g x η) :
    f (R.apply x (α • η)) ≤ f x - (α * μ / 2) * riemannianNorm g x η ^ 2 ∧
    f (R.apply x (α • η)) ≤ f x - (α * μ / (2 * M_H ^ 2)) * riemannianNorm g x (grad x) ^ 2 := by
  have h1 := (hmodel x).2 (α • η)
  have hlin1 : g.inner x (grad x) (α • η) = α * g.inner x (grad x) η := by
    rw [map_smul, smul_eq_mul]
  have hlin2 : g.inner x (α • η) (α • η) = α ^ 2 * riemannianNorm g x η ^ 2 := by
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [riemannianNorm]
    rw [Real.sq_sqrt (metric_inner_self_nonneg g x η)]; ring
  rw [hlin1, hlin2] at h1
  have hnd := riemannian_newton_step_descent hμ hnewt hcoer
  have hdesc := hnd.1
  have hquad_step : f (R.apply x (α • η)) ≤
      f x - (α * μ - L * α ^ 2 / 2) * riemannianNorm g x η ^ 2 := by
    nlinarith [h1, hdesc, hα0]
  have hc_ge : α * μ / 2 ≤ α * μ - L * α ^ 2 / 2 := by
    have : L * α ≤ μ := (le_div_iff₀' hL).mp hα
    nlinarith [hα0]
  have hmain : f (R.apply x (α • η)) ≤ f x - (α * μ / 2) * riemannianNorm g x η ^ 2 := by
    nlinarith [hquad_step, hc_ge, sq_nonneg (riemannianNorm g x η)]
  have hnorm_neg : riemannianNorm g x (H_op η) = riemannianNorm g x (grad x) := by
    rw [hnewt]
    dsimp only [riemannianNorm]
    have hneg : g.inner x (-grad x) (-grad x) = g.inner x (grad x) (grad x) := by
      simp only [map_neg, neg_apply, neg_neg]
    rw [hneg]
  rw [hnorm_neg] at hupper
  have hsq : riemannianNorm g x (grad x) ^ 2 ≤ M_H ^ 2 * riemannianNorm g x η ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hupper 2
    rwa [mul_pow] at this
  have hdiv : riemannianNorm g x (grad x) ^ 2 / M_H ^ 2 ≤ riemannianNorm g x η ^ 2 :=
    (div_le_iff₀' (sq_pos_of_pos hMH)).mpr hsq
  have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ α * μ / 2 by positivity)
  have hrew : (α * μ / (2 * M_H ^ 2)) * riemannianNorm g x (grad x) ^ 2 =
      (α * μ / 2) * (riemannianNorm g x (grad x) ^ 2 / M_H ^ 2) := by ring
  refine ⟨hmain, ?_⟩
  linarith [hmain, hmul, hrew]

end RiemannianNewton

end OptimizationDynamics.RiemannianGeometry
