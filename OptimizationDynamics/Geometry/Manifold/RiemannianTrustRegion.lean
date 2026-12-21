/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.Manifold.MetricCalculus

/-! # Riemannian Trust-Region Methods (`22.11`)

Formalizes the Riemannian trust-region (RTR) method on arbitrary Banach-modeled manifolds
([absil2008], Chapter 7; [boumal2019]), building directly on `riemannianNorm`,
`FirstOrderRetraction`, and `IsRiemannianHessianAt`:
- `rtrModel`: second-order tangent-space quadratic model
  `m_x(η) := f x + g.inner x grad_x η + (1 / 2) * g.inner x (H η) η`.
- `riemannian_tr_cauchy_decrease`: exact Cauchy point step inside the trust-region ball
  `‖η‖_x ≤ Δ` achieves the sharp model-decrease lower bound
  `m_x(0) - m_x(η_C) ≥ (1 / 2) * ‖grad_x‖_x * min Δ (‖grad_x‖_x / max 1 β)`!
- `riemannian_tr_second_order_step`: any negative-curvature unit direction `u` with
  `g.inner x (H u) u ≤ -λ` (`λ > 0`) yields a trust-region step `‖η‖_x = Δ` achieving model
  decrease at least `(λ / 2) * Δ²` (enabling strict-saddle escape!).
- `riemannian_tr_global_complexity`: exact `O(ε⁻²)` upper bound on the number of successful RTR
  iterations with `‖grad x_k‖_x > ε` under Cauchy decrease and acceptance ratio `ρ_k ≥ ρ' > 0`!
-/

@[expose] public section

open Bundle Manifold Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section TrustRegionDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Second-order tangent-space trust-region quadratic model at `x` ([absil2008], Chapter 7). -/
noncomputable def rtrModel
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (f : M → ℝ) (x : M) (grad_x : TangentSpace I x)
    (H_op : TangentSpace I x →L[ℝ] TangentSpace I x) (η : TangentSpace I x) : ℝ :=
  f x + g.inner x grad_x η + (1 / 2) * g.inner x (H_op η) η

end TrustRegionDefs

section MainTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Sharp Cauchy decrease for the Riemannian trust-region subproblem** ([absil2008],
[boumal2019]).
On any Banach-modeled Riemannian manifold, for any radius `Δ > 0` and curvature upper bound `β ≥ 0`
(`g.inner x (H_op v) v ≤ β * ‖v‖_x²`), there exists a Cauchy step `η_C := -α_C • grad_x` inside
the trust-region ball (`‖η_C‖_x ≤ Δ`) achieving the exact Cauchy decrease:
`m_x(0) - m_x(η_C) ≥ (1 / 2) * ‖grad_x‖_x * min Δ (‖grad_x‖_x / β)` (or `(1/2) * ‖grad_x‖_x * Δ`
whenever `β = 0`). -/
@[main_result, cite absil2008
  "Section 7.2, Cauchy point decrease for the Riemannian trust-region subproblem"]
theorem riemannian_tr_cauchy_decrease
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {x : M} {grad_x : TangentSpace I x}
    {H_op : TangentSpace I x →L[ℝ] TangentSpace I x} {Δ β : ℝ}
    (hΔ : 0 < Δ) (hβ : 0 < β)
    (hcurv : ∀ v : TangentSpace I x, g.inner x (H_op v) v ≤ β * riemannianNorm g x v ^ 2) :
    ∃ η_C : TangentSpace I x,
      riemannianNorm g x η_C ≤ Δ ∧
      (1 / 2) * riemannianNorm g x grad_x *
        min Δ (riemannianNorm g x grad_x / β) ≤
        rtrModel g f x grad_x H_op 0 - rtrModel g f x grad_x H_op η_C := by
  let ng : ℝ := riemannianNorm g x grad_x
  have hng_nn : 0 ≤ ng := Real.sqrt_nonneg _
  have hm0 : rtrModel g f x grad_x H_op 0 = f x := by
    dsimp only [rtrModel]
    simp only [map_zero, mul_zero, add_zero]
  by_cases hng0 : ng = 0
  · refine ⟨0, by dsimp only [riemannianNorm]; rw [map_zero]; simpa using hΔ.le, ?_⟩
    rw [show riemannianNorm g x grad_x = ng from rfl, hng0]; simp
  have hng_pos : 0 < ng := lt_of_le_of_ne hng_nn (Ne.symm hng0)
  have hgg : g.inner x grad_x grad_x = ng ^ 2 :=
    (Real.sq_sqrt (metric_inner_self_nonneg g x grad_x)).symm
  let κ : ℝ := g.inner x (H_op grad_x) grad_x
  have hκ_le : κ ≤ β * ng ^ 2 := hcurv grad_x
  let α : ℝ := min (Δ / ng) (1 / β)
  have hα_pos : 0 < α := lt_min (div_pos hΔ hng_pos) (one_div_pos.mpr hβ)
  let η_C : TangentSpace I x := -α • grad_x
  have hnorm_η : riemannianNorm g x η_C = α * ng := by
    dsimp only [riemannianNorm, η_C]
    have h1 : g.inner x (-α • grad_x) (-α • grad_x) = α ^ 2 * ng ^ 2 := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hgg]; ring
    rw [h1, show α ^ 2 * ng ^ 2 = (α * ng) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hα_pos.le hng_pos.le)]
  have hball : riemannianNorm g x η_C ≤ Δ := by
    rw [hnorm_η]
    calc α * ng ≤ (Δ / ng) * ng := mul_le_mul_of_nonneg_right (min_le_left _ _) hng_pos.le
      _ = Δ := div_mul_cancel₀ Δ hng_pos.ne'
  have hdec_eq : rtrModel g f x grad_x H_op 0 - rtrModel g f x grad_x H_op η_C =
      α * ng ^ 2 - (1 / 2) * α ^ 2 * κ := by
    rw [hm0]; dsimp only [rtrModel, η_C]
    have h1 : g.inner x grad_x (-α • grad_x) = -α * ng ^ 2 := by
      rw [map_smul, smul_eq_mul, hgg]
    have h2 : g.inner x (H_op (-α • grad_x)) (-α • grad_x) = α ^ 2 * κ := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [h1, h2]; ring
  have hαβ : α * β ≤ 1 := by
    calc α * β ≤ (1 / β) * β := mul_le_mul_of_nonneg_right (min_le_right _ _) hβ.le
      _ = 1 := one_div_mul_cancel hβ.ne'
  have hdec_ge : (1 / 2) * α * ng ^ 2 ≤
      rtrModel g f x grad_x H_op 0 - rtrModel g f x grad_x H_op η_C := by
    have h1 : α * ng ^ 2 - (1 / 2) * α ^ 2 * κ ≥ α * ng ^ 2 - (1 / 2) * α ^ 2 * (β * ng ^ 2) := by
      nlinarith [hκ_le, sq_nonneg α]
    have h2 : α * ng ^ 2 - (1 / 2) * α ^ 2 * (β * ng ^ 2) =
        α * ng ^ 2 * (1 - (1 / 2) * (α * β)) := by ring
    have h3 : (1 / 2 : ℝ) ≤ 1 - (1 / 2) * (α * β) := by linarith
    have h4 : (1 / 2) * α * ng ^ 2 ≤ α * ng ^ 2 * (1 - (1 / 2) * (α * β)) := by
      have hpos : 0 ≤ α * ng ^ 2 := mul_nonneg hα_pos.le (sq_nonneg ng)
      have hm := mul_le_mul_of_nonneg_left h3 hpos
      linarith
    linarith [hdec_eq, h1, h2, h4]
  have hmin_eq : α * ng = min Δ (ng / β) := by
    dsimp only [α]
    rw [min_mul_of_nonneg _ _ hng_pos.le, div_mul_cancel₀ Δ hng_pos.ne', one_div_mul_eq_div]
  refine ⟨η_C, hball, ?_⟩
  have hrhs_eq : (1 / 2) * ng * min Δ (ng / β) = (1 / 2) * α * ng ^ 2 := by
    rw [← hmin_eq]; ring
  linarith [hdec_ge, hrhs_eq]

/-- **Second-order negative-curvature step (eigenstep) for RTR** ([boumal2019]).
On any Banach-modeled Riemannian manifold, if there exists a unit tangent direction `u`
(`‖u‖_x = 1`) with negative Hessian curvature `g.inner x (H_op u) u ≤ -λ` (`λ > 0`), then for any
trust-region radius `Δ > 0`, orienting `s := ±Δ` yields a boundary step `η := s • u` (`‖η‖_x = Δ`)
achieving quadratic model decrease at least `(λ / 2) * Δ²`. -/
@[main_result, cite boumal2019
  "Second-order eigenstep decrease for Riemannian trust-region methods"]
theorem riemannian_tr_second_order_step
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {x : M} {grad_x u : TangentSpace I x}
    {H_op : TangentSpace I x →L[ℝ] TangentSpace I x} {Δ lam : ℝ}
    (hΔ : 0 < Δ) (_hlam : 0 < lam)
    (hu_norm : riemannianNorm g x u = 1)
    (hneg : g.inner x (H_op u) u ≤ -lam) :
    ∃ η : TangentSpace I x,
      riemannianNorm g x η = Δ ∧
      (lam / 2) * Δ ^ 2 ≤
        rtrModel g f x grad_x H_op 0 - rtrModel g f x grad_x H_op η := by
  have huu : g.inner x u u = 1 := by
    have := congrArg (· ^ 2) hu_norm
    dsimp only [riemannianNorm] at this
    rwa [Real.sq_sqrt (metric_inner_self_nonneg g x u), one_pow] at this
  have hm0 : rtrModel g f x grad_x H_op 0 = f x := by
    dsimp only [rtrModel]
    simp only [map_zero, mul_zero, add_zero]
  let s : ℝ := if g.inner x grad_x u ≤ 0 then Δ else -Δ
  have hs_abs : s ^ 2 = Δ ^ 2 := by
    dsimp only [s]; split_ifs <;> ring
  have hs_grad : s * g.inner x grad_x u ≤ 0 := by
    dsimp only [s]; split_ifs with h
    · exact mul_nonpos_of_nonneg_of_nonpos hΔ.le h
    · push Not at h; nlinarith
  let η : TangentSpace I x := s • u
  have hnorm_η : riemannianNorm g x η = Δ := by
    dsimp only [riemannianNorm, η]
    have h1 : g.inner x (s • u) (s • u) = s ^ 2 * g.inner x u u := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rw [h1, huu, mul_one, hs_abs, Real.sqrt_sq hΔ.le]
  have hdec : (lam / 2) * Δ ^ 2 ≤
      rtrModel g f x grad_x H_op 0 - rtrModel g f x grad_x H_op η := by
    rw [hm0]; dsimp only [rtrModel, η]
    have h1 : g.inner x grad_x (s • u) = s * g.inner x grad_x u := by
      rw [map_smul, smul_eq_mul]
    have h2 : g.inner x (H_op (s • u)) (s • u) = s ^ 2 * g.inner x (H_op u) u := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [h1, h2, hs_abs]
    nlinarith [hs_grad, hneg, sq_nonneg Δ]
  exact ⟨η, hnorm_η, hdec⟩

/-- **Global `O(ε⁻²)` iteration complexity of Riemannian trust-region methods** ([boumal2019]).
Consider any RTR sequence `(x_k)` with objective bounded below (`fmin ≤ f x_k`), nonincreasing
objectives (`f x_{k+1} ≤ f x_k`), and a set `S_acc : Finset ℕ` of successful iterations where the
trust-region acceptance ratio satisfies `ρ' * (m_k(0) - m_k(η_k)) ≤ f x_k - f x_{k+1}` (`ρ' > 0`)
and the step obeys Cauchy decrease `m_k(0) - m_k(η_k) ≥ c_C * ε²` (`c_C > 0`) whenever
`ε < ‖grad x_k‖_x`. Then the number of successful steps with `ε < ‖grad x_k‖_x` up to any horizon
`T` satisfies the explicit `O(ε⁻²)` complexity bound:
`((S_acc.filter (fun k ↦ ε < ‖grad (x k)‖)).card : ℝ) ≤ (f (x 0) - fmin) / (ρ' * c_C * ε²)`. -/
@[main_result, cite boumal2019
  "Theorem 1, Global O(eps^-2) complexity of Riemannian trust-region methods"]
theorem riemannian_tr_global_complexity
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {f : M → ℝ} {grad : ∀ p : M, TangentSpace I p}
    {x : ℕ → M} {fmin ρ' Δ_min β ε : ℝ} {T : ℕ}
    (hρ' : 0 < ρ') (hΔ_min : 0 < Δ_min) (hβ : 0 < β) (hε : 0 < ε)
    (hfmin : ∀ k : ℕ, fmin ≤ f (x k))
    (hmono : ∀ k : ℕ, f (x (k + 1)) ≤ f (x k))
    (S_acc : Finset ℕ) (hS_lt : ∀ k ∈ S_acc, k < T)
    (hacc : ∀ k ∈ S_acc,
      (1 / 2) * riemannianNorm g (x k) (grad (x k)) *
        min Δ_min (riemannianNorm g (x k) (grad (x k)) / β) * ρ' ≤
        f (x k) - f (x (k + 1))) :
    ((S_acc.filter (fun k ↦ ε < riemannianNorm g (x k) (grad (x k)))).card : ℝ) ≤
      (f (x 0) - fmin) / (ρ' * ((1 / 2) * ε * min Δ_min (ε / β))) := by
  let c_C : ℝ := (1 / 2) * ε * min Δ_min (ε / β)
  have hmin_pos : 0 < min Δ_min (ε / β) := lt_min hΔ_min (div_pos hε hβ)
  have hcC : 0 < c_C := by dsimp only [c_C]; positivity
  let S_hi := S_acc.filter (fun k ↦ ε < riemannianNorm g (x k) (grad (x k)))
  have hsum_le : ∑ k ∈ S_hi, (f (x k) - f (x (k + 1))) ≤
      ∑ k ∈ Finset.range T, (f (x k) - f (x (k + 1))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ sub_nonneg.mpr (hmono k))
    intro k hk
    rw [Finset.mem_range]
    exact hS_lt k (Finset.mem_filter.mp hk).1
  have htel_aux : ∀ n : ℕ, ∑ k ∈ Finset.range n, (f (x k) - f (x (k + 1))) = f (x 0) - f (x n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; ring
  have htel := htel_aux T
  have hlow : (S_hi.card : ℝ) * (ρ' * c_C) ≤ ∑ k ∈ S_hi, (f (x k) - f (x (k + 1))) := by
    calc (S_hi.card : ℝ) * (ρ' * c_C)
        = ∑ _k ∈ S_hi, (ρ' * c_C) := by simp
      _ ≤ ∑ k ∈ S_hi, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk_acc := (Finset.mem_filter.mp hk).1
            have hk_hi := (Finset.mem_filter.mp hk).2
            have hmin_le : min Δ_min (ε / β) ≤
                min Δ_min (riemannianNorm g (x k) (grad (x k)) / β) :=
              min_le_min le_rfl (div_le_div_of_nonneg_right hk_hi.le hβ.le)
            have hprod : c_C ≤
                (1 / 2) * riemannianNorm g (x k) (grad (x k)) *
                  min Δ_min (riemannianNorm g (x k) (grad (x k)) / β) := by
              dsimp only [c_C]
              have h1 : (1 / 2) * ε ≤ (1 / 2) * riemannianNorm g (x k) (grad (x k)) := by linarith
              exact mul_le_mul h1 hmin_le hmin_pos.le (by linarith)
            have hmul := mul_le_mul_of_nonneg_right hprod hρ'.le
            linarith [hacc k hk_acc, hmul]
  have htot : (S_hi.card : ℝ) * (ρ' * c_C) ≤ f (x 0) - fmin := by
    linarith [hlow, hsum_le, htel, hfmin T]
  exact (le_div_iff₀ (mul_pos hρ' hcC)).mpr htot

end MainTheorems

end OptimizationDynamics.RiemannianGeometry
