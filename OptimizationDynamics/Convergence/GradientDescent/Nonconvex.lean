/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.Recurrence

/-!
# Smooth nonconvex gradient descent

A global Lipschitz bound on the gradient gives a summable squared residual and
a best-iterate bound. The PL inequality also gives geometric objective decay.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {F : H → H} {η μ fmin : ℝ} {L : NNReal}

private theorem gradientDescent_descent (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hη : 0 < η) (hstep : η * L ≤ 1) (x₀ : H) (n : ℕ) :
    f ((gradientStep η F)^[n + 1] x₀) - fmin ≤
      f ((gradientStep η F)^[n] x₀) - fmin - η / 2 * ‖F ((gradientStep η F)^[n] x₀)‖ ^ 2 := by
  rw [Function.iterate_succ_apply']
  have hd := gradientStep_objective_le (x := (gradientStep η F)^[n] x₀) (η := η) hF hL
  have hcoeff : η / 2 ≤ η - (L : ℝ) * η ^ 2 / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hstep hη.le]
  linarith only [hd, mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖F ((gradientStep η F)^[n] x₀)‖)]

/-- **Square summability of gradient descent residuals.** Under the standard constant
step bound, the sum of squared gradient norms is finite. This is the infinite-horizon
form of the telescoping descent estimate in [nesterov2018], Section 1.2.3. -/
@[main_result, cite nesterov2018 "Section 1.2.3, the gradient method"
  (relation := generalizes),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Summable squared gradients")]
theorem gradientDescent_gradient_norm_sq_summable (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hη : 0 < η) (hstep : η * L ≤ 1)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : H) :
    Summable (fun n ↦ ‖F ((gradientStep η F)^[n] x₀)‖ ^ 2) :=
  summable_of_le_sub_mul (V := fun n ↦ f ((gradientStep η F)^[n] x₀) - fmin)
    (half_pos hη) (fun _ ↦ sub_nonneg.mpr (hlower _))
    (fun _ ↦ sq_nonneg _) (gradientDescent_descent hF hL hη hstep x₀)

/-- **Best gradient norm.** Some iterate before `T` has squared gradient norm at most
`2(f(x₀)-fmin)/(η T)`. See [nesterov2018], Section 1.2.3, for the standard descent bound. -/
@[main_result, cite nesterov2018 "Section 1.2.3, the gradient method" (relation := generalizes),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := bestIterate)
    (rate := "O(1/T) squared gradient norm")]
theorem gradientDescent_best_gradient_norm_sq_le (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hη : 0 < η) (hstep : η * L ≤ 1)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : H) {T : ℕ} (hT : 0 < T) :
    ∃ n < T, ‖F ((gradientStep η F)^[n] x₀)‖ ^ 2 ≤ 2 * (f x₀ - fmin) / (η * T) := by
  obtain ⟨n, hn, h⟩ := exists_lt_le_div_of_le_sub_mul (half_pos hη)
    (fun n ↦ sub_nonneg.mpr (hlower ((gradientStep η F)^[n] x₀)))
    (gradientDescent_descent hF hL hη hstep x₀) hT
  refine ⟨n, hn, h.trans_eq ?_⟩
  simp only [Function.iterate_zero_apply]
  ring

/-- Each norm cluster point of the gradient descent iterates is critical. This follows
from the gradient residual estimate of [nesterov2018] and continuity of the gradient. -/
@[main_result, cite nesterov2018 "Section 1.2.3, stationarity of gradient descent"
    (relation := generalizes),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := subsequential)]
theorem gradientDescent_cluster_point_is_critical
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hη : 0 < η) (hstep : η * L ≤ 1) (hlower : ∀ x, fmin ≤ f x) {x₀ p : H}
    (hp : MapClusterPt p atTop (fun n ↦ (gradientStep η F)^[n] x₀)) : F p = 0 := by
  have hsum := gradientDescent_gradient_norm_sq_summable hF hL hη hstep hlower x₀
  have hzero := hsum.tendsto_atTop_zero
  obtain ⟨φ, hφ, hφp⟩ := hp.tendsto_subseq
  have hcont : Continuous fun x ↦ ‖F x‖ ^ 2 := hL.continuous.norm.pow 2
  have h := hcont.continuousAt.tendsto.comp hφp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique h (hzero.comp hφ.tendsto_atTop)))

/-- **PL rate.** Gradient descent under the Polyak–Łojasiewicz inequality contracts the
objective gap by the factor `1 - η μ` at each iteration. This is [karimi2016], Theorem 1,
with any positive admissible constant step. -/
@[main_result, cite karimi2016 "Theorem 1, gradient descent under PL" (relation := generalizes),
  convergence (problem := polyakLojasiewicz) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Geometric objective gap, factor 1 − η μ")]
theorem gradientDescent_linear_convergence_of_pl (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) (hη : 0 < η) (hstep : η * L ≤ 1)
    (hημ : η * μ ≤ 1) (hPL : IsPolyakLojasiewicz μ f F fmin)
    (x₀ : H) (n : ℕ) :
    f ((gradientStep η F)^[n] x₀) - fmin ≤ (1 - η * μ) ^ n * (f x₀ - fmin) := by
  have hrate := le_pow_mul_of_le_mul (u := fun k ↦ f ((gradientStep η F)^[k] x₀) - fmin)
    (sub_nonneg.mpr hημ) (fun k ↦ by
      have hd := gradientDescent_descent (fmin := fmin) hF hL hη hstep x₀ k
      have h := mul_le_mul_of_nonneg_left (hPL ((gradientStep η F)^[k] x₀)) (half_pos hη).le
      linarith only [hd, h]) n
  simpa only [Function.iterate_zero_apply] using hrate

@[deprecated (since := "2026-12-13")]
alias exists_lt_sq_gradientDescent_le := gradientDescent_best_gradient_norm_sq_le

@[deprecated (since := "2026-12-13")]
alias gradient_eq_zero_of_clusterPt_gradientDescent :=
  gradientDescent_cluster_point_is_critical

@[deprecated (since := "2026-12-13")]
alias summable_sq_gradientDescent := gradientDescent_gradient_norm_sq_summable

@[deprecated (since := "2026-12-13")]
alias sub_objective_gradientDescent_le_pow :=
  gradientDescent_linear_convergence_of_pl

@[deprecated (since := "2026-12-13")]
alias gradientDescent_bestGradientNormSq_le :=
  OptimizationDynamics.gradientDescent_best_gradient_norm_sq_le

@[deprecated (since := "2026-12-13")]
alias gradientDescent_clusterPoint_isCritical :=
  OptimizationDynamics.gradientDescent_cluster_point_is_critical

@[deprecated (since := "2026-12-13")]
alias gradientDescent_gradientNormSq_summable :=
  OptimizationDynamics.gradientDescent_gradient_norm_sq_summable

@[deprecated (since := "2026-12-13")]
alias gradientDescent_linearConvergence_of_PL :=
  OptimizationDynamics.gradientDescent_linear_convergence_of_pl

end OptimizationDynamics
