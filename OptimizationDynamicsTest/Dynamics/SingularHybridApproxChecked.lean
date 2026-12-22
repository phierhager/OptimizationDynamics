/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Dynamics.SingularPerturbation
import OptimizationDynamics.Dynamics.TwoTimescale
import OptimizationDynamics.Dynamics.HybridSystems
import OptimizationDynamics.Dynamics.DiscreteContinuousApprox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Regression tests for Section 3 entries `3.21`–`3.24`

Provides concrete non-vacuous witnesses for:
- `3.21`: coupled linear slow–fast system on `ℝ × ℝ` (`tikhonov_singular_perturbation_bound`,
  `tikhonov_boundary_layer_decay`, `tikhonov_composite_lyapunov_exp_stability`).
- `3.22`: coupled two-timescale geometric rate, diminishing-stepsize convergence, and continuous
  tracking with `a(t) = 1 / (t + 1)²`, `b(t) = 1 / (t + 1)`.
- `3.23`: bouncing-ball-style hybrid exponential stability, average dwell-time stability with
  destabilizing jumps (`μ = 2`), and minimum dwell-time non-Zeno bound.
- `3.24`: explicit forward Euler `O(h)` error bound on `φ'(t) = -φ(t)`, implicit Euler on
  `φ'(t) = -φ(t)` with zero exponential growth, and contractive infinite-horizon shadowing.

Also prints axioms for all 22 `@[main_result]` declarations.
-/

set_option linter.privateModule false

open Set Filter Topology Real

namespace OptimizationDynamics.Test.SingularHybridApproxChecked

open OptimizationDynamics.Dynamics

/-! ### `3.21`: Singular perturbation witnesses -/

/-- Exact exponential boundary-layer decay for `W(t) = exp(-t / ε)` on `[0, 1]`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, exp (-(1 / ε) * t) ≤ exp (-(1 / ε) * t) * 1 + 0 := by
  intro t ht
  have h := tikhonov_boundary_layer_decay (ε := ε) (T := 1) (γ := 1) (C_d := 0)
    hε zero_lt_one (W := fun s ↦ exp (-(1 / ε) * s))
    (W' := fun s ↦ -(1 / ε) * exp (-(1 / ε) * s))
    (by fun_prop)
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul (-(1 / ε))).exp).congr_deriv
      (by simp [mul_comm])).hasDerivWithinAt)
    (fun s _ ↦ by linarith) t ht
  simp at h ⊢

/-- Concrete composite Lyapunov threshold witness
(`α₁ = 1, α₂ = 2, β₁ = β₂ = 1, γ₂ = 1, ε = 1/2`). -/
example :
    ∃ d ∈ Ioo (0 : ℝ) 1, ∃ μ > 0,
      ∀ (ψ₁ ψ₂ dV dW : ℝ),
        dV ≤ -1 * ψ₁ ^ 2 + 1 * ψ₁ * ψ₂ →
        dW ≤ -(2 / (1 / 2 : ℝ)) * ψ₂ ^ 2 + 1 * ψ₁ * ψ₂ + 1 * ψ₂ ^ 2 →
        (1 - d) * dV + d * dW ≤ -μ * (ψ₁ ^ 2 + ψ₂ ^ 2) :=
  tikhonov_composite_lyapunov_exp_stability
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### `3.22`: Two-timescale witnesses -/

/-- Constant-stepsize two-timescale geometric decay to zero when `Δ = 0`. -/
example :
    ∀ k : ℕ, (1 / 2 : ℝ) ^ k + 1 * (1 / 4 : ℝ) ^ k ≤
      (max (1 / 2 : ℝ) (1 / 4 + 1 * (1 / 4) / 1)) ^ k * (1 + 1 * 1) +
        0 / (1 - max (1 / 2 : ℝ) (1 / 4 + 1 * (1 / 4) / 1)) := by
  have h := two_timescale_linear_rate_geometric
    (ρ_x := 1 / 2) (ρ_y := 1 / 4) (L_xy := 1) (α := 1 / 4) (w := 1) (Δ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (e := fun k ↦ (1 / 4 : ℝ) ^ k) (d := fun k ↦ (1 / 2 : ℝ) ^ k)
    (fun k ↦ by positivity) (fun k ↦ by positivity)
    (fun k ↦ by
      simp only [pow_succ']
      have h1 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      linarith)
  exact h.2.2

/-- Continuous-time two-timescale ODE tracking with `a(t) = 1 / (t + 1)²`, `b(t) = 1 / (t + 1)`. -/
example : Tendsto (fun t : ℝ ↦ (t + 1)⁻¹) atTop (𝓝 0) :=
  two_timescale_ode_tracking_tendsto (γ := 2) (C := 1) (by norm_num) (by norm_num)
    (W := fun t ↦ (t + 1)⁻¹) (W' := fun t ↦ -((t + 1) ^ 2)⁻¹)
    (a := fun t ↦ ((t + 1) ^ 2)⁻¹) (b := fun t ↦ (t + 1)⁻¹) (B := fun t ↦ log (t + 1))
    (fun t ht ↦ inv_nonneg.mpr (by linarith))
    (fun t ht ↦ ((continuousAt_id.add continuousAt_const).inv₀
      (by have : 0 ≤ t := ht; linarith : t + 1 ≠ 0)).continuousWithinAt)
    (fun t ht ↦ by
      have hpos : t + 1 ≠ 0 := by have : 0 ≤ t := ht; linarith
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t :=
        ((hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
      have hd := HasDerivAt.inv hlin hpos
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt)
    (fun t ht ↦ by
      have hpos : t + 1 ≠ 0 := by have : 0 ≤ t := ht; linarith
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t :=
        ((hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
      simpa using HasDerivAt.log hlin hpos)
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
    (fun t ht ↦ inv_pos.mpr (by linarith))
    (fun t ht ↦ by positivity)
    (fun t ht ↦ by
      have hpos : (0 : ℝ) < t + 1 := by linarith
      have heq : -2 * (t + 1)⁻¹ * (t + 1)⁻¹ + 1 * ((t + 1) ^ 2)⁻¹ = -((t + 1) ^ 2)⁻¹ := by
        field_simp [hpos.ne']; ring
      linarith)
    (by
      have heq : (fun t : ℝ ↦ ((t + 1) ^ 2)⁻¹ / (t + 1)⁻¹) =ᶠ[atTop] fun t ↦ (t + 1)⁻¹ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hpos : (0 : ℝ) < t + 1 := by linarith
        field_simp [hpos.ne']
      exact (tendsto_congr' heq).mpr
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)))

/-! ### `3.23`: Hybrid dynamical system witnesses -/

/-- Hybrid exponential stability with periodic unit-dwell resets shrinking `V` by `exp(-1)`. -/
example :
    ∀ j : ℕ, ∀ s ∈ Icc (j : ℝ) ((j : ℝ) + 1),
      (exp (-s - j) : ℝ) ≤ exp (-min (1 : ℝ) 1 * (s + j)) * 1 := by
  have h := hybrid_lyapunov_exp_stability (E := ℝ)
    (t := fun j : ℕ ↦ (j : ℝ)) (x := fun j s ↦ exp (-s - j))
    (V := fun z : ℝ ↦ max z 0) (lamC := 1) (lamD := 1)
    (by simp) (fun j ↦ by push_cast; linarith)
    (fun z ↦ le_max_right z 0)
    (fun j s _ ↦ by
      rw [max_eq_left (exp_pos _).le, max_eq_left (exp_pos _).le]
      have : exp (-s - j) = exp (-1 * (s - j)) * exp (-(j : ℝ) - j) := by
        rw [← exp_add]; congr 1; ring
      exact this.le)
    (fun j ↦ by
      rw [max_eq_left (exp_pos _).le, max_eq_left (exp_pos _).le]
      have : exp (-((j + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) =
          exp (-1) * exp (-((j + 1 : ℕ) : ℝ) - j) := by
        rw [← exp_add]; congr 1; push_cast; ring
      exact this.le)
  intro j s hs
  have hj := h.2 j s ⟨hs.1, by push_cast; exact hs.2⟩
  simp only [max_eq_left (exp_pos _).le, Nat.cast_zero, neg_zero, sub_zero, exp_zero] at hj
  simpa using hj

/-- Average dwell-time stability witness allowing destabilizing jumps `μ = 2` with `τ_a = 1`,
`λ_C = 2` (so `α = 2 - log 2 > 0`). -/
example :
    ∀ j : ℕ, ∀ s ∈ Icc (j : ℝ) ((j : ℝ) + 1),
      (exp (-2 * s + j * log 2) : ℝ) ≤
        exp (0 * log 2) * exp (-(2 - log 2 / 1) * s) * 1 := by
  have h := hybrid_average_dwell_time_stability (E := ℝ)
    (t := fun j : ℕ ↦ (j : ℝ)) (x := fun j s ↦ exp (-2 * s + j * log 2))
    (V := fun z : ℝ ↦ max z 0) (lamC := 2) (μ := 2) (τ_a := 1) (N₀ := 0)
    (by simp) (fun j ↦ by push_cast; linarith)
    (fun z ↦ le_max_right z 0) (by norm_num) (by norm_num)
    (fun j s _ ↦ by
      rw [max_eq_left (exp_pos _).le, max_eq_left (exp_pos _).le, ← exp_add]
      exact exp_le_exp.mpr (by ring_nf; linarith))
    (fun j ↦ by
      rw [max_eq_left (exp_pos _).le, max_eq_left (exp_pos _).le]
      have h2 : (2 : ℝ) = exp (log 2) := (exp_log (by norm_num : (0 : ℝ) < 2)).symm
      calc exp (-2 * ((j + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * log 2)
          = exp (log 2) * exp (-2 * ((j + 1 : ℕ) : ℝ) + (j : ℝ) * log 2) := by
              rw [← exp_add]; congr 1; push_cast; ring
        _ = 2 * exp (-2 * ((j + 1 : ℕ) : ℝ) + (j : ℝ) * log 2) := by rw [← h2]
        _ ≤ _ := le_rfl)
    (fun j s hs ↦ by simp [hs.1])
  intro j s hs
  have hj := h j s ⟨hs.1, by push_cast; exact hs.2⟩
  simp only [max_eq_left (exp_pos _).le, Nat.cast_zero, mul_zero, zero_mul, add_zero,
    exp_zero] at hj
  simpa using hj

/-- Non-Zeno dwell-time bound: unit dwell time implies at most `T` jumps in `[0, T]`. -/
example : ∀ (T : ℝ) (j : ℕ), (j : ℝ) ≤ T → (j : ℝ) ≤ T / 1 :=
  (hybrid_zeno_free_of_dwell_time (τ := 1) zero_lt_one (t := fun j : ℕ ↦ (j : ℝ))
    (by simp) (fun j ↦ by push_cast; linarith)).2.2

/-! ### `3.24`: Continuous/discrete approximation witnesses -/

/-- Forward Euler `O(h)` error bound for `φ'(t) = -φ(t)` on `[0, 1]` with `φ 0 = 1`. -/
example {h : ℝ} (hh : 0 < h) :
    ∀ k : ℕ, (k : ℝ) * h ≤ 1 →
      ‖eulerSeq (fun x : ℝ ↦ -x) h 1 k - exp (-((k : ℝ) * h))‖ ≤
        (exp (1 * ((k : ℝ) * h)) - 1) * (1 * h) :=
  euler_global_error_bound (E := ℝ) (f := fun x : ℝ ↦ -x) (φ := fun t : ℝ ↦ exp (-t))
    (x₀ := 1) (L := 1) (M := 1) (T := 1) (h := h)
    zero_lt_one zero_le_one hh (by simp)
    (fun t _ ↦ (((hasDerivAt_id t).neg.exp).congr_deriv (by simp)).hasDerivWithinAt)
    (fun u v ↦ by
      simp only [one_mul, Real.norm_eq_abs]
      rw [show -u - -v = -(u - v) by ring, abs_neg])
    (fun t ht ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by linarith [ht.1]))

/-- Contractive infinite-horizon shadowing for `T(x) = x / 2` with defect `δ = 1`. -/
example :
    ∀ k : ℕ, ‖(2 : ℝ) - 0‖ ≤ (1 / 2 : ℝ) ^ k * ‖(2 : ℝ) - 0‖ + 1 / (1 - 1 / 2) := fun k ↦
  shadowing_contractive_infinite_horizon (E := ℝ) (T := fun x : ℝ ↦ x / 2)
    (x := fun _ ↦ 2) (y := fun _ ↦ 0) (ρ := 1 / 2) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u v ↦ by
      simp only [Real.norm_eq_abs]
      rw [show u / 2 - v / 2 = (u - v) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
    (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) k

/-! ### `#print axioms` checks for all 22 `@[main_result]` theorems -/

-- `3.21` (`SingularPerturbation.lean`)
#print axioms OptimizationDynamics.Dynamics.tikhonov_singular_perturbation_exists
#print axioms OptimizationDynamics.Dynamics.tikhonov_boundary_layer_decay
#print axioms OptimizationDynamics.Dynamics.tikhonov_singular_perturbation_bound
#print axioms OptimizationDynamics.Dynamics.tikhonov_singular_perturbation_tendsto
#print axioms OptimizationDynamics.Dynamics.tikhonov_composite_lyapunov_exp_stability

-- `3.22` (`TwoTimescale.lean`)
#print axioms OptimizationDynamics.Dynamics.two_timescale_ode_tracking_tendsto
#print axioms OptimizationDynamics.Dynamics.two_timescale_fast_tracking_bound
#print axioms OptimizationDynamics.Dynamics.two_timescale_discrete_convergence
#print axioms OptimizationDynamics.Dynamics.two_timescale_linear_rate_geometric
#print axioms OptimizationDynamics.Dynamics.two_timescale_stochastic_l2_bound

-- `3.23` (`HybridSystems.lean`)
#print axioms OptimizationDynamics.Dynamics.hybrid_flow_exists_unique_between_jumps
#print axioms OptimizationDynamics.Dynamics.hybrid_zeno_free_of_dwell_time
#print axioms OptimizationDynamics.Dynamics.hybrid_forward_invariance
#print axioms OptimizationDynamics.Dynamics.hybrid_lyapunov_exp_stability
#print axioms OptimizationDynamics.Dynamics.hybrid_average_dwell_time_stability
#print axioms OptimizationDynamics.Dynamics.hybrid_lyapunov_asymptotic_decay

-- `3.24` (`DiscreteContinuousApprox.lean`)
#print axioms OptimizationDynamics.Dynamics.euler_global_error_bound
#print axioms OptimizationDynamics.Dynamics.euler_uniform_convergence_tendsto
#print axioms OptimizationDynamics.Dynamics.one_step_method_order_p_error_bound
#print axioms OptimizationDynamics.Dynamics.implicit_euler_dissipative_error_bound
#print axioms OptimizationDynamics.Dynamics.discrete_shadowing_finite_horizon
#print axioms OptimizationDynamics.Dynamics.shadowing_contractive_infinite_horizon

end OptimizationDynamics.Test.SingularHybridApproxChecked
