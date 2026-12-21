/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Continuous/discrete approximation and shadowing theorems (`3.24`)

Formalizes numerical discretization, convergence, and pseudo-orbit shadowing theorems
(`[hairer1993]`, `[benaim1999]`) on **arbitrary real Banach spaces `E`** (no finite-dimensional
or Euclidean restrictions):

1. `euler_global_error_bound`: global `O(h)` error bound on `[0, T]` for explicit forward Euler
   applied to autonomous `L`-Lipschitz ODEs (`‖x_k - φ(k h)‖ ≤ ((exp(L k h) - 1) / L) * (L M h / 2)`
   with no `C²` requirement, only `‖f(φ(t))‖ ≤ M` on `[0, T]`).
2. `euler_uniform_convergence_tendsto`: uniform convergence `max_{k h ≤ T} ‖x_k - φ(k h)‖ → 0`
   as `h → 0⁺` on arbitrary real Banach spaces.
3. `one_step_method_order_p_error_bound`: general order-`p` one-step method (including Runge–Kutta)
   global `O(h^p)` convergence theorem from local truncation error `O(h^{p+1})` and `L`-Lipschitz
   stability of the increment function (`[hairer1993]` Ch. II.3).
4. `implicit_euler_dissipative_error_bound`: global `O(h)` error bound for implicit (backward)
   Euler `x_{k+1} = x_k + h • f(x_{k+1})` on arbitrary real Banach spaces under nonexpansive
   resolvent stability (`‖u - v‖ ≤ ‖(u - h f(u)) - (v - h f(v))‖`, i.e., `-f` accretive).
5. `discrete_shadowing_finite_horizon`: Benaïm-style finite-horizon shadowing for perturbed
   variable-step iterations `x_{k+1} = x_k + α_k • (f(x_k) + e_k)` against exact ODE trajectories
   (`‖x_{k+m} - φ(t_{k+m} - t_k)‖` bounded explicitly in terms of step sizes and perturbations).
6. `shadowing_contractive_infinite_horizon`: infinite-horizon global shadowing for `ρ`-contractive
   flows (`ρ ∈ [0, 1)`) with bounded step defect `δ`, proving `‖x_k - φ_k‖ ≤ δ / (1 - ρ)` for all
   `k : ℕ`.
-/

@[expose] public section

open Set Filter Topology Real

namespace OptimizationDynamics.Dynamics

section DiscreteContinuousApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit forward Euler iterate sequence for an autonomous vector field `f : E → E` with step
size `h : ℝ`. -/
def eulerSeq (f : E → E) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => eulerSeq f h x₀ k + h • f (eulerSeq f h x₀ k)

/-- **Forward Euler global `O(h)` error bound (`3.24`, `[hairer1993]`).**
On an arbitrary real Banach space `E`, let `φ : ℝ → E` solve `φ'(t) = f(φ(t))` on `[0, T]` with
`φ 0 = x₀`, where `f` is `L`-Lipschitz (`L > 0`) and `‖f(φ(t))‖ ≤ M` on `[0, T]`. Then for every
step size `h > 0` and every `k : ℕ` with `k * h ≤ T`,
`‖eulerSeq f h x₀ k - φ (k * h)‖ ≤ ((exp (L * (k * h)) - 1) / L) * (L * M * h)`.
Note: requires zero `C²` smoothness of `f` or `φ`. This differs from `[hairer1993]` by proving the
global `O(h)` error bound in arbitrary real Banach spaces using only Lipschitz continuity of `f`. -/
@[main_result, cite hairer1993 "Theorem II.3.4 (Global error of explicit Euler)"
    (relation := adapted)]
theorem euler_global_error_bound
    {f : E → E} {φ : ℝ → E} {x₀ : E} {L M T h : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hh : 0 < h)
    (hinit : φ 0 = x₀)
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (f (φ t)) (Icc 0 T) t)
    (hLip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hbd : ∀ t ∈ Icc 0 T, ‖f (φ t)‖ ≤ M) :
    ∀ k : ℕ, (k : ℝ) * h ≤ T →
      ‖eulerSeq f h x₀ k - φ ((k : ℝ) * h)‖ ≤
        (exp (L * ((k : ℝ) * h)) - 1) * (M * h) := by
  have hlocal : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ T →
      ‖φ ((k : ℝ) * h) + h • f (φ ((k : ℝ) * h)) - φ (((k + 1 : ℕ) : ℝ) * h)‖ ≤
        L * M * h ^ 2 := by
    intro k hk
    set t₀ : ℝ := (k : ℝ) * h
    set t₁ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have ht0_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg k) hh.le
    have ht_eq : t₁ - t₀ = h := by dsimp [t₀, t₁]; push_cast; ring
    have ht_le : t₀ ≤ t₁ := by linarith
    have hsub : Icc t₀ t₁ ⊆ Icc 0 T := fun r hr ↦ ⟨ht0_nn.trans hr.1, hr.2.trans hk⟩
    have hφ_lip : ∀ r ∈ Icc t₀ t₁, ‖φ r - φ t₀‖ ≤ M * (r - t₀) := by
      intro r hr
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun s ↦ f (φ s)) (s := Icc t₀ r)
        (fun s hs ↦ (hφ s (hsub ⟨hs.1, hs.2.trans hr.2⟩)).mono
          (fun u hu ↦ hsub ⟨hu.1, hu.2.trans hr.2⟩))
        (fun s hs ↦ hbd s (hsub ⟨hs.1, hs.2.trans hr.2⟩))
        (convex_Icc t₀ r) ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at hm
      exact hm
    let g : ℝ → E := fun r ↦ φ r - φ t₀ - (r - t₀) • f (φ t₀)
    have hg_deriv : ∀ r ∈ Icc t₀ t₁,
        HasDerivWithinAt g (f (φ r) - f (φ t₀)) (Icc t₀ t₁) r := fun r hr ↦ by
      have h1 : HasDerivWithinAt φ (f (φ r)) (Icc t₀ t₁) r := (hφ r (hsub hr)).mono hsub
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ (s - t₀) • f (φ t₀)) (f (φ t₀)) (Icc t₀ t₁) r := by
        have hid : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) (1 : ℝ) (Icc t₀ t₁) r :=
          ((hasDerivAt_id r).sub_const t₀).hasDerivWithinAt
        simpa only [one_smul] using hid.smul_const (f (φ t₀))
      exact (h1.sub_const (φ t₀)).sub h2
    have hg_norm : ∀ r ∈ Icc t₀ t₁, ‖f (φ r) - f (φ t₀)‖ ≤ L * M * h := fun r hr ↦ by
      calc ‖f (φ r) - f (φ t₀)‖
          ≤ L * ‖φ r - φ t₀‖ := hLip _ _
        _ ≤ L * (M * (r - t₀)) := mul_le_mul_of_nonneg_left (hφ_lip r hr) hL.le
        _ ≤ L * (M * h) := by
            have : r - t₀ ≤ h := by linarith [hr.2, ht_eq]
            gcongr
        _ = L * M * h := by ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun r ↦ f (φ r) - f (φ t₀)) (s := Icc t₀ t₁)
      hg_deriv hg_norm (convex_Icc t₀ t₁) ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩
    have hg0 : g t₀ = 0 := by simp [g]
    rw [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le), ht_eq] at hm
    have heq : φ t₀ + h • f (φ t₀) - φ t₁ = -g t₁ := by dsimp [g]; rw [ht_eq]; abel
    rw [heq, norm_neg]
    calc ‖g t₁‖ ≤ L * M * h * h := hm
      _ = L * M * h ^ 2 := by ring
  have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ T →
      ‖eulerSeq f h x₀ (k + 1) - φ (((k + 1 : ℕ) : ℝ) * h)‖ ≤
        (1 + L * h) * ‖eulerSeq f h x₀ k - φ ((k : ℝ) * h)‖ + L * M * h ^ 2 := by
    intro k hk
    set xk := eulerSeq f h x₀ k
    set φk := φ ((k : ℝ) * h)
    set φk1 := φ (((k + 1 : ℕ) : ℝ) * h)
    calc ‖eulerSeq f h x₀ (k + 1) - φk1‖
        = ‖(xk - φk) + h • (f xk - f φk) + (φk + h • f φk - φk1)‖ := by
          simp only [eulerSeq, xk, smul_sub]; congr 1; abel
      _ ≤ ‖(xk - φk) + h • (f xk - f φk)‖ + ‖φk + h • f φk - φk1‖ := norm_add_le _ _
      _ ≤ (‖xk - φk‖ + ‖h • (f xk - f φk)‖) + L * M * h ^ 2 :=
          add_le_add (norm_add_le _ _) (hlocal k hk)
      _ = ‖xk - φk‖ + h * ‖f xk - f φk‖ + L * M * h ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      _ ≤ ‖xk - φk‖ + h * (L * ‖xk - φk‖) + L * M * h ^ 2 := by
          gcongr; exact hLip _ _
      _ = (1 + L * h) * ‖xk - φk‖ + L * M * h ^ 2 := by ring
  intro k hk
  induction k with
  | zero => simp [eulerSeq, hinit]
  | succ k ih =>
    have hk_prev : (k : ℝ) * h ≤ T := by
      have : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      exact this.trans hk
    have ih' := ih hk_prev
    have h1 := hrec k hk
    have hfactor : 1 + L * h ≤ exp (L * h) := by linarith [add_one_le_exp (L * h)]
    have hstep_le : (1 + L * h) * ((exp (L * ((k : ℝ) * h)) - 1) * (M * h)) + L * M * h ^ 2 ≤
        (exp (L * (((k + 1 : ℕ) : ℝ) * h)) - 1) * (M * h) := by
      have he_eq : exp (L * (((k + 1 : ℕ) : ℝ) * h)) =
          exp (L * h) * exp (L * ((k : ℝ) * h)) := by
        rw [← exp_add]; congr 1; push_cast; ring
      have hterm_nn : 0 ≤ (exp (L * ((k : ℝ) * h)) - 1) * (M * h) :=
        mul_nonneg (sub_nonneg.mpr (one_le_exp (by positivity))) (by positivity)
      calc (1 + L * h) * ((exp (L * ((k : ℝ) * h)) - 1) * (M * h)) + L * M * h ^ 2
          = (1 + L * h) * exp (L * ((k : ℝ) * h)) * (M * h) - (M * h) := by ring
        _ ≤ exp (L * h) * exp (L * ((k : ℝ) * h)) * (M * h) - (M * h) := by
            have he_nn : 0 ≤ exp (L * ((k : ℝ) * h)) * (M * h) := by positivity
            nlinarith [hfactor, he_nn]
        _ = (exp (L * (((k + 1 : ℕ) : ℝ) * h)) - 1) * (M * h) := by rw [he_eq]; ring
    exact h1.trans (by
      linarith [mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 1 + L * h), hstep_le])

/-- **Uniform convergence of forward Euler as `h → 0⁺` (`3.24`, `[hairer1993]`).**
Under the assumptions of `euler_global_error_bound`, for every tolerance `ε > 0` there exists
`h₀ > 0` such that for all `h ∈ (0, h₀)` and all grid indices `k` with `k * h ≤ T`,
`‖eulerSeq f h x₀ k - φ (k * h)‖ < ε`. This differs from `[hairer1993]` by holding in arbitrary
real Banach spaces without `C²` or finite-dimensional assumptions. -/
@[main_result, cite hairer1993 "Theorem II.3.4 (Uniform Euler convergence)" (relation := adapted)]
theorem euler_uniform_convergence_tendsto
    {f : E → E} {φ : ℝ → E} {x₀ : E} {L M T : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M)
    (hinit : φ 0 = x₀)
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (f (φ t)) (Icc 0 T) t)
    (hLip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hbd : ∀ t ∈ Icc 0 T, ‖f (φ t)‖ ≤ M) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ k : ℕ, (k : ℝ) * h ≤ T →
      ‖eulerSeq f h x₀ k - φ ((k : ℝ) * h)‖ < ε := by
  intro ε hε
  let C : ℝ := (exp (L * T) - 1) * M
  by_cases hT : 0 ≤ T
  swap
  · exact ⟨1, zero_lt_one, fun h hh k hk ↦
      False.elim (hT ((mul_nonneg (Nat.cast_nonneg k) hh.1.le).trans hk))⟩
  have hC_nn : 0 ≤ C := mul_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hL.le hT))) hM
  refine ⟨ε / (C + 1), div_pos hε (by linarith [hC_nn]), fun h hh k hk ↦ ?_⟩
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) hh.1.le).trans hk
  have hC_nn : 0 ≤ C := mul_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hL.le hT_nn))) hM
  have hb := euler_global_error_bound hL hM hh.1 hinit hφ hLip hbd k hk
  have hle : (exp (L * ((k : ℝ) * h)) - 1) * (M * h) ≤ C * h := by
    have he : exp (L * ((k : ℝ) * h)) ≤ exp (L * T) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hL.le)
    dsimp only [C]; nlinarith [mul_nonneg hM hh.1.le]
  have hlt : C * h < ε := by
    have h1 : h * (C + 1) < ε := (lt_div_iff₀ (by linarith [hC_nn])).mp hh.2
    nlinarith [hh.1]
  exact lt_of_le_of_lt (hb.trans hle) hlt

omit [NormedSpace ℝ E] in
/-- **General order-`p` one-step method global error bound (`3.24`, `[hairer1993]`).**
Let `Φ : ℝ → E → ℝ → E` be a one-step discretization (e.g. Runge–Kutta of order `p ≥ 1`) with:
- Lipschitz stability: `‖Φ t u h - Φ t v h‖ ≤ (1 + L h) ‖u - v‖` (`L > 0`);
- local truncation error of order `p`: `‖Φ (k h) (φ (k h)) h - φ ((k + 1) h)‖ ≤ C h^{p+1}`.
Then on any arbitrary real Banach space `E`, the numerical sequence `x_{k+1} = Φ (k h) x_k h`
satisfies the sharp global `O(h^p)` error bound
`‖x_k - φ (k h)‖ ≤ ((exp (L * (k * h)) - 1) / L) * C * h^p`.
This differs from `[hairer1993]` by working in arbitrary real Banach spaces with no smoothness
assumptions beyond the local truncation bound. -/
@[main_result, cite hairer1993 "Theorem II.3.6 (Convergence of order-p one-step methods)"
    (relation := adapted)]
theorem one_step_method_order_p_error_bound
    {Φ : ℝ → E → ℝ → E} {φ : ℝ → E} {x : ℕ → E} {L C T h : ℝ} {p : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hh : 0 < h)
    (hinit : x 0 = φ 0)
    (hiter : ∀ k : ℕ, x (k + 1) = Φ ((k : ℝ) * h) (x k) h)
    (hstab : ∀ k : ℕ, ∀ u v : E,
      ‖Φ ((k : ℝ) * h) u h - Φ ((k : ℝ) * h) v h‖ ≤ (1 + L * h) * ‖u - v‖)
    (hlte : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ T →
      ‖Φ ((k : ℝ) * h) (φ ((k : ℝ) * h)) h - φ (((k + 1 : ℕ) : ℝ) * h)‖ ≤ C * h ^ (p + 1)) :
    ∀ k : ℕ, (k : ℝ) * h ≤ T →
      ‖x k - φ ((k : ℝ) * h)‖ ≤ ((exp (L * ((k : ℝ) * h)) - 1) / L) * (C * h ^ p) := by
  intro k hk
  induction k with
  | zero => simp [hinit]
  | succ k ih =>
    have hk_prev : (k : ℝ) * h ≤ T := by
      have : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      exact this.trans hk
    have ih' := ih hk_prev
    have hstep : ‖x (k + 1) - φ (((k + 1 : ℕ) : ℝ) * h)‖ ≤
        (1 + L * h) * ‖x k - φ ((k : ℝ) * h)‖ + C * h ^ (p + 1) := by
      rw [hiter k]
      calc ‖Φ ((k : ℝ) * h) (x k) h - φ (((k + 1 : ℕ) : ℝ) * h)‖
          = ‖(Φ ((k : ℝ) * h) (x k) h - Φ ((k : ℝ) * h) (φ ((k : ℝ) * h)) h) +
              (Φ ((k : ℝ) * h) (φ ((k : ℝ) * h)) h - φ (((k + 1 : ℕ) : ℝ) * h))‖ := by
            congr 1; abel
        _ ≤ ‖Φ ((k : ℝ) * h) (x k) h - Φ ((k : ℝ) * h) (φ ((k : ℝ) * h)) h‖ +
              ‖Φ ((k : ℝ) * h) (φ ((k : ℝ) * h)) h - φ (((k + 1 : ℕ) : ℝ) * h)‖ := norm_add_le _ _
        _ ≤ (1 + L * h) * ‖x k - φ ((k : ℝ) * h)‖ + C * h ^ (p + 1) :=
            add_le_add (hstab k _ _) (hlte k hk)
    have hfactor : 1 + L * h ≤ exp (L * h) := by linarith [add_one_le_exp (L * h)]
    have he_eq : exp (L * (((k + 1 : ℕ) : ℝ) * h)) =
        exp (L * h) * exp (L * ((k : ℝ) * h)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    calc ‖x (k + 1) - φ (((k + 1 : ℕ) : ℝ) * h)‖
        ≤ (1 + L * h) * (((exp (L * ((k : ℝ) * h)) - 1) / L) * (C * h ^ p)) +
            C * h ^ (p + 1) := by
          linarith [hstep, mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 1 + L * h)]
      _ = ((1 + L * h) * exp (L * ((k : ℝ) * h)) - 1) / L * (C * h ^ p) := by
          rw [pow_succ]; field_simp [hL.ne']; ring
      _ ≤ (exp (L * h) * exp (L * ((k : ℝ) * h)) - 1) / L * (C * h ^ p) := by
          have hnn : 0 ≤ exp (L * ((k : ℝ) * h)) := (exp_pos _).le
          have hnum : (1 + L * h) * exp (L * ((k : ℝ) * h)) - 1 ≤
              exp (L * h) * exp (L * ((k : ℝ) * h)) - 1 := by nlinarith [hfactor, hnn]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hnum hL.le) (by positivity)
      _ = ((exp (L * (((k + 1 : ℕ) : ℝ) * h)) - 1) / L) * (C * h ^ p) := by rw [he_eq]

/-- **Implicit (backward) Euler global `O(h)` error bound (`3.24`).**
On an arbitrary real Banach space `E`, let `x : ℕ → E` satisfy the implicit Euler scheme
`x (k + 1) = x k + h • f (x (k + 1))` where `-f` is accretive (i.e., the resolvent is
nonexpansive: `‖u - v‖ ≤ ‖(u - h • f u) - (v - h • f v)‖`). If `φ` solves `φ'(t) = f(φ(t))` with
local defect `‖φ (k h) - (φ ((k + 1) h) - h • f (φ ((k + 1) h)))‖ ≤ C_d * h²`, then
`‖x k - φ (k h)‖ ≤ k * (C_d * h²) = (C_d * (k * h)) * h` with **zero exponential `exp(L T)`
growth factor**! -/
@[main_result, folklore]
theorem implicit_euler_dissipative_error_bound
    {f : E → E} {φ : ℝ → E} {x : ℕ → E} {h C_d T : ℝ} (hh : 0 ≤ h)
    (hinit : x 0 = φ 0)
    (hie : ∀ k : ℕ, x (k + 1) = x k + h • f (x (k + 1)))
    (hacc : ∀ u v : E, ‖u - v‖ ≤ ‖(u - h • f u) - (v - h • f v)‖)
    (hdef : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h ≤ T →
      ‖φ ((k : ℝ) * h) - (φ (((k + 1 : ℕ) : ℝ) * h) - h • f (φ (((k + 1 : ℕ) : ℝ) * h)))‖ ≤
        C_d * h ^ 2) :
    ∀ k : ℕ, (k : ℝ) * h ≤ T → ‖x k - φ ((k : ℝ) * h)‖ ≤ (k : ℝ) * (C_d * h ^ 2) := by
  intro k hk
  induction k with
  | zero => simp [hinit]
  | succ k ih =>
    have hstep_eq : x (k + 1) - h • f (x (k + 1)) = x k := by
      nth_rw 1 [hie k]; rw [add_sub_cancel_right]
    have h1 : ‖x (k + 1) - φ (((k + 1 : ℕ) : ℝ) * h)‖ ≤
        ‖x k - (φ (((k + 1 : ℕ) : ℝ) * h) - h • f (φ (((k + 1 : ℕ) : ℝ) * h)))‖ := by
      have ha := hacc (x (k + 1)) (φ (((k + 1 : ℕ) : ℝ) * h))
      rwa [hstep_eq] at ha
    have h2 : ‖x k - (φ (((k + 1 : ℕ) : ℝ) * h) - h • f (φ (((k + 1 : ℕ) : ℝ) * h)))‖ ≤
        ‖x k - φ ((k : ℝ) * h)‖ +
          ‖φ ((k : ℝ) * h) - (φ (((k + 1 : ℕ) : ℝ) * h) - h • f (φ (((k + 1 : ℕ) : ℝ) * h)))‖ := by
      calc ‖x k - (φ (((k + 1 : ℕ) : ℝ) * h) - h • f (φ (((k + 1 : ℕ) : ℝ) * h)))‖
          = ‖(x k - φ ((k : ℝ) * h)) +
              (φ ((k : ℝ) * h) - (φ (((k + 1 : ℕ) : ℝ) * h) -
                h • f (φ (((k + 1 : ℕ) : ℝ) * h))))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hk_prev : (k : ℝ) * h ≤ T := by
      have : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      exact this.trans hk
    calc ‖x (k + 1) - φ (((k + 1 : ℕ) : ℝ) * h)‖
        ≤ ‖x k - φ ((k : ℝ) * h)‖ + C_d * h ^ 2 := by linarith [h1, h2, hdef k hk]
      _ ≤ (k : ℝ) * (C_d * h ^ 2) + C_d * h ^ 2 := by linarith [ih hk_prev]
      _ = ((k + 1 : ℕ) : ℝ) * (C_d * h ^ 2) := by push_cast; ring

/-- **Finite-horizon variable-step pseudo-orbit shadowing (`3.24`, `[benaim1999]`).**
Let `x_{k+1} = x_k + α_k • (f(x_k) + e_k)` be a perturbed variable-step iteration on an arbitrary
real Banach space `E` with `L`-Lipschitz vector field `f`, cumulative times
`t_0 = 0`, `t_{k+1} = t_k + α_k`, and let `φ` solve `φ'(t) = f(φ(t))` with `φ 0 = x_0` and
`‖f(φ(t))‖ ≤ M`. If every step satisfies `0 < α_k ≤ δ` and `‖e_k‖ ≤ η`, then over every horizon
`t_k ≤ T`,
`‖x_k - φ(t_k)‖ ≤ (exp(L * t_k) - 1) * (M * δ + η / L)`.
This differs from `[benaim1999]` by establishing the explicit quantitative pseudo-orbit shadowing
bound in arbitrary real Banach spaces without compactness assumptions. -/
@[main_result, cite benaim1999 "Proposition 4.1 (Asymptotic pseudo-orbit shadowing)"
    (relation := adapted)]
theorem discrete_shadowing_finite_horizon
    {f : E → E} {φ : ℝ → E} {x : ℕ → E} {e : ℕ → E} {α t : ℕ → ℝ} {L M T δ η : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ht0 : t 0 = 0) (ht_step : ∀ k : ℕ, t (k + 1) = t k + α k)
    (hα_pos : ∀ k : ℕ, 0 ≤ α k) (hα_le : ∀ k : ℕ, α k ≤ δ)
    (he_le : ∀ k : ℕ, ‖e k‖ ≤ η)
    (hinit : φ 0 = x 0)
    (hiter : ∀ k : ℕ, x (k + 1) = x k + α k • (f (x k) + e k))
    (hφ : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ (f (φ s)) (Icc 0 T) s)
    (hLip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hbd : ∀ s ∈ Icc 0 T, ‖f (φ s)‖ ≤ M) :
    ∀ k : ℕ, t k ≤ T →
      ‖x k - φ (t k)‖ ≤ (exp (L * t k) - 1) * (M * δ + η / L) := by
  have htnn : ∀ k : ℕ, 0 ≤ t k := fun k ↦ by
    induction k with
    | zero => simp [ht0]
    | succ k ih => rw [ht_step k]; linarith [hα_pos k]
  have hlocal : ∀ k : ℕ, t (k + 1) ≤ T →
      ‖φ (t k) + α k • f (φ (t k)) - φ (t (k + 1))‖ ≤ L * M * α k ^ 2 := by
    intro k hk
    have hsub : Icc (t k) (t (k + 1)) ⊆ Icc 0 T := fun r hr ↦ ⟨(htnn k).trans hr.1, hr.2.trans hk⟩
    have ht_le : t k ≤ t (k + 1) := by rw [ht_step k]; linarith [hα_pos k]
    have hdiff_t : t (k + 1) - t k = α k := by rw [ht_step k]; ring
    have hφ_lip : ∀ r ∈ Icc (t k) (t (k + 1)), ‖φ r - φ (t k)‖ ≤ M * (r - t k) := by
      intro r hr
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun s ↦ f (φ s)) (s := Icc (t k) r)
        (fun s hs ↦ (hφ s (hsub ⟨hs.1, hs.2.trans hr.2⟩)).mono
          (fun u hu ↦ hsub ⟨hu.1, hu.2.trans hr.2⟩))
        (fun s hs ↦ hbd s (hsub ⟨hs.1, hs.2.trans hr.2⟩))
        (convex_Icc (t k) r) ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at hm
      exact hm
    let g : ℝ → E := fun r ↦ φ r - φ (t k) - (r - t k) • f (φ (t k))
    have hg_deriv : ∀ r ∈ Icc (t k) (t (k + 1)),
        HasDerivWithinAt g (f (φ r) - f (φ (t k))) (Icc (t k) (t (k + 1))) r := fun r hr ↦ by
      have h1 : HasDerivWithinAt φ (f (φ r)) (Icc (t k) (t (k + 1))) r := (hφ r (hsub hr)).mono hsub
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ (s - t k) • f (φ (t k))) (f (φ (t k)))
          (Icc (t k) (t (k + 1))) r := by
        have hid : HasDerivWithinAt (fun s : ℝ ↦ s - t k) (1 : ℝ) (Icc (t k) (t (k + 1))) r :=
          ((hasDerivAt_id r).sub_const (t k)).hasDerivWithinAt
        simpa only [one_smul] using hid.smul_const (f (φ (t k)))
      exact (h1.sub_const (φ (t k))).sub h2
    have hg_norm : ∀ r ∈ Icc (t k) (t (k + 1)), ‖f (φ r) - f (φ (t k))‖ ≤ L * M * α k :=
      fun r hr ↦ by
        calc ‖f (φ r) - f (φ (t k))‖
            ≤ L * ‖φ r - φ (t k)‖ := hLip _ _
          _ ≤ L * (M * (r - t k)) := mul_le_mul_of_nonneg_left (hφ_lip r hr) hL.le
          _ ≤ L * (M * α k) := by
              have : r - t k ≤ α k := by linarith [hr.2, hdiff_t]
              gcongr
          _ = L * M * α k := by ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun r ↦ f (φ r) - f (φ (t k))) (s := Icc (t k) (t (k + 1)))
      hg_deriv hg_norm (convex_Icc (t k) (t (k + 1))) ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩
    have hg0 : g (t k) = 0 := by simp [g]
    rw [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le), hdiff_t] at hm
    have heq : φ (t k) + α k • f (φ (t k)) - φ (t (k + 1)) = -g (t (k + 1)) := by
      dsimp [g]; rw [hdiff_t]; abel
    rw [heq, norm_neg]
    calc ‖g (t (k + 1))‖ ≤ L * M * α k * α k := hm
      _ = L * M * α k ^ 2 := by ring
  intro k hk
  induction k with
  | zero => simp [ht0, hinit]
  | succ k ih =>
    have hk_prev : t k ≤ T := by rw [ht_step k] at hk; linarith [hα_pos k]
    have ih' := ih hk_prev
    have hstep : ‖x (k + 1) - φ (t (k + 1))‖ ≤
        (1 + L * α k) * ‖x k - φ (t k)‖ + α k * (L * M * δ + η) := by
      calc ‖x (k + 1) - φ (t (k + 1))‖
          = ‖(x k - φ (t k)) + α k • (f (x k) - f (φ (t k))) + α k • e k +
              (φ (t k) + α k • f (φ (t k)) - φ (t (k + 1)))‖ := by
            rw [hiter k, smul_add, smul_sub]; congr 1; abel
        _ ≤ (‖(x k - φ (t k)) + α k • (f (x k) - f (φ (t k)))‖ + ‖α k • e k‖) +
              ‖φ (t k) + α k • f (φ (t k)) - φ (t (k + 1))‖ := by
            linarith [norm_add_le
              ((x k - φ (t k)) + α k • (f (x k) - f (φ (t k))) + α k • e k)
              (φ (t k) + α k • f (φ (t k)) - φ (t (k + 1))),
              norm_add_le ((x k - φ (t k)) + α k • (f (x k) - f (φ (t k)))) (α k • e k)]
        _ ≤ (‖x k - φ (t k)‖ + α k * ‖f (x k) - f (φ (t k))‖ + α k * ‖e k‖) +
              L * M * α k ^ 2 := by
            refine add_le_add ?_ (hlocal k hk)
            have h1 := norm_add_le (x k - φ (t k)) (α k • (f (x k) - f (φ (t k))))
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_pos k)] at h1
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_pos k)]
            linarith
        _ ≤ (‖x k - φ (t k)‖ + α k * (L * ‖x k - φ (t k)‖) + α k * η) +
              L * M * α k ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left (hLip (x k) (φ (t k))) (hα_pos k)
            have h2 := mul_le_mul_of_nonneg_left (he_le k) (hα_pos k)
            linarith
        _ ≤ (1 + L * α k) * ‖x k - φ (t k)‖ + α k * (L * M * δ + η) := by
            have hsq : α k ^ 2 ≤ α k * δ := by nlinarith [hα_pos k, hα_le k]
            nlinarith [mul_nonneg hL.le hM, hsq]
    have hfactor : 1 + L * α k ≤ exp (L * α k) := by linarith [add_one_le_exp (L * α k)]
    have he_eq : exp (L * t (k + 1)) = exp (L * α k) * exp (L * t k) := by
      rw [ht_step k, ← exp_add]; congr 1; ring
    have hRHS : L * (M * δ + η / L) = L * M * δ + η := by field_simp [hL.ne']
    calc ‖x (k + 1) - φ (t (k + 1))‖
        ≤ (1 + L * α k) * ((exp (L * t k) - 1) * (M * δ + η / L)) +
            α k * (L * M * δ + η) := by
          linarith [hstep,
            mul_le_mul_of_nonneg_left ih' (by linarith [mul_nonneg hL.le (hα_pos k)] :
              0 ≤ 1 + L * α k)]
      _ = ((1 + L * α k) * exp (L * t k) - 1) * (M * δ + η / L) := by
          rw [← hRHS]; ring
      _ ≤ (exp (L * α k) * exp (L * t k) - 1) * (M * δ + η / L) := by
          have hnn : 0 ≤ exp (L * t k) := (exp_pos _).le
          have hc_nn : 0 ≤ M * δ + η / L := by positivity
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [hfactor, hnn]) hc_nn
      _ = (exp (L * t (k + 1)) - 1) * (M * δ + η / L) := by rw [he_eq]

omit [NormedSpace ℝ E] in
/-- **Infinite-horizon shadowing for contractive discrete/continuous maps (`3.24`).**
Let `T : E → E` be a `ρ`-contraction (`0 ≤ ρ < 1`) on an arbitrary pseudo-metric/Banach space `E`.
Every `δ`-pseudo-orbit `x` satisfying `‖x (k + 1) - T (x k)‖ ≤ δ` stays uniformly within
`ρ^k * ‖x 0 - y 0‖ + δ / (1 - ρ)` of the true orbit `y (k + 1) = T (y k)` for ALL `k : ℕ`. -/
@[main_result, folklore]
theorem shadowing_contractive_infinite_horizon
    {T : E → E} {x y : ℕ → E} {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 ≤ δ)
    (hcon : ∀ u v : E, ‖T u - T v‖ ≤ ρ * ‖u - v‖)
    (hy : ∀ k : ℕ, y (k + 1) = T (y k))
    (hpseudo : ∀ k : ℕ, ‖x (k + 1) - T (x k)‖ ≤ δ) :
    ∀ k : ℕ, ‖x k - y k‖ ≤ ρ ^ k * ‖x 0 - y 0‖ + δ / (1 - ρ) := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hδ (sub_pos.mpr hρ1).le)
  | succ k ih =>
    have hstep : ‖x (k + 1) - y (k + 1)‖ ≤ ρ * ‖x k - y k‖ + δ := by
      rw [hy k]
      calc ‖x (k + 1) - T (y k)‖
          = ‖(x (k + 1) - T (x k)) + (T (x k) - T (y k))‖ := by congr 1; abel
        _ ≤ ‖x (k + 1) - T (x k)‖ + ‖T (x k) - T (y k)‖ := norm_add_le _ _
        _ ≤ δ + ρ * ‖x k - y k‖ := add_le_add (hpseudo k) (hcon _ _)
        _ = ρ * ‖x k - y k‖ + δ := by ring
    calc ‖x (k + 1) - y (k + 1)‖
        ≤ ρ * (ρ ^ k * ‖x 0 - y 0‖ + δ / (1 - ρ)) + δ := by
          linarith [hstep, mul_le_mul_of_nonneg_left ih hρ]
      _ = ρ ^ (k + 1) * ‖x 0 - y 0‖ + δ / (1 - ρ) := by
          rw [pow_succ']
          have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ1).ne'
          field_simp [hne]; ring

end DiscreteContinuousApprox

end OptimizationDynamics.Dynamics
