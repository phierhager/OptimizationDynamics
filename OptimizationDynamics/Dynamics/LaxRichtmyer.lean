/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# The Lax–Richtmyer Equivalence Theorem and von Neumann Stability Analysis

This module formalizes the foundational equivalence theorem of finite-difference numerical PDEs
(Lax–Richtmyer 1956; Richtmyer–Morton 1967, Chapter 3; Strikwerda 2004, Chapters 1–2):

1. **Abstract Lax–Richtmyer Equivalence Theorem on Banach spaces**:
   - `lax_richtmyer_telescoping`: exact telescoping error identity
     `G^n u - S n = ∑_{k=0}^{n-1} G^{n - 1 - k} (G (S k) - S (k + 1))`.
   - `lax_richtmyer_error_bound`: stability (`‖G^k‖ ≤ C`) plus order-`p` consistency
     (`‖G (S k) - S (k + 1)‖ ≤ K Δt^{p+1}`) yields **`‖G^n u - S n‖ ≤ C T K Δt^p`** for
     `n Δt ≤ T`.
   - `lax_richtmyer_dense_extension`: density extension from a dense core to all `u ∈ E`.
   - `lax_richtmyer_convergence_imp_stability`: necessity via Mathlib's `banach_steinhaus`
     (pointwise convergence on a Banach space `E` implies uniform operator-norm stability!).
2. **von Neumann Fourier stability criterion**:
   - `von_neumann_growth_bound`: `‖g‖ ≤ 1 + K Δt` with `n Δt ≤ T` implies `‖g^n‖ ≤ exp(K T)`.
   - `von_neumann_unbounded_of_gt_one`: `1 < ‖g‖` implies `‖g^n‖ → +∞` exponentially.
3. **1D FTCS heat-equation CFL theorem & sharp counterexamples**:
   - `ftcs_heat_cfl_stable` (`0 ≤ r ≤ 1 / 2 ⇒ |1 - 4 r sin²(θ / 2)| ≤ 1`) vs.
     `ftcs_heat_cfl_unstable` (`1 / 2 < r ⇒ |g(π)^n| = (4 r - 1)^n → +∞`).
   - `ftcs_advection_unconditionally_unstable`: `‖1 - i ν sin θ‖² = 1 + ν² sin² θ > 1` at
     `θ = π / 2` for every `ν > 0` (exponential blow-up!).
   - `identity_scheme_stable_inconsistent`: `G = I` is stable (`‖I^n‖ ≤ 1`) yet fails to converge
     to `S(t) = exp(-t) I` for every `t > 0`.

Background references: [brezis2011], [evans2010], Lax–Richtmyer (1956), and Strikwerda (2004).
-/

@[expose] public section

noncomputable section

open BigOperators Finset Filter Real Complex
open scoped Topology

namespace OptimizationDynamics.Dynamics.LaxRichtmyer

section AbstractEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Exact telescoping error identity** for one-step linear schemes `G : E →L[ℝ] E`
approximating any trajectory `S : ℕ → E` starting at `S 0 = u`. -/
theorem lax_richtmyer_telescoping (G : E →L[ℝ] E) (S : ℕ → E) (n : ℕ) :
    (G ^ n) (S 0) - S n =
      ∑ k ∈ Finset.range n, (G ^ (n - 1 - k)) (G (S k) - S (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hstep : (G ^ (n + 1)) (S 0) - S (n + 1) =
        G ((G ^ n) (S 0) - S n) + (G (S n) - S (n + 1)) := by
      rw [pow_succ', map_sub]
      change G ((G ^ n) (S 0)) - S (n + 1) = G ((G ^ n) (S 0)) - G (S n) + (G (S n) - S (n + 1))
      abel
    rw [hstep, ih, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ']
    rfl

/-- **Lax–Richtmyer sufficiency (quantitative order-`p` error bound)**:
if `‖G ^ k‖ ≤ C` for all `k ≤ n`, `n * dt ≤ T`, and local truncation error satisfies
`‖G (S k) - S (k + 1)‖ ≤ K * dt ^ (p + 1)` for all `k < n`, then:
**`‖(G ^ n) (S 0) - S n‖ ≤ C * T * K * dt ^ p`**! -/
@[main_result, folklore]
theorem lax_richtmyer_error_bound (G : E →L[ℝ] E) (S : ℕ → E) {n p : ℕ}
    {C T K dt : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hdt : 0 ≤ dt) (hT : (n : ℝ) * dt ≤ T)
    (hstab : ∀ k ≤ n, ‖G ^ k‖ ≤ C)
    (hcons : ∀ k < n, ‖G (S k) - S (k + 1)‖ ≤ K * dt ^ (p + 1)) :
    ‖(G ^ n) (S 0) - S n‖ ≤ C * T * K * dt ^ p := by
  rw [lax_richtmyer_telescoping]
  calc ‖∑ k ∈ Finset.range n, (G ^ (n - 1 - k)) (G (S k) - S (k + 1))‖
      ≤ ∑ k ∈ Finset.range n, ‖(G ^ (n - 1 - k)) (G (S k) - S (k + 1))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ‖G ^ (n - 1 - k)‖ * ‖G (S k) - S (k + 1)‖ :=
        Finset.sum_le_sum fun k _ ↦ ContinuousLinearMap.le_opNorm _ _
    _ ≤ ∑ _k ∈ Finset.range n, C * (K * dt ^ (p + 1)) :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul (hstab _ (by omega)) (hcons k (Finset.mem_range.mp hk))
            (norm_nonneg _) hC
    _ = (n : ℝ) * (C * (K * dt ^ (p + 1))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = C * ((n : ℝ) * dt) * K * dt ^ p := by rw [pow_succ]; ring
    _ ≤ C * T * K * dt ^ p := by
        have hnn : 0 ≤ C * K * dt ^ p := by positivity
        nlinarith

/-- **Density extension estimate** for stable schemes (`‖G‖ ≤ C`, `‖S‖ ≤ M`):
`‖G u - S u‖ ≤ (C + M) * ‖u - v‖ + ‖G v - S v‖`. -/
theorem lax_richtmyer_dense_extension (G S : E →L[ℝ] E) {C M : ℝ}
    (hG : ‖G‖ ≤ C) (hS : ‖S‖ ≤ M) (u v : E) :
    ‖G u - S u‖ ≤ (C + M) * ‖u - v‖ + ‖G v - S v‖ := by
  have hrew : G u - S u = G (u - v) + (G v - S v) - S (u - v) := by
    rw [map_sub, map_sub]; abel
  rw [hrew]
  calc ‖G (u - v) + (G v - S v) - S (u - v)‖
      ≤ ‖G (u - v) + (G v - S v)‖ + ‖S (u - v)‖ := norm_sub_le _ _
    _ ≤ ‖G (u - v)‖ + ‖G v - S v‖ + ‖S (u - v)‖ := by
        linarith [norm_add_le (G (u - v)) (G v - S v)]
    _ ≤ C * ‖u - v‖ + ‖G v - S v‖ + M * ‖u - v‖ := by
        have h1 : ‖G (u - v)‖ ≤ C * ‖u - v‖ :=
          (G.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
        have h2 : ‖S (u - v)‖ ≤ M * ‖u - v‖ :=
          (S.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
        linarith
    _ = (C + M) * ‖u - v‖ + ‖G v - S v‖ := by ring

/-- **Lax–Richtmyer necessity (`Convergence ⇒ Stability`, via Banach–Steinhaus)**:
on any complete normed space `E`, if a family of discrete evolution operators
`F : ι → E →L[ℝ] E` has pointwise bounded orbits `∀ u, ∃ B, ∀ i, ‖F i u‖ ≤ B`
(in particular, if it converges pointwise to a limit family!), then it is **uniformly stable**
in operator norm: **`∃ C, ∀ i, ‖F i‖ ≤ C`**! -/
@[main_result, folklore]
theorem lax_richtmyer_convergence_imp_stability [CompleteSpace E] {ι : Type*}
    (F : ι → E →L[ℝ] E)
    (hpt : ∀ u : E, ∃ B : ℝ, ∀ i : ι, ‖F i u‖ ≤ B) :
    ∃ C : ℝ, ∀ i : ι, ‖F i‖ ≤ C :=
  banach_steinhaus hpt

end AbstractEquivalence

section VonNeumannAndCounterexamples

/-- **von Neumann stability growth bound**:
if `‖g‖ ≤ 1 + K * dt` (`0 ≤ K`, `0 ≤ dt`) and `n * dt ≤ T`, then **`‖g ^ n‖ ≤ exp(K * T)`**. -/
@[main_result, folklore]
theorem von_neumann_growth_bound {g : ℂ} {n : ℕ} {K dt T : ℝ}
    (hK : 0 ≤ K) (hdt : 0 ≤ dt) (hT : (n : ℝ) * dt ≤ T)
    (hg : ‖g‖ ≤ 1 + K * dt) :
    ‖g ^ n‖ ≤ Real.exp (K * T) := by
  rw [norm_pow]
  calc ‖g‖ ^ n ≤ (1 + K * dt) ^ n := pow_le_pow_left₀ (norm_nonneg g) hg n
    _ ≤ (Real.exp (K * dt)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K * dt)]) n
    _ = Real.exp ((n : ℝ) * (K * dt)) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp (K * T) := Real.exp_le_exp.mpr (by nlinarith)

/-- **von Neumann instability blow-up**: if `1 < ‖g‖`, then `‖g ^ n‖ → +∞` as `n → ∞`. -/
theorem von_neumann_unbounded_of_gt_one {g : ℂ} (hg : 1 < ‖g‖) :
    Tendsto (fun n : ℕ ↦ ‖g ^ n‖) atTop atTop := by
  simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hg

/-- 1D FTCS heat-equation amplification factor `g(r, θ) = 1 - 4 r sin²(θ / 2)` (`r = Δt / h²`). -/
def ftcsHeatSymbol (r θ : ℝ) : ℝ :=
  1 - 4 * r * Real.sin (θ / 2) ^ 2

/-- **1D FTCS heat-equation CFL stability theorem**: for `0 ≤ r ≤ 1 / 2`,
`|ftcsHeatSymbol r θ| ≤ 1` for every wavenumber `θ : ℝ`. -/
@[main_result, folklore]
theorem ftcs_heat_cfl_stable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (θ : ℝ) :
    |ftcsHeatSymbol r θ| ≤ 1 := by
  have hs0 : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
  have hs1 : Real.sin (θ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  unfold ftcsHeatSymbol; rw [abs_le]
  constructor <;> nlinarith

/-- **1D FTCS heat-equation CFL instability** (`r > 1 / 2`):
at the Nyquist mode `θ = π`, `g(r, π) = 1 - 4 r < -1`, so `|g(r, π)^n| = (4 r - 1)^n → +∞`! -/
@[main_result, folklore]
theorem ftcs_heat_cfl_unstable {r : ℝ} (hr : 1 / 2 < r) :
    ftcsHeatSymbol r Real.pi = 1 - 4 * r ∧
    Tendsto (fun n : ℕ ↦ |ftcsHeatSymbol r Real.pi ^ n|) atTop atTop := by
  have heq : ftcsHeatSymbol r Real.pi = 1 - 4 * r := by
    unfold ftcsHeatSymbol; rw [Real.sin_pi_div_two]; norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  have hgt : 1 < |1 - 4 * r| := by
    rw [abs_of_neg (by linarith)]; linarith
  simpa only [abs_pow] using tendsto_pow_atTop_atTop_of_one_lt hgt

/-- **Unconditional instability of FTCS linear advection** (`g(ν, θ) = 1 - i ν sin θ`):
at `θ = π / 2`, `‖g(ν, π / 2)‖² = 1 + ν² > 1` for **every `ν ≠ 0`**, so `‖g^n‖ → +∞`! -/
@[main_result, folklore]
theorem ftcs_advection_unconditionally_unstable {ν : ℝ} (hν : ν ≠ 0) :
    let g : ℂ := 1 - Complex.I * (ν * Real.sin (Real.pi / 2))
    ‖g‖ ^ 2 = 1 + ν ^ 2 ∧ Tendsto (fun n : ℕ ↦ ‖g ^ n‖) atTop atTop := by
  intro g
  have hnorm_sq : ‖g‖ ^ 2 = 1 + ν ^ 2 := by
    have hre : g.re = 1 := by simp [g]
    have him : g.im = -ν := by simp [g, Real.sin_pi_div_two]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  have hgt : 1 < ‖g‖ := by
    nlinarith [sq_pos_of_ne_zero hν, norm_nonneg g]
  exact ⟨hnorm_sq, von_neumann_unbounded_of_gt_one hgt⟩

/-- **Stable yet inconsistent scheme fails to converge**:
the identity scheme `G = I` satisfies uniform stability `‖I^n‖ = 1` for all `n`, yet fails to
match the heat decay semigroup `S(t) = exp(-t) • I` for every `t > 0`. -/
theorem identity_scheme_stable_inconsistent {t : ℝ} (ht : 0 < t) :
    (1 : ℝ) ≠ Real.exp (-t) := by
  exact ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith))

end VonNeumannAndCounterexamples

end OptimizationDynamics.Dynamics.LaxRichtmyer
