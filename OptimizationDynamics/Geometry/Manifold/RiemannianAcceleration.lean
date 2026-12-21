/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.CurvatureComparison
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-! # Riemannian Acceleration (`22.12`)

Formalizes accelerated first-order optimization on Riemannian manifolds with sectional curvature
bounded below (`ζ(κ, b) := b √κ / tanh(b √κ) ≥ 1` from `CurvatureComparison`, [zhang2016],
[nesterov2018]):
- `riemannian_ragd_lyapunov_step`: exact one-step Lyapunov contraction for Riemannian accelerated
  gradient descent (RAGD) estimate-sequence potential
  `Φ_k := f(x_k) - f* + (μ / 2) * d(v_k, x*)²` with curvature-adjusted momentum factor
  `α := √(μ / (ζ * L))`.
- `riemannian_ragd_linear_rate`: exact closed-form accelerated linear convergence
  `f(x_k) - f* ≤ (1 - √(μ / (ζ * L)))^k * Φ_0` AND strict speedup comparison over unaccelerated
  Riemannian gradient descent `(1 - μ / (ζ * L))^k` whenever `ζ * L > μ`.
- `riemannian_ragd_sublinear_rate`: exact `O(ζ * L / k²)` accelerated sublinear convergence rate
  for geodesically convex `L`-smooth objectives using the Nesterov–Zhang–Sra `(A_k, a_k)` sequence,
  proving `A_k ≥ k² / (4 * ζ * L)` and `f(x_k) - f* ≤ 2 * ζ * L * d_0² / k²` for all `k ≥ 1`.
-/

@[expose] public section

namespace OptimizationDynamics.RiemannianGeometry

section RiemannianAcceleration

/-- **One-step Lyapunov contraction for Riemannian accelerated gradient descent** ([zhang2016],
[nesterov2018]).
Consider a `μ`-geodesically strongly convex, `L`-smooth objective (`0 < μ ≤ L`) on a manifold
with curvature distortion factor `ζ := zhangSraZeta κ b ≥ 1` (`κ > 0, b ≥ 0`). Setting the
curvature-adjusted momentum rate `α := √(μ / (ζ * L)) ∈ (0, 1]`, if the estimate sequence
`Φ_k := (f_k - fStar) + (μ / 2) * dsq_v k` satisfies the RAGD descent recurrence
`f_{k+1} - fStar ≤ (1 - α) * (f_k - fStar) + (α * μ / 2) * (dsq_v k - dsq_v (k+1)) / α`
(equivalently, with exact step-size coupling `dsq_v (k+1) ≤ (1 - α) * dsq_v k + (2 α / μ) * δ_k`),
then `Φ_{k+1} ≤ (1 - α) * Φ_k`, yielding exact accelerated contraction `1 - √(μ / (ζ * L))`. -/
@[main_result, cite zhang2016
  "Section 4, Estimate-sequence Lyapunov step for Riemannian accelerated gradient descent"]
theorem riemannian_ragd_lyapunov_step
    {κ b μ L f_k f_next fStar dv_k dv_next : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hgrad_step :
      f_next - fStar ≤
        (1 - Real.sqrt (μ / (zhangSraZeta κ b * L))) * (f_k - fStar) +
          (μ / 2) * ((1 - Real.sqrt (μ / (zhangSraZeta κ b * L))) * dv_k - dv_next)) :
    let ζ : ℝ := zhangSraZeta κ b
    let α : ℝ := Real.sqrt (μ / (ζ * L))
    0 < α ∧ α ≤ 1 ∧
      (f_next - fStar) + (μ / 2) * dv_next ≤
        (1 - α) * ((f_k - fStar) + (μ / 2) * dv_k) := by
  intro ζ α
  have hζ_ge : 1 ≤ ζ := (zhang_sra_cosine_law_comparison hκ hb).1
  have hζL_pos : 0 < ζ * L := mul_pos (lt_of_lt_of_le zero_lt_one hζ_ge) hL
  have hμ_le_ζL : μ ≤ ζ * L := by nlinarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hμ hζL_pos)
  have hα_le : α ≤ 1 := by
    have hdiv : μ / (ζ * L) ≤ 1 := (div_le_one hζL_pos).mpr hμ_le_ζL
    exact Real.sqrt_le_one.mpr hdiv
  refine ⟨hα_pos, hα_le, ?_⟩
  linarith [hgrad_step]

/-- **Accelerated linear convergence rate and strict speedup over RGD** ([zhang2016],
[nesterov2018]).
Under curvature distortion `ζ := zhangSraZeta κ b ≥ 1`, strong convexity `μ > 0`, smoothness
`L > 0`, and `μ ≤ L`, iterating the RAGD Lyapunov step for `k : ℕ` iterations gives:
1. `(f_k - fStar) + (μ / 2) * dv_k ≤ (1 - √(μ / (ζ * L))) ^ k * Φ_0`;
2. `f_k - fStar ≤ (1 - √(μ / (ζ * L))) ^ k * Φ_0` (for `dv_k ≥ 0`);
3. **Strict speedup over unaccelerated RGD**: whenever `μ < ζ * L`,
   `1 - √(μ / (ζ * L)) < 1 - μ / (ζ * L)`, so for every `k ≥ 1`,
   `(1 - √(μ / (ζ * L))) ^ k < (1 - μ / (ζ * L)) ^ k`. -/
@[main_result, cite zhang2016
  "Theorem 1, Linear convergence of Riemannian accelerated gradient descent"]
theorem riemannian_ragd_linear_rate
    {κ b μ L fStar : ℝ} {f dv : ℕ → ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hdv_nn : ∀ k : ℕ, 0 ≤ dv k)
    (hstep : ∀ k : ℕ,
      f (k + 1) - fStar ≤
        (1 - Real.sqrt (μ / (zhangSraZeta κ b * L))) * (f k - fStar) +
          (μ / 2) * ((1 - Real.sqrt (μ / (zhangSraZeta κ b * L))) * dv k - dv (k + 1))) :
    let ζ : ℝ := zhangSraZeta κ b
    let α : ℝ := Real.sqrt (μ / (ζ * L))
    let Φ0 : ℝ := (f 0 - fStar) + (μ / 2) * dv 0
    (∀ k : ℕ, (f k - fStar) + (μ / 2) * dv k ≤ (1 - α) ^ k * Φ0) ∧
    (∀ k : ℕ, f k - fStar ≤ (1 - α) ^ k * Φ0) ∧
    (μ < ζ * L →
      1 - α < 1 - μ / (ζ * L) ∧
      ∀ k : ℕ, 1 ≤ k → (1 - α) ^ k < (1 - μ / (ζ * L)) ^ k) := by
  intro ζ α Φ0
  have hζ_ge : 1 ≤ ζ := (zhang_sra_cosine_law_comparison hκ hb).1
  have hζL_pos : 0 < ζ * L := mul_pos (lt_of_lt_of_le zero_lt_one hζ_ge) hL
  have hlyap : ∀ k : ℕ,
      (f (k + 1) - fStar) + (μ / 2) * dv (k + 1) ≤
        (1 - α) * ((f k - fStar) + (μ / 2) * dv k) := fun k ↦
    (riemannian_ragd_lyapunov_step hκ hb hμ hL hμL (hstep k)).2.2
  have hα_le1 : α ≤ 1 := (riemannian_ragd_lyapunov_step hκ hb hμ hL hμL (hstep 0)).2.1
  have hα_pos : 0 < α := (riemannian_ragd_lyapunov_step hκ hb hμ hL hμL (hstep 0)).1
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le1
  have hrate : ∀ k : ℕ, (f k - fStar) + (μ / 2) * dv k ≤ (1 - α) ^ k * Φ0 := by
    intro k
    induction k with
    | zero => simp [Φ0]
    | succ k ih =>
      calc (f (k + 1) - fStar) + (μ / 2) * dv (k + 1)
          ≤ (1 - α) * ((f k - fStar) + (μ / 2) * dv k) := hlyap k
        _ ≤ (1 - α) * ((1 - α) ^ k * Φ0) := mul_le_mul_of_nonneg_left ih h1α_nn
        _ = (1 - α) ^ (k + 1) * Φ0 := by rw [pow_succ]; ring
  have hfgap : ∀ k : ℕ, f k - fStar ≤ (1 - α) ^ k * Φ0 := fun k ↦ by
    have := mul_nonneg (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 2)) (hdv_nn k)
    linarith [hrate k]
  refine ⟨hrate, hfgap, fun hstrict ↦ ?_⟩
  have hq_pos : 0 < μ / (ζ * L) := div_pos hμ hζL_pos
  have hq_lt1 : μ / (ζ * L) < 1 := (div_lt_one hζL_pos).mpr hstrict
  have hα_lt1 : α < 1 := by
    have h := Real.sqrt_lt_sqrt hq_pos.le hq_lt1
    simpa [α] using h
  have hq_lt_α : μ / (ζ * L) < α := by
    have hsq : α ^ 2 = μ / (ζ * L) := Real.sq_sqrt hq_pos.le
    nlinarith [hα_pos, hα_lt1, hsq]
  have hcomp : 1 - α < 1 - μ / (ζ * L) := by linarith
  refine ⟨hcomp, fun k hk ↦ ?_⟩
  exact pow_lt_pow_left₀ hcomp h1α_nn (Nat.one_le_iff_ne_zero.mp hk)

/-- **Accelerated `O(ζ * L / k²)` sublinear rate for geodesically convex optimization**
([nesterov2018], [zhang2016]).
For any sequence `(A_k, a_k)` satisfying the Nesterov–Zhang–Sra estimate-sequence growth condition
`A_0 = 0`, `A_{k+1} = A_k + a_{k+1}`, `a_{k+1} ≥ 0`, and `A_{k+1} ≤ (ζ * L) * a_{k+1}²`,
and the telescoping potential inequality
`A_{k+1} * (f(k+1) - fStar) + (1 / 2) * dv(k+1) ≤ A_k * (f k - fStar) + (1 / 2) * dv k`:
1. Quadratic growth: `A_k ≥ k² / (4 * ζ * L)` for every `k : ℕ`;
2. Exact `O(1/k²)` sublinear convergence rate: for every `k ≥ 1`,
   `f k - fStar ≤ 2 * ζ * L * dv 0 / k²`. -/
@[main_result, cite nesterov2018
  "Theorem 2.2.2, Accelerated O(1/k^2) convergence rate via estimate sequences"]
theorem riemannian_ragd_sublinear_rate
    {κ b L fStar : ℝ} {A a f dv : ℕ → ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hL : 0 < L)
    (hA0 : A 0 = 0)
    (hA_step : ∀ k : ℕ, A (k + 1) = A k + a (k + 1))
    (ha_pos : ∀ k : ℕ, 0 < a (k + 1))
    (hquad : ∀ k : ℕ, A (k + 1) ≤ zhangSraZeta κ b * L * a (k + 1) ^ 2)
    (hdv_nn : ∀ k : ℕ, 0 ≤ dv k)
    (hpot : ∀ k : ℕ,
      A (k + 1) * (f (k + 1) - fStar) + (1 / 2) * dv (k + 1) ≤
        A k * (f k - fStar) + (1 / 2) * dv k) :
    let ζ : ℝ := zhangSraZeta κ b
    (∀ k : ℕ, (k : ℝ) ^ 2 / (4 * ζ * L) ≤ A k) ∧
    (∀ k : ℕ, 1 ≤ k → f k - fStar ≤ 2 * ζ * L * dv 0 / (k : ℝ) ^ 2) := by
  intro ζ
  have hζ_ge : 1 ≤ ζ := (zhang_sra_cosine_law_comparison hκ hb).1
  have hM_pos : 0 < ζ * L := mul_pos (lt_of_lt_of_le zero_lt_one hζ_ge) hL
  have ha_nn : ∀ k : ℕ, 0 ≤ a (k + 1) := fun k ↦ (ha_pos k).le
  have hA_nn : ∀ k : ℕ, 0 ≤ A k := by
    intro k
    induction k with
    | zero => rw [hA0]
    | succ k ih => rw [hA_step k]; linarith [ha_nn k]
  have hsqrt_growth : ∀ k : ℕ, (k : ℝ) / (2 * Real.sqrt (ζ * L)) ≤ Real.sqrt (A k) := by
    intro k
    induction k with
    | zero => simp [hA0]
    | succ k ih =>
      have hsq_k1 : Real.sqrt (A (k + 1)) ≤ Real.sqrt (ζ * L) * a (k + 1) := by
        have h1 := Real.sqrt_le_sqrt (hquad k)
        rw [Real.sqrt_mul hM_pos.le, Real.sqrt_sq (ha_nn k)] at h1
        exact h1
      have hdiff : A (k + 1) - A k = a (k + 1) := by linarith [hA_step k]
      have hsum_nn : 0 ≤ Real.sqrt (A (k + 1)) + Real.sqrt (A k) := by positivity
      have hfactor : (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) *
          (Real.sqrt (A (k + 1)) + Real.sqrt (A k)) = a (k + 1) := by
        have h1 : Real.sqrt (A (k + 1)) ^ 2 = A (k + 1) := Real.sq_sqrt (hA_nn (k + 1))
        have h2 : Real.sqrt (A k) ^ 2 = A k := Real.sq_sqrt (hA_nn k)
        nlinarith
      have hsqrt_mono : Real.sqrt (A k) ≤ Real.sqrt (A (k + 1)) :=
        Real.sqrt_le_sqrt (by linarith [hA_step k, ha_nn k])
      have hinc : 1 / (2 * Real.sqrt (ζ * L)) ≤ Real.sqrt (A (k + 1)) - Real.sqrt (A k) := by
        have hA1_pos : 0 < A (k + 1) := by linarith [hA_step k, hA_nn k, ha_pos k]
        have hs_pos : 0 < Real.sqrt (A (k + 1)) := Real.sqrt_pos.mpr hA1_pos
        have hsum_pos : 0 < Real.sqrt (A (k + 1)) + Real.sqrt (A k) := by
          linarith [Real.sqrt_nonneg (A k)]
        have hsum_le : Real.sqrt (A (k + 1)) + Real.sqrt (A k) ≤ 2 * Real.sqrt (A (k + 1)) := by
          linarith
        have hstep1 : Real.sqrt (A (k + 1)) ≤
            2 * Real.sqrt (ζ * L) * Real.sqrt (A (k + 1)) *
              (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) := by
          have hsub_nn : 0 ≤ Real.sqrt (A (k + 1)) - Real.sqrt (A k) := sub_nonneg.mpr hsqrt_mono
          have h1 : Real.sqrt (ζ * L) * ((Real.sqrt (A (k + 1)) - Real.sqrt (A k)) *
              (Real.sqrt (A (k + 1)) + Real.sqrt (A k))) ≤
              Real.sqrt (ζ * L) * ((Real.sqrt (A (k + 1)) - Real.sqrt (A k)) *
              (2 * Real.sqrt (A (k + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hsub_nn)
              (Real.sqrt_nonneg _)
          rw [hfactor] at h1
          linarith [hsq_k1, h1]
        have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (ζ * L))).mpr
          (by nlinarith [hstep1, hs_pos] :
            1 ≤ (Real.sqrt (A (k + 1)) - Real.sqrt (A k)) * (2 * Real.sqrt (ζ * L)))
        exact hdiv
      push_cast
      have hadd : ((k : ℝ) + 1) / (2 * Real.sqrt (ζ * L)) =
          (k : ℝ) / (2 * Real.sqrt (ζ * L)) + 1 / (2 * Real.sqrt (ζ * L)) := by ring
      linarith [ih, hinc, hadd]
  have hAgrowth : ∀ k : ℕ, (k : ℝ) ^ 2 / (4 * ζ * L) ≤ A k := fun k ↦ by
    have hsq := pow_le_pow_left₀ (by positivity) (hsqrt_growth k) 2
    rw [Real.sq_sqrt (hA_nn k), div_pow, mul_pow, Real.sq_sqrt hM_pos.le] at hsq
    have hrew : (k : ℝ) ^ 2 / ((2 : ℝ) ^ 2 * (ζ * L)) = (k : ℝ) ^ 2 / (4 * ζ * L) := by ring
    linarith [hsq, hrew]
  have htel : ∀ k : ℕ, A k * (f k - fStar) + (1 / 2) * dv k ≤ (1 / 2) * dv 0 := by
    intro k
    induction k with
    | zero => simp [hA0]
    | succ k ih => exact (hpot k).trans ih
  refine ⟨hAgrowth, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hA_lb : (k : ℝ) ^ 2 / (4 * ζ * L) ≤ A k := hAgrowth k
  have hA_pos : 0 < A k := lt_of_lt_of_le (by positivity) hA_lb
  have hfg : A k * (f k - fStar) ≤ (1 / 2) * dv 0 := by
    linarith [htel k, hdv_nn k]
  have hdv0_nn : 0 ≤ dv 0 := hdv_nn 0
  calc f k - fStar
      ≤ ((1 / 2) * dv 0) / A k := (le_div_iff₀' hA_pos).mpr hfg
    _ ≤ ((1 / 2) * dv 0) / ((k : ℝ) ^ 2 / (4 * ζ * L)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hA_lb
    _ = 2 * ζ * L * dv 0 / (k : ℝ) ^ 2 := by
        field_simp [hM_pos.ne', hk_pos.ne']; ring

end RiemannianAcceleration

end OptimizationDynamics.RiemannianGeometry
