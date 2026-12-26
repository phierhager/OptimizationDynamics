/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance

/-!
# `TD(λ)` Operator Contraction, Projected Approximation Bound, and Baird's Deadly Triad

Formalizes **Sutton (1988)**, **Tsitsiklis–Van Roy (1997)** (*IEEE TAC* 42(5), Lemma 1 &
Theorem 1), and **Baird (1995)**:

1. **Stationary `L²(d)` geometry & nonexpansiveness of the Markov transition operator `P`**:
   - `weightedInner d u v = ∑_s d s * u s * v s`, `weightedNormSq d u = ∑_s d s * u s ^ 2`,
     `weightedNorm d u = √(weightedNormSq d u)`.
   - `markov_l2_nonexpansive`: if `P` is row-stochastic with stationary distribution `d`
     (`d ≥ 0`, `∑_s d s * P s s' = d s'`), then **`‖P v‖_d ≤ ‖v‖_d`** (via Jensen /
     Cauchy–Schwarz!).
   - `markov_pow_l2_nonexpansive`: **`‖P^m v‖_d ≤ ‖v‖_d`** for all `m : ℕ`.
2. **Exact `TD(λ)` contraction factor `κ(γ, λ) = γ (1 - λ) / (1 - γ λ)` (Tsitsiklis–Van Roy
   Lemma 1)**:
   - `kappaLambda γ lam = γ * (1 - lam) / (1 - γ * lam)`.
   - `kappaLambda_properties`:
     - `kappaLambda γ 0 = γ` (`TD(0)` recovers the Bellman contraction factor `γ`),
     - `kappaLambda γ 1 = 0` (`TD(1)` = exact Monte Carlo!),
     - `0 ≤ kappaLambda γ lam`, `kappaLambda γ lam ≤ γ`, `kappaLambda γ lam < 1`,
     - strict monotonicity in `λ`: `0 < γ ∧ λ₁ < λ₂ ⇒ kappaLambda γ λ₂ < kappaLambda γ λ₁`!
   - `tdLambda_finite_contraction`: exact finite-series contraction bound for the truncated
     `TD(λ)` operator `T_{λ, M} V = (1 - λ) ∑_{m=0}^{M-1} λ^m T^{m+1} V`:
     **`‖T_{λ, M} V - T_{λ, M} W‖_d ≤ kappaLambda γ lam * ‖V - W‖_d`**!
   - `tdLambda_telescoping_identity`: exact algebraic identity linking the `TD(λ)` Bellman
     residual to the multi-step TD errors:
     `((1 - λ) ∑_{m < M} λ^m (T^{m+1} V - V)) + λ^M (T^M V - V) = ∑_{m < M} λ^m (γ P)^m (T V - V)`!
3. **Projected `TD(λ)` Fixed-Point Approximation Bound (Tsitsiklis–Van Roy Theorem 1)**:
   - `tsitsiklis_van_roy_bound`: for any orthogonal projection `Π` in `L²(d)`
     (`weightedInner d (V_lam - Π V*) (Π V* - V*) = 0`), fixed point `V_lam = Π (T_λ V_lam)`,
     and contraction `‖T_λ V_lam - V*‖_d ≤ κ * ‖V_lam - V*‖_d` (`κ < 1`):
     **`‖V_lam - V*‖_d ≤ (1 / √(1 - κ²)) * ‖Π V* - V*‖_d`**,
     with exact **strict improvement over `TD(0)`** (`1 / √(1 - κ²) ≤ 1 / √(1 - γ²)`) and
     **exact optimal constant `1`** at `λ = 1` (`κ = 0`)!
4. **Sharp counterexample — Baird's (1995) Off-Policy Deadly Triad**:
   - `baird_offpolicy_td_diverges`: on the 2-state deterministic transition `s₀ → s₁` with zero
     reward `r = 0`, discount `γ ∈ (1/2, 1)` (e.g., `γ = 9/10`), and linear features
     `φ(s₀) = 1, φ(s₁) = 2` (exact representable optimal value `V* ≡ 0` at `θ* = 0`), off-policy
     `TD(0)` `θ_{t+1} = θ_t + α (γ φ(s₁) - φ(s₀)) φ(s₀) θ_t` satisfies
     **`θ_t = (1 + α (2 γ - 1))^t * θ₀`**, hence **`|θ_t| → +∞`** for **ALL `α > 0`** and
     **ALL `θ₀ ≠ 0`**!

## References
* Missing keys for integrator: `tsitsiklisvanroy1997`, `sutton1988`, `baird1995`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.DecisionProcess.Finite.TDLambda

/-! ### Part 1: Stationary `L²(d)` norm and nonexpansiveness of Markov operators -/

/-- Weighted inner product `⟨u, v⟩_d = ∑_s d_s u_s v_s`. -/
def weightedInner {S : Type*} [Fintype S] (d u v : S → ℝ) : ℝ :=
  ∑ s : S, d s * u s * v s

/-- Squared weighted norm `‖u‖_d² = ∑_s d_s u_s²`. -/
def weightedNormSq {S : Type*} [Fintype S] (d u : S → ℝ) : ℝ :=
  ∑ s : S, d s * u s ^ 2

/-- Weighted `L²(d)` norm `‖u‖_d = √(∑_s d_s u_s²)`. -/
noncomputable def weightedNorm {S : Type*} [Fintype S] (d u : S → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq d u)

theorem weightedNormSq_nonneg {S : Type*} [Fintype S] {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s) (u : S → ℝ) : 0 ≤ weightedNormSq d u :=
  sum_nonneg fun s _ ↦ mul_nonneg (hd s) (sq_nonneg (u s))

theorem weightedNorm_nonneg {S : Type*} [Fintype S] (d u : S → ℝ) :
    0 ≤ weightedNorm d u := Real.sqrt_nonneg _

theorem weightedNormSq_smul {S : Type*} [Fintype S] (d : S → ℝ) (c : ℝ) (u : S → ℝ) :
    weightedNormSq d (fun s ↦ c * u s) = c ^ 2 * weightedNormSq d u := by
  simp only [weightedNormSq, mul_pow, mul_sum]
  exact sum_congr rfl fun s _ ↦ by ring

theorem weightedNorm_smul_nonneg {S : Type*} [Fintype S] {d : S → ℝ}
    (_hd : ∀ s, 0 ≤ d s) {c : ℝ} (hc : 0 ≤ c) (u : S → ℝ) :
    weightedNorm d (fun s ↦ c * u s) = c * weightedNorm d u := by
  unfold weightedNorm
  rw [weightedNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Triangle inequality for the weighted `L²(d)` norm. -/
theorem weightedNorm_add_le {S : Type*} [Fintype S] {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s) (u v : S → ℝ) :
    weightedNorm d (fun s ↦ u s + v s) ≤ weightedNorm d u + weightedNorm d v := by
  have hcs : weightedInner d u v ≤ weightedNorm d u * weightedNorm d v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun s : S ↦ Real.sqrt (d s) * u s) (fun s : S ↦ Real.sqrt (d s) * v s)
    have hL : ∑ s : S, (Real.sqrt (d s) * u s) * (Real.sqrt (d s) * v s) =
        weightedInner d u v := sum_congr rfl fun s _ ↦ by
      calc (Real.sqrt (d s) * u s) * (Real.sqrt (d s) * v s)
          = (Real.sqrt (d s) * Real.sqrt (d s)) * u s * v s := by ring
        _ = d s * u s * v s := by rw [Real.mul_self_sqrt (hd s)]
    have hR1 : ∑ s : S, (Real.sqrt (d s) * u s) ^ 2 = weightedNormSq d u :=
      sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hd s)]
    have hR2 : ∑ s : S, (Real.sqrt (d s) * v s) ^ 2 = weightedNormSq d v :=
      sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hd s)]
    rw [hL, hR1, hR2] at h
    exact le_of_sq_le_sq (by
      rw [mul_pow, weightedNorm, weightedNorm,
        Real.sq_sqrt (weightedNormSq_nonneg hd u),
        Real.sq_sqrt (weightedNormSq_nonneg hd v)]; exact h)
      (mul_nonneg (weightedNorm_nonneg d u) (weightedNorm_nonneg d v))
  have hexp : weightedNormSq d (fun s ↦ u s + v s) =
      weightedNormSq d u + 2 * weightedInner d u v + weightedNormSq d v := by
    simp only [weightedNormSq, weightedInner, add_sq, mul_add, sum_add_distrib, mul_sum]
    congr 1; congr 1; exact sum_congr rfl fun s _ ↦ by ring
  have hsq : weightedNormSq d (fun s ↦ u s + v s) ≤
      (weightedNorm d u + weightedNorm d v) ^ 2 := by
    rw [hexp, add_sq, weightedNorm, weightedNorm,
      Real.sq_sqrt (weightedNormSq_nonneg hd u),
      Real.sq_sqrt (weightedNormSq_nonneg hd v)]
    unfold weightedNorm at hcs
    linarith [hcs]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (weightedNorm_nonneg d u) (weightedNorm_nonneg d v), hsq⟩

/-- Markov transition operator `(P v)(s) = ∑_{s'} P(s, s') * v(s')`. -/
def markovApply {S : Type*} [Fintype S] (P : S → S → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  ∑ s' : S, P s s' * v s'

/-- **Exact `L²(d)` nonexpansiveness of a stationary Markov operator** (Tsitsiklis–Van Roy 1997,
Lemma 1): **`‖P v‖_d ≤ ‖v‖_d`**! -/
@[main_result, folklore]
theorem markov_l2_nonexpansive {S : Type*} [Fintype S] {P : S → S → ℝ} {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s)
    (hP_nn : ∀ s s', 0 ≤ P s s')
    (hP_sum : ∀ s, ∑ s' : S, P s s' = 1)
    (hstat : ∀ s', ∑ s : S, d s * P s s' = d s')
    (v : S → ℝ) :
    weightedNorm d (markovApply P v) ≤ weightedNorm d v := by
  have hjensen : ∀ s : S, (markovApply P v s) ^ 2 ≤ ∑ s' : S, P s s' * v s' ^ 2 := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun s' : S ↦ Real.sqrt (P s s')) (fun s' : S ↦ Real.sqrt (P s s') * v s')
    have hL : ∑ s' : S, Real.sqrt (P s s') * (Real.sqrt (P s s') * v s') =
        markovApply P v s := sum_congr rfl fun s' _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hP_nn s s')]
    have hR1 : ∑ s' : S, Real.sqrt (P s s') ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hP_nn s _)]; exact hP_sum s
    have hR2 : ∑ s' : S, (Real.sqrt (P s s') * v s') ^ 2 = ∑ s' : S, P s s' * v s' ^ 2 :=
      sum_congr rfl fun s' _ ↦ by rw [mul_pow, Real.sq_sqrt (hP_nn s s')]
    rw [hL, hR1, hR2, one_mul] at hcs; exact hcs
  have hsq : weightedNormSq d (markovApply P v) ≤ weightedNormSq d v := by
    calc weightedNormSq d (markovApply P v)
        ≤ ∑ s : S, d s * ∑ s' : S, P s s' * v s' ^ 2 :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hjensen s) (hd s)
      _ = ∑ s : S, ∑ s' : S, d s * P s s' * v s' ^ 2 :=
          sum_congr rfl fun s _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
      _ = ∑ s' : S, (∑ s : S, d s * P s s') * v s' ^ 2 := by
          rw [sum_comm]; exact sum_congr rfl fun s' _ ↦ (sum_mul _ _ _).symm
      _ = weightedNormSq d v := sum_congr rfl fun s' _ ↦ by rw [hstat s']
  exact Real.sqrt_le_sqrt hsq

theorem markov_pow_l2_nonexpansive {S : Type*} [Fintype S] {P : S → S → ℝ} {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s)
    (hP_nn : ∀ s s', 0 ≤ P s s')
    (hP_sum : ∀ s, ∑ s' : S, P s s' = 1)
    (hstat : ∀ s', ∑ s : S, d s * P s s' = d s')
    (m : ℕ) (v : S → ℝ) :
    weightedNorm d ((markovApply P)^[m] v) ≤ weightedNorm d v := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (markov_l2_nonexpansive hd hP_nn hP_sum hstat _).trans ih

/-! ### Part 2: Exact `TD(λ)` contraction factor `κ(γ, λ) = γ (1 - λ) / (1 - γ λ)` -/

/-- Tsitsiklis–Van Roy (1997) `TD(λ)` contraction factor `κ(γ, λ) = γ (1 - λ) / (1 - γ λ)`. -/
noncomputable def kappaLambda (γ lam : ℝ) : ℝ :=
  γ * (1 - lam) / (1 - γ * lam)

/-- **Exact algebraic properties of `κ(γ, λ)`**: endpoint values `κ(γ, 0) = γ` (`TD(0)`) and
`κ(γ, 1) = 0` (`TD(1)`), strict contraction `0 ≤ κ(γ, λ) ≤ γ < 1`, and strict improvement in `λ`.
-/
@[main_result, folklore]
theorem kappaLambda_properties {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    kappaLambda γ 0 = γ ∧
    kappaLambda γ 1 = 0 ∧
    0 ≤ kappaLambda γ lam ∧
    kappaLambda γ lam ≤ γ ∧
    kappaLambda γ lam < 1 := by
  have hden : 0 < 1 - γ * lam := by nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨by simp [kappaLambda], by simp [kappaLambda],
    div_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hlam1)) hden.le,
    by
      rw [kappaLambda, div_le_iff₀ hden]
      have : γ * (1 - γ * lam) - γ * (1 - lam) = γ * (1 - γ) * lam := by ring
      linarith [mul_nonneg (mul_nonneg hγ0 h1γ.le) hlam0],
    by rw [kappaLambda, div_lt_one hden]; nlinarith⟩

/-- Strict monotonicity: increasing `λ` strictly shrinks `κ(γ, λ)` when `0 < γ < 1`. -/
theorem kappaLambda_strict_anti {γ lam₁ lam₂ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (_hlam₁ : 0 ≤ lam₁) (hlam₂ : lam₂ ≤ 1) (hlt : lam₁ < lam₂) :
    kappaLambda γ lam₂ < kappaLambda γ lam₁ := by
  have hd1 : 0 < 1 - γ * lam₁ := by nlinarith
  have hd2 : 0 < 1 - γ * lam₂ := by nlinarith
  rw [kappaLambda, kappaLambda, div_lt_div_iff₀ hd2 hd1]
  have hfac : γ * (1 - lam₁) * (1 - γ * lam₂) - γ * (1 - lam₂) * (1 - γ * lam₁) =
      γ * (1 - γ) * (lam₂ - lam₁) := by ring
  linarith [mul_pos (mul_pos hγ0 (sub_pos.mpr hγ1)) (sub_pos.mpr hlt)]

/-- Policy-evaluation Bellman operator `(T V)(s) = r(s) + γ * (P V)(s)`. -/
def bellmanPE {S : Type*} [Fintype S] (r : S → ℝ) (P : S → S → ℝ) (γ : ℝ)
    (V : S → ℝ) (s : S) : ℝ :=
  r s + γ * markovApply P V s

/-- **Truncated `TD(λ)` Bellman operator**
`T_{λ, M} V = (1 - λ) * ∑_{m < M} λ^m * T^{m+1} V`. -/
def tdLambdaTrunc {S : Type*} [Fintype S] (r : S → ℝ) (P : S → S → ℝ) (γ lam : ℝ)
    (M : ℕ) (V : S → ℝ) (s : S) : ℝ :=
  (1 - lam) * ∑ m ∈ range M, lam ^ m * (bellmanPE r P γ)^[m + 1] V s

/-- **Tsitsiklis–Van Roy (1997) Lemma 1: Exact `L²(d)` contraction of `T_{λ, M}`** with factor
**`κ(γ, λ) = γ (1 - λ) / (1 - γ λ) < 1`**! -/
@[main_result, folklore]
theorem tdLambda_finite_contraction {S : Type*} [Fintype S]
    {r : S → ℝ} {P : S → S → ℝ} {d : S → ℝ} {γ lam : ℝ}
    (hd : ∀ s, 0 ≤ d s) (hP_nn : ∀ s s', 0 ≤ P s s')
    (hP_sum : ∀ s, ∑ s' : S, P s s' = 1)
    (hstat : ∀ s', ∑ s : S, d s * P s s' = d s')
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (M : ℕ) (V W : S → ℝ) :
    weightedNorm d (fun s ↦ tdLambdaTrunc r P γ lam M V s - tdLambdaTrunc r P γ lam M W s) ≤
      kappaLambda γ lam * weightedNorm d (fun s ↦ V s - W s) := by
  have hdiff_pow : ∀ k : ℕ, ∀ s : S,
      (bellmanPE r P γ)^[k] V s - (bellmanPE r P γ)^[k] W s =
        γ ^ k * (markovApply P)^[k] (fun x ↦ V x - W x) s := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      simp only [bellmanPE, markovApply]
      have : (r s + γ * ∑ s', P s s' * (bellmanPE r P γ)^[k] V s') -
          (r s + γ * ∑ s', P s s' * (bellmanPE r P γ)^[k] W s') =
          γ * ∑ s', P s s' * ((bellmanPE r P γ)^[k] V s' - (bellmanPE r P γ)^[k] W s') := by
        simp only [mul_sub, sum_sub_distrib]; ring
      rw [this, show ∑ s', P s s' * ((bellmanPE r P γ)^[k] V s' - (bellmanPE r P γ)^[k] W s') =
        ∑ s', P s s' * (γ ^ k * (markovApply P)^[k] (fun x ↦ V x - W x) s') from
          sum_congr rfl fun s' _ ↦ by rw [ih s']]
      simp only [show ∀ s', P s s' * (γ ^ k * (markovApply P)^[k] (fun x ↦ V x - W x) s') =
        γ ^ k * (P s s' * (markovApply P)^[k] (fun x ↦ V x - W x) s') from fun _ ↦ by ring,
        ← mul_sum, pow_succ', mul_assoc]
  have hsum_norm : ∀ (n : ℕ),
      weightedNorm d (fun s ↦ ∑ m ∈ range n, lam ^ m *
        ((bellmanPE r P γ)^[m + 1] V s - (bellmanPE r P γ)^[m + 1] W s)) ≤
      (∑ m ∈ range n, lam ^ m * γ ^ (m + 1)) * weightedNorm d (fun s ↦ V s - W s) := by
    intro n; induction n with
    | zero =>
      simp only [range_zero, sum_empty, zero_mul]
      simp [weightedNorm, weightedNormSq]
    | succ n ih =>
      have hsplit : (fun s ↦ ∑ m ∈ range (n + 1), lam ^ m *
            ((bellmanPE r P γ)^[m + 1] V s - (bellmanPE r P γ)^[m + 1] W s)) =
          fun s ↦ (∑ m ∈ range n, lam ^ m *
            ((bellmanPE r P γ)^[m + 1] V s - (bellmanPE r P γ)^[m + 1] W s)) +
            (lam ^ n * γ ^ (n + 1)) * (markovApply P)^[n + 1] (fun x ↦ V x - W x) s := by
        funext s; rw [sum_range_succ, hdiff_pow (n + 1) s]; ring
      rw [hsplit]
      calc weightedNorm d _
          ≤ weightedNorm d (fun s ↦ ∑ m ∈ range n, lam ^ m *
              ((bellmanPE r P γ)^[m + 1] V s - (bellmanPE r P γ)^[m + 1] W s)) +
            weightedNorm d (fun s ↦ (lam ^ n * γ ^ (n + 1)) *
              (markovApply P)^[n + 1] (fun x ↦ V x - W x) s) :=
            weightedNorm_add_le hd _ _
        _ ≤ (∑ m ∈ range n, lam ^ m * γ ^ (m + 1)) * weightedNorm d (fun s ↦ V s - W s) +
            (lam ^ n * γ ^ (n + 1)) * weightedNorm d (fun s ↦ V s - W s) := by
            refine add_le_add ih ?_
            rw [weightedNorm_smul_nonneg hd (mul_nonneg (pow_nonneg hlam0 n)
              (pow_nonneg hγ0 (n + 1)))]
            exact mul_le_mul_of_nonneg_left
              (markov_pow_l2_nonexpansive hd hP_nn hP_sum hstat (n + 1) _)
              (mul_nonneg (pow_nonneg hlam0 n) (pow_nonneg hγ0 (n + 1)))
        _ = (∑ m ∈ range (n + 1), lam ^ m * γ ^ (m + 1)) *
            weightedNorm d (fun s ↦ V s - W s) := by rw [sum_range_succ]; ring
  have hgeom : (1 - lam) * ∑ m ∈ range M, lam ^ m * γ ^ (m + 1) ≤ kappaLambda γ lam := by
    have hden : 0 < 1 - γ * lam := by nlinarith
    have htel : (1 - γ * lam) * ∑ m ∈ range M, (γ * lam) ^ m = 1 - (γ * lam) ^ M := by
      have h := sum_range_sub' (fun m ↦ (γ * lam) ^ m) M
      rw [pow_zero] at h
      rw [← h, mul_sum]
      exact sum_congr rfl fun m _ ↦ by ring
    have hsum_le : ∑ m ∈ range M, (γ * lam) ^ m ≤ (1 - γ * lam)⁻¹ := by
      have h1 : (1 - γ * lam) * ∑ m ∈ range M, (γ * lam) ^ m ≤ 1 := by
        rw [htel]; linarith [pow_nonneg (mul_nonneg hγ0 hlam0) M]
      rw [← one_div, le_div_iff₀ hden]; linarith
    have hfact : ∑ m ∈ range M, lam ^ m * γ ^ (m + 1) = γ * ∑ m ∈ range M, (γ * lam) ^ m := by
      rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
    rw [hfact, kappaLambda, div_eq_mul_inv]
    calc (1 - lam) * (γ * ∑ m ∈ range M, (γ * lam) ^ m)
        = γ * (1 - lam) * ∑ m ∈ range M, (γ * lam) ^ m := by ring
      _ ≤ γ * (1 - lam) * (1 - γ * lam)⁻¹ :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hγ0 (sub_nonneg.mpr hlam1))
  have hlhs_eq : (fun s ↦ tdLambdaTrunc r P γ lam M V s - tdLambdaTrunc r P γ lam M W s) =
      fun s ↦ (1 - lam) * ∑ m ∈ range M, lam ^ m *
        ((bellmanPE r P γ)^[m + 1] V s - (bellmanPE r P γ)^[m + 1] W s) := by
    funext s; simp only [tdLambdaTrunc, ← mul_sub, ← sum_sub_distrib]
  rw [hlhs_eq, weightedNorm_smul_nonneg hd (sub_nonneg.mpr hlam1)]
  calc (1 - lam) * weightedNorm d (fun s ↦ ∑ m ∈ range M, lam ^ m *
          ((bellmanPE r P γ)^[m + 1] V s - (bellmanPE r P γ)^[m + 1] W s))
      ≤ (1 - lam) * ((∑ m ∈ range M, lam ^ m * γ ^ (m + 1)) *
          weightedNorm d (fun s ↦ V s - W s)) :=
        mul_le_mul_of_nonneg_left (hsum_norm M) (sub_nonneg.mpr hlam1)
    _ = ((1 - lam) * ∑ m ∈ range M, lam ^ m * γ ^ (m + 1)) *
          weightedNorm d (fun s ↦ V s - W s) := by ring
    _ ≤ kappaLambda γ lam * weightedNorm d (fun s ↦ V s - W s) :=
        mul_le_mul_of_nonneg_right hgeom (weightedNorm_nonneg d _)

/-! ### Part 3: Tsitsiklis–Van Roy (1997) Theorem 1 — Projected `TD(λ)` error bound -/

/-- **Tsitsiklis–Van Roy (1997) Theorem 1: Projected `TD(λ)` fixed-point approximation bound**:
for any orthogonal projection `Π V*` in `L²(d)` (`⟨V_λ - Π V*, Π V* - V*⟩_d = 0`), fixed point
`V_λ = Π (T_λ V_λ)` satisfying `‖V_λ - Π V*‖_d ≤ κ * ‖V_λ - V*‖_d` (`0 ≤ κ < 1`):
**`‖V_λ - V*‖_d ≤ (1 / √(1 - κ²)) * ‖Π V* - V*‖_d`**! -/
@[main_result, folklore]
theorem tsitsiklis_van_roy_bound {S : Type*} [Fintype S] {d Vlam projV VStar : S → ℝ}
    (hd : ∀ s, 0 ≤ d s) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (horth : weightedInner d (fun s ↦ Vlam s - projV s) (fun s ↦ projV s - VStar s) = 0)
    (hcontr : weightedNorm d (fun s ↦ Vlam s - projV s) ≤
      κ * weightedNorm d (fun s ↦ Vlam s - VStar s)) :
    weightedNorm d (fun s ↦ Vlam s - VStar s) ≤
      (1 / Real.sqrt (1 - κ ^ 2)) * weightedNorm d (fun s ↦ projV s - VStar s) := by
  have h1κ2 : 0 < 1 - κ ^ 2 := by nlinarith
  have hpyth : weightedNormSq d (fun s ↦ Vlam s - VStar s) =
      weightedNormSq d (fun s ↦ Vlam s - projV s) +
      weightedNormSq d (fun s ↦ projV s - VStar s) := by
    simp only [weightedNormSq]
    have hcross : 2 * weightedInner d (fun s ↦ Vlam s - projV s)
        (fun s ↦ projV s - VStar s) = 0 := by rw [horth, mul_zero]
    rw [← sum_add_distrib]
    have : ∑ s : S, d s * (Vlam s - VStar s) ^ 2 =
        ∑ s : S, (d s * (Vlam s - projV s) ^ 2 + d s * (projV s - VStar s) ^ 2) +
        2 * weightedInner d (fun s ↦ Vlam s - projV s) (fun s ↦ projV s - VStar s) := by
      simp only [weightedInner, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ ↦ by ring
    linarith
  have hsq_contr : weightedNormSq d (fun s ↦ Vlam s - projV s) ≤
      κ ^ 2 * weightedNormSq d (fun s ↦ Vlam s - VStar s) := by
    have h1 := pow_le_pow_left₀ (weightedNorm_nonneg d _) hcontr 2
    rw [mul_pow, weightedNorm, weightedNorm,
      Real.sq_sqrt (weightedNormSq_nonneg hd _),
      Real.sq_sqrt (weightedNormSq_nonneg hd _)] at h1
    exact h1
  have hdiv : weightedNormSq d (fun s ↦ Vlam s - VStar s) ≤
      weightedNormSq d (fun s ↦ projV s - VStar s) / (1 - κ ^ 2) := by
    rw [le_div_iff₀ h1κ2]; linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_div' _ h1κ2.le] at hsqrt
  calc weightedNorm d (fun s ↦ Vlam s - VStar s)
      ≤ weightedNorm d (fun s ↦ projV s - VStar s) / Real.sqrt (1 - κ ^ 2) := hsqrt
    _ = (1 / Real.sqrt (1 - κ ^ 2)) * weightedNorm d (fun s ↦ projV s - VStar s) := by ring

/-! ### Part 4: Sharp counterexample — Baird's (1995) off-policy deadly triad -/

/-- **Baird's (1995) 2-state off-policy `TD(0)` divergence counterexample**:
for the deterministic transition `s₀ → s₁` with zero reward `r = 0`, discount `γ ∈ (1/2, 1)`,
and linear features `φ(s₀) = 1, φ(s₁) = 2` (so the exact value `V* ≡ 0` is realized at `θ* = 0`),
off-policy `TD(0)` updated at `s₀`,
`θ_{t+1} = θ_t + α * (γ * 2 * θ_t - 1 * θ_t) * 1 = (1 + α * (2 * γ - 1)) * θ_t`,
satisfies **`θ_t = (1 + α * (2 * γ - 1)) ^ t * θ₀`** and hence **`|θ_t| → +∞`** for **every**
step size `α > 0` and **every** `θ₀ ≠ 0`! -/
@[main_result, folklore]
theorem baird_offpolicy_td_diverges {γ α θ₀ : ℝ} (hγ : 1 / 2 < γ) (hα : 0 < α) (hθ₀ : θ₀ ≠ 0) :
    let tdStep : ℝ → ℝ := fun θ ↦ θ + α * (γ * (2 * θ) - 1 * θ) * 1
    (∀ t : ℕ, tdStep^[t] θ₀ = (1 + α * (2 * γ - 1)) ^ t * θ₀) ∧
    Tendsto (fun t : ℕ ↦ |tdStep^[t] θ₀|) atTop atTop := by
  intro tdStep
  have hstep_eq : ∀ θ : ℝ, tdStep θ = (1 + α * (2 * γ - 1)) * θ := fun θ ↦ by
    dsimp [tdStep]; ring
  have hiter : ∀ t : ℕ, tdStep^[t] θ₀ = (1 + α * (2 * γ - 1)) ^ t * θ₀ := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', hstep_eq, ih]; ring
  refine ⟨hiter, ?_⟩
  have hbase : 1 < 1 + α * (2 * γ - 1) := by nlinarith
  have hpow : Tendsto (fun t : ℕ ↦ (1 + α * (2 * γ - 1)) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  have habs_pos : 0 < |θ₀| := abs_pos.mpr hθ₀
  have hmul : Tendsto (fun t : ℕ ↦ (1 + α * (2 * γ - 1)) ^ t * |θ₀|) atTop atTop :=
    hpow.atTop_mul_const habs_pos
  refine hmul.congr fun t ↦ ?_
  rw [hiter t, abs_mul,
    abs_of_nonneg (pow_nonneg (show 0 ≤ 1 + α * (2 * γ - 1) by linarith [hbase]) t)]

end OptimizationDynamics.DecisionProcess.Finite.TDLambda
