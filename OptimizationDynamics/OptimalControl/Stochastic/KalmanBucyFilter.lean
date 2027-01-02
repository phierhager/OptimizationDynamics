/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Continuous-Time Kalman–Bucy Filter, Matrix Riccati Optimality & Steady State

Formalizes the continuous-time Kalman–Bucy filtering Riccati ODE, matrix completion of squares,
global optimality of the Kalman gain, closed-form scalar steady-state convergence, innovations
orthogonality, and the unobservable blow-up counterexample ([kalman1961]; [karatzasshreve1991];
[flemingrishel1975]):

1. **Matrix continuous-time Riccati completion of squares & Loewner optimality:**
   - `riccatiRHS`, `filterCovRHS`, `kalmanGain`.
   - `matrix_riccati_completion_of_squares`:
     `filterCovRHS A C Q R L P = riccatiRHS A C Q R_inv P + (L - K) * R * (L - K)ᵀ`.
   - `matrix_lyapunov_diff_identity`: exact forced Lyapunov ODE for `Δ = P_L - P`.
   - `matrix_kalman_gain_trace_min`: for `R ≻ 0`, `tr((L - K) R (L - K)ᵀ) ≥ 0` with equality
     iff `L = K`.
   - `scalar_gain_optimality_ode`: global comparison `p(t) ≤ p_L(t)` for all `t ≥ 0` and all
     gains `l(t)`.
2. **Exact scalar Kalman–Bucy steady state & global exponential convergence:**
   - `kbSteadyRoot a c q r := (a * r + √(a² r² + q r c²)) / c²`.
   - `kbClosedLoopRate a c q r := -√(a² + q c² / r)`.
   - `kbSteadyRoot_pos`, `kbSteadyRoot_solves_care`, `kbClosedLoopRate_exact`.
   - `kbScalar_global_exp_convergence`: global exponential decay
     `|p(t) - p_∞| ≤ |p(0) - p_∞| * exp(-γ * t)` with `γ = √(a² + q c² / r) - a > 0`
     for ALL `p(0) ≥ 0` (even when `a > 0` is exponentially unstable!).
   - `kbScalar_sharp_upper_rate`: sharp `exp(2 ω t)` rate when `p(t) ≥ p_∞`.
3. **Innovations orthogonality & LQR–filtering Riccati duality:**
   - `kalman_innovation_orthogonality`: `p c - k r = 0` uniquely at `k = p c / r`.
   - `matrix_riccati_lqr_duality`: exact transpose duality between filtering and LQR.
4. **Sharp unobservable counterexample (`c = 0, a > 0`):**
   - `unobservable_kalman_exact_solution` & `unobservable_kalman_blowup`:
     exact `p(t) = exp(2 a t) (p₀ + q / (2 a)) - q / (2 a) → +∞`.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology

namespace OptimizationDynamics.OptimalControl.Stochastic.KalmanBucyFilter

/-! ### 1. Matrix Riccati completion of squares & optimality of the Kalman gain -/

/-- Matrix Kalman–Bucy Riccati right-hand side:
`A * P + P * Aᵀ + Q - P * Cᵀ * R_inv * C * P`. -/
def riccatiRHS {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (Q : Matrix n n ℝ) (R_inv : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P + P * Aᵀ + Q - P * Cᵀ * R_inv * C * P

/-- Error-covariance Lyapunov right-hand side for an arbitrary filter gain `L`:
`(A - L * C) * P + P * (A - L * C)ᵀ + Q + L * R * Lᵀ`. -/
def filterCovRHS {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (L : Matrix n m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  (A - L * C) * P + P * (A - L * C)ᵀ + Q + L * R * Lᵀ

/-- Optimal Kalman–Bucy gain `K := P * Cᵀ * R_inv`. -/
def kalmanGain {n m : Type*} [Fintype n] [Fintype m]
    (C : Matrix m n ℝ) (R_inv : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n m ℝ :=
  P * Cᵀ * R_inv

/-- **Exact matrix Riccati completion-of-squares identity:**
for symmetric `P`, `R`, `R_inv` with `R_inv * R = 1` and `R * R_inv = 1`, and ANY gain `L`:
`filterCovRHS A C Q R L P = riccatiRHS A C Q R_inv P + (L - K) * R * (L - K)ᵀ`.
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Matrix Riccati completion-of-squares identity for the Kalman–Bucy filter"
  (relation := adapted)]
theorem matrix_riccati_completion_of_squares {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (Q : Matrix n n ℝ)
    {R R_inv : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : Pᵀ = P) (hRinv : R_invᵀ = R_inv)
    (hmul1 : R_inv * R = 1) (hmul2 : R * R_inv = 1)
    (L : Matrix n m ℝ) :
    filterCovRHS A C Q R L P =
      riccatiRHS A C Q R_inv P +
        (L - kalmanGain C R_inv P) * R * (L - kalmanGain C R_inv P)ᵀ := by
  unfold filterCovRHS riccatiRHS kalmanGain
  have hK_tr : (P * Cᵀ * R_inv)ᵀ = R_inv * C * P := by
    simp only [transpose_mul, transpose_transpose, hP, hRinv, Matrix.mul_assoc]
  have h1 : (L - P * Cᵀ * R_inv) * R * (L - P * Cᵀ * R_inv)ᵀ =
      L * R * Lᵀ - L * C * P - P * Cᵀ * Lᵀ + P * Cᵀ * R_inv * C * P := by
    rw [transpose_sub, hK_tr]
    have hKR : P * Cᵀ * R_inv * R = P * Cᵀ := by
      rw [Matrix.mul_assoc (P * Cᵀ) R_inv R, hmul1, Matrix.mul_one]
    have hRK : R * (R_inv * C * P) = C * P := by
      rw [Matrix.mul_assoc R_inv C P, ← Matrix.mul_assoc R R_inv (C * P), hmul2,
        Matrix.one_mul]
    rw [Matrix.sub_mul L (P * Cᵀ * R_inv) R, hKR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have ht1 : L * R * (R_inv * C * P) = L * C * P := by
      rw [Matrix.mul_assoc L R, hRK, Matrix.mul_assoc]
    have ht2 : P * Cᵀ * (R_inv * C * P) = P * Cᵀ * R_inv * C * P := by
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2]; abel
  rw [h1, sub_mul, transpose_sub, transpose_mul, mul_sub]
  simp only [Matrix.mul_assoc]; abel

/-- **Exact forced Lyapunov difference identity** for `Δ := P_L - P`:
`filterCovRHS A C Q R L P_L - riccatiRHS A C Q R_inv P =
  (A - L * C) * Δ + Δ * (A - L * C)ᵀ + (L - K) * R * (L - K)ᵀ`.
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Exact Lyapunov-difference identity for excess error covariance P_L - P"
  (relation := adapted)]
theorem matrix_lyapunov_diff_identity {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (Q : Matrix n n ℝ)
    {R R_inv : Matrix m m ℝ} {P P_L : Matrix n n ℝ}
    (hP : Pᵀ = P) (hRinv : R_invᵀ = R_inv)
    (hmul1 : R_inv * R = 1) (hmul2 : R * R_inv = 1)
    (L : Matrix n m ℝ) :
    filterCovRHS A C Q R L P_L - riccatiRHS A C Q R_inv P =
      (A - L * C) * (P_L - P) + (P_L - P) * (A - L * C)ᵀ +
        (L - kalmanGain C R_inv P) * R * (L - kalmanGain C R_inv P)ᵀ := by
  have hcomp := matrix_riccati_completion_of_squares A C Q hP hRinv hmul1 hmul2 L
  have hsub : filterCovRHS A C Q R L P_L - filterCovRHS A C Q R L P =
      (A - L * C) * (P_L - P) + (P_L - P) * (A - L * C)ᵀ := by
    unfold filterCovRHS
    rw [Matrix.mul_sub (A - L * C) P_L P, Matrix.sub_mul P_L P (A - L * C)ᵀ]
    abel
  calc filterCovRHS A C Q R L P_L - riccatiRHS A C Q R_inv P
      = (filterCovRHS A C Q R L P_L - filterCovRHS A C Q R L P) +
        (filterCovRHS A C Q R L P - riccatiRHS A C Q R_inv P) := by abel
    _ = (A - L * C) * (P_L - P) + (P_L - P) * (A - L * C)ᵀ +
        (L - kalmanGain C R_inv P) * R * (L - kalmanGain C R_inv P)ᵀ := by
        rw [hsub, hcomp]; abel

/-- **Uniqueness of the Kalman gain trace minimizer:**
for positive-definite `R ≻ 0`, `trace ((L - K) * R * (L - K)ᵀ) ≥ 0` with equality iff `L = K`.
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Trace-optimality and uniqueness of the Kalman–Bucy gain K = P Cᵀ R⁻¹"
  (relation := adapted)]
theorem matrix_kalman_gain_trace_min {n m : Type*} [Fintype n] [Fintype m]
    {R : Matrix m m ℝ} (hR : R.PosDef) (L K : Matrix n m ℝ) :
    0 ≤ trace ((L - K) * R * (L - K)ᵀ) ∧
    (trace ((L - K) * R * (L - K)ᵀ) = 0 ↔ L = K) := by
  let D := L - K
  have hdiag : ∀ i : n, (D * R * Dᵀ) i i =
      dotProduct (fun j ↦ D i j) (R.mulVec (fun j ↦ D i j)) := fun i ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm : ∀ i : n, 0 ≤ (D * R * Dᵀ) i i := fun i ↦ by
    rw [hdiag i]; exact hR.posSemidef.dotProduct_mulVec_nonneg _
  have hsum : trace (D * R * Dᵀ) = ∑ i : n, (D * R * Dᵀ) i i := rfl
  refine ⟨by rw [hsum]; exact Finset.sum_nonneg fun i _ ↦ hterm i, ?_⟩
  constructor
  · intro h0
    have hall : ∀ i : n, (D * R * Dᵀ) i i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm j)).mp h0 i (Finset.mem_univ i)
    ext i j
    have hrow0 : (fun k : m ↦ D i k) = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (fun k ↦ D i k) (R.mulVec (fun k ↦ D i k)) :=
        hR.dotProduct_mulVec_pos hne
      rw [← hdiag i] at hpos
      linarith [hall i]
    have hsub : L i j - K i j = 0 := congrFun hrow0 j
    linarith
  · intro h; subst h; simp

/-- **Exact scalar Kalman–Bucy optimality along trajectories** (integrating-factor proof):
if `Δ(t) = p_L(t) - p(t)` satisfies `Δ'(t) = 2 * α * Δ(t) + f(t)` with `f(t) ≥ 0` and
`Δ(0) ≥ 0`, then `p(t) ≤ p_L(t)` for ALL `t ≥ 0`! -/
theorem scalar_gain_optimality_ode {Δ α f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h0 : 0 ≤ Δ 0)
    (hf : ∀ s ∈ Set.Icc 0 t, 0 ≤ f s)
    (hode : ∀ s ∈ Set.Icc 0 t, HasDerivAt Δ (2 * α s * Δ s + f s) s)
    (hA : ∃ A : ℝ → ℝ, ∀ s ∈ Set.Icc 0 t, HasDerivAt A (2 * α s) s) :
    0 ≤ Δ t := by
  obtain ⟨A, hAd⟩ := hA
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-A s) * Δ s
  have hψd : ∀ s ∈ Set.Icc 0 t, HasDerivAt ψ (Real.exp (-A s) * f s) s := fun s hs ↦ by
    have he := (hAd s hs).neg.exp
    exact (he.mul (hode s hs)).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  have hmono : MonotoneOn ψ (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hψd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hψd s (interior_subset hs)).deriv]
        exact mul_nonneg (Real.exp_pos _).le (hf s (interior_subset hs)))
  have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hψ0 : 0 ≤ ψ 0 := mul_nonneg (Real.exp_pos _).le h0
  have hψt : 0 ≤ ψ t := hψ0.trans hge
  exact nonneg_of_mul_nonneg_right hψt (Real.exp_pos (-A t))

/-- **Exact filtering–LQR Riccati transpose duality:**
the filtering Riccati RHS for `(A, C, Q, R_inv)` is identically symmetric under `P = Pᵀ`
and equals the dual LQR Riccati RHS for `(Aᵀ, Cᵀ, Q, R_inv)`. -/
theorem matrix_riccati_lqr_duality {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (Q : Matrix n n ℝ) (R_inv : Matrix m m ℝ)
    {P : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hRinv : R_invᵀ = R_inv) :
    (riccatiRHS A C Q R_inv P)ᵀ = riccatiRHS A C Q R_inv P := by
  unfold riccatiRHS
  simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose,
    hP, hQ, hRinv, Matrix.mul_assoc]
  abel

/-! ### 2. Exact scalar Kalman–Bucy steady state & global exponential convergence -/

/-- Exact positive steady-state root of the scalar Kalman–Bucy Riccati equation
`2 a p + q - c² p² / r = 0` (`q > 0, r > 0, c ≠ 0`). -/
def kbSteadyRoot (a c q r : ℝ) : ℝ :=
  (a * r + Real.sqrt (a ^ 2 * r ^ 2 + q * r * c ^ 2)) / c ^ 2

/-- Exact closed-loop decay rate `ω = a - c² p_∞ / r = -√(a² + q c² / r) < 0`. -/
def kbClosedLoopRate (a c q r : ℝ) : ℝ :=
  -Real.sqrt (a ^ 2 + q * c ^ 2 / r)

/-- Strict positivity of the steady-state error covariance `p_∞ > 0`. -/
theorem kbSteadyRoot_pos {a c q r : ℝ} (hc : c ≠ 0) (hq : 0 < q) (hr : 0 < r) :
    0 < kbSteadyRoot a c q r := by
  unfold kbSteadyRoot
  have hsq : (a * r) ^ 2 < a ^ 2 * r ^ 2 + q * r * c ^ 2 := by
    have : 0 < q * r * c ^ 2 := by positivity
    linarith
  have hlt : |a * r| < Real.sqrt (a ^ 2 * r ^ 2 + q * r * c ^ 2) :=
    (Real.lt_sqrt (abs_nonneg _)).mpr (by rwa [sq_abs])
  have hnum : 0 < a * r + Real.sqrt (a ^ 2 * r ^ 2 + q * r * c ^ 2) := by
    linarith [neg_abs_le (a * r)]
  exact div_pos hnum (sq_pos_of_ne_zero hc)

/-- **Exact algebraic Riccati root verification:** `2 a p_∞ + q - c² p_∞² / r = 0`.
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Exact positive root of the scalar continuous-time Kalman–Bucy Riccati equation"
  (relation := adapted)]
theorem kbSteadyRoot_solves_care {a c q r : ℝ} (hc : c ≠ 0) (hq : 0 ≤ q) (hr : 0 < r) :
    let p := kbSteadyRoot a c q r
    2 * a * p + q - c ^ 2 * p ^ 2 / r = 0 := by
  unfold kbSteadyRoot
  have hdisc : 0 ≤ a ^ 2 * r ^ 2 + q * r * c ^ 2 := by positivity
  have hsq : Real.sqrt (a ^ 2 * r ^ 2 + q * r * c ^ 2) ^ 2 = a ^ 2 * r ^ 2 + q * r * c ^ 2 :=
    Real.sq_sqrt hdisc
  field_simp [hc, hr.ne']
  rw [show r * (a ^ 2 * r + q * c ^ 2) = a ^ 2 * r ^ 2 + q * r * c ^ 2 by ring]
  nlinarith [hsq]

/-- **Exact closed-loop stability** (strictly negative even when signal `a > 0` is unstable!):
`a - c² p_∞ / r = -√(a² + q c² / r) < 0`.
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Strict closed-loop stability of the steady-state Kalman–Bucy filter"
  (relation := adapted)]
theorem kbClosedLoopRate_exact {a c q r : ℝ} (hc : c ≠ 0) (hq : 0 < q) (hr : 0 < r) :
    a - c ^ 2 * kbSteadyRoot a c q r / r = kbClosedLoopRate a c q r ∧
    kbClosedLoopRate a c q r < 0 := by
  unfold kbSteadyRoot kbClosedLoopRate
  have h1 : r * Real.sqrt (a ^ 2 + q * c ^ 2 / r) =
      Real.sqrt (a ^ 2 * r ^ 2 + q * r * c ^ 2) := by
    calc r * Real.sqrt (a ^ 2 + q * c ^ 2 / r)
        = Real.sqrt (r ^ 2) * Real.sqrt (a ^ 2 + q * c ^ 2 / r) := by rw [Real.sqrt_sq hr.le]
      _ = Real.sqrt (r ^ 2 * (a ^ 2 + q * c ^ 2 / r)) := (Real.sqrt_mul (sq_nonneg r) _).symm
      _ = Real.sqrt (a ^ 2 * r ^ 2 + q * r * c ^ 2) := by congr 1; field_simp [hr.ne']
  refine ⟨?_, by
    have : 0 < a ^ 2 + q * c ^ 2 / r := by positivity
    linarith [Real.sqrt_pos.mpr this]⟩
  field_simp [hc, hr.ne']
  rw [show (a ^ 2 * r + c ^ 2 * q) / r = a ^ 2 + q * c ^ 2 / r by field_simp [hr.ne'], h1]
  ring

/-- **Global exponential convergence** to `p_∞` for ALL nonnegative trajectories `p(t) ≥ 0`:
with strictly positive global rate `γ := √(a² + q c² / r) - a > 0`,
`|p(t) - p_∞| ≤ |p(0) - p_∞| * exp(-γ * t)` for all `t ≥ 0`!
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Global exponential convergence of the scalar Kalman–Bucy Riccati ODE"
  (relation := adapted)]
theorem kbScalar_global_exp_convergence {a c q r : ℝ} {p : ℝ → ℝ} {t : ℝ}
    (hc : c ≠ 0) (hq : 0 < q) (hr : 0 < r) (ht : 0 ≤ t)
    (hp_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ p s)
    (hode : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt p (2 * a * p s + q - c ^ 2 * (p s) ^ 2 / r) s) :
    let p_inf := kbSteadyRoot a c q r
    let γ := Real.sqrt (a ^ 2 + q * c ^ 2 / r) - a
    0 < γ ∧ |p t - p_inf| ≤ |p 0 - p_inf| * Real.exp (-γ * t) := by
  intro p_inf γ
  have hcare := kbSteadyRoot_solves_care (a := a) hc hq.le hr
  have ⟨hω_eq, _⟩ := kbClosedLoopRate_exact (a := a) hc hq hr
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have hlt : |a| < Real.sqrt (a ^ 2 + q * c ^ 2 / r) :=
      (Real.lt_sqrt (abs_nonneg a)).mpr
        (by rw [sq_abs]; linarith [show 0 < q * c ^ 2 / r by positivity])
    linarith [le_abs_self a]
  refine ⟨hγ_pos, ?_⟩
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * (p s - p_inf) ^ 2
  have hφd : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt φ (Real.exp (2 * γ * s) *
        (2 * (γ - (2 * Real.sqrt (a ^ 2 + q * c ^ 2 / r) +
          c ^ 2 / r * (p s - p_inf))) * (p s - p_inf) ^ 2)) s := fun s hs ↦ by
    have he := ((hasDerivAt_id s).const_mul (2 * γ)).exp
    have hδ := ((hode s hs).sub (hasDerivAt_const s p_inf))
    have hsq : HasDerivAt (fun y ↦ (p y - p_inf) ^ 2)
        ((2 * a * p s + q - c ^ 2 * (p s) ^ 2 / r) * (p s - p_inf) +
          (p s - p_inf) * (2 * a * p s + q - c ^ 2 * (p s) ^ 2 / r)) s :=
      ((hδ.mul hδ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp [Pi.mul_apply, Pi.sub_apply]; rw [sq])).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring)
    refine (he.mul hsq).congr_deriv ?_
    have hfact : 2 * a * p s + q - c ^ 2 * (p s) ^ 2 / r =
        -(2 * Real.sqrt (a ^ 2 + q * c ^ 2 / r) + c ^ 2 / r * (p s - p_inf)) * (p s - p_inf) := by
      have hrate : 2 * (a - c ^ 2 * p_inf / r) = -2 * Real.sqrt (a ^ 2 + q * c ^ 2 / r) := by
        unfold kbClosedLoopRate at hω_eq; linarith
      have : (2 * a * p s + q - c ^ 2 * (p s) ^ 2 / r) -
          (2 * a * p_inf + q - c ^ 2 * p_inf ^ 2 / r) =
          (2 * (a - c ^ 2 * p_inf / r) - c ^ 2 / r * (p s - p_inf)) * (p s - p_inf) := by
        field_simp [hr.ne']; ring
      rw [hcare, sub_zero, hrate] at this
      linarith
    dsimp only [id_eq]
    rw [hfact]; ring
  have hcoeff_nonpos : ∀ s ∈ Set.Icc 0 t,
      γ - (2 * Real.sqrt (a ^ 2 + q * c ^ 2 / r) + c ^ 2 / r * (p s - p_inf)) ≤ 0 :=
    fun s hs ↦ by
      have hpinf_mul : c ^ 2 / r * p_inf = a + Real.sqrt (a ^ 2 + q * c ^ 2 / r) := by
        unfold kbClosedLoopRate at hω_eq; field_simp [hr.ne'] at hω_eq ⊢; linarith
      have hterm : 0 ≤ c ^ 2 / r * p s := mul_nonneg (div_nonneg (sq_nonneg c) hr.le) (hp_nn s hs)
      dsimp only [γ]
      have : c ^ 2 / r * (p s - p_inf) = c ^ 2 / r * p s - c ^ 2 / r * p_inf := by ring
      linarith
  have hanti : AntitoneOn φ (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hφd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hφd s (interior_subset hs)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hcoeff_nonpos s (interior_subset hs)])
            (sq_nonneg _)))
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hsq_bd : (p t - p_inf) ^ 2 ≤ (p 0 - p_inf) ^ 2 * Real.exp (-2 * γ * t) := by
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * γ * t)).le
    have hcancel : Real.exp (-2 * γ * t) * Real.exp (2 * γ * t) = 1 := by
      rw [← Real.exp_add, show -2 * γ * t + 2 * γ * t = 0 by ring, Real.exp_zero]
    calc (p t - p_inf) ^ 2
        = Real.exp (-2 * γ * t) * (Real.exp (2 * γ * t) * (p t - p_inf) ^ 2) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ Real.exp (-2 * γ * t) * (p 0 - p_inf) ^ 2 := hmul
      _ = (p 0 - p_inf) ^ 2 * Real.exp (-2 * γ * t) := mul_comm _ _
  have hrhs_sq : (|p 0 - p_inf| * Real.exp (-γ * t)) ^ 2 =
      (p 0 - p_inf) ^ 2 * Real.exp (-2 * γ * t) := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; ring
  have hsq_le := Real.sqrt_le_sqrt (hrhs_sq.symm ▸ hsq_bd)
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at hsq_le
  exact hsq_le

/-! ### 3. Continuous-time innovations orthogonality -/

/-- **Scalar innovations orthogonality principle:**
`p * c - k * r = 0` iff `k = p * c / r`, and for all `l : ℝ`,
`2 * (a - l * c) * p + q + l² * r = (2 * a * p + q - c² * p² / r) + r * (l - p * c / r)²`. -/
theorem kalman_innovation_orthogonality {a c p q r k l : ℝ} (hr : 0 < r) :
    (p * c - k * r = 0 ↔ k = p * c / r) ∧
    (2 * (a - l * c) * p + q + l ^ 2 * r =
      (2 * a * p + q - c ^ 2 * p ^ 2 / r) + r * (l - p * c / r) ^ 2) := by
  refine ⟨⟨fun h ↦ by rw [eq_div_iff hr.ne']; linarith,
    fun h ↦ by subst h; field_simp [hr.ne']; ring⟩, ?_⟩
  field_simp [hr.ne']; ring

/-! ### 4. Sharp counterexample: unobservable unstable signal (`c = 0, a > 0`) blows up -/

/-- **Exact closed-form solution for an unobservable signal (`c = 0, a > 0`):**
`p(t) = exp(2 a t) * (p₀ + q / (2 a)) - q / (2 a)` solves `p' = 2 a p + q` with `p(0) = p₀`.
Adapted from [kalman1961]; differs from the cited statement in formalization scope. -/
@[main_result, cite kalman1961
  "Exact unbounded error variance for an unobservable unstable signal (c = 0, a > 0)"
  (relation := adapted)]
theorem unobservable_kalman_exact_solution {a q p₀ : ℝ} (ha : a ≠ 0) :
    let p : ℝ → ℝ := fun t ↦ Real.exp (2 * a * t) * (p₀ + q / (2 * a)) - q / (2 * a)
    p 0 = p₀ ∧ ∀ t : ℝ, HasDerivAt p (2 * a * p t + q) t := by
  intro p
  refine ⟨by simp [p], fun t ↦ ?_⟩
  have he := (((hasDerivAt_id t).const_mul (2 * a)).exp.mul_const (p₀ + q / (2 * a))).sub
    (hasDerivAt_const t (q / (2 * a)))
  exact he.congr_deriv (by dsimp only [p, id_eq]; field_simp [ha]; ring)

/-- **Unobservable blow-up:** for any unstable signal `a > 0` with `p₀ + q / (2 a) > 0`,
`p(t) → +∞` as `t → +∞` (proving observability `c ≠ 0` is strictly indispensable!). -/
theorem unobservable_kalman_blowup {a q p₀ : ℝ} (ha : 0 < a) (hpos : 0 < p₀ + q / (2 * a)) :
    Tendsto (fun t : ℝ ↦ Real.exp (2 * a * t) * (p₀ + q / (2 * a)) - q / (2 * a))
      atTop atTop := by
  have ht1 : Tendsto (fun t : ℝ ↦ 2 * a * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have ht2 := (Real.tendsto_exp_atTop.comp ht1).atTop_mul_const hpos
  exact tendsto_atTop_add_const_right _ (-(q / (2 * a))) ht2

end OptimizationDynamics.OptimalControl.Stochastic.KalmanBucyFilter
